module

public import PaperLib.Analysis.DyadicSquareFunction.Basic
public import PaperLib.Analysis.DyadicSquareFunction.TwoWeight

/-!
# Orthogonality, Bessel Bounds, and Endpoint Sharpness for Dyadic Square Functions

This module develops standard Lean axioms harmonic-analysis foundations for dyadic square functions
on
$\mathbb{R}^d$ (`Fin d → ℝ`):

1. **Martingale-difference zero-mean, orthogonality, and unweighted $L^2$ Bessel inequality**:
   proves $\int \Delta_Q f = 0$, $L^2$-orthogonality $\int (\Delta_{Q_1} f)(\Delta_{Q_2} f) = 0$ for
   distinct dyadic cubes, telescoping variance identities over dyadic generations, and the
   unconditional Bessel bound $\|S_{Q_0} f\|_{L^2(Q_0)} \le \|f\|_{L^2(Q_0)}$ ($p = 2$,
   $w = \sigma = 1$).
2. **Endpoint $p = 1$ failure and constant-positivity sharpness**: proves that the indicator of the
   unit cube $f = \mathbf{1}_{[0, 1)^d} \in L^1(\mathbb{R}^d)$ satisfies
   $\|S_{\mathbb{R}^d} f\|_{L^1(\mathbb{R}^d)} = \infty$ in every dimension $d \ge 1$ (showing the
   hypothesis $p > 1$ in the two-weight square-function estimate is sharp), and that no nonpositive
   constant $C \le 0$ can bound the dyadic square function.

## Main declarations

* `MeasureTheory.ae_eq_zero_of_eWeightedLpNorm_eq_zero`,
  `MeasureTheory.eWeightedLpNorm_dyadicSquareFunction_le_lintegral`.
* `MeasureTheory.integral_dyadicDiff_eq_zero`,
  `MeasureTheory.setIntegral_dyadicDiff_eq_zero_of_subset`,
  `MeasureTheory.integral_dyadicDiff_mul_eq_zero`,
  `MeasureTheory.setIntegral_sq_dyadicDiff_eq`,
  `MeasureTheory.lintegral_sq_eDyadicSquareFunction_le`,
  `MeasureTheory.eWeightedLpNorm_dyadicSquareFunction_two_const_one_le`.
* `MeasureTheory.lintegral_eDyadicSquareFunction_indicator_unitCube_eq_top`,
  `MeasureTheory.memWeightedLp_indicator_unitCube_const_one`,
  `MeasureTheory.eWeightedLpNorm_dyadicSquareFunction_indicator_unitCube_one_eq_top`,
  `MeasureTheory.not_eWeightedLpNorm_dyadicSquareFunction_le_zero`.
-/

@[expose] public section

open Filter MeasureTheory Set
open PaperLib.MeasureTheory
open scoped BigOperators ENNReal Topology

namespace MeasureTheory

/-! ### 1. Weighted Norm Zero Characterization and Square-Function Norm Coercion -/

section WeightedNormHelpers

variable {d : ℕ}

/-- If $p > 0$, $\sigma$ is a.e. strongly measurable and a.e. positive on $Q_0$, $f$ is a.e.
strongly measurable on $Q_0$, and $\|f\|_{L^p(Q_0, \sigma)}^{\mathrm{e}} = 0$, then $f = 0$ a.e. on
$Q_0$. -/
theorem ae_eq_zero_of_eWeightedLpNorm_eq_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {Q₀ : Set X} {σ f : X → ℝ} {p : ℝ} (hp : 0 < p)
    (hf_meas : AEStronglyMeasurable f (μ.restrict Q₀))
    (hσ_meas : AEStronglyMeasurable σ (μ.restrict Q₀))
    (hσ_pos : ∀ᵐ x ∂μ.restrict Q₀, 0 < σ x)
    (h0 : eWeightedLpNorm μ Q₀ σ p f = 0) :
    f =ᵐ[μ.restrict Q₀] 0 := by
  have hlin : ∫⁻ x in Q₀, ENNReal.ofReal (|f x| ^ p) * ENNReal.ofReal (σ x) ∂μ = 0 := by
    rw [← eWeightedLpNorm_rpow μ Q₀ σ hp.ne' f, h0, ENNReal.zero_rpow_of_pos hp]
  have hmeas : AEMeasurable
      (fun x ↦ ENNReal.ofReal (|f x| ^ p) * ENNReal.ofReal (σ x)) (μ.restrict Q₀) :=
    ((hf_meas.norm.aemeasurable.pow_const p).ennreal_ofReal).mul
      hσ_meas.aemeasurable.ennreal_ofReal
  filter_upwards [(lintegral_eq_zero_iff' hmeas).mp hlin, hσ_pos] with x hx hσx
  have hfp : ENNReal.ofReal (|f x| ^ p) = 0 :=
    (mul_eq_zero.mp hx).resolve_right (ENNReal.ofReal_pos.mpr hσx).ne'
  by_contra hfx
  exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hfx) p)).ne' hfp

/-- Extended weighted $L^p$ norm of `dyadicSquareFunction` bounded by the $p$-th power Lebesgue
integral of `eDyadicSquareFunction` (for $p > 0$). -/
theorem eWeightedLpNorm_dyadicSquareFunction_le_lintegral {Q₀ : Set (Fin d → ℝ)}
    (w g : (Fin d → ℝ) → ℝ) {p : ℝ} (hp : 0 < p) :
    eWeightedLpNorm volume Q₀ w p (dyadicSquareFunction Q₀ g) ≤
      (∫⁻ x in Q₀, (eDyadicSquareFunction Q₀ g x) ^ p * ENNReal.ofReal (w x) ∂volume) ^
        (1 / p) := by
  rw [eWeightedLpNorm_apply]
  refine ENNReal.rpow_le_rpow (lintegral_mono fun x ↦ ?_) (one_div_nonneg.mpr hp.le)
  have hle : ENNReal.ofReal (|dyadicSquareFunction Q₀ g x| ^ p) ≤
      (eDyadicSquareFunction Q₀ g x) ^ p := by
    rw [abs_of_nonneg (dyadicSquareFunction_nonneg Q₀ g x), dyadicSquareFunction_def,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le]
    exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hp.le
  exact mul_le_mul' hle le_rfl

end WeightedNormHelpers

/-! ### 2. Martingale-Difference Orthogonality and Unweighted $L^2$ Bessel Bound -/

section OrthogonalityAndBessel

variable {d : ℕ}

/-- Zero-mean property: for every function $f$ integrable on $Q = \mathrm{dyadicCube}(k, m)$,
$\int_{\mathbb{R}^d} \Delta_Q f(x)\,dx = 0$. -/
theorem integral_dyadicDiff_eq_zero {k : ℤ} {m : Fin d → ℤ} {f : (Fin d → ℝ) → ℝ}
    (hf : IntegrableOn f (TauCeti.dyadicCube k m) volume) :
    ∫ x, dyadicDiff k m f x ∂volume = 0 := by
  have hint_child (ε : Fin d → Bool) : IntegrableOn f (dyadicChildCube k m ε) volume :=
    hf.mono_set (iUnion_dyadicChildCube k m ▸ Set.subset_iUnion _ ε)
  have hint_ind_child (ε : Fin d → Bool) :
      Integrable (fun x ↦ (dyadicChildCube k m ε).indicator
        (fun _ ↦ ⨍ y in dyadicChildCube k m ε, f y ∂volume) x) volume := by
    rw [dyadicChildCube_def]
    exact (integrableOn_const (TauCeti.volume_dyadicCube_ne_top _ _)).integrable_indicator
      (TauCeti.measurableSet_dyadicCube _ _)
  have hint_ind_parent :
      Integrable (fun x ↦ (TauCeti.dyadicCube k m).indicator
        (fun _ ↦ ⨍ y in TauCeti.dyadicCube k m, f y ∂volume) x) volume :=
    (integrableOn_const (TauCeti.volume_dyadicCube_ne_top k m)).integrable_indicator
      (TauCeti.measurableSet_dyadicCube k m)
  have hchild_int (ε : Fin d → Bool) :
      ∫ x, (dyadicChildCube k m ε).indicator
          (fun _ ↦ ⨍ y in dyadicChildCube k m ε, f y ∂volume) x ∂volume =
        ∫ y in dyadicChildCube k m ε, f y ∂volume := by
    have hmeas : MeasurableSet (dyadicChildCube k m ε) := by
      rw [dyadicChildCube_def]; exact TauCeti.measurableSet_dyadicCube _ _
    rw [integral_indicator hmeas, setIntegral_const, smul_eq_mul]
    have hvol0 : volume.real (dyadicChildCube k m ε) ≠ 0 := by
      rw [dyadicChildCube_def, measureReal_def]
      exact ENNReal.toReal_ne_zero.mpr
        ⟨(TauCeti.volume_dyadicCube_pos _ _).ne', TauCeti.volume_dyadicCube_ne_top _ _⟩
    rw [setAverage_eq, smul_eq_mul, mul_inv_cancel_left₀ hvol0]
  have hparent_int :
      ∫ x, (TauCeti.dyadicCube k m).indicator
          (fun _ ↦ ⨍ y in TauCeti.dyadicCube k m, f y ∂volume) x ∂volume =
        ∫ y in TauCeti.dyadicCube k m, f y ∂volume := by
    rw [integral_indicator (TauCeti.measurableSet_dyadicCube k m), setIntegral_const, smul_eq_mul]
    have hvol0 : volume.real (TauCeti.dyadicCube k m) ≠ 0 := by
      rw [measureReal_def]
      exact ENNReal.toReal_ne_zero.mpr
        ⟨(TauCeti.volume_dyadicCube_pos k m).ne', TauCeti.volume_dyadicCube_ne_top k m⟩
    rw [setAverage_eq, smul_eq_mul, mul_inv_cancel_left₀ hvol0]
  rw [show dyadicDiff k m f = _ from funext (dyadicDiff_def k m f),
    integral_sub (integrable_finsetSum Finset.univ fun ε _ ↦ hint_ind_child ε) hint_ind_parent,
    integral_finsetSum Finset.univ fun ε _ ↦ hint_ind_child ε]
  simp_rw [hchild_int, hparent_int]
  have hunion : ∫ y in TauCeti.dyadicCube k m, f y ∂volume =
      ∑ ε : Fin d → Bool, ∫ y in dyadicChildCube k m ε, f y ∂volume := by
    have hbiU : (⋃ ε ∈ (Finset.univ : Finset (Fin d → Bool)), dyadicChildCube k m ε) =
        TauCeti.dyadicCube k m := by simpa using iUnion_dyadicChildCube k m
    rw [← hbiU, integral_biUnion_finset Finset.univ
      (fun ε _ ↦ by rw [dyadicChildCube_def]; exact TauCeti.measurableSet_dyadicCube _ _)
      (fun _ _ _ _ hne ↦ pairwise_disjoint_dyadicChildCube k m hne)
      (fun ε _ ↦ hint_child ε)]
  rw [hunion, sub_self]

/-- Zero-mean over any superset: if $Q(k, m) \subseteq E$ and $f$ is integrable on $Q(k, m)$, then
$\int_E \Delta_{Q(k, m)} f(x)\,dx = 0$. -/
theorem setIntegral_dyadicDiff_eq_zero_of_subset {k : ℤ} {m : Fin d → ℤ} {E : Set (Fin d → ℝ)}
    (hsub : TauCeti.dyadicCube k m ⊆ E) (hEm : MeasurableSet E) {f : (Fin d → ℝ) → ℝ}
    (hf : IntegrableOn f (TauCeti.dyadicCube k m) volume) :
    ∫ x in E, dyadicDiff k m f x ∂volume = 0 := by
  rw [← integral_indicator hEm]
  have heq : E.indicator (dyadicDiff k m f) = dyadicDiff k m f := funext fun x ↦ by
    by_cases hx : x ∈ E
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx, dyadicDiff_of_notMem fun hQ ↦ hx (hsub hQ)]
  rw [heq, integral_dyadicDiff_eq_zero hf]

/-- Martingale-difference $L^2$-orthogonality: for distinct indices $(k_1, m_1) \ne (k_2, m_2)$ and
any $f, g$ with $f$ integrable on $Q(k_1, m_1)$ and $g$ integrable on $Q(k_2, m_2)$,
$\int_{\mathbb{R}^d} \Delta_{Q(k_1, m_1)} f(x) \, \Delta_{Q(k_2, m_2)} g(x) \, dx = 0$. -/
theorem integral_dyadicDiff_mul_eq_zero {k₁ k₂ : ℤ} {m₁ m₂ : Fin d → ℤ}
    (hne : (k₁, m₁) ≠ (k₂, m₂)) {f g : (Fin d → ℝ) → ℝ}
    (hf : IntegrableOn f (TauCeti.dyadicCube k₁ m₁) volume)
    (hg : IntegrableOn g (TauCeti.dyadicCube k₂ m₂) volume) :
    ∫ x, dyadicDiff k₁ m₁ f x * dyadicDiff k₂ m₂ g x ∂volume = 0 := by
  wlog hle : k₁ ≤ k₂ generalizing k₁ k₂ m₁ m₂ f g
  · simpa only [mul_comm] using this hne.symm hg hf (le_of_not_ge hle)
  rcases eq_or_lt_of_le hle with rfl | hlt
  · have hm : m₁ ≠ m₂ := fun hm ↦ hne (Prod.ext rfl hm)
    have hdisj := (TauCeti.disjoint_dyadicCube (k := k₁) (m := m₁) (m' := m₂)).mpr hm
    refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ TauCeti.dyadicCube k₁ m₁
    · have hx2 : x ∉ TauCeti.dyadicCube k₁ m₂ := Set.disjoint_left.mp hdisj hx
      change dyadicDiff k₁ m₁ f x * dyadicDiff k₁ m₂ g x = 0
      rw [dyadicDiff_of_notMem hx2, mul_zero]
    · change dyadicDiff k₁ m₁ f x * dyadicDiff k₁ m₂ g x = 0
      rw [dyadicDiff_of_notMem hx, zero_mul]
  · rcases TauCeti.dyadicCube_subset_or_disjoint hlt.le m₁ m₂ with hsub | hdisj
    · obtain ⟨x₀, hx₀⟩ := TauCeti.dyadicCube_nonempty k₁ m₁
      obtain ⟨ε, hxε⟩ := Set.mem_iUnion.mp (iUnion_dyadicChildCube k₂ m₂ ▸ hsub hx₀)
      have hsubε : TauCeti.dyadicCube k₁ m₁ ⊆ dyadicChildCube k₂ m₂ ε := by
        rw [dyadicChildCube_def]
        exact (TauCeti.dyadicCube_subset_or_disjoint (by omega) m₁ _).resolve_right
          fun hd ↦ Set.disjoint_left.mp hd hx₀ hxε
      set c : ℝ :=
        (⨍ y in dyadicChildCube k₂ m₂ ε, g y ∂volume) -
          (⨍ y in TauCeti.dyadicCube k₂ m₂, g y ∂volume)
      have hprod : (fun x ↦ dyadicDiff k₁ m₁ f x * dyadicDiff k₂ m₂ g x) =
          fun x ↦ c * dyadicDiff k₁ m₁ f x := funext fun x ↦ by
        by_cases hx : x ∈ TauCeti.dyadicCube k₁ m₁
        · rw [dyadicDiff_of_mem_child (hsubε hx), mul_comm]
        · rw [dyadicDiff_of_notMem hx, zero_mul, mul_zero]
      rw [hprod, integral_const_mul, integral_dyadicDiff_eq_zero hf, mul_zero]
    · refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ TauCeti.dyadicCube k₁ m₁
      · have hx2 : x ∉ TauCeti.dyadicCube k₂ m₂ := Set.disjoint_left.mp hdisj hx
        change dyadicDiff k₁ m₁ f x * dyadicDiff k₂ m₂ g x = 0
        rw [dyadicDiff_of_notMem hx2, mul_zero]
      · change dyadicDiff k₁ m₁ f x * dyadicDiff k₂ m₂ g x = 0
        rw [dyadicDiff_of_notMem hx, zero_mul]

private lemma integrableOn_sq_dyadicDiff (k : ℤ) (m : Fin d → ℤ) (f : (Fin d → ℝ) → ℝ) :
    IntegrableOn (fun x ↦ (dyadicDiff k m f x) ^ 2) (TauCeti.dyadicCube k m) volume := by
  let g : (Fin d → Bool) → ℝ := fun ε ↦
    |(⨍ y in dyadicChildCube k m ε, f y ∂volume) - (⨍ y in TauCeti.dyadicCube k m, f y ∂volume)|
  let B : ℝ := ∑ ε : Fin d → Bool, g ε
  have hbdd : ∀ᵐ x ∂volume.restrict (TauCeti.dyadicCube k m),
      ‖(dyadicDiff k m f x) ^ 2‖ ≤ B ^ 2 := by
    refine (ae_restrict_mem (TauCeti.measurableSet_dyadicCube k m)).mono fun x hx ↦ ?_
    obtain ⟨ε, hxε⟩ := Set.mem_iUnion.mp (iUnion_dyadicChildCube k m ▸ hx)
    rw [Real.norm_of_nonneg (sq_nonneg _), dyadicDiff_of_mem_child hxε, ← sq_abs]
    have hle : g ε ≤ B :=
      Finset.single_le_sum (f := g) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ ε)
    exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  exact IntegrableOn.of_bound (TauCeti.volume_dyadicCube_ne_top k m).lt_top
    ((measurable_dyadicDiff k m f).pow_const 2).aestronglyMeasurable (B ^ 2) hbdd

/-- Single-cube $L^2$-variance identity: for $f$ integrable on $Q = \mathrm{dyadicCube}(k, m)$,
$\int_Q (\Delta_Q f)^2 = \sum_{\varepsilon} |Q_\varepsilon| \langle f \rangle_{Q_\varepsilon}^2
- |Q| \langle f \rangle_Q^2$. -/
theorem setIntegral_sq_dyadicDiff_eq {k : ℤ} {m : Fin d → ℤ} {f : (Fin d → ℝ) → ℝ}
    (hf : IntegrableOn f (TauCeti.dyadicCube k m) volume) :
    ∫ x in TauCeti.dyadicCube k m, (dyadicDiff k m f x) ^ 2 ∂volume =
      (∑ ε : Fin d → Bool,
        volume.real (dyadicChildCube k m ε) * (⨍ y in dyadicChildCube k m ε, f y ∂volume) ^ 2) -
        volume.real (TauCeti.dyadicCube k m) *
          (⨍ y in TauCeti.dyadicCube k m, f y ∂volume) ^ 2 := by
  have hbiU : (⋃ ε ∈ (Finset.univ : Finset (Fin d → Bool)), dyadicChildCube k m ε) =
      TauCeti.dyadicCube k m := by simpa using iUnion_dyadicChildCube k m
  have hint_sq := integrableOn_sq_dyadicDiff k m f
  conv_lhs => rw [← hbiU]
  rw [integral_biUnion_finset Finset.univ
    (fun ε _ ↦ by rw [dyadicChildCube_def]; exact TauCeti.measurableSet_dyadicCube _ _)
    (fun _ _ _ _ hne ↦ pairwise_disjoint_dyadicChildCube k m hne)
    (fun ε _ ↦ hint_sq.mono_set (iUnion_dyadicChildCube k m ▸ Set.subset_iUnion _ ε))]
  have hterm (ε : Fin d → Bool) :
      ∫ x in dyadicChildCube k m ε, (dyadicDiff k m f x) ^ 2 ∂volume =
        volume.real (dyadicChildCube k m ε) *
          ((⨍ y in dyadicChildCube k m ε, f y ∂volume) -
            (⨍ y in TauCeti.dyadicCube k m, f y ∂volume)) ^ 2 := by
    have hcongr : ∀ x ∈ dyadicChildCube k m ε,
        (dyadicDiff k m f x) ^ 2 =
          ((⨍ y in dyadicChildCube k m ε, f y ∂volume) -
            (⨍ y in TauCeti.dyadicCube k m, f y ∂volume)) ^ 2 :=
      fun _ hx ↦ by rw [dyadicDiff_of_mem_child hx]
    rw [setIntegral_congr_fun
      (by rw [dyadicChildCube_def]; exact TauCeti.measurableSet_dyadicCube _ _) hcongr,
      setIntegral_const, smul_eq_mul]
  simp_rw [hterm]
  set a := ⨍ y in TauCeti.dyadicCube k m, f y ∂volume
  have hsum_vol : ∑ ε : Fin d → Bool, volume.real (dyadicChildCube k m ε) =
      volume.real (TauCeti.dyadicCube k m) := by
    conv_rhs => rw [← hbiU]
    exact (measureReal_biUnion_finset
      (fun _ _ _ _ hne ↦ pairwise_disjoint_dyadicChildCube k m hne)
      (fun ε _ ↦ by rw [dyadicChildCube_def]; exact TauCeti.measurableSet_dyadicCube _ _)
      (fun ε _ ↦ by rw [dyadicChildCube_def]; exact TauCeti.volume_dyadicCube_ne_top _ _)).symm
  have hsum_int : ∑ ε : Fin d → Bool,
      volume.real (dyadicChildCube k m ε) * (⨍ y in dyadicChildCube k m ε, f y ∂volume) =
        volume.real (TauCeti.dyadicCube k m) * a := by
    have hmul_avg (S : Set (Fin d → ℝ)) (hpos : 0 < volume S) (htop : volume S ≠ ⊤) :
        volume.real S * (⨍ y in S, f y ∂volume) = ∫ y in S, f y ∂volume := by
      have hne : volume.real S ≠ 0 :=
        ENNReal.toReal_ne_zero.mpr ⟨hpos.ne', htop⟩
      rw [setAverage_eq, smul_eq_mul, mul_inv_cancel_left₀ hne]
    simp_rw [show ∀ ε, volume.real (dyadicChildCube k m ε) *
        (⨍ y in dyadicChildCube k m ε, f y ∂volume) = ∫ y in dyadicChildCube k m ε, f y ∂volume from
      fun ε ↦ by
        rw [dyadicChildCube_def]
        exact hmul_avg _ (TauCeti.volume_dyadicCube_pos _ _) (TauCeti.volume_dyadicCube_ne_top _ _)]
    rw [hmul_avg _ (TauCeti.volume_dyadicCube_pos k m) (TauCeti.volume_dyadicCube_ne_top k m),
      ← hbiU, integral_biUnion_finset Finset.univ
        (fun ε _ ↦ by rw [dyadicChildCube_def]; exact TauCeti.measurableSet_dyadicCube _ _)
        (fun _ _ _ _ hne ↦ pairwise_disjoint_dyadicChildCube k m hne)
        (fun ε _ ↦ hf.mono_set (iUnion_dyadicChildCube k m ▸ Set.subset_iUnion _ ε))]
  have hexp (ε : Fin d → Bool) :
      volume.real (dyadicChildCube k m ε) * ((⨍ y in dyadicChildCube k m ε, f y ∂volume) - a) ^ 2 =
        volume.real (dyadicChildCube k m ε) * (⨍ y in dyadicChildCube k m ε, f y ∂volume) ^ 2 -
          2 * a * (volume.real (dyadicChildCube k m ε) *
            (⨍ y in dyadicChildCube k m ε, f y ∂volume)) +
          a ^ 2 * volume.real (dyadicChildCube k m ε) := by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_int,
    hsum_vol]
  ring

private lemma lintegral_sq_dyadicDiff_eq_setLIntegral (k : ℤ) (m : Fin d → ℤ)
    (f : (Fin d → ℝ) → ℝ) :
    ∫⁻ x, ENNReal.ofReal ((dyadicDiff k m f x) ^ 2) ∂volume =
      ENNReal.ofReal (∫ x in TauCeti.dyadicCube k m, (dyadicDiff k m f x) ^ 2 ∂volume) := by
  have hind : (TauCeti.dyadicCube k m).indicator (fun x ↦ (dyadicDiff k m f x) ^ 2) =
      fun x ↦ (dyadicDiff k m f x) ^ 2 := funext fun x ↦ by
    by_cases hx : x ∈ TauCeti.dyadicCube k m
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx, dyadicDiff_of_notMem hx, sq, mul_zero]
  have hint_sq : Integrable (fun x ↦ (dyadicDiff k m f x) ^ 2) volume :=
    hind ▸ (integrableOn_sq_dyadicDiff k m f).integrable_indicator
      (TauCeti.measurableSet_dyadicCube k m)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_sq (.of_forall fun _ ↦ sq_nonneg _),
    ← integral_indicator (TauCeti.measurableSet_dyadicCube k m), hind]

private lemma mul_sq_setAverage_le_setIntegral_sq {S : Set (Fin d → ℝ)} (hSm : MeasurableSet S)
    (hStop : volume S ≠ ⊤) {g : (Fin d → ℝ) → ℝ} (hg : IntegrableOn g S volume)
    (hg_sq : IntegrableOn (fun x ↦ (g x) ^ 2) S volume) :
    volume.real S * (⨍ x in S, g x ∂volume) ^ 2 ≤ ∫ x in S, (g x) ^ 2 ∂volume := by
  rcases eq_or_ne (volume S) 0 with h0 | hpos
  · have hreal0 : volume.real S = 0 := by rw [measureReal_def, h0, ENNReal.toReal_zero]
    rw [hreal0, zero_mul]
    exact setIntegral_nonneg hSm fun _ _ ↦ sq_nonneg _
  · set a : ℝ := ⨍ x in S, g x ∂volume
    have hvol_ne : volume.real S ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hpos, hStop⟩
    have hmul_avg : volume.real S * a = ∫ x in S, g x ∂volume := by
      dsimp [a]
      rw [setAverage_eq, smul_eq_mul, mul_inv_cancel_left₀ hvol_ne]
    have hnonneg : 0 ≤ ∫ x in S, (g x - a) ^ 2 ∂volume :=
      setIntegral_nonneg hSm fun _ _ ↦ sq_nonneg _
    have hexp : (fun x ↦ (g x - a) ^ 2) =
        fun x ↦ ((g x) ^ 2 - 2 * a * g x) + a ^ 2 := funext fun x ↦ by ring
    have hint_diff : IntegrableOn (fun x ↦ (g x) ^ 2 - 2 * a * g x) S volume :=
      hg_sq.sub (hg.const_mul (2 * a))
    have hint_const : IntegrableOn (fun _ : Fin d → ℝ ↦ a ^ 2) S volume :=
      integrableOn_const hStop
    rw [hexp, integral_add hint_diff hint_const, integral_sub hg_sq (hg.const_mul (2 * a)),
      integral_const_mul, setIntegral_const, smul_eq_mul, ← hmul_avg] at hnonneg
    linarith

private def dyadicSubcubeIndices (K : ℤ) (M : Fin d → ℤ) : ℕ → Finset (Fin d → ℤ)
  | 0 => {M}
  | n + 1 =>
      (dyadicSubcubeIndices K M n).biUnion fun m ↦
        Finset.univ.image fun ε : Fin d → Bool ↦ fun i ↦ 2 * m i + if ε i then 1 else 0

private lemma childPos_injective (m : Fin d → ℤ) :
    Function.Injective (fun ε : Fin d → Bool ↦ fun i ↦ 2 * m i + if ε i then 1 else 0) := by
  intro ε₁ ε₂ h
  ext i
  have hi := congrFun h i
  cases h1 : ε₁ i <;> cases h2 : ε₂ i <;> simp [h1, h2] at hi ⊢

private lemma childPos_disjoint {m₁ m₂ : Fin d → ℤ} (hne : m₁ ≠ m₂) :
    Disjoint
      (Finset.univ.image fun ε : Fin d → Bool ↦ fun i ↦ 2 * m₁ i + if ε i then 1 else 0)
      (Finset.univ.image fun ε : Fin d → Bool ↦ fun i ↦ 2 * m₂ i + if ε i then 1 else 0) := by
  rw [Finset.disjoint_left]
  rintro p hp₁ hp₂
  obtain ⟨ε₁, -, rfl⟩ := Finset.mem_image.mp hp₁
  obtain ⟨ε₂, -, h₂⟩ := Finset.mem_image.mp hp₂
  apply hne
  ext i
  have hi := congrFun h₂ i
  cases h1 : ε₁ i <;> cases h2 : ε₂ i <;> simp [h1, h2] at hi <;> omega

private lemma mem_dyadicSubcubeIndices_iff (K : ℤ) (M : Fin d → ℤ) :
    ∀ (n : ℕ) {m : Fin d → ℤ},
      m ∈ dyadicSubcubeIndices K M n ↔
        TauCeti.dyadicCube (K - (n : ℤ)) m ⊆ TauCeti.dyadicCube K M
  | 0, m => by
      simp only [dyadicSubcubeIndices, Finset.mem_singleton, Nat.cast_zero, sub_zero]
      refine ⟨fun h ↦ h ▸ Subset.rfl, fun h ↦ ?_⟩
      by_contra hne
      obtain ⟨x, hx⟩ := TauCeti.dyadicCube_nonempty K m
      exact Set.disjoint_left.mp (TauCeti.disjoint_dyadicCube.mpr hne) hx (h hx)
  | n + 1, m => by
      simp only [dyadicSubcubeIndices, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
        true_and]
      have hk : K - ((n + 1 : ℕ) : ℤ) = (K - (n : ℤ)) - 1 := by push_cast; ring
      rw [hk]
      constructor
      · rintro ⟨m', hm', ε, rfl⟩
        have hchild : TauCeti.dyadicCube ((K - (n : ℤ)) - 1)
            (fun i ↦ 2 * m' i + if ε i then 1 else 0) ⊆ TauCeti.dyadicCube (K - (n : ℤ)) m' := by
          rw [← dyadicChildCube_def]
          exact iUnion_dyadicChildCube (K - (n : ℤ)) m' ▸ Set.subset_iUnion _ ε
        exact hchild.trans ((mem_dyadicSubcubeIndices_iff K M n).mp hm')
      · intro hsub
        obtain ⟨x, hx⟩ := TauCeti.dyadicCube_nonempty ((K - (n : ℤ)) - 1) m
        set m' := TauCeti.dyadicIndex (K - (n : ℤ)) x
        have hsub' : TauCeti.dyadicCube ((K - (n : ℤ)) - 1) m ⊆
            TauCeti.dyadicCube (K - (n : ℤ)) m' :=
          TauCeti.dyadicCube_subset_dyadicCube (by omega) hx
        have hm'sub : TauCeti.dyadicCube (K - (n : ℤ)) m' ⊆ TauCeti.dyadicCube K M :=
          (TauCeti.dyadicCube_subset_or_disjoint (by omega) m' M).resolve_right fun hd ↦
            Set.disjoint_left.mp hd (TauCeti.mem_dyadicCube_dyadicIndex _ x) (hsub hx)
        obtain ⟨ε, hxε⟩ := Set.mem_iUnion.mp
          (iUnion_dyadicChildCube (K - (n : ℤ)) m' ▸ hsub' hx)
        have hm_eq : (fun i ↦ 2 * m' i + if ε i then 1 else 0) = m := by
          by_contra hne
          rw [dyadicChildCube_def] at hxε
          exact Set.disjoint_left.mp (TauCeti.disjoint_dyadicCube.mpr hne) hxε hx
        exact ⟨m', (mem_dyadicSubcubeIndices_iff K M n).mpr hm'sub, ε, hm_eq⟩

private lemma biUnion_dyadicSubcubeIndices (K : ℤ) (M : Fin d → ℤ) :
    ∀ n : ℕ,
      (⋃ m ∈ dyadicSubcubeIndices K M n, TauCeti.dyadicCube (K - (n : ℤ)) m) =
        TauCeti.dyadicCube K M
  | 0 => by simp [dyadicSubcubeIndices]
  | n + 1 => by
      ext x
      simp only [Set.mem_iUnion, exists_prop, mem_dyadicSubcubeIndices_iff]
      refine ⟨fun ⟨_, hsub, hx⟩ ↦ hsub hx, fun hx ↦ ?_⟩
      refine ⟨TauCeti.dyadicIndex (K - ((n + 1 : ℕ) : ℤ)) x, ?_,
        TauCeti.mem_dyadicCube_dyadicIndex _ x⟩
      have hxK : TauCeti.dyadicIndex K x = M := TauCeti.mem_dyadicCube.mp hx
      rw [← hxK]
      exact TauCeti.dyadicCube_subset_dyadicCube (by omega)
        (TauCeti.mem_dyadicCube_dyadicIndex _ x)

private lemma sum_integral_sq_dyadicDiff_range_eq (K : ℤ) (M : Fin d → ℤ) {g : (Fin d → ℝ) → ℝ}
    (hg : IntegrableOn g (TauCeti.dyadicCube K M) volume) (n : ℕ) :
    (∑ j ∈ Finset.range n,
      ∑ m ∈ dyadicSubcubeIndices K M j,
        ∫ x in TauCeti.dyadicCube (K - (j : ℤ)) m,
          (dyadicDiff (K - (j : ℤ)) m g x) ^ 2 ∂volume) =
      (∑ m ∈ dyadicSubcubeIndices K M n,
        volume.real (TauCeti.dyadicCube (K - (n : ℤ)) m) *
          (⨍ y in TauCeti.dyadicCube (K - (n : ℤ)) m, g y ∂volume) ^ 2) -
        volume.real (TauCeti.dyadicCube K M) *
          (⨍ y in TauCeti.dyadicCube K M, g y ∂volume) ^ 2 := by
  induction n with
  | zero =>
      simp [dyadicSubcubeIndices]
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have hstep :
          (∑ m ∈ dyadicSubcubeIndices K M n,
            ∫ x in TauCeti.dyadicCube (K - (n : ℤ)) m,
              (dyadicDiff (K - (n : ℤ)) m g x) ^ 2 ∂volume) =
          (∑ m ∈ dyadicSubcubeIndices K M (n + 1),
            volume.real (TauCeti.dyadicCube (K - ((n + 1 : ℕ) : ℤ)) m) *
              (⨍ y in TauCeti.dyadicCube (K - ((n + 1 : ℕ) : ℤ)) m, g y ∂volume) ^ 2) -
          (∑ m ∈ dyadicSubcubeIndices K M n,
            volume.real (TauCeti.dyadicCube (K - (n : ℤ)) m) *
              (⨍ y in TauCeti.dyadicCube (K - (n : ℤ)) m, g y ∂volume) ^ 2) := by
        have hterm : ∀ m ∈ dyadicSubcubeIndices K M n,
            ∫ x in TauCeti.dyadicCube (K - (n : ℤ)) m,
              (dyadicDiff (K - (n : ℤ)) m g x) ^ 2 ∂volume =
            (∑ ε : Fin d → Bool,
              volume.real (dyadicChildCube (K - (n : ℤ)) m ε) *
                (⨍ y in dyadicChildCube (K - (n : ℤ)) m ε, g y ∂volume) ^ 2) -
            volume.real (TauCeti.dyadicCube (K - (n : ℤ)) m) *
              (⨍ y in TauCeti.dyadicCube (K - (n : ℤ)) m, g y ∂volume) ^ 2 := fun m hm ↦
          setIntegral_sq_dyadicDiff_eq (hg.mono_set ((mem_dyadicSubcubeIndices_iff K M n).mp hm))
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
        congr 1
        have hk : K - ((n + 1 : ℕ) : ℤ) = (K - (n : ℤ)) - 1 := by push_cast; ring
        rw [dyadicSubcubeIndices, Finset.sum_biUnion fun m₁ _ m₂ _ hne ↦ childPos_disjoint hne]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_image fun _ _ _ _ h ↦ childPos_injective m h]
        refine Finset.sum_congr rfl fun ε _ ↦ ?_
        rw [hk, ← dyadicChildCube_def]
      linarith

private lemma sum_lintegral_sq_dyadicDiff_subset_cube_le (K : ℤ) (M : Fin d → ℤ)
    {g : (Fin d → ℝ) → ℝ} (hg : IntegrableOn g (TauCeti.dyadicCube K M) volume)
    (hg_sq : IntegrableOn (fun x ↦ (g x) ^ 2) (TauCeti.dyadicCube K M) volume)
    (S : Finset (ℤ × (Fin d → ℤ)))
    (hS : ∀ p ∈ S, p.1 ≤ K ∧ TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube K M) :
    (∑ p ∈ S, ∫⁻ x, ENNReal.ofReal ((dyadicDiff p.1 p.2 g x) ^ 2) ∂volume) ≤
      ENNReal.ofReal (∫ x in TauCeti.dyadicCube K M, (g x) ^ 2 ∂volume) := by
  classical
  let N : ℕ := S.sup fun p ↦ (K - p.1).toNat
  let T : Finset (ℤ × (Fin d → ℤ)) :=
    (Finset.range (N + 1)).biUnion fun j ↦
      (dyadicSubcubeIndices K M j).image fun m ↦ (K - (j : ℤ), m)
  have hST : S ⊆ T := by
    intro p hp
    obtain ⟨hle, hsub⟩ := hS p hp
    let j : ℕ := (K - p.1).toNat
    have hj_le : j ≤ N := Finset.le_sup (f := fun q : ℤ × (Fin d → ℤ) ↦ (K - q.1).toNat) hp
    have hp1 : K - (j : ℤ) = p.1 := by omega
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le), Finset.mem_image.mpr ?_⟩
    refine ⟨p.2, (mem_dyadicSubcubeIndices_iff K M j).mpr (hp1.symm ▸ hsub), Prod.ext hp1 rfl⟩
  calc (∑ p ∈ S, ∫⁻ x, ENNReal.ofReal ((dyadicDiff p.1 p.2 g x) ^ 2) ∂volume)
      ≤ ∑ p ∈ T, ∫⁻ x, ENNReal.ofReal ((dyadicDiff p.1 p.2 g x) ^ 2) ∂volume :=
        Finset.sum_le_sum_of_subset_of_nonneg hST fun _ _ _ ↦ zero_le
    _ = ∑ j ∈ Finset.range (N + 1), ∑ m ∈ dyadicSubcubeIndices K M j,
          ENNReal.ofReal
            (∫ x in TauCeti.dyadicCube (K - (j : ℤ)) m,
              (dyadicDiff (K - (j : ℤ)) m g x) ^ 2 ∂volume) := by
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_image fun _ _ _ _ h ↦ congrArg Prod.snd h]
          exact Finset.sum_congr rfl fun m _ ↦
            lintegral_sq_dyadicDiff_eq_setLIntegral (K - (j : ℤ)) m g
        · intro j₁ _ j₂ _ hne
          refine Finset.disjoint_left.mpr ?_
          rintro _ hp₁ hp₂
          obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hp₁
          obtain ⟨_, -, h₂⟩ := Finset.mem_image.mp hp₂
          have hk := congrArg Prod.fst h₂
          exact hne (by omega)
    _ = ENNReal.ofReal
          (∑ j ∈ Finset.range (N + 1), ∑ m ∈ dyadicSubcubeIndices K M j,
            ∫ x in TauCeti.dyadicCube (K - (j : ℤ)) m,
              (dyadicDiff (K - (j : ℤ)) m g x) ^ 2 ∂volume) := by
        have hnn (j : ℕ) (m : Fin d → ℤ) :
            0 ≤ ∫ x in TauCeti.dyadicCube (K - (j : ℤ)) m,
              (dyadicDiff (K - (j : ℤ)) m g x) ^ 2 ∂volume :=
          setIntegral_nonneg (TauCeti.measurableSet_dyadicCube _ _) fun _ _ ↦ sq_nonneg _
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ Finset.sum_nonneg fun m _ ↦ hnn j m]
        exact Finset.sum_congr rfl fun j _ ↦
          (ENNReal.ofReal_sum_of_nonneg fun m _ ↦ hnn j m).symm
    _ ≤ ENNReal.ofReal (∫ x in TauCeti.dyadicCube K M, (g x) ^ 2 ∂volume) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [sum_integral_sq_dyadicDiff_range_eq K M hg (N + 1)]
        have hnonneg_base :
            0 ≤ volume.real (TauCeti.dyadicCube K M) *
              (⨍ y in TauCeti.dyadicCube K M, g y ∂volume) ^ 2 :=
          mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
        have hcs :
            (∑ m ∈ dyadicSubcubeIndices K M (N + 1),
              volume.real (TauCeti.dyadicCube (K - ((N + 1 : ℕ) : ℤ)) m) *
                (⨍ y in TauCeti.dyadicCube (K - ((N + 1 : ℕ) : ℤ)) m, g y ∂volume) ^ 2) ≤
              ∫ x in TauCeti.dyadicCube K M, (g x) ^ 2 ∂volume := by
          have hbiU := biUnion_dyadicSubcubeIndices K M (N + 1)
          conv_rhs => rw [← hbiU]
          rw [integral_biUnion_finset (dyadicSubcubeIndices K M (N + 1))
            (fun m _ ↦ TauCeti.measurableSet_dyadicCube _ _)
            (fun m₁ _ m₂ _ hne ↦ TauCeti.disjoint_dyadicCube.mpr hne)
            (fun m hm ↦ hg_sq.mono_set ((mem_dyadicSubcubeIndices_iff K M (N + 1)).mp hm))]
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hsub := (mem_dyadicSubcubeIndices_iff K M (N + 1)).mp hm
          exact mul_sq_setAverage_le_setIntegral_sq (TauCeti.measurableSet_dyadicCube _ _)
            (TauCeti.volume_dyadicCube_ne_top _ _) (hg.mono_set hsub) (hg_sq.mono_set hsub)
        linarith

private lemma dyadicDiff_indicator_eq_of_subset {k : ℤ} {m : Fin d → ℤ} {Q₀ : Set (Fin d → ℝ)}
    (hsub : TauCeti.dyadicCube k m ⊆ Q₀) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    dyadicDiff k m (Q₀.indicator f) x = dyadicDiff k m f x := by
  have hint_eq (S : Set (Fin d → ℝ)) (hS : S ⊆ Q₀) (hSm : MeasurableSet S) :
      (⨍ y in S, Q₀.indicator f y ∂volume) = ⨍ y in S, f y ∂volume := by
    rw [setAverage_eq, setAverage_eq]
    congr 1
    exact setIntegral_congr_fun hSm fun y hy ↦ Set.indicator_of_mem (hS hy) f
  rw [dyadicDiff_def, dyadicDiff_def, hint_eq _ hsub (TauCeti.measurableSet_dyadicCube k m)]
  congr 1
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  have hchild : dyadicChildCube k m ε ⊆ Q₀ :=
    (iUnion_dyadicChildCube k m ▸ Set.subset_iUnion _ ε).trans hsub
  have hmeas : MeasurableSet (dyadicChildCube k m ε) := by
    rw [dyadicChildCube_def]; exact TauCeti.measurableSet_dyadicCube _ _
  rw [hint_eq _ hchild hmeas]

/-- Unweighted $L^2$ Bessel inequality for the dyadic square function on any measurable domain
$Q_0 \subseteq \mathbb{R}^d$: for every $f$ a.e. strongly measurable on $Q_0$,
$\int_{Q_0} (\widetilde{S}_{Q_0} f)^2 \, dx \le \int_{Q_0} f^2 \, dx$ in $[0, \infty]$. -/
theorem lintegral_sq_eDyadicSquareFunction_le {Q₀ : Set (Fin d → ℝ)} (hQ₀ : MeasurableSet Q₀)
    {f : (Fin d → ℝ) → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict Q₀)) :
    (∫⁻ x in Q₀, (eDyadicSquareFunction Q₀ f x) ^ (2 : ℝ) ∂volume) ≤
      ∫⁻ x in Q₀, ENNReal.ofReal ((f x) ^ 2) ∂volume := by
  classical
  rcases eq_top_or_lt_top (∫⁻ x in Q₀, ENNReal.ofReal ((f x) ^ 2) ∂volume) with htop | hlt
  · rw [htop]; exact le_top
  let g : (Fin d → ℝ) → ℝ := Q₀.indicator f
  have hg_meas : AEStronglyMeasurable g volume :=
    (aestronglyMeasurable_indicator_iff hQ₀).mpr hf_meas
  have hlin_g : ∫⁻ x, ENNReal.ofReal ((g x) ^ 2) ∂volume =
      ∫⁻ x in Q₀, ENNReal.ofReal ((f x) ^ 2) ∂volume := by
    have hind_sq : (fun x ↦ ENNReal.ofReal ((g x) ^ 2)) =
        Q₀.indicator (fun x ↦ ENNReal.ofReal ((f x) ^ 2)) := funext fun x ↦ by
      by_cases hx : x ∈ Q₀ <;> simp [g, hx]
    rw [hind_sq, lintegral_indicator hQ₀]
  have hg_sq_int : Integrable (fun x ↦ (g x) ^ 2) volume := by
    refine ⟨hg_meas.pow 2, ?_⟩
    rw [hasFiniteIntegral_def]
    have heq : (fun x ↦ ‖(g x) ^ 2‖ₑ) = fun x ↦ ENNReal.ofReal ((g x) ^ 2) := funext fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    rw [heq, hlin_g]
    exact hlt
  have hg_cube_int (k : ℤ) (m : Fin d → ℤ) :
       IntegrableOn g (TauCeti.dyadicCube k m) volume := by
    refine ⟨hg_meas.restrict, ?_⟩
    rw [hasFiniteIntegral_def]
    have hbound : ∀ x : Fin d → ℝ, ‖g x‖ₑ ≤ ENNReal.ofReal ((g x) ^ 2 + 1) := fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [sq_abs (g x), abs_nonneg (g x)]
    refine (lintegral_mono hbound).trans_lt ?_
    have hint1 : IntegrableOn (fun x ↦ (g x) ^ 2 + 1) (TauCeti.dyadicCube k m) volume :=
      hg_sq_int.integrableOn.add (integrableOn_const (TauCeti.volume_dyadicCube_ne_top k m))
    have heq1 : (fun x ↦ ENNReal.ofReal ((g x) ^ 2 + 1)) =
        fun x ↦ ‖(g x) ^ 2 + 1‖ₑ := funext fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
    rw [heq1]
    exact hint1.2
  let term : (ℤ × (Fin d → ℤ)) → (Fin d → ℝ) → ℝ≥0∞ := fun p x ↦
    if TauCeti.dyadicCube p.1 p.2 ⊆ Q₀ then ENNReal.ofReal ((dyadicDiff p.1 p.2 f x) ^ 2) else 0
  have hmeas_term (p : ℤ × (Fin d → ℤ)) : Measurable (term p) := by
    dsimp [term]
    split_ifs
    · exact ENNReal.measurable_ofReal.comp ((measurable_dyadicDiff p.1 p.2 f).pow_const 2)
    · exact measurable_const
  have hsq_eq : ∀ x : Fin d → ℝ, (eDyadicSquareFunction Q₀ f x) ^ (2 : ℝ) = ∑' p, term p x :=
    fun x ↦ by
      rw [eDyadicSquareFunction_def, ← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero,
        ENNReal.rpow_one]
  calc (∫⁻ x in Q₀, (eDyadicSquareFunction Q₀ f x) ^ (2 : ℝ) ∂volume)
      ≤ ∫⁻ x, (eDyadicSquareFunction Q₀ f x) ^ (2 : ℝ) ∂volume :=
        setLIntegral_le_lintegral Q₀ _
    _ = ∑' p, ∫⁻ x, term p x ∂volume := by
        simp_rw [hsq_eq]
        exact lintegral_tsum fun p ↦ (hmeas_term p).aemeasurable
    _ = ⨆ S : Finset (ℤ × (Fin d → ℤ)), ∑ p ∈ S, ∫⁻ x, term p x ∂volume :=
        tsum_eq_iSup_sum
    _ ≤ ∫⁻ x in Q₀, ENNReal.ofReal ((f x) ^ 2) ∂volume := by
        refine iSup_le fun S ↦ ?_
        let S' : Finset (ℤ × (Fin d → ℤ)) := S.filter fun p ↦ TauCeti.dyadicCube p.1 p.2 ⊆ Q₀
        have hsum_eq : (∑ p ∈ S, ∫⁻ x, term p x ∂volume) =
            ∑ p ∈ S', ∫⁻ x, ENNReal.ofReal ((dyadicDiff p.1 p.2 g x) ^ 2) ∂volume := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          dsimp [term]
          split_ifs with hsub
          · refine lintegral_congr fun x ↦ ?_
            rw [dyadicDiff_indicator_eq_of_subset hsub]
          · simp
        rw [hsum_eq]
        rcases S'.eq_empty_or_nonempty with h_emp | hne
        · rw [h_emp]; simp
        let K : ℤ := S'.sup' hne Prod.fst
        let Mset : Finset (Fin d → ℤ) :=
          S'.image fun p ↦
            TauCeti.dyadicIndex K (fun i ↦ (p.2 i : ℝ) * (2 : ℝ) ^ p.1)
        have hpart : ∀ p ∈ S', ∃ M ∈ Mset, TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube K M := by
          intro p hp
          have hle : p.1 ≤ K := Finset.le_sup' Prod.fst hp
          let x₀ : Fin d → ℝ := fun i ↦ (p.2 i : ℝ) * (2 : ℝ) ^ p.1
          have hx₀ : x₀ ∈ TauCeti.dyadicCube p.1 p.2 := by
            rw [TauCeti.mem_dyadicCube]; ext i
            rw [TauCeti.dyadicIndex_apply, mul_div_cancel_right₀ _ (zpow_ne_zero p.1 two_ne_zero),
              Int.floor_intCast]
          refine ⟨TauCeti.dyadicIndex K x₀, Finset.mem_image_of_mem _ hp,
            TauCeti.dyadicCube_subset_dyadicCube hle hx₀⟩
        have hbiU_S' : S' = Mset.biUnion fun M ↦
            S'.filter fun p ↦ TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube K M := by
          ext p; simp only [Finset.mem_biUnion, Finset.mem_filter]
          refine ⟨fun hp ↦ let ⟨M, hM, hsub⟩ := hpart p hp; ⟨M, hM, hp, hsub⟩,
            fun ⟨_, _, hp, _⟩ ↦ hp⟩
        have hdisj_S' : (Mset : Set (Fin d → ℤ)).PairwiseDisjoint fun M ↦
            S'.filter fun p ↦ TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube K M := by
          intro M₁ _ M₂ _ hne
          refine Finset.disjoint_left.mpr ?_
          intro p hp₁ hp₂
          have hsub₁ := (Finset.mem_filter.mp hp₁).2
          have hsub₂ := (Finset.mem_filter.mp hp₂).2
          obtain ⟨x, hx⟩ := TauCeti.dyadicCube_nonempty p.1 p.2
          exact Set.disjoint_left.mp (TauCeti.disjoint_dyadicCube.mpr hne) (hsub₁ hx) (hsub₂ hx)
        rw [hbiU_S', Finset.sum_biUnion hdisj_S']
        calc (∑ M ∈ Mset, ∑ p ∈ S'.filter
              (fun p ↦ TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube K M),
              ∫⁻ x, ENNReal.ofReal ((dyadicDiff p.1 p.2 g x) ^ 2) ∂volume)
            ≤ ∑ M ∈ Mset, ENNReal.ofReal (∫ x in TauCeti.dyadicCube K M, (g x) ^ 2 ∂volume) := by
              refine Finset.sum_le_sum fun M _ ↦
                sum_lintegral_sq_dyadicDiff_subset_cube_le K M (hg_cube_int K M)
                  hg_sq_int.integrableOn _ fun p hp ↦ ?_
              obtain ⟨hpS', hsub⟩ := Finset.mem_filter.mp hp
              exact ⟨Finset.le_sup' Prod.fst hpS', hsub⟩
          _ = ∑ M ∈ Mset, ∫⁻ x in TauCeti.dyadicCube K M, ENNReal.ofReal ((g x) ^ 2) ∂volume := by
              refine Finset.sum_congr rfl fun M _ ↦ ?_
              exact ofReal_integral_eq_lintegral_ofReal hg_sq_int.integrableOn
                (.of_forall fun _ ↦ sq_nonneg _)
          _ = ∫⁻ x in (⋃ M ∈ Mset, TauCeti.dyadicCube K M),
                ENNReal.ofReal ((g x) ^ 2) ∂volume := by
              rw [lintegral_biUnion_finset
                (fun M₁ _ M₂ _ hne ↦ TauCeti.disjoint_dyadicCube.mpr hne)
                (fun M _ ↦ TauCeti.measurableSet_dyadicCube K M)]
          _ ≤ ∫⁻ x, ENNReal.ofReal ((g x) ^ 2) ∂volume := setLIntegral_le_lintegral _ _
          _ = ∫⁻ x in Q₀, ENNReal.ofReal ((f x) ^ 2) ∂volume := hlin_g

/-- Unweighted $L^2$ Bessel inequality in `eWeightedLpNorm` form ($p = 2$, $w = \sigma = 1$): for
every measurable $Q_0 \subseteq \mathbb{R}^d$ and $f$ a.e. strongly measurable on $Q_0$,
$\|S_{Q_0} f\|_{L^2(Q_0, 1)}^{\mathrm{e}} \le \|f\|_{L^2(Q_0, 1)}^{\mathrm{e}}$. -/
theorem eWeightedLpNorm_dyadicSquareFunction_two_const_one_le {Q₀ : Set (Fin d → ℝ)}
    (hQ₀ : MeasurableSet Q₀) {f : (Fin d → ℝ) → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict Q₀)) :
    eWeightedLpNorm volume Q₀ (fun _ ↦ 1) 2 (dyadicSquareFunction Q₀ f) ≤
      eWeightedLpNorm volume Q₀ (fun _ ↦ 1) 2 f := by
  refine (eWeightedLpNorm_dyadicSquareFunction_le_lintegral (fun _ ↦ 1) f two_pos).trans ?_
  rw [eWeightedLpNorm_apply]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  have h1 : ∀ x : Fin d → ℝ,
      (eDyadicSquareFunction Q₀ f x) ^ (2 : ℝ) * ENNReal.ofReal 1 =
        (eDyadicSquareFunction Q₀ f x) ^ (2 : ℝ) := fun x ↦ by simp
  have h2 : ∀ x : Fin d → ℝ,
      ENNReal.ofReal ((f x) ^ 2) = ENNReal.ofReal (|f x| ^ (2 : ℝ)) * ENNReal.ofReal 1 :=
    fun x ↦ by simp [sq_abs]
  simp_rw [h1, ← h2]
  exact lintegral_sq_eDyadicSquareFunction_le hQ₀ hf_meas

end OrthogonalityAndBessel

/-! ### 3. Endpoint $p = 1$ Counterexample and Constant-Positivity Sharpness -/

section EndpointSharpness

variable {d : ℕ}

private lemma unitCube_eq_dyadicCube_zero :
    unitCube d = TauCeti.dyadicCube 0 0 := by
  ext x
  simp [unitCube_def, TauCeti.dyadicCube_eq_pi]

private lemma dyadicCube_zero_mono {k₁ k₂ : ℤ} (hle : k₁ ≤ k₂) :
    TauCeti.dyadicCube k₁ (0 : Fin d → ℤ) ⊆ TauCeti.dyadicCube k₂ (0 : Fin d → ℤ) := by
  intro x hx
  rw [TauCeti.dyadicCube_eq_pi] at hx ⊢
  intro i hi
  obtain ⟨h0, h1⟩ := hx i hi
  simp only [Pi.zero_apply, Int.cast_zero, zero_mul, zero_add, one_mul] at h0 h1 ⊢
  exact ⟨h0, h1.trans_le (zpow_le_zpow_right₀ one_le_two hle)⟩

private lemma setIntegral_indicator_unitCube_dyadicCube_zero {k : ℤ} (hk : 0 ≤ k) :
    ∫ y in TauCeti.dyadicCube k (0 : Fin d → ℤ),
      (unitCube d).indicator (fun _ ↦ (1 : ℝ)) y ∂volume = 1 := by
  have hsub : unitCube d ⊆ TauCeti.dyadicCube k (0 : Fin d → ℤ) := by
    rw [unitCube_eq_dyadicCube_zero]
    exact dyadicCube_zero_mono hk
  rw [setIntegral_indicator (measurableSet_unitCube d), Set.inter_eq_right.mpr hsub,
    setIntegral_const, smul_eq_mul, mul_one, volume_real_unitCube]

private lemma dyadicChildCube_zero_false (k : ℤ) :
    dyadicChildCube (k + 1) (0 : Fin d → ℤ) (fun _ ↦ false) = TauCeti.dyadicCube k 0 := by
  have hk : k + 1 - 1 = k := by ring
  have hm : (fun i : Fin d ↦ 2 * (0 : Fin d → ℤ) i + if false then 1 else 0) = 0 := by ext i; simp
  rw [dyadicChildCube_def, hk, hm]

/-- Endpoint $p = 1$ divergence (`\label{prop:dyadic-sf-p1-counterexample}`): in every positive
dimension $d \ge 1$, the indicator $f = \mathbf{1}_{[0, 1)^d} \in L^1(\mathbb{R}^d)$ satisfies
$\int_{\mathbb{R}^d} \widetilde{S}_{\mathbb{R}^d} f(x)\,dx = \infty$. -/
theorem lintegral_eDyadicSquareFunction_indicator_unitCube_eq_top [NeZero d] :
    (∫⁻ x, eDyadicSquareFunction Set.univ ((unitCube d).indicator fun _ ↦ (1 : ℝ)) x ∂volume) =
      ⊤ := by
  set f : (Fin d → ℝ) → ℝ := (unitCube d).indicator fun _ ↦ (1 : ℝ)
  let shell : ℕ → Set (Fin d → ℝ) := fun n ↦
    TauCeti.dyadicCube ((n : ℤ) + 1) 0 \ TauCeti.dyadicCube (n : ℤ) 0
  have hshell_meas (n : ℕ) : MeasurableSet (shell n) :=
    (TauCeti.measurableSet_dyadicCube _ _).diff (TauCeti.measurableSet_dyadicCube _ _)
  have hshell_disj : Pairwise fun m n : ℕ ↦ Disjoint (shell m) (shell n) := by
    intro m n hmn
    wlog hlt : m < n generalizing m n
    · exact (this hmn.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) hmn.symm)).symm
    refine Set.disjoint_left.mpr fun x hxm hxn ↦ hxn.2 ?_
    exact dyadicCube_zero_mono (by omega) hxm.1
  let c : ℝ≥0∞ := ENNReal.ofReal (((2 : ℝ) ^ d - 1) / (2 : ℝ) ^ d)
  have hc_pos : 0 < c := by
    refine ENNReal.ofReal_pos.mpr (div_pos ?_ (by positivity))
    have h2d : (1 : ℝ) < (2 : ℝ) ^ d := one_lt_pow₀ one_lt_two (NeZero.ne d)
    linarith
  have hshell_lb (n : ℕ) :
      c ≤ ∫⁻ x in shell n, eDyadicSquareFunction Set.univ f x ∂volume := by
    let r : ℝ := (((2 : ℝ) ^ (((n : ℤ) + 1))) ^ d)⁻¹
    have hr_pos : 0 < r := by positivity
    have hpt : ∀ x ∈ shell n, ENNReal.ofReal r ≤ eDyadicSquareFunction Set.univ f x := by
      intro x ⟨hx_in, hx_out⟩
      obtain ⟨ε, hxε⟩ := Set.mem_iUnion.mp (iUnion_dyadicChildCube ((n : ℤ) + 1) 0 ▸ hx_in)
      have hε_ne : ε ≠ fun _ ↦ false := by
        intro hfalse
        apply hx_out
        rw [hfalse, dyadicChildCube_zero_false] at hxε
        exact hxε
      have hchild_disj : Disjoint (dyadicChildCube ((n : ℤ) + 1) 0 ε) (unitCube d) := by
        have hd0 : Disjoint (dyadicChildCube ((n : ℤ) + 1) 0 ε)
            (dyadicChildCube ((n : ℤ) + 1) 0 (fun _ ↦ false)) :=
          pairwise_disjoint_dyadicChildCube ((n : ℤ) + 1) (0 : Fin d → ℤ) hε_ne
        rw [dyadicChildCube_zero_false] at hd0
        exact hd0.mono_right (unitCube_eq_dyadicCube_zero (d := d) ▸
          dyadicCube_zero_mono (Nat.cast_nonneg n))
      have havg_child : ⨍ y in dyadicChildCube ((n : ℤ) + 1) 0 ε, f y ∂volume = 0 := by
        rw [setAverage_eq]
        have hint0 : ∫ y in dyadicChildCube ((n : ℤ) + 1) 0 ε, f y ∂volume = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
          exact Set.indicator_of_notMem (Set.disjoint_left.mp hchild_disj hy) _
        rw [hint0, smul_zero]
      have havg_parent : ⨍ y in TauCeti.dyadicCube ((n : ℤ) + 1) 0, f y ∂volume = r := by
        rw [setAverage_eq, setIntegral_indicator_unitCube_dyadicCube_zero (by positivity),
          smul_eq_mul, mul_one, measureReal_def, TauCeti.volume_dyadicCube, Fintype.card_fin,
          ENNReal.toReal_ofReal (by positivity)]
      have hdiff : (dyadicDiff ((n : ℤ) + 1) 0 f x) ^ 2 = r ^ 2 := by
        rw [dyadicDiff_of_mem_child hxε, havg_child, havg_parent, zero_sub, neg_sq]
      have hle_tsum :
          ENNReal.ofReal (r ^ 2) ≤ (eDyadicSquareFunction Set.univ f x) ^ (2 : ℝ) := by
        classical
        rw [eDyadicSquareFunction_def, ← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero,
          ENNReal.rpow_one]
        let g_term : ℤ × (Fin d → ℤ) → ℝ≥0∞ := fun p ↦
          if TauCeti.dyadicCube p.1 p.2 ⊆ Set.univ then
            ENNReal.ofReal ((dyadicDiff p.1 p.2 f x) ^ 2) else 0
        have hterm_eq : ENNReal.ofReal (r ^ 2) = g_term ((n : ℤ) + 1, 0) := by
          simp [g_term, hdiff]
        rw [hterm_eq]
        exact le_tsum g_term ((n : ℤ) + 1, 0)
      have hle_half := ENNReal.rpow_le_rpow hle_tsum (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg (sq_nonneg r) (by norm_num),
        ← Real.sqrt_eq_rpow, Real.sqrt_sq hr_pos.le] at hle_half
      exact hle_half
    have hvol_shell : volume (shell n) =
        ENNReal.ofReal ((((2 : ℝ) ^ (n : ℤ)) ^ d) * ((2 : ℝ) ^ d - 1)) := by
      have hsub_n : TauCeti.dyadicCube (n : ℤ) (0 : Fin d → ℤ) ⊆
          TauCeti.dyadicCube ((n : ℤ) + 1) 0 := dyadicCube_zero_mono (by omega)
      rw [measure_sdiff hsub_n (TauCeti.measurableSet_dyadicCube _ _).nullMeasurableSet
        (TauCeti.volume_dyadicCube_ne_top _ _), TauCeti.volume_dyadicCube,
        TauCeti.volume_dyadicCube, Fintype.card_fin,
        ← ENNReal.ofReal_sub _ (by positivity)]
      congr 1
      rw [zpow_add_one₀ two_ne_zero, mul_pow]
      ring
    calc c
        = ENNReal.ofReal r * volume (shell n) := by
          dsimp [c]
          rw [hvol_shell, ← ENNReal.ofReal_mul hr_pos.le]
          congr 1
          dsimp [r]
          rw [zpow_add_one₀ two_ne_zero, mul_pow]
          have hpow_ne : ((2 : ℝ) ^ (n : ℤ)) ^ d ≠ 0 := by positivity
          have h2d_ne : (2 : ℝ) ^ d ≠ 0 := by positivity
          field_simp [hpow_ne, h2d_ne]
      _ = ∫⁻ _ in shell n, ENNReal.ofReal r ∂volume := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in shell n, eDyadicSquareFunction Set.univ f x ∂volume :=
          setLIntegral_mono (measurable_eDyadicSquareFunction Set.univ f) hpt
  have htop_le : (⊤ : ℝ≥0∞) ≤ ∫⁻ x, eDyadicSquareFunction Set.univ f x ∂volume := by
    calc (⊤ : ℝ≥0∞)
        = ∑' _ : ℕ, c := (ENNReal.tsum_const_eq_top_of_ne_zero hc_pos.ne').symm
      _ ≤ ∑' n : ℕ, ∫⁻ x in shell n, eDyadicSquareFunction Set.univ f x ∂volume :=
          tsum_le_tsum hshell_lb
      _ = ∫⁻ x in (⋃ n : ℕ, shell n), eDyadicSquareFunction Set.univ f x ∂volume :=
          (lintegral_iUnion hshell_meas hshell_disj _).symm
      _ ≤ ∫⁻ x, eDyadicSquareFunction Set.univ f x ∂volume :=
          setLIntegral_le_lintegral _ _
  exact top_unique htop_le

private lemma ae_eDyadicSquareFunction_indicator_unitCube_lt_top :
    ∀ᵐ x ∂volume,
      eDyadicSquareFunction Set.univ ((unitCube d).indicator fun _ ↦ (1 : ℝ)) x < ⊤ := by
  set f : (Fin d → ℝ) → ℝ := (unitCube d).indicator fun _ ↦ (1 : ℝ)
  have hbessel := lintegral_sq_eDyadicSquareFunction_le (d := d) MeasurableSet.univ (f := f)
    ((aestronglyMeasurable_const.indicator (measurableSet_unitCube d)).restrict)
  have hsq_fin : (∫⁻ x, (eDyadicSquareFunction Set.univ f x) ^ (2 : ℝ) ∂volume) < ⊤ := by
    rw [Measure.restrict_univ] at hbessel
    refine hbessel.trans_lt ?_
    have hind : (fun x : Fin d → ℝ ↦ ENNReal.ofReal ((f x) ^ 2)) =
        (unitCube d).indicator (fun _ ↦ (1 : ℝ≥0∞)) := funext fun x ↦ by
      by_cases hx : x ∈ unitCube d <;> simp [f, hx]
    rw [hind, lintegral_indicator (measurableSet_unitCube d), setLIntegral_const, one_mul,
      volume_unitCube]
    exact ENNReal.one_lt_top
  have hae_sq := ae_lt_top ((measurable_eDyadicSquareFunction Set.univ f).pow_const (2 : ℝ))
    hsq_fin.ne
  refine hae_sq.mono fun x hx ↦ ?_
  by_contra htop
  rw [eq_top_iff.mpr (le_of_not_gt htop), ENNReal.top_rpow_of_pos two_pos] at hx
  exact lt_irrefl ⊤ hx

/-- The indicator $f = \mathbf{1}_{[0, 1)^d}$ belongs to $L^p(\mathbb{R}^d, 1)$ for every
$p > 0$. -/
theorem memWeightedLp_indicator_unitCube_const_one (d : ℕ) {p : ℝ} (hp : 0 < p) :
    MemWeightedLp volume (Set.univ : Set (Fin d → ℝ)) (fun _ ↦ 1) p
      ((unitCube d).indicator fun _ ↦ (1 : ℝ)) := by
  refine ⟨(aestronglyMeasurable_const.indicator (measurableSet_unitCube d)).restrict, ?_⟩
  rw [eWeightedLpNorm_apply]
  have hind : (fun x : Fin d → ℝ ↦
      ENNReal.ofReal (|(unitCube d).indicator (fun _ ↦ (1 : ℝ)) x| ^ p) * ENNReal.ofReal 1) =
      (unitCube d).indicator (fun _ ↦ (1 : ℝ≥0∞)) := funext fun x ↦ by
    by_cases hx : x ∈ unitCube d
    · simp [hx]
    · simp [hx, Real.zero_rpow hp.ne']
  rw [Measure.restrict_univ, hind, lintegral_indicator (measurableSet_unitCube d),
    setLIntegral_const, one_mul, volume_unitCube, ENNReal.one_rpow]
  exact ENNReal.one_lt_top

/-- Endpoint $p = 1$ failure for the real-valued dyadic square function: in every positive
dimension $d \ge 1$, the indicator $f = \mathbf{1}_{[0, 1)^d} \in L^1(\mathbb{R}^d, 1)$ satisfies
$\|S_{\mathbb{R}^d} f\|_{L^1(\mathbb{R}^d, 1)}^{\mathrm{e}} = \infty$, so $S_{\mathbb{R}^d} f
\notin L^1(\mathbb{R}^d, 1)$. -/
theorem eWeightedLpNorm_dyadicSquareFunction_indicator_unitCube_one_eq_top [NeZero d] :
    eWeightedLpNorm volume (Set.univ : Set (Fin d → ℝ)) (fun _ ↦ 1) 1
      (dyadicSquareFunction Set.univ ((unitCube d).indicator fun _ ↦ (1 : ℝ))) = ⊤ := by
  set f : (Fin d → ℝ) → ℝ := (unitCube d).indicator fun _ ↦ (1 : ℝ)
  rw [eWeightedLpNorm_apply, Measure.restrict_univ, div_one, ENNReal.rpow_one]
  have hae_eq :
      (fun x ↦ ENNReal.ofReal (|dyadicSquareFunction Set.univ f x| ^ (1 : ℝ)) *
        ENNReal.ofReal 1) =ᵐ[volume]
      eDyadicSquareFunction Set.univ f := by
    filter_upwards [ae_eDyadicSquareFunction_indicator_unitCube_lt_top (d := d)] with x hx
    rw [ENNReal.ofReal_one, mul_one, Real.rpow_one,
      abs_of_nonneg (dyadicSquareFunction_nonneg _ _ _), dyadicSquareFunction_def,
      ENNReal.ofReal_toReal hx.ne]
  rw [lintegral_congr_ae hae_eq]
  exact lintegral_eDyadicSquareFunction_indicator_unitCube_eq_top

/-- Sharpness of constant positivity (`C > 0`): in every positive dimension $d \ge 1$ and for every
$p > 0$, no constant $C = 0$ can bound the dyadic square function of $f = \mathbf{1}_{[0, 1)^d}$ on
$\mathbb{R}^d$ with constant weights $w = \sigma = 1$. -/
theorem not_eWeightedLpNorm_dyadicSquareFunction_le_zero [NeZero d] {p : ℝ} (hp : 0 < p) :
    ¬ (eWeightedLpNorm volume (Set.univ : Set (Fin d → ℝ)) (fun _ ↦ 1) p
        (dyadicSquareFunction Set.univ ((unitCube d).indicator fun _ ↦ (1 : ℝ))) ≤ 0) := by
  set f : (Fin d → ℝ) → ℝ := (unitCube d).indicator fun _ ↦ (1 : ℝ)
  intro hle
  have hzero : eWeightedLpNorm volume (Set.univ : Set (Fin d → ℝ)) (fun _ ↦ 1) p
      (dyadicSquareFunction Set.univ f) = 0 := le_antisymm hle zero_le
  have hae0 := ae_eq_zero_of_eWeightedLpNorm_eq_zero hp
    (measurable_dyadicSquareFunction Set.univ f).aestronglyMeasurable
    aestronglyMeasurable_const (.of_forall fun _ ↦ one_pos) hzero
  rw [Measure.restrict_univ] at hae0
  have hae_e0 : eDyadicSquareFunction Set.univ f =ᵐ[volume] 0 := by
    filter_upwards [hae0, ae_eDyadicSquareFunction_indicator_unitCube_lt_top (d := d)]
      with x hx0 hxf
    rw [Pi.zero_apply, dyadicSquareFunction_def] at hx0
    exact (ENNReal.toReal_eq_zero_iff _).mp hx0 |>.resolve_right hxf.ne
  have hlin0 : (∫⁻ x, eDyadicSquareFunction Set.univ f x ∂volume) = 0 := by
    rw [lintegral_congr_ae hae_e0]; simp
  exact ENNReal.top_ne_zero
    (lintegral_eDyadicSquareFunction_indicator_unitCube_eq_top.symm.trans hlin0)

end EndpointSharpness

end MeasureTheory
