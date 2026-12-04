module

public import PaperLib.Dynamics.NilfactorGowers.MultiFreqDual
import PaperLib.Dynamics.NilfactorGowers.MultiFreqBand

/-!
# Layerwise Endpoint Bounds for Multi-Frequency Multipliers

This file proves the layerwise endpoint `L^{2r}` (`r ≥ 1`) and conjugate `L^{2r/(2r-1)}` (`r ≥ 2`)
Hilbert-valued multi-frequency multiplier bounds for an arbitrary `PrimeGrid` layer
`ps.P.powersetCard k`, together with the multi-frequency unit-cube measurability/decomposition API
used by `IonescuWainger.lean`.

## Main results

- `multiFreqMult_unitCube_props`, `discMult_multiFreqMult_biUnion`: unit-cube measurability,
  boundedness, and disjoint-union additivity of `discMult (multiFreqMult Θ m)`.
- `exists_layer_multiFreqMult_hilbert_even_le`: layerwise Hilbert-valued bound at every even
  exponent `p = 2r` (`r ≥ 1`).
- `exists_layer_multiFreqMult_hilbert_dual_le`: layerwise Hilbert-valued bound at every dual
  exponent `q = 2r / (2r - 1) ∈ (1, 2)` (`r ≥ 2`), obtained via `exists_layer_ortho_dual_le`,
  `tsum_prod_dual_blockFreqs_eq_avg_integral`, `contMult_adjoint_even_bound_of_dual`,
  `exists_layer_iwBump_cont_vec_bound`, and finite-box discrete duality on `ℤ^d`.
-/

open MeasureTheory Filter Set MeasureTheory.GaussSampling
open scoped ENNReal NNReal Topology BigOperators

namespace MeasureTheory.IonescuWainger

/-! ### 1. Elementary Helpers & Unit-Cube Multi-Frequency API -/

private lemma norm_exp_phase_layer {d : ℕ} (c : ℝ) (u v : Fin d → ℝ) :
    ‖Complex.exp ((c : ℂ) * Complex.I * ∑ i : Fin d, (u i : ℂ) * (v i : ℂ))‖ = 1 := by
  have hre : ((c : ℂ) * Complex.I * ∑ i : Fin d, (u i : ℂ) * (v i : ℂ)).re = 0 := by
    have hsum : (∑ i : Fin d, (u i : ℂ) * (v i : ℂ)) = ((∑ i : Fin d, u i * v i : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hsum, show (c : ℂ) * Complex.I * ((∑ i : Fin d, u i * v i : ℝ) : ℂ) =
      (((c * ∑ i : Fin d, u i * v i : ℝ) : ℂ) * Complex.I) by push_cast; ring]
    simp
  rw [Complex.norm_exp, hre, Real.exp_zero]

private lemma sq_norm_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (v : ι → ℂ) :
    ‖∑ a ∈ s, v a‖ ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, ‖v a‖ ^ 2 := by
  have h1 : ‖∑ a ∈ s, v a‖ ≤ ∑ a ∈ s, 1 * ‖v a‖ :=
    (norm_sum_le _ _).trans (by simp)
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt s (fun _ ↦ (1 : ℝ)) (fun a ↦ ‖v a‖)
  have h3 : ‖∑ a ∈ s, v a‖ ≤ Real.sqrt (s.card : ℝ) * Real.sqrt (∑ a ∈ s, ‖v a‖ ^ 2) := by
    refine h1.trans (h2.trans (le_of_eq ?_)); simp
  calc ‖∑ a ∈ s, v a‖ ^ 2
      ≤ (Real.sqrt (s.card : ℝ) * Real.sqrt (∑ a ∈ s, ‖v a‖ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h3 2
    _ = (s.card : ℝ) * ∑ a ∈ s, ‖v a‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

private lemma norm_radSign_layer (b : Bool) : ‖radSign b‖ = 1 := by
  have h := congrArg norm (radSign_sq b)
  rw [norm_mul, norm_one] at h
  nlinarith [norm_nonneg (radSign b)]

private lemma volume_symmCube_eq_layer (d : ℕ) (R : ℝ) :
    volume (symmCube d R) = (ENNReal.ofReal (2 * R)) ^ d := by
  have hv : (volume : Measure (Fin d → ℝ)) = Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ) := rfl
  change volume (Set.univ.pi fun _ : Fin d ↦ Set.Icc (-R) R) = _
  rw [hv, Measure.pi_pi]
  simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 2; ring

private lemma integrable_of_bdd_supp_layer {d : ℕ} {R B : ℝ} {h : (Fin d → ℝ) → ℂ}
    (hmeas : AEStronglyMeasurable h volume) (hbdd : ∀ ξ, ‖h ξ‖ ≤ B)
    (hsupp : ∀ ξ, (∃ i : Fin d, R ≤ |ξ i|) → h ξ = 0) :
    Integrable h volume := by
  have hvol : volume (symmCube d R) ≠ ⊤ := by
    rw [volume_symmCube_eq_layer]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  refine ((integrable_indicator_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)).mpr
    (integrableOn_const (C := max B 0) hvol)).mono' hmeas (ae_of_all _ fun ξ ↦ ?_)
  by_cases hξ : ξ ∈ Set.univ.pi fun _ : Fin d ↦ Set.Icc (-R) R
  · rw [Set.indicator_of_mem hξ]; exact (hbdd ξ).trans (le_max_left B 0)
  · have hex : ∃ i, R ≤ |ξ i| := by
      by_contra hall; push Not at hall
      exact hξ fun i _ ↦ abs_le.mp (hall i).le
    rw [Set.indicator_of_notMem hξ, hsupp ξ hex, norm_zero]

private lemma periodize_one_eq_finsetSum {d : ℕ} {R : ℝ}
    {m : (Fin d → ℝ) → ℂ} (hm_supp : ∀ ξ, (∃ i : Fin d, R ≤ |ξ i|) → m ξ = 0)
    (θ : Fin d → ℚ) :
    ∃ box : Finset (Fin d → ℤ), ∀ ξ ∈ unitCube d,
      periodize 1 m (fun i ↦ ξ i - (θ i : ℝ)) =
        ∑ ℓ ∈ box, m (fun i ↦ ξ i - (θ i : ℝ) - (ℓ i : ℝ)) := by
  let M : ℕ := Nat.ceil (R + 2 + ∑ i : Fin d, |(θ i : ℝ)|) + 1
  let box : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)
  refine ⟨box, fun ξ hξ ↦ ?_⟩
  change ∑' ℓ : Fin d → ℤ, m (fun i ↦ ξ i - (θ i : ℝ) - (ℓ i : ℝ) / ((1 : ℕ) : ℝ)) = _
  simp only [Nat.cast_one, div_one]
  refine tsum_eq_sum fun ℓ hℓ ↦ hm_supp _ ?_
  have hex : ∃ i : Fin d, ¬ (-(M : ℤ) ≤ ℓ i ∧ ℓ i ≤ (M : ℤ)) := by
    by_contra hall; push Not at hall
    exact hℓ (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr (hall i))
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, ?_⟩
  have hξi : 0 ≤ ξ i ∧ ξ i < 1 := hξ i (Set.mem_univ i)
  have hθi : |(θ i : ℝ)| ≤ ∑ j : Fin d, |(θ j : ℝ)| :=
    Finset.single_le_sum (f := fun j ↦ |(θ j : ℝ)|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have hM : R + 2 + |(θ i : ℝ)| < (M : ℝ) := by
    have h1 : R + 2 + ∑ j : Fin d, |(θ j : ℝ)| ≤
        (Nat.ceil (R + 2 + ∑ j : Fin d, |(θ j : ℝ)|) : ℝ) := Nat.le_ceil _
    dsimp only [M]; push_cast; linarith
  have hℓabs : (M : ℝ) < |(ℓ i : ℝ)| := by
    have : (M : ℤ) < |ℓ i| := by
      rcases lt_or_ge (ℓ i) (-(M : ℤ)) with h1 | h1
      · rw [abs_of_neg (by omega)]; omega
      · have h2 : (M : ℤ) < ℓ i := by omega
        rw [abs_of_pos (by omega)]; omega
    exact_mod_cast this
  have htri : |(ℓ i : ℝ)| - |ξ i - (θ i : ℝ)| ≤ |ξ i - (θ i : ℝ) - (ℓ i : ℝ)| := by
    rw [abs_sub_comm (ξ i - (θ i : ℝ)) (ℓ i : ℝ)]
    exact abs_sub_abs_le_abs_sub (ℓ i : ℝ) (ξ i - (θ i : ℝ))
  have hdiff : |ξ i - (θ i : ℝ)| ≤ 1 + |(θ i : ℝ)| := by
    calc |ξ i - (θ i : ℝ)| ≤ |ξ i| + |(θ i : ℝ)| := abs_sub _ _
      _ ≤ 1 + |(θ i : ℝ)| := by rw [abs_of_nonneg hξi.1]; linarith
  linarith

/-- Measurability and uniform boundedness of `multiFreqMult Θ m` on `unitCube d`. -/
public theorem multiFreqMult_unitCube_props {d : ℕ} (Θ : Finset (Fin d → ℚ))
    {R B : ℝ}
    {m : (Fin d → ℝ) → ℂ} (hm_meas : AEStronglyMeasurable m volume)
    (hm_bdd : ∀ ξ, ‖m ξ‖ ≤ B) (hm_supp : ∀ ξ, (∃ i : Fin d, R ≤ |ξ i|) → m ξ = 0) :
    AEStronglyMeasurable (multiFreqMult Θ m) (volume.restrict (unitCube d)) ∧
    ∃ C : ℝ, ∀ ξ ∈ unitCube d, ‖multiFreqMult Θ m ξ‖ ≤ C := by
  classical
  choose box hbox using fun θ : Fin d → ℚ ↦ periodize_one_eq_finsetSum hm_supp θ
  have hterm_meas : ∀ θ : Fin d → ℚ,
      AEStronglyMeasurable (fun ξ ↦ periodize 1 m (fun i ↦ ξ i - (θ i : ℝ)))
        (volume.restrict (unitCube d)) := by
    intro θ
    have hsum_meas : AEStronglyMeasurable
        (fun ξ : Fin d → ℝ ↦ ∑ ℓ ∈ box θ, m (fun i ↦ ξ i - (θ i : ℝ) - (ℓ i : ℝ)))
        (volume.restrict (unitCube d)) := by
      refine Finset.aestronglyMeasurable_fun_sum (box θ) fun ℓ _ ↦ ?_
      have hmp : MeasurePreserving (fun ξ : Fin d → ℝ ↦ ξ - fun i ↦ (θ i : ℝ) + (ℓ i : ℝ))
          volume volume := measurePreserving_sub_right volume _
      have hm_sub : AEStronglyMeasurable
          (fun ξ : Fin d → ℝ ↦ m (fun i ↦ ξ i - (θ i : ℝ) - (ℓ i : ℝ))) volume := by
        have heq : (fun ξ : Fin d → ℝ ↦ m (fun i ↦ ξ i - (θ i : ℝ) - (ℓ i : ℝ))) =
            m ∘ (fun ξ : Fin d → ℝ ↦ ξ - fun i ↦ (θ i : ℝ) + (ℓ i : ℝ)) :=
          funext fun ξ ↦ congrArg m (funext fun i ↦ by simp only [Pi.sub_apply]; ring)
        rw [heq]; exact hm_meas.comp_measurePreserving hmp
      exact hm_sub.mono_measure Measure.restrict_le_self
    exact hsum_meas.congr ((ae_restrict_iff' (measurableSet_unitCube d)).mpr
      (ae_of_all _ fun ξ hξ ↦ (hbox θ ξ hξ).symm))
  have hmeas : AEStronglyMeasurable (multiFreqMult Θ m) (volume.restrict (unitCube d)) :=
    Finset.aestronglyMeasurable_fun_sum Θ fun θ _ ↦ hterm_meas θ
  refine ⟨hmeas, ∑ θ ∈ Θ, ((box θ).card : ℝ) * B, fun ξ hξ ↦ ?_⟩
  calc ‖multiFreqMult Θ m ξ‖
      ≤ ∑ θ ∈ Θ, ‖periodize 1 m (fun i ↦ ξ i - (θ i : ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ θ ∈ Θ, ((box θ).card : ℝ) * B := Finset.sum_le_sum fun θ _ ↦ by
        rw [hbox θ ξ hξ]
        exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun ℓ _ ↦ hm_bdd _).trans (by simp))

/-- Additivity of `discMult (multiFreqMult _ m)` over pairwise disjoint frequency blocks. -/
public theorem discMult_multiFreqMult_biUnion {d : ℕ} {ι : Type*} (I : Finset ι)
    (F : ι → Finset (Fin d → ℚ)) (hdisj : (I : Set ι).PairwiseDisjoint F)
    {R B : ℝ}
    {m : (Fin d → ℝ) → ℂ} (hm_meas : AEStronglyMeasurable m volume)
    (hm_bdd : ∀ ξ, ‖m ξ‖ ≤ B) (hm_supp : ∀ ξ, (∃ i : Fin d, R ≤ |ξ i|) → m ξ = 0)
    {f : (Fin d → ℤ) → ℂ} (hf : (Function.support f).Finite) (n : Fin d → ℤ) :
    discMult (multiFreqMult (I.biUnion F) m) f n =
      ∑ a ∈ I, discMult (multiFreqMult (F a) m) f n := by
  have hpt : ∀ ξ : Fin d → ℝ, multiFreqMult (I.biUnion F) m ξ =
      ∑ a ∈ I, multiFreqMult (F a) m ξ := fun ξ ↦ by
    change ∑ θ ∈ I.biUnion F, periodize 1 m (fun i ↦ ξ i - (θ i : ℝ)) =
      ∑ a ∈ I, ∑ θ ∈ F a, periodize 1 m (fun i ↦ ξ i - (θ i : ℝ))
    exact Finset.sum_biUnion hdisj
  have hE1 : ∀ ξ : Fin d → ℝ,
      ‖Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ))‖ = 1 :=
    fun ξ ↦ by
      simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using
        norm_exp_phase_layer (2 * Real.pi) (fun i ↦ (n i : ℝ)) ξ
  have hf_bdd : ∀ ξ : Fin d → ℝ, ‖discFourier f ξ‖ ≤ ∑ y ∈ hf.toFinset, ‖f y‖ := fun ξ ↦ by
    rw [discFourier_eq_sum (S := hf.toFinset) fun y hy ↦ hf.mem_toFinset.mpr hy]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
    rw [norm_mul]
    have h1 : ‖Complex.exp (-2 * Real.pi * Complex.I *
        ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ))‖ = 1 := by
      simpa [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, neg_mul] using
        norm_exp_phase_layer (-2 * Real.pi) (fun i ↦ (y i : ℝ)) ξ
    rw [h1, mul_one]
  have hint_a : ∀ a ∈ I, IntegrableOn (fun ξ : Fin d → ℝ ↦
      multiFreqMult (F a) m ξ * discFourier f ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)))
      (unitCube d) volume := by
    intro a _
    obtain ⟨hma, Ca, hCa⟩ := multiFreqMult_unitCube_props (F a) hm_meas hm_bdd hm_supp
    have hEc : Continuous fun ξ : Fin d → ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)) := by
      fun_prop
    have hdom : IntegrableOn (fun _ : Fin d → ℝ ↦ max Ca 0 * ∑ y ∈ hf.toFinset, ‖f y‖)
        (unitCube d) volume :=
      integrableOn_const (by rw [volume_unitCube]; exact ENNReal.one_ne_top)
    refine hdom.mono'
      ((hma.mul (continuous_discFourier_of_finite_support hf).aestronglyMeasurable).mul
        hEc.aestronglyMeasurable) ((ae_restrict_iff' (measurableSet_unitCube d)).mpr
        (ae_of_all _ fun ξ hξ ↦ ?_))
    rw [norm_mul, hE1, mul_one, norm_mul]
    exact mul_le_mul ((hCa ξ hξ).trans (le_max_left _ _)) (hf_bdd ξ) (norm_nonneg _)
      (le_max_right _ _)
  change ∫ ξ in unitCube d, multiFreqMult (I.biUnion F) m ξ * discFourier f ξ *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)) =
    ∑ a ∈ I, ∫ ξ in unitCube d, multiFreqMult (F a) m ξ * discFourier f ξ *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ))
  simp_rw [hpt, Finset.sum_mul]
  exact integral_finsetSum I hint_a

/-- Finite-support discrete Plancherel adjoint identity on `ℤ^d`. -/
public theorem discMult_adjoint_finsetSum {d : ℕ}
    {μ : (Fin d → ℝ) → ℂ} {Cμ : ℝ} (hCμ : 0 ≤ Cμ)
    (hμ_meas : AEStronglyMeasurable μ (volume.restrict (unitCube d)))
    (hμ_bdd : ∀ ξ ∈ unitCube d, ‖μ ξ‖ ≤ Cμ)
    {f g : (Fin d → ℤ) → ℂ} {sf sg : Finset (Fin d → ℤ)}
    (hsf : Function.support f ⊆ (sf : Set (Fin d → ℤ)))
    (hsg : Function.support g ⊆ (sg : Set (Fin d → ℤ))) :
    ∑ n ∈ sg, discMult μ f n * starRingEnd ℂ (g n) =
      ∑ y ∈ sf, f y * starRingEnd ℂ (discMult (fun ξ ↦ starRingEnd ℂ (μ ξ)) g y) := by
  have hf_fin : (Function.support f).Finite := sf.finite_toSet.subset hsf
  have hg_fin : (Function.support g).Finite := sg.finite_toSet.subset hsg
  have hE1 : ∀ (k : Fin d → ℤ) (ξ : Fin d → ℝ),
      ‖Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (ξ i : ℂ))‖ = 1 :=
    fun k ξ ↦ by
      simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using
        norm_exp_phase_layer (2 * Real.pi) (fun i ↦ (k i : ℝ)) ξ
  have hf_bdd : ∀ ξ, ‖discFourier f ξ‖ ≤ ∑ y ∈ sf, ‖f y‖ := fun ξ ↦ by
    rw [discFourier_eq_sum hsf]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
    rw [norm_mul]
    have h1 : ‖Complex.exp (-2 * Real.pi * Complex.I *
        ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ))‖ = 1 := by
      simpa [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, neg_mul] using
        norm_exp_phase_layer (-2 * Real.pi) (fun i ↦ (y i : ℝ)) ξ
    rw [h1, mul_one]
  have hg_bdd : ∀ ξ, ‖discFourier g ξ‖ ≤ ∑ n ∈ sg, ‖g n‖ := fun ξ ↦ by
    rw [discFourier_eq_sum hsg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
    rw [norm_mul]
    have h1 : ‖Complex.exp (-2 * Real.pi * Complex.I *
        ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ))‖ = 1 := by
      simpa [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, neg_mul] using
        norm_exp_phase_layer (-2 * Real.pi) (fun i ↦ (n i : ℝ)) ξ
    rw [h1, mul_one]
  have hint_lhs : ∀ n ∈ sg, IntegrableOn (fun ξ : Fin d → ℝ ↦
      μ ξ * discFourier f ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)) *
        starRingEnd ℂ (g n)) (unitCube d) volume := by
    intro n _
    have hEc : Continuous fun ξ : Fin d → ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)) := by
      fun_prop
    refine (integrableOn_const (C := Cμ * (∑ y ∈ sf, ‖f y‖) * ‖g n‖)
        (by rw [volume_unitCube]; exact ENNReal.one_ne_top)).mono'
      (((hμ_meas.mul (continuous_discFourier_of_finite_support hf_fin).aestronglyMeasurable).mul
        hEc.aestronglyMeasurable).mul_const _)
      ((ae_restrict_iff' (measurableSet_unitCube d)).mpr (ae_of_all _ fun ξ hξ ↦ ?_))
    rw [norm_mul, Complex.norm_conj, norm_mul, hE1, mul_one, norm_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hμ_bdd ξ hξ) (hf_bdd ξ) (norm_nonneg _) hCμ) (norm_nonneg _)
  have hint_rhs : ∀ y ∈ sf, IntegrableOn (fun ξ : Fin d → ℝ ↦
      f y * starRingEnd ℂ (starRingEnd ℂ (μ ξ) * discFourier g ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ))))
      (unitCube d) volume := by
    intro y _
    have hEc : Continuous fun ξ : Fin d → ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ)) := by
      fun_prop
    have hconj_m : AEStronglyMeasurable (fun ξ ↦ starRingEnd ℂ (μ ξ))
        (volume.restrict (unitCube d)) := Complex.continuous_conj.comp_aestronglyMeasurable hμ_meas
    refine (integrableOn_const (C := ‖f y‖ * (Cμ * ∑ n ∈ sg, ‖g n‖))
        (by rw [volume_unitCube]; exact ENNReal.one_ne_top)).mono'
      ((Complex.continuous_conj.comp_aestronglyMeasurable
        ((hconj_m.mul (continuous_discFourier_of_finite_support hg_fin).aestronglyMeasurable).mul
          hEc.aestronglyMeasurable)).const_mul _)
      ((ae_restrict_iff' (measurableSet_unitCube d)).mpr (ae_of_all _ fun ξ hξ ↦ ?_))
    rw [norm_mul, Complex.norm_conj, norm_mul, hE1, mul_one, norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hμ_bdd ξ hξ) (hg_bdd ξ) (norm_nonneg _) hCμ) (norm_nonneg _)
  have hlhs : ∑ n ∈ sg, discMult μ f n * starRingEnd ℂ (g n) =
      ∫ ξ in unitCube d, μ ξ * discFourier f ξ * starRingEnd ℂ (discFourier g ξ) := by
    have hterm : ∀ n ∈ sg, discMult μ f n * starRingEnd ℂ (g n) =
        ∫ ξ in unitCube d, μ ξ * discFourier f ξ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)) *
          starRingEnd ℂ (g n) := fun n _ ↦ by
      change (∫ ξ in unitCube d, μ ξ * discFourier f ξ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ))) *
        starRingEnd ℂ (g n) = _
      exact (integral_mul_const _ _).symm
    rw [Finset.sum_congr rfl hterm, ← integral_finsetSum sg hint_lhs]
    refine setIntegral_congr_fun (measurableSet_unitCube d) fun ξ _ ↦ ?_
    rw [discFourier_eq_sum hsg, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_mul, ← Complex.exp_conj]
    have hphase : starRingEnd ℂ (-2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)) =
        2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ) := by
      simp only [map_mul, map_neg, map_ofNat, map_intCast, Complex.conj_ofReal, Complex.conj_I,
        map_sum]
      ring
    rw [hphase]; ring
  have hrhs : ∑ y ∈ sf, f y * starRingEnd ℂ (discMult (fun ξ ↦ starRingEnd ℂ (μ ξ)) g y) =
      ∫ ξ in unitCube d, μ ξ * discFourier f ξ * starRingEnd ℂ (discFourier g ξ) := by
    have hterm : ∀ y ∈ sf, f y * starRingEnd ℂ (discMult (fun ξ ↦ starRingEnd ℂ (μ ξ)) g y) =
        ∫ ξ in unitCube d, f y * starRingEnd ℂ (starRingEnd ℂ (μ ξ) * discFourier g ξ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ))) := by
      intro y _
      change f y * starRingEnd ℂ (∫ ξ in unitCube d, starRingEnd ℂ (μ ξ) * discFourier g ξ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ))) = _
      rw [← integral_conj, integral_const_mul]
    rw [Finset.sum_congr rfl hterm, ← integral_finsetSum sf hint_rhs]
    refine setIntegral_congr_fun (measurableSet_unitCube d) fun ξ _ ↦ ?_
    rw [discFourier_eq_sum hsf, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [map_mul, map_mul, Complex.conj_conj, ← Complex.exp_conj]
    have hphase : starRingEnd ℂ (2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ)) =
        -2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ) := by
      simp only [map_mul, map_ofNat, map_intCast, Complex.conj_ofReal, Complex.conj_I, map_sum]
      ring
    rw [hphase]; ring
  exact hlhs.trans hrhs.symm

/-- Pointwise complex conjugation of `multiFreqMult Θ m`. -/
public theorem conj_multiFreqMult {d : ℕ} (Θ : Finset (Fin d → ℚ)) (m : (Fin d → ℝ) → ℂ)
    (ξ : Fin d → ℝ) :
    starRingEnd ℂ (multiFreqMult Θ m ξ) =
      multiFreqMult Θ (fun η ↦ starRingEnd ℂ (m η)) ξ := by
  change starRingEnd ℂ (∑ θ ∈ Θ, ∑' ℓ : Fin d → ℤ,
      m (fun i ↦ ξ i - (θ i : ℝ) - (ℓ i : ℝ) / ((1 : ℕ) : ℝ))) =
    ∑ θ ∈ Θ, ∑' ℓ : Fin d → ℤ,
      starRingEnd ℂ (m (fun i ↦ ξ i - (θ i : ℝ) - (ℓ i : ℝ) / ((1 : ℕ) : ℝ)))
  rw [map_sum]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  simpa using Complex.conjCLE.map_tsum
    (f := fun ℓ : Fin d → ℤ ↦ m (fun i ↦ ξ i - (θ i : ℝ) - (ℓ i : ℝ) / ((1 : ℕ) : ℝ)))

private lemma finAvg_const_mul_pair {d : ℕ} (ps : PrimeGrid) (base : ∀ p, PrimeRes d ps p)
    (c : ℝ) (φ : BaseRes d ps → (∀ p, PrimeRes d ps p) → ℝ) :
    finAvg (fun g₀ ↦ finAvgOn ps.P base fun g ↦ c * φ g₀ g) =
      c * finAvg (fun g₀ ↦ finAvgOn ps.P base fun g ↦ φ g₀ g) := by
  change (Fintype.card (BaseRes d ps) : ℝ)⁻¹ * ∑ g₀,
      (Fintype.card ((p : ps.P) → PrimeRes d ps p.1) : ℝ)⁻¹ * ∑ gP, c * _ =
    c * ((Fintype.card (BaseRes d ps) : ℝ)⁻¹ * ∑ g₀,
      (Fintype.card ((p : ps.P) → PrimeRes d ps p.1) : ℝ)⁻¹ * ∑ gP, _)
  simp_rw [← Finset.mul_sum]; ring

private lemma integral_finAvg_bool {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : (ι → Bool) → (Fin d → ℝ) → ℝ) (hG : ∀ ε, Integrable (G ε) volume) :
    ∫ x : Fin d → ℝ, finAvg (fun ε ↦ G ε x) = finAvg (fun ε ↦ ∫ x : Fin d → ℝ, G ε x) := by
  change ∫ x : Fin d → ℝ, (Fintype.card (ι → Bool) : ℝ)⁻¹ * ∑ ε, G ε x =
    (Fintype.card (ι → Bool) : ℝ)⁻¹ * ∑ ε, ∫ x : Fin d → ℝ, G ε x
  rw [integral_const_mul, integral_finsetSum Finset.univ fun ε _ ↦ hG ε]

/-! ### 2. Continuous Khintchine Transfer & Layerwise Even-Exponent (`p = 2r`) Bound -/

private lemma contMult_linear_comb {d : ℕ} {ι : Type*} (I : Finset ι) (c : ι → ℂ)
    {m : (Fin d → ℝ) → ℂ} {B : ℝ}
    (hm_meas : AEStronglyMeasurable m volume) (hm_bdd : ∀ ξ, ‖m ξ‖ ≤ B)
    {F : ι → (Fin d → ℝ) → ℂ} (hF_int : ∀ a ∈ I, Integrable (F a) volume)
    (hF_hat_int : ∀ a ∈ I, Integrable (contFourier (F a)) volume) (x : Fin d → ℝ) :
    contMult m (fun y ↦ ∑ a ∈ I, c a * F a y) x = ∑ a ∈ I, c a * contMult m (F a) x := by
  have hhat_sum : ∀ ξ : Fin d → ℝ,
      contFourier (fun y ↦ ∑ a ∈ I, c a * F a y) ξ = ∑ a ∈ I, c a * contFourier (F a) ξ := by
    intro ξ
    change ∫ y : Fin d → ℝ, (∑ a ∈ I, c a * F a y) *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ)) =
      ∑ a ∈ I, c a * ∫ y : Fin d → ℝ, F a y *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ))
    have hE1 : ∀ y : Fin d → ℝ,
        ‖Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ))‖ = 1 :=
      fun y ↦ by
        simpa [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, neg_mul] using
          norm_exp_phase_layer (-2 * Real.pi) y ξ
    have hEc : Continuous fun y : Fin d → ℝ ↦
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ)) := by
      fun_prop
    simp_rw [Finset.sum_mul]
    have hint1 : ∀ a ∈ I, Integrable (fun y : Fin d → ℝ ↦ c a * F a y *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ))) volume := by
      intro a ha
      refine ((hF_int a ha).norm.const_mul ‖c a‖).mono'
        (((hF_int a ha).aestronglyMeasurable.const_mul (c a)).mul hEc.aestronglyMeasurable)
        (ae_of_all _ fun y ↦ by rw [norm_mul, hE1, mul_one, norm_mul])
    rw [integral_finsetSum I hint1]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y ↦ mul_assoc _ _ _)
  have hE1x : ∀ ξ : Fin d → ℝ,
      ‖Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))‖ = 1 :=
    fun ξ ↦ by
      simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using norm_exp_phase_layer (2 * Real.pi) x ξ
  have hEx : Continuous fun ξ : Fin d → ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) := by fun_prop
  change ∫ ξ : Fin d → ℝ, m ξ * contFourier (fun y ↦ ∑ a ∈ I, c a * F a y) ξ *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) =
    ∑ a ∈ I, c a * ∫ ξ : Fin d → ℝ, m ξ * contFourier (F a) ξ *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))
  have hrew : ∀ ξ : Fin d → ℝ,
      m ξ * contFourier (fun y ↦ ∑ a ∈ I, c a * F a y) ξ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) =
        ∑ a ∈ I, m ξ * (c a * contFourier (F a) ξ) *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) := fun ξ ↦ by
    rw [hhat_sum ξ, Finset.mul_sum, Finset.sum_mul]
  simp_rw [hrew]
  have hint_a : ∀ a ∈ I, Integrable (fun ξ : Fin d → ℝ ↦
      m ξ * (c a * contFourier (F a) ξ) *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) volume := by
    intro a ha
    refine ((hF_hat_int a ha).norm.const_mul (max B 0 * ‖c a‖)).mono'
      ((hm_meas.mul ((hF_hat_int a ha).aestronglyMeasurable.const_mul (c a))).mul
        hEx.aestronglyMeasurable) (ae_of_all _ fun ξ ↦ ?_)
    rw [norm_mul, hE1x, mul_one, norm_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right ((hm_bdd ξ).trans (le_max_left B 0)) (by positivity)
  rw [integral_finsetSum I hint_a]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun ξ ↦ by ring)

private lemma cont_hilbert_khintchine_even_le {d r M : ℕ} (hr : 1 ≤ r)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : ℝ}
    {m : Fin M → (Fin d → ℝ) → ℂ} {A : ℝ≥0}
    (hm_meas : ∀ k, AEStronglyMeasurable (m k) volume)
    (hm_bdd : ∀ k ξ, ‖m k ξ‖ ≤ B)
    (hcont : ∀ F : (Fin d → ℝ) → ℂ, Continuous F → Integrable F volume →
      Integrable (contFourier F) volume →
      eLpNorm (fun x : Fin d → ℝ ↦ Real.sqrt (∑ k : Fin M, ‖contMult (m k) F x‖ ^ 2))
        ((2 * r : ℕ) : ℝ≥0∞) volume ≤
        (A : ℝ≥0∞) * eLpNorm F ((2 * r : ℕ) : ℝ≥0∞) volume)
    {F : ι → (Fin d → ℝ) → ℂ}
    (hF_cont : ∀ a, Continuous (F a))
    (hF_int : ∀ a, Integrable (F a) volume)
    (hF_hat_int : ∀ a, Integrable (contFourier (F a)) volume)
    (hF_L2r : Integrable (fun x : Fin d → ℝ ↦ (∑ a : ι, ‖F a x‖ ^ 2) ^ r) volume)
    (hMF_L2r : Integrable (fun x : Fin d → ℝ ↦
      (∑ a : ι, ∑ k : Fin M, ‖contMult (m k) (F a) x‖ ^ 2) ^ r) volume)
    (Ck : ℝ≥0)
    (hCk : ∀ (v : ι → Fin 1 → ℂ),
      finAvg (fun ε : ι → Bool ↦ (∑ k : Fin 1, ‖∑ a : ι, radSign (ε a) * v a k‖ ^ 2) ^ r) ≤
        (Ck : ℝ) * (∑ a : ι, ∑ k : Fin 1, ‖v a k‖ ^ 2) ^ r) :
    ∫ x : Fin d → ℝ, (∑ a : ι, ∑ k : Fin M, ‖contMult (m k) (F a) x‖ ^ 2) ^ r ≤
      (Ck : ℝ) * (A : ℝ) ^ (2 * r) * ∫ x : Fin d → ℝ, (∑ a : ι, ‖F a x‖ ^ 2) ^ r := by
  have hp0 : ((2 * r : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show 2 * r ≠ 0 by omega)
  have hpt : ((2 * r : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have htoR : (((2 * r : ℕ) : ℝ≥0∞)).toReal = 2 * (r : ℝ) := by simp
  have h2r_pos : (0 : ℝ) < 2 * (r : ℝ) := by positivity
  let Feps (ε : ι → Bool) (x : Fin d → ℝ) : ℂ := ∑ a : ι, radSign (ε a) * F a x
  have hFeps_cont : ∀ ε, Continuous (Feps ε) := fun ε ↦
    continuous_finsetSum Finset.univ fun a _ ↦ continuous_const.mul (hF_cont a)
  have hFeps_int : ∀ ε, Integrable (Feps ε) volume := fun ε ↦
    integrable_finsetSum Finset.univ fun a _ ↦ (hF_int a).const_mul (radSign (ε a))
  have hFeps_hat : ∀ ε, contFourier (Feps ε) =
      fun ξ ↦ ∑ a : ι, radSign (ε a) * contFourier (F a) ξ := fun ε ↦ funext fun ξ ↦ by
    change ∫ x : Fin d → ℝ, (∑ a : ι, radSign (ε a) * F a x) *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) =
      ∑ a : ι, radSign (ε a) * ∫ x : Fin d → ℝ, F a x *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))
    have hEc : Continuous fun x : Fin d → ℝ ↦
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) := by
      fun_prop
    have hE1 : ∀ x : Fin d → ℝ,
        ‖Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))‖ = 1 :=
      fun x ↦ by
        simpa [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, neg_mul] using
          norm_exp_phase_layer (-2 * Real.pi) x ξ
    simp_rw [Finset.sum_mul]
    have hint1 : ∀ a ∈ (Finset.univ : Finset ι), Integrable (fun x : Fin d → ℝ ↦
        radSign (ε a) * F a x *
          Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) volume := by
      intro a _
      refine ((hF_int a).norm.const_mul ‖radSign (ε a)‖).mono'
        (((hF_int a).aestronglyMeasurable.const_mul _).mul hEc.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by rw [norm_mul, hE1, mul_one, norm_mul])
    rw [integral_finsetSum Finset.univ hint1]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ mul_assoc _ _ _)
  have hFeps_hat_int : ∀ ε, Integrable (contFourier (Feps ε)) volume := fun ε ↦ by
    rw [hFeps_hat ε]
    exact integrable_finsetSum Finset.univ fun a _ ↦ (hF_hat_int a).const_mul (radSign (ε a))
  have hcm_cont : ∀ (k : Fin M) (a : ι), Continuous (contMult (m k) (F a)) := by
    intro k a
    have hE1 : ∀ (x ξ : Fin d → ℝ),
        ‖Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))‖ = 1 :=
      fun x ξ ↦ by
        simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using
          norm_exp_phase_layer (2 * Real.pi) x ξ
    have hint : Integrable (fun ξ : Fin d → ℝ ↦ m k ξ * contFourier (F a) ξ) volume :=
      ((hF_hat_int a).norm.const_mul (max B 0)).mono'
        ((hm_meas k).mul (hF_hat_int a).aestronglyMeasurable)
        (ae_of_all _ fun ξ ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right ((hm_bdd k ξ).trans (le_max_left B 0)) (norm_nonneg _))
    refine continuous_of_dominated (bound := fun ξ ↦ ‖m k ξ * contFourier (F a) ξ‖)
      ?_ ?_ hint.norm ?_
    · intro x
      have hEc : Continuous fun ξ : Fin d → ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) := by
        fun_prop
      exact hint.aestronglyMeasurable.mul hEc.aestronglyMeasurable
    · intro x; exact ae_of_all _ fun ξ ↦ by rw [norm_mul, hE1, mul_one]
    · exact ae_of_all _ fun ξ ↦ continuous_const.mul (by fun_prop)
  have hcm_lin : ∀ ε k x, contMult (m k) (Feps ε) x =
      ∑ a : ι, radSign (ε a) * contMult (m k) (F a) x := fun ε k x ↦
    contMult_linear_comb Finset.univ (fun a ↦ radSign (ε a)) (hm_meas k) (hm_bdd k)
      (fun a _ ↦ hF_int a) (fun a _ ↦ hF_hat_int a) x
  have hFeps_L2r : ∀ ε, Integrable (fun x : Fin d → ℝ ↦ ‖Feps ε x‖ ^ (2 * r)) volume := fun ε ↦ by
    refine (hF_L2r.const_mul ((Fintype.card ι : ℝ) ^ r)).mono'
      ((hFeps_cont ε).norm.pow (2 * r)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), pow_mul]
    have hcs : ‖Feps ε x‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ a : ι, ‖F a x‖ ^ 2 := by
      have h := sq_norm_sum_le_card_mul_sum_sq Finset.univ (fun a ↦ radSign (ε a) * F a x)
      simpa only [Finset.card_univ, norm_mul, norm_radSign_layer, one_mul] using h
    exact (pow_le_pow_left₀ (sq_nonneg _) hcs r).trans (le_of_eq (mul_pow _ _ _))
  have hMeps_L2r : ∀ ε, Integrable (fun x : Fin d → ℝ ↦
      (∑ k : Fin M, ‖contMult (m k) (Feps ε) x‖ ^ 2) ^ r) volume := fun ε ↦ by
    have hcont_m : Continuous fun x : Fin d → ℝ ↦
        (∑ k : Fin M, ‖contMult (m k) (Feps ε) x‖ ^ 2) ^ r :=
      (continuous_finsetSum Finset.univ fun k _ ↦ by
        simp_rw [hcm_lin ε k]
        exact (continuous_finsetSum Finset.univ fun a _ ↦
          continuous_const.mul (hcm_cont k a)).norm.pow 2).pow r
    refine (hMF_L2r.const_mul ((Fintype.card ι : ℝ) ^ r)).mono' hcont_m.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) r)]
    have hsum_le : ∑ k : Fin M, ‖contMult (m k) (Feps ε) x‖ ^ 2 ≤
        (Fintype.card ι : ℝ) * ∑ a : ι, ∑ k : Fin M, ‖contMult (m k) (F a) x‖ ^ 2 := by
      calc ∑ k : Fin M, ‖contMult (m k) (Feps ε) x‖ ^ 2
          ≤ ∑ k : Fin M, (Fintype.card ι : ℝ) * ∑ a : ι, ‖contMult (m k) (F a) x‖ ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ by
              rw [hcm_lin ε k x]
              have h := sq_norm_sum_le_card_mul_sum_sq Finset.univ
                (fun a ↦ radSign (ε a) * contMult (m k) (F a) x)
              simpa only [Finset.card_univ, norm_mul, norm_radSign_layer, one_mul] using h
        _ = (Fintype.card ι : ℝ) * ∑ k : Fin M, ∑ a : ι, ‖contMult (m k) (F a) x‖ ^ 2 := by
            rw [← Finset.mul_sum]
        _ = (Fintype.card ι : ℝ) * ∑ a : ι, ∑ k : Fin M, ‖contMult (m k) (F a) x‖ ^ 2 := by
            rw [Finset.sum_comm]
    exact (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_le r).trans
      (le_of_eq (mul_pow _ _ _))
  have hstep_eps : ∀ ε : ι → Bool,
      ∫ x : Fin d → ℝ, (∑ k : Fin M, ‖contMult (m k) (Feps ε) x‖ ^ 2) ^ r ≤
        (A : ℝ) ^ (2 * r) * ∫ x : Fin d → ℝ, ‖Feps ε x‖ ^ (2 * r) := by
    intro ε
    have hbound := hcont (Feps ε) (hFeps_cont ε) (hFeps_int ε) (hFeps_hat_int ε)
    have hcont_V : Continuous fun x : Fin d → ℝ ↦
        Real.sqrt (∑ k : Fin M, ‖contMult (m k) (Feps ε) x‖ ^ 2) :=
      Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ fun k _ ↦ by
        simp_rw [hcm_lin ε k]
        exact (continuous_finsetSum Finset.univ fun a _ ↦
          continuous_const.mul (hcm_cont k a)).norm.pow 2)
    have hL : eLpNorm (fun x : Fin d → ℝ ↦
          Real.sqrt (∑ k : Fin M, ‖contMult (m k) (Feps ε) x‖ ^ 2))
        ((2 * r : ℕ) : ℝ≥0∞) volume =
        ENNReal.ofReal (∫ x : Fin d → ℝ,
          (∑ k : Fin M, ‖contMult (m k) (Feps ε) x‖ ^ 2) ^ r) ^ (1 / (2 * (r : ℝ))) := by
      rw [eLpNorm_eq_eLpNorm' hp0 hpt hcont_V.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm,
        htoR, ofReal_integral_eq_lintegral_ofReal (hMeps_L2r ε)
          (ae_of_all _ fun _ ↦ pow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) r)]
      congr 1; refine lintegral_congr fun x ↦ ?_
      rw [← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) h2r_pos.le]
      congr 1
      have hcast : (2 * (r : ℝ)) = ((2 * r : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, Real.rpow_natCast, pow_mul,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hR : eLpNorm (Feps ε) ((2 * r : ℕ) : ℝ≥0∞) volume =
        ENNReal.ofReal (∫ x : Fin d → ℝ, ‖Feps ε x‖ ^ (2 * r)) ^ (1 / (2 * (r : ℝ))) := by
      rw [eLpNorm_eq_eLpNorm' hp0 hpt (hFeps_cont ε).aestronglyMeasurable,
        eLpNorm'_eq_lintegral_eNorm, htoR,
        ofReal_integral_eq_lintegral_ofReal (hFeps_L2r ε)
          (ae_of_all _ fun _ ↦ pow_nonneg (norm_nonneg _) _)]
      congr 1; refine lintegral_congr fun x ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) h2r_pos.le]
      congr 1
      have hcast : (2 * (r : ℝ)) = ((2 * r : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, Real.rpow_natCast]
    rw [hL, hR] at hbound
    have hpow := ENNReal.rpow_le_rpow hbound h2r_pos.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ h2r_pos.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel h2r_pos.ne', ENNReal.rpow_one, ENNReal.rpow_one] at hpow
    have hA_rpow : ((A : ℝ≥0∞) ^ (2 * (r : ℝ))) = ENNReal.ofReal ((A : ℝ) ^ (2 * r)) := by
      have hcast : (2 * (r : ℝ)) = ((2 * r : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, ENNReal.rpow_natCast, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_pow (NNReal.coe_nonneg A)]
    rw [hA_rpow, ← ENNReal.ofReal_mul (pow_nonneg (NNReal.coe_nonneg A) _)] at hpow
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg (NNReal.coe_nonneg A) _)
      (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _))).mp hpow
  calc ∫ x : Fin d → ℝ, (∑ a : ι, ∑ k : Fin M, ‖contMult (m k) (F a) x‖ ^ 2) ^ r
      ≤ ∫ x : Fin d → ℝ,
          finAvg (fun ε : ι → Bool ↦ (∑ k : Fin M, ‖contMult (m k) (Feps ε) x‖ ^ 2) ^ r) :=
        integral_mono hMF_L2r
          ((integrable_finsetSum Finset.univ fun ε _ ↦ hMeps_L2r ε).const_mul _) fun x ↦ by
          simpa only [hcm_lin] using
            hilbert_khintchine_lower_even (v := fun a k ↦ contMult (m k) (F a) x) r
    _ = finAvg (fun ε : ι → Bool ↦
          ∫ x : Fin d → ℝ, (∑ k : Fin M, ‖contMult (m k) (Feps ε) x‖ ^ 2) ^ r) :=
        integral_finAvg_bool _ hMeps_L2r
    _ ≤ finAvg (fun ε : ι → Bool ↦
          (A : ℝ) ^ (2 * r) * ∫ x : Fin d → ℝ, ‖Feps ε x‖ ^ (2 * r)) :=
        finAvg_mono hstep_eps
    _ = (A : ℝ) ^ (2 * r) *
          finAvg (fun ε : ι → Bool ↦ ∫ x : Fin d → ℝ, ‖Feps ε x‖ ^ (2 * r)) := by
        change (Fintype.card (ι → Bool) : ℝ)⁻¹ * ∑ ε, (A : ℝ) ^ (2 * r) * _ =
          (A : ℝ) ^ (2 * r) * ((Fintype.card (ι → Bool) : ℝ)⁻¹ * ∑ ε, _)
        rw [← Finset.mul_sum]; ring
    _ = (A : ℝ) ^ (2 * r) *
          ∫ x : Fin d → ℝ, finAvg (fun ε : ι → Bool ↦ ‖Feps ε x‖ ^ (2 * r)) := by
        rw [integral_finAvg_bool _ hFeps_L2r]
    _ ≤ (A : ℝ) ^ (2 * r) * ∫ x : Fin d → ℝ, (Ck : ℝ) * (∑ a : ι, ‖F a x‖ ^ 2) ^ r :=
        mul_le_mul_of_nonneg_left (integral_mono
          ((integrable_finsetSum Finset.univ fun ε _ ↦ hFeps_L2r ε).const_mul _)
          (hF_L2r.const_mul (Ck : ℝ)) fun x ↦ by
            simpa only [Fin.sum_univ_one, pow_mul, Feps] using hCk (fun a _ ↦ F a x))
          (pow_nonneg (NNReal.coe_nonneg A) _)
    _ = (Ck : ℝ) * (A : ℝ) ^ (2 * r) * ∫ x : Fin d → ℝ, (∑ a : ι, ‖F a x‖ ^ 2) ^ r := by
        rw [integral_const_mul]; ring

private lemma tsum_sq_pow_eq_avg_integral {d r M k : ℕ} (hr : 1 ≤ r)
    (ps : PrimeGrid) {R B : ℝ} (hR : 0 < R)
    (hR_mod : ∀ U ⊆ ps.P, U.card ≤ r * k → (r : ℝ) * R ≤ 1 / (2 * (ps.blockMod U : ℝ)))
    {m : Fin M → (Fin d → ℝ) → ℂ}
    (hm_meas : ∀ j, AEStronglyMeasurable (m j) volume)
    (hm_bdd : ∀ j ξ, ‖m j ξ‖ ≤ B)
    (hm_supp : ∀ j ξ, (∃ i : Fin d, R ≤ |ξ i|) → m j ξ = 0)
    {f : (Fin d → ℤ) → ℂ} (hf : (Function.support f).Finite)
    (base : ∀ p, PrimeRes d ps p) :
    (∀ g₀ g, Integrable (fun x : Fin d → ℝ ↦
      (∑ S ∈ ps.P.powersetCard k, ∑ j : Fin M,
        ‖blockContFunc ps S (m j) f g₀ g x‖ ^ 2) ^ r) volume) ∧
    HasSum (fun n : Fin d → ℤ ↦
        (∑ S ∈ ps.P.powersetCard k, ∑ j : Fin M,
          ‖discMult (multiFreqMult (blockFreqs d ps S) (m j)) f n‖ ^ 2) ^ r)
      (finAvg fun g₀ : BaseRes d ps ↦ finAvgOn ps.P base fun g ↦
        ∫ x : Fin d → ℝ, (∑ S ∈ ps.P.powersetCard k, ∑ j : Fin M,
          ‖blockContFunc ps S (m j) f g₀ g x‖ ^ 2) ^ r) := by
  classical
  let pairs : Finset (Finset ℕ × Fin M) := (ps.P.powersetCard k) ×ˢ Finset.univ
  let idxSet : Finset (Fin r → Finset ℕ × Fin M) := Fintype.piFinset fun _ : Fin r ↦ pairs
  have htuple : ∀ τ ∈ idxSet,
      (∀ g₀ g, Integrable (fun x : Fin d → ℝ ↦
        ∏ t : Fin r, ‖blockContFunc ps (τ t).1 (m (τ t).2) f g₀ g x‖ ^ 2) volume) ∧
      HasSum (fun n : Fin d → ℤ ↦
          ∏ t : Fin r, ‖discMult (multiFreqMult (blockFreqs d ps (τ t).1) (m (τ t).2)) f n‖ ^ 2)
        (finAvg fun g₀ : BaseRes d ps ↦ finAvgOn ps.P base fun g ↦
          ∫ x : Fin d → ℝ,
            ∏ t : Fin r, ‖blockContFunc ps (τ t).1 (m (τ t).2) f g₀ g x‖ ^ 2) := by
    intro τ hτ
    have hSP : ∀ t : Fin r, (τ t).1 ⊆ ps.P := fun t ↦
      (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Fintype.mem_piFinset.mp hτ t)).1).1
    have hUcard : (Finset.univ.biUnion fun t : Fin r ↦ (τ t).1).card ≤ r * k := by
      calc (Finset.univ.biUnion fun t : Fin r ↦ (τ t).1).card
          ≤ ∑ t : Fin r, ((τ t).1).card := Finset.card_biUnion_le
        _ = ∑ _t : Fin r, k := Finset.sum_congr rfl fun t _ ↦
            (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Fintype.mem_piFinset.mp hτ t)).1).2
        _ = r * k := by simp
    exact tsum_prod_discMult_blockFreqs_eq_avg_integral hr ps hSP hR
      (hR_mod _ (Finset.biUnion_subset.mpr fun t _ ↦ hSP t) hUcard)
      (m := fun t ↦ m (τ t).2) (fun _ ↦ hm_meas _) (fun _ ↦ hm_bdd _) (fun _ ↦ hm_supp _) hf base
  have hexp_c : ∀ g₀ g x, (∑ S ∈ ps.P.powersetCard k, ∑ j : Fin M,
        ‖blockContFunc ps S (m j) f g₀ g x‖ ^ 2) ^ r =
      ∑ τ ∈ idxSet, ∏ t : Fin r, ‖blockContFunc ps (τ t).1 (m (τ t).2) f g₀ g x‖ ^ 2 :=
    fun g₀ g x ↦ by rw [← Finset.sum_product']; exact Finset.sum_pow' _ _ _
  have hexp_d : ∀ n : Fin d → ℤ, (∑ S ∈ ps.P.powersetCard k, ∑ j : Fin M,
        ‖discMult (multiFreqMult (blockFreqs d ps S) (m j)) f n‖ ^ 2) ^ r =
      ∑ τ ∈ idxSet, ∏ t : Fin r,
        ‖discMult (multiFreqMult (blockFreqs d ps (τ t).1) (m (τ t).2)) f n‖ ^ 2 := fun n ↦ by
    rw [← Finset.sum_product']; exact Finset.sum_pow' _ _ _
  refine ⟨fun g₀ g ↦ by
      simp_rw [hexp_c g₀ g]; exact integrable_finsetSum idxSet fun τ hτ ↦ (htuple τ hτ).1 g₀ g, ?_⟩
  have hsum_all := hasSum_sum fun τ hτ ↦ (htuple τ hτ).2
  have hrhs_eq : (∑ τ ∈ idxSet, finAvg fun g₀ : BaseRes d ps ↦ finAvgOn ps.P base fun g ↦
      ∫ x : Fin d → ℝ, ∏ t : Fin r, ‖blockContFunc ps (τ t).1 (m (τ t).2) f g₀ g x‖ ^ 2) =
      finAvg fun g₀ : BaseRes d ps ↦ finAvgOn ps.P base fun g ↦
        ∫ x : Fin d → ℝ, (∑ S ∈ ps.P.powersetCard k, ∑ j : Fin M,
          ‖blockContFunc ps S (m j) f g₀ g x‖ ^ 2) ^ r := by
    simp_rw [hexp_c]
    have hsw : ∀ g₀ g, (∫ x : Fin d → ℝ, ∑ τ ∈ idxSet,
        ∏ t : Fin r, ‖blockContFunc ps (τ t).1 (m (τ t).2) f g₀ g x‖ ^ 2) =
        ∑ τ ∈ idxSet, ∫ x : Fin d → ℝ,
          ∏ t : Fin r, ‖blockContFunc ps (τ t).1 (m (τ t).2) f g₀ g x‖ ^ 2 := fun g₀ g ↦
      integral_finsetSum idxSet fun τ hτ ↦ (htuple τ hτ).1 g₀ g
    simp_rw [hsw]
    change ∑ τ ∈ idxSet, (Fintype.card (BaseRes d ps) : ℝ)⁻¹ * ∑ g₀ : BaseRes d ps,
        (Fintype.card ((p : ps.P) → PrimeRes d ps p.1) : ℝ)⁻¹ *
          ∑ gP : (p : ps.P) → PrimeRes d ps p.1, _ =
      (Fintype.card (BaseRes d ps) : ℝ)⁻¹ * ∑ g₀ : BaseRes d ps,
        (Fintype.card ((p : ps.P) → PrimeRes d ps p.1) : ℝ)⁻¹ *
          ∑ gP : (p : ps.P) → PrimeRes d ps p.1, ∑ τ ∈ idxSet, _
    rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
    refine Finset.sum_congr rfl fun g₀ _ ↦ ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
  rw [← hrhs_eq]
  exact hsum_all.congr_fun fun n ↦ hexp_d n

/-- **Layerwise Hilbert-valued multi-frequency bound at even exponents `p = 2r` (`r ≥ 1`)**. -/
public theorem exists_layer_multiFreqMult_hilbert_even_le (d r k : ℕ) (hr : 1 ≤ r) :
    ∃ C : ℝ≥0, ∀ (ps : PrimeGrid) {R B : ℝ}, 0 < R → 0 ≤ B →
      (∀ U ⊆ ps.P, U.card ≤ 2 * r * k →
        ((max 16 (4 * r) : ℕ) : ℝ) * R * (ps.blockMod U : ℝ) ≤ 1) →
      ∀ {M : ℕ} {m : Fin M → (Fin d → ℝ) → ℂ} {A : ℝ≥0},
        (∀ j, AEStronglyMeasurable (m j) volume) →
        (∀ j ξ, ‖m j ξ‖ ≤ B) →
        (∀ j ξ, (∃ i : Fin d, R ≤ |ξ i|) → m j ξ = 0) →
        (∀ F : (Fin d → ℝ) → ℂ, Continuous F → Integrable F volume →
          Integrable (contFourier F) volume →
          eLpNorm (fun x : Fin d → ℝ ↦ Real.sqrt (∑ j : Fin M, ‖contMult (m j) F x‖ ^ 2))
            ((2 * r : ℕ) : ℝ≥0∞) volume ≤
            (A : ℝ≥0∞) * eLpNorm F ((2 * r : ℕ) : ℝ≥0∞) volume) →
      ∀ {f : (Fin d → ℤ) → ℂ}, (Function.support f).Finite →
        eLpNorm (fun n : Fin d → ℤ ↦ Real.sqrt (∑ j : Fin M,
            ‖∑ S ∈ ps.P.powersetCard k,
              discMult (multiFreqMult (blockFreqs d ps S) (m j)) f n‖ ^ 2))
          ((2 * r : ℕ) : ℝ≥0∞) Measure.count ≤
          ((C * A : ℝ≥0) : ℝ≥0∞) * eLpNorm f ((2 * r : ℕ) : ℝ≥0∞) Measure.count := by
  classical
  obtain ⟨Co, hCo⟩ := exists_layer_ortho_vec_le k r hr
  obtain ⟨Ck, hCk⟩ := exists_hilbert_khintchine_upper_even r
  obtain ⟨Cb, hCb⟩ := exists_layer_iwBump_cont_sq_bound d hr k
  let Ctot : ℝ := ((Co : ℝ) * (Ck : ℝ) * (Cb : ℝ)) ^ (1 / (2 * (r : ℝ)))
  refine ⟨⟨Ctot, Real.rpow_nonneg (by positivity) _⟩,
    fun ps {R B} hR hB hR_mod {M} {m} {A} hm_meas hm_bdd hm_supp hcont {f} hf ↦ ?_⟩
  let base : ∀ p, PrimeRes d ps p := fun _ _ ↦ 0
  have h2r_pos : (0 : ℝ) < 2 * (r : ℝ) := by positivity
  have hR_ortho : ∀ U ⊆ ps.P, U.card ≤ 2 * r * k →
      (r : ℝ) * R ≤ 1 / (2 * (ps.blockMod U : ℝ)) := by
    intro U hUP hUc
    have h1 := hR_mod U hUP hUc
    have hQpos : (0 : ℝ) < (ps.blockMod U : ℝ) := Nat.cast_pos.mpr (ps.blockMod_pos hUP)
    have h4r : (4 * r : ℝ) ≤ ((max 16 (4 * r) : ℕ) : ℝ) := by
      exact_mod_cast le_max_right 16 (4 * r)
    rw [le_div_iff₀ (by positivity)]
    have h2 : 2 * (r : ℝ) * R * (ps.blockMod U : ℝ) ≤
        ((max 16 (4 * r) : ℕ) : ℝ) * R * (ps.blockMod U : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hR.le) hQpos.le
    linarith
  have hR_bump : ∀ S ⊆ ps.P, S.card ≤ 2 * k → 16 * R * (ps.blockMod S : ℝ) ≤ 1 := by
    intro S hSP hSc
    have h1 := hR_mod S hSP (hSc.trans (by nlinarith))
    have h16 : (16 : ℝ) ≤ ((max 16 (4 * r) : ℕ) : ℝ) := by
      exact_mod_cast le_max_left 16 (4 * r)
    have hQpos : (0 : ℝ) < (ps.blockMod S : ℝ) := Nat.cast_pos.mpr (ps.blockMod_pos hSP)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h16 hR.le) hQpos.le).trans h1
  have htr := tsum_sq_pow_eq_avg_integral hr ps hR
    (fun U hUP hUc ↦ hR_ortho U hUP (hUc.trans (by nlinarith)))
    hm_meas hm_bdd hm_supp hf base
  have htr_iw := tsum_sq_pow_eq_avg_integral (M := 1) hr ps (R := 2 * R) (B := 1)
    (by positivity)
    (fun U hUP hUc ↦ by
      have h1 := hR_mod U hUP (hUc.trans (by nlinarith))
      have h4r : (4 * r : ℝ) ≤ ((max 16 (4 * r) : ℕ) : ℝ) := by
        exact_mod_cast le_max_right 16 (4 * r)
      have hQpos : (0 : ℝ) < (ps.blockMod U : ℝ) := Nat.cast_pos.mpr (ps.blockMod_pos hUP)
      rw [le_div_iff₀ (by positivity),
        show (r : ℝ) * (2 * R) * (2 * (ps.blockMod U : ℝ)) =
          4 * (r : ℝ) * R * (ps.blockMod U : ℝ) by ring]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4r hR.le) hQpos.le).trans h1)
    (m := fun _ ↦ iwBump d R) (fun _ ↦ (continuous_iwBump d R).aestronglyMeasurable)
    (fun _ ξ ↦ norm_iwBump_le_one d R ξ) (fun _ ξ hξ ↦ iwBump_eq_zero hR hξ) hf base
  have hstep1 := hCo ps hR hR_ortho hm_meas hm_bdd hm_supp hf htr.2.summable
  have hstep3 : ∀ g₀ g,
      ∫ x : Fin d → ℝ, (∑ S ∈ ps.P.powersetCard k, ∑ j : Fin M,
          ‖blockContFunc ps S (m j) f g₀ g x‖ ^ 2) ^ r ≤
        (Ck : ℝ) * (A : ℝ) ^ (2 * r) *
          ∫ x : Fin d → ℝ, (∑ S ∈ ps.P.powersetCard k,
            ‖blockContFunc ps S (iwBump d R) f g₀ g x‖ ^ 2) ^ r := by
    intro g₀ g
    let ι := {S : Finset ℕ // S ∈ ps.P.powersetCard k}
    let F : ι → (Fin d → ℝ) → ℂ := fun S ↦ blockContFunc ps S.1 (iwBump d R) f g₀ g
    have hcm_eq : ∀ (S : ι) (j : Fin M) (x : Fin d → ℝ),
        blockContFunc ps S.1 (m j) f g₀ g x = contMult (m j) (F S) x := fun S j x ↦
      blockContFunc_eq_contMult_iwBump ps S.1 hR (hm_meas j) (hm_bdd j) (hm_supp j) hf g₀ g x
    have hsum_F : ∀ x : Fin d → ℝ,
        (∑ S ∈ ps.P.powersetCard k, ‖blockContFunc ps S (iwBump d R) f g₀ g x‖ ^ 2) ^ r =
          (∑ S : ι, ‖F S x‖ ^ 2) ^ r := fun x ↦ by
      congr 1; exact (Finset.sum_attach (ps.P.powersetCard k) _).symm
    have hsum_M : ∀ x : Fin d → ℝ,
        (∑ S ∈ ps.P.powersetCard k, ∑ j : Fin M, ‖blockContFunc ps S (m j) f g₀ g x‖ ^ 2) ^ r =
          (∑ S : ι, ∑ j : Fin M, ‖contMult (m j) (F S) x‖ ^ 2) ^ r := fun x ↦ by
      congr 1; rw [← Finset.sum_attach (ps.P.powersetCard k)]
      exact Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hcm_eq S j x]
    have hF_L2r : Integrable (fun x : Fin d → ℝ ↦ (∑ S : ι, ‖F S x‖ ^ 2) ^ r) volume := by
      simp_rw [← hsum_F]; simpa only [Fin.sum_univ_one] using htr_iw.1 g₀ g
    have hMF_L2r : Integrable (fun x : Fin d → ℝ ↦
        (∑ S : ι, ∑ j : Fin M, ‖contMult (m j) (F S) x‖ ^ 2) ^ r) volume := by
      simp_rw [← hsum_M]; exact htr.1 g₀ g
    simp_rw [hsum_M, hsum_F]
    exact cont_hilbert_khintchine_even_le (ι := ι) hr hm_meas hm_bdd hcont
      (fun S ↦ (blockContFunc_iwBump_regularity ps S.1 hR hf g₀ g).1)
      (fun S ↦ (blockContFunc_iwBump_regularity ps S.1 hR hf g₀ g).2.1)
      (fun S ↦ (blockContFunc_iwBump_regularity ps S.1 hR hf g₀ g).2.2.1)
      hF_L2r hMF_L2r Ck (fun v ↦ @hCk ι _ _ 1 v)
  have htsum_le : ∑' n : Fin d → ℤ, (∑ j : Fin M,
      ‖∑ S ∈ ps.P.powersetCard k,
        discMult (multiFreqMult (blockFreqs d ps S) (m j)) f n‖ ^ 2) ^ r ≤
      ((Co : ℝ) * (Ck : ℝ) * (Cb : ℝ)) * (A : ℝ) ^ (2 * r) *
        ∑' n : Fin d → ℤ, ‖f n‖ ^ (2 * r) := by
    calc ∑' n : Fin d → ℤ, (∑ j : Fin M,
            ‖∑ S ∈ ps.P.powersetCard k,
              discMult (multiFreqMult (blockFreqs d ps S) (m j)) f n‖ ^ 2) ^ r
        ≤ (Co : ℝ) * finAvg (fun g₀ : BaseRes d ps ↦ finAvgOn ps.P base fun g ↦
            ∫ x : Fin d → ℝ, (∑ S ∈ ps.P.powersetCard k, ∑ j : Fin M,
              ‖blockContFunc ps S (m j) f g₀ g x‖ ^ 2) ^ r) := htr.2.tsum_eq ▸ hstep1
      _ ≤ (Co : ℝ) * finAvg (fun g₀ : BaseRes d ps ↦ finAvgOn ps.P base fun g ↦
            ((Ck : ℝ) * (A : ℝ) ^ (2 * r)) * ∫ x : Fin d → ℝ, (∑ S ∈ ps.P.powersetCard k,
              ‖blockContFunc ps S (iwBump d R) f g₀ g x‖ ^ 2) ^ r) :=
          mul_le_mul_of_nonneg_left (finAvg_mono fun g₀ ↦ finAvgOn_mono _ _ fun g ↦ hstep3 g₀ g)
            (NNReal.coe_nonneg Co)
      _ = (Co : ℝ) * ((Ck : ℝ) * (A : ℝ) ^ (2 * r)) *
            finAvg (fun g₀ : BaseRes d ps ↦ finAvgOn ps.P base fun g ↦
              ∫ x : Fin d → ℝ, (∑ S ∈ ps.P.powersetCard k,
                ‖blockContFunc ps S (iwBump d R) f g₀ g x‖ ^ 2) ^ r) := by
          rw [finAvg_const_mul_pair ps base ((Ck : ℝ) * (A : ℝ) ^ (2 * r)), ← mul_assoc]
      _ ≤ (Co : ℝ) * ((Ck : ℝ) * (A : ℝ) ^ (2 * r)) *
            ((Cb : ℝ) * ∑' n : Fin d → ℤ, ‖f n‖ ^ (2 * r)) :=
          mul_le_mul_of_nonneg_left (hCb ps R hR hR_bump f hf base) (by positivity)
      _ = ((Co : ℝ) * (Ck : ℝ) * (Cb : ℝ)) * (A : ℝ) ^ (2 * r) *
            ∑' n : Fin d → ℤ, ‖f n‖ ^ (2 * r) := by ring
  have hsumm_lhs : Summable (fun n : Fin d → ℤ ↦ (∑ j : Fin M,
      ‖∑ S ∈ ps.P.powersetCard k,
        discMult (multiFreqMult (blockFreqs d ps S) (m j)) f n‖ ^ 2) ^ r) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ pow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) r)
      (fun n ↦ ?_) (htr.2.summable.mul_left (((ps.P.powersetCard k).card : ℝ) ^ r))
    have hsum_le : (∑ j : Fin M, ‖∑ S ∈ ps.P.powersetCard k,
          discMult (multiFreqMult (blockFreqs d ps S) (m j)) f n‖ ^ 2) ≤
        ((ps.P.powersetCard k).card : ℝ) * ∑ S ∈ ps.P.powersetCard k, ∑ j : Fin M,
          ‖discMult (multiFreqMult (blockFreqs d ps S) (m j)) f n‖ ^ 2 := by
      calc _ ≤ ∑ j : Fin M, ((ps.P.powersetCard k).card : ℝ) * ∑ S ∈ ps.P.powersetCard k,
              ‖discMult (multiFreqMult (blockFreqs d ps S) (m j)) f n‖ ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ sq_norm_sum_le_card_mul_sum_sq _ _
        _ = ((ps.P.powersetCard k).card : ℝ) * ∑ j : Fin M, ∑ S ∈ ps.P.powersetCard k,
              ‖discMult (multiFreqMult (blockFreqs d ps S) (m j)) f n‖ ^ 2 := by
            rw [← Finset.mul_sum]
        _ = _ := by rw [Finset.sum_comm]
    exact (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_le r).trans
      (le_of_eq (mul_pow _ _ _))
  have hsumm_f : Summable (fun n : Fin d → ℤ ↦ ‖f n‖ ^ (2 * r)) :=
    summable_of_ne_finset_zero (s := hf.toFinset) fun n hn ↦ by
      have h0 : f n = 0 := Function.notMem_support.mp fun h ↦ hn (hf.mem_toFinset.mpr h)
      rw [h0, norm_zero, zero_pow (by omega)]
  have hp0 : ((2 * r : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show 2 * r ≠ 0 by omega)
  have hpt : ((2 * r : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have htoR : (((2 * r : ℕ) : ℝ≥0∞)).toReal = 2 * (r : ℝ) := by simp
  rw [eLpNorm_count_eq_tsum_rpow _ hp0 hpt, eLpNorm_count_eq_tsum_rpow _ hp0 hpt, htoR]
  have hL_eq : (∑' n : Fin d → ℤ, ‖Real.sqrt (∑ j : Fin M,
      ‖∑ S ∈ ps.P.powersetCard k,
        discMult (multiFreqMult (blockFreqs d ps S) (m j)) f n‖ ^ 2)‖ₑ ^ (2 * (r : ℝ))) =
      ENNReal.ofReal (∑' n : Fin d → ℤ, (∑ j : Fin M,
        ‖∑ S ∈ ps.P.powersetCard k,
          discMult (multiFreqMult (blockFreqs d ps S) (m j)) f n‖ ^ 2) ^ r) := by
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun _ ↦ pow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) r) hsumm_lhs]
    refine tsum_congr fun n ↦ ?_
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) h2r_pos.le]
    congr 1
    have hcast : (2 * (r : ℝ)) = ((2 * r : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, Real.rpow_natCast, pow_mul, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hR_eq : (∑' n : Fin d → ℤ, ‖f n‖ₑ ^ (2 * (r : ℝ))) =
      ENNReal.ofReal (∑' n : Fin d → ℤ, ‖f n‖ ^ (2 * r)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ pow_nonneg (norm_nonneg _) _) hsumm_f]
    refine tsum_congr fun n ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) h2r_pos.le]
    congr 1
    have hcast : (2 * (r : ℝ)) = ((2 * r : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, Real.rpow_natCast]
  rw [hL_eq, hR_eq]
  have henn := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal htsum_le)
    (by positivity : (0 : ℝ) ≤ 1 / (2 * (r : ℝ)))
  refine henn.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  congr 1
  rw [← ENNReal.ofReal_coe_nnreal]
  change ENNReal.ofReal ((Co : ℝ) * (Ck : ℝ) * (Cb : ℝ)) ^ (1 / (2 * (r : ℝ))) *
      ENNReal.ofReal ((A : ℝ) ^ (2 * r)) ^ (1 / (2 * (r : ℝ))) =
    ENNReal.ofReal (Ctot * (A : ℝ))
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (pow_nonneg (NNReal.coe_nonneg A) _) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hA_back : ((A : ℝ) ^ (2 * r)) ^ (1 / (2 * (r : ℝ))) = (A : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (NNReal.coe_nonneg A)]
    have hcast : ((2 * r : ℕ) : ℝ) * (1 / (2 * (r : ℝ))) = 1 := by
      push_cast; field_simp [h2r_pos.ne']
    rw [hcast, Real.rpow_one]
  rw [hA_back]

/-! ### 3. Dual Even-Exponent Layer Bound & Finite-Box Duality for `q = 2r / (2r - 1)` -/

/-- **Layerwise adjoint multi-frequency bound at even exponents `2r` (`r ≥ 2`)**, assuming the
continuous `L^{2r/(2r-1)}(ℝ^d)` Hilbert-valued hypothesis. -/
public theorem exists_layer_adjoint_even_le (d r k : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℝ≥0, ∀ (ps : PrimeGrid) {R B : ℝ}, 0 < R → 0 ≤ B →
      (∀ U ⊆ ps.P, U.card ≤ 2 * r * k →
        ((max 16 (4 * r) : ℕ) : ℝ) * R * (ps.blockMod U : ℝ) ≤ 1) →
      ∀ {M : ℕ} {m : Fin M → (Fin d → ℝ) → ℂ} {A : ℝ≥0},
        (∀ j, AEStronglyMeasurable (m j) volume) →
        (∀ j ξ, ‖m j ξ‖ ≤ B) →
        (∀ j ξ, (∃ i : Fin d, R ≤ |ξ i|) → m j ξ = 0) →
        (∀ F : (Fin d → ℝ) → ℂ, Continuous F → Integrable F volume →
          Integrable (contFourier F) volume →
          eLpNorm (fun x : Fin d → ℝ ↦ Real.sqrt (∑ j : Fin M, ‖contMult (m j) F x‖ ^ 2))
            (ENNReal.ofReal ((2 * (r : ℝ)) / (2 * (r : ℝ) - 1))) volume ≤
            (A : ℝ≥0∞) *
              eLpNorm F (ENNReal.ofReal ((2 * (r : ℝ)) / (2 * (r : ℝ) - 1))) volume) →
      ∀ {g : Fin M → (Fin d → ℤ) → ℂ}, (∀ j, (Function.support (g j)).Finite) →
        Summable (fun n : Fin d → ℤ ↦
          ‖∑ S ∈ ps.P.powersetCard k, ∑ j : Fin M,
            discMult (multiFreqMult (blockFreqs d ps S)
              (fun ξ ↦ starRingEnd ℂ (m j ξ))) (g j) n‖ ^ (2 * r)) ∧
        ∑' n : Fin d → ℤ,
          ‖∑ S ∈ ps.P.powersetCard k, ∑ j : Fin M,
            discMult (multiFreqMult (blockFreqs d ps S)
              (fun ξ ↦ starRingEnd ℂ (m j ξ))) (g j) n‖ ^ (2 * r) ≤
        (C : ℝ) * (A : ℝ) ^ (2 * r) *
          ∑' n : Fin d → ℤ, (∑ j : Fin M, ‖g j n‖ ^ 2) ^ r := by
  classical
  have hr1 : 1 ≤ r := by omega
  obtain ⟨Co, hCo⟩ := exists_layer_ortho_dual_le k r hr1
  obtain ⟨Ck, hCk⟩ := exists_hilbert_khintchine_upper_even r
  obtain ⟨Cv, hCv⟩ := exists_layer_iwBump_cont_vec_bound d hr1 k
  refine ⟨Co * Ck * Cv,
    fun ps {R B} hR hB hR_mod {M} {m} {A} hm_meas hm_bdd hm_supp hcont_q {g} hg ↦ ?_⟩
  let base : ∀ p, PrimeRes d ps p := fun _ _ ↦ 0
  let mC : Fin M → (Fin d → ℝ) → ℂ := fun j ξ ↦ starRingEnd ℂ (m j ξ)
  have hmC_meas : ∀ j, AEStronglyMeasurable (mC j) volume := fun j ↦
    Complex.continuous_conj.comp_aestronglyMeasurable (hm_meas j)
  have hmC_bdd : ∀ j ξ, ‖mC j ξ‖ ≤ B := fun j ξ ↦ by
    dsimp only [mC]; rw [Complex.norm_conj]; exact hm_bdd j ξ
  have hmC_supp : ∀ j ξ, (∃ i : Fin d, R ≤ |ξ i|) → mC j ξ = 0 := fun j ξ hξ ↦ by
    dsimp only [mC]; rw [hm_supp j ξ hξ, map_zero]
  have hR_ortho : ∀ U ⊆ ps.P, U.card ≤ 2 * r * k →
      (r : ℝ) * R ≤ 1 / (2 * (ps.blockMod U : ℝ)) := by
    intro U hUP hUc
    have h1 := hR_mod U hUP hUc
    have hQpos : (0 : ℝ) < (ps.blockMod U : ℝ) := Nat.cast_pos.mpr (ps.blockMod_pos hUP)
    have h4r : (4 * r : ℝ) ≤ ((max 16 (4 * r) : ℕ) : ℝ) := by
      exact_mod_cast le_max_right 16 (4 * r)
    rw [le_div_iff₀ (by positivity)]
    have h2 : 2 * (r : ℝ) * R * (ps.blockMod U : ℝ) ≤
        ((max 16 (4 * r) : ℕ) : ℝ) * R * (ps.blockMod U : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hR.le) hQpos.le
    linarith
  have hR_bump : ∀ S ⊆ ps.P, S.card ≤ 2 * k → 16 * R * (ps.blockMod S : ℝ) ≤ 1 := by
    intro S hSP hSc
    have h1 := hR_mod S hSP (hSc.trans (by nlinarith))
    have h16 : (16 : ℝ) ≤ ((max 16 (4 * r) : ℕ) : ℝ) := by
      exact_mod_cast le_max_left 16 (4 * r)
    have hQpos : (0 : ℝ) < (ps.blockMod S : ℝ) := Nat.cast_pos.mpr (ps.blockMod_pos hSP)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h16 hR.le) hQpos.le).trans h1
  let idxSet : Finset (Fin r → Finset ℕ) := Fintype.piFinset fun _ : Fin r ↦ ps.P.powersetCard k
  have htuple : ∀ S ∈ idxSet,
      (∀ g₀ g', Integrable (fun x : Fin d → ℝ ↦
        ∏ t : Fin r, ‖∑ j : Fin M, blockContFunc ps (S t) (mC j) (g j) g₀ g' x‖ ^ 2) volume) ∧
      HasSum (fun n : Fin d → ℤ ↦ ∏ t : Fin r, ‖∑ j : Fin M,
          discMult (multiFreqMult (blockFreqs d ps (S t)) (mC j)) (g j) n‖ ^ 2)
        (finAvg fun g₀ : BaseRes d ps ↦ finAvgOn ps.P base fun g' ↦
          ∫ x : Fin d → ℝ, ∏ t : Fin r,
            ‖∑ j : Fin M, blockContFunc ps (S t) (mC j) (g j) g₀ g' x‖ ^ 2) := by
    intro S hS
    have hSP : ∀ t, S t ⊆ ps.P := fun t ↦
      (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hS t)).1
    have hUcard : (Finset.univ.biUnion S).card ≤ 2 * r * k := by
      calc (Finset.univ.biUnion S).card
          ≤ ∑ t : Fin r, (S t).card := Finset.card_biUnion_le
        _ = ∑ _t : Fin r, k := Finset.sum_congr rfl fun t _ ↦
            (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hS t)).2
        _ ≤ 2 * r * k := by simp; nlinarith
    exact tsum_prod_dual_blockFreqs_eq_avg_integral hr1 ps hSP hR
      (hR_ortho _ (Finset.biUnion_subset.mpr fun t _ ↦ hSP t) hUcard)
      hmC_meas hmC_bdd hmC_supp hg base
  have hsum_all := hasSum_sum fun S hS ↦ (htuple S hS).2
  have hexp_d : ∀ n : Fin d → ℤ, (∑ S ∈ ps.P.powersetCard k,
        ‖∑ j : Fin M, discMult (multiFreqMult (blockFreqs d ps S) (mC j)) (g j) n‖ ^ 2) ^ r =
      ∑ S ∈ idxSet, ∏ t : Fin r,
        ‖∑ j : Fin M, discMult (multiFreqMult (blockFreqs d ps (S t)) (mC j)) (g j) n‖ ^ 2 :=
    fun n ↦ Finset.sum_pow' _ _ _
  have hexp_c : ∀ g₀ g' x, (∑ S ∈ ps.P.powersetCard k,
        ‖∑ j : Fin M, blockContFunc ps S (mC j) (g j) g₀ g' x‖ ^ 2) ^ r =
      ∑ S ∈ idxSet, ∏ t : Fin r,
        ‖∑ j : Fin M, blockContFunc ps (S t) (mC j) (g j) g₀ g' x‖ ^ 2 :=
    fun g₀ g' x ↦ Finset.sum_pow' _ _ _
  have hint_c : ∀ g₀ g', Integrable (fun x : Fin d → ℝ ↦ (∑ S ∈ ps.P.powersetCard k,
      ‖∑ j : Fin M, blockContFunc ps S (mC j) (g j) g₀ g' x‖ ^ 2) ^ r) volume := fun g₀ g' ↦ by
    simp_rw [hexp_c g₀ g']
    exact integrable_finsetSum idxSet fun S hS ↦ (htuple S hS).1 g₀ g'
  have htsum_eq : HasSum (fun n : Fin d → ℤ ↦ (∑ S ∈ ps.P.powersetCard k,
        ‖∑ j : Fin M, discMult (multiFreqMult (blockFreqs d ps S) (mC j)) (g j) n‖ ^ 2) ^ r)
      (finAvg fun g₀ : BaseRes d ps ↦ finAvgOn ps.P base fun g' ↦
        ∫ x : Fin d → ℝ, (∑ S ∈ ps.P.powersetCard k,
          ‖∑ j : Fin M, blockContFunc ps S (mC j) (g j) g₀ g' x‖ ^ 2) ^ r) := by
    have hrhs_eq : (∑ S ∈ idxSet, finAvg fun g₀ : BaseRes d ps ↦ finAvgOn ps.P base fun g' ↦
        ∫ x : Fin d → ℝ, ∏ t : Fin r,
          ‖∑ j : Fin M, blockContFunc ps (S t) (mC j) (g j) g₀ g' x‖ ^ 2) =
        finAvg fun g₀ : BaseRes d ps ↦ finAvgOn ps.P base fun g' ↦
          ∫ x : Fin d → ℝ, (∑ S ∈ ps.P.powersetCard k,
            ‖∑ j : Fin M, blockContFunc ps S (mC j) (g j) g₀ g' x‖ ^ 2) ^ r := by
      simp_rw [hexp_c]
      have hsw : ∀ g₀ g', (∫ x : Fin d → ℝ, ∑ S ∈ idxSet, ∏ t : Fin r,
          ‖∑ j : Fin M, blockContFunc ps (S t) (mC j) (g j) g₀ g' x‖ ^ 2) =
          ∑ S ∈ idxSet, ∫ x : Fin d → ℝ, ∏ t : Fin r,
            ‖∑ j : Fin M, blockContFunc ps (S t) (mC j) (g j) g₀ g' x‖ ^ 2 := fun g₀ g' ↦
        integral_finsetSum idxSet fun S hS ↦ (htuple S hS).1 g₀ g'
      simp_rw [hsw]
      change ∑ S ∈ idxSet, (Fintype.card (BaseRes d ps) : ℝ)⁻¹ * ∑ g₀ : BaseRes d ps,
          (Fintype.card ((p : ps.P) → PrimeRes d ps p.1) : ℝ)⁻¹ *
            ∑ gP : (p : ps.P) → PrimeRes d ps p.1, _ =
        (Fintype.card (BaseRes d ps) : ℝ)⁻¹ * ∑ g₀ : BaseRes d ps,
          (Fintype.card ((p : ps.P) → PrimeRes d ps p.1) : ℝ)⁻¹ *
            ∑ gP : (p : ps.P) → PrimeRes d ps p.1, ∑ S ∈ idxSet, _
      rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
      refine Finset.sum_congr rfl fun g₀ _ ↦ ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
    rw [← hrhs_eq]
    exact hsum_all.congr_fun fun n ↦ hexp_d n
  have hstep1 := hCo ps hR hR_ortho hmC_meas hmC_bdd hmC_supp hg htsum_eq.summable
  have hstep3 : ∀ g₀ g',
      ∫ x : Fin d → ℝ, (∑ S ∈ ps.P.powersetCard k,
          ‖∑ j : Fin M, blockContFunc ps S (mC j) (g j) g₀ g' x‖ ^ 2) ^ r ≤
        (Ck : ℝ) * (A : ℝ) ^ (2 * r) *
          ∫ x : Fin d → ℝ, (∑ S ∈ ps.P.powersetCard k, ∑ j : Fin M,
            ‖blockContFunc ps S (iwBump d R) (g j) g₀ g' x‖ ^ 2) ^ r := by
    intro g₀ g'
    let ι := {S : Finset ℕ // S ∈ ps.P.powersetCard k}
    let H_S : ι → (Fin d → ℝ) → ℂ := fun S x ↦
      ∑ j : Fin M, blockContFunc ps S.1 (mC j) (g j) g₀ g' x
    let B_Sj : ι → Fin M → (Fin d → ℝ) → ℂ := fun S j x ↦
      blockContFunc ps S.1 (iwBump d R) (g j) g₀ g' x
    let gSpec : ι → Fin M → (Fin d → ℝ) → ℂ := fun S j ξ ↦
      blockContSpec ps S.1 (iwBump d R) (g j) g₀ g' ξ
    have hsp_props : ∀ (S : ι) (j : Fin M),
        AEStronglyMeasurable (gSpec S j) volume ∧
        (∃ C : ℝ, ∀ ξ, ‖gSpec S j ξ‖ ≤ C) ∧
        (∀ ξ, (∃ i : Fin d, 2 * R ≤ |ξ i|) → gSpec S j ξ = 0) := fun S j ↦
      blockContSpec_meas_bdd_supp ps S.1 (R := 2 * R) (B := 1)
        (continuous_iwBump d R).aestronglyMeasurable (norm_iwBump_le_one d R)
        (fun ξ hξ ↦ iwBump_eq_zero hR hξ) (hg j) g₀ g'
    choose Csp hCsp using fun S j ↦ (hsp_props S j).2.1
    let Bg : ℝ := ∑ S : ι, ∑ j : Fin M, max (Csp S j) 0
    have hBg0 : 0 ≤ Bg :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
    have hB_inv : ∀ S j x, B_Sj S j x = contFourierInv (gSpec S j) x := fun S j x ↦
      blockContFunc_eq_contFourierInv ps S.1 (by positivity : 0 < 2 * R)
        (continuous_iwBump d R).aestronglyMeasurable (norm_iwBump_le_one d R)
        (fun ξ hξ ↦ iwBump_eq_zero hR hξ) (hg j) g₀ g' x
    have hH_inv : ∀ S j x, blockContFunc ps S.1 (mC j) (g j) g₀ g' x =
        contFourierInv (fun ξ ↦ starRingEnd ℂ (m j ξ) * gSpec S j ξ) x := fun S j x ↦ by
      rw [blockContFunc_eq_contMult_iwBump ps S.1 hR (hmC_meas j) (hmC_bdd j) (hmC_supp j)
        (hg j) g₀ g' x]
      change contFourierInv (fun ξ ↦ starRingEnd ℂ (m j ξ) *
        contFourier (blockContFunc ps S.1 (iwBump d R) (g j) g₀ g') ξ) x = _
      congr 1; funext ξ
      rw [(blockContFunc_iwBump_regularity ps S.1 hR (hg j) g₀ g').2.2.2 ξ]
    let gEps (ε : ι → Bool) (j : Fin M) (ξ : Fin d → ℝ) : ℂ :=
      ∑ S : ι, radSign (ε S) * gSpec S j ξ
    have hgEps_meas : ∀ ε j, AEStronglyMeasurable (gEps ε j) volume := fun ε j ↦
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun S _ ↦
        (hsp_props S j).1.const_mul (radSign (ε S))
    have hgEps_bdd : ∀ ε j ξ, ‖gEps ε j ξ‖ ≤ Bg := fun ε j ξ ↦ by
      calc ‖∑ S : ι, radSign (ε S) * gSpec S j ξ‖
          ≤ ∑ S : ι, ‖radSign (ε S) * gSpec S j ξ‖ := norm_sum_le _ _
        _ ≤ ∑ S : ι, max (Csp S j) 0 := Finset.sum_le_sum fun S _ ↦ by
            rw [norm_mul, norm_radSign_layer, one_mul]
            exact (hCsp S j ξ).trans (le_max_left _ _)
        _ ≤ Bg := Finset.sum_le_sum fun S _ ↦
            Finset.single_le_sum (f := fun j' ↦ max (Csp S j') 0)
              (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ j)
    have hgEps_supp : ∀ ε j ξ, (∃ i : Fin d, 2 * R ≤ |ξ i|) → gEps ε j ξ = 0 := fun ε j ξ hξ ↦
      Finset.sum_eq_zero fun S _ ↦ by rw [(hsp_props S j).2.2 ξ hξ, mul_zero]
    have hcf_lin : ∀ (h_fam : ι → (Fin d → ℝ) → ℂ),
        (∀ S, AEStronglyMeasurable (h_fam S) volume) →
        (∀ S, ∃ C : ℝ, ∀ ξ, ‖h_fam S ξ‖ ≤ C) →
        (∀ S ξ, (∃ i : Fin d, 2 * R ≤ |ξ i|) → h_fam S ξ = 0) →
        ∀ (c : ι → ℂ) (x : Fin d → ℝ),
          contFourierInv (fun ξ ↦ ∑ S : ι, c S * h_fam S ξ) x =
            ∑ S : ι, c S * contFourierInv (h_fam S) x := by
      intro h_fam hfm hfb hfs c x
      change ∫ ξ : Fin d → ℝ, (∑ S : ι, c S * h_fam S ξ) *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) =
        ∑ S : ι, c S * ∫ ξ : Fin d → ℝ, h_fam S ξ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))
      have hEc : Continuous fun ξ : Fin d → ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) := by
        fun_prop
      have hE1 : ∀ ξ : Fin d → ℝ,
          ‖Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))‖ = 1 :=
        fun ξ ↦ by
          simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using
            norm_exp_phase_layer (2 * Real.pi) x ξ
      simp_rw [Finset.sum_mul]
      rw [integral_finsetSum Finset.univ fun S _ ↦ by
        obtain ⟨Cs, hCs⟩ := hfb S
        exact integrable_of_bdd_supp_layer (R := 2 * R) (B := ‖c S‖ * max Cs 0)
          (((hfm S).const_mul (c S)).mul hEc.aestronglyMeasurable)
          (fun ξ ↦ by
            rw [norm_mul, hE1, mul_one, norm_mul]
            exact mul_le_mul_of_nonneg_left ((hCs ξ).trans (le_max_left _ _)) (norm_nonneg _))
          (fun ξ hξ ↦ by rw [hfs S ξ hξ, mul_zero, zero_mul])]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun ξ ↦ mul_assoc _ _ _)
    have hGeps_eq : ∀ ε j x,
        contFourierInv (gEps ε j) x = ∑ S : ι, radSign (ε S) * B_Sj S j x := fun ε j x ↦ by
      simp_rw [hB_inv]
      exact hcf_lin (fun S ↦ gSpec S j) (fun S ↦ (hsp_props S j).1) (fun S ↦ (hsp_props S j).2.1)
        (fun S ↦ (hsp_props S j).2.2) (fun S ↦ radSign (ε S)) x
    have hHeps_eq : ∀ ε x,
        ∑ j : Fin M, contFourierInv (fun ξ ↦ starRingEnd ℂ (m j ξ) * gEps ε j ξ) x =
          ∑ S : ι, radSign (ε S) * H_S S x := fun ε x ↦ by
      have hterm : ∀ j : Fin M,
          contFourierInv (fun ξ ↦ starRingEnd ℂ (m j ξ) * gEps ε j ξ) x =
            ∑ S : ι, radSign (ε S) * blockContFunc ps S.1 (mC j) (g j) g₀ g' x := fun j ↦ by
        simp_rw [hH_inv]
        have hrew : (fun ξ ↦ starRingEnd ℂ (m j ξ) * gEps ε j ξ) =
            fun ξ ↦ ∑ S : ι, radSign (ε S) * (starRingEnd ℂ (m j ξ) * gSpec S j ξ) :=
          funext fun ξ ↦ by
            dsimp only [gEps]; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun S _ ↦ by ring
        rw [hrew]
        exact hcf_lin (fun S ξ ↦ starRingEnd ℂ (m j ξ) * gSpec S j ξ)
          (fun S ↦ (hmC_meas j).mul (hsp_props S j).1)
          (fun S ↦ ⟨B * max (Csp S j) 0, fun ξ ↦ by
            rw [norm_mul, Complex.norm_conj]
            exact mul_le_mul (hm_bdd j ξ) ((hCsp S j ξ).trans (le_max_left _ _))
              (norm_nonneg _) hB⟩)
          (fun S ξ hξ ↦ by rw [(hsp_props S j).2.2 ξ hξ, mul_zero])
          (fun S ↦ radSign (ε S)) x
      simp_rw [hterm]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun S _ ↦ (Finset.mul_sum _ _ _).symm
    have hstep_eps : ∀ ε : ι → Bool,
        ∫ x : Fin d → ℝ, ‖∑ S : ι, radSign (ε S) * H_S S x‖ ^ (2 * r) ≤
          (A : ℝ) ^ (2 * r) * ∫ x : Fin d → ℝ,
            (∑ j : Fin M, ‖∑ S : ι, radSign (ε S) * B_Sj S j x‖ ^ 2) ^ r := fun ε ↦ by
      have hb := contMult_dual_even_le hr hR hB hBg0 hm_meas hm_bdd hm_supp hcont_q
        (hgEps_meas ε) (hgEps_bdd ε) (hgEps_supp ε)
      simpa only [hHeps_eq, hGeps_eq] using hb
    have hH_L2r : Integrable (fun x : Fin d → ℝ ↦ (∑ S : ι, ‖H_S S x‖ ^ 2) ^ r) volume := by
      have hrew : (fun x : Fin d → ℝ ↦ (∑ S : ι, ‖H_S S x‖ ^ 2) ^ r) =
          fun x ↦ (∑ S ∈ ps.P.powersetCard k,
            ‖∑ j : Fin M, blockContFunc ps S (mC j) (g j) g₀ g' x‖ ^ 2) ^ r :=
        funext fun x ↦ congrArg (· ^ r)
          (Finset.sum_attach (ps.P.powersetCard k)
            (fun S ↦ ‖∑ j : Fin M, blockContFunc ps S (mC j) (g j) g₀ g' x‖ ^ 2))
      rw [hrew]; exact hint_c g₀ g'
    have hB_L2r : Integrable (fun x : Fin d → ℝ ↦
        (∑ S : ι, ∑ j : Fin M, ‖B_Sj S j x‖ ^ 2) ^ r) volume := by
      have hB_int_k : ∀ (S : ι) (j : Fin M),
          Integrable (fun x : Fin d → ℝ ↦ ‖B_Sj S j x‖ ^ (2 * r)) volume := fun S j ↦ by
        have hreg := blockContFunc_iwBump_regularity ps S.1 hR (hg j) g₀ g'
        have hvol_le : ∀ x, ‖B_Sj S j x‖ ≤ (4 * R) ^ d * max (Csp S j) 0 := fun x ↦ by
          rw [hB_inv S j x]
          have hv : volume (symmCube d (2 * R)) ≠ ⊤ := by
            rw [volume_symmCube_eq_layer]
            exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
          have hdom : Integrable
              (Set.indicator (symmCube d (2 * R)) (fun _ : Fin d → ℝ ↦ max (Csp S j) 0)) volume :=
            (integrable_indicator_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)).mpr
              (integrableOn_const hv)
          calc ‖contFourierInv (gSpec S j) x‖
              ≤ ∫ ξ : Fin d → ℝ, ‖gSpec S j ξ *
                  Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))‖ :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ ξ : Fin d → ℝ,
                  Set.indicator (symmCube d (2 * R)) (fun _ ↦ max (Csp S j) 0) ξ :=
                integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hdom
                  (ae_of_all _ fun ξ ↦ by
                    dsimp only
                    by_cases hξ : ξ ∈ symmCube d (2 * R)
                    · rw [Set.indicator_of_mem hξ, norm_mul]
                      have h1 : ‖Complex.exp (2 * Real.pi * Complex.I *
                          ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))‖ = 1 := by
                        simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using
                          norm_exp_phase_layer (2 * Real.pi) x ξ
                      rw [h1, mul_one]; exact (hCsp S j ξ).trans (le_max_left _ _)
                    · have hex : ∃ i, 2 * R ≤ |ξ i| := by
                        by_contra hall; push Not at hall
                        exact hξ fun i _ ↦ abs_le.mp (hall i).le
                      rw [Set.indicator_of_notMem hξ, (hsp_props S j).2.2 ξ hex, zero_mul,
                        norm_zero])
            _ = (4 * R) ^ d * max (Csp S j) 0 := by
                rw [integral_indicator (show MeasurableSet (symmCube d (2 * R)) from
                      MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc),
                  setIntegral_const, smul_eq_mul, Measure.real_def,
                  volume_symmCube_eq_layer,
                  ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
                  show 2 * (2 * R) = 4 * R by ring]
        refine (hreg.2.1.norm.const_mul (((4 * R) ^ d * max (Csp S j) 0) ^ (2 * r - 1))).mono'
          (hreg.1.norm.pow (2 * r)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
        calc ‖B_Sj S j x‖ ^ (2 * r)
            = ‖B_Sj S j x‖ ^ (2 * r - 1) * ‖B_Sj S j x‖ := by
              rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * r)]
          _ ≤ ((4 * R) ^ d * max (Csp S j) 0) ^ (2 * r - 1) * ‖B_Sj S j x‖ :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hvol_le x) _)
                (norm_nonneg _)
      have hcont_B : Continuous fun x : Fin d → ℝ ↦
          (∑ S : ι, ∑ j : Fin M, ‖B_Sj S j x‖ ^ 2) ^ r :=
        (continuous_finsetSum Finset.univ fun S _ ↦
          continuous_finsetSum Finset.univ fun j _ ↦
            (blockContFunc_iwBump_regularity ps S.1 hR (hg j) g₀ g').1.norm.pow 2).pow r
      let Ntot : ℝ := ((Fintype.card ι * M : ℕ) : ℝ)
      refine ((integrable_finsetSum Finset.univ fun S _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ hB_int_k S j).const_mul
            (Ntot ^ (r - 1))).mono' hcont_B.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (pow_nonneg (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) r)]
      have hpow_sum := Real.rpow_sum_le_const_mul_sum_rpow (s := (Finset.univ : Finset (ι × Fin M)))
        (fun p : ι × Fin M ↦ ‖B_Sj p.1 p.2 x‖ ^ 2)
        (by exact_mod_cast hr1 : (1 : ℝ) ≤ (r : ℝ))
      have hcard_p : ((Finset.univ : Finset (ι × Fin M)).card : ℝ) = Ntot := by simp [Ntot]
      have hsub : ((r : ℝ) - 1) = ((r - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hr1]; simp
      have habs : ∀ p : ι × Fin M, |‖B_Sj p.1 p.2 x‖ ^ 2| = ‖B_Sj p.1 p.2 x‖ ^ 2 :=
        fun _ ↦ abs_of_nonneg (sq_nonneg _)
      simp only [habs, Real.rpow_natCast, hcard_p, hsub] at hpow_sum
      simpa only [Fintype.sum_prod_type, ← pow_mul] using hpow_sum
    have hHeps_int : ∀ ε : ι → Bool, Integrable (fun x : Fin d → ℝ ↦
        ‖∑ S : ι, radSign (ε S) * H_S S x‖ ^ (2 * r)) volume := fun ε ↦ by
      have hcS : ∀ S : ι, Continuous (H_S S) := fun S ↦
        continuous_finsetSum Finset.univ fun j _ ↦ by
          have hint : Integrable (fun ξ ↦ starRingEnd ℂ (m j ξ) * gSpec S j ξ) volume :=
            integrable_of_bdd_supp_layer (R := 2 * R) (B := B * max (Csp S j) 0)
              ((hmC_meas j).mul (hsp_props S j).1)
              (fun ξ ↦ by
                rw [norm_mul, Complex.norm_conj]
                exact mul_le_mul (hm_bdd j ξ) ((hCsp S j ξ).trans (le_max_left _ _))
                  (norm_nonneg _) hB)
              (fun ξ hξ ↦ by rw [(hsp_props S j).2.2 ξ hξ, mul_zero])
          have hreg : Continuous (fun x ↦ contFourierInv (fun ξ ↦
              starRingEnd ℂ (m j ξ) * gSpec S j ξ) x) :=
            continuous_of_dominated (bound := fun ξ ↦ ‖starRingEnd ℂ (m j ξ) * gSpec S j ξ‖)
              (fun x ↦ hint.aestronglyMeasurable.mul
                (show Continuous fun ξ : Fin d → ℝ ↦
                  Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))
                  by fun_prop).aestronglyMeasurable)
              (fun x ↦ ae_of_all _ fun ξ ↦ by
                rw [norm_mul]
                have h1 : ‖Complex.exp (2 * Real.pi * Complex.I *
                    ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))‖ = 1 := by
                  simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using
                    norm_exp_phase_layer (2 * Real.pi) x ξ
                rw [h1, mul_one])
              hint.norm (ae_of_all _ fun ξ ↦ continuous_const.mul (by fun_prop))
          simpa only [← hH_inv S j] using hreg
      have hcont_H : Continuous fun x : Fin d → ℝ ↦ ‖∑ S : ι, radSign (ε S) * H_S S x‖ ^ (2 * r) :=
        (continuous_finsetSum Finset.univ fun S _ ↦ continuous_const.mul (hcS S)).norm.pow _
      refine (hH_L2r.const_mul ((Fintype.card ι : ℝ) ^ r)).mono' hcont_H.aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), pow_mul]
      have hsq : ‖∑ S : ι, radSign (ε S) * H_S S x‖ ^ 2 ≤
          (Fintype.card ι : ℝ) * ∑ S : ι, ‖H_S S x‖ ^ 2 := by
        have h := sq_norm_sum_le_card_mul_sum_sq Finset.univ (fun S ↦ radSign (ε S) * H_S S x)
        simpa only [Finset.card_univ, norm_mul, norm_radSign_layer, one_mul] using h
      exact (pow_le_pow_left₀ (sq_nonneg _) hsq r).trans (le_of_eq (mul_pow _ _ _))
    have hBeps_int : ∀ ε : ι → Bool, Integrable (fun x : Fin d → ℝ ↦
        (∑ j : Fin M, ‖∑ S : ι, radSign (ε S) * B_Sj S j x‖ ^ 2) ^ r) volume := fun ε ↦ by
      have hcont_Be : Continuous fun x : Fin d → ℝ ↦
          (∑ j : Fin M, ‖∑ S : ι, radSign (ε S) * B_Sj S j x‖ ^ 2) ^ r :=
        (continuous_finsetSum Finset.univ fun j _ ↦
          (continuous_finsetSum Finset.univ fun S _ ↦
            continuous_const.mul
              (blockContFunc_iwBump_regularity ps S.1 hR (hg j) g₀ g').1).norm.pow 2).pow r
      refine (hB_L2r.const_mul ((Fintype.card ι : ℝ) ^ r)).mono' hcont_Be.aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) r)]
      have hsum_le : ∑ j : Fin M, ‖∑ S : ι, radSign (ε S) * B_Sj S j x‖ ^ 2 ≤
          (Fintype.card ι : ℝ) * ∑ S : ι, ∑ j : Fin M, ‖B_Sj S j x‖ ^ 2 := by
        calc _ ≤ ∑ j : Fin M, (Fintype.card ι : ℝ) * ∑ S : ι, ‖B_Sj S j x‖ ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ by
                have h := sq_norm_sum_le_card_mul_sum_sq Finset.univ
                  (fun S ↦ radSign (ε S) * B_Sj S j x)
                simpa only [Finset.card_univ, norm_mul, norm_radSign_layer, one_mul] using h
          _ = (Fintype.card ι : ℝ) * ∑ j : Fin M, ∑ S : ι, ‖B_Sj S j x‖ ^ 2 := by
              rw [← Finset.mul_sum]
          _ = _ := by rw [Finset.sum_comm]
      exact (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_le r).trans
        (le_of_eq (mul_pow _ _ _))
    have hsum_H_eq : ∀ x, (∑ S ∈ ps.P.powersetCard k,
          ‖∑ j : Fin M, blockContFunc ps S (mC j) (g j) g₀ g' x‖ ^ 2) ^ r =
        (∑ S : ι, ‖H_S S x‖ ^ 2) ^ r := fun x ↦ by
      congr 1; exact (Finset.sum_attach (ps.P.powersetCard k) _).symm
    have hsum_B_eq : ∀ x, (∑ S ∈ ps.P.powersetCard k, ∑ j : Fin M,
          ‖blockContFunc ps S (iwBump d R) (g j) g₀ g' x‖ ^ 2) ^ r =
        (∑ S : ι, ∑ j : Fin M, ‖B_Sj S j x‖ ^ 2) ^ r := fun x ↦ by
      congr 1; exact (Finset.sum_attach (ps.P.powersetCard k) _).symm
    simp_rw [hsum_H_eq, hsum_B_eq]
    calc ∫ x : Fin d → ℝ, (∑ S : ι, ‖H_S S x‖ ^ 2) ^ r
        ≤ ∫ x : Fin d → ℝ, finAvg (fun ε : ι → Bool ↦
            ‖∑ S : ι, radSign (ε S) * H_S S x‖ ^ (2 * r)) :=
          integral_mono hH_L2r
            ((integrable_finsetSum Finset.univ fun ε _ ↦ hHeps_int ε).const_mul _) fun x ↦ by
              simpa only [Fin.sum_univ_one, pow_mul] using
                hilbert_khintchine_lower_even (M := 1) (v := fun S _ ↦ H_S S x) r
      _ = finAvg (fun ε : ι → Bool ↦
            ∫ x : Fin d → ℝ, ‖∑ S : ι, radSign (ε S) * H_S S x‖ ^ (2 * r)) :=
          integral_finAvg_bool _ hHeps_int
      _ ≤ finAvg (fun ε : ι → Bool ↦ (A : ℝ) ^ (2 * r) * ∫ x : Fin d → ℝ,
            (∑ j : Fin M, ‖∑ S : ι, radSign (ε S) * B_Sj S j x‖ ^ 2) ^ r) :=
          finAvg_mono hstep_eps
      _ = (A : ℝ) ^ (2 * r) * finAvg (fun ε : ι → Bool ↦ ∫ x : Fin d → ℝ,
            (∑ j : Fin M, ‖∑ S : ι, radSign (ε S) * B_Sj S j x‖ ^ 2) ^ r) := by
          change (Fintype.card (ι → Bool) : ℝ)⁻¹ * ∑ ε, (A : ℝ) ^ (2 * r) * _ =
            (A : ℝ) ^ (2 * r) * ((Fintype.card (ι → Bool) : ℝ)⁻¹ * ∑ ε, _)
          rw [← Finset.mul_sum]; ring
      _ = (A : ℝ) ^ (2 * r) * ∫ x : Fin d → ℝ, finAvg (fun ε : ι → Bool ↦
            (∑ j : Fin M, ‖∑ S : ι, radSign (ε S) * B_Sj S j x‖ ^ 2) ^ r) := by
          rw [integral_finAvg_bool _ hBeps_int]
      _ ≤ (A : ℝ) ^ (2 * r) * ∫ x : Fin d → ℝ,
            (Ck : ℝ) * (∑ S : ι, ∑ j : Fin M, ‖B_Sj S j x‖ ^ 2) ^ r :=
          mul_le_mul_of_nonneg_left
            (integral_mono ((integrable_finsetSum Finset.univ fun ε _ ↦ hBeps_int ε).const_mul _)
              (hB_L2r.const_mul (Ck : ℝ)) fun x ↦ @hCk ι _ _ M (fun S j ↦ B_Sj S j x))
            (pow_nonneg (NNReal.coe_nonneg A) _)
      _ = (Ck : ℝ) * (A : ℝ) ^ (2 * r) *
            ∫ x : Fin d → ℝ, (∑ S : ι, ∑ j : Fin M, ‖B_Sj S j x‖ ^ 2) ^ r := by
          rw [integral_const_mul]; ring
  have hsumm_lhs : Summable (fun n : Fin d → ℤ ↦
      ‖∑ S ∈ ps.P.powersetCard k, ∑ j : Fin M,
        discMult (multiFreqMult (blockFreqs d ps S) (mC j)) (g j) n‖ ^ (2 * r)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ pow_nonneg (norm_nonneg _) _) (fun n ↦ ?_)
      (htsum_eq.summable.mul_left (((ps.P.powersetCard k).card : ℝ) ^ r))
    rw [pow_mul]
    have hsq := sq_norm_sum_le_card_mul_sum_sq (ps.P.powersetCard k)
      (fun S ↦ ∑ j : Fin M, discMult (multiFreqMult (blockFreqs d ps S) (mC j)) (g j) n)
    exact (pow_le_pow_left₀ (sq_nonneg _) hsq r).trans (le_of_eq (mul_pow _ _ _))
  refine ⟨hsumm_lhs, ?_⟩
  calc ∑' n : Fin d → ℤ,
        ‖∑ S ∈ ps.P.powersetCard k, ∑ j : Fin M,
          discMult (multiFreqMult (blockFreqs d ps S) (mC j)) (g j) n‖ ^ (2 * r)
      ≤ (Co : ℝ) * finAvg (fun g₀ : BaseRes d ps ↦ finAvgOn ps.P base fun g' ↦
          ∫ x : Fin d → ℝ, (∑ S ∈ ps.P.powersetCard k,
            ‖∑ j : Fin M, blockContFunc ps S (mC j) (g j) g₀ g' x‖ ^ 2) ^ r) :=
        htsum_eq.tsum_eq ▸ hstep1
    _ ≤ (Co : ℝ) * finAvg (fun g₀ : BaseRes d ps ↦ finAvgOn ps.P base fun g' ↦
          ((Ck : ℝ) * (A : ℝ) ^ (2 * r)) * ∫ x : Fin d → ℝ, (∑ S ∈ ps.P.powersetCard k, ∑ j : Fin M,
            ‖blockContFunc ps S (iwBump d R) (g j) g₀ g' x‖ ^ 2) ^ r) :=
        mul_le_mul_of_nonneg_left (finAvg_mono fun g₀ ↦ finAvgOn_mono _ _ fun g' ↦ hstep3 g₀ g')
          (NNReal.coe_nonneg Co)
    _ = (Co : ℝ) * ((Ck : ℝ) * (A : ℝ) ^ (2 * r)) *
          finAvg (fun g₀ : BaseRes d ps ↦ finAvgOn ps.P base fun g' ↦
            ∫ x : Fin d → ℝ, (∑ S ∈ ps.P.powersetCard k, ∑ j : Fin M,
              ‖blockContFunc ps S (iwBump d R) (g j) g₀ g' x‖ ^ 2) ^ r) := by
        rw [finAvg_const_mul_pair ps base ((Ck : ℝ) * (A : ℝ) ^ (2 * r)), ← mul_assoc]
    _ ≤ (Co : ℝ) * ((Ck : ℝ) * (A : ℝ) ^ (2 * r)) *
          ((Cv : ℝ) * ∑' n : Fin d → ℤ, (∑ j : Fin M, ‖g j n‖ ^ 2) ^ r) :=
        mul_le_mul_of_nonneg_left (hCv ps R hR hR_bump g hg base) (by positivity)
    _ = ((Co * Ck * Cv : ℝ≥0) : ℝ) * (A : ℝ) ^ (2 * r) *
          ∑' n : Fin d → ℤ, (∑ j : Fin M, ‖g j n‖ ^ 2) ^ r := by push_cast; ring

end MeasureTheory.IonescuWainger
