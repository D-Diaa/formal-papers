module

public import TauCeti.MeasureTheory.Integral.MaximalFunction

import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# One-Sided Directional Hardy–Littlewood Maximal Function

This module defines the one-sided directional Hardy–Littlewood maximal operator
`MeasureTheory.directionalMaximalFunction` along a direction `ω : E`:
`M_ω(u)(x) = sup_{h > 0} ⨍⁻ s in (0, h), ‖u(x + s • ω)‖ₑ ∂volume`.

It establishes the basic lattice, homogeneity, and subadditivity API, Borel measurability via
rational radius approximation, almost-everywhere monotonicity and congruence via Fubini slicing
along `ω`, the `L^∞` endpoint a.e. bound, pointwise domination by twice the 1D centred
Hardy–Littlewood maximal function on parallel lines, and uniform `L^p` bounds (`1 < p < ∞`) whose
constant depends solely on `p` (independent of both direction `ω` and `dim E`).

## Main declarations

* `MeasureTheory.directionalMaximalFunction`: one-sided directional maximal function.
* `MeasureTheory.directionalMaximalFunction_def`,
  `MeasureTheory.setLAverage_Ioo_le_directionalMaximalFunction`,
  `MeasureTheory.directionalMaximalFunction_le`,
  `MeasureTheory.lt_directionalMaximalFunction_iff`,
  `MeasureTheory.directionalMaximalFunction_zero_dir`,
  `MeasureTheory.directionalMaximalFunction_const`,
  `MeasureTheory.directionalMaximalFunction_const_smul`,
  `MeasureTheory.directionalMaximalFunction_enorm`,
  `MeasureTheory.directionalMaximalFunction_zero`,
  `MeasureTheory.directionalMaximalFunction_add_le`: core algebraic and lattice properties.
* `MeasureTheory.directionalMaximalFunction_mono_ae`,
  `MeasureTheory.directionalMaximalFunction_congr_ae`,
  `MeasureTheory.directionalMaximalFunction_eq_iSup_rat`,
  `MeasureTheory.measurable_directionalMaximalFunction`,
  `MeasureTheory.aemeasurable_directionalMaximalFunction`,
  `MeasureTheory.ae_directionalMaximalFunction_le_eLpNormEssSup`: measurability and `L^∞`
  endpoint.
* `MeasureTheory.directionalMaximalFunction_le_two_mul_maximalFunction_line`,
  `MeasureTheory.lintegral_rpow_directionalMaximalFunction_le`,
  `MeasureTheory.eLpNorm_directionalMaximalFunction_le`: line-slice reduction and uniform `L^p`
  maximal bounds for `1 < p < ∞`.

## References

* H.-M. Nguyen, A. Pinamonti, M. Squassina, E. Vecchi, *New characterizations of magnetic Sobolev
  spaces*, Adv. Nonlinear Anal. **7** (2018), Lemma 3.1
-/

public noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

section Basic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ENorm F]

/-- The **one-sided directional Hardy–Littlewood maximal function** along `ω : E`:
`M_ω(u)(x) = sup_{h > 0} ⨍⁻ s in (0, h), ‖u (x + s • ω)‖ₑ ∂volume`. -/
def directionalMaximalFunction (u : E → F) (ω x : E) : ℝ≥0∞ :=
  ⨆ h > (0 : ℝ), ⨍⁻ s in Set.Ioo (0 : ℝ) h, ‖u (x + s • ω)‖ₑ ∂volume

/-- Unfolding identity for `MeasureTheory.directionalMaximalFunction`. -/
theorem directionalMaximalFunction_def (u : E → F) (ω x : E) :
    directionalMaximalFunction u ω x =
      ⨆ h > (0 : ℝ), ⨍⁻ s in Set.Ioo (0 : ℝ) h, ‖u (x + s • ω)‖ₑ ∂volume := (rfl)

/-- Every open-interval average `(0, h)` is bounded by `directionalMaximalFunction`. -/
theorem setLAverage_Ioo_le_directionalMaximalFunction (u : E → F) (ω x : E) {h : ℝ}
    (hh : 0 < h) :
    ⨍⁻ s in Set.Ioo (0 : ℝ) h, ‖u (x + s • ω)‖ₑ ∂volume ≤
      directionalMaximalFunction u ω x :=
  le_iSup₂ (f := fun r (_ : 0 < r) ↦ ⨍⁻ s in Set.Ioo (0 : ℝ) r, ‖u (x + s • ω)‖ₑ ∂volume)
    h hh

/-- Elimination rule for `MeasureTheory.directionalMaximalFunction`. -/
theorem directionalMaximalFunction_le {u : E → F} {ω x : E} {a : ℝ≥0∞}
    (h : ∀ r > (0 : ℝ), ⨍⁻ s in Set.Ioo (0 : ℝ) r, ‖u (x + s • ω)‖ₑ ∂volume ≤ a) :
    directionalMaximalFunction u ω x ≤ a :=
  iSup₂_le h

/-- Strict threshold equivalence for `MeasureTheory.directionalMaximalFunction`. -/
theorem lt_directionalMaximalFunction_iff {u : E → F} {ω x : E} {t : ℝ≥0∞} :
    t < directionalMaximalFunction u ω x ↔
      ∃ r > (0 : ℝ), t < ⨍⁻ s in Set.Ioo (0 : ℝ) r, ‖u (x + s • ω)‖ₑ ∂volume := by
  rw [directionalMaximalFunction_def]
  simp only [lt_iSup_iff, exists_prop]

/-- Along the zero direction `ω = 0`, `directionalMaximalFunction` reduces to `‖u x‖ₑ`. -/
@[simp]
theorem directionalMaximalFunction_zero_dir (u : E → F) (x : E) :
    directionalMaximalFunction u 0 x = ‖u x‖ₑ := by
  refine le_antisymm (directionalMaximalFunction_le fun r hr ↦ ?_) ?_
  · simp only [smul_zero, add_zero]
    rw [setLAverage_const (by simp [Real.volume_Ioo, hr]) (by simp [Real.volume_Ioo])]
  · refine le_trans ?_ (setLAverage_Ioo_le_directionalMaximalFunction u 0 x zero_lt_one)
    simp only [smul_zero, add_zero]
    rw [setLAverage_const (by simp [Real.volume_Ioo]) (by simp [Real.volume_Ioo])]

/-- The directional maximal function of a constant function equals its extended norm. -/
@[simp]
theorem directionalMaximalFunction_const (c : F) (ω x : E) :
    directionalMaximalFunction (fun _ : E ↦ c) ω x = ‖c‖ₑ := by
  refine le_antisymm (directionalMaximalFunction_le fun r hr ↦ ?_) ?_
  · rw [setLAverage_const (by simp [Real.volume_Ioo, hr]) (by simp [Real.volume_Ioo])]
  · refine le_trans ?_ (setLAverage_Ioo_le_directionalMaximalFunction (fun _ : E ↦ c) ω x
      zero_lt_one)
    rw [setLAverage_const (by simp [Real.volume_Ioo]) (by simp [Real.volume_Ioo])]

/-- Scaling homogeneity of `MeasureTheory.directionalMaximalFunction`. -/
@[simp]
theorem directionalMaximalFunction_const_smul {𝕜 : Type*} [NNNorm 𝕜] [SMul 𝕜 F]
    [ENormSMulClass 𝕜 F] (c : 𝕜) (u : E → F) (ω x : E) :
    directionalMaximalFunction (c • u) ω x = ‖c‖ₑ * directionalMaximalFunction u ω x := by
  simp only [directionalMaximalFunction_def, Pi.smul_apply, eNorm_smul, ENNReal.mul_iSup]
  refine iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  rw [laverage_eq', laverage_eq', lintegral_const_mul' _ _ eNorm_ne_top]

/-- Replacing a function by its extended norm leaves its directional maximal function unchanged. -/
@[simp]
theorem directionalMaximalFunction_enorm (u : E → F) (ω x : E) :
    directionalMaximalFunction (fun z ↦ ‖u z‖ₑ) ω x = directionalMaximalFunction u ω x := by
  simp only [directionalMaximalFunction_def, eNorm_eq_self]

/-- The directional maximal function of the zero function is zero. -/
@[simp]
theorem directionalMaximalFunction_zero {G : Type*} [TopologicalSpace G] [ESeminormedAddMonoid G]
    (ω x : E) : directionalMaximalFunction (0 : E → G) ω x = 0 := by
  simp [directionalMaximalFunction_def]

/-- Subadditivity of `MeasureTheory.directionalMaximalFunction` when the first summand has
measurable norm along rays. -/
theorem directionalMaximalFunction_add_le {G : Type*} [TopologicalSpace G] [ESeminormedAddMonoid G]
    {f g : E → G} {ω x : E} (hf : ∀ r > (0 : ℝ), AEMeasurable (fun s ↦ ‖f (x + s • ω)‖ₑ)
      (volume.restrict (Set.Ioo (0 : ℝ) r))) :
    directionalMaximalFunction (f + g) ω x ≤
      directionalMaximalFunction f ω x + directionalMaximalFunction g ω x := by
  refine directionalMaximalFunction_le fun r hr ↦ ?_
  calc ⨍⁻ s in Set.Ioo (0 : ℝ) r, ‖(f + g) (x + s • ω)‖ₑ ∂volume
      ≤ ⨍⁻ s in Set.Ioo (0 : ℝ) r, (‖f (x + s • ω)‖ₑ + ‖g (x + s • ω)‖ₑ) ∂volume :=
        setLAverage_mono_ae _ (.of_forall fun s ↦ eNorm_add_le (f _) (g _))
    _ = ⨍⁻ s in Set.Ioo (0 : ℝ) r, ‖f (x + s • ω)‖ₑ ∂volume +
          ⨍⁻ s in Set.Ioo (0 : ℝ) r, ‖g (x + s • ω)‖ₑ ∂volume := by
        rw [setLAverage_eq, setLAverage_eq, setLAverage_eq, lintegral_add_left' (hf r hr),
          ENNReal.add_div]
    _ ≤ directionalMaximalFunction f ω x + directionalMaximalFunction g ω x :=
        add_le_add (setLAverage_Ioo_le_directionalMaximalFunction f ω x hr)
          (setLAverage_Ioo_le_directionalMaximalFunction g ω x hr)

end Basic

private lemma ae_ray_of_ae {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : E → Prop} (hP : ∀ᵐ x ∂volume, P x) {ω : E} (hω : ω ≠ 0) :
    ∀ᵐ x ∂volume, ∀ᵐ s : ℝ ∂volume, P (x + s • ω) := by
  obtain ⟨e, he, hω_eq⟩ : ∃ e : E, ‖e‖ = 1 ∧ ω = ‖ω‖ • e :=
    ⟨‖ω‖⁻¹ • ω, norm_smul_inv_norm hω, by simp [norm_ne_zero_iff.2 hω]⟩
  have hω_norm : ‖ω‖ ≠ 0 := norm_ne_zero_iff.2 hω
  obtain ⟨N, hN_sub, hN_meas, hN_vol⟩ := exists_measurable_superset_of_null (ae_iff.1 hP)
  have hM_ae : ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, volume {t : ℝ | (y : E) + t • e ∈ N} = 0 :=
    (TauCeti.volume_eq_zero_iff_ae_volume_lineSection_eq_zero e he hN_meas.nullMeasurableSet).1
      hN_vol
  obtain ⟨M₀, hM_sub, hM₀_meas, hM₀_vol⟩ := exists_measurable_superset_of_null (ae_iff.1 hM_ae)
  have hS_meas : MeasurableSet ((TauCeti.orthogonalLineEquiv e he).symm ⁻¹' (M₀ ×ˢ Set.univ)) :=
    (hM₀_meas.prod MeasurableSet.univ).preimage
      (TauCeti.orthogonalLineEquiv e he).symm.continuous.measurable
  have hpre_S : (TauCeti.orthogonalLineEquiv e he) ⁻¹'
      ((TauCeti.orthogonalLineEquiv e he).symm ⁻¹' (M₀ ×ˢ Set.univ)) = M₀ ×ˢ Set.univ := by
    ext p; simp
  have hS_vol : volume ((TauCeti.orthogonalLineEquiv e he).symm ⁻¹' (M₀ ×ˢ Set.univ)) = 0 := by
    rw [← (TauCeti.measurePreserving_orthogonalLineEquiv e he).measure_preimage
      hS_meas.nullMeasurableSet, hpre_S, Measure.prod_prod, hM₀_vol, zero_mul]
  filter_upwards [compl_mem_ae_iff.2 hS_vol] with x hxS
  have hxS' : ((TauCeti.orthogonalLineEquiv e he).symm x).1 ∉ M₀ := fun hmem ↦
    hxS ⟨hmem, Set.mem_univ _⟩
  have hp_not :
      volume {t : ℝ | (((TauCeti.orthogonalLineEquiv e he).symm x).1 : E) + t • e ∈ N} = 0 := by
    by_contra hne
    exact hxS' (hM_sub hne)
  have hrepr :
      x = (((TauCeti.orthogonalLineEquiv e he).symm x).1 : E) +
        ((TauCeti.orthogonalLineEquiv e he).symm x).2 • e := by
    have h1 := (TauCeti.orthogonalLineEquiv e he).apply_symm_apply x
    rw [TauCeti.orthogonalLineEquiv_apply] at h1
    exact h1.symm
  have hcoord : ∀ s : ℝ,
      (((TauCeti.orthogonalLineEquiv e he).symm x).1 : E) +
        (((TauCeti.orthogonalLineEquiv e he).symm x).2 + s * ‖ω‖) • e = x + s • ω := fun s ↦ by
    conv_rhs => rw [hrepr, hω_eq]
    rw [add_smul, smul_smul, add_assoc]
  have hpre_mul : volume ((· * ‖ω‖) ⁻¹' ((((TauCeti.orthogonalLineEquiv e he).symm x).2 + ·) ⁻¹'
      {t : ℝ | (((TauCeti.orthogonalLineEquiv e he).symm x).1 : E) + t • e ∈ N})) = 0 := by
    rw [Real.volume_preimage_mul_right hω_norm, measure_preimage_add, hp_not, mul_zero]
  rw [ae_iff]
  refine measure_mono_null (fun s hs ↦ ?_) hpre_mul
  refine hN_sub ?_
  simpa only [Set.mem_preimage, Set.mem_ofPred_eq, hcoord s] using hs

section MeasurabilityAndSlicing

variable {E F F' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [ENorm F] [ENorm F']

/-- Pointwise a.e. norm domination implies a.e. domination of directional maximal functions. -/
theorem directionalMaximalFunction_mono_ae {f : E → F} {g : E → F'} (ω : E)
    (h : ∀ᵐ x ∂volume, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    ∀ᵐ x ∂volume, directionalMaximalFunction f ω x ≤ directionalMaximalFunction g ω x := by
  rcases eq_or_ne ω 0 with rfl | hω
  · filter_upwards [h] with x hx
    simpa [directionalMaximalFunction_zero_dir] using hx
  refine (ae_ray_of_ae h hω).mono fun x hs_ae ↦ ?_
  refine directionalMaximalFunction_le fun r hr ↦ ?_
  exact (setLAverage_mono_ae (Set.Ioo (0 : ℝ) r) hs_ae).trans
    (setLAverage_Ioo_le_directionalMaximalFunction g ω x hr)

/-- Almost-everywhere equal functions have a.e. equal directional maximal functions. -/
theorem directionalMaximalFunction_congr_ae {f : E → F} {g : E → F'} (ω : E)
    (h : ∀ᵐ x ∂volume, ‖f x‖ₑ = ‖g x‖ₑ) :
    directionalMaximalFunction f ω =ᵐ[volume] directionalMaximalFunction g ω :=
  (directionalMaximalFunction_mono_ae ω (h.mono fun _ hx ↦ hx.le)).mp
    ((directionalMaximalFunction_mono_ae ω (h.mono fun _ hx ↦ hx.ge)).mono fun _ h₂ h₁ ↦
      le_antisymm h₁ h₂)

/-- **Rational radius reduction for `directionalMaximalFunction`** when `x ↦ ‖u x‖ₑ` is
measurable. -/
theorem directionalMaximalFunction_eq_iSup_rat {u : E → F}
    (hu : Measurable (fun x ↦ ‖u x‖ₑ)) (ω x : E) :
    directionalMaximalFunction u ω x =
      ⨆ q : {q : ℚ // 0 < q}, ⨍⁻ s in Set.Ioo (0 : ℝ) (q : ℝ), ‖u (x + s • ω)‖ₑ ∂volume := by
  refine le_antisymm (directionalMaximalFunction_le fun r hr ↦ ?_)
    (iSup_le fun q ↦ setLAverage_Ioo_le_directionalMaximalFunction u ω x (by exact_mod_cast q.2))
  let a : ℕ → ℝ := fun n ↦ (1 - (1 / 2 : ℝ) ^ (n + 2)) * r
  let b : ℕ → ℝ := fun n ↦ (1 - (1 / 2 : ℝ) ^ (n + 3)) * r
  have hab : ∀ n : ℕ, a n < b n := fun n ↦ by
    have hp : (1 / 2 : ℝ) ^ (n + 3) < (1 / 2 : ℝ) ^ (n + 2) :=
      pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (Nat.lt_succ_self _)
    dsimp [a, b]; nlinarith
  let q : ℕ → ℚ := fun n ↦ Classical.choose (exists_rat_btwn (hab n))
  have hqa : ∀ n : ℕ, a n < (q n : ℝ) := fun n ↦ (Classical.choose_spec (exists_rat_btwn (hab n))).1
  have hqb : ∀ n : ℕ, (q n : ℝ) < b n := fun n ↦ (Classical.choose_spec (exists_rat_btwn (hab n))).2
  have hq_pos : ∀ n : ℕ, 0 < q n := fun n ↦ by
    have h0a : 0 < a n := by
      have hp : (1 / 2 : ℝ) ^ (n + 2) ≤ 1 / 4 := by
        rw [pow_add]
        have hpow : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      dsimp [a]; nlinarith
    exact_mod_cast h0a.trans (hqa n)
  have hq_lt_r : ∀ n : ℕ, (q n : ℝ) < r := fun n ↦ by
    have hb_lt : b n < r := by
      have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 3) := by positivity
      dsimp [b]; nlinarith
    exact (hqb n).trans hb_lt
  have hq_mono : Monotone q := monotone_nat_of_le_succ fun n ↦ by
    exact_mod_cast (hqb n).le.trans (hqa (n + 1)).le
  have hq_tendsto : Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝 r) := by
    have ha_lim : Tendsto a atTop (𝓝 r) := by
      have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)
      have h0 : Tendsto (fun n ↦ (1 - (1 / 2 : ℝ) ^ (n + 2)) * r) atTop (𝓝 ((1 - 0) * r)) :=
        (tendsto_const_nhds.sub (ht.comp (tendsto_add_atTop_nat 2))).mul tendsto_const_nhds
      simpa [a] using h0
    have hb_lim : Tendsto b atTop (𝓝 r) := by
      have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)
      have h0 : Tendsto (fun n ↦ (1 - (1 / 2 : ℝ) ^ (n + 3)) * r) atTop (𝓝 ((1 - 0) * r)) :=
        (tendsto_const_nhds.sub (ht.comp (tendsto_add_atTop_nat 3))).mul tendsto_const_nhds
      simpa [b] using h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ha_lim hb_lim (fun n ↦ (hqa n).le)
      (fun n ↦ (hqb n).le)
  let g : ℝ → ℝ≥0∞ := fun s ↦ ‖u (x + s • ω)‖ₑ
  have hg_meas : Measurable g :=
    hu.comp (measurable_const.add (measurable_id.smul_const ω))
  let F : ℕ → ℝ → ℝ≥0∞ := fun n ↦ (Set.Ioo (0 : ℝ) (q n : ℝ)).indicator g
  have hF_meas : ∀ n, Measurable (F n) := fun n ↦ hg_meas.indicator measurableSet_Ioo
  have hF_mono : Monotone F := fun m n hmn s ↦ by
    dsimp [F]
    by_cases hs : s ∈ Set.Ioo (0 : ℝ) (q m : ℝ)
    · have hs' : s ∈ Set.Ioo (0 : ℝ) (q n : ℝ) :=
        ⟨hs.1, hs.2.trans_le (by exact_mod_cast hq_mono hmn)⟩
      simp [hs, hs']
    · simp [hs]
  have hF_sup : (fun s ↦ ⨆ n, F n s) = (Set.Ioo (0 : ℝ) r).indicator g := by
    ext s
    by_cases hs : s ∈ Set.Ioo (0 : ℝ) r
    · rw [Set.indicator_of_mem hs]
      obtain ⟨N, hN⟩ := (hq_tendsto.eventually (lt_mem_nhds hs.2)).exists
      refine le_antisymm (iSup_le fun n ↦ ?_) (le_iSup_of_le N ?_)
      · by_cases hsm : s ∈ Set.Ioo (0 : ℝ) (q n : ℝ)
        · simp [F, hsm]
        · simp [F, hsm]
      · simp [F, hs.1, hN]
    · rw [Set.indicator_of_notMem hs]
      have h0 : ∀ n, F n s = 0 := fun n ↦ Set.indicator_of_notMem
        (fun hsm ↦ by
          rw [Set.mem_Ioo] at hsm
          exact hs ⟨hsm.1, hsm.2.trans (hq_lt_r n)⟩) _
      simp [h0]
  have hint_sup : ⨆ n, ∫⁻ s in Set.Ioo (0 : ℝ) (q n : ℝ), g s ∂volume =
      ∫⁻ s in Set.Ioo (0 : ℝ) r, g s ∂volume := by
    simp_rw [← lintegral_indicator measurableSet_Ioo]
    rw [← lintegral_iSup hF_meas hF_mono, hF_sup]
  have hint_lim : Tendsto (fun n ↦ ∫⁻ s in Set.Ioo (0 : ℝ) (q n : ℝ), g s ∂volume) atTop
      (𝓝 (∫⁻ s in Set.Ioo (0 : ℝ) r, g s ∂volume)) := by
    rw [← hint_sup]
    exact tendsto_atTop_iSup fun m n hmn ↦ lintegral_mono_set
      (Set.Ioo_subset_Ioo_right (by exact_mod_cast hq_mono hmn))
  have hvol_lim : Tendsto (fun n ↦ volume (Set.Ioo (0 : ℝ) (q n : ℝ))) atTop
      (𝓝 (volume (Set.Ioo (0 : ℝ) r))) := by
    simp only [Real.volume_Ioo, sub_zero]
    exact (ENNReal.continuous_ofReal.tendsto r).comp hq_tendsto
  have havg_lim : Tendsto (fun n ↦ ⨍⁻ s in Set.Ioo (0 : ℝ) (q n : ℝ), g s ∂volume) atTop
      (𝓝 (⨍⁻ s in Set.Ioo (0 : ℝ) r, g s ∂volume)) := by
    simp_rw [setLAverage_eq]
    exact ENNReal.Tendsto.div hint_lim (Or.inr (by simp [hr]))
      hvol_lim (Or.inl (by simp))
  exact le_of_tendsto' havg_lim fun n ↦
    le_iSup (fun q' : {q : ℚ // 0 < q} ↦
      ⨍⁻ s in Set.Ioo (0 : ℝ) (q' : ℝ), g s ∂volume) ⟨q n, hq_pos n⟩

/-- Borel measurability of `MeasureTheory.directionalMaximalFunction` when `x ↦ ‖u x‖ₑ` is
measurable. -/
theorem measurable_directionalMaximalFunction {u : E → F}
    (hu : Measurable (fun x ↦ ‖u x‖ₑ)) (ω : E) :
    Measurable (directionalMaximalFunction u ω) := by
  have heq : directionalMaximalFunction u ω = fun x ↦
      ⨆ q : {q : ℚ // 0 < q}, ⨍⁻ s in Set.Ioo (0 : ℝ) (q : ℝ), ‖u (x + s • ω)‖ₑ ∂volume := by
    funext x
    exact directionalMaximalFunction_eq_iSup_rat hu ω x
  rw [heq]
  refine Measurable.iSup fun q ↦ ?_
  have hm : Measurable (fun p : E × ℝ ↦
      (Set.Ioo (0 : ℝ) (q : ℝ)).indicator (fun s ↦ ‖u (p.1 + s • ω)‖ₑ) p.2) := by
    refine Measurable.ite ?_ (hu.comp (measurable_fst.add (measurable_snd.smul_const ω)))
      measurable_const
    exact measurableSet_Ioo.preimage measurable_snd
  have hint_m : Measurable (fun x : E ↦
      ∫⁻ s in Set.Ioo (0 : ℝ) (q : ℝ), ‖u (x + s • ω)‖ₑ ∂volume) := by
    simpa only [← lintegral_indicator measurableSet_Ioo] using hm.lintegral_prod_right'
  simp_rw [setLAverage_eq]
  exact hint_m.div_const _

/-- Almost-everywhere measurability of `MeasureTheory.directionalMaximalFunction` for any
`AEStronglyMeasurable` function `u` (when `[TopologicalSpace G] [ContinuousENorm G]`). -/
theorem aemeasurable_directionalMaximalFunction {G : Type*} [TopologicalSpace G] [ContinuousENorm G]
    {u : E → G} (hu : AEStronglyMeasurable u volume) (ω : E) :
    AEMeasurable (directionalMaximalFunction u ω) volume := by
  let u' := hu.mk u
  have hu'_m : Measurable (fun x ↦ ‖u' x‖ₑ) := hu.stronglyMeasurable_mk.eNorm
  have hcongr : directionalMaximalFunction u ω =ᵐ[volume] directionalMaximalFunction u' ω :=
    directionalMaximalFunction_congr_ae ω (hu.ae_eq_mk.mono fun _ hx ↦ by rw [hx])
  exact (measurable_directionalMaximalFunction hu'_m ω).aemeasurable.congr hcongr.symm

/-- `L^∞` endpoint bound for `MeasureTheory.directionalMaximalFunction` almost everywhere. -/
theorem ae_directionalMaximalFunction_le_eLpNormEssSup (u : E → F) (ω : E) :
    ∀ᵐ x ∂volume, directionalMaximalFunction u ω x ≤ eLpNormEssSup u volume := by
  have hae : ∀ᵐ x ∂volume, ‖u x‖ₑ ≤ eLpNormEssSup u volume := ae_le_eLpNormEssSup
  have hmono := directionalMaximalFunction_mono_ae (f := u)
    (g := fun _ : E ↦ eLpNormEssSup u volume) ω (hae.mono fun _ hx ↦ by simpa using hx)
  refine hmono.mono fun x hx ↦ hx.trans (directionalMaximalFunction_le fun r hr ↦ ?_)
  rw [setLAverage_const (by simp [Real.volume_Ioo, hr]) (by simp [Real.volume_Ioo]), eNorm_eq_self]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Line-slice domination**: along any unit direction `e`, the directional maximal function at
`y + t₀ • e` is bounded by twice the 1D centred maximal function of `t ↦ u (y + t • e)` at `t₀`. -/
theorem directionalMaximalFunction_le_two_mul_maximalFunction_line {e : E}
    (u : E → F) (ω : E) (hω : ω = ‖ω‖ • e) (hω0 : ω ≠ 0) (y : (ℝ ∙ e)ᗮ) (t₀ : ℝ) :
    directionalMaximalFunction u ω ((y : E) + t₀ • e) ≤
      2 * TauCeti.maximalFunction volume (fun t : ℝ ↦ u ((y : E) + t • e)) t₀ := by
  have hω_pos : 0 < ‖ω‖ := norm_pos_iff.2 hω0
  have hω_ne : ‖ω‖ ≠ 0 := hω_pos.ne'
  refine directionalMaximalFunction_le fun h hh ↦ ?_
  let r : ℝ := ‖ω‖ * h
  have hr : 0 < r := mul_pos hω_pos hh
  let φ : ℝ → ℝ := fun s ↦ t₀ + ‖ω‖ * s
  have hφ_emb : MeasurableEmbedding φ :=
    ((Homeomorph.mulLeft₀ ‖ω‖ hω_ne).trans (Homeomorph.addLeft t₀)).measurableEmbedding
  have hmp_mul : MeasurePreserving (fun s : ℝ ↦ ‖ω‖ * s) volume
      (ENNReal.ofReal |‖ω‖⁻¹| • volume) :=
    ⟨measurable_const_mul ‖ω‖, Real.map_volume_mul_left hω_ne⟩
  have hmp_φ : MeasurePreserving φ volume (ENNReal.ofReal |‖ω‖⁻¹| • volume) := by
    have hadd : MeasurePreserving (fun t : ℝ ↦ t₀ + t) (ENNReal.ofReal |‖ω‖⁻¹| • volume)
        (ENNReal.ofReal |‖ω‖⁻¹| • volume) :=
      (measurePreserving_add_left volume t₀).smul_measure _
    exact hadd.comp hmp_mul
  have himage : φ '' Set.Ioo (0 : ℝ) h = Set.Ioo t₀ (t₀ + r) := by
    ext t
    simp only [φ, Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨s, ⟨hs0, hsh⟩, rfl⟩
      exact ⟨by linarith [mul_pos hω_pos hs0], by dsimp [r]; nlinarith⟩
    · rintro ⟨ht0, htr⟩
      refine ⟨(t - t₀) / ‖ω‖, ⟨div_pos (sub_pos.2 ht0) hω_pos, ?_⟩, ?_⟩
      · rw [div_lt_iff₀ hω_pos]; dsimp [r] at htr; linarith
      · field_simp [hω_ne]; ring
  have hsub : Set.Ioo t₀ (t₀ + r) ⊆ Metric.ball t₀ r := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hint_eq : ∫⁻ s in Set.Ioo (0 : ℝ) h, ‖u (((y : E) + t₀ • e) + s • ω)‖ₑ ∂volume =
      (ENNReal.ofReal ‖ω‖)⁻¹ *
        ∫⁻ t in Set.Ioo t₀ (t₀ + r), ‖u ((y : E) + t • e)‖ₑ ∂volume := by
    have harg : (fun s : ℝ ↦ ‖u (((y : E) + t₀ • e) + s • ω)‖ₑ) =
        fun s ↦ ‖u ((y : E) + φ s • e)‖ₑ := by
      funext s
      rw [hω, smul_smul, mul_comm s ‖ω‖, add_assoc, ← add_smul]
    rw [harg, hmp_φ.setLIntegral_comp_emb hφ_emb (fun t : ℝ ↦ ‖u ((y : E) + t • e)‖ₑ),
      himage, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
      abs_of_pos (inv_pos.2 hω_pos), ENNReal.ofReal_inv_of_pos hω_pos]
  rw [setLAverage_eq, hint_eq, Real.volume_Ioo, sub_zero, ENNReal.div_eq_inv_mul,
    ← mul_assoc, mul_comm (ENNReal.ofReal h)⁻¹ (ENNReal.ofReal ‖ω‖)⁻¹,
    ← ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.2 hω_pos).ne') (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul hω_pos.le]
  calc (ENNReal.ofReal (‖ω‖ * h))⁻¹ *
        ∫⁻ t in Set.Ioo t₀ (t₀ + r), ‖u ((y : E) + t • e)‖ₑ ∂volume
      ≤ (ENNReal.ofReal r)⁻¹ *
          ∫⁻ t in Metric.ball t₀ r, ‖u ((y : E) + t • e)‖ₑ ∂volume :=
        mul_le_mul_of_nonneg_left (lintegral_mono_set hsub) zero_le
    _ = 2 * ⨍⁻ t in Metric.ball t₀ r, ‖u ((y : E) + t • e)‖ₑ ∂volume := by
        rw [setLAverage_eq, Real.volume_ball, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
          ENNReal.div_eq_inv_mul,
          ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl (by simp)),
          ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero (by simp), one_mul]
    _ ≤ 2 * TauCeti.maximalFunction volume (fun t : ℝ ↦ u ((y : E) + t • e)) t₀ := by
        gcongr; exact TauCeti.setLAverage_le_maximalFunction volume _ t₀ hr

/-- **Uniform `L^p` directional maximal inequality** (`1 < p < ∞`) in `ℝ≥0∞`-integral form:
the constant depends only on `p` (independent of both the direction `ω` and `dim E`). -/
theorem lintegral_rpow_directionalMaximalFunction_le {u : E → F}
    (hu : AEMeasurable (fun x ↦ ‖u x‖ₑ) volume) (ω : E) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, directionalMaximalFunction u ω x ^ p ∂volume ≤
      ENNReal.ofReal (2 ^ p * (2 * p * 2 ^ (p - 1) / (p - 1)) * 4) *
        ∫⁻ x, ‖u x‖ₑ ^ p ∂volume := by
  have hp0 : 0 ≤ p := (zero_lt_one.trans hp).le
  have hc_ge1 : (1 : ℝ) ≤ 2 ^ p * (2 * p * 2 ^ (p - 1) / (p - 1)) * 4 := by
    have h1 : (1 : ℝ) ≤ 2 ^ p := Real.one_le_rpow one_le_two hp0
    have h2 : (1 : ℝ) ≤ 2 * p * 2 ^ (p - 1) / (p - 1) := by
      have hp1 : 0 < p - 1 := sub_pos.2 hp
      have h2p : (1 : ℝ) ≤ 2 ^ (p - 1) := Real.one_le_rpow one_le_two hp1.le
      rw [le_div_iff₀ hp1]
      nlinarith
    nlinarith
  rcases eq_or_ne ω 0 with rfl | hω
  · simp only [directionalMaximalFunction_zero_dir]
    exact le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.2 hc_ge1)
  obtain ⟨e, he, hω_eq⟩ : ∃ e : E, ‖e‖ = 1 ∧ ω = ‖ω‖ • e :=
    ⟨‖ω‖⁻¹ • ω, norm_smul_inv_norm hω, by simp [norm_ne_zero_iff.2 hω]⟩
  obtain ⟨u', hu'_m, hu'_ae⟩ : ∃ u' : E → ℝ≥0∞, Measurable u' ∧ (fun x ↦ ‖u x‖ₑ) =ᵐ[volume] u' :=
    ⟨_, hu.measurable_mk, hu.ae_eq_mk⟩
  have hM_congr : directionalMaximalFunction u ω =ᵐ[volume]
      directionalMaximalFunction u' ω :=
    directionalMaximalFunction_congr_ae ω (hu'_ae.mono fun _ hx ↦ hx)
  have hM'_m : Measurable (directionalMaximalFunction u' ω) :=
    measurable_directionalMaximalFunction hu'_m.eNorm ω
  rw [lintegral_congr_ae (hM_congr.mono fun _ hx ↦ by rw [hx]),
    TauCeti.lintegral_eq_lintegral_lintegral_line e he (hM'_m.pow_const p).aemeasurable]
  have hline_le : ∀ y : (ℝ ∙ e)ᗮ,
      ∫⁻ t : ℝ, directionalMaximalFunction u' ω ((y : E) + t • e) ^ p ∂volume ≤
        ENNReal.ofReal (2 ^ p * (2 * p * 2 ^ (p - 1) / (p - 1)) * 4) *
          ∫⁻ t : ℝ, ‖u' ((y : E) + t • e)‖ₑ ^ p ∂volume := fun y ↦ by
    have hpt : ∀ t : ℝ, directionalMaximalFunction u' ω ((y : E) + t • e) ^ p ≤
        (2 : ℝ≥0∞) ^ p *
          TauCeti.maximalFunction volume (fun s : ℝ ↦ u' ((y : E) + s • e)) t ^ p := fun t ↦ by
      calc directionalMaximalFunction u' ω ((y : E) + t • e) ^ p
          ≤ (2 * TauCeti.maximalFunction volume (fun s : ℝ ↦ u' ((y : E) + s • e)) t) ^ p :=
            ENNReal.rpow_le_rpow
              (directionalMaximalFunction_le_two_mul_maximalFunction_line u' ω hω_eq hω y t)
              hp0
        _ = (2 : ℝ≥0∞) ^ p *
              TauCeti.maximalFunction volume (fun s : ℝ ↦ u' ((y : E) + s • e)) t ^ p :=
            ENNReal.mul_rpow_of_nonneg _ _ hp0
    have h1d_m : AEMeasurable (fun s : ℝ ↦ ‖u' ((y : E) + s • e)‖ₑ) volume :=
      ((hu'_m.comp (measurable_const.add (measurable_id.smul_const e))).eNorm).aemeasurable
    have h1d : ∫⁻ t : ℝ, TauCeti.maximalFunction volume (fun s : ℝ ↦ u' ((y : E) + s • e)) t ^ p
          ∂volume ≤
        ENNReal.ofReal (2 * p * 2 ^ (p - 1) / (p - 1)) * 4 *
          ∫⁻ t : ℝ, ‖u' ((y : E) + t • e)‖ₑ ^ p ∂volume := by
      simpa only [TauCeti.maximalFunctionConst_def, Module.finrank_self, pow_one] using
        TauCeti.lintegral_rpow_maximalFunction_le volume h1d_m hp
    calc ∫⁻ t : ℝ, directionalMaximalFunction u' ω ((y : E) + t • e) ^ p ∂volume
        ≤ ∫⁻ t : ℝ, (2 : ℝ≥0∞) ^ p *
            TauCeti.maximalFunction volume (fun s : ℝ ↦ u' ((y : E) + s • e)) t ^ p ∂volume :=
          lintegral_mono hpt
      _ = (2 : ℝ≥0∞) ^ p *
            ∫⁻ t : ℝ, TauCeti.maximalFunction volume (fun s : ℝ ↦ u' ((y : E) + s • e)) t ^ p
              ∂volume :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0 (by simp))
      _ ≤ (2 : ℝ≥0∞) ^ p * (ENNReal.ofReal (2 * p * 2 ^ (p - 1) / (p - 1)) * 4 *
            ∫⁻ t : ℝ, ‖u' ((y : E) + t • e)‖ₑ ^ p ∂volume) :=
          mul_le_mul_of_nonneg_left h1d zero_le
      _ = ENNReal.ofReal (2 ^ p * (2 * p * 2 ^ (p - 1) / (p - 1)) * 4) *
            ∫⁻ t : ℝ, ‖u' ((y : E) + t • e)‖ₑ ^ p ∂volume := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_rpow_of_nonneg zero_le_two hp0, ENNReal.ofReal_ofNat,
            ENNReal.ofReal_ofNat]
          simp only [mul_assoc]
  calc ∫⁻ y : (ℝ ∙ e)ᗮ, ∫⁻ t : ℝ,
        directionalMaximalFunction u' ω ((y : E) + t • e) ^ p ∂volume ∂volume
      ≤ ∫⁻ y : (ℝ ∙ e)ᗮ,
          ENNReal.ofReal (2 ^ p * (2 * p * 2 ^ (p - 1) / (p - 1)) * 4) *
            ∫⁻ t : ℝ, ‖u' ((y : E) + t • e)‖ₑ ^ p ∂volume ∂volume :=
        lintegral_mono hline_le
    _ = ENNReal.ofReal (2 ^ p * (2 * p * 2 ^ (p - 1) / (p - 1)) * 4) *
          ∫⁻ y : (ℝ ∙ e)ᗮ, ∫⁻ t : ℝ, ‖u' ((y : E) + t • e)‖ₑ ^ p ∂volume ∂volume :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (2 ^ p * (2 * p * 2 ^ (p - 1) / (p - 1)) * 4) *
          ∫⁻ x, ‖u x‖ₑ ^ p ∂volume := by
        rw [← TauCeti.lintegral_eq_lintegral_lintegral_line e he
          ((hu'_m.eNorm.pow_const p).aemeasurable)]
        congr 1
        exact lintegral_congr_ae (hu'_ae.symm.mono fun x hx ↦ by simp [hx])

/-- **Uniform `L^p` directional maximal inequality** in `eLpNorm` form (`1 < p < ∞`). -/
theorem eLpNorm_directionalMaximalFunction_le {G : Type*} [TopologicalSpace G] [ContinuousENorm G]
    {u : E → G} (hu : AEStronglyMeasurable u volume) (ω : E) {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    eLpNorm (directionalMaximalFunction u ω) p volume ≤
      ENNReal.ofReal (2 ^ p.toReal * (2 * p.toReal * 2 ^ (p.toReal - 1) / (p.toReal - 1)) * 4) ^
        (1 / p.toReal) * eLpNorm u p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpr : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
    (aemeasurable_directionalMaximalFunction hu ω).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hu]
  have hlint := lintegral_rpow_directionalMaximalFunction_le hu.eNorm ω hpr
  calc (∫⁻ x, ‖directionalMaximalFunction u ω x‖ₑ ^ p.toReal ∂volume) ^ (1 / p.toReal)
      ≤ (ENNReal.ofReal (2 ^ p.toReal * (2 * p.toReal * 2 ^ (p.toReal - 1) / (p.toReal - 1)) * 4)
          * ∫⁻ x, ‖u x‖ₑ ^ p.toReal ∂volume) ^ (1 / p.toReal) := by
        refine ENNReal.rpow_le_rpow ?_ (by positivity)
        simpa only [eNorm_eq_self] using hlint
    _ = ENNReal.ofReal (2 ^ p.toReal * (2 * p.toReal * 2 ^ (p.toReal - 1) / (p.toReal - 1)) * 4) ^
          (1 / p.toReal) * (∫⁻ x, ‖u x‖ₑ ^ p.toReal ∂volume) ^ (1 / p.toReal) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)

end MeasurabilityAndSlicing

end MeasureTheory
