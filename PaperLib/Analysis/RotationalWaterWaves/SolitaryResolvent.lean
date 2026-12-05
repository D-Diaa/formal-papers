/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.RotationalWaterWaves.StripResolvent
public import PaperLib.Analysis.RotationalWaterWaves.WeightedConvolution

/-!
# Lifted Weighted-Fourier Strip Resolvent and Flux Operators

This module lifts the 1D vertical strip BVP resolvent `WaterWave.stripResolventCLM` and its
$\lambda$-uniform flux operator $(n_1, m_2) \mapsto (a^3 (w - n_1), i\zeta u)$ onto the weighted
Fourier Banach spaces $W_m(\mathrm{StripSlice} \times \mathrm{StripSlice})$ and
$W_3(\mathrm{StripSlice})$. It provides `StripSlice` continuous linear maps and vertical FTC
through `wfInv`, bundles the near-critical laminar background (`StripBackground`), and establishes
$\lambda$-uniform norm bounds, algebraic identities, and Hermitian and even/odd parity symmetries
for the lifted resolvent and flux components.
-/

public section

open Set MeasureTheory Filter Topology ContinuousLinearMap
open scoped ComplexConjugate Real

namespace WaterWave

/-! ### `StripSlice` Continuous Linear Maps, Conjugation, and `WeightedFourier` Pairing -/

/-- Complex conjugation as an isometric conjugate-linear map on `StripSlice`. -/
noncomputable def conjSliceSLM : StripSlice →L⋆[ℂ] StripSlice :=
  { toFun := conjSlice
    map_add' := fun f g ↦ ContinuousMap.ext fun p ↦ map_add (starRingEnd ℂ) (f p) (g p)
    map_smul' := fun c f ↦ ContinuousMap.ext fun p ↦ map_mul (starRingEnd ℂ) c (f p)
    cont := by
      refine continuous_iff_continuousAt.mpr fun f ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
        ⟨ε, hε, fun g hg ↦ ?_⟩
      rw [dist_eq_norm] at hg ⊢
      have hsub : conjSlice g - conjSlice f = conjSlice (g - f) :=
        ContinuousMap.ext fun p ↦ (map_sub (starRingEnd ℂ) (g p) (f p)).symm
      rw [hsub, norm_conjSlice]
      exact hg }

@[simp]
lemma conjSliceSLM_apply (f : StripSlice) : conjSliceSLM f = conjSlice f := by
  unfold conjSliceSLM; rfl

lemma norm_conjSliceSLM (f : StripSlice) : ‖conjSliceSLM f‖ = ‖f‖ := by
  rw [conjSliceSLM_apply, norm_conjSlice]

lemma conjSliceSLM_mul (f g : StripSlice) :
    conjSliceSLM (f * g) = conjSliceSLM f * conjSliceSLM g := by
  ext p
  simp only [conjSliceSLM_apply, conjSlice_apply, ContinuousMap.mul_apply, Complex.star_def,
    map_mul]

/-- Embed a real-valued continuous function on `[0, 1]` into `StripSlice`. -/
noncomputable def sliceOfReal (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (0 : ℝ) 1)) : StripSlice :=
  ⟨fun p ↦ (f p.1 : ℂ),
    Complex.continuous_ofReal.comp (hf.comp_continuous continuous_subtype_val fun p ↦ p.2)⟩

@[simp]
lemma sliceOfReal_apply (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (p : Icc (0 : ℝ) 1) :
    sliceOfReal f hf p = (f p.1 : ℂ) := by
  unfold sliceOfReal; rfl

lemma evalClamped_sliceOfReal (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    evalClamped (sliceOfReal f hf) p = (f p : ℂ) := by
  rw [evalClamped_of_mem _ hp, sliceOfReal_apply]

lemma conjSliceSLM_sliceOfReal (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    conjSliceSLM (sliceOfReal f hf) = sliceOfReal f hf := by
  ext p
  simp only [conjSliceSLM_apply, conjSlice_apply, sliceOfReal_apply, Complex.star_def,
    Complex.conj_ofReal]

lemma norm_sliceOfReal_le (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ p ∈ Icc (0 : ℝ) 1, |f p| ≤ C) :
    ‖sliceOfReal f hf‖ ≤ C :=
  (ContinuousMap.norm_le _ hC).mpr fun p ↦ by
    rw [sliceOfReal_apply, Complex.norm_real, Real.norm_eq_abs]
    exact hbd p.1 p.2

/-- Point evaluation `f ↦ f p` as a continuous `ℂ`-linear functional on `StripSlice`. -/
noncomputable def evalPtCLM (p : Icc (0 : ℝ) 1) : StripSlice →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f p
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun f ↦ by
      change ‖f p‖ ≤ 1 * ‖f‖
      rw [one_mul]
      exact f.norm_coe_le_norm p

@[simp]
lemma evalPtCLM_apply (p : Icc (0 : ℝ) 1) (f : StripSlice) : evalPtCLM p f = f p := by
  unfold evalPtCLM; rfl

/-- Indefinite vertical integral `f ↦ ∫ q in 0..p, evalClamped f q` as a CLM `StripSlice →L[ℂ] ℂ`.
-/
noncomputable def intSliceCLM (p : ℝ) : StripSlice →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ q in (0 : ℝ)..p, evalClamped f q
      map_add' := fun f g ↦ by
        rw [← intervalIntegral.integral_add ((continuous_evalClamped f).intervalIntegrable 0 p)
          ((continuous_evalClamped g).intervalIntegrable 0 p)]
        exact intervalIntegral.integral_congr fun q _ ↦ rfl
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← intervalIntegral.integral_smul]
        exact intervalIntegral.integral_congr fun q _ ↦ rfl }
    |p| fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := p)
        (f := evalClamped f) (C := ‖f‖) fun q _ ↦ norm_evalClamped_le f q
      simpa only [sub_zero, mul_comm] using hbd

lemma intSliceCLM_apply (p : ℝ) (f : StripSlice) :
    intSliceCLM p f = ∫ q in (0 : ℝ)..p, evalClamped f q := by
  unfold intSliceCLM; rfl

/-- Weighted vertical integral `f ↦ ∫ q in 0..1, (g q : ℂ) * evalClamped f q` as a CLM
`StripSlice →L[ℂ] ℂ`. -/
noncomputable def sliceIntWeightCLM (g : ℝ → ℝ) (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    (Cg : ℝ) (hCg : 0 ≤ Cg) (hbd : ∀ q ∈ Icc (0 : ℝ) 1, |g q| ≤ Cg) : StripSlice →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ q in (0 : ℝ)..1, (g q : ℂ) * evalClamped f q
      map_add' := fun f₁ f₂ ↦ by
        have hgc : ContinuousOn (fun q ↦ (g q : ℂ)) (Icc (0 : ℝ) 1) :=
          Complex.continuous_ofReal.comp_continuousOn hg
        have hi : ∀ f : StripSlice,
            IntervalIntegrable (fun q ↦ (g q : ℂ) * evalClamped f q) volume 0 1 := fun f ↦
          (hgc.mul (continuous_evalClamped f).continuousOn).intervalIntegrable_of_Icc zero_le_one
        rw [← intervalIntegral.integral_add (hi f₁) (hi f₂)]
        exact intervalIntegral.integral_congr fun q _ ↦ by
          simp only [evalClamped_def, ContinuousMap.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun q _ ↦ by
          simp only [evalClamped_def, ContinuousMap.smul_apply, smul_eq_mul]; ring }
    Cg fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (f := fun q ↦ (g q : ℂ) * evalClamped f q) (C := Cg * ‖f‖) fun q hq ↦ by
          rw [Set.uIoc_of_le zero_le_one] at hq
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (hbd q ⟨hq.1.le, hq.2⟩) (norm_evalClamped_le f q) (norm_nonneg _) hCg
      simpa only [sub_zero, abs_one, mul_one] using h

lemma sliceIntWeightCLM_apply (g : ℝ → ℝ) (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    (Cg : ℝ) (hCg : 0 ≤ Cg) (hbd : ∀ q ∈ Icc (0 : ℝ) 1, |g q| ≤ Cg) (f : StripSlice) :
    sliceIntWeightCLM g hg Cg hCg hbd f = ∫ q in (0 : ℝ)..1, (g q : ℂ) * evalClamped f q := by
  unfold sliceIntWeightCLM; rfl

lemma norm_sliceIntWeightCLM_le (g : ℝ → ℝ) (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    (Cg : ℝ) (hCg : 0 ≤ Cg) (hbd : ∀ q ∈ Icc (0 : ℝ) 1, |g q| ≤ Cg) :
    ‖sliceIntWeightCLM g hg Cg hCg hbd‖ ≤ Cg :=
  LinearMap.mkContinuous_norm_le _ hCg _

lemma sliceIntWeightCLM_conj (g : ℝ → ℝ) (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    (Cg : ℝ) (hCg : 0 ≤ Cg) (hbd : ∀ q ∈ Icc (0 : ℝ) 1, |g q| ≤ Cg) (f : StripSlice) :
    sliceIntWeightCLM g hg Cg hCg hbd (conjSlice f) =
      starRingEnd ℂ (sliceIntWeightCLM g hg Cg hCg hbd f) := by
  rw [sliceIntWeightCLM_apply, sliceIntWeightCLM_apply]
  have hgc : ContinuousOn (fun q ↦ (g q : ℂ)) (Icc (0 : ℝ) 1) :=
    Complex.continuous_ofReal.comp_continuousOn hg
  have hi : IntervalIntegrable (fun q ↦ (g q : ℂ) * evalClamped f q) volume 0 1 :=
    (hgc.mul (continuous_evalClamped f).continuousOn).intervalIntegrable_of_Icc zero_le_one
  change _ = (Complex.conjCLE.toContinuousLinearMap) _
  rw [← Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hi]
  refine intervalIntegral.integral_congr fun q _ ↦ ?_
  change (g q : ℂ) * evalClamped (conjSlice f) q =
    starRingEnd ℂ ((g q : ℂ) * evalClamped f q)
  simp only [evalClamped_def, conjSlice_apply, map_mul, Complex.conj_ofReal, Complex.star_def]

/-- Pair two `WeightedFourier StripSlice m` elements into `WeightedFourier (StripSlice × StripSlice)
m`. -/
noncomputable def wfPair {m : ℕ} (f g : WeightedFourier StripSlice m) :
    WeightedFourier (StripSlice × StripSlice) m :=
  wfMapCLM (ContinuousLinearMap.inl ℂ StripSlice StripSlice) f +
    wfMapCLM (ContinuousLinearMap.inr ℂ StripSlice StripSlice) g

/-- First projection `WeightedFourier (StripSlice × StripSlice) m →L[ℂ] WeightedFourier StripSlice
m`. -/
noncomputable def wfFst {m : ℕ} :
    WeightedFourier (StripSlice × StripSlice) m →L[ℂ] WeightedFourier StripSlice m :=
  wfMapCLM (ContinuousLinearMap.fst ℂ StripSlice StripSlice)

/-- Second projection `WeightedFourier (StripSlice × StripSlice) m →L[ℂ] WeightedFourier StripSlice
m`. -/
noncomputable def wfSnd {m : ℕ} :
    WeightedFourier (StripSlice × StripSlice) m →L[ℂ] WeightedFourier StripSlice m :=
  wfMapCLM (ContinuousLinearMap.snd ℂ StripSlice StripSlice)

lemma wfPair_ae_eq {m : ℕ} (f g : WeightedFourier StripSlice m) :
    (fun k ↦ wfPair f g k) =ᵐ[volume] fun k ↦ (f k, g k) := by
  unfold wfPair
  filter_upwards [wf_add_ae (wfMapCLM (inl ℂ StripSlice StripSlice) f)
      (wfMapCLM (inr ℂ StripSlice StripSlice) g),
    wfMapCLM_ae_eq (inl ℂ StripSlice StripSlice) f,
    wfMapCLM_ae_eq (inr ℂ StripSlice StripSlice) g] with k hadd h1 h2
  rw [hadd, h1, h2]
  exact Prod.ext (add_zero (f k)) (zero_add (g k))

lemma norm_wfPair_le {m : ℕ} (f g : WeightedFourier StripSlice m) :
    ‖wfPair f g‖ ≤ ‖f‖ + ‖g‖ := by
  have hinl : ‖inl ℂ StripSlice StripSlice‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      simp [one_mul, Prod.norm_def]
  have hinr : ‖inr ℂ StripSlice StripSlice‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      simp [one_mul, Prod.norm_def]
  unfold wfPair
  calc ‖wfMapCLM (inl ℂ StripSlice StripSlice) f + wfMapCLM (inr ℂ StripSlice StripSlice) g‖
      ≤ ‖wfMapCLM (inl ℂ StripSlice StripSlice) f‖ +
          ‖wfMapCLM (inr ℂ StripSlice StripSlice) g‖ := norm_add_le _ _
    _ ≤ ‖inl ℂ StripSlice StripSlice‖ * ‖f‖ + ‖inr ℂ StripSlice StripSlice‖ * ‖g‖ :=
        add_le_add (norm_wfMapCLM_le _ f) (norm_wfMapCLM_le _ g)
    _ ≤ 1 * ‖f‖ + 1 * ‖g‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hinl (norm_nonneg f))
          (mul_le_mul_of_nonneg_right hinr (norm_nonneg g))
    _ = ‖f‖ + ‖g‖ := by ring

lemma wfPair_add {m : ℕ} (f₁ f₂ g₁ g₂ : WeightedFourier StripSlice m) :
    wfPair (f₁ + f₂) (g₁ + g₂) = wfPair f₁ g₁ + wfPair f₂ g₂ := by
  unfold wfPair; rw [map_add, map_add]; abel

lemma wfPair_sub {m : ℕ} (f₁ f₂ g₁ g₂ : WeightedFourier StripSlice m) :
    wfPair (f₁ - f₂) (g₁ - g₂) = wfPair f₁ g₁ - wfPair f₂ g₂ := by
  unfold wfPair; rw [map_sub, map_sub]; abel

lemma wfPair_smul {m : ℕ} (c : ℂ) (f g : WeightedFourier StripSlice m) :
    wfPair (c • f) (c • g) = c • wfPair f g := by
  unfold wfPair; rw [map_smul, map_smul, smul_add]

@[simp]
lemma wfPair_zero {m : ℕ} : wfPair (m := m) 0 0 = 0 := by
  unfold wfPair; simp

lemma wfFst_ae_eq {m : ℕ} (h : WeightedFourier (StripSlice × StripSlice) m) :
    (fun k ↦ wfFst h k) =ᵐ[volume] fun k ↦ (h k).1 :=
  wfMapCLM_ae_eq (fst ℂ StripSlice StripSlice) h

lemma wfSnd_ae_eq {m : ℕ} (h : WeightedFourier (StripSlice × StripSlice) m) :
    (fun k ↦ wfSnd h k) =ᵐ[volume] fun k ↦ (h k).2 :=
  wfMapCLM_ae_eq (snd ℂ StripSlice StripSlice) h

lemma norm_wfFst_le {m : ℕ} (h : WeightedFourier (StripSlice × StripSlice) m) :
    ‖wfFst h‖ ≤ ‖h‖ := by
  have hfst : ‖fst ℂ StripSlice StripSlice‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul]; exact norm_fst_le x
  exact (norm_wfMapCLM_le (fst ℂ StripSlice StripSlice) h).trans <| by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hfst (norm_nonneg h)

lemma norm_wfSnd_le {m : ℕ} (h : WeightedFourier (StripSlice × StripSlice) m) :
    ‖wfSnd h‖ ≤ ‖h‖ := by
  have hsnd : ‖snd ℂ StripSlice StripSlice‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul]; exact norm_snd_le x
  exact (norm_wfMapCLM_le (snd ℂ StripSlice StripSlice) h).trans <| by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hsnd (norm_nonneg h)

/-- Vertical FTC commuting through `wfInv`: if `f k` has vertical derivative `g k` on `[0, 1]`
for a.e. `k`, then `wfInv f X` has vertical derivative `wfInv g X` on `[0, 1]` for every `X`. -/
theorem wfInv_hasDerivWithinAt_of_ae {m : ℕ} {f g : WeightedFourier StripSlice m}
    (hd : ∀ᵐ k ∂volume, ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (evalClamped (f k)) (evalClamped (g k) p) (Icc (0 : ℝ) 1) p)
    (X : ℝ) :
    ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (evalClamped (wfInv f X)) (evalClamped (wfInv g X) p) (Icc (0 : ℝ) 1) p := by
  have hint_eq : ∀ p ∈ Icc (0 : ℝ) 1,
      evalClamped (wfInv f X) p - evalClamped (wfInv f X) 0 =
        ∫ q in (0 : ℝ)..p, evalClamped (wfInv g X) q := fun p hp ↦ by
    set L₁ : StripSlice →L[ℂ] ℂ :=
      evalPtCLM ⟨p, hp⟩ - evalPtCLM ⟨0, left_mem_Icc.mpr zero_le_one⟩
    have hae : wfMapCLM L₁ f = wfMapCLM (intSliceCLM p) g := by
      refine wf_ext_ae ?_
      filter_upwards [wfMapCLM_ae_eq L₁ f, wfMapCLM_ae_eq (intSliceCLM p) g, hd] with k hk1 hk2 hdk
      rw [hk1, hk2]
      dsimp only [L₁]
      rw [sub_apply, evalPtCLM_apply, evalPtCLM_apply, intSliceCLM_apply]
      have hcont : ContinuousOn (evalClamped (f k)) (Icc (0 : ℝ) p) :=
        (continuous_evalClamped (f k)).continuousOn
      have hdo : ∀ q ∈ Ioo (0 : ℝ) p, HasDerivAt (evalClamped (f k)) (evalClamped (g k) q) q :=
        fun q hq ↦ (hdk q ⟨hq.1.le, hq.2.le.trans hp.2⟩).hasDerivAt
          (Icc_mem_nhds hq.1 (hq.2.trans_le hp.2))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp.1 hcont hdo
        ((continuous_evalClamped (g k)).intervalIntegrable 0 p)
      rw [hftc, evalClamped_of_mem _ hp, evalClamped_of_mem _ (left_mem_Icc.mpr zero_le_one)]
    have hX := congrArg (fun h ↦ wfInv h X) hae
    rw [wfInv_mapCLM, wfInv_mapCLM] at hX
    dsimp only [L₁] at hX
    rw [sub_apply, evalPtCLM_apply, evalPtCLM_apply, intSliceCLM_apply] at hX
    rw [evalClamped_of_mem _ hp, evalClamped_of_mem _ (left_mem_Icc.mpr zero_le_one)]
    exact hX
  intro p hp
  have hFTC : HasDerivAt (fun t ↦ evalClamped (wfInv f X) 0 +
      ∫ q in (0 : ℝ)..t, evalClamped (wfInv g X) q) (evalClamped (wfInv g X) p) p :=
    (intervalIntegral.integral_hasDerivAt_right
      ((continuous_evalClamped (wfInv g X)).intervalIntegrable 0 p)
      ((continuous_evalClamped (wfInv g X)).stronglyMeasurableAtFilter volume (𝓝 p))
      (continuous_evalClamped (wfInv g X)).continuousAt).const_add (evalClamped (wfInv f X) 0)
  refine hFTC.hasDerivWithinAt.congr (fun q hq ↦ ?_) ?_
  · rw [← hint_eq q hq]; ring
  · rw [← hint_eq p hp]; ring

/-! ### Bundled Near-Critical Strip Setup -/

/-- Bundled near-critical laminar background and principal dispersion eigenpair data for a fixed
speed $s > s_c$. -/
structure StripBackground where
  /-- Vorticity profile $\omega \in C^1([0, 1])$. -/
  ω : ℝ → ℝ
  /-- Supercritical laminar speed parameter $s > s_c$. -/
  s : ℝ
  /-- Principal dispersion decay rate $\lambda > 0$. -/
  lam : ℝ
  /-- Uniform positive lower bound on the laminar derivative profile $a(p) = H'(p; s)$. -/
  m₀ : ℝ
  /-- Uniform upper bound on the laminar derivative profile $a(p) = H'(p; s)$. -/
  M₀ : ℝ
  /-- Uniform $C^1([0, 1])$ bound on the vorticity profile $\omega$. -/
  Mω : ℝ
  /-- Uniform positive lower bound for $\varphi(p)/p$ and $\varphi'(p)$ on $[0, 1]$. -/
  cφ : ℝ
  /-- Uniform $C^2([0, 1])$ upper bound on the principal eigenfunction $\varphi$. -/
  Cφ : ℝ
  /-- Uniform positive lower bound on the kinetic normalization integral $M_1$. -/
  m₁ : ℝ
  /-- Uniform upper bound on the kinetic normalization integral $M_1$. -/
  M₁ : ℝ
  /-- Uniform positive lower bound on the KdV nonlinearity integral $K_1$. -/
  k₁ : ℝ
  /-- Uniform upper bound on the KdV nonlinearity integral $K_1$. -/
  K₁ : ℝ
  /-- Principal dispersion eigenfunction $\varphi$ normalized by $\varphi(1) = 1$. -/
  φ : ℝ → ℝ
  hω : ContDiffOn ℝ 1 ω (Icc (0 : ℝ) 1)
  hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s
  hm₀ : 0 < m₀
  hMω : 0 ≤ Mω
  hcφ : 0 < cφ
  hCφ : cφ ≤ Cφ
  hm₁ : 0 < m₁
  hM₁ : m₁ ≤ M₁
  hk₁ : 0 < k₁
  hK₁ : k₁ ≤ K₁
  ha_bdd : ∀ p ∈ Icc (0 : ℝ) 1,
    m₀ ≤ laminarDerivProfile (vorticityPrimitive ω) s p ∧
    laminarDerivProfile (vorticityPrimitive ω) s p ≤ M₀
  hω_bdd : ∀ p ∈ Icc (0 : ℝ) 1, |ω p| ≤ Mω ∧ |derivWithin ω (Icc (0 : ℝ) 1) p| ≤ Mω
  hprinc : IsPrincipalDispersionEigenpair (vorticityPrimitive ω) s lam φ
  hφ1 : φ 1 = 1
  hφ_c2 : ContDiffOn ℝ 2 φ (Icc (0 : ℝ) 1)
  hφ_bdd : ∀ p ∈ Icc (0 : ℝ) 1,
    cφ * p ≤ φ p ∧ φ p ≤ Cφ ∧
    cφ ≤ derivWithin φ (Icc (0 : ℝ) 1) p ∧ derivWithin φ (Icc (0 : ℝ) 1) p ≤ Cφ ∧
    |derivWithin (derivWithin φ (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) p| ≤ Cφ
  hM1_lo : m₁ ≤ ∫ p in (0 : ℝ)..1,
    φ p ^ 2 / laminarDerivProfile (vorticityPrimitive ω) s p
  hM1_hi : (∫ p in (0 : ℝ)..1,
    φ p ^ 2 / laminarDerivProfile (vorticityPrimitive ω) s p) ≤ M₁
  hK1_lo : k₁ ≤ ∫ p in (0 : ℝ)..1,
    derivWithin φ (Icc (0 : ℝ) 1) p ^ 3 /
      laminarDerivProfile (vorticityPrimitive ω) s p ^ 4
  hK1_hi : (∫ p in (0 : ℝ)..1,
    derivWithin φ (Icc (0 : ℝ) 1) p ^ 3 /
      laminarDerivProfile (vorticityPrimitive ω) s p ^ 4) ≤ K₁
  hlam_sq : lam ^ 2 ≤ min (((cφ ^ 4 * m₀ ^ 2) / (3 * M₀ ^ 4 * Cφ ^ 4)) / 10) (1 / 4)

namespace StripBackground

variable (S : StripBackground)

/-- Vorticity primitive $\Omega(p) = \int_0^p \omega(t)\,dt$. -/
noncomputable def Ω : ℝ → ℝ := vorticityPrimitive S.ω

/-- Laminar height derivative $a(p) = H_p(p; s) = (s^2 - 2\Omega(p))^{-1/2}$. -/
noncomputable def a : ℝ → ℝ := laminarDerivProfile S.Ω S.s

/-- Laminar height profile $H(p; s)$. -/
noncomputable def H : ℝ → ℝ := laminarHeightProfile S.Ω S.s

/-- Dispersion mass $M_1 = \int_0^1 \varphi^2 / a\,dp$. -/
noncomputable def M1Val : ℝ := ∫ p in (0 : ℝ)..1, S.φ p ^ 2 / S.a p

/-- KdV cubic coefficient $K_1 = \int_0^1 (\varphi')^3 / a^4\,dp$. -/
noncomputable def K1Val : ℝ :=
  ∫ p in (0 : ℝ)..1, derivWithin S.φ (Icc (0 : ℝ) 1) p ^ 3 / S.a p ^ 4

/-- Uniform 1D strip resolvent constant $C_{\mathrm{res}}$ (independent of $\lambda$). -/
noncomputable def Cres : ℝ := stripResolventConst S.m₀ S.M₀ S.Mω S.cφ S.Cφ S.m₁

/-- Uniform flux resolvent constant $C_{\mathrm{flux}}$ (independent of $\lambda$). -/
noncomputable def Cflux : ℝ := max (2 * S.M₀ ^ 3 * (S.Cres + 1)) (4 * Real.pi * S.Cres)

lemma Ω_eq : S.Ω = vorticityPrimitive S.ω := by unfold Ω; rfl

lemma a_eq : S.a = laminarDerivProfile (vorticityPrimitive S.ω) S.s := by unfold a Ω; rfl

lemma H_eq : S.H = laminarHeightProfile (vorticityPrimitive S.ω) S.s := by unfold H Ω; rfl

lemma M1Val_eq : S.M1Val = ∫ p in (0 : ℝ)..1, S.φ p ^ 2 / S.a p := by unfold M1Val; rfl

lemma K1Val_eq : S.K1Val =
    ∫ p in (0 : ℝ)..1, derivWithin S.φ (Icc (0 : ℝ) 1) p ^ 3 / S.a p ^ 4 := by
  unfold K1Val; rfl

lemma Cres_eq : S.Cres = stripResolventConst S.m₀ S.M₀ S.Mω S.cφ S.Cφ S.m₁ := by
  unfold Cres; rfl

lemma Cflux_eq : S.Cflux = max (2 * S.M₀ ^ 3 * (S.Cres + 1)) (4 * Real.pi * S.Cres) := by
  unfold Cflux; rfl

lemma hM1Val_lo : S.m₁ ≤ S.M1Val := by
  rw [S.M1Val_eq, S.a_eq]; exact S.hM1_lo

lemma hM1Val_hi : S.M1Val ≤ S.M₁ := by
  rw [S.M1Val_eq, S.a_eq]; exact S.hM1_hi

lemma hK1Val_lo : S.k₁ ≤ S.K1Val := by
  rw [S.K1Val_eq, S.a_eq]; exact S.hK1_lo

lemma hK1Val_hi : S.K1Val ≤ S.K₁ := by
  rw [S.K1Val_eq, S.a_eq]; exact S.hK1_hi

lemma ha_lo {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : S.m₀ ≤ S.a p := (S.ha_bdd p hp).1

lemma ha_hi {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : S.a p ≤ S.M₀ := (S.ha_bdd p hp).2

lemma ha_pos {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : 0 < S.a p := S.hm₀.trans_le (S.ha_lo hp)

lemma ha_ne {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : S.a p ≠ 0 := (S.ha_pos hp).ne'

lemma hω_cont : ContinuousOn S.ω (Icc (0 : ℝ) 1) := S.hω.continuousOn

lemma hΩ_cont : ContinuousOn S.Ω (Icc (0 : ℝ) 1) :=
  continuousOn_vorticityPrimitive_Icc S.hω_cont

lemma ha_cont : ContinuousOn S.a (Icc (0 : ℝ) 1) :=
  continuousOn_laminarDerivProfile S.hΩ_cont S.hs

lemma hM₀_pos : 0 < S.M₀ :=
  S.hm₀.trans_le ((S.ha_bdd 0 (left_mem_Icc.mpr zero_le_one)).1.trans
    (S.ha_bdd 0 (left_mem_Icc.mpr zero_le_one)).2)

lemma hCφ_pos : 0 < S.Cφ := S.hcφ.trans_le S.hCφ

lemma hlam_pos : 0 < S.lam := S.hprinc.lam_pos

lemma hlam_le_half : S.lam ≤ 1 / 2 := by
  have h1 : S.lam ^ 2 ≤ (1 / 2) ^ 2 :=
    (S.hlam_sq.trans (min_le_right _ _)).trans (by norm_num)
  nlinarith [S.hlam_pos]

lemma hCres_pos : 0 < S.Cres :=
  stripResolventConst_pos S.hm₀ S.hM₀_pos S.hcφ S.hCφ S.hm₁

lemma hCflux_pos : 0 < S.Cflux :=
  lt_of_lt_of_le (mul_pos (mul_pos (by positivity) Real.pi_pos) S.hCres_pos) (le_max_right _ _)

lemma hM1Val_pos : 0 < S.M1Val := S.hm₁.trans_le S.hM1_lo

lemma hK1Val_pos : 0 < S.K1Val := S.hk₁.trans_le S.hK1_lo

lemma hφ_bdd4 : ∀ p ∈ Icc (0 : ℝ) 1,
    S.cφ * p ≤ S.φ p ∧ S.φ p ≤ S.Cφ ∧
    S.cφ ≤ derivWithin S.φ (Icc (0 : ℝ) 1) p ∧ derivWithin S.φ (Icc (0 : ℝ) 1) p ≤ S.Cφ :=
  fun p hp ↦ ⟨(S.hφ_bdd p hp).1, (S.hφ_bdd p hp).2.1, (S.hφ_bdd p hp).2.2.1,
    (S.hφ_bdd p hp).2.2.2.1⟩

/-- Vertical slice `a(p)` in `StripSlice`. -/
noncomputable def aSlice : StripSlice := sliceOfReal S.a S.ha_cont

/-- Vertical slice `a(p)⁻¹` in `StripSlice`. -/
noncomputable def aInvSlice : StripSlice :=
  sliceOfReal (fun p ↦ (S.a p)⁻¹) (S.ha_cont.inv₀ fun _ hp ↦ S.ha_ne hp)

/-- Vertical slice `a(p)^3` in `StripSlice`. -/
noncomputable def aCubeSlice : StripSlice := sliceOfReal (fun p ↦ S.a p ^ 3) (S.ha_cont.pow 3)

/-- Vertical slice `a(p)^{-3}` in `StripSlice`. -/
noncomputable def aInv3Slice : StripSlice :=
  sliceOfReal (fun p ↦ (S.a p ^ 3)⁻¹)
    ((S.ha_cont.pow 3).inv₀ fun _ hp ↦ pow_ne_zero 3 (S.ha_ne hp))

/-- Vertical slice `a(p)^{-4}` in `StripSlice`. -/
noncomputable def aInv4Slice : StripSlice :=
  sliceOfReal (fun p ↦ (S.a p ^ 4)⁻¹)
    ((S.ha_cont.pow 4).inv₀ fun _ hp ↦ pow_ne_zero 4 (S.ha_ne hp))

/-- Vertical slice `φ(p)` in `StripSlice`. -/
noncomputable def phiSlice : StripSlice := sliceOfReal S.φ S.hprinc.robin.continuousOn_phi

/-- Vertical slice `φ'(p)` in `StripSlice`. -/
noncomputable def phiDerivSlice : StripSlice :=
  sliceOfReal (derivWithin S.φ (Icc (0 : ℝ) 1)) S.hprinc.robin.continuousOn_derivWithin

/-- Vertical slice `φ(p) / a(p)` in `StripSlice`. -/
noncomputable def phiDivASlice : StripSlice :=
  sliceOfReal (fun p ↦ S.φ p / S.a p)
    (S.hprinc.robin.continuousOn_phi.div S.ha_cont fun _ hp ↦ S.ha_ne hp)

@[simp] lemma aSlice_apply (p : Icc (0 : ℝ) 1) : S.aSlice p = (S.a p.1 : ℂ) := by
  unfold aSlice; exact sliceOfReal_apply _ _ p

@[simp] lemma aInvSlice_apply (p : Icc (0 : ℝ) 1) : S.aInvSlice p = ((S.a p.1 : ℂ)⁻¹) := by
  unfold aInvSlice; exact (sliceOfReal_apply _ _ p).trans (Complex.ofReal_inv _)

@[simp] lemma aCubeSlice_apply (p : Icc (0 : ℝ) 1) :
    S.aCubeSlice p = ((S.a p.1 ^ 3 : ℝ) : ℂ) := by
  unfold aCubeSlice; exact sliceOfReal_apply _ _ p

@[simp] lemma aInv3Slice_apply (p : Icc (0 : ℝ) 1) :
    S.aInv3Slice p = (((S.a p.1 ^ 3)⁻¹ : ℝ) : ℂ) := by
  unfold aInv3Slice; exact sliceOfReal_apply _ _ p

@[simp] lemma aInv4Slice_apply (p : Icc (0 : ℝ) 1) :
    S.aInv4Slice p = (((S.a p.1 ^ 4)⁻¹ : ℝ) : ℂ) := by
  unfold aInv4Slice; exact sliceOfReal_apply _ _ p

@[simp] lemma phiSlice_apply (p : Icc (0 : ℝ) 1) : S.phiSlice p = (S.φ p.1 : ℂ) := by
  unfold phiSlice; exact sliceOfReal_apply _ _ p

@[simp] lemma phiDerivSlice_apply (p : Icc (0 : ℝ) 1) :
    S.phiDerivSlice p = ((derivWithin S.φ (Icc (0 : ℝ) 1) p.1 : ℝ) : ℂ) := by
  unfold phiDerivSlice; exact sliceOfReal_apply _ _ p

@[simp] lemma phiDivASlice_apply (p : Icc (0 : ℝ) 1) :
    S.phiDivASlice p = ((S.φ p.1 / S.a p.1 : ℝ) : ℂ) := by
  unfold phiDivASlice; exact sliceOfReal_apply _ _ p

lemma aSlice_mul_aInvSlice : S.aSlice * S.aInvSlice = 1 := by
  ext p
  simp only [ContinuousMap.mul_apply, ContinuousMap.one_apply, aSlice_apply, aInvSlice_apply]
  have hne : (S.a p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (S.ha_ne p.2)
  exact mul_inv_cancel₀ hne

lemma norm_aSlice_le : ‖S.aSlice‖ ≤ S.M₀ :=
  norm_sliceOfReal_le S.a S.ha_cont S.hM₀_pos.le fun p hp ↦ by
    have hpos : 0 < S.a p := S.hm₀.trans_le (S.ha_bdd p hp).1
    rw [abs_of_pos hpos]
    exact (S.ha_bdd p hp).2

lemma norm_aInvSlice_le : ‖S.aInvSlice‖ ≤ S.m₀⁻¹ :=
  norm_sliceOfReal_le _ _ (inv_nonneg.mpr S.hm₀.le) fun p hp ↦ by
    have hpos : 0 < S.a p := S.hm₀.trans_le (S.ha_bdd p hp).1
    rw [abs_of_pos (inv_pos.mpr hpos)]
    exact inv_anti₀ S.hm₀ (S.ha_bdd p hp).1

lemma norm_aCubeSlice_le : ‖S.aCubeSlice‖ ≤ S.M₀ ^ 3 :=
  norm_sliceOfReal_le _ _ (pow_nonneg S.hM₀_pos.le 3) fun p hp ↦ by
    have hpos : 0 < S.a p := S.hm₀.trans_le (S.ha_bdd p hp).1
    rw [abs_of_pos (pow_pos hpos 3)]
    exact pow_le_pow_left₀ hpos.le (S.ha_bdd p hp).2 3

lemma norm_aInv3Slice_le : ‖S.aInv3Slice‖ ≤ (S.m₀ ^ 3)⁻¹ :=
  norm_sliceOfReal_le _ _ (inv_nonneg.mpr (pow_nonneg S.hm₀.le 3)) fun p hp ↦ by
    have hpos : 0 < S.a p := S.hm₀.trans_le (S.ha_bdd p hp).1
    rw [abs_of_pos (inv_pos.mpr (pow_pos hpos 3))]
    exact inv_anti₀ (pow_pos S.hm₀ 3) (pow_le_pow_left₀ S.hm₀.le (S.ha_bdd p hp).1 3)

lemma norm_aInv4Slice_le : ‖S.aInv4Slice‖ ≤ (S.m₀ ^ 4)⁻¹ :=
  norm_sliceOfReal_le _ _ (inv_nonneg.mpr (pow_nonneg S.hm₀.le 4)) fun p hp ↦ by
    have hpos : 0 < S.a p := S.hm₀.trans_le (S.ha_bdd p hp).1
    rw [abs_of_pos (inv_pos.mpr (pow_pos hpos 4))]
    exact inv_anti₀ (pow_pos S.hm₀ 4) (pow_le_pow_left₀ S.hm₀.le (S.ha_bdd p hp).1 4)

lemma norm_phiSlice_le : ‖S.phiSlice‖ ≤ S.Cφ :=
  norm_sliceOfReal_le S.φ S.hprinc.robin.continuousOn_phi S.hCφ_pos.le fun p hp ↦
    abs_le.mpr ⟨by nlinarith [(S.hφ_bdd p hp).1, hp.1, S.hcφ, S.hCφ], (S.hφ_bdd p hp).2.1⟩

lemma norm_phiDerivSlice_le : ‖S.phiDerivSlice‖ ≤ S.Cφ :=
  norm_sliceOfReal_le _ _ S.hCφ_pos.le fun p hp ↦
    abs_le.mpr ⟨by linarith [(S.hφ_bdd p hp).2.2.1, S.hcφ, S.hCφ], (S.hφ_bdd p hp).2.2.2.1⟩

/-- Continuous linear functional `f ↦ ∫₀¹ φ(p) f(p) dp`. -/
noncomputable def intPhiCLM : StripSlice →L[ℂ] ℂ :=
  sliceIntWeightCLM S.φ S.hprinc.robin.continuousOn_phi S.Cφ S.hCφ_pos.le fun p hp ↦
    abs_le.mpr ⟨by nlinarith [(S.hφ_bdd p hp).1, hp.1, S.hcφ, S.hCφ], (S.hφ_bdd p hp).2.1⟩

/-- Continuous linear functional `f ↦ ∫₀¹ φ'(p) f(p) dp`. -/
noncomputable def intPhiDerivCLM : StripSlice →L[ℂ] ℂ :=
  sliceIntWeightCLM (derivWithin S.φ (Icc (0 : ℝ) 1)) S.hprinc.robin.continuousOn_derivWithin
    S.Cφ S.hCφ_pos.le fun p hp ↦
      abs_le.mpr ⟨by linarith [(S.hφ_bdd p hp).2.2.1, S.hcφ, S.hCφ], (S.hφ_bdd p hp).2.2.2.1⟩

@[simp] lemma intPhiCLM_apply (f : StripSlice) :
    S.intPhiCLM f = ∫ p in (0 : ℝ)..1, (S.φ p : ℂ) * evalClamped f p := by
  unfold intPhiCLM; exact sliceIntWeightCLM_apply _ _ _ _ _ f

@[simp] lemma intPhiDerivCLM_apply (f : StripSlice) :
    S.intPhiDerivCLM f =
      ∫ p in (0 : ℝ)..1, ((derivWithin S.φ (Icc (0 : ℝ) 1) p : ℝ) : ℂ) * evalClamped f p := by
  unfold intPhiDerivCLM; exact sliceIntWeightCLM_apply _ _ _ _ _ f

lemma conjSliceSLM_aSlice : conjSliceSLM S.aSlice = S.aSlice :=
  conjSliceSLM_sliceOfReal _ _

lemma conjSliceSLM_aInvSlice : conjSliceSLM S.aInvSlice = S.aInvSlice :=
  conjSliceSLM_sliceOfReal _ _

lemma conjSliceSLM_aCubeSlice : conjSliceSLM S.aCubeSlice = S.aCubeSlice :=
  conjSliceSLM_sliceOfReal _ _

lemma conjSliceSLM_aInv3Slice : conjSliceSLM S.aInv3Slice = S.aInv3Slice :=
  conjSliceSLM_sliceOfReal _ _

lemma conjSliceSLM_aInv4Slice : conjSliceSLM S.aInv4Slice = S.aInv4Slice :=
  conjSliceSLM_sliceOfReal _ _

lemma conjSliceSLM_phiSlice : conjSliceSLM S.phiSlice = S.phiSlice :=
  conjSliceSLM_sliceOfReal _ _

lemma conjSliceSLM_phiDerivSlice : conjSliceSLM S.phiDerivSlice = S.phiDerivSlice :=
  conjSliceSLM_sliceOfReal _ _

lemma norm_intPhiCLM_le : ‖S.intPhiCLM‖ ≤ S.Cφ :=
  norm_sliceIntWeightCLM_le _ _ _ _ _

lemma norm_intPhiDerivCLM_le : ‖S.intPhiDerivCLM‖ ≤ S.Cφ :=
  norm_sliceIntWeightCLM_le _ _ _ _ _

lemma intPhiCLM_conj (f : StripSlice) :
    S.intPhiCLM (conjSlice f) = starRingEnd ℂ (S.intPhiCLM f) :=
  sliceIntWeightCLM_conj _ _ _ _ _ f

lemma intPhiDerivCLM_conj (f : StripSlice) :
    S.intPhiDerivCLM (conjSlice f) = starRingEnd ℂ (S.intPhiDerivCLM f) :=
  sliceIntWeightCLM_conj _ _ _ _ _ f

/-! ### Frequency-Pointwise Resolvent and $\lambda$-Uniform Flux Operator -/

/-- The 1D strip BVP resolvent CLM specialized to `S : StripBackground`. -/
noncomputable def resCLM {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1) (k : ℝ) :
    (StripSlice × StripSlice) →L[ℂ] (StripSlice × StripSlice) :=
  stripResolventCLM S.hω_cont S.hs S.hm₀ S.hMω S.hcφ S.hCφ S.hm₁ S.ha_bdd
    (fun p hp ↦ (S.hω_bdd p hp).1) S.hprinc S.hφ_bdd4 S.hM1_lo hσ hσ1 S.hlam_sq k

lemma isStripBvpSol_resCLM {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1) (k : ℝ)
    (n₁ m₂ : StripSlice) :
    IsStripBvpSol (vorticityPrimitive S.ω) S.s S.lam S.φ σ k n₁ m₂
      (evalClamped ((S.resCLM hσ hσ1 k (n₁, m₂)).1))
      (evalClamped ((S.resCLM hσ hσ1 k (n₁, m₂)).2)) :=
  isStripBvpSol_stripResolventCLM S.hω_cont S.hs S.hm₀ S.hMω S.hcφ S.hCφ S.hm₁ S.ha_bdd
    (fun p hp ↦ (S.hω_bdd p hp).1) S.hprinc S.hφ_bdd4 S.hM1_lo hσ hσ1 S.hlam_sq k n₁ m₂

/-- The 1D flux resolvent CLM `(n₁, m₂) ↦ (a^3 (w - n₁), (i ζ) • u)`. -/
noncomputable def fluxCLM {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1) (k : ℝ) :
    (StripSlice × StripSlice) →L[ℂ] (StripSlice × StripSlice) :=
  ContinuousLinearMap.prod
    ((ContinuousLinearMap.mul ℂ StripSlice S.aCubeSlice).comp
      ((ContinuousLinearMap.snd ℂ StripSlice StripSlice).comp (S.resCLM hσ hσ1 k) -
        ContinuousLinearMap.fst ℂ StripSlice StripSlice))
    ((Complex.I * stripFreq S.lam σ k) •
      ((ContinuousLinearMap.fst ℂ StripSlice StripSlice).comp (S.resCLM hσ hσ1 k)))

lemma fluxCLM_apply {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1) (k : ℝ)
    (x : StripSlice × StripSlice) :
    S.fluxCLM hσ hσ1 k x =
      (S.aCubeSlice * ((S.resCLM hσ hσ1 k x).2 - x.1),
        (Complex.I * stripFreq S.lam σ k) • (S.resCLM hσ hσ1 k x).1) := by
  unfold fluxCLM
  rfl

lemma norm_resCLM_le {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1) (k : ℝ) :
    ‖S.resCLM hσ hσ1 k‖ ≤ 2 * S.Cres := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_two S.hCres_pos.le) fun x ↦ ?_
  have hbd := stripResolventCLM_norm_bound S.hω_cont S.hs S.hm₀ S.hMω S.hcφ S.hCφ S.hm₁ S.ha_bdd
    (fun p hp ↦ (S.hω_bdd p hp).1) S.hprinc S.hφ_bdd4 S.hM1_lo hσ hσ1 S.hlam_sq k x.1 x.2
  have hx12 : ‖x.1‖ + ‖x.2‖ ≤ 2 * ‖x‖ := by
    have h1 : ‖x.1‖ ≤ ‖x‖ := norm_fst_le x
    have h2 : ‖x.2‖ ≤ ‖x‖ := norm_snd_le x
    linarith
  have h1 : ‖(S.resCLM hσ hσ1 k x).1‖ ≤ 2 * S.Cres * ‖x‖ := by
    have hge : 1 ≤ 1 + S.lam * |k| := by nlinarith [S.hlam_pos, abs_nonneg k]
    have hle1 : ‖(S.resCLM hσ hσ1 k x).1‖ ≤ (1 + S.lam * |k|) * ‖(S.resCLM hσ hσ1 k x).1‖ :=
      le_mul_of_one_le_left (norm_nonneg _) hge
    calc ‖(S.resCLM hσ hσ1 k x).1‖
        ≤ S.Cres * (‖x.1‖ + ‖x.2‖) := hle1.trans hbd.1
      _ ≤ S.Cres * (2 * ‖x‖) := mul_le_mul_of_nonneg_left hx12 S.hCres_pos.le
      _ = 2 * S.Cres * ‖x‖ := by ring
  have h2 : ‖(S.resCLM hσ hσ1 k x).2‖ ≤ 2 * S.Cres * ‖x‖ := by
    calc ‖(S.resCLM hσ hσ1 k x).2‖
        ≤ S.Cres * (‖x.1‖ + ‖x.2‖) := hbd.2
      _ ≤ S.Cres * (2 * ‖x‖) := mul_le_mul_of_nonneg_left hx12 S.hCres_pos.le
      _ = 2 * S.Cres * ‖x‖ := by ring
  exact max_le h1 h2

lemma continuous_resCLM {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1) :
    Continuous (S.resCLM hσ hσ1) :=
  continuous_stripResolventCLM S.hω_cont S.hs S.hm₀ S.hMω S.hcφ S.hCφ S.hm₁ S.ha_bdd
    (fun p hp ↦ (S.hω_bdd p hp).1) S.hprinc S.hφ_bdd4 S.hM1_lo hσ hσ1 S.hlam_sq

lemma norm_fluxCLM_le {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1) (k : ℝ) :
    ‖S.fluxCLM hσ hσ1 k‖ ≤ S.Cflux := by
  refine ContinuousLinearMap.opNorm_le_bound _ S.hCflux_pos.le fun x ↦ ?_
  rw [S.fluxCLM_apply]
  have hbd := stripResolventCLM_norm_bound S.hω_cont S.hs S.hm₀ S.hMω S.hcφ S.hCφ S.hm₁ S.ha_bdd
    (fun p hp ↦ (S.hω_bdd p hp).1) S.hprinc S.hφ_bdd4 S.hM1_lo hσ hσ1 S.hlam_sq k x.1 x.2
  have hx12 : ‖x.1‖ + ‖x.2‖ ≤ 2 * ‖x‖ := by
    have h1 : ‖x.1‖ ≤ ‖x‖ := le_max_left _ _
    have h2 : ‖x.2‖ ≤ ‖x‖ := le_max_right _ _
    linarith
  have hfst : ‖S.aCubeSlice * ((S.resCLM hσ hσ1 k x).2 - x.1)‖ ≤ S.Cflux * ‖x‖ := by
    have hw : ‖(S.resCLM hσ hσ1 k x).2‖ ≤ S.Cres * (‖x.1‖ + ‖x.2‖) := hbd.2
    have hsub : ‖(S.resCLM hσ hσ1 k x).2 - x.1‖ ≤ (S.Cres + 1) * (2 * ‖x‖) := by
      calc ‖(S.resCLM hσ hσ1 k x).2 - x.1‖
          ≤ ‖(S.resCLM hσ hσ1 k x).2‖ + ‖x.1‖ := norm_sub_le _ _
        _ ≤ S.Cres * (‖x.1‖ + ‖x.2‖) + (‖x.1‖ + ‖x.2‖) := by linarith [norm_nonneg x.2]
        _ = (S.Cres + 1) * (‖x.1‖ + ‖x.2‖) := by ring
        _ ≤ (S.Cres + 1) * (2 * ‖x‖) :=
            mul_le_mul_of_nonneg_left hx12 (by linarith [S.hCres_pos])
    calc ‖S.aCubeSlice * ((S.resCLM hσ hσ1 k x).2 - x.1)‖
        ≤ ‖S.aCubeSlice‖ * ‖(S.resCLM hσ hσ1 k x).2 - x.1‖ := norm_mul_le _ _
      _ ≤ S.M₀ ^ 3 * ((S.Cres + 1) * (2 * ‖x‖)) :=
          mul_le_mul S.norm_aCubeSlice_le hsub (norm_nonneg _) (pow_nonneg S.hM₀_pos.le 3)
      _ = 2 * S.M₀ ^ 3 * (S.Cres + 1) * ‖x‖ := by ring
      _ ≤ S.Cflux * ‖x‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x)
  have hsnd : ‖(Complex.I * stripFreq S.lam σ k) • (S.resCLM hσ hσ1 k x).1‖ ≤ S.Cflux * ‖x‖ := by
    have hζ : ‖Complex.I * stripFreq S.lam σ k‖ ≤ 2 * Real.pi * (1 + S.lam * |k|) := by
      rw [norm_mul, Complex.norm_I, one_mul]
      have hre : |(stripFreq S.lam σ k).re| = 2 * Real.pi * S.lam * |k| := by
        rw [stripFreq_re, abs_mul,
          abs_of_pos (mul_pos (mul_pos zero_lt_two Real.pi_pos) S.hlam_pos)]
      have him : |(stripFreq S.lam σ k).im| ≤ 2 * Real.pi := by
        rw [stripFreq_im, abs_of_nonneg (mul_nonneg S.hlam_pos.le hσ.1)]
        have hls : S.lam * σ ≤ 3 / 4 := by nlinarith [S.hlam_le_half, hσ.1, hσ.2]
        linarith [Real.two_le_pi]
      calc ‖stripFreq S.lam σ k‖
          ≤ |(stripFreq S.lam σ k).re| + |(stripFreq S.lam σ k).im| :=
            Complex.norm_le_abs_re_add_abs_im _
        _ ≤ 2 * Real.pi * S.lam * |k| + 2 * Real.pi := by linarith
        _ = 2 * Real.pi * (1 + S.lam * |k|) := by ring
    calc ‖(Complex.I * stripFreq S.lam σ k) • (S.resCLM hσ hσ1 k x).1‖
        = ‖Complex.I * stripFreq S.lam σ k‖ * ‖(S.resCLM hσ hσ1 k x).1‖ := norm_smul _ _
      _ ≤ (2 * Real.pi * (1 + S.lam * |k|)) * ‖(S.resCLM hσ hσ1 k x).1‖ :=
          mul_le_mul_of_nonneg_right hζ (norm_nonneg _)
      _ = 2 * Real.pi * ((1 + S.lam * |k|) * ‖(S.resCLM hσ hσ1 k x).1‖) := by ring
      _ ≤ 2 * Real.pi * (S.Cres * (‖x.1‖ + ‖x.2‖)) :=
          mul_le_mul_of_nonneg_left hbd.1 (by positivity)
      _ ≤ 2 * Real.pi * (S.Cres * (2 * ‖x‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx12 S.hCres_pos.le) (by positivity)
      _ = 4 * Real.pi * S.Cres * ‖x‖ := by ring
      _ ≤ S.Cflux * ‖x‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x)
  exact max_le hfst hsnd

lemma continuous_fluxCLM {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1) :
    Continuous (S.fluxCLM hσ hσ1) := by
  have hres := S.continuous_resCLM hσ hσ1
  have h1 : Continuous fun k ↦
      (ContinuousLinearMap.mul ℂ StripSlice S.aCubeSlice).comp
        ((ContinuousLinearMap.snd ℂ StripSlice StripSlice).comp (S.resCLM hσ hσ1 k) -
          ContinuousLinearMap.fst ℂ StripSlice StripSlice) := by
    have hsnd : Continuous fun k ↦
        (ContinuousLinearMap.snd ℂ StripSlice StripSlice).comp (S.resCLM hσ hσ1 k) :=
      ((ContinuousLinearMap.compL ℂ (StripSlice × StripSlice)
        (StripSlice × StripSlice) StripSlice)
        (ContinuousLinearMap.snd ℂ StripSlice StripSlice)).continuous.comp hres
    exact ((ContinuousLinearMap.compL ℂ (StripSlice × StripSlice) StripSlice StripSlice)
      (ContinuousLinearMap.mul ℂ StripSlice S.aCubeSlice)).continuous.comp
      (hsnd.sub continuous_const)
  have h2 : Continuous fun k ↦
      (Complex.I * stripFreq S.lam σ k) •
        ((ContinuousLinearMap.fst ℂ StripSlice StripSlice).comp (S.resCLM hσ hσ1 k)) := by
    have hfst : Continuous fun k ↦
        (ContinuousLinearMap.fst ℂ StripSlice StripSlice).comp (S.resCLM hσ hσ1 k) :=
      ((ContinuousLinearMap.compL ℂ (StripSlice × StripSlice)
        (StripSlice × StripSlice) StripSlice)
        (ContinuousLinearMap.fst ℂ StripSlice StripSlice)).continuous.comp hres
    have hsc : Continuous fun k : ℝ ↦ Complex.I * stripFreq S.lam σ k := by
      have hsf : (fun k : ℝ ↦ Complex.I * stripFreq S.lam σ k) =
          fun k ↦ Complex.I * ((2 * Real.pi * S.lam * k : ℝ) +
            Complex.I * (S.lam * σ : ℝ)) := funext fun k ↦ by
        congr 1; apply Complex.ext <;> simp
      rw [hsf]; fun_prop
    exact hsc.smul hfst
  have hprod : Continuous fun p :
      ((StripSlice × StripSlice) →L[ℂ] StripSlice) ×
        ((StripSlice × StripSlice) →L[ℂ] StripSlice) ↦
      ContinuousLinearMap.prod p.1 p.2 := by
    let P : (((StripSlice × StripSlice) →L[ℂ] StripSlice) ×
        ((StripSlice × StripSlice) →L[ℂ] StripSlice)) →L[ℂ]
        ((StripSlice × StripSlice) →L[ℂ] (StripSlice × StripSlice)) :=
      LinearMap.mkContinuous
        { toFun := fun p ↦ ContinuousLinearMap.prod p.1 p.2
          map_add' := fun p q ↦ by ext x <;> rfl
          map_smul' := fun c p ↦ by ext x <;> rfl }
        1 fun p ↦ by
          rw [one_mul]
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg p) fun x ↦ ?_
          exact max_le
            ((p.1.le_opNorm x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x)))
            ((p.2.le_opNorm x).trans
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x)))
    exact P.continuous
  exact hprod.comp (h1.prodMk h2)

lemma resCLM_conj_neg {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1) (k : ℝ)
    (n₁ m₂ : StripSlice) :
    S.resCLM hσ hσ1 (-k) (conjSlice n₁, conjSlice m₂) =
      (conjSlice (S.resCLM hσ hσ1 k (n₁, m₂)).1, conjSlice (S.resCLM hσ hσ1 k (n₁, m₂)).2) :=
  stripResolventCLM_conj_neg S.hω_cont S.hs S.hm₀ S.hMω S.hcφ S.hCφ S.hm₁ S.ha_bdd
    (fun p hp ↦ (S.hω_bdd p hp).1) S.hprinc S.hφ_bdd4 S.hM1_lo hσ hσ1 S.hlam_sq k n₁ m₂

lemma resCLM_even_zero (k : ℝ) (n₁ m₂ : StripSlice) :
    S.resCLM (σ := 0) ⟨le_rfl, by norm_num⟩ zero_ne_one (-k) (n₁, -m₂) =
      S.resCLM (σ := 0) ⟨le_rfl, by norm_num⟩ zero_ne_one k (n₁, m₂) :=
  stripResolventCLM_even_zero S.hω_cont S.hs S.hm₀ S.hMω S.hcφ S.hCφ S.hm₁ S.ha_bdd
    (fun p hp ↦ (S.hω_bdd p hp).1) S.hprinc S.hφ_bdd4 S.hM1_lo S.hlam_sq k n₁ m₂

lemma fluxCLM_conj_neg {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1) (k : ℝ)
    (n₁ m₂ : StripSlice) :
    S.fluxCLM hσ hσ1 (-k) (conjSlice n₁, conjSlice m₂) =
      (conjSlice (S.fluxCLM hσ hσ1 k (n₁, m₂)).1, conjSlice (S.fluxCLM hσ hσ1 k (n₁, m₂)).2) := by
  rw [S.fluxCLM_apply, S.fluxCLM_apply, S.resCLM_conj_neg]
  refine Prod.ext (ContinuousMap.ext fun p ↦ ?_) (ContinuousMap.ext fun p ↦ ?_)
  · simp only [aCubeSlice, ContinuousMap.mul_apply, ContinuousMap.sub_apply, conjSlice_apply,
      sliceOfReal_apply, Complex.star_def, map_mul, map_sub, Complex.conj_ofReal]
  · simp only [ContinuousMap.smul_apply, conjSlice_apply, smul_eq_mul, I_mul_stripFreq_neg,
      Complex.star_def, map_mul]

lemma fluxCLM_even_zero (k : ℝ) (n₁ m₂ : StripSlice) :
    let hσ0 : (0 : ℝ) ∈ Icc (0 : ℝ) (3 / 2) := ⟨le_rfl, by norm_num⟩
    S.fluxCLM hσ0 zero_ne_one (-k) (n₁, -m₂) =
      ((S.fluxCLM hσ0 zero_ne_one k (n₁, m₂)).1, -(S.fluxCLM hσ0 zero_ne_one k (n₁, m₂)).2) := by
  intro hσ0
  rw [S.fluxCLM_apply, S.fluxCLM_apply, S.resCLM_even_zero]
  refine Prod.ext rfl ?_
  rw [stripFreq_zero_sigma_neg, mul_neg, neg_smul]

/-! ### Lifted $W_3(\mathrm{StripSlice})$ Resolvent & Flux Operators -/

/-- Lifted strip resolvent operator on $W_m(\mathrm{StripSlice} \times \mathrm{StripSlice})$. -/
noncomputable def resW (m : ℕ) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1) :
    WeightedFourier (StripSlice × StripSlice) m →L[ℂ]
      WeightedFourier (StripSlice × StripSlice) m :=
  wfMulOp₀ (S.resCLM hσ hσ1) (S.continuous_resCLM hσ hσ1) (2 * S.Cres)
    (mul_nonneg zero_le_two S.hCres_pos.le) (S.norm_resCLM_le hσ hσ1)

/-- Lifted $\lambda$-uniform flux resolvent operator on
$W_m(\mathrm{StripSlice} \times \mathrm{StripSlice})$. -/
noncomputable def fluxW (m : ℕ) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1) :
    WeightedFourier (StripSlice × StripSlice) m →L[ℂ]
      WeightedFourier (StripSlice × StripSlice) m :=
  wfMulOp₀ (S.fluxCLM hσ hσ1) (S.continuous_fluxCLM hσ hσ1) S.Cflux S.hCflux_pos.le
    (S.norm_fluxCLM_le hσ hσ1)

/-- First component $V \in W_3(\mathrm{StripSlice})$ of the lifted strip resolvent. -/
noncomputable def resV {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1)
    (n₁ m₂ : WeightedFourier StripSlice 3) : WeightedFourier StripSlice 3 :=
  wfFst (S.resW 3 hσ hσ1 (wfPair n₁ m₂))

/-- Second component $W \in W_3(\mathrm{StripSlice})$ of the lifted strip resolvent. -/
noncomputable def resW2 {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1)
    (n₁ m₂ : WeightedFourier StripSlice 3) : WeightedFourier StripSlice 3 :=
  wfSnd (S.resW 3 hσ hσ1 (wfPair n₁ m₂))

/-- Vertical derivative flux component $V_p \in W_3(\mathrm{StripSlice})$. -/
noncomputable def fluxVp {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1)
    (n₁ m₂ : WeightedFourier StripSlice 3) : WeightedFourier StripSlice 3 :=
  wfFst (S.fluxW 3 hσ hσ1 (wfPair n₁ m₂))

/-- Scaled horizontal derivative flux component $\lambda V_X \in W_3(\mathrm{StripSlice})$. -/
noncomputable def fluxLamVX {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1)
    (n₁ m₂ : WeightedFourier StripSlice 3) : WeightedFourier StripSlice 3 :=
  wfSnd (S.fluxW 3 hσ hσ1 (wfPair n₁ m₂))

lemma resV_ae_eq {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1)
    (n₁ m₂ : WeightedFourier StripSlice 3) :
    (fun k ↦ S.resV hσ hσ1 n₁ m₂ k) =ᵐ[volume]
      fun k ↦ (S.resCLM hσ hσ1 k (n₁ k, m₂ k)).1 := by
  unfold resV resW
  filter_upwards [wfFst_ae_eq _,
    wfMulOp₀_ae_eq (S.resCLM hσ hσ1) (S.continuous_resCLM hσ hσ1) (2 * S.Cres)
      (mul_nonneg zero_le_two S.hCres_pos.le) (S.norm_resCLM_le hσ hσ1) (wfPair n₁ m₂),
    wfPair_ae_eq n₁ m₂] with k h1 h2 h3
  rw [h1, h2, h3]

lemma resW2_ae_eq {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1)
    (n₁ m₂ : WeightedFourier StripSlice 3) :
    (fun k ↦ S.resW2 hσ hσ1 n₁ m₂ k) =ᵐ[volume]
      fun k ↦ (S.resCLM hσ hσ1 k (n₁ k, m₂ k)).2 := by
  unfold resW2 resW
  filter_upwards [wfSnd_ae_eq _,
    wfMulOp₀_ae_eq (S.resCLM hσ hσ1) (S.continuous_resCLM hσ hσ1) (2 * S.Cres)
      (mul_nonneg zero_le_two S.hCres_pos.le) (S.norm_resCLM_le hσ hσ1) (wfPair n₁ m₂),
    wfPair_ae_eq n₁ m₂] with k h1 h2 h3
  rw [h1, h2, h3]

lemma fluxVp_ae_eq {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1)
    (n₁ m₂ : WeightedFourier StripSlice 3) :
    (fun k ↦ S.fluxVp hσ hσ1 n₁ m₂ k) =ᵐ[volume]
      fun k ↦ (S.fluxCLM hσ hσ1 k (n₁ k, m₂ k)).1 := by
  unfold fluxVp fluxW
  filter_upwards [wfFst_ae_eq _,
    wfMulOp₀_ae_eq (S.fluxCLM hσ hσ1) (S.continuous_fluxCLM hσ hσ1) S.Cflux S.hCflux_pos.le
      (S.norm_fluxCLM_le hσ hσ1) (wfPair n₁ m₂),
    wfPair_ae_eq n₁ m₂] with k h1 h2 h3
  rw [h1, h2, h3]

lemma fluxLamVX_ae_eq {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1)
    (n₁ m₂ : WeightedFourier StripSlice 3) :
    (fun k ↦ S.fluxLamVX hσ hσ1 n₁ m₂ k) =ᵐ[volume]
      fun k ↦ (S.fluxCLM hσ hσ1 k (n₁ k, m₂ k)).2 := by
  unfold fluxLamVX fluxW
  filter_upwards [wfSnd_ae_eq _,
    wfMulOp₀_ae_eq (S.fluxCLM hσ hσ1) (S.continuous_fluxCLM hσ hσ1) S.Cflux S.hCflux_pos.le
      (S.norm_fluxCLM_le hσ hσ1) (wfPair n₁ m₂),
    wfPair_ae_eq n₁ m₂] with k h1 h2 h3
  rw [h1, h2, h3]

lemma norm_resV_le {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1)
    (n₁ m₂ : WeightedFourier StripSlice 3) :
    ‖S.resV hσ hσ1 n₁ m₂‖ ≤ 2 * S.Cres * (‖n₁‖ + ‖m₂‖) := by
  unfold resV resW
  exact (norm_wfFst_le _).trans <| (norm_wfMulOp₀_le _ _ _ _ _ _).trans <|
    mul_le_mul_of_nonneg_left (norm_wfPair_le n₁ m₂) (mul_nonneg zero_le_two S.hCres_pos.le)

lemma norm_resW2_le {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1)
    (n₁ m₂ : WeightedFourier StripSlice 3) :
    ‖S.resW2 hσ hσ1 n₁ m₂‖ ≤ 2 * S.Cres * (‖n₁‖ + ‖m₂‖) := by
  unfold resW2 resW
  exact (norm_wfSnd_le _).trans <| (norm_wfMulOp₀_le _ _ _ _ _ _).trans <|
    mul_le_mul_of_nonneg_left (norm_wfPair_le n₁ m₂) (mul_nonneg zero_le_two S.hCres_pos.le)

lemma norm_fluxVp_le {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1)
    (n₁ m₂ : WeightedFourier StripSlice 3) :
    ‖S.fluxVp hσ hσ1 n₁ m₂‖ ≤ S.Cflux * (‖n₁‖ + ‖m₂‖) := by
  unfold fluxVp fluxW
  exact (norm_wfFst_le _).trans <| (norm_wfMulOp₀_le _ _ _ _ _ _).trans <|
    mul_le_mul_of_nonneg_left (norm_wfPair_le n₁ m₂) S.hCflux_pos.le

lemma norm_fluxLamVX_le {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1)
    (n₁ m₂ : WeightedFourier StripSlice 3) :
    ‖S.fluxLamVX hσ hσ1 n₁ m₂‖ ≤ S.Cflux * (‖n₁‖ + ‖m₂‖) := by
  unfold fluxLamVX fluxW
  exact (norm_wfSnd_le _).trans <| (norm_wfMulOp₀_le _ _ _ _ _ _).trans <|
    mul_le_mul_of_nonneg_left (norm_wfPair_le n₁ m₂) S.hCflux_pos.le

lemma fluxVp_sub {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1)
    (n₁ n₁' m₂ m₂' : WeightedFourier StripSlice 3) :
    S.fluxVp hσ hσ1 n₁ m₂ - S.fluxVp hσ hσ1 n₁' m₂' =
      S.fluxVp hσ hσ1 (n₁ - n₁') (m₂ - m₂') := by
  unfold fluxVp; rw [← map_sub, ← map_sub, wfPair_sub]

lemma fluxLamVX_sub {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1)
    (n₁ n₁' m₂ m₂' : WeightedFourier StripSlice 3) :
    S.fluxLamVX hσ hσ1 n₁ m₂ - S.fluxLamVX hσ hσ1 n₁' m₂' =
      S.fluxLamVX hσ hσ1 (n₁ - n₁') (m₂ - m₂') := by
  unfold fluxLamVX; rw [← map_sub, ← map_sub, wfPair_sub]

lemma fluxVp_eq_aCube_mul {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1)
    (n₁ m₂ : WeightedFourier StripSlice 3) :
    S.fluxVp hσ hσ1 n₁ m₂ =
      wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aCubeSlice)
        (S.resW2 hσ hσ1 n₁ m₂ - n₁) := by
  refine wf_ext_ae ?_
  filter_upwards [S.fluxVp_ae_eq hσ hσ1 n₁ m₂, S.resW2_ae_eq hσ hσ1 n₁ m₂,
    wfMapCLM_ae_eq (ContinuousLinearMap.mul ℂ StripSlice S.aCubeSlice)
      (S.resW2 hσ hσ1 n₁ m₂ - n₁),
    wf_sub_ae (S.resW2 hσ hσ1 n₁ m₂) n₁] with k h1 h2 h3 h4
  rw [h1, h3, h4, h2, S.fluxCLM_apply]
  rfl

lemma fluxLamVX_embed_eq {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1)
    (n₁ m₂ : WeightedFourier StripSlice 3) :
    wfEmbed (by omega : 2 ≤ 3) (S.fluxLamVX hσ hσ1 n₁ m₂) =
      (S.lam : ℂ) • (wfMulFreq 2 (S.resV hσ hσ1 n₁ m₂) -
        (σ : ℂ) • wfEmbed (by omega : 2 ≤ 3) (S.resV hσ hσ1 n₁ m₂)) := by
  refine wf_ext_ae ?_
  set V := S.resV hσ hσ1 n₁ m₂
  filter_upwards [wfEmbed_ae_eq (by omega : 2 ≤ 3) (S.fluxLamVX hσ hσ1 n₁ m₂),
    S.fluxLamVX_ae_eq hσ hσ1 n₁ m₂, S.resV_ae_eq hσ hσ1 n₁ m₂,
    wf_smul_ae (S.lam : ℂ) (wfMulFreq 2 V - (σ : ℂ) • wfEmbed (by omega : 2 ≤ 3) V),
    wf_sub_ae (wfMulFreq 2 V) ((σ : ℂ) • wfEmbed (by omega : 2 ≤ 3) V),
    wf_smul_ae (σ : ℂ) (wfEmbed (by omega : 2 ≤ 3) V),
    wfMulFreq_ae_eq V, wfEmbed_ae_eq (by omega : 2 ≤ 3) V] with k he hf hv hs1 hsub hs2 hmf hev
  rw [he, hf, S.fluxCLM_apply, hs1, hsub, hs2, hmf, hev, hv]
  dsimp only
  rw [smul_sub, smul_smul, smul_smul, ← sub_smul]
  congr 1
  apply Complex.ext
  · simp
  · simp; ring

/-! ### Hermitian and Even/Odd Symmetries -/

private lemma wfConjReflect_of_pair_ae {n₁ m₂ g : WeightedFourier StripSlice 3}
    (T : ℝ → (StripSlice × StripSlice) →L[ℂ] StripSlice)
    (hg_ae : (fun k ↦ g k) =ᵐ[volume] fun k ↦ T k (n₁ k, m₂ k))
    (hT : ∀ k u v, conjSlice (T (-k) (u, v)) = T k (conjSlice u, conjSlice v))
    (hn : wfConjReflect conjSliceSLM norm_conjSliceSLM n₁ = n₁)
    (hm : wfConjReflect conjSliceSLM norm_conjSliceSLM m₂ = m₂) :
    wfConjReflect conjSliceSLM norm_conjSliceSLM g = g := by
  refine wf_ext_ae ?_
  have hgneg := hg_ae.comp_tendsto
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.tendsto_ae
  filter_upwards [wfConjReflect_ae_eq conjSliceSLM norm_conjSliceSLM g, hgneg, hg_ae,
    wfConjReflect_ae_eq conjSliceSLM norm_conjSliceSLM n₁,
    wfConjReflect_ae_eq conjSliceSLM norm_conjSliceSLM m₂] with k h1 h2 h3 hn1 hm1
  dsimp only [Function.comp_apply] at h2
  rw [h1, h2, h3, conjSliceSLM_apply]
  have hn' : conjSlice (n₁ (-k)) = n₁ k := by rw [← conjSliceSLM_apply, ← hn1, hn]
  have hm' : conjSlice (m₂ (-k)) = m₂ k := by rw [← conjSliceSLM_apply, ← hm1, hm]
  have hc := hT k (n₁ (-k)) (m₂ (-k))
  rw [hn', hm'] at hc
  exact hc

lemma wfConjReflect_resV {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1)
    {n₁ m₂ : WeightedFourier StripSlice 3}
    (hn : wfConjReflect conjSliceSLM norm_conjSliceSLM n₁ = n₁)
    (hm : wfConjReflect conjSliceSLM norm_conjSliceSLM m₂ = m₂) :
    wfConjReflect conjSliceSLM norm_conjSliceSLM (S.resV hσ hσ1 n₁ m₂) =
      S.resV hσ hσ1 n₁ m₂ :=
  wfConjReflect_of_pair_ae
    (fun k ↦ (ContinuousLinearMap.fst ℂ StripSlice StripSlice).comp (S.resCLM hσ hσ1 k))
    (S.resV_ae_eq hσ hσ1 n₁ m₂)
    (fun k u v ↦ by
      have hc := congrArg Prod.fst (S.resCLM_conj_neg hσ hσ1 (-k) u v)
      simp only [neg_neg] at hc
      exact hc.symm) hn hm

lemma wfConjReflect_resW2 {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1)
    {n₁ m₂ : WeightedFourier StripSlice 3}
    (hn : wfConjReflect conjSliceSLM norm_conjSliceSLM n₁ = n₁)
    (hm : wfConjReflect conjSliceSLM norm_conjSliceSLM m₂ = m₂) :
    wfConjReflect conjSliceSLM norm_conjSliceSLM (S.resW2 hσ hσ1 n₁ m₂) =
      S.resW2 hσ hσ1 n₁ m₂ :=
  wfConjReflect_of_pair_ae
    (fun k ↦ (ContinuousLinearMap.snd ℂ StripSlice StripSlice).comp (S.resCLM hσ hσ1 k))
    (S.resW2_ae_eq hσ hσ1 n₁ m₂)
    (fun k u v ↦ by
      have hc := congrArg Prod.snd (S.resCLM_conj_neg hσ hσ1 (-k) u v)
      simp only [neg_neg] at hc
      exact hc.symm) hn hm

lemma wfConjReflect_fluxVp {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1)
    {n₁ m₂ : WeightedFourier StripSlice 3}
    (hn : wfConjReflect conjSliceSLM norm_conjSliceSLM n₁ = n₁)
    (hm : wfConjReflect conjSliceSLM norm_conjSliceSLM m₂ = m₂) :
    wfConjReflect conjSliceSLM norm_conjSliceSLM (S.fluxVp hσ hσ1 n₁ m₂) =
      S.fluxVp hσ hσ1 n₁ m₂ := by
  rw [S.fluxVp_eq_aCube_mul,
    wfConjReflect_wfMapCLM_mulLeft conjSliceSLM norm_conjSliceSLM conjSliceSLM_mul,
    aCubeSlice, conjSliceSLM_sliceOfReal, wfConjReflect_sub, S.wfConjReflect_resW2 hσ hσ1 hn hm,
    hn]

lemma wfConjReflect_fluxLamVX {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1)
    {n₁ m₂ : WeightedFourier StripSlice 3}
    (hn : wfConjReflect conjSliceSLM norm_conjSliceSLM n₁ = n₁)
    (hm : wfConjReflect conjSliceSLM norm_conjSliceSLM m₂ = m₂) :
    wfConjReflect conjSliceSLM norm_conjSliceSLM (S.fluxLamVX hσ hσ1 n₁ m₂) =
      S.fluxLamVX hσ hσ1 n₁ m₂ :=
  wfConjReflect_of_pair_ae
    (fun k ↦ (ContinuousLinearMap.snd ℂ StripSlice StripSlice).comp (S.fluxCLM hσ hσ1 k))
    (S.fluxLamVX_ae_eq hσ hσ1 n₁ m₂)
    (fun k u v ↦ by
      have hc := congrArg Prod.snd (S.fluxCLM_conj_neg hσ hσ1 (-k) u v)
      simp only [neg_neg] at hc
      exact hc.symm) hn hm

lemma wfReflect_resV_zero {n₁ m₂ : WeightedFourier StripSlice 3}
    (hn : wfReflect n₁ = n₁) (hm : wfReflect m₂ = -m₂) :
    let hσ0 : (0 : ℝ) ∈ Icc (0 : ℝ) (3 / 2) := ⟨le_rfl, by norm_num⟩
    wfReflect (S.resV hσ0 zero_ne_one n₁ m₂) = S.resV hσ0 zero_ne_one n₁ m₂ := by
  intro hσ0
  refine wf_ext_ae ?_
  have hVneg := (S.resV_ae_eq hσ0 zero_ne_one n₁ m₂).comp_tendsto
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.tendsto_ae
  filter_upwards [wfReflect_ae_eq (S.resV hσ0 zero_ne_one n₁ m₂), hVneg,
    S.resV_ae_eq hσ0 zero_ne_one n₁ m₂, wfReflect_ae_eq n₁, wfReflect_ae_eq m₂,
    wf_neg_ae m₂] with k h1 h2 h3 hn1 hm1 hmneg
  dsimp only [Function.comp_apply] at h2
  rw [h1, h2, h3]
  have hn' : n₁ (-k) = n₁ k := by rw [← hn1, hn]
  have hm' : m₂ (-k) = -(m₂ k) := by rw [← hm1, hm, hmneg]
  rw [hn', hm']
  exact congrArg Prod.fst (S.resCLM_even_zero k (n₁ k) (m₂ k))

lemma wfReflect_resW2_zero {n₁ m₂ : WeightedFourier StripSlice 3}
    (hn : wfReflect n₁ = n₁) (hm : wfReflect m₂ = -m₂) :
    let hσ0 : (0 : ℝ) ∈ Icc (0 : ℝ) (3 / 2) := ⟨le_rfl, by norm_num⟩
    wfReflect (S.resW2 hσ0 zero_ne_one n₁ m₂) = S.resW2 hσ0 zero_ne_one n₁ m₂ := by
  intro hσ0
  refine wf_ext_ae ?_
  have hWneg := (S.resW2_ae_eq hσ0 zero_ne_one n₁ m₂).comp_tendsto
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.tendsto_ae
  filter_upwards [wfReflect_ae_eq (S.resW2 hσ0 zero_ne_one n₁ m₂), hWneg,
    S.resW2_ae_eq hσ0 zero_ne_one n₁ m₂, wfReflect_ae_eq n₁, wfReflect_ae_eq m₂,
    wf_neg_ae m₂] with k h1 h2 h3 hn1 hm1 hmneg
  dsimp only [Function.comp_apply] at h2
  rw [h1, h2, h3]
  have hn' : n₁ (-k) = n₁ k := by rw [← hn1, hn]
  have hm' : m₂ (-k) = -(m₂ k) := by rw [← hm1, hm, hmneg]
  rw [hn', hm']
  exact congrArg Prod.snd (S.resCLM_even_zero k (n₁ k) (m₂ k))

lemma wfReflect_fluxVp_zero {n₁ m₂ : WeightedFourier StripSlice 3}
    (hn : wfReflect n₁ = n₁) (hm : wfReflect m₂ = -m₂) :
    let hσ0 : (0 : ℝ) ∈ Icc (0 : ℝ) (3 / 2) := ⟨le_rfl, by norm_num⟩
    wfReflect (S.fluxVp hσ0 zero_ne_one n₁ m₂) = S.fluxVp hσ0 zero_ne_one n₁ m₂ := by
  intro hσ0
  rw [S.fluxVp_eq_aCube_mul, wfReflect_wfMapCLM, map_sub, S.wfReflect_resW2_zero hn hm, hn]

lemma wfReflect_fluxLamVX_zero {n₁ m₂ : WeightedFourier StripSlice 3}
    (hn : wfReflect n₁ = n₁) (hm : wfReflect m₂ = -m₂) :
    let hσ0 : (0 : ℝ) ∈ Icc (0 : ℝ) (3 / 2) := ⟨le_rfl, by norm_num⟩
    wfReflect (S.fluxLamVX hσ0 zero_ne_one n₁ m₂) = -(S.fluxLamVX hσ0 zero_ne_one n₁ m₂) := by
  intro hσ0
  refine wf_ext_ae ?_
  have hfneg := (S.fluxLamVX_ae_eq hσ0 zero_ne_one n₁ m₂).comp_tendsto
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.tendsto_ae
  filter_upwards [wfReflect_ae_eq (S.fluxLamVX hσ0 zero_ne_one n₁ m₂), hfneg,
    wf_neg_ae (S.fluxLamVX hσ0 zero_ne_one n₁ m₂), S.fluxLamVX_ae_eq hσ0 zero_ne_one n₁ m₂,
    wfReflect_ae_eq n₁, wfReflect_ae_eq m₂, wf_neg_ae m₂] with k h1 h2 h3 h4 hn1 hm1 hmneg
  dsimp only [Function.comp_apply] at h2
  rw [h1, h2, h3, h4]
  have hn' : n₁ (-k) = n₁ k := by rw [← hn1, hn]
  have hm' : m₂ (-k) = -(m₂ k) := by rw [← hm1, hm, hmneg]
  rw [hn', hm']
  exact congrArg Prod.snd (S.fluxCLM_even_zero k (n₁ k) (m₂ k))


end StripBackground

end WaterWave
