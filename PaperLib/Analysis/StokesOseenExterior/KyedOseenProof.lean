/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.StokesOseenExterior.LatticeAmplification
public import PaperLib.Analysis.StokesOseenExterior.SpatialOperators
public import PaperLib.Analysis.StokesOseenExterior.TorusSpace
import PaperLib.Analysis.StokesOseenExterior.OseenUnitLimit
import PaperLib.Analysis.StokesOseenExterior.OseenSmoothWeak

/-!
# Proof of Kyed's Classical Time-Periodic Oseen Maximal $L^q$ Regularity on $\mathbb{R}^3$

This module derives the general-period ($\mathcal{T} > 0$) Kyed classical ($s = 0$) time-periodic
Oseen maximal $L^q$ regularity theorem on $\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3$ from the
unit-period theorem `kyed_oseen_unit_period` via parabolic rescaling
$\Phi(t, x) = (t / \mathcal{T}, s^{-1} x)$ with $s = \sqrt{\mathcal{T}}$ and
$\lambda_1 = s \lambda$:

1. **Parabolic rescaling measure and norm identities** (`ParabolicRescaling`): Haar measure
   invariance of `AddCircle.homeomorphAddCircle`, Jacobian scaling of `torusSpaceMeasure`, and
   exact scaling formulas for global $L^q$, local $L^q(\mathbb{T}_{\mathcal{T}} \times B_R)$, and
   mixed $L^q(\mathbb{T}_{\mathcal{T}}; L^r(\mathbb{R}^3))$ norms.
2. **Weak-derivative pullback under parabolic scaling** (`WeakDerivPullback`): chain-rule scaling
   for `timePartialSpaceTime`, `multiIndexPartialDeriv`, and `spaceMultiPartialSpaceTime`, pulling
   back space-time weak derivatives, weak time derivatives, and slicewise weak derivatives.
3. **General-period theorem** (`kyed_classical_time_periodic_oseen_r3_proof`): assembles the
   rescaled solution, verifies the distributional Oseen equation via
   `isDistributionalModifiedTimePeriodicOseen_of_weak_eq`, and matches all four mixed-norm regimes
   with constant $C_0 \, \Theta(\lambda^2 / \omega)$.
-/

public section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology

/-! ### Section 1: Parabolic Rescaling Homeomorphisms, Measures, and $L^q$ Scaling -/

section ParabolicRescaling

private noncomputable def circleRescale (T : ℝ) [Fact (0 < T)] :
    AddCircle T ≃ₜ AddCircle (1 : ℝ) :=
  AddCircle.homeomorphAddCircle T 1 (Fact.out (p := 0 < T)).ne' one_ne_zero

private noncomputable def euclidInvSmulHomeo (s : ℝ) (hs : 0 < s) : Euclid3 ≃ₜ Euclid3 :=
  Homeomorph.smul (isUnit_iff_ne_zero.2 (inv_ne_zero hs.ne')).unit

private noncomputable def parabolicHomeo (T : ℝ) [Fact (0 < T)] :
    AddCircle T × Euclid3 ≃ₜ AddCircle (1 : ℝ) × Euclid3 :=
  (circleRescale T).prodCongr (euclidInvSmulHomeo (Real.sqrt T) (Real.sqrt_pos.2 Fact.out))

private lemma circleRescale_apply_mk (T : ℝ) [Fact (0 < T)] (t : ℝ) :
    circleRescale T (t : AddCircle T) = ((t * T⁻¹ : ℝ) : AddCircle (1 : ℝ)) := by
  change AddCircle.homeomorphAddCircle T 1 _ one_ne_zero (t : AddCircle T) = _
  rw [AddCircle.homeomorphAddCircle_apply_mk, mul_one]

private lemma parabolicHomeo_apply (T : ℝ) [Fact (0 < T)] (z : AddCircle T × Euclid3) :
    parabolicHomeo T z = (circleRescale T z.1, (Real.sqrt T)⁻¹ • z.2) := rfl

private lemma parabolicHomeo_symm_apply (T : ℝ) [Fact (0 < T)] (w : AddCircle (1 : ℝ) × Euclid3) :
    (parabolicHomeo T).symm w = ((circleRescale T).symm w.1, Real.sqrt T • w.2) := by
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 Fact.out
  change ((circleRescale T).symm w.1,
    ((isUnit_iff_ne_zero.2 (inv_ne_zero hs.ne')).unit⁻¹ : ℝˣ) • w.2) = _
  simp [Units.smul_def]

private lemma measurePreserving_circleRescale (T : ℝ) [Fact (0 < T)] :
    MeasurePreserving (circleRescale T)
      (@AddCircle.haarAddCircle T _) (@AddCircle.haarAddCircle 1 _) := by
  have hT : 0 < T := Fact.out
  refine ⟨(circleRescale T).continuous.measurable, ?_⟩
  ext U hU
  rw [Measure.map_apply (circleRescale T).continuous.measurable hU]
  have hvolT : (volume : Measure (AddCircle T)) (circleRescale T ⁻¹' U) =
      ENNReal.ofReal T * (@AddCircle.haarAddCircle T _) (circleRescale T ⁻¹' U) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]; rfl
  have hvol1 : (volume : Measure (AddCircle (1 : ℝ))) U = (@AddCircle.haarAddCircle 1 _) U := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have hprojT := AddCircle.add_projection_respects_measure (T := T) (0 : ℝ)
    ((circleRescale T).continuous.measurable hU)
  have hproj1 := AddCircle.add_projection_respects_measure (T := (1 : ℝ)) (0 : ℝ) hU
  have hset : ((↑) : ℝ → AddCircle T) ⁻¹' (circleRescale T ⁻¹' U) ∩ Set.Ioc 0 (0 + T) =
      (fun x : ℝ ↦ T⁻¹ • x) ⁻¹' (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' U ∩ Set.Ioc 0 (0 + 1)) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, zero_add, smul_eq_mul,
      circleRescale_apply_mk]
    constructor
    · rintro ⟨hxU, hx0, hxT⟩
      refine ⟨by simpa [mul_comm] using hxU, mul_pos (inv_pos.2 hT) hx0, ?_⟩
      rw [inv_mul_le_iff₀ hT, mul_one]; exact hxT
    · rintro ⟨hxU, hx0, hx1⟩
      refine ⟨by simpa [mul_comm] using hxU, ?_, ?_⟩
      · exact pos_of_mul_pos_right hx0 (inv_pos.2 hT).le
      · rw [inv_mul_le_iff₀ hT, mul_one] at hx1; exact hx1
  have hsmul : (volume : Measure ℝ)
      ((fun x : ℝ ↦ T⁻¹ • x) ⁻¹' (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' U ∩ Set.Ioc 0 (0 + 1))) =
      ENNReal.ofReal T * (volume : Measure ℝ)
        (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' U ∩ Set.Ioc 0 (0 + 1)) := by
    rw [Measure.addHaar_preimage_smul volume (inv_ne_zero hT.ne')]
    simp [Module.finrank_self, abs_of_pos hT]
  have heq : ENNReal.ofReal T * (@AddCircle.haarAddCircle T _) (circleRescale T ⁻¹' U) =
      ENNReal.ofReal T * (@AddCircle.haarAddCircle 1 _) U := by
    rw [← hvolT, hprojT, hset, hsmul, ← hproj1, hvol1]
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 hT).ne' ENNReal.ofReal_ne_top).1 heq

private lemma map_euclidInvSmulHomeo (s : ℝ) (hs : 0 < s) :
    Measure.map (euclidInvSmulHomeo s hs) (volume : Measure Euclid3) =
      ENNReal.ofReal (s ^ 3) • (volume : Measure Euclid3) := by
  have hmap := Measure.map_addHaar_smul (volume : Measure Euclid3) (inv_ne_zero hs.ne')
  have hfin : Module.finrank ℝ Euclid3 = 3 := finrank_euclideanSpace_fin
  have habs : |((s⁻¹ : ℝ) ^ Module.finrank ℝ Euclid3)⁻¹| = s ^ 3 := by
    rw [hfin, inv_pow, inv_inv, abs_of_pos (pow_pos hs 3)]
  rw [habs] at hmap
  exact hmap

private lemma map_parabolicHomeo (T : ℝ) [Fact (0 < T)] :
    Measure.map (parabolicHomeo T) (torusSpaceMeasure T) =
      ENNReal.ofReal (Real.sqrt T ^ 3) • torusSpaceMeasure 1 := by
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 Fact.out
  rw [torusSpaceMeasure_def, torusSpaceMeasure_def]
  change Measure.map (Prod.map (circleRescale T) (euclidInvSmulHomeo (Real.sqrt T) hs))
      ((@AddCircle.haarAddCircle T _).prod volume) = _
  rw [← Measure.map_prod_map _ _ (circleRescale T).continuous.measurable
      (euclidInvSmulHomeo (Real.sqrt T) hs).continuous.measurable,
    (measurePreserving_circleRescale T).map_eq, map_euclidInvSmulHomeo (Real.sqrt T) hs,
    Measure.prod_smul_right]

private lemma map_parabolicHomeo_symm (T : ℝ) [Fact (0 < T)] :
    Measure.map (parabolicHomeo T).symm (torusSpaceMeasure 1) =
      ENNReal.ofReal ((Real.sqrt T ^ 3)⁻¹) • torusSpaceMeasure T := by
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 Fact.out
  have hs3 : 0 < Real.sqrt T ^ 3 := pow_pos hs 3
  have hΦ := map_parabolicHomeo T
  have hmeas : Measurable (parabolicHomeo T).symm := (parabolicHomeo T).symm.continuous.measurable
  have h1 := congrArg (Measure.map (parabolicHomeo T).symm) hΦ
  rw [Measure.map_map hmeas (parabolicHomeo T).continuous.measurable,
    Measure.map_smul (hf := hmeas.aemeasurable)] at h1
  have hid : (⇑(parabolicHomeo T).symm ∘ ⇑(parabolicHomeo T)) = id :=
    funext fun z ↦ (parabolicHomeo T).symm_apply_apply z
  rw [hid, Measure.map_id] at h1
  have h2 := congrArg (fun μ : Measure (AddCircle T × Euclid3) ↦
    ENNReal.ofReal ((Real.sqrt T ^ 3)⁻¹) • μ) h1.symm
  rw [smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.2 hs3.le), inv_mul_cancel₀ hs3.ne',
    ENNReal.ofReal_one, one_smul] at h2
  exact h2

private lemma quasiMeasurePreserving_parabolicHomeo (T : ℝ) [Fact (0 < T)] :
    QuasiMeasurePreserving (parabolicHomeo T) (torusSpaceMeasure T) (torusSpaceMeasure 1) := by
  refine ⟨(parabolicHomeo T).continuous.aemeasurable, ?_⟩
  rw [map_parabolicHomeo T]
  exact Measure.smul_absolutelyContinuous

private lemma map_parabolicHomeo_restrict_ball (T : ℝ) [Fact (0 < T)] {R : ℝ} :
    Measure.map (parabolicHomeo T)
        ((torusSpaceMeasure T).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R)) =
      ENNReal.ofReal (Real.sqrt T ^ 3) •
        ((torusSpaceMeasure 1).restrict
          (Set.univ ×ˢ Metric.ball (0 : Euclid3) (R / Real.sqrt T))) := by
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 Fact.out
  have hpre : parabolicHomeo T ⁻¹' (Set.univ ×ˢ Metric.ball (0 : Euclid3) (R / Real.sqrt T)) =
      Set.univ ×ˢ Metric.ball (0 : Euclid3) R := by
    ext ⟨t, x⟩
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, parabolicHomeo_apply,
      Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le),
      div_eq_inv_mul]
    exact mul_lt_mul_iff_right₀ (inv_pos.2 hs)
  ext A hA
  rw [Measure.map_apply (parabolicHomeo T).continuous.measurable hA,
    Measure.restrict_apply ((parabolicHomeo T).continuous.measurable hA),
    ← hpre, ← Set.preimage_inter,
    ← Measure.map_apply (parabolicHomeo T).continuous.measurable
      (hA.inter (MeasurableSet.univ.prod measurableSet_ball)),
    map_parabolicHomeo T, smul_apply, smul_apply,
    Measure.restrict_apply hA]

private lemma eLpNorm_comp_homeo_of_map_smul {X Y E : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup E] {μ : Measure X} {ν : Measure Y} (e : X ≃ₜ Y)
    {c q : ℝ} (hc : 0 < c) (hq : 0 < q) (hmap : Measure.map e μ = ENNReal.ofReal c • ν)
    (g : Y → E) :
    eLpNorm (g ∘ e) (ENNReal.ofReal q) μ =
      ENNReal.ofReal (c ^ (1 / q)) * eLpNorm g (ENNReal.ofReal q) ν := by
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq).ne'
  have hqt : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  change eLpNorm (g ∘ e.toMeasurableEquiv) (ENNReal.ofReal q) μ = _
  rw [← e.toMeasurableEquiv.measurableEmbedding.eLpNorm_map_measure,
    Homeomorph.toMeasurableEquiv_coe, hmap,
    eLpNorm_smul_measure_of_ne_zero_of_ne_top hq0 hqt, smul_eq_mul,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofReal hq.le,
    ENNReal.ofReal_rpow_of_pos hc]

private lemma memLp_smul_comp_homeo {X Y E : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {ν : Measure Y} (e : X ≃ₜ Y)
    {c q : ℝ} (hc : 0 < c) (hq : 0 < q) (hmap : Measure.map e μ = ENNReal.ofReal c • ν)
    (a : ℝ) {g : Y → E} (hg : MemLp g (ENNReal.ofReal q) ν) :
    MemLp (fun x ↦ a • g (e x)) (ENNReal.ofReal q) μ := by
  have hcomp : MemLp (g ∘ e) (ENNReal.ofReal q) μ := by
    refine memLp_iff.2 ?_
    rw [eLpNorm_comp_homeo_of_map_smul e hc hq hmap g]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top
  exact hcomp.const_smul a

private lemma lpNorm_smul_comp_homeo {X Y E : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {ν : Measure Y} (e : X ≃ₜ Y)
    {c q : ℝ} (hc : 0 < c) (hq : 0 < q) (hmap : Measure.map e μ = ENNReal.ofReal c • ν)
    {a : ℝ} (ha : 0 ≤ a) (g : Y → E) :
    lpNorm (fun x ↦ a • g (e x)) (ENNReal.ofReal q) μ =
      a * c ^ (1 / q) * lpNorm g (ENNReal.ofReal q) ν := by
  change (eLpNorm (a • (g ∘ e)) (ENNReal.ofReal q) μ).toReal = _
  rw [eLpNorm_const_smul, eLpNorm_comp_homeo_of_map_smul e hc hq hmap g,
    ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_eNorm, Real.norm_of_nonneg ha,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hc.le _), mul_assoc]
  rfl

private lemma memMixed_and_norm_parabolic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) [Fact (0 < T)] {q r a : ℝ} (hr : 0 < r) (ha : 0 < a)
    {g₁ : AddCircle (1 : ℝ) × Euclid3 → E} (hg₁ : MemMixedTorusSpaceLp 1 q r g₁) :
    MemMixedTorusSpaceLp T q r (fun z ↦ a • g₁ (parabolicHomeo T z)) ∧
      mixedTorusSpaceLpNorm T q r (fun z ↦ a • g₁ (parabolicHomeo T z)) =
        a * Real.sqrt T ^ (3 / r) * mixedTorusSpaceLpNorm 1 q r g₁ := by
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 Fact.out
  have hs3 : 0 < Real.sqrt T ^ 3 := pow_pos hs 3
  have hs_rpow : (Real.sqrt T ^ 3) ^ (1 / r) = Real.sqrt T ^ (3 / r) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]; push_cast; rw [mul_one_div]
  have haesm : AEStronglyMeasurable (fun z ↦ a • g₁ (parabolicHomeo T z)) (torusSpaceMeasure T) :=
    (hg₁.1.comp_quasiMeasurePreserving (quasiMeasurePreserving_parabolicHomeo T)).const_smul a
  have hslice_mem : ∀ᵐ t ∂(@AddCircle.haarAddCircle T _),
      MemLp (fun x ↦ a • g₁ (parabolicHomeo T (t, x))) (ENNReal.ofReal r) volume := by
    have hpull := (measurePreserving_circleRescale T).quasiMeasurePreserving.ae hg₁.2.1
    filter_upwards [hpull] with t ht
    exact memLp_smul_comp_homeo (euclidInvSmulHomeo (Real.sqrt T) hs) hs3 hr
      (map_euclidInvSmulHomeo (Real.sqrt T) hs) a ht
  have hslice_norm : (fun t : AddCircle T ↦
        lpNorm (fun x ↦ a • g₁ (parabolicHomeo T (t, x))) (ENNReal.ofReal r) volume) =
      fun t : AddCircle T ↦ (a * Real.sqrt T ^ (3 / r)) •
        (fun τ : AddCircle (1 : ℝ) ↦ lpNorm (fun y ↦ g₁ (τ, y)) (ENNReal.ofReal r) volume)
          (circleRescale T t) := by
    ext t
    change lpNorm (fun x ↦ a • g₁ (circleRescale T t, euclidInvSmulHomeo (Real.sqrt T) hs x))
      (ENNReal.ofReal r) volume = _
    rw [lpNorm_smul_comp_homeo (euclidInvSmulHomeo (Real.sqrt T) hs) hs3 hr
      (map_euclidInvSmulHomeo (Real.sqrt T) hs) ha.le (fun y ↦ g₁ (circleRescale T t, y)),
      hs_rpow, smul_eq_mul]
  have houter_mem : MemLp (fun t : AddCircle T ↦
        lpNorm (fun x ↦ a • g₁ (parabolicHomeo T (t, x))) (ENNReal.ofReal r) volume)
      (ENNReal.ofReal q) (@AddCircle.haarAddCircle T _) := by
    rw [hslice_norm]
    exact (hg₁.2.2.comp_measurePreserving (measurePreserving_circleRescale T)).const_smul
      (a * Real.sqrt T ^ (3 / r))
  have houter_norm : mixedTorusSpaceLpNorm T q r (fun z ↦ a • g₁ (parabolicHomeo T z)) =
      a * Real.sqrt T ^ (3 / r) * mixedTorusSpaceLpNorm 1 q r g₁ := by
    rw [mixedTorusSpaceLpNorm_def, hslice_norm]
    change (eLpNorm ((a * Real.sqrt T ^ (3 / r)) •
      ((fun τ : AddCircle (1 : ℝ) ↦ lpNorm (fun y ↦ g₁ (τ, y)) (ENNReal.ofReal r) volume) ∘
        circleRescale T)) (ENNReal.ofReal q) (@AddCircle.haarAddCircle T _)).toReal = _
    rw [eLpNorm_const_smul,
      eLpNorm_comp_measurePreserving hg₁.2.2.aestronglyMeasurable
        (measurePreserving_circleRescale T),
      ENNReal.toReal_mul, toReal_eNorm,
      Real.norm_of_nonneg (mul_nonneg ha.le (Real.rpow_nonneg hs.le _))]
    rfl
  exact ⟨⟨haesm, hslice_mem, houter_mem⟩, houter_norm⟩

end ParabolicRescaling

/-! ### Section 2: Test-Function Scaling and Weak-Derivative Pullback -/

section WeakDerivPullback

private lemma locallyIntegrable_smul_measure {X E : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {f : X → E} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hf : LocallyIntegrable f μ) : LocallyIntegrable f (c • μ) := by
  intro x
  obtain ⟨U, hU, hint⟩ := hf x
  exact ⟨U, hU, by rw [IntegrableOn, Measure.restrict_smul]; exact hint.smul_measure hc⟩

private lemma locallyIntegrable_comp_parabolic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) [Fact (0 < T)] (a : ℝ) {g₁ : AddCircle (1 : ℝ) × Euclid3 → E}
    (hg₁ : LocallyIntegrable g₁ (torusSpaceMeasure 1)) :
    LocallyIntegrable (fun z ↦ a • g₁ (parabolicHomeo T z)) (torusSpaceMeasure T) := by
  have hcomp : LocallyIntegrable (g₁ ∘ parabolicHomeo T) (torusSpaceMeasure T) :=
    (locallyIntegrable_map_homeomorph (parabolicHomeo T)).1 (by
      rw [map_parabolicHomeo T]
      exact locallyIntegrable_smul_measure ENNReal.ofReal_ne_top hg₁)
  exact hcomp.smul a

private lemma integral_comp_parabolic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) [Fact (0 < T)] (F : AddCircle (1 : ℝ) × Euclid3 → E) :
    ∫ z, F (parabolicHomeo T z) ∂(torusSpaceMeasure T) =
      (Real.sqrt T ^ 3 : ℝ) • ∫ w, F w ∂(torusSpaceMeasure 1) := by
  have hs3 : 0 ≤ Real.sqrt T ^ 3 := pow_nonneg (Real.sqrt_nonneg T) 3
  change ∫ z, F ((parabolicHomeo T).toMeasurableEquiv z) ∂(torusSpaceMeasure T) = _
  rw [← integral_map_equiv (parabolicHomeo T).toMeasurableEquiv F,
    Homeomorph.toMeasurableEquiv_coe, map_parabolicHomeo T, integral_smul_measure,
    ENNReal.toReal_ofReal hs3]

private lemma partialDerivReal_const_mul (i : Fin 3) (c : ℝ) {ψ : Euclid3 → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (x : Euclid3) :
    partialDerivReal i (fun y ↦ c * ψ y) x = c * partialDerivReal i ψ x := by
  rw [partialDerivReal_apply, partialDerivReal_apply]
  have hd : HasFDerivAt (fun y ↦ c * ψ y) (c • fderiv ℝ ψ x + ψ x • 0) x :=
    (hasFDerivAt_const c x).mul (hψ.differentiable (by simp) x).hasFDerivAt
  rw [hd.fderiv]
  simp [smul_apply]

private lemma partialDerivReal_comp_smul (i : Fin 3) (s : ℝ) {ψ : Euclid3 → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (y : Euclid3) :
    partialDerivReal i (fun w ↦ ψ (s • w)) y = s * partialDerivReal i ψ (s • y) := by
  rw [partialDerivReal_apply, partialDerivReal_apply]
  have hd : HasFDerivAt (fun w : Euclid3 ↦ ψ (s • w))
      ((fderiv ℝ ψ (s • y)).comp (s • ContinuousLinearMap.id ℝ Euclid3)) y :=
    (hψ.differentiable (by simp) (s • y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_smul s)
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]

private lemma iterate_partialDerivReal_contDiff (i : Fin 3) :
    ∀ (n : ℕ) {ψ : Euclid3 → ℝ}, ContDiff ℝ ∞ ψ → ContDiff ℝ ∞ ((partialDerivReal i)^[n] ψ)
  | 0, _, hψ => hψ
  | n + 1, _, hψ => by
      rw [Function.iterate_succ_apply']
      exact contDiff_partialDerivReal i (iterate_partialDerivReal_contDiff i n hψ)

private lemma contDiff_comp_smul_euclid (s : ℝ) {g : Euclid3 → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun w : Euclid3 ↦ g (s • w)) :=
  hg.comp (contDiff_id.const_smul s)

private lemma iterate_partialDerivReal_comp_smul (i : Fin 3) (s : ℝ) :
    ∀ (n : ℕ) {ψ : Euclid3 → ℝ}, ContDiff ℝ ∞ ψ → ∀ y : Euclid3,
      (partialDerivReal i)^[n] (fun w ↦ ψ (s • w)) y =
        s ^ n * (partialDerivReal i)^[n] ψ (s • y)
  | 0, _, _, _ => by simp
  | n + 1, ψ, hψ, y => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have heq : (partialDerivReal i)^[n] (fun w ↦ ψ (s • w)) =
          fun w ↦ s ^ n * (partialDerivReal i)^[n] ψ (s • w) :=
        funext fun w ↦ iterate_partialDerivReal_comp_smul i s n hψ w
      have hcd_n : ContDiff ℝ ∞ ((partialDerivReal i)^[n] ψ) :=
        iterate_partialDerivReal_contDiff i n hψ
      rw [heq, partialDerivReal_const_mul i (s ^ n) (contDiff_comp_smul_euclid s hcd_n) y,
        partialDerivReal_comp_smul i s hcd_n y, pow_succ, mul_assoc]

private lemma multiIndexPartialDeriv_comp_smul (α : Fin 3 → ℕ) (s : ℝ) {ψ : Euclid3 → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (y : Euclid3) :
    multiIndexPartialDeriv α (fun w ↦ ψ (s • w)) y =
      s ^ multiIndexAbs α * multiIndexPartialDeriv α ψ (s • y) := by
  rw [multiIndexPartialDeriv_def, multiIndexPartialDeriv_def]
  have h2 : (partialDerivReal 2)^[α 2] (fun w ↦ ψ (s • w)) =
      fun w ↦ s ^ α 2 * (partialDerivReal 2)^[α 2] ψ (s • w) :=
    funext fun w ↦ iterate_partialDerivReal_comp_smul 2 s (α 2) hψ w
  have hcd2 : ContDiff ℝ ∞ ((partialDerivReal 2)^[α 2] ψ) :=
    iterate_partialDerivReal_contDiff 2 (α 2) hψ
  have hconst_iter : ∀ (j : Fin 3) (n : ℕ) (c : ℝ) {g : Euclid3 → ℝ}, ContDiff ℝ ∞ g →
      ∀ w : Euclid3, (partialDerivReal j)^[n] (fun u ↦ c * g u) w =
        c * (partialDerivReal j)^[n] g w := by
    intro j n c
    induction n with
    | zero => intro g _ w; rfl
    | succ n ih =>
        intro g hg w
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          show (partialDerivReal j)^[n] (fun u ↦ c * g u) =
            fun u ↦ c * (partialDerivReal j)^[n] g u from funext fun u ↦ ih hg u]
        exact partialDerivReal_const_mul j c (iterate_partialDerivReal_contDiff j n hg) w
  have h1 : (partialDerivReal 1)^[α 1] ((partialDerivReal 2)^[α 2] (fun w ↦ ψ (s • w))) =
      fun w ↦ (s ^ α 2 * s ^ α 1) *
        (partialDerivReal 1)^[α 1] ((partialDerivReal 2)^[α 2] ψ) (s • w) := by
    ext w
    rw [h2, hconst_iter 1 (α 1) (s ^ α 2) (contDiff_comp_smul_euclid s hcd2),
      iterate_partialDerivReal_comp_smul 1 s (α 1) hcd2 w, mul_assoc]
  have hcd12 : ContDiff ℝ ∞ ((partialDerivReal 1)^[α 1] ((partialDerivReal 2)^[α 2] ψ)) :=
    iterate_partialDerivReal_contDiff 1 (α 1) hcd2
  rw [h1, hconst_iter 0 (α 0) (s ^ α 2 * s ^ α 1) (contDiff_comp_smul_euclid s hcd12),
    iterate_partialDerivReal_comp_smul 0 s (α 0) hcd12 y,
    multiIndexAbs_apply, Fin.sum_univ_three, pow_add, pow_add]
  ring

private lemma isPeriodicSpaceTimeTest_rescale (T : ℝ) [Fact (0 < T)] {φ : ℝ × Euclid3 → ℝ}
    (hφ : IsPeriodicSpaceTimeTest T φ) :
    IsPeriodicSpaceTimeTest 1 (fun q : ℝ × Euclid3 ↦ φ (T * q.1, Real.sqrt T • q.2)) := by
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 Fact.out
  obtain ⟨R, hRpos, hR⟩ := hφ.2.2
  have hmap_cd : ContDiff ℝ ∞ (fun q : ℝ × Euclid3 ↦ (T * q.1, Real.sqrt T • q.2)) :=
    (contDiff_const.mul contDiff_fst).prodMk (contDiff_snd.const_smul (Real.sqrt T))
  refine ⟨hφ.1.comp hmap_cd,
    fun τ y ↦ by dsimp only; rw [mul_add, mul_one]; exact hφ.2.1 (T * τ) (Real.sqrt T • y),
    R / Real.sqrt T, div_pos hRpos hs, fun τ y hy ↦ hR (T * τ) (Real.sqrt T • y) ?_⟩
  rw [norm_smul, Real.norm_of_nonneg hs.le]
  exact (div_le_iff₀' hs).1 hy

private lemma liftPeriodicSpaceTime_rescale (T : ℝ) [Fact (0 < T)] {φ : ℝ × Euclid3 → ℝ}
    (hper : ∀ t x, φ (t + T, x) = φ (t, x))
    (hper₁ : ∀ τ y, φ (T * (τ + 1), Real.sqrt T • y) = φ (T * τ, Real.sqrt T • y))
    (z : AddCircle T × Euclid3) :
    liftPeriodicSpaceTime 1 (fun q : ℝ × Euclid3 ↦ φ (T * q.1, Real.sqrt T • q.2)) hper₁
        (parabolicHomeo T z) =
      liftPeriodicSpaceTime T φ hper z := by
  have hT : 0 < T := Fact.out
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  rcases z with ⟨t, x⟩
  obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [parabolicHomeo_apply, circleRescale_apply_mk, liftPeriodicSpaceTime_coe,
    liftPeriodicSpaceTime_coe]
  dsimp only
  rw [mul_comm τ T⁻¹, mul_inv_cancel_left₀ hT.ne', smul_inv_smul₀ hs.ne']

private lemma timePartialSpaceTime_rescale (T : ℝ) {φ : ℝ × Euclid3 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (q : ℝ × Euclid3) :
    timePartialSpaceTime (fun r : ℝ × Euclid3 ↦ φ (T * r.1, Real.sqrt T • r.2)) q =
      T * timePartialSpaceTime φ (T * q.1, Real.sqrt T • q.2) := by
  rw [timePartialSpaceTime_apply, timePartialSpaceTime_apply]
  dsimp only
  have hg : DifferentiableAt ℝ (fun u : ℝ ↦ φ (u, Real.sqrt T • q.2)) (T * q.1) :=
    (hφ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) (T * q.1)
  have hmul : HasDerivAt (fun r : ℝ ↦ T * r) T q.1 := by
    have h1 := (hasDerivAt_const q.1 T).fun_mul (hasDerivAt_id' q.1)
    simpa only [zero_mul, zero_add, mul_one] using h1
  have hcomp := hg.hasDerivAt.comp q.1 hmul
  change deriv ((fun u : ℝ ↦ φ (u, Real.sqrt T • q.2)) ∘ (fun r : ℝ ↦ T * r)) q.1 = _
  rw [hcomp.deriv, mul_comm]

private lemma spaceMultiPartialSpaceTime_rescale (T : ℝ) (α : Fin 3 → ℕ) {φ : ℝ × Euclid3 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (q : ℝ × Euclid3) :
    spaceMultiPartialSpaceTime α (fun r : ℝ × Euclid3 ↦ φ (T * r.1, Real.sqrt T • r.2)) q =
      Real.sqrt T ^ multiIndexAbs α *
        spaceMultiPartialSpaceTime α φ (T * q.1, Real.sqrt T • q.2) := by
  rw [spaceMultiPartialSpaceTime_apply, spaceMultiPartialSpaceTime_apply]
  dsimp only
  have hcd : ContDiff ℝ ∞ (fun x : Euclid3 ↦ φ (T * q.1, x)) :=
    hφ.comp (contDiff_const.prodMk contDiff_id)
  exact multiIndexPartialDeriv_comp_smul α (Real.sqrt T) hcd q.2

private lemma hasSpaceTimeSpatialWeakDeriv_parabolic (T : ℝ) [Fact (0 < T)] (α : Fin 3 → ℕ)
    {a : ℝ} {u₁ w₁ : AddCircle (1 : ℝ) × Euclid3 → ℂ}
    (h : HasSpaceTimeSpatialWeakDeriv 1 α u₁ w₁) :
    HasSpaceTimeSpatialWeakDeriv T α
      (fun z ↦ a • u₁ (parabolicHomeo T z))
      (fun z ↦ (a * (Real.sqrt T)⁻¹ ^ multiIndexAbs α) • w₁ (parabolicHomeo T z)) := by
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 Fact.out
  refine ⟨locallyIntegrable_comp_parabolic T a h.1,
    locallyIntegrable_comp_parabolic T _ h.2.1, fun φ hφ ↦ ?_⟩
  let φ₁ : ℝ × Euclid3 → ℝ := fun q ↦ φ (T * q.1, Real.sqrt T • q.2)
  have hφ₁ : IsPeriodicSpaceTimeTest 1 φ₁ := isPeriodicSpaceTimeTest_rescale T hφ
  have htest_eq : ∀ z : AddCircle T × Euclid3,
      liftPeriodicSpaceTime 1 φ₁ hφ₁.2.1 (parabolicHomeo T z) =
        liftPeriodicSpaceTime T φ hφ.2.1 z :=
    liftPeriodicSpaceTime_rescale T hφ.2.1 hφ₁.2.1
  have hsp_eq : ∀ z : AddCircle T × Euclid3,
      liftPeriodicSpaceTime 1 (spaceMultiPartialSpaceTime α φ₁)
          (spaceMultiPartialSpaceTime_periodic α hφ₁.2.1) (parabolicHomeo T z) =
        Real.sqrt T ^ multiIndexAbs α *
          liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime α φ)
            (spaceMultiPartialSpaceTime_periodic α hφ.2.1) z := by
    intro ⟨t, x⟩
    obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective t
    rw [parabolicHomeo_apply, circleRescale_apply_mk, liftPeriodicSpaceTime_coe,
      liftPeriodicSpaceTime_coe, spaceMultiPartialSpaceTime_rescale T α hφ.1]
    dsimp only
    rw [mul_comm τ T⁻¹, mul_inv_cancel_left₀ (Fact.out (p := 0 < T)).ne', smul_inv_smul₀ hs.ne']
  set c : ℂ := ((a * (Real.sqrt T)⁻¹ ^ multiIndexAbs α : ℝ) : ℂ)
  have hinv_pow : (Real.sqrt T : ℂ)⁻¹ ^ multiIndexAbs α *
      (Real.sqrt T : ℂ) ^ multiIndexAbs α = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hs.ne'), one_pow]
  have hlhs_pt : ∀ z : AddCircle T × Euclid3,
      (a • u₁ (parabolicHomeo T z)) *
          (liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime α φ)
            (spaceMultiPartialSpaceTime_periodic α hφ.2.1) z : ℂ) =
        c * (u₁ (parabolicHomeo T z) *
          (liftPeriodicSpaceTime 1 (spaceMultiPartialSpaceTime α φ₁)
            (spaceMultiPartialSpaceTime_periodic α hφ₁.2.1) (parabolicHomeo T z) : ℂ)) := by
    intro z
    rw [hsp_eq z, Complex.ofReal_mul, Complex.ofReal_pow, Complex.real_smul]
    simp only [c, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv]
    linear_combination -((a : ℂ) * u₁ (parabolicHomeo T z) *
      (liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime α φ)
        (spaceMultiPartialSpaceTime_periodic α hφ.2.1) z : ℂ)) * hinv_pow
  have hrhs_pt : ∀ z : AddCircle T × Euclid3,
      ((a * (Real.sqrt T)⁻¹ ^ multiIndexAbs α) • w₁ (parabolicHomeo T z)) *
          (liftPeriodicSpaceTime T φ hφ.2.1 z : ℂ) =
        c * (w₁ (parabolicHomeo T z) *
          (liftPeriodicSpaceTime 1 φ₁ hφ₁.2.1 (parabolicHomeo T z) : ℂ)) := by
    intro z
    rw [htest_eq z, Complex.real_smul, mul_assoc]
  simp_rw [hlhs_pt, hrhs_pt]
  rw [integral_const_mul, integral_const_mul,
    integral_comp_parabolic T (fun q ↦ u₁ q * (liftPeriodicSpaceTime 1
      (spaceMultiPartialSpaceTime α φ₁) (spaceMultiPartialSpaceTime_periodic α hφ₁.2.1) q : ℂ)),
    integral_comp_parabolic T (fun q ↦ w₁ q * (liftPeriodicSpaceTime 1 φ₁ hφ₁.2.1 q : ℂ)),
    h.2.2 φ₁ hφ₁, Complex.real_smul, Complex.real_smul]
  ring

private lemma hasWeakShiftedTimeDerivVec_zero_parabolic (T : ℝ) [Fact (0 < T)]
    {u₁ Wt₁ : AddCircle (1 : ℝ) × Euclid3 → Vec3C}
    (h : HasWeakShiftedTimeDerivVec 1 0 u₁ Wt₁) :
    HasWeakShiftedTimeDerivVec T 0
      (fun z ↦ u₁ (parabolicHomeo T z))
      (fun z ↦ T⁻¹ • Wt₁ (parabolicHomeo T z)) := by
  have hT : 0 < T := Fact.out
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  refine ⟨by simpa using locallyIntegrable_comp_parabolic T 1 h.1,
    locallyIntegrable_comp_parabolic T T⁻¹ h.2.1, fun j φ hφ ↦ ?_⟩
  let φ₁ : ℝ × Euclid3 → ℝ := fun q ↦ φ (T * q.1, Real.sqrt T • q.2)
  have hφ₁ : IsPeriodicSpaceTimeTest 1 φ₁ := isPeriodicSpaceTimeTest_rescale T hφ
  have htest_eq : ∀ z : AddCircle T × Euclid3,
      liftPeriodicSpaceTime 1 φ₁ hφ₁.2.1 (parabolicHomeo T z) =
        liftPeriodicSpaceTime T φ hφ.2.1 z :=
    liftPeriodicSpaceTime_rescale T hφ.2.1 hφ₁.2.1
  have ht_eq : ∀ z : AddCircle T × Euclid3,
      liftPeriodicSpaceTime 1 (timePartialSpaceTime φ₁)
          (timePartialSpaceTime_periodic hφ₁.2.1) (parabolicHomeo T z) =
        T * liftPeriodicSpaceTime T (timePartialSpaceTime φ)
            (timePartialSpaceTime_periodic hφ.2.1) z := by
    intro ⟨t, x⟩
    obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective t
    rw [parabolicHomeo_apply, circleRescale_apply_mk, liftPeriodicSpaceTime_coe,
      liftPeriodicSpaceTime_coe, timePartialSpaceTime_rescale T hφ.1]
    dsimp only
    rw [mul_comm τ T⁻¹, mul_inv_cancel_left₀ hT.ne', smul_inv_smul₀ hs.ne']
  have hlhs_pt : ∀ z : AddCircle T × Euclid3,
      u₁ (parabolicHomeo T z) j *
          (Complex.I * ((0 : ℝ) : ℂ) * (liftPeriodicSpaceTime T φ hφ.2.1 z : ℂ) -
            (liftPeriodicSpaceTime T (timePartialSpaceTime φ)
              (timePartialSpaceTime_periodic hφ.2.1) z : ℂ)) =
        (T⁻¹ : ℂ) * (u₁ (parabolicHomeo T z) j *
          (Complex.I * ((0 : ℝ) : ℂ) *
              (liftPeriodicSpaceTime 1 φ₁ hφ₁.2.1 (parabolicHomeo T z) : ℂ) -
            (liftPeriodicSpaceTime 1 (timePartialSpaceTime φ₁)
              (timePartialSpaceTime_periodic hφ₁.2.1) (parabolicHomeo T z) : ℂ))) := by
    intro z
    rw [ht_eq z]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, Complex.ofReal_mul, mul_neg]
    rw [← mul_assoc (T⁻¹ : ℂ), mul_comm (T⁻¹ : ℂ) (u₁ _ j), mul_assoc (u₁ _ j),
      ← mul_assoc (T⁻¹ : ℂ), ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hT.ne', Complex.ofReal_one, one_mul]
  have hrhs_pt : ∀ z : AddCircle T × Euclid3,
      (T⁻¹ • Wt₁ (parabolicHomeo T z)) j * (liftPeriodicSpaceTime T φ hφ.2.1 z : ℂ) =
        (T⁻¹ : ℂ) * (Wt₁ (parabolicHomeo T z) j *
          (liftPeriodicSpaceTime 1 φ₁ hφ₁.2.1 (parabolicHomeo T z) : ℂ)) := by
    intro z
    rw [htest_eq z, PiLp.smul_apply, Complex.real_smul, Complex.ofReal_inv, mul_assoc]
  simp_rw [hlhs_pt, hrhs_pt]
  rw [integral_const_mul, integral_const_mul,
    integral_comp_parabolic T (fun q ↦ u₁ q j *
      (Complex.I * ((0 : ℝ) : ℂ) * (liftPeriodicSpaceTime 1 φ₁ hφ₁.2.1 q : ℂ) -
        (liftPeriodicSpaceTime 1 (timePartialSpaceTime φ₁)
          (timePartialSpaceTime_periodic hφ₁.2.1) q : ℂ))),
    integral_comp_parabolic T (fun q ↦ Wt₁ q j * (liftPeriodicSpaceTime 1 φ₁ hφ₁.2.1 q : ℂ)),
    h.2.2 j φ₁ hφ₁]

private lemma hasMultiIndexWeakDeriv_univ_invSmul {s a : ℝ} (hs : 0 < s) (α : Fin 3 → ℕ)
    {u₁ w₁ : Euclid3 → ℝ} (h : HasMultiIndexWeakDeriv Set.univ α u₁ w₁) :
    HasMultiIndexWeakDeriv Set.univ α
      (fun x ↦ a * u₁ (s⁻¹ • x))
      (fun x ↦ (a * s⁻¹ ^ multiIndexAbs α) * w₁ (s⁻¹ • x)) := by
  have hloc : ∀ {g : Euclid3 → ℝ} (c : ℝ), LocallyIntegrableOn g Set.univ volume →
      LocallyIntegrableOn (fun x ↦ c * g (s⁻¹ • x)) Set.univ volume := by
    intro g c hg
    rw [locallyIntegrableOn_univ] at hg ⊢
    have hcomp : LocallyIntegrable (g ∘ euclidInvSmulHomeo s hs) volume :=
      (locallyIntegrable_map_homeomorph (euclidInvSmulHomeo s hs)).1 (by
        rw [map_euclidInvSmulHomeo s hs]
        exact locallyIntegrable_smul_measure ENNReal.ofReal_ne_top hg)
    have heq : (fun x : Euclid3 ↦ c * g (s⁻¹ • x)) = c • (g ∘ euclidInvSmulHomeo s hs) := by
      ext x; simp [euclidInvSmulHomeo, Units.smul_def, smul_eq_mul]
    rw [heq]
    exact hcomp.smul c
  refine ⟨hloc a h.1, hloc _ h.2.1, fun φ hφ ↦ ?_⟩
  let φ₁ : Euclid3 → ℝ := fun y ↦ φ (s • y)
  have hφ₁ : IsSmoothCompactSupportedOn Set.univ φ₁ := by
    refine ⟨HasCompactSupport.of_support_subset_isCompact
      (hφ.1.isCompact.image (continuous_const_smul s⁻¹)) fun y hy ↦ ?_,
      contDiff_comp_smul_euclid s hφ.2.1, Set.subset_univ _⟩
    exact ⟨s • y, subset_tsupport φ hy, inv_smul_smul₀ hs.ne' y⟩
  have hpt_l : ∀ x : Euclid3,
      a * u₁ (s⁻¹ • x) * multiIndexPartialDeriv α φ x =
        (a * s⁻¹ ^ multiIndexAbs α) *
          (u₁ (s⁻¹ • x) * multiIndexPartialDeriv α φ₁ (s⁻¹ • x)) := by
    intro x
    rw [multiIndexPartialDeriv_comp_smul α s hφ.2.1 (s⁻¹ • x), smul_inv_smul₀ hs.ne']
    have hmul : s⁻¹ ^ multiIndexAbs α * s ^ multiIndexAbs α = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hs.ne', one_pow]
    calc a * u₁ (s⁻¹ • x) * multiIndexPartialDeriv α φ x
        = a * (s⁻¹ ^ multiIndexAbs α * s ^ multiIndexAbs α) *
            u₁ (s⁻¹ • x) * multiIndexPartialDeriv α φ x := by rw [hmul, mul_one]
      _ = (a * s⁻¹ ^ multiIndexAbs α) *
            (u₁ (s⁻¹ • x) * (s ^ multiIndexAbs α * multiIndexPartialDeriv α φ x)) := by ring
  have hpt_r : ∀ x : Euclid3,
      (a * s⁻¹ ^ multiIndexAbs α) * w₁ (s⁻¹ • x) * φ x =
        (a * s⁻¹ ^ multiIndexAbs α) * (w₁ (s⁻¹ • x) * φ₁ (s⁻¹ • x)) := by
    intro x
    simp only [φ₁, smul_inv_smul₀ hs.ne', mul_assoc]
  have hint_scale : ∀ F : Euclid3 → ℝ,
      ∫ x, F (s⁻¹ • x) = s ^ 3 * ∫ y, F y := fun F ↦ by
    change ∫ x, F ((euclidInvSmulHomeo s hs).toMeasurableEquiv x) ∂volume = _
    rw [← integral_map_equiv (euclidInvSmulHomeo s hs).toMeasurableEquiv F,
      Homeomorph.toMeasurableEquiv_coe, map_euclidInvSmulHomeo s hs, integral_smul_measure,
      ENNReal.toReal_ofReal (pow_nonneg hs.le 3), smul_eq_mul]
  rw [Measure.restrict_univ]
  simp_rw [hpt_l, hpt_r]
  rw [integral_const_mul, integral_const_mul,
    hint_scale (fun y ↦ u₁ y * multiIndexPartialDeriv α φ₁ y),
    hint_scale (fun y ↦ w₁ y * φ₁ y)]
  have h1 := h.2.2 φ₁ hφ₁
  rw [Measure.restrict_univ] at h1
  rw [h1]
  ring

private lemma hasComplexMultiIndexWeakDeriv_univ_invSmul {s a : ℝ} (hs : 0 < s) (α : Fin 3 → ℕ)
    {u₁ w₁ : Euclid3 → ℂ} (h : HasComplexMultiIndexWeakDeriv Set.univ α u₁ w₁) :
    HasComplexMultiIndexWeakDeriv Set.univ α
      (fun x ↦ a • u₁ (s⁻¹ • x))
      (fun x ↦ (a * s⁻¹ ^ multiIndexAbs α) • w₁ (s⁻¹ • x)) := by
  refine ⟨?_, ?_⟩
  · simpa only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using hasMultiIndexWeakDeriv_univ_invSmul hs α h.1
  · simpa only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero] using hasMultiIndexWeakDeriv_univ_invSmul hs α h.2

end WeakDerivPullback

/-! ### Section 3: General-Period Kyed Maximal $L^q$ Regularity Theorem -/

section GeneralPeriodKyed

/-- Complete proof of Kyed's classical ($s = 0$) time-periodic Oseen maximal $L^q$ regularity
theorem on $\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3$ for every $1 < q < \infty$, period
$\mathcal{T} > 0$, and $\lambda > 0$, obtained by parabolic rescaling from `kyed_oseen_unit_period`.
-/
theorem kyed_classical_time_periodic_oseen_r3_proof {q : ℝ} (hq : 1 < q) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (T : ℝ) [Fact (0 < T)] (lam : ℝ), 0 < lam →
        ∀ f : AddCircle T × Euclid3 → Vec3C,
          MemLp f (ENNReal.ofReal q) (torusSpaceMeasure T) →
          let om : ℝ := 2 * Real.pi / T
          let C := C₀ * oseenThetaPoly (lam ^ 2 / om)
          ∃ (u Wt Dp : AddCircle T × Euclid3 → Vec3C) (Du : AddCircle T × Euclid3 → Mat3C)
            (D2u : AddCircle T × Euclid3 → Hess3C) (p : AddCircle T × Euclid3 → ℂ),
            IsDistributionalModifiedTimePeriodicOseen T lam 0 f u p ∧
            HasSpaceTimeSpatialHessVec T u Du D2u ∧ HasSpaceTimeSpatialGradScalar T p Dp ∧
            HasWeakShiftedTimeDerivVec T 0 u Wt ∧
            (∀ᵐ t : AddCircle T ∂(@AddCircle.haarAddCircle T _),
              HasWeakSpatialHessVec Set.univ (fun x ↦ u (t, x)) (fun x ↦ Du (t, x))
                (fun x ↦ D2u (t, x)) ∧
              HasWeakGradScalarOn Set.univ (fun x ↦ p (t, x)) (fun x ↦ Dp (t, x))) ∧
            (∀ R : ℝ, 0 < R →
              let μR := (torusSpaceMeasure T).restrict (Set.univ ×ˢ Metric.ball 0 R)
              MemLp u (ENNReal.ofReal q) μR ∧ MemLp Du (ENNReal.ofReal q) μR ∧
              MemLp p (ENNReal.ofReal q) μR) ∧
            MemLp Wt (ENNReal.ofReal q) (torusSpaceMeasure T) ∧
            MemLp D2u (ENNReal.ofReal q) (torusSpaceMeasure T) ∧
            MemLp (fun z ↦ gradCol (Du z) 0) (ENNReal.ofReal q) (torusSpaceMeasure T) ∧
            MemLp Dp (ENNReal.ofReal q) (torusSpaceMeasure T) ∧
            (lpNorm Wt (ENNReal.ofReal q) (torusSpaceMeasure T) +
              lpNorm D2u (ENNReal.ofReal q) (torusSpaceMeasure T) +
              lam * lpNorm (fun z ↦ gradCol (Du z) 0) (ENNReal.ofReal q) (torusSpaceMeasure T) +
              lpNorm Dp (ENNReal.ofReal q) (torusSpaceMeasure T) ≤
                C * lpNorm f (ENNReal.ofReal q) (torusSpaceMeasure T)) ∧
            (q < 4 → MemMixedTorusSpaceLp T q (4 * q / (4 - q)) Du ∧
              lam ^ (1 / 4 : ℝ) * mixedTorusSpaceLpNorm T q (4 * q / (4 - q)) Du ≤
                C * lpNorm f (ENNReal.ofReal q) (torusSpaceMeasure T)) ∧
            (q < 3 → MemMixedTorusSpaceLp T q (3 * q / (3 - q)) Du ∧
              MemMixedTorusSpaceLp T q (3 * q / (3 - q)) p ∧
              mixedTorusSpaceLpNorm T q (3 * q / (3 - q)) Du +
                mixedTorusSpaceLpNorm T q (3 * q / (3 - q)) p ≤
                C * lpNorm f (ENNReal.ofReal q) (torusSpaceMeasure T)) ∧
            (q < 2 → MemMixedTorusSpaceLp T q (2 * q / (2 - q)) u ∧
              lam ^ (1 / 2 : ℝ) * mixedTorusSpaceLpNorm T q (2 * q / (2 - q)) u ≤
                C * lpNorm f (ENNReal.ofReal q) (torusSpaceMeasure T)) ∧
            (q < 3 / 2 → MemMixedTorusSpaceLp T q (3 * q / (3 - 2 * q)) u ∧
              mixedTorusSpaceLpNorm T q (3 * q / (3 - 2 * q)) u ≤
                C * lpNorm f (ENNReal.ofReal q) (torusSpaceMeasure T)) := by
  obtain ⟨C₀, hC₀, hunit⟩ := kyed_oseen_unit_period hq
  refine ⟨C₀, hC₀, fun T _ lam hlam f hf ↦ ?_⟩
  have hT : 0 < T := Fact.out
  have hq0 : 0 < q := by linarith
  set s : ℝ := Real.sqrt T
  have hs : 0 < s := Real.sqrt_pos.2 hT
  have hs2 : s ^ 2 = T := Real.sq_sqrt hT.le
  have hs3 : 0 < s ^ 3 := pow_pos hs 3
  set lam₁ : ℝ := s * lam
  have hlam₁ : 0 < lam₁ := mul_pos hs hlam
  let f₁ : AddCircle (1 : ℝ) × Euclid3 → Vec3C := fun w ↦ T • f ((parabolicHomeo T).symm w)
  have hf₁_mem : MemLp f₁ (ENNReal.ofReal q) (torusSpaceMeasure 1) :=
    memLp_smul_comp_homeo (parabolicHomeo T).symm (inv_pos.2 hs3) hq0
      (map_parabolicHomeo_symm T) T hf
  have hf₁_norm : lpNorm f₁ (ENNReal.ofReal q) (torusSpaceMeasure 1) =
      s ^ (2 - 3 / q) * lpNorm f (ENNReal.ofReal q) (torusSpaceMeasure T) := by
    rw [lpNorm_smul_comp_homeo (parabolicHomeo T).symm (inv_pos.2 hs3) hq0
      (map_parabolicHomeo_symm T) hT.le f]
    congr 1
    rw [← hs2, ← Real.rpow_natCast s 2, Real.inv_rpow hs3.le, ← Real.rpow_natCast s 3,
      ← Real.rpow_mul hs.le, ← Real.rpow_neg hs.le, ← Real.rpow_add hs]
    congr 1; push_cast; ring
  have htheta : lam₁ ^ 2 / (2 * Real.pi / 1) = lam ^ 2 / (2 * Real.pi / T) := by
    dsimp only [lam₁]
    rw [div_one, mul_pow, hs2, div_div_eq_mul_div, mul_comm (lam ^ 2) T]
  obtain ⟨u₁, Wt₁, Dp₁, Du₁, D2u₁, p₁, _, hhess₁, hgradp₁, hwt₁, hdiv₁, hmom₁, hslice₁, hloc₁,
    hWt₁_mem, hD2u₁_mem, hDr₁_mem, hDp₁_mem, hmax₁, hmix4₁, hmix3₁, hmix2₁, hmix32₁⟩ :=
    hunit lam₁ hlam₁ f₁ hf₁_mem
  let u : AddCircle T × Euclid3 → Vec3C := fun z ↦ u₁ (parabolicHomeo T z)
  let Wt : AddCircle T × Euclid3 → Vec3C := fun z ↦ T⁻¹ • Wt₁ (parabolicHomeo T z)
  let Dp : AddCircle T × Euclid3 → Vec3C := fun z ↦ T⁻¹ • Dp₁ (parabolicHomeo T z)
  let Du : AddCircle T × Euclid3 → Mat3C := fun z ↦ s⁻¹ • Du₁ (parabolicHomeo T z)
  let D2u : AddCircle T × Euclid3 → Hess3C := fun z ↦ T⁻¹ • D2u₁ (parabolicHomeo T z)
  let p : AddCircle T × Euclid3 → ℂ := fun z ↦ s⁻¹ • p₁ (parabolicHomeo T z)
  have hs_inv_sq : s⁻¹ ^ 2 = T⁻¹ := by rw [inv_pow, hs2]
  have hs_inv_mul : s⁻¹ * s⁻¹ = T⁻¹ := by rw [← sq, hs_inv_sq]
  have hrt_inv_sq : (Real.sqrt T)⁻¹ ^ 2 = T⁻¹ := hs_inv_sq
  have hrt_inv_mul : s⁻¹ * (Real.sqrt T)⁻¹ = T⁻¹ := hs_inv_mul
  have hhess : HasSpaceTimeSpatialHessVec T u Du D2u := by
    refine ⟨fun j k ↦ ?_, fun j k l ↦ ⟨?_, ?_⟩⟩
    · simpa only [u, Du, one_smul, one_mul, multiIndexAbs_unitMultiIndex, pow_one,
        PiLp.smul_apply] using
        hasSpaceTimeSpatialWeakDeriv_parabolic T (unitMultiIndex k) (a := 1) (hhess₁.1 j k)
    · have habs : multiIndexAbs (unitMultiIndex k + unitMultiIndex l) = 2 := by
        simp [multiIndexAbs_add]
      simpa only [u, D2u, one_smul, one_mul, habs, hrt_inv_sq, PiLp.smul_apply] using
        hasSpaceTimeSpatialWeakDeriv_parabolic T (unitMultiIndex k + unitMultiIndex l) (a := 1)
          (hhess₁.2 j k l).1
    · simpa only [Du, D2u, multiIndexAbs_unitMultiIndex, pow_one, hrt_inv_mul,
        PiLp.smul_apply] using
        hasSpaceTimeSpatialWeakDeriv_parabolic T (unitMultiIndex l) (a := s⁻¹)
          (hhess₁.2 j k l).2
  have hgradp : HasSpaceTimeSpatialGradScalar T p Dp := fun k ↦ by
    simpa only [p, Dp, multiIndexAbs_unitMultiIndex, pow_one, hrt_inv_mul, PiLp.smul_apply] using
      hasSpaceTimeSpatialWeakDeriv_parabolic T (unitMultiIndex k) (a := s⁻¹) (hgradp₁ k)
  have hwt : HasWeakShiftedTimeDerivVec T 0 u Wt :=
    hasWeakShiftedTimeDerivVec_zero_parabolic T hwt₁
  have hqmp := quasiMeasurePreserving_parabolicHomeo T
  have hdiv : ∀ᵐ z ∂(torusSpaceMeasure T), divOfGrad (Du z) = 0 := by
    filter_upwards [hqmp.ae hdiv₁] with z hz
    rw [divOfGrad_def] at hz ⊢
    calc ∑ k : Fin 3, Du z (k, k)
        = ∑ k : Fin 3, (s⁻¹ : ℂ) * Du₁ (parabolicHomeo T z) (k, k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Du, PiLp.smul_apply, Complex.real_smul, Complex.ofReal_inv]
      _ = (s⁻¹ : ℂ) * ∑ k : Fin 3, Du₁ (parabolicHomeo T z) (k, k) := by rw [Finset.mul_sum]
      _ = 0 := by rw [hz, mul_zero]
  have hmom : ∀ᵐ z ∂(torusSpaceMeasure T), ∀ j : Fin 3,
      Wt z j - (∑ k : Fin 3, D2u z (j, k, k)) - (lam : ℂ) * Du z (j, 0) + Dp z j = f z j := by
    filter_upwards [hqmp.ae hmom₁] with z hz j
    have hzj := hz j
    have hf1z : f₁ (parabolicHomeo T z) j = (T : ℂ) * f z j := by
      simp only [f₁, Homeomorph.symm_apply_apply, PiLp.smul_apply, Complex.real_smul]
    rw [hf1z] at hzj
    have hmul := congrArg (fun c : ℂ ↦ (T⁻¹ : ℂ) * c) hzj
    dsimp only at hmul
    have hsum : (T⁻¹ : ℂ) * (∑ k : Fin 3, D2u₁ (parabolicHomeo T z) (j, k, k)) =
        ∑ k : Fin 3, D2u z (j, k, k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [D2u, PiLp.smul_apply, Complex.real_smul, Complex.ofReal_inv]
    have hcoeff : (T⁻¹ : ℂ) * (lam₁ : ℂ) = (lam : ℂ) * (s⁻¹ : ℂ) := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
      congr 1
      dsimp only [lam₁]
      rw [← hs2]; field_simp [hs.ne']
    have hWt_eq : (T⁻¹ : ℂ) * Wt₁ (parabolicHomeo T z) j = Wt z j := by
      simp only [Wt, PiLp.smul_apply, Complex.real_smul, Complex.ofReal_inv]
    have hDp_eq : (T⁻¹ : ℂ) * Dp₁ (parabolicHomeo T z) j = Dp z j := by
      simp only [Dp, PiLp.smul_apply, Complex.real_smul, Complex.ofReal_inv]
    have hDu_eq : (lam : ℂ) * (s⁻¹ : ℂ) * Du₁ (parabolicHomeo T z) (j, 0) =
        (lam : ℂ) * Du z (j, 0) := by
      simp only [Du, PiLp.smul_apply, Complex.real_smul, Complex.ofReal_inv, mul_assoc]
    have hf_eq : (T⁻¹ : ℂ) * ((T : ℂ) * f z j) = f z j := by
      rw [← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hT.ne',
        Complex.ofReal_one, one_mul]
    rw [mul_add, mul_sub, mul_sub, hWt_eq, hsum, ← mul_assoc, hcoeff, hDu_eq, hDp_eq, hf_eq]
      at hmul
    exact hmul
  have hf_loc : LocallyIntegrable f (torusSpaceMeasure T) :=
    hf.locallyIntegrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq.le)
  have hdist : IsDistributionalModifiedTimePeriodicOseen T lam 0 f u p :=
    isDistributionalModifiedTimePeriodicOseen_of_weak_eq hf_loc hhess hgradp hwt hdiv hmom
  have hslice : ∀ᵐ t : AddCircle T ∂(@AddCircle.haarAddCircle T _),
      HasWeakSpatialHessVec Set.univ (fun x ↦ u (t, x)) (fun x ↦ Du (t, x)) (fun x ↦ D2u (t, x)) ∧
      HasWeakGradScalarOn Set.univ (fun x ↦ p (t, x)) (fun x ↦ Dp (t, x)) := by
    filter_upwards [(measurePreserving_circleRescale T).quasiMeasurePreserving.ae hslice₁]
      with t ⟨hh, hg⟩
    refine ⟨⟨fun j k ↦ ?_, fun j k l ↦ ⟨?_, ?_⟩⟩, fun k ↦ ?_⟩
    · simpa only [u, Du, parabolicHomeo_apply, one_smul, one_mul, multiIndexAbs_unitMultiIndex,
        pow_one, PiLp.smul_apply] using
        hasComplexMultiIndexWeakDeriv_univ_invSmul hs (unitMultiIndex k) (a := 1) (hh.1 j k)
    · have habs : multiIndexAbs (unitMultiIndex k + unitMultiIndex l) = 2 := by
        simp [multiIndexAbs_add]
      simpa only [u, D2u, parabolicHomeo_apply, one_smul, one_mul, habs, hs_inv_sq,
        PiLp.smul_apply] using
        hasComplexMultiIndexWeakDeriv_univ_invSmul hs (unitMultiIndex k + unitMultiIndex l)
          (a := 1) (hh.2 j k l).1
    · simpa only [Du, D2u, parabolicHomeo_apply, multiIndexAbs_unitMultiIndex, pow_one,
        hs_inv_mul, PiLp.smul_apply] using
        hasComplexMultiIndexWeakDeriv_univ_invSmul hs (unitMultiIndex l) (a := s⁻¹)
          (hh.2 j k l).2
    · simpa only [p, Dp, parabolicHomeo_apply, multiIndexAbs_unitMultiIndex, pow_one, hs_inv_mul,
        PiLp.smul_apply] using
        hasComplexMultiIndexWeakDeriv_univ_invSmul hs (unitMultiIndex k) (a := s⁻¹) (hg k)
  have hloc : ∀ R : ℝ, 0 < R →
      let μR := (torusSpaceMeasure T).restrict (Set.univ ×ˢ Metric.ball 0 R)
      MemLp u (ENNReal.ofReal q) μR ∧ MemLp Du (ENNReal.ofReal q) μR ∧
      MemLp p (ENNReal.ofReal q) μR := fun R hR ↦ by
    obtain ⟨hu1R, hDu1R, hp1R⟩ := hloc₁ (R / s) (div_pos hR hs)
    have hmapR := map_parabolicHomeo_restrict_ball T (R := R)
    exact ⟨by simpa only [u, one_smul] using
        memLp_smul_comp_homeo (parabolicHomeo T) hs3 hq0 hmapR 1 hu1R,
      memLp_smul_comp_homeo (parabolicHomeo T) hs3 hq0 hmapR s⁻¹ hDu1R,
      memLp_smul_comp_homeo (parabolicHomeo T) hs3 hq0 hmapR s⁻¹ hp1R⟩
  have hmapT := map_parabolicHomeo T
  have hWt_mem : MemLp Wt (ENNReal.ofReal q) (torusSpaceMeasure T) :=
    memLp_smul_comp_homeo (parabolicHomeo T) hs3 hq0 hmapT T⁻¹ hWt₁_mem
  have hD2u_mem : MemLp D2u (ENNReal.ofReal q) (torusSpaceMeasure T) :=
    memLp_smul_comp_homeo (parabolicHomeo T) hs3 hq0 hmapT T⁻¹ hD2u₁_mem
  have hDp_mem : MemLp Dp (ENNReal.ofReal q) (torusSpaceMeasure T) :=
    memLp_smul_comp_homeo (parabolicHomeo T) hs3 hq0 hmapT T⁻¹ hDp₁_mem
  have hDr_eq : (fun z ↦ gradCol (Du z) 0) =
      fun z ↦ s⁻¹ • (fun w ↦ gradCol (Du₁ w) 0) (parabolicHomeo T z) := by
    ext z j; rfl
  have hDr_mem : MemLp (fun z ↦ gradCol (Du z) 0) (ENNReal.ofReal q) (torusSpaceMeasure T) := by
    rw [hDr_eq]
    exact memLp_smul_comp_homeo (parabolicHomeo T) hs3 hq0 hmapT s⁻¹ hDr₁_mem
  have hcancel : s ^ (3 / q - 2) * s ^ (2 - 3 / q) = 1 := by
    rw [← Real.rpow_add hs, show (3 / q - 2) + (2 - 3 / q) = 0 by ring, Real.rpow_zero]
  have hs3_q : (s ^ 3) ^ (1 / q) = s ^ (3 / q) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]; push_cast; rw [mul_one_div]
  have hTinv_s3q : T⁻¹ * (s ^ 3) ^ (1 / q) = s ^ (3 / q - 2) := by
    rw [hs3_q, ← hs2, ← Real.rpow_natCast s 2, ← Real.rpow_neg hs.le, ← Real.rpow_add hs]
    congr 1; push_cast; ring
  have hlam_s3q : lam * (s⁻¹ * (s ^ 3) ^ (1 / q)) = s ^ (3 / q - 2) * lam₁ := by
    rw [hs3_q]
    have hpow : s⁻¹ * s ^ (3 / q) = s ^ (3 / q - 2) * s := by
      rw [show s⁻¹ = s ^ (-1 : ℝ) by rw [Real.rpow_neg_one],
        ← Real.rpow_add hs, show s ^ (3 / q - 2) * s = s ^ (3 / q - 2) * s ^ (1 : ℝ) by
          rw [Real.rpow_one], ← Real.rpow_add hs]
      congr 1; ring
    rw [hpow]; dsimp only [lam₁]; ring
  set C : ℝ := C₀ * oseenThetaPoly (lam ^ 2 / (2 * Real.pi / T))
  have hC_eq : C₀ * oseenThetaPoly (lam₁ ^ 2 / (2 * Real.pi / 1)) = C := by
    dsimp only [C]; rw [htheta]
  have hfinish : ∀ {x : ℝ},
      x ≤ C₀ * oseenThetaPoly (lam₁ ^ 2 / (2 * Real.pi / 1)) *
        lpNorm f₁ (ENNReal.ofReal q) (torusSpaceMeasure 1) →
      s ^ (3 / q - 2) * x ≤ C * lpNorm f (ENNReal.ofReal q) (torusSpaceMeasure T) := by
    intro x hx
    have hscale := mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg hs.le (3 / q - 2))
    rw [hC_eq, hf₁_norm] at hscale
    calc s ^ (3 / q - 2) * x
        ≤ s ^ (3 / q - 2) * (C * (s ^ (2 - 3 / q) *
            lpNorm f (ENNReal.ofReal q) (torusSpaceMeasure T))) := hscale
      _ = (s ^ (3 / q - 2) * s ^ (2 - 3 / q)) *
            (C * lpNorm f (ENNReal.ofReal q) (torusSpaceMeasure T)) := by ring
      _ = C * lpNorm f (ENNReal.ofReal q) (torusSpaceMeasure T) := by rw [hcancel, one_mul]
  have hmax : lpNorm Wt (ENNReal.ofReal q) (torusSpaceMeasure T) +
      lpNorm D2u (ENNReal.ofReal q) (torusSpaceMeasure T) +
      lam * lpNorm (fun z ↦ gradCol (Du z) 0) (ENNReal.ofReal q) (torusSpaceMeasure T) +
      lpNorm Dp (ENNReal.ofReal q) (torusSpaceMeasure T) ≤
      C * lpNorm f (ENNReal.ofReal q) (torusSpaceMeasure T) := by
    rw [lpNorm_smul_comp_homeo (parabolicHomeo T) hs3 hq0 hmapT (inv_nonneg.2 hT.le) Wt₁,
      lpNorm_smul_comp_homeo (parabolicHomeo T) hs3 hq0 hmapT (inv_nonneg.2 hT.le) D2u₁,
      hDr_eq,
      lpNorm_smul_comp_homeo (parabolicHomeo T) hs3 hq0 hmapT (inv_nonneg.2 hs.le)
        (fun w ↦ gradCol (Du₁ w) 0),
      lpNorm_smul_comp_homeo (parabolicHomeo T) hs3 hq0 hmapT (inv_nonneg.2 hT.le) Dp₁,
      hTinv_s3q, ← mul_assoc lam, hlam_s3q]
    have hle := hfinish hmax₁
    linarith
  have hmix4 : q < 4 → MemMixedTorusSpaceLp T q (4 * q / (4 - q)) Du ∧
      lam ^ (1 / 4 : ℝ) * mixedTorusSpaceLpNorm T q (4 * q / (4 - q)) Du ≤
        C * lpNorm f (ENNReal.ofReal q) (torusSpaceMeasure T) := fun hq4 ↦ by
    obtain ⟨hm1, hb1⟩ := hmix4₁ hq4
    have hr4 : 0 < 4 * q / (4 - q) := div_pos (by linarith) (by linarith)
    obtain ⟨hm, hn⟩ := memMixed_and_norm_parabolic T hr4 (inv_pos.2 hs) hm1
    refine ⟨hm, ?_⟩
    rw [hn]
    have hpow : lam ^ (1 / 4 : ℝ) * (s⁻¹ * s ^ (3 / (4 * q / (4 - q)))) =
        s ^ (3 / q - 2) * lam₁ ^ (1 / 4 : ℝ) := by
      have hexp : (-1 : ℝ) + 3 / (4 * q / (4 - q)) = (3 / q - 2) + (1 / 4 : ℝ) := by
        field_simp [hq0.ne', (show (4 : ℝ) - q ≠ 0 by linarith)]; ring
      calc lam ^ (1 / 4 : ℝ) * (s⁻¹ * s ^ (3 / (4 * q / (4 - q))))
          = lam ^ (1 / 4 : ℝ) * (s ^ (-1 : ℝ) * s ^ (3 / (4 * q / (4 - q)))) := by
            rw [Real.rpow_neg_one]
        _ = lam ^ (1 / 4 : ℝ) * s ^ ((3 / q - 2) + (1 / 4 : ℝ)) := by
            rw [← Real.rpow_add hs, hexp]
        _ = s ^ (3 / q - 2) * (s ^ (1 / 4 : ℝ) * lam ^ (1 / 4 : ℝ)) := by
            rw [Real.rpow_add hs]; ring
        _ = s ^ (3 / q - 2) * lam₁ ^ (1 / 4 : ℝ) := by
            rw [← Real.mul_rpow hs.le hlam.le]
    rw [← mul_assoc, hpow, mul_assoc]
    exact hfinish hb1
  have hmix3 : q < 3 → MemMixedTorusSpaceLp T q (3 * q / (3 - q)) Du ∧
      MemMixedTorusSpaceLp T q (3 * q / (3 - q)) p ∧
      mixedTorusSpaceLpNorm T q (3 * q / (3 - q)) Du +
        mixedTorusSpaceLpNorm T q (3 * q / (3 - q)) p ≤
        C * lpNorm f (ENNReal.ofReal q) (torusSpaceMeasure T) := fun hq3 ↦ by
    obtain ⟨hDu1, hp1, hb1⟩ := hmix3₁ hq3
    have hr3 : 0 < 3 * q / (3 - q) := div_pos (by linarith) (by linarith)
    obtain ⟨hDu, hnDu⟩ := memMixed_and_norm_parabolic T hr3 (inv_pos.2 hs) hDu1
    obtain ⟨hp, hnp⟩ := memMixed_and_norm_parabolic T hr3 (inv_pos.2 hs) hp1
    refine ⟨hDu, hp, ?_⟩
    have hpow : s⁻¹ * s ^ (3 / (3 * q / (3 - q))) = s ^ (3 / q - 2) := by
      rw [show s⁻¹ = s ^ (-1 : ℝ) by rw [Real.rpow_neg_one], ← Real.rpow_add hs]
      congr 1; field_simp [hq0.ne', (show (3 : ℝ) - q ≠ 0 by linarith)]; ring
    rw [hnDu, hnp, hpow, ← mul_add]
    exact hfinish hb1
  have hmix2 : q < 2 → MemMixedTorusSpaceLp T q (2 * q / (2 - q)) u ∧
      lam ^ (1 / 2 : ℝ) * mixedTorusSpaceLpNorm T q (2 * q / (2 - q)) u ≤
        C * lpNorm f (ENNReal.ofReal q) (torusSpaceMeasure T) := fun hq2 ↦ by
    obtain ⟨hm1, hb1⟩ := hmix2₁ hq2
    have hr2 : 0 < 2 * q / (2 - q) := div_pos (by linarith) (by linarith)
    obtain ⟨hm, hn⟩ := memMixed_and_norm_parabolic T hr2 zero_lt_one hm1
    have hu_eq : (fun z ↦ (1 : ℝ) • u₁ (parabolicHomeo T z)) = u := funext fun _ ↦ one_smul _ _
    rw [hu_eq] at hm hn
    rw [one_mul] at hn
    refine ⟨hm, ?_⟩
    rw [hn]
    have hpow : lam ^ (1 / 2 : ℝ) * s ^ (3 / (2 * q / (2 - q))) =
        s ^ (3 / q - 2) * lam₁ ^ (1 / 2 : ℝ) := by
      have hexp : 3 / (2 * q / (2 - q)) = (3 / q - 2) + (1 / 2 : ℝ) := by
        field_simp [hq0.ne', (show (2 : ℝ) - q ≠ 0 by linarith)]; ring
      rw [hexp, Real.rpow_add hs, mul_comm (lam ^ (1 / 2 : ℝ)), mul_assoc (s ^ (3 / q - 2)),
        ← Real.mul_rpow hs.le hlam.le]
    rw [← mul_assoc, hpow, mul_assoc]
    exact hfinish hb1
  have hmix32 : q < 3 / 2 → MemMixedTorusSpaceLp T q (3 * q / (3 - 2 * q)) u ∧
      mixedTorusSpaceLpNorm T q (3 * q / (3 - 2 * q)) u ≤
        C * lpNorm f (ENNReal.ofReal q) (torusSpaceMeasure T) := fun hq32 ↦ by
    obtain ⟨hm1, hb1⟩ := hmix32₁ hq32
    have hr32 : 0 < 3 * q / (3 - 2 * q) := div_pos (by linarith) (by linarith)
    obtain ⟨hm, hn⟩ := memMixed_and_norm_parabolic T hr32 zero_lt_one hm1
    have hu_eq : (fun z ↦ (1 : ℝ) • u₁ (parabolicHomeo T z)) = u := funext fun _ ↦ one_smul _ _
    rw [hu_eq] at hm hn
    rw [one_mul] at hn
    refine ⟨hm, ?_⟩
    have hexp : 3 / (3 * q / (3 - 2 * q)) = 3 / q - 2 := by
      field_simp [hq0.ne', (show (3 : ℝ) - 2 * q ≠ 0 by linarith)]
    rw [hn, hexp]
    exact hfinish hb1
  exact ⟨u, Wt, Dp, Du, D2u, p, hdist, hhess, hgradp, hwt, hslice, hloc, hWt_mem, hD2u_mem,
    hDr_mem, hDp_mem, hmax, hmix4, hmix3, hmix2, hmix32⟩

end GeneralPeriodKyed

end TauCeti.PDE
