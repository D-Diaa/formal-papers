module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoSymm
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Carleman Representation and Gain-Operator Reduction

1. Polar-coordinate integration bridge between `volume` on $\mathbb{R}^d$ and
   `sphereSurfaceMeasure d`.
2. Exact reduction `starToGainProfile` of the second gain operator $K_{2,2}^{(\varphi)}$ to the
   first gain operator $K_{2,1}^{(\tilde\varphi)}$ on cut-off angular profiles.
3. Explicit Carleman integral kernel $k_{2,1}^{(\psi)}(v, v')$ for truncated profiles $\psi$
   supported away from $\pm 1$, together with Gaussian-polynomial kernel bounds placing
   $\nu(v)^{-1/2} k_{2,1}^{(\psi)}(v, v') \nu(v')^{-1/2} \in L^2(\mathbb{R}^d \times \mathbb{R}^d)$.
-/

@[expose] public section

open Real Filter Set
open scoped ENNReal Pointwise RealInnerProductSpace

namespace MeasureTheory

section PolarSphereBridge

lemma sphereSurfaceMeasure_eq_map_toSphere {d : ℕ} :
    sphereSurfaceMeasure d =
      Measure.map (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
        EuclideanSpace ℝ (Fin d))
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere) := by
  refine Measure.ext fun s hs ↦ ?_
  have hval : Measurable (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      EuclideanSpace ℝ (Fin d)) := continuous_subtype_val.measurable
  have hproj : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖⁻¹ • x) :=
    continuous_norm.measurable.inv.smul measurable_id
  rw [sphereSurfaceMeasure_def, smul_apply, smul_eq_mul, Measure.map_apply hval hs,
    Measure.map_apply hproj hs, Measure.restrict_apply (hproj hs)]
  rw [(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere_apply' (hval hs),
    finrank_euclideanSpace_fin, ENNReal.ofReal_natCast]
  congr 1
  have hset : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖⁻¹ • x) ⁻¹' s ∩ puncturedUnitBall d =
      Set.Ioo (0 : ℝ) 1 •
        ((Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
          EuclideanSpace ℝ (Fin d)) '' (Subtype.val ⁻¹' s)) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, mem_puncturedUnitBall, Set.mem_smul,
      Set.mem_Ioo, Set.mem_image, Subtype.exists, Metric.mem_sphere, dist_zero_right,
      exists_and_left]
    constructor
    · rintro ⟨hxs, hx1, hx0⟩
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      refine ⟨‖x‖, ⟨hnx, hx1⟩, ‖x‖⁻¹ • x, ⟨‖x‖⁻¹ • x, hxs, ?_, rfl⟩, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnx.ne']
      · rw [smul_smul, mul_inv_cancel₀ hnx.ne', one_smul]
    · rintro ⟨r, ⟨hr0, hr1⟩, y, ⟨y', hy's, hy'1, rfl⟩, rfl⟩
      have hn : ‖r • y'‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr0.le, hy'1, mul_one]
      have hne : r • y' ≠ 0 := by rw [← norm_pos_iff, hn]; exact hr0
      refine ⟨?_, ?_, hne⟩
      · simpa [hn, smul_smul, inv_mul_cancel₀ hr0.ne'] using hy's
      · simpa [hn] using hr1
  rw [hset]

lemma lintegral_polar_sphereSurfaceMeasure {d : ℕ} (hd : 1 ≤ d)
    {F : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z : EuclideanSpace ℝ (Fin d), F z ∂volume) =
      ∫⁻ uω : EuclideanSpace ℝ (Fin d),
        (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * F (r • uω))
          ∂sphereSurfaceMeasure d := by
  let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have h1 : (∫⁻ z : EuclideanSpace ℝ (Fin d), F z ∂volume) =
      ∫⁻ x : ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ : Set (EuclideanSpace ℝ (Fin d))),
        F x.1 ∂(volume.comap Subtype.val) := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton]
  rw [h1]
  have hmp :=
    (volume : Measure (EuclideanSpace ℝ (Fin d))).measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at hmp
  have h2 : (∫⁻ x : ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ : Set (EuclideanSpace ℝ (Fin d))),
        F x.1 ∂(volume.comap Subtype.val)) =
      ∫⁻ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Set.Ioi (0 : ℝ),
        F (p.2.1 • p.1.1) ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.prod
          (Measure.volumeIoiPow (d - 1))) := by
    have hcomp : (fun x : ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ : Set (EuclideanSpace ℝ (Fin d))) ↦
          F x.1) =
        (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Set.Ioi (0 : ℝ) ↦
          F (p.2.1 • p.1.1)) ∘ homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d)) := by
      ext x
      have hx0 : (x : EuclideanSpace ℝ (Fin d)) ≠ 0 := x.2
      have hnx : ‖(x : EuclideanSpace ℝ (Fin d))‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
      simp only [Function.comp_apply, homeomorphUnitSphereProd_apply_fst_coe,
        homeomorphUnitSphereProd_apply_snd_coe, smul_smul, mul_inv_cancel₀ hnx, one_smul]
    rw [hcomp]
    exact hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _) (fun p ↦ F (p.2.1 • p.1.1))
  have hmeas_prod : Measurable
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Set.Ioi (0 : ℝ) ↦
        F (p.2.1 • p.1.1)) :=
    hF.comp ((continuous_subtype_val.comp continuous_snd).smul
      (continuous_subtype_val.comp continuous_fst)).measurable
  rw [h2, lintegral_prod _ hmeas_prod.aemeasurable]
  have hinner : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (∫⁻ r : Set.Ioi (0 : ℝ), F (r.1 • u.1) ∂Measure.volumeIoiPow (d - 1)) =
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * F (r • u.1) := by
    intro u
    rw [Measure.volumeIoiPow]
    have hwd := lintegral_withDensity_eq_lintegral_mul (Measure.comap Subtype.val volume)
      ((measurable_subtype_coe.pow_const (d - 1)).ennreal_ofReal)
      (hF.comp (continuous_subtype_val.smul continuous_const).measurable :
        Measurable (fun r : Set.Ioi (0 : ℝ) ↦ F (r.1 • u.1)))
    exact hwd.trans (lintegral_subtype_comap measurableSet_Ioi
      (fun r ↦ ENNReal.ofReal (r ^ (d - 1)) * F (r • u.1)))
  simp_rw [hinner, sphereSurfaceMeasure_eq_map_toSphere]
  rw [lintegral_map _ continuous_subtype_val.measurable]
  change Measurable fun uω ↦
    ∫⁻ r, (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ENNReal.ofReal (p.2 ^ (d - 1)) * F (p.2 • p.1)) (uω, r) ∂volume.restrict (Set.Ioi 0)
  exact Measurable.lintegral_prod_right'
    (((measurable_snd.pow_const (d - 1)).ennreal_ofReal).mul
      (hF.comp (continuous_snd.smul continuous_fst).measurable))

lemma integral_polar_sphereSurfaceMeasure {d : ℕ} (hd : 1 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f volume) :
    (∫ z : EuclideanSpace ℝ (Fin d), f z) =
      ∫ uω : EuclideanSpace ℝ (Fin d),
        (∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) * f (r • uω)) ∂sphereSurfaceMeasure d := by
  let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have h1 : (∫ z : EuclideanSpace ℝ (Fin d), f z) =
      ∫ x : ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ : Set (EuclideanSpace ℝ (Fin d))),
        f x.1 ∂(volume.comap Subtype.val) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton]
  have hmp :=
    (volume : Measure (EuclideanSpace ℝ (Fin d))).measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at hmp
  have h_emb := (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d))).measurableEmbedding
  have hf_sub : Integrable
      (fun x : ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ : Set (EuclideanSpace ℝ (Fin d))) ↦ f x.1)
      (volume.comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hf.integrableOn
  have hcomp : (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Set.Ioi (0 : ℝ) ↦
        f (p.2.1 • p.1.1)) ∘ homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d)) =
      fun x : ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ : Set (EuclideanSpace ℝ (Fin d))) ↦ f x.1 := by
    ext x
    have hx0 : (x : EuclideanSpace ℝ (Fin d)) ≠ 0 := x.2
    have hnx : ‖(x : EuclideanSpace ℝ (Fin d))‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
    simp only [Function.comp_apply, homeomorphUnitSphereProd_apply_fst_coe,
      homeomorphUnitSphereProd_apply_snd_coe, smul_smul, mul_inv_cancel₀ hnx, one_smul]
  have hf_prod : Integrable
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Set.Ioi (0 : ℝ) ↦
        f (p.2.1 • p.1.1))
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.prod
        (Measure.volumeIoiPow (d - 1))) :=
    (hmp.integrable_comp_emb h_emb).mp (hcomp ▸ hf_sub)
  have h2 : (∫ x : ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ : Set (EuclideanSpace ℝ (Fin d))),
        f x.1 ∂(volume.comap Subtype.val)) =
      ∫ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Set.Ioi (0 : ℝ),
        f (p.2.1 • p.1.1) ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.prod
          (Measure.volumeIoiPow (d - 1))) := by
    change (∫ x, (fun x : ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ :
        Set (EuclideanSpace ℝ (Fin d))) ↦ f x.1) x ∂(volume.comap Subtype.val)) = _
    rw [← hcomp]
    exact hmp.integral_comp h_emb (fun p ↦ f (p.2.1 • p.1.1))
  rw [h1, h2, integral_prod _ hf_prod]
  have hinner : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (∫ r : Set.Ioi (0 : ℝ), f (r.1 • u.1) ∂Measure.volumeIoiPow (d - 1)) =
      ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) * f (r • u.1) := by
    intro u
    simp only [Measure.volumeIoiPow, ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul
      (measurable_subtype_coe.pow_const (d - 1)).real_toNNReal]
    change (∫ r : Set.Ioi (0 : ℝ),
        (fun x : ℝ ↦ (Real.toNNReal (x ^ (d - 1)) : ℝ) • f (x • u.1)) r.1
          ∂volume.comap Subtype.val) = _
    rw [integral_subtype_comap measurableSet_Ioi
      (fun x : ℝ ↦ (Real.toNNReal (x ^ (d - 1)) : ℝ) • f (x • u.1))]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [smul_eq_mul, Real.coe_toNNReal _ (pow_nonneg hr.le _)]
  simp_rw [hinner]
  have hmeas_u : AEStronglyMeasurable
      (fun uω : EuclideanSpace ℝ (Fin d) ↦ ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) * f (r • uω))
      (Measure.map Subtype.val
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere)) := by
    have hsm : AEStronglyMeasurable
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          ∫ r : Set.Ioi (0 : ℝ), f (r.1 • u.1) ∂Measure.volumeIoiPow (d - 1))
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere) :=
      hf_prod.integral_prod_left.aestronglyMeasurable
    have hsm' : AEStronglyMeasurable
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) * f (r • u.1))
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere) :=
      hsm.congr (.of_forall fun u ↦ hinner u)
    have him := (MeasurableEmbedding.subtype_coe
      (Metric.isClosed_sphere (x := (0 : EuclideanSpace ℝ (Fin d))) (ε := 1)).measurableSet)
    rw [him.aestronglyMeasurable_map_iff]
    exact hsm'
  rw [sphereSurfaceMeasure_eq_map_toSphere]
  exact (integral_map continuous_subtype_val.aemeasurable hmeas_u).symm

end PolarSphereBridge

section OrthogonalSplit

private noncomputable def carlemanHouseholder {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  if hv : v = 0 then LinearIsometryEquiv.refl ℝ _ else
  let f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun x ↦ x - (2 * inner ℝ x v / ‖v‖ ^ 2) • v
      map_add' := fun x y ↦ by rw [inner_add_left, mul_add, add_div, add_smul]; abel
      map_smul' := fun c x ↦ by
        rw [inner_smul_left, conj_trivial, RingHom.id_apply]
        have hsc : 2 * (c * inner ℝ x v) / ‖v‖ ^ 2 = c * (2 * inner ℝ x v / ‖v‖ ^ 2) := by ring
        rw [hsc, ← smul_smul, ← smul_sub] }
  have hnorm : ∀ x, ‖f x‖ = ‖x‖ := fun x ↦ by
    have hv0 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, norm_sub_sq_real, inner_smul_right,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      field_simp [hv0]; ring
    nlinarith [norm_nonneg (f x), norm_nonneg x]
  { toLinearEquiv := LinearEquiv.ofInvolutive f fun x ↦ by
      have hv0 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_left, inner_smul_left,
        conj_trivial, real_inner_self_eq_norm_sq]
      have hsc : 2 * (inner ℝ x v - 2 * inner ℝ x v / ‖v‖ ^ 2 * ‖v‖ ^ 2) / ‖v‖ ^ 2 =
          -(2 * inner ℝ x v / ‖v‖ ^ 2) := by field_simp [hv0]; ring
      rw [hsc, neg_smul, sub_neg_eq_add]; abel
    norm_map' := hnorm }

lemma exists_linearIsometryEquiv_map_e0 {d : ℕ} (hd : 0 < d)
    (e : EuclideanSpace ℝ (Fin d)) (he : ‖e‖ = 1) :
    ∃ U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      U e = EuclideanSpace.single ⟨0, hd⟩ 1 := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  by_cases h : e = e₀
  · exact ⟨LinearIsometryEquiv.refl ℝ _, by simp [h, e₀]⟩
  · refine ⟨carlemanHouseholder (e - e₀), ?_⟩
    have hv : e - e₀ ≠ 0 := sub_ne_zero.mpr h
    have hv_sq : ‖e - e₀‖ ^ 2 = 2 * inner ℝ e (e - e₀) := by
      rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, he, he₀]; ring
    have hv0 : ‖e - e₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    have hcoeff : 2 * inner ℝ e (e - e₀) / ‖e - e₀‖ ^ 2 = 1 :=
      (div_eq_one_iff_eq hv0).mpr hv_sq.symm
    have heq : carlemanHouseholder (e - e₀) e =
        e - (2 * inner ℝ e (e - e₀) / ‖e - e₀‖ ^ 2) • (e - e₀) := by
      dsimp [carlemanHouseholder]
      rw [dite_eq_right_of_eq_false (eq_false hv)]
      rfl
    rw [heq, hcoeff, one_smul]
    abel

lemma measurePreserving_linearIsometryEquiv_vol {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving U volume volume := by
  let e := (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))).repr.toHomeomorph.toMeasurableEquiv
  have hmp₁ : MeasurePreserving e.symm volume volume :=
    (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))).measurePreserving_repr_symm
  have hmp₂ :=
    ((stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))).map U).measurePreserving_repr_symm
  have hcomp : ⇑((stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))).map U).repr.symm =
      U ∘ e.symm := by
    ext x i
    change U (((stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))).repr.symm) x) i = _
    simp [e]
  have h1' : MeasurePreserving (U ∘ e.symm) volume volume := by
    rw [← hcomp]; exact hmp₂
  simpa [Function.comp_def, e] using h1'.comp hmp₁.symm

/-- Measurable equivalence splitting off the $0$-th coordinate of $\mathbb{R}^{k+1}$. -/
noncomputable def carlemanSplitEquiv (k : ℕ) :
    EuclideanSpace ℝ (Fin (k + 1)) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin k) :=
  (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin k → ℝ))))

@[simp] lemma carlemanSplitEquiv_apply (k : ℕ) (x : EuclideanSpace ℝ (Fin (k + 1))) :
    carlemanSplitEquiv k x = (x 0, WithLp.toLp 2 (Fin.tail x)) := rfl

@[simp] lemma carlemanSplitEquiv_symm_apply (k : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin k)) :
    (carlemanSplitEquiv k).symm p = WithLp.toLp 2 (Fin.cons p.1 (WithLp.ofLp p.2)) := by
  ext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => rfl

lemma norm_sq_carlemanSplitEquiv_symm (k : ℕ) (t : ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    ‖(carlemanSplitEquiv k).symm (t, y)‖ ^ 2 = t ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [carlemanSplitEquiv_symm_apply, Real.norm_eq_abs, sq_abs]

lemma measurePreserving_carlemanSplitEquiv (k : ℕ) :
    MeasurePreserving (carlemanSplitEquiv k) volume (volume.prod volume) :=
  ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin k))).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).comp
      (PiLp.volume_preserving_toLp (Fin (k + 1))).symm)

lemma lintegral_split_sign {H : ℝ → ℝ≥0∞} (_hH : Measurable H) :
    (∫⁻ t : ℝ, H t) =
      (∫⁻ t in Set.Ioi (0 : ℝ), H t) + (∫⁻ t in Set.Ioi (0 : ℝ), H (-t)) := by
  have h1 : (∫⁻ t : ℝ, H t) =
      (∫⁻ t in Set.Iic (0 : ℝ), H t) + (∫⁻ t in (Set.Iic (0 : ℝ))ᶜ, H t) :=
    (lintegral_add_compl H measurableSet_Iic).symm
  have hc : (Set.Iic (0 : ℝ))ᶜ = Set.Ioi (0 : ℝ) := Set.compl_Iic
  have hiic : (∫⁻ t in Set.Iic (0 : ℝ), H t) = ∫⁻ t in Set.Iio (0 : ℝ), H t := by
    rw [Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
  have hmp_neg : MeasurePreserving Neg.neg
      (volume.restrict (Set.Ioi (0 : ℝ))) (volume.restrict (Set.Iio (0 : ℝ))) := by
    have hpre : Neg.neg ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext t; simp [Set.mem_Ioi]
    simpa [hpre] using (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding (Set.Iio (0 : ℝ))
  have hneg_int : (∫⁻ t in Set.Iio (0 : ℝ), H t) = ∫⁻ t in Set.Ioi (0 : ℝ), H (-t) := by
    change (∫⁻ t, H t ∂volume.restrict (Set.Iio (0 : ℝ))) =
      ∫⁻ t, (H ∘ Neg.neg) t ∂volume.restrict (Set.Ioi (0 : ℝ))
    exact (hmp_neg.lintegral_comp_emb (Homeomorph.neg ℝ).measurableEmbedding H).symm
  rw [h1, hc, hiic, hneg_int, add_comm]

end OrthogonalSplit

section StarToGainReduction

/-- Angular profile $\tilde\varphi$ such that $K_{2,2}^{(\varphi)} = K_{2,1}^{(\tilde\varphi)}$
for even cut-off angular profiles $\varphi$. -/
noncomputable def starToGainProfile (d : ℕ) (φ : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s ∈ Set.Ioo (-1 : ℝ) 1 ∧ s ≠ 0 then
    φ (√(1 - s ^ 2)) * (|s| / √(1 - s ^ 2)) ^ (d - 2)
  else 0

lemma starToGainProfile_neg (d : ℕ) (φ : ℝ → ℝ) (s : ℝ) :
    starToGainProfile d φ (-s) = starToGainProfile d φ s := by
  have hs : ((-s ∈ Set.Ioo (-1 : ℝ) 1) ∧ -s ≠ 0) ↔ (s ∈ Set.Ioo (-1 : ℝ) 1 ∧ s ≠ 0) := by
    simp only [Set.mem_Ioo]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩
    · exact ⟨⟨by linarith, by linarith⟩, neg_ne_zero.mp h3⟩
    · exact ⟨⟨by linarith, by linarith⟩, neg_ne_zero.mpr h3⟩
  dsimp only [starToGainProfile]
  simp only [hs]
  split_ifs
  · rw [neg_sq, abs_neg]
  · rfl

lemma starToGainProfile_nonneg {d : ℕ} {φ : ℝ → ℝ} (hφ : ∀ s, 0 ≤ φ s) (s : ℝ) :
    0 ≤ starToGainProfile d φ s := by
  dsimp only [starToGainProfile]
  split_ifs with h
  · exact mul_nonneg (hφ _) (pow_nonneg (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) _)
  · exact le_rfl

lemma measurable_starToGainProfile {d : ℕ} {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Measurable (starToGainProfile d φ) := by
  refine Measurable.ite
    (measurableSet_Ioo.inter (measurableSet_singleton 0).compl) ?_ measurable_const
  have hm1 : Measurable (fun s : ℝ ↦ φ (√(1 - s ^ 2))) :=
    hφ.comp ((continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).measurable)
  have hm2 : Measurable (fun s : ℝ ↦ (|s| / √(1 - s ^ 2)) ^ (d - 2)) :=
    ((continuous_abs.measurable.div
      (continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).measurable).pow_const _)
  exact hm1.mul hm2

lemma starToGainProfile_support_bound {d : ℕ} {η M : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1 / 4)
    {φ : ℝ → ℝ} (hφ_bd : ∀ s, 0 ≤ φ s ∧ φ s ≤ M)
    (hφ_supp : ∀ s, |s| < η ∨ 1 - η < |s| → φ s = 0) :
    0 < η ^ 2 / 2 ∧ η ^ 2 / 2 ≤ 1 / 4 ∧
      (∀ s, 0 ≤ starToGainProfile d φ s ∧
        starToGainProfile d φ s ≤ M * (1 / η) ^ (d - 2)) ∧
      (∀ s, |s| < η ^ 2 / 2 ∨ 1 - η ^ 2 / 2 < |s| → starToGainProfile d φ s = 0) := by
  have hη_sq_pos : 0 < η ^ 2 / 2 := by positivity
  have hη_sq_le : η ^ 2 / 2 ≤ 1 / 4 := by nlinarith
  refine ⟨hη_sq_pos, hη_sq_le, fun s ↦ ⟨starToGainProfile_nonneg (fun t ↦ (hφ_bd t).1) s, ?_⟩,
      fun s hs ↦ ?_⟩
  · dsimp only [starToGainProfile]
    split_ifs with h
    · have hs1 : |s| < 1 := abs_lt.mpr h.1
      by_cases hφ0 : φ (√(1 - s ^ 2)) = 0
      · simp only [hφ0, zero_mul]
        have hM0 : 0 ≤ M := (hφ_bd 0).1.trans (hφ_bd 0).2
        positivity
      · have h_in : η ≤ √(1 - s ^ 2) := by
          by_contra hlt
          push Not at hlt
          exact hφ0 (hφ_supp _ (Or.inl (by rwa [abs_of_nonneg (Real.sqrt_nonneg _)])))
        have hdiv : |s| / √(1 - s ^ 2) ≤ 1 / η :=
          div_le_div₀ (by positivity) hs1.le hη₀ h_in
        have hpow : (|s| / √(1 - s ^ 2)) ^ (d - 2) ≤ (1 / η) ^ (d - 2) :=
          pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) hdiv _
        exact mul_le_mul (hφ_bd _).2 hpow
          (pow_nonneg (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) _)
          ((hφ_bd 0).1.trans (hφ_bd 0).2)
    · have hM0 : 0 ≤ M := (hφ_bd 0).1.trans (hφ_bd 0).2
      positivity
  · dsimp only [starToGainProfile]
    split_ifs with h
    · have hs1 : s ^ 2 < 1 := by
        have := abs_lt.mpr h.1
        rw [← sq_abs s]
        nlinarith [abs_nonneg s]
      have hsq_pos : 0 < 1 - s ^ 2 := by linarith
      suffices φ (√(1 - s ^ 2)) = 0 by simp [this]
      refine hφ_supp _ ?_
      rcases hs with hlt | hgt
      · right
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        have hs_sq : s ^ 2 < (η ^ 2 / 2) ^ 2 := by
          rw [← sq_abs s]
          exact sq_lt_sq' (by linarith [abs_nonneg s]) hlt
        have hcmp : (1 - η) ^ 2 < 1 - s ^ 2 := by
          have : η ^ 4 / 4 < 2 * η - η ^ 2 := by nlinarith
          nlinarith [sq_nonneg η]
        exact (Real.lt_sqrt (by linarith)).mpr hcmp
      · left
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        have hs_sq : (1 - η ^ 2 / 2) ^ 2 < s ^ 2 := by
          rw [← sq_abs s]
          exact sq_lt_sq' (by nlinarith [abs_nonneg s]) hgt
        have hcmp : 1 - s ^ 2 < η ^ 2 := by nlinarith [sq_nonneg η]
        exact (Real.sqrt_lt' hη₀).mpr hcmp
    · rfl

/-- Spherical angular swap involution matching $K_{2,2}$ to $K_{2,1}$. -/
noncomputable def spherePerpSwap {d : ℕ} (e uω : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  let s : ℝ := inner ℝ e uω
  (if 0 ≤ s then (1 : ℝ) else -1) • (‖e - s • uω‖⁻¹ • (e - s • uω))

/-- Coordinate-space swap map on $\mathbb{R} \times \mathbb{R}^k$ lifting `spherePerpSwap`. -/
noncomputable def perpSwap (k : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin k)) :
    ℝ × EuclideanSpace ℝ (Fin k) :=
  ((if 0 ≤ p.1 then ‖p.2‖ else -‖p.2‖), -(|p.1| / ‖p.2‖) • p.2)

lemma measurable_spherePerpSwap (d : ℕ) (e : EuclideanSpace ℝ (Fin d)) :
    Measurable (spherePerpSwap e) := by
  have hs : Measurable (fun uω : EuclideanSpace ℝ (Fin d) ↦ inner ℝ e uω) :=
    (continuous_const.inner continuous_id).measurable
  have hsign : Measurable (fun uω : EuclideanSpace ℝ (Fin d) ↦
      if 0 ≤ inner ℝ e uω then (1 : ℝ) else -1) :=
    Measurable.ite (measurableSet_Ici.preimage hs) measurable_const measurable_const
  have hvec : Measurable (fun uω : EuclideanSpace ℝ (Fin d) ↦ e - inner ℝ e uω • uω) :=
    measurable_const.sub (hs.smul measurable_id)
  exact hsign.smul ((continuous_norm.measurable.comp hvec).inv.smul hvec)

lemma measurable_perpSwap (k : ℕ) : Measurable (perpSwap k) := by
  have hf1 : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin k) ↦
      if 0 ≤ p.1 then ‖p.2‖ else -‖p.2‖) :=
    Measurable.ite (measurableSet_Ici.preimage measurable_fst)
      (continuous_norm.measurable.comp measurable_snd)
      (continuous_norm.measurable.comp measurable_snd).neg
  have hf2 : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin k) ↦ -(|p.1| / ‖p.2‖) • p.2) :=
    (((continuous_abs.measurable.comp measurable_fst).div
      (continuous_norm.measurable.comp measurable_snd)).neg).smul measurable_snd
  exact hf1.prodMk hf2

lemma lintegral_perpSwap {k : ℕ} (hk : 1 ≤ k)
    {G : ℝ × EuclideanSpace ℝ (Fin k) → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ p : ℝ × EuclideanSpace ℝ (Fin k), G (perpSwap k p)) =
      ∫⁻ p : ℝ × EuclideanSpace ℝ (Fin k),
        ENNReal.ofReal ((|p.1| / ‖p.2‖) ^ (k - 1)) * G p := by
  have hinner_meas : ∀ (f : ℝ × EuclideanSpace ℝ (Fin k) → ℝ≥0∞), Measurable f →
      Measurable (fun t : ℝ ↦ ∫⁻ y : EuclideanSpace ℝ (Fin k), f (t, y)) :=
    fun f hf ↦ hf.lintegral_prod_right'
  have hG_perp : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin k) ↦ G (perpSwap k p)) :=
    hG.comp (measurable_perpSwap k)
  have hW : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin k) ↦
      ENNReal.ofReal ((|p.1| / ‖p.2‖) ^ (k - 1)) * G p) :=
    (((continuous_abs.measurable.comp measurable_fst).div
      (continuous_norm.measurable.comp measurable_snd)).pow_const _).ennreal_ofReal.mul hG
  have hpolar_G : ∀ t : ℝ, (∫⁻ y : EuclideanSpace ℝ (Fin k), G (perpSwap k (t, y))) =
      ∫⁻ uθ : EuclideanSpace ℝ (Fin k),
        (∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (k - 1)) * G (perpSwap k (t, ρ • uθ)))
        ∂sphereSurfaceMeasure k := fun t ↦
    lintegral_polar_sphereSurfaceMeasure hk (hG_perp.comp (measurable_const.prodMk measurable_id))
  have hpolar_W : ∀ t : ℝ, (∫⁻ y : EuclideanSpace ℝ (Fin k),
        ENNReal.ofReal ((|t| / ‖y‖) ^ (k - 1)) * G (t, y)) =
      ∫⁻ uθ : EuclideanSpace ℝ (Fin k),
        (∫⁻ ρ in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (ρ ^ (k - 1)) *
            (ENNReal.ofReal ((|t| / ‖ρ • uθ‖) ^ (k - 1)) * G (t, ρ • uθ)))
        ∂sphereSurfaceMeasure k := fun t ↦
    lintegral_polar_sphereSurfaceMeasure hk (hW.comp (measurable_const.prodMk measurable_id))
  rw [Measure.volume_eq_prod, lintegral_prod _ hG_perp.aemeasurable,
    lintegral_prod _ hW.aemeasurable]
  simp_rw [hpolar_G, hpolar_W]
  have hmL : Measurable (fun t : ℝ ↦ ∫⁻ uθ : EuclideanSpace ℝ (Fin k),
      (∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (k - 1)) * G (perpSwap k (t, ρ • uθ)))
      ∂sphereSurfaceMeasure k) := by
    have heq : (fun t : ℝ ↦ ∫⁻ uθ : EuclideanSpace ℝ (Fin k),
        (∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (k - 1)) * G (perpSwap k (t, ρ • uθ)))
        ∂sphereSurfaceMeasure k) =
        fun t ↦ ∫⁻ y : EuclideanSpace ℝ (Fin k), G (perpSwap k (t, y)) := by
      ext t; exact (hpolar_G t).symm
    rw [heq]; exact hinner_meas _ hG_perp
  have hmR : Measurable (fun t : ℝ ↦ ∫⁻ uθ : EuclideanSpace ℝ (Fin k),
      (∫⁻ ρ in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (ρ ^ (k - 1)) *
          (ENNReal.ofReal ((|t| / ‖ρ • uθ‖) ^ (k - 1)) * G (t, ρ • uθ)))
      ∂sphereSurfaceMeasure k) := by
    have heq : (fun t : ℝ ↦ ∫⁻ uθ : EuclideanSpace ℝ (Fin k),
        (∫⁻ ρ in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (ρ ^ (k - 1)) *
            (ENNReal.ofReal ((|t| / ‖ρ • uθ‖) ^ (k - 1)) * G (t, ρ • uθ)))
        ∂sphereSurfaceMeasure k) =
        fun t ↦ ∫⁻ y : EuclideanSpace ℝ (Fin k),
          ENNReal.ofReal ((|t| / ‖y‖) ^ (k - 1)) * G (t, y) := by
      ext t; exact (hpolar_W t).symm
    rw [heq]; exact hinner_meas _ hW
  rw [lintegral_split_sign hmL, lintegral_split_sign hmR]
  have hpiece : ∀ (sgn : Bool),
      (∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ uθ : EuclideanSpace ℝ (Fin k),
        (∫⁻ ρ in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (ρ ^ (k - 1)) *
            G (perpSwap k ((if sgn then t else -t), ρ • uθ))) ∂sphereSurfaceMeasure k) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ uθ : EuclideanSpace ℝ (Fin k),
        (∫⁻ ρ in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (ρ ^ (k - 1)) *
            (ENNReal.ofReal ((|(if sgn then t else -t)| / ‖ρ • uθ‖) ^ (k - 1)) *
              G ((if sgn then t else -t), ρ • uθ))) ∂sphereSurfaceMeasure k := by
    intro sgn
    have hsw : ∀ (f : ℝ → EuclideanSpace ℝ (Fin k) → ℝ → ℝ≥0∞),
        Measurable (fun q : (ℝ × EuclideanSpace ℝ (Fin k)) × ℝ ↦ f q.1.1 q.1.2 q.2) →
        (∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ uθ : EuclideanSpace ℝ (Fin k),
          (∫⁻ ρ in Set.Ioi (0 : ℝ), f t uθ ρ) ∂sphereSurfaceMeasure k) =
        ∫⁻ ρ in Set.Ioi (0 : ℝ), ∫⁻ uθ : EuclideanSpace ℝ (Fin k),
          (∫⁻ t in Set.Ioi (0 : ℝ), f t uθ ρ) ∂sphereSurfaceMeasure k := by
      intro f hf
      have hm_tu : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin k) ↦
          ∫⁻ ρ in Set.Ioi (0 : ℝ), f p.1 p.2 ρ) :=
        hf.lintegral_prod_right'
      have hm_ur : Measurable (fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦
          ∫⁻ t in Set.Ioi (0 : ℝ), f t p.1 p.2) :=
        ((hf.comp ((measurable_snd.prodMk measurable_fst.fst).prodMk
          measurable_fst.snd)).lintegral_prod_right')
      have h1 : (∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ uθ : EuclideanSpace ℝ (Fin k),
            (∫⁻ ρ in Set.Ioi (0 : ℝ), f t uθ ρ) ∂sphereSurfaceMeasure k) =
          ∫⁻ uθ : EuclideanSpace ℝ (Fin k), (∫⁻ t in Set.Ioi (0 : ℝ),
            ∫⁻ ρ in Set.Ioi (0 : ℝ), f t uθ ρ) ∂sphereSurfaceMeasure k :=
        lintegral_lintegral_swap hm_tu.aemeasurable
      have h2 : (∫⁻ uθ : EuclideanSpace ℝ (Fin k), (∫⁻ t in Set.Ioi (0 : ℝ),
            ∫⁻ ρ in Set.Ioi (0 : ℝ), f t uθ ρ) ∂sphereSurfaceMeasure k) =
          ∫⁻ uθ : EuclideanSpace ℝ (Fin k), (∫⁻ ρ in Set.Ioi (0 : ℝ),
            ∫⁻ t in Set.Ioi (0 : ℝ), f t uθ ρ) ∂sphereSurfaceMeasure k := by
        refine lintegral_congr fun uθ ↦ lintegral_lintegral_swap ?_
        exact (hf.comp ((measurable_fst.prodMk measurable_const).prodMk
          measurable_snd)).aemeasurable
      have h3 : (∫⁻ uθ : EuclideanSpace ℝ (Fin k), (∫⁻ ρ in Set.Ioi (0 : ℝ),
            ∫⁻ t in Set.Ioi (0 : ℝ), f t uθ ρ) ∂sphereSurfaceMeasure k) =
          ∫⁻ ρ in Set.Ioi (0 : ℝ), ∫⁻ uθ : EuclideanSpace ℝ (Fin k),
            (∫⁻ t in Set.Ioi (0 : ℝ), f t uθ ρ) ∂sphereSurfaceMeasure k :=
        lintegral_lintegral_swap hm_ur.aemeasurable
      exact h1.trans (h2.trans h3)
    let fL : ℝ → EuclideanSpace ℝ (Fin k) → ℝ → ℝ≥0∞ := fun t uθ ρ ↦
      ENNReal.ofReal (ρ ^ (k - 1)) * G (perpSwap k ((if sgn then t else -t), ρ • uθ))
    have hfL : Measurable (fun q : (ℝ × EuclideanSpace ℝ (Fin k)) × ℝ ↦ fL q.1.1 q.1.2 q.2) := by
      have h1 : Measurable (fun q : (ℝ × EuclideanSpace ℝ (Fin k)) × ℝ ↦
          ENNReal.ofReal (q.2 ^ (k - 1))) :=
        (measurable_snd.pow_const (k - 1)).ennreal_ofReal
      have h2 : Measurable (fun q : (ℝ × EuclideanSpace ℝ (Fin k)) × ℝ ↦
          perpSwap k ((if sgn then q.1.1 else -q.1.1), q.2 • q.1.2)) := by
        refine (measurable_perpSwap k).comp ?_
        refine Measurable.prodMk ?_ (measurable_snd.smul measurable_fst.snd)
        cases sgn
        · exact measurable_fst.fst.neg
        · exact measurable_fst.fst
      exact h1.mul (hG.comp h2)
    rw [hsw fL hfL]
    refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
    have hρpos : 0 < ρ := hρ
    have hneg_eq : (∫⁻ uθ : EuclideanSpace ℝ (Fin k),
          (∫⁻ t in Set.Ioi (0 : ℝ), fL t uθ ρ) ∂sphereSurfaceMeasure k) =
        ∫⁻ uθ : EuclideanSpace ℝ (Fin k),
          (∫⁻ t in Set.Ioi (0 : ℝ), fL t (-uθ) ρ) ∂sphereSurfaceMeasure k := by
      have hmp := measurePreserving_neg_sphereSurfaceMeasure k
      exact (hmp.lintegral_comp_emb (Homeomorph.neg _).measurableEmbedding
        (fun uθ ↦ ∫⁻ t in Set.Ioi (0 : ℝ), fL t uθ ρ)).symm
    rw [hneg_eq]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := k)] with uθ huθ
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have htpos : 0 < t := ht
    have hnr : ‖ρ • (-uθ)‖ = ρ := by
      rw [norm_smul, Real.norm_of_nonneg hρpos.le, norm_neg, huθ, mul_one]
    have hnt : ‖t • uθ‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg htpos.le, huθ, mul_one]
    have hperp : perpSwap k ((if sgn then t else -t), ρ • (-uθ)) =
        ((if sgn then ρ else -ρ), t • uθ) := by
      cases sgn
      · simp only [Bool.false_eq_true, ↓reduceIte, perpSwap, hnr]
        have hnot : ¬ (0 ≤ -t) := by linarith
        simp only [hnot, ↓reduceIte, abs_neg, abs_of_pos htpos]
        congr 1
        rw [neg_smul, smul_neg, smul_neg, neg_neg, smul_smul, div_mul_cancel₀ _ hρpos.ne']
      · simp only [↓reduceIte, perpSwap, hnr, htpos.le, abs_of_pos htpos]
        congr 1
        rw [neg_smul, smul_neg, smul_neg, neg_neg, smul_smul, div_mul_cancel₀ _ hρpos.ne']
    have habs : |(if sgn then ρ else -ρ)| = ρ := by
      cases sgn <;> simp [abs_of_pos hρpos]
    have hpow : t ^ (k - 1) * (|(if sgn then ρ else -ρ)| / ‖t • uθ‖) ^ (k - 1) = ρ ^ (k - 1) := by
      rw [habs, hnt, div_pow, mul_div_cancel₀ _ (pow_ne_zero _ htpos.ne')]
    change ENNReal.ofReal (ρ ^ (k - 1)) * G (perpSwap k ((if sgn then t else -t), ρ • (-uθ))) =
      ENNReal.ofReal (t ^ (k - 1)) *
        (ENNReal.ofReal ((|(if sgn then ρ else -ρ)| / ‖t • uθ‖) ^ (k - 1)) *
          G ((if sgn then ρ else -ρ), t • uθ))
    rw [hperp, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg htpos.le _), hpow]
  have hpieceT := hpiece true
  have hpieceF := hpiece false
  simp only [↓reduceIte, Bool.false_eq_true] at hpieceT hpieceF
  rw [hpieceT, hpieceF]

lemma lintegral_spherePerpSwap_e0 {k : ℕ} (hk : 1 ≤ k)
    {g : EuclideanSpace ℝ (Fin (k + 1)) → ℝ≥0∞} (hg : Measurable g) :
    let e₀ : EuclideanSpace ℝ (Fin (k + 1)) := EuclideanSpace.single ⟨0, Nat.succ_pos k⟩ 1
    (∫⁻ uω : EuclideanSpace ℝ (Fin (k + 1)), g (spherePerpSwap e₀ uω)
        ∂sphereSurfaceMeasure (k + 1)) =
      ∫⁻ w : EuclideanSpace ℝ (Fin (k + 1)),
        ENNReal.ofReal ((|inner ℝ e₀ w| / √(1 - (inner ℝ e₀ w) ^ 2)) ^ (k - 1)) * g w
        ∂sphereSurfaceMeasure (k + 1) := by
  intro e₀
  let K : ℝ × EuclideanSpace ℝ (Fin k) → ℝ≥0∞ := fun p ↦
    if (p.1 ^ 2 + ‖p.2‖ ^ 2 < 1 ∧ p.1 ≠ 0 ∧ p.2 ≠ 0) then
      g (‖(carlemanSplitEquiv k).symm p‖⁻¹ • (carlemanSplitEquiv k).symm p)
    else 0
  have hK_meas : Measurable K := by
    have hs : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin k) |
        p.1 ^ 2 + ‖p.2‖ ^ 2 < 1 ∧ p.1 ≠ 0 ∧ p.2 ≠ 0} := by
      have hs1 : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin k) | p.1 ^ 2 + ‖p.2‖ ^ 2 < 1} :=
        measurableSet_lt ((measurable_fst.pow_const 2).add
          ((continuous_norm.measurable.comp measurable_snd).pow_const 2)) measurable_const
      have hs2 : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin k) | p.1 ≠ 0} :=
        (measurableSet_singleton 0).preimage measurable_fst |>.compl
      have hs3 : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin k) | p.2 ≠ 0} :=
        (measurableSet_singleton 0).preimage measurable_snd |>.compl
      exact hs1.inter (hs2.inter hs3)
    have hsplit_meas : Measurable (carlemanSplitEquiv k).symm :=
      (carlemanSplitEquiv k).symm.measurable
    have hm_g : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin k) ↦
        g (‖(carlemanSplitEquiv k).symm p‖⁻¹ • (carlemanSplitEquiv k).symm p)) :=
      hg.comp ((continuous_norm.measurable.comp hsplit_meas).inv.smul hsplit_meas)
    exact Measurable.ite hs hm_g measurable_const
  have hzero_vol : ∀ᵐ p : ℝ × EuclideanSpace ℝ (Fin k) ∂(volume.prod volume),
      p.1 ≠ 0 ∧ p.2 ≠ 0 := by
    have h1 : ∀ᵐ p : ℝ × EuclideanSpace ℝ (Fin k) ∂(volume.prod volume), p.1 ≠ 0 := by
      rw [ae_iff]
      have hs : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin k) | ¬ p.1 ≠ 0} := by
        simp only [ne_eq, not_not]
        exact (measurableSet_singleton 0).preimage measurable_fst
      rw [Measure.prod_apply hs]
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      have hae0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hae0] with t ht
      simp [ht]
    have h2 : ∀ᵐ p : ℝ × EuclideanSpace ℝ (Fin k) ∂(volume.prod volume), p.2 ≠ 0 := by
      rw [ae_iff]
      have hs : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin k) | ¬ p.2 ≠ 0} := by
        simp only [ne_eq, not_not]
        exact (measurableSet_singleton 0).preimage measurable_snd
      rw [Measure.prod_apply_symm hs]
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      have hae_y : ∀ᵐ y : EuclideanSpace ℝ (Fin k) ∂volume, y ≠ 0 := by
        let _ : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
        rw [ae_iff]
        simp [ne_eq]
      filter_upwards [hae_y] with y hy
      simp [hy]
    exact h1.and h2
  have h_e0_dot : ∀ x : EuclideanSpace ℝ (Fin (k + 1)), inner ℝ e₀ x = x 0 := fun x ↦ by
    simp [e₀, EuclideanSpace.inner_eq_star_dotProduct]
  have hm_proj : Measurable (fun x : EuclideanSpace ℝ (Fin (k + 1)) ↦ ‖x‖⁻¹ • x) :=
    continuous_norm.measurable.inv.smul measurable_id
  have hs_pub : MeasurableSet (puncturedUnitBall (k + 1)) := by
    rw [puncturedUnitBall_def]; exact (Metric.isOpen_ball.sdiff isClosed_singleton).measurableSet
  have hL : (∫⁻ uω : EuclideanSpace ℝ (Fin (k + 1)), g (spherePerpSwap e₀ uω)
        ∂sphereSurfaceMeasure (k + 1)) =
      ENNReal.ofReal ((k + 1 : ℕ) : ℝ) *
        ∫⁻ p : ℝ × EuclideanSpace ℝ (Fin k), K (perpSwap k p) := by
    rw [sphereSurfaceMeasure_def, lintegral_smul_measure]
    congr 1
    rw [lintegral_map (f := fun a ↦ g (spherePerpSwap e₀ a))
      (hg.comp (measurable_spherePerpSwap _ e₀)) hm_proj]
    rw [← lintegral_indicator hs_pub]
    rw [← (measurePreserving_carlemanSplitEquiv k).symm.lintegral_comp_emb
      (carlemanSplitEquiv k).symm.measurableEmbedding]
    refine lintegral_congr_ae ?_
    filter_upwards [hzero_vol] with ⟨t, y⟩ ⟨ht0, hy0⟩
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hnt : 0 < |t| := abs_pos.mpr ht0
    let x := (carlemanSplitEquiv k).symm (t, y)
    have hx_norm_sq : ‖x‖ ^ 2 = t ^ 2 + ‖y‖ ^ 2 := norm_sq_carlemanSplitEquiv_symm k t y
    have hx_norm_pos : 0 < ‖x‖ := by
      have : 0 < t ^ 2 + ‖y‖ ^ 2 := by positivity
      exact norm_pos_iff.mpr fun h0 ↦ by
        rw [h0, norm_zero, zero_pow two_ne_zero] at hx_norm_sq; linarith
    let p' := perpSwap k (t, y)
    let x' := (carlemanSplitEquiv k).symm p'
    have hp'1_ne : p'.1 ≠ 0 := by
      dsimp only [p', perpSwap]
      split_ifs
      · exact hny.ne'
      · exact neg_ne_zero.mpr hny.ne'
    have hp'2_ne : p'.2 ≠ 0 := by
      dsimp only [p', perpSwap]
      rw [neg_smul, neg_ne_zero, smul_ne_zero_iff]
      exact ⟨div_ne_zero hnt.ne' hny.ne', hy0⟩
    have hx'_norm_sq : ‖x'‖ ^ 2 = t ^ 2 + ‖y‖ ^ 2 := by
      rw [norm_sq_carlemanSplitEquiv_symm]
      dsimp only [p', perpSwap]
      have h1 : (if 0 ≤ t then ‖y‖ else -‖y‖) ^ 2 = ‖y‖ ^ 2 := by split_ifs <;> ring
      have h2 : ‖-(|t| / ‖y‖) • y‖ ^ 2 = t ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_div, abs_abs, abs_of_pos hny,
          div_mul_cancel₀ _ hny.ne', sq_abs]
      rw [h1, h2, add_comm]
    have hx'_norm : ‖x'‖ = ‖x‖ := by
      nlinarith [norm_nonneg x', norm_nonneg x, hx_norm_sq, hx'_norm_sq]
    have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_norm_pos
    have hmem_iff : x ∈ puncturedUnitBall (k + 1) ↔
        p'.1 ^ 2 + ‖p'.2‖ ^ 2 < 1 ∧ p'.1 ≠ 0 ∧ p'.2 ≠ 0 := by
      rw [mem_puncturedUnitBall, ← sq_lt_one_iff₀ (norm_nonneg x), hx_norm_sq,
        ← hx'_norm_sq, norm_sq_carlemanSplitEquiv_symm]
      exact ⟨fun h ↦ ⟨h.1, hp'1_ne, hp'2_ne⟩, fun h ↦ ⟨h.1, hx_ne⟩⟩
    by_cases hmem : x ∈ puncturedUnitBall (k + 1)
    · rw [Set.indicator_of_mem hmem]
      dsimp only [K]
      split_ifs with hc
      · congr 1
        have hswap_eq : spherePerpSwap e₀ (‖x‖⁻¹ • x) = ‖x'‖⁻¹ • x' := by
          have hxs : inner ℝ e₀ (‖x‖⁻¹ • x) = t / ‖x‖ := by
            rw [inner_smul_right, h_e0_dot]
            change ‖x‖⁻¹ * t = t / ‖x‖
            ring
          have hvec : e₀ - (t / ‖x‖) • (‖x‖⁻¹ • x) =
              (‖x‖ ^ 2)⁻¹ • (carlemanSplitEquiv k).symm (‖y‖ ^ 2, -t • y) := by
            ext i
            cases i using Fin.cases with
            | zero =>
              have he0 : e₀ 0 = 1 := by simp [e₀]
              simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, he0]
              change 1 - (t / ‖x‖) * (‖x‖⁻¹ * t) = (‖x‖ ^ 2)⁻¹ * (‖y‖ ^ 2)
              field_simp [hx_norm_pos.ne']
              linarith [hx_norm_sq]
            | succ j =>
              have hej : e₀ j.succ = 0 := by simp [e₀, Fin.succ_ne_zero j]
              simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hej]
              change 0 - (t / ‖x‖) * (‖x‖⁻¹ * y j) = (‖x‖ ^ 2)⁻¹ * (-t * y j)
              field_simp [hx_norm_pos.ne']; ring
          have hvec_norm : ‖e₀ - (t / ‖x‖) • (‖x‖⁻¹ • x)‖ = ‖y‖ / ‖x‖ := by
            rw [hvec, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
            have hnsq : ‖(carlemanSplitEquiv k).symm (‖y‖ ^ 2, -t • y)‖ ^ 2 =
                (‖y‖ * ‖x‖) ^ 2 := by
              rw [norm_sq_carlemanSplitEquiv_symm, norm_smul, Real.norm_eq_abs, abs_neg]
              nlinarith [hx_norm_sq, sq_abs t]
            have hn_eq : ‖(carlemanSplitEquiv k).symm (‖y‖ ^ 2, -t • y)‖ = ‖y‖ * ‖x‖ := by
              nlinarith [norm_nonneg ((carlemanSplitEquiv k).symm (‖y‖ ^ 2, -t • y)),
                mul_nonneg hny.le hx_norm_pos.le]
            rw [hn_eq]; field_simp [hx_norm_pos.ne']
          dsimp only [spherePerpSwap]
          rw [hxs, hvec_norm, hvec]
          have hsgn : (if 0 ≤ t / ‖x‖ then (1 : ℝ) else -1) = if 0 ≤ t then 1 else -1 := by
            by_cases ht : 0 ≤ t
            · simp only [ht, div_nonneg ht hx_norm_pos.le, ↓reduceIte]
            · have hnd : ¬ (0 ≤ t / ‖x‖) := fun h ↦ ht ((div_nonneg_iff.mp h).elim And.left
                (fun hc ↦ absurd hx_norm_pos (not_lt.mpr hc.2)))
              simp only [ht, hnd, ↓reduceIte]
          rw [hsgn, hx'_norm]
          ext i
          cases i using Fin.cases with
          | zero =>
            simp only [PiLp.smul_apply, smul_eq_mul]
            change (if 0 ≤ t then 1 else -1) * ((‖y‖ / ‖x‖)⁻¹ * ((‖x‖ ^ 2)⁻¹ * ‖y‖ ^ 2)) =
              ‖x‖⁻¹ * (if 0 ≤ t then ‖y‖ else -‖y‖)
            by_cases ht : 0 ≤ t <;> simp only [ht, ↓reduceIte] <;>
              field_simp [hx_norm_pos.ne', hny.ne']
          | succ j =>
            simp only [PiLp.smul_apply, smul_eq_mul]
            change (if 0 ≤ t then 1 else -1) * ((‖y‖ / ‖x‖)⁻¹ * ((‖x‖ ^ 2)⁻¹ * (-t * y j))) =
              ‖x‖⁻¹ * (-(|t| / ‖y‖) * y j)
            by_cases ht : 0 ≤ t
            · simp only [ht, ↓reduceIte, abs_of_nonneg ht]; field_simp [hx_norm_pos.ne', hny.ne']
            · simp only [ht, ↓reduceIte, abs_of_neg (lt_of_not_ge ht)]
              field_simp [hx_norm_pos.ne', hny.ne']
        rw [hswap_eq]
      · exact absurd (hmem_iff.mp hmem) hc
    · rw [Set.indicator_of_notMem hmem]
      dsimp only [K]
      split_ifs with hc
      · exact absurd (hmem_iff.mpr hc) hmem
      · rfl
  have hR : (∫⁻ w : EuclideanSpace ℝ (Fin (k + 1)),
        ENNReal.ofReal ((|inner ℝ e₀ w| / √(1 - (inner ℝ e₀ w) ^ 2)) ^ (k - 1)) * g w
        ∂sphereSurfaceMeasure (k + 1)) =
      ENNReal.ofReal ((k + 1 : ℕ) : ℝ) *
        ∫⁻ p : ℝ × EuclideanSpace ℝ (Fin k),
          ENNReal.ofReal ((|p.1| / ‖p.2‖) ^ (k - 1)) * K p := by
    rw [sphereSurfaceMeasure_def, lintegral_smul_measure]
    congr 1
    have hm_rhs : Measurable (fun w : EuclideanSpace ℝ (Fin (k + 1)) ↦
        ENNReal.ofReal ((|inner ℝ e₀ w| / √(1 - (inner ℝ e₀ w) ^ 2)) ^ (k - 1)) * g w) := by
      have hm_in : Measurable (fun w : EuclideanSpace ℝ (Fin (k + 1)) ↦ inner ℝ e₀ w) :=
        (continuous_const.inner continuous_id).measurable
      have hm_w : Measurable (fun w : EuclideanSpace ℝ (Fin (k + 1)) ↦
          ENNReal.ofReal ((|inner ℝ e₀ w| / √(1 - (inner ℝ e₀ w) ^ 2)) ^ (k - 1))) :=
        (((continuous_abs.measurable.comp hm_in).div
          (continuous_sqrt.measurable.comp
            (measurable_const.sub (hm_in.pow_const 2)))).pow_const _).ennreal_ofReal
      exact hm_w.mul hg
    rw [lintegral_map hm_rhs hm_proj]
    rw [← lintegral_indicator hs_pub]
    rw [← (measurePreserving_carlemanSplitEquiv k).symm.lintegral_comp_emb
      (carlemanSplitEquiv k).symm.measurableEmbedding]
    refine lintegral_congr_ae ?_
    filter_upwards [hzero_vol] with ⟨t, y⟩ ⟨ht0, hy0⟩
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    let x := (carlemanSplitEquiv k).symm (t, y)
    have hx_norm_sq : ‖x‖ ^ 2 = t ^ 2 + ‖y‖ ^ 2 := norm_sq_carlemanSplitEquiv_symm k t y
    have hx_norm_pos : 0 < ‖x‖ := by
      have : 0 < t ^ 2 + ‖y‖ ^ 2 := by positivity
      exact norm_pos_iff.mpr fun h0 ↦ by
        rw [h0, norm_zero, zero_pow two_ne_zero] at hx_norm_sq; linarith
    have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_norm_pos
    have hmem_iff : x ∈ puncturedUnitBall (k + 1) ↔ t ^ 2 + ‖y‖ ^ 2 < 1 ∧ t ≠ 0 ∧ y ≠ 0 := by
      rw [mem_puncturedUnitBall, ← sq_lt_one_iff₀ (norm_nonneg x), hx_norm_sq]
      exact ⟨fun h ↦ ⟨h.1, ht0, hy0⟩, fun h ↦ ⟨h.1, hx_ne⟩⟩
    by_cases hmem : x ∈ puncturedUnitBall (k + 1)
    · rw [Set.indicator_of_mem hmem]
      dsimp only [K]
      split_ifs with hc
      · congr 1
        have hin : inner ℝ e₀ (‖x‖⁻¹ • x) = t / ‖x‖ := by
          rw [inner_smul_right, h_e0_dot]
          change ‖x‖⁻¹ * t = t / ‖x‖; ring
        have hsq : √(1 - (t / ‖x‖) ^ 2) = ‖y‖ / ‖x‖ := by
          have h1 : 1 - (t / ‖x‖) ^ 2 = (‖y‖ / ‖x‖) ^ 2 := by
            field_simp [hx_norm_pos.ne']; linarith [hx_norm_sq]
          rw [h1, Real.sqrt_sq (div_nonneg hny.le hx_norm_pos.le)]
        rw [hin, hsq, abs_div, abs_of_pos hx_norm_pos, div_div_div_cancel_right₀ hx_norm_pos.ne']
      · exact absurd (hmem_iff.mp hmem) hc
    · rw [Set.indicator_of_notMem hmem]
      dsimp only [K]
      split_ifs with hc
      · exact absurd (hmem_iff.mpr hc) hmem
      · simp only [mul_zero]
  rw [hL, hR, lintegral_perpSwap hk hK_meas]

lemma lintegral_spherePerpSwap {d : ℕ} (hd : 2 ≤ d)
    {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1)
    {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ uω : EuclideanSpace ℝ (Fin d), g (spherePerpSwap e uω) ∂sphereSurfaceMeasure d) =
      ∫⁻ w : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal ((|inner ℝ e w| / √(1 - (inner ℝ e w) ^ 2)) ^ (d - 2)) * g w
        ∂sphereSurfaceMeasure d := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_map_e0 (Nat.succ_pos k) e he
  let e₀ : EuclideanSpace ℝ (Fin (k + 1)) := EuclideanSpace.single ⟨0, Nat.succ_pos k⟩ 1
  have hconj : ∀ w, U (spherePerpSwap e (U.symm w)) = spherePerpSwap e₀ w := fun w ↦ by
    have hin : inner ℝ e (U.symm w) = inner ℝ e₀ w := by
      calc inner ℝ e (U.symm w) = inner ℝ (U e) (U (U.symm w)) := (U.inner_map_map _ _).symm
        _ = inner ℝ e₀ w := by rw [hU, U.apply_symm_apply]
    have hvec : U (e - inner ℝ e (U.symm w) • U.symm w) = e₀ - inner ℝ e₀ w • w := by
      rw [map_sub, map_smul, hU, hin, U.apply_symm_apply]
    have hnorm : ‖e - inner ℝ e (U.symm w) • U.symm w‖ = ‖e₀ - inner ℝ e₀ w • w‖ := by
      rw [← hvec, U.norm_map]
    dsimp only [spherePerpSwap]
    rw [map_smul, map_smul, hvec, hnorm, hin]
  have hmpU := measurePreserving_sphereSurfaceMeasure U.symm
  have hL : (∫⁻ uω, g (spherePerpSwap e uω) ∂sphereSurfaceMeasure (k + 1)) =
      ∫⁻ w, (g ∘ U.symm) (spherePerpSwap e₀ w) ∂sphereSurfaceMeasure (k + 1) := by
    rw [← hmpU.lintegral_comp_emb U.symm.toHomeomorph.measurableEmbedding]
    refine lintegral_congr fun w ↦ ?_
    simp only [Function.comp_apply, ← hconj w, U.symm_apply_apply]
  have hR : (∫⁻ w, ENNReal.ofReal ((|inner ℝ e w| / √(1 - (inner ℝ e w) ^ 2)) ^ (k - 1)) * g w
        ∂sphereSurfaceMeasure (k + 1)) =
      ∫⁻ w, ENNReal.ofReal ((|inner ℝ e₀ w| / √(1 - (inner ℝ e₀ w) ^ 2)) ^ (k - 1)) * (g ∘ U.symm) w
        ∂sphereSurfaceMeasure (k + 1) := by
    rw [← hmpU.lintegral_comp_emb U.symm.toHomeomorph.measurableEmbedding]
    refine lintegral_congr fun w ↦ ?_
    have hin : inner ℝ e (U.symm w) = inner ℝ e₀ w := by
      calc inner ℝ e (U.symm w) = inner ℝ (U e) (U (U.symm w)) := (U.inner_map_map _ _).symm
        _ = inner ℝ e₀ w := by rw [hU, U.apply_symm_apply]
    simp only [Function.comp_apply, hin]
  have hmain := lintegral_spherePerpSwap_e0 hk (hg.comp U.symm.continuous.measurable)
  dsimp only at hmain
  rw [show k + 1 - 2 = k - 1 by omega, hL, hR]
  exact hmain

lemma integral_spherePerpSwap_of_integrable {d : ℕ} (hd : 2 ≤ d)
    {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) :
    (Integrable (fun uω ↦ g (spherePerpSwap e uω)) (sphereSurfaceMeasure d) ↔
      Integrable (fun w ↦
        (|inner ℝ e w| / √(1 - (inner ℝ e w) ^ 2)) ^ (d - 2) * g w)
        (sphereSurfaceMeasure d)) ∧
    (∫ uω : EuclideanSpace ℝ (Fin d), g (spherePerpSwap e uω) ∂sphereSurfaceMeasure d) =
      ∫ w : EuclideanSpace ℝ (Fin d),
        (|inner ℝ e w| / √(1 - (inner ℝ e w) ^ 2)) ^ (d - 2) * g w
        ∂sphereSurfaceMeasure d := by
  let wt : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦
    (|inner ℝ e w| / √(1 - (inner ℝ e w) ^ 2)) ^ (d - 2)
  have hwt_nn : ∀ w, 0 ≤ wt w := fun w ↦
    pow_nonneg (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) _
  have hwt_meas : Measurable wt := by
    have hin : Measurable (fun w : EuclideanSpace ℝ (Fin d) ↦ inner ℝ e w) :=
      (continuous_const.inner continuous_id).measurable
    exact (((continuous_abs.measurable.comp hin).div
      (continuous_sqrt.measurable.comp
        (measurable_const.sub (hin.pow_const 2)))).pow_const _)
  have hl_abs : (∫⁻ uω, ‖g (spherePerpSwap e uω)‖ₑ ∂sphereSurfaceMeasure d) =
      ∫⁻ w, ‖wt w * g w‖ₑ ∂sphereSurfaceMeasure d := by
    have hL : (fun uω ↦ ‖g (spherePerpSwap e uω)‖ₑ) =
        fun uω ↦ ENNReal.ofReal |g (spherePerpSwap e uω)| := by
      ext uω; rw [Real.eNorm_eq_ofReal_abs]
    have hR : (fun w ↦ ‖wt w * g w‖ₑ) =
        fun w ↦ ENNReal.ofReal (wt w) * ENNReal.ofReal |g w| := by
      ext w
      rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hwt_nn w),
        ENNReal.ofReal_mul (hwt_nn w)]
    rw [hL, hR]
    exact lintegral_spherePerpSwap hd he (continuous_abs.measurable.comp hg).ennreal_ofReal
  have hmL : AEStronglyMeasurable (fun uω ↦ g (spherePerpSwap e uω)) (sphereSurfaceMeasure d) :=
    (hg.comp (measurable_spherePerpSwap d e)).aestronglyMeasurable
  have hmR : AEStronglyMeasurable (fun w ↦ wt w * g w) (sphereSurfaceMeasure d) :=
    (hwt_meas.mul hg).aestronglyMeasurable
  have hint_iff : Integrable (fun uω ↦ g (spherePerpSwap e uω)) (sphereSurfaceMeasure d) ↔
      Integrable (fun w ↦ wt w * g w) (sphereSurfaceMeasure d) := by
    simp only [Integrable, HasFiniteIntegral, hmL, hmR, true_and, hl_abs]
  refine ⟨hint_iff, ?_⟩
  by_cases hi : Integrable (fun uω ↦ g (spherePerpSwap e uω)) (sphereSurfaceMeasure d)
  · have hiR : Integrable (fun w ↦ wt w * g w) (sphereSurfaceMeasure d) := hint_iff.mp hi
    have hpos : (∫⁻ uω, ENNReal.ofReal (g (spherePerpSwap e uω)) ∂sphereSurfaceMeasure d) =
        ∫⁻ w, ENNReal.ofReal (wt w * g w) ∂sphereSurfaceMeasure d := by
      have heq : (fun w ↦ ENNReal.ofReal (wt w * g w)) =
          fun w ↦ ENNReal.ofReal (wt w) * ENNReal.ofReal (g w) := by
        ext w; exact ENNReal.ofReal_mul (hwt_nn w)
      rw [heq]
      exact lintegral_spherePerpSwap hd he hg.ennreal_ofReal
    have hneg : (∫⁻ uω, ENNReal.ofReal (-g (spherePerpSwap e uω)) ∂sphereSurfaceMeasure d) =
        ∫⁻ w, ENNReal.ofReal (-(wt w * g w)) ∂sphereSurfaceMeasure d := by
      have heq : (fun w ↦ ENNReal.ofReal (-(wt w * g w))) =
          fun w ↦ ENNReal.ofReal (wt w) * ENNReal.ofReal (-g w) := by
        ext w; rw [← mul_neg]; exact ENNReal.ofReal_mul (hwt_nn w)
      rw [heq]
      exact lintegral_spherePerpSwap hd he hg.neg.ennreal_ofReal
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part hiR, hpos, hneg]
  · have hiR : ¬ Integrable (fun w ↦ wt w * g w) (sphereSurfaceMeasure d) := mt hint_iff.mpr hi
    rw [integral_undef hi, integral_undef hiR]

lemma guoLinearK2StarProf_eq_guoLinearK2GainProf {d : ℕ} (hd : 2 ≤ d) (γ : ℝ)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) (hφ_neg : ∀ s, φ (-s) = φ s)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh_meas : Measurable h)
    (v : EuclideanSpace ℝ (Fin d)) :
    guoLinearK2StarProf d γ φ h v =
      guoLinearK2GainProf d γ (starToGainProfile d φ) h v := by
  rw [guoLinearK2StarProf_def, guoLinearK2GainProf_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_volume hd v] with vStar hvStar
  have hzv : v - vStar ≠ 0 := sub_ne_zero.mpr (Ne.symm hvStar)
  have hzn : 0 < ‖v - vStar‖ := norm_pos_iff.mpr hzv
  let e : EuclideanSpace ℝ (Fin d) := ‖v - vStar‖⁻¹ • (v - vStar)
  have he : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ hzn.ne']
  have hin_eq : ∀ uω : EuclideanSpace ℝ (Fin d),
      inner ℝ (v - vStar) uω / ‖v - vStar‖ = inner ℝ e uω := fun uω ↦ by
    simp [e, real_inner_smul_left]; ring
  have hqmp := quasiMeasurePreserving_inner_sphereSurfaceMeasure hd he
  have hs_0 : ∀ᵐ s : ℝ ∂volume.restrict (Set.Icc (-1 : ℝ) 1), s ≠ 0 := by rw [ae_iff]; simp
  have hs_1 : ∀ᵐ s : ℝ ∂volume.restrict (Set.Icc (-1 : ℝ) 1), s ≠ 1 := by rw [ae_iff]; simp
  have hs_neg1 : ∀ᵐ s : ℝ ∂volume.restrict (Set.Icc (-1 : ℝ) 1), s ≠ -1 := by rw [ae_iff]; simp
  have hae_0 : ∀ᵐ uω ∂sphereSurfaceMeasure d, inner ℝ e uω ≠ 0 := hqmp.ae hs_0
  have hae_1 : ∀ᵐ uω ∂sphereSurfaceMeasure d, inner ℝ e uω ≠ 1 := hqmp.ae hs_1
  have hae_neg1 : ∀ᵐ uω ∂sphereSurfaceMeasure d, inner ℝ e uω ≠ -1 := hqmp.ae hs_neg1
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦
    ‖v - vStar‖ ^ γ *
      (if inner ℝ e w ∈ Set.Ioo (-1 : ℝ) 1 ∧ inner ℝ e w ≠ 0
        then φ (√(1 - (inner ℝ e w) ^ 2)) else 0) *
      Real.sqrt (standardMaxwellian d vStar) *
      Real.sqrt (standardMaxwellian d (elasticPostVelStar v vStar w)) *
      h (elasticPostVel v vStar w)
  have hg_meas : Measurable g := by
    have hin : Measurable (fun w : EuclideanSpace ℝ (Fin d) ↦ inner ℝ e w) :=
      (continuous_const.inner continuous_id).measurable
    have hphi : Measurable (fun w : EuclideanSpace ℝ (Fin d) ↦
        if inner ℝ e w ∈ Set.Ioo (-1 : ℝ) 1 ∧ inner ℝ e w ≠ 0
        then φ (√(1 - (inner ℝ e w) ^ 2)) else 0) :=
      Measurable.ite ((measurableSet_Ioo.preimage hin).inter
        ((measurableSet_singleton 0).preimage hin).compl)
        (hφ_meas.comp (continuous_sqrt.measurable.comp
          (measurable_const.sub (hin.pow_const 2))))
        measurable_const
    have hpv : Measurable (fun w : EuclideanSpace ℝ (Fin d) ↦ elasticPostVel v vStar w) := by
      simp only [elasticPostVel_apply]
      fun_prop
    have hpvs : Measurable (fun w : EuclideanSpace ℝ (Fin d) ↦
        elasticPostVelStar v vStar w) := by
      simp only [elasticPostVelStar_apply]
      fun_prop
    exact ((((measurable_const.mul hphi).mul measurable_const).mul
      ((contDiff_sqrt_standardMaxwellian d).continuous.measurable.comp hpvs)).mul
      (hh_meas.comp hpv))
  have haeL : (fun uω ↦ ‖v - vStar‖ ^ γ * φ (inner ℝ (v - vStar) uω / ‖v - vStar‖) *
        Real.sqrt (standardMaxwellian d vStar) *
        Real.sqrt (standardMaxwellian d (elasticPostVel v vStar uω)) *
        h (elasticPostVelStar v vStar uω)) =ᵐ[sphereSurfaceMeasure d]
      fun uω ↦ g (spherePerpSwap e uω) := by
    filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := d),
      hae_0, hae_1, hae_neg1] with uω huω h0 h1 hn1
    set s : ℝ := inner ℝ e uω
    have hs_le : |s| ≤ 1 := by
      simpa [s, he, huω, mul_one] using abs_real_inner_le_norm e uω
    have hs_lt : |s| < 1 := lt_of_le_of_ne hs_le fun habs ↦ by
      rcases eq_or_eq_neg_of_abs_eq habs with h_eq | h_eq
      · exact h1 h_eq
      · exact hn1 h_eq
    have h1ms_pos : 0 < 1 - s ^ 2 := by
      have : s ^ 2 < 1 := by rw [← sq_abs s]; nlinarith [abs_nonneg s]
      linarith
    have hnorm_perp : ‖e - s • uω‖ = √(1 - s ^ 2) := by
      have hsq : ‖e - s • uω‖ ^ 2 = 1 - s ^ 2 := by
        rw [norm_sub_sq_real, real_inner_smul_right, he, one_pow,
          norm_smul, Real.norm_eq_abs, huω]
        change 1 - 2 * (s * s) + (|s| * 1) ^ 2 = 1 - s ^ 2
        rw [mul_one, sq_abs]; ring
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    have hnorm_perp_pos : 0 < ‖e - s • uω‖ := by
      rw [hnorm_perp]; exact Real.sqrt_pos.mpr h1ms_pos
    let sgn : ℝ := if 0 ≤ s then 1 else -1
    have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    have hinner_swap : inner ℝ e (spherePerpSwap e uω) = sgn * √(1 - s ^ 2) := by
      dsimp only [spherePerpSwap]
      rw [inner_smul_right, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, he,
        inner_smul_right, one_pow, hnorm_perp]
      change sgn * ((√(1 - s ^ 2))⁻¹ * (1 - s * s)) = sgn * √(1 - s ^ 2)
      rw [show 1 - s * s = √(1 - s ^ 2) * √(1 - s ^ 2) from by
        rw [← sq]; exact (Real.mul_self_sqrt h1ms_pos.le).symm]
      field_simp [(Real.sqrt_pos.mpr h1ms_pos).ne']
    have h_in_mem : inner ℝ e (spherePerpSwap e uω) ∈ Set.Ioo (-1 : ℝ) 1 ∧
        inner ℝ e (spherePerpSwap e uω) ≠ 0 := by
      rw [hinner_swap]
      have hrt_pos : 0 < √(1 - s ^ 2) := Real.sqrt_pos.mpr h1ms_pos
      have hrt_lt : √(1 - s ^ 2) < 1 := by
        rw [Real.sqrt_lt' one_pos]; nlinarith [sq_pos_iff.mpr h0]
      constructor
      · dsimp [sgn]; split_ifs <;> exact ⟨by linarith, by linarith⟩
      · dsimp [sgn]; split_ifs <;> positivity
    have hrt_swap : √(1 - (inner ℝ e (spherePerpSwap e uω)) ^ 2) = |s| := by
      rw [hinner_swap, mul_pow, hsgn_sq, one_mul, Real.sq_sqrt h1ms_pos.le]
      have : 1 - (1 - s ^ 2) = s ^ 2 := by ring
      rw [this, Real.sqrt_sq_eq_abs]
    have hs_swap_smul : inner ℝ e (spherePerpSwap e uω) • spherePerpSwap e uω = e - s • uω := by
      rw [hinner_swap]
      dsimp only [spherePerpSwap]
      rw [smul_smul, smul_smul, hnorm_perp]
      rw [show (if 0 ≤ inner ℝ e uω then (1 : ℝ) else -1) = sgn from rfl]
      rw [show (inner ℝ e uω) = s from rfl]
      have hc : (sgn * √(1 - s ^ 2) * sgn) * (√(1 - s ^ 2))⁻¹ = 1 := by
        calc (sgn * √(1 - s ^ 2) * sgn) * (√(1 - s ^ 2))⁻¹
            = sgn ^ 2 * (√(1 - s ^ 2) * (√(1 - s ^ 2))⁻¹) := by ring
          _ = 1 * 1 := by rw [hsgn_sq, mul_inv_cancel₀ (Real.sqrt_pos.mpr h1ms_pos).ne']
          _ = 1 := one_mul 1
      rw [hc, one_smul]
    have hv_swap : elasticPostVel v vStar (spherePerpSwap e uω) =
        elasticPostVelStar v vStar uω := by
      simp only [elasticPostVel_apply, elasticPostVelStar_apply]
      have hzv_eq : v - vStar = ‖v - vStar‖ • e := by
        simp [e, smul_smul, mul_inv_cancel₀ hzn.ne']
      have h1' : inner ℝ (v - vStar) (spherePerpSwap e uω) • spherePerpSwap e uω =
          ‖v - vStar‖ • (e - s • uω) := by
        have : inner ℝ (v - vStar) (spherePerpSwap e uω) =
            ‖v - vStar‖ * inner ℝ e (spherePerpSwap e uω) := by
          rw [← hin_eq]; field_simp [hzn.ne']
        rw [this, mul_smul, hs_swap_smul]
      rw [h1', smul_sub]
      have h2' : ‖v - vStar‖ • (s • uω) = inner ℝ (v - vStar) uω • uω := by
        dsimp only [s]; rw [smul_smul, ← hin_eq uω]; congr 1; field_simp [hzn.ne']
      rw [h2', ← hzv_eq]; abel
    have hvs_swap : elasticPostVelStar v vStar (spherePerpSwap e uω) =
        elasticPostVel v vStar uω := by
      simp only [elasticPostVelStar_apply, elasticPostVel_apply]
      have hzv_eq : v - vStar = ‖v - vStar‖ • e := by
        simp [e, smul_smul, mul_inv_cancel₀ hzn.ne']
      have h1' : inner ℝ (v - vStar) (spherePerpSwap e uω) • spherePerpSwap e uω =
          ‖v - vStar‖ • (e - s • uω) := by
        have : inner ℝ (v - vStar) (spherePerpSwap e uω) =
            ‖v - vStar‖ * inner ℝ e (spherePerpSwap e uω) := by
          rw [← hin_eq]; field_simp [hzn.ne']
        rw [this, mul_smul, hs_swap_smul]
      rw [h1', smul_sub, ← hzv_eq]
      have h2' : ‖v - vStar‖ • (s • uω) = inner ℝ (v - vStar) uω • uω := by
        dsimp only [s]; rw [smul_smul, ← hin_eq uω]; congr 1; field_simp [hzn.ne']
      rw [h2']; abel
    dsimp only [g]
    split_ifs
    rw [hrt_swap, hv_swap, hvs_swap, hin_eq uω]
    have hphi_abs : φ |s| = φ s := by
      rcases le_or_gt 0 s with hs0 | hs0
      · rw [abs_of_nonneg hs0]
      · rw [abs_of_neg hs0, hφ_neg]
    dsimp only [s] at hphi_abs ⊢
    rw [hphi_abs]
  have hR_eq : (fun w ↦ (|inner ℝ e w| / √(1 - (inner ℝ e w) ^ 2)) ^ (d - 2) * g w) =
      fun w ↦ ‖v - vStar‖ ^ γ *
        starToGainProfile d φ (inner ℝ (v - vStar) w / ‖v - vStar‖) *
        Real.sqrt (standardMaxwellian d vStar) *
        Real.sqrt (standardMaxwellian d (elasticPostVelStar v vStar w)) *
        h (elasticPostVel v vStar w) := by
    ext w
    dsimp only [g, starToGainProfile]
    rw [hin_eq w]
    split_ifs <;> ring
  rw [integral_congr_ae haeL, (integral_spherePerpSwap_of_integrable hd he hg_meas).2, hR_eq]

end StarToGainReduction

end MeasureTheory
