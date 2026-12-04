module

public import PaperLib.AlgebraicGeometry.ProfiniteRigidityLattices.DiscreteLattice
public import PaperLib.Dynamics.Homogeneous.SanovTorusAction
public import PaperLib.Dynamics.Homogeneous.SanovZariskiDensity
public import PaperLib.Dynamics.Homogeneous.SmoothVolumeDensity
public import PaperLib.Meta.Megatheorem
public import TauCeti.Geometry.Manifold.Instances.AddCircle.Torus

import PaperLib.Dynamics.Homogeneous.CircleVolumeDensity
import PaperLib.Dynamics.Homogeneous.SlnProjectiveSharpness

/-!
# Zimmer's Conjecture Rigidity Pillar and Torus Volume-Form Benchmarks

This module establishes torus smooth volume-form benchmarks under standard Lean axioms, the
higher-rank $\mathrm{SL}_n(\mathbb{Z})$ torus diffeomorphism action sharpness theorem, and the
canonical Brown--Fisher--Hurtado Zimmer finiteness rigidity megatheorem together with its general,
volume-preserving, and critical-boundary $\mathrm{SL}_3(\mathbb{Z}) \curvearrowright
\mathbb{T}^2$ corollaries:

1. **Product torus smooth volume density and action sharpness** (under standard Lean axioms):
   `hasSmoothPositiveVolumeDensity_torus` and `torusSmoothVolumeForm` construct the canonical
   smooth ($C^1$) positive chart volume density ($\rho \equiv 1$) on $\mathbb{T}^n =
   (\mathbb{R}/\mathbb{Z})^n$; `slnTorusLatticeAction` bundles the $C^2$ diffeomorphism action
   of $\mathrm{SL}_n(\mathbb{Z})$ on $\mathbb{T}^n$; `not_finite_range_slnTorusLatticeAction`
   proves infinite image for $n \ge 2$ (witnessing sharpness of `zimmerVolumePreservingCutoff n
   = n`); and `exists_isOpenPosMeasure_not_hasSmoothPositiveVolumeDensity_addCircle` constructs an
   open-positive probability measure on $S^1$ with no smooth positive chart volume density.
2. **Brown--Fisher--Hurtado Zimmer finiteness pillar**:
   `brownFisherHurtado_zimmer_finiteness` states Zimmer's conjecture for cocompact lattices in
   $\mathrm{SL}_n(\mathbb{R})$ and finite-index subgroups of $\mathrm{SL}_n(\mathbb{Z})$
   ($n \ge 3$), accompanied by the general, volume-preserving, and critical-dimension
   $\mathrm{SL}_3(\mathbb{Z}) \curvearrowright \mathbb{T}^2$ `@[megatheorem_corollary]`
   theorems.

## Main definitions

* `PaperLib.Dynamics.Zimmer.torusSmoothVolumeForm`
* `PaperLib.Dynamics.Zimmer.slnTorusLatticeAction`

## Main results

* `PaperLib.Dynamics.Zimmer.hasSmoothPositiveVolumeDensity_torus`
* `PaperLib.Dynamics.Zimmer.toMeasure_torusSmoothVolumeForm`
* `PaperLib.Dynamics.Zimmer.toHom_slnTorusLatticeAction`
* `PaperLib.Dynamics.Zimmer.not_finite_range_slnTorusLatticeAction`
* `PaperLib.Dynamics.Zimmer.exists_isOpenPosMeasure_not_hasSmoothPositiveVolumeDensity_addCircle`
* `PaperLib.Dynamics.Zimmer.brownFisherHurtado_zimmer_finiteness`
* `PaperLib.Dynamics.Zimmer.brownFisherHurtado_zimmer_general_finiteness`
* `PaperLib.Dynamics.Zimmer.brownFisherHurtado_zimmer_volume_finiteness`
* `PaperLib.Dynamics.Zimmer.brownFisherHurtado_sl3z_torus2_volume_finite`

## References

* A. Brown, D. Fisher, and S. Hurtado, *Zimmer's conjecture: Subexponential growth, measure
  rigidity, and strong property (T)*, Ann. of Math. (2) 196 (2022), no. 3, 891--940,
  Theorem 1.1.
* A. Brown, D. Fisher, and S. Hurtado, *Zimmer's conjecture for actions of
  $\mathrm{SL}(m, \mathbb{Z})$*, Invent. Math. 221 (2020), no. 3, 1001--1060, Theorem 1.1.
-/

public section

open Filter Function Matrix MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold NNReal

namespace PaperLib.Dynamics.Zimmer

open PaperLib.Dynamics.BenoistQuint

private lemma measurableSet_inter_preimage_of_continuousOn {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {t : Set X} (ht : IsOpen t) {f : X → Y} (hf : ContinuousOn f t)
    {s : Set Y} (hs : MeasurableSet s) :
    MeasurableSet (t ∩ f ⁻¹' s) := by
  have hsub : MeasurableSet ((t.domRestrict f) ⁻¹' s) :=
    (continuousOn_iff_continuous_domRestrict.mp hf).measurable hs
  have himg := (MeasurableEmbedding.subtype_coe ht.measurableSet).measurableSet_image.mpr hsub
  have heq : ((↑) : t → X) '' ((t.domRestrict f) ⁻¹' s) = t ∩ f ⁻¹' s := by
    ext x
    constructor
    · rintro ⟨⟨x, hx⟩, hfx, rfl⟩; exact ⟨hx, hfx⟩
    · rintro ⟨hx, hfx⟩; exact ⟨⟨x, hx⟩, hfx, rfl⟩
  rwa [← heq]

private lemma volume_addCircle_preimage_inter_extChartAt_source
    (a : AddCircle (1 : ℝ)) {t : Set ℝ} (ht : MeasurableSet t) :
    (volume : Measure (AddCircle (1 : ℝ)))
        ((extChartAt 𝓘(ℝ) a).source ∩ (extChartAt 𝓘(ℝ) a) ⁻¹' t) =
      (volume : Measure ℝ) (t ∩ (extChartAt 𝓘(ℝ) a).target) := by
  let e₁ := extChartAt 𝓘(ℝ) a
  let A : Set ℝ := t ∩ e₁.target
  have hA_meas : MeasurableSet A := ht.inter (isOpen_extChartAt_target a).measurableSet
  have hcoe_eq : ∀ u ∈ e₁.target, (u : AddCircle (1 : ℝ)) = e₁.symm u := fun u hu ↦
    (AddCircle.extChartAt_symm_apply a hu).symm
  have hinj_target : Set.InjOn ((↑) : ℝ → AddCircle (1 : ℝ)) e₁.target := by
    intro u hu v hv huv
    rw [hcoe_eq u hu, hcoe_eq v hv] at huv
    have := congrArg e₁ huv
    rwa [e₁.right_inv hu, e₁.right_inv hv] at this
  let Ak : ℤ → Set ℝ := fun k ↦ A ∩ Set.Ioc (k : ℝ) ((k : ℝ) + 1)
  have hAk_meas : ∀ k : ℤ, MeasurableSet (Ak k) := fun k ↦
    hA_meas.inter measurableSet_Ioc
  have hAk_disj : Pairwise (Disjoint on Ak) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro u hu1 hu2
    have h1 : (k₁ : ℝ) < u ∧ u ≤ (k₁ : ℝ) + 1 := hu1.2
    have h2 : (k₂ : ℝ) < u ∧ u ≤ (k₂ : ℝ) + 1 := hu2.2
    have hlt1 : k₁ < k₂ + 1 := by exact_mod_cast (by linarith : (k₁ : ℝ) < (k₂ : ℝ) + 1)
    have hlt2 : k₂ < k₁ + 1 := by exact_mod_cast (by linarith : (k₂ : ℝ) < (k₁ : ℝ) + 1)
    omega
  have hA_union : A = ⋃ k : ℤ, Ak k := by
    ext u
    simp only [Set.mem_iUnion, Ak, Set.mem_inter_iff, Set.mem_Ioc]
    constructor
    · intro hu
      refine ⟨⌈u⌉ - 1, hu, ?_, ?_⟩
      · push_cast
        linarith [Int.ceil_lt_add_one u]
      · push_cast
        linarith [Int.le_ceil u]
    · rintro ⟨_, hu, _⟩; exact hu
  have hs_eq : e₁.source ∩ e₁ ⁻¹' t = ((↑) : ℝ → AddCircle (1 : ℝ)) '' A := by
    ext y
    constructor
    · rintro ⟨hy1, hy2⟩
      exact ⟨e₁ y, ⟨hy2, e₁.map_source hy1⟩, AddCircle.coe_extChartAt_apply a hy1⟩
    · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
      rw [hcoe_eq u hu2]
      refine ⟨e₁.map_target hu2, ?_⟩
      simpa [Set.mem_preimage, e₁.right_inv hu2] using hu1
  have hs_union : e₁.source ∩ e₁ ⁻¹' t =
      ⋃ k : ℤ, ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ak k := by
    rw [hs_eq, hA_union, Set.image_iUnion]
  have himg_disj :
      Pairwise (Disjoint on fun k : ℤ ↦ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ak k) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro y ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, huv⟩
    have heq : u₁ = u₂ := hinj_target hu₁.1.2 hu₂.1.2 huv.symm
    exact Set.disjoint_left.mp (hAk_disj hne) hu₁ (heq ▸ hu₂)
  have himg_meas : ∀ k : ℤ, MeasurableSet (((↑) : ℝ → AddCircle (1 : ℝ)) '' Ak k) := by
    intro k
    have hAk_sub : Ak k ⊆ e₁.target := fun u hu ↦ hu.1.2
    have himg_eq : ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ak k = e₁.source ∩ e₁ ⁻¹' Ak k := by
      ext y
      constructor
      · rintro ⟨u, hu, rfl⟩
        rw [hcoe_eq u (hAk_sub hu)]
        exact ⟨e₁.map_target (hAk_sub hu), by simpa [e₁.right_inv (hAk_sub hu)] using hu⟩
      · rintro ⟨hy1, hy2⟩
        exact ⟨e₁ y, hy2, AddCircle.coe_extChartAt_apply a hy1⟩
    rw [himg_eq]
    exact measurableSet_inter_preimage_of_continuousOn (isOpen_extChartAt_source a)
      (continuousOn_extChartAt a) (hAk_meas k)
  have himg_vol : ∀ k : ℤ,
      (volume : Measure (AddCircle (1 : ℝ))) (((↑) : ℝ → AddCircle (1 : ℝ)) '' Ak k) =
        (volume : Measure ℝ) (Ak k) := by
    intro k
    rw [AddCircle.add_projection_respects_measure (T := (1 : ℝ)) (k : ℝ) (himg_meas k)]
    congr 1
    ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨⟨v, hv, huv⟩, huIoc⟩
      have hvd : v ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1) := hv.2
      have hsub_zero : ((v - u : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        rw [AddCircle.coe_sub, huv, sub_self]
      rw [AddCircle.coe_eq_zero_iff] at hsub_zero
      obtain ⟨m, hm⟩ := hsub_zero
      rw [zsmul_one] at hm
      have hm0 : m = 0 := by
        have h1 : (-1 : ℤ) < m := by exact_mod_cast (by linarith [hvd.1, huIoc.2] : (-1 : ℝ) < m)
        have h2 : m < (1 : ℤ) := by exact_mod_cast (by linarith [hvd.2, huIoc.1] : (m : ℝ) < 1)
        omega
      have huv_eq : v = u := by rw [hm0, Int.cast_zero] at hm; linarith
      rwa [← huv_eq]
    · intro hu
      exact ⟨⟨u, hu, rfl⟩, hu.2⟩
  calc (volume : Measure (AddCircle (1 : ℝ))) (e₁.source ∩ e₁ ⁻¹' t)
      = (volume : Measure (AddCircle (1 : ℝ)))
          (⋃ k : ℤ, ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ak k) :=
        congrArg _ hs_union
    _ = ∑' k : ℤ, (volume : Measure (AddCircle (1 : ℝ)))
          (((↑) : ℝ → AddCircle (1 : ℝ)) '' Ak k) :=
        measure_iUnion himg_disj himg_meas
    _ = ∑' k : ℤ, (volume : Measure ℝ) (Ak k) := by simp_rw [himg_vol]
    _ = (volume : Measure ℝ) (⋃ k : ℤ, Ak k) := (measure_iUnion hAk_disj hAk_meas).symm
    _ = (volume : Measure ℝ) A := congrArg _ hA_union.symm

private lemma map_extChartAt_torus_restrict_volume (n : ℕ) (α : Fin n → AddCircle (1 : ℝ)) :
    Measure.map (extChartAt (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) α)
        ((volume : Measure (Fin n → AddCircle (1 : ℝ))).restrict
          (chartAt (ModelPi fun _ : Fin n ↦ ℝ) α).source) =
      (volume : Measure (Fin n → ℝ)).restrict
        (extChartAt (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) α).target := by
  let I := ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)
  let e := extChartAt I α
  let μ : Fin n → Measure ℝ := fun i ↦ (volume : Measure ℝ).restrict (extChartAt 𝓘(ℝ) (α i)).target
  have he_pi : e = PartialEquiv.pi (fun i ↦ extChartAt 𝓘(ℝ) (α i)) := TauCeti.extChartAt_pi α
  have he_apply : ∀ (y : Fin n → AddCircle (1 : ℝ)) (i : Fin n),
      e y i = extChartAt 𝓘(ℝ) (α i) (y i) := fun y i ↦ TauCeti.extChartAt_pi_apply α y i
  have he_src : e.source = (chartAt (ModelPi fun _ : Fin n ↦ ℝ) α).source :=
    extChartAt_source I α
  have he_src_pi : e.source = Set.univ.pi (fun i ↦ (extChartAt 𝓘(ℝ) (α i)).source) := by
    rw [he_pi, PartialEquiv.pi_source]
  have he_tgt_pi : e.target = Set.univ.pi (fun i ↦ (extChartAt 𝓘(ℝ) (α i)).target) := by
    rw [he_pi, PartialEquiv.pi_target]
  have hLHS : Measure.pi μ =
      Measure.map e ((volume : Measure (Fin n → AddCircle (1 : ℝ))).restrict e.source) := by
    refine Measure.pi_eq fun s hs ↦ ?_
    have hae : AEMeasurable e
        ((volume : Measure (Fin n → AddCircle (1 : ℝ))).restrict e.source) :=
      (continuousOn_extChartAt (I := I) α).aemeasurable
        (isOpen_extChartAt_source (I := I) α).measurableSet
    rw [Measure.map_apply_of_aemeasurable hae (MeasurableSet.univ_pi hs),
      Measure.restrict_apply' (isOpen_extChartAt_source (I := I) α).measurableSet]
    have hpre_eq : e ⁻¹' Set.univ.pi s ∩ e.source =
        Set.univ.pi (fun i ↦
          (extChartAt 𝓘(ℝ) (α i)).source ∩ (extChartAt 𝓘(ℝ) (α i)) ⁻¹' s i) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ_pi, he_src_pi]
      constructor
      · rintro ⟨hy1, hy2⟩ i
        refine ⟨hy2 i, ?_⟩
        rw [← he_apply y i]
        exact hy1 i
      · intro hy
        refine ⟨fun i ↦ ?_, fun i ↦ (hy i).1⟩
        rw [he_apply y i]
        exact (hy i).2
    rw [hpre_eq, volume_pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [volume_addCircle_preimage_inter_extChartAt_source (α i) (hs i),
      ← Measure.restrict_apply (hs i)]
  have hRHS : Measure.pi μ = (volume : Measure (Fin n → ℝ)).restrict e.target := by
    refine Measure.pi_eq fun s hs ↦ ?_
    have hinter : Set.univ.pi s ∩ e.target =
        Set.univ.pi (fun i ↦ s i ∩ (extChartAt 𝓘(ℝ) (α i)).target) := by
      rw [he_tgt_pi]
      ext u
      simp only [Set.mem_inter_iff, Set.mem_univ_pi]
      exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
    rw [Measure.restrict_apply (MeasurableSet.univ_pi hs), hinter, volume_pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Measure.restrict_apply (hs i)]
  rw [← he_src, ← hLHS, hRHS]

/-- Positive benchmark: the canonical Haar/Lebesgue probability measure `volume` on
$\mathbb{T}^n = (\mathbb{R}/\mathbb{Z})^n$ has a smooth ($C^1$) positive chart volume density
($\rho \equiv 1$) with respect to Lebesgue measure on $\mathbb{R}^n$. -/
theorem hasSmoothPositiveVolumeDensity_torus (n : ℕ) :
    HasSmoothPositiveVolumeDensity (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
      (volume : Measure (Fin n → ℝ)) (volume : Measure (Fin n → AddCircle (1 : ℝ))) := by
  rw [hasSmoothPositiveVolumeDensity_iff]
  intro α
  refine ⟨fun _ ↦ (1 : ℝ), contDiffOn_const, fun _ _ ↦ zero_lt_one, fun s hs hsub ↦ ?_⟩
  let I := ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)
  let e := extChartAt I α
  have he_src : e.source = (chartAt (ModelPi fun _ : Fin n ↦ ℝ) α).source :=
    extChartAt_source I α
  have hsub' : s ⊆ e.source := he_src ▸ hsub
  have hImg_eq : e '' s = e.target ∩ e.symm ⁻¹' s := by
    ext u
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨e.map_source (hsub' hy), ?_⟩
      rw [Set.mem_preimage, e.left_inv (hsub' hy)]
      exact hy
    · rintro ⟨hu1, hu2⟩
      exact ⟨e.symm u, hu2, e.right_inv hu1⟩
  have hImg_meas : MeasurableSet (e '' s) := by
    rw [hImg_eq]
    exact measurableSet_inter_preimage_of_continuousOn (isOpen_extChartAt_target (I := I) α)
      (continuousOn_extChartAt_symm (I := I) α) hs
  have hImg_sub : e '' s ⊆ e.target := by
    rw [hImg_eq]
    exact Set.inter_subset_left
  have hpre_eq : e ⁻¹' (e '' s) ∩ e.source = s := by
    ext y
    constructor
    · rintro ⟨⟨y', hy', hyy'⟩, hy⟩
      have heq := congrArg e.symm hyy'
      rw [e.left_inv (hsub' hy'), e.left_inv hy] at heq
      rwa [← heq]
    · intro hy
      exact ⟨⟨y, hy, rfl⟩, hsub' hy⟩
  have hae : AEMeasurable e
      ((volume : Measure (Fin n → AddCircle (1 : ℝ))).restrict e.source) :=
    (continuousOn_extChartAt (I := I) α).aemeasurable
      (isOpen_extChartAt_source (I := I) α).measurableSet
  have hmap_lhs :
      (Measure.map e ((volume : Measure (Fin n → AddCircle (1 : ℝ))).restrict e.source))
          (e '' s) =
        (volume : Measure (Fin n → AddCircle (1 : ℝ))) s := by
    rw [Measure.map_apply_of_aemeasurable hae hImg_meas,
      Measure.restrict_apply' (isOpen_extChartAt_source (I := I) α).measurableSet, hpre_eq]
  have hmap_rhs : ((volume : Measure (Fin n → ℝ)).restrict e.target) (e '' s) =
      (volume : Measure (Fin n → ℝ)) (e '' s) := by
    rw [Measure.restrict_apply hImg_meas, Set.inter_eq_left.mpr hImg_sub]
  have hmap := congrArg (fun m : Measure (Fin n → ℝ) ↦ m (e '' s))
    (map_extChartAt_torus_restrict_volume n α)
  change (Measure.map e ((volume : Measure (Fin n → AddCircle (1 : ℝ))).restrict
      (chartAt (ModelPi fun _ : Fin n ↦ ℝ) α).source)) (e '' s) =
    ((volume : Measure (Fin n → ℝ)).restrict e.target) (e '' s) at hmap
  rw [← he_src, hmap_lhs, hmap_rhs] at hmap
  rw [hmap]
  simp only [ENNReal.ofReal_one, setLIntegral_const, one_mul]
  rfl

/-- Canonical smooth positive volume form on $\mathbb{T}^n = (\mathbb{R}/\mathbb{Z})^n$ induced by
normalized Haar/Lebesgue measure `volume`. -/
noncomputable def torusSmoothVolumeForm (n : ℕ) :
    SmoothVolumeForm (Fin n → AddCircle (1 : ℝ)) (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
      (volume : Measure (Fin n → ℝ)) where
  toMeasure := (volume : Measure (Fin n → AddCircle (1 : ℝ)))
  hasSmoothPositiveVolumeDensity := hasSmoothPositiveVolumeDensity_torus n

/-- Underlying Borel measure of `torusSmoothVolumeForm`. -/
@[simp]
theorem toMeasure_torusSmoothVolumeForm (n : ℕ) :
    (torusSmoothVolumeForm n).toMeasure = (volume : Measure (Fin n → AddCircle (1 : ℝ))) := by
  rfl

/-- Canonical bundled $C^2$ action of $\mathrm{SL}_n(\mathbb{Z})$ on the $n$-torus
$\mathbb{T}^n = (\mathbb{R}/\mathbb{Z})^n$. -/
noncomputable def slnTorusLatticeAction (n : ℕ) :
    HigherRankLatticeAction (SpecialLinearGroup (Fin n) ℤ) (Fin n → AddCircle (1 : ℝ))
      (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) where
  toHom := slnTorusHom n
  contMDiff_apply γ := by
    have hfun : ⇑(slnTorusHom n γ) =
        fun x : Fin n → AddCircle (1 : ℝ) ↦ Matrix.SpecialLinearGroup.toGL γ • x := by
      ext x i
      rw [slnTorusHom_apply, slnTorus_smul_apply, AddCircle.generalLinearGroup_smul_apply]
      rfl
    rw [hfun]
    exact contMDiff_const_smul (Matrix.SpecialLinearGroup.toGL γ)
  contMDiff_symm γ := by
    have hfun : ⇑(slnTorusHom n γ).symm =
        fun x : Fin n → AddCircle (1 : ℝ) ↦ Matrix.SpecialLinearGroup.toGL (γ⁻¹) • x := by
      ext x i
      rw [← Equiv.Perm.inv_def, ← map_inv, slnTorusHom_apply, slnTorus_smul_apply,
        AddCircle.generalLinearGroup_smul_apply]
      rfl
    rw [hfun]
    exact contMDiff_const_smul (Matrix.SpecialLinearGroup.toGL (γ⁻¹))

/-- Group homomorphism underlying `slnTorusLatticeAction`. -/
@[simp]
theorem toHom_slnTorusLatticeAction (n : ℕ) :
    (slnTorusLatticeAction n).toHom = slnTorusHom n := by
  rfl

/-- **Critical-dimension sharpness of the Zimmer volume-preserving cutoff**: for every $n \ge 2$,
the canonical volume-preserving $C^2$ action of $\mathrm{SL}_n(\mathbb{Z})$ on $\mathbb{T}^n$ has
infinite image, showing that $\dim M < n$ cannot be relaxed to $\dim M \le n$. -/
theorem not_finite_range_slnTorusLatticeAction {n : ℕ} (hn : 2 ≤ n) :
    ¬ (Set.range (slnTorusLatticeAction n).toHom).Finite := by
  have _ : Infinite (SpecialLinearGroup (Fin n) ℤ ⧸ slnProjectiveKernel n) :=
    infinite_quotient_slnProjectiveKernel hn
  have _ : Infinite (SpecialLinearGroup (Fin n) ℤ) :=
    Infinite.of_surjective
      (QuotientGroup.mk :
        SpecialLinearGroup (Fin n) ℤ → SpecialLinearGroup (Fin n) ℤ ⧸ slnProjectiveKernel n)
      QuotientGroup.mk_surjective
  rw [toHom_slnTorusLatticeAction]
  exact Set.infinite_range_of_injective (slnTorusHom_injective n)

/-- **Strictness of smooth positive volume densities over open-positive probability measures**: on
$S^1 = \mathbb{R}/\mathbb{Z}$, the convex mixture $\frac{1}{2}\delta_0 + \frac{1}{2}\mathrm{vol}$
is an open-positive Borel probability measure that does not admit a smooth positive chart volume
density. -/
theorem exists_isOpenPosMeasure_not_hasSmoothPositiveVolumeDensity_addCircle :
    ∃ vol : Measure (AddCircle (1 : ℝ)),
      IsProbabilityMeasure vol ∧ vol.IsOpenPosMeasure ∧
        ¬ HasSmoothPositiveVolumeDensity 𝓘(ℝ) (volume : Measure ℝ) vol := by
  let vol : Measure (AddCircle (1 : ℝ)) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • (volume : Measure (AddCircle (1 : ℝ)))
  have hvol_univ : (volume : Measure (AddCircle (1 : ℝ))) Set.univ = 1 := by
    rw [AddCircle.add_projection_respects_measure (T := (1 : ℝ)) (0 : ℝ) MeasurableSet.univ]
    simp
  have hprob : IsProbabilityMeasure vol := by
    refine ⟨?_⟩
    simp [vol, hvol_univ, ENNReal.inv_two_add_inv_two]
  have hopen : vol.IsOpenPosMeasure := by
    have hhaar_open : (volume : Measure (AddCircle (1 : ℝ))).IsOpenPosMeasure :=
      hasSmoothPositiveVolumeDensity_addCircle.isOpenPosMeasure
    refine ⟨fun U hU hne ↦ ?_⟩
    have hpos : (volume : Measure (AddCircle (1 : ℝ))) U ≠ 0 :=
      hhaar_open.open_pos U hU hne
    have hge : (2⁻¹ : ℝ≥0∞) * (volume : Measure (AddCircle (1 : ℝ))) U ≤ vol U := by
      simp [vol, smul_eq_mul]
    have hmul_ne : (2⁻¹ : ℝ≥0∞) * (volume : Measure (AddCircle (1 : ℝ))) U ≠ 0 :=
      mul_ne_zero (ENNReal.inv_ne_zero.mpr (by norm_num)) hpos
    exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hmul_ne) hge)
  have hnot : ¬ HasSmoothPositiveVolumeDensity 𝓘(ℝ) (volume : Measure ℝ) vol := by
    intro h
    have h0 :=
      h.measure_singleton_eq_zero (by simp : 1 ≤ Module.finrank ℝ ℝ) (0 : AddCircle (1 : ℝ))
    have hge : (2⁻¹ : ℝ≥0∞) ≤ vol ({0} : Set (AddCircle (1 : ℝ))) := by
      simp [vol, smul_eq_mul]
    rw [h0] at hge
    norm_num at hge
  exact ⟨vol, hprob, hopen, hnot⟩

/-- **Brown--Fisher--Hurtado Zimmer Finiteness Theorem** (for cocompact higher-rank lattices in
$\mathrm{SL}_n(\mathbb{R})$ and finite-index subgroups of $\mathrm{SL}_n(\mathbb{Z})$, $n \ge 3$):
any $C^2$ action on a compact boundaryless manifold $M$ of dimension $< n - 1$, and any $C^2$
action preserving a smooth positive Borel probability volume form on a compact boundaryless manifold
$M$ of dimension $< n$, has finite image in $\mathrm{Diff}^2(M)$.

* A. Brown, D. Fisher, and S. Hurtado, *Zimmer's conjecture: Subexponential growth, measure
  rigidity, and strong property (T)*, Ann. of Math. (2) 196 (2022), no. 3, 891–940, Theorem 1.1;
* A. Brown, D. Fisher, and S. Hurtado,
  *Zimmer's conjecture for actions of $\mathrm{SL}(m, \mathbb{Z})$*,
  Invent. Math. 221 (2020), no. 3, 1001–1060, Theorem 1.1. -/
megatheorem brownFisherHurtado_zimmer_finiteness.{uE, uH, uM} {n : ℕ} (hn : 3 ≤ n)
    (Γ : Subgroup (SpecialLinearGroup (Fin n) ℝ))
    (hΓ : Γ.IsCocompactLattice ∨
      ∃ Δ : Subgroup (SpecialLinearGroup (Fin n) ℤ),
        Δ.FiniteIndex ∧ Γ = Δ.map (slzToSLR n))
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type uH} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type uM} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [Nonempty M] [ChartedSpace H M] [IsManifold I 2 M]
    (act : HigherRankLatticeAction Γ M I) :
    (Module.finrank ℝ E < zimmerGeneralCutoff n → (Set.range act.toHom).Finite) ∧
    (∀ [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
      (μE : Measure E) [μE.IsAddHaarMeasure]
      (vol : SmoothVolumeForm M I μE) [IsProbabilityMeasure vol.toMeasure],
      (∀ γ : Γ, Measure.map (act.toHom γ) vol.toMeasure = vol.toMeasure) →
      Module.finrank ℝ E < zimmerVolumePreservingCutoff n →
      (Set.range act.toHom).Finite)

/-- General-action Zimmer finiteness corollary: for $n \ge 3$, every $C^2$ action of a cocompact
lattice in $\mathrm{SL}_n(\mathbb{R})$ or finite-index subgroup of $\mathrm{SL}_n(\mathbb{Z})$ on
a compact boundaryless manifold $M$ with $\dim M < n - 1$ has finite image. -/
@[megatheorem_corollary]
theorem brownFisherHurtado_zimmer_general_finiteness.{uE, uH, uM} {n : ℕ} (hn : 3 ≤ n)
    {Γ : Subgroup (SpecialLinearGroup (Fin n) ℝ)}
    (hΓ : Γ.IsCocompactLattice ∨
      ∃ Δ : Subgroup (SpecialLinearGroup (Fin n) ℤ),
        Δ.FiniteIndex ∧ Γ = Δ.map (slzToSLR n))
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type uM} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [Nonempty M] [ChartedSpace H M] [IsManifold I 2 M]
    (act : HigherRankLatticeAction Γ M I)
    (hdim : Module.finrank ℝ E < zimmerGeneralCutoff n) :
    (Set.range act.toHom).Finite :=
  (brownFisherHurtado_zimmer_finiteness hn Γ hΓ I act).1 hdim

/-- Volume-preserving Zimmer finiteness corollary: for $n \ge 3$, every $C^2$ action of a cocompact
lattice in $\mathrm{SL}_n(\mathbb{R})$ or finite-index subgroup of $\mathrm{SL}_n(\mathbb{Z})$ on
a compact boundaryless manifold $M$ preserving a smooth positive Borel probability volume form with
$\dim M < n$ has finite image. -/
@[megatheorem_corollary]
theorem brownFisherHurtado_zimmer_volume_finiteness.{uE, uH, uM} {n : ℕ} (hn : 3 ≤ n)
    {Γ : Subgroup (SpecialLinearGroup (Fin n) ℝ)}
    (hΓ : Γ.IsCocompactLattice ∨
      ∃ Δ : Subgroup (SpecialLinearGroup (Fin n) ℤ),
        Δ.FiniteIndex ∧ Γ = Δ.map (slzToSLR n))
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type uM} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [Nonempty M] [ChartedSpace H M] [IsManifold I 2 M]
    [MeasurableSpace M] [BorelSpace M]
    {μE : Measure E} [μE.IsAddHaarMeasure]
    (vol : SmoothVolumeForm M I μE) [IsProbabilityMeasure vol.toMeasure]
    (act : HigherRankLatticeAction Γ M I)
    (hpres : ∀ γ : Γ, Measure.map (act.toHom γ) vol.toMeasure = vol.toMeasure)
    (hdim : Module.finrank ℝ E < zimmerVolumePreservingCutoff n) :
    (Set.range act.toHom).Finite :=
  (brownFisherHurtado_zimmer_finiteness hn Γ hΓ I act).2 μE vol hpres hdim

/-- Critical boundary Zimmer rigidity on $\mathbb{T}^2$: every $C^2$ action of a finite-index
subgroup $\Delta \le \mathrm{SL}_3(\mathbb{Z})$ on $\mathbb{T}^2 = (\mathbb{R}/\mathbb{Z})^2$
preserving the canonical smooth volume form `torusSmoothVolumeForm 2` has finite image. -/
@[megatheorem_corollary]
theorem brownFisherHurtado_sl3z_torus2_volume_finite
    (Δ : Subgroup (SpecialLinearGroup (Fin 3) ℤ)) [Δ.FiniteIndex]
    (act : HigherRankLatticeAction Δ (Fin 2 → AddCircle (1 : ℝ))
      (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)))
    (hpres : ∀ δ : Δ,
      Measure.map (act.toHom δ) (torusSmoothVolumeForm 2).toMeasure =
        (torusSmoothVolumeForm 2).toMeasure) :
    (Set.range act.toHom).Finite := by
  let Γ : Subgroup (SpecialLinearGroup (Fin 3) ℝ) := Δ.map (slzToSLR 3)
  have hinj : Function.Injective (slzToSLR 3) := fun a b h ↦ by
    refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
    have hij : ((a.1 i j : ℤ) : ℝ) = ((b.1 i j : ℤ) : ℝ) := by
      simpa [slzToSLR_apply] using congrFun (congrFun (congrArg Subtype.val h) i) j
    exact Int.cast_injective hij
  let eΔ : Δ ≃* Γ := Subgroup.equivMapOfInjective Δ (slzToSLR 3) hinj
  let actΓ : HigherRankLatticeAction Γ (Fin 2 → AddCircle (1 : ℝ))
      (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) :=
    { toHom := act.toHom.comp eΔ.symm.toMonoidHom
      contMDiff_apply := fun γ ↦ act.contMDiff_apply (eΔ.symm γ)
      contMDiff_symm := fun γ ↦ act.contMDiff_symm (eΔ.symm γ) }
  have hprob1 : IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) := by
    refine ⟨?_⟩
    rw [AddCircle.add_projection_respects_measure (T := (1 : ℝ)) (0 : ℝ) MeasurableSet.univ]
    simp
  have hprob : IsProbabilityMeasure (torusSmoothVolumeForm 2).toMeasure := by
    rw [toMeasure_torusSmoothVolumeForm, volume_pi]
    infer_instance
  have hdim : Module.finrank ℝ (Fin 2 → ℝ) < zimmerVolumePreservingCutoff 3 := by
    rw [Module.finrank_fin_fun]
    decide
  have hfinΓ : (Set.range actΓ.toHom).Finite :=
    brownFisherHurtado_zimmer_volume_finiteness (n := 3) (by decide)
      (Or.inr ⟨Δ, inferInstance, rfl⟩) (torusSmoothVolumeForm 2) actΓ
      (fun γ ↦ hpres (eΔ.symm γ)) hdim
  have hrng : Set.range act.toHom = Set.range actΓ.toHom := by
    ext f
    constructor
    · rintro ⟨δ, rfl⟩
      refine ⟨eΔ δ, ?_⟩
      simp [actΓ]
    · rintro ⟨γ, rfl⟩
      exact ⟨eΔ.symm γ, rfl⟩
  rwa [hrng]

/- Non-degenerate joint-hypothesis witness under standard Lean axioms on $n = 3$,
$\Delta = \mathrm{SL}_3(\mathbb{Z})$ (finite index),
$\Gamma = \Delta.\mathrm{map}(\mathrm{slzToSLR}\ 3)$, and the compact boundaryless 2-torus
$\mathbb{T}^2 = (\mathbb{R}/\mathbb{Z})^2$ equipped with `torusSmoothVolumeForm 2`. -/
example :
    ∃ (Δ : Subgroup (SpecialLinearGroup (Fin 3) ℤ))
      (_ : Δ.FiniteIndex)
      (Γ : Subgroup (SpecialLinearGroup (Fin 3) ℝ))
      (_ : Γ = Δ.map (slzToSLR 3))
      (act : HigherRankLatticeAction Γ (Fin 2 → AddCircle (1 : ℝ))
        (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)))
      (vol : SmoothVolumeForm (Fin 2 → AddCircle (1 : ℝ))
        (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (volume : Measure (Fin 2 → ℝ))),
      IsProbabilityMeasure vol.toMeasure ∧
      Module.finrank ℝ (Fin 2 → ℝ) < zimmerVolumePreservingCutoff 3 ∧
      (∀ γ : Γ, Measure.map (act.toHom γ) vol.toMeasure = vol.toMeasure) := by
  let Δ : Subgroup (SpecialLinearGroup (Fin 3) ℤ) := ⊤
  let Γ : Subgroup (SpecialLinearGroup (Fin 3) ℝ) := Δ.map (slzToSLR 3)
  let act : HigherRankLatticeAction Γ (Fin 2 → AddCircle (1 : ℝ))
      (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) :=
    { toHom := 1
      contMDiff_apply := fun _ ↦ contMDiff_id
      contMDiff_symm := fun _ ↦ contMDiff_id }
  have hprob1 : IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) := by
    refine ⟨?_⟩
    rw [AddCircle.add_projection_respects_measure (T := (1 : ℝ)) (0 : ℝ) MeasurableSet.univ]
    simp
  have hprob : IsProbabilityMeasure (torusSmoothVolumeForm 2).toMeasure := by
    rw [toMeasure_torusSmoothVolumeForm, volume_pi]
    infer_instance
  refine ⟨Δ, inferInstance, Γ, rfl, act, torusSmoothVolumeForm 2, hprob,
    by rw [Module.finrank_fin_fun]; decide, fun _ ↦ by simp [act]⟩

end PaperLib.Dynamics.Zimmer
