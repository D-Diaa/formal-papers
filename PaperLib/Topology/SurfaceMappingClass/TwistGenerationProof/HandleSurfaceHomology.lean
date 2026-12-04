module

public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.HandleSurfaceBridge
public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.HandleSurfaceDescent

import PaperLib.Topology.Surface.EulerGenus
import PaperLib.Topology.SurfaceMappingClass.DnbSurfaceClassification
import TauCeti.Algebra.Category.ModuleCat.Colimits
import TauCeti.Algebra.Category.ModuleCat.Finrank
import TauCeti.AlgebraicTopology.Singular.Additivity
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Compact
import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Finrank
import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Reduced
import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
import TauCeti.Topology.Compactification.OnePoint.Nhds

/-!
# Singular Homology, Genus, and Hyperbolic Homeomorphism of `HandleSurface g`

Computes the first rational Betti number and homological surface genus of `HandleSurface g`, and
deduces that `HandleSurface g` is homeomorphic to `HyperbolicSurface g hg` whenever `2 ≤ g`:

- `TopologicalSpace.finrank_singularHomology_handleSurface_one`:
  `Module.finrank ℚ H₁(HandleSurface g; ℚ) = 2 * g`.
- `TopologicalSpace.surfaceGenus_handleSurface`:
  `TauCeti.surfaceGenus (HandleSurface g) = g`.
- `TopologicalSpace.exists_hyperbolicSurface_homeomorph_handleSurface`:
  `2 ≤ g → Nonempty (HandleSurface g ≃ₜ HyperbolicSurface g hg)`.
-/

public section

noncomputable section

open CategoryTheory Limits Module AlgebraicTopology Set Topology Complex
open scoped OnePoint DirectSum unitInterval

namespace TopologicalSpace

section HomologyHelpers

private abbrev QMod : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ

private abbrev SingH (n : ℕ) (Y : Type) [TopologicalSpace Y] : ModuleCat.{0} ℚ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj QMod).obj (TopCat.of Y)

private lemma finite_of_isZero_mod {M : ModuleCat.{0} ℚ} (hM : IsZero M) : Module.Finite ℚ M :=
  ⟨⟨∅, Submodule.eq_top_iff'.mpr fun x ↦ by
    rw [(ModuleCat.subsingleton_of_isZero hM).elim x 0]; exact zero_mem _⟩⟩

private lemma finrank_singularHomology_zero_of_pathConnected (Y : Type) [TopologicalSpace Y]
    [PathConnectedSpace Y] :
    Module.Finite ℚ (SingH 0 Y) ∧ Module.finrank ℚ (SingH 0 Y) = 1 := by
  have hpi : Unique (ZerothHomotopy (TopCat.of Y)) :=
    { default := ZerothHomotopy.mk (Nonempty.some inferInstance)
      uniq := fun c ↦ by
        obtain ⟨y, hy⟩ := Quotient.exists_rep c
        rw [← hy]
        exact Quotient.sound (PathConnectedSpace.joined y _) }
  let iso : SingH 0 Y ≅ QMod :=
    (TopCat.of Y).singularHomology₀Iso QMod ≪≫
      Limits.coproductUniqueIso (fun _ : ZerothHomotopy (TopCat.of Y) ↦ QMod)
  let leq := iso.toLinearEquiv
  exact ⟨Module.Finite.equiv leq.symm, leq.finrank_eq.trans (Module.finrank_self ℚ)⟩

private lemma homology_circle_summary (n : ℕ) :
    Module.Finite ℚ (SingH n Circle) ∧
      (n = 0 → Module.finrank ℚ (SingH n Circle) = 1) ∧
      (n = 1 → Module.finrank ℚ (SingH n Circle) = 1) ∧
      (2 ≤ n → IsZero (SingH n Circle)) := by
  let e : ContinuousMap.HomotopyEquiv Circle (TopCat.sphere.{0} 1) :=
    TauCeti.circleHomeomorphTopCatSphereOne.toHomotopyEquiv
  by_cases h0 : n = 0
  · subst h0
    let leq := (e.singularHomologyIso QMod 0).symm.toLinearEquiv
    have hfin := ModuleCat.finrank_singularHomology_sphere QMod 1 0
    have : Module.Free ℚ (SingH 0 (TopCat.sphere.{0} 1)) := inferInstance
    have hpos : 0 < Module.finrank ℚ (SingH 0 (TopCat.sphere.{0} 1)) := by
      rw [hfin]; simp [Module.finrank_self]
    have : Module.Finite ℚ (SingH 0 (TopCat.sphere.{0} 1)) := Module.finite_of_finrank_pos hpos
    exact ⟨Module.Finite.equiv leq,
      fun _ ↦ (leq.finrank_eq.symm.trans hfin).trans (by simp),
      fun h ↦ absurd h (by omega), fun h ↦ absurd h (by omega)⟩
  · by_cases h1 : n = 1
    · subst h1
      let leq := (e.singularHomologyIso QMod 1).symm.toLinearEquiv
      have hfin := ModuleCat.finrank_singularHomology_sphere QMod 1 1
      have : Module.Free ℚ (SingH 1 (TopCat.sphere.{0} 1)) := inferInstance
      have hpos : 0 < Module.finrank ℚ (SingH 1 (TopCat.sphere.{0} 1)) := by
        rw [hfin]; simp [Module.finrank_self]
      have : Module.Finite ℚ (SingH 1 (TopCat.sphere.{0} 1)) := Module.finite_of_finrank_pos hpos
      exact ⟨Module.Finite.equiv leq, fun h ↦ absurd h (by omega),
        fun _ ↦ (leq.finrank_eq.symm.trans hfin).trans (by simp), fun h ↦ absurd h (by omega)⟩
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      have hzS : IsZero (SingH (k + 2) (TopCat.sphere.{0} 1)) :=
        TauCeti.isZero_singularHomologyFunctor_topCatSphere_of_ne QMod (n := 1) (q := k + 1)
          (by omega)
      have hzC : IsZero (SingH (k + 2) Circle) := hzS.of_iso (e.singularHomologyIso QMod (k + 2))
      exact ⟨finite_of_isZero_mod hzC, fun h ↦ absurd h (by omega),
        fun h ↦ absurd h (by omega), fun _ ↦ hzC⟩

private def annulusTargetHomotopyEquivCircle (a b : ℝ) (hab : a < b) :
    ContinuousMap.HomotopyEquiv (Circle × Set.Ioo a b) Circle :=
  { toFun := ContinuousMap.fst
    invFun := ⟨fun u ↦ (u, ⟨(a + b) / 2, by linarith, by linarith⟩),
      continuous_id.prodMk continuous_const⟩
    left_inv := ⟨{
      toFun := fun p ↦ (p.2.1, ⟨(p.1 : ℝ) * p.2.2.1 + (1 - (p.1 : ℝ)) * ((a + b) / 2),
        ⟨by
          by_cases ht : (p.1 : ℝ) = 0
          · simp [ht]; linarith [hab]
          · have htpos : 0 < (p.1 : ℝ) := lt_of_le_of_ne p.1.2.1 (Ne.symm ht)
            nlinarith [p.1.2.2, p.2.2.2.1, hab],
         by
          by_cases ht : (p.1 : ℝ) = 0
          · simp [ht]; linarith [hab]
          · have htpos : 0 < (p.1 : ℝ) := lt_of_le_of_ne p.1.2.1 (Ne.symm ht)
            nlinarith [p.1.2.2, p.2.2.2.2, hab]⟩⟩)
      continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
        (Continuous.subtype_mk (by fun_prop) _)
      map_zero_left := fun p ↦ Prod.ext rfl (Subtype.ext (by dsimp; ring))
      map_one_left := fun p ↦ Prod.ext rfl (Subtype.ext (by dsimp; ring)) }⟩
    right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }

private def finProdHomeomorphSigma (m : ℕ) (Y : Type) [TopologicalSpace Y] :
    (Fin m × Y) ≃ₜ Sigma (fun _ : Fin m ↦ Y) where
  toEquiv := (Equiv.sigmaEquivProd (Fin m) Y).symm
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    rintro ⟨i, y⟩
    have hev : (fun p : Fin m × Y ↦ (⟨p.1, p.2⟩ : Sigma (fun _ : Fin m ↦ Y))) =ᶠ[𝓝 (i, y)]
        fun p ↦ ⟨i, p.2⟩ :=
      Filter.eventually_of_mem
        (((isOpen_discrete ({i} : Set (Fin m))).prod isOpen_univ).mem_nhds ⟨rfl, trivial⟩)
        fun p hp ↦ by dsimp only; rw [hp.1]
    exact (continuous_sigmaMk.comp continuous_snd).continuousAt.congr hev.symm
  continuous_invFun := continuous_sigma_iff.mpr fun _ ↦ continuous_const.prodMk continuous_id

private lemma homology_fin_prod_circle (m n : ℕ) :
    Module.Finite ℚ (SingH n (Fin m × Circle)) ∧
      (n = 0 → Module.finrank ℚ (SingH n (Fin m × Circle)) = m) ∧
      (n = 1 → Module.finrank ℚ (SingH n (Fin m × Circle)) = m) ∧
      (2 ≤ n → IsZero (SingH n (Fin m × Circle))) := by
  let X : Fin m → TopCat.{0} := fun _ ↦ TopCat.of Circle
  let hc : IsColimit (Cofan.mk (SingH n (Sigma (fun _ : Fin m ↦ Circle)))
      (fun i ↦ ((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj QMod).map
        (TopCat.sigmaι X i))) :=
    TauCeti.isColimitCofanSingularHomology X (ModuleCat.{0} ℚ) QMod n
  let hc2 := ModuleCat.coproductCoconeIsColimit (fun _ : Fin m ↦ SingH n Circle)
  let isoSigma := hc.coconePointUniqueUpToIso hc2
  let isoProd : SingH n (Fin m × Circle) ≅ SingH n (Sigma (fun _ : Fin m ↦ Circle)) :=
    (finProdHomeomorphSigma m Circle).toHomotopyEquiv.singularHomologyIso QMod n
  let leq : SingH n (Fin m × Circle) ≃ₗ[ℚ] (Fin m → SingH n Circle) :=
    (isoProd ≪≫ isoSigma).toLinearEquiv.trans
      (DirectSum.linearEquivFunOnFintype ℚ (Fin m) fun _ ↦ SingH n Circle)
  obtain ⟨hfinC, h0C, h1C, h2C⟩ := homology_circle_summary n
  refine ⟨Module.Finite.equiv leq.symm, ?_, ?_, ?_⟩
  · rintro rfl
    rw [leq.finrank_eq, Module.finrank_pi_fintype, h0C rfl]
    simp
  · rintro rfl
    rw [leq.finrank_eq, Module.finrank_pi_fintype, h1C rfl]
    simp
  · intro hn
    have : ∀ _ : Fin m, Subsingleton (SingH n Circle) :=
      fun _ ↦ ModuleCat.subsingleton_of_isZero (h2C hn)
    have : Subsingleton (Fin m → SingH n Circle) := inferInstance
    have : Subsingleton (SingH n (Fin m × Circle)) := leq.injective.subsingleton
    exact ModuleCat.isZero_of_subsingleton _

private lemma finrank_add_of_mayerVietoris_exact_one {X : Type} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    [PathConnectedSpace ↥(U ∩ V)]
    (hV1 : IsZero (SingH 1 V)) (hX2 : IsZero (SingH 2 X))
    [Module.Finite ℚ (SingH 1 ↥(U ∩ V))] [Module.Finite ℚ (SingH 1 X)] :
    Module.Finite ℚ (SingH 1 U) ∧
      Module.finrank ℚ (SingH 1 U) =
        Module.finrank ℚ (SingH 1 ↥(U ∩ V)) + Module.finrank ℚ (SingH 1 X) := by
  have hδ2 : TopCat.mayerVietorisδ (X := TopCat.of X) QMod hU hV hUV 2 1 = 0 :=
    hX2.eq_of_src _ _
  have hδ1 : TopCat.mayerVietorisδ (X := TopCat.of X) QMod hU hV hUV 1 0 = 0 := by
    rw [← TopCat.reducedMayerVietorisδ_comp_ι (X := TopCat.of X) QMod hU hV hUV 0]
    have h0 : TopCat.reducedMayerVietorisδ (X := TopCat.of X) QMod hU hV hUV 0 = 0 :=
      (TauCeti.isZero_reducedSingularHomologyFunctor_zero QMod (TopCat.of ↥(U ∩ V))).eq_of_tgt _ 0
    rw [h0, Limits.zero_comp]; rfl
  let fTo := SSet.mayerVietorisToBiprod QMod
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := V)))))
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U)))))
    1
  let fFrom := SSet.mayerVietorisFromBiprod QMod
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V)))
    1
  have hex1 := TopCat.mayerVietoris_exact₁ (X := TopCat.of X) QMod hU hV hUV 2 1
  have hex2 := TopCat.mayerVietoris_exact₂ (X := TopCat.of X) QMod hU hV hUV 1
  have hex3 := TopCat.mayerVietoris_exact₃ (X := TopCat.of X) QMod hU hV hUV 1 0
  have hinj_to : Function.Injective fTo.hom := by
    rw [← LinearMap.ker_eq_bot]
    have hrange : LinearMap.range
        (TopCat.mayerVietorisδ (X := TopCat.of X) QMod hU hV hUV 2 1).hom = ⊥ := by
      rw [hδ2]; exact LinearMap.range_zero
    exact hex1.moduleCat_range_eq_ker.symm.trans hrange
  have hsurj_from : Function.Surjective fFrom.hom := by
    rw [← LinearMap.range_eq_top]
    have hker : LinearMap.ker
        (TopCat.mayerVietorisδ (X := TopCat.of X) QMod hU hV hUV 1 0).hom = ⊤ := by
      rw [hδ1]; exact LinearMap.ker_zero
    exact hex3.moduleCat_range_eq_ker.trans hker
  have hV_sub : Subsingleton (SingH 1 V) := ModuleCat.subsingleton_of_isZero hV1
  let eBip : ↥(SingH 1 U ⊞ SingH 1 V : ModuleCat.{0} ℚ) ≃ₗ[ℚ] ↥(SingH 1 U) :=
    (ModuleCat.biprodIsoProd (SingH 1 U) (SingH 1 V)).toLinearEquiv.trans
      { toFun := Prod.fst
        invFun := fun x ↦ (x, 0)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun p ↦ Prod.ext rfl (hV_sub.elim 0 p.2)
        right_inv := fun _ ↦ rfl }
  let g₁ : ↥(SingH 1 ↥(U ∩ V)) →ₗ[ℚ] ↥(SingH 1 U) := eBip.toLinearMap.comp fTo.hom
  let g₂ : ↥(SingH 1 U) →ₗ[ℚ] ↥(SingH 1 X) := fFrom.hom.comp eBip.symm.toLinearMap
  have hg₁_inj : Function.Injective g₁ := eBip.injective.comp hinj_to
  have hg₂_surj : Function.Surjective g₂ := hsurj_from.comp eBip.symm.surjective
  have hker_eq : LinearMap.ker g₂ = LinearMap.range g₁ := by
    ext x; constructor
    · intro hx
      have hmx : eBip.symm x ∈ LinearMap.ker fFrom.hom := hx
      rw [← hex2.moduleCat_range_eq_ker] at hmx
      obtain ⟨y, hy⟩ := hmx
      exact ⟨y, congrArg eBip hy |>.trans (eBip.apply_symm_apply x)⟩
    · rintro ⟨y, rfl⟩
      have hmem : fTo.hom y ∈ LinearMap.range fTo.hom := ⟨y, rfl⟩
      rw [hex2.moduleCat_range_eq_ker] at hmem
      have hy : eBip.symm (eBip (fTo.hom y)) = fTo.hom y := eBip.symm_apply_apply (fTo.hom y)
      change fFrom.hom (eBip.symm (eBip (fTo.hom y))) = 0
      rw [hy]
      exact hmem
  have hU_fin : Module.Finite ℚ (SingH 1 U) := by
    have : Module.Finite ℚ (LinearMap.ker g₂) := by
      rw [hker_eq]; exact Module.Finite.range g₁
    have : Module.Finite ℚ (↥(SingH 1 U) ⧸ LinearMap.ker g₂) :=
      Module.Finite.equiv (LinearMap.quotKerEquivOfSurjective g₂ hg₂_surj).symm
    exact Module.Finite.of_submodule_quotient (LinearMap.ker g₂)
  refine ⟨hU_fin, ?_⟩
  have hrk := (LinearMap.ker g₂).finrank_quotient_add_finrank
  rw [(g₂.quotKerEquivOfSurjective hg₂_surj).finrank_eq, hker_eq,
    (LinearEquiv.ofInjective g₁ hg₁_inj).finrank_eq.symm, add_comm] at hrk
  exact hrk.symm

private lemma isZero_of_mayerVietoris_ge_two {X : Type} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    {n : ℕ} (hUVn : IsZero (SingH n ↥(U ∩ V))) (hXn : IsZero (SingH n X)) :
    IsZero (SingH n U) := by
  let fFrom := SSet.mayerVietorisFromBiprod QMod
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V)))
    n
  have hex2 := TopCat.mayerVietoris_exact₂ (X := TopCat.of X) QMod hU hV hUV n
  have hUV_sub : Subsingleton (SingH n ↥(U ∩ V)) := ModuleCat.subsingleton_of_isZero hUVn
  have hX_sub : Subsingleton (SingH n X) := ModuleCat.subsingleton_of_isZero hXn
  have hbip_sub : Subsingleton ↥(SingH n U ⊞ SingH n V : ModuleCat.{0} ℚ) := by
    refine ⟨fun a b ↦ ?_⟩
    have hdiff : a - b ∈ LinearMap.ker fFrom.hom := by
      change fFrom.hom (a - b) = 0; exact hX_sub.elim _ _
    rw [← hex2.moduleCat_range_eq_ker] at hdiff
    obtain ⟨c, hc⟩ := hdiff
    have hc0 : c = 0 := hUV_sub.elim _ _
    rw [hc0, map_zero] at hc
    exact sub_eq_zero.mp hc.symm
  let incl : ↥(SingH n U) → ↥(SingH n U ⊞ SingH n V : ModuleCat.{0} ℚ) :=
    fun x ↦ (ModuleCat.biprodIsoProd (SingH n U) (SingH n V)).inv (x, 0)
  have hincl_inj : Function.Injective incl := fun x y h ↦ by
    have := congrArg (fun z ↦ ((ModuleCat.biprodIsoProd (SingH n U) (SingH n V)).hom z).1) h
    simpa [incl] using this
  have : Subsingleton (SingH n U) := hincl_inj.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

private def annulusMidHomeomorphProd (a b : ℝ) (ha : 0 ≤ a) (_hab : a < b) :
    {w : ℂ | a < ‖w‖ ∧ ‖w‖ < b} ≃ₜ Circle × Set.Ioo a b where
  toFun := fun w ↦
    have hpos : 0 < ‖w.1‖ := lt_of_le_of_lt ha w.2.1
    (⟨w.1 / (‖w.1‖ : ℂ), mem_sphere_zero_iff_norm.mpr <| by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']⟩,
     ⟨‖w.1‖, w.2⟩)
  invFun := fun p ↦ ⟨((p.2.1 : ℝ) : ℂ) * (p.1 : ℂ), by
    have hnonneg : 0 ≤ p.2.1 := le_trans ha p.2.2.1.le
    have hpc : ‖(p.1 : ℂ)‖ = 1 := Circle.norm_coe p.1
    change a < ‖((p.2.1 : ℝ) : ℂ) * (p.1 : ℂ)‖ ∧ ‖((p.2.1 : ℝ) : ℂ) * (p.1 : ℂ)‖ < b
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnonneg, hpc, mul_one]
    exact p.2.2⟩
  left_inv := fun w ↦ Subtype.ext <| by
    have hpos : 0 < ‖w.1‖ := lt_of_le_of_lt ha w.2.1
    change ((‖w.1‖ : ℝ) : ℂ) * (w.1 / (‖w.1‖ : ℂ)) = w.1
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')
  right_inv := fun p ↦ Prod.ext (Subtype.ext <| by
    have hpos : 0 < p.2.1 := lt_of_le_of_lt ha p.2.2.1
    have hpc : ‖(p.1 : ℂ)‖ = 1 := Circle.norm_coe p.1
    have hnorm : ‖((p.2.1 : ℝ) : ℂ) * (p.1 : ℂ)‖ = p.2.1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le, hpc, mul_one]
    change (((p.2.1 : ℝ) : ℂ) * (p.1 : ℂ)) / (‖((p.2.1 : ℝ) : ℂ) * (p.1 : ℂ)‖ : ℂ) = (p.1 : ℂ)
    rw [hnorm, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')])
    (Subtype.ext <| by
      have hpos : 0 < p.2.1 := lt_of_le_of_lt ha p.2.2.1
      have hpc : ‖(p.1 : ℂ)‖ = 1 := Circle.norm_coe p.1
      change ‖((p.2.1 : ℝ) : ℂ) * (p.1 : ℂ)‖ = p.2.1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le, hpc, mul_one])
  continuous_toFun := by
    refine Continuous.prodMk ?_
      (Continuous.subtype_mk (continuous_norm.comp continuous_subtype_val) _)
    refine Continuous.subtype_mk (continuous_subtype_val.div
      (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtype_val)) fun w ↦
        Complex.ofReal_ne_zero.mpr (lt_of_le_of_lt ha w.2.1).ne') _
  continuous_invFun := Continuous.subtype_mk
    ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).mul
      (continuous_subtype_val.comp continuous_fst)) _

end HomologyHelpers

section ComplDisksHomology

private def complDisks (m : ℕ) : Set (OnePoint ℂ) :=
  (⋃ k : Fin m, puncturedSphereDisk k.1)ᶜ

private lemma mem_complDisks_iff (m : ℕ) (x : OnePoint ℂ) :
    x ∈ complDisks m ↔ ∀ k : Fin m, x ∉ puncturedSphereDisk k.1 := by
  simp [complDisks]

private lemma coe_mem_complDisks_iff (m : ℕ) (z : ℂ) :
    (z : OnePoint ℂ) ∈ complDisks m ↔
      ∀ k : Fin m, (1 / 2 : ℝ) < ‖z - (4 * (k.1 : ℝ) : ℂ)‖ := by
  simp only [complDisks, mem_compl_iff, mem_iUnion, puncturedSphereDisk_def, mem_image,
    Metric.mem_closedBall, Complex.dist_eq, OnePoint.coe_eq_coe, exists_eq_right, not_exists,
    not_le]

private lemma isPathConnected_complDisks (m : ℕ) : IsPathConnected (complDisks m) := by
  have hsub : handleComplDisks m ⊆ complDisks m := by
    intro x hx
    rw [mem_complDisks_iff]; intro k hk
    exact (mem_compl_iff _ _).mp hx (mem_iUnion.mpr ⟨⟨k.1, by omega⟩, hk⟩)
  have hneg2 : ((-2 : ℂ) : OnePoint ℂ) ∈ handleComplDisks m := by
    rw [coe_mem_handleComplDisks_iff]; intro k
    have hre := Complex.abs_re_le_norm ((-2 : ℂ) - (4 * (k.1 : ℝ) : ℂ))
    simp only [sub_re, neg_re, re_ofNat, mul_re, ofReal_re, im_ofNat, ofReal_im, mul_zero,
      sub_zero] at hre
    have hk0 : (0 : ℝ) ≤ k.1 := Nat.cast_nonneg k.1
    rw [abs_of_neg (by linarith)] at hre; linarith
  have hpcH := isPathConnected_handleComplDisks m
  refine ⟨((-2 : ℂ) : OnePoint ℂ), hsub hneg2, fun x hx ↦ ?_⟩
  induction x using OnePoint.rec with
  | infty =>
    exact (hpcH.joinedIn _ hneg2 _ (infty_mem_handleComplDisks m)).mono hsub
  | coe z =>
    let y_target : ℝ := if 0 ≤ z.im then 2 else -2
    have hcont_mk : Continuous (fun t : unitInterval ↦
        (⟨z.re, (1 - (t : ℝ)) * z.im + (t : ℝ) * y_target⟩ : ℂ)) := by
      have h : Continuous (fun t : unitInterval ↦
          ((z.re : ℝ) : ℂ) +
            (((1 - (t : ℝ)) * z.im + (t : ℝ) * y_target : ℝ) : ℂ) * Complex.I) :=
        continuous_const.add
          ((Complex.continuous_ofReal.comp
            (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
              (continuous_subtype_val.mul continuous_const))).mul continuous_const)
      refine h.congr fun t ↦ Complex.ext ?_ ?_ <;> simp
    have hvert : JoinedIn (complDisks m) (z : OnePoint ℂ)
        (((⟨z.re, y_target⟩ : ℂ) : OnePoint ℂ)) := by
      refine ⟨{ toFun := fun t ↦ (((⟨z.re, (1 - (t : ℝ)) * z.im + (t : ℝ) * y_target⟩ : ℂ) :
                    OnePoint ℂ))
                continuous_toFun := OnePoint.continuous_coe.comp hcont_mk
                source' := by simp
                target' := by simp }, fun t ↦ ?_⟩
      change (((⟨z.re, (1 - (t : ℝ)) * z.im + (t : ℝ) * y_target⟩ : ℂ) : OnePoint ℂ)) ∈ complDisks m
      rw [coe_mem_complDisks_iff]; intro k
      have hz := (coe_mem_complDisks_iff m z).mp hx k
      have him : |z.im| ≤ |(1 - (t : ℝ)) * z.im + (t : ℝ) * y_target| ∨
          (1 / 2 : ℝ) < |(1 - (t : ℝ)) * z.im + (t : ℝ) * y_target| := by
        have ht0 := t.2.1; have ht1 := t.2.2
        dsimp only [y_target]
        split_ifs with h0
        · by_cases h2 : z.im ≤ 2
          · left; rw [abs_of_nonneg h0, abs_of_nonneg (by nlinarith)]; nlinarith
          · right; rw [abs_of_nonneg (by nlinarith)]; nlinarith
        · push Not at h0
          by_cases h2 : -2 ≤ z.im
          · left; rw [abs_of_neg h0, abs_of_neg (by nlinarith)]; nlinarith
          · right; rw [abs_of_neg (by nlinarith)]; nlinarith
      rcases him with hle | hgt
      · have hnorm_le : ‖z - (4 * (k.1 : ℝ) : ℂ)‖ ≤
            ‖(⟨z.re, (1 - (t : ℝ)) * z.im + (t : ℝ) * y_target⟩ : ℂ) -
              (4 * (k.1 : ℝ) : ℂ)‖ := by
          rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
            Complex.normSq_apply, Complex.normSq_apply]
          simp only [sub_re, sub_im, mul_re, re_ofNat, ofReal_re, mul_im, im_ofNat, ofReal_im,
            mul_zero, zero_mul, add_zero, sub_zero]
          have hsq : z.im * z.im ≤ ((1 - (t : ℝ)) * z.im + (t : ℝ) * y_target) *
              ((1 - (t : ℝ)) * z.im + (t : ℝ) * y_target) := by
            nlinarith [sq_abs z.im, sq_abs ((1 - (t : ℝ)) * z.im + (t : ℝ) * y_target),
              abs_nonneg z.im]
          linarith
        linarith
      · have him_le := Complex.abs_im_le_norm
          ((⟨z.re, (1 - (t : ℝ)) * z.im + (t : ℝ) * y_target⟩ : ℂ) - (4 * (k.1 : ℝ) : ℂ))
        simp only [sub_im, mul_im, im_ofNat, ofReal_im, mul_zero, zero_mul, add_zero, sub_zero]
          at him_le
        linarith
    have hw_mem : (((⟨z.re, y_target⟩ : ℂ) : OnePoint ℂ)) ∈ handleComplDisks m := by
      rw [coe_mem_handleComplDisks_iff]; intro k
      have him_le := Complex.abs_im_le_norm ((⟨z.re, y_target⟩ : ℂ) - (4 * (k.1 : ℝ) : ℂ))
      simp only [sub_im, mul_im, im_ofNat, ofReal_im, mul_zero, zero_mul, add_zero, sub_zero]
        at him_le
      have hy : |y_target| = 2 := by dsimp only [y_target]; split_ifs <;> norm_num
      linarith
    exact ((hpcH.joinedIn _ hneg2 _ hw_mem).mono hsub).trans hvert.symm

private def onePointUncoe (p : OnePoint ℂ) : ℂ := p.elim 0 id

private def complDisksOneHomeomorphBall : ↥(complDisks 1) ≃ₜ Metric.ball (0 : ℂ) 2 := by
  let toRaw : OnePoint ℂ → ℂ := fun p ↦ p.elim 0 fun z ↦ z⁻¹
  let invRaw : ℂ → OnePoint ℂ := fun w ↦ if w = 0 then OnePoint.infty else ((w⁻¹ : ℂ) : OnePoint ℂ)
  have hmem0 : ∀ {z : ℂ}, (z : OnePoint ℂ) ∈ complDisks 1 ↔ (1 / 2 : ℝ) < ‖z‖ := fun {z} ↦ by
    rw [coe_mem_complDisks_iff]
    constructor
    · intro h; simpa using h 0
    · intro h k; fin_cases k; simpa using h
  have hto_mem : ∀ x : ↥(complDisks 1), toRaw x.1 ∈ Metric.ball (0 : ℂ) 2 := by
    rintro ⟨x1, hx1⟩
    induction x1 using OnePoint.rec with
    | infty => simp [toRaw, Metric.mem_ball]
    | coe z =>
      have hz : (1 / 2 : ℝ) < ‖z‖ := hmem0.mp hx1
      rw [Metric.mem_ball, Complex.dist_eq, sub_zero]
      change ‖z⁻¹‖ < 2
      rw [norm_inv]
      have hpos : (0 : ℝ) < 1 / 2 := by norm_num
      have hzpos : 0 < ‖z‖ := hpos.trans hz
      simpa using (inv_lt_inv₀ hzpos hpos).mpr hz
  have hinv_mem : ∀ w : Metric.ball (0 : ℂ) 2, invRaw w.1 ∈ complDisks 1 := by
    rintro ⟨w, hw⟩
    dsimp only [invRaw]
    split_ifs with hw0
    · rw [mem_complDisks_iff]; intro k; exact infty_notMem_puncturedSphereDisk k.1
    · rw [hmem0, norm_inv]
      have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hwlt : ‖w‖ < 2 := by simpa [Metric.mem_ball, Complex.dist_eq] using hw
      simpa using (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 2) hwpos).mpr hwlt
  have hto_inv : ∀ x : ↥(complDisks 1), invRaw (toRaw x.1) = x.1 := by
    rintro ⟨x1, hx1⟩
    induction x1 using OnePoint.rec with
    | infty => simp [toRaw, invRaw]
    | coe z =>
      have hz : z ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans (hmem0.mp hx1))
      simp [toRaw, invRaw, inv_ne_zero hz, inv_inv]
  have hinv_to : ∀ w : Metric.ball (0 : ℂ) 2, toRaw (invRaw w.1) = w.1 := by
    rintro ⟨w, _⟩
    dsimp only [invRaw]
    split_ifs with hw
    · simp [toRaw, hw]
    · simp [toRaw, inv_inv]
  have hto_cont : Continuous (fun x : ↥(complDisks 1) ↦ toRaw x.1) := by
    rw [continuous_iff_continuousAt]; rintro ⟨x1, hx1⟩
    induction x1 using OnePoint.rec with
    | coe z =>
      have hz : z ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans (hmem0.mp hx1))
      have hca0 : ContinuousAt (toRaw ∘ OnePoint.some) z :=
        (continuousAt_inv₀ hz).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
      have hca : ContinuousAt toRaw (z : OnePoint ℂ) :=
        OnePoint.isOpenEmbedding_coe.continuousAt_iff.mp hca0
      have hval : ContinuousAt (Subtype.val : ↥(complDisks 1) → OnePoint ℂ)
          ⟨(z : OnePoint ℂ), hx1⟩ := continuous_subtype_val.continuousAt
      exact ContinuousAt.comp (f := Subtype.val) (g := toRaw) hca hval
    | infty =>
      have hca : ContinuousAt toRaw (OnePoint.infty : OnePoint ℂ) := by
        rw [ContinuousAt]
        dsimp only [toRaw]
        change Filter.Tendsto toRaw (𝓝 OnePoint.infty) (𝓝 0)
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hV : OnePoint.some '' (Metric.closedBall (0 : ℂ) (ε⁻¹))ᶜ ∪
            {OnePoint.infty} ∈ 𝓝 (OnePoint.infty : OnePoint ℂ) :=
          OnePoint.hasBasis_nhds_infty.mem_of_mem
            ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
        refine Filter.mem_of_superset hV fun q hq ↦ ?_
        induction q using OnePoint.rec with
        | infty => simpa [toRaw] using hε
        | coe z =>
          rcases hq with ⟨z', hz', heq⟩ | hinf
          · rw [OnePoint.coe_eq_coe.mp heq] at hz'
            have hzgt : ε⁻¹ < ‖z‖ := by simpa [Metric.mem_closedBall] using hz'
            have hzpos : 0 < ‖z‖ := (inv_pos.mpr hε).trans hzgt
            change dist z⁻¹ 0 < ε
            rw [Complex.dist_eq, sub_zero, norm_inv]
            exact (inv_lt_comm₀ hε hzpos).mp hzgt
          · exact absurd hinf (OnePoint.coe_ne_infty z)
      have hval : ContinuousAt (Subtype.val : ↥(complDisks 1) → OnePoint ℂ)
          ⟨OnePoint.infty, hx1⟩ := continuous_subtype_val.continuousAt
      exact hca.comp hval
  have hinv_cont : Continuous invRaw := by
    rw [continuous_iff_continuousAt]; intro w
    by_cases hw : w = 0
    · subst hw
      rw [ContinuousAt]
      dsimp only [invRaw]
      simp only [↓reduceIte, Filter.Tendsto]
      intro U hU
      obtain ⟨K, ⟨_, hK_cmp⟩, hKU⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp hU
      obtain ⟨R, hR⟩ := hK_cmp.isBounded.subset_closedBall 0
      let r : ℝ := max R 1
      have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      rw [Filter.mem_map]
      exact Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℂ) (inv_pos.mpr hr0)) fun z hz ↦
        hKU (by
          rw [Metric.mem_ball, Complex.dist_eq, sub_zero] at hz
          by_cases hz0 : z = 0
          · subst hz0; simp
          · have hz_inv : r < ‖z⁻¹‖ := by
              rw [norm_inv]; exact (lt_inv_comm₀ hr0 (norm_pos_iff.mpr hz0)).mpr hz
            have hz_notK : z⁻¹ ∉ K := fun hK' ↦ by
              have hle := mem_closedBall_zero_iff.mp (hR hK')
              linarith [le_max_left R 1]
            simp only [hz0, ↓reduceIte, mem_union, mem_image, mem_compl_iff,
              OnePoint.coe_eq_coe, exists_eq_right]
            exact Or.inl hz_notK)
    · have hev : invRaw =ᶠ[𝓝 w] fun z : ℂ ↦ ((z⁻¹ : ℂ) : OnePoint ℂ) :=
        Filter.eventually_of_mem (isOpen_ne.mem_nhds hw) fun z hz ↦ by
          have hz' : z ≠ 0 := hz
          simp [invRaw, hz']
      exact (OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hw)).congr hev.symm
  exact
    { toFun := fun x ↦ ⟨toRaw x.1, hto_mem x⟩
      invFun := fun w ↦ ⟨invRaw w.1, hinv_mem w⟩
      left_inv := fun x ↦ Subtype.ext (hto_inv x)
      right_inv := fun w ↦ Subtype.ext (hinv_to w)
      continuous_toFun := hto_cont.subtype_mk _
      continuous_invFun := (hinv_cont.comp continuous_subtype_val).subtype_mk _ }

private lemma homology_complDisks_succ (m : ℕ) :
    ∀ n : ℕ,
      Module.Finite ℚ (SingH n ↥(complDisks (m + 1))) ∧
      (n = 0 → Module.finrank ℚ (SingH n ↥(complDisks (m + 1))) = 1) ∧
      (n = 1 → Module.finrank ℚ (SingH n ↥(complDisks (m + 1))) = m) ∧
      (2 ≤ n → IsZero (SingH n ↥(complDisks (m + 1)))) := by
  induction m with
  | zero =>
    intro n
    have : ContractibleSpace (Metric.ball (0 : ℂ) 2) :=
      (convex_ball (0 : ℂ) 2).contractibleSpace ⟨0, Metric.mem_ball_self two_pos⟩
    have : ContractibleSpace ↥(complDisks 1) :=
      complDisksOneHomeomorphBall.contractibleSpace
    by_cases h0 : n = 0
    · subst h0
      exact ⟨(finrank_singularHomology_zero_of_pathConnected _).1,
        fun _ ↦ (finrank_singularHomology_zero_of_pathConnected _).2,
        fun h ↦ absurd h (by omega), fun h ↦ absurd h (by omega)⟩
    · have hz : IsZero (SingH n ↥(complDisks 1)) :=
        TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace QMod (TopCat.of _) h0
      refine ⟨finite_of_isZero_mod hz, fun h ↦ absurd h h0, fun h1 ↦ ?_, fun _ ↦ hz⟩
      subst h1
      exact ModuleCat.finrank_eq_zero_of_isZero hz
  | succ m ih =>
    let X : Type := ↥(complDisks (m + 1))
    let c : ℂ := (4 * ((m + 1 : ℕ) : ℝ) : ℂ)
    let U : Set X := {x : X | x.1 ∉ puncturedSphereDisk (m + 1)}
    let V : Set X := {x : X | ∃ z ∈ Metric.ball c 1, x.1 = (z : OnePoint ℂ)}
    have hU_open : IsOpen U :=
      (isClosed_puncturedSphereDisk (m + 1)).isOpen_compl.preimage continuous_subtype_val
    have hV_open : IsOpen V := by
      have heq : V = Subtype.val ⁻¹' (OnePoint.some '' Metric.ball c 1) := by
        ext x; simp [V, eq_comm]
      rw [heq]
      exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).preimage
        continuous_subtype_val
    have hUV_eq : U ∪ V = Set.univ := by
      ext x
      simp only [Set.mem_union, Set.mem_univ, iff_true, Set.mem_ofPred_eq, U, V]
      by_cases hx : x.1 ∈ puncturedSphereDisk (m + 1)
      · obtain ⟨z, hz, hzx⟩ := hx
        have hzB : z ∈ Metric.ball c 1 := by
          rw [Metric.mem_closedBall] at hz
          rw [Metric.mem_ball]
          exact lt_of_le_of_lt hz (by norm_num)
        exact Or.inr ⟨z, hzB, hzx.symm⟩
      · exact Or.inl hx
    have hball_mem : ∀ z ∈ Metric.ball c 1, (z : OnePoint ℂ) ∈ complDisks (m + 1) := by
      intro z hz
      rw [coe_mem_complDisks_iff]
      intro k
      have hdist : ‖z - c‖ < 1 := by simpa [Metric.mem_ball, Complex.dist_eq] using hz
      have h4 := four_le_norm_center_sub (show k.1 ≠ m + 1 by omega)
      have htri : ‖(4 * (k.1 : ℝ) : ℂ) - c‖ ≤ ‖(4 * (k.1 : ℝ) : ℂ) - z‖ + ‖z - c‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ z _
      rw [norm_sub_rev (4 * (k.1 : ℝ) : ℂ) z] at htri
      linarith
    have hU_to_mem : ∀ x : U, x.1.1 ∈ complDisks (m + 2) := fun x ↦ by
      rw [mem_complDisks_iff]; intro k
      rcases Nat.lt_succ_iff_lt_or_eq.mp k.2 with hk | hk
      · exact (mem_complDisks_iff (m + 1) x.1.1).mp x.1.2 ⟨k.1, hk⟩
      · rw [show k.1 = m + 1 from hk]; exact x.2
    have hU_inv_mem₁ : ∀ y : ↥(complDisks (m + 2)), y.1 ∈ complDisks (m + 1) := fun y ↦ by
      rw [mem_complDisks_iff]; intro k
      exact (mem_complDisks_iff (m + 2) y.1).mp y.2 ⟨k.1, by omega⟩
    have hU_inv_mem₂ : ∀ y : ↥(complDisks (m + 2)),
        (⟨y.1, hU_inv_mem₁ y⟩ : X) ∈ U := fun y ↦
      (mem_complDisks_iff (m + 2) y.1).mp y.2 ⟨m + 1, by omega⟩
    have hU_equiv : U ≃ₜ ↥(complDisks (m + 2)) :=
      { toFun := fun x ↦ ⟨x.1.1, hU_to_mem x⟩
        invFun := fun y ↦ ⟨⟨y.1, hU_inv_mem₁ y⟩, hU_inv_mem₂ y⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
          hU_to_mem
        continuous_invFun := (continuous_subtype_val.subtype_mk hU_inv_mem₁).subtype_mk
          hU_inv_mem₂ }
    have hx_coe : ∀ x : V, ((onePointUncoe x.1.1 : ℂ) : OnePoint ℂ) = x.1.1 := by
      intro x
      obtain ⟨z, _, hz⟩ := x.2
      rw [hz]; rfl
    let hV_equiv : V ≃ₜ Metric.ball (0 : ℂ) 1 :=
      { toFun := fun x ↦ ⟨onePointUncoe x.1.1 - c, by
          obtain ⟨z, hzB, hz⟩ := x.2
          have hcz : onePointUncoe x.1.1 = z := by rw [hz]; rfl
          rw [hcz, Metric.mem_ball, Complex.dist_eq, sub_zero]
          simpa [Metric.mem_ball, Complex.dist_eq] using hzB⟩
        invFun := fun w ↦ ⟨⟨((w.1 + c : ℂ) : OnePoint ℂ),
          hball_mem _ (by
            have hw2 := w.2
            rw [Metric.mem_ball, Complex.dist_eq, sub_zero] at hw2
            rwa [Metric.mem_ball, Complex.dist_eq, add_sub_cancel_right])⟩,
          ⟨w.1 + c, by
            have hw2 := w.2
            rw [Metric.mem_ball, Complex.dist_eq, sub_zero] at hw2
            rwa [Metric.mem_ball, Complex.dist_eq, add_sub_cancel_right], rfl⟩⟩
        left_inv := fun x ↦ Subtype.ext <| Subtype.ext <| by
          obtain ⟨z, _, hz⟩ := x.2
          have hcz : onePointUncoe x.1.1 = z := by rw [hz]; rfl
          change (((onePointUncoe x.1.1 - c) + c : ℂ) : OnePoint ℂ) = x.1.1
          rw [sub_add_cancel, hcz, hz]
        right_inv := fun w ↦ Subtype.ext <| by
          change onePointUncoe (((w.1 + c : ℂ) : OnePoint ℂ)) - c = w.1
          simp [onePointUncoe]
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          have h1 : Continuous (fun x : V ↦ onePointUncoe x.1.1) := by
            rw [OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff]
            have hEq : (OnePoint.some ∘ fun x : V ↦ onePointUncoe x.1.1) = fun x : V ↦ x.1.1 := by
              ext x; exact hx_coe x
            rw [hEq]
            exact continuous_subtype_val.comp continuous_subtype_val
          exact h1.sub continuous_const
        continuous_invFun := Continuous.subtype_mk
          ((OnePoint.continuous_coe.comp (continuous_subtype_val.add continuous_const)).subtype_mk
            _) _ }
    have : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
      (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, Metric.mem_ball_self zero_lt_one⟩
    have : ContractibleSpace V := hV_equiv.contractibleSpace
    let A₁ : Set ℂ := {w : ℂ | (1 / 2 : ℝ) < ‖w‖ ∧ ‖w‖ < 1}
    let eA₁ : A₁ ≃ₜ Circle × Set.Ioo (1 / 2 : ℝ) 1 :=
      annulusMidHomeomorphProd (1 / 2) 1 (by norm_num) (by norm_num)
    have hUV_to_mem : ∀ x : ↥(U ∩ V), (hV_equiv ⟨x.1, x.2.2⟩).1 ∈ A₁ := fun x ↦ by
      have hlt1 : ‖(hV_equiv ⟨x.1, x.2.2⟩).1‖ < 1 := by
        have hmem := (hV_equiv ⟨x.1, x.2.2⟩).2
        rwa [Metric.mem_ball, Complex.dist_eq, sub_zero] at hmem
      refine ⟨?_, hlt1⟩
      by_contra hle
      push Not at hle
      apply x.2.1
      have hval : (hV_equiv ⟨x.1, x.2.2⟩).1 = onePointUncoe x.1.1 - c := rfl
      rw [hval] at hle
      exact ⟨onePointUncoe x.1.1, by
        rw [Metric.mem_closedBall, Complex.dist_eq]
        exact hle, hx_coe ⟨x.1, x.2.2⟩⟩
    have hUV_inv_memB : ∀ w : A₁, w.1 ∈ Metric.ball (0 : ℂ) 1 := fun w ↦ by
      rw [Metric.mem_ball, Complex.dist_eq, sub_zero]; exact w.2.2
    have hUV_inv_mem : ∀ w : A₁, (hV_equiv.symm ⟨w.1, hUV_inv_memB w⟩).1 ∈ U ∩ V := fun w ↦
      ⟨fun hmem ↦ by
        obtain ⟨z, hz, hzx⟩ := hmem
        have hval : (hV_equiv.symm ⟨w.1, hUV_inv_memB w⟩).1.1 =
            ((w.1 + c : ℂ) : OnePoint ℂ) := rfl
        rw [hval] at hzx
        have hcw := OnePoint.coe_eq_coe.mp hzx.symm
        rw [Metric.mem_closedBall, Complex.dist_eq, ← hcw, add_sub_cancel_right] at hz
        linarith [w.2.1],
       (hV_equiv.symm ⟨w.1, hUV_inv_memB w⟩).2⟩
    have hUV_equiv : ↥(U ∩ V) ≃ₜ A₁ :=
      { toFun := fun x ↦ ⟨(hV_equiv ⟨x.1, x.2.2⟩).1, hUV_to_mem x⟩
        invFun := fun w ↦ ⟨(hV_equiv.symm ⟨w.1, hUV_inv_memB w⟩).1, hUV_inv_mem w⟩
        left_inv := fun x ↦ Subtype.ext <| Subtype.ext <|
          congrArg (fun p : V ↦ p.1.1) (hV_equiv.left_inv ⟨x.1, x.2.2⟩)
        right_inv := fun w ↦ Subtype.ext <| by
          change onePointUncoe (((w.1 + c : ℂ) : OnePoint ℂ)) - c = w.1
          simp [onePointUncoe]
        continuous_toFun :=
          (continuous_subtype_val.comp (hV_equiv.continuous.comp
            (continuous_subtype_val.subtype_mk fun x ↦ x.2.2))).subtype_mk hUV_to_mem
        continuous_invFun :=
          (continuous_subtype_val.comp (hV_equiv.symm.continuous.comp
            (continuous_subtype_val.subtype_mk hUV_inv_memB))).subtype_mk hUV_inv_mem }
    let hUV_heq : ContinuousMap.HomotopyEquiv ↥(U ∩ V) Circle :=
      (hUV_equiv.trans eA₁).toHomotopyEquiv.trans
        (annulusTargetHomotopyEquivCircle (1 / 2) 1 (by norm_num))
    have : PathConnectedSpace (Set.Ioo (1 / 2 : ℝ) 1) :=
      isPathConnected_iff_pathConnectedSpace.mp
        ((convex_Ioo (1 / 2 : ℝ) 1).isPathConnected ⟨3 / 4, by norm_num, by norm_num⟩)
    have : PathConnectedSpace ↥(U ∩ V) := (hUV_equiv.trans eA₁).symm.pathConnectedSpace
    have : Module.Finite ℚ (SingH 1 Circle) := (homology_circle_summary 1).1
    have hUV_fin1 : Module.Finite ℚ (SingH 1 ↥(U ∩ V)) :=
      Module.Finite.equiv (hUV_heq.singularHomologyIso QMod 1).symm.toLinearEquiv
    have hUV_rk1 : Module.finrank ℚ (SingH 1 ↥(U ∩ V)) = 1 :=
      (hUV_heq.singularHomologyIso QMod 1).toLinearEquiv.finrank_eq.trans
        ((homology_circle_summary 1).2.2.1 rfl)
    have hV1 : IsZero (SingH 1 V) :=
      TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace QMod (TopCat.of V) one_ne_zero
    have : Module.Finite ℚ (SingH 1 X) := (ih 1).1
    have hX1_rk : Module.finrank ℚ (SingH 1 X) = m := (ih 1).2.2.1 rfl
    have hX2 : IsZero (SingH 2 X) := (ih 2).2.2.2 le_rfl
    obtain ⟨hU1_fin, hU1_rk⟩ :=
      finrank_add_of_mayerVietoris_exact_one hU_open hV_open hUV_eq hV1 hX2
    intro n
    have h_iso_U := (hU_equiv.toHomotopyEquiv.singularHomologyIso QMod n).symm
    by_cases h0 : n = 0
    · subst h0
      have hpc : PathConnectedSpace ↥(complDisks (m + 2)) :=
        isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_complDisks (m + 2))
      exact ⟨(finrank_singularHomology_zero_of_pathConnected _).1,
        fun _ ↦ (finrank_singularHomology_zero_of_pathConnected _).2,
        fun h ↦ absurd h (by omega), fun h ↦ absurd h (by omega)⟩
    · by_cases h1 : n = 1
      · subst h1
        let leq1 := h_iso_U.toLinearEquiv
        have hfin_cd : Module.Finite ℚ (SingH 1 ↥(complDisks (m + 2))) :=
          Module.Finite.equiv leq1.symm
        refine ⟨hfin_cd, fun h ↦ absurd h (by omega), fun _ ↦ ?_,
          fun h ↦ absurd h (by omega)⟩
        rw [leq1.finrank_eq, hU1_rk, hUV_rk1, hX1_rk]
        ring
      · have hn2 : 2 ≤ n := by omega
        have hUV_z : IsZero (SingH n ↥(U ∩ V)) :=
          ((homology_circle_summary n).2.2.2 hn2).of_iso (hUV_heq.singularHomologyIso QMod n)
        have hU_z : IsZero (SingH n U) :=
          isZero_of_mayerVietoris_ge_two hU_open hV_open hUV_eq hUV_z ((ih n).2.2.2 hn2)
        have hS_z : IsZero (SingH n ↥(complDisks (m + 2))) := hU_z.of_iso h_iso_U
        exact ⟨finite_of_isZero_mod hS_z, fun h ↦ absurd h (by omega),
          fun h ↦ absurd h (by omega), fun _ ↦ hS_z⟩

end ComplDisksHomology

section HandleSurfaceHomology

private def handleSurfaceZeroHomeomorphOnePoint : HandleSurface 0 ≃ₜ OnePoint ℂ := by
  have hmem : ∀ x : OnePoint ℂ, x ∈ handleDomain 0 := fun x ↦ by
    rw [handleDomain_def]
    simp
  let toRaw : OnePoint ℂ → HandleSurface 0 := fun x ↦ handleQuot 0 ⟨x, hmem x⟩
  have hcont : Continuous toRaw :=
    (continuous_handleQuot 0).comp (continuous_id.subtype_mk hmem)
  have hinj : Function.Injective toRaw := fun x y h ↦ by
    rcases handleQuot_eq_iff.mp h with hxy | ⟨i, _⟩
    · exact congrArg Subtype.val hxy
    · exact Fin.elim0 i
  have hsurj : Function.Surjective toRaw := fun q ↦ by
    obtain ⟨⟨x, _⟩, rfl⟩ := handleQuot_surjective 0 q
    exact ⟨x, rfl⟩
  exact (Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective toRaw ⟨hinj, hsurj⟩) hcont).symm

private def onePointComplexHomeomorphTopCatSphereTwo : OnePoint ℂ ≃ₜ TopCat.sphere.{0} 2 := by
  have heq : Module.finrank ℝ ℂ + 1 = Fintype.card (Fin 3) := by
    rw [Complex.finrank_real_complex]; rfl
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) =
      Module.finrank ℝ (EuclideanSpace ℝ (ULift.{0} (Fin 3))) := by
    simp
  exact ((onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin 3) heq).trans
    (TauCeti.sphereHomeomorphOfFinrankEq hfin)).trans (TauCeti.diskBoundaryHomeomorph.{0} 3).symm

private def handleSeamUnionHomeomorph (g : ℕ) :
    ↥(⋃ i : Fin g, handleSeamSource g i) ≃ₜ Fin g × seamChartTarget := by
  let V : Set (HandleSurface g) := ⋃ i : Fin g, handleSeamSource g i
  let toFun : Fin g × seamChartTarget → V := fun ⟨i, w⟩ ↦
    ⟨(handleSeamChart g i).symm w.1,
      mem_iUnion.mpr ⟨i, (handleSeamChart g i).map_target w.2⟩⟩
  have hto_cont : Continuous toFun := by
    rw [continuous_iff_continuousAt]
    rintro ⟨i, w⟩
    have hev : toFun =ᶠ[𝓝 (i, w)] fun p : Fin g × seamChartTarget ↦
        ⟨(handleSeamChart g i).symm p.2.1,
          mem_iUnion.mpr ⟨i, (handleSeamChart g i).map_target p.2.2⟩⟩ :=
      Filter.eventually_of_mem
        (((isOpen_discrete ({i} : Set (Fin g))).prod isOpen_univ).mem_nhds ⟨rfl, trivial⟩)
        fun p hp ↦ Subtype.ext <| by dsimp only [toFun]; rw [show p.1 = i from hp.1]
    have hcont_i : Continuous (fun p : Fin g × seamChartTarget ↦
        ((handleSeamChart g i).symm p.2.1 : HandleSurface g)) :=
      (handleSeamChart g i).continuousOn_invFun.comp_continuous
        (continuous_subtype_val.comp continuous_snd) fun p ↦ p.2.2
    exact (IsInducing.subtypeVal.continuousAt_iff.mpr hcont_i.continuousAt).congr hev.symm
  classical
  let invFun : V → Fin g × seamChartTarget := fun x ↦
    let i := (mem_iUnion.mp x.2).choose
    ⟨i, ⟨handleSeamChart g i x.1, show handleSeamChart g i x.1 ∈ seamChartTarget from
      (handleSeamChart g i).map_source (mem_iUnion.mp x.2).choose_spec⟩⟩
  have hleft : ∀ p : Fin g × seamChartTarget, invFun (toFun p) = p := fun ⟨i, w⟩ ↦ by
    dsimp only [invFun, toFun]
    set j := (mem_iUnion.mp (toFun (i, w)).2).choose
    have hj_src : (handleSeamChart g i).symm w.1 ∈ handleSeamSource g j :=
      (mem_iUnion.mp (toFun (i, w)).2).choose_spec
    have hi_src : (handleSeamChart g i).symm w.1 ∈ handleSeamSource g i :=
      (handleSeamChart g i).map_target w.2
    have hij : j = i := by
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_handleSeamSource hne) hj_src hi_src
    have hright : handleSeamChart g i ((handleSeamChart g i).symm w.1) = w.1 :=
      (handleSeamChart g i).right_inv w.2
    refine Prod.ext hij (Subtype.ext ?_)
    change handleSeamChart g j ((handleSeamChart g i).symm w.1) = w.1
    rw [hij]
    exact hright
  have hright : ∀ x : V, toFun (invFun x) = x := fun x ↦ by
    dsimp only [toFun, invFun]
    set i := (mem_iUnion.mp x.2).choose
    have hi_src : x.1 ∈ handleSeamSource g i := (mem_iUnion.mp x.2).choose_spec
    exact Subtype.ext ((handleSeamChart g i).left_inv hi_src)
  have hinv_cont : Continuous invFun := by
    rw [continuous_iff_continuousAt]
    intro x
    let i := (mem_iUnion.mp x.2).choose
    have hi_src : x.1 ∈ handleSeamSource g i := (mem_iUnion.mp x.2).choose_spec
    have hnhds : Subtype.val ⁻¹' handleSeamSource g i ∈ 𝓝 x :=
      ((isOpen_handleSeamSource g i).preimage continuous_subtype_val).mem_nhds hi_src
    have hidx_eq : (fun y : V ↦ (invFun y).1) =ᶠ[𝓝 x] fun _ ↦ i := by
      refine Filter.eventually_of_mem hnhds fun y hy ↦ ?_
      dsimp only [invFun]
      set j := (mem_iUnion.mp y.2).choose
      have hj_src : y.1 ∈ handleSeamSource g j := (mem_iUnion.mp y.2).choose_spec
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_handleSeamSource hne) hj_src hy
    have hval_eq : (fun y : V ↦ (invFun y).2.1) =ᶠ[𝓝 x] fun y : V ↦ handleSeamChart g i y.1 := by
      refine Filter.eventually_of_mem hnhds fun y hy ↦ ?_
      dsimp only [invFun]
      set j := (mem_iUnion.mp y.2).choose
      have hj_src : y.1 ∈ handleSeamSource g j := (mem_iUnion.mp y.2).choose_spec
      have hji : j = i := by
        by_contra hne
        exact Set.disjoint_left.mp (disjoint_handleSeamSource hne) hj_src hy
      change handleSeamChart g j y.1 = handleSeamChart g i y.1
      rw [hji]
    have hcont1 : ContinuousAt (fun y : V ↦ (invFun y).1) x :=
      continuousAt_const.congr hidx_eq.symm
    have hcont_i : ContinuousAt (fun y : V ↦ handleSeamChart g i y.1) x :=
      ((handleSeamChart g i).continuousOn_toFun.continuousAt
        ((isOpen_handleSeamSource g i).mem_nhds hi_src)).comp continuous_subtype_val.continuousAt
    have hcont2 : ContinuousAt (fun y : V ↦ (invFun y).2) x :=
      Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (hcont_i.congr hval_eq.symm)
    exact hcont1.prodMk hcont2
  exact
    { toFun := invFun
      invFun := toFun
      left_inv := hright
      right_inv := hleft
      continuous_toFun := hinv_cont
      continuous_invFun := hto_cont }

private lemma handleSeamCurve_eq_preimage_sphere (g : ℕ) (i : Fin g) {q : HandleSurface g}
    (hq : q ∈ handleSeamSource g i) :
    q ∈ handleSeamCurve g i ↔ ‖handleSeamChart g i q‖ = 1 := by
  constructor
  · intro hC
    obtain ⟨w, hw, rfl⟩ := hC
    have hwT : w ∈ seamChartTarget := by
      have h1 : ‖w‖ = 1 := by simpa [Metric.mem_sphere] using hw
      exact ⟨by linarith, by linarith⟩
    rw [(handleSeamChart g i).right_inv hwT]
    simpa [Metric.mem_sphere] using hw
  · intro hn
    refine ⟨handleSeamChart g i q, by simpa [Metric.mem_sphere] using hn,
      (handleSeamChart g i).left_inv hq⟩

private def seamComplSphereHomeomorph (g : ℕ) :
    {p : Fin g × seamChartTarget // ‖p.2.1‖ ≠ 1} ≃ₜ
      Fin (2 * g) × (Circle × Set.Ioo (1 / 2 : ℝ) 1) := by
  let A₀ : Type := {w : ℂ | (1 / 2 : ℝ) < ‖w‖ ∧ ‖w‖ < 1}
  let eA₀ : A₀ ≃ₜ Circle × Set.Ioo (1 / 2 : ℝ) 1 :=
    annulusMidHomeomorphProd (1 / 2) 1 (by norm_num) (by norm_num)
  let toIdx : {p : Fin g × seamChartTarget // ‖p.2.1‖ ≠ 1} → Fin (2 * g) := fun ⟨⟨i, w⟩, _⟩ ↦
    if ‖w.1‖ < 1 then ⟨2 * i.1, by omega⟩ else ⟨2 * i.1 + 1, by omega⟩
  let toComplex : {p : Fin g × seamChartTarget // ‖p.2.1‖ ≠ 1} → ℂ := fun ⟨⟨_, w⟩, _⟩ ↦
    if ‖w.1‖ < 1 then w.1 else (1 / 2 : ℂ) * w.1
  have hto_mem : ∀ x : {p : Fin g × seamChartTarget // ‖p.2.1‖ ≠ 1},
      (1 / 2 : ℝ) < ‖toComplex x‖ ∧ ‖toComplex x‖ < 1 := by
    rintro ⟨⟨_, ⟨w, hw⟩⟩, hne⟩
    dsimp only [toComplex]
    split_ifs with hlt
    · exact ⟨hw.1, hlt⟩
    · have hgt : 1 < ‖w‖ := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      exact ⟨by linarith, by linarith [hw.2]⟩
  let toHalf : {p : Fin g × seamChartTarget // ‖p.2.1‖ ≠ 1} → Fin (2 * g) × A₀ :=
    fun x ↦ (toIdx x, ⟨toComplex x, hto_mem x⟩)
  let fromIdx : Fin (2 * g) → Fin g := fun k ↦ ⟨k.1 / 2, by omega⟩
  let fromComplex : Fin (2 * g) × A₀ → ℂ := fun ⟨k, z⟩ ↦
    if k.1 % 2 = 0 then z.1 else (2 : ℂ) * z.1
  have hfrom_mem : ∀ y : Fin (2 * g) × A₀,
      fromComplex y ∈ seamChartTarget ∧ ‖fromComplex y‖ ≠ 1 := by
    rintro ⟨k, ⟨z, hz⟩⟩
    dsimp only [fromComplex]
    split_ifs with hk
    · exact ⟨⟨hz.1, by linarith [hz.2]⟩, hz.2.ne⟩
    · have h2z : ‖(2 : ℂ) * z‖ = 2 * ‖z‖ := by rw [norm_mul, Complex.norm_ofNat]
      exact ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, by linarith [hz.1]⟩
  let fromHalf : Fin (2 * g) × A₀ → {p : Fin g × seamChartTarget // ‖p.2.1‖ ≠ 1} :=
    fun y ↦ ⟨(fromIdx y.1, ⟨fromComplex y, (hfrom_mem y).1⟩), (hfrom_mem y).2⟩
  have hleft : ∀ x, fromHalf (toHalf x) = x := by
    rintro ⟨⟨i, ⟨w, hw⟩⟩, hne⟩
    dsimp only [fromHalf, toHalf, toIdx, toComplex, fromIdx, fromComplex]
    by_cases hlt : ‖w‖ < 1
    · have hmod : (2 * i.1) % 2 = 0 := by omega
      simp only [hlt, ↓reduceIte, hmod]
      exact Subtype.ext (Prod.ext (Fin.ext (by dsimp; omega)) (Subtype.ext rfl))
    · have hmod : ¬ (2 * i.1 + 1) % 2 = 0 := by omega
      simp only [hlt, ↓reduceIte, hmod]
      exact Subtype.ext (Prod.ext (Fin.ext (by dsimp; omega)) (Subtype.ext (by ring)))
  have hright : ∀ y, toHalf (fromHalf y) = y := by
    rintro ⟨k, ⟨z, hz⟩⟩
    dsimp only [fromHalf, toHalf, toIdx, toComplex, fromIdx, fromComplex]
    by_cases hk : k.1 % 2 = 0
    · simp only [hk, ↓reduceIte, hz.2]
      exact Prod.ext (Fin.ext (by dsimp; omega)) (Subtype.ext rfl)
    · have hnot : ¬ ‖(2 : ℂ) * z‖ < 1 := by
        rw [norm_mul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]; linarith [hz.1]
      simp only [hk, ↓reduceIte, hnot]
      exact Prod.ext (Fin.ext (by dsimp; omega)) (Subtype.ext (by ring))
  have hto_cont : Continuous toHalf := by
    refine Continuous.prodMk ?_ (Continuous.subtype_mk ?_ hto_mem)
    · rw [continuous_iff_continuousAt]
      rintro ⟨⟨i, ⟨w, hw⟩⟩, hne⟩
      have hi_cont : Continuous (fun x : {p : Fin g × seamChartTarget // ‖p.2.1‖ ≠ 1} ↦ x.1.1) :=
        continuous_fst.comp continuous_subtype_val
      by_cases hlt : ‖w‖ < 1
      · have ho : {x : {p : Fin g × seamChartTarget // ‖p.2.1‖ ≠ 1} | ‖x.1.2.1‖ < 1} ∈
            𝓝 (⟨(i, ⟨w, hw⟩), hne⟩) :=
          ((isOpen_lt continuous_norm continuous_const).preimage
            (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).mem_nhds hlt
        have hev : toIdx =ᶠ[𝓝 ⟨(i, ⟨w, hw⟩), hne⟩] fun x ↦
            (⟨2 * x.1.1.1, by omega⟩ : Fin (2 * g)) := by
          refine Filter.eventually_of_mem ho fun x hx ↦ ?_
          have hx' : ‖x.1.2.1‖ < 1 := hx
          dsimp only [toIdx]
          simp only [hx', ↓reduceIte]
        have hc : Continuous (fun x : {p : Fin g × seamChartTarget // ‖p.2.1‖ ≠ 1} ↦
            (⟨2 * x.1.1.1, by omega⟩ : Fin (2 * g))) :=
          (continuous_of_discreteTopology (f := fun k : Fin g ↦ (⟨2 * k.1, by omega⟩ :
            Fin (2 * g)))).comp hi_cont
        exact hc.continuousAt.congr hev.symm
      · have hgt : 1 < ‖w‖ := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
        have ho : {x : {p : Fin g × seamChartTarget // ‖p.2.1‖ ≠ 1} | 1 < ‖x.1.2.1‖} ∈
            𝓝 (⟨(i, ⟨w, hw⟩), hne⟩) :=
          ((isOpen_lt continuous_const continuous_norm).preimage
            (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).mem_nhds hgt
        have hev : toIdx =ᶠ[𝓝 ⟨(i, ⟨w, hw⟩), hne⟩] fun x ↦
            (⟨2 * x.1.1.1 + 1, by omega⟩ : Fin (2 * g)) := by
          refine Filter.eventually_of_mem ho fun x hx ↦ ?_
          have hx' : ¬ ‖x.1.2.1‖ < 1 := not_lt.mpr (le_of_lt hx)
          dsimp only [toIdx]
          simp only [hx', ↓reduceIte]
        have hc : Continuous (fun x : {p : Fin g × seamChartTarget // ‖p.2.1‖ ≠ 1} ↦
            (⟨2 * x.1.1.1 + 1, by omega⟩ : Fin (2 * g))) :=
          (continuous_of_discreteTopology (f := fun k : Fin g ↦ (⟨2 * k.1 + 1, by omega⟩ :
            Fin (2 * g)))).comp hi_cont
        exact hc.continuousAt.congr hev.symm
    · rw [continuous_iff_continuousAt]
      rintro ⟨⟨i, ⟨w, hw⟩⟩, hne⟩
      have hw_cont : Continuous (fun x : {p : Fin g × seamChartTarget // ‖p.2.1‖ ≠ 1} ↦ x.1.2.1) :=
        continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
      by_cases hlt : ‖w‖ < 1
      · have ho : {x : {p : Fin g × seamChartTarget // ‖p.2.1‖ ≠ 1} | ‖x.1.2.1‖ < 1} ∈
            𝓝 (⟨(i, ⟨w, hw⟩), hne⟩) :=
          ((isOpen_lt continuous_norm continuous_const).preimage hw_cont).mem_nhds hlt
        have hev : toComplex =ᶠ[𝓝 ⟨(i, ⟨w, hw⟩), hne⟩] fun x ↦ x.1.2.1 := by
          refine Filter.eventually_of_mem ho fun x hx ↦ ?_
          have hx' : ‖x.1.2.1‖ < 1 := hx
          dsimp only [toComplex]
          simp only [hx', ↓reduceIte]
        exact hw_cont.continuousAt.congr hev.symm
      · have hgt : 1 < ‖w‖ := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
        have ho : {x : {p : Fin g × seamChartTarget // ‖p.2.1‖ ≠ 1} | 1 < ‖x.1.2.1‖} ∈
            𝓝 (⟨(i, ⟨w, hw⟩), hne⟩) :=
          ((isOpen_lt continuous_const continuous_norm).preimage hw_cont).mem_nhds hgt
        have hev : toComplex =ᶠ[𝓝 ⟨(i, ⟨w, hw⟩), hne⟩] fun x ↦ (1 / 2 : ℂ) * x.1.2.1 := by
          refine Filter.eventually_of_mem ho fun x hx ↦ ?_
          have hx' : ¬ ‖x.1.2.1‖ < 1 := not_lt.mpr (le_of_lt hx)
          dsimp only [toComplex]
          simp only [hx', ↓reduceIte]
        exact (continuous_const.mul hw_cont).continuousAt.congr hev.symm
  have hfrom_cont : Continuous fromHalf := by
    refine Continuous.subtype_mk (Continuous.prodMk
      ((continuous_of_discreteTopology (f := fromIdx)).comp continuous_fst)
      (Continuous.subtype_mk ?_ fun y ↦ (hfrom_mem y).1)) (fun y ↦ (hfrom_mem y).2)
    rw [continuous_iff_continuousAt]
    rintro ⟨k, z⟩
    have ho : {y : Fin (2 * g) × A₀ | y.1 = k} ∈ 𝓝 (k, z) :=
      ((isOpen_discrete ({k} : Set (Fin (2 * g)))).preimage continuous_fst).mem_nhds rfl
    by_cases hk : k.1 % 2 = 0
    · have hev : fromComplex =ᶠ[𝓝 (k, z)] fun y : Fin (2 * g) × A₀ ↦ y.2.1 :=
        Filter.eventually_of_mem ho fun y hy ↦ by
          dsimp only [fromComplex]; rw [hy]; simp [hk]
      exact (continuous_subtype_val.comp continuous_snd).continuousAt.congr hev.symm
    · have hev : fromComplex =ᶠ[𝓝 (k, z)] fun y : Fin (2 * g) × A₀ ↦ (2 : ℂ) * y.2.1 :=
        Filter.eventually_of_mem ho fun y hy ↦ by
          dsimp only [fromComplex]; rw [hy]; simp [hk]
      exact (continuous_const.mul (continuous_subtype_val.comp continuous_snd)).continuousAt.congr
        hev.symm
  exact
    ({ toFun := toHalf
       invFun := fromHalf
       left_inv := hleft
       right_inv := hright
       continuous_toFun := hto_cont
       continuous_invFun := hfrom_cont } :
       {p : Fin g × seamChartTarget // ‖p.2.1‖ ≠ 1} ≃ₜ Fin (2 * g) × A₀).trans
      ((Homeomorph.refl (Fin (2 * g))).prodCongr eA₀)

private lemma homology_handleSeamUnion (g n : ℕ) :
    Module.Finite ℚ (SingH n ↥(⋃ i : Fin g, handleSeamSource g i)) ∧
      (n = 0 → Module.finrank ℚ (SingH n ↥(⋃ i : Fin g, handleSeamSource g i)) = g) ∧
      (n = 1 → Module.finrank ℚ (SingH n ↥(⋃ i : Fin g, handleSeamSource g i)) = g) ∧
      (2 ≤ n → IsZero (SingH n ↥(⋃ i : Fin g, handleSeamSource g i))) := by
  let e1 : ↥(⋃ i : Fin g, handleSeamSource g i) ≃ₜ
      Fin g × (Circle × Set.Ioo (1 / 2 : ℝ) 2) :=
    (handleSeamUnionHomeomorph g).trans
      ((Homeomorph.refl (Fin g)).prodCongr
        (annulusMidHomeomorphProd (1 / 2) 2 (by norm_num) (by norm_num)))
  let heq : ContinuousMap.HomotopyEquiv ↥(⋃ i : Fin g, handleSeamSource g i) (Fin g × Circle) :=
    e1.toHomotopyEquiv.trans
      ((ContinuousMap.HomotopyEquiv.refl (Fin g)).prodCongr
        (annulusTargetHomotopyEquivCircle (1 / 2) 2 (by norm_num)))
  let iso := (heq.singularHomologyIso QMod n).symm
  let leq := iso.toLinearEquiv
  obtain ⟨_, h0, h1, h2⟩ := homology_fin_prod_circle g n
  exact ⟨Module.Finite.equiv leq, fun hn ↦ leq.finrank_eq.symm.trans (h0 hn),
    fun hn ↦ leq.finrank_eq.symm.trans (h1 hn), fun hn ↦ (h2 hn).of_iso iso.symm⟩

private lemma homology_handleSeamInter (g n : ℕ) :
    Module.Finite ℚ (SingH n ↥((⋃ i : Fin g, handleSeamCurve g i)ᶜ ∩
        ⋃ i : Fin g, handleSeamSource g i)) ∧
      (n = 0 → Module.finrank ℚ (SingH n ↥((⋃ i : Fin g, handleSeamCurve g i)ᶜ ∩
        ⋃ i : Fin g, handleSeamSource g i)) = 2 * g) ∧
      (n = 1 → Module.finrank ℚ (SingH n ↥((⋃ i : Fin g, handleSeamCurve g i)ᶜ ∩
        ⋃ i : Fin g, handleSeamSource g i)) = 2 * g) ∧
      (2 ≤ n → IsZero (SingH n ↥((⋃ i : Fin g, handleSeamCurve g i)ᶜ ∩
        ⋃ i : Fin g, handleSeamSource g i))) := by
  let U : Set (HandleSurface g) := (⋃ i : Fin g, handleSeamCurve g i)ᶜ
  let V : Set (HandleSurface g) := ⋃ i : Fin g, handleSeamSource g i
  have hUV_eq : ∀ x : V, x.1 ∈ U ↔ ‖((handleSeamUnionHomeomorph g x).2 : ℂ)‖ ≠ 1 := fun x ↦ by
    set p := handleSeamUnionHomeomorph g x
    have hx_eq : x = (handleSeamUnionHomeomorph g).symm p :=
      ((handleSeamUnionHomeomorph g).symm_apply_apply x).symm
    have hp_val : p.2.1 = handleSeamChart g p.1 x.1 ∧ x.1 ∈ handleSeamSource g p.1 := by
      rw [hx_eq]
      dsimp only [handleSeamUnionHomeomorph]
      exact ⟨((handleSeamChart g p.1).right_inv p.2.2).symm,
        (handleSeamChart g p.1).map_target p.2.2⟩
    constructor
    · intro hxU hnorm
      apply hxU
      refine mem_iUnion.mpr ⟨p.1, (handleSeamCurve_eq_preimage_sphere g p.1 hp_val.2).mpr ?_⟩
      rwa [← hp_val.1]
    · intro hne hxC
      rcases mem_iUnion.mp hxC with ⟨j, hj⟩
      have hj_eq : j = p.1 := by
        by_contra hij
        exact Set.disjoint_left.mp (disjoint_handleSeamSource hij)
          (handleSeamCurve_subset_source g j hj) hp_val.2
      subst hj_eq
      apply hne
      rw [hp_val.1]
      exact (handleSeamCurve_eq_preimage_sphere g p.1 hp_val.2).mp hj
  let eUV : ↥(U ∩ V) ≃ₜ {p : Fin g × seamChartTarget // ‖p.2.1‖ ≠ 1} :=
    { toFun := fun x ↦ ⟨handleSeamUnionHomeomorph g ⟨x.1, x.2.2⟩,
        (hUV_eq ⟨x.1, x.2.2⟩).mp x.2.1⟩
      invFun := fun p ↦ ⟨((handleSeamUnionHomeomorph g).symm p.1).1,
        (hUV_eq ((handleSeamUnionHomeomorph g).symm p.1)).mpr (by
          simpa [(handleSeamUnionHomeomorph g).apply_symm_apply] using p.2),
        ((handleSeamUnionHomeomorph g).symm p.1).2⟩
      left_inv := fun x ↦ Subtype.ext <|
        congrArg (fun p : V ↦ p.1) ((handleSeamUnionHomeomorph g).symm_apply_apply ⟨x.1, x.2.2⟩)
      right_inv := fun p ↦ Subtype.ext ((handleSeamUnionHomeomorph g).apply_symm_apply p.1)
      continuous_toFun := Continuous.subtype_mk
        ((handleSeamUnionHomeomorph g).continuous.comp
          (Continuous.subtype_mk continuous_subtype_val _)) _
      continuous_invFun := Continuous.subtype_mk
        (continuous_subtype_val.comp ((handleSeamUnionHomeomorph g).symm.continuous.comp
          continuous_subtype_val)) _ }
  let heq : ContinuousMap.HomotopyEquiv ↥(U ∩ V) (Fin (2 * g) × Circle) :=
    (eUV.trans (seamComplSphereHomeomorph g)).toHomotopyEquiv.trans
      ((ContinuousMap.HomotopyEquiv.refl (Fin (2 * g))).prodCongr
        (annulusTargetHomotopyEquivCircle (1 / 2) 1 (by norm_num)))
  let iso := (heq.singularHomologyIso QMod n).symm
  let leq := iso.toLinearEquiv
  obtain ⟨_, h0, h1, h2⟩ := homology_fin_prod_circle (2 * g) n
  exact ⟨Module.Finite.equiv leq, fun hn ↦ leq.finrank_eq.symm.trans (h0 hn),
    fun hn ↦ leq.finrank_eq.symm.trans (h1 hn), fun hn ↦ (h2 hn).of_iso iso.symm⟩

/-- **First rational Betti number of `HandleSurface g`**:
`Module.finrank ℚ H₁(HandleSurface g; ℚ) = 2 * g`. -/
theorem finrank_singularHomology_handleSurface_one (g : ℕ) :
    Module.finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of (HandleSurface g))) = 2 * g := by
  by_cases hg0 : g = 0
  · subst hg0
    let e := handleSurfaceZeroHomeomorphOnePoint.trans onePointComplexHomeomorphTopCatSphereTwo
    let leq := (e.toHomotopyEquiv.singularHomologyIso QMod 1).toLinearEquiv
    rw [leq.finrank_eq, ModuleCat.finrank_singularHomology_sphere QMod 2 1]
    simp
  · have hg1 : 1 ≤ g := Nat.pos_of_ne_zero hg0
    let X : Type := HandleSurface g
    let U : Set X := (⋃ i : Fin g, handleSeamCurve g i)ᶜ
    let V : Set X := ⋃ i : Fin g, handleSeamSource g i
    have hU_open : IsOpen U := isOpen_compl_iUnion_handleSeamCurve g
    have hV_open : IsOpen V := isOpen_iUnion fun i ↦ isOpen_handleSeamSource g i
    have hUV_eq : U ∪ V = Set.univ := by
      ext x
      simp only [Set.mem_union, Set.mem_univ, iff_true, U, V, Set.mem_compl_iff, Set.mem_iUnion]
      by_cases hx : ∃ i : Fin g, x ∈ handleSeamCurve g i
      · rcases hx with ⟨i, hi⟩
        exact Or.inr ⟨i, handleSeamCurve_subset_source g i hi⟩
      · exact Or.inl hx
    let isoU : ∀ n, SingH n U ≅ SingH n ↥(complDisks (2 * g)) := fun n ↦
      (handleComplSeamsHomeomorph g).toHomotopyEquiv.singularHomologyIso QMod n
    have h2g : 2 * g = (2 * g - 1) + 1 := by omega
    have hU_sum : ∀ n,
        Module.Finite ℚ (SingH n U) ∧
        (n = 0 → Module.finrank ℚ (SingH n U) = 1) ∧
        (n = 1 → Module.finrank ℚ (SingH n U) = 2 * g - 1) ∧
        (2 ≤ n → IsZero (SingH n U)) := fun n ↦ by
      have hcd := homology_complDisks_succ (2 * g - 1) n
      have hcd' : Module.Finite ℚ (SingH n ↥(complDisks (2 * g))) ∧
          (n = 0 → Module.finrank ℚ (SingH n ↥(complDisks (2 * g))) = 1) ∧
          (n = 1 → Module.finrank ℚ (SingH n ↥(complDisks (2 * g))) = 2 * g - 1) ∧
          (2 ≤ n → IsZero (SingH n ↥(complDisks (2 * g)))) := h2g ▸ hcd
      have : Module.Finite ℚ (SingH n ↥(complDisks (2 * g))) := hcd'.1
      let leq := (isoU n).toLinearEquiv
      exact ⟨Module.Finite.equiv leq.symm, fun hn ↦ leq.finrank_eq.trans (hcd'.2.1 hn),
        fun hn ↦ leq.finrank_eq.trans (hcd'.2.2.1 hn), fun hn ↦ (hcd'.2.2.2 hn).of_iso (isoU n)⟩
    have hX0 : Module.Finite ℚ (SingH 0 X) ∧ Module.finrank ℚ (SingH 0 X) = 1 :=
      finrank_singularHomology_zero_of_pathConnected X
    have hX2_leq : ℚ ≃ₗ[ℚ] SingH 2 X :=
      (handleSurfaceOrientation g).rationalFundamentalClassEquiv Complex.finrank_real_complex
    have hX2_fin : Module.Finite ℚ (SingH 2 X) := Module.Finite.equiv hX2_leq
    have hX2_rk : Module.finrank ℚ (SingH 2 X) = 1 :=
      hX2_leq.finrank_eq.symm.trans (Module.finrank_self ℚ)
    have hX_ge3 : ∀ n, 3 ≤ n → IsZero (SingH n X) := fun n hn ↦
      TauCeti.isZero_singularHomology_of_compactSpace QMod Complex.finrank_real_complex (by omega)
    have hX1_fin : Module.Finite ℚ (SingH 1 X) := by
      let δ := TopCat.mayerVietorisδ (X := TopCat.of X) QMod hU_open hV_open hUV_eq 1 0
      let fFrom := SSet.mayerVietorisFromBiprod QMod
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V))) 1
      have hex3 := TopCat.mayerVietoris_exact₃ (X := TopCat.of X) QMod hU_open hV_open hUV_eq 1 0
      have : Module.Finite ℚ (SingH 1 U) := (hU_sum 1).1
      have : Module.Finite ℚ (SingH 1 V) := (homology_handleSeamUnion g 1).1
      have : Module.Finite ℚ ↥((TopCat.toSSet.obj (TopCat.of ↥(U ∩ V))).homology QMod 0) :=
        (homology_handleSeamInter g 0).1
      have hbip_fin : Module.Finite ℚ ↥((TopCat.toSSet.obj (TopCat.of U)).homology QMod 1 ⊞
          (TopCat.toSSet.obj (TopCat.of V)).homology QMod 1 : ModuleCat.{0} ℚ) :=
        Module.Finite.equiv (ModuleCat.biprodIsoProd (SingH 1 U) (SingH 1 V)).symm.toLinearEquiv
      have hker_fin : Module.Finite ℚ (LinearMap.ker δ.hom) := by
        rw [← hex3.moduleCat_range_eq_ker]
        exact Module.Finite.range fFrom.hom
      have : Module.Finite ℚ (LinearMap.range δ.hom) := inferInstance
      have hquot_fin : Module.Finite ℚ
          (↥((TopCat.toSSet.obj (TopCat.of X)).homology QMod 1) ⧸ LinearMap.ker δ.hom) :=
        Module.Finite.equiv (LinearMap.quotKerEquivRange δ.hom).symm
      change Module.Finite ℚ ↥((TopCat.toSSet.obj (TopCat.of X)).homology QMod 1)
      exact Module.Finite.of_submodule_quotient (LinearMap.ker δ.hom)
    have : ∀ n, Module.Finite ℚ (SingH n ↥(U ∩ V)) := fun n ↦ (homology_handleSeamInter g n).1
    have : ∀ n, Module.Finite ℚ (SingH n U) := fun n ↦ (hU_sum n).1
    have : ∀ n, Module.Finite ℚ (SingH n V) := fun n ↦ (homology_handleSeamUnion g n).1
    have : ∀ n, Module.Finite ℚ (SingH n X) := fun n ↦ by
      match n with
      | 0 => exact hX0.1
      | 1 => exact hX1_fin
      | 2 => exact hX2_fin
      | k + 3 => exact finite_of_isZero_mod (hX_ge3 (k + 3) (by omega))
    have hfin_supp : (Function.support fun n ↦
        Module.finrank ℚ (SingH n ↥(U ∩ V))).Finite := by
      refine (Finset.finite_toSet (Finset.range 2)).subset fun n hn ↦ ?_
      rw [Function.mem_support] at hn
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      exact hn (ModuleCat.finrank_eq_zero_of_isZero
        ((homology_handleSeamInter g n).2.2.2 (by omega)))
    have hmv := TauCeti.finsum_finrank_singularHomology_mayerVietoris
      (X := TopCat.of X) hU_open hV_open hUV_eq ℚ hfin_supp
    let F : ℕ → ℤ := fun n ↦ (-1 : ℤ) ^ n *
      ((Module.finrank ℚ (SingH n ↥(U ∩ V)) : ℤ) -
        (Module.finrank ℚ (SingH n U) + Module.finrank ℚ (SingH n V) : ℕ) +
        Module.finrank ℚ (SingH n X))
    have hF_supp : Function.support F ⊆ (Finset.range 3 : Set ℕ) := by
      intro n hn
      rw [Function.mem_support] at hn
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      have hge3 : 3 ≤ n := by omega
      have h0_uv : Module.finrank ℚ (SingH n ↥(U ∩ V)) = 0 :=
        ModuleCat.finrank_eq_zero_of_isZero ((homology_handleSeamInter g n).2.2.2 (by omega))
      have h0_u : Module.finrank ℚ (SingH n U) = 0 :=
        ModuleCat.finrank_eq_zero_of_isZero ((hU_sum n).2.2.2 (by omega))
      have h0_v : Module.finrank ℚ (SingH n V) = 0 :=
        ModuleCat.finrank_eq_zero_of_isZero ((homology_handleSeamUnion g n).2.2.2 (by omega))
      have h0_x : Module.finrank ℚ (SingH n X) = 0 :=
        ModuleCat.finrank_eq_zero_of_isZero (hX_ge3 n hge3)
      apply hn
      dsimp only [F]
      simp [h0_uv, h0_u, h0_v, h0_x]
    have hsum : ∑ n ∈ Finset.range 3, F n = 0 := by
      rw [← finsum_eq_sum_of_support_subset F hF_supp]
      exact hmv
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
    have hF0 : F 0 = (g : ℤ) := by
      dsimp only [F]
      rw [(homology_handleSeamInter g 0).2.1 rfl, (hU_sum 0).2.1 rfl,
        (homology_handleSeamUnion g 0).2.1 rfl, hX0.2]
      push_cast; ring
    have hF1 : F 1 = ((g : ℤ) - 1) - (Module.finrank ℚ (SingH 1 X) : ℤ) := by
      dsimp only [F]
      rw [(homology_handleSeamInter g 1).2.2.1 rfl, (hU_sum 1).2.2.1 rfl,
        (homology_handleSeamUnion g 1).2.2.1 rfl]
      have hcast : ((2 * g - 1 : ℕ) : ℤ) = 2 * (g : ℤ) - 1 := by omega
      push_cast; rw [hcast]; ring
    have hF2 : F 2 = 1 := by
      dsimp only [F]
      have h0_uv : Module.finrank ℚ (SingH 2 ↥(U ∩ V)) = 0 :=
        ModuleCat.finrank_eq_zero_of_isZero ((homology_handleSeamInter g 2).2.2.2 le_rfl)
      have h0_u : Module.finrank ℚ (SingH 2 U) = 0 :=
        ModuleCat.finrank_eq_zero_of_isZero ((hU_sum 2).2.2.2 le_rfl)
      have h0_v : Module.finrank ℚ (SingH 2 V) = 0 :=
        ModuleCat.finrank_eq_zero_of_isZero ((homology_handleSeamUnion g 2).2.2.2 le_rfl)
      rw [h0_uv, h0_u, h0_v, hX2_rk]
      norm_num
    have hgoal : (Module.finrank ℚ (SingH 1 X) : ℤ) = 2 * (g : ℤ) := by
      rw [hF0, hF1, hF2] at hsum
      omega
    exact_mod_cast hgoal

/-- The homological surface genus of `HandleSurface g` is `g`. -/
@[simp]
theorem surfaceGenus_handleSurface (g : ℕ) : TauCeti.surfaceGenus (HandleSurface g) = g := by
  rw [TauCeti.surfaceGenus_def, finrank_singularHomology_handleSurface_one g]
  omega

/-- For `2 ≤ g`, the concrete genus-`g` handle surface `HandleSurface g` is homeomorphic to the
hyperbolic surface `HyperbolicSurface g hg`. -/
theorem exists_hyperbolicSurface_homeomorph_handleSurface {g : ℕ} (hg : 2 ≤ g) :
    Nonempty (HandleSurface g ≃ₜ HyperbolicSurface g hg) := by
  have hg_pos : 1 ≤ TauCeti.surfaceGenus (HandleSurface g) := by
    rw [surfaceGenus_handleSurface g]; omega
  rcases Homeomorph.MappingClassGroup.exists_torus_or_hyperbolicSurface_homeomorph
      Complex.finrank_real_complex (nonempty_homologicalOrientation_handleSurface g) hg_pos with
      ⟨⟨eT⟩⟩ | ⟨g', hg2', ⟨eH⟩⟩
  · have hEq : TauCeti.surfaceGenus (HandleSurface g) = TauCeti.surfaceGenus (Circle × Circle) :=
      eT.surfaceGenus_eq
    rw [surfaceGenus_handleSurface g, TauCeti.surfaceGenus_circle_prod_circle] at hEq
    omega
  · have hEq : TauCeti.surfaceGenus (HandleSurface g) =
        TauCeti.surfaceGenus (TauCeti.UpperHalfPlane.HyperbolicSurface hg2') :=
      eH.surfaceGenus_eq
    rw [surfaceGenus_handleSurface g,
      TauCeti.UpperHalfPlane.surfaceGenus_hyperbolicSurface hg2'] at hEq
    subst hEq
    exact ⟨eH.trans (hyperbolicSurfaceEquivRealization g hg).symm⟩

end HandleSurfaceHomology

end TopologicalSpace
