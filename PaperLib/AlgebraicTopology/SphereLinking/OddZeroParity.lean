module

public import PaperLib.AlgebraicTopology.Sphere.Degree
public import PaperLib.AlgebraicTopology.SphereLinking.RadialCone
public import Mathlib.Data.ZMod.Basic

import PaperLib.AlgebraicTopology.SphereLinking.BorsukOddDegree
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex

/-!
# Antipodal Zero-Pair Parity for Continuous Odd Maps on Spheres

This module establishes the antipodal zero-pair parity theorems for continuous odd maps
`G : Σ → ℝ^m` defined on a topological space `Σ` equipped with an involution `ι` equivariantly
homeomorphic to `SphereModel m` (`Θ (ι z) = -Θ z`), whose zero set splits into antipodal pairs
`Z₀ ⊔ ι '' Z₀`:

1. **Radial-cone degree bridge**: for every continuous `g : C(SphereModel m, SphereModel m)`,
   the homogeneous radial cone `radialCone (Subtype.val ∘ g) : ℝ^{m+1} → ℝ^{m+1}` is proper and
   its homological mapping degree equals `g.sphereDegree`.
2. **Local-homeomorphism zero-pair parity**: if `G` is a local homeomorphism at every point of
   `Z₀`, then `(Z₀.card : ZMod 2) = 1` and `Odd Z₀.card`.
3. **Local-linear-homotopy zero-pair parity**: if around every `z₀ ∈ Z₀`, `G` in a local chart is
   zero-free-punctured homotopic on a ball to an invertible linear map `M : ℝ^m ≃L[ℝ] ℝ^m`, then
   `(Z₀.card : ZMod 2) = 1` and `Odd Z₀.card`.
4. **Non-vacuity and sharpness benchmarks**: an explicit `m = 1` linear coordinate projection
   witnessing joint satisfiability (`Z₀.card = 1`), and an even circle map `x₀² - 1 / 2` with
   `2` antipodal zero pairs (`Even 2`) showing oddness of `G` is essential.

## Main declarations

- `AlgebraicTopology.norm_radialCone_sphereModel`,
  `AlgebraicTopology.isProperMap_radialCone_sphereModel`,
  `AlgebraicTopology.degree_radialCone_sphereModel`: norm preservation, properness, and homological
  degree equality `o.degree o hE (radialCone g) = g.sphereDegree`.
- `AlgebraicTopology.card_antipodalZeroPairs_zmod2_eq_one_of_isLocalHomeomorph`,
  `AlgebraicTopology.odd_card_antipodalZeroPairs_of_isLocalHomeomorph`: antipodal zero-pair parity
  under the local-homeomorphism hypothesis.
- `AlgebraicTopology.card_antipodalZeroPairs_zmod2_eq_one_of_localLinearHomotopy`,
  `AlgebraicTopology.odd_card_antipodalZeroPairs_of_localLinearHomotopy`: antipodal zero-pair
  parity under local homotopies to invertible linear maps.
- `AlgebraicTopology.circleCoordZeroMap`, `AlgebraicTopology.circleCoordZeroMap_def`,
  `AlgebraicTopology.circleCoordZeroMap_apply`, `AlgebraicTopology.circleCoordZero_witness`:
  non-vacuity witness on `S¹`.
- `AlgebraicTopology.circleEvenZeroMap`, `AlgebraicTopology.circleEvenZeroMap_def`,
  `AlgebraicTopology.circleEvenZeroMap_apply`,
  `AlgebraicTopology.circleEvenZero_counterexample`: sharpness counterexample on `S¹`.
-/

public section

noncomputable section

open CategoryTheory Filter Metric Module Set Topology
open scoped unitInterval

namespace AlgebraicTopology

/-! ### 1. Properness and homological degree of radial cones on `SphereModel` -/

section RadialConeDegree

/-- Radial cone extension of a sphere-valued map preserves Euclidean norms. -/
theorem norm_radialCone_sphereModel {d d' : ℕ} (g : SphereModel d → SphereModel d')
    (u : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖radialCone (Subtype.val ∘ g) u‖ = ‖u‖ := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [radialCone_of_ne_zero _ hu, Function.comp_apply, norm_smul,
      Real.norm_of_nonneg (norm_nonneg u), mem_sphere_zero_iff_norm.mp (g _).2, mul_one]

/-- The radial cone extension of a continuous map `SphereModel d → SphereModel d'` is a proper
map `ℝ^{d+1} → ℝ^{d'+1}`. -/
theorem isProperMap_radialCone_sphereModel {d d' : ℕ} (g : C(SphereModel d, SphereModel d')) :
    IsProperMap (radialCone (Subtype.val ∘ g)) := by
  have hcont : Continuous (radialCone (Subtype.val ∘ g)) :=
    continuous_radialCone (continuous_subtype_val.comp g.continuous)
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hcont, fun K hK ↦ ?_⟩
  obtain ⟨B, _, hB⟩ := hK.isBounded.exists_pos_norm_le
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) B).of_isClosed_subset
    (hK.isClosed.preimage hcont) fun u hu ↦ ?_
  rw [mem_closedBall_zero_iff, ← norm_radialCone_sphereModel g u]
  exact hB _ hu

/-- **Radial-cone degree theorem**: for any continuous self-map `g` of `SphereModel m` and any
homological orientation `o` of `ℝ^{m+1}`, the proper homological degree of the radial cone
extension of `g` equals `g.sphereDegree`. -/
theorem degree_radialCone_sphereModel {m : ℕ}
    (o : TauCeti.HomologicalOrientation (EuclideanSpace ℝ (Fin (m + 1)))
      (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
    (hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1)
    (g : C(SphereModel m, SphereModel m)) :
    o.degree o hE
      ⟨radialCone (Subtype.val ∘ g),
        continuous_radialCone (continuous_subtype_val.comp g.continuous)⟩ =
      g.sphereDegree := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let R : C(E, E) :=
    ⟨radialCone (Subtype.val ∘ g), continuous_radialCone (continuous_subtype_val.comp g.continuous)⟩
  have hR_prop : IsProperMap R := isProperMap_radialCone_sphereModel g
  have hfib : R ⁻¹' {0} = {0} := by
    ext u
    simp only [mem_preimage, mem_singleton_iff]
    rw [← norm_eq_zero, show ‖R u‖ = ‖u‖ from norm_radialCone_sphereModel g u, norm_eq_zero]
  have hfib_sub : R ⁻¹' {0} ⊆ {0} := hfib.subset
  have h0_sub : {0} ⊆ R ⁻¹' {0} := hfib.symm.subset
  let A := ModuleCat.of ℤ (ULift.{0} ℤ)
  let φ := OpenPartialHomeomorph.refl E
  have h0_src : (0 : E) ∈ φ.source := Set.mem_univ 0
  let iso := TauCeti.singularHomologyComplSingletonIso A φ h0_src m
  let f_pair : TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E)) ⟶
      TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E)) :=
    TopPair.ofSubsetMap (TopCat.ofHom R)
      ((Set.mapsTo_preimage _ _).mono_left (Set.compl_subset_compl.2 hfib_sub))
  let ρ : (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E))).snd ⟶ TopCat.of (SphereModel m) :=
    TopCat.ofHom (TauCeti.complSingletonHomotopyEquivSphere (0 : E)).toFun
  have hsq : TopPair.Hom.snd f_pair ≫ ρ = ρ ≫ TopCat.ofHom g := by
    refine TopCat.ext fun z ↦ Subtype.ext ?_
    let z₀ : ↥({0}ᶜ : Set E) := z
    have hz : z₀.1 ≠ 0 := z₀.2
    have hsub : (TauCeti.complSingletonHomotopyEquivSphere (0 : E)).toFun z₀ =
        ⟨‖z₀.1‖⁻¹ • z₀.1, norm_inv_smul_mem_sphereModel hz⟩ := Subtype.ext <| by
      simp [sub_zero]
    have hf_snd : (TopPair.Hom.snd f_pair z).1 = radialCone (Subtype.val ∘ g) z₀.1 :=
      TopPair.ofSubsetMap_snd_apply _ _ z
    erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    refine (TauCeti.coe_complSingletonHomotopyEquivSphere_apply (0 : E) _).trans ?_
    rw [hf_snd, sub_zero, norm_radialCone_sphereModel g z₀.1]
    change ‖z₀.1‖⁻¹ • radialCone (Subtype.val ∘ g) z₀.1 =
      (g ((TauCeti.complSingletonHomotopyEquivSphere (0 : E)).toFun z₀) : E)
    rw [radialCone_of_ne_zero _ hz, Function.comp_apply,
      inv_smul_smul₀ (norm_ne_zero_iff.mpr hz), hsub]
  have hiso_hom : iso.hom =
      (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E))).reducedSingularHomologyδ A m ≫
        (TauCeti.reducedSingularHomologyFunctor A m).map ρ := by
    rw [TauCeti.singularHomologyComplSingletonIso_hom,
      TauCeti.singularHomologyComplSingletonIsoOfChart_refl, Iso.refl_hom]
    erw [Category.id_comp]
  have hloc_comm : TauCeti.localHomologyMap A R hfib_sub (m + 1) ≫ iso.hom =
      iso.hom ≫ (TauCeti.reducedSingularHomologyFunctor A m).map (TopCat.ofHom g) := by
    rw [TauCeti.localHomologyMap_def, hiso_hom, ← Category.assoc]
    erw [← TopPair.reducedSingularHomologyδ_naturality]
    rw [Category.assoc, Category.assoc]
    congr 1
    exact ((TauCeti.reducedSingularHomologyFunctor A m).map_comp _ _).symm.trans
      ((congrArg ((TauCeti.reducedSingularHomologyFunctor A m).map) hsq).trans
        ((TauCeti.reducedSingularHomologyFunctor A m).map_comp _ _))
  have hdeg_map : (TauCeti.reducedSingularHomologyFunctor A m).map (TopCat.ofHom g) =
      g.sphereDegree • 𝟙 _ :=
    g.reducedSingularHomologyFunctor_map_eq_sphereDegree_smul hE
  have hloc_smul : TauCeti.localHomologyMap A R hfib_sub (m + 1) = g.sphereDegree • 𝟙 _ := by
    rw [← cancel_mono iso.hom, hloc_comm, hdeg_map, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
      Category.comp_id, Category.id_comp]
  refine (o.degree_eq_iff o hE hE hR_prop isCompact_singleton (Set.singleton_nonempty 0)).mpr ?_
  have hres := TauCeti.localHomologyRestriction_comp_localHomologyMap A h0_sub hfib_sub (m + 1)
    (j := R)
  have hfc := o.localHomologyRestriction_fundamentalClassOn_of_subset hE
    (hR_prop.isCompact_preimage isCompact_singleton) isCompact_singleton h0_sub
  calc
    TauCeti.localHomologyMap A R (subset_refl _) (m + 1)
        (o.fundamentalClassOn hE (hR_prop.isCompact_preimage isCompact_singleton))
      = (TauCeti.localHomologyRestriction A h0_sub (m + 1) ≫
          TauCeti.localHomologyMap A R hfib_sub (m + 1))
          (o.fundamentalClassOn hE (hR_prop.isCompact_preimage isCompact_singleton)) := by
        rw [hres]
    _ = TauCeti.localHomologyMap A R hfib_sub (m + 1)
          (o.fundamentalClassOn hE isCompact_singleton) := by
        rw [ModuleCat.comp_apply, hfc]
    _ = g.sphereDegree • o.fundamentalClassOn hE isCompact_singleton := by
        rw [hloc_smul]
        rfl

end RadialConeDegree

/-! ### 2. Coordinate splitting, core zero-parity theorem, and odd bump functions -/

section CoreParity

private lemma zmod2_neg_eq_self (a : ZMod 2) : -a = a := by
  fin_cases a <;> rfl

private lemma intCast_zmod2_eq_one_of_eq_one_or_neg_one {d : ℤ} (h : d = 1 ∨ d = -1) :
    (d : ZMod 2) = 1 := by
  rcases h with rfl | rfl
  · rfl
  · rw [Int.cast_neg, Int.cast_one, zmod2_neg_eq_self]

private lemma odd_of_zmod2_eq_one {n : ℕ} (h : (n : ZMod 2) = 1) : Odd n := by
  refine Nat.not_even_iff_odd.mp (even_iff_two_dvd.not.mpr fun hdvd ↦ ?_)
  have h0 : (n : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff n 2).mpr hdvd
  exact one_ne_zero (h.symm.trans h0)

private def snocLinearEquiv (m : ℕ) :
    (EuclideanSpace ℝ (Fin m) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toFun p := WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) p.1.ofLp p.2)
  invFun y := (WithLp.toLp 2 (Fin.init y.ofLp), y.ofLp (Fin.last m))
  left_inv p := by
    apply Prod.ext
    · ext i
      change Fin.init (Fin.snoc (α := fun _ ↦ ℝ) p.1.ofLp p.2) i = p.1.ofLp i
      rw [Fin.init_snoc]
    · simp
  right_inv y := by
    ext i
    change Fin.snoc (α := fun _ ↦ ℝ) (Fin.init y.ofLp) (y.ofLp (Fin.last m)) i = y.ofLp i
    rw [Fin.snoc_init_self]
  map_add' p q := by
    ext i
    change Fin.snoc (α := fun _ ↦ ℝ) (p.1.ofLp + q.1.ofLp) (p.2 + q.2) i =
      Fin.snoc (α := fun _ ↦ ℝ) p.1.ofLp p.2 i + Fin.snoc (α := fun _ ↦ ℝ) q.1.ofLp q.2 i
    refine Fin.lastCases ?_ ?_ i <;> simp
  map_smul' c p := by
    ext i
    change Fin.snoc (α := fun _ ↦ ℝ) (c • p.1.ofLp) (c * p.2) i =
      c * Fin.snoc (α := fun _ ↦ ℝ) p.1.ofLp p.2 i
    refine Fin.lastCases ?_ ?_ i <;> simp

private def snocEquiv (m : ℕ) :
    (EuclideanSpace ℝ (Fin m) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  (snocLinearEquiv m).toContinuousLinearEquiv

private def northPole (m : ℕ) : SphereModel m :=
  ⟨EuclideanSpace.single (Fin.last m) 1, by simp⟩

private lemma northPole_eq_snocEquiv (m : ℕ) :
    (northPole m : EuclideanSpace ℝ (Fin (m + 1))) = snocEquiv m (0, 1) := by
  ext i
  change (EuclideanSpace.single (Fin.last m) (1 : ℝ)).ofLp i =
    Fin.snoc (α := fun _ ↦ ℝ) 0 1 i
  refine Fin.lastCases ?_ ?_ i
  · simp [EuclideanSpace.single]
  · intro j
    simp [EuclideanSpace.single, Fin.castSucc_ne_last]

private lemma snocEquiv_ne_zero_of_one (m : ℕ) (w : EuclideanSpace ℝ (Fin m)) :
    snocEquiv m (w, 1) ≠ 0 := by
  intro h0
  have h1 := congrArg (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ y.ofLp (Fin.last m)) h0
  change Fin.snoc (α := fun _ ↦ ℝ) w.ofLp 1 (Fin.last m) = 0 at h1
  simp at h1

private lemma normalizeToSphere_snocEquiv_eq_northPole_iff {m : ℕ}
    {F : SphereModel m → EuclideanSpace ℝ (Fin m) × ℝ}
    (hF_cont : Continuous F) (hF_ne : ∀ z, F z ≠ 0) (z : SphereModel m) :
    ContinuousMap.normalizeToSphere (snocEquiv m) F hF_cont hF_ne z = northPole m ↔
      (F z).1 = 0 ∧ 0 < (F z).2 := by
  constructor
  · intro hz
    have hval := congrArg Subtype.val hz
    rw [ContinuousMap.coe_normalizeToSphere_apply, northPole_eq_snocEquiv] at hval
    have hpos : 0 < ‖snocEquiv m (F z)‖ :=
      norm_pos_iff.mpr ((snocEquiv m).map_eq_zero_iff.not.mpr (hF_ne z))
    have hinv : ‖snocEquiv m (F z)‖⁻¹ • F z = (0, 1) := (snocEquiv m).injective <| by
      rw [map_smul]; exact hval
    have h1 : ‖snocEquiv m (F z)‖⁻¹ • (F z).1 = 0 := congrArg Prod.fst hinv
    have h2 : ‖snocEquiv m (F z)‖⁻¹ * (F z).2 = 1 := congrArg Prod.snd hinv
    refine ⟨(smul_eq_zero.mp h1).resolve_left (inv_ne_zero hpos.ne'), ?_⟩
    have h2_eq : (F z).2 = ‖snocEquiv m (F z)‖ := by
      rw [← one_mul (F z).2, ← mul_inv_cancel₀ hpos.ne', mul_assoc, h2, mul_one]
    linarith
  · rintro ⟨h1, h2⟩
    apply Subtype.ext
    rw [ContinuousMap.coe_normalizeToSphere_apply, northPole_eq_snocEquiv]
    have hF_eq : F z = (F z).2 • ((0 : EuclideanSpace ℝ (Fin m)), (1 : ℝ)) := by
      ext <;> simp [h1]
    have hnorm1 : ‖snocEquiv m (0, 1)‖ = 1 := by
      rw [← northPole_eq_snocEquiv]
      exact mem_sphere_zero_iff_norm.mp (northPole m).2
    rw [hF_eq, map_smul, norm_smul, Real.norm_of_nonneg h2.le, hnorm1, mul_one,
      inv_smul_smul₀ h2.ne']

private lemma isLocalHomeomorphOn_radialCone_normalizeToSphere {m : ℕ}
    {G₁ : SphereModel m → EuclideanSpace ℝ (Fin m)} {h : SphereModel m → ℝ}
    (hG₁_cont : Continuous G₁) (hh_cont : Continuous h)
    (hGH_ne : ∀ z, (G₁ z, h z) ≠ 0)
    (Z₀ : Finset (SphereModel m))
    (hZ₀_one : ∀ z₀ ∈ Z₀, h =ᶠ[𝓝 z₀] (fun _ ↦ 1))
    (hloc : IsLocalHomeomorphOn G₁ (Z₀ : Set (SphereModel m))) :
    IsLocalHomeomorphOn
      (radialCone (Subtype.val ∘
        ContinuousMap.normalizeToSphere (snocEquiv m) (fun z ↦ (G₁ z, h z))
          (hG₁_cont.prodMk hh_cont) hGH_ne))
      (Subtype.val '' (Z₀ : Set (SphereModel m))) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let Ĝ := ContinuousMap.normalizeToSphere (snocEquiv m) (fun z ↦ (G₁ z, h z))
    (hG₁_cont.prodMk hh_cont) hGH_ne
  let R := radialCone (Subtype.val ∘ Ĝ)
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
  rintro _ ⟨z₀, hz₀, rfl⟩
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict] at hloc
  obtain ⟨U₁, hU₁_nhds, hU₁_emb⟩ := hloc z₀ hz₀
  obtain ⟨V₂, hV₂_eq, hV₂_open, hz₀V₂⟩ := _root_.eventually_nhds_iff.mp (hZ₀_one z₀ hz₀)
  let V : Set (SphereModel m) := interior U₁ ∩ V₂
  have hV_open : IsOpen V := isOpen_interior.inter hV₂_open
  have hz₀V : z₀ ∈ V := ⟨mem_interior_iff_mem_nhds.mpr hU₁_nhds, hz₀V₂⟩
  have hVG₁_emb : Topology.IsOpenEmbedding (V.domRestrict G₁) := by
    refine hU₁_emb.comp
      ⟨Topology.IsEmbedding.inclusion (inter_subset_left.trans interior_subset), ?_⟩
    rw [Set.range_inclusion]
    exact hV_open.preimage continuous_subtype_val
  let Φ_pol := homeomorphUnitSphereProd E
  let W : Set E := {u : E | ∃ hu : u ∈ ({0}ᶜ : Set E), Φ_pol ⟨u, hu⟩ ∈ V ×ˢ Set.univ}
  have hW_eq_img : W = Subtype.val '' (Φ_pol ⁻¹' (V ×ˢ Set.univ)) := by
    ext u
    simp only [W, Set.mem_ofPred_eq, Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨hu, hmem⟩ ↦ ⟨⟨u, hu⟩, hmem, rfl⟩,
      by rintro ⟨⟨x, hx⟩, hmem, rfl⟩; exact ⟨hx, hmem⟩⟩
  have hW_open : IsOpen W := by
    rw [hW_eq_img]
    exact isOpen_compl_singleton.isOpenMap_subtype_val _
      ((hV_open.prod isOpen_univ).preimage Φ_pol.continuous)
  have hz₀_ne : (z₀ : E) ∈ ({0}ᶜ : Set E) := by
    intro h0
    have hnorm := mem_sphere_zero_iff_norm.mp z₀.2
    rw [Set.mem_singleton_iff.mp h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hΦ_z₀ : Φ_pol ⟨z₀.1, hz₀_ne⟩ = (z₀, ⟨1, Set.mem_Ioi.mpr zero_lt_one⟩) := by
    ext1
    · apply Subtype.ext; simp [Φ_pol, mem_sphere_zero_iff_norm.mp z₀.2]
    · apply Subtype.ext; simp [Φ_pol, mem_sphere_zero_iff_norm.mp z₀.2]
  have hz₀W : (z₀ : E) ∈ W := ⟨hz₀_ne, by simp [hΦ_z₀, hz₀V]⟩
  let θ : ↥W ≃ₜ (↥(Set.Ioi (0 : ℝ)) × ↥V) :=
    { toFun := fun u ↦
        ((Φ_pol ⟨u.1, u.2.choose⟩).2, ⟨(Φ_pol ⟨u.1, u.2.choose⟩).1, u.2.choose_spec.1⟩)
      invFun := fun p ↦
        ⟨(Φ_pol.symm (p.2.1, p.1)).1,
          ⟨(Φ_pol.symm (p.2.1, p.1)).2, by simp [p.2.2]⟩⟩
      left_inv := fun u ↦ by
        apply Subtype.ext
        change (Φ_pol.symm ((Φ_pol ⟨u.1, u.2.choose⟩).1, (Φ_pol ⟨u.1, u.2.choose⟩).2)).1 = u.1
        rw [Prod.mk.eta, Φ_pol.symm_apply_apply]
      right_inv := fun ⟨r, z⟩ ↦ by
        have hEq : Φ_pol (Φ_pol.symm (z.1, r)) = (z.1, r) := Φ_pol.apply_symm_apply _
        ext1
        · exact congrArg Prod.snd hEq
        · exact Subtype.ext (congrArg Prod.fst hEq)
      continuous_toFun := by
        have hsub : Continuous (fun u : ↥W ↦ (⟨u.1, u.2.choose⟩ : ({0}ᶜ : Set E))) :=
          continuous_subtype_val.subtype_mk _
        have hΦu := Φ_pol.continuous.comp hsub
        exact (continuous_snd.comp hΦu).prodMk ((continuous_fst.comp hΦu).subtype_mk _)
      continuous_invFun := by
        refine (continuous_subtype_val.comp (Φ_pol.symm.continuous.comp ?_)).subtype_mk _
        exact (continuous_subtype_val.comp continuous_snd).prodMk continuous_fst }
  let U_target : Set E := {y : E | 0 < ((snocEquiv m).symm y).2}
  have hU_target_open : IsOpen U_target :=
    isOpen_lt continuous_const (continuous_snd.comp (snocEquiv m).symm.continuous)
  let Φ : (↥(Set.Ioi (0 : ℝ)) × EuclideanSpace ℝ (Fin m)) ≃ₜ ↥U_target :=
    { toFun := fun p ↦ ⟨(p.1.1 / ‖snocEquiv m (p.2, 1)‖) • snocEquiv m (p.2, 1), by
        change 0 < ((snocEquiv m).symm
          ((p.1.1 / ‖snocEquiv m (p.2, 1)‖) • snocEquiv m (p.2, 1))).2
        rw [map_smul, (snocEquiv m).symm_apply_apply]
        have hn := norm_pos_iff.mpr (snocEquiv_ne_zero_of_one m p.2)
        simpa [smul_eq_mul] using div_pos p.1.2 hn⟩
      invFun := fun y ↦
        have hy_ne : y.1 ≠ 0 := fun h0 ↦ by
          have hy2 : 0 < ((snocEquiv m).symm y.1).2 := y.2
          rw [h0, map_zero] at hy2
          exact lt_irrefl 0 hy2
        (⟨‖y.1‖, norm_pos_iff.mpr hy_ne⟩,
          (((snocEquiv m).symm y.1).2)⁻¹ • ((snocEquiv m).symm y.1).1)
      left_inv := fun ⟨⟨r, hr⟩, w⟩ ↦ by
        have hn := norm_pos_iff.mpr (snocEquiv_ne_zero_of_one m w)
        have hpos : 0 < r / ‖snocEquiv m (w, 1)‖ := div_pos hr hn
        ext1
        · apply Subtype.ext
          change ‖(r / ‖snocEquiv m (w, 1)‖) • snocEquiv m (w, 1)‖ = r
          rw [norm_smul, Real.norm_of_nonneg hpos.le, div_mul_cancel₀ _ hn.ne']
        · change (((snocEquiv m).symm
            ((r / ‖snocEquiv m (w, 1)‖) • snocEquiv m (w, 1))).2)⁻¹ •
            ((snocEquiv m).symm ((r / ‖snocEquiv m (w, 1)‖) • snocEquiv m (w, 1))).1 = w
          rw [map_smul, (snocEquiv m).symm_apply_apply]
          simp only [Prod.smul_snd, smul_eq_mul, mul_one, Prod.smul_fst]
          exact inv_smul_smul₀ hpos.ne' w
      right_inv := fun ⟨y, hy⟩ ↦ by
        change 0 < ((snocEquiv m).symm y).2 at hy
        apply Subtype.ext
        set t : ℝ := ((snocEquiv m).symm y).2
        set u : EuclideanSpace ℝ (Fin m) := ((snocEquiv m).symm y).1
        have hy_eq : y = t • snocEquiv m (t⁻¹ • u, 1) := by
          calc y = snocEquiv m ((snocEquiv m).symm y) := ((snocEquiv m).apply_symm_apply y).symm
            _ = snocEquiv m (t • (t⁻¹ • u, 1)) := by
              congr 1; ext1 <;> simp [u, t, smul_inv_smul₀ hy.ne']
            _ = t • snocEquiv m (t⁻¹ • u, 1) := map_smul _ _ _
        have hnorm : ‖y‖ = t * ‖snocEquiv m (t⁻¹ • u, 1)‖ := by
          conv_lhs => rw [hy_eq]
          rw [norm_smul, Real.norm_of_nonneg hy.le]
        have hn := norm_pos_iff.mpr (snocEquiv_ne_zero_of_one m (t⁻¹ • u))
        dsimp only
        rw [hnorm, mul_div_cancel_right₀ _ hn.ne', ← hy_eq]
      continuous_toFun := by
        have hsnoc : Continuous (fun p : ↥(Set.Ioi (0 : ℝ)) × EuclideanSpace ℝ (Fin m) ↦
            snocEquiv m (p.2, 1)) :=
          (snocEquiv m).continuous.comp (continuous_snd.prodMk continuous_const)
        refine (((continuous_subtype_val.comp continuous_fst).div hsnoc.norm fun p ↦
          norm_ne_zero_iff.mpr (snocEquiv_ne_zero_of_one m p.2)).smul hsnoc).subtype_mk _
      continuous_invFun := by
        have hy_symm : Continuous (fun y : ↥U_target ↦ (snocEquiv m).symm y.1) :=
          (snocEquiv m).symm.continuous.comp continuous_subtype_val
        refine (continuous_norm.comp continuous_subtype_val).subtype_mk _ |>.prodMk ?_
        exact ((continuous_snd.comp hy_symm).inv₀ fun y ↦ (y.2 : _).ne').smul
          (continuous_fst.comp hy_symm) }
  have hcomp_open : Topology.IsOpenEmbedding
      (Subtype.val ∘ Φ ∘ Prod.map id (V.domRestrict G₁) ∘ θ) :=
    hU_target_open.isOpenEmbedding_subtypeVal.comp
      (Φ.isOpenEmbedding.comp ((Topology.IsOpenEmbedding.id.prodMap hVG₁_emb).comp
        θ.isOpenEmbedding))
  have hdom_eq : W.domRestrict R = Subtype.val ∘ Φ ∘ Prod.map id (V.domRestrict G₁) ∘ θ := by
    funext u
    have hu_ne : u.1 ∈ ({0}ᶜ : Set E) := u.2.choose
    let z_u : SphereModel m := (Φ_pol ⟨u.1, hu_ne⟩).1
    have hzV : z_u ∈ V := u.2.choose_spec.1
    have hh_eq : h z_u = 1 := hV₂_eq z_u hzV.2
    have hdir : (⟨‖u.1‖⁻¹ • u.1, norm_inv_smul_mem_sphereModel hu_ne⟩ : SphereModel m) = z_u := by
      apply Subtype.ext
      change ‖u.1‖⁻¹ • u.1 = ((homeomorphUnitSphereProd E ⟨u.1, hu_ne⟩).1 : E)
      rw [homeomorphUnitSphereProd_apply_fst_coe]
    have hnorm_u : ((Φ_pol ⟨u.1, hu_ne⟩).2 : ℝ) = ‖u.1‖ :=
      homeomorphUnitSphereProd_apply_snd_coe E ⟨u.1, hu_ne⟩
    change radialCone (Subtype.val ∘ Ĝ) u.1 =
      (((Φ_pol ⟨u.1, hu_ne⟩).2 : ℝ) / ‖snocEquiv m (G₁ z_u, 1)‖) • snocEquiv m (G₁ z_u, 1)
    rw [radialCone_of_ne_zero (Subtype.val ∘ Ĝ) hu_ne, Function.comp_apply, hdir, hnorm_u,
      ContinuousMap.coe_normalizeToSphere_apply, hh_eq, smul_smul, div_eq_mul_inv]
  rw [← hdom_eq] at hcomp_open
  exact ⟨W, hW_open.mem_nhds hz₀W, hcomp_open⟩

private lemma zmod2_card_zeroSet_of_odd_sphereDegree {m : ℕ}
    (G₁ : SphereModel m → EuclideanSpace ℝ (Fin m)) (h : SphereModel m → ℝ)
    (hG₁_cont : Continuous G₁) (hh_cont : Continuous h)
    (hGH_ne : ∀ z, (G₁ z, h z) ≠ 0)
    (hdeg : Odd (ContinuousMap.normalizeToSphere (snocEquiv m) (fun z ↦ (G₁ z, h z))
      (hG₁_cont.prodMk hh_cont) hGH_ne).sphereDegree)
    (Z₀ : Finset (SphereModel m))
    (hZ₀_iff : ∀ z, (G₁ z = 0 ∧ 0 < h z) ↔ z ∈ Z₀)
    (hZ₀_one : ∀ z₀ ∈ Z₀, h =ᶠ[𝓝 z₀] (fun _ ↦ 1))
    (hloc : IsLocalHomeomorphOn G₁ (Z₀ : Set (SphereModel m))) :
    (Z₀.card : ZMod 2) = 1 := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let Ĝ := ContinuousMap.normalizeToSphere (snocEquiv m) (fun z ↦ (G₁ z, h z))
    (hG₁_cont.prodMk hh_cont) hGH_ne
  let R : C(E, E) :=
    ⟨radialCone (Subtype.val ∘ Ĝ), continuous_radialCone (continuous_subtype_val.comp Ĝ.continuous)⟩
  have hE : Module.finrank ℝ E = m + 1 := finrank_euclideanSpace_fin
  obtain ⟨o⟩ := TauCeti.HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := E) hE
  have hR_prop : IsProperMap R := isProperMap_radialCone_sphereModel Ĝ
  have hR_deg : o.degree o hE R = Ĝ.sphereDegree := degree_radialCone_sphereModel o hE Ĝ
  have hpre : R ⁻¹' {(northPole m : E)} = Subtype.val '' (Z₀ : Set (SphereModel m)) := by
    ext u
    simp only [mem_preimage, mem_singleton_iff, mem_image, Finset.mem_coe]
    constructor
    · intro hu
      have hu_norm : ‖u‖ = 1 := by
        have h1 := mem_sphere_zero_iff_norm.mp (northPole m).2
        rw [← hu] at h1
        exact (norm_radialCone_sphereModel Ĝ u).symm.trans h1
      let z : SphereModel m := ⟨u, mem_sphere_zero_iff_norm.mpr hu_norm⟩
      have hR : R z.1 = (Ĝ z : E) := radialCone_coe_sphere (Subtype.val ∘ Ĝ) z
      have hĜz : Ĝ z = northPole m := Subtype.ext (hR.symm.trans hu)
      rw [normalizeToSphere_snocEquiv_eq_northPole_iff, hZ₀_iff] at hĜz
      exact ⟨z, hĜz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      have hĜz : Ĝ z = northPole m :=
        (normalizeToSphere_snocEquiv_eq_northPole_iff (hG₁_cont.prodMk hh_cont) hGH_ne z).mpr
          ((hZ₀_iff z).mpr hz)
      change radialCone (Subtype.val ∘ Ĝ) z.1 = (northPole m : E)
      rw [radialCone_coe_sphere, Function.comp_apply, hĜz]
  have hpre_fin : (R ⁻¹' {(northPole m : E)}).Finite :=
    hpre ▸ Z₀.finite_toSet.image Subtype.val
  have hlocR : IsLocalHomeomorphOn R (R ⁻¹' {(northPole m : E)}) :=
    hpre ▸ isLocalHomeomorphOn_radialCone_normalizeToSphere hG₁_cont hh_cont hGH_ne Z₀ hZ₀_one hloc
  have hsum := o.degree_eq_sum_localIndex o hE hE hR_prop hpre_fin
  have hsum_mod : (o.degree o hE R : ZMod 2) = (hpre_fin.toFinset.card : ZMod 2) := by
    rw [hsum, Int.cast_sum]
    have hterm : ∀ u ∈ hpre_fin.toFinset, (o.localIndex o R u : ZMod 2) = 1 := fun u hu ↦
      intCast_zmod2_eq_one_of_eq_one_or_neg_one
        (o.localIndex_eq_one_or_eq_neg_one_of_isLocalHomeomorphOn o hE hlocR
          (hpre_fin.mem_toFinset.mp hu))
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  have htoFinset : hpre_fin.toFinset = Z₀.image Subtype.val := by
    ext u
    rw [hpre_fin.mem_toFinset, hpre, Finset.mem_image]
    simp
  have hcard : hpre_fin.toFinset.card = Z₀.card := by
    rw [htoFinset, Finset.card_image_of_injective _ Subtype.coe_injective]
  have hdeg_mod : (Ĝ.sphereDegree : ZMod 2) = 1 := by
    obtain ⟨k, hk⟩ := hdeg
    rw [hk]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul, zero_add]
  rw [← hcard, ← hsum_mod, hR_deg, hdeg_mod]

private lemma exists_odd_bump_of_antipodalZeroPairs {m : ℕ} (Z₀ : Finset (SphereModel m))
    (hZ₀_asym : ∀ z ∈ Z₀, -z ∉ Z₀) :
    ∃ (h : SphereModel m → ℝ) (ε : ℝ),
      0 < ε ∧ Continuous h ∧ (∀ z, h (-z) = -h z) ∧
      (∀ z₀ ∈ Z₀, ∀ z ∈ Metric.closedBall z₀ (ε / 2), h z = 1) ∧
      (∀ z₀ ∈ Z₀, ∀ z ∈ Metric.closedBall (-z₀) (ε / 2), h z = -1) ∧
      (∀ z₁ ∈ Z₀, ∀ z₂ ∈ Z₀, z₁ ≠ z₂ →
        Disjoint (Metric.closedBall z₁ (ε / 2)) (Metric.closedBall z₂ (ε / 2))) := by
  classical
  let Z : Finset (SphereModel m) := Z₀ ∪ Z₀.image Neg.neg
  let D : Finset ℝ :=
    insert (1 : ℝ) (((Z ×ˢ Z).filter (fun p ↦ p.1 ≠ p.2)).image (fun p ↦ dist p.1 p.2))
  have hD_ne : D.Nonempty := Finset.insert_nonempty _ _
  let dMin : ℝ := D.min' hD_ne
  have hdMin_pos : 0 < dMin := by
    rw [Finset.lt_min'_iff]
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd_img
    · exact zero_lt_one
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd_img
      exact dist_pos.mpr (Finset.mem_filter.mp hp).2
  let ε : ℝ := dMin / 2
  have hε_pos : 0 < ε := half_pos hdMin_pos
  have hdist_ge : ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → 2 * ε ≤ dist a b := by
    intro a ha b hb hab
    have hmem : dist a b ∈ D := Finset.mem_insert_of_mem <| Finset.mem_image.mpr
      ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩, rfl⟩
    have hle := Finset.min'_le D (dist a b) hmem
    dsimp only [ε, dMin]
    linarith
  let b : SphereModel m → SphereModel m → ℝ :=
    fun z₀ z ↦ max 0 (min 1 (2 - 2 * ε⁻¹ * dist z z₀))
  let hTilde : SphereModel m → ℝ := fun z ↦ ∑ z₀ ∈ Z₀, b z₀ z
  let h : SphereModel m → ℝ := fun z ↦ hTilde z - hTilde (-z)
  have hb_cont (z₀ : SphereModel m) : Continuous (b z₀) :=
    continuous_const.max (continuous_const.min
      (continuous_const.sub (continuous_const.mul (continuous_id.dist continuous_const))))
  have hhTilde_cont : Continuous hTilde := continuous_finsetSum _ fun z₀ _ ↦ hb_cont z₀
  have hh_cont : Continuous h := hhTilde_cont.sub (hhTilde_cont.comp continuous_neg)
  have hh_odd : ∀ z, h (-z) = -h z := fun z ↦ by simp only [h, neg_neg]; ring
  have hb_one_of_le {z₀ z : SphereModel m} (hz : dist z z₀ ≤ ε / 2) : b z₀ z = 1 := by
    have hle : 2 * ε⁻¹ * dist z z₀ ≤ 1 := by
      calc 2 * ε⁻¹ * dist z z₀ ≤ 2 * ε⁻¹ * (ε / 2) :=
          mul_le_mul_of_nonneg_left hz (by positivity)
        _ = 1 := by field_simp [hε_pos.ne']
    simp [b, min_eq_left (show 1 ≤ 2 - 2 * ε⁻¹ * dist z z₀ by linarith)]
  have hb_zero_of_ge {z₀ z : SphereModel m} (hz : ε ≤ dist z z₀) : b z₀ z = 0 := by
    have hge : 2 ≤ 2 * ε⁻¹ * dist z z₀ := by
      calc 2 = 2 * ε⁻¹ * ε := by field_simp [hε_pos.ne']
        _ ≤ 2 * ε⁻¹ * dist z z₀ := mul_le_mul_of_nonneg_left hz (by positivity)
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have hneg_dist : ∀ x y : SphereModel m, dist (-x) (-y) = dist x y := fun x y ↦ by
    change ‖(-x : EuclideanSpace ℝ (Fin (m + 1))) - (-y : EuclideanSpace ℝ (Fin (m + 1)))‖ =
      ‖(x : EuclideanSpace ℝ (Fin (m + 1))) - y‖
    rw [show (-x : EuclideanSpace ℝ (Fin (m + 1))) - (-y) = -(x.1 - y.1) by abel, norm_neg]
  have hh_one : ∀ z₀ ∈ Z₀, ∀ z ∈ Metric.closedBall z₀ (ε / 2), h z = 1 := by
    intro z₀ hz₀ z hz
    have hz_ball : dist z z₀ ≤ ε / 2 := Metric.mem_closedBall.mp hz
    have hh1 : hTilde z = 1 := by
      rw [show hTilde z = ∑ zj ∈ Z₀, b zj z from rfl, Finset.sum_eq_single z₀]
      · exact hb_one_of_le hz_ball
      · intro zj hzj hne
        apply hb_zero_of_ge
        have h2ε := hdist_ge z₀ (Finset.mem_union_left _ hz₀) zj
          (Finset.mem_union_left _ hzj) hne.symm
        have htri : dist z₀ zj ≤ dist z₀ z + dist z zj := dist_triangle _ _ _
        rw [dist_comm z₀ z] at htri
        linarith
      · exact fun hnot ↦ absurd hz₀ hnot
    have hh2 : hTilde (-z) = 0 := Finset.sum_eq_zero fun zj hzj ↦ hb_zero_of_ge <| by
      have hne : -z₀ ≠ zj := fun hEq ↦ hZ₀_asym z₀ hz₀ (hEq ▸ hzj)
      have h2ε := hdist_ge (-z₀) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z₀, hz₀, rfl⟩))
        zj (Finset.mem_union_left _ hzj) hne
      have htri : dist (-z₀) zj ≤ dist (-z₀) (-z) + dist (-z) zj := dist_triangle _ _ _
      rw [hneg_dist z₀ z, dist_comm z₀ z] at htri
      linarith
    simp only [h, hh1, hh2, sub_zero]
  have hh_neg_one : ∀ z₀ ∈ Z₀, ∀ z ∈ Metric.closedBall (-z₀) (ε / 2), h z = -1 := by
    intro z₀ hz₀ z hz
    have hneg : -z ∈ Metric.closedBall z₀ (ε / 2) := by
      rw [Metric.mem_closedBall] at hz ⊢
      rwa [← hneg_dist (-z) z₀, neg_neg]
    linarith [hh_one z₀ hz₀ (-z) hneg, hh_odd z]
  have hdisj : ∀ z₁ ∈ Z₀, ∀ z₂ ∈ Z₀, z₁ ≠ z₂ →
      Disjoint (Metric.closedBall z₁ (ε / 2)) (Metric.closedBall z₂ (ε / 2)) := by
    intro z₁ hz₁ z₂ hz₂ hne
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have h1 : dist z z₁ ≤ ε / 2 := Metric.mem_closedBall.mp hz1
    have h2 : dist z z₂ ≤ ε / 2 := Metric.mem_closedBall.mp hz2
    have h2ε := hdist_ge z₁ (Finset.mem_union_left _ hz₁) z₂ (Finset.mem_union_left _ hz₂) hne
    have htri : dist z₁ z₂ ≤ dist z₁ z + dist z z₂ := dist_triangle _ _ _
    rw [dist_comm z₁ z] at htri
    linarith
  exact ⟨h, ε, hε_pos, hh_cont, hh_odd, hh_one, hh_neg_one, hdisj⟩

end CoreParity

/-! ### 3. Antipodal zero-pair parity theorems -/

section MainTheorems

private lemma transport_sphereModel_odd {m : ℕ} {X : Type*} [TopologicalSpace X] {ι : X → X}
    (Θ : X ≃ₜ SphereModel m) (hΘ_odd : ∀ z, Θ (ι z) = -Θ z)
    {G : X → EuclideanSpace ℝ (Fin m)} (hG_cont : Continuous G) (hG_odd : ∀ z, G (ι z) = -G z)
    (Z₀ : Finset X) (hZ₀_zero : ∀ z ∈ Z₀, G z = 0) (hZ₀_asym : ∀ z ∈ Z₀, ι z ∉ Z₀)
    (hZ₀_cover : ∀ z, G z = 0 → z ∈ Z₀ ∨ ι z ∈ Z₀) :
    let Z₀' : Finset (SphereModel m) := Z₀.map Θ.toEquiv.toEmbedding
    let G' : SphereModel m → EuclideanSpace ℝ (Fin m) := G ∘ Θ.symm
    Continuous G' ∧ (∀ y, G' (-y) = -G' y) ∧ (∀ y ∈ Z₀', G' y = 0) ∧
      (∀ y ∈ Z₀', -y ∉ Z₀') ∧ (∀ y, G' y = 0 → y ∈ Z₀' ∨ -y ∈ Z₀') := by
  intro Z₀' G'
  refine ⟨hG_cont.comp Θ.symm.continuous, fun y ↦ ?_, fun y hy ↦ ?_, fun y hy hneg ↦ ?_,
    fun y hy ↦ ?_⟩
  · have hι : Θ.symm (-y) = ι (Θ.symm y) := Θ.injective <| by
      rw [Θ.apply_symm_apply, hΘ_odd, Θ.apply_symm_apply]
    change G (Θ.symm (-y)) = -G (Θ.symm y)
    rw [hι, hG_odd]
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
    change G (Θ.symm (Θ z)) = 0
    rw [Θ.symm_apply_apply]
    exact hZ₀_zero z hz
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨z', hz', hz'Eq⟩ := Finset.mem_map.mp hneg
    have hEq : Θ z' = Θ (ι z) := by simpa [hΘ_odd] using hz'Eq
    exact hZ₀_asym z hz (Θ.injective hEq ▸ hz')
  · rcases hZ₀_cover (Θ.symm y) hy with hz | hιz
    · exact Or.inl (Finset.mem_map.mpr ⟨Θ.symm y, hz, Θ.apply_symm_apply y⟩)
    · exact Or.inr (Finset.mem_map.mpr ⟨ι (Θ.symm y), hιz, by simp [hΘ_odd]⟩)

private lemma transport_sphereModel_isLocalHomeomorphOn {m : ℕ} {X : Type*}
    [TopologicalSpace X] (Θ : X ≃ₜ SphereModel m) {G : X → EuclideanSpace ℝ (Fin m)}
    {Z₀ : Finset X} (hloc : IsLocalHomeomorphOn G (Z₀ : Set X)) :
    IsLocalHomeomorphOn (G ∘ Θ.symm) ((Z₀.map Θ.toEquiv.toEmbedding : Finset (SphereModel m)) :
      Set (SphereModel m)) := by
  intro y hy
  simp only [Finset.coe_map, Equiv.coe_toEmbedding, Homeomorph.coe_toEquiv, Set.mem_image,
    Finset.mem_coe] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  exact hloc.comp Θ.symm.isLocalHomeomorph.isLocalHomeomorphOn
    (Set.mapsTo_singleton.mpr (by simpa using hz)) (Θ z) rfl

/-- **Antipodal zero-pair parity (`ZMod 2` form, local-homeomorphism case)**: for a continuous
odd map `G : X → ℝ^m` on an antipodally parameterized sphere `Θ : X ≃ₜ SphereModel m`
(`Θ (ι z) = -Θ z`) whose zeros split into `Z₀ ⊔ ι '' Z₀` and which is a local homeomorphism
on `Z₀`, the number of antipodal zero pairs satisfies `(Z₀.card : ZMod 2) = 1`. -/
theorem card_antipodalZeroPairs_zmod2_eq_one_of_isLocalHomeomorph
    {m : ℕ} {X : Type*} [TopologicalSpace X]
    {ι : X → X} (Θ : X ≃ₜ SphereModel m) (hΘ_odd : ∀ z, Θ (ι z) = -Θ z)
    {G : X → EuclideanSpace ℝ (Fin m)} (hG_cont : Continuous G)
    (hG_odd : ∀ z, G (ι z) = -G z) (Z₀ : Finset X)
    (hZ₀_zero : ∀ z ∈ Z₀, G z = 0)
    (hZ₀_asym : ∀ z ∈ Z₀, ι z ∉ Z₀)
    (hZ₀_cover : ∀ z, G z = 0 → z ∈ Z₀ ∨ ι z ∈ Z₀)
    (hloc : IsLocalHomeomorphOn G (Z₀ : Set X)) :
    (Z₀.card : ZMod 2) = 1 := by
  let Z₀' : Finset (SphereModel m) := Z₀.map Θ.toEquiv.toEmbedding
  let G' : SphereModel m → EuclideanSpace ℝ (Fin m) := G ∘ Θ.symm
  obtain ⟨hG'_cont, hG'_odd, _, hZ₀'_asym, hZ₀'_cover⟩ :=
    transport_sphereModel_odd Θ hΘ_odd hG_cont hG_odd Z₀ hZ₀_zero hZ₀_asym hZ₀_cover
  obtain ⟨_, _, hZ₀'_zero, _, _⟩ :=
    transport_sphereModel_odd Θ hΘ_odd hG_cont hG_odd Z₀ hZ₀_zero hZ₀_asym hZ₀_cover
  obtain ⟨h, ε, hε_pos, hh_cont, hh_odd, hh_one, hh_neg_one, _⟩ :=
    exists_odd_bump_of_antipodalZeroPairs Z₀' hZ₀'_asym
  have hGH_ne : ∀ y, (G' y, h y) ≠ 0 := by
    intro y hy
    have hhy : h y = 0 := congrArg Prod.snd hy
    rcases hZ₀'_cover y (congrArg Prod.fst hy) with hy_mem | hneg_mem
    · linarith [hh_one y hy_mem y (Metric.mem_closedBall_self (half_pos hε_pos).le)]
    · have hy_ball : y ∈ Metric.closedBall (-(-y)) (ε / 2) := by
        rw [neg_neg]; exact Metric.mem_closedBall_self (half_pos hε_pos).le
      linarith [hh_neg_one (-y) hneg_mem y hy_ball]
  have hGH_odd : ∀ y, (G' (-y), h (-y)) = -(G' y, h y) := fun y ↦
    Prod.ext (hG'_odd y) (hh_odd y)
  have hdeg : Odd (ContinuousMap.normalizeToSphere (snocEquiv m) (fun y ↦ (G' y, h y))
      (hG'_cont.prodMk hh_cont) hGH_ne).sphereDegree :=
    ContinuousMap.odd_sphereDegree_normalizeToSphere (snocEquiv m)
      (hG'_cont.prodMk hh_cont) hGH_ne hGH_odd
  have hZ₀'_iff : ∀ y, (G' y = 0 ∧ 0 < h y) ↔ y ∈ Z₀' := fun y ↦ by
    refine ⟨fun ⟨hGy, hhy⟩ ↦ ?_, fun hy ↦ ⟨hZ₀'_zero y hy, ?_⟩⟩
    · rcases hZ₀'_cover y hGy with hy_mem | hneg_mem
      · exact hy_mem
      · have hy_ball : y ∈ Metric.closedBall (-(-y)) (ε / 2) := by
          rw [neg_neg]; exact Metric.mem_closedBall_self (half_pos hε_pos).le
        linarith [hh_neg_one (-y) hneg_mem y hy_ball]
    · rw [hh_one y hy y (Metric.mem_closedBall_self (half_pos hε_pos).le)]
      exact zero_lt_one
  have hZ₀'_one : ∀ y₀ ∈ Z₀', h =ᶠ[𝓝 y₀] (fun _ ↦ 1) := fun y₀ hy₀ ↦
    Filter.eventually_of_mem (Metric.closedBall_mem_nhds y₀ (half_pos hε_pos))
      fun y hy ↦ hh_one y₀ hy₀ y hy
  have hcard' := zmod2_card_zeroSet_of_odd_sphereDegree G' h hG'_cont hh_cont hGH_ne hdeg Z₀'
    hZ₀'_iff hZ₀'_one (transport_sphereModel_isLocalHomeomorphOn Θ hloc)
  simpa [Z₀'] using hcard'

/-- **Antipodal zero-pair parity (`Odd` form, local-homeomorphism case)**: under the hypotheses
of `card_antipodalZeroPairs_zmod2_eq_one_of_isLocalHomeomorph`, `Odd Z₀.card`. -/
theorem odd_card_antipodalZeroPairs_of_isLocalHomeomorph
    {m : ℕ} {X : Type*} [TopologicalSpace X]
    {ι : X → X} (Θ : X ≃ₜ SphereModel m) (hΘ_odd : ∀ z, Θ (ι z) = -Θ z)
    {G : X → EuclideanSpace ℝ (Fin m)} (hG_cont : Continuous G)
    (hG_odd : ∀ z, G (ι z) = -G z) (Z₀ : Finset X)
    (hZ₀_zero : ∀ z ∈ Z₀, G z = 0)
    (hZ₀_asym : ∀ z ∈ Z₀, ι z ∉ Z₀)
    (hZ₀_cover : ∀ z, G z = 0 → z ∈ Z₀ ∨ ι z ∈ Z₀)
    (hloc : IsLocalHomeomorphOn G (Z₀ : Set X)) :
    Odd Z₀.card :=
  odd_of_zmod2_eq_one <|
    card_antipodalZeroPairs_zmod2_eq_one_of_isLocalHomeomorph Θ hΘ_odd hG_cont hG_odd Z₀
      hZ₀_zero hZ₀_asym hZ₀_cover hloc

/-- **Antipodal zero-pair parity (`ZMod 2` form, local-linear-homotopy case)**: if `G : X → ℝ^m`
is a continuous odd map on `Θ : X ≃ₜ SphereModel m` (`Θ (ι z) = -Θ z`) whose zeros split into
`Z₀ ⊔ ι '' Z₀`, and around every `z₀ ∈ Z₀`, `G` in a local chart `χ` on `ball 0 δ` is
zero-free-punctured homotopic to an invertible continuous linear map `M : ℝ^m ≃L[ℝ] ℝ^m`, then
`(Z₀.card : ZMod 2) = 1`. -/
theorem card_antipodalZeroPairs_zmod2_eq_one_of_localLinearHomotopy
    {m : ℕ} {X : Type*} [TopologicalSpace X]
    {ι : X → X} (Θ : X ≃ₜ SphereModel m) (hΘ_odd : ∀ z, Θ (ι z) = -Θ z)
    {G : X → EuclideanSpace ℝ (Fin m)} (hG_cont : Continuous G)
    (hG_odd : ∀ z, G (ι z) = -G z) (Z₀ : Finset X)
    (hZ₀_zero : ∀ z ∈ Z₀, G z = 0)
    (hZ₀_asym : ∀ z ∈ Z₀, ι z ∉ Z₀)
    (hZ₀_cover : ∀ z, G z = 0 → z ∈ Z₀ ∨ ι z ∈ Z₀)
    (hlin : ∀ z₀ ∈ Z₀,
      ∃ (δ : ℝ) (χ : EuclideanSpace ℝ (Fin m) → X)
        (M : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
        (H : unitInterval × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)),
        0 < δ ∧
        Topology.IsOpenEmbedding ((Metric.ball 0 δ).domRestrict χ) ∧
        χ 0 = z₀ ∧
        ContinuousOn H (Set.univ ×ˢ Metric.ball 0 δ) ∧
        (∀ v ∈ Metric.ball 0 δ, H (0, v) = G (χ v)) ∧
        (∀ v ∈ Metric.ball 0 δ, H (1, v) = M v) ∧
        (∀ t : unitInterval, ∀ v ∈ Metric.ball 0 δ, v ≠ 0 → H (t, v) ≠ 0)) :
    (Z₀.card : ZMod 2) = 1 := by
  classical
  let Z₀' : Finset (SphereModel m) := Z₀.map Θ.toEquiv.toEmbedding
  let G' : SphereModel m → EuclideanSpace ℝ (Fin m) := G ∘ Θ.symm
  obtain ⟨hG'_cont, hG'_odd, _, hZ₀'_asym, hZ₀'_cover⟩ :=
    transport_sphereModel_odd Θ hΘ_odd hG_cont hG_odd Z₀ hZ₀_zero hZ₀_asym hZ₀_cover
  obtain ⟨h, ε, hε_pos, hh_cont, hh_odd, hh_one, hh_neg_one, hε_disj⟩ :=
    exists_odd_bump_of_antipodalZeroPairs Z₀' hZ₀'_asym
  have hchart_r : ∀ y₀ : Z₀',
      ∃ (r : ℝ) (χ : EuclideanSpace ℝ (Fin m) → SphereModel m)
        (M : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
        (H : I × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)),
        0 < r ∧ Topology.IsOpenEmbedding ((Metric.ball 0 r).domRestrict χ) ∧ χ 0 = y₀.1 ∧
        (∀ v ∈ Metric.ball 0 r, χ v ∈ Metric.closedBall y₀.1 (ε / 2)) ∧
        ContinuousOn H (Set.univ ×ˢ Metric.ball 0 r) ∧
        (∀ v ∈ Metric.ball 0 r, H (0, v) = G' (χ v)) ∧
        (∀ v ∈ Metric.ball 0 r, H (1, v) = M v) ∧
        (∀ t : I, ∀ v ∈ Metric.ball 0 r, v ≠ 0 → H (t, v) ≠ 0) := by
    rintro ⟨y₀, hy₀⟩
    obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_map.mp hy₀
    obtain ⟨δ, χ, M, H, hδ, hχ_emb, hχ_zero, hH_cont, hH0, hH1, hHne⟩ := hlin z₀ hz₀
    have hχ_emb' : Topology.IsOpenEmbedding ((Metric.ball 0 δ).domRestrict (Θ ∘ χ)) :=
      Θ.isOpenEmbedding.comp hχ_emb
    have hχ_contAt : ContinuousAt (Θ ∘ χ) 0 :=
      (continuousOn_iff_continuous_domRestrict.mpr hχ_emb'.continuous).continuousAt
        (Metric.ball_mem_nhds 0 hδ)
    have hnhds : (Θ ∘ χ) ⁻¹' Metric.closedBall (Θ z₀) (ε / 2) ∈
        𝓝 (0 : EuclideanSpace ℝ (Fin m)) :=
      hχ_contAt.preimage_mem_nhds
        (by simp [hχ_zero, Metric.closedBall_mem_nhds (Θ z₀) (half_pos hε_pos)])
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hnhds
    let r : ℝ := min (δ / 2) r₁
    have hr_pos : 0 < r := lt_min (half_pos hδ) hr₁
    have hr_sub_δ : Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r ⊆ Metric.ball 0 δ :=
      Metric.ball_subset_ball ((min_le_left _ _).trans (half_lt_self hδ).le)
    have hr_emb : Topology.IsOpenEmbedding ((Metric.ball 0 r).domRestrict (Θ ∘ χ)) :=
      hχ_emb'.comp ⟨Topology.IsEmbedding.inclusion hr_sub_δ, by
        rw [Set.range_inclusion]; exact Metric.isOpen_ball.preimage continuous_subtype_val⟩
    refine ⟨r, Θ ∘ χ, M, H, hr_pos, hr_emb, by simp [hχ_zero],
      fun v hv ↦ hr₁_sub (Metric.ball_subset_ball (min_le_right _ _) hv),
      hH_cont.mono (Set.prod_mono Subset.rfl hr_sub_δ), fun v hv ↦ ?_,
      fun v hv ↦ hH1 v (hr_sub_δ hv), fun t v hv hne ↦ hHne t v (hr_sub_δ hv) hne⟩
    change H (0, v) = G (Θ.symm (Θ (χ v)))
    rw [Θ.symm_apply_apply]
    exact hH0 v (hr_sub_δ hv)
  choose rOf χOf MOf HOf hrOf_pos hχOf_emb hχOf_zero hχOf_ball hHOf_cont hHOf0 hHOf1 hHOf_ne
    using hchart_r
  let UOf (y₀ : Z₀') : Set (SphereModel m) :=
    Set.range ((Metric.ball 0 (rOf y₀)).domRestrict (χOf y₀))
  have hUOf_open (y₀ : Z₀') : IsOpen (UOf y₀) := (hχOf_emb y₀).isOpen_range
  let eOf (y₀ : Z₀') : ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (rOf y₀)) ≃ₜ ↥(UOf y₀) :=
    (hχOf_emb y₀).toHomeomorph
  have hUOf_sub (y₀ : Z₀') : UOf y₀ ⊆ Metric.closedBall y₀.1 (ε / 2) := by
    rintro _ ⟨v, rfl⟩; exact hχOf_ball y₀ v.1 v.2
  have hUOf_disj : ∀ y₁ y₂ : Z₀', y₁ ≠ y₂ → Disjoint (UOf y₁) (UOf y₂) := fun y₁ y₂ hne ↦
    (hε_disj y₁.1 y₁.2 y₂.1 y₂.2 (fun hEq ↦ hne (Subtype.ext hEq))).mono
      (hUOf_sub y₁) (hUOf_sub y₂)
  let KOf (y₀ : Z₀') : Set (SphereModel m) :=
    χOf y₀ '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) (rOf y₀ / 2)
  have hKOf_sub (y₀ : Z₀') : KOf y₀ ⊆ UOf y₀ := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨⟨v, Metric.closedBall_subset_ball (half_lt_self (hrOf_pos y₀)) hv⟩, rfl⟩
  have hKOf_closed (y₀ : Z₀') : IsClosed (KOf y₀) := by
    have hcont : ContinuousOn (χOf y₀) (Metric.closedBall 0 (rOf y₀ / 2)) :=
      (continuousOn_iff_continuous_domRestrict.mpr (hχOf_emb y₀).continuous).mono
        (Metric.closedBall_subset_ball (half_lt_self (hrOf_pos y₀)))
    exact ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) (rOf y₀ / 2)).image_of_continuousOn
      hcont).isClosed
  let ψOf (y₀ : Z₀') (v : EuclideanSpace ℝ (Fin m)) : ℝ :=
    max 0 (min 1 (2 - 4 * (rOf y₀)⁻¹ * ‖v‖))
  have hψOf_mem (y₀ : Z₀') (v : EuclideanSpace ℝ (Fin m)) : ψOf y₀ v ∈ I :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hψOf_cont (y₀ : Z₀') : Continuous (ψOf y₀) :=
    continuous_const.max (continuous_const.min
      (continuous_const.sub (continuous_const.mul continuous_norm)))
  have hψOf_one (y₀ : Z₀') {v : EuclideanSpace ℝ (Fin m)} (hv : ‖v‖ < rOf y₀ / 4) :
      ψOf y₀ v = 1 := by
    have hr := hrOf_pos y₀
    have hlt : 4 * (rOf y₀)⁻¹ * ‖v‖ < 1 := by
      calc 4 * (rOf y₀)⁻¹ * ‖v‖ < 4 * (rOf y₀)⁻¹ * (rOf y₀ / 4) :=
          mul_lt_mul_of_pos_left hv (by positivity)
        _ = 1 := by field_simp [hr.ne']
    simp [ψOf, min_eq_left (show 1 ≤ 2 - 4 * (rOf y₀)⁻¹ * ‖v‖ by linarith)]
  have hψOf_zero (y₀ : Z₀') {v : EuclideanSpace ℝ (Fin m)} (hv : rOf y₀ / 2 < ‖v‖) :
      ψOf y₀ v = 0 := by
    have hr := hrOf_pos y₀
    have hgt : 2 < 4 * (rOf y₀)⁻¹ * ‖v‖ := by
      calc 2 = 4 * (rOf y₀)⁻¹ * (rOf y₀ / 2) := by field_simp [hr.ne']; ring
        _ < 4 * (rOf y₀)⁻¹ * ‖v‖ := mul_lt_mul_of_pos_left hv (by positivity)
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  let mulI (s : I) (y₀ : Z₀') (v : EuclideanSpace ℝ (Fin m)) : I :=
    ⟨(s : ℝ) * ψOf y₀ v, mul_nonneg s.2.1 (hψOf_mem y₀ v).1, by
      calc (s : ℝ) * ψOf y₀ v ≤ 1 * 1 :=
          mul_le_mul s.2.2 (hψOf_mem y₀ v).2 (hψOf_mem y₀ v).1 zero_le_one
        _ = 1 := one_mul 1⟩
  let Ghom : I × SphereModel m → EuclideanSpace ℝ (Fin m) := fun p ↦
    if hex : ∃ y₀ : Z₀', p.2 ∈ UOf y₀ then
      let y₀ := hex.choose
      let v : EuclideanSpace ℝ (Fin m) := ((eOf y₀).symm ⟨p.2, hex.choose_spec⟩).1
      HOf y₀ (mulI p.1 y₀ v, v)
    else G' p.2
  have hGhom_on_U : ∀ (y₀ : Z₀') (s : I) {y : SphereModel m} (hy : y ∈ UOf y₀),
      Ghom (s, y) = HOf y₀ (mulI s y₀ ((eOf y₀).symm ⟨y, hy⟩).1,
        ((eOf y₀).symm ⟨y, hy⟩).1) := by
    intro y₀ s y hy
    have hex : ∃ y₁ : Z₀', y ∈ UOf y₁ := ⟨y₀, hy⟩
    have hy_eq : hex.choose = y₀ := by
      by_contra hne
      exact Set.disjoint_left.mp (hUOf_disj _ _ hne) hex.choose_spec hy
    simp only [Ghom, dite_eq_left hex]
    subst hy_eq; rfl
  have hGhom_off_U : ∀ (s : I) {y : SphereModel m} (hex : ¬ ∃ y₀ : Z₀', y ∈ UOf y₀),
      Ghom (s, y) = G' y := fun s {y} hex ↦ by
    dsimp only [Ghom]
    exact dite_eq_right hex
  have hGhom_cont : Continuous Ghom := by
    rw [continuous_iff_continuousAt]
    rintro ⟨s, y⟩
    by_cases hex : ∃ y₀ : Z₀', y ∈ UOf y₀
    · obtain ⟨y₀, hy₀⟩ := hex
      have hv_cont : Continuous (fun q : ↥(Set.univ ×ˢ UOf y₀ : Set (I × SphereModel m)) ↦
          ((eOf y₀).symm ⟨q.1.2, q.2.2⟩).1) :=
        continuous_subtype_val.comp ((eOf y₀).symm.continuous.comp
          (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _))
      have harg_cont : Continuous (fun q : ↥(Set.univ ×ˢ UOf y₀ : Set (I × SphereModel m)) ↦
          (mulI q.1.1 y₀ ((eOf y₀).symm ⟨q.1.2, q.2.2⟩).1,
            ((eOf y₀).symm ⟨q.1.2, q.2.2⟩).1)) :=
        (((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).mul
          ((hψOf_cont y₀).comp hv_cont)).subtype_mk _).prodMk hv_cont
      have hf_loc_cont : Continuous (fun q : ↥(Set.univ ×ˢ UOf y₀ : Set (I × SphereModel m)) ↦
          HOf y₀ (mulI q.1.1 y₀ ((eOf y₀).symm ⟨q.1.2, q.2.2⟩).1,
            ((eOf y₀).symm ⟨q.1.2, q.2.2⟩).1)) :=
        (hHOf_cont y₀).comp_continuous harg_cont
          fun q ↦ ⟨trivial, ((eOf y₀).symm ⟨q.1.2, q.2.2⟩).2⟩
      have hcontOn : ContinuousOn Ghom (Set.univ ×ˢ UOf y₀) := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact hf_loc_cont.congr fun q ↦ (hGhom_on_U y₀ q.1.1 q.2.2).symm
      exact hcontOn.continuousAt ((isOpen_univ.prod (hUOf_open y₀)).mem_nhds ⟨trivial, hy₀⟩)
    · let K_union : Set (SphereModel m) := ⋃ y₀ : Z₀', KOf y₀
      have hU_out_open : IsOpen K_unionᶜ := (isClosed_iUnion_of_finite hKOf_closed).isOpen_compl
      have hy_out : y ∈ K_unionᶜ := fun hyK ↦ by
        obtain ⟨y₀, hyK₀⟩ := Set.mem_iUnion.mp hyK
        exact hex ⟨y₀, hKOf_sub y₀ hyK₀⟩
      have hcontOn : ContinuousOn Ghom (Set.univ ×ˢ K_unionᶜ) := by
        refine (hG'_cont.comp continuous_snd).continuousOn.congr fun ⟨s', y'⟩ ⟨_, hy'⟩ ↦ ?_
        by_cases hex' : ∃ y₀ : Z₀', y' ∈ UOf y₀
        · obtain ⟨y₀, hy₀⟩ := hex'
          rw [hGhom_on_U y₀ s' hy₀]
          let v := ((eOf y₀).symm ⟨y', hy₀⟩).1
          have hv_notK : v ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) (rOf y₀ / 2) :=
            fun hvK ↦ hy' (Set.mem_iUnion.mpr ⟨y₀, v, hvK,
              congrArg Subtype.val ((eOf y₀).apply_symm_apply ⟨y', hy₀⟩)⟩)
          have hψ0 : ψOf y₀ v = 0 := hψOf_zero y₀ <| by
            simpa [Metric.mem_closedBall, dist_zero_right] using hv_notK
          have hpair0 : mulI s' y₀ v = 0 := Subtype.ext (by simp [mulI, hψ0])
          rw [hpair0, hHOf0 y₀ v ((eOf y₀).symm ⟨y', hy₀⟩).2]
          exact congrArg G' (congrArg Subtype.val ((eOf y₀).apply_symm_apply ⟨y', hy₀⟩))
        · exact hGhom_off_U s' hex'
      exact hcontOn.continuousAt ((isOpen_univ.prod hU_out_open).mem_nhds ⟨trivial, hy_out⟩)
  have hGhom0 : ∀ y, Ghom (0, y) = G' y := fun y ↦ by
    by_cases hex : ∃ y₀ : Z₀', y ∈ UOf y₀
    · obtain ⟨y₀, hy₀⟩ := hex
      rw [hGhom_on_U y₀ 0 hy₀, show mulI 0 y₀ ((eOf y₀).symm ⟨y, hy₀⟩).1 = 0 from
        Subtype.ext (by simp [mulI]), hHOf0 y₀ _ ((eOf y₀).symm ⟨y, hy₀⟩).2]
      exact congrArg G' (congrArg Subtype.val ((eOf y₀).apply_symm_apply ⟨y, hy₀⟩))
    · exact hGhom_off_U 0 hex
  let G₁ : SphereModel m → EuclideanSpace ℝ (Fin m) := fun y ↦ Ghom (1, y)
  have hG₁_cont : Continuous G₁ := hGhom_cont.comp (continuous_const.prodMk continuous_id)
  have hGhom_h_ne : ∀ p : I × SphereModel m, (Ghom p, h p.2) ≠ 0 := by
    rintro ⟨s, y⟩ hEq
    have hGy : Ghom (s, y) = 0 := congrArg Prod.fst hEq
    have hhy : h y = 0 := congrArg Prod.snd hEq
    by_cases hex : ∃ y₀ : Z₀', y ∈ UOf y₀
    · obtain ⟨y₀, hy₀⟩ := hex
      linarith [hh_one y₀.1 y₀.2 y (hUOf_sub y₀ hy₀)]
    · have hG'y : G' y = 0 := (hGhom_off_U s hex).symm.trans hGy
      rcases hZ₀'_cover y hG'y with hy_mem | hneg_mem
      · linarith [hh_one y hy_mem y (Metric.mem_closedBall_self (half_pos hε_pos).le)]
      · have hy_ball : y ∈ Metric.closedBall (-(-y)) (ε / 2) := by
          rw [neg_neg]; exact Metric.mem_closedBall_self (half_pos hε_pos).le
        linarith [hh_neg_one (-y) hneg_mem y hy_ball]
  have hGH_ne : ∀ y, (G' y, h y) ≠ 0 := fun y ↦ hGhom0 y ▸ hGhom_h_ne (0, y)
  have hG₁H_ne : ∀ y, (G₁ y, h y) ≠ 0 := fun y ↦ hGhom_h_ne (1, y)
  have hGH_odd : ∀ y, (G' (-y), h (-y)) = -(G' y, h y) := fun y ↦
    Prod.ext (hG'_odd y) (hh_odd y)
  let Ĝ := ContinuousMap.normalizeToSphere (snocEquiv m) (fun y ↦ (G' y, h y))
    (hG'_cont.prodMk hh_cont) hGH_ne
  let Ĝ₁ := ContinuousMap.normalizeToSphere (snocEquiv m) (fun y ↦ (G₁ y, h y))
    (hG₁_cont.prodMk hh_cont) hG₁H_ne
  have hhom : Ĝ.Homotopic Ĝ₁ := by
    have hsnoc_cont : Continuous (fun p : I × SphereModel m ↦ snocEquiv m (Ghom p, h p.2)) :=
      (snocEquiv m).continuous.comp (hGhom_cont.prodMk (hh_cont.comp continuous_snd))
    have hmem_sph : ∀ p : I × SphereModel m,
        ‖snocEquiv m (Ghom p, h p.2)‖⁻¹ • snocEquiv m (Ghom p, h p.2) ∈ SphereModel m := fun p ↦ by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr
          ((snocEquiv m).map_eq_zero_iff.not.mpr (hGhom_h_ne p)))]
    refine ⟨{
      toFun := fun p ↦ ⟨‖snocEquiv m (Ghom p, h p.2)‖⁻¹ • snocEquiv m (Ghom p, h p.2), hmem_sph p⟩
      continuous_toFun := ((hsnoc_cont.norm.inv₀ fun p ↦
        norm_ne_zero_iff.mpr ((snocEquiv m).map_eq_zero_iff.not.mpr (hGhom_h_ne p))).smul
          hsnoc_cont).subtype_mk hmem_sph
      map_zero_left := fun y ↦ Subtype.ext <| by
        simp [Ĝ, ContinuousMap.coe_normalizeToSphere_apply, hGhom0 y]
      map_one_left := fun y ↦ Subtype.ext <| by
        simp [Ĝ₁, G₁, ContinuousMap.coe_normalizeToSphere_apply] }⟩
  have hdeg₁ : Odd Ĝ₁.sphereDegree := hhom.sphereDegree_eq ▸
    ContinuousMap.odd_sphereDegree_normalizeToSphere (snocEquiv m)
      (hG'_cont.prodMk hh_cont) hGH_ne hGH_odd
  have hZ₀'_iff : ∀ y, (G₁ y = 0 ∧ 0 < h y) ↔ y ∈ Z₀' := by
    intro y
    constructor
    · rintro ⟨hG₁y, hhy⟩
      by_cases hex : ∃ y₀ : Z₀', y ∈ UOf y₀
      · obtain ⟨y₀, hy₀⟩ := hex
        rw [show G₁ y = Ghom (1, y) from rfl, hGhom_on_U y₀ 1 hy₀] at hG₁y
        by_cases hv0 : ((eOf y₀).symm ⟨y, hy₀⟩).1 = 0
        · have hy_eq : y = y₀.1 := by
            have := congrArg Subtype.val ((eOf y₀).apply_symm_apply ⟨y, hy₀⟩)
            change χOf y₀ ((eOf y₀).symm ⟨y, hy₀⟩).1 = y at this
            rw [← this, hv0, hχOf_zero y₀]
          exact hy_eq ▸ y₀.2
        · exact absurd hG₁y (hHOf_ne y₀ _ _ ((eOf y₀).symm ⟨y, hy₀⟩).2 hv0)
      · have hG'y : G' y = 0 := (hGhom_off_U 1 hex).symm.trans hG₁y
        rcases hZ₀'_cover y hG'y with hy_mem | hneg_mem
        · exact absurd ⟨⟨y, hy_mem⟩, ⟨0, Metric.mem_ball_self (hrOf_pos ⟨y, hy_mem⟩)⟩,
            hχOf_zero ⟨y, hy_mem⟩⟩ hex
        · have hy_ball : y ∈ Metric.closedBall (-(-y)) (ε / 2) := by
            rw [neg_neg]; exact Metric.mem_closedBall_self (half_pos hε_pos).le
          linarith [hh_neg_one (-y) hneg_mem y hy_ball]
    · intro hy
      let y₀ : Z₀' := ⟨y, hy⟩
      have hy₀ : y ∈ UOf y₀ := ⟨⟨0, Metric.mem_ball_self (hrOf_pos y₀)⟩, hχOf_zero y₀⟩
      have hv0 : ((eOf y₀).symm ⟨y, hy₀⟩).1 = 0 := by
        have hEq : (eOf y₀).symm ⟨y, hy₀⟩ = ⟨0, Metric.mem_ball_self (hrOf_pos y₀)⟩ :=
          (eOf y₀).symm_apply_eq.mpr (Subtype.ext (hχOf_zero y₀)).symm
        exact congrArg Subtype.val hEq
      have hψ1 : ψOf y₀ 0 = 1 := hψOf_one y₀ <| by
        rw [norm_zero]
        exact div_pos (hrOf_pos y₀) (by norm_num : (0 : ℝ) < 4)
      refine ⟨?_, ?_⟩
      · rw [show G₁ y = Ghom (1, y) from rfl, hGhom_on_U y₀ 1 hy₀, hv0,
          show mulI 1 y₀ 0 = 1 from Subtype.ext (by simp [mulI, hψ1]),
          hHOf1 y₀ 0 (Metric.mem_ball_self (hrOf_pos y₀)), map_zero]
      · rw [hh_one y hy y (Metric.mem_closedBall_self (half_pos hε_pos).le)]
        exact zero_lt_one
  have hZ₀'_one : ∀ y₀ ∈ Z₀', h =ᶠ[𝓝 y₀] (fun _ ↦ 1) := fun y₀ hy₀ ↦
    Filter.eventually_of_mem (Metric.closedBall_mem_nhds y₀ (half_pos hε_pos))
      fun y hy ↦ hh_one y₀ hy₀ y hy
  have hloc₁ : IsLocalHomeomorphOn G₁ (Z₀' : Set (SphereModel m)) := by
    rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
    intro y hy
    let y₀ : Z₀' := ⟨y, hy⟩
    let B₄ : Set (EuclideanSpace ℝ (Fin m)) := Metric.ball 0 (rOf y₀ / 4)
    have hB₄_sub : B₄ ⊆ Metric.ball 0 (rOf y₀) :=
      Metric.ball_subset_ball (by linarith [hrOf_pos y₀])
    have he₄_emb : Topology.IsOpenEmbedding (B₄.domRestrict (χOf y₀)) :=
      (hχOf_emb y₀).comp ⟨Topology.IsEmbedding.inclusion hB₄_sub, by
        rw [Set.range_inclusion]; exact Metric.isOpen_ball.preimage continuous_subtype_val⟩
    let V₄ : Set (SphereModel m) := Set.range (B₄.domRestrict (χOf y₀))
    have hyV₄ : y ∈ V₄ := ⟨⟨0, Metric.mem_ball_self (by linarith [hrOf_pos y₀])⟩, hχOf_zero y₀⟩
    have hV₄_sub_U : V₄ ⊆ UOf y₀ := by
      rintro _ ⟨v, rfl⟩; exact ⟨⟨v.1, hB₄_sub v.2⟩, rfl⟩
    let iso₄ : ↥V₄ ≃ₜ ↥B₄ := he₄_emb.toHomeomorph.symm
    have hdom_eq : V₄.domRestrict G₁ =
        (MOf y₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) ∘ Subtype.val ∘ iso₄ := by
      funext z
      have hzU : z.1 ∈ UOf y₀ := hV₄_sub_U z.2
      change Ghom (1, z.1) = MOf y₀ (iso₄ z).1
      rw [hGhom_on_U y₀ 1 hzU]
      have hv_eq : ((eOf y₀).symm ⟨z.1, hzU⟩).1 = (iso₄ z).1 := by
        have happly : χOf y₀ (iso₄ z).1 = z.1 :=
          congrArg Subtype.val (he₄_emb.toHomeomorph.apply_symm_apply ⟨z.1, z.2⟩)
        have hEq : (eOf y₀).symm ⟨z.1, hzU⟩ = ⟨(iso₄ z).1, hB₄_sub (iso₄ z).2⟩ :=
          (eOf y₀).symm_apply_eq.mpr (Subtype.ext happly).symm
        exact congrArg Subtype.val hEq
      have hv_lt : ‖((eOf y₀).symm ⟨z.1, hzU⟩).1‖ < rOf y₀ / 4 :=
        hv_eq ▸ mem_ball_zero_iff.mp (iso₄ z).2
      rw [show mulI 1 y₀ ((eOf y₀).symm ⟨z.1, hzU⟩).1 = 1 from
          Subtype.ext (by simp [mulI, hψOf_one y₀ hv_lt]),
        hHOf1 y₀ _ ((eOf y₀).symm ⟨z.1, hzU⟩).2, hv_eq]
    have hcomp_emb : Topology.IsOpenEmbedding
        ((MOf y₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) ∘ Subtype.val ∘ iso₄) :=
      (MOf y₀).toHomeomorph.isOpenEmbedding.comp
        (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp iso₄.isOpenEmbedding)
    rw [← hdom_eq] at hcomp_emb
    exact ⟨V₄, he₄_emb.isOpen_range.mem_nhds hyV₄, hcomp_emb⟩
  have hcard' := zmod2_card_zeroSet_of_odd_sphereDegree G₁ h hG₁_cont hh_cont hG₁H_ne hdeg₁ Z₀'
    hZ₀'_iff hZ₀'_one hloc₁
  simpa [Z₀'] using hcard'

/-- **Antipodal zero-pair parity (`Odd` form, local-linear-homotopy case)**: under the hypotheses
of `card_antipodalZeroPairs_zmod2_eq_one_of_localLinearHomotopy`, `Odd Z₀.card`. -/
theorem odd_card_antipodalZeroPairs_of_localLinearHomotopy
    {m : ℕ} {X : Type*} [TopologicalSpace X]
    {ι : X → X} (Θ : X ≃ₜ SphereModel m) (hΘ_odd : ∀ z, Θ (ι z) = -Θ z)
    {G : X → EuclideanSpace ℝ (Fin m)} (hG_cont : Continuous G)
    (hG_odd : ∀ z, G (ι z) = -G z) (Z₀ : Finset X)
    (hZ₀_zero : ∀ z ∈ Z₀, G z = 0)
    (hZ₀_asym : ∀ z ∈ Z₀, ι z ∉ Z₀)
    (hZ₀_cover : ∀ z, G z = 0 → z ∈ Z₀ ∨ ι z ∈ Z₀)
    (hlin : ∀ z₀ ∈ Z₀,
      ∃ (δ : ℝ) (χ : EuclideanSpace ℝ (Fin m) → X)
        (M : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
        (H : unitInterval × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)),
        0 < δ ∧
        Topology.IsOpenEmbedding ((Metric.ball 0 δ).domRestrict χ) ∧
        χ 0 = z₀ ∧
        ContinuousOn H (Set.univ ×ˢ Metric.ball 0 δ) ∧
        (∀ v ∈ Metric.ball 0 δ, H (0, v) = G (χ v)) ∧
        (∀ v ∈ Metric.ball 0 δ, H (1, v) = M v) ∧
        (∀ t : unitInterval, ∀ v ∈ Metric.ball 0 δ, v ≠ 0 → H (t, v) ≠ 0)) :
    Odd Z₀.card :=
  odd_of_zmod2_eq_one <|
    card_antipodalZeroPairs_zmod2_eq_one_of_localLinearHomotopy Θ hΘ_odd hG_cont hG_odd Z₀
      hZ₀_zero hZ₀_asym hZ₀_cover hlin

end MainTheorems

/-! ### 4. Base-case non-vacuity and sharpness benchmarks -/

section Benchmarks

private lemma sphereModel1_sq_sum (x : SphereModel 1) :
    (x.1.ofLp 0) ^ 2 + (x.1.ofLp 1) ^ 2 = 1 := by
  have h1 := congrArg (· ^ 2) (mem_sphere_zero_iff_norm.mp x.2)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
  simpa [Real.norm_eq_abs, sq_abs] using h1

/-- Canonical odd linear coordinate projection `x ↦ x₀` on `SphereModel 1`. -/
def circleCoordZeroMap (x : SphereModel 1) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ x.1.ofLp 0)

/-- Explicit definition of `AlgebraicTopology.circleCoordZeroMap`. -/
theorem circleCoordZeroMap_def (x : SphereModel 1) :
    circleCoordZeroMap x = WithLp.toLp 2 (fun _ ↦ x.1.ofLp 0) := by
  unfold circleCoordZeroMap; rfl

@[simp, grind =]
theorem circleCoordZeroMap_apply (x : SphereModel 1) (i : Fin 1) :
    (circleCoordZeroMap x).ofLp i = x.1.ofLp 0 := by
  rw [circleCoordZeroMap_def]

private lemma continuous_circleCoordZeroMap : Continuous circleCoordZeroMap :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun _ ↦
    (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)

private lemma circleCoordZeroMap_neg (x : SphereModel 1) :
    circleCoordZeroMap (-x) = -circleCoordZeroMap x := by
  ext i; simp

private def circleNorthPole : SphereModel 1 :=
  ⟨EuclideanSpace.single (Fin.last 1) 1, by simp⟩

private lemma circleCoordZeroMap_zero_iff (x : SphereModel 1) :
    circleCoordZeroMap x = 0 ↔ x = circleNorthPole ∨ x = -circleNorthPole := by
  have hsq := sphereModel1_sq_sum x
  constructor
  · intro hx
    have hx0 : x.1.ofLp 0 = 0 := by
      simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w.ofLp 0) hx
    rw [hx0, zero_pow two_ne_zero, zero_add] at hsq
    rcases sq_eq_one_iff.mp hsq with hx1 | hx1
    · left
      apply Subtype.ext; ext i; fin_cases i <;>
        simp [circleNorthPole, EuclideanSpace.single, hx0, hx1]
    · right
      apply Subtype.ext; ext i; fin_cases i <;>
        simp [circleNorthPole, EuclideanSpace.single, hx0, hx1]
  · rintro (rfl | rfl) <;> ext i <;>
      simp [circleNorthPole, EuclideanSpace.single]

private lemma circleCoordZeroMap_chart :
    ∃ (χ : EuclideanSpace ℝ (Fin 1) → SphereModel 1),
      Topology.IsOpenEmbedding ((Metric.ball 0 1).domRestrict χ) ∧
      χ 0 = circleNorthPole ∧
      (∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1, circleCoordZeroMap (χ v) = v) ∧
      IsLocalHomeomorphOn circleCoordZeroMap ({circleNorthPole} : Set (SphereModel 1)) := by
  let χ : EuclideanSpace ℝ (Fin 1) → SphereModel 1 := fun v ↦
    if hv : (v.ofLp 0) ^ 2 ≤ 1 then
      ⟨WithLp.toLp 2 ![v.ofLp 0, Real.sqrt (1 - (v.ofLp 0) ^ 2)], by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.sq_sqrt (sub_nonneg.mpr hv)]
        norm_num⟩
    else circleNorthPole
  have hball_sq : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1, (v.ofLp 0) ^ 2 < 1 := by
    intro v hv
    have hv' : |v.ofLp 0| < 1 := by
      have hle : |v.ofLp 0| ≤ ‖v‖ := by
        rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le v 0
      exact lt_of_le_of_lt hle (mem_ball_zero_iff.mp hv)
    have hmul : |v.ofLp 0| * |v.ofLp 0| < 1 * 1 :=
      mul_self_lt_mul_self (abs_nonneg _) hv'
    calc (v.ofLp 0) ^ 2 = |v.ofLp 0| ^ 2 := (sq_abs _).symm
      _ = |v.ofLp 0| * |v.ofLp 0| := sq _
      _ < 1 := by linarith
  have hχ_ball : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
      (χ v).1 = WithLp.toLp 2 ![v.ofLp 0, Real.sqrt (1 - (v.ofLp 0) ^ 2)] := fun v hv ↦ by
    have hle : (v.ofLp 0) ^ 2 ≤ 1 := (hball_sq v hv).le
    dsimp only [χ]
    rw [dite_eq_left hle]
  let V : Set (SphereModel 1) := {z | 0 < z.1.ofLp 1}
  have hV_open : IsOpen V :=
    isOpen_lt continuous_const ((continuous_apply 1).comp
      ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val))
  have hV_lt : ∀ z : V, (z.1.1.ofLp 0) ^ 2 < 1 := fun z ↦ by
    have hsq := sphereModel1_sq_sum z.1
    have hz1 : 0 < z.1.1.ofLp 1 := z.2
    nlinarith [sq_pos_of_pos hz1]
  have hmem_ball : ∀ z : V,
      WithLp.toLp 2 (fun _ : Fin 1 ↦ z.1.1.ofLp 0) ∈
        Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    fun z ↦ by
      rw [mem_ball_zero_iff, EuclideanSpace.norm_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
        Finset.sum_singleton, Real.norm_eq_abs, sq_abs]
      exact (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hV_lt z)
  let e : ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) ≃ₜ ↥V :=
    { toFun := fun v ↦ ⟨χ v.1, by
        change 0 < (χ v.1).1.ofLp 1
        rw [hχ_ball v.1 v.2]
        exact Real.sqrt_pos.mpr (sub_pos.mpr (hball_sq v.1 v.2))⟩
      invFun := fun z ↦ ⟨WithLp.toLp 2 (fun _ ↦ z.1.1.ofLp 0), hmem_ball z⟩
      left_inv := fun v ↦ by
        apply Subtype.ext; ext i; fin_cases i
        simp [hχ_ball v.1 v.2]
      right_inv := fun z ↦ by
        have hsq := sphereModel1_sq_sum z.1
        have hz1 : 0 ≤ z.1.1.ofLp 1 := (z.2 : 0 < z.1.1.ofLp 1).le
        apply Subtype.ext; apply Subtype.ext; ext i; fin_cases i
        · simp [hχ_ball _ (hmem_ball z)]
        · simp [hχ_ball _ (hmem_ball z),
            show 1 - (z.1.1.ofLp 0) ^ 2 = (z.1.1.ofLp 1) ^ 2 by linarith, Real.sqrt_sq hz1]
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        have hcont_x : Continuous (fun v : ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) ↦
            v.1.ofLp 0) :=
          (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
        have hcont_vec : Continuous (fun v : ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) ↦
            WithLp.toLp 2 ![v.1.ofLp 0, Real.sqrt (1 - (v.1.ofLp 0) ^ 2)]) :=
          (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ by
            fin_cases i
            · exact hcont_x
            · exact (continuous_const.sub (hcont_x.pow 2)).sqrt
        exact hcont_vec.congr fun v ↦ (hχ_ball v.1 v.2).symm
      continuous_invFun := by
        have hz0 : Continuous (fun z : ↥V ↦ z.1.1.ofLp 0) :=
          (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp
            (continuous_subtype_val.comp continuous_subtype_val))
        exact Continuous.subtype_mk
          ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ hz0)) _ }
  have he_emb : Topology.IsOpenEmbedding ((Metric.ball 0 1).domRestrict χ) :=
    hV_open.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  have hχ0 : χ 0 = circleNorthPole := by
    apply Subtype.ext; ext i; fin_cases i <;>
      simp [χ, circleNorthPole, EuclideanSpace.single]
  have hGχ : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1, circleCoordZeroMap (χ v) = v :=
    fun v hv ↦ by ext i; fin_cases i; simp [hχ_ball v hv]
  have hloc : IsLocalHomeomorphOn circleCoordZeroMap ({circleNorthPole} : Set (SphereModel 1)) := by
    rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
    rintro z hz
    rw [Set.mem_singleton_iff.mp hz]
    have hzV : circleNorthPole ∈ V := by simp [V, circleNorthPole, EuclideanSpace.single]
    have hdom : V.domRestrict circleCoordZeroMap = Subtype.val ∘ e.symm := by
      funext w; ext i; simp [e]
    refine ⟨V, hV_open.mem_nhds hzV, ?_⟩
    rw [hdom]
    exact Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding
  exact ⟨χ, he_emb, hχ0, hGχ, hloc⟩

/-- **Non-vacuity base-case benchmark on `S¹`**: `circleCoordZeroMap` with north pole singleton
`Z₀ = {(0, 1)}` jointly satisfies all hypotheses of both
`odd_card_antipodalZeroPairs_of_isLocalHomeomorph` and
`odd_card_antipodalZeroPairs_of_localLinearHomotopy`, confirming `Odd Z₀.card` with `Z₀.card = 1`.
-/
theorem circleCoordZero_witness :
    ∃ Z₀ : Finset (SphereModel 1),
      Continuous circleCoordZeroMap ∧
      (∀ x, circleCoordZeroMap (-x) = -circleCoordZeroMap x) ∧
      (∀ z ∈ Z₀, circleCoordZeroMap z = 0) ∧
      (∀ z ∈ Z₀, -z ∉ Z₀) ∧
      (∀ z, circleCoordZeroMap z = 0 → z ∈ Z₀ ∨ -z ∈ Z₀) ∧
      IsLocalHomeomorphOn circleCoordZeroMap (Z₀ : Set (SphereModel 1)) ∧
      (∀ z₀ ∈ Z₀,
        ∃ (δ : ℝ) (χ : EuclideanSpace ℝ (Fin 1) → SphereModel 1)
          (M : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] EuclideanSpace ℝ (Fin 1))
          (H : unitInterval × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
          0 < δ ∧
          Topology.IsOpenEmbedding ((Metric.ball 0 δ).domRestrict χ) ∧
          χ 0 = z₀ ∧
          ContinuousOn H (Set.univ ×ˢ Metric.ball 0 δ) ∧
          (∀ v ∈ Metric.ball 0 δ, H (0, v) = circleCoordZeroMap (χ v)) ∧
          (∀ v ∈ Metric.ball 0 δ, H (1, v) = M v) ∧
          (∀ t : unitInterval, ∀ v ∈ Metric.ball 0 δ, v ≠ 0 → H (t, v) ≠ 0)) ∧
      Odd Z₀.card ∧
      Z₀.card = 1 := by
  let Z₀ : Finset (SphereModel 1) := {circleNorthPole}
  obtain ⟨χ, hχ_emb, hχ0, hGχ, hloc⟩ := circleCoordZeroMap_chart
  have hzero : ∀ z ∈ Z₀, circleCoordZeroMap z = 0 := fun z hz ↦ by
    rw [Finset.mem_singleton.mp hz]
    exact (circleCoordZeroMap_zero_iff _).mpr (Or.inl rfl)
  have hasym : ∀ z ∈ Z₀, -z ∉ Z₀ := fun z hz hneg ↦ by
    rw [Finset.mem_singleton] at hz hneg
    rw [hz] at hneg
    have h1 := congrArg (fun p : SphereModel 1 ↦ p.1.ofLp 1) hneg
    simp [circleNorthPole, EuclideanSpace.single] at h1
    norm_num at h1
  have hcover : ∀ z, circleCoordZeroMap z = 0 → z ∈ Z₀ ∨ -z ∈ Z₀ := fun z hz ↦ by
    rcases (circleCoordZeroMap_zero_iff z).mp hz with h | h
    · exact Or.inl (Finset.mem_singleton.mpr h)
    · exact Or.inr (Finset.mem_singleton.mpr (by rw [h, neg_neg]))
  have hlocZ : IsLocalHomeomorphOn circleCoordZeroMap (Z₀ : Set (SphereModel 1)) := by
    rw [Finset.coe_singleton]; exact hloc
  have hlin : ∀ z₀ ∈ Z₀,
      ∃ (δ : ℝ) (χ : EuclideanSpace ℝ (Fin 1) → SphereModel 1)
        (M : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] EuclideanSpace ℝ (Fin 1))
        (H : unitInterval × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
        0 < δ ∧
        Topology.IsOpenEmbedding ((Metric.ball 0 δ).domRestrict χ) ∧
        χ 0 = z₀ ∧
        ContinuousOn H (Set.univ ×ˢ Metric.ball 0 δ) ∧
        (∀ v ∈ Metric.ball 0 δ, H (0, v) = circleCoordZeroMap (χ v)) ∧
        (∀ v ∈ Metric.ball 0 δ, H (1, v) = M v) ∧
        (∀ t : unitInterval, ∀ v ∈ Metric.ball 0 δ, v ≠ 0 → H (t, v) ≠ 0) :=
    fun z₀ hz₀ ↦ by
      rw [Finset.mem_singleton.mp hz₀]
      exact ⟨1, χ, ContinuousLinearEquiv.refl ℝ _, fun p ↦ p.2, zero_lt_one, hχ_emb, hχ0,
        continuous_snd.continuousOn, fun v hv ↦ (hGχ v hv).symm, fun _ _ ↦ rfl,
        fun _ _ _ hv0 ↦ hv0⟩
  have hodd : Odd Z₀.card := odd_card_antipodalZeroPairs_of_localLinearHomotopy
    (Homeomorph.refl (SphereModel 1)) (fun _ ↦ rfl) continuous_circleCoordZeroMap
    circleCoordZeroMap_neg Z₀ hzero hasym hcover hlin
  exact ⟨Z₀, continuous_circleCoordZeroMap, circleCoordZeroMap_neg, hzero, hasym, hcover, hlocZ,
    hlin, hodd, Finset.card_singleton _⟩

/-- Even quadratic coordinate map `x ↦ x₀² - 1 / 2` on `SphereModel 1`, serving as a sharpness
counterexample showing oddness of `G` is essential in the antipodal zero-pair parity theorems. -/
def circleEvenZeroMap (x : SphereModel 1) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ x.1.ofLp 0 ^ 2 - 1 / 2)

/-- Explicit definition of `AlgebraicTopology.circleEvenZeroMap`. -/
theorem circleEvenZeroMap_def (x : SphereModel 1) :
    circleEvenZeroMap x = WithLp.toLp 2 (fun _ ↦ x.1.ofLp 0 ^ 2 - 1 / 2) := by
  unfold circleEvenZeroMap; rfl

@[simp, grind =]
theorem circleEvenZeroMap_apply (x : SphereModel 1) (i : Fin 1) :
    (circleEvenZeroMap x).ofLp i = x.1.ofLp 0 ^ 2 - 1 / 2 := by
  rw [circleEvenZeroMap_def]

private lemma continuous_circleEvenZeroMap : Continuous circleEvenZeroMap :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun _ ↦
    ((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)).pow 2
      |>.sub continuous_const

private lemma circleEvenZeroMap_neg (x : SphereModel 1) :
    circleEvenZeroMap (-x) = circleEvenZeroMap x := by
  ext i; simp

/-- **Sharpness counterexample on `S¹`**: `circleEvenZeroMap` is continuous, even
(`f (-x) = f x`), and a local homeomorphism at its zeros, with `Z₀ = {(±1/√2, 1/√2)}` partitioning
its zeros into antipodal pairs, yet `Z₀.card = 2` (`Even Z₀.card`, `¬ Odd Z₀.card`). -/
theorem circleEvenZero_counterexample :
    ∃ Z₀ : Finset (SphereModel 1),
      Continuous circleEvenZeroMap ∧
      (∀ x, circleEvenZeroMap (-x) = circleEvenZeroMap x) ∧
      (∀ z ∈ Z₀, circleEvenZeroMap z = 0) ∧
      (∀ z ∈ Z₀, -z ∉ Z₀) ∧
      (∀ z, circleEvenZeroMap z = 0 → z ∈ Z₀ ∨ -z ∈ Z₀) ∧
      IsLocalHomeomorphOn circleEvenZeroMap (Z₀ : Set (SphereModel 1)) ∧
      Z₀.card = 2 ∧
      Even Z₀.card ∧
      ¬ Odd Z₀.card := by
  let c : ℝ := 1 / Real.sqrt 2
  let p₁ : SphereModel 1 := ⟨WithLp.toLp 2 ![c, c], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, c]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    norm_num⟩
  let p₂ : SphereModel 1 := ⟨WithLp.toLp 2 ![-c, c], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, abs_neg, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, c]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    norm_num⟩
  let Z₀ : Finset (SphereModel 1) := {p₁, p₂}
  have hc_pos : 0 < c := by positivity
  have hc_sq : c ^ 2 = 1 / 2 := by dsimp [c]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hp_ne : p₁ ≠ p₂ := fun hEq ↦ by
    have h0 := congrArg (fun p : SphereModel 1 ↦ p.1.ofLp 0) hEq
    simp [p₁, p₂] at h0; linarith
  have hzero : ∀ z ∈ Z₀, circleEvenZeroMap z = 0 := fun z hz ↦ by
    ext i
    rcases Finset.mem_insert.mp hz with rfl | hz2
    · simp [p₁, hc_sq]
    · rw [Finset.mem_singleton.mp hz2]; simp [p₂, hc_sq]
  have hasym : ∀ z ∈ Z₀, -z ∉ Z₀ := fun z hz hneg ↦ by
    have hz1 : 0 < z.1.ofLp 1 := by
      rcases Finset.mem_insert.mp hz with rfl | hz2
      · simpa [p₁] using hc_pos
      · rw [Finset.mem_singleton.mp hz2]; simpa [p₂] using hc_pos
    have hneg1 : 0 < (-z).1.ofLp 1 := by
      rcases Finset.mem_insert.mp hneg with h | h
      · rw [h]; simpa [p₁] using hc_pos
      · rw [Finset.mem_singleton.mp h]; simpa [p₂] using hc_pos
    have hneg1' : (-z).1.ofLp 1 = -z.1.ofLp 1 := rfl
    linarith
  have hcover : ∀ z, circleEvenZeroMap z = 0 → z ∈ Z₀ ∨ -z ∈ Z₀ := fun z hz ↦ by
    have hx0_sq : (z.1.ofLp 0) ^ 2 = 1 / 2 := by
      have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w.ofLp 0) hz
      simp only [circleEvenZeroMap_apply, PiLp.zero_apply] at h0
      linarith
    have hsq := sphereModel1_sq_sum z
    have hx1_sq : (z.1.ofLp 1) ^ 2 = 1 / 2 := by linarith
    have hx0 : z.1.ofLp 0 = c ∨ z.1.ofLp 0 = -c :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (hx0_sq.trans hc_sq.symm)
    have hx1 : z.1.ofLp 1 = c ∨ z.1.ofLp 1 = -c :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (hx1_sq.trans hc_sq.symm)
    rcases hx1 with h1p | h1n
    · left
      rcases hx0 with h0p | h0n
      · exact (show z = p₁ from Subtype.ext <| by ext i; fin_cases i <;> simp [p₁, h0p, h1p]) ▸
          Finset.mem_insert_self p₁ {p₂}
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr <|
          Subtype.ext <| by ext i; fin_cases i <;> simp [p₂, h0n, h1p])
    · right
      rcases hx0 with h0p | h0n
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr <|
          Subtype.ext <| by ext i; fin_cases i <;> simp [p₂, h0p, h1n])
      · exact (show -z = p₁ from Subtype.ext <| by ext i; fin_cases i <;> simp [p₁, h0n, h1n]) ▸
          Finset.mem_insert_self p₁ {p₂}
  let V_cod : Set (EuclideanSpace ℝ (Fin 1)) := {w | -(1 / 2 : ℝ) < w.ofLp 0 ∧ w.ofLp 0 < 1 / 2}
  have hV_cod_open : IsOpen V_cod :=
    (isOpen_lt continuous_const ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _))).inter
      (isOpen_lt ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)) continuous_const)
  have hloc_quad : ∀ (sg : ℝ), sg = 1 ∨ sg = -1 → ∀ (z : SphereModel 1),
      0 < sg * z.1.ofLp 0 → 0 < z.1.ofLp 1 →
      ∃ U ∈ 𝓝 z, Topology.IsOpenEmbedding (U.domRestrict circleEvenZeroMap) := by
    intro sg hsg z hz0 hz1
    let U : Set (SphereModel 1) := {x | 0 < sg * x.1.ofLp 0 ∧ 0 < x.1.ofLp 1}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const (continuous_const.mul
        ((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)))).inter
      (isOpen_lt continuous_const ((continuous_apply 1).comp
        ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)))
    have hsg_sq : sg ^ 2 = 1 := by rcases hsg with rfl | rfl <;> norm_num
    have hU_to_V : ∀ x : U, circleEvenZeroMap x.1 ∈ V_cod := fun x ↦ by
      have hsq := sphereModel1_sq_sum x.1
      have hx0_pos : 0 < (x.1.1.ofLp 0) ^ 2 := sq_pos_of_ne_zero fun h0 ↦ by
        have hx0 := x.2.1; rw [h0, mul_zero] at hx0; exact lt_irrefl 0 hx0
      have hx1_pos : 0 < (x.1.1.ofLp 1) ^ 2 := sq_pos_of_pos x.2.2
      change -(1 / 2 : ℝ) < x.1.1.ofLp 0 ^ 2 - 1 / 2 ∧ x.1.1.ofLp 0 ^ 2 - 1 / 2 < 1 / 2
      constructor <;> linarith
    let e : ↥U ≃ₜ ↥V_cod :=
      { toFun := fun x ↦ ⟨circleEvenZeroMap x.1, hU_to_V x⟩
        invFun := fun w ↦
          have hw1 : 0 < w.1.ofLp 0 + 1 / 2 := by linarith [w.2.1]
          have hw2 : 0 < 1 - (w.1.ofLp 0 + 1 / 2) := by linarith [w.2.2]
          ⟨⟨WithLp.toLp 2 ![sg * Real.sqrt (w.1.ofLp 0 + 1 / 2),
              Real.sqrt (1 - (w.1.ofLp 0 + 1 / 2))], by
            rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
            simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
              mul_pow, hsg_sq, one_mul, Real.sq_sqrt hw1.le, Real.sq_sqrt hw2.le]
            norm_num⟩, by
            constructor
            · change 0 < sg * (sg * Real.sqrt (w.1.ofLp 0 + 1 / 2))
              rw [← mul_assoc, ← sq, hsg_sq, one_mul]
              exact Real.sqrt_pos.mpr hw1
            · exact Real.sqrt_pos.mpr hw2⟩
        left_inv := fun x ↦ by
          have hsq := sphereModel1_sq_sum x.1
          have hx0_nonneg : 0 ≤ sg * x.1.1.ofLp 0 := x.2.1.le
          have hsqrt : sg * Real.sqrt (x.1.1.ofLp 0 ^ 2) = x.1.1.ofLp 0 := by
            have heq : x.1.1.ofLp 0 ^ 2 = (sg * x.1.1.ofLp 0) ^ 2 := by
              rw [mul_pow, hsg_sq, one_mul]
            rw [heq, Real.sqrt_sq hx0_nonneg, ← mul_assoc, ← sq, hsg_sq, one_mul]
          apply Subtype.ext; apply Subtype.ext; ext i; fin_cases i
          · simp [hsqrt]
          · simp [show 1 - x.1.1.ofLp 0 ^ 2 = x.1.1.ofLp 1 ^ 2 by linarith, Real.sqrt_sq x.2.2.le]
        right_inv := fun w ↦ by
          have hw1 : 0 ≤ w.1.ofLp 0 + 1 / 2 := by linarith [w.2.1]
          apply Subtype.ext; ext i; fin_cases i
          change (sg * Real.sqrt (w.1.ofLp 0 + 1 / 2)) ^ 2 - 1 / 2 = w.1.ofLp 0
          rw [mul_pow, hsg_sq, one_mul, Real.sq_sqrt hw1]
          ring
        continuous_toFun :=
          Continuous.subtype_mk (continuous_circleEvenZeroMap.comp continuous_subtype_val) _
        continuous_invFun := by
          have hw0 : Continuous (fun w : ↥V_cod ↦ w.1.ofLp 0) :=
            (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
          refine Continuous.subtype_mk (Continuous.subtype_mk
            ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) _) _
          fin_cases i
          · exact continuous_const.mul ((hw0.add continuous_const).sqrt)
          · exact (continuous_const.sub (hw0.add continuous_const)).sqrt }
    refine ⟨U, hU_open.mem_nhds ⟨hz0, hz1⟩, ?_⟩
    have hdom : U.domRestrict circleEvenZeroMap = Subtype.val ∘ e := rfl
    rw [hdom]
    exact hV_cod_open.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  have hloc : IsLocalHomeomorphOn circleEvenZeroMap (Z₀ : Set (SphereModel 1)) := by
    rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz2
    · exact hloc_quad 1 (Or.inl rfl) p₁ (by simpa [p₁] using hc_pos) (by simpa [p₁] using hc_pos)
    · rw [Finset.mem_singleton.mp hz2]
      exact hloc_quad (-1) (Or.inr rfl) p₂ (by simpa [p₂] using hc_pos)
        (by simpa [p₂] using hc_pos)
  have hcard : Z₀.card = 2 := Finset.card_pair hp_ne
  have heven : Even Z₀.card := by rw [hcard]; exact even_two
  exact ⟨Z₀, continuous_circleEvenZeroMap, circleEvenZeroMap_neg, hzero, hasym, hcover, hloc,
    hcard, heven, Nat.not_odd_iff_even.mpr heven⟩

end Benchmarks

end AlgebraicTopology

end
