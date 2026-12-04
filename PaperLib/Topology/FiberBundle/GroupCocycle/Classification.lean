module

public import PaperLib.Topology.FiberBundle.GroupCocycle.Basic
public import PaperLib.Topology.FiberBundle.PrincipalEquiv.Basic

/-!
# Cocycle Classification and Cover Reconstruction of Principal Bundles

Building on `PaperLib.Topology.FiberBundle.GroupCocycle.Basic` and
`PaperLib.Topology.FiberBundle.PrincipalEquiv.Basic`, this module establishes the complete
classification of topological principal `G`-bundles trivialized over an open cover `U : ι → Set B`
by `TauCeti.TopologicalCechH1 G U`: glued-bundle isomorphism and global-section criteria, transition
cocycles of arbitrary atlas trivializations, explicit bundle reconstruction from transition
cocycles, and the cover-classification bijection without pre-fixing `indexAt`.

## Main declarations

* `TauCeti.IsContinuousCohomologous.principalEquiv`,
  `TauCeti.IsContinuousCohomologous.of_equivariant`,
  `TauCeti.TopologicalCechH1.mk_eq_mk_iff_exists_equivariant`,
  `TauCeti.TopologicalCechH1.mk_eq_mk_iff_nonempty_principalEquiv`,
  `TauCeti.TopologicalCechH1.mk_eq_one_iff_exists_continuous_section`,
  `TauCeti.TopologicalCechH1.mk_eq_one_iff_nonempty_equiv_trivial`,
  `TauCeti.TopologicalCechH1.mk_eq_one_iff_isHomeomorphicTrivialFiberBundle`: classification and
  global-section criteria for glued principal `G`-bundles.
* `TauCeti.isContinuousGroupCocycle_coordChange`,
  `TauCeti.isContinuousGroupCocycle_coordChange_of_baseSet_eq`,
  `TauCeti.principalEquivOfGroupCocycleCoordChange`,
  `TauCeti.principalEquivOfGroupCocycleCoordChangeOfBaseSetEq`,
  `TauCeti.TopologicalCechH1.nonempty_principalEquiv_iff_mk_coordChange_eq`: transition cocycles,
  reconstruction, and cover classification of arbitrary principal `G`-bundles.
-/

public section

open Bundle Filter MulOpposite Set Topology

namespace TauCeti

/-! ### Classification of principal bundles glued from cocycles -/

section GluedClassification

variable {ι B G : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {U : ι → Set B} (hU : ∀ i, IsOpen (U i))
  (indexAt : B → ι) (hindex : ∀ b, b ∈ U (indexAt b))
  {c c' : ι → ι → B → G}
  (hc : IsContinuousGroupCocycle U c) (hc' : IsContinuousGroupCocycle U c')

/-- Explicit principal `G`-bundle isomorphism between the bundles glued from continuously
cohomologous cocycles `c` and `c'`, induced by `TauCeti.homeomorphOfCohomologous`. -/
noncomputable def IsContinuousCohomologous.principalEquiv
    (hcoh : IsContinuousCohomologous U c c') :
    PrincipalBundle.Equiv G
      (fiberBundleCoreOfGroupCocycle U c hc.mul_eq G hU indexAt hindex hc.continuousOn).Fiber
      (fiberBundleCoreOfGroupCocycle U c' hc'.mul_eq G hU indexAt hindex hc'.continuousOn).Fiber :=
  let hex := isContinuousCohomologous_iff.mp hcoh
  let h := hex.choose
  let hh := hex.choose_spec.1
  let hcc' := hex.choose_spec.2
  let H := homeomorphOfCohomologous U c hc.mul_eq hU indexAt hindex hc.continuousOn
    c' hc'.mul_eq hc'.continuousOn h hh hcc'
  { equivAt := fun b ↦
      { toFun := fun v ↦ (H ⟨b, v⟩).2
        invFun := fun v ↦ (H.symm ⟨b, v⟩).2
        left_inv := fun v ↦ by
          have hproj : (H ⟨b, v⟩).proj = b :=
            proj_homeomorphOfCohomologous U c hc.mul_eq hU indexAt hindex hc.continuousOn
              c' hc'.mul_eq hc'.continuousOn h hh hcc' ⟨b, v⟩
          have heta : (⟨b, (H ⟨b, v⟩).2⟩ : TotalSpace G _) = H ⟨b, v⟩ := by
            generalize hz : H ⟨b, v⟩ = z at hproj ⊢
            rcases z with ⟨b', w⟩
            dsimp only at hproj ⊢
            subst hproj
            rfl
          dsimp only
          rw [heta, H.symm_apply_apply]
        right_inv := fun v ↦ by
          have hproj : (H.symm ⟨b, v⟩).proj = b :=
            proj_homeomorphOfCohomologous_symm U c hc.mul_eq hU indexAt hindex hc.continuousOn
              c' hc'.mul_eq hc'.continuousOn h hh hcc' ⟨b, v⟩
          have heta : (⟨b, (H.symm ⟨b, v⟩).2⟩ : TotalSpace G _) = H.symm ⟨b, v⟩ := by
            generalize hz : H.symm ⟨b, v⟩ = z at hproj ⊢
            rcases z with ⟨b', w⟩
            dsimp only at hproj ⊢
            subst hproj
            rfl
          dsimp only
          rw [heta, H.apply_symm_apply] }
    continuous_toFun := H.continuous.congr fun ⟨b, v⟩ ↦ by
      have hproj : (H ⟨b, v⟩).proj = b :=
        proj_homeomorphOfCohomologous U c hc.mul_eq hU indexAt hindex hc.continuousOn
          c' hc'.mul_eq hc'.continuousOn h hh hcc' ⟨b, v⟩
      change H ⟨b, v⟩ = ⟨b, (H ⟨b, v⟩).2⟩
      generalize hz : H ⟨b, v⟩ = z at hproj ⊢
      rcases z with ⟨b', w⟩
      dsimp only at hproj ⊢
      subst hproj
      rfl
    continuous_invFun := H.symm.continuous.congr fun ⟨b, v⟩ ↦ by
      have hproj : (H.symm ⟨b, v⟩).proj = b :=
        proj_homeomorphOfCohomologous_symm U c hc.mul_eq hU indexAt hindex hc.continuousOn
          c' hc'.mul_eq hc'.continuousOn h hh hcc' ⟨b, v⟩
      change H.symm ⟨b, v⟩ = ⟨b, (H.symm ⟨b, v⟩).2⟩
      generalize hz : H.symm ⟨b, v⟩ = z at hproj ⊢
      rcases z with ⟨b', w⟩
      dsimp only at hproj ⊢
      subst hproj
      rfl
    equivAt_op_smul' := fun b p (g : G) ↦
      congrArg TotalSpace.snd
        (homeomorphOfCohomologous_mk_smul U c hc.mul_eq hU indexAt hindex hc.continuousOn
          c' hc'.mul_eq hc'.continuousOn h hh hcc' ⟨b, p⟩ g) }

/-- Forward fiberwise evaluation of `IsContinuousCohomologous.principalEquiv`. -/
@[simp, grind =]
theorem IsContinuousCohomologous.equivAt_principalEquiv
    (hcoh : IsContinuousCohomologous U c c') (b : B)
    (v : (fiberBundleCoreOfGroupCocycle U c hc.mul_eq G hU indexAt hindex hc.continuousOn).Fiber
      b) :
    (hcoh.principalEquiv hU indexAt hindex hc hc').equivAt b v =
      (let hex := isContinuousCohomologous_iff.mp hcoh
       (homeomorphOfCohomologous U c hc.mul_eq hU indexAt hindex hc.continuousOn
        c' hc'.mul_eq hc'.continuousOn hex.choose hex.choose_spec.1 hex.choose_spec.2
        ⟨b, v⟩).2) := (rfl)

/-- Inverse fiberwise evaluation of `IsContinuousCohomologous.principalEquiv`. -/
@[simp, grind =]
theorem IsContinuousCohomologous.equivAt_principalEquiv_symm
    (hcoh : IsContinuousCohomologous U c c') (b : B)
    (v : (fiberBundleCoreOfGroupCocycle U c' hc'.mul_eq G hU indexAt hindex hc'.continuousOn).Fiber
      b) :
    ((hcoh.principalEquiv hU indexAt hindex hc hc').equivAt b).symm v =
      (let hex := isContinuousCohomologous_iff.mp hcoh
       ((homeomorphOfCohomologous U c hc.mul_eq hU indexAt hindex hc.continuousOn
        c' hc'.mul_eq hc'.continuousOn hex.choose hex.choose_spec.1 hex.choose_spec.2).symm
        ⟨b, v⟩).2) := (rfl)

/-- Any continuous fiberwise right `G`-equivariant map between the principal `G`-bundles glued from
`c` and `c'` exhibits `c` and `c'` as continuously cohomologous on `U`. -/
theorem IsContinuousCohomologous.of_equivariant
    (φ : ∀ b,
      (fiberBundleCoreOfGroupCocycle U c hc.mul_eq G hU indexAt hindex hc.continuousOn).Fiber b →
      (fiberBundleCoreOfGroupCocycle U c' hc'.mul_eq G hU indexAt hindex hc'.continuousOn).Fiber b)
    (hφ : ∀ b p (g : G), φ b (op g • p) = op g • φ b p)
    (hφc : Continuous fun x : TotalSpace G
      (fiberBundleCoreOfGroupCocycle U c hc.mul_eq G hU indexAt hindex hc.continuousOn).Fiber ↦
      (⟨x.proj, φ x.proj x.2⟩ : TotalSpace G
        (fiberBundleCoreOfGroupCocycle U c' hc'.mul_eq G hU indexAt hindex
          hc'.continuousOn).Fiber)) :
    IsContinuousCohomologous U c c' := by
  let Z := fiberBundleCoreOfGroupCocycle U c hc.mul_eq G hU indexAt hindex hc.continuousOn
  let Z' := fiberBundleCoreOfGroupCocycle U c' hc'.mul_eq G hU indexAt hindex hc'.continuousOn
  let Φ : TotalSpace G Z.Fiber → TotalSpace G Z'.Fiber := fun x ↦ ⟨x.proj, φ x.proj x.2⟩
  let k : ι → B → G := fun i b ↦
    (Z'.localTriv i (Φ ((Z.localTriv i).toOpenPartialHomeomorph.symm (b, 1)))).2
  have hk (i : ι) : ContinuousOn (k i) (U i) := by
    have h1 : ContinuousOn (fun b : B ↦ (Z.localTriv i).toOpenPartialHomeomorph.symm (b, 1))
        (U i) :=
      (Z.localTriv i).toOpenPartialHomeomorph.continuousOn_symm.comp
        (continuous_id.prodMk continuous_const).continuousOn fun b hb ↦ by
          rw [(Z.localTriv i).mem_target]
          simpa only [Z, fiberBundleCoreOfGroupCocycle_localTriv_baseSet] using hb
    have h2 : ContinuousOn (fun b : B ↦ Φ ((Z.localTriv i).toOpenPartialHomeomorph.symm (b, 1)))
        (U i) := hφc.comp_continuousOn h1
    exact continuous_snd.comp_continuousOn ((Z'.localTriv i).continuousOn.comp h2 fun b hb ↦ by
      rw [FiberBundleCore.mem_localTriv_source]
      dsimp only [Z']
      rw [fiberBundleCoreOfGroupCocycle_localTriv_baseSet]
      change Z.proj ((Z.localTriv i).toOpenPartialHomeomorph.symm (b, 1)) ∈ U i
      have hb' : b ∈ (Z.localTriv i).baseSet := by
        simpa only [Z, fiberBundleCoreOfGroupCocycle_localTriv_baseSet] using hb
      rw [(Z.localTriv i).proj_symm_apply' hb']
      exact hb)
  have hk_mul (i j : ι) {b : B} (hb : b ∈ U i ∩ U j) :
      k j b * c i j b = c' i j b * k i b := by
    have : MemTrivializationAtlas (Z.localTriv i) := ⟨i, rfl⟩
    have : MemTrivializationAtlas (Z'.localTriv j) := ⟨j, rfl⟩
    have hbi : b ∈ (Z.localTriv i).baseSet := by
      simpa only [Z, fiberBundleCoreOfGroupCocycle_localTriv_baseSet] using hb.1
    have hbi' : b ∈ (Z'.localTriv i).baseSet := by
      simpa only [Z', fiberBundleCoreOfGroupCocycle_localTriv_baseSet] using hb.1
    have hbj' : b ∈ (Z'.localTriv j).baseSet := by
      simpa only [Z', fiberBundleCoreOfGroupCocycle_localTriv_baseSet] using hb.2
    let si := (Z.localTriv i).toOpenPartialHomeomorph.symm (b, 1)
    let sj := (Z.localTriv j).toOpenPartialHomeomorph.symm (b, 1)
    have hsi_proj : si.proj = b := (Z.localTriv i).proj_symm_apply' hbi
    have hsj_eq : sj = ⟨si.proj, op (c j i b) • si.2⟩ := by
      dsimp only [si, sj, Z]
      rw [fiberBundleCoreOfGroupCocycle_localTriv_symm_apply U c hc.mul_eq G hU indexAt hindex
        hc.continuousOn i j hb 1, smul_eq_mul, mul_one]
      exact (Z.localTriv i).symm_apply_eq_smul hbi (c j i b)
    have hΦsj : Φ sj = ⟨(Φ si).proj, op (c j i b) • (Φ si).2⟩ := by
      rw [hsj_eq]
      exact congrArg (TotalSpace.mk si.proj) (hφ si.proj si.2 (c j i b))
    have hΦsi_proj : Z'.proj (Φ si) = b := hsi_proj
    have hki_coord :
        (Z'.localTriv j (Φ si)).2 = c' i j b * k i b := by
      have hcc := (Z'.localTriv i).coordChange_apply_snd (Z'.localTriv j)
        (p := Φ si) (hΦsi_proj ▸ hbi')
      rw [hΦsi_proj] at hcc
      have htriv :
          (Z'.localTriv i).coordChange (Z'.localTriv j) b (k i b) = c' i j b * k i b := by
        simpa only [Z', smul_eq_mul] using
          fiberBundleCoreOfGroupCocycle_localTriv_coordChange U c' hc'.mul_eq G hU indexAt hindex
            hc'.continuousOn i j hb (k i b)
      exact hcc.symm.trans htriv
    have hkj : k j b = (Z'.localTriv j (Φ si)).2 * c j i b := by
      dsimp only [k]
      change (Z'.localTriv j (Φ sj)).2 = (Z'.localTriv j (Φ si)).2 * c j i b
      rw [hΦsj]
      exact (Z'.localTriv j).snd_apply_smul (hsi_proj ▸ hbj') (Φ si).2 (c j i b)
    rw [hkj, hki_coord, mul_assoc, hc.symm i j hb, inv_mul_cancel, mul_one]
  refine isContinuousCohomologous_iff.mpr
    ⟨fun i b ↦ (k i b)⁻¹, fun i ↦ (hk i).inv, fun i j b hb ↦ ?_⟩
  dsimp only
  rw [inv_inv]
  exact eq_mul_inv_of_mul_eq (hk_mul i j hb).symm

/-- Two continuous `G`-cocycles have equal classes in `TopologicalCechH1 G U` iff there exists a
continuous right `G`-equivariant fiber map between their glued principal `G`-bundles. -/
theorem TopologicalCechH1.mk_eq_mk_iff_exists_equivariant :
    TopologicalCechH1.mk c hc = TopologicalCechH1.mk c' hc' ↔
      ∃ φ : ∀ b,
        (fiberBundleCoreOfGroupCocycle U c hc.mul_eq G hU indexAt hindex hc.continuousOn).Fiber b →
        (fiberBundleCoreOfGroupCocycle U c' hc'.mul_eq G hU indexAt hindex
          hc'.continuousOn).Fiber b,
        (∀ b p (g : G), φ b (op g • p) = op g • φ b p) ∧
        Continuous fun x : TotalSpace G
          (fiberBundleCoreOfGroupCocycle U c hc.mul_eq G hU indexAt hindex
            hc.continuousOn).Fiber ↦
          (⟨x.proj, φ x.proj x.2⟩ : TotalSpace G
            (fiberBundleCoreOfGroupCocycle U c' hc'.mul_eq G hU indexAt hindex
              hc'.continuousOn).Fiber) := by
  rw [TopologicalCechH1.mk_eq_mk_iff]
  refine ⟨fun hcoh ↦ ?_, fun ⟨φ, hφ, hφc⟩ ↦
    IsContinuousCohomologous.of_equivariant hU indexAt hindex hc hc' φ hφ hφc⟩
  let Φ := hcoh.principalEquiv hU indexAt hindex hc hc'
  exact ⟨fun b ↦ Φ.equivAt b, Φ.equivAt_op_smul, Φ.continuous_toFun⟩

/-- Two continuous `G`-cocycles have equal classes in `TopologicalCechH1 G U` iff their glued
principal `G`-bundles are isomorphic via `PrincipalBundle.Equiv`. -/
theorem TopologicalCechH1.mk_eq_mk_iff_nonempty_principalEquiv :
    TopologicalCechH1.mk c hc = TopologicalCechH1.mk c' hc' ↔
      Nonempty (PrincipalBundle.Equiv G
        (fiberBundleCoreOfGroupCocycle U c hc.mul_eq G hU indexAt hindex hc.continuousOn).Fiber
        (fiberBundleCoreOfGroupCocycle U c' hc'.mul_eq G hU indexAt hindex
          hc'.continuousOn).Fiber) := by
  rw [TopologicalCechH1.mk_eq_mk_iff]
  exact ⟨fun hcoh ↦ ⟨hcoh.principalEquiv hU indexAt hindex hc hc'⟩,
    fun ⟨Φ⟩ ↦ IsContinuousCohomologous.of_equivariant hU indexAt hindex hc hc'
      (fun b ↦ Φ.equivAt b) Φ.equivAt_op_smul Φ.continuous_toFun⟩

/-- Global section criterion: `mk c hc = 1` in `TopologicalCechH1 G U` iff the glued principal
`G`-bundle admits a continuous global section. -/
theorem TopologicalCechH1.mk_eq_one_iff_exists_continuous_section :
    TopologicalCechH1.mk c hc = 1 ↔
      ∃ σ : ∀ b,
        (fiberBundleCoreOfGroupCocycle U c hc.mul_eq G hU indexAt hindex hc.continuousOn).Fiber b,
        Continuous fun b ↦
          (⟨b, σ b⟩ : TotalSpace G
            (fiberBundleCoreOfGroupCocycle U c hc.mul_eq G hU indexAt hindex
              hc.continuousOn).Fiber) := by
  let Z1 := fiberBundleCoreOfGroupCocycle U (fun _ _ _ ↦ (1 : G))
    (IsContinuousGroupCocycle.one (U := U) (G := G)).mul_eq G hU indexAt hindex
    (IsContinuousGroupCocycle.one (U := U) (G := G)).continuousOn
  have hZ1_sec :
      ∃ σ₁ : ∀ b, Z1.Fiber b, Continuous fun b ↦ (⟨b, σ₁ b⟩ : TotalSpace G Z1.Fiber) := by
    let σ₁ : ∀ b, Z1.Fiber b := fun b ↦
      ((Z1.localTriv (indexAt b)).toOpenPartialHomeomorph.symm (b, 1)).2
    refine ⟨σ₁, continuous_iff_continuousAt.2 fun b₀ ↦ ?_⟩
    refine (FiberBundle.continuousAt_totalSpace G
      (fun b ↦ (⟨b, σ₁ b⟩ : TotalSpace G Z1.Fiber))).2 ⟨continuousAt_id, ?_⟩
    dsimp only [Z1]
    rw [trivializationAt_fiberBundleCoreOfGroupCocycle]
    have hb₀ : U (indexAt b₀) ∈ 𝓝 b₀ := (hU (indexAt b₀)).mem_nhds (hindex b₀)
    refine (continuousAt_const : ContinuousAt (fun _ : B ↦ (1 : G)) b₀).congr_of_eventuallyEq ?_
    filter_upwards [hb₀] with b _
    dsimp only [σ₁, Z1]
    rw [FiberBundleCore.localTriv_symm_apply, FiberBundleCore.localTriv_apply,
      fiberBundleCoreOfGroupCocycle_indexAt, fiberBundleCoreOfGroupCocycle_coordChange,
      fiberBundleCoreOfGroupCocycle_coordChange, one_smul, one_smul]
  rw [TopologicalCechH1.one_def,
    TopologicalCechH1.mk_eq_mk_iff_nonempty_principalEquiv hU indexAt hindex hc .one]
  obtain ⟨σ₁, hσ₁⟩ := hZ1_sec
  constructor
  · rintro ⟨Φ⟩
    exact ⟨fun b ↦ (Φ.equivAt b).symm (σ₁ b), Φ.continuous_invFun.comp hσ₁⟩
  · rintro ⟨σ, hσ⟩
    obtain ⟨ΦZ⟩ := PrincipalBundle.exists_continuous_section_iff_nonempty_equiv_trivial.mp ⟨σ, hσ⟩
    obtain ⟨ΦZ1⟩ :=
      PrincipalBundle.exists_continuous_section_iff_nonempty_equiv_trivial.mp ⟨σ₁, hσ₁⟩
    exact ⟨ΦZ.trans ΦZ1.symm⟩

/-- `mk c hc = 1` in `TopologicalCechH1 G U` iff its glued principal `G`-bundle is isomorphic via
`PrincipalBundle.Equiv` to `Bundle.Trivial B G`. -/
theorem TopologicalCechH1.mk_eq_one_iff_nonempty_equiv_trivial :
    TopologicalCechH1.mk c hc = 1 ↔
      Nonempty (PrincipalBundle.Equiv G
        (fiberBundleCoreOfGroupCocycle U c hc.mul_eq G hU indexAt hindex hc.continuousOn).Fiber
        (Bundle.Trivial B G)) :=
  (TopologicalCechH1.mk_eq_one_iff_exists_continuous_section hU indexAt hindex hc).trans
    PrincipalBundle.exists_continuous_section_iff_nonempty_equiv_trivial

/-- `mk c hc = 1` in `TopologicalCechH1 G U` iff its glued principal `G`-bundle is topologically
trivial over `B` (`IsHomeomorphicTrivialFiberBundle`). -/
theorem TopologicalCechH1.mk_eq_one_iff_isHomeomorphicTrivialFiberBundle :
    TopologicalCechH1.mk c hc = 1 ↔
      IsHomeomorphicTrivialFiberBundle G
        (π G (fiberBundleCoreOfGroupCocycle U c hc.mul_eq G hU indexAt hindex
          hc.continuousOn).Fiber) :=
  (TopologicalCechH1.mk_eq_one_iff_nonempty_equiv_trivial hU indexAt hindex hc).trans
    PrincipalBundle.nonempty_equiv_trivial_iff_isHomeomorphicTrivialFiberBundle

end GluedClassification

/-! ### Transition cocycles and cover classification of arbitrary principal bundles -/

section TransitionClassification

variable {ι B G : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]

/-- Variant of `isContinuousGroupCocycle_coordChange` over a prescribed cover `U : ι → Set B`
satisfying `(e i).baseSet = U i` for all `i`. -/
theorem isContinuousGroupCocycle_coordChange_of_baseSet_eq
    (e : ι → Trivialization G (π G P)) [∀ i, MemTrivializationAtlas (e i)]
    {U : ι → Set B} (heU : ∀ i, (e i).baseSet = U i) :
    IsContinuousGroupCocycle U (fun i j b ↦ (e i).coordChange (e j) b 1) := by
  refine isContinuousGroupCocycle_iff.mpr ⟨fun i j k _ hb ↦ ?_, fun i j ↦ ?_⟩
  · rw [← heU i, ← heU j, ← heU k] at hb
    exact (e i).coordChange_one_mul_coordChange_one (e j) (e k) hb.1.1 hb.1.2 hb.2
  · rw [← heU i, ← heU j]
    exact ((e i).continuousOn_coordChange (e j)).comp
      (continuous_id.prodMk continuous_const).continuousOn fun _ hb ↦ ⟨hb, mem_univ _⟩

/-- For any family of atlas trivializations `e : ι → Trivialization G (π G P)` of a principal
`G`-bundle `P`, `(i, j, b) ↦ (e i).coordChange (e j) b 1` is a continuous `G`-cocycle on
`fun i ↦ (e i).baseSet`. -/
theorem isContinuousGroupCocycle_coordChange
    (e : ι → Trivialization G (π G P)) [∀ i, MemTrivializationAtlas (e i)] :
    IsContinuousGroupCocycle (fun i ↦ (e i).baseSet)
      (fun i j b ↦ (e i).coordChange (e j) b 1) :=
  isContinuousGroupCocycle_coordChange_of_baseSet_eq e fun _ ↦ rfl

/-- Explicit principal `G`-bundle isomorphism reconstructing `P` from the principal bundle glued
over `U : ι → Set B` out of `(i, j, b) ↦ (e i).coordChange (e j) b 1` when `(e i).baseSet = U i`
and `b ∈ U (indexAt b)`. -/
noncomputable def principalEquivOfGroupCocycleCoordChangeOfBaseSetEq [ContinuousMul G]
    (e : ι → Trivialization G (π G P)) [∀ i, MemTrivializationAtlas (e i)]
    {U : ι → Set B} (heU : ∀ i, (e i).baseSet = U i)
    (indexAt : B → ι) (hindex : ∀ b, b ∈ U (indexAt b)) :
    PrincipalBundle.Equiv G
      (fiberBundleCoreOfGroupCocycle U
        (fun i j b ↦ (e i).coordChange (e j) b 1)
        (isContinuousGroupCocycle_coordChange_of_baseSet_eq e heU).mul_eq G
        (fun i ↦ heU i ▸ (e i).open_baseSet) indexAt hindex
        (isContinuousGroupCocycle_coordChange_of_baseSet_eq e heU).continuousOn).Fiber
      P :=
  let _ : ∀ b, Nonempty (P b) := fun b ↦ ⟨(FiberBundle.homeomorphAt G P b).symm 1⟩
  let hindex' : ∀ b, b ∈ (e (indexAt b)).baseSet := fun b ↦ (heU (indexAt b)).symm ▸ hindex b
  let Z := fiberBundleCoreOfGroupCocycle U
    (fun i j b ↦ (e i).coordChange (e j) b 1)
    (isContinuousGroupCocycle_coordChange_of_baseSet_eq e heU).mul_eq G
    (fun i ↦ heU i ▸ (e i).open_baseSet) indexAt hindex
    (isContinuousGroupCocycle_coordChange_of_baseSet_eq e heU).continuousOn
  { equivAt := fun b ↦
      { toFun := fun p ↦ (e (indexAt b)).symm b (Z.localTriv (indexAt b) ⟨b, p⟩).2
        invFun := fun q ↦
          ((Z.localTriv (indexAt b)).toOpenPartialHomeomorph.symm
            (b, (e (indexAt b) ⟨b, q⟩).2)).2
        left_inv := fun p ↦ by
          have hbZ : b ∈ (Z.localTriv (indexAt b)).baseSet := by
            simpa only [Z, fiberBundleCoreOfGroupCocycle_localTriv_baseSet] using hindex b
          have hv :
              (e (indexAt b) ⟨b, (e (indexAt b)).symm b (Z.localTriv (indexAt b) ⟨b, p⟩).2⟩).2 =
                (Z.localTriv (indexAt b) ⟨b, p⟩).2 :=
            congrArg Prod.snd ((e (indexAt b)).apply_mk_symm (hindex' b) _)
          dsimp only
          rw [hv]
          have hmk :
              (Z.localTriv (indexAt b)).toOpenPartialHomeomorph.symm
                  (b, (Z.localTriv (indexAt b) ⟨b, p⟩).2) =
                (⟨b, p⟩ : TotalSpace G Z.Fiber) := by
            have heta : (b, (Z.localTriv (indexAt b) ⟨b, p⟩).2) = Z.localTriv (indexAt b) ⟨b, p⟩ :=
              Prod.ext ((Z.localTriv (indexAt b)).coe_fst' (x := ⟨b, p⟩) hbZ).symm rfl
            rw [heta]
            exact (Z.localTriv (indexAt b)).symm_apply_apply
              ((Z.localTriv (indexAt b)).mem_source.2 hbZ)
          exact congrArg TotalSpace.snd hmk
        right_inv := fun q ↦ by
          have hbZ : b ∈ (Z.localTriv (indexAt b)).baseSet := by
            simpa only [Z, fiberBundleCoreOfGroupCocycle_localTriv_baseSet] using hindex b
          let s := (Z.localTriv (indexAt b)).toOpenPartialHomeomorph.symm
            (b, (e (indexAt b) ⟨b, q⟩).2)
          have hs_proj : s.proj = b := (Z.localTriv (indexAt b)).proj_symm_apply' hbZ
          have heta : (⟨b, s.2⟩ : TotalSpace G Z.Fiber) = s := by
            rcases s with ⟨b', w⟩
            dsimp only at hs_proj ⊢
            subst hs_proj
            rfl
          dsimp only
          change (e (indexAt b)).symm b (Z.localTriv (indexAt b) ⟨b, s.2⟩).2 = q
          rw [heta]
          have hsnd : (Z.localTriv (indexAt b) s).2 = (e (indexAt b) ⟨b, q⟩).2 := by
            have happ :
                Z.localTriv (indexAt b) s = (b, (e (indexAt b) ⟨b, q⟩).2) :=
              (Z.localTriv (indexAt b)).apply_symm_apply
                (x := (b, (e (indexAt b) ⟨b, q⟩).2)) ((Z.localTriv (indexAt b)).mem_target.2 hbZ)
            rw [happ]
          rw [hsnd]
          exact (e (indexAt b)).symm_apply_apply_mk (hindex' b) q }
    continuous_toFun := by
      rw [continuous_iff_continuousAt]
      intro x₀
      let β := indexAt x₀.proj
      have hx₀ : x₀ ∈ (Z.localTriv β).source := by
        rw [FiberBundleCore.mem_localTriv_source]
        simpa only [Z, fiberBundleCoreOfGroupCocycle_localTriv_baseSet] using hindex x₀.proj
      have hcont : ContinuousAt
          (fun x : TotalSpace G Z.Fiber ↦
            (e β).toOpenPartialHomeomorph.symm (Z.localTriv β x)) x₀ := by
        refine ((e β).continuousAt_symm ?_).comp ((Z.localTriv β).continuousAt hx₀)
        rw [(e β).mem_target, (Z.localTriv β).coe_fst hx₀, heU β]
        exact hindex x₀.proj
      refine hcont.congr_of_eventuallyEq ?_
      filter_upwards [(Z.localTriv β).open_source.mem_nhds hx₀] with x hx
      rcases x with ⟨b, p⟩
      have hbU : b ∈ U β := by
        have hsrc := (FiberBundleCore.mem_localTriv_source Z β ⟨b, p⟩).mp hx
        simpa only [Z, fiberBundleCoreOfGroupCocycle_localTriv_baseSet] using hsrc
      have hb : b ∈ (e β).baseSet := (heU β).symm ▸ hbU
      have hbαZ : b ∈ (Z.localTriv (indexAt b)).baseSet := by
        simpa only [Z, fiberBundleCoreOfGroupCocycle_localTriv_baseSet] using hindex b
      have hbβZ : b ∈ (Z.localTriv β).baseSet := by
        simpa only [Z, fiberBundleCoreOfGroupCocycle_localTriv_baseSet] using hbU
      have hccZ :
          (Z.localTriv β ⟨b, p⟩).2 =
            (e (indexAt b)).coordChange (e β) b (Z.localTriv (indexAt b) ⟨b, p⟩).2 := by
        have h1 := (Z.localTriv (indexAt b)).coordChange_apply_snd (Z.localTriv β)
          (p := ⟨b, p⟩) hbαZ
        have h2 :
            (Z.localTriv (indexAt b)).coordChange (Z.localTriv β) b
                (Z.localTriv (indexAt b) ⟨b, p⟩).2 =
              (e (indexAt b)).coordChange (e β) b 1 * (Z.localTriv (indexAt b) ⟨b, p⟩).2 := by
          simpa only [Z, smul_eq_mul] using
            fiberBundleCoreOfGroupCocycle_localTriv_coordChange U
              (fun i j b ↦ (e i).coordChange (e j) b 1)
              (isContinuousGroupCocycle_coordChange_of_baseSet_eq e heU).mul_eq G
              (fun i ↦ heU i ▸ (e i).open_baseSet) indexAt hindex
              (isContinuousGroupCocycle_coordChange_of_baseSet_eq e heU).continuousOn
              (indexAt b) β ⟨hindex b, hbU⟩ (Z.localTriv (indexAt b) ⟨b, p⟩).2
        rw [← h1, h2, ← (e (indexAt b)).coordChange_eq_mul (e β) (hindex' b) hb]
      have hZβ : Z.localTriv β ⟨b, p⟩ = (b, (Z.localTriv β ⟨b, p⟩).2) :=
        Prod.ext ((Z.localTriv β).coe_fst' (x := ⟨b, p⟩) hbβZ) rfl
      change (⟨b, (e (indexAt b)).symm b (Z.localTriv (indexAt b) ⟨b, p⟩).2⟩ : TotalSpace G P) =
        (e β).toOpenPartialHomeomorph.symm (Z.localTriv β ⟨b, p⟩)
      rw [hZβ, hccZ, (e (indexAt b)).symm_mk_coordChange (e β) (hindex' b) hb]
    continuous_invFun := by
      rw [continuous_iff_continuousAt]
      intro y₀
      let β := indexAt y₀.proj
      have hy₀ : y₀ ∈ (e β).source := (e β).mem_source.2 (hindex' y₀.proj)
      have hcont : ContinuousAt
          (fun y : TotalSpace G P ↦
            (Z.localTriv β).toOpenPartialHomeomorph.symm (e β y)) y₀ := by
        refine ((Z.localTriv β).continuousAt_symm ?_).comp ((e β).continuousAt hy₀)
        rw [(Z.localTriv β).mem_target, (e β).coe_fst hy₀]
        simpa only [Z, fiberBundleCoreOfGroupCocycle_localTriv_baseSet] using hindex y₀.proj
      refine hcont.congr_of_eventuallyEq ?_
      filter_upwards [(e β).open_source.mem_nhds hy₀] with y hy
      rcases y with ⟨b, q⟩
      have hb : b ∈ (e β).baseSet := (e β).mem_source.1 hy
      have hbU : b ∈ U β := heU β ▸ hb
      have hbαZ : b ∈ (Z.localTriv (indexAt b)).baseSet := by
        simpa only [Z, fiberBundleCoreOfGroupCocycle_localTriv_baseSet] using hindex b
      have heβ : e β ⟨b, q⟩ = (b, (e β ⟨b, q⟩).2) := Prod.ext ((e β).coe_fst hy) rfl
      have hccE :
          (e (indexAt b) ⟨b, q⟩).2 =
            (e β).coordChange (e (indexAt b)) b 1 * (e β ⟨b, q⟩).2 := by
        rw [← (e β).coordChange_eq_mul (e (indexAt b)) hb (hindex' b)]
        exact ((e β).coordChange_apply_snd (e (indexAt b)) (p := ⟨b, q⟩) hb).symm
      change (⟨b, ((Z.localTriv (indexAt b)).toOpenPartialHomeomorph.symm
          (b, (e (indexAt b) ⟨b, q⟩).2)).2⟩ : TotalSpace G Z.Fiber) =
        (Z.localTriv β).toOpenPartialHomeomorph.symm (e β ⟨b, q⟩)
      rw [heβ]
      have hsymmZ :
          (Z.localTriv β).toOpenPartialHomeomorph.symm (b, (e β ⟨b, q⟩).2) =
            (Z.localTriv (indexAt b)).toOpenPartialHomeomorph.symm
              (b, (e β).coordChange (e (indexAt b)) b 1 * (e β ⟨b, q⟩).2) := by
        simpa only [Z, smul_eq_mul] using
          fiberBundleCoreOfGroupCocycle_localTriv_symm_apply U
            (fun i j b ↦ (e i).coordChange (e j) b 1)
            (isContinuousGroupCocycle_coordChange_of_baseSet_eq e heU).mul_eq G
            (fun i ↦ heU i ▸ (e i).open_baseSet) indexAt hindex
            (isContinuousGroupCocycle_coordChange_of_baseSet_eq e heU).continuousOn
            (indexAt b) β ⟨hindex b, hbU⟩ (e β ⟨b, q⟩).2
      rw [hsymmZ, ← hccE]
      let s := (Z.localTriv (indexAt b)).toOpenPartialHomeomorph.symm (b, (e (indexAt b) ⟨b, q⟩).2)
      have hs_proj : s.proj = b := (Z.localTriv (indexAt b)).proj_symm_apply' hbαZ
      change (⟨b, s.2⟩ : TotalSpace G Z.Fiber) = s
      rcases s with ⟨b', w⟩
      dsimp only at hs_proj ⊢
      subst hs_proj
      rfl
    equivAt_op_smul' := fun b p (g : G) ↦ by
      have : MemTrivializationAtlas (Z.localTriv (indexAt b)) := ⟨indexAt b, rfl⟩
      have hbU : b ∈ (Z.localTriv (indexAt b)).baseSet := by
        simpa only [Z, fiberBundleCoreOfGroupCocycle_localTriv_baseSet] using hindex b
      change (e (indexAt b)).symm b (Z.localTriv (indexAt b) ⟨b, op g • p⟩).2 =
        op g • (e (indexAt b)).symm b (Z.localTriv (indexAt b) ⟨b, p⟩).2
      rw [(Z.localTriv (indexAt b)).snd_apply_smul hbU p g]
      exact (e (indexAt b)).symm_apply_mul (hindex' b)
        (Z.localTriv (indexAt b) ⟨b, p⟩).2 g }

/-- Forward fiberwise evaluation of `principalEquivOfGroupCocycleCoordChangeOfBaseSetEq` in the
selected chart `e (indexAt b)`. -/
@[simp, grind =]
theorem snd_apply_equivAt_principalEquivOfGroupCocycleCoordChangeOfBaseSetEq [ContinuousMul G]
    (e : ι → Trivialization G (π G P)) [∀ i, MemTrivializationAtlas (e i)]
    {U : ι → Set B} (heU : ∀ i, (e i).baseSet = U i)
    (indexAt : B → ι) (hindex : ∀ b, b ∈ U (indexAt b)) (b : B)
    (p : (fiberBundleCoreOfGroupCocycle U
      (fun i j b ↦ (e i).coordChange (e j) b 1)
      (isContinuousGroupCocycle_coordChange_of_baseSet_eq e heU).mul_eq G
      (fun i ↦ heU i ▸ (e i).open_baseSet) indexAt hindex
      (isContinuousGroupCocycle_coordChange_of_baseSet_eq e heU).continuousOn).Fiber b) :
    (e (indexAt b)
      ⟨b, (principalEquivOfGroupCocycleCoordChangeOfBaseSetEq e heU indexAt hindex).equivAt b p⟩).2
      = ((fiberBundleCoreOfGroupCocycle U
          (fun i j b ↦ (e i).coordChange (e j) b 1)
          (isContinuousGroupCocycle_coordChange_of_baseSet_eq e heU).mul_eq G
          (fun i ↦ heU i ▸ (e i).open_baseSet) indexAt hindex
          (isContinuousGroupCocycle_coordChange_of_baseSet_eq e heU).continuousOn).localTriv
            (indexAt b) ⟨b, p⟩).2 :=
  by
  let _ : ∀ x, Nonempty (P x) := fun x ↦ ⟨(FiberBundle.homeomorphAt G P x).symm 1⟩
  exact congrArg Prod.snd ((e (indexAt b)).apply_mk_symm ((heU (indexAt b)).symm ▸ hindex b) _)

/-- Inverse fiberwise evaluation of `principalEquivOfGroupCocycleCoordChangeOfBaseSetEq`. -/
@[simp, grind =]
theorem equivAt_principalEquivOfGroupCocycleCoordChangeOfBaseSetEq_symm [ContinuousMul G]
    (e : ι → Trivialization G (π G P)) [∀ i, MemTrivializationAtlas (e i)]
    {U : ι → Set B} (heU : ∀ i, (e i).baseSet = U i)
    (indexAt : B → ι) (hindex : ∀ b, b ∈ U (indexAt b)) (b : B) (q : P b) :
    ((principalEquivOfGroupCocycleCoordChangeOfBaseSetEq e heU indexAt hindex).equivAt b).symm q =
      (((fiberBundleCoreOfGroupCocycle U
        (fun i j b ↦ (e i).coordChange (e j) b 1)
        (isContinuousGroupCocycle_coordChange_of_baseSet_eq e heU).mul_eq G
        (fun i ↦ heU i ▸ (e i).open_baseSet) indexAt hindex
        (isContinuousGroupCocycle_coordChange_of_baseSet_eq e heU).continuousOn).localTriv
          (indexAt b)).toOpenPartialHomeomorph.symm (b, (e (indexAt b) ⟨b, q⟩).2)).2 := (rfl)

/-- Explicit principal `G`-bundle isomorphism reconstructing `P` from the principal bundle glued
over `fun i ↦ (e i).baseSet` out of `(i, j, b) ↦ (e i).coordChange (e j) b 1`. -/
noncomputable def principalEquivOfGroupCocycleCoordChange [ContinuousMul G]
    (e : ι → Trivialization G (π G P)) [∀ i, MemTrivializationAtlas (e i)]
    (indexAt : B → ι) (hindex : ∀ b, b ∈ (e (indexAt b)).baseSet) :
    PrincipalBundle.Equiv G
      (fiberBundleCoreOfGroupCocycle (fun i ↦ (e i).baseSet)
        (fun i j b ↦ (e i).coordChange (e j) b 1)
        (isContinuousGroupCocycle_coordChange e).mul_eq G
        (fun i ↦ (e i).open_baseSet) indexAt hindex
        (isContinuousGroupCocycle_coordChange e).continuousOn).Fiber
      P :=
  principalEquivOfGroupCocycleCoordChangeOfBaseSetEq e (fun _ ↦ rfl) indexAt hindex

/-- Definitional unfolding of `principalEquivOfGroupCocycleCoordChange`. -/
theorem principalEquivOfGroupCocycleCoordChange_def [ContinuousMul G]
    (e : ι → Trivialization G (π G P)) [∀ i, MemTrivializationAtlas (e i)]
    (indexAt : B → ι) (hindex : ∀ b, b ∈ (e (indexAt b)).baseSet) :
    principalEquivOfGroupCocycleCoordChange e indexAt hindex =
      principalEquivOfGroupCocycleCoordChangeOfBaseSetEq e (fun _ ↦ rfl) indexAt hindex := (rfl)

/-- Topological Čech cover classification without pre-fixing `indexAt`: given `(⋃ i, U i) = univ`
and principal `G`-bundles `P` and `Q` with atlas trivializations `e` and `e'` having base sets `U`,
`Nonempty (PrincipalBundle.Equiv G P Q)` holds iff their transition cocycles have equal classes in
`TopologicalCechH1 G U`. -/
theorem TopologicalCechH1.nonempty_principalEquiv_iff_mk_coordChange_eq [IsTopologicalGroup G]
    {Q : B → Type*} [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)]
    [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]
    {U : ι → Set B} (hcov : (⋃ i, U i) = Set.univ)
    (e : ι → Trivialization G (π G P)) [∀ i, MemTrivializationAtlas (e i)]
    (heU : ∀ i, (e i).baseSet = U i)
    (e' : ι → Trivialization G (π G Q)) [∀ i, MemTrivializationAtlas (e' i)]
    (he'U : ∀ i, (e' i).baseSet = U i) :
    Nonempty (PrincipalBundle.Equiv G P Q) ↔
      TopologicalCechH1.mk (fun i j b ↦ (e i).coordChange (e j) b 1)
        (isContinuousGroupCocycle_coordChange_of_baseSet_eq e heU) =
      TopologicalCechH1.mk (fun i j b ↦ (e' i).coordChange (e' j) b 1)
        (isContinuousGroupCocycle_coordChange_of_baseSet_eq e' he'U) := by
  have hU : ∀ i, IsOpen (U i) := fun i ↦ heU i ▸ (e i).open_baseSet
  choose indexAt hindex using fun b : B ↦ mem_iUnion.mp (hcov.symm ▸ mem_univ b)
  let hcocP := isContinuousGroupCocycle_coordChange_of_baseSet_eq e heU
  let hcocQ := isContinuousGroupCocycle_coordChange_of_baseSet_eq e' he'U
  let ΨP : PrincipalBundle.Equiv G
      (fiberBundleCoreOfGroupCocycle U (fun i j b ↦ (e i).coordChange (e j) b 1)
        hcocP.mul_eq G hU indexAt hindex hcocP.continuousOn).Fiber P :=
    principalEquivOfGroupCocycleCoordChangeOfBaseSetEq e heU indexAt hindex
  let ΨQ : PrincipalBundle.Equiv G
      (fiberBundleCoreOfGroupCocycle U (fun i j b ↦ (e' i).coordChange (e' j) b 1)
        hcocQ.mul_eq G hU indexAt hindex hcocQ.continuousOn).Fiber Q :=
    principalEquivOfGroupCocycleCoordChangeOfBaseSetEq e' he'U indexAt hindex
  rw [TopologicalCechH1.mk_eq_mk_iff_nonempty_principalEquiv hU indexAt hindex hcocP hcocQ]
  exact ⟨fun ⟨Φ⟩ ↦ ⟨(ΨP.trans Φ).trans ΨQ.symm⟩,
    fun ⟨Χ⟩ ↦ ⟨(ΨP.symm.trans Χ).trans ΨQ⟩⟩

end TransitionClassification

end TauCeti
