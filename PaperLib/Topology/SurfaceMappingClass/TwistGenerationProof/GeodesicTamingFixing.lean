module

public import PaperLib.Topology.SurfaceMappingClass.AnnulusBrickWall
public import PaperLib.Topology.SurfaceMappingClass.GeodesicLift

import Mathlib.Topology.Order.IntermediateValue

/-!
# Relative Hyperbolic Geodesic Taming Avoiding a Closed Subset

Strengthens the annular-cover isotopy transport (`GeodesicLift.lean`) and brick-wall transverse
taming theorem (`GeodesicTaming.lean`) on `HyperbolicSurface g hg` (`2 ≤ g`) to preserve any closed
subset `K_fix` disjoint from the curve pointwise at all times.

## Main declarations

- `TopologicalSpace.exists_surface_ambientIsotopy_of_annularCover_complex_fixing`: pushes a
  compactly supported ambient isotopy of `ℂ` inside an open injectivity chart `W_A` of the annular
  cover down to `HyperbolicSurface g hg`, fixing every point outside `annularCoverProj '' W_A` at
  all times while tracking the `γ`-equivariant lift in `ℍ`.
- `TopologicalSpace.exists_ambientIsotopy_transverse_to_closedGeodesic_fixing`: given an essential
  simple closed curve `Set.range f` with `γ`-equivariant lift `c` and a closed set `K_fix` disjoint
  from `Set.range f`, constructs an ambient isotopy fixing `K_fix` pointwise at all times that
  moves `Set.range f` to a curve whose `γ`-equivariant lift crosses every deck translate of
  `hyperbolicAxis g hg γ` transversely and meets `closedGeodesicSet hg γ` in finitely many points.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup Real Set
  TauCeti TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real unitInterval

namespace TopologicalSpace

/-! ### Section 1: Annular-Cover Isotopy Push with Pointwise Outside Fixing -/

section AnnularCoverPushFixing

/-- Push a compactly supported ambient isotopy of `ℂ` inside an open injectivity chart
`W_A ⊆ AnnularCover` down to `HyperbolicSurface g hg`, fixing every point outside
`annularCoverProj '' W_A` pointwise at all times and simultaneously tracking the lifted
`γ`-equivariant curve in `ℍ`. -/
theorem exists_surface_ambientIsotopy_of_annularCover_complex_fixing {g : ℕ} (hg : 2 ≤ g)
    {γ : hyperbolicSurfaceGroup g hg} (hne : (γ : PSL(2, ℝ)) ≠ 1)
    {W_A : Set (AnnularCover hg (γ : PSL(2, ℝ)) γ.2 hne)}
    (hW_open : IsOpen W_A)
    (hW_inj : Set.InjOn (annularCoverProj hg (γ : PSL(2, ℝ)) γ.2 hne) W_A)
    {K_ℂ : Set ℂ} (hK_comp : IsCompact K_ℂ)
    (hK_sub : K_ℂ ⊆ Subtype.val '' (annularCoverToComplZero hg (γ : PSL(2, ℝ)) γ.2 hne '' W_A))
    (Φ_ℂ : AmbientIsotopy ℂ)
    (hsupp : ∀ (t : I) (z : ℂ), z ∉ K_ℂ → Φ_ℂ.toContinuousMap (t, z) = z) :
    ∃ Φ_S : AmbientIsotopy (HyperbolicSurface g hg),
      (∀ (t : I) (x : HyperbolicSurface g hg),
        x ∉ annularCoverProj hg (γ : PSL(2, ℝ)) γ.2 hne '' W_A →
        Φ_S.toContinuousMap (t, x) = x) ∧
      (∀ (t : I) (a : AnnularCover hg (γ : PSL(2, ℝ)) γ.2 hne), a ∈ W_A →
        ∃ (ha : Φ_ℂ.toContinuousMap (t,
            (annularCoverToComplZero hg (γ : PSL(2, ℝ)) γ.2 hne a : ℂ)) ≠ 0),
          Φ_S.toContinuousMap (t, annularCoverProj hg (γ : PSL(2, ℝ)) γ.2 hne a) =
            annularCoverProj hg (γ : PSL(2, ℝ)) γ.2 hne
              ((annularCoverToComplZero hg (γ : PSL(2, ℝ)) γ.2 hne).symm
                ⟨Φ_ℂ.toContinuousMap (t,
                  (annularCoverToComplZero hg (γ : PSL(2, ℝ)) γ.2 hne a : ℂ)), ha⟩)) ∧
      (∀ {f : C(Circle, HyperbolicSurface g hg)} {c : C(ℝ, ℍ)},
        (∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) = f (Circle.exp (2 * Real.pi * t))) →
        (∀ t : ℝ, c (t + 1) = γ • c t) →
        (∀ t : ℝ, annularCoverQuot hg (γ : PSL(2, ℝ)) γ.2 hne (c t) ∈ W_A) →
        ∃ c' : C(ℝ, ℍ),
          (∀ t : ℝ, hyperbolicSurfaceProj g hg (c' t) =
            Φ_S.finalHomeomorph (f (Circle.exp (2 * Real.pi * t)))) ∧
          (∀ t : ℝ, c' (t + 1) = γ • c' t) ∧
          (∀ t : ℝ,
            (annularCoverToComplZero hg (γ : PSL(2, ℝ)) γ.2 hne
              (annularCoverQuot hg (γ : PSL(2, ℝ)) γ.2 hne (c' t)) : ℂ) =
            Φ_ℂ.finalHomeomorph
              (annularCoverToComplZero hg (γ : PSL(2, ℝ)) γ.2 hne
                (annularCoverQuot hg (γ : PSL(2, ℝ)) γ.2 hne (c t)) : ℂ))) := by
  classical
  let e := annularCoverToComplZero hg (γ : PSL(2, ℝ)) γ.2 hne
  let pA := annularCoverProj hg (γ : PSL(2, ℝ)) γ.2 hne
  let q := annularCoverQuot hg (γ : PSL(2, ℝ)) γ.2 hne
  let U : Set ℂ := Subtype.val '' (e '' W_A)
  have hU_open : IsOpen U :=
    (isOpen_ne (x := (0 : ℂ))).isOpenEmbedding_subtypeVal.isOpenMap _ (e.isOpenMap _ hW_open)
  have hU_ne0 : ∀ z ∈ U, z ≠ 0 := by rintro _ ⟨w, -, rfl⟩; exact w.2
  let pC : ℂ → HyperbolicSurface g hg := fun z ↦
    if hz : z ≠ 0 then pA (e.symm ⟨z, hz⟩) else hyperbolicSurfaceProj g hg (geodesicLine 1 0)
  have hpC_openEmb : Topology.IsOpenEmbedding (U.domRestrict pC) := by
    have hpA_oe : Topology.IsOpenEmbedding (W_A.domRestrict pA) :=
      isOpenEmbedding_restrict_of_isLocalHomeomorph_injOn
        (isCoveringMap_annularCoverProj hg γ.2 hne).isLocalHomeomorph hW_open hW_inj
    let eUW : U ≃ₜ W_A :=
      { toFun := fun z ↦ ⟨e.symm ⟨z.1, hU_ne0 z.1 z.2⟩, by
          obtain ⟨w, ⟨a, ha, hwa⟩, hzw⟩ := z.2
          have : (⟨z.1, hU_ne0 z.1 z.2⟩ : {w : ℂ | w ≠ 0}) = e a :=
            Subtype.ext (hzw.symm.trans (congrArg Subtype.val hwa.symm))
          rw [this, e.symm_apply_apply]; exact ha⟩
        invFun := fun a ↦ ⟨(e a.1 : ℂ), ⟨e a.1, ⟨a.1, a.2, rfl⟩, rfl⟩⟩
        left_inv := fun z ↦ Subtype.ext <| by
          change (e (e.symm ⟨z.1, hU_ne0 z.1 z.2⟩) : ℂ) = z.1
          exact congrArg Subtype.val (e.apply_symm_apply _)
        right_inv := fun a ↦ Subtype.ext <| by
          change e.symm (e a.1) = a.1; exact e.symm_apply_apply _
        continuous_toFun := continuous_induced_rng.mpr (e.symm.continuous.comp
          (continuous_induced_rng.mpr continuous_subtype_val))
        continuous_invFun := continuous_induced_rng.mpr
          ((continuous_subtype_val (p := fun z : ℂ ↦ z ≠ 0)).comp
            (e.continuous.comp continuous_subtype_val)) }
    have hcomp : U.domRestrict pC = (W_A.domRestrict pA) ∘ eUW := by
      ext z; change pC z.1 = pA (e.symm ⟨z.1, hU_ne0 z.1 z.2⟩)
      dsimp only [pC]; split_ifs with hz
      · rfl
      · exact absurd (hU_ne0 z.1 z.2) hz
    rw [hcomp]; exact hpA_oe.comp eUW.isOpenEmbedding
  let Φ_S := pushAmbientIsotopyOn hU_open hpC_openEmb hK_comp hK_sub Φ_ℂ hsupp
  have hfix : ∀ (t : I) (x : HyperbolicSurface g hg),
      x ∉ pA '' W_A → Φ_S.toContinuousMap (t, x) = x := by
    intro t x hx
    refine pushAmbientIsotopyOn_apply_of_notMem hU_open hpC_openEmb hK_comp hK_sub Φ_ℂ hsupp t ?_
    rintro ⟨z, hzK, rfl⟩
    obtain ⟨w, ⟨a, haW, hwa⟩, hzw⟩ := hK_sub hzK
    apply hx
    refine ⟨a, haW, ?_⟩
    have hz0 : z ≠ 0 := hzw ▸ w.2
    dsimp only [pC]; rw [dite_eq_left hz0]
    have hsub : (⟨z, hz0⟩ : {w : ℂ | w ≠ 0}) = e a :=
      Subtype.ext (hzw.symm.trans (congrArg Subtype.val hwa.symm))
    rw [hsub, e.symm_apply_apply]
  have hΦℂ_mem_U : ∀ (t : I) (z : ℂ), z ∈ U → Φ_ℂ.toContinuousMap (t, z) ∈ U := by
    intro t z hzU
    by_cases hzK : z ∈ K_ℂ
    · refine hK_sub ?_
      by_contra hnot
      have h1 := hsupp t (Φ_ℂ.toContinuousMap (t, z)) hnot
      have h2 : Φ_ℂ.homeomorph t (Φ_ℂ.toContinuousMap (t, z)) = Φ_ℂ.homeomorph t z := by
        simp only [AmbientIsotopy.homeomorph_apply, h1]
      exact hnot (((Φ_ℂ.homeomorph t).injective h2).symm ▸ hzK)
    · rw [hsupp t z hzK]; exact hzU
  have hact : ∀ (t : I) (a : AnnularCover hg (γ : PSL(2, ℝ)) γ.2 hne), a ∈ W_A →
      ∃ (ha : Φ_ℂ.toContinuousMap (t, (e a : ℂ)) ≠ 0),
        Φ_S.toContinuousMap (t, pA a) = pA (e.symm ⟨Φ_ℂ.toContinuousMap (t, (e a : ℂ)), ha⟩) := by
    intro t a haW
    have hzU : (e a : ℂ) ∈ U := ⟨e a, ⟨a, haW, rfl⟩, rfl⟩
    have hne0 : Φ_ℂ.toContinuousMap (t, (e a : ℂ)) ≠ 0 := hU_ne0 _ (hΦℂ_mem_U t _ hzU)
    refine ⟨hne0, ?_⟩
    have hp : pC (e a : ℂ) = pA a := by
      dsimp only [pC]; split_ifs with hz
      · rw [Subtype.coe_eta, e.symm_apply_apply]
      · exact absurd (e a).2 hz
    rw [← hp]
    have hpush := pushAmbientIsotopyOn_apply_of_mem hU_open hpC_openEmb hK_comp hK_sub Φ_ℂ hsupp
      t hzU
    change Φ_S.toContinuousMap (t, pC (e a : ℂ)) = pC (Φ_ℂ.toContinuousMap (t, (e a : ℂ))) at hpush
    rw [hpush]; dsimp only [pC]; split_ifs; rfl
  refine ⟨Φ_S, hfix, hact, ?_⟩
  intro f c hproj hper hcW
  let H : C(I × Circle, HyperbolicSurface g hg) :=
    ⟨fun p ↦ Φ_S.toContinuousMap (p.1, f p.2),
      Φ_S.toContinuousMap.continuous.comp
        (continuous_fst.prodMk (f.continuous.comp continuous_snd))⟩
  have hz0 : hyperbolicSurfaceProj g hg (c 0) = H (0, 1) := by
    change hyperbolicSurfaceProj g hg (c 0) = Φ_S.toContinuousMap (0, f 1)
    rw [Φ_S.map_zero_left]; simpa [mul_zero] using hproj 0
  obtain ⟨Ht, δ, hH0, hHp, hHper⟩ := exists_equivariant_lift_homotopy hg H hz0
  have hHt0 : ∀ t : ℝ, Ht (0, t) = c t := fun t ↦ by
    have hcomp : hyperbolicSurfaceProj g hg ∘ (fun s ↦ Ht (0, s)) =
        hyperbolicSurfaceProj g hg ∘ c := by
      ext s; simp only [Function.comp_apply, hHp, hproj]
      change Φ_S.toContinuousMap (0, f _) = _; exact Φ_S.map_zero_left _
    exact congrFun ((isCoveringMap_hyperbolicSurfaceProj g hg).eq_of_comp_eq
      (Ht.continuous.comp (continuous_const.prodMk continuous_id)) c.continuous hcomp 0 hH0) t
  have hδ : δ = γ := by
    have h1 : δ • c 0 = γ • c 0 := by
      rw [← hper 0, zero_add, ← hHt0 1, ← hHt0 0, ← hHper 0 0, zero_add]
    have h2 : (γ⁻¹ * δ) • c 0 = c 0 := by rw [mul_smul, h1, inv_smul_smul]
    have h3 : γ⁻¹ * δ = 1 :=
      (Subgroup.eq_bot_iff_forall _).mp (stabilizer_hyperbolicSurfaceGroup_eq_bot g hg (c 0)) _ h2
    exact (inv_mul_eq_one.mp h3).symm
  let c' : C(ℝ, ℍ) :=
    ⟨fun t ↦ Ht (1, t), Ht.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨c', fun t ↦ by
      simpa [c', H, AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply] using hHp 1 t,
    fun t ↦ by simpa [c', hδ] using hHper 1 t, fun t ↦ ?_⟩
  let lift1 : I × ℝ → AnnularCover hg (γ : PSL(2, ℝ)) γ.2 hne := fun p ↦ q (Ht p)
  let lift2 : I × ℝ → AnnularCover hg (γ : PSL(2, ℝ)) γ.2 hne := fun p ↦
    e.symm ⟨Φ_ℂ.toContinuousMap (p.1, (e (q (c p.2)) : ℂ)),
      hU_ne0 _ (hΦℂ_mem_U p.1 _ ⟨e (q (c p.2)), ⟨q (c p.2), hcW p.2, rfl⟩, rfl⟩)⟩
  have hlift1_cont : Continuous lift1 := continuous_quot_mk.comp Ht.continuous
  have hlift2_cont : Continuous lift2 :=
    e.symm.continuous.comp (continuous_induced_rng.mpr (Φ_ℂ.toContinuousMap.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp
        (e.continuous.comp (continuous_quot_mk.comp (c.continuous.comp continuous_snd)))))))
  have hcomp_lift : pA ∘ lift1 = pA ∘ lift2 := by
    ext ⟨s, r⟩
    simp only [Function.comp_apply, lift1, lift2]
    change hyperbolicSurfaceProj g hg (Ht (s, r)) = _
    rw [hHp s r]
    change Φ_S.toContinuousMap (s, f (Circle.exp (2 * Real.pi * r))) = _
    rw [← hproj r]
    exact (hact s (q (c r)) (hcW r)).2
  have h0_eq : lift1 (0, 0) = lift2 (0, 0) := by
    dsimp only [lift1, lift2]; rw [hH0]
    apply e.injective; rw [e.apply_symm_apply]
    exact Subtype.ext (Φ_ℂ.map_zero_left _).symm
  have hlift_eq := congrFun ((isCoveringMap_annularCoverProj hg γ.2 hne).eq_of_comp_eq
    hlift1_cont hlift2_cont hcomp_lift (0, 0) h0_eq) (1, t)
  have hval := congrArg (fun a ↦ (e a : ℂ)) hlift_eq
  change (e (q (c' t)) : ℂ) = (e (lift2 (1, t)) : ℂ) at hval
  change (e (q (c' t)) : ℂ) = Φ_ℂ.finalHomeomorph (e (q (c t)) : ℂ)
  rw [hval, AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
  exact congrArg Subtype.val (e.apply_symm_apply _)

end AnnularCoverPushFixing

/-! ### Section 2: Relative Brick-Wall Transverse Taming -/

section RelativeGeodesicTaming

private lemma exists_brickWall_in_thickening {Γ : Set ℂ} (hΓ : IsJordanCurve Γ)
    (h0 : (0 : ℂ) ∈ jordanInside Γ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (r₁ r₂ : ℝ) (N : ℕ) (Lℤ : List (ℤ × ℤ)) (Γ₁ : Set ℂ),
      0 < r₁ ∧ r₁ < r₂ ∧ 2 ≤ N ∧ 2 ≤ Lℤ.length ∧ Lℤ.Nodup ∧ Lℤ.IsChain IntGridAdj ∧
      (∀ k (hk : k < Lℤ.length), 0 < (Lℤ[k]'hk).2 ∧ (Lℤ[k]'hk).2 < 2 * (N : ℤ)) ∧
      IsJordanCurve Γ₁ ∧ Γ₁ ⊆ openAnnulus r₁ r₂ ∧ Γ₁ ⊆ Metric.thickening δ Γ ∧
      (0 : ℂ) ∈ jordanInside Γ₁ ∧
      (let edge (i : Fin (Lℤ.length - 1)) : Set ℂ :=
        annulusMap r₁ r₂ ''
          ((fun z : ℂ ↦ ((1 / (2 * N : ℝ) : ℝ) : ℂ) * z) ''
            segment ℝ (intGridPt (Lℤ[i.val]'(by omega)))
              (intGridPt (Lℤ[i.val + 1]'(by omega))))
       Γ₁ = (⋃ i : Fin (Lℤ.length - 1), edge i) ∧
       ∀ i j : Fin (Lℤ.length - 1), i ≠ j →
         edge i ∩ edge j ⊆
           {annulusMap r₁ r₂ (((1 / (2 * N : ℝ) : ℝ) : ℂ) *
              intGridPt (Lℤ[i.val]'(by omega))),
            annulusMap r₁ r₂ (((1 / (2 * N : ℝ) : ℝ) : ℂ) *
              intGridPt (Lℤ[i.val + 1]'(by omega)))}) := by
  have h0_notΓ : (0 : ℂ) ∉ Γ := (mem_jordanInside_iff.mp h0).2
  obtain ⟨r0, hr0, hr0_in⟩ := Metric.isOpen_iff.mp hΓ.isOpen_jordanInside (0 : ℂ) h0
  obtain ⟨d0, hd0, hd0_Γ⟩ := Metric.isOpen_iff.mp hΓ.isClosed.isOpen_compl (0 : ℂ) h0_notΓ
  set r₁ : ℝ := min (r0 / 2) (min (d0 / 2) (δ / 2))
  have hr₁ : 0 < r₁ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hB1_in : closedBall (0 : ℂ) r₁ ⊆ jordanInside Γ := fun z hz ↦
    hr0_in (Metric.mem_ball.mpr (by
      have h1 : ‖z‖ ≤ r₁ := mem_closedBall_zero_iff.mp hz
      have h2 : r₁ ≤ r0 / 2 := min_le_left _ _
      rw [dist_zero_right]; linarith))
  have hS1_notTh : Disjoint (sphere (0 : ℂ) r₁) (Metric.thickening (min (d0 / 4) (δ / 2)) Γ) := by
    rw [Set.disjoint_left]; intro z hzS hzT
    obtain ⟨w, hwΓ, hzw⟩ := Metric.mem_thickening_iff.mp hzT
    have hw_ge : d0 ≤ ‖w‖ := by
      by_contra hlt; push Not at hlt
      exact hd0_Γ (Metric.mem_ball.mpr (by simpa [dist_zero_right] using hlt)) hwΓ
    have h1 : ‖z‖ = r₁ := mem_sphere_zero_iff_norm.mp hzS
    have h2 : r₁ ≤ d0 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : min (d0 / 4) (δ / 2) ≤ d0 / 4 := min_le_left _ _
    have htri := dist_triangle (0 : ℂ) z w
    rw [dist_zero_left, dist_zero_left] at htri; linarith
  set δ' : ℝ := min (d0 / 4) (δ / 2)
  have hδ' : 0 < δ' := lt_min (by positivity) (by positivity)
  have hδ'_le : δ' ≤ δ := (min_le_right _ _).trans (by linarith)
  obtain ⟨R, hR⟩ := hΓ.isCompact_filledHull.isBounded.subset_closedBall (0 : ℂ)
  set r₂ : ℝ := max (R + δ + 1) (r₁ + 1)
  have hr₁₂ : r₁ < r₂ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  let B : Set ℂ := filledHull Γ \ Metric.thickening δ' Γ
  let T : Set ℂ := (closedBall (0 : ℂ) r₂ \ jordanInside Γ) \ Metric.thickening δ' Γ
  have hB_comp : IsCompact B := hΓ.isCompact_filledHull.diff Metric.isOpen_thickening
  have hT_comp : IsCompact T :=
    ((isCompact_closedBall (0 : ℂ) r₂).diff hΓ.isOpen_jordanInside).diff Metric.isOpen_thickening
  have hinner : sphere (0 : ℂ) r₁ ⊆ B := fun z hz ↦
    ⟨jordanInside_subset_filledHull Γ (hB1_in (sphere_subset_closedBall hz)),
      Set.disjoint_left.mp hS1_notTh hz⟩
  have houter : sphere (0 : ℂ) r₂ ⊆ T := fun z hz ↦ by
    have hzn : ‖z‖ = r₂ := mem_sphere_zero_iff_norm.mp hz
    have hnotH : z ∉ filledHull Γ := fun hH ↦ by
      have h1 : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp (hR hH)
      linarith [le_max_left (R + δ + 1) (r₁ + 1)]
    refine ⟨⟨sphere_subset_closedBall hz, fun hI ↦ hnotH (jordanInside_subset_filledHull Γ hI)⟩,
      fun hzT ↦ ?_⟩
    obtain ⟨w, hwΓ, hzw⟩ := Metric.mem_thickening_iff.mp hzT
    have hw_le : ‖w‖ ≤ R := mem_closedBall_zero_iff.mp (hR (subset_filledHull hwΓ))
    have htri := dist_triangle (0 : ℂ) w z
    rw [dist_zero_left, dist_zero_left, dist_comm w z] at htri
    linarith [le_max_left (R + δ + 1) (r₁ + 1)]
  have hdisj : Disjoint B (T ∪ ∅) := by
    rw [Set.union_empty, Set.disjoint_left]
    intro z ⟨hzH, hznT⟩ ⟨⟨_, hznI⟩, _⟩
    have hzΓ : z ∈ Γ := by
      by_contra hnot; exact hznI (mem_jordanInside_iff.mpr ⟨hzH, hnot⟩)
    exact hznT (Metric.self_subset_thickening hδ' Γ hzΓ)
  obtain ⟨N, Lℤ, Γ₁, hN, hlen, hnd, hch, him, hJ₁, hopen, hball, hdisj₁, hedges⟩ :=
    exists_jordanCurve_annulus_grid_disjoint hr₁ hr₁₂ hB_comp hT_comp isCompact_empty
      hinner houter hdisj
  refine ⟨r₁, r₂, N, Lℤ, Γ₁, hr₁, hr₁₂, hN, hlen, hnd, hch, him, hJ₁, hopen, ?_,
    hball (mem_closedBall_self hr₁.le), hedges⟩
  intro z hz
  have hz_le : z ∈ closedBall (0 : ℂ) r₂ :=
    mem_closedBall_zero_iff.mpr (mem_openAnnulus_iff.mp (hopen hz)).2.le
  have hz_notB : z ∉ B := fun hB ↦ Set.disjoint_left.mp hdisj₁ hz (Or.inl (Or.inl hB))
  have hz_notT : z ∉ T := fun hT ↦ Set.disjoint_left.mp hdisj₁ hz (Or.inl (Or.inr hT))
  have hz_th : z ∈ Metric.thickening δ' Γ := by
    by_cases hzH : z ∈ filledHull Γ
    · by_contra hnot; exact hz_notB ⟨hzH, hnot⟩
    · by_contra hnot
      exact hz_notT ⟨⟨hz_le, fun hI ↦ hzH (jordanInside_subset_filledHull Γ hI)⟩, hnot⟩
  exact Metric.thickening_mono hδ'_le Γ hz_th

private lemma exists_generic_shift_params {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1)
    {F : Finset (hyperbolicSurfaceGroup g hg)}
    (S_vals X_vals : Finset ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ε₁ ∈ Set.Ioo (-η) η, ∃ ε₂ ∈ Set.Ioo (-η) η,
      ∀ δ₀ ∈ F,
        let A : SL(2, ℝ) :=
          (QuotientGroup.mk_surjective
            ((hyperbolicAxisFrame g hg γ hγ hne)⁻¹ * (δ₀ : PSL(2, ℝ)) *
              hyperbolicAxisFrame g hg γ hγ hne)).choose
        (∀ s₀ ∈ S_vals,
          (s₀ + ε₂) ^ 2 - 4 * (A 0 0 * A 0 1 * A 1 0 * A 1 1) ≠ 0) ∧
        (∀ x₀ ∈ X_vals, ∀ m ∈ Finset.Icc (-2 : ℤ) 2,
          let Y : ℝ := Real.exp ((x₀ + (m : ℝ) + ε₁) * hyperbolicTranslationLength g hg γ hγ hne)
          1 - 4 * (A 1 0 * A 1 1) ^ 2 * Y ^ 2 ≠ 0 ∧
          ∀ s₀ ∈ S_vals,
            -(A 1 0 * A 1 1) * ((s₀ + ε₂) ^ 2 + 1) * Y ^ 2 +
              (A 0 0 * A 1 1 + A 0 1 * A 1 0) * (s₀ + ε₂) * Y - A 0 0 * A 0 1 ≠ 0) := by
  classical
  set h := hyperbolicAxisFrame g hg γ hγ hne
  set ℓ := hyperbolicTranslationLength g hg γ hγ hne
  have hℓ : 0 < ℓ := hyperbolicTranslationLength_pos g hg γ hγ hne
  let Af : hyperbolicSurfaceGroup g hg → SL(2, ℝ) := fun δ₀ ↦
    (QuotientGroup.mk_surjective (h⁻¹ * (δ₀ : PSL(2, ℝ)) * h)).choose
  let bad2 : Set ℝ :=
    ⋃ δ₀ ∈ (F : Set _), ⋃ s₀ ∈ (S_vals : Set ℝ),
      {ε₂ : ℝ | (s₀ + ε₂) ^ 2 - 4 * (Af δ₀ 0 0 * Af δ₀ 0 1 * Af δ₀ 1 0 * Af δ₀ 1 1) = 0}
  have hbad2_fin : bad2.Finite := by
    refine F.finite_toSet.biUnion fun δ₀ _ ↦ S_vals.finite_toSet.biUnion fun s₀ _ ↦ ?_
    set c₀ := 4 * (Af δ₀ 0 0 * Af δ₀ 0 1 * Af δ₀ 1 0 * Af δ₀ 1 1)
    have hsub : {ε₂ : ℝ | (s₀ + ε₂) ^ 2 - c₀ = 0} ⊆ {√c₀ - s₀, -√c₀ - s₀} := by
      intro ε₂ hε₂
      simp only [Set.mem_ofPred_eq] at hε₂
      have hsq : (s₀ + ε₂) ^ 2 = c₀ := sub_eq_zero.mp hε₂
      have hsq' : (s₀ + ε₂) ^ 2 = (√c₀) ^ 2 := by rw [hsq, Real.sq_sqrt (hsq ▸ sq_nonneg _)]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with h1 | h2
      · left; linarith
      · right; linarith
    exact ((Set.finite_singleton _).union (Set.finite_singleton _)).subset hsub
  obtain ⟨ε₂, hε₂_Ioo, hε₂_not⟩ :=
    ((Set.Ioo_infinite (show -η < η by linarith)).sdiff hbad2_fin).nonempty
  have hε₂_ok : ∀ δ₀ ∈ F, ∀ s₀ ∈ S_vals,
      (s₀ + ε₂) ^ 2 - 4 * (Af δ₀ 0 0 * Af δ₀ 0 1 * Af δ₀ 1 0 * Af δ₀ 1 1) ≠ 0 :=
    fun δ₀ hδ₀ s₀ hs₀ heq ↦ hε₂_not (Set.mem_biUnion hδ₀ (Set.mem_biUnion hs₀ heq))
  let Yfn : ℝ → ℤ → ℝ → ℝ := fun x₀ m ε₁ ↦ Real.exp ((x₀ + (m : ℝ) + ε₁) * ℓ)
  have hYfn_inj : ∀ x₀ m, Function.Injective (Yfn x₀ m) := fun x₀ m a b hab ↦ by
    have h2 := mul_right_cancel₀ hℓ.ne' (Real.exp_injective hab); linarith
  let bad1A : Set ℝ :=
    ⋃ δ₀ ∈ (F : Set _), ⋃ x₀ ∈ (X_vals : Set ℝ), ⋃ m ∈ (Finset.Icc (-2 : ℤ) 2 : Set ℤ),
      {ε₁ : ℝ | 1 - 4 * (Af δ₀ 1 0 * Af δ₀ 1 1) ^ 2 * (Yfn x₀ m ε₁) ^ 2 = 0}
  have hbad1A_fin : bad1A.Finite := by
    refine F.finite_toSet.biUnion fun δ₀ _ ↦ X_vals.finite_toSet.biUnion fun x₀ _ ↦
      (Finset.Icc (-2 : ℤ) 2).finite_toSet.biUnion fun m _ ↦ ?_
    set k := Af δ₀ 1 0 * Af δ₀ 1 1
    by_cases hk : k = 0
    · refine Set.finite_empty.subset fun ε₁ hε₁ ↦ ?_
      simp only [Set.mem_ofPred_eq, hk, zero_pow two_ne_zero, mul_zero, zero_mul, sub_zero] at hε₁
      norm_num at hε₁
    · have hfinY : ({Y : ℝ | 1 - 4 * k ^ 2 * Y ^ 2 = 0}).Finite := by
        refine ((Set.finite_singleton (1 / (2 * k))).union
          (Set.finite_singleton (-1 / (2 * k)))).subset fun Y hY ↦ ?_
        simp only [Set.mem_ofPred_eq] at hY
        have hsq : (2 * k * Y) ^ 2 = 1 ^ 2 := by linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2
        · left; simp only [Set.mem_singleton_iff]; field_simp [hk]; linarith
        · right; simp only [Set.mem_singleton_iff]; field_simp [hk]; linarith
      exact hfinY.preimage (hYfn_inj x₀ m).injOn
  let bad1B : Set ℝ :=
    ⋃ δ₀ ∈ (F : Set _), ⋃ x₀ ∈ (X_vals : Set ℝ), ⋃ m ∈ (Finset.Icc (-2 : ℤ) 2 : Set ℤ),
      ⋃ s₀ ∈ (S_vals : Set ℝ),
        {ε₁ : ℝ | -(Af δ₀ 1 0 * Af δ₀ 1 1) * ((s₀ + ε₂) ^ 2 + 1) * (Yfn x₀ m ε₁) ^ 2 +
            (Af δ₀ 0 0 * Af δ₀ 1 1 + Af δ₀ 0 1 * Af δ₀ 1 0) * (s₀ + ε₂) * (Yfn x₀ m ε₁) -
            Af δ₀ 0 0 * Af δ₀ 0 1 = 0}
  have hbad1B_fin : bad1B.Finite := by
    refine F.finite_toSet.biUnion fun δ₀ hδ₀ ↦ X_vals.finite_toSet.biUnion fun x₀ _ ↦
      (Finset.Icc (-2 : ℤ) 2).finite_toSet.biUnion fun m _ ↦
        S_vals.finite_toSet.biUnion fun s₀ hs₀ ↦ ?_
    have hdisc : ((Af δ₀ 0 0 * Af δ₀ 1 1 + Af δ₀ 0 1 * Af δ₀ 1 0) * (s₀ + ε₂)) ^ 2 -
        4 * (-(Af δ₀ 1 0 * Af δ₀ 1 1) * ((s₀ + ε₂) ^ 2 + 1)) * (-(Af δ₀ 0 0 * Af δ₀ 0 1)) ≠ 0 := by
      rw [disc_sideForm_fixed_slope]; exact hε₂_ok δ₀ hδ₀ s₀ hs₀
    refine ((finite_roots_of_quad_disc_ne_zero hdisc).preimage (hYfn_inj x₀ m).injOn).subset
      fun ε₁ hε₁ ↦ ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hε₁ ⊢; linarith
  obtain ⟨ε₁, hε₁_Ioo, hε₁_not⟩ :=
    ((Set.Ioo_infinite (show -η < η by linarith)).sdiff (hbad1A_fin.union hbad1B_fin)).nonempty
  refine ⟨ε₁, hε₁_Ioo, ε₂, hε₂_Ioo, fun δ₀ hδ₀ ↦ ⟨hε₂_ok δ₀ hδ₀, fun x₀ hx₀ m hm ↦ ⟨?_, ?_⟩⟩⟩
  · intro heq
    exact hε₁_not (Or.inl (Set.mem_biUnion hδ₀ (Set.mem_biUnion hx₀ (Set.mem_biUnion hm heq))))
  · intro s₀ hs₀ heq
    exact hε₁_not (Or.inr (Set.mem_biUnion hδ₀ (Set.mem_biUnion hx₀
      (Set.mem_biUnion hm (Set.mem_biUnion hs₀ heq)))))

private lemma dir_mul_annulusMap {r₁ r₂ ε₁ ε₂ x : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    {z : ℂ} (hz_im : 0 ≤ z.im) (hz_re : z.re = x) :
    let wε : ℂ := ((Real.exp ε₂ : ℝ) : ℂ) * (Circle.exp (2 * Real.pi * ε₁) : ℂ)
    (wε * annulusMap r₁ r₂ z) / (‖wε * annulusMap r₁ r₂ z‖ : ℂ) =
      (Circle.exp (2 * Real.pi * ((x - (⌊x⌋ : ℝ)) + ε₁)) : ℂ) := by
  intro wε
  have hwε_norm : ‖wε‖ = Real.exp ε₂ := by
    dsimp only [wε]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Circle.norm_coe, mul_one]
  have hwε_div : wε / (Real.exp ε₂ : ℂ) = (Circle.exp (2 * Real.pi * ε₁) : ℂ) := by
    dsimp only [wε]; exact mul_div_cancel_left₀ _ (by exact_mod_cast Real.exp_ne_zero ε₂)
  rw [norm_mul, Complex.ofReal_mul, mul_div_mul_comm, annulusMap_div_norm hr₁ hr₁₂ hz_im,
    hwε_norm, hwε_div, hz_re]
  have hexp_eq : Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) =
      (Circle.exp (2 * Real.pi * (x - (⌊x⌋ : ℝ))) : ℂ) := by
    rw [show (2 * Real.pi * Complex.I * (x : ℂ)) =
        ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
    change (Circle.exp (2 * Real.pi * x) : ℂ) = _
    exact congrArg (fun u : Circle ↦ (u : ℂ)) (circleExp2Pi_eq_iff.mpr ⟨⌊x⌋, by ring⟩)
  rw [hexp_eq, ← Circle.coe_mul, ← Circle.exp_add]
  congr 2; ring

private lemma strictMono_or_strictAnti_of_quad_param {g : ℕ} (hg : 2 ≤ g)
    {γ δ δ₀ : hyperbolicSurfaceGroup g hg} (hne : (γ : PSL(2, ℝ)) ≠ 1)
    {c' : C(ℝ, ℍ)} (hc'_per : ∀ t : ℝ, c' (t + 1) = γ • c' t)
    {t₀ ε_nb : ℝ} (hε_nb : 0 < ε_nb) {k : ℤ}
    (hax_eq : ((γ ^ k * δ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) •
      hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne =
      (δ₀ : PSL(2, ℝ)) • hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne)
    (hmem₁ : c' (t₀ + (k : ℝ)) ∈ ((γ ^ k * δ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) •
      hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne)
    {A B : SL(2, ℝ)}
    (hA_eq : (A : PSL(2, ℝ)) = (hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne)⁻¹ *
      (δ₀ : PSL(2, ℝ)) * hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne)
    (hB_eq : (B : PSL(2, ℝ)) = (hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne)⁻¹ *
      ((γ ^ k * δ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) *
      hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne)
    (u : ℝ → ℝ) (a b c d e_d f_d : ℝ)
    (hu_cont : Continuous u)
    (hu_inj : Set.InjOn u (Set.Ioo (t₀ + (k : ℝ) - ε_nb) (t₀ + (k : ℝ) + ε_nb)))
    (hside_u : ∀ t ∈ Set.Ioo (t₀ + (k : ℝ) - ε_nb) (t₀ + (k : ℝ) + ε_nb),
      sideForm (A : PSL(2, ℝ)) ((hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne)⁻¹ • c' t : ℍ) =
        a * (u t) ^ 2 + b * (u t) + c)
    (hden_u : ∀ t ∈ Set.Ioo (t₀ + (k : ℝ) - ε_nb) (t₀ + (k : ℝ) + ε_nb),
      Complex.normSq (-(B 1 0 : ℂ) *
        (((hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne)⁻¹ • c' t : ℍ) : ℂ) + (B 0 0 : ℂ)) =
        d * (u t) ^ 2 + e_d * (u t) + f_d)
    (hdisc_u : b ^ 2 - 4 * a * c ≠ 0) :
    ∃ ε' > 0,
      StrictMonoOn (fun t ↦ (((δ : PSL(2, ℝ)) *
        hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne)⁻¹ • c' t).re)
        (Set.Ioo (t₀ - ε') (t₀ + ε')) ∨
      StrictAntiOn (fun t ↦ (((δ : PSL(2, ℝ)) *
        hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne)⁻¹ • c' t).re)
        (Set.Ioo (t₀ - ε') (t₀ + ε')) := by
  set h := hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne
  set t₁ : ℝ := t₀ + (k : ℝ)
  let δ₁ : hyperbolicSurfaceGroup g hg := γ ^ k * δ
  have hδ₁_coe : (δ₁ : PSL(2, ℝ)) = (γ : PSL(2, ℝ)) ^ k * (δ : PSL(2, ℝ)) := by simp [δ₁]
  have hrg_B : Set.range (geodesicLine (B : PSL(2, ℝ))) =
      Set.range (geodesicLine (A : PSL(2, ℝ))) := by
    have hrg_δ : Set.range (geodesicLine ((δ₁ : PSL(2, ℝ)) * h)) =
        Set.range (geodesicLine ((δ₀ : PSL(2, ℝ)) * h)) := by
      rw [← smul_hyperbolicAxis_eq_range_geodesicLine,
        ← smul_hyperbolicAxis_eq_range_geodesicLine]; exact hax_eq
    have hrg_smul : ∀ g : PSL(2, ℝ),
        Set.range (geodesicLine (h⁻¹ * g)) = h⁻¹ • Set.range (geodesicLine g) := fun g ↦ by
      ext z; simp only [Set.mem_range, Set.mem_smul_set]
      exact ⟨fun ⟨t, ht⟩ ↦ ⟨geodesicLine g t, ⟨t, rfl⟩, by rw [← ht, smul_geodesicLine]⟩,
        fun ⟨_, ⟨t, rfl⟩, hz⟩ ↦ ⟨t, by rw [← hz, smul_geodesicLine]⟩⟩
    rw [hB_eq, hA_eq, mul_assoc, mul_assoc, hrg_smul, hrg_smul, hrg_δ]
  have ht₁_mem : t₁ ∈ Set.Ioo (t₁ - ε_nb) (t₁ + ε_nb) := ⟨by linarith, by linarith⟩
  have hroot_u : a * (u t₁) ^ 2 + b * (u t₁) + c = 0 := by
    rw [← hside_u t₁ ht₁_mem]
    have hinv : (A : PSL(2, ℝ))⁻¹ • (h⁻¹ • c' t₁) = ((δ₀ : PSL(2, ℝ)) * h)⁻¹ • c' t₁ := by
      rw [hA_eq, ← mul_smul]; congr 1; group
    rw [← mem_range_geodesicLine_iff_sideForm_eq_zero, mem_range_geodesicLine_iff, hinv,
      ← mem_range_geodesicLine_iff, ← smul_hyperbolicAxis_eq_range_geodesicLine]
    exact hax_eq ▸ hmem₁
  have hden0 : 0 < d * (u t₁) ^ 2 + e_d * (u t₁) + f_d := by
    rw [← hden_u t₁ ht₁_mem]; exact (re_inv_smul_eq_sideForm_div_normSq B (h⁻¹ • c' t₁)).2
  obtain ⟨δu, hδu, hrat⟩ := exists_strictMono_or_strictAnti_of_quad_div_pos hroot_u hdisc_u hden0
  obtain ⟨ε₂', hε₂', hu_ball⟩ := Metric.continuous_iff.mp hu_cont t₁ δu hδu
  set ε_fin : ℝ := min ε_nb ε₂'
  have hε_fin : 0 < ε_fin := lt_min hε_nb hε₂'
  have hmono := hu_cont.continuousOn.strictMonoOn_of_injOn_Ioo
    (by linarith : t₁ - ε_nb < t₁ + ε_nb) hu_inj
  have hsub_nb : ∀ t ∈ Set.Ioo (t₀ - ε_fin) (t₀ + ε_fin),
      t + (k : ℝ) ∈ Set.Ioo (t₁ - ε_nb) (t₁ + ε_nb) ∧
      u (t + (k : ℝ)) ∈ Set.Ioo (u t₁ - δu) (u t₁ + δu) := fun t ht ↦ by
    have h1 : t + (k : ℝ) ∈ Set.Ioo (t₁ - ε_nb) (t₁ + ε_nb) :=
      ⟨by linarith [ht.1, min_le_left ε_nb ε₂'], by linarith [ht.2, min_le_left ε_nb ε₂']⟩
    have h2 : |u (t + (k : ℝ)) - u t₁| < δu := by
      simpa [Real.dist_eq] using hu_ball (t + (k : ℝ)) (by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht.1, min_le_right ε_nb ε₂'],
          by linarith [ht.2, min_le_right ε_nb ε₂']⟩)
    exact ⟨h1, ⟨by linarith [(abs_lt.mp h2).1], by linarith [(abs_lt.mp h2).2]⟩⟩
  have hshift_re : ∀ t : ℝ, (((δ : PSL(2, ℝ)) * h)⁻¹ • c' t).re =
      ((B : PSL(2, ℝ))⁻¹ • (h⁻¹ • c' (t + (k : ℝ)))).re := fun t ↦ by
    congr 1
    rw [hB_eq, eq_zpow_smul_of_add_one hc'_per k t, hδ₁_coe]
    change _ = (h⁻¹ * ((γ : PSL(2, ℝ)) ^ k * (δ : PSL(2, ℝ))) * h)⁻¹ •
      (h⁻¹ • ((γ : PSL(2, ℝ)) ^ k • c' t))
    rw [← mul_smul, ← mul_smul]; congr 1; group
  have hre_rat :
      (∀ t ∈ Set.Ioo (t₀ - ε_fin) (t₀ + ε_fin),
        (((δ : PSL(2, ℝ)) * h)⁻¹ • c' t).re =
          (a * (u (t + (k : ℝ))) ^ 2 + b * (u (t + (k : ℝ))) + c) /
          (d * (u (t + (k : ℝ))) ^ 2 + e_d * (u (t + (k : ℝ))) + f_d)) ∨
      (∀ t ∈ Set.Ioo (t₀ - ε_fin) (t₀ + ε_fin),
        (((δ : PSL(2, ℝ)) * h)⁻¹ • c' t).re =
          -((a * (u (t + (k : ℝ))) ^ 2 + b * (u (t + (k : ℝ))) + c) /
            (d * (u (t + (k : ℝ))) ^ 2 + e_d * (u (t + (k : ℝ))) + f_d))) := by
    rcases sideForm_eq_or_neg_of_range_geodesicLine_eq hrg_B with hpos | hneg
    · left; intro t ht
      rw [hshift_re t, (re_inv_smul_eq_sideForm_div_normSq B _).1, hpos,
        hside_u _ (hsub_nb t ht).1, hden_u _ (hsub_nb t ht).1]
    · right; intro t ht
      rw [hshift_re t, (re_inv_smul_eq_sideForm_div_normSq B _).1, hneg,
        hside_u _ (hsub_nb t ht).1, hden_u _ (hsub_nb t ht).1, neg_div]
  refine ⟨ε_fin, hε_fin, ?_⟩
  rcases hre_rat with hpos | hneg <;> rcases hmono with hinc | hdec <;>
    rcases hrat with hrinc | hrdec
  · left; intro x hx y hy hxy
    dsimp only; rw [hpos x hx, hpos y hy]
    exact hrinc (hsub_nb x hx).2 (hsub_nb y hy).2
      (hinc (hsub_nb x hx).1 (hsub_nb y hy).1 (by linarith))
  · right; intro x hx y hy hxy
    dsimp only; rw [hpos x hx, hpos y hy]
    exact hrdec (hsub_nb x hx).2 (hsub_nb y hy).2
      (hinc (hsub_nb x hx).1 (hsub_nb y hy).1 (by linarith))
  · right; intro x hx y hy hxy
    dsimp only; rw [hpos x hx, hpos y hy]
    exact hrinc (hsub_nb y hy).2 (hsub_nb x hx).2
      (hdec (hsub_nb x hx).1 (hsub_nb y hy).1 (by linarith))
  · left; intro x hx y hy hxy
    dsimp only; rw [hpos x hx, hpos y hy]
    exact hrdec (hsub_nb y hy).2 (hsub_nb x hx).2
      (hdec (hsub_nb x hx).1 (hsub_nb y hy).1 (by linarith))
  · right; intro x hx y hy hxy
    dsimp only; rw [hneg x hx, hneg y hy, neg_lt_neg_iff]
    exact hrinc (hsub_nb x hx).2 (hsub_nb y hy).2
      (hinc (hsub_nb x hx).1 (hsub_nb y hy).1 (by linarith))
  · left; intro x hx y hy hxy
    dsimp only; rw [hneg x hx, hneg y hy, neg_lt_neg_iff]
    exact hrdec (hsub_nb x hx).2 (hsub_nb y hy).2
      (hinc (hsub_nb x hx).1 (hsub_nb y hy).1 (by linarith))
  · left; intro x hx y hy hxy
    dsimp only; rw [hneg x hx, hneg y hy, neg_lt_neg_iff]
    exact hrinc (hsub_nb y hy).2 (hsub_nb x hx).2
      (hdec (hsub_nb x hx).1 (hsub_nb y hy).1 (by linarith))
  · right; intro x hx y hy hxy
    dsimp only; rw [hneg x hx, hneg y hy, neg_lt_neg_iff]
    exact hrdec (hsub_nb y hy).2 (hsub_nb x hx).2
      (hdec (hsub_nb x hx).1 (hsub_nb y hy).1 (by linarith))

private lemma const_log_im_div_len_of_circleExp_const {g : ℕ} (hg : 2 ≤ g)
    {γ : hyperbolicSurfaceGroup g hg} (hne : (γ : PSL(2, ℝ)) ≠ 1)
    {c' : C(ℝ, ℍ)} {t₁ ε_nb c₀ : ℝ} (hε_nb : 0 < ε_nb)
    (hdir : ∀ t ∈ Set.Ioo (t₁ - ε_nb) (t₁ + ε_nb),
      Circle.exp (2 * Real.pi *
        (Real.log ((hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne)⁻¹ • c' t).im /
          hyperbolicTranslationLength g hg (γ : PSL(2, ℝ)) γ.2 hne)) =
        Circle.exp (2 * Real.pi * c₀)) :
    ∀ t ∈ Set.Ioo (t₁ - ε_nb) (t₁ + ε_nb),
      Real.log ((hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne)⁻¹ • c' t).im /
        hyperbolicTranslationLength g hg (γ : PSL(2, ℝ)) γ.2 hne =
      Real.log ((hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne)⁻¹ • c' t₁).im /
        hyperbolicTranslationLength g hg (γ : PSL(2, ℝ)) γ.2 hne := by
  set h := hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne
  set ℓ := hyperbolicTranslationLength g hg (γ : PSL(2, ℝ)) γ.2 hne
  let αfn : ℝ → ℝ := fun t ↦ Real.log (h⁻¹ • c' t).im / ℓ
  have hαfn_cont : Continuous αfn := by
    have him' : Continuous (fun t : ℝ ↦ (h⁻¹ • c' t).im) :=
      Complex.continuous_im.comp (UpperHalfPlane.continuous_coe.comp
        ((continuous_const_smul h⁻¹).comp c'.continuous))
    exact (continuous_iff_continuousAt.mpr fun t ↦
      (Real.continuousAt_log (h⁻¹ • c' t).im_pos.ne').comp (f := fun s : ℝ ↦
        (h⁻¹ • c' s).im) him'.continuousAt).div_const ℓ
  obtain ⟨m₀, hm₀⟩ := circleExp2Pi_eq_iff.mp (hdir t₁ ⟨by linarith, by linarith⟩)
  intro t ht
  let d : ℝ → ℝ := fun s ↦ αfn s - c₀
  have hd_cont : Continuous d := hαfn_cont.sub continuous_const
  have hd_t₁ : d t₁ = (m₀ : ℝ) := by dsimp [d, αfn]; linarith
  let U₁ : Set ℝ := Metric.ball (m₀ : ℝ) (1 / 2)
  let U₂ : Set ℝ := (Metric.closedBall (m₀ : ℝ) (1 / 2))ᶜ
  have hcov : d '' Set.Ioo (t₁ - ε_nb) (t₁ + ε_nb) ⊆ U₁ ∪ U₂ := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨m, hm⟩ := circleExp2Pi_eq_iff.mp (hdir s hs)
    have hdm : d s = (m : ℝ) := by dsimp [d, αfn]; linarith
    rw [hdm]
    by_cases hmeq : m = m₀
    · exact Or.inl (hmeq ▸ Metric.mem_ball_self (by norm_num))
    · right
      change ¬ dist (m : ℝ) (m₀ : ℝ) ≤ 1 / 2
      rw [Real.dist_eq]
      have hge1 : (1 : ℝ) ≤ |(m : ℝ) - (m₀ : ℝ)| := by
        have : (1 : ℤ) ≤ |m - m₀| := Int.one_le_abs (sub_ne_zero.mpr hmeq)
        exact_mod_cast this
      linarith
  have hdisjU : Disjoint U₁ U₂ := disjoint_compl_right.mono_left Metric.ball_subset_closedBall
  have hconn : IsPreconnected (d '' Set.Ioo (t₁ - ε_nb) (t₁ + ε_nb)) :=
    isPreconnected_Ioo.image d hd_cont.continuousOn
  have hdt_U₁ : d t ∈ U₁ := by
    by_contra hnot
    have hdt_U₂ : d t ∈ U₂ := (hcov ⟨t, ht, rfl⟩).resolve_left hnot
    obtain ⟨w, _, hw1, hw2⟩ := hconn U₁ U₂ isOpen_ball isClosed_closedBall.isOpen_compl hcov
      ⟨d t₁, ⟨t₁, ⟨by linarith, by linarith⟩, rfl⟩,
        hd_t₁ ▸ Metric.mem_ball_self (by norm_num)⟩
      ⟨d t, ⟨t, ht, rfl⟩, hdt_U₂⟩
    exact Set.disjoint_left.mp hdisjU hw1 hw2
  obtain ⟨mt, hmt⟩ := circleExp2Pi_eq_iff.mp (hdir t ht)
  have hdt_eq : d t = (mt : ℝ) := by dsimp [d, αfn]; linarith
  have hmeq : mt = m₀ := by
    by_contra hne_m
    have h1 : |(mt : ℝ) - (m₀ : ℝ)| < 1 / 2 := by
      simpa [U₁, Metric.mem_ball, Real.dist_eq, hdt_eq] using hdt_U₁
    have h2 : (1 : ℝ) ≤ |(mt : ℝ) - (m₀ : ℝ)| := by
      have : (1 : ℤ) ≤ |mt - m₀| := Int.one_le_abs (sub_ne_zero.mpr hne_m)
      exact_mod_cast this
    linarith
  dsimp [d] at hdt_eq hd_t₁; rw [hmeq] at hdt_eq; linarith

private lemma isTransverseToGeodesicLifts_of_shifted_brickWall {g : ℕ} (hg : 2 ≤ g)
    {γ : hyperbolicSurfaceGroup g hg} (hne : (γ : PSL(2, ℝ)) ≠ 1)
    {r₁ r₂ ε₁ ε₂ η : ℝ} {N : ℕ} {Lℤ : List (ℤ × ℤ)} {Γ₁ : Set ℂ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hN : 2 ≤ N) (hlen : 2 ≤ Lℤ.length)
    (hch : Lℤ.IsChain IntGridAdj)
    (him : ∀ k (hk : k < Lℤ.length), 0 < (Lℤ[k]'hk).2 ∧ (Lℤ[k]'hk).2 < 2 * (N : ℤ))
    (hopen₁ : Γ₁ ⊆ openAnnulus r₁ r₂)
    (hη_lt : η < 1 / 4) (hε₁ : ε₁ ∈ Set.Ioo (-η) η) (hε₂ : ε₂ ∈ Set.Ioo (-η) η)
    (hΓ₁_union : Γ₁ = ⋃ i : Fin (Lℤ.length - 1), annulusMap r₁ r₂ ''
      ((fun z : ℂ ↦ ((1 / (2 * N : ℝ) : ℝ) : ℂ) * z) ''
        segment ℝ (intGridPt (Lℤ[i.val]'(by omega))) (intGridPt (Lℤ[i.val + 1]'(by omega)))))
    (hedge_inter : ∀ i j : Fin (Lℤ.length - 1), i ≠ j →
      (annulusMap r₁ r₂ '' ((fun z : ℂ ↦ ((1 / (2 * N : ℝ) : ℝ) : ℂ) * z) ''
        segment ℝ (intGridPt (Lℤ[i.val]'(by omega))) (intGridPt (Lℤ[i.val + 1]'(by omega))))) ∩
      (annulusMap r₁ r₂ '' ((fun z : ℂ ↦ ((1 / (2 * N : ℝ) : ℝ) : ℂ) * z) ''
        segment ℝ (intGridPt (Lℤ[j.val]'(by omega))) (intGridPt (Lℤ[j.val + 1]'(by omega))))) ⊆
        {annulusMap r₁ r₂ (((1 / (2 * N : ℝ) : ℝ) : ℂ) * intGridPt (Lℤ[i.val]'(by omega))),
         annulusMap r₁ r₂ (((1 / (2 * N : ℝ) : ℝ) : ℂ) * intGridPt (Lℤ[i.val + 1]'(by omega)))})
    {F : Finset (hyperbolicSurfaceGroup g hg)}
    (hF_cov : ∀ δ : hyperbolicSurfaceGroup g hg,
      ((δ : PSL(2, ℝ)) • hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne ∩
        ((fun p : ℝ × ℝ ↦ hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne •
          UpperHalfPlane.mk ⟨p.2 * Real.exp (p.1 * hyperbolicTranslationLength g hg
            (γ : PSL(2, ℝ)) γ.2 hne),
            Real.exp (p.1 * hyperbolicTranslationLength g hg (γ : PSL(2, ℝ)) γ.2 hne)⟩
            (Real.exp_pos _)) ''
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (Real.log r₁ - 1) (Real.log r₂ + 1)))).Nonempty →
      ∃ δ₀ ∈ F, (δ : PSL(2, ℝ)) • hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne =
        (δ₀ : PSL(2, ℝ)) • hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne)
    (hgen : ∀ δ₀ ∈ F,
      let A : SL(2, ℝ) :=
        (QuotientGroup.mk_surjective
          ((hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne)⁻¹ * (δ₀ : PSL(2, ℝ)) *
            hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne)).choose
      (∀ s₀ ∈ (Lℤ.map fun p ↦ Real.log (r₁ + (r₂ - r₁) * ((p.2 : ℝ) / (2 * N : ℝ)))).toFinset,
        (s₀ + ε₂) ^ 2 - 4 * (A 0 0 * A 0 1 * A 1 0 * A 1 1) ≠ 0) ∧
      (∀ x₀ ∈ (Lℤ.map fun p ↦ (p.1 : ℝ) / (2 * N : ℝ) - (⌊(p.1 : ℝ) / (2 * N : ℝ)⌋ : ℝ)).toFinset,
        ∀ m ∈ Finset.Icc (-2 : ℤ) 2,
          let Y : ℝ := Real.exp ((x₀ + (m : ℝ) + ε₁) *
            hyperbolicTranslationLength g hg (γ : PSL(2, ℝ)) γ.2 hne)
          1 - 4 * (A 1 0 * A 1 1) ^ 2 * Y ^ 2 ≠ 0 ∧
          ∀ s₀ ∈ (Lℤ.map fun p ↦ Real.log (r₁ + (r₂ - r₁) * ((p.2 : ℝ) / (2 * N : ℝ)))).toFinset,
            -(A 1 0 * A 1 1) * ((s₀ + ε₂) ^ 2 + 1) * Y ^ 2 +
              (A 0 0 * A 1 1 + A 0 1 * A 1 0) * (s₀ + ε₂) * Y - A 0 0 * A 0 1 ≠ 0))
    {c' : C(ℝ, ℍ)} (hc'_inj : Function.Injective c') (hc'_per : ∀ t : ℝ, c' (t + 1) = γ • c' t)
    (hc'_mem_Γ' : ∀ t : ℝ,
      (annularCoverToComplZero hg (γ : PSL(2, ℝ)) γ.2 hne
        (annularCoverQuot hg (γ : PSL(2, ℝ)) γ.2 hne (c' t)) : ℂ) ∈
        (Homeomorph.mulLeft₀ (((Real.exp ε₂ : ℝ) : ℂ) * (Circle.exp (2 * Real.pi * ε₁) : ℂ))
          (mul_ne_zero (by exact_mod_cast Real.exp_ne_zero ε₂) (Circle.coe_ne_zero _))) '' Γ₁) :
    IsTransverseToGeodesicLifts hg γ.2 hne c' := by
  classical
  set h := hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne
  set ℓ := hyperbolicTranslationLength g hg (γ : PSL(2, ℝ)) γ.2 hne
  have hℓ : 0 < ℓ := hyperbolicTranslationLength_pos g hg (γ : PSL(2, ℝ)) γ.2 hne
  let q := annularCoverQuot hg (γ : PSL(2, ℝ)) γ.2 hne
  let e := annularCoverToComplZero hg (γ : PSL(2, ℝ)) γ.2 hne
  let sOfInt : ℤ → ℝ := fun k ↦ Real.log (r₁ + (r₂ - r₁) * ((k : ℝ) / (2 * N : ℝ)))
  let xOfInt : ℤ → ℝ := fun k ↦ (k : ℝ) / (2 * N : ℝ) - (⌊(k : ℝ) / (2 * N : ℝ)⌋ : ℝ)
  let S_vals : Finset ℝ := (Lℤ.map fun p ↦ sOfInt p.2).toFinset
  let X_vals : Finset ℝ := (Lℤ.map fun p ↦ xOfInt p.1).toFinset
  set wε : ℂ := ((Real.exp ε₂ : ℝ) : ℂ) * (Circle.exp (2 * Real.pi * ε₁) : ℂ)
  have hwε_norm : ‖wε‖ = Real.exp ε₂ := by
    dsimp only [wε]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Circle.norm_coe, mul_one]
  have hwε_ne : wε ≠ 0 := mul_ne_zero (by exact_mod_cast Real.exp_ne_zero ε₂) (Circle.coe_ne_zero _)
  let mulW : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ wε hwε_ne
  let edge (i : Fin (Lℤ.length - 1)) : Set ℂ :=
    annulusMap r₁ r₂ ''
      ((fun z : ℂ ↦ ((1 / (2 * N : ℝ) : ℝ) : ℂ) * z) ''
        segment ℝ (intGridPt (Lℤ[i.val]'(by omega))) (intGridPt (Lℤ[i.val + 1]'(by omega))))
  let edge' (i : Fin (Lℤ.length - 1)) : Set ℂ := mulW '' edge i
  let V' : Set ℂ :=
    ⋃ (k : Fin Lℤ.length),
      {mulW (annulusMap r₁ r₂ (((1 / (2 * N : ℝ) : ℝ) : ℂ) * intGridPt (Lℤ[k.val]'k.isLt)))}
  have hΓ'_union : mulW '' Γ₁ = ⋃ i : Fin (Lℤ.length - 1), edge' i := by
    dsimp only [edge']; rw [hΓ₁_union, Set.image_iUnion]
  have hedge'_inter : ∀ i j : Fin (Lℤ.length - 1), i ≠ j → edge' i ∩ edge' j ⊆ V' := by
    intro i j hij z ⟨⟨w, hw1, hweq⟩, ⟨w', hw2, hw'eq⟩⟩
    have hww' : w = w' := mulW.injective (hweq.trans hw'eq.symm)
    subst hweq
    rcases hedge_inter i j hij ⟨hw1, hww' ▸ hw2⟩ with h1 | h2
    · exact Set.mem_iUnion.mpr ⟨⟨i.val, by omega⟩, by simp [h1]⟩
    · rw [Set.mem_singleton_iff] at h2
      exact Set.mem_iUnion.mpr ⟨⟨i.val + 1, by omega⟩, by simp [h2]⟩
  intro t₀ δ hmem
  set w₀ := h⁻¹ • c' t₀
  set α₀ := Real.log w₀.im / ℓ
  set k : ℤ := -⌊α₀⌋
  set t₁ : ℝ := t₀ + (k : ℝ)
  let δ₁ : hyperbolicSurfaceGroup g hg := γ ^ k * δ
  have hδ₁_coe : (δ₁ : PSL(2, ℝ)) = (γ : PSL(2, ℝ)) ^ k * (δ : PSL(2, ℝ)) := by simp [δ₁]
  have hc't₁ : c' t₁ = ((γ : PSL(2, ℝ)) ^ k) • c' t₀ := eq_zpow_smul_of_add_one hc'_per k t₀
  have hw₁_eq : ((h⁻¹ • c' t₁ : ℍ) : ℂ) = Real.exp ((k : ℝ) * ℓ) * (w₀ : ℂ) := by
    have hact : h⁻¹ • c' t₁ = (h⁻¹ * (γ : PSL(2, ℝ)) ^ k * h) • w₀ := by
      rw [hc't₁]; dsimp [w₀]; simp [mul_smul, smul_inv_smul]
    rw [hact]; exact coe_conj_zpow_smul_hyperbolicAxisFrame hg γ.2 hne k w₀
  have hw₁_im : (h⁻¹ • c' t₁).im = Real.exp ((k : ℝ) * ℓ) * w₀.im := by
    rw [UpperHalfPlane.im, hw₁_eq, Complex.im_ofReal_mul]; rfl
  have hα₁ : Real.log (h⁻¹ • c' t₁).im / ℓ ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hw₁_im, Real.log_mul (Real.exp_ne_zero _) w₀.im_pos.ne', Real.log_exp,
      add_div, mul_div_cancel_right₀ _ hℓ.ne']
    dsimp only [k, α₀]; rw [Int.cast_neg]
    exact ⟨by linarith [Int.floor_le α₀], by linarith [Int.lt_floor_add_one α₀]⟩
  have hs₁ :
      (h⁻¹ • c' t₁).re / (h⁻¹ • c' t₁).im ∈ Set.Icc (Real.log r₁ - 1) (Real.log r₂ + 1) := by
    obtain ⟨z₁, hz₁, hz₁_eq⟩ := hc'_mem_Γ' t₁
    have hnorm : ‖(e (q (c' t₁)) : ℂ)‖ = Real.exp ε₂ * ‖z₁‖ := by
      rw [← hz₁_eq]; change ‖wε * z₁‖ = _; rw [norm_mul, hwε_norm]
    rw [norm_annularCoverToComplZero_quot] at hnorm
    have hz₁_ann := mem_openAnnulus_iff.mp (hopen₁ hz₁)
    have hlog : (h⁻¹ • c' t₁).re / (h⁻¹ • c' t₁).im = ε₂ + Real.log ‖z₁‖ := by
      have := congrArg Real.log hnorm
      rw [Real.log_exp, Real.log_mul (Real.exp_ne_zero _) (by linarith [hz₁_ann.1]),
        Real.log_exp] at this
      exact this
    rw [hlog]
    have hl1 : Real.log r₁ < Real.log ‖z₁‖ := Real.log_lt_log hr₁ hz₁_ann.1
    have hl2 : Real.log ‖z₁‖ < Real.log r₂ := Real.log_lt_log (hr₁.trans hz₁_ann.1) hz₁_ann.2
    exact ⟨by linarith [hε₂.1, hη_lt], by linarith [hε₂.2, hη_lt]⟩
  have hc't₁_K : c' t₁ ∈ (fun p : ℝ × ℝ ↦ h • UpperHalfPlane.mk
      ⟨p.2 * Real.exp (p.1 * ℓ), Real.exp (p.1 * ℓ)⟩ (Real.exp_pos _)) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (Real.log r₁ - 1) (Real.log r₂ + 1)) := by
    refine ⟨(Real.log (h⁻¹ • c' t₁).im / ℓ, (h⁻¹ • c' t₁).re / (h⁻¹ • c' t₁).im),
      ⟨hα₁, hs₁⟩, ?_⟩
    have hmk : UpperHalfPlane.mk
        ⟨(h⁻¹ • c' t₁).re / (h⁻¹ • c' t₁).im *
            Real.exp (Real.log (h⁻¹ • c' t₁).im / ℓ * ℓ),
         Real.exp (Real.log (h⁻¹ • c' t₁).im / ℓ * ℓ)⟩ (Real.exp_pos _) = h⁻¹ • c' t₁ := by
      apply UpperHalfPlane.ext_re_im
      · simp [div_mul_cancel₀ _ hℓ.ne', Real.exp_log (h⁻¹ • c' t₁).im_pos,
          div_mul_cancel₀ _ (h⁻¹ • c' t₁).im_pos.ne']
      · simp [div_mul_cancel₀ _ hℓ.ne', Real.exp_log (h⁻¹ • c' t₁).im_pos]
    dsimp only; rw [hmk, smul_inv_smul]
  have hmem₁ : c' t₁ ∈ (δ₁ : PSL(2, ℝ)) • hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne := by
    rw [hc't₁, hδ₁_coe, mul_smul]; exact Set.smul_mem_smul_set hmem
  obtain ⟨δ₀, hδ₀_F, hax_eq⟩ := hF_cov δ₁ ⟨c' t₁, hmem₁, hc't₁_K⟩
  set A : SL(2, ℝ) := (QuotientGroup.mk_surjective (h⁻¹ * (δ₀ : PSL(2, ℝ)) * h)).choose
  have hA_eq : (A : PSL(2, ℝ)) = h⁻¹ * (δ₀ : PSL(2, ℝ)) * h :=
    (QuotientGroup.mk_surjective (h⁻¹ * (δ₀ : PSL(2, ℝ)) * h)).choose_spec
  have hgen_δ₀ := hgen δ₀ hδ₀_F
  have hdir_c' : ∀ t : ℝ, (e (q (c' t)) : ℂ) / (‖(e (q (c' t)) : ℂ)‖ : ℂ) =
      (Circle.exp (2 * Real.pi * (Real.log (h⁻¹ • c' t).im / ℓ)) : ℂ) := fun t ↦ by
    rw [norm_annularCoverToComplZero_quot, coe_annularCoverToComplZero_quot]
    change (((Real.exp _ : ℝ) : ℂ) * (Circle.exp _ : ℂ)) / ((Real.exp _ : ℝ) : ℂ) = _
    exact mul_div_cancel_left₀ _ (by exact_mod_cast Real.exp_ne_zero _)
  have hnotV' : (e (q (c' t₁)) : ℂ) ∉ V' := by
    intro hv
    obtain ⟨kV, hv_eq⟩ := Set.mem_iUnion.mp hv
    simp only [Set.mem_singleton_iff] at hv_eq
    set pV := Lℤ[kV.val]'kV.isLt
    have hpV_mem : pV ∈ Lℤ := List.getElem_mem kV.isLt
    have hpV_im := him kV.val kV.isLt
    have hNpos : (0 : ℝ) < 2 * N := by positivity
    have hyV_pos : 0 < (pV.2 : ℝ) / (2 * N : ℝ) := div_pos (by exact_mod_cast hpV_im.1) hNpos
    have hrV_pos : 0 < r₁ + (r₂ - r₁) * ((pV.2 : ℝ) / (2 * N : ℝ)) := by nlinarith
    have hre_z : (((1 / (2 * N : ℝ) : ℝ) : ℂ) * intGridPt pV).re = (pV.1 : ℝ) / (2 * N : ℝ) := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, intGridPt_re]
      ring
    have him_z : (((1 / (2 * N : ℝ) : ℝ) : ℂ) * intGridPt pV).im = (pV.2 : ℝ) / (2 * N : ℝ) := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, intGridPt_im]
      ring
    have hnorm_v : ‖mulW (annulusMap r₁ r₂ (((1 / (2 * N : ℝ) : ℝ) : ℂ) * intGridPt pV))‖ =
        Real.exp (sOfInt pV.2 + ε₂) := by
      change ‖wε * annulusMap r₁ r₂ _‖ = _
      rw [norm_mul, hwε_norm, norm_annulusMap hr₁ hr₁₂ (him_z ▸ hyV_pos.le), him_z,
        Real.exp_add, Real.exp_log hrV_pos, mul_comm]
    have hs_eq : (h⁻¹ • c' t₁).re / (h⁻¹ • c' t₁).im = sOfInt pV.2 + ε₂ := by
      have h1 := congrArg norm hv_eq
      rw [norm_annularCoverToComplZero_quot, hnorm_v] at h1
      exact Real.exp_injective h1
    have hdir_v := dir_mul_annulusMap hr₁ hr₁₂ (ε₁ := ε₁) (ε₂ := ε₂)
      (him_z ▸ hyV_pos.le) hre_z
    have hcirc_eq : Circle.exp (2 * Real.pi * (Real.log (h⁻¹ • c' t₁).im / ℓ)) =
        Circle.exp (2 * Real.pi * (xOfInt pV.1 + ε₁)) :=
      Circle.coe_injective (by rw [← hdir_c' t₁, hv_eq]; exact hdir_v)
    obtain ⟨m, hm⟩ := circleExp2Pi_eq_iff.mp hcirc_eq
    have hm_mem : m ∈ Finset.Icc (-2 : ℤ) 2 := by
      have hx0 : 0 ≤ xOfInt pV.1 := sub_nonneg.mpr (Int.floor_le _)
      have hx1 : xOfInt pV.1 < 1 := by linarith [Int.lt_floor_add_one ((pV.1 : ℝ) / (2 * N : ℝ))]
      have hm_lo : (-2 : ℝ) < (m : ℝ) := by linarith [hα₁.1, hε₁.2, hη_lt]
      have hm_hi : (m : ℝ) < 2 := by linarith [hα₁.2, hε₁.1, hη_lt]
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hm_lo.le, by exact_mod_cast hm_hi.le⟩
    have hY_eq : (h⁻¹ • c' t₁).im = Real.exp ((xOfInt pV.1 + (m : ℝ) + ε₁) * ℓ) := by
      have h1 : Real.log (h⁻¹ • c' t₁).im = (xOfInt pV.1 + (m : ℝ) + ε₁) * ℓ := by
        have := congrArg (· * ℓ) hm; rw [div_mul_cancel₀ _ hℓ.ne'] at this; linarith
      rw [← h1, Real.exp_log (h⁻¹ • c' t₁).im_pos]
    have hzero : sideForm (A : PSL(2, ℝ)) (h⁻¹ • c' t₁ : ℍ) = 0 := by
      have hinv : (A : PSL(2, ℝ))⁻¹ • (h⁻¹ • c' t₁) = ((δ₀ : PSL(2, ℝ)) * h)⁻¹ • c' t₁ := by
        rw [hA_eq, ← mul_smul]; congr 1; group
      rw [← mem_range_geodesicLine_iff_sideForm_eq_zero, mem_range_geodesicLine_iff, hinv,
        ← mem_range_geodesicLine_iff, ← smul_hyperbolicAxis_eq_range_geodesicLine]
      exact hax_eq ▸ hmem₁
    have hcoe_w : ((h⁻¹ • c' t₁ : ℍ) : ℂ) =
        (((h⁻¹ • c' t₁).im * (sOfInt pV.2 + ε₂) : ℝ) : ℂ) +
          (((h⁻¹ • c' t₁).im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [← hs_eq, mul_div_cancel₀ _ (h⁻¹ • c' t₁).im_pos.ne']
      · simp
    rw [hcoe_w, sideForm_mul_add_I_eq, hY_eq] at hzero
    exact (hgen_δ₀.2 (xOfInt pV.1) (List.mem_toFinset.mpr (List.mem_map.mpr ⟨pV, hpV_mem, rfl⟩))
      m hm_mem).2 (sOfInt pV.2) (List.mem_toFinset.mpr (List.mem_map.mpr ⟨pV, hpV_mem, rfl⟩)) hzero
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hΓ'_union ▸ hc'_mem_Γ' t₁)
  let Fother : Set ℂ := (⋃ (j : Fin (Lℤ.length - 1)) (_ : j ≠ i₀), edge' j) ∪ V'
  have hFother_cl : IsClosed Fother := by
    have hedge_cl : ∀ j : Fin (Lℤ.length - 1), IsClosed (edge' j) := fun j ↦ by
      have hseg : IsCompact (segment ℝ (intGridPt (Lℤ[j.val]'(by omega)))
          (intGridPt (Lℤ[j.val + 1]'(by omega)))) := by
        rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
      exact (((hseg.image (continuous_const.mul continuous_id)).image
        (continuous_annulusMap r₁ r₂)).image mulW.continuous).isClosed
    exact (isClosed_iUnion_of_finite fun j ↦ isClosed_iUnion_of_finite fun _ ↦
      hedge_cl j).union (isClosed_iUnion_of_finite fun _ ↦ isClosed_singleton)
  have hnot_Fother : (e (q (c' t₁)) : ℂ) ∉ Fother := by
    rintro (hother | hv)
    · obtain ⟨j, hjne, hjmem⟩ := Set.mem_iUnion₂.mp hother
      exact hnotV' (hedge'_inter i₀ j hjne.symm ⟨hi₀, hjmem⟩)
    · exact hnotV' hv
  have hcont_c' : Continuous (fun t : ℝ ↦ (e (q (c' t)) : ℂ)) :=
    continuous_subtype_val.comp (e.continuous.comp (continuous_quot_mk.comp c'.continuous))
  obtain ⟨ε_nb, hε_nb, hnb_sub⟩ := Metric.isOpen_iff.mp
    (hFother_cl.isOpen_compl.preimage hcont_c') t₁ hnot_Fother
  have hnb_edge : ∀ t ∈ Set.Ioo (t₁ - ε_nb) (t₁ + ε_nb), (e (q (c' t)) : ℂ) ∈ edge' i₀ := by
    intro t ht
    have hnotF : (e (q (c' t)) : ℂ) ∉ Fother := hnb_sub (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hΓ'_union ▸ hc'_mem_Γ' t)
    by_cases hjeq : j = i₀
    · exact hjeq ▸ hj
    · exact absurd (Or.inl (Set.mem_iUnion₂.mpr ⟨j, hjeq, hj⟩)) hnotF
  set B : SL(2, ℝ) := (QuotientGroup.mk_surjective (h⁻¹ * (δ₁ : PSL(2, ℝ)) * h)).choose
  have hB_eq : (B : PSL(2, ℝ)) = h⁻¹ * (δ₁ : PSL(2, ℝ)) * h :=
    (QuotientGroup.mk_surjective (h⁻¹ * (δ₁ : PSL(2, ℝ)) * h)).choose_spec
  set pA₀ := Lℤ[i₀.val]'(by omega)
  set pB₀ := Lℤ[i₀.val + 1]'(by omega)
  have hadj₀ : IntGridAdj pA₀ pB₀ := List.isChain_iff_getElem.mp hch i₀.val (by omega)
  have hpA_mem : pA₀ ∈ Lℤ := List.getElem_mem (by omega)
  have hpA_im := him i₀.val (by omega)
  have hpB_im := him (i₀.val + 1) (by omega)
  have hNpos : (0 : ℝ) < 2 * N := by positivity
  rcases hadj₀ with ⟨hx_eq, _⟩ | ⟨hy_eq, _⟩
  · have hdir_const : ∀ t ∈ Set.Ioo (t₁ - ε_nb) (t₁ + ε_nb),
        Circle.exp (2 * Real.pi * (Real.log (h⁻¹ • c' t).im / ℓ)) =
          Circle.exp (2 * Real.pi * (xOfInt pA₀.1 + ε₁)) := by
      intro t ht
      obtain ⟨_, ⟨_, ⟨z, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩, rfl⟩, hzeq⟩ := hnb_edge t ht
      have hre_seg : (a • intGridPt pA₀ + b • intGridPt pB₀).re = (pA₀.1 : ℝ) := by
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, intGridPt_re, hx_eq]
        linear_combination (pB₀.1 : ℝ) * hab
      have him_seg_pos : 0 < (a • intGridPt pA₀ + b • intGridPt pB₀).im := by
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, intGridPt_im]
        have h1 : (0 : ℝ) < (pA₀.2 : ℝ) := by exact_mod_cast hpA_im.1
        have h2 : (0 : ℝ) < (pB₀.2 : ℝ) := by exact_mod_cast hpB_im.1
        rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
      have him_sc_pos : 0 < (((1 / (2 * N : ℝ) : ℝ) : ℂ) *
          (a • intGridPt pA₀ + b • intGridPt pB₀)).im := by
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact mul_pos (by positivity) him_seg_pos
      have hre_sc : (((1 / (2 * N : ℝ) : ℝ) : ℂ) *
          (a • intGridPt pA₀ + b • intGridPt pB₀)).re = (pA₀.1 : ℝ) / (2 * N : ℝ) := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre_seg]; ring
      apply Circle.coe_injective; rw [← hdir_c' t, ← hzeq]
      exact dir_mul_annulusMap hr₁ hr₁₂ (ε₁ := ε₁) (ε₂ := ε₂) him_sc_pos.le hre_sc
    obtain ⟨m₀, hm₀⟩ := circleExp2Pi_eq_iff.mp (hdir_const t₁ ⟨by linarith, by linarith⟩)
    have hα_const := const_log_im_div_len_of_circleExp_const hg hne hε_nb hdir_const
    set Y₀ : ℝ := Real.exp ((xOfInt pA₀.1 + (m₀ : ℝ) + ε₁) * ℓ)
    have hY_const : ∀ t ∈ Set.Ioo (t₁ - ε_nb) (t₁ + ε_nb), (h⁻¹ • c' t).im = Y₀ := fun t ht ↦ by
      have h1 : Real.log (h⁻¹ • c' t).im / ℓ = xOfInt pA₀.1 + ε₁ + m₀ :=
        (hα_const t ht).trans hm₀
      have h2 : Real.log (h⁻¹ • c' t).im = (xOfInt pA₀.1 + (m₀ : ℝ) + ε₁) * ℓ := by
        have := congrArg (· * ℓ) h1; rw [div_mul_cancel₀ _ hℓ.ne'] at this; linarith
      dsimp only [Y₀]; rw [← h2, Real.exp_log (h⁻¹ • c' t).im_pos]
    have hm₀_mem : m₀ ∈ Finset.Icc (-2 : ℤ) 2 := by
      have hx0 : 0 ≤ xOfInt pA₀.1 := sub_nonneg.mpr (Int.floor_le _)
      have hx1 : xOfInt pA₀.1 < 1 := by
        linarith [Int.lt_floor_add_one ((pA₀.1 : ℝ) / (2 * N : ℝ))]
      have hm_lo : (-2 : ℝ) < (m₀ : ℝ) := by linarith [hα₁.1, hε₁.2, hη_lt, hm₀]
      have hm_hi : (m₀ : ℝ) < 2 := by linarith [hα₁.2, hε₁.1, hη_lt, hm₀]
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hm_lo.le, by exact_mod_cast hm_hi.le⟩
    have hdisc_s : ((A 0 0 * A 1 1 + A 0 1 * A 1 0) * Y₀) ^ 2 -
        4 * (-(A 1 0 * A 1 1) * Y₀ ^ 2) * (-(A 1 0 * A 1 1) * Y₀ ^ 2 - A 0 0 * A 0 1) ≠ 0 := by
      rw [disc_sideForm_fixed_height]
      exact mul_ne_zero (pow_ne_zero 2 (Real.exp_ne_zero _))
        (hgen_δ₀.2 (xOfInt pA₀.1)
          (List.mem_toFinset.mpr (List.mem_map.mpr ⟨pA₀, hpA_mem, rfl⟩)) m₀ hm₀_mem).1
    let sfn : ℝ → ℝ := fun t ↦ (h⁻¹ • c' t).re / (h⁻¹ • c' t).im
    have hsfn_cont : Continuous sfn :=
      (Complex.continuous_re.comp (UpperHalfPlane.continuous_coe.comp
        ((continuous_const_smul h⁻¹).comp c'.continuous))).div
        (Complex.continuous_im.comp (UpperHalfPlane.continuous_coe.comp
          ((continuous_const_smul h⁻¹).comp c'.continuous)))
        fun t ↦ (h⁻¹ • c' t).im_pos.ne'
    have hsfn_inj : Set.InjOn sfn (Set.Ioo (t₁ - ε_nb) (t₁ + ε_nb)) := fun a ha b hb hab ↦ by
      apply hc'_inj; apply MulAction.injective h⁻¹; apply UpperHalfPlane.ext_re_im
      · have hY_ne : Y₀ ≠ 0 := Real.exp_ne_zero _
        have ha' : (h⁻¹ • c' a).re = sfn a * Y₀ := by
          dsimp [sfn]; rw [hY_const a ha, div_mul_cancel₀ _ hY_ne]
        have hb' : (h⁻¹ • c' b).re = sfn b * Y₀ := by
          dsimp [sfn]; rw [hY_const b hb, div_mul_cancel₀ _ hY_ne]
        rw [ha', hb', hab]
      · rw [hY_const a ha, hY_const b hb]
    have hcoe_v : ∀ t ∈ Set.Ioo (t₁ - ε_nb) (t₁ + ε_nb),
        ((h⁻¹ • c' t : ℍ) : ℂ) = ((Y₀ * sfn t : ℝ) : ℂ) + ((Y₀ : ℝ) : ℂ) * Complex.I := by
      intro t ht
      apply Complex.ext
      · have hY_ne : Y₀ ≠ 0 := Real.exp_ne_zero _
        simp [sfn, hY_const t ht, mul_div_cancel₀ _ hY_ne]
      · simp [hY_const t ht]
    exact strictMono_or_strictAnti_of_quad_param hg hne hc'_per hε_nb hax_eq hmem₁ hA_eq hB_eq
      sfn (-(A 1 0 * A 1 1) * Y₀ ^ 2) ((A 0 0 * A 1 1 + A 0 1 * A 1 0) * Y₀)
      (-(A 1 0 * A 1 1) * Y₀ ^ 2 - A 0 0 * A 0 1)
      ((B 1 0 * Y₀) ^ 2) (-2 * B 1 0 * B 0 0 * Y₀) (B 0 0 ^ 2 + (B 1 0 * Y₀) ^ 2)
      hsfn_cont hsfn_inj (fun t ht ↦ by rw [hcoe_v t ht, sideForm_mul_add_I_eq]; ring)
      (fun t ht ↦ by rw [hcoe_v t ht]; simp [Complex.normSq_apply]; ring) hdisc_s
  · set s' : ℝ := sOfInt pA₀.2 + ε₂
    have hs_const : ∀ t ∈ Set.Ioo (t₁ - ε_nb) (t₁ + ε_nb),
        (h⁻¹ • c' t).re / (h⁻¹ • c' t).im = s' := by
      intro t ht
      obtain ⟨_, ⟨_, ⟨z, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩, rfl⟩, hzeq⟩ := hnb_edge t ht
      have him_seg : (a • intGridPt pA₀ + b • intGridPt pB₀).im = (pA₀.2 : ℝ) := by
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, intGridPt_im, hy_eq]
        linear_combination (pB₀.2 : ℝ) * hab
      have him_sc : (((1 / (2 * N : ℝ) : ℝ) : ℂ) *
          (a • intGridPt pA₀ + b • intGridPt pB₀)).im = (pA₀.2 : ℝ) / (2 * N : ℝ) := by
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, him_seg]; ring
      have hy_pos : 0 < (pA₀.2 : ℝ) / (2 * N : ℝ) := div_pos (by exact_mod_cast hpA_im.1) hNpos
      have hr_pos : 0 < r₁ + (r₂ - r₁) * ((pA₀.2 : ℝ) / (2 * N : ℝ)) := by nlinarith
      have hnorm_eq := congrArg norm hzeq
      rw [norm_annularCoverToComplZero_quot] at hnorm_eq
      change ‖wε * annulusMap r₁ r₂ _‖ = _ at hnorm_eq
      rw [norm_mul, hwε_norm, norm_annulusMap hr₁ hr₁₂ (him_sc ▸ hy_pos.le), him_sc] at hnorm_eq
      exact Real.exp_injective (by
        rw [← hnorm_eq]; dsimp only [s', sOfInt]
        rw [Real.exp_add, Real.exp_log hr_pos, mul_comm])
    have hdisc_Y : ((A 0 0 * A 1 1 + A 0 1 * A 1 0) * s') ^ 2 -
        4 * (-(A 1 0 * A 1 1) * (s' ^ 2 + 1)) * (-(A 0 0 * A 0 1)) ≠ 0 := by
      rw [disc_sideForm_fixed_slope]
      exact hgen_δ₀.1 (sOfInt pA₀.2) (List.mem_toFinset.mpr (List.mem_map.mpr ⟨pA₀, hpA_mem, rfl⟩))
    let Yfn : ℝ → ℝ := fun t ↦ (h⁻¹ • c' t).im
    have hYfn_cont : Continuous Yfn :=
      Complex.continuous_im.comp (UpperHalfPlane.continuous_coe.comp
        ((continuous_const_smul h⁻¹).comp c'.continuous))
    have hYfn_inj : Set.InjOn Yfn (Set.Ioo (t₁ - ε_nb) (t₁ + ε_nb)) := fun a ha b hb hab ↦ by
      apply hc'_inj; apply MulAction.injective h⁻¹; apply UpperHalfPlane.ext_re_im
      · have ha' : (h⁻¹ • c' a).re = s' * Yfn a := by
          rw [← hs_const a ha]; exact (div_mul_cancel₀ _ (h⁻¹ • c' a).im_pos.ne').symm
        have hb' : (h⁻¹ • c' b).re = s' * Yfn b := by
          rw [← hs_const b hb]; exact (div_mul_cancel₀ _ (h⁻¹ • c' b).im_pos.ne').symm
        rw [ha', hb', hab]
      · exact hab
    have hcoe_h : ∀ t ∈ Set.Ioo (t₁ - ε_nb) (t₁ + ε_nb),
        ((h⁻¹ • c' t : ℍ) : ℂ) = ((Yfn t * s' : ℝ) : ℂ) + ((Yfn t : ℝ) : ℂ) * Complex.I := by
      intro t ht; apply Complex.ext
      · simp [← hs_const t ht, Yfn, mul_div_cancel₀ _ (h⁻¹ • c' t).im_pos.ne']
      · simp [Yfn]
    exact strictMono_or_strictAnti_of_quad_param hg hne hc'_per hε_nb hax_eq hmem₁ hA_eq hB_eq
      Yfn (-(A 1 0 * A 1 1) * (s' ^ 2 + 1)) ((A 0 0 * A 1 1 + A 0 1 * A 1 0) * s')
      (-(A 0 0 * A 0 1)) (B 1 0 ^ 2 * (s' ^ 2 + 1)) (-2 * B 1 0 * B 0 0 * s') (B 0 0 ^ 2)
      hYfn_cont hYfn_inj (fun t ht ↦ by rw [hcoe_h t ht, sideForm_mul_add_I_eq]; ring)
      (fun t ht ↦ by rw [hcoe_h t ht]; simp [Complex.normSq_apply]; ring) hdisc_Y

/-- **Relative geodesic taming avoiding `K_fix`**: every essential simple closed curve parametrized
by an injective loop `f : C(Circle, HyperbolicSurface g hg)` with `γ`-equivariant lift `c`
(`γ ≠ 1`) and disjoint from a closed set `K_fix` admits an ambient isotopy `Φ` fixing `K_fix`
pointwise at all times such that the transported `γ`-equivariant lift `c'` crosses every deck
translate of `hyperbolicAxis g hg γ` transversely and meets `closedGeodesicSet hg γ` in finitely
many points. -/
theorem exists_ambientIsotopy_transverse_to_closedGeodesic_fixing {g : ℕ} (hg : 2 ≤ g)
    {f : C(Circle, HyperbolicSurface g hg)} (hf_inj : Function.Injective f)
    {c : C(ℝ, ℍ)} {γ : hyperbolicSurfaceGroup g hg} (hne : (γ : PSL(2, ℝ)) ≠ 1)
    (hproj : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) = f (Circle.exp (2 * Real.pi * t)))
    (hper : ∀ t : ℝ, c (t + 1) = γ • c t)
    {K_fix : Set (HyperbolicSurface g hg)} (hK_closed : IsClosed K_fix)
    (hK_disj_f : Disjoint K_fix (Set.range f)) :
    ∃ (Φ : AmbientIsotopy (HyperbolicSurface g hg)) (c' : C(ℝ, ℍ)),
      (∀ (t : I) (x : HyperbolicSurface g hg), x ∈ K_fix → Φ.toContinuousMap (t, x) = x) ∧
      (∀ t : ℝ, hyperbolicSurfaceProj g hg (c' t) =
        Φ.finalHomeomorph (f (Circle.exp (2 * Real.pi * t)))) ∧
      (∀ t : ℝ, c' (t + 1) = γ • c' t) ∧
      IsTransverseToGeodesicLifts hg γ.2 hne c' ∧
      (Φ.finalHomeomorph '' Set.range f ∩ closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne).Finite := by
  classical
  set h := hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne
  set ℓ := hyperbolicTranslationLength g hg (γ : PSL(2, ℝ)) γ.2 hne
  let q := annularCoverQuot hg (γ : PSL(2, ℝ)) γ.2 hne
  let e := annularCoverToComplZero hg (γ : PSL(2, ℝ)) γ.2 hne
  let pA := annularCoverProj hg (γ : PSL(2, ℝ)) γ.2 hne
  have hq_cont : Continuous q := continuous_quot_mk
  have hq_per : ∀ t : ℝ, q (c (t + 1)) = q (c t) := fun t ↦ by
    rw [hper t]; exact Quotient.sound ⟨⟨γ, Subgroup.mem_zpowers γ⟩, rfl⟩
  let ft : C(Circle, AnnularCover hg (γ : PSL(2, ℝ)) γ.2 hne) :=
    descendPeriodicCircle (fun t ↦ q (c t)) (hq_cont.comp c.continuous) hq_per
  have hft_proj : ∀ u : Circle, pA (ft u) = f u := fun u ↦ by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [show θ = 2 * Real.pi * (θ / (2 * Real.pi)) by field_simp [h2pi]]
    dsimp [ft]; rw [descendPeriodicCircle_apply_exp]; exact hproj _
  let C_A : Set (AnnularCover hg (γ : PSL(2, ℝ)) γ.2 hne) := Set.range ft
  have hCA_inj : Set.InjOn pA C_A := by
    rintro _ ⟨u₁, rfl⟩ _ ⟨u₂, rfl⟩ hp
    rw [hft_proj u₁, hft_proj u₂] at hp; rw [hf_inj hp]
  obtain ⟨W₀, hW₀_open, hCA_sub₀, hW₀_inj⟩ :=
    exists_open_nhd_injOn_of_isLocalHomeomorph_injOn_compact
      (isCoveringMap_annularCoverProj hg γ.2 hne).isLocalHomeomorph
      (isCompact_range ft.continuous) hCA_inj
  -- Intersect `W₀` with `pA ⁻¹' K_fixᶜ` so the pushed isotopy fixes `K_fix` pointwise.
  let W_A : Set (AnnularCover hg (γ : PSL(2, ℝ)) γ.2 hne) := W₀ ∩ pA ⁻¹' K_fixᶜ
  have hW_open : IsOpen W_A :=
    hW₀_open.inter (hK_closed.isOpen_compl.preimage
      (isCoveringMap_annularCoverProj hg γ.2 hne).continuous)
  have hCA_sub : C_A ⊆ W_A := by
    rintro _ ⟨u, rfl⟩
    refine ⟨hCA_sub₀ ⟨u, rfl⟩, ?_⟩
    change pA (ft u) ∉ K_fix
    rw [hft_proj u]
    exact fun hxK ↦ Set.disjoint_left.mp hK_disj_f hxK ⟨u, rfl⟩
  have hW_inj : Set.InjOn pA W_A := hW₀_inj.mono Set.inter_subset_left
  let Γ : Set ℂ := (fun z : ℍ ↦ (e (q z) : ℂ)) '' Set.range c
  have hΓ_eq : Γ = Subtype.val '' (e '' C_A) := by
    ext w; simp only [Set.mem_image, Set.mem_range, Γ, C_A]
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      refine ⟨e (q (c t)), ⟨ft (Circle.exp (2 * Real.pi * t)), ⟨_, rfl⟩, ?_⟩, rfl⟩
      dsimp [ft]; rw [descendPeriodicCircle_apply_exp]
    · rintro ⟨_, ⟨_, ⟨u, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      set t := θ / (2 * Real.pi)
      refine ⟨c t, ⟨t, rfl⟩, ?_⟩
      rw [show θ = 2 * Real.pi * t by dsimp [t]; field_simp [h2pi]]
      dsimp [ft]; rw [descendPeriodicCircle_apply_exp]
  have ⟨hΓ_J, h0_in⟩ := isJordanCurve_and_zero_mem_jordanInside_of_equivariant_lift hg hf_inj hne
    hproj hper
  let U_ℂ : Set ℂ := Subtype.val '' (e '' W_A)
  have hU_open : IsOpen U_ℂ :=
    (isOpen_ne (x := (0 : ℂ))).isOpenEmbedding_subtypeVal.isOpenMap _ (e.isOpenMap _ hW_open)
  have hΓ_U : Γ ⊆ U_ℂ := hΓ_eq ▸ Set.image_mono (Set.image_mono hCA_sub)
  obtain ⟨δ, hδ, hthick⟩ :=
    exists_thickening_ambientIsotopy_complex_of_jordan hU_open hΓ_J hΓ_U h0_in
  obtain ⟨r₁, r₂, N, Lℤ, Γ₁, hr₁, hr₁₂, hN, hlen, _, hch, him, hJ₁, hopen₁, hΓ₁_th, h0_in₁,
    hΓ₁_union, hedge_inter⟩ := exists_brickWall_in_thickening hΓ_J h0_in (by positivity : 0 < δ / 2)
  let liftPt : ℝ × ℝ → ℍ := fun p ↦
    h • UpperHalfPlane.mk ⟨p.2 * Real.exp (p.1 * ℓ), Real.exp (p.1 * ℓ)⟩ (Real.exp_pos _)
  have hliftPt_cont : Continuous liftPt := by
    have h1 : Continuous (UpperHalfPlane.coe ∘ fun p : ℝ × ℝ ↦
        UpperHalfPlane.mk ⟨p.2 * Real.exp (p.1 * ℓ), Real.exp (p.1 * ℓ)⟩ (Real.exp_pos _)) := by
      have heq : (UpperHalfPlane.coe ∘ fun p : ℝ × ℝ ↦
            UpperHalfPlane.mk ⟨p.2 * Real.exp (p.1 * ℓ), Real.exp (p.1 * ℓ)⟩ (Real.exp_pos _)) =
          fun p : ℝ × ℝ ↦ ((p.2 * Real.exp (p.1 * ℓ) : ℝ) : ℂ) +
            ((Real.exp (p.1 * ℓ) : ℝ) : ℂ) * Complex.I := by
        funext p; apply Complex.ext <;>
          simp only [Function.comp_apply, Complex.add_re, Complex.add_im,
            Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
      rw [heq]; fun_prop
    exact (continuous_const_smul h).comp (continuous_induced_rng.mpr h1)
  obtain ⟨F, hF_cov⟩ := exists_finite_axis_translates_inter_compact hg γ.2 hne
    ((isCompact_Icc.prod isCompact_Icc).image hliftPt_cont :
      IsCompact (liftPt '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (Real.log r₁ - 1) (Real.log r₂ + 1))))
  let S_vals : Finset ℝ :=
    (Lℤ.map fun p ↦ Real.log (r₁ + (r₂ - r₁) * ((p.2 : ℝ) / (2 * N : ℝ)))).toFinset
  let X_vals : Finset ℝ :=
    (Lℤ.map fun p ↦ (p.1 : ℝ) / (2 * N : ℝ) - (⌊(p.1 : ℝ) / (2 * N : ℝ)⌋ : ℝ)).toFinset
  have hη_exists : ∃ η > 0, η < 1 / 4 ∧
      ∀ ε₁ ∈ Set.Ioo (-η) η, ∀ ε₂ ∈ Set.Ioo (-η) η,
        ‖((Real.exp ε₂ : ℝ) : ℂ) * (Circle.exp (2 * Real.pi * ε₁) : ℂ) - 1‖ * r₂ < δ / 2 := by
    let φw : ℝ × ℝ → ℂ := fun p ↦ ((Real.exp p.2 : ℝ) : ℂ) * (Circle.exp (2 * Real.pi * p.1) : ℂ)
    have hφw_cont : Continuous φw :=
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_snd)).mul
        (continuous_subtype_val.comp (Circle.exp.continuous.comp
          (continuous_const.mul continuous_fst)))
    have hr₂_pos : 0 < r₂ := hr₁.trans hr₁₂
    obtain ⟨η₀, hη₀, hball⟩ := Metric.continuous_iff.mp hφw_cont (0, 0) (δ / (2 * r₂))
      (by positivity)
    refine ⟨min (η₀ / 2) (1 / 8), lt_min (by positivity) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), fun ε₁ hε₁ ε₂ hε₂ ↦ ?_⟩
    have hlt := hball (ε₁, ε₂) (by
      rw [Prod.dist_eq, max_lt_iff]
      have hmin : min (η₀ / 2) (1 / 8) ≤ η₀ / 2 := min_le_left _ _
      exact ⟨by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hε₁.1, hε₁.2],
        by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hε₂.1, hε₂.2]⟩)
    rw [show φw (0, 0) = 1 by simp [φw], Complex.dist_eq] at hlt
    have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * r₂)).mp hlt
    dsimp only [φw] at hmul; linarith
  obtain ⟨η, hη_pos, hη_lt, hη_shift⟩ := hη_exists
  obtain ⟨ε₁, hε₁, ε₂, hε₂, hgen⟩ := exists_generic_shift_params hg γ.2 hne S_vals X_vals hη_pos
  set wε : ℂ := ((Real.exp ε₂ : ℝ) : ℂ) * (Circle.exp (2 * Real.pi * ε₁) : ℂ)
  have hwε_ne : wε ≠ 0 := mul_ne_zero (by exact_mod_cast Real.exp_ne_zero ε₂) (Circle.coe_ne_zero _)
  let mulW : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ wε hwε_ne
  let Γ' : Set ℂ := mulW '' Γ₁
  have hΓ'_J : IsJordanCurve Γ' :=
    hJ₁.image mulW.continuous.continuousOn mulW.injective.injOn
  have hΓ'_0 : (0 : ℂ) ∈ jordanInside Γ' := by
    dsimp only [Γ']; rw [← image_jordanInside_homeomorph]; exact ⟨0, h0_in₁, mul_zero wε⟩
  have hΓ'_th : Γ' ⊆ Metric.thickening δ Γ := by
    rintro _ ⟨z, hz₁, rfl⟩
    obtain ⟨w, hwΓ, hzw⟩ := Metric.mem_thickening_iff.mp (hΓ₁_th hz₁)
    rw [Metric.mem_thickening_iff]
    refine ⟨w, hwΓ, ?_⟩
    have hzn : ‖z‖ < r₂ := (mem_openAnnulus_iff.mp (hopen₁ hz₁)).2
    have hshift : dist (mulW z) z < δ / 2 := by
      change dist (wε * z) z < δ / 2
      rw [Complex.dist_eq, show wε * z - z = (wε - 1) * z by ring, norm_mul]
      calc ‖wε - 1‖ * ‖z‖ ≤ ‖wε - 1‖ * r₂ := mul_le_mul_of_nonneg_left hzn.le (norm_nonneg _)
        _ < δ / 2 := hη_shift ε₁ hε₁ ε₂ hε₂
    linarith [dist_triangle (mulW z) z w]
  obtain ⟨K_ℂ, Φ_ℂ, hK_comp, hK_sub, hΦℂ_out, hΦℂ_img⟩ := hthick Γ' hΓ'_J hΓ'_th hΓ'_0
  obtain ⟨Φ_S, hΦS_fix_out, _, htrack⟩ :=
    exists_surface_ambientIsotopy_of_annularCover_complex_fixing hg hne hW_open hW_inj
      hK_comp hK_sub Φ_ℂ hΦℂ_out
  have hΦS_fix_K : ∀ (t : I) (x : HyperbolicSurface g hg),
      x ∈ K_fix → Φ_S.toContinuousMap (t, x) = x := fun t x hxK ↦
    hΦS_fix_out t x fun ⟨a, haW, hax⟩ ↦ haW.2 (by dsimp only [pA]; rwa [hax])
  obtain ⟨c', hc'_proj, hc'_per, hc'_img⟩ :=
    htrack hproj hper fun t ↦ hCA_sub ⟨Circle.exp (2 * Real.pi * t), by
      dsimp [ft]; rw [descendPeriodicCircle_apply_exp]⟩
  let f' : C(Circle, HyperbolicSurface g hg) :=
    ⟨fun u ↦ Φ_S.finalHomeomorph (f u), Φ_S.finalHomeomorph.continuous.comp f.continuous⟩
  have hf'_inj : Function.Injective f' := Φ_S.finalHomeomorph.injective.comp hf_inj
  have hc'_inj : Function.Injective c' :=
    injective_equivariant_lift_of_injective_circleMap hg hf'_inj hne hc'_proj hc'_per
  have hc'_mem_Γ' : ∀ t : ℝ, (e (q (c' t)) : ℂ) ∈ Γ' := fun t ↦ by
    rw [hc'_img t, ← hΦℂ_img]
    exact ⟨(e (q (c t)) : ℂ), ⟨c t, ⟨t, rfl⟩, rfl⟩, rfl⟩
  have htrans : IsTransverseToGeodesicLifts hg γ.2 hne c' :=
    isTransverseToGeodesicLifts_of_shifted_brickWall hg hne hr₁ hr₁₂ hN hlen hch him hopen₁
      hη_lt hε₁ hε₂ hΓ₁_union hedge_inter hF_cov hgen hc'_inj hc'_per hc'_mem_Γ'
  have hf'_rg : Set.range f' = Φ_S.finalHomeomorph '' Set.range f := by ext x; simp [f']
  have hfin := finite_inter_closedGeodesicSet_of_isTransverseToGeodesicLifts hg
    hf'_inj hne hc'_proj hc'_per htrans
  exact ⟨Φ_S, c', hΦS_fix_K, hc'_proj, hc'_per, htrans, hf'_rg ▸ hfin⟩

end RelativeGeodesicTaming

end TopologicalSpace
