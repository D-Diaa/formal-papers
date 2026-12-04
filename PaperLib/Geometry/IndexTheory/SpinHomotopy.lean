/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.SpinDirac
public import PaperLib.Geometry.IndexTheory.FormalAdjoint
public import PaperLib.Geometry.IndexTheory.EllipticEdgeCases
public import TauCeti.Analysis.Fredholm.ClosedRange
public import TauCeti.Analysis.Fredholm.ContinuousFamily
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Spectral Flow Invariance: Reduction to the Geometric Spin Dirac Operator

Establishes that for any untwisted chiral Spin Dirac operator pair `(Dpos, Dneg)` on a closed
oriented Riemannian `4(k + 1)`-manifold `(M, g, o)`, any `SpinHermitianPair hD` and
`SpinCliffordConnection hD P`, the complex chiral analytical index of `(Dpos, Dneg)` equals that
of the geometric Spin Dirac pair `(geomDiracPos P S, geomDiracNeg P S)`:

1. `diffOpSobolev` preserves affine combinations `(1 - t) • D₁ + t • D₂` (`diffOpSobolev_affine`),
   is Fredholm on positive-order elliptic operators, and has Fredholm index equal to
   `LinearMap.index D.1`.
2. Linear homotopy between `Dpos` and `geomDiracPos P S` (which share the same principal symbol
   `sigmaPosCLM hD`) preserves `LinearMap.index D.1`.
3. Composing `Dneg ∘ Dpos` yields a second-order elliptic operator whose principal symbol is a
   scalar multiple of the identity, hence agrees with that of `(Dneg ∘ Dpos)^*`. Homotoping `Q`
   to `Q^*` forces `LinearMap.index Dneg.1 + LinearMap.index Dpos.1 = 0`.
4. Combining `index_restrictScalars` with an `L²`-pairing orthogonality argument yields
   `dim_ℂ ker(Dpos) - dim_ℂ ker(Dneg) = LinearMap.index hD.toComplexLinearMapPos`.
-/

public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace BigOperators

open TauCeti PaperLib
open PaperLib.Geometry.IndexTheory

namespace IndexTheory

section FredholmAndHomotopy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
  [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]
  {n rV rW : ℕ} {A : BallAtlas I M n}

omit [CompactSpace M] [BoundarylessManifold I M]
  [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
theorem diffOpSobolev_affine (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ}
    (D₁ D₂ : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (t : ℝ) (k : ℕ) :
    diffOpSobolev FrmV FrmW ((1 - t) • D₁ + t • D₂) k =
      (1 - t) • diffOpSobolev FrmV FrmW D₁ k + t • diffOpSobolev FrmV FrmW D₂ k := by
  refine bundleSobolev_clm_ext FrmV (k + d) fun s ↦ ?_
  simp only [add_apply, smul_apply]
  rw [diffOpSobolev_toBundleSobolev, diffOpSobolev_toBundleSobolev,
    diffOpSobolev_toBundleSobolev]
  have hop : (((1 - t) • D₁ + t • D₂ :
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)).1 =
      (1 - t) • D₁.1 + t • D₂.1 := rfl
  rw [hop, complexifyLinearMap_add, complexifyLinearMap_smul, complexifyLinearMap_smul,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_add, map_smul, map_smul,
    Complex.coe_smul, Complex.coe_smul]

private def kerEquivDiffOpSobolevZero (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) :
    LinearMap.ker (complexifyLinearMap D.1) ≃ₗ[ℂ]
      LinearMap.ker (diffOpSobolev FrmV FrmW D 0).toLinearMap :=
  LinearEquiv.ofBijective
    { toFun := fun s ↦ ⟨toBundleSobolev FrmV (0 + d) s.1, by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, diffOpSobolev_toBundleSobolev,
          LinearMap.mem_ker.1 s.2, map_zero]⟩
      map_add' := fun s t ↦ Subtype.ext (map_add _ s.1 t.1)
      map_smul' := fun c s ↦ Subtype.ext (map_smul _ c s.1) }
    ⟨fun s t hst ↦ Subtype.ext (toBundleSobolev_injective FrmV (0 + d) (congrArg Subtype.val hst)),
     fun u ↦ by
      have hu0 : diffOpSobolev FrmV FrmW D 0 u.1 = 0 := LinearMap.mem_ker.1 u.2
      have hweak : ∀ t : ComplexSection I G W,
          inner ℂ (toBundleL2 FrmV (complexifyLinearMap (formalAdjoint FrmV FrmW D).1 t))
              (bundleInclusion FrmV (Nat.zero_le (0 + d)) u.1) =
            inner ℂ (toBundleL2 FrmW t) (toBundleL2 FrmW 0) := fun t ↦ by
        have hid := (inner_diffOpSobolev_eq_formalAdjoint FrmV FrmW D t u.1).symm
        simpa only [hu0, map_zero] using hid
      obtain ⟨s, hs_inc, hs_op⟩ := elliptic_smooth_regularity FrmV FrmW hD _ 0 hweak
      have hu_eq : toBundleSobolev FrmV (0 + d) s = u.1 :=
        bundleInclusion_injective FrmV (Nat.zero_le (0 + d)) (by
          rw [bundleInclusion_toBundleSobolev, hs_inc])
      exact ⟨⟨s, LinearMap.mem_ker.2 hs_op⟩, Subtype.ext hu_eq⟩⟩

private def cokerDiffOpSobolevEquivOrth (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ} (hd : 1 ≤ d)
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) :
    (LinearMap.range (diffOpSobolev FrmV FrmW D 0).toLinearMap)ᗮ ≃ₗ[ℂ]
      (BundleL2 FrmW ⧸ LinearMap.range (diffOpSobolev FrmV FrmW D 0).toLinearMap) := by
  let R : Submodule ℂ (BundleL2 FrmW) := LinearMap.range (diffOpSobolev FrmV FrmW D 0).toLinearMap
  have hR_closed : IsClosed (R : Set (BundleL2 FrmW)) :=
    isClosed_range_diffOpSobolev_zero FrmV FrmW hd hD
  let _ : CompleteSpace R := hR_closed.completeSpace_coe
  refine LinearEquiv.ofBijective ((Submodule.mkQ R).comp Rᗮ.subtype) ⟨?_, ?_⟩
  · intro w₁ w₂ heq
    apply Subtype.ext
    have hq : Submodule.Quotient.mk (w₁.1 - w₂.1) = (0 : BundleL2 FrmW ⧸ R) := by
      rw [Submodule.Quotient.mk_sub, sub_eq_zero]
      exact heq
    have hR : w₁.1 - w₂.1 ∈ R := (Submodule.Quotient.mk_eq_zero _).1 hq
    have hO : w₁.1 - w₂.1 ∈ Rᗮ := Rᗮ.sub_mem w₁.2 w₂.2
    have hinner : inner ℂ (w₁.1 - w₂.1) (w₁.1 - w₂.1) = 0 :=
      Submodule.inner_left_of_mem_orthogonal hR hO
    exact sub_eq_zero.1 (inner_self_eq_zero.1 hinner)
  · intro q
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective R q
    obtain ⟨r, hr, hwo⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := R) w
    refine ⟨⟨w - r, hwo⟩, ?_⟩
    change Submodule.Quotient.mk (w - r) = Submodule.Quotient.mk w
    have hr0 : (Submodule.Quotient.mk r : BundleL2 FrmW ⧸ R) = 0 :=
      (Submodule.Quotient.mk_eq_zero R).2 hr
    rw [Submodule.Quotient.mk_sub, hr0, sub_zero]

private def orthDiffOpSobolevEquivKerAdj (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) :
    LinearMap.ker (complexifyLinearMap (formalAdjoint FrmV FrmW D).1) ≃ₗ[ℂ]
      (LinearMap.range (diffOpSobolev FrmV FrmW D 0).toLinearMap)ᗮ :=
  LinearEquiv.ofBijective
    { toFun := fun t ↦ ⟨toBundleL2 FrmW t.1,
        (mem_orthogonal_range_diffOpSobolev_iff FrmV FrmW hD _).2
          ⟨t.1, rfl, LinearMap.mem_ker.1 t.2⟩⟩
      map_add' := fun t₁ t₂ ↦ Subtype.ext (map_add _ t₁.1 t₂.1)
      map_smul' := fun c t ↦ Subtype.ext (map_smul _ c t.1) }
    ⟨fun t₁ t₂ h ↦ Subtype.ext (toBundleL2_injective FrmW (congrArg Subtype.val h)),
     fun w ↦ by
      obtain ⟨t, ht_eq, ht_ker⟩ :=
        (mem_orthogonal_range_diffOpSobolev_iff FrmV FrmW hD w.1).1 w.2
      exact ⟨⟨t, LinearMap.mem_ker.2 ht_ker⟩, Subtype.ext ht_eq⟩⟩

omit [CompactSpace M] in
theorem isFredholm_and_index_diffOpSobolev_zero
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ} (hd : 1 ≤ d)
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) :
    ContinuousLinearMap.IsFredholm (diffOpSobolev FrmV FrmW D 0) ∧
      ContinuousLinearMap.index (diffOpSobolev FrmV FrmW D 0) = LinearMap.index D.1 := by
  let _ : FiniteDimensional ℂ (LinearMap.ker (diffOpSobolev FrmV FrmW D 0).toLinearMap) :=
    finiteDimensional_ker_diffOpSobolev_zero FrmV FrmW hd hD
  let _ : FiniteDimensional ℂ
      (LinearMap.ker (complexifyLinearMap (formalAdjoint FrmV FrmW D).1)) :=
    finiteDimensional_ker_complexify FrmW FrmV hd (isElliptic_formalAdjoint FrmV FrmW hD)
  let eCoker :
      LinearMap.ker (complexifyLinearMap (formalAdjoint FrmV FrmW D).1) ≃ₗ[ℂ]
        (BundleL2 FrmW ⧸ LinearMap.range (diffOpSobolev FrmV FrmW D 0).toLinearMap) :=
    (orthDiffOpSobolevEquivKerAdj FrmV FrmW hD).trans
      (cokerDiffOpSobolevEquivOrth FrmV FrmW hd hD)
  have hcokerFin : FiniteDimensional ℂ
      (BundleL2 FrmW ⧸ LinearMap.range (diffOpSobolev FrmV FrmW D 0).toLinearMap) :=
    eCoker.finiteDimensional
  have hFred := ContinuousLinearMap.IsFredholm.of_finite_ker_coker
    (diffOpSobolev FrmV FrmW D 0) inferInstance hcokerFin
  refine ⟨hFred, ?_⟩
  let _ : FiniteDimensional ℂ (LinearMap.ker (complexifyLinearMap D.1)) :=
    finiteDimensional_ker_complexify FrmV FrmW hd hD
  let _ : FiniteDimensional ℂ
      (ComplexSection I G W ⧸ LinearMap.range (complexifyLinearMap D.1)) :=
    finiteDimensional_coker_complexify FrmV FrmW hd hD
  have hdesc := index_eq_index_complexify D.1 inferInstance inferInstance
  rw [hdesc, index_complexify_eq_sub_finrank FrmV FrmW hd hD, ContinuousLinearMap.index_def,
    LinearMap.index_eq_finrank_sub, (kerEquivDiffOpSobolevZero FrmV FrmW hD).finrank_eq,
    eCoker.finrank_eq]

omit [CompactSpace M] in
theorem index_eq_of_elliptic_segment
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ} (hd : 1 ≤ d)
    {D₁ D₂ : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hseg : ∀ t : unitInterval,
      IsEllipticDifferentialOperator ((1 - (t : ℝ)) • D₁ + (t : ℝ) • D₂)) :
    LinearMap.index D₁.1 = LinearMap.index D₂.1 := by
  have hD₁ : IsEllipticDifferentialOperator D₁ := by
    have h0 := hseg 0
    change IsEllipticDifferentialOperator ((1 - (0 : ℝ)) • D₁ + (0 : ℝ) • D₂) at h0
    rwa [sub_zero, one_smul, zero_smul, add_zero] at h0
  have hD₂ : IsEllipticDifferentialOperator D₂ := by
    have h1 := hseg 1
    change IsEllipticDifferentialOperator ((1 - (1 : ℝ)) • D₁ + (1 : ℝ) • D₂) at h1
    rwa [sub_self, zero_smul, one_smul, zero_add] at h1
  have h1 := isFredholm_and_index_diffOpSobolev_zero FrmV FrmW hd hD₁
  have h2 := isFredholm_and_index_diffOpSobolev_zero FrmV FrmW hd hD₂
  rw [← h1.2, ← h2.2]
  refine ContinuousLinearMap.index_eq_of_segment _ _ fun t ↦ ?_
  have haff : (1 - (t : ℝ)) • diffOpSobolev FrmV FrmW D₁ 0 +
      (t : ℝ) • diffOpSobolev FrmV FrmW D₂ 0 =
      diffOpSobolev FrmV FrmW ((1 - (t : ℝ)) • D₁ + (t : ℝ) • D₂) 0 :=
    (diffOpSobolev_affine FrmV FrmW D₁ D₂ (t : ℝ) 0).symm
  rw [haff]
  exact (isFredholm_and_index_diffOpSobolev_zero FrmV FrmW hd (hseg t)).1

omit [CompactSpace M] [BoundarylessManifold I M] in
theorem bundlePrincipalSymbol_add_op {d : ℕ}
    (D₁ D₂ : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (x : M) (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ) :
    bundlePrincipalSymbol I F V G W (D₁ + D₂) x hx ξ =
      bundlePrincipalSymbol I F V G W D₁ x hx ξ +
        bundlePrincipalSymbol I F V G W D₂ x hx ξ := by
  obtain ⟨f₀, hf₀⟩ := (smoothVanishingIdeal I x).toCotangent_surjective
    ((smoothCotangentEquiv hx).symm ξ)
  have hmvf : mvfderiv I f₀.1 x = ξ := by
    have h1 := congrArg (smoothCotangentEquiv hx) hf₀
    rwa [smoothCotangentEquiv_toCotangent, LinearEquiv.apply_symm_apply] at h1
  have hfx : f₀.1 x = 0 := mem_smoothVanishingIdeal_iff.1 f₀.2
  ext v
  obtain ⟨s, hs⟩ := Submodule.Quotient.mk_surjective _ ((smoothSectionFiberEquiv I F V x).symm v)
  have hsx : s x = v := by
    have h1 := congrArg (smoothSectionFiberEquiv I F V x) hs
    rwa [smoothSectionFiberEquiv_mk, LinearEquiv.apply_symm_apply] at h1
  rw [← hmvf, ← hsx,
    bundlePrincipalSymbol_mvfderiv_eq_factorial_inv_smul_pow (D₁ + D₂) hx hfx s]
  rw [LinearMap.add_apply,
    bundlePrincipalSymbol_mvfderiv_eq_factorial_inv_smul_pow D₁ hx hfx s,
    bundlePrincipalSymbol_mvfderiv_eq_factorial_inv_smul_pow D₂ hx hfx s]
  change ((Nat.factorial d : ℝ)⁻¹) • (D₁.1 (f₀.1 ^ d • s) x + D₂.1 (f₀.1 ^ d • s) x) =
    ((Nat.factorial d : ℝ)⁻¹) • D₁.1 (f₀.1 ^ d • s) x +
      ((Nat.factorial d : ℝ)⁻¹) • D₂.1 (f₀.1 ^ d • s) x
  rw [smul_add]

omit [CompactSpace M] [BoundarylessManifold I M] in
theorem bundlePrincipalSymbol_smul_op {d : ℕ} (c : ℝ)
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (x : M) (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ) :
    bundlePrincipalSymbol I F V G W (c • D) x hx ξ =
      c • bundlePrincipalSymbol I F V G W D x hx ξ := by
  obtain ⟨f₀, hf₀⟩ := (smoothVanishingIdeal I x).toCotangent_surjective
    ((smoothCotangentEquiv hx).symm ξ)
  have hmvf : mvfderiv I f₀.1 x = ξ := by
    have h1 := congrArg (smoothCotangentEquiv hx) hf₀
    rwa [smoothCotangentEquiv_toCotangent, LinearEquiv.apply_symm_apply] at h1
  have hfx : f₀.1 x = 0 := mem_smoothVanishingIdeal_iff.1 f₀.2
  ext v
  obtain ⟨s, hs⟩ := Submodule.Quotient.mk_surjective _ ((smoothSectionFiberEquiv I F V x).symm v)
  have hsx : s x = v := by
    have h1 := congrArg (smoothSectionFiberEquiv I F V x) hs
    rwa [smoothSectionFiberEquiv_mk, LinearEquiv.apply_symm_apply] at h1
  rw [← hmvf, ← hsx,
    bundlePrincipalSymbol_mvfderiv_eq_factorial_inv_smul_pow (c • D) hx hfx s,
    LinearMap.smul_apply, bundlePrincipalSymbol_mvfderiv_eq_factorial_inv_smul_pow D hx hfx s]
  change ((Nat.factorial d : ℝ)⁻¹) • (c • D.1 (f₀.1 ^ d • s) x) =
    c • (((Nat.factorial d : ℝ)⁻¹) • D.1 (f₀.1 ^ d • s) x)
  rw [smul_comm]

omit [CompactSpace M] in
theorem index_formalAdjoint_eq_neg
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ} (hd : 1 ≤ d)
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) :
    LinearMap.index (formalAdjoint FrmV FrmW D).1 = -LinearMap.index D.1 := by
  have hDadj : IsEllipticDifferentialOperator (formalAdjoint FrmV FrmW D) :=
    isElliptic_formalAdjoint FrmV FrmW hD
  let _ : FiniteDimensional ℂ (LinearMap.ker (complexifyLinearMap D.1)) :=
    finiteDimensional_ker_complexify FrmV FrmW hd hD
  let _ : FiniteDimensional ℂ
      (ComplexSection I G W ⧸ LinearMap.range (complexifyLinearMap D.1)) :=
    finiteDimensional_coker_complexify FrmV FrmW hd hD
  let _ : FiniteDimensional ℂ
      (LinearMap.ker (complexifyLinearMap (formalAdjoint FrmV FrmW D).1)) :=
    finiteDimensional_ker_complexify FrmW FrmV hd hDadj
  let _ : FiniteDimensional ℂ
      (ComplexSection I F V ⧸
        LinearMap.range (complexifyLinearMap (formalAdjoint FrmV FrmW D).1)) :=
    finiteDimensional_coker_complexify FrmW FrmV hd hDadj
  have h1 := index_eq_index_complexify D.1 inferInstance inferInstance
  have h2 := index_eq_index_complexify (formalAdjoint FrmV FrmW D).1
    inferInstance inferInstance
  rw [h1, h2, index_complexify_eq_sub_finrank FrmV FrmW hd hD,
    index_complexify_eq_sub_finrank FrmW FrmV hd hDadj]
  have heq : complexifyLinearMap (formalAdjoint FrmW FrmV (formalAdjoint FrmV FrmW D)).1 =
      complexifyLinearMap D.1 := by
    ext s <;> simp [formalAdjoint_formalAdjoint FrmV FrmW D]
  rw [heq]
  ring

omit [FiniteDimensional ℝ E] [CompactSpace M] [BoundarylessManifold I M] [IsManifold I ∞ M] in
private theorem mvfderiv_coordPhase_surjective
    (A' : BallAtlas I M n) (j : Fin A'.card) (x : M)
    (hxj : x ∈ (A'.chart j).source) (hy : A'.chart j x ∈ Metric.ball 0 (42 / 10))
    (ξ : TangentSpace I x →L[ℝ] ℝ) :
    ∃ η : CoordinateSpace n, mvfderiv I (coordPhase A' j (A'.chart j x) η) x = ξ := by
  set y := A'.chart j x
  have hy5 : y ∈ Metric.ball (0 : CoordinateSpace n) 5 := Metric.ball_subset_ball (by norm_num) hy
  have hmd1 : MDifferentiableAt 𝓘(ℝ, CoordinateSpace n) I (A'.chart j).symm y :=
    ((A'.contMDiffOn_symm j).contMDiffAt (Metric.isOpen_ball.mem_nhds hy5)).mdifferentiableAt
      (by simp)
  have hmd2 : MDifferentiableAt I 𝓘(ℝ, CoordinateSpace n) (A'.chart j) x :=
    ((A'.contMDiffOn_chart j).contMDiffAt ((A'.chart j).open_source.mem_nhds hxj)).mdifferentiableAt
      (by simp)
  let eT : CoordinateSpace n →L[ℝ] TangentSpace I x :=
    (mfderiv 𝓘(ℝ, CoordinateSpace n) I (A'.chart j).symm y).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
  have hcomp_id : ∀ v : TangentSpace I x, eT (mvfderiv I (A'.chart j) x v) = v := fun v ↦ by
    have hleft : ((A'.chart j).symm ∘ A'.chart j) =ᶠ[𝓝 x] id := by
      filter_upwards [(A'.chart j).open_source.mem_nhds hxj] with x' hx'
      exact (A'.chart j).left_inv hx'
    have h := Filter.EventuallyEq.mfderiv_eq (I := I) (I' := I) hleft
    have hcomp : mfderiv I I ((A'.chart j).symm ∘ A'.chart j) x =
        (mfderiv 𝓘(ℝ, CoordinateSpace n) I (A'.chart j).symm y).comp
          (mfderiv I 𝓘(ℝ, CoordinateSpace n) (A'.chart j) x) :=
      mfderiv_comp x hmd1 hmd2
    rw [hcomp, mfderiv_id] at h
    have hv := DFunLike.congr_fun h v
    simp only [eT, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv ⊢
    change (mfderiv 𝓘(ℝ, CoordinateSpace n) I (A'.chart j).symm y)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y
          (mfderiv I 𝓘(ℝ, CoordinateSpace n) (A'.chart j) x v))) = v
    rw [(NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm_apply_apply]
    exact hv
  let η : CoordinateSpace n := (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm (ξ.comp eT)
  refine ⟨η, ?_⟩
  ext v
  have hEv : coordPhase A' j y η =ᶠ[𝓝 x] fun x' ↦ ⟪η, A'.chart j x' - y⟫_ℝ := by
    have hcont := (A'.chart j).continuousAt hxj
    filter_upwards [(A'.chart j).open_source.mem_nhds hxj,
      hcont.eventually (Metric.isOpen_ball.mem_nhds hy)] with x' hx's hx'b
    simpa [(A'.chart j).left_inv hx's] using coordPhase_apply_symm_of_mem A' j y η hx'b
  rw [Filter.EventuallyEq.mvfderiv_eq hEv]
  have hlin_f : HasFDerivAt (fun z : CoordinateSpace n ↦ ⟪η, z - y⟫_ℝ) (innerSL ℝ η) y :=
    (innerSL ℝ η).hasFDerivAt.comp y
      ((hasFDerivAt_id (𝕜 := ℝ) (E := CoordinateSpace n) y).sub_const y)
  have hlin : MDifferentiableAt 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, ℝ) (fun z ↦ ⟪η, z - y⟫_ℝ) y :=
    hlin_f.differentiableAt.mdifferentiableAt
  have hmc : mvfderiv I ((fun z ↦ ⟪η, z - y⟫_ℝ) ∘ A'.chart j) x =
      (mvfderiv 𝓘(ℝ, CoordinateSpace n) (fun z ↦ ⟪η, z - y⟫_ℝ) y).comp
        (mfderiv I 𝓘(ℝ, CoordinateSpace n) (A'.chart j) x) :=
    mvfderiv_comp x hlin hmd2
  change (mvfderiv I ((fun z ↦ ⟪η, z - y⟫_ℝ) ∘ A'.chart j) x) v = ξ v
  rw [DFunLike.congr_fun hmc v, ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv,
    ContinuousLinearMap.comp_apply, hlin_f.fderiv, innerSL_apply_apply]
  have hdual := (InnerProductSpace.toDual ℝ (CoordinateSpace n)).apply_symm_apply (ξ.comp eT)
  have hval := DFunLike.congr_fun hdual (mvfderiv I (A'.chart j) x v)
  simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply] at hval
  rw [hcomp_id v] at hval
  exact hval

omit [CompactSpace M] [BoundarylessManifold I M] in
private theorem bundlePrincipalSymbol_eq_of_localPrincipalReal_at
    (Frm : BundleFraming A F V (Module.finrank ℝ F))
    (Q₁ Q₂ : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ 2)
    (j : Fin A.card) {y : CoordinateSpace n} (hy : y ∈ Metric.ball 0 (42 / 10))
    (x : M) (hx_eq : (A.chart j).symm y = x)
    (hxs : x ∈ (A.chart j).source) (hx : I.IsInteriorPoint x)
    (u : CoordinateSpace n)
    (hloc : localPrincipalReal Frm Frm Q₁ j y u = localPrincipalReal Frm Frm Q₂ j y u) :
    bundlePrincipalSymbol I F V F V Q₁ x hx (mvfderiv I (coordPhase A j y u) x) =
      bundlePrincipalSymbol I F V F V Q₂ x hx (mvfderiv I (coordPhase A j y u) x) := by
  subst hx_eq
  refine LinearMap.ext fun v ↦ ?_
  let _ := Frm.isLinear j
  have hbase := Frm.source_subset_baseSet j hxs
  let w : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) :=
    Frm.fiberEquiv (((Frm.triv j).linearEquivAt ℝ ((A.chart j).symm y) hbase) v)
  have h1 := congrArg (fun L ↦ L w) hloc
  rw [localPrincipalReal_eq_bundlePrincipalSymbol Frm Frm Q₁ j hy hx u w,
    localPrincipalReal_eq_bundlePrincipalSymbol Frm Frm Q₂ j hy hx u w] at h1
  have h1' := Frm.fiberEquiv.injective h1
  have h1'' := congrArg (((Frm.triv j).linearEquivAt ℝ ((A.chart j).symm y) hbase).symm) h1'
  have harg : (Frm.triv j).symm ((A.chart j).symm y) (Frm.fiberEquiv.symm w) = v := by
    change ((Frm.triv j).linearEquivAt ℝ ((A.chart j).symm y) hbase).symm
      (Frm.fiberEquiv.symm w) = v
    dsimp only [w]
    rw [ContinuousLinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  have hret : ∀ u' : V ((A.chart j).symm y),
      ((Frm.triv j).linearEquivAt ℝ ((A.chart j).symm y) hbase).symm
        ((Frm.triv j) ⟨(A.chart j).symm y, u'⟩).2 = u' := fun u' ↦ by
    change ((Frm.triv j).linearEquivAt ℝ ((A.chart j).symm y) hbase).symm
      ((Frm.triv j).linearEquivAt ℝ ((A.chart j).symm y) hbase u') = u'
    exact LinearEquiv.symm_apply_apply _ _
  rw [harg, hret, hret] at h1''
  exact h1''

end FredholmAndHomotopy

section ChiralDiracHomotopy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {k : ℕ} {o : Manifold.Orientation I M (Fin (4 * (k + 1)))}
  {Fpos : Type*} [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos] [FiniteDimensional ℂ Fpos]
  {Spos : M → Type*} [TopologicalSpace (TotalSpace Fpos Spos)]
  [∀ x, NormedAddCommGroup (Spos x)] [∀ x, InnerProductSpace ℂ (Spos x)]
  [FiberBundle Fpos Spos] [VectorBundle ℝ Fpos Spos] [VectorBundle ℂ Fpos Spos]
  [ContMDiffVectorBundle ∞ Fpos Spos I]
  {Fneg : Type*} [NormedAddCommGroup Fneg] [InnerProductSpace ℂ Fneg] [FiniteDimensional ℂ Fneg]
  {Sneg : M → Type*} [TopologicalSpace (TotalSpace Fneg Sneg)]
  [∀ x, NormedAddCommGroup (Sneg x)] [∀ x, InnerProductSpace ℂ (Sneg x)]
  [FiberBundle Fneg Sneg] [VectorBundle ℝ Fneg Sneg] [VectorBundle ℂ Fneg Sneg]
  [ContMDiffVectorBundle ∞ Fneg Sneg I]

omit [BoundarylessManifold I M] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem forall_eq_zero_of_integral_nonneg_le_zero
    (f : M → ℝ) (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x)
    (hle : ∫ x, f x ∂riemannianVolume I M ≤ 0) :
    ∀ x, f x = 0 := by
  have _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have _ : IsFiniteMeasure (riemannianVolume I M) := ⟨isCompact_univ.measure_lt_top⟩
  have hint : Integrable f (riemannianVolume I M) :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hzero_int : ∫ x, f x ∂riemannianVolume I M = 0 :=
    le_antisymm hle (integral_nonneg hf_nn)
  have hae : f =ᵐ[riemannianVolume I M] 0 :=
    (integral_eq_zero_iff_of_nonneg hf_nn hint).1 hzero_int
  exact fun x ↦ congrFun ((hf_cont.ae_eq_iff_eq (riemannianVolume I M) continuous_zero).1 hae) x

omit [FiniteDimensional ℝ E] [CompactSpace M] [BoundarylessManifold I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℂ Fpos] [ContMDiffVectorBundle ∞ Fpos Spos I]
  [FiniteDimensional ℂ Fneg] [ContMDiffVectorBundle ∞ Fneg Sneg I] in
private theorem finiteDimensional_complex_of_restrictScalars_eq
    {F₁ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁]
    {S₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ S₁)]
    [∀ x, NormedAddCommGroup (S₁ x)] [∀ x, InnerProductSpace ℂ (S₁ x)]
    [FiberBundle F₁ S₁] [VectorBundle ℝ F₁ S₁] [VectorBundle ℂ F₁ S₁]
    {F₂ : Type*} [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂]
    {S₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ S₂)]
    [∀ x, NormedAddCommGroup (S₂ x)] [∀ x, InnerProductSpace ℂ (S₂ x)]
    [FiberBundle F₂ S₂] [VectorBundle ℝ F₂ S₂] [VectorBundle ℂ F₂ S₂]
    (T : Cₛ^∞⟮I; F₁, S₁⟯ →ₗ[ℂ] Cₛ^∞⟮I; F₂, S₂⟯)
    (L : Cₛ^∞⟮I; F₁, S₁⟯ →ₗ[ℝ] Cₛ^∞⟮I; F₂, S₂⟯)
    (hEq : T.restrictScalars ℝ = L)
    (hker : FiniteDimensional ℝ (LinearMap.ker L))
    (hcoker : FiniteDimensional ℝ (Cₛ^∞⟮I; F₂, S₂⟯ ⧸ LinearMap.range L)) :
    FiniteDimensional ℂ (LinearMap.ker T) ∧
      FiniteDimensional ℂ (Cₛ^∞⟮I; F₂, S₂⟯ ⧸ LinearMap.range T) := by
  let eKer : LinearMap.ker L ≃ₗ[ℝ] LinearMap.ker T :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x, by
        rw [LinearMap.mem_ker] at hx ⊢
        change (T.restrictScalars ℝ) x = 0
        rw [hEq]
        exact hx⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨x, by
        rw [LinearMap.mem_ker] at hx ⊢
        rw [← hEq]
        exact hx⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have _ : Module.Finite ℝ (LinearMap.ker T) := eKer.finiteDimensional
  have hsurj : Function.Surjective
      (Submodule.liftQ (LinearMap.range L)
        ((Submodule.mkQ (LinearMap.range T)).restrictScalars ℝ) (by
          rintro y ⟨x, rfl⟩
          simp only [LinearMap.mem_ker, LinearMap.coe_restrictScalars, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]
          exact ⟨x, hEq ▸ rfl⟩)) := by
    intro q
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨Submodule.Quotient.mk w, rfl⟩
  have _ : Module.Finite ℝ (Cₛ^∞⟮I; F₂, S₂⟯ ⧸ LinearMap.range T) :=
    Module.Finite.of_surjective _ hsurj
  exact ⟨Module.Finite.of_restrictScalars_finite ℝ ℂ _,
    Module.Finite.of_restrictScalars_finite ℝ ℂ _⟩

omit [FiniteDimensional ℝ E] [CompactSpace M] [BoundarylessManifold I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℂ Fpos] [ContMDiffVectorBundle ∞ Fpos Spos I]
  [FiniteDimensional ℂ Fneg] [ContMDiffVectorBundle ∞ Fneg Sneg I] in
private theorem index_complex_adjoint_pair
    (T : Cₛ^∞⟮I; Fpos, Spos⟯ →ₗ[ℂ] Cₛ^∞⟮I; Fneg, Sneg⟯)
    (S : Cₛ^∞⟮I; Fneg, Sneg⟯ →ₗ[ℂ] Cₛ^∞⟮I; Fpos, Spos⟯)
    (hfinT : FiniteDimensional ℂ (LinearMap.ker T) ∧
      FiniteDimensional ℂ (Cₛ^∞⟮I; Fneg, Sneg⟯ ⧸ LinearMap.range T))
    (hfinS : FiniteDimensional ℂ (LinearMap.ker S) ∧
      FiniteDimensional ℂ (Cₛ^∞⟮I; Fpos, Spos⟯ ⧸ LinearMap.range S))
    (hsum0 : LinearMap.index T + LinearMap.index S = 0)
    (hkerT : LinearMap.ker T ⊓ LinearMap.range S = ⊥)
    (hkerS : LinearMap.ker S ⊓ LinearMap.range T = ⊥) :
    LinearMap.index T =
      (Module.finrank ℂ (LinearMap.ker T) : ℤ) - (Module.finrank ℂ (LinearMap.ker S) : ℤ) := by
  let _ := hfinT.1
  let _ := hfinT.2
  let _ := hfinS.1
  let _ := hfinS.2
  have hinjS : Function.Injective ((Submodule.mkQ (LinearMap.range T)).comp
      (LinearMap.ker S).subtype) := by
    rw [LinearMap.ker_eq_bot.symm]
    ext ⟨φ, hφ⟩
    simp only [Submodule.mem_bot, LinearMap.mem_ker, LinearMap.comp_apply,
      Submodule.coe_subtype, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hrange
      have hbot : φ ∈ LinearMap.ker S ⊓ LinearMap.range T := ⟨hφ, hrange⟩
      rw [hkerS, Submodule.mem_bot] at hbot
      exact Subtype.ext hbot
    · intro h0
      have hφ0 : φ = 0 := congrArg Subtype.val h0
      rw [hφ0]
      exact (LinearMap.range T).zero_mem
  have hinjT : Function.Injective ((Submodule.mkQ (LinearMap.range S)).comp
      (LinearMap.ker T).subtype) := by
    rw [LinearMap.ker_eq_bot.symm]
    ext ⟨ψ, hψ⟩
    simp only [Submodule.mem_bot, LinearMap.mem_ker, LinearMap.comp_apply,
      Submodule.coe_subtype, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hrange
      have hbot : ψ ∈ LinearMap.ker T ⊓ LinearMap.range S := ⟨hψ, hrange⟩
      rw [hkerT, Submodule.mem_bot] at hbot
      exact Subtype.ext hbot
    · intro h0
      have hψ0 : ψ = 0 := congrArg Subtype.val h0
      rw [hψ0]
      exact (LinearMap.range S).zero_mem
  have hleS : Module.finrank ℂ (LinearMap.ker S) ≤
      Module.finrank ℂ (Cₛ^∞⟮I; Fneg, Sneg⟯ ⧸ LinearMap.range T) :=
    LinearMap.finrank_le_finrank_of_injective hinjS
  have hleT : Module.finrank ℂ (LinearMap.ker T) ≤
      Module.finrank ℂ (Cₛ^∞⟮I; Fpos, Spos⟯ ⧸ LinearMap.range S) :=
    LinearMap.finrank_le_finrank_of_injective hinjT
  rw [LinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub] at hsum0
  rw [LinearMap.index_eq_finrank_sub]
  omega

theorem chiralSpinDiracPair_index_eq_index
    {Dpos : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fpos, Spos⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ 1}
    {Dneg : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ Cₛ^∞⟮I; Fpos, Spos⟯ 1}
    (hD : IsChiralSpinDiracPair o Dpos Dneg) :
    LinearMap.index hD.toComplexLinearMapPos + LinearMap.index hD.toComplexLinearMapNeg = 0 ∧
      LinearMap.index hD.toComplexLinearMapPos =
        (Module.finrank ℂ (LinearMap.ker hD.toComplexLinearMapPos) : ℤ) -
          (Module.finrank ℂ (LinearMap.ker hD.toComplexLinearMapNeg) : ℤ) := by
  have hD' := (isChiralSpinDiracPair_def o Dpos Dneg).mp hD
  let Q : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fpos, Spos⟯ Cₛ^∞⟮I; Fpos, Spos⟯ 2 :=
    ⟨Dneg.1 ∘ₗ Dpos.1, comp_mem_differentialOperators Dneg.2 Dpos.2⟩
  have hQ_ell : IsEllipticDifferentialOperator Q :=
    hD.isElliptic_neg.comp hD.isElliptic_pos
  have hE_pos : 0 < Module.finrank ℝ E := by
    have hc := o.card_eq
    simp only [Fintype.card_fin] at hc
    omega
  have hFp_pos : 0 < Module.finrank ℝ Fpos := by
    have hc : Module.finrank ℝ Fpos = 2 * Module.finrank ℂ Fpos := by
      have h := Module.finrank_mul_finrank ℝ ℂ Fpos
      rw [Complex.finrank_real_complex] at h
      exact h.symm
    rw [hc, hD'.2.2.2.1]
    positivity
  have hFn_pos : 0 < Module.finrank ℝ Fneg := by
    have hc : Module.finrank ℝ Fneg = 2 * Module.finrank ℂ Fneg := by
      have h := Module.finrank_mul_finrank ℝ ℂ Fneg
      rw [Complex.finrank_real_complex] at h
      exact h.symm
    rw [hc, hD'.2.2.2.2.1]
    positivity
  obtain ⟨A, ⟨FrmPos⟩, ⟨FrmNeg⟩⟩ :=
    exists_bundleFraming_pair (I := I) (M := M) (F := Fpos) (V := Spos) (G := Fneg) (W := Sneg)
  let Qstar := formalAdjoint FrmPos FrmPos Q
  have hsym_eq : ∀ (x : M) (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ),
      ∃ c : ℝ, bundlePrincipalSymbol I Fpos Spos Fpos Spos Q x hx ξ = c • LinearMap.id := by
    intro x hx ξ
    let v := (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm ξ
    have hv : InnerProductSpace.toDual ℝ (TangentSpace I x) v = ξ :=
      (InnerProductSpace.toDual ℝ (TangentSpace I x)).apply_symm_apply ξ
    refine ⟨-(‖v‖ ^ 2), ?_⟩
    rw [bundlePrincipalSymbol_comp, ← hv, ← tangentPrincipalSymbol_def,
      ← tangentPrincipalSymbol_def]
    have hcomp := (hD'.2.2.1 x).comp_self_left v
    ext ψ
    have hψ := LinearMap.congr_fun hcomp ψ
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.smul_apply,
      LinearMap.id_apply, neg_smul] at hψ ⊢
    exact neg_eq_iff_eq_neg.mp hψ
  have hloc_adj : ∀ (j : Fin A.card) {y : CoordinateSpace _}
      (hy : y ∈ Metric.ball 0 (42 / 10)) (ξ : CoordinateSpace _),
      localPrincipalReal FrmPos FrmPos Qstar j y ξ =
        localPrincipalReal FrmPos FrmPos Q j y ξ := fun j {y} hy ξ ↦ by
    set x := (A.chart j).symm y
    have hy5 : y ∈ Metric.ball (0 : CoordinateSpace _) 5 := Metric.ball_subset_ball (by norm_num) hy
    have hxs : x ∈ (A.chart j).source := (A.chart j).map_target (by rw [A.target_eq]; exact hy5)
    have hx : I.IsInteriorPoint x := BoundarylessManifold.isInteriorPoint (I := I) (x := x)
    obtain ⟨c, hc⟩ := hsym_eq x hx (mvfderiv I (coordPhase A j y ξ) x)
    let _ := FrmPos.isLinear j
    have hQloc : localPrincipalReal FrmPos FrmPos Q j y ξ =
        c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ Fpos))) := by
      ext1 u
      rw [localPrincipalReal_eq_bundlePrincipalSymbol FrmPos FrmPos Q j hy hx ξ u]
      have hsym_u : bundlePrincipalSymbol I Fpos Spos Fpos Spos Q x hx
            (mvfderiv I (coordPhase A j y ξ) x)
            ((FrmPos.triv j).symm x (FrmPos.fiberEquiv.symm u)) =
          c • ((FrmPos.triv j).symm x (FrmPos.fiberEquiv.symm u)) := by
        rw [hc, LinearMap.smul_apply, LinearMap.id_apply]
      rw [hsym_u]
      have hbase := FrmPos.source_subset_baseSet j hxs
      have htriv :
          ((FrmPos.triv j) ⟨x, c • ((FrmPos.triv j).symm x (FrmPos.fiberEquiv.symm u))⟩).2 =
            c • FrmPos.fiberEquiv.symm u := by
        change (FrmPos.triv j).linearEquivAt ℝ x hbase
          (c • ((FrmPos.triv j).linearEquivAt ℝ x hbase).symm (FrmPos.fiberEquiv.symm u)) = _
        rw [map_smul, LinearEquiv.apply_symm_apply]
      change FrmPos.fiberEquiv ((FrmPos.triv j)
        ⟨x, c • ((FrmPos.triv j).symm x (FrmPos.fiberEquiv.symm u))⟩).2 = _
      rw [htriv, map_smul, FrmPos.fiberEquiv.apply_symm_apply, smul_apply,
        ContinuousLinearMap.id_apply]
    have hadj_c : ContinuousLinearMap.adjoint
        (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ Fpos)))) =
        c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ Fpos))) := by
      ext1 v
      refine ext_inner_left ℝ fun u ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_right]
      simp [real_inner_smul_left, real_inner_smul_right]
    rw [localPrincipalReal_formalAdjoint FrmPos FrmPos Q j hy ξ, hQloc]
    simp only [neg_one_sq, one_smul]
    rw [hadj_c]
    ext1 u
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul]
    have hcomp_id := ContinuousLinearMap.ext_iff.mp (FrmPos.gramMatrixInv_comp_self j hy5) u
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hcomp_id
    rw [hcomp_id]
  have hseg : ∀ t : unitInterval,
      IsEllipticDifferentialOperator ((1 - (t : ℝ)) • Q + (t : ℝ) • Qstar) := fun t ↦ by
    rw [isEllipticDifferentialOperator_iff]
    intro x hx ξ hξ
    have hbd : bundlePrincipalSymbol I Fpos Spos Fpos Spos
        ((1 - (t : ℝ)) • Q + (t : ℝ) • Qstar) x hx ξ =
        bundlePrincipalSymbol I Fpos Spos Fpos Spos Q x hx ξ := by
      obtain ⟨j, hxs, hy1⟩ := A.cover_ball_one x
      set y := A.chart j x
      have hy : y ∈ Metric.ball (0 : CoordinateSpace _) (42 / 10) :=
        Metric.ball_subset_ball (by norm_num) hy1
      have hxchart : (A.chart j).symm y = x := (A.chart j).left_inv hxs
      have hQstar_bd : bundlePrincipalSymbol I Fpos Spos Fpos Spos Qstar x hx ξ =
          bundlePrincipalSymbol I Fpos Spos Fpos Spos Q x hx ξ := by
        obtain ⟨u, hu⟩ := mvfderiv_coordPhase_surjective A j x hxs hy ξ
        rw [← hu]
        exact bundlePrincipalSymbol_eq_of_localPrincipalReal_at FrmPos Qstar Q j hy x hxchart hxs
          hx u (hloc_adj j hy u)
      rw [bundlePrincipalSymbol_add_op, bundlePrincipalSymbol_smul_op,
        bundlePrincipalSymbol_smul_op, hQstar_bd, ← add_smul, sub_add_cancel, one_smul]
    rw [hbd]
    exact (isEllipticDifferentialOperator_iff Q).1 hQ_ell x hx ξ hξ
  have hidxQ : LinearMap.index Q.1 = LinearMap.index Qstar.1 :=
    index_eq_of_elliptic_segment FrmPos FrmPos (by decide) hseg
  have hidxQ_neg : LinearMap.index Qstar.1 = -LinearMap.index Q.1 :=
    index_formalAdjoint_eq_neg FrmPos FrmPos (by decide) hQ_ell
  have hQ0 : LinearMap.index Q.1 = 0 := by omega
  have hkerPos : FiniteDimensional ℝ (LinearMap.ker Dpos.1) :=
    finiteDimensional_ker_of_complexify Dpos.1
      (finiteDimensional_ker_complexify FrmPos FrmNeg (by decide) hD.isElliptic_pos)
  have hcokerPos : FiniteDimensional ℝ (Cₛ^∞⟮I; Fneg, Sneg⟯ ⧸ LinearMap.range Dpos.1) :=
    finiteDimensional_coker_of_complexify Dpos.1
      (finiteDimensional_coker_complexify FrmPos FrmNeg (by decide) hD.isElliptic_pos)
  have hkerNeg : FiniteDimensional ℝ (LinearMap.ker Dneg.1) :=
    finiteDimensional_ker_of_complexify Dneg.1
      (finiteDimensional_ker_complexify FrmNeg FrmPos (by decide) hD.isElliptic_neg)
  have hcokerNeg : FiniteDimensional ℝ (Cₛ^∞⟮I; Fpos, Spos⟯ ⧸ LinearMap.range Dneg.1) :=
    finiteDimensional_coker_of_complexify Dneg.1
      (finiteDimensional_coker_complexify FrmNeg FrmPos (by decide) hD.isElliptic_neg)
  have hR_sum : LinearMap.index Dneg.1 + LinearMap.index Dpos.1 = 0 := by
    rw [← LinearMap.index_comp Dneg.1 Dpos.1]
    exact hQ0
  have hpos_sc : (hD.toComplexLinearMapPos.restrictScalars ℝ).index =
      2 * LinearMap.index hD.toComplexLinearMapPos := by
    rw [LinearMap.index_restrictScalars ℝ, Complex.finrank_real_complex]
    norm_num
  have hneg_sc : (hD.toComplexLinearMapNeg.restrictScalars ℝ).index =
      2 * LinearMap.index hD.toComplexLinearMapNeg := by
    rw [LinearMap.index_restrictScalars ℝ, Complex.finrank_real_complex]
    norm_num
  have hpos_eq : (hD.toComplexLinearMapPos.restrictScalars ℝ) = Dpos.1 :=
    LinearMap.ext fun ψ ↦ hD.toComplexLinearMapPos_def ψ
  have hneg_eq : (hD.toComplexLinearMapNeg.restrictScalars ℝ) = Dneg.1 :=
    LinearMap.ext fun φ ↦ hD.toComplexLinearMapNeg_def φ
  have hC_sum : LinearMap.index hD.toComplexLinearMapPos +
      LinearMap.index hD.toComplexLinearMapNeg = 0 := by
    rw [hpos_eq] at hpos_sc
    rw [hneg_eq] at hneg_sc
    omega
  refine ⟨hC_sum, ?_⟩
  have hfinPos : FiniteDimensional ℂ (LinearMap.ker hD.toComplexLinearMapPos) ∧
      FiniteDimensional ℂ
        (Cₛ^∞⟮I; Fneg, Sneg⟯ ⧸ LinearMap.range hD.toComplexLinearMapPos) :=
    finiteDimensional_complex_of_restrictScalars_eq hD.toComplexLinearMapPos Dpos.1 hpos_eq
      hkerPos hcokerPos
  have hfinNeg : FiniteDimensional ℂ (LinearMap.ker hD.toComplexLinearMapNeg) ∧
      FiniteDimensional ℂ
        (Cₛ^∞⟮I; Fpos, Spos⟯ ⧸ LinearMap.range hD.toComplexLinearMapNeg) :=
    finiteDimensional_complex_of_restrictScalars_eq hD.toComplexLinearMapNeg Dneg.1 hneg_eq
      hkerNeg hcokerNeg
  refine index_complex_adjoint_pair hD.toComplexLinearMapPos hD.toComplexLinearMapNeg
    hfinPos hfinNeg hC_sum ?_ ?_
  · rw [Submodule.eq_bot_iff]
    rintro ψ ⟨hψ_ker, φ, hφ⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker] at hψ_ker
    have hψ_ker' : ψ ∈ LinearMap.ker Dpos.1 := by
      rw [LinearMap.mem_ker, ← hD.toComplexLinearMapPos_def]
      exact hψ_ker
    have hcont_norm : Continuous (fun x ↦ ‖ψ x‖) :=
      ((hasLichnerowiczEnergyBound_def ψ).mp (hD'.2.2.2.2.2.2.2.1 ψ hψ_ker')).1
    have hadj := hD'.2.2.2.2.2.2.1 ψ φ
    have hz : ∀ x : M, (0 : Cₛ^∞⟮I; Fneg, Sneg⟯) x = 0 := fun _ ↦ rfl
    rw [← hD.toComplexLinearMapPos_def, ← hD.toComplexLinearMapNeg_def, hφ, hψ_ker] at hadj
    simp only [hz, inner_zero_left, integral_zero] at hadj
    have heq_in : (fun x : M ↦ ⟪ψ x, ψ x⟫_ℂ) = fun x ↦ ((‖ψ x‖ ^ 2 : ℝ) : ℂ) :=
      funext fun x ↦ by simp [inner_self_eq_norm_sq_to_K]
    have hre : ∫ x, ‖ψ x‖ ^ 2 ∂riemannianVolume I M = 0 := by
      have _ : IsFiniteMeasure (riemannianVolume I M) := ⟨isCompact_univ.measure_lt_top⟩
      have hcont_in : Continuous (fun x ↦ ⟪ψ x, ψ x⟫_ℂ) := by
        rw [heq_in]
        exact Complex.continuous_ofReal.comp (hcont_norm.pow 2)
      have hint : Integrable (fun x ↦ ⟪ψ x, ψ x⟫_ℂ) (riemannianVolume I M) :=
        hcont_in.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hre_eq : (fun x : M ↦ ‖ψ x‖ ^ 2) = fun x ↦ Complex.reCLM ⟪ψ x, ψ x⟫_ℂ :=
        funext fun x ↦ by rw [congrFun heq_in x, Complex.reCLM_apply, Complex.ofReal_re]
      rw [hre_eq, Complex.reCLM.integral_comp_comm hint, hadj.symm, map_zero]
    have hpt := forall_eq_zero_of_integral_nonneg_le_zero (fun x ↦ ‖ψ x‖ ^ 2)
      (hcont_norm.pow 2) (fun x ↦ sq_nonneg _) hre.le
    ext x
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hpt x))
  · rw [Submodule.eq_bot_iff]
    rintro φ ⟨hφ_ker, ψ, hψ⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker] at hφ_ker
    have hφ_ker' : φ ∈ LinearMap.ker Dneg.1 := by
      rw [LinearMap.mem_ker, ← hD.toComplexLinearMapNeg_def]
      exact hφ_ker
    have hcont_norm : Continuous (fun x ↦ ‖φ x‖) :=
      ((hasLichnerowiczEnergyBound_def φ).mp (hD'.2.2.2.2.2.2.2.2.1 φ hφ_ker')).1
    have hadj := hD'.2.2.2.2.2.2.1 ψ φ
    have hz : ∀ x : M, (0 : Cₛ^∞⟮I; Fpos, Spos⟯) x = 0 := fun _ ↦ rfl
    rw [← hD.toComplexLinearMapPos_def, ← hD.toComplexLinearMapNeg_def, hψ, hφ_ker] at hadj
    simp only [hz, inner_zero_right, integral_zero] at hadj
    have heq_in : (fun x : M ↦ ⟪φ x, φ x⟫_ℂ) = fun x ↦ ((‖φ x‖ ^ 2 : ℝ) : ℂ) :=
      funext fun x ↦ by simp [inner_self_eq_norm_sq_to_K]
    have hre : ∫ x, ‖φ x‖ ^ 2 ∂riemannianVolume I M = 0 := by
      have _ : IsFiniteMeasure (riemannianVolume I M) := ⟨isCompact_univ.measure_lt_top⟩
      have hcont_in : Continuous (fun x ↦ ⟪φ x, φ x⟫_ℂ) := by
        rw [heq_in]
        exact Complex.continuous_ofReal.comp (hcont_norm.pow 2)
      have hint : Integrable (fun x ↦ ⟪φ x, φ x⟫_ℂ) (riemannianVolume I M) :=
        hcont_in.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hre_eq : (fun x : M ↦ ‖φ x‖ ^ 2) = fun x ↦ Complex.reCLM ⟪φ x, φ x⟫_ℂ :=
        funext fun x ↦ by rw [congrFun heq_in x, Complex.reCLM_apply, Complex.ofReal_re]
      rw [hre_eq, Complex.reCLM.integral_comp_comm hint, hadj, map_zero]
    have hpt := forall_eq_zero_of_integral_nonneg_le_zero (fun x ↦ ‖φ x‖ ^ 2)
      (hcont_norm.pow 2) (fun x ↦ sq_nonneg _) hre.le
    ext x
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hpt x))

theorem chiralSpinDirac_index_eq_geomDirac [I.Boundaryless]
    {Dpos : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fpos, Spos⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ 1}
    {Dneg : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ Cₛ^∞⟮I; Fpos, Spos⟯ 1}
    (hD : IsChiralSpinDiracPair o Dpos Dneg)
    (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P) :
    ((Module.finrank ℂ (LinearMap.ker hD.toComplexLinearMapPos) : ℤ) -
      (Module.finrank ℂ (LinearMap.ker hD.toComplexLinearMapNeg) : ℤ)) =
      ((Module.finrank ℂ (LinearMap.ker (geomDiracPosCLinear P S)) : ℤ) -
        (Module.finrank ℂ (LinearMap.ker (geomDiracNegCLinear P S)) : ℤ)) := by
  have hD' := (isChiralSpinDiracPair_def o Dpos Dneg).mp hD
  have hE_pos : 0 < Module.finrank ℝ E := by
    have hc := o.card_eq
    simp only [Fintype.card_fin] at hc
    omega
  have hFp_pos : 0 < Module.finrank ℝ Fpos := by
    have hc : Module.finrank ℝ Fpos = 2 * Module.finrank ℂ Fpos := by
      have h := Module.finrank_mul_finrank ℝ ℂ Fpos
      rw [Complex.finrank_real_complex] at h
      exact h.symm
    rw [hc, hD'.2.2.2.1]
    positivity
  have hFn_pos : 0 < Module.finrank ℝ Fneg := by
    have hc : Module.finrank ℝ Fneg = 2 * Module.finrank ℂ Fneg := by
      have h := Module.finrank_mul_finrank ℝ ℂ Fneg
      rw [Complex.finrank_real_complex] at h
      exact h.symm
    rw [hc, hD'.2.2.2.2.1]
    positivity
  obtain ⟨A, ⟨FrmPos⟩, ⟨FrmNeg⟩⟩ :=
    exists_bundleFraming_pair (I := I) (M := M) (F := Fpos) (V := Spos) (G := Fneg) (W := Sneg)
  have hsegPos : ∀ t : unitInterval,
      IsEllipticDifferentialOperator
        ((1 - (t : ℝ)) • Dpos + (t : ℝ) • geomDiracPos P S) := fun t ↦ by
    rw [isEllipticDifferentialOperator_iff]
    intro x hx ξ hξ
    let v := (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm ξ
    have hv : InnerProductSpace.toDual ℝ (TangentSpace I x) v = ξ :=
      (InnerProductSpace.toDual ℝ (TangentSpace I x)).apply_symm_apply ξ
    have hgeom : bundlePrincipalSymbol I Fpos Spos Fneg Sneg (geomDiracPos P S) x hx ξ =
        bundlePrincipalSymbol I Fpos Spos Fneg Sneg Dpos x hx ξ := by
      rw [← hv, ← tangentPrincipalSymbol_def, ← tangentPrincipalSymbol_def]
      exact tangentPrincipalSymbol_geomDiracPos P S x hx v
    rw [bundlePrincipalSymbol_add_op, bundlePrincipalSymbol_smul_op,
      bundlePrincipalSymbol_smul_op, hgeom, ← add_smul, sub_add_cancel, one_smul]
    exact (isEllipticDifferentialOperator_iff Dpos).1 hD.isElliptic_pos x hx ξ hξ
  have hsegNeg : ∀ t : unitInterval,
      IsEllipticDifferentialOperator
        ((1 - (t : ℝ)) • Dneg + (t : ℝ) • geomDiracNeg P S) := fun t ↦ by
    rw [isEllipticDifferentialOperator_iff]
    intro x hx ξ hξ
    let v := (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm ξ
    have hv : InnerProductSpace.toDual ℝ (TangentSpace I x) v = ξ :=
      (InnerProductSpace.toDual ℝ (TangentSpace I x)).apply_symm_apply ξ
    have hgeom : bundlePrincipalSymbol I Fneg Sneg Fpos Spos (geomDiracNeg P S) x hx ξ =
        bundlePrincipalSymbol I Fneg Sneg Fpos Spos Dneg x hx ξ := by
      rw [← hv, ← tangentPrincipalSymbol_def, ← tangentPrincipalSymbol_def]
      exact tangentPrincipalSymbol_geomDiracNeg P S x hx v
    rw [bundlePrincipalSymbol_add_op, bundlePrincipalSymbol_smul_op,
      bundlePrincipalSymbol_smul_op, hgeom, ← add_smul, sub_add_cancel, one_smul]
    exact (isEllipticDifferentialOperator_iff Dneg).1 hD.isElliptic_neg x hx ξ hξ
  have hidxPos_R := index_eq_of_elliptic_segment FrmPos FrmNeg (by decide) hsegPos
  have hidxNeg_R := index_eq_of_elliptic_segment FrmNeg FrmPos (by decide) hsegNeg
  have hD_idx := chiralSpinDiracPair_index_eq_index hD
  have hpos_sc1 : (hD.toComplexLinearMapPos.restrictScalars ℝ).index =
      2 * LinearMap.index hD.toComplexLinearMapPos := by
    rw [LinearMap.index_restrictScalars ℝ, Complex.finrank_real_complex]
    norm_num
  have hpos_sc2 : ((geomDiracPosCLinear P S).restrictScalars ℝ).index =
      2 * LinearMap.index (geomDiracPosCLinear P S) := by
    rw [LinearMap.index_restrictScalars ℝ, Complex.finrank_real_complex]
    norm_num
  have hneg_sc1 : (hD.toComplexLinearMapNeg.restrictScalars ℝ).index =
      2 * LinearMap.index hD.toComplexLinearMapNeg := by
    rw [LinearMap.index_restrictScalars ℝ, Complex.finrank_real_complex]
    norm_num
  have hneg_sc2 : ((geomDiracNegCLinear P S).restrictScalars ℝ).index =
      2 * LinearMap.index (geomDiracNegCLinear P S) := by
    rw [LinearMap.index_restrictScalars ℝ, Complex.finrank_real_complex]
    norm_num
  have hC_pos : LinearMap.index hD.toComplexLinearMapPos =
      LinearMap.index (geomDiracPosCLinear P S) := by
    have he1 : (hD.toComplexLinearMapPos.restrictScalars ℝ) = Dpos.1 :=
      LinearMap.ext fun ψ ↦ hD.toComplexLinearMapPos_def ψ
    have he2 : ((geomDiracPosCLinear P S).restrictScalars ℝ) = (geomDiracPos P S).1 := rfl
    rw [he1] at hpos_sc1
    rw [he2] at hpos_sc2
    omega
  have hC_neg : LinearMap.index hD.toComplexLinearMapNeg =
      LinearMap.index (geomDiracNegCLinear P S) := by
    have he1 : (hD.toComplexLinearMapNeg.restrictScalars ℝ) = Dneg.1 :=
      LinearMap.ext fun φ ↦ hD.toComplexLinearMapNeg_def φ
    have he2 : ((geomDiracNegCLinear P S).restrictScalars ℝ) = (geomDiracNeg P S).1 := rfl
    rw [he1] at hneg_sc1
    rw [he2] at hneg_sc2
    omega
  have hG_sum : LinearMap.index (geomDiracPosCLinear P S) +
      LinearMap.index (geomDiracNegCLinear P S) = 0 := by
    rw [← hC_pos, ← hC_neg]
    exact hD_idx.1
  have hfinPos : FiniteDimensional ℂ (LinearMap.ker (geomDiracPosCLinear P S)) ∧
      FiniteDimensional ℂ
        (Cₛ^∞⟮I; Fneg, Sneg⟯ ⧸ LinearMap.range (geomDiracPosCLinear P S)) :=
    finiteDimensional_complex_of_restrictScalars_eq (geomDiracPosCLinear P S)
      (geomDiracPos P S).1 rfl
      (finiteDimensional_ker_of_complexify (geomDiracPos P S).1
        (finiteDimensional_ker_complexify FrmPos FrmNeg (by decide)
          (isElliptic_geomDiracPos P S)))
      (finiteDimensional_coker_of_complexify (geomDiracPos P S).1
        (finiteDimensional_coker_complexify FrmPos FrmNeg (by decide)
          (isElliptic_geomDiracPos P S)))
  have hfinNeg : FiniteDimensional ℂ (LinearMap.ker (geomDiracNegCLinear P S)) ∧
      FiniteDimensional ℂ
        (Cₛ^∞⟮I; Fpos, Spos⟯ ⧸ LinearMap.range (geomDiracNegCLinear P S)) :=
    finiteDimensional_complex_of_restrictScalars_eq (geomDiracNegCLinear P S)
      (geomDiracNeg P S).1 rfl
      (finiteDimensional_ker_of_complexify (geomDiracNeg P S).1
        (finiteDimensional_ker_complexify FrmNeg FrmPos (by decide)
          (isElliptic_geomDiracNeg P S)))
      (finiteDimensional_coker_of_complexify (geomDiracNeg P S).1
        (finiteDimensional_coker_complexify FrmNeg FrmPos (by decide)
          (isElliptic_geomDiracNeg P S)))
  have hG_idx := index_complex_adjoint_pair (geomDiracPosCLinear P S) (geomDiracNegCLinear P S)
    hfinPos hfinNeg hG_sum
    (by
      rw [Submodule.eq_bot_iff]
      rintro ψ ⟨hψ_ker, φ, hφ⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker] at hψ_ker
      have hadj := integral_hermNeg_geomDiracPos_eq_hermPos_geomDiracNeg P S ψ φ
      change ∫ x, spinHermNeg P x ((geomDiracPosCLinear P S) ψ x) (φ x) ∂riemannianVolume I M =
          ∫ x, spinHermPos P x (ψ x) ((geomDiracNegCLinear P S) φ x) ∂riemannianVolume I M at hadj
      have hz : ∀ x : M, (0 : Cₛ^∞⟮I; Fneg, Sneg⟯) x = 0 := fun _ ↦ rfl
      rw [hφ, hψ_ker] at hadj
      simp only [hz] at hadj
      have h0 : ∫ x, spinHermPos P x (ψ x) (ψ x) ∂riemannianVolume I M = 0 := by
        simpa [spinHermNeg_def] using hadj.symm
      have hcd_re : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x ↦ P.metricPos.inner x (ψ x) (ψ x)) :=
        fun x ↦ by
          have hev := ((P.metricPos.contMDiff x).clm_bundle_apply
            (ψ.contMDiff x)).clm_bundle_apply (ψ.contMDiff x)
          simpa only [contMDiffAt_section_iff, Bundle.Trivial.fiberBundle_trivializationAt',
            Bundle.Trivial.trivialization_apply] using hev
      have hre : ∫ x, P.metricPos.inner x (ψ x) (ψ x) ∂riemannianVolume I M = 0 := by
        have _ : IsFiniteMeasure (riemannianVolume I M) := ⟨isCompact_univ.measure_lt_top⟩
        have hint : Integrable (fun x ↦ spinHermPos P x (ψ x) (ψ x)) (riemannianVolume I M) := by
          have hcd : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x ↦ spinHermPos P x (ψ x) (ψ x)) := fun x ↦ by
            have h2 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
                (fun y ↦ P.metricPos.inner y (Complex.I • ψ y) (ψ y)) x := by
              have hev := ((P.metricPos.contMDiff x).clm_bundle_apply
                ((contMDiffAt_const (c := Complex.I)).smul_totalSpace
                  (ψ.contMDiff x))).clm_bundle_apply (ψ.contMDiff x)
              simpa only [contMDiffAt_section_iff, Bundle.Trivial.fiberBundle_trivializationAt',
                Bundle.Trivial.trivialization_apply] using hev
            exact (Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp x (hcd_re x)).add
              ((ContinuousLinearMap.lsmul ℝ ℂ Complex.I).contDiff.contMDiff.contMDiffAt.comp x
                (Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp x h2))
          exact hcd.continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hre_eq : (fun x ↦ P.metricPos.inner x (ψ x) (ψ x)) =
            fun x ↦ Complex.reCLM (spinHermPos P x (ψ x) (ψ x)) := funext fun x ↦ by
          simp [spinHermPos_def]
        rw [hre_eq, Complex.reCLM.integral_comp_comm hint, h0, map_zero]
      have hnn : ∀ x : M, 0 ≤ P.metricPos.inner x (ψ x) (ψ x) := fun x ↦ by
        by_cases hs : ψ x = 0
        · simp [hs]
        · exact (P.metricPos.pos x (ψ x) hs).le
      have hpt := forall_eq_zero_of_integral_nonneg_le_zero
        (fun x ↦ P.metricPos.inner x (ψ x) (ψ x)) hcd_re.continuous hnn hre.le
      ext x
      by_contra hx
      exact (P.metricPos.pos x (ψ x) hx).ne' (hpt x))
    (by
      rw [Submodule.eq_bot_iff]
      rintro φ ⟨hφ_ker, ψ, hψ⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker] at hφ_ker
      have hadj := integral_hermNeg_geomDiracPos_eq_hermPos_geomDiracNeg P S ψ φ
      change ∫ x, spinHermNeg P x ((geomDiracPosCLinear P S) ψ x) (φ x) ∂riemannianVolume I M =
          ∫ x, spinHermPos P x (ψ x) ((geomDiracNegCLinear P S) φ x) ∂riemannianVolume I M at hadj
      have hz : ∀ x : M, (0 : Cₛ^∞⟮I; Fpos, Spos⟯) x = 0 := fun _ ↦ rfl
      rw [hψ, hφ_ker] at hadj
      simp only [hz] at hadj
      have h0 : ∫ x, spinHermNeg P x (φ x) (φ x) ∂riemannianVolume I M = 0 := by
        simpa [spinHermPos_def] using hadj
      have hcd_re : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x ↦ P.metricNeg.inner x (φ x) (φ x)) :=
        fun x ↦ by
          have hev := ((P.metricNeg.contMDiff x).clm_bundle_apply
            (φ.contMDiff x)).clm_bundle_apply (φ.contMDiff x)
          simpa only [contMDiffAt_section_iff, Bundle.Trivial.fiberBundle_trivializationAt',
            Bundle.Trivial.trivialization_apply] using hev
      have hre : ∫ x, P.metricNeg.inner x (φ x) (φ x) ∂riemannianVolume I M = 0 := by
        have _ : IsFiniteMeasure (riemannianVolume I M) := ⟨isCompact_univ.measure_lt_top⟩
        have hint : Integrable (fun x ↦ spinHermNeg P x (φ x) (φ x)) (riemannianVolume I M) := by
          have hcd : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x ↦ spinHermNeg P x (φ x) (φ x)) := fun x ↦ by
            have h2 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
                (fun y ↦ P.metricNeg.inner y (Complex.I • φ y) (φ y)) x := by
              have hev := ((P.metricNeg.contMDiff x).clm_bundle_apply
                ((contMDiffAt_const (c := Complex.I)).smul_totalSpace
                  (φ.contMDiff x))).clm_bundle_apply (φ.contMDiff x)
              simpa only [contMDiffAt_section_iff, Bundle.Trivial.fiberBundle_trivializationAt',
                Bundle.Trivial.trivialization_apply] using hev
            exact (Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp x (hcd_re x)).add
              ((ContinuousLinearMap.lsmul ℝ ℂ Complex.I).contDiff.contMDiff.contMDiffAt.comp x
                (Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp x h2))
          exact hcd.continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hre_eq : (fun x ↦ P.metricNeg.inner x (φ x) (φ x)) =
            fun x ↦ Complex.reCLM (spinHermNeg P x (φ x) (φ x)) := funext fun x ↦ by
          simp [spinHermNeg_def]
        rw [hre_eq, Complex.reCLM.integral_comp_comm hint, h0, map_zero]
      have hnn : ∀ x : M, 0 ≤ P.metricNeg.inner x (φ x) (φ x) := fun x ↦ by
        by_cases hs : φ x = 0
        · simp [hs]
        · exact (P.metricNeg.pos x (φ x) hs).le
      have hpt := forall_eq_zero_of_integral_nonneg_le_zero
        (fun x ↦ P.metricNeg.inner x (φ x) (φ x)) hcd_re.continuous hnn hre.le
      ext x
      by_contra hx
      exact (P.metricNeg.pos x (φ x) hx).ne' (hpt x))
  rw [← hD_idx.2, hC_pos, hG_idx]

end ChiralDiracHomotopy

end IndexTheory
