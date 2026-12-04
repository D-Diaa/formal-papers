module

public import PaperLib.NumberTheory.UnitaryShimura.DoublingPullbackUnfolding.DoubledSpace
public import PaperLib.NumberTheory.UnitaryShimura.DoublingPullbackUnfolding.OrbitClassification
public import
  PaperLib.NumberTheory.UnitaryShimura.DoublingPullbackUnfolding.CuspidalOrbitalVanishing
public import PaperLib.NumberTheory.UnitaryShimura.DoublingPullbackUnfolding.LocalGlobalZeta

/-!
# Garrett--Piatetski-Shapiro--Rallis Doubling Unfolding on Unitary Groups

Top-level synthesis module unifying the four structural pillars of the doubling pullback method on
unitary groups over imaginary quadratic fields, following Garrett (1987), Piatetski-Shapiro and
Rallis (1987, Part A), J.-S. Li (1992), *J. Reine Angew. Math.* **428**, 177–217, and E. Lapid and
S. Rallis (2005), *Ann. of Math.* **161**, 895–947:

1. **Doubled Hermitian geometry and the Siegel parabolic** (`DoubledSpace`): split doubled space
   $H^{\square} = (V \times V, h \oplus (-h))$, diagonal polarizations $\Delta^{\pm}(V)$, diagonal
   parabolic intersection $(\mathrm{U}(H) \times \mathrm{U}(H)) \cap P(\Delta^+) =
   \mathrm{U}(H)^{\Delta}$, and skew-Hermitian parametrization of the Siegel unipotent radical.
2. **Double-coset orbit classification** (`OrbitClassification`): identification of self-orthogonal
   Lagrangians $L = L^{\perp} \le V \times V$ with double-coset strata indexed by `defectRank L`,
   unique open full-rank graph orbit (`r = 0`), and totally isotropic parabolic stabilization on
   boundary strata (`r ≥ 1`).
3. **Measure-theoretic cuspidal annihilation of boundary orbits** (`CuspidalVanishing`): Bochner
   Fubini–Tonelli vanishing of every positive-defect boundary orbital integral against cuspidal
   automorphic forms.
4. **Open-orbit convolution unfolding and arithmetic $L$-normalization** (`LocalGlobalZeta`):
   matrix-coefficient unfolding, Piatetski-Shapiro–Rallis eigenform factorization, Euler product
   tensorization, and strict positivity of the completed Siegel–Eisenstein normalizer
   `completedSiegelNormalizer D hD n s` at nonnegative half-integers including `s = 0`.

## Main declarations

* **Global pullback kernels, Eisenstein pairing, and orbit-wide cuspidality**
  (`\label{def:us-dpu-pullback-datum}`, `\label{def:us-dpu-eisenstein-pairing}`,
  `\label{def:us-dpu-cuspidal-across-orbits}`, `\label{lem:us-dpu-cuspidal-closure}`):
  `DoublingPullbackKernel`, `trivialDoublingPullbackKernel`, `openOnlyDoublingPullbackKernel`,
  `singleBoundaryDoublingPullbackKernel`, `constBoundaryDoublingPullbackKernel`,
  `pullbackEisensteinPairing`, `pullbackEisensteinPairing_eq_doublingOrbitalSum`,
  `IsCuspidalAcrossOrbits`, `isCuspidalAcrossOrbits_zero`, `isCuspidalAcrossOrbits_of_empty`,
  `isCuspidalAcrossOrbits_openOnly`, `isCuspidalAcrossOrbits_singleBoundary_fourier`,
  `IsCuspidalAcrossOrbits.add`, `IsCuspidalAcrossOrbits.smul`, `IsCuspidalAcrossOrbits.conj`.
* **Algebraic synthesis of `DoubledSpace` and `OrbitClassification`**
  (`\label{lem:us-dpu-doubled-bridge}`, `\label{thm:us-dpu-algebraic-dichotomy}`,
  `\label{prop:us-dpu-anisotropic-collapse}`):
  `doubledHermitian_form_eq_doubledSesqForm`, `doubledHermitian_orthoCompl_eq_doubledOrtho`,
  `diagSubspace_eq_graphSubspace_refl`, `map_doublingEmbed_eq_prodAct`,
  `isDoublingLagrangian_map_unitaryAut`, `doublingOrbit_open_or_positive_defect`,
  `anisotropic_doubling_all_open`.
* **Analytic pullback unfolding and global $L$-factorization**
  (`\label{thm:us-dpu-open-orbit-collapse}`, `\label{thm:us-dpu-global-factorization}`,
  `\label{cor:us-dpu-sadelic-euler}`):
  `boundaryOrbitalIntegral_eq_zero_of_cuspidalAcrossOrbits`,
  `pullbackEisensteinPairing_eq_openOrbit`, `pullbackEisensteinPairing_eq_openOrbit_of_integrable`,
  `globalDoublingUnfolding_factorization`, `globalDoublingUnfolding_sAdelic_euler`.
* **Concrete witness over $\mathbb{Q}(\sqrt{-3})$ and sharpness of cuspidality**
  (`\label{ex:us-dpu-quadneg3-witness}`, `\label{thm:us-dpu-noncuspidal-sharpness}`):
  `circleHalfShiftAct`, `quadNeg3CirclePullbackKernel`, `quadNeg3_doublingUnfolding_witness`,
  `exists_noncuspidal_pullback_boundary_defect`.
-/

@[expose] public section

open Complex MeasureTheory
open scoped ComplexConjugate ENNReal NNReal Real
open scoped UnitaryShimura.DoublingPullback.DoubledSpace
open scoped UnitaryShimura.DoublingPullback.OrbitClassification
open scoped UnitaryShimura.DoublingPullback.CuspidalVanishing
open scoped UnitaryShimura.DoublingPullback.LocalGlobalZeta

namespace UnitaryShimura.DoublingPullback

/-! ### 1. Global Doubling Pullback Kernels, Eisenstein Pairing, and Orbit-Wide Cuspidality -/

section PullbackKernels

/-- A **global doubling pullback kernel** over an automorphic quotient carrier `X`, a doubling
convolution group carrier `G`, a boundary double-coset index type `ι`, and unipotent radical
quotient spaces `radSpace : ι → Type*` (`\label{def:us-dpu-pullback-datum}`, synthesizing
`\label{def:us-cv-radical-invariant}` and `\label{def:us-lgz-doubling-conv-zeta}`).

Packages the open-orbit local-global section `Φ : G → ℂ`, the finite set `boundaryIndices` of
positive-defect (`1 ≤ r ≤ n`) double cosets in
$P(\Delta^+) \backslash \mathrm{U}(V^{\square}) / (\mathrm{U}(V) \times \mathrm{U}(-V))$, and the
left-radical-invariant boundary orbital kernels `boundaryKernel r : X × X → ℂ`. -/
structure DoublingPullbackKernel (X G ι : Type*) [MeasurableSpace X] [MeasurableSpace G]
    (radSpace : ι → Type*) [∀ r, MeasurableSpace (radSpace r)] where
  /-- Automorphic quotient measure $\mu_X$ on $X$. -/
  μX : Measure X
  /-- Doubling convolution measure $\mu_G$ on $G$. -/
  μG : Measure G
  /-- Right-translation action $\mathrm{rAct} : G \to X \to X$. -/
  rAct : G → X → X
  /-- Open-orbit local-global section $\Phi : G \to \mathbb{C}$. -/
  Φ : G → ℂ
  /-- Finite index set $S_{\mathrm{bdry}}$ of positive-defect boundary double cosets. -/
  boundaryIndices : Finset ι
  /-- Unipotent radical quotient measure $\mu_{U, r}$ on `radSpace r`. -/
  radMeasure : ∀ r, Measure (radSpace r)
  /-- Left unipotent translation action $\mathrm{radAct}_r : U_r \to X \to X$. -/
  radAct : ∀ r, radSpace r → X → X
  /-- Boundary orbital kernel $K_r : X \times X \to \mathbb{C}$ for each index $r$. -/
  boundaryKernel : ι → X × X → ℂ
  /-- Left unipotent radical invariance of $K_r$ for every active boundary index $r$. -/
  rad_invariant : ∀ r ∈ boundaryIndices,
    CuspidalVanishing.IsLeftRadicalInvariant (radAct r) (boundaryKernel r)

/-- Direct-head unconditional constructor: the trivial doubling pullback kernel with zero measures,
zero open-orbit section, and empty boundary index set (`\label{def:us-dpu-pullback-datum}`). -/
noncomputable def trivialDoublingPullbackKernel (X G ι : Type*)
    [MeasurableSpace X] [MeasurableSpace G]
    (radSpace : ι → Type*) [∀ r, MeasurableSpace (radSpace r)] :
    DoublingPullbackKernel X G ι radSpace where
  μX := 0
  μG := 0
  rAct := fun _ x ↦ x
  Φ := 0
  boundaryIndices := ∅
  radMeasure := fun _ ↦ 0
  radAct := fun _ _ x ↦ x
  boundaryKernel := fun _ _ ↦ 0
  rad_invariant := fun _ hr ↦ False.elim (Finset.notMem_empty _ hr)

/-- Direct-head unconditional constructor: an open-orbit-only doubling pullback kernel with
`boundaryIndices = ∅` (modeling anisotropic Hermitian spaces where all boundary double cosets
collapse algebraically, `\label{def:us-dpu-pullback-datum}`). -/
noncomputable def openOnlyDoublingPullbackKernel {X G : Type*} (ι : Type*)
    [MeasurableSpace X] [MeasurableSpace G]
    (radSpace : ι → Type*) [∀ r, MeasurableSpace (radSpace r)]
    (μX : Measure X) (μG : Measure G) (rAct : G → X → X) (Φ : G → ℂ) :
    DoublingPullbackKernel X G ι radSpace where
  μX := μX
  μG := μG
  rAct := rAct
  Φ := Φ
  boundaryIndices := ∅
  radMeasure := fun _ ↦ 0
  radAct := fun _ _ x ↦ x
  boundaryKernel := fun _ _ ↦ 0
  rad_invariant := fun _ hr ↦ False.elim (Finset.notMem_empty _ hr)

/-- Direct-head unconditional constructor: a doubling pullback kernel with a single positive-defect
boundary coset `{r₀}` and second-coordinate left-radical-invariant kernel `(x₁, x₂) ↦ g₂ x₂`
(`\label{def:us-dpu-pullback-datum}`, `\label{lem:us-cv-radical-producers}`). -/
noncomputable def singleBoundaryDoublingPullbackKernel {X G ι U : Type*}
    [MeasurableSpace X] [MeasurableSpace G] [MeasurableSpace U]
    (μX : Measure X) (μG : Measure G) (rAct : G → X → X) (Φ : G → ℂ)
    (r₀ : ι) (μU : Measure U) (uAct : U → X → X) (g₂ : X → ℂ) :
    DoublingPullbackKernel X G ι (fun _ ↦ U) where
  μX := μX
  μG := μG
  rAct := rAct
  Φ := Φ
  boundaryIndices := {r₀}
  radMeasure := fun _ ↦ μU
  radAct := fun _ ↦ uAct
  boundaryKernel := fun _ p ↦ g₂ p.2
  rad_invariant := fun _ _ ↦ CuspidalVanishing.isLeftRadicalInvariant_sndProj uAct g₂

/-- Direct-head unconditional constructor: a doubling pullback kernel with a single positive-defect
boundary coset `{r₀}` and constant left-radical-invariant kernel `_ ↦ c`
(`\label{def:us-dpu-pullback-datum}`). -/
noncomputable def constBoundaryDoublingPullbackKernel {X G ι U : Type*}
    [MeasurableSpace X] [MeasurableSpace G] [MeasurableSpace U]
    (μX : Measure X) (μG : Measure G) (rAct : G → X → X) (Φ : G → ℂ)
    (r₀ : ι) (μU : Measure U) (uAct : U → X → X) (c : ℂ) :
    DoublingPullbackKernel X G ι (fun _ ↦ U) where
  μX := μX
  μG := μG
  rAct := rAct
  Φ := Φ
  boundaryIndices := {r₀}
  radMeasure := fun _ ↦ μU
  radAct := fun _ ↦ uAct
  boundaryKernel := fun _ _ ↦ c
  rad_invariant := fun _ _ ↦ CuspidalVanishing.isLeftRadicalInvariant_const uAct c

@[scoped simp]
theorem trivialDoublingPullbackKernel_boundaryIndices (X G ι : Type*)
    [MeasurableSpace X] [MeasurableSpace G]
    (radSpace : ι → Type*) [∀ r, MeasurableSpace (radSpace r)] :
    (trivialDoublingPullbackKernel X G ι radSpace).boundaryIndices = ∅ := rfl

@[scoped simp]
theorem trivialDoublingPullbackKernel_Φ (X G ι : Type*)
    [MeasurableSpace X] [MeasurableSpace G]
    (radSpace : ι → Type*) [∀ r, MeasurableSpace (radSpace r)] :
    (trivialDoublingPullbackKernel X G ι radSpace).Φ = 0 := rfl

@[scoped simp]
theorem openOnlyDoublingPullbackKernel_boundaryIndices {X G : Type*} (ι : Type*)
    [MeasurableSpace X] [MeasurableSpace G]
    (radSpace : ι → Type*) [∀ r, MeasurableSpace (radSpace r)]
    (μX : Measure X) (μG : Measure G) (rAct : G → X → X) (Φ : G → ℂ) :
    (openOnlyDoublingPullbackKernel ι radSpace μX μG rAct Φ).boundaryIndices = ∅ := rfl

@[scoped simp]
theorem singleBoundaryDoublingPullbackKernel_boundaryIndices {X G ι U : Type*}
    [MeasurableSpace X] [MeasurableSpace G] [MeasurableSpace U]
    (μX : Measure X) (μG : Measure G) (rAct : G → X → X) (Φ : G → ℂ)
    (r₀ : ι) (μU : Measure U) (uAct : U → X → X) (g₂ : X → ℂ) :
    (singleBoundaryDoublingPullbackKernel μX μG rAct Φ r₀ μU uAct g₂).boundaryIndices = {r₀} :=
  rfl

@[scoped simp]
theorem constBoundaryDoublingPullbackKernel_boundaryIndices {X G ι U : Type*}
    [MeasurableSpace X] [MeasurableSpace G] [MeasurableSpace U]
    (μX : Measure X) (μG : Measure G) (rAct : G → X → X) (Φ : G → ℂ)
    (r₀ : ι) (μU : Measure U) (uAct : U → X → X) (c : ℂ) :
    (constBoundaryDoublingPullbackKernel μX μG rAct Φ r₀ μU uAct c).boundaryIndices = {r₀} :=
  rfl

/-- The **global pullback Eisenstein pairing** $\mathcal{Z}_{\mathrm{glob}}(\mathcal{P}, f_1, f_2)$,
defined as the sum of the open-orbit global doubling integral `LocalGlobalZeta.globalDoublingZeta`
and the finite sum over `P.boundaryIndices` of positive-defect `boundaryOrbitalIntegral` terms
(`\label{def:us-dpu-eisenstein-pairing}`, synthesizing `\label{def:us-lgz-petersson-matrix}` and
`\label{def:us-cv-orbital-sum}`). -/
noncomputable def pullbackEisensteinPairing
    {X G ι : Type*} [MeasurableSpace X] [MeasurableSpace G]
    {radSpace : ι → Type*} [∀ r, MeasurableSpace (radSpace r)]
    (P : DoublingPullbackKernel X G ι radSpace) (f₁ f₂ : X → ℂ) : ℂ :=
  LocalGlobalZeta.globalDoublingZeta P.μX P.μG P.rAct P.Φ f₁ f₂ +
    ∑ r ∈ P.boundaryIndices,
      CuspidalVanishing.boundaryOrbitalIntegral P.μX P.μX (P.boundaryKernel r) f₁ f₂

/-- Explicit unfolding formula for `pullbackEisensteinPairing`
(`\label{def:us-dpu-eisenstein-pairing}`). -/
theorem pullbackEisensteinPairing_def
    {X G ι : Type*} [MeasurableSpace X] [MeasurableSpace G]
    {radSpace : ι → Type*} [∀ r, MeasurableSpace (radSpace r)]
    (P : DoublingPullbackKernel X G ι radSpace) (f₁ f₂ : X → ℂ) :
    pullbackEisensteinPairing P f₁ f₂ =
      LocalGlobalZeta.globalDoublingZeta P.μX P.μG P.rAct P.Φ f₁ f₂ +
        ∑ r ∈ P.boundaryIndices,
          CuspidalVanishing.boundaryOrbitalIntegral P.μX P.μX (P.boundaryKernel r) f₁ f₂ :=
  rfl

/-- Left vanishing of `pullbackEisensteinPairing` when `f₁ = 0`
(`\label{def:us-dpu-eisenstein-pairing}`). -/
@[scoped simp]
theorem pullbackEisensteinPairing_zero_left
    {X G ι : Type*} [MeasurableSpace X] [MeasurableSpace G]
    {radSpace : ι → Type*} [∀ r, MeasurableSpace (radSpace r)]
    (P : DoublingPullbackKernel X G ι radSpace) (f₂ : X → ℂ) :
    pullbackEisensteinPairing P 0 f₂ = 0 := by
  rw [pullbackEisensteinPairing_def, LocalGlobalZeta.globalDoublingZeta_zero_left, zero_add]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  exact CuspidalVanishing.boundaryOrbitalIntegral_zero_left P.μX P.μX (P.boundaryKernel r) f₂

/-- Right vanishing of `pullbackEisensteinPairing` when `f₂ = 0`
(`\label{def:us-dpu-eisenstein-pairing}`). -/
@[scoped simp]
theorem pullbackEisensteinPairing_zero_right
    {X G ι : Type*} [MeasurableSpace X] [MeasurableSpace G]
    {radSpace : ι → Type*} [∀ r, MeasurableSpace (radSpace r)]
    (P : DoublingPullbackKernel X G ι radSpace) (f₁ : X → ℂ) :
    pullbackEisensteinPairing P f₁ 0 = 0 := by
  rw [pullbackEisensteinPairing_def, LocalGlobalZeta.globalDoublingZeta_zero_right, zero_add]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  exact CuspidalVanishing.boundaryOrbitalIntegral_zero_right P.μX P.μX (P.boundaryKernel r) f₁

/-- When `P.boundaryIndices = ∅`, `pullbackEisensteinPairing` equals `globalDoublingZeta`
unconditionally (`\label{def:us-dpu-eisenstein-pairing}`). -/
theorem pullbackEisensteinPairing_of_boundaryIndices_empty
    {X G ι : Type*} [MeasurableSpace X] [MeasurableSpace G]
    {radSpace : ι → Type*} [∀ r, MeasurableSpace (radSpace r)]
    (P : DoublingPullbackKernel X G ι radSpace)
    (hEmpty : P.boundaryIndices = ∅) (f₁ f₂ : X → ℂ) :
    pullbackEisensteinPairing P f₁ f₂ =
      LocalGlobalZeta.globalDoublingZeta P.μX P.μG P.rAct P.Φ f₁ f₂ := by
  rw [pullbackEisensteinPairing_def, hEmpty, Finset.sum_empty, add_zero]

/-- On `openOnlyDoublingPullbackKernel`, `pullbackEisensteinPairing` reduces directly to
`globalDoublingZeta` (`\label{def:us-dpu-eisenstein-pairing}`). -/
@[scoped simp]
theorem pullbackEisensteinPairing_openOnly {X G : Type*} (ι : Type*)
    [MeasurableSpace X] [MeasurableSpace G]
    (radSpace : ι → Type*) [∀ r, MeasurableSpace (radSpace r)]
    (μX : Measure X) (μG : Measure G) (rAct : G → X → X) (Φ : G → ℂ) (f₁ f₂ : X → ℂ) :
    pullbackEisensteinPairing (openOnlyDoublingPullbackKernel ι radSpace μX μG rAct Φ) f₁ f₂ =
      LocalGlobalZeta.globalDoublingZeta μX μG rAct Φ f₁ f₂ := by
  exact pullbackEisensteinPairing_of_boundaryIndices_empty _ rfl f₁ f₂

/-- On `trivialDoublingPullbackKernel`, `pullbackEisensteinPairing` vanishes identically
(`\label{def:us-dpu-eisenstein-pairing}`). -/
@[scoped simp]
theorem pullbackEisensteinPairing_trivial (X G ι : Type*)
    [MeasurableSpace X] [MeasurableSpace G]
    (radSpace : ι → Type*) [∀ r, MeasurableSpace (radSpace r)] (f₁ f₂ : X → ℂ) :
    pullbackEisensteinPairing (trivialDoublingPullbackKernel X G ι radSpace) f₁ f₂ = 0 := by
  rw [pullbackEisensteinPairing_of_boundaryIndices_empty _ rfl]
  exact LocalGlobalZeta.globalDoublingZeta_zero_section 0 0 (fun _ x ↦ x) f₁ f₂

/-- On `singleBoundaryDoublingPullbackKernel`, `pullbackEisensteinPairing` decomposes into
`globalDoublingZeta` plus a single boundary orbital integral
(`\label{def:us-dpu-eisenstein-pairing}`). -/
theorem pullbackEisensteinPairing_singleBoundary {X G ι U : Type*}
    [MeasurableSpace X] [MeasurableSpace G] [MeasurableSpace U]
    (μX : Measure X) (μG : Measure G) (rAct : G → X → X) (Φ : G → ℂ)
    (r₀ : ι) (μU : Measure U) (uAct : U → X → X) (g₂ : X → ℂ) (f₁ f₂ : X → ℂ) :
    pullbackEisensteinPairing
        (singleBoundaryDoublingPullbackKernel μX μG rAct Φ r₀ μU uAct g₂) f₁ f₂ =
      LocalGlobalZeta.globalDoublingZeta μX μG rAct Φ f₁ f₂ +
        CuspidalVanishing.boundaryOrbitalIntegral μX μX (fun p ↦ g₂ p.2) f₁ f₂ := by
  rw [pullbackEisensteinPairing_def, singleBoundaryDoublingPullbackKernel_boundaryIndices,
    Finset.sum_singleton]
  rfl

/-- Complex linearity of `pullbackEisensteinPairing` in the first automorphic slot
(`\label{def:us-dpu-eisenstein-pairing}`). -/
theorem pullbackEisensteinPairing_smul_left
    {X G ι : Type*} [MeasurableSpace X] [MeasurableSpace G]
    {radSpace : ι → Type*} [∀ r, MeasurableSpace (radSpace r)]
    (P : DoublingPullbackKernel X G ι radSpace) (c : ℂ) (f₁ f₂ : X → ℂ) :
    pullbackEisensteinPairing P (fun x ↦ c * f₁ x) f₂ =
      c * pullbackEisensteinPairing P f₁ f₂ := by
  rw [pullbackEisensteinPairing_def, pullbackEisensteinPairing_def, mul_add]
  congr 1
  · have hconv : LocalGlobalZeta.doublingConvOp P.μG P.rAct P.Φ (fun x ↦ c * f₁ x) =
        fun x ↦ c * LocalGlobalZeta.doublingConvOp P.μG P.rAct P.Φ f₁ x := by
      funext x
      exact LocalGlobalZeta.doublingConvOp_smul_form P.μG P.rAct P.Φ c f₁ x
    change LocalGlobalZeta.peterssonInner P.μX
        (LocalGlobalZeta.doublingConvOp P.μG P.rAct P.Φ (fun x ↦ c * f₁ x)) f₂ =
      c * LocalGlobalZeta.peterssonInner P.μX
        (LocalGlobalZeta.doublingConvOp P.μG P.rAct P.Φ f₁) f₂
    rw [hconv, LocalGlobalZeta.peterssonInner_smul_left]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [CuspidalVanishing.boundaryOrbitalIntegral_def,
      CuspidalVanishing.boundaryOrbitalIntegral_def]
    have hpt : (fun p : X × X ↦ P.boundaryKernel r p * (c * f₁ p.1) * conj (f₂ p.2)) =
        fun p : X × X ↦ c * (P.boundaryKernel r p * f₁ p.1 * conj (f₂ p.2)) := by
      funext p
      ring
    rw [hpt, integral_const_mul]

/-- Conjugate-linearity of `pullbackEisensteinPairing` in the second automorphic slot
(`\label{def:us-dpu-eisenstein-pairing}`, `\label{lem:us-lgz-petersson-hermitian}`). -/
theorem pullbackEisensteinPairing_smul_right
    {X G ι : Type*} [MeasurableSpace X] [MeasurableSpace G]
    {radSpace : ι → Type*} [∀ r, MeasurableSpace (radSpace r)]
    (P : DoublingPullbackKernel X G ι radSpace) (c : ℂ) (f₁ f₂ : X → ℂ) :
    pullbackEisensteinPairing P f₁ (fun x ↦ c * f₂ x) =
      conj c * pullbackEisensteinPairing P f₁ f₂ := by
  rw [pullbackEisensteinPairing_def, pullbackEisensteinPairing_def, mul_add]
  congr 1
  · exact LocalGlobalZeta.peterssonInner_smul_right P.μX c
      (LocalGlobalZeta.doublingConvOp P.μG P.rAct P.Φ f₁) f₂
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [CuspidalVanishing.boundaryOrbitalIntegral_def,
      CuspidalVanishing.boundaryOrbitalIntegral_def]
    have hpt : (fun p : X × X ↦ P.boundaryKernel r p * f₁ p.1 * conj (c * f₂ p.2)) =
        fun p : X × X ↦ conj c * (P.boundaryKernel r p * f₁ p.1 * conj (f₂ p.2)) := by
      funext p
      rw [map_mul]
      ring
    rw [hpt, integral_const_mul]

/-- Identification of `pullbackEisensteinPairing` with the product integral of
`CuspidalVanishing.doublingOrbitalSum` whenever an explicit open-orbit kernel `Kopen` realizes
`globalDoublingZeta` (`\label{def:us-dpu-eisenstein-pairing}`, `\label{def:us-cv-orbital-sum}`,
`\label{thm:us-cv-orbital-collapse}`). -/
theorem pullbackEisensteinPairing_eq_doublingOrbitalSum
    {X G ι : Type*} [MeasurableSpace X] [MeasurableSpace G]
    {radSpace : ι → Type*} [∀ r, MeasurableSpace (radSpace r)]
    (P : DoublingPullbackKernel X G ι radSpace)
    (Kopen : X × X → ℂ) (f₁ f₂ : X → ℂ)
    (hOpen : LocalGlobalZeta.globalDoublingZeta P.μX P.μG P.rAct P.Φ f₁ f₂ =
      CuspidalVanishing.boundaryOrbitalIntegral P.μX P.μX Kopen f₁ f₂)
    (hIntOpen : Integrable (CuspidalVanishing.orbitalPairingIntegrand Kopen f₁ f₂)
      (P.μX.prod P.μX))
    (hIntBdry : ∀ r ∈ P.boundaryIndices,
      Integrable (CuspidalVanishing.orbitalPairingIntegrand (P.boundaryKernel r) f₁ f₂)
        (P.μX.prod P.μX)) :
    pullbackEisensteinPairing P f₁ f₂ =
      CuspidalVanishing.boundaryOrbitalIntegral P.μX P.μX
        (CuspidalVanishing.doublingOrbitalSum P.boundaryIndices Kopen P.boundaryKernel) f₁ f₂ := by
  have hIntSum : Integrable
      (CuspidalVanishing.orbitalPairingIntegrand
        (fun p ↦ ∑ r ∈ P.boundaryIndices, P.boundaryKernel r p) f₁ f₂)
      (P.μX.prod P.μX) := by
    have hsum_eq : CuspidalVanishing.orbitalPairingIntegrand
          (fun p ↦ ∑ r ∈ P.boundaryIndices, P.boundaryKernel r p) f₁ f₂ =
        fun p ↦ ∑ r ∈ P.boundaryIndices,
          CuspidalVanishing.orbitalPairingIntegrand (P.boundaryKernel r) f₁ f₂ p := by
      funext p
      simp only [CuspidalVanishing.orbitalPairingIntegrand_apply]
      rw [Finset.sum_mul, Finset.sum_mul]
    rw [hsum_eq]
    exact integrable_finsetSum P.boundaryIndices hIntBdry
  have horb_eq : CuspidalVanishing.doublingOrbitalSum P.boundaryIndices Kopen P.boundaryKernel =
      fun p ↦ Kopen p + ∑ r ∈ P.boundaryIndices, P.boundaryKernel r p := by
    funext p
    exact CuspidalVanishing.doublingOrbitalSum_apply P.boundaryIndices Kopen P.boundaryKernel p
  rw [horb_eq, CuspidalVanishing.boundaryOrbitalIntegral_add_kernel P.μX P.μX hIntOpen hIntSum,
    CuspidalVanishing.boundaryOrbitalIntegral_finset_sum P.μX P.μX P.boundaryIndices
      P.boundaryKernel f₁ f₂ hIntBdry,
    pullbackEisensteinPairing_def, hOpen]

/-- **Orbit-wide cuspidality** of an automorphic function `f : X → ℂ` across all positive-defect
boundary parabolic unipotent radicals of a doubling pullback kernel `P`
(`\label{def:us-dpu-cuspidal-across-orbits}`, `\label{def:us-cv-constant-term}`). -/
def IsCuspidalAcrossOrbits
    {X G ι : Type*} [MeasurableSpace X] [MeasurableSpace G]
    {radSpace : ι → Type*} [∀ r, MeasurableSpace (radSpace r)]
    (P : DoublingPullbackKernel X G ι radSpace) (f : X → ℂ) : Prop :=
  ∀ r ∈ P.boundaryIndices,
    CuspidalVanishing.IsUnipotentCuspidal (P.radMeasure r) (P.radAct r) f

/-- Unfolding characterization of `IsCuspidalAcrossOrbits`
(`\label{def:us-dpu-cuspidal-across-orbits}`). -/
theorem isCuspidalAcrossOrbits_iff
    {X G ι : Type*} [MeasurableSpace X] [MeasurableSpace G]
    {radSpace : ι → Type*} [∀ r, MeasurableSpace (radSpace r)]
    (P : DoublingPullbackKernel X G ι radSpace) (f : X → ℂ) :
    IsCuspidalAcrossOrbits P f ↔
      ∀ r ∈ P.boundaryIndices, ∀ x : X,
        CuspidalVanishing.constantTerm (P.radMeasure r) (P.radAct r) f x = 0 :=
  Iff.rfl

/-- Extracting pointwise unipotent constant-term vanishing at a boundary index `r ∈ boundaryIndices`
(`\label{def:us-dpu-cuspidal-across-orbits}`). -/
theorem IsCuspidalAcrossOrbits.constantTerm_eq_zero
    {X G ι : Type*} [MeasurableSpace X] [MeasurableSpace G]
    {radSpace : ι → Type*} [∀ r, MeasurableSpace (radSpace r)]
    {P : DoublingPullbackKernel X G ι radSpace} {f : X → ℂ}
    (hf : IsCuspidalAcrossOrbits P f) {r : ι} (hr : r ∈ P.boundaryIndices) (x : X) :
    CuspidalVanishing.constantTerm (P.radMeasure r) (P.radAct r) f x = 0 :=
  hf r hr x

/-- Direct-head unconditional producer: `0 : X → ℂ` is cuspidal across all boundary orbits
(`\label{lem:us-dpu-cuspidal-closure}`). -/
theorem isCuspidalAcrossOrbits_zero
    {X G ι : Type*} [MeasurableSpace X] [MeasurableSpace G]
    {radSpace : ι → Type*} [∀ r, MeasurableSpace (radSpace r)]
    (P : DoublingPullbackKernel X G ι radSpace) :
    IsCuspidalAcrossOrbits P (0 : X → ℂ) :=
  fun r _ ↦ CuspidalVanishing.isUnipotentCuspidal_zero (P.radMeasure r) (P.radAct r)

/-- Direct-head unconditional producer: `fun _ ↦ 0` is cuspidal across all boundary orbits
(`\label{lem:us-dpu-cuspidal-closure}`). -/
theorem isCuspidalAcrossOrbits_fun_zero
    {X G ι : Type*} [MeasurableSpace X] [MeasurableSpace G]
    {radSpace : ι → Type*} [∀ r, MeasurableSpace (radSpace r)]
    (P : DoublingPullbackKernel X G ι radSpace) :
    IsCuspidalAcrossOrbits P (fun _ : X ↦ (0 : ℂ)) :=
  fun r _ ↦ CuspidalVanishing.isUnipotentCuspidal_fun_zero (P.radMeasure r) (P.radAct r)

/-- Direct-head unconditional producer: whenever `P.boundaryIndices = ∅` (as in the anisotropic
case), every automorphic function `f : X → ℂ` satisfies `IsCuspidalAcrossOrbits P f` vacuously
(`\label{lem:us-dpu-cuspidal-closure}`). -/
theorem isCuspidalAcrossOrbits_of_empty
    {X G ι : Type*} [MeasurableSpace X] [MeasurableSpace G]
    {radSpace : ι → Type*} [∀ r, MeasurableSpace (radSpace r)]
    (P : DoublingPullbackKernel X G ι radSpace) (hEmpty : P.boundaryIndices = ∅) (f : X → ℂ) :
    IsCuspidalAcrossOrbits P f := by
  intro r hr
  rw [hEmpty] at hr
  exact False.elim (Finset.notMem_empty r hr)

/-- Direct-head unconditional producer: every function `f : X → ℂ` is cuspidal across the boundary
orbits of `openOnlyDoublingPullbackKernel` (`\label{lem:us-dpu-cuspidal-closure}`). -/
theorem isCuspidalAcrossOrbits_openOnly {X G : Type*} (ι : Type*)
    [MeasurableSpace X] [MeasurableSpace G]
    (radSpace : ι → Type*) [∀ r, MeasurableSpace (radSpace r)]
    (μX : Measure X) (μG : Measure G) (rAct : G → X → X) (Φ : G → ℂ) (f : X → ℂ) :
    IsCuspidalAcrossOrbits (openOnlyDoublingPullbackKernel ι radSpace μX μG rAct Φ) f :=
  isCuspidalAcrossOrbits_of_empty _ rfl f

/-- Direct-head unconditional nontrivial continuous producer: every nonzero Fourier character
`fourier n` (`n ≠ 0`) on `AddCircle T` is cuspidal across the boundary radical of
`singleBoundaryDoublingPullbackKernel` (`\label{lem:us-dpu-cuspidal-closure}`). -/
theorem isCuspidalAcrossOrbits_singleBoundary_fourier {T : ℝ} [hT : Fact (0 < T)]
    {G ι : Type*} [MeasurableSpace G]
    (μX : Measure (AddCircle T)) (μG : Measure G)
    (rAct : G → AddCircle T → AddCircle T) (Φ : G → ℂ)
    (r₀ : ι) (g₂ : AddCircle T → ℂ) {n : ℤ} (hn : n ≠ 0) :
    IsCuspidalAcrossOrbits
      (singleBoundaryDoublingPullbackKernel μX μG rAct Φ r₀
        (@AddCircle.haarAddCircle T hT) (· + ·) g₂)
      (fun x : AddCircle T ↦ @fourier T n x) := by
  intro _ _
  exact CuspidalVanishing.isUnipotentCuspidal_fourier hn

/-- Direct-head unconditional concrete producer: `unitCircleFundamentalMode` is cuspidal across the
boundary radical of `constBoundaryDoublingPullbackKernel` on `UnitAddCircle`
(`\label{lem:us-dpu-cuspidal-closure}`). -/
theorem isCuspidalAcrossOrbits_constBoundary_unitCircleMode
    {G ι : Type*} [MeasurableSpace G]
    (μX : Measure UnitAddCircle) (μG : Measure G)
    (rAct : G → UnitAddCircle → UnitAddCircle) (Φ : G → ℂ)
    (r₀ : ι) (c : ℂ) :
    IsCuspidalAcrossOrbits
      (constBoundaryDoublingPullbackKernel μX μG rAct Φ r₀
        CuspidalVanishing.unitCircleHaar (· + ·) c)
      CuspidalVanishing.unitCircleFundamentalMode := by
  intro _ _
  exact CuspidalVanishing.isUnipotentCuspidal_unitCircleFundamentalMode

/-- Complex scalar-multiple closure of `IsCuspidalAcrossOrbits`
(`\label{lem:us-dpu-cuspidal-closure}`). -/
theorem IsCuspidalAcrossOrbits.smul
    {X G ι : Type*} [MeasurableSpace X] [MeasurableSpace G]
    {radSpace : ι → Type*} [∀ r, MeasurableSpace (radSpace r)]
    {P : DoublingPullbackKernel X G ι radSpace} {f : X → ℂ}
    (hf : IsCuspidalAcrossOrbits P f) (c : ℂ) :
    IsCuspidalAcrossOrbits P (c • f) :=
  fun r hr ↦ (hf r hr).smul c

/-- Negation closure of `IsCuspidalAcrossOrbits` (`\label{lem:us-dpu-cuspidal-closure}`). -/
theorem IsCuspidalAcrossOrbits.neg
    {X G ι : Type*} [MeasurableSpace X] [MeasurableSpace G]
    {radSpace : ι → Type*} [∀ r, MeasurableSpace (radSpace r)]
    {P : DoublingPullbackKernel X G ι radSpace} {f : X → ℂ}
    (hf : IsCuspidalAcrossOrbits P f) :
    IsCuspidalAcrossOrbits P (-f) :=
  fun r hr ↦ (hf r hr).neg

/-- Complex conjugation closure of `IsCuspidalAcrossOrbits`
(`\label{lem:us-dpu-cuspidal-closure}`). -/
theorem IsCuspidalAcrossOrbits.conj
    {X G ι : Type*} [MeasurableSpace X] [MeasurableSpace G]
    {radSpace : ι → Type*} [∀ r, MeasurableSpace (radSpace r)]
    {P : DoublingPullbackKernel X G ι radSpace} {f : X → ℂ}
    (hf : IsCuspidalAcrossOrbits P f) :
    IsCuspidalAcrossOrbits P (fun x ↦ conj (f x)) :=
  fun r hr ↦ (hf r hr).conj

/-- **Vector-space addition closure of orbit-wide cuspidal forms**
(`\label{lem:us-dpu-cuspidal-closure}`, `\label{lem:us-cv-constant-term-linear}`). -/
theorem IsCuspidalAcrossOrbits.add
    {X G ι : Type*} [MeasurableSpace X] [MeasurableSpace G]
    {radSpace : ι → Type*} [∀ r, MeasurableSpace (radSpace r)]
    {P : DoublingPullbackKernel X G ι radSpace} {f g : X → ℂ}
    (hf : IsCuspidalAcrossOrbits P f) (hg : IsCuspidalAcrossOrbits P g)
    (hf_int : ∀ r ∈ P.boundaryIndices, ∀ x : X,
      Integrable (fun u ↦ f (P.radAct r u x)) (P.radMeasure r))
    (hg_int : ∀ r ∈ P.boundaryIndices, ∀ x : X,
      Integrable (fun u ↦ g (P.radAct r u x)) (P.radMeasure r)) :
    IsCuspidalAcrossOrbits P (f + g) :=
  fun r hr ↦ (hf r hr).add (hg r hr) (hf_int r hr) (hg_int r hr)

/-- Subtraction closure of `IsCuspidalAcrossOrbits` (`\label{lem:us-dpu-cuspidal-closure}`). -/
theorem IsCuspidalAcrossOrbits.sub
    {X G ι : Type*} [MeasurableSpace X] [MeasurableSpace G]
    {radSpace : ι → Type*} [∀ r, MeasurableSpace (radSpace r)]
    {P : DoublingPullbackKernel X G ι radSpace} {f g : X → ℂ}
    (hf : IsCuspidalAcrossOrbits P f) (hg : IsCuspidalAcrossOrbits P g)
    (hf_int : ∀ r ∈ P.boundaryIndices, ∀ x : X,
      Integrable (fun u ↦ f (P.radAct r u x)) (P.radMeasure r))
    (hg_int : ∀ r ∈ P.boundaryIndices, ∀ x : X,
      Integrable (fun u ↦ g (P.radAct r u x)) (P.radMeasure r)) :
    IsCuspidalAcrossOrbits P (f - g) :=
  fun r hr ↦ (hf r hr).sub (hg r hr) (hf_int r hr) (hg_int r hr)

end PullbackKernels

/-! ### 2. Algebraic Synthesis Bridging `DoubledSpace` and `OrbitClassification` -/

section AlgebraicSynthesis

variable {K : Type*} [Field K] [Algebra ℚ K] {σ : K ≃ₐ[ℚ] K}
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Exact identification of `(DoubledSpace.doubledHermitian H).form` with
`OrbitClassification.doubledSesqForm H` (`\label{lem:us-dpu-doubled-bridge}`,
`\label{def:us-ds-doubled-hermitian}`, `\label{prop:us-ds-doubled-forms}`,
`\label{def:us-oc-doubled-lagrangian}`). -/
theorem doubledHermitian_form_eq_doubledSesqForm
    (H : HermitianSpace K σ V) (x y : V × V) :
    (DoubledSpace.doubledHermitian H).form x y =
      OrbitClassification.doubledSesqForm H x y := by
  rw [DoubledSpace.doubledHermitian_form, OrbitClassification.doubledSesqForm_apply]

/-- Exact identification of `(DoubledSpace.doubledHermitian H).orthoCompl L` with
`OrbitClassification.doubledOrtho H L` (`\label{lem:us-dpu-doubled-bridge}`,
`\label{def:us-oc-doubled-lagrangian}`). -/
theorem doubledHermitian_orthoCompl_eq_doubledOrtho
    (H : HermitianSpace K σ V) (L : Submodule K (V × V)) :
    (DoubledSpace.doubledHermitian H).orthoCompl L =
      OrbitClassification.doubledOrtho H L := by
  ext x
  rw [HermitianSpace.mem_orthoCompl_iff, OrbitClassification.mem_doubledOrtho_iff]
  simp only [doubledHermitian_form_eq_doubledSesqForm]

/-- `OrbitClassification.IsDoublingLagrangian H L` is equivalent to self-orthogonality
`(DoubledSpace.doubledHermitian H).orthoCompl L = L` (`\label{lem:us-dpu-doubled-bridge}`,
`\label{def:us-oc-doubled-lagrangian}`). -/
theorem isDoublingLagrangian_iff_doubledHermitian_orthoCompl
    (H : HermitianSpace K σ V) (L : Submodule K (V × V)) :
    OrbitClassification.IsDoublingLagrangian H L ↔
      (DoubledSpace.doubledHermitian H).orthoCompl L = L := by
  rw [OrbitClassification.isDoublingLagrangian_iff,
    ← doubledHermitian_orthoCompl_eq_doubledOrtho]

omit [Algebra ℚ K] in
/-- Identification of the diagonal polarization `DoubledSpace.diagSubspace K V` with
`OrbitClassification.graphSubspace (LinearEquiv.refl K V)`
(`\label{lem:us-dpu-doubled-bridge}`, `\label{def:us-ds-polarizations}`,
`\label{def:us-oc-graph-subspace}`). -/
theorem diagSubspace_eq_graphSubspace_refl :
    DoubledSpace.diagSubspace K V =
      OrbitClassification.graphSubspace (LinearEquiv.refl K V) := by
  ext x
  rw [DoubledSpace.mem_diagSubspace_iff, OrbitClassification.mem_graphSubspace_iff]
  exact eq_comm

omit [Algebra ℚ K] in
/-- Identification of the anti-diagonal polarization `DoubledSpace.antiDiagSubspace K V` with
`OrbitClassification.graphSubspace (LinearEquiv.neg K)`
(`\label{lem:us-dpu-doubled-bridge}`, `\label{def:us-ds-polarizations}`,
`\label{def:us-oc-graph-subspace}`). -/
theorem antiDiagSubspace_eq_graphSubspace_neg :
    DoubledSpace.antiDiagSubspace K V =
      OrbitClassification.graphSubspace (LinearEquiv.neg K) := by
  ext x
  rw [DoubledSpace.mem_antiDiagSubspace_iff, OrbitClassification.mem_graphSubspace_iff]
  rfl

/-- `DoubledSpace.diagSubspace K V` lies in `OrbitClassification.IsOpenDoublingOrbit H`
(`\label{lem:us-dpu-doubled-bridge}`, `\label{thm:us-ds-lagrangian-polarization}`,
`\label{prop:us-oc-graph-lagrangian-iff}`). -/
theorem isOpenDoublingOrbit_diagSubspace (H : HermitianSpace K σ V) :
    OrbitClassification.IsOpenDoublingOrbit H (DoubledSpace.diagSubspace K V) := by
  rw [diagSubspace_eq_graphSubspace_refl]
  exact OrbitClassification.isOpenDoublingOrbit_diag H

/-- `DoubledSpace.antiDiagSubspace K V` is a doubling Lagrangian in `OrbitClassification`
(`\label{lem:us-dpu-doubled-bridge}`, `\label{thm:us-ds-lagrangian-polarization}`). -/
theorem isDoublingLagrangian_antiDiagSubspace (H : HermitianSpace K σ V) :
    OrbitClassification.IsDoublingLagrangian H (DoubledSpace.antiDiagSubspace K V) := by
  rw [isDoublingLagrangian_iff_doubledHermitian_orthoCompl]
  exact DoubledSpace.orthoCompl_antiDiagSubspace H

/-- Subspace pushforward along `DoubledSpace.doublingEmbed H (g₁, g₂)` coincides with
`OrbitClassification.prodAct g₁.equiv g₂.equiv` (`\label{lem:us-dpu-doubled-bridge}`,
`\label{def:us-ds-unitary-aut}`, `\label{prop:us-ds-doubling-embed}`,
`\label{def:us-oc-prod-act-open-orbit}`, `\label{lem:us-oc-prod-act-invariance}`). -/
theorem map_doublingEmbed_eq_prodAct (H : HermitianSpace K σ V)
    (g₁ g₂ : DoubledSpace.UnitaryAut H) (L : Submodule K (V × V)) :
    Submodule.map (DoubledSpace.doublingEmbed H (g₁, g₂)).equiv.toLinearMap L =
      OrbitClassification.prodAct g₁.equiv g₂.equiv L := by
  ext x
  rw [Submodule.mem_map, OrbitClassification.mem_prodAct_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    change (g₁.equiv.symm (g₁ y.1), g₂.equiv.symm (g₂ y.2)) ∈ L
    rw [← g₁.coe_equiv, ← g₂.coe_equiv, g₁.equiv.symm_apply_apply, g₂.equiv.symm_apply_apply]
    exact hy
  · intro hx
    refine ⟨(g₁.equiv.symm x.1, g₂.equiv.symm x.2), hx, ?_⟩
    apply Prod.ext
    · exact g₁.equiv.apply_symm_apply x.1
    · exact g₂.equiv.apply_symm_apply x.2

/-- Membership in `DoubledSpace.siegelParabolic H` is equivalent to stabilizing the identity graph
Lagrangian `OrbitClassification.graphSubspace (LinearEquiv.refl K V)`
(`\label{lem:us-dpu-doubled-bridge}`, `\label{def:us-ds-siegel-parabolic}`). -/
theorem mem_siegelParabolic_iff_map_graphSubspace (H : HermitianSpace K σ V)
    {g : DoubledSpace.UnitaryAut (DoubledSpace.doubledHermitian H)} :
    g ∈ DoubledSpace.siegelParabolic H ↔
      Submodule.map g.equiv.toLinearMap
        (OrbitClassification.graphSubspace (LinearEquiv.refl K V)) =
          OrbitClassification.graphSubspace (LinearEquiv.refl K V) := by
  rw [DoubledSpace.mem_siegelParabolic_iff, diagSubspace_eq_graphSubspace_refl]

/-- Every unitary automorphism `g ∈ UnitaryAut (doubledHermitian H)` maps doubling Lagrangians to
doubling Lagrangians (`\label{lem:us-dpu-doubled-bridge}`). -/
theorem isDoublingLagrangian_map_unitaryAut (H : HermitianSpace K σ V)
    (g : DoubledSpace.UnitaryAut (DoubledSpace.doubledHermitian H))
    {L : Submodule K (V × V)} (hL : OrbitClassification.IsDoublingLagrangian H L) :
    OrbitClassification.IsDoublingLagrangian H (Submodule.map g.equiv.toLinearMap L) := by
  rw [isDoublingLagrangian_iff_doubledHermitian_orthoCompl] at hL ⊢
  ext x
  rw [HermitianSpace.mem_orthoCompl_iff, Submodule.mem_map]
  constructor
  · intro hx
    have hmem : g.equiv.symm x ∈ (DoubledSpace.doubledHermitian H).orthoCompl L := by
      rw [HermitianSpace.mem_orthoCompl_iff]
      intro y hy
      have hgy : g y ∈ Submodule.map g.equiv.toLinearMap L := ⟨y, hy, rfl⟩
      have h0 := hx (g y) hgy
      have hiso := g.map_form y (g.equiv.symm x)
      rw [← g.coe_equiv (g.equiv.symm x), g.equiv.apply_symm_apply] at hiso
      rw [← hiso]
      exact h0
    rw [hL] at hmem
    exact ⟨g.equiv.symm x, hmem, g.equiv.apply_symm_apply x⟩
  · rintro ⟨x₀, hx₀, rfl⟩ y hy
    rcases Submodule.mem_map.mp hy with ⟨y₀, hy₀, rfl⟩
    have hx₀_orth : x₀ ∈ (DoubledSpace.doubledHermitian H).orthoCompl L := by
      rw [hL]
      exact hx₀
    rw [HermitianSpace.mem_orthoCompl_iff] at hx₀_orth
    change (DoubledSpace.doubledHermitian H).form (g y₀) (g x₀) = 0
    rw [g.map_form]
    exact hx₀_orth y₀ hy₀

/-- Coset parametrization of the Lagrangian Grassmannian by `siegelParabolic H`: two elements
`g₁, g₂ ∈ UnitaryAut (doubledHermitian H)` map `diagSubspace K V` to the same doubling Lagrangian
if and only if `g₁⁻¹ * g₂ ∈ siegelParabolic H` (`\label{lem:us-dpu-doubled-bridge}`). -/
theorem map_diagSubspace_eq_iff_inv_mul_mem_siegelParabolic (H : HermitianSpace K σ V)
    (g₁ g₂ : DoubledSpace.UnitaryAut (DoubledSpace.doubledHermitian H)) :
    Submodule.map g₁.equiv.toLinearMap (DoubledSpace.diagSubspace K V) =
        Submodule.map g₂.equiv.toLinearMap (DoubledSpace.diagSubspace K V) ↔
      g₁⁻¹ * g₂ ∈ DoubledSpace.siegelParabolic H := by
  rw [DoubledSpace.mem_siegelParabolic_iff]
  constructor
  · intro heq
    have hmap := congrArg (Submodule.map g₁.equiv.symm.toLinearMap) heq
    rw [← Submodule.map_comp, ← Submodule.map_comp] at hmap
    have hid : g₁.equiv.symm.toLinearMap.comp g₁.equiv.toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro x
      exact g₁.equiv.symm_apply_apply x
    rw [hid, Submodule.map_id] at hmap
    exact hmap.symm
  · intro hmem
    have hmap := congrArg (Submodule.map g₁.equiv.toLinearMap) hmem
    change Submodule.map g₁.equiv.toLinearMap
        (Submodule.map (g₁.equiv.symm.toLinearMap.comp g₂.equiv.toLinearMap)
          (DoubledSpace.diagSubspace K V)) =
      Submodule.map g₁.equiv.toLinearMap (DoubledSpace.diagSubspace K V) at hmap
    rw [← Submodule.map_comp] at hmap
    have hassoc : g₁.equiv.toLinearMap.comp
        (g₁.equiv.symm.toLinearMap.comp g₂.equiv.toLinearMap) = g₂.equiv.toLinearMap := by
      apply LinearMap.ext
      intro x
      exact g₁.equiv.apply_symm_apply (g₂ x)
    rw [hassoc] at hmap
    exact hmap.symm

/-- Every Siegel unipotent shear `siegelUnipotent H S hS` stabilizes the open diagonal Lagrangian
`OrbitClassification.graphSubspace (LinearEquiv.refl K V)` (`\label{lem:us-dpu-doubled-bridge}`,
`\label{thm:us-ds-siegel-unipotent}`). -/
theorem map_siegelUnipotent_graphSubspace_refl (H : HermitianSpace K σ V)
    (S : V →ₗ[K] V) (hS : DoubledSpace.IsSkewHermitianEnd H S) :
    Submodule.map (DoubledSpace.siegelUnipotent H S hS).equiv.toLinearMap
      (OrbitClassification.graphSubspace (LinearEquiv.refl K V)) =
        OrbitClassification.graphSubspace (LinearEquiv.refl K V) :=
  (mem_siegelParabolic_iff_map_graphSubspace H).mp
    (DoubledSpace.siegelUnipotent_mem_siegelParabolic H S hS)

/-- Every Siegel Levi element `siegelLevi H a aStar hadj` stabilizes the open diagonal Lagrangian
`OrbitClassification.graphSubspace (LinearEquiv.refl K V)` (`\label{lem:us-dpu-doubled-bridge}`,
`\label{thm:us-ds-siegel-levi}`). -/
theorem map_siegelLevi_graphSubspace_refl (H : HermitianSpace K σ V)
    (a aStar : V ≃ₗ[K] V) (hadj : ∀ x y : V, H.form (a x) y = H.form x (aStar y)) :
    Submodule.map (DoubledSpace.siegelLevi H a aStar hadj).equiv.toLinearMap
      (OrbitClassification.graphSubspace (LinearEquiv.refl K V)) =
        OrbitClassification.graphSubspace (LinearEquiv.refl K V) :=
  (mem_siegelParabolic_iff_map_graphSubspace H).mp
    (DoubledSpace.siegelLevi_mem_siegelParabolic H a aStar hadj)

/-- Helper upgrading unique graph `H`-isometries in `OrbitClassification` to unique unitary
automorphisms `u : DoubledSpace.UnitaryAut H`. -/
private lemma existsUnique_unitaryAut_graph_of_open
    {H : HermitianSpace K σ V} {L : Submodule K (V × V)}
    (hOpen : OrbitClassification.IsOpenDoublingOrbit H L) :
    ∃! u : DoubledSpace.UnitaryAut H, L = OrbitClassification.graphSubspace u.equiv := by
  rcases hOpen with ⟨hL, hlk, hlp, hrp⟩
  obtain ⟨u₀, ⟨hu₀_iso, hL_eq⟩, hu₀_uniq⟩ :=
    (OrbitClassification.lagrangian_eq_graph_iff hL).mp ⟨hlk, hlp, hrp⟩
  refine ⟨⟨u₀, hu₀_iso⟩, hL_eq, ?_⟩
  intro u' hu'
  have heq : u'.equiv = u₀ := hu₀_uniq u'.equiv ⟨u'.map_form, hu'⟩
  exact DoubledSpace.UnitaryAut.ext fun v ↦ congrArg (fun e : V ≃ₗ[K] V ↦ e v) heq

/-- **Algebraic Garrett--PSR Double-Coset Dichotomy** (`\label{thm:us-dpu-algebraic-dichotomy}`,
synthesizing `\label{thm:us-ds-diag-intersection}`, `\label{def:us-oc-totally-isotropic}`,
`\label{def:us-oc-kernels-projections}`, `\label{lem:us-oc-ortho-involutive}`,
`\label{prop:us-oc-kernel-projection-duality}`, `\label{thm:us-oc-lagrangian-eq-graph}`,
`\label{thm:us-oc-open-orbit-transitivity}`, and `\label{prop:us-oc-parabolic-stabilizer}`):
for any finite-dimensional nondegenerate Hermitian space `(V, H)` and any self-orthogonal doubling
Lagrangian `L ≤ V × V`, either:
1. **Open full-rank orbit (`r(L) = 0`)**: `defectRank L = 0`, `IsOpenDoublingOrbit H L`,
   `L = graphSubspace u.equiv` for a unique `u : UnitaryAut H` (so `L = doublingEmbed (1, u) Δ⁺`),
   and the `U(H) × U(H)` intersection with `siegelParabolic H` is the diagonal `g₁ = g₂`, or
2. **Positive-defect boundary orbit (`r(L) ≥ 1`)**: `1 ≤ defectRank L ≤ finrank K V`, and
   `leftKernel L` is a nonzero totally isotropic subspace of `(V, H)` preserved by `g₁` for every
   `(g₁, g₂) ∈ U(H) × U(H)` stabilizing `L`. -/
theorem doublingOrbit_open_or_positive_defect [FiniteDimensional K V]
    (H : HermitianSpace K σ V) {L : Submodule K (V × V)}
    (hL : OrbitClassification.IsDoublingLagrangian H L) :
    (OrbitClassification.defectRank L = 0 ∧
      OrbitClassification.IsOpenDoublingOrbit H L ∧
      (∃! u : DoubledSpace.UnitaryAut H, L = OrbitClassification.graphSubspace u.equiv) ∧
      (∀ g₁ g₂ : DoubledSpace.UnitaryAut H,
        DoubledSpace.doublingEmbed H (g₁, g₂) ∈ DoubledSpace.siegelParabolic H ↔ g₁ = g₂)) ∨
    (1 ≤ OrbitClassification.defectRank L ∧
      OrbitClassification.defectRank L ≤ Module.finrank K V ∧
      OrbitClassification.leftKernel L ≠ ⊥ ∧
      OrbitClassification.IsTotallyIsotropic H (OrbitClassification.leftKernel L) ∧
      (∀ g₁ g₂ : DoubledSpace.UnitaryAut H,
        Submodule.map (DoubledSpace.doublingEmbed H (g₁, g₂)).equiv.toLinearMap L = L →
          Submodule.map g₁.equiv.toLinearMap (OrbitClassification.leftKernel L) =
            OrbitClassification.leftKernel L)) := by
  rcases Nat.eq_zero_or_pos (OrbitClassification.defectRank L) with hr0 | hrpos
  · left
    have hOpen : OrbitClassification.IsOpenDoublingOrbit H L :=
      (OrbitClassification.isOpenDoublingOrbit_iff_defectRank_eq_zero_of_lagrangian hL).mpr hr0
    exact ⟨hr0, hOpen, existsUnique_unitaryAut_graph_of_open hOpen,
      DoubledSpace.doublingEmbed_mem_siegelParabolic_iff H⟩
  · right
    obtain ⟨hne_bot, hiso, hstab⟩ :=
      OrbitClassification.boundary_stabilizer_isotropic_flag hL hrpos
    refine ⟨hrpos, OrbitClassification.defectRank_le_finrank L, hne_bot, hiso, ?_⟩
    intro g₁ g₂ hmap
    rw [map_doublingEmbed_eq_prodAct] at hmap
    exact hstab g₁.equiv g₂.equiv hmap

/-- **Anisotropic Collapse of Boundary Double Cosets** (`\label{prop:us-dpu-anisotropic-collapse}`,
`\label{thm:us-oc-anisotropic-collapse}`):
when `(V, H)` is finite-dimensional and anisotropic (`∀ v ≠ 0, H.form v v ≠ 0`), every
self-orthogonal doubling Lagrangian `L ≤ V × V` has `defectRank L = 0`, lies in the open doubling
orbit, and equals `graphSubspace u.equiv` for a unique unitary automorphism `u : UnitaryAut H`. -/
theorem anisotropic_doubling_all_open [FiniteDimensional K V]
    {H : HermitianSpace K σ V} (haniso : ∀ v : V, v ≠ 0 → H.form v v ≠ 0)
    {L : Submodule K (V × V)} (hL : OrbitClassification.IsDoublingLagrangian H L) :
    OrbitClassification.defectRank L = 0 ∧
      OrbitClassification.IsOpenDoublingOrbit H L ∧
      ∃! u : DoubledSpace.UnitaryAut H, L = OrbitClassification.graphSubspace u.equiv := by
  obtain ⟨_, hr0, hOpen⟩ := OrbitClassification.all_lagrangians_open_of_anisotropic haniso hL
  exact ⟨hr0, hOpen, existsUnique_unitaryAut_graph_of_open hOpen⟩

end AlgebraicSynthesis

/-! ### 3. Analytic Pullback Unfolding and Global $L$-Factorization -/

section AnalyticUnfolding

/-- Individual positive-defect boundary coset vanishing: for any `r ∈ P.boundaryIndices` carrying a
probability radical measure `P.radMeasure r` whose action preserves `P.μX`, orbit-wide cuspidality
`IsCuspidalAcrossOrbits P f₁` annihilates `boundaryOrbitalIntegral P.μX P.μX (P.boundaryKernel r)`
(`\label{thm:us-dpu-open-orbit-collapse}`). -/
theorem boundaryOrbitalIntegral_eq_zero_of_cuspidalAcrossOrbits
    {X G ι : Type*} [MeasurableSpace X] [MeasurableSpace G]
    {radSpace : ι → Type*} [∀ r, MeasurableSpace (radSpace r)]
    (P : DoublingPullbackKernel X G ι radSpace)
    [SFinite P.μX]
    {r : ι} (hr : r ∈ P.boundaryIndices)
    [IsProbabilityMeasure (P.radMeasure r)]
    (hmp : ∀ u : radSpace r, MeasurePreserving (P.radAct r u) P.μX P.μX)
    {f₁ : X → ℂ} (hcusp : IsCuspidalAcrossOrbits P f₁)
    (f₂ : X → ℂ)
    (hJoint : Integrable
      (fun q : radSpace r × (X × X) ↦
        P.boundaryKernel r (P.radAct r q.1 q.2.1, q.2.2) *
          f₁ (P.radAct r q.1 q.2.1) * conj (f₂ q.2.2))
      ((P.radMeasure r).prod (P.μX.prod P.μX))) :
    CuspidalVanishing.boundaryOrbitalIntegral P.μX P.μX (P.boundaryKernel r) f₁ f₂ = 0 := by
  have hμU : (P.radMeasure r Set.univ).toReal ≠ 0 := by
    rw [measure_univ, ENNReal.toReal_one]
    exact one_ne_zero
  rw [CuspidalVanishing.boundaryOrbitalIntegral_def]
  exact CuspidalVanishing.boundaryOrbitalIntegral_eq_zero_left_of_jointIntegrable
    (P.radMeasure r) P.μX P.μX hμU hmp (P.rad_invariant r hr) (hcusp r hr) f₂ hJoint

/-- **Garrett--Piatetski-Shapiro--Rallis Cuspidal Pullback Unfolding**
(`\label{thm:us-dpu-open-orbit-collapse}`, synthesizing `\label{thm:us-cv-boundary-vanishing}` and
`\label{thm:us-lgz-bochner-matrix-coeff}`):
for a global doubling pullback kernel `P` with `SFinite` measures `P.μX, P.μG` and probability
unipotent radical measures `P.radMeasure r` acting by `P.μX`-preserving translations, if `f₁` is
cuspidal across all boundary orbits of `P` and each lifted boundary integrand is jointly integrable,
then:
1. every boundary orbital integral `r ∈ P.boundaryIndices` vanishes identically,
2. `pullbackEisensteinPairing P f₁ f₂` collapses to `globalDoublingZeta P.μX P.μG P.rAct P.Φ f₁ f₂`,
3. under joint integrability on `P.μX.prod P.μG`, `pullbackEisensteinPairing P f₁ f₂` unfolds via
   Fubini–Tonelli to `∫ h, P.Φ h * matrixCoeff P.μX P.rAct f₁ f₂ h ∂P.μG`. -/
theorem pullbackEisensteinPairing_eq_openOrbit
    {X G ι : Type*} [MeasurableSpace X] [MeasurableSpace G]
    {radSpace : ι → Type*} [∀ r, MeasurableSpace (radSpace r)]
    (P : DoublingPullbackKernel X G ι radSpace)
    [SFinite P.μX] [SFinite P.μG]
    [hProb : ∀ r, IsProbabilityMeasure (P.radMeasure r)]
    (hmp : ∀ r ∈ P.boundaryIndices, ∀ u : radSpace r,
      MeasurePreserving (P.radAct r u) P.μX P.μX)
    {f₁ : X → ℂ} (hcusp : IsCuspidalAcrossOrbits P f₁)
    (f₂ : X → ℂ)
    (hJoint : ∀ r ∈ P.boundaryIndices, Integrable
      (fun q : radSpace r × (X × X) ↦
        P.boundaryKernel r (P.radAct r q.1 q.2.1, q.2.2) *
          f₁ (P.radAct r q.1 q.2.1) * conj (f₂ q.2.2))
      ((P.radMeasure r).prod (P.μX.prod P.μX))) :
    (∀ r ∈ P.boundaryIndices,
      CuspidalVanishing.boundaryOrbitalIntegral P.μX P.μX (P.boundaryKernel r) f₁ f₂ = 0) ∧
    pullbackEisensteinPairing P f₁ f₂ =
      LocalGlobalZeta.globalDoublingZeta P.μX P.μG P.rAct P.Φ f₁ f₂ ∧
    (Integrable (fun p : X × G ↦ P.Φ p.2 * f₁ (P.rAct p.2 p.1) * conj (f₂ p.1))
        (P.μX.prod P.μG) →
      pullbackEisensteinPairing P f₁ f₂ =
        ∫ h, P.Φ h * LocalGlobalZeta.matrixCoeff P.μX P.rAct f₁ f₂ h ∂P.μG) := by
  have _ := hProb
  have hvan : ∀ r ∈ P.boundaryIndices,
      CuspidalVanishing.boundaryOrbitalIntegral P.μX P.μX (P.boundaryKernel r) f₁ f₂ = 0 :=
    fun r hr ↦ boundaryOrbitalIntegral_eq_zero_of_cuspidalAcrossOrbits P hr
      (hmp r hr) hcusp f₂ (hJoint r hr)
  have hcol : pullbackEisensteinPairing P f₁ f₂ =
      LocalGlobalZeta.globalDoublingZeta P.μX P.μG P.rAct P.Φ f₁ f₂ := by
    rw [pullbackEisensteinPairing_def, Finset.sum_eq_zero hvan, add_zero]
  refine ⟨hvan, hcol, fun hOpenInt ↦ ?_⟩
  rw [hcol]
  exact LocalGlobalZeta.globalDoublingZeta_eq_integral_matrixCoeff
    P.μX P.μG P.rAct P.Φ f₁ f₂ hOpenInt

/-- Two-variable integrability specialization of `pullbackEisensteinPairing_eq_openOrbit`: when each
`P.radAct r` (`r ∈ P.boundaryIndices`) is jointly measurable and `orbitalPairingIntegrand` is
integrable on `P.μX.prod P.μX`, three-variable integrability holds automatically via
`CuspidalVanishing.integrable_leftShiftOrbitalIntegrand`
(`\label{thm:us-dpu-open-orbit-collapse}`, `\label{lem:us-cv-joint-integrable}`). -/
theorem pullbackEisensteinPairing_eq_openOrbit_of_integrable
    {X G ι : Type*} [MeasurableSpace X] [MeasurableSpace G]
    {radSpace : ι → Type*} [∀ r, MeasurableSpace (radSpace r)]
    (P : DoublingPullbackKernel X G ι radSpace)
    [SFinite P.μX] [SFinite P.μG]
    [hProb : ∀ r, IsProbabilityMeasure (P.radMeasure r)]
    (hact : ∀ r ∈ P.boundaryIndices, Measurable (Function.uncurry (P.radAct r)))
    (hmp : ∀ r ∈ P.boundaryIndices, ∀ u : radSpace r,
      MeasurePreserving (P.radAct r u) P.μX P.μX)
    {f₁ : X → ℂ} (hcusp : IsCuspidalAcrossOrbits P f₁)
    (f₂ : X → ℂ)
    (hIntBdry : ∀ r ∈ P.boundaryIndices,
      Integrable (CuspidalVanishing.orbitalPairingIntegrand (P.boundaryKernel r) f₁ f₂)
        (P.μX.prod P.μX)) :
    pullbackEisensteinPairing P f₁ f₂ =
      LocalGlobalZeta.globalDoublingZeta P.μX P.μG P.rAct P.Φ f₁ f₂ := by
  have _ := hProb
  refine (pullbackEisensteinPairing_eq_openOrbit P hmp hcusp f₂ ?_).2.1
  intro r hr
  exact CuspidalVanishing.integrable_leftShiftOrbitalIntegrand
    (P.radMeasure r) P.μX P.μX (hact r hr) (hmp r hr) (hIntBdry r hr)

/-- **Global Doubling Integral Factorization and Normalizer Positivity**
(`\label{thm:us-dpu-global-factorization}`, synthesizing `\label{def:us-lgz-doubling-eigenform}`,
`\label{thm:us-lgz-psr-factorization}`, `\label{def:us-lgz-siegel-normalizer}`,
`\label{lem:us-lgz-siegel-recurrence}`, and `\label{thm:us-lgz-normalizer-positivity}`):
under the cuspidal unfolding hypotheses of `pullbackEisensteinPairing_eq_openOrbit`, if `f₁` is a
doubling Hecke eigenform for `T_Φ` with eigenvalue `Zloc : ℂ`, then for every negative fundamental
discriminant `-D < 0` and rank `n : ℕ`:
1. `completedSiegelNormalizer D hD n s * pullbackEisensteinPairing P f₁ f₂ =
   (completedSiegelNormalizer D hD n s * Zloc) * peterssonInner P.μX f₁ f₂` for all `s : ℂ`,
2. at `s = 0`, `completedSiegelNormalizer D hD n 0` has zero imaginary part and strictly positive
   real part,
3. at every nonnegative half-integer `s = m / 2` (`m : ℕ`),
   `completedSiegelNormalizer D hD n (m / 2)` has zero imaginary part and strictly positive real
   part. -/
theorem globalDoublingUnfolding_factorization
    {X G ι : Type*} [MeasurableSpace X] [MeasurableSpace G]
    {radSpace : ι → Type*} [∀ r, MeasurableSpace (radSpace r)]
    (P : DoublingPullbackKernel X G ι radSpace)
    [SFinite P.μX] [SFinite P.μG]
    [hProb : ∀ r, IsProbabilityMeasure (P.radMeasure r)]
    (hmp : ∀ r ∈ P.boundaryIndices, ∀ u : radSpace r,
      MeasurePreserving (P.radAct r u) P.μX P.μX)
    {f₁ : X → ℂ} (hcusp : IsCuspidalAcrossOrbits P f₁)
    (f₂ : X → ℂ)
    (hJoint : ∀ r ∈ P.boundaryIndices, Integrable
      (fun q : radSpace r × (X × X) ↦
        P.boundaryKernel r (P.radAct r q.1 q.2.1, q.2.2) *
          f₁ (P.radAct r q.1 q.2.1) * conj (f₂ q.2.2))
      ((P.radMeasure r).prod (P.μX.prod P.μX)))
    {Zloc : ℂ} (heig : LocalGlobalZeta.IsDoublingEigenform P.μG P.rAct P.Φ Zloc f₁)
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n : ℕ) :
    (∀ s : ℂ,
      LocalGlobalZeta.completedSiegelNormalizer D hD n s *
          pullbackEisensteinPairing P f₁ f₂ =
        (LocalGlobalZeta.completedSiegelNormalizer D hD n s * Zloc) *
          LocalGlobalZeta.peterssonInner P.μX f₁ f₂) ∧
    (LocalGlobalZeta.completedSiegelNormalizer D hD n 0).im = 0 ∧
    0 < (LocalGlobalZeta.completedSiegelNormalizer D hD n 0).re ∧
    (∀ m : ℕ,
      (LocalGlobalZeta.completedSiegelNormalizer D hD n ((m : ℂ) / 2)).im = 0 ∧
        0 < (LocalGlobalZeta.completedSiegelNormalizer D hD n ((m : ℂ) / 2)).re) := by
  have _ := hProb
  have hcol := (pullbackEisensteinPairing_eq_openOrbit P hmp hcusp f₂ hJoint).2.1
  refine ⟨fun s ↦ ?_,
    LocalGlobalZeta.completedSiegelNormalizer_zero_im_eq_zero D hD n,
    LocalGlobalZeta.completedSiegelNormalizer_zero_re_pos D hD n,
    fun m ↦ ⟨LocalGlobalZeta.completedSiegelNormalizer_half_nat_im_eq_zero D hD n m,
      LocalGlobalZeta.completedSiegelNormalizer_half_nat_re_pos D hD n m⟩⟩
  rw [hcol, LocalGlobalZeta.globalDoublingZeta_eq_eigenvalue_mul_petersson
    P.μX P.μG P.rAct P.Φ Zloc f₁ f₂ heig, mul_assoc]

/-- **S-Adelic Rallis Cancellation and Finite-Place Euler Factorization**
(`\label{cor:us-dpu-sadelic-euler}`, synthesizing `\label{thm:us-lgz-local-euler-factorization}`
and `\label{cor:us-lgz-normalized-rallis}`):
when `f₁` is a cuspidal doubling eigenform whose unnormalized local-global eigenvalue splits at a
nonnegative half-integer `s = m / 2` into `(partialStdL / completedSiegelNormalizer D hD n (m/2))`
times a finite-place tensor product over `S_ram : Finset ν`, multiplying
`pullbackEisensteinPairing P f₁ f₂` by `completedSiegelNormalizer D hD n (m/2)` cancels the Siegel
normalizer denominator and factors the ramified factor into the product of local doubling zeta
integrals. -/
theorem globalDoublingUnfolding_sAdelic_euler
    {X G ι ν : Type*} [MeasurableSpace X] [MeasurableSpace G]
    {radSpace : ι → Type*} [∀ r, MeasurableSpace (radSpace r)]
    {Gloc : ν → Type*} [∀ v, MeasurableSpace (Gloc v)]
    (P : DoublingPullbackKernel X G ι radSpace)
    [SFinite P.μX] [SFinite P.μG]
    [hProb : ∀ r, IsProbabilityMeasure (P.radMeasure r)]
    (hmp : ∀ r ∈ P.boundaryIndices, ∀ u : radSpace r,
      MeasurePreserving (P.radAct r u) P.μX P.μX)
    {f₁ : X → ℂ} (hcusp : IsCuspidalAcrossOrbits P f₁)
    (f₂ : X → ℂ)
    (hJoint : ∀ r ∈ P.boundaryIndices, Integrable
      (fun q : radSpace r × (X × X) ↦
        P.boundaryKernel r (P.radAct r q.1 q.2.1, q.2.2) *
          f₁ (P.radAct r q.1 q.2.1) * conj (f₂ q.2.2))
      ((P.radMeasure r).prod (P.μX.prod P.μX)))
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n m : ℕ)
    (S_ram : Finset ν) (μloc : ∀ v, Measure (Gloc v)) [∀ v, SigmaFinite (μloc v)]
    (Φloc Mloc : ∀ v, Gloc v → ℂ)
    {Zloc partialStdL : ℂ}
    (heig : LocalGlobalZeta.IsDoublingEigenform P.μG P.rAct P.Φ Zloc f₁)
    (hZloc : Zloc =
      (partialStdL / LocalGlobalZeta.completedSiegelNormalizer D hD n ((m : ℂ) / 2)) *
        LocalGlobalZeta.localDoublingZeta (Measure.pi (fun v : S_ram ↦ μloc v))
          (fun h ↦ ∏ v : S_ram, Φloc v (h v))
          (fun h ↦ ∏ v : S_ram, Mloc v (h v))) :
    LocalGlobalZeta.completedSiegelNormalizer D hD n ((m : ℂ) / 2) *
        pullbackEisensteinPairing P f₁ f₂ =
      partialStdL *
        (∏ v ∈ S_ram, LocalGlobalZeta.localDoublingZeta (μloc v) (Φloc v) (Mloc v)) *
        LocalGlobalZeta.peterssonInner P.μX f₁ f₂ := by
  have _ := hProb
  have hcol := (pullbackEisensteinPairing_eq_openOrbit P hmp hcusp f₂ hJoint).2.1
  rw [hcol]
  have hnorm : LocalGlobalZeta.completedSiegelNormalizer D hD n ((m : ℂ) / 2) *
        LocalGlobalZeta.globalDoublingZeta P.μX P.μG P.rAct P.Φ f₁ f₂ =
      LocalGlobalZeta.normalizedGlobalDoublingZeta D hD n ((m : ℂ) / 2)
        P.μX P.μG P.rAct P.Φ f₁ f₂ := rfl
  rw [hnorm]
  rw [LocalGlobalZeta.normalizedGlobalDoublingZeta_eq_partialL_mul_ramified_mul_petersson
    D hD n m P.μX P.μG P.rAct P.Φ Zloc partialStdL _ f₁ f₂ heig hZloc]
  rw [LocalGlobalZeta.localZeta_finset_pi_factorization S_ram μloc Φloc Mloc]

/-- Multi-eigenform superposition expansion for `pullbackEisensteinPairing` on a sum `e₁ + e₂` of
two orbit-wide cuspidal doubling eigenforms (`\label{thm:us-dpu-global-factorization}`,
`\label{prop:us-lgz-superposition-sharpness}`). -/
theorem pullbackEisensteinPairing_add_eigenforms
    {X G ι : Type*} [MeasurableSpace X] [MeasurableSpace G]
    {radSpace : ι → Type*} [∀ r, MeasurableSpace (radSpace r)]
    (P : DoublingPullbackKernel X G ι radSpace)
    [SFinite P.μX] [SFinite P.μG]
    [hProb : ∀ r, IsProbabilityMeasure (P.radMeasure r)]
    (hmp : ∀ r ∈ P.boundaryIndices, ∀ u : radSpace r,
      MeasurePreserving (P.radAct r u) P.μX P.μX)
    {Z₁ Z₂ : ℂ} {e₁ e₂ : X → ℂ} (f₂ : X → ℂ)
    (hc₁ : IsCuspidalAcrossOrbits P e₁) (hc₂ : IsCuspidalAcrossOrbits P e₂)
    (he₁ : LocalGlobalZeta.IsDoublingEigenform P.μG P.rAct P.Φ Z₁ e₁)
    (he₂ : LocalGlobalZeta.IsDoublingEigenform P.μG P.rAct P.Φ Z₂ e₂)
    (hRad₁ : ∀ r ∈ P.boundaryIndices, ∀ x : X,
      Integrable (fun u ↦ e₁ (P.radAct r u x)) (P.radMeasure r))
    (hRad₂ : ∀ r ∈ P.boundaryIndices, ∀ x : X,
      Integrable (fun u ↦ e₂ (P.radAct r u x)) (P.radMeasure r))
    (hJoint : ∀ r ∈ P.boundaryIndices, Integrable
      (fun q : radSpace r × (X × X) ↦
        P.boundaryKernel r (P.radAct r q.1 q.2.1, q.2.2) *
          (e₁ + e₂) (P.radAct r q.1 q.2.1) * conj (f₂ q.2.2))
      ((P.radMeasure r).prod (P.μX.prod P.μX)))
    (hG₁ : ∀ x : X, Integrable (fun h ↦ P.Φ h * e₁ (P.rAct h x)) P.μG)
    (hG₂ : ∀ x : X, Integrable (fun h ↦ P.Φ h * e₂ (P.rAct h x)) P.μG)
    (hX₁ : Integrable (fun x ↦ e₁ x * conj (f₂ x)) P.μX)
    (hX₂ : Integrable (fun x ↦ e₂ x * conj (f₂ x)) P.μX) :
    pullbackEisensteinPairing P (e₁ + e₂) f₂ =
      Z₁ * LocalGlobalZeta.peterssonInner P.μX e₁ f₂ +
        Z₂ * LocalGlobalZeta.peterssonInner P.μX e₂ f₂ := by
  have _ := hProb
  have hcusp_sum : IsCuspidalAcrossOrbits P (e₁ + e₂) :=
    hc₁.add hc₂ hRad₁ hRad₂
  have hcol := (pullbackEisensteinPairing_eq_openOrbit P hmp hcusp_sum f₂ hJoint).2.1
  rw [hcol]
  exact LocalGlobalZeta.globalDoublingZeta_add_eigenforms
    P.μX P.μG P.rAct P.Φ Z₁ Z₂ e₁ e₂ f₂ he₁ he₂ hG₁ hG₂ hX₁ hX₂

end AnalyticUnfolding

/-! ### 4. Concrete Witness over $\mathbb{Q}(\sqrt{-3})$ and Sharpness of Cuspidality -/

section ConcreteWitnessAndSharpness

/-- Right translation action of `Fin 2` on `UnitAddCircle = AddCircle (1 : ℝ)` in which `0` acts
trivially and `1` translates by the half-period `↑((2 : ℝ)⁻¹ : ℝ)`
(`\label{ex:us-dpu-quadneg3-witness}`). -/
noncomputable def circleHalfShiftAct (h : Fin 2) (x : UnitAddCircle) : UnitAddCircle :=
  if h = 0 then x else x + (((2 : ℝ)⁻¹ : ℝ) : UnitAddCircle)

/-- At `h = 0`, `circleHalfShiftAct` fixes every point of `UnitAddCircle`. -/
@[scoped simp]
theorem circleHalfShiftAct_zero (x : UnitAddCircle) :
    circleHalfShiftAct 0 x = x := rfl

/-- At `h = 1`, `circleHalfShiftAct` translates by half a period on `UnitAddCircle`. -/
@[scoped simp]
theorem circleHalfShiftAct_one (x : UnitAddCircle) :
    circleHalfShiftAct 1 x = x + (((2 : ℝ)⁻¹ : ℝ) : UnitAddCircle) := rfl

/-- `unitCircleFundamentalMode` transforms under `circleHalfShiftAct` by the sign character
`LocalGlobalZeta.d3SignChar` (`\label{ex:us-dpu-quadneg3-witness}`). -/
theorem unitCircleFundamentalMode_circleHalfShiftAct (h : Fin 2) (x : UnitAddCircle) :
    CuspidalVanishing.unitCircleFundamentalMode (circleHalfShiftAct h x) =
      LocalGlobalZeta.d3SignChar h * CuspidalVanishing.unitCircleFundamentalMode x := by
  rcases Fin.exists_fin_two.mp ⟨h, rfl⟩ with rfl | rfl
  · have hd0 : LocalGlobalZeta.d3SignChar 0 = 1 := rfl
    rw [circleHalfShiftAct_zero, hd0, one_mul]
  · have hd1 : LocalGlobalZeta.d3SignChar 1 = -1 := rfl
    rw [circleHalfShiftAct_one, hd1, neg_one_mul]
    let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    have hhalf := fourier_add_half_inv_index (T := (1 : ℝ)) (n := (1 : ℤ))
      one_ne_zero zero_lt_one x
    have hcoe : ((1 : ℝ) / 2 / (1 : ℤ)) = (2 : ℝ)⁻¹ := by norm_num
    rw [hcoe] at hhalf
    change @fourier (1 : ℝ) 1 (x + (((2 : ℝ)⁻¹ : ℝ) : UnitAddCircle)) =
      -@fourier (1 : ℝ) 1 x
    exact hhalf

/-- `unitCircleFundamentalMode` is a doubling Hecke eigenform on `UnitAddCircle` for
`LocalGlobalZeta.d3TestSection` under `Measure.count` on `Fin 2` with eigenvalue `3`
(`\label{ex:us-dpu-quadneg3-witness}`). -/
theorem isDoublingEigenform_unitCircleFundamentalMode :
    LocalGlobalZeta.IsDoublingEigenform (Measure.count : Measure (Fin 2))
      circleHalfShiftAct LocalGlobalZeta.d3TestSection 3
      CuspidalVanishing.unitCircleFundamentalMode := by
  have heig := LocalGlobalZeta.isDoublingEigenform_of_character
    (Measure.count : Measure (Fin 2)) circleHalfShiftAct
    LocalGlobalZeta.d3TestSection LocalGlobalZeta.d3SignChar
    CuspidalVanishing.unitCircleFundamentalMode
    unitCircleFundamentalMode_circleHalfShiftAct
  have heval : (∫ h : Fin 2,
      LocalGlobalZeta.d3TestSection h * LocalGlobalZeta.d3SignChar h ∂Measure.count) = 3 := by
    rw [integral_count, Fin.sum_univ_two]
    have ht0 : LocalGlobalZeta.d3TestSection 0 = 2 := rfl
    have ht1 : LocalGlobalZeta.d3TestSection 1 = -1 := rfl
    have hs0 : LocalGlobalZeta.d3SignChar 0 = 1 := rfl
    have hs1 : LocalGlobalZeta.d3SignChar 1 = -1 := rfl
    rw [ht0, ht1, hs0, hs1]
    norm_num
  rwa [heval] at heig

/-- Petersson self-pairing of `unitCircleFundamentalMode` under `unitCircleHaar` equals `1`
(`\label{ex:us-dpu-quadneg3-witness}`). -/
theorem peterssonInner_unitCircleFundamentalMode_self :
    LocalGlobalZeta.peterssonInner CuspidalVanishing.unitCircleHaar
      CuspidalVanishing.unitCircleFundamentalMode
      CuspidalVanishing.unitCircleFundamentalMode = 1 := by
  rw [LocalGlobalZeta.peterssonInner_self_eq_integral_normSq]
  have hnorm : (fun x : UnitAddCircle ↦
        Complex.normSq (CuspidalVanishing.unitCircleFundamentalMode x)) =
      fun x : UnitAddCircle ↦ ‖CuspidalVanishing.unitCircleFundamentalMode x‖ ^ 2 := by
    funext x
    exact Complex.normSq_eq_norm_sq _
  rw [hnorm, CuspidalVanishing.unitCircleFundamentalMode_l2NormSq_eq_one, Complex.ofReal_one]

/-- Concrete global doubling pullback kernel on `UnitAddCircle` modeling the single positive-defect
(`r = 1`) boundary coset of the rank-`2` signature-`(1, 1)` Hermitian space over
$\mathbb{Q}(\sqrt{-3})$, with nonzero constant boundary kernel `K₀ = 1`
(`\label{ex:us-dpu-quadneg3-witness}`). -/
noncomputable def quadNeg3CirclePullbackKernel :
    DoublingPullbackKernel UnitAddCircle (Fin 2) (Fin 1) (fun _ ↦ UnitAddCircle) :=
  constBoundaryDoublingPullbackKernel
    CuspidalVanishing.unitCircleHaar
    (Measure.count : Measure (Fin 2))
    circleHalfShiftAct
    LocalGlobalZeta.d3TestSection
    (0 : Fin 1)
    CuspidalVanishing.unitCircleHaar
    (· + ·)
    (1 : ℂ)

/-- Direct-head unconditional producer: `unitCircleFundamentalMode` is cuspidal across the boundary
orbit of `quadNeg3CirclePullbackKernel` (`\label{ex:us-dpu-quadneg3-witness}`). -/
theorem isCuspidalAcrossOrbits_quadNeg3CirclePullbackKernel :
    IsCuspidalAcrossOrbits quadNeg3CirclePullbackKernel
      CuspidalVanishing.unitCircleFundamentalMode :=
  isCuspidalAcrossOrbits_constBoundary_unitCircleMode _ _ _ _ _ _

/-- Second concrete doubling pullback kernel on `UnitAddCircle` with non-constant oscillatory
boundary kernel `p ↦ unitCircleFundamentalMode p.2` (`\label{ex:us-dpu-quadneg3-witness}`). -/
noncomputable def quadNeg3SecondModePullbackKernel :
    DoublingPullbackKernel UnitAddCircle (Fin 2) (Fin 1) (fun _ ↦ UnitAddCircle) :=
  singleBoundaryDoublingPullbackKernel
    CuspidalVanishing.unitCircleHaar
    (Measure.count : Measure (Fin 2))
    circleHalfShiftAct
    LocalGlobalZeta.d3TestSection
    (0 : Fin 1)
    CuspidalVanishing.unitCircleHaar
    (· + ·)
    CuspidalVanishing.unitCircleFundamentalMode

/-- Second concrete orbit-wide cuspidal producer: the second Fourier harmonic `fourier 2` is
cuspidal across the boundary orbit of `quadNeg3SecondModePullbackKernel`
(`\label{ex:us-dpu-quadneg3-witness}`). -/
theorem isCuspidalAcrossOrbits_quadNeg3SecondMode :
    IsCuspidalAcrossOrbits quadNeg3SecondModePullbackKernel
      (fun x : UnitAddCircle ↦ @fourier (1 : ℝ) 2 x) := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  exact isCuspidalAcrossOrbits_singleBoundary_fourier _ _ _ _ _ _ two_ne_zero

/-- **Concrete Rank-`2` Unfolding Witness over $\mathbb{Q}(\sqrt{-3})$**
(`\label{ex:us-dpu-quadneg3-witness}`):
for `D = 3` (`K = ℚ(√-3)` with fundamental discriminant `-3`) and rank `n = 2`, the indefinite
signature-`(1, 1)` Hermitian space `sig11Space` simultaneously exhibits:
1. the `r = 0` open diagonal Lagrangian `diagSubspace = sig11OpenWitness` with nontrivial Siegel
   unipotent shear `sig11SiegelUnipotent ≠ 1` in `siegelParabolic sig11Space`,
2. the `r = 1` boundary doubling Lagrangian `sig11BdryWitness` outside the open orbit,
3. on `quadNeg3CirclePullbackKernel` with nontrivial boundary kernel `K₀ = 1` and continuous
   cuspidal eigenform `unitCircleFundamentalMode`, identical vanishing of the boundary orbital
   integral, exact evaluation `pullbackEisensteinPairing = 3`, vanishing imaginary part, and
   strictly positive real part of the normalized global pullback pairing at `s = 0`. -/
theorem quadNeg3_doublingUnfolding_witness :
    (DoubledSpace.diagSubspace QuadNeg3 (Fin 2 → QuadNeg3) =
        OrbitClassification.sig11OpenWitness ∧
      OrbitClassification.IsOpenDoublingOrbit sig11Space OrbitClassification.sig11OpenWitness ∧
      DoubledSpace.sig11SiegelUnipotent ∈ DoubledSpace.siegelParabolic sig11Space ∧
      DoubledSpace.sig11SiegelUnipotent ≠ 1) ∧
    (OrbitClassification.IsDoublingLagrangian sig11Space OrbitClassification.sig11BdryWitness ∧
      OrbitClassification.defectRank OrbitClassification.sig11BdryWitness = 1 ∧
      ¬ OrbitClassification.IsOpenDoublingOrbit sig11Space OrbitClassification.sig11BdryWitness) ∧
    CuspidalVanishing.boundaryOrbitalIntegral
        quadNeg3CirclePullbackKernel.μX quadNeg3CirclePullbackKernel.μX
        (quadNeg3CirclePullbackKernel.boundaryKernel 0)
        CuspidalVanishing.unitCircleFundamentalMode
        CuspidalVanishing.unitCircleFundamentalMode = 0 ∧
    pullbackEisensteinPairing quadNeg3CirclePullbackKernel
        CuspidalVanishing.unitCircleFundamentalMode
        CuspidalVanishing.unitCircleFundamentalMode = 3 ∧
    (LocalGlobalZeta.completedSiegelNormalizer 3
        LocalGlobalZeta.isFundamentalDiscr_neg_three 2 0 *
      pullbackEisensteinPairing quadNeg3CirclePullbackKernel
        CuspidalVanishing.unitCircleFundamentalMode
        CuspidalVanishing.unitCircleFundamentalMode).im = 0 ∧
    0 < (LocalGlobalZeta.completedSiegelNormalizer 3
        LocalGlobalZeta.isFundamentalDiscr_neg_three 2 0 *
      pullbackEisensteinPairing quadNeg3CirclePullbackKernel
        CuspidalVanishing.unitCircleFundamentalMode
        CuspidalVanishing.unitCircleFundamentalMode).re := by
  have hbdry0 : CuspidalVanishing.boundaryOrbitalIntegral
      quadNeg3CirclePullbackKernel.μX quadNeg3CirclePullbackKernel.μX
      (quadNeg3CirclePullbackKernel.boundaryKernel 0)
      CuspidalVanishing.unitCircleFundamentalMode
      CuspidalVanishing.unitCircleFundamentalMode = 0 :=
    CuspidalVanishing.unitCircle_boundaryOrbitalIntegral_eq_zero
      continuous_const CuspidalVanishing.continuous_unitCircleFundamentalMode
  have hpair : pullbackEisensteinPairing quadNeg3CirclePullbackKernel
      CuspidalVanishing.unitCircleFundamentalMode
      CuspidalVanishing.unitCircleFundamentalMode = 3 := by
    rw [pullbackEisensteinPairing_def]
    have hb : quadNeg3CirclePullbackKernel.boundaryIndices = {0} := rfl
    rw [hb, Finset.sum_singleton, hbdry0, add_zero]
    change LocalGlobalZeta.globalDoublingZeta CuspidalVanishing.unitCircleHaar
        (Measure.count : Measure (Fin 2)) circleHalfShiftAct LocalGlobalZeta.d3TestSection
        CuspidalVanishing.unitCircleFundamentalMode
        CuspidalVanishing.unitCircleFundamentalMode = 3
    rw [LocalGlobalZeta.globalDoublingZeta_eq_eigenvalue_mul_petersson
      CuspidalVanishing.unitCircleHaar (Measure.count : Measure (Fin 2))
      circleHalfShiftAct LocalGlobalZeta.d3TestSection 3
      CuspidalVanishing.unitCircleFundamentalMode
      CuspidalVanishing.unitCircleFundamentalMode
      isDoublingEigenform_unitCircleFundamentalMode,
      peterssonInner_unitCircleFundamentalMode_self, mul_one]
  have him0 := LocalGlobalZeta.completedSiegelNormalizer_zero_im_eq_zero
    3 LocalGlobalZeta.isFundamentalDiscr_neg_three 2
  have hre_pos := LocalGlobalZeta.witness_d3_completedSiegelNormalizer_re_pos
  refine ⟨⟨diagSubspace_eq_graphSubspace_refl,
      OrbitClassification.isOpenDoublingOrbit_sig11OpenWitness,
      DoubledSpace.sig11SiegelUnipotent_mem_siegelParabolic,
      DoubledSpace.sig11SiegelUnipotent_ne_one⟩,
    ⟨OrbitClassification.isDoublingLagrangian_sig11BdryWitness,
      OrbitClassification.defectRank_sig11BdryWitness,
      OrbitClassification.sig11BdryWitness_not_in_open_orbit.1⟩,
    hbdry0, hpair, ?_, ?_⟩
  · rw [hpair, Complex.mul_im, him0]
    simp
  · rw [hpair, Complex.mul_re, him0]
    simp only [Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero]
    linarith

/-- **Sharpness of Orbit-Wide Cuspidality: Non-Cuspidal Boundary Defect**
(`\label{thm:us-dpu-noncuspidal-sharpness}`):
there exist a global doubling pullback kernel `P` on `UnitAddCircle` with a single boundary orbit
(`P.boundaryIndices.card = 1`) and continuous, integrable automorphic functions
`f₁, f₂ : UnitAddCircle → ℂ` such that `f₁` fails `IsCuspidalAcrossOrbits P f₁` (its unipotent
constant term is `1 ≠ 0`) and `pullbackEisensteinPairing P f₁ f₂` differs strictly from the
open-orbit integral `globalDoublingZeta P.μX P.μG P.rAct P.Φ f₁ f₂`. -/
theorem exists_noncuspidal_pullback_boundary_defect :
    ∃ (P : DoublingPullbackKernel UnitAddCircle (Fin 2) (Fin 1) (fun _ ↦ UnitAddCircle))
      (f₁ f₂ : UnitAddCircle → ℂ),
      P.boundaryIndices.card = 1 ∧
      Continuous f₁ ∧
      Continuous f₂ ∧
      Integrable f₁ P.μX ∧
      Integrable f₂ P.μX ∧
      ¬ IsCuspidalAcrossOrbits P f₁ ∧
      pullbackEisensteinPairing P f₁ f₂ ≠
        LocalGlobalZeta.globalDoublingZeta P.μX P.μG P.rAct P.Φ f₁ f₂ := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let P : DoublingPullbackKernel UnitAddCircle (Fin 2) (Fin 1) (fun _ ↦ UnitAddCircle) :=
    constBoundaryDoublingPullbackKernel
      CuspidalVanishing.unitCircleHaar
      (Measure.count : Measure (Fin 2))
      circleHalfShiftAct
      0
      (0 : Fin 1)
      CuspidalVanishing.unitCircleHaar
      (· + ·)
      (1 : ℂ)
  let f₁ : UnitAddCircle → ℂ := fun _ ↦ 1
  let f₂ : UnitAddCircle → ℂ := fun _ ↦ 1
  have hint : Integrable f₁ P.μX := by
    change Integrable (fun _ : UnitAddCircle ↦ (1 : ℂ)) (@AddCircle.haarAddCircle (1 : ℝ) _)
    exact integrable_const (1 : ℂ)
  refine ⟨P, f₁, f₂, Finset.card_singleton (0 : Fin 1), continuous_const, continuous_const,
    hint, hint, ?_, ?_⟩
  · intro hcusp
    have h0 : CuspidalVanishing.constantTerm
        (@AddCircle.haarAddCircle (1 : ℝ) _) (· + ·) f₁ 0 = 0 :=
      hcusp 0 (Finset.mem_singleton_self 0) 0
    rw [CuspidalVanishing.constantTerm_const_of_isProbabilityMeasure] at h0
    exact one_ne_zero h0
  · have hopen : LocalGlobalZeta.globalDoublingZeta P.μX P.μG P.rAct P.Φ f₁ f₂ = 0 :=
      LocalGlobalZeta.globalDoublingZeta_zero_section P.μX P.μG P.rAct f₁ f₂
    have hbdry : CuspidalVanishing.boundaryOrbitalIntegral
        P.μX P.μX (P.boundaryKernel 0) f₁ f₂ = 1 := by
      rw [CuspidalVanishing.boundaryOrbitalIntegral_def]
      change (∫ _ : UnitAddCircle × UnitAddCircle, (1 : ℂ) * 1 * conj (1 : ℂ)
          ∂((@AddCircle.haarAddCircle (1 : ℝ) _).prod
            (@AddCircle.haarAddCircle (1 : ℝ) _))) = 1
      simp
    rw [pullbackEisensteinPairing_def, hopen, zero_add]
    have hb : P.boundaryIndices = {0} := rfl
    rw [hb, Finset.sum_singleton, hbdry]
    exact one_ne_zero

end ConcreteWitnessAndSharpness

end UnitaryShimura.DoublingPullback
