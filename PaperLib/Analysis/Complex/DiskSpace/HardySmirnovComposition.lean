module

public import PaperLib.Analysis.Complex.DiskSpace.HardySmirnov
public import PaperLib.Analysis.OperatorTheory.ComplexSymmetric.Basic

import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Classification

/-!
# Composition Operators, Reproducing Kernels, and Fixed Points on Hardy–Smirnov Spaces

For an open simply connected proper subset $\Omega \subsetneq \mathbb{C}$ equipped with a Riemann
map $\tau \colon \mathbb{D} \to \Omega$, a holomorphic self-map $\Phi \colon \Omega \to \Omega$
induces a bounded composition operator $C_\Phi f = f \circ \Phi$ on the Hardy–Smirnov Hilbert space
$H^2(\Omega)$ (`Complex.HardySmirnovSpace τ`) if and only if its disc symbol
$\varphi = \tau^{-1} \circ \Phi \circ \tau \colon \mathbb{D} \to \mathbb{D}$ and disc weight
$\psi(z) = \tau'(z)^{1/2} / \tau'(\varphi(z))^{1/2}$ induce a bounded weighted composition operator
$W_{\psi, \varphi}$ on $H^2(\mathbb{D})$ (`Complex.DiskHardySpace 2`), intertwined via Duren's
unitary equivalence $V \colon H^2(\Omega) \simeq H^2(\mathbb{D})$ by
$$V C_\Phi V^{-1} = W_{\psi, \varphi}$$
(J. H. Shapiro and W. Smith, *Spaces of harmonic functions with integrable maximum radial growth*,
J. Funct. Anal. 205 (2003), 62–89; V. V. Fávaro, P. V. Hai, D. M. Pellegrino, and O. R. Severiano,
*Composition operators on Hardy–Smirnov spaces*, J. Math. Anal. Appl. 514 (2022), 126391).

This module develops under standard Lean axioms:
1. **Bounded composition operators, unitary similarity, and $C$-symmetry transport**:
   `diskSymbol`, `diskWeight`, `InducesCompOp`, `compOp`, `unitaryConj_diskEquiv_compOp`,
   `conj_diskEquiv_compOp`, `isCSymmetric_compOp_iff`, `isCSymmetric_compOp_iff_weightedCompOp`,
   `isComplexSymmetric_compOp_iff`, `inducesCompOp_const_iff`, and `inducesCompOp_of_affine_bijOn`.
2. **Reproducing kernels, kernel adjoints, and symbol faithfulness**:
   `reproducingKernel`, `reproducingKernel_apply_of_mem`, `reproducingKernel_eq_of_sq_eq_deriv`,
   `inner_reproducingKernel_left`, `reproducingKernel_injOn`, `adjoint_compOp_reproducingKernel`,
   `compOp_eq_compOp_iff`, and nonvanishing of $C_\Phi$ and $C_\Phi^*$.
3. **Interior fixed-point conjecture on bounded domains**:
   `ComplexSymmetricFixedPointConjectureFor` and `ComplexSymmetricFixedPointConjecture` (extending
   the unit-disc theorem of P. S. Bourdon and S. W. Noor, *Complex symmetric composition operators
   on $H^2$*, J. Math. Anal. Appl. 429 (2015), 105–110, to general bounded simply connected
   domains, as posed by Fávaro, Hai, Pellegrino, and Severiano, J. Math. Anal. Appl. 514 (2022),
   126391), together with conditional elimination lemmas and the unconditional constant-map base
   case.

## Main declarations

* `Complex.HardySmirnovSpace.diskSymbol`, `Complex.HardySmirnovSpace.diskWeight`,
  `Complex.HardySmirnovSpace.InducesCompOp`, `Complex.HardySmirnovSpace.compOp`:
  disc symbol, disc weight, boundedness predicate, and bounded composition operator $C_\Phi$.
* `Complex.HardySmirnovSpace.diskEquiv_compOp_apply`,
  `Complex.HardySmirnovSpace.unitaryConj_diskEquiv_compOp`,
  `Complex.HardySmirnovSpace.conj_diskEquiv_compOp`,
  `Complex.HardySmirnovSpace.isCSymmetric_compOp_iff`,
  `Complex.HardySmirnovSpace.isCSymmetric_compOp_iff_weightedCompOp`,
  `Complex.HardySmirnovSpace.isComplexSymmetric_compOp_iff`:
  unitary equivalence $V C_\Phi V^{-1} = W_{\psi, \varphi}$ and $C$-symmetry / complex-symmetry
  equivalence.
* `Complex.HardySmirnovSpace.inducesCompOp_const_iff`,
  `Complex.HardySmirnovSpace.inducesCompOp_of_affine_bijOn`:
  constant-symbol criterion and automatic boundedness of affine automorphisms.
* `Complex.HardySmirnovSpace.reproducingKernel`,
  `Complex.HardySmirnovSpace.inner_reproducingKernel_left`,
  `Complex.HardySmirnovSpace.reproducingKernel_injOn`,
  `Complex.HardySmirnovSpace.adjoint_compOp_reproducingKernel`,
  `Complex.HardySmirnovSpace.compOp_eq_compOp_iff`,
  `Complex.HardySmirnovSpace.adjoint_compOp_ne_zero`,
  `Complex.HardySmirnovSpace.compOp_ne_zero`:
  reproducing kernels of $H^2(\Omega)$, adjoint action $C_\Phi^* k_u = k_{\Phi(u)}$, symbol
  uniqueness, and nonvanishing.
* `Complex.HardySmirnovSpace.ComplexSymmetricFixedPointConjectureFor`,
  `Complex.HardySmirnovSpace.ComplexSymmetricFixedPointConjecture`,
  `Complex.HardySmirnovSpace.exists_fixedPoint_of_eqOn_const`:
  canonical open conjecture on interior fixed points of non-automorphic complex symmetric
  composition operators on bounded domains, plus the unconditional constant-symbol base case.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open PaperLib
open scoped ComplexConjugate ENNReal InnerProductSpace Real

namespace Complex.HardySmirnovSpace

/-! ### 1. Disc Symbol, Disc Weight, and Bounded Composition Operators -/

private lemma mul_exp_mem_ball {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (θ : ℝ) :
    (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
    mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact hr.2

private lemma smirnovCurveMean_congr {τ f g : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω]
    (hfg : Set.EqOn f g Ω) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    smirnovCurveMean τ f r = smirnovCurveMean τ g r := by
  rw [smirnovCurveMean_def, smirnovCurveMean_def]
  congr 2
  funext θ
  rw [hfg (IsRiemannMap.mapsTo (mul_exp_mem_ball hr θ))]

private lemma satisfiesSmirnovBound_congr {τ f g : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω]
    (hfg : Set.EqOn f g Ω) : SatisfiesSmirnovBound τ f ↔ SatisfiesSmirnovBound τ g := by
  simp only [satisfiesSmirnovBound_iff]
  exact exists_congr fun _ ↦ forall₂_congr fun _ hr ↦ by rw [smirnovCurveMean_congr hfg hr]

private lemma radialMean_congr_ball {g₁ g₂ : ℂ → ℂ}
    (h : Set.EqOn g₁ g₂ (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    DiskHardySpace.radialMean 2 g₁ r = DiskHardySpace.radialMean 2 g₂ r := by
  rw [DiskHardySpace.radialMean_def, DiskHardySpace.radialMean_def]
  congr 1
  funext θ
  have hmem : (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
      PolydiscHardyCore.norm_circleChar, mul_one]
    exact hr.2
  rw [h hmem]

private lemma satisfiesHardyBound_congr_ball {g₁ g₂ : ℂ → ℂ}
    (h : Set.EqOn g₁ g₂ (Metric.ball (0 : ℂ) 1)) :
    DiskHardySpace.SatisfiesHardyBound 2 g₁ ↔ DiskHardySpace.SatisfiesHardyBound 2 g₂ := by
  simp only [DiskHardySpace.satisfiesHardyBound_iff]
  exact exists_congr fun _ ↦ forall₂_congr fun _ hr ↦ by rw [radialMean_congr_ball h hr]

/-- Disc symbol $\varphi = \tau^{-1} \circ \Phi \circ \tau$ associated to a Riemann map `τ` and a
map `Φ : ℂ → ℂ`. -/
def diskSymbol (τ Φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  invMap τ (Φ (τ z))

/-- Unapplied definitional formula for `Complex.HardySmirnovSpace.diskSymbol`. -/
theorem diskSymbol_def (τ Φ : ℂ → ℂ) : diskSymbol τ Φ = fun z ↦ invMap τ (Φ (τ z)) := by
  rfl

/-- Pointwise evaluation of `Complex.HardySmirnovSpace.diskSymbol`. -/
@[simp, grind =]
theorem diskSymbol_apply (τ Φ : ℂ → ℂ) (z : ℂ) : diskSymbol τ Φ z = invMap τ (Φ (τ z)) := by
  rfl

/-- Disc weight $\psi(z) = \tau'(z)^{1/2} / \tau'(\varphi(z))^{1/2}$ associated to `τ` and `Φ`. -/
def diskWeight (τ Φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  sqrtDeriv τ z / sqrtDeriv τ (diskSymbol τ Φ z)

/-- Unapplied definitional formula for `Complex.HardySmirnovSpace.diskWeight`. -/
theorem diskWeight_def (τ Φ : ℂ → ℂ) :
    diskWeight τ Φ = fun z ↦ sqrtDeriv τ z / sqrtDeriv τ (diskSymbol τ Φ z) := by
  rfl

/-- Pointwise evaluation of `Complex.HardySmirnovSpace.diskWeight`. -/
@[simp, grind =]
theorem diskWeight_apply (τ Φ : ℂ → ℂ) (z : ℂ) :
    diskWeight τ Φ z = sqrtDeriv τ z / sqrtDeriv τ (diskSymbol τ Φ z) := by
  rfl

/-- If `Φ` maps `Ω` into `Ω`, `diskSymbol τ Φ` maps `Metric.ball (0 : ℂ) 1` into itself. -/
theorem mapsTo_diskSymbol {τ Φ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω]
    (hmaps : Set.MapsTo Φ Ω Ω) :
    Set.MapsTo (diskSymbol τ Φ) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
  exact fun _ hz ↦ invMap_mem_ball τ (hmaps (IsRiemannMap.mapsTo hz))

/-- If `Φ` is a holomorphic self-map of `Ω`, `diskSymbol τ Φ` is holomorphic on
`Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_diskSymbol {τ Φ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω]
    (hΦ : DifferentiableOn ℂ Φ Ω) (hmaps : Set.MapsTo Φ Ω Ω) :
    DifferentiableOn ℂ (diskSymbol τ Φ) (Metric.ball (0 : ℂ) 1) := by
  exact (differentiableOn_invMap τ).comp
    (hΦ.comp IsRiemannMap.differentiableOn IsRiemannMap.mapsTo) (hmaps.comp IsRiemannMap.mapsTo)

/-- Intertwining identity $\tau(\varphi(z)) = \Phi(\tau(z))$ for $z \in \mathbb{D}$. -/
theorem apply_diskSymbol (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] {Φ : ℂ → ℂ}
    (hmaps : Set.MapsTo Φ Ω Ω) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    τ (diskSymbol τ Φ z) = Φ (τ z) := by
  exact apply_invMap τ (hmaps (IsRiemannMap.mapsTo hz))

/-- If `Φ` is a holomorphic self-map of `Ω`, `diskWeight τ Φ` is holomorphic on
`Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_diskWeight {τ Φ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω]
    (hΦ : DifferentiableOn ℂ Φ Ω) (hmaps : Set.MapsTo Φ Ω Ω) :
    DifferentiableOn ℂ (diskWeight τ Φ) (Metric.ball (0 : ℂ) 1) := by
  exact (differentiableOn_sqrtDeriv τ).div
    ((differentiableOn_sqrtDeriv τ).comp (differentiableOn_diskSymbol hΦ hmaps)
      (mapsTo_diskSymbol hmaps))
    fun _ hz ↦ sqrtDeriv_ne_zero (mapsTo_diskSymbol hmaps hz)

/-- For a self-map `Φ` of `Ω`, `diskWeight τ Φ` vanishes nowhere on `Metric.ball (0 : ℂ) 1`. -/
theorem diskWeight_ne_zero {τ Φ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω]
    (hmaps : Set.MapsTo Φ Ω Ω) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    diskWeight τ Φ z ≠ 0 := by
  exact div_ne_zero (sqrtDeriv_ne_zero hz) (sqrtDeriv_ne_zero (mapsTo_diskSymbol hmaps hz))

/-- Branch independence of `diskWeight τ Φ` for any holomorphic square root `s` of `deriv τ` on
`Metric.ball (0 : ℂ) 1`. -/
theorem diskWeight_eq_of_sq_eq_deriv {τ Φ s : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω]
    (hs : DifferentiableOn ℂ s (Metric.ball (0 : ℂ) 1))
    (hsq : ∀ z ∈ Metric.ball (0 : ℂ) 1, s z ^ 2 = deriv τ z)
    (hmaps : Set.MapsTo Φ Ω Ω) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    diskWeight τ Φ z = s z / s (diskSymbol τ Φ z) := by
  rw [diskWeight_apply]
  rcases eqOn_or_eqOn_neg_sqrtDeriv (τ := τ) hs hsq with heq | hneg
  · rw [heq hz, heq (mapsTo_diskSymbol hmaps hz)]
  · rw [hneg hz, hneg (mapsTo_diskSymbol hmaps hz), Pi.neg_apply, Pi.neg_apply, neg_div_neg_eq]

/-- Predicate asserting that `Φ` is a holomorphic self-map of `τ '' Metric.ball (0 : ℂ) 1`
mapping `HardySmirnovSpace τ` into itself (`∀ f, SatisfiesSmirnovBound τ (f ∘ Φ)`). -/
def InducesCompOp (τ Φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Φ (τ '' Metric.ball (0 : ℂ) 1) ∧
    Set.MapsTo Φ (τ '' Metric.ball (0 : ℂ) 1) (τ '' Metric.ball (0 : ℂ) 1) ∧
    ∀ f : HardySmirnovSpace τ, SatisfiesSmirnovBound τ (f ∘ Φ)

/-- Definitional unfolding equivalence for `Complex.HardySmirnovSpace.InducesCompOp`. -/
theorem inducesCompOp_def (τ Φ : ℂ → ℂ) :
    InducesCompOp τ Φ ↔
      DifferentiableOn ℂ Φ (τ '' Metric.ball (0 : ℂ) 1) ∧
        Set.MapsTo Φ (τ '' Metric.ball (0 : ℂ) 1) (τ '' Metric.ball (0 : ℂ) 1) ∧
        ∀ f : HardySmirnovSpace τ, SatisfiesSmirnovBound τ (f ∘ Φ) := by
  rfl

/-- Characterization of `InducesCompOp τ Φ` on the target domain `Ω` of a Riemann map `τ`. -/
@[grind =]
theorem inducesCompOp_iff (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] (Φ : ℂ → ℂ) :
    InducesCompOp τ Φ ↔
      DifferentiableOn ℂ Φ Ω ∧ Set.MapsTo Φ Ω Ω ∧
        ∀ f : HardySmirnovSpace τ, SatisfiesSmirnovBound τ (f ∘ Φ) := by
  simp only [InducesCompOp, IsRiemannMap.image_eq (τ := τ)]

/-- Holomorphicity of `Φ` on `Ω` extracted from `InducesCompOp τ Φ`. -/
theorem InducesCompOp.differentiableOn {τ Φ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω]
    (hΦ : InducesCompOp τ Φ) : DifferentiableOn ℂ Φ Ω :=
  ((inducesCompOp_iff τ Φ).mp hΦ).1

/-- Self-map property `Set.MapsTo Φ Ω Ω` extracted from `InducesCompOp τ Φ`. -/
theorem InducesCompOp.mapsTo {τ Φ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω]
    (hΦ : InducesCompOp τ Φ) : Set.MapsTo Φ Ω Ω :=
  ((inducesCompOp_iff τ Φ).mp hΦ).2.1

/-- Curve-mean boundedness `SatisfiesSmirnovBound τ (f ∘ Φ)` extracted from `InducesCompOp τ Φ`. -/
theorem InducesCompOp.satisfiesSmirnovBound {τ Φ : ℂ → ℂ}
    (hΦ : InducesCompOp τ Φ) (f : HardySmirnovSpace τ) :
    SatisfiesSmirnovBound τ (f ∘ Φ) :=
  ((inducesCompOp_def τ Φ).mp hΦ).2.2 f

/-- A holomorphic self-map `Φ` of `Ω` induces a bounded composition operator on
`HardySmirnovSpace τ` if and only if `(diskWeight τ Φ, diskSymbol τ Φ)` induces a bounded weighted
composition operator on `DiskHardySpace 2`. -/
theorem inducesCompOp_iff_inducesWeightedCompOp (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω]
    {Φ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ Ω) (hmaps : Set.MapsTo Φ Ω Ω) :
    InducesCompOp τ Φ ↔
      DiskHardySpace.InducesWeightedCompOp (diskWeight τ Φ) (diskSymbol τ Φ) := by
  constructor
  · intro h
    refine ⟨differentiableOn_diskWeight hΦ hmaps, differentiableOn_diskSymbol hΦ hmaps,
      mapsTo_diskSymbol hmaps, fun g ↦ ?_⟩
    let f : HardySmirnovSpace τ := (diskEquiv τ).symm g
    have hb := (satisfiesSmirnovBound_iff_satisfiesHardyBound
      (f.differentiableOn.comp hΦ hmaps)).mp (h.satisfiesSmirnovBound f)
    refine (satisfiesHardyBound_congr_ball fun z hz ↦ ?_).mp hb
    rw [Function.comp_apply, diskEquiv_symm_apply_of_mem g (hmaps (IsRiemannMap.mapsTo hz)),
      diskWeight_apply, ← diskSymbol_apply]
    ring
  · intro hw
    refine (inducesCompOp_iff τ Φ).mpr ⟨hΦ, hmaps, fun f ↦
      (satisfiesSmirnovBound_iff_satisfiesHardyBound (f.differentiableOn.comp hΦ hmaps)).mpr ?_⟩
    refine (satisfiesHardyBound_congr_ball fun z hz ↦ ?_).mp (hw.2.2.2 (diskEquiv τ f))
    rw [diskWeight_apply, diskEquiv_apply_of_mem f (mapsTo_diskSymbol hmaps hz),
      apply_diskSymbol τ hmaps hz, Function.comp_apply, div_mul_eq_mul_div, ← mul_assoc,
      mul_div_cancel_right₀ _ (sqrtDeriv_ne_zero (mapsTo_diskSymbol hmaps hz)), mul_comm]

/-- Extracting `DiskHardySpace.InducesWeightedCompOp (diskWeight τ Φ) (diskSymbol τ Φ)` from
`hΦ : InducesCompOp τ Φ`. -/
theorem InducesCompOp.inducesWeightedCompOp {τ Φ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω]
    (hΦ : InducesCompOp τ Φ) :
    DiskHardySpace.InducesWeightedCompOp (diskWeight τ Φ) (diskSymbol τ Φ) :=
  (inducesCompOp_iff_inducesWeightedCompOp τ hΦ.differentiableOn hΦ.mapsTo).mp hΦ

private def compOpFun (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] (Φ : ℂ → ℂ)
    (hΦ : InducesCompOp τ Φ) (f : HardySmirnovSpace τ) : HardySmirnovSpace τ :=
  mkOfDifferentiableOn (f ∘ Φ) (f.differentiableOn.comp hΦ.differentiableOn hΦ.mapsTo)
    (hΦ.satisfiesSmirnovBound f)

/-- **Bounded composition operator** $C_\Phi \colon H^2(\Omega) \to H^2(\Omega)$ acting as
`f ↦ f ∘ Φ` on `Ω`. -/
def compOp (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] (Φ : ℂ → ℂ) (hΦ : InducesCompOp τ Φ) :
    HardySmirnovSpace τ →L[ℂ] HardySmirnovSpace τ where
  toFun := compOpFun τ Φ hΦ
  map_add' f g := ext fun _ hw ↦ by
    change mkOfDifferentiableOn _ _ _ _ = _
    rw [mkOfDifferentiableOn_apply_of_mem _ _ hw, Function.comp_apply, add_apply, add_apply]
    change f _ + g _ = mkOfDifferentiableOn _ _ _ _ + mkOfDifferentiableOn _ _ _ _
    rw [mkOfDifferentiableOn_apply_of_mem _ _ hw, mkOfDifferentiableOn_apply_of_mem _ _ hw]
    rfl
  map_smul' c f := ext fun _ hw ↦ by
    change mkOfDifferentiableOn _ _ _ _ = _
    rw [mkOfDifferentiableOn_apply_of_mem _ _ hw, Function.comp_apply, smul_apply,
      RingHom.id_apply, smul_apply]
    change c * f _ = c * mkOfDifferentiableOn _ _ _ _
    rw [mkOfDifferentiableOn_apply_of_mem _ _ hw]
    rfl
  cont := by
    let W := DiskHardySpace.weightedCompOp (diskWeight τ Φ) (diskSymbol τ Φ)
      hΦ.inducesWeightedCompOp
    have heq : compOpFun τ Φ hΦ = fun f ↦ (diskEquiv τ).symm (W (diskEquiv τ f)) := by
      funext f
      apply ext
      intro w hw
      have hz : invMap τ w ∈ Metric.ball (0 : ℂ) 1 := invMap_mem_ball τ hw
      have hsym : diskSymbol τ Φ (invMap τ w) = invMap τ (Φ w) := by
        rw [diskSymbol_apply, apply_invMap τ hw]
      change mkOfDifferentiableOn (f ∘ Φ) _ _ w = _
      rw [mkOfDifferentiableOn_apply_of_mem _ _ hw, Function.comp_apply,
        diskEquiv_symm_apply_of_mem _ hw,
        DiskHardySpace.weightedCompOp_apply_of_mem _ _ _ _ hz,
        diskEquiv_apply_of_mem f (mapsTo_diskSymbol hΦ.mapsTo hz), diskWeight_apply, hsym,
        apply_invMap τ (hΦ.mapsTo hw)]
      have hne₁ : sqrtDeriv τ (invMap τ w) ≠ 0 := sqrtDeriv_ne_zero hz
      have hne₂ : sqrtDeriv τ (invMap τ (Φ w)) ≠ 0 :=
        sqrtDeriv_ne_zero (invMap_mem_ball τ (hΦ.mapsTo hw))
      field_simp [hne₁, hne₂]
    rw [heq]
    exact (diskEquiv τ).symm.continuous.comp (W.continuous.comp (diskEquiv τ).continuous)

/-- Definitional formula for `compOp` via `mkOfDifferentiableOn`. -/
theorem compOp_def (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] (Φ : ℂ → ℂ)
    (hΦ : InducesCompOp τ Φ) (f : HardySmirnovSpace τ) :
    compOp τ Φ hΦ f =
      mkOfDifferentiableOn (f ∘ Φ) (f.differentiableOn.comp hΦ.differentiableOn hΦ.mapsTo)
        (hΦ.satisfiesSmirnovBound f) := by
  rfl

/-- Pointwise evaluation of `compOp τ Φ hΦ f` inside `Ω`. -/
@[simp, grind =]
theorem compOp_apply_of_mem (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] (Φ : ℂ → ℂ)
    (hΦ : InducesCompOp τ Φ) (f : HardySmirnovSpace τ) {w : ℂ} (hw : w ∈ Ω) :
    compOp τ Φ hΦ f w = f (Φ w) := by
  rw [compOp_def, mkOfDifferentiableOn_apply_of_mem _ _ hw, Function.comp_apply]

/-- Outside `Ω`, `compOp τ Φ hΦ f` vanishes. -/
@[grind =]
theorem compOp_apply_of_notMem (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] (Φ : ℂ → ℂ)
    (hΦ : InducesCompOp τ Φ) (f : HardySmirnovSpace τ) {w : ℂ} (hw : w ∉ Ω) :
    compOp τ Φ hΦ f w = 0 := by
  rw [compOp_def, mkOfDifferentiableOn_apply_of_notMem _ _ hw]

/-- Closed Graph Theorem characterization of `InducesCompOp` for a holomorphic self-map `Φ`. -/
theorem inducesCompOp_iff_exists_clm (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] {Φ : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ Ω) (hmaps : Set.MapsTo Φ Ω Ω) :
    InducesCompOp τ Φ ↔
      ∃ T : HardySmirnovSpace τ →L[ℂ] HardySmirnovSpace τ,
        ∀ (f : HardySmirnovSpace τ) {w : ℂ}, w ∈ Ω → T f w = f (Φ w) := by
  refine ⟨fun h ↦ ⟨compOp τ Φ h, fun f _ hw ↦ compOp_apply_of_mem τ Φ h f hw⟩, ?_⟩
  rintro ⟨T, hT⟩
  exact (inducesCompOp_iff τ Φ).mpr ⟨hΦ, hmaps, fun f ↦
    (satisfiesSmirnovBound_congr fun _ hw ↦ hT f hw).mp (T f).satisfiesSmirnovBound⟩

/-- Uniform norm-bound characterization of `InducesCompOp` for a holomorphic self-map `Φ`. -/
theorem inducesCompOp_iff_exists_norm_bound (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω]
    {Φ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ Ω) (hmaps : Set.MapsTo Φ Ω Ω) :
    InducesCompOp τ Φ ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : HardySmirnovSpace τ) {r : ℝ},
        r ∈ Set.Ioo (0 : ℝ) 1 → smirnovCurveMean τ (f ∘ Φ) r ≤ C * ‖f‖ ^ 2 := by
  constructor
  · intro h
    let T := compOp τ Φ h
    refine ⟨‖T‖ ^ 2, sq_nonneg _, fun f {r} hr ↦ ?_⟩
    have heq : smirnovCurveMean τ (f ∘ Φ) r = smirnovCurveMean τ (T f) r :=
      smirnovCurveMean_congr (fun _ hw ↦ (compOp_apply_of_mem τ Φ h f hw).symm) hr
    rw [heq]
    calc smirnovCurveMean τ (T f) r ≤ ‖T f‖ ^ 2 := smirnovCurveMean_le_norm_sq (T f) hr
      _ ≤ (‖T‖ * ‖f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm f) 2
      _ = ‖T‖ ^ 2 * ‖f‖ ^ 2 := mul_pow _ _ 2
  · rintro ⟨C, _, hC⟩
    exact (inducesCompOp_iff τ Φ).mpr ⟨hΦ, hmaps, fun f ↦
      (satisfiesSmirnovBound_iff _ _).mpr ⟨C * ‖f‖ ^ 2, fun _ hr ↦ hC f hr⟩⟩

/-- The identity map induces a bounded composition operator on `HardySmirnovSpace τ`. -/
theorem inducesCompOp_id (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] : InducesCompOp τ id :=
  (inducesCompOp_iff τ id).mpr
    ⟨differentiableOn_id, Set.mapsTo_id Ω, fun f ↦ f.satisfiesSmirnovBound⟩

/-- The composition operator induced by `id` is the identity continuous linear map `1`. -/
@[simp]
theorem compOp_id (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω]
    {h : InducesCompOp τ id} : compOp τ id h = 1 := by
  ext f w hw
  rw [compOp_apply_of_mem _ _ _ _ hw, id_eq]
  rfl

/-- `InducesCompOp τ` is closed under composition of inducing self-maps of `Ω`. -/
theorem InducesCompOp.comp {τ Φ₁ Φ₂ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω]
    (hΦ₁ : InducesCompOp τ Φ₁) (hΦ₂ : InducesCompOp τ Φ₂) : InducesCompOp τ (Φ₁ ∘ Φ₂) := by
  refine ⟨hΦ₁.1.comp hΦ₂.1 hΦ₂.2.1, hΦ₁.2.1.comp hΦ₂.2.1, fun f ↦ ?_⟩
  refine (satisfiesSmirnovBound_congr fun w hw ↦ ?_).mp (hΦ₂.2.2 (compOp τ Φ₁ hΦ₁ f))
  simp only [Function.comp_apply, compOp_apply_of_mem τ Φ₁ hΦ₁ f (hΦ₂.mapsTo hw)]

/-- Contravariant functoriality of `compOp`:
$C_{\Phi_1 \circ \Phi_2} = C_{\Phi_2} \circ C_{\Phi_1}$. -/
theorem compOp_comp (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] {Φ₁ Φ₂ : ℂ → ℂ}
    (hΦ₁ : InducesCompOp τ Φ₁) (hΦ₂ : InducesCompOp τ Φ₂) :
    compOp τ (Φ₁ ∘ Φ₂) (hΦ₁.comp hΦ₂) = (compOp τ Φ₂ hΦ₂).comp (compOp τ Φ₁ hΦ₁) := by
  ext f w hw
  rw [compOp_apply_of_mem _ _ _ _ hw, Function.comp_apply, ContinuousLinearMap.comp_apply,
    compOp_apply_of_mem _ _ _ _ hw, compOp_apply_of_mem _ _ _ _ (hΦ₂.mapsTo hw)]

/-! ### 2. Unitary Similarity with Disc Weighted Composition and $C$-Symmetry Transport -/

/-- Vector-level isometric similarity:
$V (C_\Phi f) = W_{(\tau' / (\tau' \circ \varphi))^{1/2}, \varphi} (V f)$. -/
theorem diskEquiv_compOp_apply (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] (Φ : ℂ → ℂ)
    (hΦ : InducesCompOp τ Φ) (f : HardySmirnovSpace τ) :
    diskEquiv τ (compOp τ Φ hΦ f) =
      DiskHardySpace.weightedCompOp (diskWeight τ Φ) (diskSymbol τ Φ)
        hΦ.inducesWeightedCompOp (diskEquiv τ f) := by
  ext z hz
  rw [diskEquiv_apply_of_mem _ hz, compOp_apply_of_mem _ _ _ _ (IsRiemannMap.mapsTo hz),
    DiskHardySpace.weightedCompOp_apply_of_mem _ _ _ _ hz,
    diskEquiv_apply_of_mem _ (mapsTo_diskSymbol hΦ.mapsTo hz), apply_diskSymbol τ hΦ.mapsTo hz,
    diskWeight_apply, div_mul_eq_mul_div, ← mul_assoc,
    mul_div_cancel_right₀ _ (sqrtDeriv_ne_zero (mapsTo_diskSymbol hΦ.mapsTo hz)), mul_comm]

/-- **Unitary similarity of $C_\Phi$**: conjugating `compOp τ Φ hΦ` by Duren's unitary equivalence
`diskEquiv τ` yields the weighted composition operator
$W_{(\tau' / (\tau' \circ \varphi))^{1/2}, \varphi}$ on `DiskHardySpace 2`. -/
theorem unitaryConj_diskEquiv_compOp (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] (Φ : ℂ → ℂ)
    (hΦ : InducesCompOp τ Φ) :
    LinearIsometryEquiv.unitaryConj (diskEquiv τ) (compOp τ Φ hΦ) =
      DiskHardySpace.weightedCompOp (diskWeight τ Φ) (diskSymbol τ Φ)
        hΦ.inducesWeightedCompOp := by
  ext g z hz
  rw [LinearIsometryEquiv.unitaryConj_apply, diskEquiv_compOp_apply,
    LinearIsometryEquiv.apply_symm_apply]

/-- Continuous-linear-map composition form of `unitaryConj_diskEquiv_compOp`:
$V C_\Phi V^{-1} = W_{(\tau' / (\tau' \circ \varphi))^{1/2}, \varphi}$ on `DiskHardySpace 2`. -/
theorem conj_diskEquiv_compOp (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] (Φ : ℂ → ℂ)
    (hΦ : InducesCompOp τ Φ) :
    ((diskEquiv τ).toContinuousLinearEquiv : HardySmirnovSpace τ →L[ℂ] DiskHardySpace 2).comp
      ((compOp τ Φ hΦ).comp
        ((diskEquiv τ).symm.toContinuousLinearEquiv :
          DiskHardySpace 2 →L[ℂ] HardySmirnovSpace τ)) =
      DiskHardySpace.weightedCompOp (diskWeight τ Φ) (diskSymbol τ Φ)
        hΦ.inducesWeightedCompOp :=
  unitaryConj_diskEquiv_compOp τ Φ hΦ

/-- Transport of $C$-symmetry from a conjugate-linear isometric equivalence `C` on
`HardySmirnovSpace τ` to `InnerProductSpace.conjConjugation (diskEquiv τ) C` on
`DiskHardySpace 2`. -/
theorem isCSymmetric_compOp_iff_weightedCompOp (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω]
    (Φ : ℂ → ℂ) (hΦ : InducesCompOp τ Φ)
    (C : HardySmirnovSpace τ ≃ₗᵢ⋆[ℂ] HardySmirnovSpace τ) :
    ContinuousLinearMap.IsCSymmetric C (compOp τ Φ hΦ) ↔
      ContinuousLinearMap.IsCSymmetric
        (InnerProductSpace.conjConjugation (diskEquiv τ) C)
        (DiskHardySpace.weightedCompOp (diskWeight τ Φ) (diskSymbol τ Φ)
          hΦ.inducesWeightedCompOp) := by
  rw [← unitaryConj_diskEquiv_compOp τ Φ hΦ]
  refine ⟨ContinuousLinearMap.IsCSymmetric.unitaryConj, fun h ↦ ?_⟩
  have h' := h.unitaryConj (U := (diskEquiv τ).symm)
  have hC : InnerProductSpace.conjConjugation (diskEquiv τ).symm
      (InnerProductSpace.conjConjugation (diskEquiv τ) C) = C :=
    LinearIsometryEquiv.ext fun f ↦ by simp [InnerProductSpace.conjConjugation_apply]
  have hT : LinearIsometryEquiv.unitaryConj (diskEquiv τ).symm
      (LinearIsometryEquiv.unitaryConj (diskEquiv τ) (compOp τ Φ hΦ)) = compOp τ Φ hΦ :=
    ContinuousLinearMap.ext fun f ↦ by simp
  rwa [hC, hT] at h'

/-- Transport of $C$-symmetry between `compOp τ Φ hΦ` with respect to
`InnerProductSpace.conjConjugation (diskEquiv τ).symm C` and its unitarily equivalent disc
weighted composition operator with respect to `C`. -/
theorem isCSymmetric_compOp_iff (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] (Φ : ℂ → ℂ)
    (hΦ : InducesCompOp τ Φ) (C : DiskHardySpace 2 ≃ₗᵢ⋆[ℂ] DiskHardySpace 2) :
    ContinuousLinearMap.IsCSymmetric
      (InnerProductSpace.conjConjugation (diskEquiv τ).symm C) (compOp τ Φ hΦ) ↔
      ContinuousLinearMap.IsCSymmetric C
        (DiskHardySpace.weightedCompOp (diskWeight τ Φ) (diskSymbol τ Φ)
          hΦ.inducesWeightedCompOp) := by
  rw [isCSymmetric_compOp_iff_weightedCompOp τ Φ hΦ]
  have hC : InnerProductSpace.conjConjugation (diskEquiv τ)
      (InnerProductSpace.conjConjugation (diskEquiv τ).symm C) = C :=
    LinearIsometryEquiv.ext fun g ↦ by simp [InnerProductSpace.conjConjugation_apply]
  rw [hC]

/-- `compOp τ Φ hΦ` is complex symmetric if and only if its unitarily equivalent disc weighted
composition operator is complex symmetric. -/
theorem isComplexSymmetric_compOp_iff (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] (Φ : ℂ → ℂ)
    (hΦ : InducesCompOp τ Φ) :
    (compOp τ Φ hΦ).IsComplexSymmetric ↔
      (DiskHardySpace.weightedCompOp (diskWeight τ Φ) (diskSymbol τ Φ)
        hΦ.inducesWeightedCompOp).IsComplexSymmetric := by
  rw [← unitaryConj_diskEquiv_compOp τ Φ hΦ,
    ContinuousLinearMap.isComplexSymmetric_unitaryConj_iff]

private lemma radialMean_two_const_mul (c : ℂ) (h : ℂ → ℂ) (r : ℝ) :
    DiskHardySpace.radialMean 2 (fun z ↦ c * h z) r =
      ‖c‖ ^ 2 * DiskHardySpace.radialMean 2 h r := by
  rw [DiskHardySpace.radialMean_def, DiskHardySpace.radialMean_def, ← integral_const_mul]
  congr 1
  funext θ
  rw [Real.rpow_two, Real.rpow_two, norm_mul, mul_pow]

/-- A constant self-map `fun _ ↦ w₀` (`w₀ ∈ Ω`) satisfies `InducesCompOp` if and only if
`sqrtDeriv τ` satisfies `DiskHardySpace.SatisfiesHardyBound 2`. -/
theorem inducesCompOp_const_iff (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] {w₀ : ℂ}
    (hw₀ : w₀ ∈ Ω) :
    InducesCompOp τ (fun _ ↦ w₀) ↔ DiskHardySpace.SatisfiesHardyBound 2 (sqrtDeriv τ) := by
  constructor
  · intro h
    let f : HardySmirnovSpace τ := (diskEquiv τ).symm (DiskHardySpace.monomial 2 0)
    have hfw₀ : f w₀ ≠ 0 := by
      rw [diskEquiv_symm_apply_of_mem _ hw₀,
        DiskHardySpace.monomial_apply_of_mem 0 (invMap_mem_ball τ hw₀), pow_zero]
      exact div_ne_zero one_ne_zero (sqrtDeriv_ne_zero (invMap_mem_ball τ hw₀))
    rcases (satisfiesSmirnovBound_iff_satisfiesHardyBound (differentiableOn_const (f w₀))).mp
      (h.2.2 f) with ⟨M, hM⟩
    refine ⟨‖f w₀‖⁻¹ ^ 2 * M, fun r hr ↦ ?_⟩
    have h1 : DiskHardySpace.radialMean 2 (sqrtDeriv τ) r =
        ‖f w₀‖⁻¹ ^ 2 * DiskHardySpace.radialMean 2 (fun z ↦ f w₀ * sqrtDeriv τ z) r := by
      rw [radialMean_two_const_mul, ← mul_assoc, ← mul_pow,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hfw₀), one_pow, one_mul]
    rw [h1]
    exact mul_le_mul_of_nonneg_left (hM r hr) (sq_nonneg _)
  · rintro ⟨M, hM⟩
    refine (inducesCompOp_iff τ _).mpr ⟨differentiableOn_const w₀, fun _ _ ↦ hw₀, fun f ↦ ?_⟩
    refine (satisfiesSmirnovBound_iff_satisfiesHardyBound (differentiableOn_const (f w₀))).mpr
      ⟨‖f w₀‖ ^ 2 * M, fun r hr ↦ ?_⟩
    rw [radialMean_two_const_mul]
    exact mul_le_mul_of_nonneg_left (hM r hr) (sq_nonneg _)

/-- Every affine automorphism `w ↦ lam * w + r` (`lam ≠ 0`) mapping `Ω` bijectively onto `Ω`
induces a bounded composition operator on `HardySmirnovSpace τ`. -/
theorem inducesCompOp_of_affine_bijOn (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] {lam r : ℂ}
    (hlam : lam ≠ 0) (hbij : Set.BijOn (fun w ↦ lam * w + r) Ω Ω) :
    InducesCompOp τ (fun w ↦ lam * w + r) := by
  let Φ : ℂ → ℂ := fun w ↦ lam * w + r
  have hΦ_diff : DifferentiableOn ℂ Φ Ω := (differentiableOn_id.const_mul lam).add_const r
  have hφ_aut : IsAutomorphismOn (diskSymbol τ Φ) (Metric.ball (0 : ℂ) 1) :=
    (isAutomorphismOn_iff_disk τ hbij.mapsTo).mp (isAutomorphismOn_iff.mpr ⟨hΦ_diff, hbij⟩)
  obtain ⟨hφ_diff, hφ_bij⟩ := isAutomorphismOn_iff.mp hφ_aut
  obtain ⟨_, _, ψ, hψ_diff, hψ_maps, hleft, hright⟩ :=
    (isAutomorphismOn_iff_exists_holomorphic_inv Metric.isOpen_ball).mp hφ_aut
  obtain ⟨u, a, _, hform⟩ :=
    TauCeti.exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv
      hφ_diff hψ_diff hφ_bij.mapsTo hψ_maps hleft hright
  have ha : ‖(a : ℂ)‖ < 1 := a.norm_lt_one
  have hsub_pos : 0 < 1 - ‖(a : ℂ)‖ := sub_pos.mpr ha
  let F : ℂ → ℂ := fun z ↦ (u : ℂ) * ((z - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * z))
  have hφF : Set.EqOn (diskSymbol τ Φ) F (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
    have hu_eq := hform (Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz))
    rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply, Complex.UnitDisc.coe_mk] at hu_eq
    exact hu_eq
  have hderiv_bdd : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖deriv (diskSymbol τ Φ) z‖ ≤ 2 / (1 - ‖(a : ℂ)‖) ^ 2 := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hden_gt : 1 - ‖(a : ℂ)‖ ≤ ‖1 - starRingEnd ℂ (a : ℂ) * z‖ := by
      have hmul_le : ‖starRingEnd ℂ (a : ℂ) * z‖ ≤ ‖(a : ℂ)‖ := by
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_of_le_one_right (norm_nonneg _) hz1.le
      have htri := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ (a : ℂ) * z)
      rw [norm_one] at htri
      linarith
    have hden_ne : 1 - starRingEnd ℂ (a : ℂ) * z ≠ 0 :=
      norm_ne_zero_iff.mp (hsub_pos.trans_le hden_gt).ne'
    have hdF : HasDerivAt F
        ((u : ℂ) * ((1 - starRingEnd ℂ (a : ℂ) * (a : ℂ)) /
          (1 - starRingEnd ℂ (a : ℂ) * z) ^ 2)) z :=
      (TauCeti.hasDerivAt_unitDiscMoebiusFormula (a : ℂ) z hden_ne).const_mul (u : ℂ)
    have hdφ : deriv (diskSymbol τ Φ) z =
        (u : ℂ) * ((1 - starRingEnd ℂ (a : ℂ) * (a : ℂ)) /
          (1 - starRingEnd ℂ (a : ℂ) * z) ^ 2) :=
      (hdF.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w hw ↦ hφF hw)).deriv
    rw [hdφ, norm_mul, Circle.norm_coe, one_mul, norm_div, norm_pow]
    have hnum_le : ‖1 - starRingEnd ℂ (a : ℂ) * (a : ℂ)‖ ≤ 2 := by
      calc ‖1 - starRingEnd ℂ (a : ℂ) * (a : ℂ)‖
          ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ (a : ℂ) * (a : ℂ)‖ := norm_sub_le _ _
        _ = 1 + ‖(a : ℂ)‖ ^ 2 := by rw [norm_one, norm_mul, Complex.norm_conj, sq]
        _ ≤ 2 := by nlinarith [norm_nonneg (a : ℂ)]
    exact div_le_div₀ (by norm_num) hnum_le (pow_pos hsub_pos 2)
      (pow_le_pow_left₀ hsub_pos.le hden_gt 2)
  refine (inducesCompOp_iff_inducesWeightedCompOp τ hΦ_diff hbij.mapsTo).mpr
    (DiskHardySpace.inducesWeightedCompOp_of_bounded_weight
      (differentiableOn_diskWeight hΦ_diff hbij.mapsTo)
      ⟨Real.sqrt ((2 / (1 - ‖(a : ℂ)‖) ^ 2) / ‖lam‖), fun z hz ↦ ?_⟩
      hφ_diff hφ_bij.mapsTo)
  have hd_lhs : HasDerivAt (fun w ↦ τ (diskSymbol τ Φ w))
      (deriv τ (diskSymbol τ Φ z) * deriv (diskSymbol τ Φ) z) z :=
    (IsRiemannMap.differentiableOn.differentiableAt
      (Metric.isOpen_ball.mem_nhds (hφ_bij.mapsTo hz))).hasDerivAt.comp z
      (hφ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
  have hd_rhs : HasDerivAt (fun w ↦ lam * τ w + r) (lam * deriv τ z) z :=
    ((IsRiemannMap.differentiableOn.differentiableAt
      (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt.const_mul lam).add_const r
  have hchain : deriv τ (diskSymbol τ Φ z) * deriv (diskSymbol τ Φ) z = lam * deriv τ z :=
    hd_lhs.unique (hd_rhs.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w hw ↦
        apply_diskSymbol τ (Φ := Φ) hbij.mapsTo hw))
  have hw_sq : diskWeight τ Φ z ^ 2 = deriv (diskSymbol τ Φ) z / lam := by
    rw [diskWeight_apply, div_pow, sq_sqrtDeriv hz, sq_sqrtDeriv (hφ_bij.mapsTo hz),
      div_eq_div_iff (IsRiemannMap.deriv_ne_zero (hφ_bij.mapsTo hz)) hlam]
    linear_combination -hchain
  have hnorm_sq : ‖diskWeight τ Φ z‖ ^ 2 ≤ (2 / (1 - ‖(a : ℂ)‖) ^ 2) / ‖lam‖ := by
    rw [← norm_pow, hw_sq, norm_div]
    exact div_le_div_of_nonneg_right (hderiv_bdd z hz) (norm_pos_iff.mpr hlam).le
  rw [← Real.sqrt_sq (norm_nonneg (diskWeight τ Φ z))]
  exact Real.sqrt_le_sqrt hnorm_sq

/-! ### 3. Reproducing Kernels, Kernel Adjoints, and Symbol Faithfulness -/

/-- Reproducing kernel $k_u = \overline{\tau'(\tau^{-1}(u))^{-1/2}}\, V^{-1} K_{\tau^{-1}(u)}$ of
`HardySmirnovSpace τ` at `u ∈ Ω`, extended by `0` for `u ∉ Ω`. -/
def reproducingKernel (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] (u : ℂ) : HardySmirnovSpace τ :=
  @dite (HardySmirnovSpace τ) (u ∈ Ω) (Classical.propDecidable _)
    (fun _ ↦ (starRingEnd ℂ (sqrtDeriv τ (invMap τ u)))⁻¹ •
      (diskEquiv τ).symm (DiskHardySpace.reproducingKernel (invMap τ u)))
    (fun _ ↦ 0)

/-- Outside `Ω`, `reproducingKernel τ u` is the zero vector. -/
@[simp]
theorem reproducingKernel_of_notMem (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] {u : ℂ}
    (hu : u ∉ Ω) : reproducingKernel τ u = 0 := by
  simp [reproducingKernel, hu]

/-- Formula for `reproducingKernel τ u` (`u ∈ Ω`) via `diskEquiv τ` and the Szegő kernel. -/
theorem reproducingKernel_eq_of_mem (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] {u : ℂ}
    (hu : u ∈ Ω) :
    reproducingKernel τ u =
      (starRingEnd ℂ (sqrtDeriv τ (invMap τ u)))⁻¹ •
        (diskEquiv τ).symm (DiskHardySpace.reproducingKernel (invMap τ u)) := by
  simp [reproducingKernel, hu]

/-- Pointwise formula for `reproducingKernel τ u w` for `u, w ∈ Ω`. -/
@[simp, grind =]
theorem reproducingKernel_apply_of_mem (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] {u w : ℂ}
    (hu : u ∈ Ω) (hw : w ∈ Ω) :
    reproducingKernel τ u w =
      (starRingEnd ℂ (sqrtDeriv τ (invMap τ u)) * sqrtDeriv τ (invMap τ w) *
        (1 - starRingEnd ℂ (invMap τ u) * invMap τ w))⁻¹ := by
  rw [reproducingKernel_eq_of_mem τ hu, smul_apply, diskEquiv_symm_apply_of_mem _ hw,
    DiskHardySpace.reproducingKernel_apply_of_mem (invMap_mem_ball τ hu) (invMap_mem_ball τ hw)]
  field_simp

/-- Outside `Ω`, `reproducingKernel τ u` evaluates to `0`. -/
@[grind =]
theorem reproducingKernel_apply_of_notMem (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] (u : ℂ)
    {w : ℂ} (hw : w ∉ Ω) : reproducingKernel τ u w = 0 :=
  (reproducingKernel τ u).eq_zero_of_notMem hw

/-- Branch independence of `reproducingKernel τ u w` for any holomorphic square root `s` of
`deriv τ` on `Metric.ball (0 : ℂ) 1`. -/
theorem reproducingKernel_eq_of_sq_eq_deriv {τ s : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω]
    (hs : DifferentiableOn ℂ s (Metric.ball (0 : ℂ) 1))
    (hsq : ∀ z ∈ Metric.ball (0 : ℂ) 1, s z ^ 2 = deriv τ z)
    {u w : ℂ} (hu : u ∈ Ω) (hw : w ∈ Ω) :
    reproducingKernel τ u w =
      (starRingEnd ℂ (s (invMap τ u)) * s (invMap τ w) *
        (1 - starRingEnd ℂ (invMap τ u) * invMap τ w))⁻¹ := by
  rw [reproducingKernel_apply_of_mem τ hu hw]
  rcases eqOn_or_eqOn_neg_sqrtDeriv (τ := τ) hs hsq with heq | hneg
  · rw [heq (invMap_mem_ball τ hu), heq (invMap_mem_ball τ hw)]
  · rw [hneg (invMap_mem_ball τ hu), hneg (invMap_mem_ball τ hw), Pi.neg_apply, Pi.neg_apply,
      map_neg, neg_mul_neg]

/-- Reproducing identity $\langle k_u, f \rangle_{H^2(\Omega)} = f(u)$ for all $u \in \mathbb{C}$.
-/
@[simp]
theorem inner_reproducingKernel_left {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] (u : ℂ)
    (f : HardySmirnovSpace τ) : ⟪reproducingKernel τ u, f⟫_ℂ = f u := by
  by_cases hu : u ∈ Ω
  · rw [reproducingKernel_eq_of_mem τ hu, inner_def, (diskEquiv τ).map_smul, inner_smul_left,
      LinearIsometryEquiv.apply_symm_apply,
      DiskHardySpace.inner_reproducingKernel_left (invMap_mem_ball τ hu),
      diskEquiv_apply_of_mem f (invMap_mem_ball τ hu), apply_invMap τ hu, map_inv₀,
      RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm (f u), ← mul_assoc,
      inv_mul_cancel₀ (sqrtDeriv_ne_zero (invMap_mem_ball τ hu)), one_mul]
  · rw [reproducingKernel_of_notMem τ hu, inner_zero_left, f.eq_zero_of_notMem hu]

/-- Conjugate reproducing identity $\langle f, k_u \rangle_{H^2(\Omega)} = \overline{f(u)}$. -/
@[simp]
theorem inner_reproducingKernel_right {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] (u : ℂ)
    (f : HardySmirnovSpace τ) : ⟪f, reproducingKernel τ u⟫_ℂ = starRingEnd ℂ (f u) := by
  rw [← inner_conj_symm, inner_reproducingKernel_left]

/-- `unitDiscEquiv` carries `reproducingKernel id u` to `DiskHardySpace.reproducingKernel u`. -/
@[simp]
theorem unitDiscEquiv_reproducingKernel (u : ℂ) :
    unitDiscEquiv (reproducingKernel id u) = DiskHardySpace.reproducingKernel u := by
  refine ext_inner_right ℂ fun g ↦ ?_
  rw [unitDiscEquiv.inner_map_eq_flip, inner_reproducingKernel_left]
  by_cases hu : u ∈ Metric.ball (0 : ℂ) 1
  · rw [unitDiscEquiv_symm_apply_of_mem g hu, DiskHardySpace.inner_reproducingKernel_left hu]
  · rw [DiskHardySpace.reproducingKernel_of_notMem hu, inner_zero_left,
      (unitDiscEquiv.symm g).eq_zero_of_notMem hu]

/-- For `τ = id`, `reproducingKernel id u z = (1 - conj u * z)⁻¹` on `Metric.ball (0 : ℂ) 1`. -/
theorem reproducingKernel_id_apply_of_mem {u z : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    reproducingKernel id u z = (1 - starRingEnd ℂ u * z)⁻¹ := by
  rw [← unitDiscEquiv_apply_of_mem (reproducingKernel id u) hz, unitDiscEquiv_reproducingKernel,
    DiskHardySpace.reproducingKernel_apply_of_mem hu hz]

/-- The complex linear span of `{reproducingKernel τ u | u ∈ Ω}` is norm-dense in
`HardySmirnovSpace τ`. -/
theorem dense_span_reproducingKernel (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] :
    Dense (Submodule.span ℂ (reproducingKernel τ '' Ω) : Set (HardySmirnovSpace τ)) := by
  let S : Submodule ℂ (HardySmirnovSpace τ) := Submodule.span ℂ (reproducingKernel τ '' Ω)
  change Dense (S : Set (HardySmirnovSpace τ))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro f hf
  ext u hu
  rw [zero_apply, ← inner_reproducingKernel_left u f]
  exact (Submodule.mem_orthogonal S f).mp hf (reproducingKernel τ u)
    (Submodule.subset_span ⟨u, hu, rfl⟩)

/-- Squared norm $\|k_u\|_{H^2(\Omega)}^2 = (|\tau'(\tau^{-1}(u))|\, (1 - |\tau^{-1}(u)|^2))^{-1}$
for `u ∈ Ω`. -/
theorem norm_reproducingKernel_sq (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] {u : ℂ}
    (hu : u ∈ Ω) :
    ‖reproducingKernel τ u‖ ^ 2 = (‖deriv τ (invMap τ u)‖ * (1 - ‖invMap τ u‖ ^ 2))⁻¹ := by
  rw [reproducingKernel_eq_of_mem τ hu, norm_smul, mul_pow, norm_inv, Complex.norm_conj,
    LinearIsometryEquiv.norm_map, DiskHardySpace.norm_reproducingKernel_sq (invMap_mem_ball τ hu),
    inv_pow, norm_sqrtDeriv_sq (invMap_mem_ball τ hu), mul_inv]

/-- Exact norm of `reproducingKernel τ u` at `u ∈ Ω`. -/
theorem norm_reproducingKernel (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] {u : ℂ} (hu : u ∈ Ω) :
    ‖reproducingKernel τ u‖ =
      Real.sqrt ((‖deriv τ (invMap τ u)‖ * (1 - ‖invMap τ u‖ ^ 2))⁻¹) := by
  rw [← Real.sqrt_sq (norm_nonneg (reproducingKernel τ u)), norm_reproducingKernel_sq τ hu]

/-- Every reproducing kernel `reproducingKernel τ u` (`u ∈ Ω`) is nonzero in
`HardySmirnovSpace τ`. -/
theorem reproducingKernel_ne_zero (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] {u : ℂ}
    (hu : u ∈ Ω) : reproducingKernel τ u ≠ 0 := by
  have hz1 : ‖invMap τ u‖ < 1 := mem_ball_zero_iff.mp (invMap_mem_ball τ hu)
  have hd_pos : 0 < ‖deriv τ (invMap τ u)‖ :=
    norm_pos_iff.mpr (IsRiemannMap.deriv_ne_zero (invMap_mem_ball τ hu))
  have h1_pos : 0 < 1 - ‖invMap τ u‖ ^ 2 := by nlinarith [norm_nonneg (invMap τ u)]
  rw [← norm_pos_iff, norm_reproducingKernel τ hu]
  exact Real.sqrt_pos.mpr (inv_pos.mpr (mul_pos hd_pos h1_pos))

/-- Every reproducing kernel `reproducingKernel τ u` (`u ∈ Ω`) vanishes nowhere on `Ω`. -/
theorem reproducingKernel_apply_ne_zero (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] {u w : ℂ}
    (hu : u ∈ Ω) (hw : w ∈ Ω) : reproducingKernel τ u w ≠ 0 := by
  rw [reproducingKernel_apply_of_mem τ hu hw]
  have hu1 : ‖invMap τ u‖ < 1 := mem_ball_zero_iff.mp (invMap_mem_ball τ hu)
  have hw1 : ‖invMap τ w‖ < 1 := mem_ball_zero_iff.mp (invMap_mem_ball τ hw)
  have hprod_lt : ‖starRingEnd ℂ (invMap τ u) * invMap τ w‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg (invMap τ u), norm_nonneg (invMap τ w)]
  have hden3 : 1 - starRingEnd ℂ (invMap τ u) * invMap τ w ≠ 0 := fun h0 ↦ by
    have h1 : starRingEnd ℂ (invMap τ u) * invMap τ w = 1 := (sub_eq_zero.mp h0).symm
    rw [h1, norm_one] at hprod_lt
    exact lt_irrefl 1 hprod_lt
  exact inv_ne_zero (mul_ne_zero
    (mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr (sqrtDeriv_ne_zero (invMap_mem_ball τ hu)))
      (sqrtDeriv_ne_zero (invMap_mem_ball τ hw)))
    hden3)

/-- The reproducing-kernel map `u ↦ reproducingKernel τ u` is injective on `Ω`. -/
theorem reproducingKernel_injOn (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] :
    Set.InjOn (reproducingKernel τ) Ω := by
  intro u hu v hv huv
  have hdisk := congrArg (diskEquiv τ) huv
  rw [reproducingKernel_eq_of_mem τ hu, reproducingKernel_eq_of_mem τ hv,
    (diskEquiv τ).map_smul, (diskEquiv τ).map_smul,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply] at hdisk
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have heval0 := DFunLike.congr_fun hdisk 0
  simp only [DiskHardySpace.smul_apply,
    DiskHardySpace.reproducingKernel_apply_of_mem (invMap_mem_ball τ hu) h0,
    DiskHardySpace.reproducingKernel_apply_of_mem (invMap_mem_ball τ hv) h0,
    mul_zero, sub_zero, inv_one, mul_one] at heval0
  have hcu_ne : (starRingEnd ℂ (sqrtDeriv τ (invMap τ u)))⁻¹ ≠ 0 :=
    inv_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr (sqrtDeriv_ne_zero (invMap_mem_ball τ hu)))
  rw [← heval0] at hdisk
  have hinv_eq : invMap τ u = invMap τ v :=
    DiskHardySpace.reproducingKernel_injective_on_ball (invMap_mem_ball τ hu) (invMap_mem_ball τ hv)
      ((smul_right_inj hcu_ne).mp hdisk)
  rw [← apply_invMap τ hu, ← apply_invMap τ hv, hinv_eq]

/-- Adjoint action of a bounded composition operator on reproducing kernels:
$C_\Phi^* k_u = k_{\Phi(u)}$ for every $u \in \Omega$. -/
@[simp]
theorem adjoint_compOp_reproducingKernel (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω]
    (Φ : ℂ → ℂ) (hΦ : InducesCompOp τ Φ) {u : ℂ} (hu : u ∈ Ω) :
    (compOp τ Φ hΦ).adjoint (reproducingKernel τ u) = reproducingKernel τ (Φ u) := by
  refine ext_inner_right ℂ fun f ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_reproducingKernel_left,
    compOp_apply_of_mem τ Φ hΦ f hu, inner_reproducingKernel_left]

/-- Two bounded composition operators on `HardySmirnovSpace τ` coincide if and only if their
symbols agree on `Ω`. -/
theorem compOp_eq_compOp_iff (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] {Φ₁ Φ₂ : ℂ → ℂ}
    (hΦ₁ : InducesCompOp τ Φ₁) (hΦ₂ : InducesCompOp τ Φ₂) :
    compOp τ Φ₁ hΦ₁ = compOp τ Φ₂ hΦ₂ ↔ Set.EqOn Φ₁ Φ₂ Ω := by
  constructor
  · intro heq u hu
    have hadj := DFunLike.congr_fun (congrArg ContinuousLinearMap.adjoint heq)
      (reproducingKernel τ u)
    rw [adjoint_compOp_reproducingKernel τ Φ₁ hΦ₁ hu,
      adjoint_compOp_reproducingKernel τ Φ₂ hΦ₂ hu] at hadj
    exact reproducingKernel_injOn τ (hΦ₁.mapsTo hu) (hΦ₂.mapsTo hu) hadj
  · intro heq
    ext f w hw
    rw [compOp_apply_of_mem _ _ _ _ hw, compOp_apply_of_mem _ _ _ _ hw, heq hw]

/-- `compOp τ Φ hΦ = 1` if and only if `Φ` agrees with `id` on `Ω`. -/
theorem compOp_eq_one_iff (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] {Φ : ℂ → ℂ}
    (hΦ : InducesCompOp τ Φ) : compOp τ Φ hΦ = 1 ↔ Set.EqOn Φ id Ω := by
  rw [← compOp_id τ (h := inducesCompOp_id τ), compOp_eq_compOp_iff τ hΦ (inducesCompOp_id τ)]

/-- The Hilbert-space adjoint $C_\Phi^*$ of a bounded composition operator is never the zero
operator on `HardySmirnovSpace τ`. -/
theorem adjoint_compOp_ne_zero (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] (Φ : ℂ → ℂ)
    (hΦ : InducesCompOp τ Φ) : (compOp τ Φ hΦ).adjoint ≠ 0 := by
  obtain ⟨u, hu⟩ := IsRiemannMap.nonempty τ
  intro h0
  have hku : (compOp τ Φ hΦ).adjoint (reproducingKernel τ u) = 0 := by rw [h0]; rfl
  rw [adjoint_compOp_reproducingKernel τ Φ hΦ hu] at hku
  exact reproducingKernel_ne_zero τ (hΦ.mapsTo hu) hku

/-- A bounded composition operator $C_\Phi$ is never the zero operator on `HardySmirnovSpace τ`. -/
theorem compOp_ne_zero (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] (Φ : ℂ → ℂ)
    (hΦ : InducesCompOp τ Φ) : compOp τ Φ hΦ ≠ 0 :=
  fun h0 ↦ adjoint_compOp_ne_zero τ Φ hΦ (by rw [h0, map_zero])

/-- If $C_\Phi^* = \lambda C_{\Phi'}$ on `HardySmirnovSpace τ`, then $\lambda \neq 0$. -/
theorem scalar_ne_zero_of_adjoint_compOp_eq_smul (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω]
    {Φ Φ' : ℂ → ℂ} (hΦ : InducesCompOp τ Φ) (hΦ' : InducesCompOp τ Φ') {lam : ℂ}
    (h : (compOp τ Φ hΦ).adjoint = lam • compOp τ Φ' hΦ') : lam ≠ 0 := by
  rintro rfl
  rw [zero_smul] at h
  exact adjoint_compOp_ne_zero τ Φ hΦ h

/-! ### 4. Interior Fixed-Point Conjecture for Complex Symmetric Composition Operators -/

/-- **Interior fixed-point conjecture for a specific planar domain** `Ω ⊆ ℂ`: if `Ω` is bounded,
then for every Riemann map `τ` onto `Ω` and every non-automorphic holomorphic self-map `Φ` of `Ω`
inducing a complex symmetric composition operator $C_\Phi$ on $H^2(\Omega)$, `Φ` has an interior
fixed point `w ∈ Ω` (Fávaro, Hai, Pellegrino, and Severiano, *J. Math. Anal. Appl.* 514 (2022),
126391, Conjecture; proved for $\Omega = \mathbb{D}$ by Bourdon and Noor, *J. Math. Anal. Appl.*
429 (2015), 105–110, Proposition, p. 106). -/
def ComplexSymmetricFixedPointConjectureFor (Ω : Set ℂ) : Prop :=
  Bornology.IsBounded Ω →
    ∀ (τ : ℂ → ℂ) [IsRiemannMap τ Ω] (Φ : ℂ → ℂ) (hΦ : InducesCompOp τ Φ),
      ¬ IsAutomorphismOn Φ Ω → (compOp τ Φ hΦ).IsComplexSymmetric → ∃ w ∈ Ω, Φ w = w

/-- Definitional equality for `ComplexSymmetricFixedPointConjectureFor`. -/
theorem complexSymmetricFixedPointConjectureFor_def (Ω : Set ℂ) :
    ComplexSymmetricFixedPointConjectureFor Ω =
      (Bornology.IsBounded Ω →
        ∀ (τ : ℂ → ℂ) [IsRiemannMap τ Ω] (Φ : ℂ → ℂ) (hΦ : InducesCompOp τ Φ),
          ¬ IsAutomorphismOn Φ Ω → (compOp τ Φ hΦ).IsComplexSymmetric → ∃ w ∈ Ω, Φ w = w) := by
  rfl

/-- Unfolding characterization of `ComplexSymmetricFixedPointConjectureFor`. -/
@[simp]
theorem complexSymmetricFixedPointConjectureFor_iff {Ω : Set ℂ} :
    ComplexSymmetricFixedPointConjectureFor Ω ↔
      (Bornology.IsBounded Ω →
        ∀ (τ : ℂ → ℂ) [IsRiemannMap τ Ω] (Φ : ℂ → ℂ) (hΦ : InducesCompOp τ Φ),
          ¬ IsAutomorphismOn Φ Ω → (compOp τ Φ hΦ).IsComplexSymmetric → ∃ w ∈ Ω, Φ w = w) := by
  rfl

/-- Conditional elimination of `ComplexSymmetricFixedPointConjectureFor Ω` on a bounded domain. -/
theorem ComplexSymmetricFixedPointConjectureFor.apply {Ω : Set ℂ}
    (hconj : ComplexSymmetricFixedPointConjectureFor Ω)
    (hbdd : Bornology.IsBounded Ω) (τ : ℂ → ℂ) [IsRiemannMap τ Ω] (Φ : ℂ → ℂ)
    (hΦ : InducesCompOp τ Φ) (hnotAut : ¬ IsAutomorphismOn Φ Ω)
    (hsym : (compOp τ Φ hΦ).IsComplexSymmetric) :
    ∃ w ∈ Ω, Φ w = w := by
  exact hconj hbdd τ Φ hΦ hnotAut hsym

/-- **Interior fixed-point conjecture for complex symmetric composition operators on bounded
Hardy–Smirnov spaces**: on every bounded open simply connected planar domain $\Omega \subsetneq
\mathbb{C}$, every non-automorphic holomorphic self-map $\Phi \colon \Omega \to \Omega$ whose
composition operator $C_\Phi$ is bounded and complex symmetric on $H^2(\Omega)$ fixes at least one
point in $\Omega$ (Fávaro, Hai, Pellegrino, and Severiano, *J. Math. Anal. Appl.* 514 (2022),
126391). -/
def ComplexSymmetricFixedPointConjecture : Prop :=
  ∀ Ω : Set ℂ, ComplexSymmetricFixedPointConjectureFor Ω

/-- Definitional equality for `ComplexSymmetricFixedPointConjecture`. -/
theorem complexSymmetricFixedPointConjecture_def :
    ComplexSymmetricFixedPointConjecture =
      ∀ Ω : Set ℂ, ComplexSymmetricFixedPointConjectureFor Ω := by
  rfl

/-- Unfolding characterization of `ComplexSymmetricFixedPointConjecture`. -/
@[simp]
theorem complexSymmetricFixedPointConjecture_iff :
    ComplexSymmetricFixedPointConjecture ↔
      ∀ Ω : Set ℂ, ComplexSymmetricFixedPointConjectureFor Ω := by
  rfl

/-- Conditional specialization of `ComplexSymmetricFixedPointConjecture` to a bounded domain `Ω`
with Riemann map `τ` and non-automorphic complex symmetric symbol `Φ`. -/
theorem ComplexSymmetricFixedPointConjecture.apply
    (hconj : ComplexSymmetricFixedPointConjecture) {Ω : Set ℂ}
    (hbdd : Bornology.IsBounded Ω) (τ : ℂ → ℂ) [IsRiemannMap τ Ω] (Φ : ℂ → ℂ)
    (hΦ : InducesCompOp τ Φ) (hnotAut : ¬ IsAutomorphismOn Φ Ω)
    (hsym : (compOp τ Φ hΦ).IsComplexSymmetric) :
    ∃ w ∈ Ω, Φ w = w := by
  exact hconj Ω hbdd τ Φ hΦ hnotAut hsym

/-- No map agreeing on `Ω` with a constant can be a holomorphic automorphism of a Riemann-map
target domain `Ω`. -/
theorem not_isAutomorphismOn_of_eqOn_const (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω]
    {Φ : ℂ → ℂ} {w₀ : ℂ} (hΦ : Set.EqOn Φ (fun _ ↦ w₀) Ω) :
    ¬ IsAutomorphismOn Φ Ω := by
  intro haut
  obtain ⟨_, hbij⟩ := isAutomorphismOn_iff.mp haut
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hhalf : (2⁻¹ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have hτ0 : τ 0 ∈ Ω := IsRiemannMap.mapsTo h0
  have hτhalf : τ 2⁻¹ ∈ Ω := IsRiemannMap.mapsTo hhalf
  have heq : Φ (τ 0) = Φ (τ 2⁻¹) := by rw [hΦ hτ0, hΦ hτhalf]
  have h0_eq : (0 : ℂ) = 2⁻¹ := IsRiemannMap.injOn h0 hhalf (hbij.injOn hτ0 hτhalf heq)
  norm_num at h0_eq

/-- Unconditional verification of non-automorphicity and interior fixed-point existence for any
self-map `Φ` agreeing on `Ω` with a constant `w₀ ∈ Ω`. -/
theorem exists_fixedPoint_of_eqOn_const (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω]
    {Φ : ℂ → ℂ} {w₀ : ℂ} (hw₀ : w₀ ∈ Ω) (hΦ : Set.EqOn Φ (fun _ ↦ w₀) Ω) :
    ¬ IsAutomorphismOn Φ Ω ∧ ∃ w ∈ Ω, Φ w = w :=
  ⟨not_isAutomorphismOn_of_eqOn_const τ hΦ, w₀, hw₀, hΦ hw₀⟩

/-- Unconditional base case for constant self-maps `fun _ ↦ w₀` (`w₀ ∈ Ω`): every constant
self-map is non-automorphic on `Ω` and fixes `w₀ ∈ Ω`. -/
theorem exists_fixedPoint_const (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω]
    {w₀ : ℂ} (hw₀ : w₀ ∈ Ω) :
    ¬ IsAutomorphismOn (fun _ ↦ w₀) Ω ∧ ∃ w ∈ Ω, (fun _ : ℂ ↦ w₀) w = w :=
  exists_fixedPoint_of_eqOn_const τ hw₀ (Set.eqOn_refl _ Ω)

end Complex.HardySmirnovSpace

end
