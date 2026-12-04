module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_4P3.ModulatedGroup
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Group.TypeTags
import TauCeti.MeasureTheory.Measure.Count.Topology
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Rapid Decay and Absolute Convergence of Mellin Transforms on Modulated Groups

Formalizes **Lemma B.4.4.8** and supporting harmonic analysis on modulated locally compact abelian
groups and modulated abelian Lie groups `ModulatedAbelianLie N F = (Fin N → Circle) × F × ℝ≥0ˣ`:

* Smooth coordinate parametrization (`expPosReal`, `logPosReal`, `abelianLieCoordPullback`) and
  smooth compactly supported test functions `IsSmoothCompactlySupportedLie`, closed under
  `0`, `+`, `-`, `c • ·`, and norm twists `‖g‖ ^ a`.
* General Mellin transforms `modulatedMellin μ φ c`, quotient orthogonality / vanishing
  (`modulatedMellin_eq_zero_of_nontrivial_on_subgroup`), and quotient descent
  (`modulatedMellin_quotient_map`, `modulatedMellin_quotient_haar`,
  `modulatedMellin_quotient_equiv`).
* Canonical product Haar measure `abelianLieHaar N F`, explicit coordinate formula (B.4.4.18)
  `modulatedMellin_abelianLie_eq_sum_integral`, and uniform vertical-strip rapid decay
  `exists_strip_rapid_decay_modulatedMellin`.
* Polynomial strip density `HasPolynomialStripDensity` (footnotes 25–26) and **Lemma B.4.4.8**
  (`summable_norm_modulatedMellin_of_hasPolynomialStripDensity`,
  `summable_norm_modulatedMellin_abelianLie`), plus concrete witnesses on
  `ModulatedAbelianLie 1 (Multiplicative (ZMod 2))` (`witnessLieBump`, `witnessCharLattice`).
-/

public section
noncomputable section

namespace NumberTheory.HeckeAnalytic

open MeasureTheory Complex Real Set Filter Topology
open scoped NNReal ENNReal ContDiff Interval

/-! ### 1. Exponential Parametrization and Smooth Compactly Supported Functions -/

/-- The smooth exponential map `u ↦ exp u` from `ℝ` onto `ℝ≥0ˣ`. -/
def expPosReal (u : ℝ) : ℝ≥0ˣ :=
  Units.mk0 (Real.toNNReal (Real.exp u)) (Real.toNNReal_pos.mpr (Real.exp_pos u)).ne'

@[simp] theorem coe_expPosReal (u : ℝ) : ((expPosReal u : ℝ≥0) : ℝ) = Real.exp u := by
  simp [expPosReal, (Real.exp_pos u).le]

@[simp] theorem expPosReal_zero : expPosReal 0 = 1 := Units.ext <| NNReal.eq <| by simp

@[simp] theorem expPosReal_add (u v : ℝ) : expPosReal (u + v) = expPosReal u * expPosReal v :=
  Units.ext <| NNReal.eq <| by simp [Real.exp_add]

@[simp] theorem expPosReal_neg (u : ℝ) : expPosReal (-u) = (expPosReal u)⁻¹ := by
  apply mul_left_cancel (a := expPosReal u)
  rw [← expPosReal_add, add_neg_cancel, expPosReal_zero, mul_inv_cancel]

/-- The inverse logarithm map `t ↦ log t` from `ℝ≥0ˣ` to `ℝ`. -/
def logPosReal (t : ℝ≥0ˣ) : ℝ := Real.log ((t : ℝ≥0) : ℝ)

theorem logPosReal_def (t : ℝ≥0ˣ) : logPosReal t = Real.log ((t : ℝ≥0) : ℝ) := (rfl)

@[simp] theorem logPosReal_one : logPosReal 1 = 0 := by simp [logPosReal]

@[simp] theorem logPosReal_mul (s t : ℝ≥0ˣ) :
    logPosReal (s * t) = logPosReal s + logPosReal t := by
  have hs : ((s : ℝ≥0) : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr s.ne_zero)).ne'
  have ht : ((t : ℝ≥0) : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr t.ne_zero)).ne'
  simp [logPosReal, Real.log_mul hs ht]

@[simp] theorem logPosReal_inv (t : ℝ≥0ˣ) : logPosReal t⁻¹ = -logPosReal t := by
  simp [logPosReal]

theorem rpow_eq_exp_mul_logPosReal (t : ℝ≥0ˣ) (a : ℝ) :
    ((t : ℝ≥0) : ℝ) ^ a = Real.exp (a * logPosReal t) := by
  have ht : 0 < ((t : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr t.ne_zero)
  rw [Real.rpow_def_of_pos ht, mul_comm, logPosReal]

@[simp] theorem logPosReal_expPosReal (u : ℝ) : logPosReal (expPosReal u) = u := by
  simp [logPosReal]

@[simp] theorem expPosReal_logPosReal (t : ℝ≥0ˣ) : expPosReal (logPosReal t) = t :=
  Units.ext <| NNReal.eq <| by
    simp [logPosReal, Real.exp_log (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr t.ne_zero))]

/-- Homeomorphism `ℝ ≃ₜ ℝ≥0ˣ` given by `expPosReal` and `logPosReal`. -/
def expPosRealHomeomorph : ℝ ≃ₜ ℝ≥0ˣ where
  toFun := expPosReal
  invFun := logPosReal
  left_inv := logPosReal_expPosReal
  right_inv := expPosReal_logPosReal
  continuous_toFun :=
    Units.isEmbedding_val₀.continuous_iff.mpr (continuous_real_toNNReal.comp Real.continuous_exp)
  continuous_invFun :=
    Real.continuousOn_log.comp_continuous (NNReal.continuous_coe.comp Units.continuous_val)
      fun t ↦ (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr t.ne_zero)).ne'

@[simp] theorem expPosRealHomeomorph_apply (u : ℝ) : expPosRealHomeomorph u = expPosReal u := (rfl)
@[simp] theorem expPosRealHomeomorph_symm_apply (t : ℝ≥0ˣ) :
    expPosRealHomeomorph.symm t = logPosReal t := (rfl)

/-- Continuous group isomorphism `Multiplicative ℝ ≃ₜ* ℝ≥0ˣ` induced by `expPosReal`. -/
def expPosRealMulEquiv : Multiplicative ℝ ≃ₜ* ℝ≥0ˣ where
  toFun x := expPosReal (Multiplicative.toAdd x)
  invFun t := Multiplicative.ofAdd (logPosReal t)
  left_inv _ := by simp
  right_inv _ := by simp
  map_mul' _ _ := by simp [toAdd_mul]
  continuous_toFun := expPosRealHomeomorph.continuous
  continuous_invFun := expPosRealHomeomorph.symm.continuous

@[simp] theorem expPosRealMulEquiv_apply (x : Multiplicative ℝ) :
    expPosRealMulEquiv x = expPosReal (Multiplicative.toAdd x) := (rfl)
@[simp] theorem expPosRealMulEquiv_symm_apply (t : ℝ≥0ˣ) :
    expPosRealMulEquiv.symm t = Multiplicative.ofAdd (logPosReal t) := (rfl)

/-- Coordinate pullback of `φ : ModulatedAbelianLie N F → ℂ` at component `x : F` along
`(θ, u) ↦ (fun i ↦ Circle.exp (2 * π * θ i), x, expPosReal u)`. -/
def abelianLieCoordPullback {N : ℕ} {F : Type*} (φ : ModulatedAbelianLie N F → ℂ) (x : F)
    (p : (Fin N → ℝ) × ℝ) : ℂ :=
  φ (fun i ↦ Circle.exp (2 * Real.pi * p.1 i), x, expPosReal p.2)

@[simp] theorem abelianLieCoordPullback_apply {N : ℕ} {F : Type*} (φ : ModulatedAbelianLie N F → ℂ)
    (x : F) (θ : Fin N → ℝ) (u : ℝ) :
    abelianLieCoordPullback φ x (θ, u) =
      φ (fun i ↦ Circle.exp (2 * Real.pi * θ i), x, expPosReal u) := (rfl)

/-- Smooth compactly supported test functions `φ ∈ D(G)` on `ModulatedAbelianLie N F`:
`φ` has compact support and for each `x : F`, its `(θ, u)`-pullback is `C^∞` on `(Fin N → ℝ) × ℝ`.
-/
structure IsSmoothCompactlySupportedLie {N : ℕ} {F : Type*} [TopologicalSpace F]
    (φ : ModulatedAbelianLie N F → ℂ) : Prop where
  /-- Smoothness of the coordinate pullback on each connected component. -/
  contDiff_pullback : ∀ x : F, ContDiff ℝ ∞ (abelianLieCoordPullback φ x)
  /-- Compact topological support on `ModulatedAbelianLie N F`. -/
  hasCompactSupport : HasCompactSupport φ

section SmoothClosure

variable {N : ℕ} {F : Type*} [TopologicalSpace F]

theorem IsSmoothCompactlySupportedLie.zero :
    IsSmoothCompactlySupportedLie (0 : ModulatedAbelianLie N F → ℂ) :=
  ⟨fun _ ↦ contDiff_const, HasCompactSupport.zero⟩
theorem IsSmoothCompactlySupportedLie.add {φ ψ : ModulatedAbelianLie N F → ℂ}
    (hφ : IsSmoothCompactlySupportedLie φ) (hψ : IsSmoothCompactlySupportedLie ψ) :
    IsSmoothCompactlySupportedLie (φ + ψ) :=
  ⟨fun x ↦ (hφ.contDiff_pullback x).add (hψ.contDiff_pullback x),
    hφ.hasCompactSupport.add hψ.hasCompactSupport⟩
theorem IsSmoothCompactlySupportedLie.neg {φ : ModulatedAbelianLie N F → ℂ}
    (hφ : IsSmoothCompactlySupportedLie φ) : IsSmoothCompactlySupportedLie (-φ) :=
  ⟨fun x ↦ (hφ.contDiff_pullback x).neg, hφ.hasCompactSupport.neg⟩
theorem IsSmoothCompactlySupportedLie.sub {φ ψ : ModulatedAbelianLie N F → ℂ}
    (hφ : IsSmoothCompactlySupportedLie φ) (hψ : IsSmoothCompactlySupportedLie ψ) :
    IsSmoothCompactlySupportedLie (φ - ψ) :=
  ⟨fun x ↦ (hφ.contDiff_pullback x).sub (hψ.contDiff_pullback x),
    hφ.hasCompactSupport.sub hψ.hasCompactSupport⟩
theorem IsSmoothCompactlySupportedLie.smul (c : ℂ) {φ : ModulatedAbelianLie N F → ℂ}
    (hφ : IsSmoothCompactlySupportedLie φ) : IsSmoothCompactlySupportedLie (c • φ) :=
  ⟨fun x ↦ contDiff_const.smul (hφ.contDiff_pullback x), hφ.hasCompactSupport.smul_left⟩

/-- Every function satisfying `IsSmoothCompactlySupportedLie` is continuous when `F` is discrete. -/
theorem IsSmoothCompactlySupportedLie.continuous [DiscreteTopology F]
    {φ : ModulatedAbelianLie N F → ℂ} (hφ : IsSmoothCompactlySupportedLie φ) : Continuous φ := by
  have hsingle : IsOpenQuotientMap (fun t : ℝ ↦ Circle.exp (2 * Real.pi * t)) :=
    let hm : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ (2 * Real.pi) Real.two_pi_pos.ne'
    ⟨Function.Surjective.comp (fun z ↦ ⟨Complex.arg (z : ℂ), Circle.exp_arg z⟩) hm.surjective,
      Circle.exp.continuous.comp hm.continuous,
      Circle.isCoveringMap_exp.isOpenMap.comp hm.isOpenMap⟩
  have h2open : IsOpenQuotientMap (fun r : F × ℝ ↦ (r.1, expPosReal r.2)) :=
    let e := (Homeomorph.refl F).prodCongr expPosRealHomeomorph
    ⟨e.surjective, e.continuous, e.isOpenMap⟩
  rw [((IsOpenQuotientMap.piMap fun _ : Fin N ↦ hsingle).prodMap
    h2open).isQuotientMap.continuous_iff, continuous_iff_continuousAt]
  rintro ⟨θ, x, u⟩
  have hnhds : {p : (Fin N → ℝ) × F × ℝ | p.2.1 = x} ∈ 𝓝 (θ, x, u) :=
    ((isOpen_discrete ({x} : Set F)).preimage (continuous_fst.comp continuous_snd)).mem_nhds rfl
  exact ((hφ.contDiff_pullback x).continuous.continuousAt.comp
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousAt).congr
    (Filter.eventuallyEq_of_mem hnhds fun p hp ↦ by have hpx : p.2.1 = x := hp; rw [← hpx]; rfl)

/-- Twisting by a real power `‖g‖ ^ a` of the group norm preserves `IsSmoothCompactlySupportedLie`.
-/
theorem IsSmoothCompactlySupportedLie.mul_normReal_rpow [CommGroup F] [Fintype F]
    [DiscreteTopology F] [IsTopologicalGroup F] {φ : ModulatedAbelianLie N F → ℂ}
    (hφ : IsSmoothCompactlySupportedLie φ) (a : ℝ) :
    IsSmoothCompactlySupportedLie
      (fun g ↦ φ g * (((ModulatedLCAGroup.abelianLie N F).normReal g ^ a : ℝ) : ℂ)) := by
  refine ⟨fun x ↦ ?_, hφ.hasCompactSupport.mul_right⟩
  have heq : abelianLieCoordPullback
      (fun g ↦ φ g * (((ModulatedLCAGroup.abelianLie N F).normReal g ^ a : ℝ) : ℂ)) x =
      fun p : (Fin N → ℝ) × ℝ ↦
        abelianLieCoordPullback φ x p * ((Real.exp (a * p.2) : ℝ) : ℂ) := by
    funext ⟨θ, u⟩
    have hn : (ModulatedLCAGroup.abelianLie N F).normReal
        (fun i ↦ Circle.exp (2 * Real.pi * θ i), x, expPosReal u) = Real.exp u := by
      change ((((ModulatedLCAGroup.abelianLie N F).norm
        (fun i ↦ Circle.exp (2 * Real.pi * θ i), x, expPosReal u)) : ℝ≥0) : ℝ) = Real.exp u
      rw [ModulatedLCAGroup.abelianLie_norm, coe_expPosReal]
    simp only [abelianLieCoordPullback_apply, hn, ← Real.exp_mul, mul_comm u a]
  exact heq ▸ (hφ.contDiff_pullback x).mul
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)))

end SmoothClosure

/-! ### 2. Mellin Transform on Modulated Groups, Quotient Orthogonality, and Descent -/

section ModulatedMellinGeneral

section BasicMellin

variable {G : Type*} [Monoid G] [TopologicalSpace G] [MeasurableSpace G]

/-- The **Mellin transform** `∫ g, φ g * c g ∂μ` of a test function `φ : G → ℂ` against a
continuous character `c : G →ₜ* ℂˣ` on a topological group `G` with measure `μ`. -/
def modulatedMellin (μ : Measure G) (φ : G → ℂ) (c : G →ₜ* ℂˣ) : ℂ :=
  ∫ g, φ g * (c g : ℂ) ∂μ

theorem modulatedMellin_def (μ : Measure G) (φ : G → ℂ) (c : G →ₜ* ℂˣ) :
    modulatedMellin μ φ c = ∫ g, φ g * (c g : ℂ) ∂μ := (rfl)
@[simp] theorem modulatedMellin_zero (μ : Measure G) (c : G →ₜ* ℂˣ) :
    modulatedMellin μ 0 c = 0 := by simp [modulatedMellin]
@[simp] theorem modulatedMellin_smul (μ : Measure G) (a : ℂ) (φ : G → ℂ) (c : G →ₜ* ℂˣ) :
    modulatedMellin μ (a • φ) c = a * modulatedMellin μ φ c := by
  simp only [modulatedMellin, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
@[simp] theorem modulatedMellin_neg (μ : Measure G) (φ : G → ℂ) (c : G →ₜ* ℂˣ) :
    modulatedMellin μ (-φ) c = -modulatedMellin μ φ c := by simp [modulatedMellin, integral_neg]
@[simp] theorem modulatedMellin_one_char (μ : Measure G) (φ : G → ℂ) :
    modulatedMellin μ φ 1 = ∫ g, φ g ∂μ := by simp [modulatedMellin]
@[simp] theorem modulatedMellin_smul_measure (a : ℝ≥0) (μ : Measure G) (φ : G → ℂ)
    (c : G →ₜ* ℂˣ) : modulatedMellin (a • μ) φ c = (a : ℝ) * modulatedMellin μ φ c := by
  rw [modulatedMellin, integral_smul_nnreal_measure]; exact Complex.coe_smul (a : ℝ) _
theorem modulatedMellin_add (μ : Measure G) {φ ψ : G → ℂ} (c : G →ₜ* ℂˣ)
    (hφ : Integrable (fun g ↦ φ g * (c g : ℂ)) μ) (hψ : Integrable (fun g ↦ ψ g * (c g : ℂ)) μ) :
    modulatedMellin μ (φ + ψ) c = modulatedMellin μ φ c + modulatedMellin μ ψ c := by
  simp only [modulatedMellin, Pi.add_apply, add_mul]; exact integral_add hφ hψ
theorem modulatedMellin_sub (μ : Measure G) {φ ψ : G → ℂ} (c : G →ₜ* ℂˣ)
    (hφ : Integrable (fun g ↦ φ g * (c g : ℂ)) μ) (hψ : Integrable (fun g ↦ ψ g * (c g : ℂ)) μ) :
    modulatedMellin μ (φ - ψ) c = modulatedMellin μ φ c - modulatedMellin μ ψ c := by
  simp only [modulatedMellin, Pi.sub_apply, sub_mul]; exact integral_sub hφ hψ

end BasicMellin

/-- Twisting `φ` by `‖g‖ ^ a` shifts the character in `modulatedMellin` by
`posRealCharacter (a : ℂ) ∘ M.norm`. -/
theorem modulatedMellin_mul_normReal_rpow {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] (M : ModulatedLCAGroup G) (μ : Measure G) (φ : G → ℂ) (a : ℝ)
    (c : G →ₜ* ℂˣ) :
    modulatedMellin μ (fun g ↦ φ g * ((M.normReal g ^ a : ℝ) : ℂ)) c =
      modulatedMellin μ φ (c * (posRealCharacter (a : ℂ)).comp M.norm) := by
  simp only [modulatedMellin, ContinuousMonoidHom.mul_apply, Units.val_mul,
    ContinuousMonoidHom.comp_toFun, coe_posRealCharacter_apply]
  refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
  change φ g * ((M.normReal g ^ a : ℝ) : ℂ) * (c g : ℂ) =
    φ g * ((c g : ℂ) * (M.normReal g : ℂ) ^ (a : ℂ))
  rw [Complex.ofReal_cpow (M.normReal_pos g).le]; ring

/-- **Quotient orthogonality / vanishing lemma**: if `φ : G → ℂ` is `K`-invariant and `μ` is
left-invariant, then `modulatedMellin μ φ c = 0` whenever `c` is nontrivial on `K`. -/
theorem modulatedMellin_eq_zero_of_nontrivial_on_subgroup {G : Type*} [CommGroup G]
    [TopologicalSpace G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant] {K : Subgroup G} {φ : G → ℂ}
    (hφ : ∀ g : G, ∀ k ∈ K, φ (g * k) = φ g) {c : G →ₜ* ℂˣ} (hk : ∃ k ∈ K, c k ≠ 1) :
    modulatedMellin μ φ c = 0 := by
  obtain ⟨k, hkK, hck⟩ := hk
  have hshift : modulatedMellin μ φ c = (c k : ℂ) * modulatedMellin μ φ c :=
    calc modulatedMellin μ φ c
        = ∫ g, φ (k * g) * (c (k * g) : ℂ) ∂μ :=
          (integral_mul_left_eq_self (fun g ↦ φ g * (c g : ℂ)) k).symm
      _ = ∫ g, (c k : ℂ) * (φ g * (c g : ℂ)) ∂μ :=
          integral_congr_ae (Eventually.of_forall fun g ↦ by
            dsimp only; rw [mul_comm k g, hφ g k hkK, map_mul, Units.val_mul]; ring)
      _ = (c k : ℂ) * modulatedMellin μ φ c := integral_const_mul _ _
  have hzero : ((c k : ℂ) - 1) * modulatedMellin μ φ c = 0 := by linear_combination -hshift
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr fun h ↦ hck (Units.ext h))

/-- **Quotient descent formula** (pushforward form): when `φ` and `c` factor through `G ⧸ K`, the
Mellin transform on `G` equals the Mellin transform on `G ⧸ K` with respect to `μ.map mk`. -/
theorem modulatedMellin_quotient_map {G : Type*} [CommGroup G] [TopologicalSpace G]
    [MeasurableSpace G] (μ : Measure G) (K : Subgroup G)
    (φQ : G ⧸ K → ℂ) (cQ : G ⧸ K →ₜ* ℂˣ)
    (hφc : AEStronglyMeasurable (fun q : G ⧸ K ↦ φQ q * (cQ q : ℂ))
      (μ.map (QuotientGroup.mk' K))) :
    modulatedMellin μ (fun g ↦ φQ (QuotientGroup.mk' K g))
      (cQ.comp ⟨QuotientGroup.mk' K, QuotientGroup.continuous_mk⟩) =
      modulatedMellin (μ.map (QuotientGroup.mk' K)) φQ cQ :=
  (integral_map (QuotientGroup.measurable_coe (S := K)).aemeasurable hφc).symm

private lemma isProperMap_quotientMk {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (K : Subgroup G) (hK : IsCompact (K : Set G)) :
    IsProperMap (QuotientGroup.mk' K) := by
  let _ : T2Space (G ⧸ K) := ModulatedLCAGroup.t2Space_quotient_of_isCompact K hK
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨QuotientGroup.continuous_mk, QuotientGroup.isClosedMap_coe hK, fun q ↦ ?_⟩
  rcases QuotientGroup.mk_surjective q with ⟨g, rfl⟩
  have hpre : (QuotientGroup.mk' K) ⁻¹' {(g : G ⧸ K)} = (g * ·) '' (K : Set G) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, QuotientGroup.mk'_apply,
      QuotientGroup.eq, Set.mem_image, SetLike.mem_coe]
    refine ⟨fun hx ↦ ⟨g⁻¹ * x, ?_, mul_inv_cancel_left g x⟩, fun ⟨y, hy, hxy⟩ ↦ ?_⟩
    · exact (show (x⁻¹ * g)⁻¹ = g⁻¹ * x by rw [mul_inv_rev, inv_inv, mul_comm]) ▸ K.inv_mem hx
    · rw [← hxy, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]; exact K.inv_mem hy
  exact hpre ▸ hK.image (continuous_const_mul g)

/-- On a Borel quotient `G ⧸ K` by a compact subgroup `K`, `μ.map (QuotientGroup.mk' K)` is a Haar
measure on `G ⧸ K`. -/
theorem isHaarMeasure_map_quotientMk {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (K : Subgroup G) (hK : IsCompact (K : Set G))
    [BorelSpace (G ⧸ K)] : (μ.map (QuotientGroup.mk' K)).IsHaarMeasure := by
  let _ : T2Space (G ⧸ K) := ModulatedLCAGroup.t2Space_quotient_of_isCompact K hK
  exact Measure.isHaarMeasure_map μ (QuotientGroup.mk' K) QuotientGroup.continuous_mk
    QuotientGroup.mk_surjective
    ((isProperMap_iff_tendsto_cocompact.mp (isProperMap_quotientMk K hK)).2)

/-- **Quotient descent formula** (Haar measure form): for any Haar measure `μQ` on a Borel quotient
`G ⧸ K` by a compact subgroup `K`, `modulatedMellin μ φ c` equals a Haar scalar multiple of
`modulatedMellin μQ φQ cQ`. -/
theorem modulatedMellin_quotient_haar {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (K : Subgroup G) (hK : IsCompact (K : Set G)) [BorelSpace (G ⧸ K)]
    (μQ : Measure (G ⧸ K)) [μQ.IsHaarMeasure] (φQ : G ⧸ K → ℂ) (cQ : G ⧸ K →ₜ* ℂˣ)
    (hφQ : AEStronglyMeasurable φQ μQ) :
    let _ : (μ.map (QuotientGroup.mk' K)).IsHaarMeasure := isHaarMeasure_map_quotientMk μ K hK
    modulatedMellin μ (fun g ↦ φQ (QuotientGroup.mk' K g))
      (cQ.comp ⟨QuotientGroup.mk' K, QuotientGroup.continuous_mk⟩) =
      ((Measure.haarScalarFactor (μ.map (QuotientGroup.mk' K)) μQ : ℝ) : ℂ) *
        modulatedMellin μQ φQ cQ := by
  intro _
  let _ : T2Space (G ⧸ K) := ModulatedLCAGroup.t2Space_quotient_of_isCompact K hK
  let _ : SecondCountableTopology (G ⧸ K) := secondCountableTopology_quotientGroup K
  have hsmul : μ.map (QuotientGroup.mk' K) =
      Measure.haarScalarFactor (μ.map (QuotientGroup.mk' K)) μQ • μQ :=
    Measure.isMulLeftInvariant_eq_smul _ μQ
  have hφc_map : AEStronglyMeasurable (fun q : G ⧸ K ↦ φQ q * (cQ q : ℂ))
      (μ.map (QuotientGroup.mk' K)) :=
    hsmul ▸ (hφQ.mul (Units.continuous_val.comp cQ.continuous).aestronglyMeasurable).mono_ac
      Measure.smul_absolutelyContinuous
  rw [modulatedMellin_quotient_map μ K φQ cQ hφc_map]
  conv_lhs => rw [hsmul]
  rw [modulatedMellin_smul_measure]

/-- **Quotient descent along a topological group isomorphism** `e : G ⧸ K ≃ₜ* H`: transports
Mellin transforms to a Borel target group `H` (such as `ModulatedAbelianLie N F`). -/
theorem modulatedMellin_quotient_equiv {G H : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure G) [μ.IsHaarMeasure] (μH : Measure H) [μH.IsHaarMeasure]
    (K : Subgroup G) (hK : IsCompact (K : Set G)) (e : G ⧸ K ≃ₜ* H)
    (φH : H → ℂ) (cH : H →ₜ* ℂˣ) (hφH : AEStronglyMeasurable φH μH) :
    ∃ κ : ℝ≥0, 0 < κ ∧
      modulatedMellin μ (fun g ↦ φH (e (QuotientGroup.mk' K g)))
        (cH.comp ⟨e.toMonoidHom.comp (QuotientGroup.mk' K),
          e.continuous.comp QuotientGroup.continuous_mk⟩) =
        ((κ : ℝ) : ℂ) * modulatedMellin μH φH cH := by
  let _ : T2Space (G ⧸ K) := ModulatedLCAGroup.t2Space_quotient_of_isCompact K hK
  let proj : G →ₜ* H :=
    ⟨e.toMonoidHom.comp (QuotientGroup.mk' K), e.continuous.comp QuotientGroup.continuous_mk⟩
  let _ : (μ.map proj).IsHaarMeasure :=
    Measure.isHaarMeasure_map μ proj.toMonoidHom proj.continuous
      (e.surjective.comp QuotientGroup.mk_surjective)
      ((isProperMap_iff_tendsto_cocompact.mp
        (e.toHomeomorph.isProperMap.comp (isProperMap_quotientMk K hK))).2)
  refine ⟨Measure.haarScalarFactor (μ.map proj) μH,
    Measure.haarScalarFactor_pos_of_isHaarMeasure _ _, ?_⟩
  have hsmul : μ.map proj = Measure.haarScalarFactor (μ.map proj) μH • μH :=
    Measure.isMulLeftInvariant_eq_smul _ μH
  have hφc : AEStronglyMeasurable (fun h : H ↦ φH h * (cH h : ℂ)) (μ.map proj) :=
    hsmul ▸ (hφH.mul (Units.continuous_val.comp cH.continuous).aestronglyMeasurable).mono_ac
      Measure.smul_absolutelyContinuous
  have hmap : modulatedMellin μ (fun g ↦ φH (proj g)) (cH.comp proj) =
      modulatedMellin (μ.map proj) φH cH :=
    (integral_map proj.continuous.measurable.aemeasurable hφc).symm
  change modulatedMellin μ (fun g ↦ φH (proj g)) (cH.comp proj) = _
  rw [hmap]; conv_lhs => rw [hsmul]
  rw [modulatedMellin_smul_measure]

end ModulatedMellinGeneral

/-! ### 3. Canonical Haar Measure and Explicit Mellin Formula on `ModulatedAbelianLie` -/

section AbelianLieHaar

/-- Borel measurable space on `ℝ≥0ˣ`, induced by `Units.val : ℝ≥0ˣ → ℝ≥0`. -/
instance instBorelSpace_nnrealUnits : BorelSpace ℝ≥0ˣ :=
  ⟨by
    change MeasurableSpace.comap (Units.val : ℝ≥0ˣ → ℝ≥0) inferInstance = borel ℝ≥0ˣ
    rw [BorelSpace.measurable_eq (α := ℝ≥0), ← borel_comap]
    exact congrArg (@borel ℝ≥0ˣ) (Units.isEmbedding_val₀ (G₀ := ℝ≥0)).eq_induced.symm⟩

/-- Normalized probability Haar measure on `Circle`. -/
def circleHaar : Measure Circle := TauCeti.Probability.uniformSphereMeasure ℂ

instance instIsHaarMeasure_circleHaar : circleHaar.IsHaarMeasure :=
  TauCeti.Probability.isHaarMeasure_uniformSphereMeasure_complex

instance instIsProbabilityMeasure_circleHaar : IsProbabilityMeasure circleHaar :=
  TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure

private lemma measurePreserving_circleExp_two_pi :
    MeasurePreserving (fun θ : ℝ ↦ Circle.exp (2 * Real.pi * θ))
      (volume.restrict (Ioc 0 1)) circleHaar := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have hmk : MeasurePreserving ((↑) : ℝ → AddCircle (1 : ℝ))
      (volume.restrict (Ioc 0 1)) (@AddCircle.haarAddCircle 1 _) := by
    have hmp := UnitAddCircle.measurePreserving_mk 0; rw [zero_add] at hmp
    have hvol : (volume : Measure (AddCircle (1 : ℝ))) = @AddCircle.haarAddCircle 1 _ := by
      rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
    rwa [hvol] at hmp
  let e : Multiplicative (AddCircle (1 : ℝ)) ≃ₜ* Circle :=
    { toFun := fun x ↦ AddCircle.toCircle (Multiplicative.toAdd x)
      invFun := fun z ↦ Multiplicative.ofAdd ((AddCircle.homeomorphCircle one_ne_zero).symm z)
      left_inv := fun x ↦ by simp [← AddCircle.homeomorphCircle_apply one_ne_zero]
      right_inv := fun z ↦ by simp [← AddCircle.homeomorphCircle_apply one_ne_zero]
      map_mul' := fun x y ↦ AddCircle.toCircle_add _ _
      continuous_toFun := AddCircle.continuous_toCircle.comp continuous_toAdd
      continuous_invFun :=
        continuous_ofAdd.comp (AddCircle.homeomorphCircle one_ne_zero).symm.continuous }
  let μM : Measure (Multiplicative (AddCircle (1 : ℝ))) := @AddCircle.haarAddCircle 1 _
  let _ := TauCeti.instIsHaarMeasureMultiplicative (@AddCircle.haarAddCircle 1 _)
  let _ := TauCeti.instIsProbabilityMeasureMultiplicative (@AddCircle.haarAddCircle 1 _)
  let _ : (μM.map e).IsHaarMeasure :=
    e.isHaarMeasure_map (G := Multiplicative (AddCircle (1 : ℝ))) μM
  have heme : Measurable (e : Multiplicative (AddCircle (1 : ℝ)) → Circle) :=
    e.continuous.measurable
  let _ : IsProbabilityMeasure (μM.map e) := isProbabilityMeasure_iff.mpr <| by
    rw [Measure.map_apply heme MeasurableSet.univ, Set.preimage_univ]; exact measure_univ
  have he : MeasurePreserving (fun x : AddCircle (1 : ℝ) ↦ AddCircle.toCircle x)
      (@AddCircle.haarAddCircle 1 _) circleHaar :=
    ⟨AddCircle.continuous_toCircle.measurable,
      Measure.isHaarMeasure_eq_of_isProbabilityMeasure (μM.map e) circleHaar⟩
  have hfun : (fun θ : ℝ ↦ Circle.exp (2 * Real.pi * θ)) =
      (fun x : AddCircle (1 : ℝ) ↦ AddCircle.toCircle x) ∘ ((↑) : ℝ → AddCircle (1 : ℝ)) :=
    funext fun θ ↦ by dsimp only [Function.comp_apply]; rw [AddCircle.toCircle_apply_mk, div_one]
  exact hfun ▸ he.comp hmk

/-- Canonical multiplicative Haar measure `dt / t` on `ℝ≥0ˣ`, pushed forward along `expPosReal`. -/
def posRealHaar : Measure ℝ≥0ˣ := (volume : Measure ℝ).map expPosRealMulEquiv

instance instIsHaarMeasure_posRealHaar : posRealHaar.IsHaarMeasure := by
  let _ : Measure.IsHaarMeasure (G := Multiplicative ℝ) (volume : Measure ℝ) :=
    TauCeti.instIsHaarMeasureMultiplicative (volume : Measure ℝ)
  exact expPosRealMulEquiv.isHaarMeasure_map (G := Multiplicative ℝ) (volume : Measure ℝ)

instance instSigmaFinite_posRealHaar : SigmaFinite posRealHaar :=
  expPosRealHomeomorph.toMeasurableEquiv.sigmaFinite_map

theorem integral_posRealHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ≥0ˣ → E) : ∫ t, f t ∂posRealHaar = ∫ u : ℝ, f (expPosReal u) :=
  integral_map_equiv expPosRealHomeomorph.toMeasurableEquiv f

/-- Canonical product Haar measure on `ModulatedAbelianLie N F = (Fin N → Circle) × F × ℝ≥0ˣ`. -/
def abelianLieHaar (N : ℕ) (F : Type*) [MeasurableSpace F] : Measure (ModulatedAbelianLie N F) :=
  (Measure.pi fun _ : Fin N ↦ circleHaar).prod (Measure.count.prod posRealHaar)

instance instIsHaarMeasure_abelianLieHaar (N : ℕ) (F : Type*) [CommGroup F] [Finite F]
    [TopologicalSpace F] [DiscreteTopology F] [IsTopologicalGroup F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F] : (abelianLieHaar N F).IsHaarMeasure := by
  unfold abelianLieHaar
  have _ : SigmaFinite (Measure.count : Measure F) := inferInstance
  have _ : (Measure.count : Measure F).IsHaarMeasure := inferInstance
  infer_instance

theorem IsSmoothCompactlySupportedLie.integrable_mul_char {N : ℕ} {F : Type*}
    [CommGroup F] [TopologicalSpace F] [DiscreteTopology F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F]
    {φ : ModulatedAbelianLie N F → ℂ} (hφ : IsSmoothCompactlySupportedLie φ)
    (μ : Measure (ModulatedAbelianLie N F)) [IsFiniteMeasureOnCompacts μ]
    (c : ModulatedAbelianLie N F →ₜ* ℂˣ) :
    Integrable (fun g ↦ φ g * (c g : ℂ)) μ :=
  (hφ.continuous.mul (Units.continuous_val.comp c.continuous)).integrable_of_hasCompactSupport
    hφ.hasCompactSupport.mul_right

/-- **Explicit coordinate integral formula (B.4.4.18)** for `modulatedMellin (abelianLieHaar N F)`
against `modulatedAbelianLieCharacter a η s` in `(θ, u)` coordinates over `(0, 1]^N × ℝ`. -/
theorem modulatedMellin_abelianLie_eq_sum_integral {N : ℕ} {F : Type*}
    [CommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F] [IsTopologicalGroup F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F]
    {φ : ModulatedAbelianLie N F → ℂ} (hφ : IsSmoothCompactlySupportedLie φ)
    (a : Fin N → ℤ) (η : F →* ℂˣ) (s : ℂ) :
    modulatedMellin (abelianLieHaar N F) φ (modulatedAbelianLieCharacter a η s) =
      ∑ x : F, (η x : ℂ) * ∫ u : ℝ, Complex.exp (s * u) *
        ∫ θ : Fin N → ℝ, abelianLieCoordPullback φ x (θ, u) *
          (∏ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * (a j : ℂ) * θ j))
          ∂(Measure.pi fun _ : Fin N ↦ volume.restrict (Ioc (0 : ℝ) 1)) := by
  let c := modulatedAbelianLieCharacter a η s
  let F_int : ModulatedAbelianLie N F → ℂ := fun g ↦ φ g * (c g : ℂ)
  have hint : Integrable F_int (abelianLieHaar N F) := hφ.integrable_mul_char _ c
  have hint_swap : Integrable (Function.uncurry fun z (p : F × ℝ≥0ˣ) ↦ F_int (z, p))
      ((Measure.pi fun _ : Fin N ↦ circleHaar).prod (Measure.count.prod posRealHaar)) := hint
  have hint_right := hint.integral_prod_right
  rw [modulatedMellin, abelianLieHaar, integral_prod _ hint, integral_integral_swap hint_swap,
    integral_prod _ hint_right, integral_fintype hint_right.integral_prod_left]
  simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [integral_posRealHaar]
  have hmp : MeasurePreserving (fun (θ : Fin N → ℝ) (i : Fin N) ↦ Circle.exp (2 * Real.pi * θ i))
      (Measure.pi fun _ : Fin N ↦ volume.restrict (Ioc (0 : ℝ) 1))
      (Measure.pi fun _ : Fin N ↦ circleHaar) :=
    MeasureTheory.measurePreserving_pi _ _ fun _ ↦ measurePreserving_circleExp_two_pi
  have hpull (u : ℝ) :
      (∫ z : Fin N → Circle, F_int (z, x, expPosReal u) ∂(Measure.pi fun _ : Fin N ↦ circleHaar)) =
      (η x : ℂ) * (Complex.exp (s * u) *
        ∫ θ : Fin N → ℝ, abelianLieCoordPullback φ x (θ, u) *
          (∏ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * (a j : ℂ) * θ j))
          ∂(Measure.pi fun _ : Fin N ↦ volume.restrict (Ioc (0 : ℝ) 1))) := by
    have hcont_z : Continuous (fun z : Fin N → Circle ↦ F_int (z, x, expPosReal u)) :=
      (hφ.continuous.mul (Units.continuous_val.comp c.continuous)).comp
        (continuous_id.prodMk continuous_const)
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hcont_z.aestronglyMeasurable]
    have hcongr : (fun θ : Fin N → ℝ ↦
        F_int ((fun i ↦ Circle.exp (2 * Real.pi * θ i)), x, expPosReal u)) =
        fun θ : Fin N → ℝ ↦ (η x : ℂ) * (Complex.exp (s * u) *
          (abelianLieCoordPullback φ x (θ, u) *
            ∏ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * (a j : ℂ) * θ j))) :=
      funext fun θ ↦ by
        simp only [F_int, c, modulatedAbelianLieCharacter_apply, Units.val_mul, Units.coe_prod,
          coe_circleCharacter_apply, coe_posRealCharacter_apply, coe_expPosReal,
          abelianLieCoordPullback_apply]
        have hprod : (∏ j : Fin N, (Circle.exp (2 * Real.pi * θ j) : ℂ) ^ (a j)) =
            ∏ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * (a j : ℂ) * θ j) :=
          Finset.prod_congr rfl fun j _ ↦ by
            rw [Circle.coe_exp, ← Complex.exp_int_mul]; congr 1; push_cast; ring
        rw [TauCeti.ofReal_exp_cpow, mul_comm (u : ℂ) s, hprod]; ring
    rw [hcongr, integral_const_mul, integral_const_mul]
  simp_rw [hpull, integral_const_mul]

end AbelianLieHaar

/-! ### 4. Uniform Rapid Decay on Vertical Strips (Uniform Riemann–Lebesgue, B.4.4.18) -/

section UniformRapidDecay

private lemma exists_u_support_bound {N : ℕ} {F : Type*} [TopologicalSpace F]
    {φ : ModulatedAbelianLie N F → ℂ} (hφ : IsSmoothCompactlySupportedLie φ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (x : F) (θ : Fin N → ℝ) {u : ℝ}, R < |u| →
      abelianLieCoordPullback φ x (θ, u) = 0 := by
  have hKabs : IsCompact ((fun v : ℝ ↦ |v|) ''
      (logPosReal '' ((fun p : ModulatedAbelianLie N F ↦ p.2.2) '' tsupport φ))) :=
    ((hφ.hasCompactSupport.image (continuous_snd.comp continuous_snd)).image
      expPosRealHomeomorph.symm.continuous).image continuous_abs
  obtain ⟨B, hB⟩ := hKabs.bddAbove
  refine ⟨max B 0, le_max_right B 0, fun x θ u hu ↦ ?_⟩
  by_contra hne
  have hu_le : |u| ≤ B :=
    hB ⟨u, ⟨expPosReal u, ⟨(fun i ↦ Circle.exp (2 * Real.pi * θ i), x, expPosReal u),
      subset_tsupport φ (Function.mem_support.mpr hne), rfl⟩, logPosReal_expPosReal u⟩, rfl⟩
  linarith [le_max_left B 0]

private lemma integral_mul_cexp_I_eq_iteratedDeriv {g : ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hg : ContDiff ℝ ∞ g) (hsupp : ∀ u : ℝ, R < |u| → g u = 0) (M : ℕ) (t : ℝ) :
    (Complex.I * (t : ℂ)) ^ M * (∫ u : ℝ, g u * Complex.exp (Complex.I * (t : ℂ) * u)) =
      (-1 : ℂ) ^ M * ∫ u : ℝ, iteratedDeriv M g u * Complex.exp (Complex.I * (t : ℂ) * u) := by
  have htsupp (k : ℕ) (u : ℝ) (hu : R + 1 ≤ |u|) : iteratedDeriv k g u = 0 := by
    have hz : g =ᶠ[𝓝 u] fun _ ↦ (0 : ℂ) :=
      eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_abs).mem_nhds
        (by linarith : R < |u|)) hsupp
    rw [hz.iteratedDeriv_eq k, iteratedDeriv_const]; split_ifs <;> rfl
  induction M with
  | zero => simp
  | succ k ih =>
    let A := R + 2
    have hA : 0 ≤ A := by linarith
    have hcut (j : ℕ) : (∫ u : ℝ, iteratedDeriv j g u * Complex.exp (Complex.I * (t : ℂ) * u)) =
        ∫ u in -A..A, iteratedDeriv j g u * Complex.exp (Complex.I * (t : ℂ) * u) := by
      rw [intervalIntegral.integral_of_le (by linarith),
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      by_cases hu : u ∈ Ioc (-A) A
      · exact (Set.indicator_of_mem hu
          (fun v : ℝ ↦ iteratedDeriv j g v * Complex.exp (Complex.I * (t : ℂ) * v))).symm
      · rw [Set.indicator_of_notMem hu, Set.mem_Ioc, not_and_or] at *
        have habs : R + 1 ≤ |u| := by
          rcases hu with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_nonneg (by linarith)]; linarith
        dsimp only; rw [htsupp j u habs, zero_mul]
    have hstep : Complex.I * (t : ℂ) *
        (∫ u : ℝ, iteratedDeriv k g u * Complex.exp (Complex.I * (t : ℂ) * u)) =
        -(∫ u : ℝ, iteratedDeriv (k + 1) g u * Complex.exp (Complex.I * (t : ℂ) * u)) := by
      rw [hcut k, hcut (k + 1), ← intervalIntegral.integral_const_mul]
      have hd_g (u : ℝ) : HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g u) u :=
        (iteratedDeriv_succ (f := g) (n := k)).symm ▸
          (hg.differentiable_iteratedDeriv k (by exact_mod_cast WithTop.coe_lt_top k) u).hasDerivAt
      have hd_e (u : ℝ) : HasDerivAt (fun v : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * v))
          (Complex.I * (t : ℂ) * Complex.exp (Complex.I * (t : ℂ) * u)) u :=
        ((Complex.hasDerivAt_exp _).scomp u (by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (Complex.I * (t : ℂ)))
        ).congr_deriv (smul_eq_mul _ _)
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -A) (b := A)
        (u := iteratedDeriv k g) (v := fun v : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * v))
        (fun x _ ↦ hd_g x) (fun x _ ↦ hd_e x)
        ((hg.continuous_iteratedDeriv (k + 1) (by exact_mod_cast le_top)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun x : ℝ ↦
          Complex.I * (t : ℂ) * Complex.exp (Complex.I * (t : ℂ) * x)).intervalIntegrable _ _)
      rw [intervalIntegral.integral_congr (fun x _ ↦ by ring : ∀ x ∈ Set.uIcc (-A) A,
          Complex.I * (t : ℂ) * (iteratedDeriv k g x * Complex.exp (Complex.I * (t : ℂ) * x)) =
          iteratedDeriv k g x * (Complex.I * (t : ℂ) * Complex.exp (Complex.I * (t : ℂ) * x))),
        hibp, htsupp k A (by rw [abs_of_nonneg hA]; linarith),
        htsupp k (-A) (by rw [abs_neg, abs_of_nonneg hA]; linarith),
        zero_mul, zero_mul, sub_self, zero_sub]
    rw [pow_succ', mul_assoc, ih, mul_left_comm, hstep, pow_succ']; ring

private lemma setIntegral_Ioc_periodic_ibp {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hper : Function.Periodic f 1) (M : ℕ) (m : ℤ) :
    |(2 * Real.pi * (m : ℝ))| ^ M *
      ‖∫ t in Ioc (0 : ℝ) 1, f t * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * t)‖ ≤
      ∫ t in Ioc (0 : ℝ) 1, ‖iteratedDeriv M f t‖ := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  rcases eq_or_ne m 0 with rfl | hm
  · rcases Nat.eq_zero_or_pos M with rfl | hM
    · simpa [iteratedDeriv_zero] using norm_integral_le_integral_norm f
    · simp only [Int.cast_zero, mul_zero, abs_zero, zero_pow hM.ne', zero_mul]
      exact integral_nonneg fun t ↦ norm_nonneg (iteratedDeriv M f t)
  · have hfc_eq (g : ℝ → ℂ) :
        (∫ t in Ioc (0 : ℝ) 1, g t * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * t)) =
          fourierCoeffOn zero_lt_one g (-m) := by
      rw [fourierCoeffOn_eq_integral, sub_zero, one_div, inv_one, one_smul,
        intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
      rw [neg_neg, fourier_coe_apply]; simp only [smul_eq_mul, Complex.ofReal_one, div_one]; ring
    have hiter := TauCeti.fourierCoeffOn_iteratedDeriv (T := 1) (k := M)
      (hf.of_le (by exact_mod_cast le_top)) hper 0 (-m) le_rfl
    have hfc_cast (g : ℝ → ℂ) :
        fourierCoeffOn (lt_add_of_pos_right 0 (Fact.out : 0 < (1 : ℝ))) g (-m) =
          fourierCoeffOn zero_lt_one g (-m) := by simp only [fourierCoeffOn_eq_integral, zero_add]
    rw [hfc_cast, hfc_cast] at hiter
    have hnorm_factor : ‖(2 * (Real.pi : ℂ) * Complex.I * ((-m : ℤ) : ℂ) / ((1 : ℝ) : ℂ)) ^ M‖ =
        |2 * Real.pi * (m : ℝ)| ^ M := by
      have hm_eq : 2 * (Real.pi : ℂ) * Complex.I * -(m : ℂ) =
          ((-(2 * Real.pi * (m : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [norm_pow, Complex.ofReal_one, div_one, Int.cast_neg, hm_eq, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_neg, Complex.norm_I, mul_one]
    rw [hfc_eq f, show |2 * Real.pi * (m : ℝ)| ^ M * ‖fourierCoeffOn zero_lt_one f (-m)‖ =
        ‖fourierCoeffOn zero_lt_one (iteratedDeriv M f) (-m)‖ by rw [hiter, norm_mul, hnorm_factor],
      ← hfc_eq (iteratedDeriv M f)]
    exact (norm_integral_le_integral_norm _).trans_eq (setIntegral_congr_fun measurableSet_Ioc
      fun t _ ↦ by
        have hph : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (t : ℂ) =
            ((2 * Real.pi * (m : ℝ) * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [norm_mul, hph, Complex.norm_exp_ofReal_mul_I, mul_one])

private lemma norm_iteratedDeriv_line_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E → ℂ} (hH : ContDiff ℝ ∞ H) (p₀ v : E) (M : ℕ) (t : ℝ) :
    ‖iteratedDeriv M (fun r : ℝ ↦ H (p₀ + r • v)) t‖ ≤
      ‖iteratedFDeriv ℝ M H (p₀ + t • v)‖ * ‖v‖ ^ M := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hshift : ContDiff ℝ ∞ (fun x ↦ H (p₀ + x)) := hH.comp (contDiff_const.add contDiff_id)
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv (𝕜 := ℝ),
    show (fun r : ℝ ↦ H (p₀ + r • v)) = (fun x ↦ H (p₀ + x)) ∘ L from rfl,
    L.iteratedFDeriv_comp_right hshift t (i := M) (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [iteratedFDeriv_comp_add_left M p₀ (L t), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, show L t = t • v from rfl]
  have hL : ‖L‖ ≤ ‖v‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun r ↦ by
    simp only [L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_eq_abs, mul_comm]; exact le_rfl
  gcongr

private lemma exists_bound_iteratedFDeriv_pullback {N : ℕ} {F : Type*} [TopologicalSpace F]
    {φ : ModulatedAbelianLie N F → ℂ} (hφ : IsSmoothCompactlySupportedLie φ) (x : F)
    (R : ℝ) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (θ : Fin N → ℝ) {u : ℝ}, |u| ≤ R + 1 →
      ‖iteratedFDeriv ℝ k (abelianLieCoordPullback φ x) (θ, u)‖ ≤ B := by
  let H := abelianLieCoordPullback φ x
  obtain ⟨B₀, hB₀⟩ := (((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc).image
    ((hφ.contDiff_pullback x).continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm).bddAbove
  refine ⟨max B₀ 0, le_max_right B₀ 0, fun θ u hu ↦ ?_⟩
  let θ₀ : Fin N → ℝ := fun i ↦ Int.fract (θ i)
  let c : (Fin N → ℝ) × ℝ := (fun i ↦ (⌊θ i⌋ : ℝ), 0)
  have hshift : (fun z ↦ H (z + c)) = H := funext fun ⟨θ', u'⟩ ↦ by
    change φ (fun i ↦ Circle.exp (2 * Real.pi * (θ' i + (⌊θ i⌋ : ℝ))), x, expPosReal (u' + 0)) =
      φ (fun i ↦ Circle.exp (2 * Real.pi * θ' i), x, expPosReal u')
    rw [add_zero]; congr 1; congr 1; funext i; apply Circle.ext
    have hadd : (((2 * Real.pi * (θ' i + (⌊θ i⌋ : ℝ)) : ℝ) : ℂ) * Complex.I) =
        ((2 * Real.pi * θ' i : ℝ) : ℂ) * Complex.I + (⌊θ i⌋ : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [Circle.coe_exp, Circle.coe_exp, hadd, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hpc : (θ₀, u) + c = (θ, u) :=
    Prod.ext (funext fun i ↦ Int.fract_add_floor (θ i)) (add_zero u)
  rw [← hpc, ← iteratedFDeriv_comp_add_right k c (θ₀, u), hshift]
  exact (hB₀ ⟨(θ₀, u), ⟨fun i _ ↦ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    abs_le.mp hu⟩, rfl⟩).trans (le_max_left B₀ 0)

private lemma isProbabilityMeasure_Ioc_zero_one :
    IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
  isProbabilityMeasure_iff.mpr <| by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc, sub_zero,
      ENNReal.ofReal_one]

private lemma measureReal_univ_pi_Ioc (N : ℕ) :
    (Measure.pi fun _ : Fin N ↦ volume.restrict (Ioc (0 : ℝ) 1)).real Set.univ = 1 := by
  let _ := isProbabilityMeasure_Ioc_zero_one
  rw [Measure.real_def, measure_univ, ENNReal.toReal_one]

private lemma norm_cexp_strip_le {σmax R u : ℝ} {s : ℂ} (hσmax_pos : 0 < σmax)
    (hσ_abs : |s.re| ≤ σmax) (hu : |u| ≤ R + 1) :
    ‖Complex.exp (s * u)‖ ≤ Real.exp (σmax * (R + 1)) := by
  have hre : s * (u : ℂ) = (s.re : ℂ) * u + ((s.im * u : ℝ) : ℂ) * Complex.I := by
    nth_rw 1 [← Complex.re_add_im s]; push_cast; ring
  rw [hre, Complex.exp_add, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    ← Complex.ofReal_mul, Complex.norm_exp_ofReal]
  exact Real.exp_le_exp.mpr <| (le_abs_self _).trans <| by
    rw [abs_mul]; exact mul_le_mul hσ_abs hu (abs_nonneg _) hσmax_pos.le

private lemma norm_integral_le_of_support_R {ψ : ℝ → ℂ} {R K : ℝ} (hR0 : 0 ≤ R) (hK0 : 0 ≤ K)
    (hψ_supp : ∀ u : ℝ, R < |u| → ψ u = 0) (hψ_le : ∀ u : ℝ, |u| ≤ R + 1 → ‖ψ u‖ ≤ K) :
    ‖∫ u : ℝ, ψ u‖ ≤ 2 * (R + 1) * K := by
  have hcut : (∫ u : ℝ, ψ u) = ∫ u in Icc (-(R + 1)) (R + 1), ψ u := by
    rw [← MeasureTheory.integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    by_cases hu : u ∈ Icc (-(R + 1)) (R + 1)
    · exact (Set.indicator_of_mem hu ψ).symm
    · rw [Set.indicator_of_notMem hu]; rw [Set.mem_Icc, ← abs_le] at hu; push Not at hu
      exact hψ_supp u (by linarith)
  rw [hcut]; refine (norm_integral_le_integral_norm _).trans ?_
  by_cases hi : IntegrableOn (fun u ↦ ‖ψ u‖) (Icc (-(R + 1)) (R + 1))
  · exact (setIntegral_mono_on hi (integrableOn_const (by simp)) measurableSet_Icc
      fun u hu ↦ hψ_le u (abs_le.mpr hu)).trans_eq
      (by rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]; ring)
  · rw [integral_undef hi]; positivity

private lemma norm_torusPhaseProd_eq_one {N : ℕ} (a : Fin N → ℤ) (θ : Fin N → ℝ) :
    ‖∏ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * (a j : ℂ) * θ j)‖ = 1 :=
  (norm_prod _ _).trans <| Finset.prod_eq_one fun j _ ↦ by
    have h : 2 * (Real.pi : ℂ) * Complex.I * (a j : ℂ) * (θ j : ℂ) =
        ((2 * Real.pi * (a j : ℝ) * θ j : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma torus_integral_coord_ibp {N : ℕ} {G : (Fin N → ℝ) → ℂ} (hG : ContDiff ℝ ∞ G)
    (hper : ∀ (i : Fin N) (θ : Fin N → ℝ), G (Function.update θ i (θ i + 1)) = G θ)
    (M : ℕ) {B₀ B : ℝ} (hB₀ : ∀ θ : Fin N → ℝ, ‖G θ‖ ≤ B₀)
    (hB : ∀ θ : Fin N → ℝ, ‖iteratedFDeriv ℝ M G θ‖ ≤ B) (hB_nn : 0 ≤ B)
    (a : Fin N → ℤ) (i : Fin N) :
    |2 * Real.pi * (a i : ℝ)| ^ M *
      ‖∫ θ : Fin N → ℝ, G θ *
        (∏ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * (a j : ℂ) * θ j))
        ∂(Measure.pi fun _ : Fin N ↦ volume.restrict (Ioc (0 : ℝ) 1))‖ ≤ B := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    let μ₁ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
    let _ := isProbabilityMeasure_Ioc_zero_one
    let μ_rest : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ₁
    let e' := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
    have hmp : MeasurePreserving e' (μ₁.prod μ_rest) (Measure.pi fun _ : Fin (n + 1) ↦ μ₁) :=
      (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ₁) i).symm
    let F_int (θ : Fin (n + 1) → ℝ) : ℂ :=
      G θ * ∏ j : Fin (n + 1), Complex.exp (2 * Real.pi * Complex.I * (a j : ℂ) * θ j)
    have hint_F_prod : Integrable (F_int ∘ e') (μ₁.prod μ_rest) :=
      Integrable.of_bound
        (((hG.continuous.mul (by fun_prop)).measurable.comp e'.measurable).aestronglyMeasurable)
        B₀ (Eventually.of_forall fun p ↦ by
          dsimp only [Function.comp_apply, F_int]
          rw [norm_mul, norm_torusPhaseProd_eq_one, mul_one]; exact hB₀ (e' p))
    change |2 * Real.pi * (a i : ℝ)| ^ M *
      ‖∫ θ : Fin (n + 1) → ℝ, F_int θ ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ₁)‖ ≤ B
    rw [← hmp.integral_comp' F_int, integral_prod_symm (fun p ↦ F_int (e' p)) hint_F_prod]
    let ins (t : ℝ) (w : Fin n → ℝ) := i.insertNth (α := fun _ ↦ ℝ) t w
    have hslice (w : Fin n → ℝ) :
        |2 * Real.pi * (a i : ℝ)| ^ M * ‖∫ t : ℝ, F_int (e' (t, w)) ∂μ₁‖ ≤ B := by
      have hfactor (t : ℝ) : F_int (e' (t, w)) =
          (∏ k : Fin n, Complex.exp (2 * Real.pi * Complex.I * (a (i.succAbove k) : ℂ) * w k)) *
            (G (ins t w) * Complex.exp (2 * Real.pi * Complex.I * (a i : ℂ) * t)) := by
        change F_int (ins t w) = _; dsimp only [F_int]
        have h0 : ins t w i = t := i.insertNth_apply_same (α := fun _ ↦ ℝ) t w
        have hrest : (∏ k : Fin n, Complex.exp
            (2 * Real.pi * Complex.I * (a (i.succAbove k) : ℂ) * (ins t w (i.succAbove k) : ℂ))) =
            ∏ k : Fin n, Complex.exp (2 * Real.pi * Complex.I * (a (i.succAbove k) : ℂ) * w k) :=
          Finset.prod_congr rfl fun k _ ↦ by
            simp only [ins, i.insertNth_apply_succAbove]
        rw [Fin.prod_univ_succAbove _ i, h0, hrest]; ring
      simp_rw [hfactor]
      rw [integral_const_mul, norm_mul, norm_torusPhaseProd_eq_one (fun k ↦ a (i.succAbove k)) w,
        one_mul]
      have hf_line : (fun t : ℝ ↦ G (ins t w)) =
          fun t : ℝ ↦ G (ins 0 w + t • Pi.single i (1 : ℝ)) :=
        funext fun t ↦ congrArg G <| funext fun j ↦ by
          induction j using i.succAboveCases <;> simp [ins]
      have hf_per : Function.Periodic (fun t : ℝ ↦ G (ins t w)) 1 := fun t ↦ by
        have hup : ins (t + 1) w = Function.update (ins t w) i (ins t w i + 1) :=
          funext fun j ↦ by induction j using i.succAboveCases <;> simp [ins]
        dsimp only; rw [hup, hper]
      refine (setIntegral_Ioc_periodic_ibp
        (hf_line ▸ hG.comp (contDiff_const.add (contDiff_id.smul contDiff_const)))
        hf_per M (a i)).trans ?_
      have hv_norm : ‖(Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ)‖ ≤ 1 :=
        (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by by_cases hji : j = i <;> simp [hji]
      exact (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const B) (Eventually.of_forall fun t ↦ by
          rw [hf_line]
          exact (norm_iteratedDeriv_line_le hG (ins 0 w) (Pi.single i (1 : ℝ)) M t).trans
            ((mul_le_mul (hB _) (pow_le_pow_left₀ (norm_nonneg _) hv_norm M)
              (pow_nonneg (norm_nonneg _) M) hB_nn).trans_eq (by simp)))).trans_eq
        (by rw [setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one, sub_zero, one_smul])
    exact ((mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)).trans_eq
      (integral_const_mul _ _).symm).trans <|
      (integral_mono ((hint_F_prod.swap.integral_prod_left).norm.const_mul _)
        (integrable_const B) hslice).trans_eq
        (by rw [integral_const, measureReal_univ_pi_Ioc, one_smul])

private lemma component_im_decay_bound {N : ℕ} {F : Type*} [TopologicalSpace F]
    {φ : ModulatedAbelianLie N F → ℂ} (hφ : IsSmoothCompactlySupportedLie φ) (x : F)
    {R σmax : ℝ} (hR0 : 0 ≤ R) (hσmax_pos : 0 < σmax)
    (hsupp_u : ∀ (θ : Fin N → ℝ) {u : ℝ}, R < |u| → abelianLieCoordPullback φ x (θ, u) = 0)
    {B : ℕ → ℝ} (hB_nn : ∀ k, 0 ≤ B k)
    (hB_le : ∀ (k : ℕ) (θ : Fin N → ℝ) {u : ℝ}, |u| ≤ R + 1 →
      ‖iteratedFDeriv ℝ k (abelianLieCoordPullback φ x) (θ, u)‖ ≤ B k)
    (M : ℕ) (a : Fin N → ℤ) {s : ℂ} (hσ_abs : |s.re| ≤ σmax) :
    |s.im| ^ M * ‖∫ u : ℝ, Complex.exp (s * u) *
      ∫ θ : Fin N → ℝ, abelianLieCoordPullback φ x (θ, u) *
        (∏ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * (a j : ℂ) * θ j))
        ∂(Measure.pi fun _ : Fin N ↦ volume.restrict (Ioc (0 : ℝ) 1))‖ ≤
      2 * (R + 1) * Real.exp (σmax * (R + 1)) *
        ∑ j ∈ Finset.range (M + 1), (M.choose j : ℝ) * σmax ^ j * B (M - j) := by
  let _ := isProbabilityMeasure_Ioc_zero_one
  let μT : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ volume.restrict (Ioc (0 : ℝ) 1)
  let F_uθ (p : ℝ × (Fin N → ℝ)) : ℂ :=
    Complex.exp (s * p.1) * (abelianLieCoordPullback φ x (p.2, p.1) *
      ∏ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * (a j : ℂ) * p.2 j))
  have hF_uθ_int : Integrable F_uθ (volume.prod μT) := by
    let S : Set (ℝ × (Fin N → ℝ)) := Icc (-(R + 1)) (R + 1) ×ˢ Set.univ
    have hS_fin : (volume.prod μT) S < ⊤ := by
      rw [Measure.prod_prod, Real.volume_Icc, measure_univ]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.one_lt_top
    have hcont : Continuous F_uθ :=
      (by fun_prop : Continuous fun p : ℝ × (Fin N → ℝ) ↦ Complex.exp (s * p.1)).mul
        (((hφ.contDiff_pullback x).continuous.comp continuous_swap).mul (by fun_prop))
    refine ((integrable_indicator_iff (measurableSet_Icc.prod MeasurableSet.univ)).mpr
      (integrableOn_const (C := Real.exp (σmax * (R + 1)) * B 0) hS_fin.ne)).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun ⟨u, θ⟩ ↦ ?_)
    by_cases hu : |u| ≤ R + 1
    · rw [Set.indicator_of_mem (⟨abs_le.mp hu, trivial⟩ : (u, θ) ∈ S)]; dsimp only [F_uθ]
      rw [norm_mul, norm_mul, norm_torusPhaseProd_eq_one, mul_one]
      exact mul_le_mul (norm_cexp_strip_le hσmax_pos hσ_abs hu)
        (by rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]; exact hB_le 0 θ hu)
        (norm_nonneg _) (Real.exp_pos _).le
    · push Not at hu
      rw [Set.indicator_of_notMem (fun h : (u, θ) ∈ S ↦ not_le_of_gt hu (abs_le.mpr h.1))]
      dsimp only [F_uθ]; rw [hsupp_u θ (by linarith), zero_mul, mul_zero, norm_zero]
  let inner_u (θ : Fin N → ℝ) : ℂ :=
    (∏ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * (a j : ℂ) * θ j)) *
      (∫ u : ℝ, (Complex.exp ((s.re : ℂ) * u) * abelianLieCoordPullback φ x (θ, u)) *
        Complex.exp (Complex.I * (s.im : ℂ) * u))
  have h_eq_inner : inner_u = fun θ ↦ ∫ u : ℝ, F_uθ (u, θ) := funext fun θ ↦ by
    dsimp only [inner_u, F_uθ]; rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    have hsplit : s * (u : ℂ) = (s.re : ℂ) * u + Complex.I * (s.im : ℂ) * u := by
      nth_rw 1 [← Complex.re_add_im s]; ring
    dsimp only; rw [hsplit, Complex.exp_add]; ring
  have hI_swap : (∫ u : ℝ, Complex.exp (s * u) *
      ∫ θ : Fin N → ℝ, abelianLieCoordPullback φ x (θ, u) *
        (∏ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * (a j : ℂ) * θ j)) ∂μT) =
      ∫ θ : Fin N → ℝ, inner_u θ ∂μT := by
    rw [integral_congr_ae (Eventually.of_forall fun _ ↦ (integral_const_mul _ _).symm),
      integral_integral_swap hF_uθ_int, h_eq_inner]
  let C_target : ℝ := 2 * (R + 1) * (Real.exp (σmax * (R + 1)) *
    ∑ j ∈ Finset.range (M + 1), (M.choose j : ℝ) * σmax ^ j * B (M - j))
  have hθ_bound (θ : Fin N → ℝ) : |s.im| ^ M * ‖inner_u θ‖ ≤ C_target := by
    dsimp only [inner_u]; rw [norm_mul, norm_torusPhaseProd_eq_one, one_mul]
    let f₁ (v : ℝ) : ℂ := ((Real.exp (s.re * v) : ℝ) : ℂ)
    let f₂ (v : ℝ) : ℂ := abelianLieCoordPullback φ x (θ, v)
    let gθ (v : ℝ) : ℂ := f₁ v * f₂ v
    have hf₁ : ContDiff ℝ ∞ f₁ :=
      Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
    have hf₂ : ContDiff ℝ ∞ f₂ := (hφ.contDiff_pullback x).comp (contDiff_const.prodMk contDiff_id)
    have hgθ_supp (u : ℝ) (hu : R < |u|) : gθ u = 0 := by
      dsimp only [gθ, f₂]; rw [hsupp_u θ hu, mul_zero]
    have hgθ_eq : (fun u : ℝ ↦ (Complex.exp ((s.re : ℂ) * u) *
        abelianLieCoordPullback φ x (θ, u)) * Complex.exp (Complex.I * (s.im : ℂ) * u)) =
        fun u : ℝ ↦ gθ u * Complex.exp (Complex.I * (s.im : ℂ) * u) :=
      funext fun u ↦ by dsimp only [gθ, f₁, f₂]; rw [← Complex.ofReal_mul, Complex.ofReal_exp]
    rw [hgθ_eq]
    have hnorm_lhs : |s.im| ^ M * ‖∫ u : ℝ, gθ u * Complex.exp (Complex.I * (s.im : ℂ) * u)‖ =
        ‖∫ u : ℝ, iteratedDeriv M gθ u * Complex.exp (Complex.I * (s.im : ℂ) * u)‖ := by
      simpa only [norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        norm_neg, norm_one, one_pow] using congrArg norm
        (integral_mul_cexp_I_eq_iteratedDeriv hR0 (hf₁.mul hf₂) hgθ_supp M s.im)
    rw [hnorm_lhs]
    refine norm_integral_le_of_support_R hR0
      (mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun j _ ↦ by
        have := hB_nn (M - j); positivity))
      (fun u hu ↦ by
        have hz : gθ =ᶠ[𝓝 u] fun _ ↦ (0 : ℂ) :=
          eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_abs).mem_nhds hu) hgθ_supp
        rw [hz.iteratedDeriv_eq M, iteratedDeriv_const]; split_ifs <;> simp)
      fun u hu ↦ ?_
    have hph : Complex.I * (s.im : ℂ) * (u : ℂ) = ((s.im * u : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [norm_mul, hph, Complex.norm_exp_ofReal_mul_I, mul_one, show gθ = f₁ * f₂ from rfl,
      iteratedDeriv_mul (hf₁.contDiffAt.of_le (by exact_mod_cast le_top))
        (hf₂.contDiffAt.of_le (by exact_mod_cast le_top))]
    refine (norm_sum_le _ _).trans ?_; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    have hf₁_d : ‖iteratedDeriv j f₁ u‖ ≤ σmax ^ j * Real.exp (σmax * (R + 1)) := by
      have hexp_cd : ContDiff ℝ ∞ (fun v : ℝ ↦ Real.exp (s.re * v)) :=
        Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
      have hclm : iteratedDeriv j f₁ u =
          Complex.ofRealCLM (iteratedDeriv j (fun v : ℝ ↦ Real.exp (s.re * v)) u) := by
        simp only [iteratedDeriv_eq_iteratedFDeriv]
        change (iteratedFDeriv ℝ j (Complex.ofRealCLM ∘ fun v : ℝ ↦ Real.exp (s.re * v)) u)
          (fun _ ↦ 1) = _
        rw [Complex.ofRealCLM.iteratedFDeriv_comp_left hexp_cd.contDiffAt
          (by exact_mod_cast le_top)]; rfl
      rw [hclm, Complex.ofRealCLM_apply, Complex.norm_real, iteratedDeriv_exp_const_mul,
        Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hσ_abs j)
        (Real.exp_le_exp.mpr <| (le_abs_self _).trans <| by
          rw [abs_mul]; exact mul_le_mul hσ_abs hu (abs_nonneg _) hσmax_pos.le)
        (Real.exp_pos _).le (pow_nonneg hσmax_pos.le j)
    have hf₂_d : ‖iteratedDeriv (M - j) f₂ u‖ ≤ B (M - j) := by
      have hf₂_line : f₂ = fun v : ℝ ↦
          abelianLieCoordPullback φ x ((θ, 0) + v • ((0 : Fin N → ℝ), (1 : ℝ))) :=
        funext fun v ↦ by simp [f₂]
      rw [hf₂_line]
      have hline := norm_iteratedDeriv_line_le (hφ.contDiff_pullback x)
        (θ, (0 : ℝ)) ((0 : Fin N → ℝ), (1 : ℝ)) (M - j) u
      have hv1 : ‖((0 : Fin N → ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      have hpt : (θ, (0 : ℝ)) + u • ((0 : Fin N → ℝ), (1 : ℝ)) = (θ, u) := by simp
      rw [hv1, one_pow, mul_one, hpt] at hline; exact hline.trans (hB_le (M - j) θ hu)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hf₁_d (Nat.cast_nonneg _))
      hf₂_d (norm_nonneg _) (by positivity)).trans_eq (by ring)
  rw [hI_swap, show 2 * (R + 1) * Real.exp (σmax * (R + 1)) *
      ∑ j ∈ Finset.range (M + 1), (M.choose j : ℝ) * σmax ^ j * B (M - j) = C_target by ring]
  have hinter_int : Integrable (fun θ : Fin N → ℝ ↦ |s.im| ^ M * ‖inner_u θ‖) μT :=
    (show (fun θ : Fin N → ℝ ↦ |s.im| ^ M * ‖inner_u θ‖) =
        fun θ ↦ |s.im| ^ M * ‖∫ u : ℝ, F_uθ (u, θ)‖ by rw [h_eq_inner]) ▸
      (hF_uθ_int.swap.integral_prod_left).norm.const_mul _
  exact ((mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)).trans_eq
    (integral_const_mul _ _).symm).trans <|
    (integral_mono hinter_int (integrable_const C_target) hθ_bound).trans_eq
      (by rw [integral_const, measureReal_univ_pi_Ioc, one_smul])

/-- **Uniform Riemann–Lebesgue / Rapid Decay on Vertical Strips (B.4.4.18)**:
for smooth compactly supported `φ` on `ModulatedAbelianLie N F`, every bounded vertical strip
`σ₁ ≤ s.re ≤ σ₂`, and every `M : ℕ`, `modulatedMellin (abelianLieHaar N F) φ` decays faster than
`(1 + |s.im| + sup_i |a_i|) ^ (-M)` uniformly in `(a, η, s)`. -/
theorem exists_strip_rapid_decay_modulatedMellin {N : ℕ} {F : Type*}
    [CommGroup F] [Finite F] [TopologicalSpace F] [DiscreteTopology F] [IsTopologicalGroup F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F]
    {φ : ModulatedAbelianLie N F → ℂ} (hφ : IsSmoothCompactlySupportedLie φ)
    (σ₁ σ₂ : ℝ) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Fin N → ℤ) (η : F →* ℂˣ) (s : ℂ),
      σ₁ ≤ s.re → s.re ≤ σ₂ →
      (1 + |s.im| + ((Finset.univ.sup fun i : Fin N ↦ (a i).natAbs : ℕ) : ℝ)) ^ M *
        ‖modulatedMellin (abelianLieHaar N F) φ (modulatedAbelianLieCharacter a η s)‖ ≤ C := by
  let _ := Fintype.ofFinite F
  obtain ⟨R, hR0, hsupp_u⟩ := exists_u_support_bound hφ
  let μT : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ volume.restrict (Ioc (0 : ℝ) 1)
  choose B hB_nn hB_le using fun (x : F) (k : ℕ) ↦ exists_bound_iteratedFDeriv_pullback hφ x R k
  let σmax : ℝ := max |σ₁| |σ₂| + 1
  have hσmax_pos : 0 < σmax := by positivity
  let C_base (x : F) := 2 * (R + 1) * (Real.exp (σmax * (R + 1)) * B x 0)
  let C_im (x : F) := 2 * (R + 1) * Real.exp (σmax * (R + 1)) *
    ∑ j ∈ Finset.range (M + 1), (M.choose j : ℝ) * σmax ^ j * B x (M - j)
  let C_torus (x : F) := 2 * (R + 1) * (Real.exp (σmax * (R + 1)) * B x M)
  let C_comp (x : F) := 3 ^ M * (C_base x + C_im x + C_torus x)
  have hC_nn (x : F) : 0 ≤ C_comp x :=
    mul_nonneg (by positivity) (add_nonneg
      (add_nonneg (by have := hB_nn x 0; positivity)
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ by
          have := hB_nn x (M - j); positivity)))
      (by have := hB_nn x M; positivity))
  refine ⟨∑ x : F, C_comp x, Finset.sum_nonneg fun x _ ↦ hC_nn x, fun a η s hσ₁ hσ₂ ↦ ?_⟩
  have hσ_abs : |s.re| ≤ σmax := by
    have h1 : |s.re| ≤ max |σ₁| |σ₂| := abs_le.mpr
      ⟨by linarith [neg_abs_le σ₁, le_max_left |σ₁| |σ₂|],
       by linarith [le_abs_self σ₂, le_max_right |σ₁| |σ₂|]⟩
    linarith
  set A_sup : ℝ := ((Finset.univ.sup fun i : Fin N ↦ (a i).natAbs : ℕ) : ℝ)
  have hA_nn : 0 ≤ A_sup := Nat.cast_nonneg _
  rw [modulatedMellin_abelianLie_eq_sum_integral hφ a η s]
  refine ((mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans_eq
    (Finset.mul_sum _ _ _)).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  have hη_norm : ‖(η x : ℂ)‖ = 1 := norm_eq_one_of_pow_eq_one
    (by rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one])
    Fintype.card_ne_zero
  rw [norm_mul, hη_norm, one_mul]
  set I_x : ℂ := ∫ u : ℝ, Complex.exp (s * u) *
    ∫ θ : Fin N → ℝ, abelianLieCoordPullback φ x (θ, u) *
      (∏ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * (a j : ℂ) * θ j)) ∂μT
  have hinner_zero {u : ℝ} (hu : R < |u|) :
      (∫ θ : Fin N → ℝ, abelianLieCoordPullback φ x (θ, u) *
        (∏ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * (a j : ℂ) * θ j)) ∂μT) = 0 := by
    rw [show (fun θ : Fin N → ℝ ↦ abelianLieCoordPullback φ x (θ, u) *
          (∏ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * (a j : ℂ) * θ j))) = fun _ ↦ 0 from
        funext fun θ ↦ by rw [hsupp_u x θ hu, zero_mul], integral_zero]
  have hbound_base : ‖I_x‖ ≤ C_base x := by
    refine norm_integral_le_of_support_R hR0 (by have := hB_nn x 0; positivity)
      (fun u hu ↦ by rw [hinner_zero hu, mul_zero]) fun u hu ↦ ?_
    rw [norm_mul]
    refine mul_le_mul (norm_cexp_strip_le hσmax_pos hσ_abs hu)
      ((norm_integral_le_integral_norm _).trans <|
        (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const (B x 0)) (Eventually.of_forall fun θ ↦ by
            dsimp only
            rw [norm_mul, norm_torusPhaseProd_eq_one, mul_one, ← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
            exact hB_le x 0 θ hu)).trans_eq
          (by rw [integral_const, measureReal_univ_pi_Ioc, one_smul]))
      (norm_nonneg _) (Real.exp_pos _).le
  have hbound_im : |s.im| ^ M * ‖I_x‖ ≤ C_im x :=
    component_im_decay_bound hφ x hR0 hσmax_pos (hsupp_u x) (hB_nn x) (hB_le x) M a hσ_abs
  have hbound_torus : A_sup ^ M * ‖I_x‖ ≤ C_torus x := by
    rcases Nat.eq_zero_or_pos M with rfl | hM_pos
    · simpa only [pow_zero, one_mul] using hbound_base
    · by_cases hsup0 : (Finset.univ.sup fun i : Fin N ↦ (a i).natAbs) = 0
      · have hA0 : A_sup = 0 := by simp [A_sup, hsup0]
        rw [hA0, zero_pow hM_pos.ne', zero_mul]; have := hB_nn x M; positivity
      · have hne_univ : (Finset.univ : Finset (Fin N)).Nonempty := by
          by_contra hemp; exact hsup0 (by simp [Finset.not_nonempty_iff_eq_empty.mp hemp])
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne_univ
          fun i : Fin N ↦ (a i).natAbs
        have hai_le : A_sup ≤ |2 * Real.pi * (a i₀ : ℝ)| := by
          rw [show A_sup = |(a i₀ : ℝ)| by simp [A_sup, hi₀], abs_mul, abs_of_pos Real.two_pi_pos]
          nlinarith [Real.two_le_pi, abs_nonneg (a i₀ : ℝ)]
        let W : ℝ := |2 * Real.pi * (a i₀ : ℝ)| ^ M
        have hW_nn : 0 ≤ W := pow_nonneg (abs_nonneg _) M
        have hmove : W * ‖I_x‖ = ‖∫ u : ℝ, ((W : ℝ) : ℂ) * (Complex.exp (s * u) *
            ∫ θ : Fin N → ℝ, abelianLieCoordPullback φ x (θ, u) *
              (∏ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * (a j : ℂ) * θ j)) ∂μT)‖ := by
          rw [integral_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg hW_nn]
        refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA_nn hai_le M)
          (norm_nonneg _)).trans (hmove.trans_le ?_)
        refine norm_integral_le_of_support_R hR0 (by have := hB_nn x M; positivity)
          (fun u hu ↦ by rw [hinner_zero hu, mul_zero, mul_zero]) fun u hu ↦ ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hW_nn,
          mul_left_comm W]
        refine mul_le_mul (norm_cexp_strip_le hσmax_pos hσ_abs hu) ?_
          (by positivity) (Real.exp_pos _).le
        let G_u (θ : Fin N → ℝ) : ℂ := abelianLieCoordPullback φ x (θ, u)
        have hGu_per (i : Fin N) (θ : Fin N → ℝ) :
            G_u (Function.update θ i (θ i + 1)) = G_u θ := by
          change φ (fun j ↦ Circle.exp (2 * Real.pi * Function.update θ i (θ i + 1) j), x,
            expPosReal u) = φ (fun j ↦ Circle.exp (2 * Real.pi * θ j), x, expPosReal u)
          congr 1; congr 1; funext j
          by_cases hji : j = i
          · subst hji; simp only [Function.update_self]; apply Circle.ext
            rw [Circle.coe_exp, Circle.coe_exp,
              show (((2 * Real.pi * (θ j + 1) : ℝ) : ℂ) * Complex.I) =
                ((2 * Real.pi * θ j : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I by
                push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
          · simp [Function.update_of_ne hji]
        have hGu_BM (θ : Fin N → ℝ) : ‖iteratedFDeriv ℝ M G_u θ‖ ≤ B x M := by
          let inl_clm := ContinuousLinearMap.inl ℝ (Fin N → ℝ) ℝ
          have hGu_eq : G_u = (fun p ↦ abelianLieCoordPullback φ x (p + (0, u))) ∘ inl_clm :=
            funext fun _ ↦ by simp [G_u, inl_clm]
          have hsh : ContDiff ℝ ∞ (fun p ↦ abelianLieCoordPullback φ x (p + (0, u))) :=
            (hφ.contDiff_pullback x).comp (contDiff_id.add contDiff_const)
          rw [hGu_eq, inl_clm.iteratedFDeriv_comp_right hsh θ (i := M) (by exact_mod_cast le_top)]
          refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
          have hpt_eq : inl_clm θ + (0, u) = (θ, u) := by simp [inl_clm]
          rw [iteratedFDeriv_comp_add_right M ((0 : Fin N → ℝ), u) (inl_clm θ),
            Finset.prod_const, Finset.card_univ, Fintype.card_fin, hpt_eq]
          have hinl_le : ‖inl_clm‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
            fun v ↦ by simp [inl_clm, Prod.norm_def]
          exact (mul_le_mul (hB_le x M θ hu) (pow_le_pow_left₀ (norm_nonneg _) hinl_le M)
            (pow_nonneg (norm_nonneg _) M) (hB_nn x M)).trans_eq (by simp)
        have hGu_B0 (θ : Fin N → ℝ) : ‖G_u θ‖ ≤ B x 0 := by
          simpa only [G_u, norm_iteratedFDeriv_zero] using hB_le x 0 θ hu
        exact torus_integral_coord_ibp
          ((hφ.contDiff_pullback x).comp (contDiff_id.prodMk contDiff_const)) hGu_per M
          hGu_B0 hGu_BM (hB_nn x M) a i₀
  have h3pow : (1 + |s.im| + A_sup) ^ M ≤ 3 ^ M * (1 + |s.im| ^ M + A_sup ^ M) := by
    let m_val := max (1 : ℝ) (max |s.im| A_sup)
    have hsum_le : 1 + |s.im| + A_sup ≤ 3 * m_val := by
      linarith [le_max_left (1 : ℝ) (max |s.im| A_sup),
        (le_max_left |s.im| A_sup).trans (le_max_right (1 : ℝ) _),
        (le_max_right |s.im| A_sup).trans (le_max_right (1 : ℝ) _)]
    have hm_pow : m_val ^ M ≤ 1 + |s.im| ^ M + A_sup ^ M := by
      dsimp only [m_val]
      rcases max_cases (1 : ℝ) (max |s.im| A_sup) with ⟨h1, -⟩ | ⟨h2, -⟩
      · rw [h1, one_pow]; linarith [pow_nonneg (abs_nonneg s.im) M, pow_nonneg hA_nn M]
      · rw [h2]; rcases max_cases |s.im| A_sup with ⟨h3, -⟩ | ⟨h4, -⟩
        · rw [h3]; linarith [pow_nonneg hA_nn M]
        · rw [h4]; linarith [pow_nonneg (abs_nonneg s.im) M]
    exact (pow_le_pow_left₀ (by linarith [abs_nonneg s.im]) hsum_le M).trans
      ((mul_pow 3 m_val M).trans_le (mul_le_mul_of_nonneg_left hm_pow (by positivity)))
  have hdist : 3 ^ M * (1 + |s.im| ^ M + A_sup ^ M) * ‖I_x‖ =
      3 ^ M * (‖I_x‖ + |s.im| ^ M * ‖I_x‖ + A_sup ^ M * ‖I_x‖) := by ring
  exact ((mul_le_mul_of_nonneg_right h3pow (norm_nonneg _)).trans_eq hdist).trans
    (by dsimp only [C_comp]; gcongr)

end UniformRapidDecay

/-! ### 5. Polynomial Strip Density and Absolute Convergence (Lemma B.4.4.8) -/

section PolynomialStripDensity

section CharCoords

variable {N : ℕ} {F : Type*} [CommGroup F] [TopologicalSpace F] [DiscreteTopology F]

/-- The torus-frequency coordinate `a : Fin N → ℤ` of `c : ModulatedAbelianLie N F →ₜ* ℂˣ`. -/
def abelianLieCharFreq (c : ModulatedAbelianLie N F →ₜ* ℂˣ) : Fin N → ℤ :=
  (modulatedAbelianLieCharacterEquiv.symm c).1

@[simp] theorem abelianLieCharFreq_character (a : Fin N → ℤ) (η : F →* ℂˣ) (s : ℂ) :
    abelianLieCharFreq (modulatedAbelianLieCharacter a η s) = a := by simp [abelianLieCharFreq]

/-- The finite-component character `η : F →* ℂˣ` of `c : ModulatedAbelianLie N F →ₜ* ℂˣ`. -/
def abelianLieCharFinite (c : ModulatedAbelianLie N F →ₜ* ℂˣ) : F →* ℂˣ :=
  (modulatedAbelianLieCharacterEquiv.symm c).2.1

@[simp] theorem abelianLieCharFinite_character (a : Fin N → ℤ) (η : F →* ℂˣ) (s : ℂ) :
    abelianLieCharFinite (modulatedAbelianLieCharacter a η s) = η := by simp [abelianLieCharFinite]

variable [Fintype F] [IsTopologicalGroup F]

@[simp] theorem abelianLie_charExponent_eq (c : ModulatedAbelianLie N F →ₜ* ℂˣ) :
    (ModulatedLCAGroup.abelianLie N F).charExponent c =
      (modulatedAbelianLieCharacterEquiv.symm c).2.2 := by
  obtain ⟨⟨a, η, s⟩, rfl⟩ := modulatedAbelianLieCharacterEquiv.surjective c
  simp only [modulatedAbelianLieCharacterEquiv_apply, modulatedAbelianLieCharacterEquiv_symm_apply]
  apply posRealCharacter_injective
  rw [← (ModulatedLCAGroup.abelianLie N F).comp_sectionHom_eq_posRealCharacter]
  exact ContinuousMonoidHom.ext fun t ↦ by simp

theorem modulatedAbelianLieCharacter_eta (c : ModulatedAbelianLie N F →ₜ* ℂˣ) :
    modulatedAbelianLieCharacter (abelianLieCharFreq c) (abelianLieCharFinite c)
      ((ModulatedLCAGroup.abelianLie N F).charExponent c) = c := by
  rw [abelianLie_charExponent_eq]
  exact (modulatedAbelianLieCharacterEquiv_apply _ _ _).symm.trans
    (modulatedAbelianLieCharacterEquiv.apply_symm_apply c)

/-- Height-and-frequency weight `1 + |Im(s)| + sup_i |a_i| ≥ 1` on `ModulatedAbelianLie N F`. -/
def abelianLieCharHeight (c : ModulatedAbelianLie N F →ₜ* ℂˣ) : ℝ :=
  1 + |((ModulatedLCAGroup.abelianLie N F).charExponent c).im| +
    ((Finset.univ.sup fun i : Fin N ↦ (abelianLieCharFreq c i).natAbs : ℕ) : ℝ)

@[simp] theorem abelianLieCharHeight_character (a : Fin N → ℤ) (η : F →* ℂˣ) (s : ℂ) :
    abelianLieCharHeight (modulatedAbelianLieCharacter a η s) =
      1 + |s.im| + ((Finset.univ.sup fun i : Fin N ↦ (a i).natAbs : ℕ) : ℝ) := by
  rw [abelianLieCharHeight, abelianLie_charExponent_eq,
    modulatedAbelianLieCharacterEquiv_symm_apply, abelianLieCharFreq_character]

theorem one_le_abelianLieCharHeight (c : ModulatedAbelianLie N F →ₜ* ℂˣ) :
    1 ≤ abelianLieCharHeight c := by
  unfold abelianLieCharHeight
  linarith [abs_nonneg ((ModulatedLCAGroup.abelianLie N F).charExponent c).im,
    (Nat.cast_nonneg (Finset.univ.sup fun i : Fin N ↦ (abelianLieCharFreq c i).natAbs) :
      (0 : ℝ) ≤ _)]

/-- Unit frequency-height cell `Z ∩ {(a, η, s) : k ≤ Im(s) < k + 1}` in `Z`. -/
def abelianLieStripCell (Z : Set (ModulatedAbelianLie N F →ₜ* ℂˣ))
    (a : Fin N → ℤ) (η : F →* ℂˣ) (k : ℤ) : Set (ModulatedAbelianLie N F →ₜ* ℂˣ) :=
  {c ∈ Z | abelianLieCharFreq c = a ∧ abelianLieCharFinite c = η ∧
    (k : ℝ) ≤ ((ModulatedLCAGroup.abelianLie N F).charExponent c).im ∧
    ((ModulatedLCAGroup.abelianLie N F).charExponent c).im < (k : ℝ) + 1}

/-- **Polynomial strip density** for `Z ⊆ Ω(ModulatedAbelianLie N F)`: `Z` lies in a bounded
vertical strip `σ₁ ≤ Re(s) ≤ σ₂`, every unit cell `(a, η, [k, k + 1))` is finite, and its
cardinality grows at most polynomially in `1 + |k| + sup_i |a_i|`. -/
structure HasPolynomialStripDensity (Z : Set (ModulatedAbelianLie N F →ₜ* ℂˣ)) : Prop where
  /-- Uniform bounded real-part strip `σ₁ ≤ Re(charExponent c) ≤ σ₂` on `Z`. -/
  exists_strip : ∃ σ₁ σ₂ : ℝ, ∀ c ∈ Z,
    σ₁ ≤ ((ModulatedLCAGroup.abelianLie N F).charExponent c).re ∧
      ((ModulatedLCAGroup.abelianLie N F).charExponent c).re ≤ σ₂
  /-- Polynomial upper bound on the cardinality of each unit cell `(a, η, [k, k + 1))`. -/
  exists_cell_bound : ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (a : Fin N → ℤ) (η : F →* ℂˣ) (k : ℤ),
    (abelianLieStripCell Z a η k).Finite ∧
      ((abelianLieStripCell Z a η k).ncard : ℝ) ≤
        C * (1 + |(k : ℝ)| + ((Finset.univ.sup fun i : Fin N ↦ (a i).natAbs : ℕ) : ℝ)) ^ d

end CharCoords

private lemma finite_monoidHom_complexUnits (F : Type*) [CommGroup F] [Finite F] :
    Finite (F →* ℂˣ) := by
  let _ : Fintype F := Fintype.ofFinite F
  have _ : NeZero (Fintype.card F) := ⟨Fintype.card_ne_zero⟩
  exact Finite.of_injective
    (fun (η : F →* ℂˣ) (x : F) ↦ (⟨η x, (_root_.mem_rootsOfUnity (Fintype.card F) (η x)).mpr
      (by rw [← map_pow, pow_card_eq_one, map_one])⟩ : rootsOfUnity (Fintype.card F) ℂ))
    fun _ _ h ↦ MonoidHom.ext fun x ↦ Subtype.ext_iff.mp (congrFun h x)

private lemma summable_one_add_abs_int_inv_sq : Summable fun k : ℤ ↦ ((1 + |(k : ℝ)|) ^ 2)⁻¹ := by
  have hnat : Summable fun n : ℕ ↦ ((1 + (n : ℝ)) ^ 2)⁻¹ :=
    (show (fun n : ℕ ↦ ((1 + (n : ℝ)) ^ 2)⁻¹) = fun n ↦ 1 / (((n + 1 : ℕ) : ℝ) ^ 2) from
      funext fun n ↦ by rw [Nat.cast_add, Nat.cast_one, add_comm, one_div]) ▸
      (_root_.summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  exact Summable.of_nat_of_neg
    (hnat.congr fun n ↦ by rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)])
    (hnat.congr fun n ↦ by
      rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)])

private lemma summable_torus_height_grid (N : ℕ) :
    Summable fun p : (Fin N → ℤ) × ℤ ↦
      ((1 + |(p.2 : ℝ)| + ((Finset.univ.sup fun i : Fin N ↦ (p.1 i).natAbs : ℕ) : ℝ)) ^
        (2 * N + 2))⁻¹ := by
  have htorus : Summable fun a : Fin N → ℤ ↦ ∏ i : Fin N, ((1 + |(a i : ℝ)|) ^ 2)⁻¹ := by
    induction N with
    | zero => exact Summable.of_finite
    | succ m ih =>
      rw [← (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℤ) 0).toEquiv.symm.summable_iff]
      refine (summable_one_add_abs_int_inv_sq.mul_of_nonneg ih (fun _ ↦ by positivity)
        (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)).congr fun ⟨z, rest⟩ ↦ ?_
      change ((1 + |(z : ℝ)|) ^ 2)⁻¹ * (∏ i : Fin m, ((1 + |(rest i : ℝ)|) ^ 2)⁻¹) =
        ∏ i : Fin (m + 1),
          ((1 + |((Fin.insertNth (α := fun _ ↦ ℤ) 0 z rest i : ℤ) : ℝ)|) ^ 2)⁻¹
      rw [Fin.prod_univ_succ]; simp
  have hprod_sum : Summable fun p : (Fin N → ℤ) × ℤ ↦
      ((1 + |(p.2 : ℝ)|) ^ 2)⁻¹ * ∏ i : Fin N, ((1 + |(p.1 i : ℝ)|) ^ 2)⁻¹ :=
    (htorus.mul_of_nonneg summable_one_add_abs_int_inv_sq
      (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity) (fun _ ↦ by positivity)).congr
      fun ⟨_, _⟩ ↦ mul_comm _ _
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun ⟨a, k⟩ ↦ ?_) hprod_sum
  dsimp only; rw [Finset.prod_inv_distrib, ← mul_inv]
  refine inv_anti₀ (mul_pos (by positivity) (Finset.prod_pos fun _ _ ↦ by positivity)) ?_
  set S : ℝ := 1 + |(k : ℝ)| + ((Finset.univ.sup fun i : Fin N ↦ (a i).natAbs : ℕ) : ℝ)
  have h1 : 1 + |(k : ℝ)| ≤ S := by
    linarith [(Nat.cast_nonneg (Finset.univ.sup fun i : Fin N ↦ (a i).natAbs) : (0 : ℝ) ≤ _)]
  have hai (i : Fin N) : 1 + |(a i : ℝ)| ≤ S := by
    have hle_real : |(a i : ℝ)| ≤ ((Finset.univ.sup fun j : Fin N ↦ (a j).natAbs : ℕ) : ℝ) := by
      have ha_eq : ((a i).natAbs : ℝ) = |(a i : ℝ)| := by simp
      rw [← ha_eq]
      exact Nat.cast_le.mpr (Finset.le_sup (f := fun j : Fin N ↦ (a j).natAbs) (Finset.mem_univ i))
    linarith [abs_nonneg (k : ℝ)]
  calc (1 + |(k : ℝ)|) ^ 2 * ∏ i : Fin N, (1 + |(a i : ℝ)|) ^ 2
      ≤ S ^ 2 * ∏ _i : Fin N, S ^ 2 :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) h1 2)
          (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦
            pow_le_pow_left₀ (by positivity) (hai i) 2)
          (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
    _ = S ^ (2 * N + 2) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_add, add_comm]

/-- Polynomial strip density implies summability of `abelianLieCharHeight c ^ (-M)` over `c : Z`
for `M = d + 2 * N + 2`. -/
theorem HasPolynomialStripDensity.exists_summable_charHeight_inv_pow {N : ℕ} {F : Type*}
    [CommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F] [IsTopologicalGroup F]
    {Z : Set (ModulatedAbelianLie N F →ₜ* ℂˣ)} (hZ : HasPolynomialStripDensity Z) :
    ∃ M : ℕ, Summable fun c : Z ↦ (abelianLieCharHeight c.1) ^ (-(M : ℝ)) := by
  classical
  obtain ⟨d, C, hC0, hcell⟩ := hZ.exists_cell_bound
  let M : ℕ := d + (2 * N + 2)
  refine ⟨M, ?_⟩
  let cellIdx (c : Z) : (Fin N → ℤ) × (F →* ℂˣ) × ℤ :=
    (abelianLieCharFreq c.1, abelianLieCharFinite c.1,
      ⌊((ModulatedLCAGroup.abelianLie N F).charExponent c.1).im⌋)
  let sigmaEquiv := Equiv.sigmaFiberEquiv cellIdx
  rw [← sigmaEquiv.summable_iff]
  have hf_nn (x : Σ idx, {c : Z // cellIdx c = idx}) :
      0 ≤ (abelianLieCharHeight (sigmaEquiv x).1) ^ (-(M : ℝ)) :=
    Real.rpow_nonneg (le_trans zero_le_one (one_le_abelianLieCharHeight _)) _
  have hfiber_emb (a : Fin N → ℤ) (η : F →* ℂˣ) (k : ℤ) :
      {c : Z // cellIdx c = (a, η, k)} ↪ abelianLieStripCell Z a η k :=
    ⟨fun ⟨c, hc⟩ ↦ ⟨c.1, c.2, (Prod.ext_iff.mp hc).1, (Prod.ext_iff.mp (Prod.ext_iff.mp hc).2).1,
        by have hk : ⌊((ModulatedLCAGroup.abelianLie N F).charExponent c.1).im⌋ = k :=
             (Prod.ext_iff.mp (Prod.ext_iff.mp hc).2).2
           exact ⟨hk ▸ Int.floor_le _, hk ▸ Int.lt_floor_add_one _⟩⟩,
     fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ hxy ↦
       Subtype.ext (Subtype.ext (congrArg (fun p : abelianLieStripCell Z a η k ↦ p.1) hxy))⟩
  have hfiber_fin : ∀ idx : (Fin N → ℤ) × (F →* ℂˣ) × ℤ, Finite {c : Z // cellIdx c = idx} := by
    rintro ⟨a, η, k⟩; let _ := (hcell a η k).1.to_subtype
    exact Finite.of_injective (hfiber_emb a η k) (hfiber_emb a η k).injective
  refine (summable_sigma_of_nonneg hf_nn).mpr ⟨fun _ ↦ Summable.of_finite, ?_⟩
  let _ : Finite (F →* ℂˣ) := finite_monoidHom_complexUnits F
  have hfiber_le : ∀ idx : (Fin N → ℤ) × (F →* ℂˣ) × ℤ,
      (∑' x : {c : Z // cellIdx c = idx},
          (abelianLieCharHeight (sigmaEquiv ⟨idx, x⟩).1) ^ (-(M : ℝ))) ≤
        (C * (2 : ℝ) ^ M) *
          ((1 + |(idx.2.2 : ℝ)| +
            ((Finset.univ.sup fun i : Fin N ↦ (idx.1 i).natAbs : ℕ) : ℝ)) ^ (2 * N + 2))⁻¹ := by
    rintro ⟨a, η, k⟩
    let _ := Fintype.ofFinite {c : Z // cellIdx c = (a, η, k)}
    rw [tsum_fintype]
    set H_grid : ℝ := 1 + |(k : ℝ)| + ((Finset.univ.sup fun i : Fin N ↦ (a i).natAbs : ℕ) : ℝ)
    have hH_grid_pos : 1 ≤ H_grid := by
      linarith [abs_nonneg (k : ℝ),
        (Nat.cast_nonneg (Finset.univ.sup fun i : Fin N ↦ (a i).natAbs) : (0 : ℝ) ≤ _)]
    have hterm : ∀ x : {c : Z // cellIdx c = (a, η, k)},
        (abelianLieCharHeight x.1.1) ^ (-(M : ℝ)) ≤ (2 : ℝ) ^ M * (H_grid ^ M)⁻¹ := by
      rintro ⟨c, hc⟩
      have ha_eq : abelianLieCharFreq c.1 = a := (Prod.ext_iff.mp hc).1
      have hk_eq : ⌊((ModulatedLCAGroup.abelianLie N F).charExponent c.1).im⌋ = k :=
        (Prod.ext_iff.mp (Prod.ext_iff.mp hc).2).2
      have him_b : |(k : ℝ)| ≤ |((ModulatedLCAGroup.abelianLie N F).charExponent c.1).im| + 1 := by
        have h1 := hk_eq ▸ Int.floor_le ((ModulatedLCAGroup.abelianLie N F).charExponent c.1).im
        have h2 := hk_eq ▸
          Int.lt_floor_add_one ((ModulatedLCAGroup.abelianLie N F).charExponent c.1).im
        exact abs_le.mpr
          ⟨by linarith [neg_abs_le ((ModulatedLCAGroup.abelianLie N F).charExponent c.1).im],
           by linarith [le_abs_self ((ModulatedLCAGroup.abelianLie N F).charExponent c.1).im]⟩
      have hH_le_two : H_grid ≤ 2 * abelianLieCharHeight c.1 := by
        dsimp only [H_grid, abelianLieCharHeight]; rw [ha_eq]
        linarith [abs_nonneg ((ModulatedLCAGroup.abelianLie N F).charExponent c.1).im,
          (Nat.cast_nonneg (Finset.univ.sup fun i : Fin N ↦ (a i).natAbs) : (0 : ℝ) ≤ _)]
      have hHc_pos : 0 < abelianLieCharHeight c.1 :=
        lt_of_lt_of_le zero_lt_one (one_le_abelianLieCharHeight c.1)
      rw [Real.rpow_neg hHc_pos.le, Real.rpow_natCast]
      calc ((abelianLieCharHeight c.1) ^ M)⁻¹
          ≤ ((H_grid / 2) ^ M)⁻¹ :=
            inv_anti₀ (pow_pos (by linarith) M) (pow_le_pow_left₀ (by linarith) (by linarith) M)
        _ = (2 : ℝ) ^ M * (H_grid ^ M)⁻¹ := by rw [div_pow, inv_div, div_eq_mul_inv]
    have hcard_le : (Fintype.card {c : Z // cellIdx c = (a, η, k)} : ℝ) ≤ C * H_grid ^ d := by
      let _ := (hcell a η k).1.fintype
      have hle_nat : Fintype.card {c : Z // cellIdx c = (a, η, k)} ≤
          (abelianLieStripCell Z a η k).ncard := by
        rw [Set.ncard_eq_toFinset_card _ (hcell a η k).1, Set.Finite.card_toFinset]
        exact Fintype.card_le_of_injective _ (hfiber_emb a η k).injective
      exact (Nat.cast_le.mpr hle_nat).trans (hcell a η k).2
    have hcancel : H_grid ^ d * (H_grid ^ M)⁻¹ = (H_grid ^ (2 * N + 2))⁻¹ := by
      rw [show M = d + (2 * N + 2) from rfl, pow_add, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero d (by linarith)), one_mul]
    calc (∑ x : {c : Z // cellIdx c = (a, η, k)}, (abelianLieCharHeight x.1.1) ^ (-(M : ℝ)))
        ≤ (Fintype.card {c : Z // cellIdx c = (a, η, k)} : ℝ) * ((2 : ℝ) ^ M * (H_grid ^ M)⁻¹) :=
          (Finset.sum_le_sum fun x _ ↦ hterm x).trans_eq <| by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (C * H_grid ^ d) * ((2 : ℝ) ^ M * (H_grid ^ M)⁻¹) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (C * (2 : ℝ) ^ M) * (H_grid ^ (2 * N + 2))⁻¹ := by rw [← hcancel]; ring
  have hrhs_sum : Summable fun idx : (Fin N → ℤ) × (F →* ℂˣ) × ℤ ↦
      (C * (2 : ℝ) ^ M) *
        ((1 + |(idx.2.2 : ℝ)| +
          ((Finset.univ.sup fun i : Fin N ↦ (idx.1 i).natAbs : ℕ) : ℝ)) ^ (2 * N + 2))⁻¹ := by
    let e_idx : ((Fin N → ℤ) × (F →* ℂˣ) × ℤ) ≃ (F →* ℂˣ) × ((Fin N → ℤ) × ℤ) :=
      ⟨fun ⟨a, η, k⟩ ↦ (η, (a, k)), fun ⟨η, ⟨a, k⟩⟩ ↦ (a, η, k), fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← e_idx.symm.summable_iff]
    exact ((Summable.of_finite (f := fun _ : F →* ℂˣ ↦ (1 : ℝ))).mul_of_nonneg
      ((summable_torus_height_grid N).mul_left (C * (2 : ℝ) ^ M))
      (fun _ ↦ zero_le_one) (fun _ ↦ by positivity)).congr fun ⟨_, ⟨_, _⟩⟩ ↦ one_mul _
  exact Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ hf_nn _) hfiber_le hrhs_sum

/-- **Lemma B.4.4.8 (Absolute convergence of twisted Mellin transform sums)**:
for `Z ⊆ Ω(ModulatedAbelianLie N F)` with `HasPolynomialStripDensity Z`, smooth compactly
supported `φ`, and any `α : ℝ`, `∑_{c ∈ Z} ‖∫_G φ(g) ‖g‖^α c(g) dμ_G(g)‖` is summable. -/
theorem summable_norm_modulatedMellin_of_hasPolynomialStripDensity {N : ℕ} {F : Type*}
    [CommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F] [IsTopologicalGroup F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F]
    {Z : Set (ModulatedAbelianLie N F →ₜ* ℂˣ)} (hZ : HasPolynomialStripDensity Z)
    {φ : ModulatedAbelianLie N F → ℂ} (hφ : IsSmoothCompactlySupportedLie φ) (α : ℝ) :
    Summable fun c : Z ↦
      ‖modulatedMellin (abelianLieHaar N F)
        (fun g ↦ φ g * (((ModulatedLCAGroup.abelianLie N F).normReal g ^ α : ℝ) : ℂ)) c.1‖ := by
  obtain ⟨σ₁, σ₂, hstrip⟩ := hZ.exists_strip
  obtain ⟨M, hsum_M⟩ := hZ.exists_summable_charHeight_inv_pow
  obtain ⟨C, _, hdecay⟩ := exists_strip_rapid_decay_modulatedMellin (hφ.mul_normReal_rpow α) σ₁ σ₂ M
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun c ↦ ?_) (hsum_M.mul_left C)
  have hdec := hdecay (abelianLieCharFreq c.1) (abelianLieCharFinite c.1)
    ((ModulatedLCAGroup.abelianLie N F).charExponent c.1) (hstrip c.1 c.2).1 (hstrip c.1 c.2).2
  rw [modulatedAbelianLieCharacter_eta c.1] at hdec
  have hH_pos : 0 < abelianLieCharHeight c.1 :=
    lt_of_lt_of_le zero_lt_one (one_le_abelianLieCharHeight c.1)
  rw [Real.rpow_neg hH_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos hH_pos M), mul_comm]
  exact hdec

/-- Untwisted specialization (`α = 0`) of **Lemma B.4.4.8** for any Haar measure `μ`. -/
theorem summable_norm_modulatedMellin_abelianLie {N : ℕ} {F : Type*}
    [CommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F] [IsTopologicalGroup F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F]
    (μ : Measure (ModulatedAbelianLie N F)) [μ.IsHaarMeasure]
    {Z : Set (ModulatedAbelianLie N F →ₜ* ℂˣ)} (hZ : HasPolynomialStripDensity Z)
    {φ : ModulatedAbelianLie N F → ℂ} (hφ : IsSmoothCompactlySupportedLie φ) :
    Summable fun c : Z ↦ ‖modulatedMellin μ φ c.1‖ := by
  have hsmul : μ = Measure.haarScalarFactor μ (abelianLieHaar N F) • abelianLieHaar N F :=
    Measure.isMulLeftInvariant_eq_smul μ (abelianLieHaar N F)
  have hsum0 := summable_norm_modulatedMellin_of_hasPolynomialStripDensity hZ hφ 0
  rw [show (fun g ↦ φ g * (((ModulatedLCAGroup.abelianLie N F).normReal g ^ (0 : ℝ) : ℝ) : ℂ)) =
    φ from funext fun _ ↦ by simp] at hsum0
  refine (hsum0.mul_left (Measure.haarScalarFactor μ (abelianLieHaar N F) : ℝ)).congr fun c ↦ ?_
  conv_rhs => rw [hsmul]
  rw [modulatedMellin_smul_measure, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (NNReal.coe_nonneg _)]

end PolynomialStripDensity

/-! ### 6. Concrete Non-Degenerate Intended-Domain Witnesses -/

section Witnesses

private def witnessBumpProfile : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- Explicit nonzero smooth compactly supported test function on
`ModulatedAbelianLie 1 (Multiplicative (ZMod 2))`, varying on all three factors. -/
def witnessLieBump : ModulatedAbelianLie 1 (Multiplicative (ZMod 2)) → ℂ :=
  fun p ↦ if p.2.1 = 1 then ((p.1 0 : ℂ) + 2) * (witnessBumpProfile (logPosReal p.2.2) : ℂ) else 0

@[simp] theorem witnessLieBump_one : witnessLieBump (1, 1, 1) = 3 := by
  have h0 : witnessBumpProfile (logPosReal 1) = 1 := by
    rw [logPosReal_one]
    exact witnessBumpProfile.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  simp only [witnessLieBump, ite_true, Pi.one_apply, Circle.coe_one, h0, Complex.ofReal_one,
    mul_one]; norm_num

theorem witnessLieBump_isSmoothCompactlySupportedLie :
    witnessLieBump ≠ 0 ∧ IsSmoothCompactlySupportedLie witnessLieBump := by
  refine ⟨fun h ↦ by
    have h1 := congrFun h (1, 1, 1); rw [witnessLieBump_one, Pi.zero_apply] at h1; norm_num at h1,
    ⟨fun x ↦ ?_, ?_⟩⟩
  · by_cases hx : x = 1
    · have heq : abelianLieCoordPullback witnessLieBump x = fun p : (Fin 1 → ℝ) × ℝ ↦
          (Complex.exp (((2 * Real.pi * p.1 0 : ℝ) : ℂ) * Complex.I) + 2) *
            (witnessBumpProfile p.2 : ℂ) := funext fun ⟨_, _⟩ ↦ by
        simp [abelianLieCoordPullback_apply, witnessLieBump, hx, Circle.coe_exp]
      rw [heq]
      have hcoord : ContDiff ℝ ∞ (fun p : (Fin 1 → ℝ) × ℝ ↦ p.1 0) :=
        (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp contDiff_fst
      exact ((Complex.contDiff_exp.comp
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hcoord)).mul contDiff_const)).add
        contDiff_const).mul
        (Complex.ofRealCLM.contDiff.comp (witnessBumpProfile.contDiff.comp contDiff_snd))
    · exact (funext fun ⟨_, _⟩ ↦ by
        simp [abelianLieCoordPullback_apply, witnessLieBump, hx] :
        abelianLieCoordPullback witnessLieBump x = fun _ ↦ 0) ▸ contDiff_const
  · let K : Set (ModulatedAbelianLie 1 (Multiplicative (ZMod 2))) :=
      Set.univ ×ˢ (Set.univ ×ˢ (expPosReal '' Metric.closedBall (0 : ℝ) 2))
    have hK : IsCompact K := isCompact_univ.prod (isCompact_univ.prod
      ((isCompact_closedBall (0 : ℝ) 2).image expPosRealHomeomorph.continuous))
    refine HasCompactSupport.of_support_subset_isCompact hK fun p hp ↦
      ⟨trivial, trivial, ⟨logPosReal p.2.2, ?_, expPosReal_logPosReal p.2.2⟩⟩
    by_contra hnot; rw [Metric.mem_closedBall, not_le] at hnot
    exact hp (by simp [witnessLieBump, witnessBumpProfile.zero_of_le_dist hnot.le])

/-- Infinite vertical-line lattice of characters `s_n = 1/2 + i n` (`n ∈ ℤ`) on
`ModulatedAbelianLie 1 (Multiplicative (ZMod 2))`. -/
def witnessCharLattice : Set (ModulatedAbelianLie 1 (Multiplicative (ZMod 2)) →ₜ* ℂˣ) :=
  Set.range fun n : ℤ ↦
    modulatedAbelianLieCharacter (N := 1) (F := Multiplicative (ZMod 2))
      (fun _ ↦ 0) 1 ((1 / 2 : ℂ) + (n : ℂ) * Complex.I)

/-- `witnessCharLattice` is infinite, satisfies `HasPolynomialStripDensity`, and gives an
unconditionally summable Mellin series for `witnessLieBump` with any norm twist `α : ℝ`. -/
theorem witness_abelianLie_mellin_summable (α : ℝ) :
    let _ : MeasurableSpace (Multiplicative (ZMod 2)) := ⊤
    witnessCharLattice.Infinite ∧ HasPolynomialStripDensity witnessCharLattice ∧
    Summable fun c : witnessCharLattice ↦
      ‖modulatedMellin (abelianLieHaar 1 (Multiplicative (ZMod 2)))
        (fun g ↦ witnessLieBump g *
          (((ModulatedLCAGroup.abelianLie 1 (Multiplicative (ZMod 2))).normReal g ^ α : ℝ) : ℂ))
        c.1‖ := by
  intro _
  have hinj : Function.Injective (fun n : ℤ ↦
      modulatedAbelianLieCharacter (N := 1) (F := Multiplicative (ZMod 2))
        (fun _ ↦ 0) 1 ((1 / 2 : ℂ) + (n : ℂ) * Complex.I)) := fun m n h ↦ by
    have hs := congrArg (fun χ ↦ (modulatedAbelianLieCharacterEquiv.symm χ).2.2.im) h
    simp only [modulatedAbelianLieCharacterEquiv_symm_apply, add_im, mul_im, intCast_re, I_im,
      mul_one, intCast_im, I_re, mul_zero, add_zero] at hs
    exact Int.cast_injective (add_left_cancel hs)
  have hdens : HasPolynomialStripDensity witnessCharLattice := by
    refine ⟨⟨1 / 2, 1 / 2, fun c ⟨n, hn⟩ ↦ by
      rw [← hn, abelianLie_charExponent_eq, modulatedAbelianLieCharacterEquiv_symm_apply]; simp⟩,
      ⟨0, 1, zero_le_one, fun a η k ↦ ?_⟩⟩
    have hsub : (abelianLieStripCell witnessCharLattice a η k).Subsingleton := by
      have hEq {j : ℤ} (h1 : (k : ℝ) ≤ (((1 / 2 : ℂ) + (j : ℂ) * Complex.I).im))
          (h2 : (((1 / 2 : ℂ) + (j : ℂ) * Complex.I).im) < (k : ℝ) + 1) : j = k := by
        have ha : k ≤ j := by simpa using h1
        have hc : j < k + 1 := Int.cast_lt.mp (by exact_mod_cast (by simpa using h2 : (j : ℝ) < _))
        omega
      rintro c₁ ⟨⟨m, rfl⟩, -, -, hm1, hm2⟩ c₂ ⟨⟨n, rfl⟩, -, -, hn1, hn2⟩
      rw [abelianLie_charExponent_eq, modulatedAbelianLieCharacterEquiv_symm_apply] at hm1 hm2
      rw [abelianLie_charExponent_eq, modulatedAbelianLieCharacterEquiv_symm_apply] at hn1 hn2
      rw [hEq hm1 hm2, hEq hn1 hn2]
    have _ : Finite (abelianLieStripCell witnessCharLattice a η k) := hsub.finite.to_subtype
    exact ⟨hsub.finite, by
      rw [pow_zero, mul_one]; exact_mod_cast Set.ncard_le_one_iff_subsingleton.mpr hsub⟩
  exact ⟨Set.infinite_range_of_injective hinj, hdens,
    summable_norm_modulatedMellin_of_hasPolynomialStripDensity hdens
      witnessLieBump_isSmoothCompactlySupportedLie.2 α⟩

end Witnesses

end NumberTheory.HeckeAnalytic
