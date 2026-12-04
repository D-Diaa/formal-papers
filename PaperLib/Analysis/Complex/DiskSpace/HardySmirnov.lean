module

public import PaperLib.Analysis.Complex.DiskSpace.Hilbert
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence

/-!
# Hardy–Smirnov Spaces $H^2(\Omega)$ and Isometric Disc Models

For an open simply connected proper subset $\Omega \subsetneq \mathbb{C}$ parameterized by a
Riemann map $\tau \colon \mathbb{D} \to \Omega$ from the open unit disc
$\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$, the **Hardy–Smirnov space** $H^2(\Omega)$
(also called the Smirnov class $E^2(\Omega)$) consists of all holomorphic functions
$f \colon \Omega \to \mathbb{C}$ whose normalized arc-length $L^2$ means along the level curves
$\Gamma_r = \tau(\{|z| = r\})$ ($0 < r < 1$) are uniformly bounded:
$$\|f\|_{H^2(\Omega)} =
  \left(\sup_{0 < r < 1} \frac{1}{2\pi} \int_{\Gamma_r} |f(w)|^2 \, |dw|\right)^{1/2} < \infty.$$

By Duren's change-of-variables theorem (*Theory of $H^p$ Spaces*, Academic Press, 1970, Ch. 10,
Theorem 10.1, p. 169; see also J. H. Shapiro and W. Smith, *Spaces of harmonic functions with
integrable maximum radial growth*, J. Funct. Anal. 205 (2003), 62–89), choosing a holomorphic
square root $(\tau')^{1/2}$ of $\tau'$ on $\mathbb{D}$ yields a surjective $\mathbb{C}$-linear
isometry
$$V \colon H^2(\Omega) \xrightarrow{\;\sim\;} H^2(\mathbb{D}), \qquad
  (V f)(z) = f(\tau(z))\, \tau'(z)^{1/2},$$
making $H^2(\Omega)$ a separable complex Hilbert space under standard Lean axioms whose norm and
inner product are independent of both the Riemann map branch of $(\tau')^{1/2}$ and, for
$\tau = \mathrm{id}$, agree identically with `Complex.DiskHardySpace 2`.

## Main declarations

* `Complex.IsRiemannMap`, `Complex.invMap`, `Complex.exists_isRiemannMap_of_isSimplyConnected`,
  `Complex.IsAutomorphismOn`: Riemann maps from `Metric.ball (0 : ℂ) 1` onto $\Omega$, holomorphic
  inverses, existence on open simply connected proper domains, and holomorphic automorphisms.
* `Complex.HardySmirnovSpace`, `Complex.HardySmirnovSpace.smirnovCurveMean`,
  `Complex.HardySmirnovSpace.SatisfiesSmirnovBound`, `Complex.HardySmirnovSpace.sqrtDeriv`:
  curve-integral Hardy–Smirnov space $H^2(\Omega)$ and holomorphic square root of $\tau'$.
* `Complex.HardySmirnovSpace.smirnovCurveMean_eq_mul_radialMean`,
  `Complex.HardySmirnovSpace.satisfiesSmirnovBound_iff_satisfiesHardyBound`,
  `Complex.HardySmirnovSpace.satisfiesSmirnovBound_iff_of_sq_eq_deriv`,
  `Complex.HardySmirnovSpace.diskEquiv`, `Complex.HardySmirnovSpace.instInnerProductSpace`,
  `Complex.HardySmirnovSpace.inner_eq_of_sq_eq_deriv`,
  `Complex.HardySmirnovSpace.unitDiscEquiv`: Duren's Hardy–Smirnov criterion, isometric
  equivalence with `DiskHardySpace 2`, diamond-free Hilbert-space structure, branch independence,
  and canonical identification for $\tau = \mathrm{id}$.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Real

namespace Complex

/-! ### 1. Riemann Maps, Holomorphic Inverses, and Domain Automorphisms -/

/-- The open unit disc `Metric.ball (0 : ℂ) 1` is simply connected in `ℂ`. -/
theorem isSimplyConnected_ball_zero_one : IsSimplyConnected (Metric.ball (0 : ℂ) 1) := by
  have : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace (Metric.nonempty_ball.mpr zero_lt_one)
  exact SimplyConnectedSpace.ofContractible _

/-- Typeclass asserting that `τ : ℂ → ℂ` is a **Riemann map** onto `Ω ⊆ ℂ`, i.e., a holomorphic
bijection from `Metric.ball (0 : ℂ) 1` onto `Ω`. -/
class IsRiemannMap (τ : ℂ → ℂ) (Ω : outParam (Set ℂ)) : Prop where
  /-- A Riemann map is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
  differentiableOn : DifferentiableOn ℂ τ (Metric.ball (0 : ℂ) 1)
  /-- A Riemann map restricts to a bijection from `Metric.ball (0 : ℂ) 1` onto `Ω`. -/
  bijOn : Set.BijOn τ (Metric.ball (0 : ℂ) 1) Ω

/-- Unfolding characterization of `Complex.IsRiemannMap`. -/
@[grind =]
theorem isRiemannMap_iff {τ : ℂ → ℂ} {Ω : Set ℂ} :
    IsRiemannMap τ Ω ↔
      DifferentiableOn ℂ τ (Metric.ball (0 : ℂ) 1) ∧ Set.BijOn τ (Metric.ball (0 : ℂ) 1) Ω :=
  ⟨fun h ↦ ⟨h.differentiableOn, h.bijOn⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- The identity map on `ℂ` is a Riemann map onto `Metric.ball (0 : ℂ) 1`. -/
instance instIsRiemannMapId : IsRiemannMap id (Metric.ball (0 : ℂ) 1) where
  differentiableOn := differentiableOn_id
  bijOn := Set.bijOn_id _

/-- A Riemann map sends `Metric.ball (0 : ℂ) 1` into `Ω`. -/
theorem IsRiemannMap.mapsTo {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] :
    Set.MapsTo τ (Metric.ball (0 : ℂ) 1) Ω :=
  IsRiemannMap.bijOn.mapsTo

/-- A Riemann map is injective on `Metric.ball (0 : ℂ) 1`. -/
theorem IsRiemannMap.injOn {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] :
    Set.InjOn τ (Metric.ball (0 : ℂ) 1) :=
  IsRiemannMap.bijOn.injOn

/-- A Riemann map is surjective from `Metric.ball (0 : ℂ) 1` onto `Ω`. -/
theorem IsRiemannMap.surjOn {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] :
    Set.SurjOn τ (Metric.ball (0 : ℂ) 1) Ω :=
  IsRiemannMap.bijOn.surjOn

/-- The image of `Metric.ball (0 : ℂ) 1` under a Riemann map `τ` equals `Ω`. -/
theorem IsRiemannMap.image_eq {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] :
    τ '' Metric.ball (0 : ℂ) 1 = Ω :=
  IsRiemannMap.bijOn.image_eq

/-- The target domain `Ω` of a Riemann map `τ` is nonempty. -/
theorem IsRiemannMap.nonempty (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] : Ω.Nonempty :=
  ⟨τ 0, IsRiemannMap.mapsTo (mem_ball_self zero_lt_one)⟩

/-- The target domain `Ω` of a Riemann map `τ` is open in `ℂ`. -/
theorem IsRiemannMap.isOpen (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] : IsOpen Ω := by
  rw [← IsRiemannMap.image_eq (τ := τ)]
  exact TauCeti.isOpen_image_of_differentiableOn_of_injOn Metric.isOpen_ball
    IsRiemannMap.differentiableOn IsRiemannMap.injOn

/-- The target domain `Ω` of a Riemann map `τ` is connected. -/
theorem IsRiemannMap.isConnected (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] : IsConnected Ω := by
  rw [← IsRiemannMap.image_eq (τ := τ)]
  exact IsConnected.image ⟨Metric.nonempty_ball.mpr zero_lt_one,
    (convex_ball (0 : ℂ) 1).isPreconnected⟩ τ IsRiemannMap.differentiableOn.continuousOn

/-- The derivative of a Riemann map `τ` vanishes nowhere on `Metric.ball (0 : ℂ) 1`. -/
theorem IsRiemannMap.deriv_ne_zero {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : deriv τ z ≠ 0 :=
  TauCeti.deriv_ne_zero_of_injOn IsRiemannMap.differentiableOn Metric.isOpen_ball
    IsRiemannMap.injOn hz

/-- The target domain `Ω` of a Riemann map `τ` is simply connected. -/
theorem IsRiemannMap.isSimplyConnected (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] :
    IsSimplyConnected Ω := by
  rw [← IsRiemannMap.image_eq (τ := τ)]
  exact TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn Metric.isOpen_ball
    isSimplyConnected_ball_zero_one IsRiemannMap.differentiableOn IsRiemannMap.injOn

/-- The canonical inverse $\tau^{-1}$ of `τ` on `Metric.ball (0 : ℂ) 1`, via `Function.invFunOn`. -/
def invMap (τ : ℂ → ℂ) : ℂ → ℂ :=
  Function.invFunOn τ (Metric.ball (0 : ℂ) 1)

/-- Definitional unfolding of `Complex.invMap`. -/
theorem invMap_def (τ : ℂ → ℂ) : invMap τ = Function.invFunOn τ (Metric.ball (0 : ℂ) 1) := by
  rfl

/-- `invMap τ` maps every point of `Ω` into `Metric.ball (0 : ℂ) 1`. -/
theorem invMap_mem_ball (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] {w : ℂ} (hw : w ∈ Ω) :
    invMap τ w ∈ Metric.ball (0 : ℂ) 1 :=
  (IsRiemannMap.surjOn (τ := τ)).mapsTo_invFunOn hw

/-- Right-inverse identity $\tau(\tau^{-1}(w)) = w$ for $w \in \Omega$. -/
theorem apply_invMap (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] {w : ℂ} (hw : w ∈ Ω) :
    τ (invMap τ w) = w :=
  (IsRiemannMap.surjOn (τ := τ)).rightInvOn_invFunOn hw

/-- Left-inverse identity $\tau^{-1}(\tau(z)) = z$ for $z \in \mathbb{D}$. -/
@[simp]
theorem invMap_apply {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : invMap τ (τ z) = z :=
  (IsRiemannMap.injOn (τ := τ)).leftInvOn_invFunOn hz

/-- `invMap τ` restricts to a bijection from `Ω` onto `Metric.ball (0 : ℂ) 1`. -/
theorem bijOn_invMap (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] :
    Set.BijOn (invMap τ) Ω (Metric.ball (0 : ℂ) 1) :=
  ⟨fun _ hw ↦ invMap_mem_ball τ hw,
   fun _ hw₁ _ hw₂ heq ↦ by rw [← apply_invMap τ hw₁, ← apply_invMap τ hw₂, heq],
   fun z hz ↦ ⟨τ z, IsRiemannMap.mapsTo hz, invMap_apply hz⟩⟩

/-- `invMap τ` is holomorphic on `Ω`. -/
theorem differentiableOn_invMap (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] :
    DifferentiableOn ℂ (invMap τ) Ω := by
  rw [← IsRiemannMap.image_eq (τ := τ), invMap_def]
  exact IsRiemannMap.differentiableOn.invFunOn Metric.isOpen_ball IsRiemannMap.injOn

/-- Derivative formula $(\tau^{-1})'(w) = (\tau'(\tau^{-1}(w)))^{-1}$ on `Ω`. -/
theorem deriv_invMap (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] {w : ℂ} (hw : w ∈ Ω) :
    deriv (invMap τ) w = (deriv τ (invMap τ w))⁻¹ := by
  have hd := TauCeti.hasDerivAt_invFunOn (IsRiemannMap.differentiableOn (τ := τ))
    Metric.isOpen_ball (IsRiemannMap.injOn (τ := τ)) (invMap_mem_ball τ hw)
  rw [← invMap_def, apply_invMap τ hw] at hd
  exact hd.deriv

/-- By Liouville's theorem applied to `invMap τ`, `Ω` is a proper subset of `ℂ`. -/
theorem IsRiemannMap.ne_univ (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] : Ω ≠ Set.univ := by
  intro hΩ
  have hdiff : Differentiable ℂ (invMap τ) :=
    differentiableOn_univ.mp (hΩ ▸ differentiableOn_invMap τ)
  have hbdd : Bornology.IsBounded (Set.range (invMap τ)) :=
    Metric.isBounded_ball.subset (by
      rintro _ ⟨w, rfl⟩
      exact invMap_mem_ball τ (hΩ ▸ Set.mem_univ w))
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hhalf : (2⁻¹ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have heq := hdiff.apply_eq_apply_of_bounded hbdd (τ 0) (τ 2⁻¹)
  rw [invMap_apply h0, invMap_apply hhalf] at heq
  norm_num at heq

/-- **Riemann Mapping Theorem**: every open simply connected proper subset `Ω` of `ℂ` admits a
Riemann map `τ : ℂ → ℂ` with `IsRiemannMap τ Ω`. -/
theorem exists_isRiemannMap_of_isSimplyConnected {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩsc : IsSimplyConnected Ω) (hΩ : Ω ≠ Set.univ) : ∃ τ : ℂ → ℂ, IsRiemannMap τ Ω := by
  obtain ⟨f, hbij, _, hinv_diff, hleft, hright⟩ :=
    TauCeti.exists_bijOn_ball_differentiableOn_invFunOn hΩo hΩsc hΩ
  exact ⟨Function.invFunOn f Ω, ⟨hinv_diff,
    hbij.surjOn.mapsTo_invFunOn, hright.injOn, fun w hw ↦ ⟨f w, hbij.mapsTo hw, hleft hw⟩⟩⟩

/-- Predicate asserting that `Φ : ℂ → ℂ` is a holomorphic automorphism of `Ω ⊆ ℂ`. -/
def IsAutomorphismOn (Φ : ℂ → ℂ) (Ω : Set ℂ) : Prop :=
  DifferentiableOn ℂ Φ Ω ∧ Set.BijOn Φ Ω Ω

/-- Definitional unfolding equivalence for `Complex.IsAutomorphismOn`. -/
@[grind =]
theorem isAutomorphismOn_iff {Φ : ℂ → ℂ} {Ω : Set ℂ} :
    IsAutomorphismOn Φ Ω ↔ DifferentiableOn ℂ Φ Ω ∧ Set.BijOn Φ Ω Ω := by
  rfl

/-- On an open set `Ω ⊆ ℂ`, `Φ` is a holomorphic automorphism if and only if it is a holomorphic
self-map of `Ω` admitting a two-sided holomorphic inverse self-map on `Ω`. -/
theorem isAutomorphismOn_iff_exists_holomorphic_inv {Φ : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    IsAutomorphismOn Φ Ω ↔
      DifferentiableOn ℂ Φ Ω ∧ Set.MapsTo Φ Ω Ω ∧
        ∃ Ψ : ℂ → ℂ, DifferentiableOn ℂ Ψ Ω ∧ Set.MapsTo Ψ Ω Ω ∧
          Set.LeftInvOn Ψ Φ Ω ∧ Set.RightInvOn Ψ Φ Ω := by
  constructor
  · rintro ⟨hΦd, hΦb⟩
    have hinv := hΦd.invFunOn hΩ hΦb.injOn
    rw [hΦb.image_eq] at hinv
    exact ⟨hΦd, hΦb.mapsTo, Function.invFunOn Φ Ω, hinv, hΦb.surjOn.mapsTo_invFunOn,
      hΦb.injOn.leftInvOn_invFunOn, hΦb.surjOn.rightInvOn_invFunOn⟩
  · rintro ⟨hΦd, hmaps, Ψ, _, hΨmaps, hleft, hright⟩
    exact ⟨hΦd, hmaps, hleft.injOn, fun w hw ↦ ⟨Ψ w, hΨmaps hw, hright hw⟩⟩

/-- The identity map is a holomorphic automorphism of every subset `Ω ⊆ ℂ`. -/
theorem IsAutomorphismOn.id (Ω : Set ℂ) : IsAutomorphismOn id Ω := by
  exact ⟨differentiableOn_id, Set.bijOn_id Ω⟩

/-- Holomorphic automorphisms of `Ω` are closed under composition. -/
theorem IsAutomorphismOn.comp {Φ₁ Φ₂ : ℂ → ℂ} {Ω : Set ℂ} (h₁ : IsAutomorphismOn Φ₁ Ω)
    (h₂ : IsAutomorphismOn Φ₂ Ω) : IsAutomorphismOn (Φ₁ ∘ Φ₂) Ω := by
  exact ⟨h₁.1.comp h₂.1 h₂.2.mapsTo, h₁.2.comp h₂.2⟩

/-- On an open set `Ω ⊆ ℂ`, `Function.invFunOn Φ Ω` of an automorphism `Φ` is an automorphism. -/
theorem IsAutomorphismOn.invFunOn {Φ : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hΦ : IsAutomorphismOn Φ Ω) : IsAutomorphismOn (Function.invFunOn Φ Ω) Ω := by
  have hinv := hΦ.1.invFunOn hΩ hΦ.2.injOn
  rw [hΦ.2.image_eq] at hinv
  exact ⟨hinv, hΦ.2.surjOn.mapsTo_invFunOn, hΦ.2.surjOn.rightInvOn_invFunOn.injOn,
    fun z hz ↦ ⟨Φ z, hΦ.2.mapsTo hz, hΦ.2.injOn.leftInvOn_invFunOn hz⟩⟩

/-- A self-map `Φ` of `Ω` is a holomorphic automorphism of `Ω` if and only if its disc conjugate
`z ↦ invMap τ (Φ (τ z))` is a holomorphic automorphism of `Metric.ball (0 : ℂ) 1`. -/
theorem isAutomorphismOn_iff_disk (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] {Φ : ℂ → ℂ}
    (hmaps : Set.MapsTo Φ Ω Ω) :
    IsAutomorphismOn Φ Ω ↔
      IsAutomorphismOn (fun z ↦ invMap τ (Φ (τ z))) (Metric.ball (0 : ℂ) 1) := by
  constructor
  · rintro ⟨hΦd, hΦb⟩
    exact ⟨(differentiableOn_invMap τ).comp
      (hΦd.comp IsRiemannMap.differentiableOn IsRiemannMap.mapsTo)
      (hmaps.comp IsRiemannMap.mapsTo),
      (bijOn_invMap τ).comp (hΦb.comp IsRiemannMap.bijOn)⟩
  · rintro ⟨hφd, hφb⟩
    have heq : Set.EqOn (fun w ↦ τ (invMap τ (Φ (τ (invMap τ w))))) Φ Ω := fun w hw ↦ by
      dsimp only
      rw [apply_invMap τ hw, apply_invMap τ (hmaps hw)]
    have hcd : DifferentiableOn ℂ (fun w ↦ τ (invMap τ (Φ (τ (invMap τ w))))) Ω :=
      IsRiemannMap.differentiableOn.comp
        (hφd.comp (differentiableOn_invMap τ) (bijOn_invMap τ).mapsTo)
        (hφb.mapsTo.comp (bijOn_invMap τ).mapsTo)
    exact ⟨hcd.congr fun w hw ↦ (heq hw).symm,
      (IsRiemannMap.bijOn.comp (hφb.comp (bijOn_invMap τ))).congr heq⟩

/-! ### 2. Hardy–Smirnov Space $H^2(\Omega)$ and Isometric Disc Model -/

namespace HardySmirnovSpace

/-- Normalized arc-length integral mean of $|f|^2$ along $\Gamma_r = \tau(\{|z| = r\})$. -/
def smirnovCurveMean (τ f : ℂ → ℂ) (r : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖f (τ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))‖ ^ 2 *
        (‖deriv τ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ * r)

/-- Definitional formula for `Complex.HardySmirnovSpace.smirnovCurveMean`. -/
theorem smirnovCurveMean_def (τ f : ℂ → ℂ) (r : ℝ) :
    smirnovCurveMean τ f r =
      (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖f (τ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))‖ ^ 2 *
            (‖deriv τ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ * r) := by
  rfl

/-- For `0 ≤ r`, `smirnovCurveMean τ f r` is nonnegative. -/
theorem smirnovCurveMean_nonneg (τ f : ℂ → ℂ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ smirnovCurveMean τ f r :=
  mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
    (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦
      mul_nonneg (sq_nonneg _) (mul_nonneg (norm_nonneg _) hr))

/-- Uniform boundedness of `smirnovCurveMean τ f r` over `r ∈ (0, 1)`. -/
def SatisfiesSmirnovBound (τ f : ℂ → ℂ) : Prop :=
  ∃ M : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) 1, smirnovCurveMean τ f r ≤ M

/-- Definitional equivalence for `Complex.HardySmirnovSpace.SatisfiesSmirnovBound`. -/
@[grind =]
theorem satisfiesSmirnovBound_iff (τ f : ℂ → ℂ) :
    SatisfiesSmirnovBound τ f ↔
      ∃ M : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) 1, smirnovCurveMean τ f r ≤ M := by
  rfl

end HardySmirnovSpace

/-- The **Hardy–Smirnov space** $H^2(\Omega)$ induced by a Riemann map `τ` onto
`Ω = τ '' Metric.ball (0 : ℂ) 1`, consisting of all holomorphic functions on `Ω` (normalized to
`0` outside `Ω`) with uniformly bounded curve-integral means along $\Gamma_r = \tau(\{|z| = r\})$.
-/
structure HardySmirnovSpace (τ : ℂ → ℂ) where
  /-- Underlying complex-valued function on `ℂ`, supported on `τ '' Metric.ball (0 : ℂ) 1`. -/
  toFun : ℂ → ℂ
  /-- Holomorphy on `τ '' Metric.ball (0 : ℂ) 1`. -/
  differentiableOn' : DifferentiableOn ℂ toFun (τ '' Metric.ball (0 : ℂ) 1)
  /-- Uniform boundedness of the curve-integral means over `0 < r < 1`. -/
  satisfiesSmirnovBound' : HardySmirnovSpace.SatisfiesSmirnovBound τ toFun
  /-- Canonical zero extension outside `τ '' Metric.ball (0 : ℂ) 1`. -/
  eq_zero_of_notMem' : ∀ w ∉ τ '' Metric.ball (0 : ℂ) 1, toFun w = 0

namespace HardySmirnovSpace

/-- Function-like coercion evaluating `f : HardySmirnovSpace τ` on `ℂ`. -/
instance instFunLike (τ : ℂ → ℂ) : FunLike (HardySmirnovSpace τ) ℂ ℂ where
  coe := HardySmirnovSpace.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Curve-supremum norm $\left(\sup_{0 < r < 1} \frac{1}{2\pi} \int_{\Gamma_r} |f(w)|^2
|dw|\right)^{1/2}$ on `HardySmirnovSpace τ`. -/
instance instNorm (τ : ℂ → ℂ) : Norm (HardySmirnovSpace τ) where
  norm f := Real.sqrt (sSup (smirnovCurveMean τ f '' Set.Ioo (0 : ℝ) 1))

/-- Definitional formula for the curve-integral norm on `HardySmirnovSpace τ`. -/
theorem norm_def {τ : ℂ → ℂ} (f : HardySmirnovSpace τ) :
    ‖f‖ = Real.sqrt (sSup (smirnovCurveMean τ f '' Set.Ioo (0 : ℝ) 1)) := by
  rfl

/-- `{smirnovCurveMean τ f r | r ∈ (0, 1)}` is bounded above for `f : HardySmirnovSpace τ`. -/
theorem bddAbove_smirnovCurveMean {τ : ℂ → ℂ} (f : HardySmirnovSpace τ) :
    BddAbove (smirnovCurveMean τ f '' Set.Ioo (0 : ℝ) 1) := by
  rcases (satisfiesSmirnovBound_iff τ f).mp f.satisfiesSmirnovBound' with ⟨M, hM⟩
  exact ⟨M, by rintro _ ⟨r, hr, rfl⟩; exact hM r hr⟩

/-- Every curve mean `smirnovCurveMean τ f r` for `r ∈ (0, 1)` is bounded by `‖f‖ ^ 2`. -/
theorem smirnovCurveMean_le_norm_sq {τ : ℂ → ℂ} (f : HardySmirnovSpace τ) {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) : smirnovCurveMean τ f r ≤ ‖f‖ ^ 2 := by
  have hle : smirnovCurveMean τ f r ≤ sSup (smirnovCurveMean τ f '' Set.Ioo (0 : ℝ) 1) :=
    le_csSup (bddAbove_smirnovCurveMean f) ⟨r, hr, rfl⟩
  rw [norm_def, Real.sq_sqrt ((smirnovCurveMean_nonneg τ f hr.1.le).trans hle)]
  exact hle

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

/-- Every element of `HardySmirnovSpace τ` vanishes outside `Ω`. -/
theorem eq_zero_of_notMem {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] (f : HardySmirnovSpace τ)
    {w : ℂ} (hw : w ∉ Ω) : f w = 0 :=
  f.eq_zero_of_notMem' w (by rwa [IsRiemannMap.image_eq])

/-- Two elements of `HardySmirnovSpace τ` coincide if and only if they agree on `Ω`. -/
@[ext]
theorem ext {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] {f g : HardySmirnovSpace τ}
    (h : ∀ w ∈ Ω, f w = g w) : f = g :=
  DFunLike.ext f g fun w ↦ by
    by_cases hw : w ∈ Ω
    · exact h w hw
    · rw [f.eq_zero_of_notMem hw, g.eq_zero_of_notMem hw]

/-- Every element of `HardySmirnovSpace τ` is holomorphic on `Ω`. -/
theorem differentiableOn {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] (f : HardySmirnovSpace τ) :
    DifferentiableOn ℂ f Ω :=
  IsRiemannMap.image_eq (τ := τ) ▸ f.differentiableOn'

/-- Every element of `HardySmirnovSpace τ` is analytic at every point of `Ω`. -/
theorem analyticAt {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] (f : HardySmirnovSpace τ) {w : ℂ}
    (hw : w ∈ Ω) : AnalyticAt ℂ f w :=
  f.differentiableOn.analyticAt ((IsRiemannMap.isOpen τ).mem_nhds hw)

/-- Every element of `HardySmirnovSpace τ` is continuous on `Ω`. -/
theorem continuousOn {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] (f : HardySmirnovSpace τ) :
    ContinuousOn f Ω :=
  f.differentiableOn.continuousOn

/-- Every element of `HardySmirnovSpace τ` satisfies `SatisfiesSmirnovBound τ f`. -/
theorem satisfiesSmirnovBound {τ : ℂ → ℂ} (f : HardySmirnovSpace τ) :
    SatisfiesSmirnovBound τ f :=
  f.satisfiesSmirnovBound'

/-- Construct an element of `HardySmirnovSpace τ` from a holomorphic `f` on `Ω` satisfying
`SatisfiesSmirnovBound τ f`, extending by `0` outside `Ω`. -/
def mkOfDifferentiableOn {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f Ω) (hb : SatisfiesSmirnovBound τ f) : HardySmirnovSpace τ where
  toFun w := @ite ℂ (w ∈ Ω) (Classical.propDecidable _) (f w) 0
  differentiableOn' := by
    rw [IsRiemannMap.image_eq]
    exact hf.congr fun _ hw ↦ by simp [hw]
  satisfiesSmirnovBound' :=
    (satisfiesSmirnovBound_congr fun _ hw ↦ by simp [hw]).mp hb
  eq_zero_of_notMem' w hw := by
    rw [IsRiemannMap.image_eq] at hw
    simp [hw]

/-- Pointwise evaluation of `mkOfDifferentiableOn f hf hb` inside `Ω`. -/
@[simp, grind =]
theorem mkOfDifferentiableOn_apply_of_mem {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f Ω) (hb : SatisfiesSmirnovBound τ f) {w : ℂ} (hw : w ∈ Ω) :
    mkOfDifferentiableOn f hf hb w = f w := by
  change (@ite ℂ (w ∈ Ω) (Classical.propDecidable _) (f w) 0) = f w
  simp [hw]

/-- Outside `Ω`, `mkOfDifferentiableOn f hf hb` evaluates to `0`. -/
@[grind =]
theorem mkOfDifferentiableOn_apply_of_notMem {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω]
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω) (hb : SatisfiesSmirnovBound τ f) {w : ℂ}
    (hw : w ∉ Ω) : mkOfDifferentiableOn f hf hb w = 0 := by
  change (@ite ℂ (w ∈ Ω) (Classical.propDecidable _) (f w) 0) = 0
  simp [hw]

/-- Chosen holomorphic square root $(\tau')^{1/2}$ of `deriv τ` on `Metric.ball (0 : ℂ) 1` when
`τ` is holomorphic with nonvanishing derivative on `Metric.ball (0 : ℂ) 1`, and `0` otherwise. -/
def sqrtDeriv (τ : ℂ → ℂ) : ℂ → ℂ :=
  @dite (ℂ → ℂ)
    (DifferentiableOn ℂ τ (Metric.ball (0 : ℂ) 1) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv τ z ≠ 0)
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose <|
      TauCeti.exists_differentiableOn_pow_eq isSimplyConnected_ball_zero_one Metric.isOpen_ball
        (h.1.deriv Metric.isOpen_ball) (by rintro ⟨z, hz, h0⟩; exact h.2 z hz h0) two_ne_zero)
    (fun _ ↦ 0)

private lemma sqrtDeriv_spec {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] :
    DifferentiableOn ℂ (sqrtDeriv τ) (Metric.ball (0 : ℂ) 1) ∧
      Set.EqOn (fun z ↦ sqrtDeriv τ z ^ 2) (deriv τ) (Metric.ball (0 : ℂ) 1) := by
  have h : DifferentiableOn ℂ τ (Metric.ball (0 : ℂ) 1) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv τ z ≠ 0 :=
    ⟨IsRiemannMap.differentiableOn, fun _ hz ↦ IsRiemannMap.deriv_ne_zero hz⟩
  rw [sqrtDeriv, dite_eq_left h]
  exact Classical.choose_spec
    (TauCeti.exists_differentiableOn_pow_eq isSimplyConnected_ball_zero_one Metric.isOpen_ball
      (h.1.deriv Metric.isOpen_ball) (by rintro ⟨z, hz, h0⟩; exact h.2 z hz h0) two_ne_zero)

/-- `sqrtDeriv τ` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_sqrtDeriv (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] :
    DifferentiableOn ℂ (sqrtDeriv τ) (Metric.ball (0 : ℂ) 1) :=
  sqrtDeriv_spec.1

/-- Square identity `sqrtDeriv τ z ^ 2 = deriv τ z` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem sq_sqrtDeriv {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : sqrtDeriv τ z ^ 2 = deriv τ z :=
  sqrtDeriv_spec.2 hz

/-- `sqrtDeriv τ` vanishes nowhere on `Metric.ball (0 : ℂ) 1`. -/
theorem sqrtDeriv_ne_zero {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : sqrtDeriv τ z ≠ 0 := by
  intro h0
  have hd := sq_sqrtDeriv (τ := τ) hz
  rw [h0, zero_pow two_ne_zero] at hd
  exact IsRiemannMap.deriv_ne_zero hz hd.symm

/-- Norm-square identity `‖sqrtDeriv τ z‖ ^ 2 = ‖deriv τ z‖` on `Metric.ball (0 : ℂ) 1`. -/
theorem norm_sqrtDeriv_sq {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖sqrtDeriv τ z‖ ^ 2 = ‖deriv τ z‖ := by
  rw [← norm_pow, sq_sqrtDeriv hz]

/-- Any holomorphic square root `s` of `deriv τ` on `Metric.ball (0 : ℂ) 1` coincides on
`Metric.ball (0 : ℂ) 1` with either `sqrtDeriv τ` or `-sqrtDeriv τ`. -/
theorem eqOn_or_eqOn_neg_sqrtDeriv {τ s : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω]
    (hs : DifferentiableOn ℂ s (Metric.ball (0 : ℂ) 1))
    (hsq : ∀ z ∈ Metric.ball (0 : ℂ) 1, s z ^ 2 = deriv τ z) :
    Set.EqOn s (sqrtDeriv τ) (Metric.ball (0 : ℂ) 1) ∨
      Set.EqOn s (-sqrtDeriv τ) (Metric.ball (0 : ℂ) 1) := by
  let q : ℂ → ℂ := fun z ↦ s z / sqrtDeriv τ z
  have hq_diff : DifferentiableOn ℂ q (Metric.ball (0 : ℂ) 1) :=
    hs.div (differentiableOn_sqrtDeriv τ) fun _ hz ↦ sqrtDeriv_ne_zero hz
  have hq_sq : ∀ z ∈ Metric.ball (0 : ℂ) 1, q z ^ 2 = 1 := fun z hz ↦ by
    dsimp only [q]
    rw [div_pow, hsq z hz, sq_sqrtDeriv hz, div_self (IsRiemannMap.deriv_ne_zero hz)]
  have hq_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv q z = 0 := fun z hz ↦ by
    have hda : HasDerivAt q (deriv q z) z :=
      (hq_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
    have hmul_da : HasDerivAt (fun w ↦ q w * q w) (deriv q z * q z + q z * deriv q z) z :=
      hda.mul hda
    have hconst_da : HasDerivAt (fun w ↦ q w * q w) 0 z :=
      (hasDerivAt_const z (1 : ℂ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w hw ↦ by
          dsimp only
          rw [← sq, hq_sq w hw])
    have hmul0 : 2 * q z * deriv q z = 0 := by linear_combination hmul_da.unique hconst_da
    have hq_ne : q z ≠ 0 := fun h0 ↦ by
      have h1 := hq_sq z hz
      rw [h0, zero_pow two_ne_zero] at h1
      exact zero_ne_one h1
    exact (mul_eq_zero.mp hmul0).resolve_left (mul_ne_zero two_ne_zero hq_ne)
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hq_const : ∀ z ∈ Metric.ball (0 : ℂ) 1, q z = q 0 := fun z hz ↦
    Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
      hq_diff hq_deriv hz h0
  rcases sq_eq_one_iff.mp (hq_sq 0 h0) with hq1 | hq_neg1
  · left
    intro z hz
    exact (div_eq_one_iff_eq (sqrtDeriv_ne_zero hz)).mp (hq1 ▸ hq_const z hz)
  · right
    intro z hz
    have hz_eq := hq_const z hz
    rw [hq_neg1, div_eq_iff (sqrtDeriv_ne_zero hz)] at hz_eq
    simpa [Pi.neg_apply] using hz_eq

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

/-- Change-of-variables identity relating `smirnovCurveMean τ f r` to the disc radial mean of
`z ↦ f (τ z) * sqrtDeriv τ z` for `r ∈ (0, 1)`. -/
theorem smirnovCurveMean_eq_mul_radialMean {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω]
    (f : ℂ → ℂ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    smirnovCurveMean τ f r =
      r * DiskHardySpace.radialMean 2 (fun z ↦ f (τ z) * sqrtDeriv τ z) r := by
  rw [smirnovCurveMean_def, DiskHardySpace.radialMean_eq_intervalIntegral 2]
  have hint : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖f (τ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))‖ ^ 2 *
        (‖deriv τ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ * r) =
      r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖f (τ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) *
          sqrtDeriv τ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ (2 : ℝ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Real.rpow_two, norm_mul, mul_pow, norm_sqrtDeriv_sq (mul_exp_mem_ball hr θ)]
    ring
  rw [hint]
  ring

private lemma radialMean_le_of_smirnovCurveMean_le {τ f : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω]
    (hf : DifferentiableOn ℂ f Ω)
    {M : ℝ} (hM : ∀ s ∈ Set.Ioo (0 : ℝ) 1, smirnovCurveMean τ f s ≤ M)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    DiskHardySpace.radialMean 2 (fun z ↦ f (τ z) * sqrtDeriv τ z) r ≤ M := by
  have hg : DifferentiableOn ℂ (fun z ↦ f (τ z) * sqrtDeriv τ z) (Metric.ball (0 : ℂ) 1) :=
    (hf.comp IsRiemannMap.differentiableOn IsRiemannMap.mapsTo).mul (differentiableOn_sqrtDeriv τ)
  let r₀ : ℝ := max r (1 / 2 : ℝ)
  have hr₀_lt : r₀ < 1 := max_lt hr.2 (by norm_num)
  have hlim : Tendsto (fun s : ℝ ↦ M / s) (𝓝[<] (1 : ℝ)) (𝓝 M) := by
    have hca : ContinuousAt (fun s : ℝ ↦ M / s) 1 :=
      ContinuousAt.div continuousAt_const continuousAt_id one_ne_zero
    simpa only [div_one] using hca.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hr₀_lt] with s hs
  have hs_pos : 0 < s := lt_of_lt_of_le (by norm_num) ((le_max_right r (1 / 2 : ℝ)).trans hs.1.le)
  have hrs : r ≤ s := (le_max_left r (1 / 2 : ℝ)).trans hs.1.le
  rw [le_div_iff₀ hs_pos, mul_comm]
  calc s * DiskHardySpace.radialMean 2 (fun z ↦ f (τ z) * sqrtDeriv τ z) r
      ≤ s * DiskHardySpace.radialMean 2 (fun z ↦ f (τ z) * sqrtDeriv τ z) s :=
        mul_le_mul_of_nonneg_left
          (DiskHardySpace.radialMean_mono two_pos hg hr.1 hrs hs.2) hs_pos.le
    _ = smirnovCurveMean τ f s := (smirnovCurveMean_eq_mul_radialMean f ⟨hs_pos, hs.2⟩).symm
    _ ≤ M := hM s ⟨hs_pos, hs.2⟩

/-- **Duren's Hardy–Smirnov criterion**: for a holomorphic function `f` on `Ω`,
`SatisfiesSmirnovBound τ f` holds if and only if `z ↦ f (τ z) * sqrtDeriv τ z` satisfies
`DiskHardySpace.SatisfiesHardyBound 2`. -/
theorem satisfiesSmirnovBound_iff_satisfiesHardyBound {τ f : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω]
    (hf : DifferentiableOn ℂ f Ω) :
    SatisfiesSmirnovBound τ f ↔
      DiskHardySpace.SatisfiesHardyBound 2 (fun z ↦ f (τ z) * sqrtDeriv τ z) := by
  refine ⟨fun ⟨M, hM⟩ ↦ ⟨M, fun _ hr ↦ radialMean_le_of_smirnovCurveMean_le hf hM hr⟩, ?_⟩
  rintro ⟨M, hM⟩
  refine ⟨M, fun r hr ↦ ?_⟩
  rw [smirnovCurveMean_eq_mul_radialMean f hr]
  calc r * DiskHardySpace.radialMean 2 (fun z ↦ f (τ z) * sqrtDeriv τ z) r
      ≤ 1 * DiskHardySpace.radialMean 2 (fun z ↦ f (τ z) * sqrtDeriv τ z) r :=
        mul_le_mul_of_nonneg_right hr.2.le (DiskHardySpace.radialMean_nonneg 2 _ r)
    _ ≤ M := by
        rw [one_mul]
        exact hM r ⟨hr.1.le, hr.2⟩

private lemma satisfiesHardyBound_neg_iff (g : ℂ → ℂ) :
    DiskHardySpace.SatisfiesHardyBound 2 (fun z ↦ -g z) ↔
      DiskHardySpace.SatisfiesHardyBound 2 g := by
  simp only [DiskHardySpace.satisfiesHardyBound_iff, DiskHardySpace.radialMean_def, norm_neg]

/-- Branch-independent form of `satisfiesSmirnovBound_iff_satisfiesHardyBound` for any holomorphic
square root `s` of `deriv τ` on `Metric.ball (0 : ℂ) 1`. -/
theorem satisfiesSmirnovBound_iff_of_sq_eq_deriv {τ f s : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω]
    (hf : DifferentiableOn ℂ f Ω) (hs : DifferentiableOn ℂ s (Metric.ball (0 : ℂ) 1))
    (hsq : ∀ z ∈ Metric.ball (0 : ℂ) 1, s z ^ 2 = deriv τ z) :
    SatisfiesSmirnovBound τ f ↔
      DiskHardySpace.SatisfiesHardyBound 2 (fun z ↦ f (τ z) * s z) := by
  rw [satisfiesSmirnovBound_iff_satisfiesHardyBound hf]
  rcases eqOn_or_eqOn_neg_sqrtDeriv (τ := τ) hs hsq with heq | hneg
  · exact satisfiesHardyBound_congr_ball fun z hz ↦ (heq hz ▸ rfl)
  · rw [← satisfiesHardyBound_neg_iff (fun z ↦ f (τ z) * sqrtDeriv τ z)]
    exact satisfiesHardyBound_congr_ball fun z hz ↦ by rw [hneg hz, Pi.neg_apply, mul_neg]

private def toDiskFun {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] (f : HardySmirnovSpace τ) :
    DiskHardySpace 2 :=
  DiskHardySpace.mkOfDifferentiableOn (fun z ↦ f (τ z) * sqrtDeriv τ z)
    ((f.differentiableOn.comp IsRiemannMap.differentiableOn IsRiemannMap.mapsTo).mul
      (differentiableOn_sqrtDeriv τ))
    ((satisfiesSmirnovBound_iff_satisfiesHardyBound f.differentiableOn).mp f.satisfiesSmirnovBound)

private lemma toDiskFun_apply_of_mem {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω]
    (f : HardySmirnovSpace τ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    toDiskFun f z = f (τ z) * sqrtDeriv τ z :=
  DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz

private lemma norm_toDiskFun {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω]
    (f : HardySmirnovSpace τ) : ‖toDiskFun f‖ = ‖f‖ := by
  have heq_rad : ∀ r ∈ Set.Ico (0 : ℝ) 1,
      DiskHardySpace.radialMean 2 (toDiskFun f) r =
        DiskHardySpace.radialMean 2 (fun z ↦ f (τ z) * sqrtDeriv τ z) r := fun r hr ↦
    radialMean_congr_ball (fun _ hz ↦ toDiskFun_apply_of_mem f hz) hr
  have hle₁ : ‖f‖ ≤ ‖toDiskFun f‖ := by
    rw [norm_def, ← Real.sqrt_sq (norm_nonneg (toDiskFun f))]
    refine Real.sqrt_le_sqrt
      (csSup_le ⟨smirnovCurveMean τ f (1 / 2), 1 / 2, by norm_num, rfl⟩ ?_)
    rintro _ ⟨r, hr, rfl⟩
    rw [smirnovCurveMean_eq_mul_radialMean f hr, ← heq_rad r ⟨hr.1.le, hr.2⟩]
    calc r * DiskHardySpace.radialMean 2 (toDiskFun f) r
        ≤ 1 * DiskHardySpace.radialMean 2 (toDiskFun f) r :=
          mul_le_mul_of_nonneg_right hr.2.le (DiskHardySpace.radialMean_nonneg 2 _ r)
      _ ≤ ‖toDiskFun f‖ ^ 2 := by
          rw [one_mul, ← Real.rpow_two]
          exact DiskHardySpace.radialMean_le_norm_rpow (p := 2) (toDiskFun f) ⟨hr.1.le, hr.2⟩
  have hle₂ : ‖toDiskFun f‖ ≤ ‖f‖ := by
    have hf_nn : 0 ≤ ‖f‖ := by rw [norm_def]; exact Real.sqrt_nonneg _
    have hsq : ‖toDiskFun f‖ ^ (2 : ℝ) ≤ ‖f‖ ^ 2 := by
      rw [DiskHardySpace.norm_rpow_eq_iSup]
      refine ciSup_le fun ⟨r, hr⟩ ↦ ?_
      rw [heq_rad r hr]
      exact radialMean_le_of_smirnovCurveMean_le f.differentiableOn
        (fun _ hs ↦ smirnovCurveMean_le_norm_sq f hs) hr
    rw [Real.rpow_two] at hsq
    nlinarith [norm_nonneg (toDiskFun f)]
  exact le_antisymm hle₂ hle₁

/-- Zero element of `HardySmirnovSpace τ`. -/
instance instZero {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] : Zero (HardySmirnovSpace τ) where
  zero := mkOfDifferentiableOn 0 (differentiableOn_const 0)
    ((satisfiesSmirnovBound_iff _ _).mpr ⟨0, fun _ _ ↦ by rw [smirnovCurveMean_def]; simp⟩)

/-- Pointwise evaluation of `(0 : HardySmirnovSpace τ)`. -/
@[simp, grind =]
theorem zero_apply {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] (w : ℂ) :
    (0 : HardySmirnovSpace τ) w = 0 := by
  by_cases hw : w ∈ Ω
  · exact mkOfDifferentiableOn_apply_of_mem _ _ hw
  · exact mkOfDifferentiableOn_apply_of_notMem _ _ hw

/-- Pointwise addition on `HardySmirnovSpace τ`. -/
instance instAdd {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] : Add (HardySmirnovSpace τ) where
  add f g := mkOfDifferentiableOn (fun w ↦ f w + g w) (f.differentiableOn.add g.differentiableOn)
    (by
      refine (satisfiesSmirnovBound_iff_satisfiesHardyBound
        (f.differentiableOn.add g.differentiableOn)).mpr ?_
      let hsum : DiskHardySpace 2 := toDiskFun f + toDiskFun g
      have hb : DiskHardySpace.SatisfiesHardyBound 2 hsum :=
        ⟨‖hsum‖ ^ (2 : ℝ), fun _ hr ↦ DiskHardySpace.radialMean_le_norm_rpow (p := 2) hsum hr⟩
      refine (satisfiesHardyBound_congr_ball fun z hz ↦ ?_).mp hb
      rw [show hsum z = (toDiskFun f + toDiskFun g) z from rfl, DiskHardySpace.add_apply,
        toDiskFun_apply_of_mem f hz, toDiskFun_apply_of_mem g hz, ← add_mul]
      rfl)

/-- Pointwise evaluation of addition on `HardySmirnovSpace τ`. -/
@[simp, grind =]
theorem add_apply {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω]
    (f g : HardySmirnovSpace τ) (w : ℂ) : (f + g) w = f w + g w := by
  by_cases hw : w ∈ Ω
  · exact mkOfDifferentiableOn_apply_of_mem _ _ hw
  · rw [eq_zero_of_notMem (f + g) hw, eq_zero_of_notMem f hw, eq_zero_of_notMem g hw, add_zero]

/-- Pointwise negation on `HardySmirnovSpace τ`. -/
instance instNeg {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] : Neg (HardySmirnovSpace τ) where
  neg f := mkOfDifferentiableOn (fun w ↦ -f w) f.differentiableOn.neg (by
    rcases (satisfiesSmirnovBound_iff τ f).mp f.satisfiesSmirnovBound with ⟨M, hM⟩
    exact (satisfiesSmirnovBound_iff _ _).mpr
      ⟨M, fun r hr ↦ by simpa only [smirnovCurveMean_def, norm_neg] using hM r hr⟩)

/-- Pointwise evaluation of negation on `HardySmirnovSpace τ`. -/
@[simp, grind =]
theorem neg_apply {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω]
    (f : HardySmirnovSpace τ) (w : ℂ) : (-f) w = -f w := by
  by_cases hw : w ∈ Ω
  · exact mkOfDifferentiableOn_apply_of_mem _ _ hw
  · rw [eq_zero_of_notMem (-f) hw, eq_zero_of_notMem f hw, neg_zero]

/-- Pointwise subtraction on `HardySmirnovSpace τ`. -/
instance instSub {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] : Sub (HardySmirnovSpace τ) where
  sub f g := f + -g

/-- Pointwise evaluation of subtraction on `HardySmirnovSpace τ`. -/
@[simp, grind =]
theorem sub_apply {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω]
    (f g : HardySmirnovSpace τ) (w : ℂ) : (f - g) w = f w - g w := by
  change (f + -g) w = f w - g w
  rw [add_apply, neg_apply, sub_eq_add_neg]

/-- Pointwise complex scalar multiplication on `HardySmirnovSpace τ`. -/
instance instSMulComplex {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] :
    SMul ℂ (HardySmirnovSpace τ) where
  smul c f := mkOfDifferentiableOn (fun w ↦ c * f w) (f.differentiableOn.const_mul c) (by
    refine (satisfiesSmirnovBound_iff_satisfiesHardyBound (f.differentiableOn.const_mul c)).mpr ?_
    let hsm : DiskHardySpace 2 := c • toDiskFun f
    have hb : DiskHardySpace.SatisfiesHardyBound 2 hsm :=
      ⟨‖hsm‖ ^ (2 : ℝ), fun _ hr ↦ DiskHardySpace.radialMean_le_norm_rpow (p := 2) hsm hr⟩
    refine (satisfiesHardyBound_congr_ball fun z hz ↦ ?_).mp hb
    rw [show hsm z = (c • toDiskFun f) z from rfl, DiskHardySpace.smul_apply,
      toDiskFun_apply_of_mem f hz, mul_assoc])

/-- Pointwise evaluation of complex scalar multiplication on `HardySmirnovSpace τ`. -/
@[simp, grind =]
theorem smul_apply {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω]
    (c : ℂ) (f : HardySmirnovSpace τ) (w : ℂ) : (c • f) w = c * f w := by
  by_cases hw : w ∈ Ω
  · exact mkOfDifferentiableOn_apply_of_mem _ _ hw
  · rw [eq_zero_of_notMem (c • f) hw, eq_zero_of_notMem f hw, mul_zero]

/-- Pointwise real scalar multiplication on `HardySmirnovSpace τ`. -/
instance instSMulReal {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] :
    SMul ℝ (HardySmirnovSpace τ) where
  smul r f := (r : ℂ) • f

/-- Pointwise evaluation of real scalar multiplication on `HardySmirnovSpace τ`. -/
@[simp, grind =]
theorem real_smul_apply {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω]
    (r : ℝ) (f : HardySmirnovSpace τ) (w : ℂ) : (r • f) w = (r : ℂ) * f w :=
  smul_apply (r : ℂ) f w

/-- Additive commutative group structure on `HardySmirnovSpace τ`. -/
instance instAddCommGroup {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] :
    AddCommGroup (HardySmirnovSpace τ) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc f g h := ext fun _ _ ↦ by simp [add_assoc]
  zero_add f := ext fun _ _ ↦ by simp
  add_zero f := ext fun _ _ ↦ by simp
  neg_add_cancel f := ext fun _ _ ↦ by simp
  add_comm f g := ext fun _ _ ↦ by simp [add_comm]
  sub_eq_add_neg _ _ := rfl

/-- Complex vector-space structure on `HardySmirnovSpace τ`. -/
instance instModuleComplex {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] :
    Module ℂ (HardySmirnovSpace τ) where
  one_smul f := ext fun _ _ ↦ by simp
  mul_smul c₁ c₂ f := ext fun _ _ ↦ by simp [mul_assoc]
  smul_zero c := ext fun _ _ ↦ by simp
  smul_add c f g := ext fun _ _ ↦ by simp [mul_add]
  add_smul c₁ c₂ f := ext fun _ _ ↦ by simp [add_mul]
  zero_smul f := ext fun _ _ ↦ by simp

/-- Real vector-space structure on `HardySmirnovSpace τ`. -/
instance instModuleReal {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] :
    Module ℝ (HardySmirnovSpace τ) where
  one_smul f := ext fun _ _ ↦ by simp
  mul_smul r₁ r₂ f := ext fun _ _ ↦ by simp [mul_assoc]
  smul_zero r := ext fun _ _ ↦ by simp
  smul_add r f g := ext fun _ _ ↦ by simp
  add_smul r₁ r₂ f := ext fun _ _ ↦ by simp [add_mul]
  zero_smul f := ext fun _ _ ↦ by simp

/-- Scalar tower compatibility between `ℝ` and `ℂ` on `HardySmirnovSpace τ`. -/
instance instIsScalarTowerRealComplex {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] :
    IsScalarTower ℝ ℂ (HardySmirnovSpace τ) where
  smul_assoc r c f := ext fun _ _ ↦ by simp [mul_assoc]

private lemma toDiskFun_add {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω]
    (f g : HardySmirnovSpace τ) : toDiskFun (f + g) = toDiskFun f + toDiskFun g :=
  DiskHardySpace.ext fun _ hz ↦ by
    rw [toDiskFun_apply_of_mem _ hz, DiskHardySpace.add_apply, toDiskFun_apply_of_mem _ hz,
      toDiskFun_apply_of_mem _ hz, add_apply, add_mul]

private lemma toDiskFun_smul {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω]
    (c : ℂ) (f : HardySmirnovSpace τ) : toDiskFun (c • f) = c • toDiskFun f :=
  DiskHardySpace.ext fun _ hz ↦ by
    rw [toDiskFun_apply_of_mem _ hz, DiskHardySpace.smul_apply, toDiskFun_apply_of_mem _ hz,
      smul_apply, mul_assoc]

private lemma toDiskFun_eq_zero_iff {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω]
    (f : HardySmirnovSpace τ) : toDiskFun f = 0 ↔ f = 0 := by
  refine ⟨fun h0 ↦ ext fun w hw ↦ ?_, ?_⟩
  · have hval := DFunLike.congr_fun h0 (invMap τ w)
    rw [toDiskFun_apply_of_mem f (invMap_mem_ball τ hw), apply_invMap τ hw,
      DiskHardySpace.zero_apply] at hval
    rw [zero_apply]
    exact (mul_eq_zero.mp hval).resolve_right (sqrtDeriv_ne_zero (invMap_mem_ball τ hw))
  · rintro rfl
    ext z hz
    rw [toDiskFun_apply_of_mem 0 hz, zero_apply, zero_mul, DiskHardySpace.zero_apply]

/-- Canonical `NormedSpace.Core` witness on `HardySmirnovSpace τ` with `toNorm := instNorm τ`. -/
theorem normedCore {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] :
    NormedSpace.Core ℂ (HardySmirnovSpace τ) where
  norm_nonneg f := by rw [← norm_toDiskFun]; exact norm_nonneg _
  norm_eq_zero_iff f := by rw [← norm_toDiskFun, norm_eq_zero, toDiskFun_eq_zero_iff]
  norm_smul c f := by rw [← norm_toDiskFun, toDiskFun_smul, norm_smul, norm_toDiskFun]
  norm_triangle f g := by
    rw [← norm_toDiskFun, ← norm_toDiskFun f, ← norm_toDiskFun g, toDiskFun_add]
    exact norm_add_le _ _

/-- `HardySmirnovSpace τ` is a normed additive commutative group under the curve-integral norm. -/
instance instNormedAddCommGroup {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] :
    NormedAddCommGroup (HardySmirnovSpace τ) :=
  NormedAddCommGroup.ofCore normedCore

/-- `HardySmirnovSpace τ` is a complex normed space. -/
instance instNormedSpaceComplex {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] :
    NormedSpace ℂ (HardySmirnovSpace τ) :=
  NormedSpace.ofCore normedCore

/-- `HardySmirnovSpace τ` is a real normed space by scalar restriction from `ℂ`. -/
instance instNormedSpaceReal {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] :
    NormedSpace ℝ (HardySmirnovSpace τ) :=
  NormedSpace.restrictScalars ℝ ℂ (HardySmirnovSpace τ)

private def fromDiskFun {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] (g : DiskHardySpace 2) :
    HardySmirnovSpace τ :=
  let hdiff : DifferentiableOn ℂ (fun w ↦ g (invMap τ w) / sqrtDeriv τ (invMap τ w)) Ω :=
    (g.differentiableOn.comp (differentiableOn_invMap τ) (bijOn_invMap τ).mapsTo).div
      ((differentiableOn_sqrtDeriv τ).comp (differentiableOn_invMap τ) (bijOn_invMap τ).mapsTo)
      fun _ hw ↦ sqrtDeriv_ne_zero (invMap_mem_ball τ hw)
  mkOfDifferentiableOn (fun w ↦ g (invMap τ w) / sqrtDeriv τ (invMap τ w)) hdiff (by
    rw [satisfiesSmirnovBound_iff_satisfiesHardyBound hdiff]
    have hb : DiskHardySpace.SatisfiesHardyBound 2 g :=
      ⟨‖g‖ ^ (2 : ℝ), fun _ hr ↦ DiskHardySpace.radialMean_le_norm_rpow (p := 2) g hr⟩
    refine (satisfiesHardyBound_congr_ball fun z hz ↦ ?_).mp hb
    rw [invMap_apply hz, div_mul_cancel₀ _ (sqrtDeriv_ne_zero hz)])

private lemma fromDiskFun_apply_of_mem {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω]
    (g : DiskHardySpace 2) {w : ℂ} (hw : w ∈ Ω) :
    fromDiskFun (τ := τ) g w = g (invMap τ w) / sqrtDeriv τ (invMap τ w) := by
  rw [fromDiskFun]
  exact mkOfDifferentiableOn_apply_of_mem _ _ hw

/-- **Duren's isometric equivalence**: $V f = (f \circ \tau)\, (\tau')^{1/2}$ is a surjective
$\mathbb{C}$-linear isometry from `HardySmirnovSpace τ` onto `DiskHardySpace 2`. -/
def diskEquiv (τ : ℂ → ℂ) {Ω : Set ℂ} [IsRiemannMap τ Ω] :
    HardySmirnovSpace τ ≃ₗᵢ[ℂ] DiskHardySpace 2 where
  toFun := toDiskFun
  invFun := fromDiskFun
  left_inv f := ext fun w hw ↦ by
    rw [fromDiskFun_apply_of_mem _ hw, toDiskFun_apply_of_mem f (invMap_mem_ball τ hw),
      apply_invMap τ hw, mul_div_cancel_right₀ _ (sqrtDeriv_ne_zero (invMap_mem_ball τ hw))]
  right_inv g := DiskHardySpace.ext fun z hz ↦ by
    rw [toDiskFun_apply_of_mem _ hz, fromDiskFun_apply_of_mem _ (IsRiemannMap.mapsTo hz),
      invMap_apply hz, div_mul_cancel₀ _ (sqrtDeriv_ne_zero hz)]
  map_add' f g := toDiskFun_add f g
  map_smul' c f := toDiskFun_smul c f
  norm_map' f := norm_toDiskFun f

/-- Pointwise evaluation of `diskEquiv τ f` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem diskEquiv_apply_of_mem {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω]
    (f : HardySmirnovSpace τ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    diskEquiv τ f z = f (τ z) * sqrtDeriv τ z := by
  exact toDiskFun_apply_of_mem f hz

/-- Pointwise evaluation of `(diskEquiv τ).symm g` on `Ω`. -/
@[simp, grind =]
theorem diskEquiv_symm_apply_of_mem {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω]
    (g : DiskHardySpace 2) {w : ℂ} (hw : w ∈ Ω) :
    (diskEquiv τ).symm g w = g (invMap τ w) / sqrtDeriv τ (invMap τ w) := by
  exact fromDiskFun_apply_of_mem (τ := τ) g hw

/-- Complex inner product on `HardySmirnovSpace τ` pulled back via `diskEquiv τ`. -/
instance instInner {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] : Inner ℂ (HardySmirnovSpace τ) :=
  ⟨fun f g ↦ ⟪diskEquiv τ f, diskEquiv τ g⟫_ℂ⟩

/-- Definitional formula for the inner product on `HardySmirnovSpace τ`. -/
theorem inner_def {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] (f g : HardySmirnovSpace τ) :
    ⟪f, g⟫_ℂ = ⟪diskEquiv τ f, diskEquiv τ g⟫_ℂ := by
  rfl

/-- Diamond-free complex Hilbert-space structure on `HardySmirnovSpace τ`. -/
instance instInnerProductSpace {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] :
    InnerProductSpace ℂ (HardySmirnovSpace τ) where
  toNormedSpace := instNormedSpaceComplex
  toInner := instInner
  norm_sq_eq_re_inner f := by
    rw [inner_def, ← @InnerProductSpace.norm_sq_eq_re_inner ℂ, (diskEquiv τ).norm_map]
  conj_inner_symm f g := by rw [inner_def, inner_def, inner_conj_symm]
  add_left f g h := by rw [inner_def, map_add, inner_add_left, ← inner_def, ← inner_def]
  smul_left f g c := by rw [inner_def, (diskEquiv τ).map_smul, inner_smul_left, ← inner_def]

/-- `HardySmirnovSpace τ` is a complete metric space (Hilbert space). -/
instance instCompleteSpace {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] :
    CompleteSpace (HardySmirnovSpace τ) :=
  (diskEquiv τ).toIsometryEquiv.completeSpace_iff.mpr inferInstance

/-- `HardySmirnovSpace τ` is separable. -/
instance instSeparableSpace {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] :
    SeparableSpace (HardySmirnovSpace τ) :=
  (diskEquiv τ).toHomeomorph.isOpenEmbedding.separableSpace

/-- `HardySmirnovSpace τ` is nontrivial. -/
instance instNontrivial {τ : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω] :
    Nontrivial (HardySmirnovSpace τ) :=
  (diskEquiv τ).toEquiv.nontrivial

private lemma mkOfSqEqDeriv_neg {τ s : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω]
    (hs : DifferentiableOn ℂ s (Metric.ball (0 : ℂ) 1))
    (hsq : ∀ z ∈ Metric.ball (0 : ℂ) 1, s z ^ 2 = deriv τ z)
    (hneg : Set.EqOn s (-sqrtDeriv τ) (Metric.ball (0 : ℂ) 1)) (f : HardySmirnovSpace τ) :
    DiskHardySpace.mkOfDifferentiableOn (fun z ↦ f (τ z) * s z)
      ((f.differentiableOn.comp IsRiemannMap.differentiableOn IsRiemannMap.mapsTo).mul hs)
      ((satisfiesSmirnovBound_iff_of_sq_eq_deriv f.differentiableOn hs hsq).mp
        f.satisfiesSmirnovBound) = -(diskEquiv τ f) :=
  DiskHardySpace.ext fun z hz ↦ by
    rw [DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz, DiskHardySpace.neg_apply,
      diskEquiv_apply_of_mem _ hz, hneg hz, Pi.neg_apply, mul_neg]

/-- Branch independence of the `HardySmirnovSpace τ` inner product: replacing `sqrtDeriv τ` by
any holomorphic square root `s` of `deriv τ` on `Metric.ball (0 : ℂ) 1` leaves `⟪f, g⟫_ℂ`
unchanged. -/
theorem inner_eq_of_sq_eq_deriv {τ s : ℂ → ℂ} {Ω : Set ℂ} [IsRiemannMap τ Ω]
    (hs : DifferentiableOn ℂ s (Metric.ball (0 : ℂ) 1))
    (hsq : ∀ z ∈ Metric.ball (0 : ℂ) 1, s z ^ 2 = deriv τ z)
    (f g : HardySmirnovSpace τ) :
    ⟪f, g⟫_ℂ =
      ⟪DiskHardySpace.mkOfDifferentiableOn (fun z ↦ f (τ z) * s z)
          ((f.differentiableOn.comp IsRiemannMap.differentiableOn IsRiemannMap.mapsTo).mul hs)
          ((satisfiesSmirnovBound_iff_of_sq_eq_deriv f.differentiableOn hs hsq).mp
            f.satisfiesSmirnovBound),
        DiskHardySpace.mkOfDifferentiableOn (fun z ↦ g (τ z) * s z)
          ((g.differentiableOn.comp IsRiemannMap.differentiableOn IsRiemannMap.mapsTo).mul hs)
          ((satisfiesSmirnovBound_iff_of_sq_eq_deriv g.differentiableOn hs hsq).mp
            g.satisfiesSmirnovBound)⟫_ℂ := by
  rw [inner_def]
  rcases eqOn_or_eqOn_neg_sqrtDeriv (τ := τ) hs hsq with heq | hneg
  · congr 1 <;> apply DiskHardySpace.ext <;> intro z hz <;>
      rw [diskEquiv_apply_of_mem _ hz, DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz,
        heq hz]
  · rw [mkOfSqEqDeriv_neg hs hsq hneg f, mkOfSqEqDeriv_neg hs hsq hneg g, inner_neg_left,
      inner_neg_right, neg_neg]

/-- Canonical linear isometric identification $H^2(\mathbb{D}) \simeq_{\mathbb{C}} H^2(\mathbb{D})$
between `HardySmirnovSpace id` and `DiskHardySpace 2`, acting as the identity on
`Metric.ball (0 : ℂ) 1`. -/
def unitDiscEquiv : HardySmirnovSpace id ≃ₗᵢ[ℂ] DiskHardySpace 2 where
  toFun f := sqrtDeriv id 0 • diskEquiv id f
  invFun g := (diskEquiv id).symm (sqrtDeriv id 0 • g)
  left_inv f := by
    dsimp only
    have h0 : sqrtDeriv id 0 ^ 2 = 1 := by
      simp [sq_sqrtDeriv (τ := id) (mem_ball_self zero_lt_one)]
    rw [smul_smul, ← sq, h0, one_smul, LinearIsometryEquiv.symm_apply_apply]
  right_inv g := by
    dsimp only
    have h0 : sqrtDeriv id 0 ^ 2 = 1 := by
      simp [sq_sqrtDeriv (τ := id) (mem_ball_self zero_lt_one)]
    rw [LinearIsometryEquiv.apply_symm_apply, smul_smul, ← sq, h0, one_smul]
  map_add' f g := by rw [map_add, smul_add]
  map_smul' c f := by rw [(diskEquiv id).map_smul, RingHom.id_apply, smul_comm]
  norm_map' f := by
    have h0 : ‖sqrtDeriv id 0‖ ^ 2 = 1 := by
      simp [norm_sqrtDeriv_sq (τ := id) (mem_ball_self zero_lt_one)]
    have h1 : ‖sqrtDeriv id 0‖ = 1 := by nlinarith [norm_nonneg (sqrtDeriv id 0)]
    change ‖sqrtDeriv id 0 • diskEquiv id f‖ = ‖f‖
    rw [norm_smul, h1, one_mul, (diskEquiv id).norm_map]

/-- Definitional formula for `unitDiscEquiv`. -/
theorem unitDiscEquiv_def (f : HardySmirnovSpace id) :
    unitDiscEquiv f = sqrtDeriv id 0 • diskEquiv id f := by
  rfl

/-- Pointwise evaluation of `unitDiscEquiv f` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem unitDiscEquiv_apply_of_mem (f : HardySmirnovSpace id) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : unitDiscEquiv f z = f z := by
  have h1 : ∀ w ∈ Metric.ball (0 : ℂ) 1, (1 : ℂ) ^ 2 = deriv (id : ℂ → ℂ) w := fun _ _ ↦ by simp
  rw [unitDiscEquiv_def, DiskHardySpace.smul_apply, diskEquiv_apply_of_mem f hz, id_eq]
  rcases eqOn_or_eqOn_neg_sqrtDeriv (τ := id) (differentiableOn_const (1 : ℂ)) h1 with heq | hneg
  · rw [← heq (mem_ball_self zero_lt_one), ← heq hz]
    ring
  · have h0 := hneg (mem_ball_self zero_lt_one)
    have hzw := hneg hz
    simp only [Pi.neg_apply] at h0 hzw
    rw [neg_eq_iff_eq_neg.mp h0.symm, neg_eq_iff_eq_neg.mp hzw.symm]
    ring

/-- Pointwise evaluation of `unitDiscEquiv.symm g` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem unitDiscEquiv_symm_apply_of_mem (g : DiskHardySpace 2) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : unitDiscEquiv.symm g z = g z := by
  rw [← unitDiscEquiv_apply_of_mem (unitDiscEquiv.symm g) hz,
    LinearIsometryEquiv.apply_symm_apply]

end HardySmirnovSpace

end Complex

end
