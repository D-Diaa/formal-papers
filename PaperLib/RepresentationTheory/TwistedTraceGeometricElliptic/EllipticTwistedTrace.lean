module

public import PaperLib.RepresentationTheory.TwistedTraceGeometricElliptic.TwistedAutomorphicKernel
public import PaperLib.RepresentationTheory.TwistedTraceGeometricElliptic.AdelicTwistedAutomorphisms
public import PaperLib.RepresentationTheory.TwistedTraceGeometricElliptic.ThetaStableParabolic
public import PaperLib.RepresentationTheory.TwistedTraceGeometricElliptic.SupercuspidalParabolicKiller
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Central-Character Twisted Kernels, Orbital Integrals, and Elliptic Trace Decomposition
Geometric side of the elliptic twisted Arthur–Selberg trace formula under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`): central-character kernel, class decomposition, Weil
quotient unfolding, finite-place products, supercuspidal vanishing, and `Multiplicative ℤ` witness.
-/
public section
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal Pointwise
namespace AutomorphicForm
/-! ### 1. Central-Character / `A_G`-Quotient Twisted Kernel -/
section TwistedCentralKernel
variable {G : Type*} [Group G]
section CentralKernelCore
variable (Γ A : Subgroup G) [MeasurableSpace A] (μA : Measure A) (ω : A →* ℂˣ) (θ : G ≃* G)
/-- Central-character $\theta$-twisted automorphic kernel averaged over $A \le G$. -/
def twistedCentralKernel (f : G → ℂ) (x y : G) : ℂ :=
  ∑' γ : Γ, ∫ a : A, (ω a : ℂ) * f (x⁻¹ * (γ : G) * (a : G) * θ y) ∂μA

/-- Unfolding formula for `AutomorphicForm.twistedCentralKernel`. -/
theorem twistedCentralKernel_def (f : G → ℂ) (x y : G) : twistedCentralKernel Γ A μA ω θ f x y =
    ∑' γ : Γ, ∫ a : A, (ω a : ℂ) * f (x⁻¹ * (γ : G) * (a : G) * θ y) ∂μA := by rfl

/-- Vanishing of `AutomorphicForm.twistedCentralKernel` at $f = 0$. -/
@[simp] theorem twistedCentralKernel_zero (x y : G) :
    twistedCentralKernel Γ A μA ω θ 0 x y = 0 := by simp [twistedCentralKernel_def]

/-- Left $\Gamma$-invariance of `AutomorphicForm.twistedCentralKernel`. -/
theorem twistedCentralKernel_mul_left_gamma (f : G → ℂ) (γ₀ : Γ) (x y : G) :
    twistedCentralKernel Γ A μA ω θ f ((γ₀ : G) * x) y =
      twistedCentralKernel Γ A μA ω θ f x y := by
  simp only [twistedCentralKernel_def]; refine ((Equiv.mulLeft γ₀).tsum_eq _).symm.trans
    (tsum_congr fun _ ↦ integral_congr_ae
      (Filter.Eventually.of_forall fun _ ↦ by simp [mul_assoc]))
end CentralKernelCore
/-- Right $\Gamma$-invariance when $\theta(\Gamma) = \Gamma$ and $A \le Z(G)$. -/
theorem twistedCentralKernel_mul_right_gamma (Γ A : Subgroup G) (hA : A ≤ Subgroup.center G)
    [MeasurableSpace A] (μA : Measure A) (ω : A →* ℂˣ) {θ : G ≃* G}
    (hΓ : Γ.map (θ : G →* G) = Γ) (f : G → ℂ) (γ₀ : Γ) (x y : G) :
    twistedCentralKernel Γ A μA ω θ f x ((γ₀ : G) * y) =
      twistedCentralKernel Γ A μA ω θ f x y := by
  simp only [twistedCentralKernel_def]; let g : G := γ₀
  have hθγ₀ : θ g ∈ Γ := hΓ ▸ Subgroup.mem_map_of_mem (θ : G →* G) γ₀.2
  rw [← (Equiv.mulRight (⟨θ g, hθγ₀⟩ : Γ)).tsum_eq
    fun γ : Γ ↦ ∫ a : A, (ω a : ℂ) * f (x⁻¹ * (γ : G) * (a : G) * θ y) ∂μA]
  refine tsum_congr fun _ ↦ integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
  simp only [Equiv.coe_mulRight, map_mul, Subgroup.coe_mul, mul_assoc]
  rw [← mul_assoc (a : G) (θ g) (θ y), ← Subgroup.mem_center_iff.mp (hA a.2) (θ g), mul_assoc]
section CenterEquivariance
variable (Γ A : Subgroup G) [MeasurableSpace A] [MeasurableMul A] (μA : Measure A)
  [μA.IsMulLeftInvariant] (ω : A →* ℂˣ)
/-- Left $A$-equivariance for $A \le Z(G)$ and left-invariant $\mu_A$. -/
theorem twistedCentralKernel_mul_left_center (hA : A ≤ Subgroup.center G) (θ : G ≃* G)
    (f : G → ℂ) (a₀ : A) (x y : G) : twistedCentralKernel Γ A μA ω θ f ((a₀ : G) * x) y =
      (ω a₀ : ℂ) * twistedCentralKernel Γ A μA ω θ f x y := by
  simp only [twistedCentralKernel_def, ← tsum_mul_left]; refine tsum_congr fun γ ↦ ?_
  rw [← integral_mul_left_eq_self _ a₀, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ ?_)
  simp only [mul_inv_rev, Subgroup.coe_mul, map_mul, Units.val_mul, mul_assoc]
  rw [← mul_assoc (γ : G) (a₀ : G), Subgroup.mem_center_iff.mp (hA a₀.2) (γ : G),
    mul_assoc (a₀ : G) (γ : G), inv_mul_cancel_left]

/-- Right $A$-equivariance for $\theta$-stable $A \le Z(G)$, $\omega \circ \theta|_A = \omega$. -/
theorem twistedCentralKernel_mul_right_center {θ : G ≃* G} (f : G → ℂ) (a₀ : A)
    (hA : A ≤ Subgroup.center G) (hAθ : IsThetaStableSubgroup θ A)
    (hω : ∀ a : A, ω (hAθ.restrictMulEquiv a) = ω a) (x y : G) :
    twistedCentralKernel Γ A μA ω θ f x ((a₀ : G) * y) =
      (ω a₀ : ℂ)⁻¹ * twistedCentralKernel Γ A μA ω θ f x y := by
  simp only [twistedCentralKernel_def, ← tsum_mul_left]; refine tsum_congr fun γ ↦ ?_
  let b₀ := hAθ.restrictMulEquiv a₀
  have hb₀ : (b₀ : G) = θ (a₀ : G) := IsThetaStableSubgroup.coe_restrictMulEquiv_apply hAθ a₀
  rw [← integral_mul_left_eq_self _ b₀⁻¹, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
  simp only [map_mul, ← hb₀, Subgroup.coe_mul, Subgroup.coe_inv, map_inv, Units.val_mul,
    Units.val_inv_eq_inv_val, mul_assoc]
  rw [hω a₀, ← mul_assoc (a : G) (b₀ : G), ← Subgroup.mem_center_iff.mp (hA a.2) (b₀ : G),
    mul_assoc (b₀ : G) (a : G), inv_mul_cancel_left]

/-- Diagonal central invariance of `AutomorphicForm.twistedCentralKernel`. -/
theorem twistedCentralKernelDiag_mul_center {θ : G ≃* G} (f : G → ℂ) (a₀ : A)
    (hA : A ≤ Subgroup.center G) (hAθ : IsThetaStableSubgroup θ A)
    (hω : ∀ a : A, ω (hAθ.restrictMulEquiv a) = ω a) (x : G) :
    twistedCentralKernel Γ A μA ω θ f ((a₀ : G) * x) ((a₀ : G) * x) =
      twistedCentralKernel Γ A μA ω θ f x x := by
  rw [twistedCentralKernel_mul_left_center Γ A μA ω hA θ f a₀ x ((a₀ : G) * x),
    twistedCentralKernel_mul_right_center Γ A μA ω f a₀ hA hAθ hω x x,
    ← mul_assoc, mul_inv_cancel₀ (Units.ne_zero (ω a₀)), one_mul]
end CenterEquivariance
/-- Reduction of `AutomorphicForm.twistedCentralKernel` at $(A, \mu_A) = (\bot, \delta_1)$. -/
theorem twistedCentralKernel_bot_dirac_eq_twistedAutomorphicKernel (Γ : Subgroup G)
    [MeasurableSpace (⊥ : Subgroup G)] (ω : (⊥ : Subgroup G) →* ℂˣ) (θ : G ≃* G) (f : G → ℂ)
    (x y : G) : twistedCentralKernel Γ (⊥ : Subgroup G) (Measure.dirac 1) ω θ f x y =
      twistedAutomorphicKernel Γ θ f x y := by
  rw [twistedCentralKernel_def, twistedAutomorphicKernel_def]; refine tsum_congr fun γ ↦ ?_
  rw [show (fun a : (⊥ : Subgroup G) ↦ (ω a : ℂ) * f (x⁻¹ * (γ : G) * (a : G) * θ y)) = fun _ ↦
      f (x⁻¹ * (γ : G) * θ y) from funext fun a ↦ by simp [Subsingleton.elim a 1],
    integral_dirac' _ 1 stronglyMeasurable_const]

/-- Central-character averaging operator
$f_\omega(g) = \int_A \omega(a) f(g a)\,\mathrm{d}\mu_A(a)$. -/
def centralCharAvg (A : Subgroup G) [MeasurableSpace A] (μA : Measure A) (ω : A →* ℂˣ)
    (f : G → ℂ) (g : G) : ℂ :=
  ∫ a : A, (ω a : ℂ) * f (g * (a : G)) ∂μA

/-- Unfolding formula for `AutomorphicForm.centralCharAvg`. -/
theorem centralCharAvg_def (A : Subgroup G) [MeasurableSpace A] (μA : Measure A) (ω : A →* ℂˣ)
    (f : G → ℂ) (g : G) : centralCharAvg A μA ω f g =
      ∫ a : A, (ω a : ℂ) * f (g * (a : G)) ∂μA := by rfl

/-- Vanishing of `AutomorphicForm.centralCharAvg` at $f = 0$. -/
@[simp] theorem centralCharAvg_zero (A : Subgroup G) [MeasurableSpace A] (μA : Measure A)
    (ω : A →* ℂˣ) (g : G) : centralCharAvg A μA ω 0 g = 0 := by
  simp [centralCharAvg_def]

/-- Central-character kernel reduction for $A \le Z(G)$:
$K_{f,\theta,\omega}(x, y) = K_{f_\omega,\theta}(x, y)$. -/
theorem twistedCentralKernel_eq_twistedAutomorphicKernel (Γ A : Subgroup G)
    (hA : A ≤ Subgroup.center G) [MeasurableSpace A] (μA : Measure A) (ω : A →* ℂˣ)
    (θ : G ≃* G) (f : G → ℂ) (x y : G) :
    twistedCentralKernel Γ A μA ω θ f x y =
      twistedAutomorphicKernel Γ θ (centralCharAvg A μA ω f) x y := by
  rw [twistedCentralKernel_def, twistedAutomorphicKernel_def]
  refine tsum_congr fun γ ↦ ?_
  rw [centralCharAvg_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ congrArg ((ω a : ℂ) * f ·) ?_)
  calc x⁻¹ * (γ : G) * (a : G) * θ y = (x⁻¹ * (γ : G)) * ((a : G) * θ y) := by rw [mul_assoc]
    _ = (x⁻¹ * (γ : G)) * (θ y * (a : G)) := by rw [Subgroup.mem_center_iff.mp (hA a.2) (θ y)]
    _ = x⁻¹ * (γ : G) * θ y * (a : G) := by rw [← mul_assoc]

/-- Continuity of `AutomorphicForm.centralCharAvg` for compact $A$, finite $\mu_A$, continuous
$\omega$, and continuous $f$. -/
theorem continuous_centralCharAvg_of_compact [TopologicalSpace G] [IsTopologicalGroup G]
    (A : Subgroup G) [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    (μA : Measure A) [IsFiniteMeasure μA] (ω : A →* ℂˣ)
    (hω_cont : Continuous (fun a : A ↦ (ω a : ℂ))) {f : G → ℂ} (hf_cont : Continuous f) :
    Continuous (centralCharAvg A μA ω f) := by
  rw [continuous_iff_continuousAt]
  intro g₀
  by_cases hA_empty : IsEmpty A
  · have hconst : centralCharAvg A μA ω f = 0 := funext fun g ↦ by
      rw [centralCharAvg_def]; exact integral_of_isEmpty
    rw [hconst]; exact continuousAt_const
  have _ : Nonempty A := not_isEmpty_iff.mp hA_empty
  by_cases hμ0 : μA Set.univ = 0
  · have hμ_zero : μA = 0 := Measure.measure_univ_eq_zero.mp hμ0
    have hconst : centralCharAvg A μA ω f = 0 := funext fun g ↦ by
      rw [centralCharAvg_def, hμ_zero, integral_zero_measure]; rfl
    rw [hconst]; exact continuousAt_const
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let F : G × A → ℂ := fun p ↦ (ω p.2 : ℂ) * f (p.1 * (p.2 : G))
  have hF_cont : Continuous F :=
    (hω_cont.comp continuous_snd).mul
      (hf_cont.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd)))
  have hM_pos : 0 < (μA Set.univ).toReal := ENNReal.toReal_pos hμ0 (measure_ne_top μA Set.univ)
  let δ : ℝ := ε / (3 * (μA Set.univ).toReal)
  have hδ : 0 < δ := by positivity
  have hcov : ∀ a : A, ∃ (U : Set G) (V : Set A),
      U ∈ nhds g₀ ∧ V ∈ nhds a ∧ ∀ g ∈ U, ∀ b ∈ V, dist (F (g, b)) (F (g₀, a)) < δ := by
    intro a
    have hmem : {p : G × A | dist (F p) (F (g₀, a)) < δ} ∈ nhds (g₀, a) :=
      Metric.tendsto_nhds.mp hF_cont.continuousAt δ hδ
    rw [nhds_prod_eq] at hmem
    obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hmem
    exact ⟨U, V, hU, hV, fun g hg b hb ↦ hUV (Set.mk_mem_prod hg hb)⟩
  choose U V hU hV hUV using hcov
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun a : A ↦ interior (V a))
    (fun _ ↦ isOpen_interior) fun a _ ↦ Set.mem_iUnion.mpr
      ⟨a, mem_interior_iff_mem_nhds.mpr (hV a)⟩
  have h_nhds : (⋂ a ∈ t, U a) ∈ nhds g₀ := (Filter.biInter_finset_mem t).mpr fun a _ ↦ hU a
  refine Filter.eventually_of_mem h_nhds fun g hg ↦ ?_
  have h_pt : ∀ b : A, ‖F (g, b) - F (g₀, b)‖ ≤ 2 * δ := fun b ↦ by
    obtain ⟨a, ha, hb⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ b))
    have hbV : b ∈ V a := interior_subset hb
    have hgU : g ∈ U a := (Set.mem_iInter₂.mp hg) a ha
    have hg₀U : g₀ ∈ U a := mem_of_mem_nhds (hU a)
    have h1 := hUV a g hgU b hbV
    have h2 := hUV a g₀ hg₀U b hbV
    rw [← dist_eq_norm]
    calc dist (F (g, b)) (F (g₀, b))
        ≤ dist (F (g, b)) (F (g₀, a)) + dist (F (g₀, b)) (F (g₀, a)) :=
          dist_triangle_right _ _ _
      _ ≤ δ + δ := add_le_add h1.le h2.le
      _ = 2 * δ := by ring
  have h_int : ∀ x : G, Integrable (fun b : A ↦ F (x, b)) μA := fun x ↦ by
    have hc : Continuous (fun b : A ↦ F (x, b)) :=
      hF_cont.comp (continuous_const.prodMk continuous_id)
    exact integrableOn_univ.mp (ContinuousOn.integrableOn_of_subset_isCompact hc.continuousOn
      isCompact_univ MeasurableSet.univ Set.Subset.rfl (measure_ne_top μA Set.univ))
  rw [dist_eq_norm, centralCharAvg_def, centralCharAvg_def, ← integral_sub (h_int g) (h_int g₀)]
  refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall h_pt)).trans_lt ?_
  rw [measureReal_def, show (2 * δ) * (μA Set.univ).toReal = (2 / 3) * ε by
    dsimp only [δ]; field_simp [hM_pos.ne']]
  linarith

/-- Compact-support preservation for `AutomorphicForm.centralCharAvg` when $A$ is compact. -/
theorem hasCompactSupport_centralCharAvg_of_compact [TopologicalSpace G] [IsTopologicalGroup G]
    (A : Subgroup G) [CompactSpace A] [MeasurableSpace A] (μA : Measure A) (ω : A →* ℂˣ)
    {f : G → ℂ} (hf_supp : HasCompactSupport f) :
    HasCompactSupport (centralCharAvg A μA ω f) := by
  let K : Set G := (fun p : G × A ↦ p.1 * (p.2 : G)⁻¹) '' (tsupport f ×ˢ Set.univ)
  have hK : IsCompact K := (hf_supp.isCompact.prod isCompact_univ).image
    (continuous_fst.mul (continuous_subtype_val.comp continuous_snd).inv)
  refine HasCompactSupport.of_support_subset_isCompact hK fun g hg ↦ ?_
  by_contra hgK
  have hzero : centralCharAvg A μA ω f g = 0 := by
    rw [centralCharAvg_def, show (fun a : A ↦ (ω a : ℂ) * f (g * (a : G))) = 0 from funext fun a ↦
      by rw [image_eq_zero_of_notMem_tsupport (fun hmem ↦ hgK ⟨(g * (a : G), a),
        ⟨hmem, Set.mem_univ a⟩, by simp [mul_assoc]⟩), mul_zero, Pi.zero_apply]]
    exact integral_zero _ _
  exact hg hzero

end TwistedCentralKernel
/-! ### 2. Theta-Conjugacy Class Decomposition of `K_{f, θ}(x, x)` -/
section TwistedOrbitalKernel
variable {G : Type*} [Group G]
section OrbitalKernelCore
variable (Γ : Subgroup G) {θ : G ≃* G} (hΓ : IsThetaStableSubgroup θ Γ)
/-- Orbital kernel contribution for a $\theta|_\Gamma$-twisted conjugacy class $o$ in $\Gamma$. -/
def twistedOrbitalKernel (o : TwistedConjClasses hΓ.restrictMulEquiv) (f : G → ℂ) (x : G) : ℂ :=
  ∑' γ : {γ : Γ // Quotient.mk (twistedConjSetoid hΓ.restrictMulEquiv) γ = o},
    f (x⁻¹ * (γ.1 : G) * θ x)

/-- Unfolding formula for `AutomorphicForm.twistedOrbitalKernel`. -/
theorem twistedOrbitalKernel_def (o : TwistedConjClasses hΓ.restrictMulEquiv) (f : G → ℂ) (x : G) :
    twistedOrbitalKernel Γ hΓ o f x = ∑' γ : {γ : Γ // Quotient.mk (twistedConjSetoid
      hΓ.restrictMulEquiv) γ = o}, f (x⁻¹ * (γ.1 : G) * θ x) := by rfl

/-- Left $\Gamma$-invariance of `AutomorphicForm.twistedOrbitalKernel`. -/
theorem twistedOrbitalKernel_mul_left (o : TwistedConjClasses hΓ.restrictMulEquiv) (f : G → ℂ)
    (γ₀ : Γ) (x : G) :
    twistedOrbitalKernel Γ hΓ o f ((γ₀ : G) * x) = twistedOrbitalKernel Γ hΓ o f x := by
  simp only [twistedOrbitalKernel_def]
  let θΓ := hΓ.restrictMulEquiv; let qΓ := Quotient.mk (twistedConjSetoid θΓ)
  have hφ (γ : Γ) : qΓ (γ₀⁻¹ * γ * θΓ γ₀) = qΓ γ := (Quotient.sound ((twistedConjSetoid_r
    θΓ _ _).mpr ((isTwistedConjugate_iff θΓ _ _).mpr ⟨γ₀, rfl⟩))).symm
  let e : {γ : Γ // qΓ γ = o} ≃ {γ : Γ // qΓ γ = o} :=
    ⟨fun γ ↦ ⟨γ₀⁻¹ * γ.1 * θΓ γ₀, (hφ γ.1).trans γ.2⟩,
      fun γ ↦ ⟨γ₀ * γ.1 * (θΓ γ₀)⁻¹, ((hφ _).symm.trans (by simp [mul_assoc])).trans γ.2⟩,
      fun _ ↦ Subtype.ext (by simp [mul_assoc]), fun _ ↦ Subtype.ext (by simp [mul_assoc])⟩
  rw [← e.tsum_eq fun γ ↦ f (x⁻¹ * (γ.1 : G) * θ x)]; refine tsum_congr fun _ ↦ congrArg f ?_
  simp [e, θΓ, IsThetaStableSubgroup.coe_restrictMulEquiv_apply, mul_assoc]

/-- Fiberwise decomposition $K_{f,\theta}(x, x) = \sum_o K_{f,\theta,o}(x)$. -/
theorem twistedAutomorphicKernelDiag_eq_tsum_twistedOrbitalKernel (f : G → ℂ) (x : G)
    (hf_sum : Summable fun γ : Γ ↦ f (x⁻¹ * (γ : G) * θ x)) : twistedAutomorphicKernelDiag Γ θ f x =
      ∑' o : TwistedConjClasses hΓ.restrictMulEquiv, twistedOrbitalKernel Γ hΓ o f x := by
  rw [twistedAutomorphicKernelDiag_def, twistedAutomorphicKernel_def]
  let qΓ := Quotient.mk (twistedConjSetoid hΓ.restrictMulEquiv); let e := Equiv.sigmaFiberEquiv qΓ
  have hσ : Summable (fun p : (o : _) × {γ : Γ // qΓ γ = o} ↦ f (x⁻¹ * (p.2.1 : G) * θ x)) :=
    e.summable_iff.mpr hf_sum
  have hfib (o) : Summable (fun γ : {γ : Γ // qΓ γ = o} ↦ f (x⁻¹ * (γ.1 : G) * θ x)) :=
    hσ.comp_injective (i := fun γ ↦ (⟨o, γ⟩ : (o' : _) × {γ : Γ // qΓ γ = o'}))
      fun _ _ h ↦ eq_of_heq (Sigma.ext_iff.mp h).2
  rw [← e.tsum_eq (fun γ : Γ ↦ f (x⁻¹ * (γ : G) * θ x))]; exact Summable.tsum_sigma' hfib hσ
end OrbitalKernelCore
section CompactSupportOrbital
variable [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G] (Γ : Subgroup G)
  [DiscreteTopology Γ] (θc : TauCeti.ContinuousAut G) (hΓ : IsThetaStableSubgroup (θc : G ≃* G) Γ)
/-- Compact-support finiteness for $\theta|_\Gamma$-twisted conjugacy classes on compact $K$. -/
theorem finite_twistedOrbitalKernel_support_compact {K C : Set G} (hK : IsCompact K)
    (hC : IsCompact C) : {o : TwistedConjClasses hΓ.restrictMulEquiv | ∃ x ∈ K, ∃ γ : Γ,
      Quotient.mk (twistedConjSetoid hΓ.restrictMulEquiv) γ = o ∧
        x⁻¹ * (γ : G) * θc x ∈ C}.Finite :=
  ((finite_twistedKernelSupport_compact Γ θc hK hK hC).image
    (Quotient.mk (twistedConjSetoid hΓ.restrictMulEquiv))).subset
    fun _ ⟨x, hx, γ, h1, h2⟩ ↦ ⟨γ, ⟨x, hx, x, hx, h2⟩, h1⟩

/-- Uniform finite-class decomposition of the diagonal twisted kernel on compact $K \subseteq G$. -/
theorem twistedAutomorphicKernelDiag_eq_sum_finset_classes_of_compact {f : G → ℂ}
    (hf : HasCompactSupport f) {K : Set G} (hK : IsCompact K) :
    ∃ S : Finset (TwistedConjClasses hΓ.restrictMulEquiv), ∀ x ∈ K,
      twistedAutomorphicKernelDiag Γ (θc : G ≃* G) f x =
        ∑ o ∈ S, twistedOrbitalKernel Γ hΓ o f x := by
  classical
  have hfinOrb := finite_twistedOrbitalKernel_support_compact Γ θc hΓ hK hf.isCompact
  have hfinΓ := finite_twistedKernelSupport_compact Γ θc hK hK hf.isCompact
  refine ⟨hfinOrb.toFinset, fun x hx ↦ ?_⟩
  rw [twistedAutomorphicKernelDiag_eq_tsum_twistedOrbitalKernel Γ hΓ f x
    (summable_of_ne_finset_zero (s := hfinΓ.toFinset) fun γ hγ ↦ Function.notMem_support.mp
      fun hne ↦ hγ (hfinΓ.mem_toFinset.mpr ⟨x, hx, x, hx, subset_tsupport f hne⟩))]
  refine tsum_eq_sum fun o ho ↦ ?_
  rw [twistedOrbitalKernel_def, tsum_congr fun γ ↦ Function.notMem_support.mp fun hne ↦
    ho (hfinOrb.mem_toFinset.mpr ⟨x, hx, γ.1, γ.2, subset_tsupport f hne⟩), tsum_zero]
end CompactSupportOrbital
end TwistedOrbitalKernel
/-! ### 3. Twisted Orbital Integral and Weil Quotient-Measure Orbital Unfolding -/
private lemma mk_rightRel_mul_left {G : Type*} [Group G] (H : Subgroup G) (h : H) (x : G) :
    (Quotient.mk _ ((h : G) * x) : RightCosetQuotient H) = Quotient.mk _ x :=
  Quotient.sound ((QuotientGroup.rightRel_apply).mpr (by simp [H.inv_mem h.2]))

private def quotientBotEquiv (G : Type*) [Group G] : RightCosetQuotient (⊥ : Subgroup G) ≃ G where
  toFun := Quotient.lift id fun _ _ h ↦
    (eq_of_mul_inv_eq_one (Subgroup.mem_bot.mp ((QuotientGroup.rightRel_apply).mp h))).symm
  invFun := Quotient.mk _; left_inv q := Quotient.inductionOn q fun _ ↦ rfl; right_inv _ := rfl

private def cosetSplitEquiv {G : Type*} [Group G] (Γ H : Subgroup G)
    (rep : RightCosetQuotient (H.comap Γ.subtype) → Γ)
    (hrep : ∀ r, Quotient.mk (QuotientGroup.rightRel (H.comap Γ.subtype)) (rep r) = r) :
    H.comap Γ.subtype × RightCosetQuotient (H.comap Γ.subtype) ≃ Γ where
  toFun p := (p.1 : Γ) * rep p.2
  invFun γ := let r : RightCosetQuotient (H.comap Γ.subtype) := Quotient.mk _ γ
    (⟨γ * (rep r)⁻¹, (QuotientGroup.rightRel_apply).mp (Quotient.exact (hrep r))⟩, r)
  left_inv := fun ⟨h, r⟩ ↦ Prod.ext (Subtype.ext (by
    dsimp only; rw [(mk_rightRel_mul_left _ h (rep r)).trans (hrep r)]; simp))
    ((mk_rightRel_mul_left _ h (rep r)).trans (hrep r)); right_inv _ := by simp

private theorem isFundamentalDomain_iUnion_coset {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] (Γ H : Subgroup G) [Countable Γ] (μG : Measure G) [μG.IsMulLeftInvariant]
    {EΓ : Set G} (hEΓ : IsFundamentalDomain Γ EΓ μG)
    (rep : RightCosetQuotient (H.comap Γ.subtype) → Γ)
    (hrep : ∀ r, Quotient.mk (QuotientGroup.rightRel (H.comap Γ.subtype)) (rep r) = r) :
    IsFundamentalDomain ↥(H ⊓ Γ) (⋃ r : RightCosetQuotient (H.comap Γ.subtype),
        (rep r : G) • EΓ) μG ∧ Pairwise (Function.onFun (AEDisjoint μG) fun r :
        RightCosetQuotient (H.comap Γ.subtype) ↦ (rep r : G) • EΓ) := by
  let ΓH := H.comap Γ.subtype; let Q := RightCosetQuotient ΓH
  have _ : Countable Q := Quotient.mk_surjective.countable
  have _ : MeasurableConstSMul Γ G := ⟨fun γ ↦ measurable_const_mul (γ : G)⟩
  have _ : SMulInvariantMeasure Γ G μG := ⟨fun γ _ _ ↦ measure_preimage_mul μG (γ : G) _⟩
  have hdisj : Pairwise (Function.onFun (AEDisjoint μG) fun r : Q ↦ (rep r : G) • EΓ) :=
    fun r₁ r₂ hne ↦ hEΓ.aedisjoint fun heq ↦ hne (by rw [← hrep r₁, ← hrep r₂, heq])
  refine ⟨⟨NullMeasurableSet.iUnion fun r ↦ hEΓ.nullMeasurableSet_smul (rep r), ?_, ?_⟩, hdisj⟩
  · filter_upwards [hEΓ.ae_covers] with x ⟨γ, hx⟩
    let p := (cosetSplitEquiv Γ H rep hrep).symm γ⁻¹
    have hp : (p.1 : Γ) * rep p.2 = γ⁻¹ := (cosetSplitEquiv Γ H rep hrep).apply_symm_apply γ⁻¹
    have h1' : (rep p.2 : G)⁻¹ * (p.1 : G)⁻¹ = (γ : G) := by
      simpa [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev] using
        congrArg (fun g : Γ ↦ (g : G)⁻¹) hp
    refine ⟨⟨((p.1 : Γ)⁻¹ : G), H.inv_mem p.1.2, (p.1 : Γ)⁻¹.2⟩, Set.mem_iUnion.mpr
      ⟨p.2, γ • x, hx, by simp [Subgroup.smul_def, smul_eq_mul, ← mul_assoc, ← h1']⟩⟩
  · intro h₁ h₂ hne; dsimp only [Function.onFun]; simp only [Set.smul_set_iUnion]
    rw [AEDisjoint.iUnion_left_iff]; intro r₁; rw [AEDisjoint.iUnion_right_iff]; intro r₂
    let q₁ : ΓH × Q := (⟨⟨(h₁ : G), h₁.2.2⟩, h₁.2.1⟩, r₁)
    let q₂ : ΓH × Q := (⟨⟨(h₂ : G), h₂.2.2⟩, h₂.2.1⟩, r₂)
    have had := hEΓ.aedisjoint (show cosetSplitEquiv Γ H rep hrep q₁ ≠
      cosetSplitEquiv Γ H rep hrep q₂ from fun heq ↦ hne (Subtype.ext
        (congrArg (fun p ↦ (p.1 : G)) ((cosetSplitEquiv Γ H rep hrep).injective heq))))
    dsimp only [Function.onFun, cosetSplitEquiv, Equiv.coe_fn_mk, q₁, q₂] at had
    simpa [Subgroup.smul_def, Subgroup.coe_mul, mul_smul] using had
section TwistedOrbitalIntegralOps
variable {G : Type*} [Group G] (θ : G ≃* G) (γ : G)
  [MeasurableSpace (RightCosetQuotient (twistedCentralizer θ γ))]
  (μOrb : Measure (RightCosetQuotient (twistedCentralizer θ γ)))
/-- **$\theta$-twisted orbital integral** of $f$ at $\gamma \in G$ against $\mu_{\mathrm{orb}}$. -/
def twistedOrbitalIntegral (f : G → ℂ) : ℂ := ∫ q, f (twistedConjOrbEval θ γ q) ∂μOrb

/-- Unfolding formula for `AutomorphicForm.twistedOrbitalIntegral`. -/
theorem twistedOrbitalIntegral_def (f : G → ℂ) :
    twistedOrbitalIntegral θ γ μOrb f = ∫ q, f (twistedConjOrbEval θ γ q) ∂μOrb := by rfl

/-- Vanishing of `AutomorphicForm.twistedOrbitalIntegral` at $f = 0$. -/
@[simp] theorem twistedOrbitalIntegral_zero :
    twistedOrbitalIntegral θ γ μOrb 0 = 0 := by simp [twistedOrbitalIntegral_def]

/-- Additivity of `AutomorphicForm.twistedOrbitalIntegral`. -/
theorem twistedOrbitalIntegral_add {f₁ f₂ : G → ℂ}
    (hf₁ : Integrable (fun q ↦ f₁ (twistedConjOrbEval θ γ q)) μOrb)
    (hf₂ : Integrable (fun q ↦ f₂ (twistedConjOrbEval θ γ q)) μOrb) :
    twistedOrbitalIntegral θ γ μOrb (f₁ + f₂) = twistedOrbitalIntegral θ γ μOrb f₁ +
      twistedOrbitalIntegral θ γ μOrb f₂ := by
  simpa only [twistedOrbitalIntegral_def, Pi.add_apply] using integral_add hf₁ hf₂

/-- Scalar homogeneity of `AutomorphicForm.twistedOrbitalIntegral`. -/
theorem twistedOrbitalIntegral_smul (c : ℂ) (f : G → ℂ) : twistedOrbitalIntegral θ γ μOrb
    (c • f) = c * twistedOrbitalIntegral θ γ μOrb f := by
  simpa only [twistedOrbitalIntegral_def, Pi.smul_apply, smul_eq_mul] using
    integral_const_mul c (fun q ↦ f (twistedConjOrbEval θ γ q))
end TwistedOrbitalIntegralOps
section WeilQuotientCore
variable {G : Type*} [Group G] (H : Subgroup G) [MeasurableSpace G] [MeasurableSpace H]
  [MeasurableSpace (RightCosetQuotient H)] (μG : Measure G) (μH : Measure H)
  (μQuot : Measure (RightCosetQuotient H)) (s : RightCosetQuotient H → G)
/-- **Weil quotient-measure disintegration predicate** for $H \le G$ and section $s$. -/
structure IsTwistedWeilQuotientMeasure : Prop where
  mk_section : ∀ q, Quotient.mk (QuotientGroup.rightRel H) (s q) = q
  measurable_section : Measurable s
  lintegral_eq : ∀ Ψ : G → ℝ≥0∞, Measurable Ψ →
    ∫⁻ g, Ψ g ∂μG = ∫⁻ q, ∫⁻ h : H, Ψ ((h : G) * s q) ∂μH ∂μQuot

/-- Equivalence characterization for `AutomorphicForm.IsTwistedWeilQuotientMeasure`. -/
theorem isTwistedWeilQuotientMeasure_iff : IsTwistedWeilQuotientMeasure H μG μH μQuot s ↔
    (∀ q, Quotient.mk (QuotientGroup.rightRel H) (s q) = q) ∧ Measurable s ∧ ∀ Ψ : G → ℝ≥0∞,
      Measurable Ψ → ∫⁻ g, Ψ g ∂μG = ∫⁻ q, ∫⁻ h : H, Ψ ((h : G) * s q) ∂μH ∂μQuot :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
end WeilQuotientCore
section WeilQuotientProps
variable {G : Type*} [Group G] {H : Subgroup G} [MeasurableSpace G] [MeasurableSpace H]
  [MeasurableSpace (RightCosetQuotient H)] {μG : Measure G} {μH : Measure H}
  {μQuot : Measure (RightCosetQuotient H)} {s : RightCosetQuotient H → G}
/-- Pushforward $\mu_G = (\mu_H \otimes \mu_{\mathrm{quot}})_* ((h, q) \mapsto h\,s(q))$. -/
theorem IsTwistedWeilQuotientMeasure.measure_eq_map
    (hW : IsTwistedWeilQuotientMeasure H μG μH μQuot s) [MeasurableMul₂ G]
    (hval : Measurable (Subtype.val : H → G)) [SFinite μH] [SFinite μQuot] :
    μG = (μH.prod μQuot).map (fun p : H × RightCosetQuotient H ↦ (p.1 : G) * s p.2) := by
  let M : H × RightCosetQuotient H → G := fun p ↦ (p.1 : G) * s p.2
  have hM : Measurable M :=
    (hval.comp measurable_fst).mul (hW.measurable_section.comp measurable_snd)
  ext A hA; rw [Measure.map_apply hM hA, ← lintegral_indicator_one hA,
    ← lintegral_indicator_one (hM hA), show (M ⁻¹' A).indicator (1 : H × RightCosetQuotient H →
      ℝ≥0∞) = fun p ↦ A.indicator (1 : G → ℝ≥0∞) (M p) from funext fun p ↦ by
        by_cases hp : M p ∈ A <;> simp [hp],
    hW.lintegral_eq (A.indicator 1) (measurable_const.indicator hA)]
  exact (lintegral_prod_symm' _ ((measurable_const.indicator hA).comp hM)).symm

/-- Bochner $\mathbb{C}$-integral disintegration for `IsTwistedWeilQuotientMeasure`. -/
theorem IsTwistedWeilQuotientMeasure.integral_eq
    (hW : IsTwistedWeilQuotientMeasure H μG μH μQuot s) [MeasurableMul₂ G]
    (hval : Measurable (Subtype.val : H → G)) [SFinite μH] [SFinite μQuot] {F : G → ℂ}
    (hF : Integrable F μG) : ∫ g, F g ∂μG = ∫ q, ∫ h : H, F ((h : G) * s q) ∂μH ∂μQuot := by
  let M : H × RightCosetQuotient H → G := fun p ↦ (p.1 : G) * s p.2
  have hM : Measurable M :=
    (hval.comp measurable_fst).mul (hW.measurable_section.comp measurable_snd)
  have hμG := hW.measure_eq_map hval; have hF_map : Integrable F ((μH.prod μQuot).map M) := hμG ▸ hF
  have hF_prod : Integrable (fun p ↦ F (M p)) (μH.prod μQuot) :=
    (integrable_map_measure hF_map.aestronglyMeasurable hM.aemeasurable).mp hF_map
  nth_rw 1 [hμG]; rw [integral_map hM.aemeasurable hF_map.aestronglyMeasurable,
    integral_prod_symm _ hF_prod]
end WeilQuotientProps
/-- Non-vacuous witness for `AutomorphicForm.IsTwistedWeilQuotientMeasure` at $H = \bot$. -/
theorem exists_isTwistedWeilQuotientMeasure_bot (G : Type*) [Group G]
    [MeasurableSpace G] (μG : Measure G) :
    ∃ (mH : MeasurableSpace (⊥ : Subgroup G))
      (mQ : MeasurableSpace (RightCosetQuotient (⊥ : Subgroup G)))
      (μQuot : Measure (RightCosetQuotient (⊥ : Subgroup G)))
      (s : RightCosetQuotient (⊥ : Subgroup G) → G),
      @IsTwistedWeilQuotientMeasure G _ (⊥ : Subgroup G) _ mH mQ μG (Measure.dirac 1) μQuot s := by
  let B := (⊥ : Subgroup G); let mH : MeasurableSpace B := ⊤; let s := quotientBotEquiv G
  let mQ := MeasurableSpace.comap s inferInstance
  let μQuot := μG.map (Quotient.mk (QuotientGroup.rightRel B))
  have hs : @Measurable (RightCosetQuotient B) G mQ _ s := fun _ hA ↦ ⟨_, hA, rfl⟩
  have hmk : @Measurable G (RightCosetQuotient B) _ mQ (Quotient.mk (QuotientGroup.rightRel B)) :=
    fun _ hB ↦ let ⟨_, hA, h⟩ := MeasurableSpace.measurableSet_comap.mp hB; h ▸ hA
  refine ⟨mH, mQ, μQuot, s, @IsTwistedWeilQuotientMeasure.mk G _ B _ mH mQ μG (Measure.dirac 1)
    μQuot s (fun q ↦ Quotient.inductionOn q fun _ ↦ rfl) hs fun Ψ hΨ ↦ ?_⟩
  simp_rw [show ∀ q, @lintegral B mH (Measure.dirac 1) (fun h ↦ Ψ ((h : G) * s q)) = Ψ (s q)
    from fun q ↦ by rw [show (fun h : B ↦ Ψ ((h : G) * s q)) = fun _ ↦ Ψ (s q) from funext
      fun h ↦ by simp [Subsingleton.elim h 1],
      @lintegral_dirac' B mH 1 (fun _ ↦ Ψ (s q)) measurable_const]]
  exact (@lintegral_map G (RightCosetQuotient B) inferInstance mQ μG (fun q ↦ Ψ (s q)) _
    (hΨ.comp hs) hmk).symm

private lemma mk_rightRel_section {G : Type*} [Group G] (H : Subgroup G)
    {s : RightCosetQuotient H → G} (hs : ∀ q, Quotient.mk (QuotientGroup.rightRel H) (s q) = q)
    (h : H) (q : RightCosetQuotient H) :
    Quotient.mk (QuotientGroup.rightRel H) ((h : G) * s q) = q :=
  (mk_rightRel_mul_left H h (s q)).trans (hs q)

private lemma twistedOrbitalKernel_eq_tsum_rep {G : Type*} [Group G] (Γ : Subgroup G)
    {θ : G ≃* G} (hΓ : IsThetaStableSubgroup θ Γ) (o : TwistedConjClasses hΓ.restrictMulEquiv)
    (γ₀ : Γ) (ho : Quotient.mk (twistedConjSetoid hΓ.restrictMulEquiv) γ₀ = o) (f : G → ℂ)
    (rep : RightCosetQuotient ((twistedCentralizer θ (γ₀ : G)).comap Γ.subtype) → Γ)
    (hrep : ∀ r, Quotient.mk (QuotientGroup.rightRel
      ((twistedCentralizer θ (γ₀ : G)).comap Γ.subtype)) (rep r) = r) (x : G) :
    twistedOrbitalKernel Γ hΓ o f x = ∑' r : RightCosetQuotient
      ((twistedCentralizer θ (γ₀ : G)).comap Γ.subtype), f (twistedConjOrbEval θ (γ₀ : G)
        (Quotient.mk (QuotientGroup.rightRel (twistedCentralizer θ (γ₀ : G)))
          ((rep r : G) * x))) := by
  let ΓH := (twistedCentralizer θ (γ₀ : G)).comap Γ.subtype
  have hcent : twistedCentralizer hΓ.restrictMulEquiv γ₀ = ΓH := by
    ext t; dsimp only [ΓH]; rw [mem_twistedCentralizer_iff, Subgroup.mem_comap,
      Subgroup.coe_subtype, mem_twistedCentralizer_iff, Subtype.ext_iff]
    simp [IsThetaStableSubgroup.coe_restrictMulEquiv_apply]
  let eQ : RightCosetQuotient ΓH ≃ RightCosetQuotient (twistedCentralizer hΓ.restrictMulEquiv γ₀) :=
    ⟨Quotient.map' id fun _ _ h ↦ (QuotientGroup.rightRel_apply).mpr
        (hcent ▸ (QuotientGroup.rightRel_apply).mp h),
      Quotient.map' id fun _ _ h ↦ (QuotientGroup.rightRel_apply).mpr
        (hcent ▸ (QuotientGroup.rightRel_apply).mp h),
      fun q ↦ Quotient.inductionOn q fun _ ↦ rfl, fun q ↦ Quotient.inductionOn q fun _ ↦ rfl⟩
  let eO : {y : Γ // IsTwistedConjugate hΓ.restrictMulEquiv γ₀ y} ≃
      {γ : Γ // Quotient.mk (twistedConjSetoid hΓ.restrictMulEquiv) γ = o} :=
    ⟨fun y ↦ ⟨y.1, ((mk_twistedConjClasses_eq_iff hΓ.restrictMulEquiv _ _).mpr y.2.symm).trans ho⟩,
      fun γ ↦ ⟨γ.1, ((mk_twistedConjClasses_eq_iff hΓ.restrictMulEquiv _ _).mp
        (γ.2.trans ho.symm)).symm⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eTot := (eQ.trans (twistedOrbitEquiv hΓ.restrictMulEquiv γ₀)).trans eO
  rw [twistedOrbitalKernel_def, ← eTot.tsum_eq]; refine tsum_congr fun r ↦ congrArg f ?_
  have hr : eQ r = Quotient.mk (QuotientGroup.rightRel _) (rep r) := by nth_rw 1 [← hrep r]; rfl
  have heq : ((eTot r).1 : G) = (rep r : G)⁻¹ * (γ₀ : G) * θ (rep r : G) := by
    change ((twistedOrbitEquiv hΓ.restrictMulEquiv γ₀ (eQ r)).1 : G) = _
    rw [hr, coe_twistedOrbitEquiv_mk]; simp [IsThetaStableSubgroup.coe_restrictMulEquiv_apply]
  rw [heq, twistedConjOrbEval_mk, mul_inv_rev, map_mul]; simp only [mul_assoc]

/-- Weil quotient-measure orbital unfolding on $E_\Gamma$. -/
theorem integral_twistedOrbitalKernel_eq_vol_mul_orbitalIntegral {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (Γ : Subgroup G) [DiscreteTopology Γ] {θ : G ≃* G}
    (hΓ : IsThetaStableSubgroup θ Γ) (o : TwistedConjClasses hΓ.restrictMulEquiv) (γ₀ : Γ)
    (ho : Quotient.mk (twistedConjSetoid hΓ.restrictMulEquiv) γ₀ = o) (μG : Measure G)
    [μG.IsMulLeftInvariant] [MeasurableSpace (twistedCentralizer θ (γ₀ : G))]
    [BorelSpace (twistedCentralizer θ (γ₀ : G))] (μH : Measure (twistedCentralizer θ (γ₀ : G)))
    [μH.IsMulLeftInvariant] [SFinite μH]
    [MeasurableSpace (RightCosetQuotient (twistedCentralizer θ (γ₀ : G)))]
    (hmk : Measurable (Quotient.mk (QuotientGroup.rightRel (twistedCentralizer θ (γ₀ : G)))))
    (μOrb : Measure (RightCosetQuotient (twistedCentralizer θ (γ₀ : G)))) [SFinite μOrb]
    (s : RightCosetQuotient (twistedCentralizer θ (γ₀ : G)) → G)
    (hW : IsTwistedWeilQuotientMeasure (twistedCentralizer θ (γ₀ : G)) μG μH μOrb s)
    {EΓ : Set G} (hEΓ : IsFundamentalDomain Γ EΓ μG) {EH : Set (twistedCentralizer θ (γ₀ : G))}
    (hEH : IsFundamentalDomain (Γ.comap (twistedCentralizer θ (γ₀ : G)).subtype) EH μH)
    (hEH_fin : μH EH ≠ ⊤) (f : G → ℂ)
    (hf_int : Integrable (fun q ↦ f (twistedConjOrbEval θ (γ₀ : G) q)) μOrb) :
    ∫ x in EΓ, twistedOrbitalKernel Γ hΓ o f x ∂μG =
      (μH.real EH : ℂ) * twistedOrbitalIntegral θ (γ₀ : G) μOrb f := by
  let H := twistedCentralizer θ (γ₀ : G); let ΓH := H.comap Γ.subtype
  let QΓ := RightCosetQuotient ΓH; let K := ↥(H ⊓ Γ); let Γ' := Γ.comap H.subtype
  let qH := Quotient.mk (QuotientGroup.rightRel H); let rep : QΓ → Γ := Quotient.out
  let rg (r : QΓ) : G := rep r; let E_orb : Set G := ⋃ r : QΓ, (rep r : G) • EΓ
  have hrep : ∀ r, Quotient.mk (QuotientGroup.rightRel ΓH) (rep r) = r := Quotient.out_eq
  have _ : Countable Γ := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  have _ : Countable QΓ := Quotient.mk_surjective.countable
  have _ : Countable K := (Subgroup.inclusion_injective (inf_le_right : H ⊓ Γ ≤ Γ)).countable
  have _ : Countable Γ' := (show Function.Injective (fun x : Γ' ↦ (⟨(x : G), x.2⟩ : Γ)) from
    fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun g : Γ ↦ (g : G)) h))).countable
  have _ : MeasurableConstSMul K G := ⟨fun _ ↦ measurable_const_mul _⟩
  have _ : SMulInvariantMeasure K G μG := ⟨fun γ _ _ ↦ measure_preimage_mul μG (γ : G) _⟩
  have _ : MeasurableConstSMul Γ' H := ⟨fun _ ↦ measurable_const_mul _⟩
  have _ : SMulInvariantMeasure Γ' H μH := ⟨fun γ _ _ ↦ measure_preimage_mul μH (γ : H) _⟩
  obtain ⟨hE_orb, hdisj⟩ := isFundamentalDomain_iUnion_coset Γ H μG hEΓ rep hrep
  obtain ⟨E_orb', _, hE_orb'_meas, hE_orb'_ae⟩ :=
    hE_orb.nullMeasurableSet.exists_measurable_subset_ae_eq
  let sh (γ : K) : G → G := ((γ : G) * ·); let pre (γ : K) := sh γ ⁻¹' E_orb'
  let Bad := (⋃ γ : K, pre γ)ᶜ ∪ ⋃ (γ₁ : K) (γ₂ : K) (_ : γ₁ ≠ γ₂), pre γ₁ ∩ pre γ₂
  have hm (γ : K) : MeasurableSet (pre γ) := hE_orb'_meas.preimage (measurable_const_mul _)
  have hBad_meas : MeasurableSet Bad := (MeasurableSet.iUnion hm).compl.union (MeasurableSet.iUnion
    fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ (hm _).inter (hm _))
  have hpre_ae (γ : K) : pre γ =ᵐ[μG] (γ⁻¹ • E_orb) := by
    rw [show (γ⁻¹ • E_orb) = sh γ ⁻¹' E_orb from Set.ext fun x ↦ by
      dsimp only [sh, Set.mem_preimage]; rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv]; rfl]
    exact (measurePreserving_mul_left μG (γ : G)).quasiMeasurePreserving.preimage_ae_eq hE_orb'_ae
  have hBad_null : μG Bad = 0 := by
    refine measure_union_null ?_ (measure_iUnion_null fun γ₁ ↦ measure_iUnion_null fun γ₂ ↦
      measure_iUnion_null fun hne ↦ measure_mono_null (fun _ h ↦ h) (measure_congr
        ((hpre_ae γ₁).inter (hpre_ae γ₂)) ▸ hE_orb.aedisjoint (inv_inj.ne.mpr hne)))
    rw [← ae_eq_univ]; have h2 : (⋃ γ : K, γ⁻¹ • E_orb) = ⋃ γ : K, γ • E_orb := Set.ext fun _ ↦
      by simp only [Set.mem_iUnion]; exact ⟨fun ⟨γ, h⟩ ↦ ⟨γ⁻¹, h⟩, fun ⟨γ, h⟩ ↦ ⟨γ⁻¹, by simpa⟩⟩
    exact (Filter.EventuallyEqSet.countable_iUnion hpre_ae).trans (h2 ▸ hE_orb.iUnion_smul_ae_eq)
  let IB := Bad.indicator (1 : G → ℝ≥0∞); let IE := E_orb'.indicator (1 : G → ℝ≥0∞)
  have hae_H : ∀ᵐ q ∂μOrb, ∫⁻ h : H, E_orb'.indicator 1 ((h : G) * s q) ∂μH = μH EH := by
    have hmeas_q : Measurable fun q ↦ ∫⁻ h : H, IB ((h : G) * s q) ∂μH :=
      ((measurable_const.indicator hBad_meas).comp ((continuous_subtype_val.measurable.comp
        measurable_fst).mul (hW.measurable_section.comp measurable_snd))).lintegral_prod_left'
    filter_upwards [(lintegral_eq_zero_iff hmeas_q).mp (by rw [← hW.lintegral_eq IB
      (measurable_const.indicator hBad_meas), lintegral_indicator_one hBad_meas, hBad_null])]
      with q hq; rw [Pi.zero_apply] at hq
    have hmeas_h : Measurable fun h : H ↦ Bad.indicator (1 : G → ℝ≥0∞) ((h : G) * s q) :=
      (measurable_const.indicator hBad_meas).comp
        (continuous_subtype_val.measurable.mul continuous_const.measurable)
    have hae_notBad : ∀ᵐ h : H ∂μH, (h : G) * s q ∉ Bad := (lintegral_eq_zero_iff
      hmeas_h).mp hq |>.mono fun _ hh hm ↦ by simp [Set.indicator_of_mem hm] at hh
    let heH : Γ' ≃ K := ⟨fun γ ↦ ⟨(γ : G), γ.1.2, γ.2⟩, fun γ ↦ ⟨⟨(γ : G), γ.2.1⟩, γ.2.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hterm_meas (γ : Γ') : AEMeasurable (fun x : H ↦ IE ((γ : G) * (x : G) * s q))
        (μH.restrict EH) := ((measurable_const.indicator hE_orb'_meas).comp ((measurable_const.mul
      continuous_subtype_val.measurable).mul continuous_const.measurable)).aemeasurable.restrict
    rw [hEH.lintegral_eq_tsum'' (fun h : H ↦ E_orb'.indicator 1 ((h : G) * s q))]
    simp_rw [Subgroup.smul_def, smul_eq_mul, Subgroup.coe_mul]; rw [← lintegral_tsum hterm_meas]
    have hae_sum : ∀ᵐ h : H ∂(μH.restrict EH),
        (∑' γ : Γ', E_orb'.indicator (1 : G → ℝ≥0∞) ((γ : G) * (h : G) * s q)) = 1 := by
      filter_upwards [ae_restrict_of_ae hae_notBad] with h hh
      obtain ⟨γ₀, hγ₀⟩ := Set.mem_iUnion.mp
        (Classical.byContradiction fun hc ↦ hh (Or.inl hc) : ((h : G) * s q) ∈ ⋃ γ : K, pre γ)
      simp_rw [mul_assoc]; have h_eq_tsum : (∑' γ : Γ', E_orb'.indicator (1 : G → ℝ≥0∞)
          ((γ : G) * ((h : G) * s q))) = ∑' γ : K, E_orb'.indicator (1 : G → ℝ≥0∞)
          ((γ : G) * ((h : G) * s q)) :=
        (tsum_congr fun _ ↦ rfl).trans (heH.tsum_eq fun γ : K ↦ IE ((γ : G) * ((h : G) * s q)))
      rw [h_eq_tsum, tsum_eq_single γ₀]
      · rw [Set.indicator_of_mem (Set.mem_preimage.mp hγ₀)]; rfl
      · intro γ hne; apply Set.indicator_of_notMem; intro hγ; exact hh (Or.inr (Set.mem_iUnion.mpr
          ⟨γ, Set.mem_iUnion.mpr ⟨γ₀, Set.mem_iUnion.mpr ⟨hne, hγ, hγ₀⟩⟩⟩))
    rw [lintegral_congr_ae hae_sum]; simp
  let Ψ : RightCosetQuotient H → ℂ := fun q ↦ f (twistedConjOrbEval θ (γ₀ : G) q)
  let Ψ₀ := hf_int.aestronglyMeasurable.mk Ψ; let Φ : G → ℂ := fun x ↦ Ψ (qH x)
  have hΨ₀_sm := hf_int.aestronglyMeasurable.stronglyMeasurable_mk
  have hΨ₀_ae : Ψ =ᵐ[μOrb] Ψ₀ := hf_int.aestronglyMeasurable.ae_eq_mk
  let Φ₀ : G → ℂ := fun x ↦ Ψ₀ (qH x); have hΦ₀_sm := hΨ₀_sm.comp_measurable hmk
  have hΦ_ae : Φ =ᵐ[μG] Φ₀ := by
    let NQ := toMeasurable μOrb {q | Ψ q ≠ Ψ₀ q}
    have hNQ := measurableSet_toMeasurable μOrb {q | Ψ q ≠ Ψ₀ q}
    have hpre_null : μG (qH ⁻¹' NQ) = 0 := by
      rw [← lintegral_indicator_one (hNQ.preimage hmk), hW.lintegral_eq ((qH ⁻¹' NQ).indicator
        (1 : G → ℝ≥0∞)) (measurable_const.indicator (hNQ.preimage hmk)),
        show (fun q ↦ ∫⁻ h : H, (qH ⁻¹' NQ).indicator (1 : G → ℝ≥0∞) ((h : G) * s q) ∂μH) =
          NQ.indicator (fun _ ↦ μH Set.univ) from funext fun q ↦ by
            rw [show (fun h : H ↦ (qH ⁻¹' NQ).indicator (1 : G → ℝ≥0∞) ((h : G) * s q)) =
              fun _ ↦ NQ.indicator (fun _ ↦ 1) q from funext fun h ↦ by
                by_cases hq : q ∈ NQ <;> simp [qH, mk_rightRel_section H hW.mk_section h q, hq],
              lintegral_const]; by_cases hq : q ∈ NQ <;> simp [hq], lintegral_indicator hNQ]
      exact setLIntegral_measure_zero NQ _ (by rw [measure_toMeasurable]; exact ae_iff.mp hΨ₀_ae)
    exact (by rw [ae_iff]; simpa [Set.preimage] using hpre_null : ∀ᵐ x ∂μG, qH x ∉ NQ).mono
      fun x hx ↦ by by_contra hne; exact hx (subset_toMeasurable μOrb _ hne)
  have hF₀ : Measurable fun x : G ↦ ‖Ψ₀ (qH x)‖ₑ := hΨ₀_sm.measurable.eNorm.comp hmk
  have hsm (r : QΓ) : NullMeasurableSet ((rep r : G) • EΓ) μG := hEΓ.nullMeasurableSet_smul (rep r)
  have himg (r : QΓ) : (rg r * ·) '' EΓ = (rep r : G) • EΓ := Set.ext fun _ ↦ Iff.rfl
  have h_orb'_unfold : (∫⁻ y in E_orb', ‖Φ₀ y‖ₑ ∂μG) = μH EH * ∫⁻ q, ‖Ψ₀ q‖ₑ ∂μOrb := by
    rw [← lintegral_indicator hE_orb'_meas, hW.lintegral_eq _ (hF₀.indicator hE_orb'_meas)]
    have hl2 : (∫⁻ q, ∫⁻ h : H, E_orb'.indicator (fun y ↦ ‖Φ₀ y‖ₑ) ((h : G) * s q) ∂μH ∂μOrb) =
        ∫⁻ q, ‖Ψ₀ q‖ₑ * ∫⁻ h : H, E_orb'.indicator 1 ((h : G) * s q) ∂μH ∂μOrb := by
      refine lintegral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_); dsimp only
      rw [show (fun h : H ↦ E_orb'.indicator (fun y ↦ ‖Φ₀ y‖ₑ) ((h : G) * s q)) = fun h : H ↦
          ‖Ψ₀ q‖ₑ * E_orb'.indicator 1 ((h : G) * s q) from funext fun h ↦ by
        by_cases hm : (h : G) * s q ∈ E_orb' <;>
          simp [hm, Φ₀, qH, mk_rightRel_section H hW.mk_section h q]]
      exact lintegral_const_mul _ ((measurable_const.indicator hE_orb'_meas).comp
        (continuous_subtype_val.measurable.mul continuous_const.measurable))
    rw [hl2, lintegral_congr_ae (hae_H.mono fun q hq ↦ congrArg (‖Ψ₀ q‖ₑ * ·) hq),
      lintegral_mul_const _ hΨ₀_sm.measurable.eNorm, mul_comm]
  have h_tsum_e : (∑' r : QΓ, ∫⁻ x in EΓ, ‖Φ₀ (rg r * x)‖ₑ ∂μG) =
      ∫⁻ x in EΓ, ∑' r : QΓ, ‖Φ₀ (rg r * x)‖ₑ ∂μG := (lintegral_tsum fun r ↦
    (hΦ₀_sm.measurable.comp (measurable_const_mul _)).eNorm.aemeasurable.restrict).symm
  have hunfold : (∫⁻ x in EΓ, ∑' r : QΓ, ‖Φ₀ (rg r * x)‖ₑ ∂μG) = μH EH * ∫⁻ q, ‖Ψ₀ q‖ₑ ∂μOrb := by
    rw [← h_tsum_e, tsum_congr fun r ↦ (MeasurePreserving.setLIntegral_comp_emb
        (measurePreserving_mul_left μG (rg r)) (measurableEmbedding_mulLeft (rg r))
        (fun y ↦ ‖Φ₀ y‖ₑ) EΓ).trans (congrArg (fun S ↦ ∫⁻ y in S, ‖Φ₀ y‖ₑ ∂μG) (himg r)),
      ← lintegral_sum_measure, ← Measure.restrict_iUnion_ae hdisj hsm,
      Measure.restrict_congr_set hE_orb'_ae.symm, h_orb'_unfold]
  have hvol_lt : μH EH * ∫⁻ q, ‖Ψ₀ q‖ₑ ∂μOrb < ⊤ := by
    rw [lintegral_congr_ae (hΨ₀_ae.symm.mono fun _ h ↦ congrArg (‖·‖ₑ) h)]
    exact ENNReal.mul_lt_top hEH_fin.lt_top hf_int.2
  have hΦ_shift (r : QΓ) : (fun x : G ↦ Φ (rg r * x)) =ᵐ[μG] fun x : G ↦ Φ₀ (rg r * x) :=
    (measurePreserving_mul_left μG (rg r)).quasiMeasurePreserving.ae_eq_comp hΦ_ae
  have hF_int (r : QΓ) : IntegrableOn (fun x ↦ Φ (rg r * x)) EΓ μG :=
    ⟨(hΦ₀_sm.comp_measurable (measurable_const_mul _)).aestronglyMeasurable.congr
      (hΦ_shift r).symm.restrict, lt_of_le_of_lt (lintegral_mono_ae ((ae_restrict_of_ae
        (hΦ_shift r)).mono fun x hx ↦ hx ▸ le_tsum (f := fun r : QΓ ↦ ‖Φ₀ (rg r * x)‖ₑ) r))
        (hunfold ▸ hvol_lt)⟩
  have hF_sum : Summable fun r : QΓ ↦ ∫ x in EΓ, ‖Φ (rg r * x)‖ ∂μG :=
    (ENNReal.summable_toReal (hsum := ((tsum_congr fun r ↦ lintegral_congr_ae (ae_restrict_of_ae
      ((hΦ_shift r).mono fun _ hx ↦ congrArg (‖·‖ₑ) hx))).trans h_tsum_e) ▸
        (hunfold ▸ hvol_lt).ne)).congr fun r ↦
      (integral_norm_eq_lintegral_eNorm (hF_int r).aestronglyMeasurable).symm
  have hE_orb_int : IntegrableOn Φ (⋃ r : QΓ, (rep r : G) • EΓ) μG :=
    ⟨hΦ₀_sm.aestronglyMeasurable.congr hΦ_ae.symm.restrict, by
      rw [HasFiniteIntegral, Measure.restrict_congr_set hE_orb'_ae.symm, lintegral_congr_ae
        (ae_restrict_of_ae (hΦ_ae.mono fun _ ↦ congrArg (‖·‖ₑ))), h_orb'_unfold]; exact hvol_lt⟩
  have h_ind_int : Integrable (E_orb'.indicator Φ₀) μG :=
    (integrable_indicator_iff hE_orb'_meas).mpr ⟨hΦ₀_sm.aestronglyMeasurable.restrict, by
      rw [HasFiniteIntegral, h_orb'_unfold]; exact hvol_lt⟩
  have h_shift_int (r : QΓ) : ∫ x in EΓ, Φ (rg r * x) ∂μG = ∫ y in (rep r : G) • EΓ, Φ y ∂μG :=
    (himg r ▸ (measurePreserving_mul_left μG (rg r)).setIntegral_image_emb
      (measurableEmbedding_mulLeft (rg r)) Φ EΓ).symm
  simp_rw [twistedOrbitalKernel_eq_tsum_rep Γ hΓ o γ₀ ho f rep hrep]
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum]; simp_rw [h_shift_int]
  rw [← integral_sum_measure (Measure.restrict_iUnion_ae hdisj hsm ▸ hE_orb_int),
    ← Measure.restrict_iUnion_ae hdisj hsm, Measure.restrict_congr_set hE_orb'_ae.symm,
    setIntegral_congr_ae hE_orb'_meas (hΦ_ae.mono fun _ hx _ ↦ hx),
    ← integral_indicator hE_orb'_meas, hW.integral_eq continuous_subtype_val.measurable h_ind_int]
  have h_ae_vol : ∀ᵐ q ∂μOrb,
      (∫ h : H, E_orb'.indicator Φ₀ ((h : G) * s q) ∂μH) = (μH.real EH : ℂ) * Ψ₀ q := by
    filter_upwards [hae_H] with q hq; let Sq : Set H := {h : H | (h : G) * s q ∈ E_orb'}
    have hSq : MeasurableSet Sq := hE_orb'_meas.preimage
      (continuous_subtype_val.measurable.mul continuous_const.measurable)
    have hfun : (fun h : H ↦ E_orb'.indicator Φ₀ ((h : G) * s q)) = Sq.indicator (fun _ ↦ Ψ₀ q) :=
      funext fun h ↦ by by_cases hm : (h : G) * s q ∈ E_orb' <;>
        simp [Sq, hm, Φ₀, qH, mk_rightRel_section H hW.mk_section h q]
    rw [hfun, integral_indicator hSq, setIntegral_const, Complex.real_smul, measureReal_def,
      (lintegral_indicator_one hSq).symm.trans hq, ← measureReal_def]
  rw [integral_congr_ae h_ae_vol, integral_const_mul, ← integral_congr_ae hΨ₀_ae]; rfl
/-! ### 4. Finite-Place Product of Twisted Orbital Integrals -/
section PiEquivs
variable {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)] (θ : ∀ i, G i ≃* G i) (γ : ∀ i, G i)
/-- Product decomposition $(G)_{\gamma,\theta} \simeq \prod_i (G_i)_{\gamma_i, \theta_i}$. -/
def twistedCentralizerPiEquiv :
    twistedCentralizer (MulEquiv.piCongrRight θ) γ ≃* ∀ i, twistedCentralizer (θ i) (γ i) where
  toFun t i := ⟨t.1 i, (mem_twistedCentralizer_iff (θ i)).mpr
    (congrFun ((mem_twistedCentralizer_iff (MulEquiv.piCongrRight θ)).mp t.2) i)⟩
  invFun t := ⟨fun i ↦ (t i : G i), (mem_twistedCentralizer_iff _).mpr
    (funext fun i ↦ (mem_twistedCentralizer_iff (θ i)).mp (t i).2)⟩
  left_inv _ := Subtype.ext rfl; right_inv _ := funext fun _ ↦ Subtype.ext rfl; map_mul' _ _ := rfl

/-- Right-coset quotient bijection induced by `AutomorphicForm.twistedCentralizerPiEquiv`. -/
def rightCosetQuotientTwistedCentralizerPiEquiv :
    RightCosetQuotient (twistedCentralizer (MulEquiv.piCongrRight θ) γ) ≃
      ∀ i, RightCosetQuotient (twistedCentralizer (θ i) (γ i)) where
  toFun := Quotient.lift (fun g i ↦ Quotient.mk _ (g i)) fun _ _ h ↦ funext fun i ↦
    Quotient.sound ((QuotientGroup.rightRel_apply).mpr ((mem_twistedCentralizer_iff (θ i)).mpr
      (congrFun ((mem_twistedCentralizer_iff _).mp ((QuotientGroup.rightRel_apply).mp h)) i)))
  invFun q := Quotient.mk _ (fun i ↦ Quotient.out (q i))
  left_inv q := Quotient.inductionOn q fun _ ↦ Quotient.sound <|
    (QuotientGroup.rightRel_apply).mpr <| (mem_twistedCentralizer_iff _).mpr <| funext fun i ↦
      (mem_twistedCentralizer_iff (θ i)).mp ((QuotientGroup.rightRel_apply).mp (Quotient.exact
        (Quotient.out_eq _)))
  right_inv q := funext fun i ↦ Quotient.out_eq (q i)

/-- Coordinatewise coercion evaluation of `AutomorphicForm.twistedCentralizerPiEquiv`. -/
@[simp, grind =]
theorem twistedCentralizerPiEquiv_apply (t : twistedCentralizer (MulEquiv.piCongrRight θ) γ)
    (i : ι) :
    (twistedCentralizerPiEquiv G θ γ t i : G i) = (t : ∀ j, G j) i := by rfl

/-- Coordinatewise coercion evaluation of `(AutomorphicForm.twistedCentralizerPiEquiv).symm`. -/
@[simp, grind =]
theorem twistedCentralizerPiEquiv_symm_apply (t : ∀ i, twistedCentralizer (θ i) (γ i))
    (i : ι) :
    ((twistedCentralizerPiEquiv G θ γ).symm t : ∀ j, G j) i = (t i : G i) := by rfl

/-- Forward coset evaluation of `AutomorphicForm.rightCosetQuotientTwistedCentralizerPiEquiv`. -/
@[simp]
theorem rightCosetQuotientTwistedCentralizerPiEquiv_mk (g : ∀ i, G i) (i : ι) :
    rightCosetQuotientTwistedCentralizerPiEquiv G θ γ (Quotient.mk _ g) i =
      Quotient.mk _ (g i) := by rfl

/-- Inverse coset evaluation of `AutomorphicForm.rightCosetQuotientTwistedCentralizerPiEquiv`. -/
@[simp]
theorem rightCosetQuotientTwistedCentralizerPiEquiv_symm_mk (g : ∀ i, G i) :
    (rightCosetQuotientTwistedCentralizerPiEquiv G θ γ).symm (fun i ↦ Quotient.mk _ (g i)) =
      Quotient.mk _ g := by
  apply (rightCosetQuotientTwistedCentralizerPiEquiv G θ γ).injective
  rw [Equiv.apply_symm_apply]
  funext i
  rfl

end PiEquivs
/-- Finite-place product factorization of `AutomorphicForm.twistedOrbitalIntegral`. -/
theorem twistedOrbitalIntegral_pi_prod {ι : Type*} [Fintype ι] (G : ι → Type*) [∀ i, Group (G i)]
    (θ : ∀ i, G i ≃* G i) (γ : ∀ i, G i)
    [∀ i, MeasurableSpace (RightCosetQuotient (twistedCentralizer (θ i) (γ i)))]
    [MeasurableSpace (RightCosetQuotient (twistedCentralizer (MulEquiv.piCongrRight θ) γ))]
    (μOrb_i : ∀ i, Measure (RightCosetQuotient (twistedCentralizer (θ i) (γ i))))
    [∀ i, SigmaFinite (μOrb_i i)]
    (μOrb : Measure (RightCosetQuotient (twistedCentralizer (MulEquiv.piCongrRight θ) γ)))
    (he : Measurable (rightCosetQuotientTwistedCentralizerPiEquiv G θ γ))
    (he_symm : Measurable (rightCosetQuotientTwistedCentralizerPiEquiv G θ γ).symm)
    (hμ : μOrb = (Measure.pi μOrb_i).map (rightCosetQuotientTwistedCentralizerPiEquiv G θ γ).symm)
    (f : ∀ i, G i → ℂ) :
    twistedOrbitalIntegral (MulEquiv.piCongrRight θ) γ μOrb (fun g ↦ ∏ i, f i (g i)) =
      ∏ i, twistedOrbitalIntegral (θ i) (γ i) (μOrb_i i) (f i) := by
  let e := rightCosetQuotientTwistedCentralizerPiEquiv G θ γ; let θπ := MulEquiv.piCongrRight θ
  let eM : RightCosetQuotient (twistedCentralizer θπ γ) ≃ᵐ
      ∀ i, RightCosetQuotient (twistedCentralizer (θ i) (γ i)) := ⟨e, he, he_symm⟩
  have hval (q : ∀ i, RightCosetQuotient (twistedCentralizer (θ i) (γ i))) (i : ι) :
      twistedConjOrbEval θπ γ (e.symm q) i = twistedConjOrbEval (θ i) (γ i) (q i) := by
    rw [show e.symm q = Quotient.mk _ (fun j ↦ Quotient.out (q j)) from rfl, twistedConjOrbEval_mk]
    change (Quotient.out (q i))⁻¹ * γ i * θ i (Quotient.out (q i)) = _
    rw [← twistedConjOrbEval_mk (θ i) (γ i), Quotient.out_eq]
  rw [twistedOrbitalIntegral_def, hμ]
  change ∫ q, (∏ i, f i (twistedConjOrbEval θπ γ q i)) ∂Measure.map eM.symm _ = _
  rw [integral_map_equiv eM.symm]; simp_rw [show ∀ q, (∏ i, f i (twistedConjOrbEval θπ γ
    (eM.symm q) i)) = ∏ i, f i (twistedConjOrbEval (θ i) (γ i) (q i)) from fun q ↦
    Finset.prod_congr rfl fun i _ ↦ congrArg (f i) (hval q i)]
  exact integral_fintype_prod_eq_prod (fun i q ↦ f i (twistedConjOrbEval (θ i) (γ i) q))

/-! ### 5. Parabolic and Supercuspidal Killing of Twisted Orbital Integrals -/
section ParabolicCommutator
variable {G : Type*} [Group G] {N P : Subgroup G} (θ : G ≃* G) (δ : G) (hδ : δ ∈ P)
  (hN : IsThetaStableSubgroup θ N) (hNP : ∀ p ∈ P, ∀ n ∈ N, p * n * p⁻¹ ∈ N)
/-- Twisted commutator $n \mapsto n^{-1} \delta \theta(n) \delta^{-1}$ on $N$ for $\delta \in P$. -/
def twistedUnipotentCommutator (n : N) : N := ⟨(n : G)⁻¹ * δ * θ (n : G) * δ⁻¹,
  by simpa only [mul_assoc] using N.mul_mem (N.inv_mem n.2) (hNP δ hδ _ (hN.apply_mem n.2))⟩

/-- Coercion formula for `AutomorphicForm.twistedUnipotentCommutator`. -/
@[simp] theorem coe_twistedUnipotentCommutator (n : N) :
    (twistedUnipotentCommutator θ δ hδ hN hNP n : G) = (n : G)⁻¹ * δ * θ (n : G) * δ⁻¹ := by rfl

/-- Parabolic unipotent vanishing of `AutomorphicForm.twistedOrbitalIntegral`. -/
theorem twistedOrbitalIntegral_eq_zero_of_unipotent_vanishing {B : Type*} [MeasurableSpace N]
    (μN : Measure N) [MeasurableSpace B] (μBase : Measure B) (sBase : B → G)
    [MeasurableSpace (RightCosetQuotient (twistedCentralizer θ δ))]
    (μOrb : Measure (RightCosetQuotient (twistedCentralizer θ δ)))
    (hκ_meas : Measurable (twistedUnipotentCommutator θ δ hδ hN hNP)) (c : ℝ≥0∞)
    (hκ_map : Measure.map (twistedUnipotentCommutator θ δ hδ hN hNP) μN = c • μN)
    {f : G → ℂ} (hf_unip : ∀ x y : G, ∫ n : N, f (x * (n : G) * y) ∂μN = 0)
    (hf_meas : ∀ x y : G, AEStronglyMeasurable (fun n : N ↦ f (x * (n : G) * y)) μN)
    (h_disint : ∫ q, f (twistedConjOrbEval θ δ q) ∂μOrb =
      ∫ b : B, ∫ n : N, f (((n : G) * sBase b)⁻¹ * δ * θ ((n : G) * sBase b)) ∂μN ∂μBase) :
    twistedOrbitalIntegral θ δ μOrb f = 0 := by
  let κ := twistedUnipotentCommutator θ δ hδ hN hNP; rw [twistedOrbitalIntegral_def, h_disint]
  have hinner (b : B) :
      ∫ n : N, f (((n : G) * sBase b)⁻¹ * δ * θ ((n : G) * sBase b)) ∂μN = 0 := by
    have heq : (fun n : N ↦ f (((n : G) * sBase b)⁻¹ * δ * θ ((n : G) * sBase b))) = fun n : N ↦
        f ((sBase b)⁻¹ * (κ n : G) * (δ * θ (sBase b))) := funext fun n ↦ congrArg f (by
      rw [coe_twistedUnipotentCommutator, mul_inv_rev, map_mul]; simp [mul_assoc])
    have hmap := integral_map hκ_meas.aemeasurable
      (hκ_map ▸ (hf_meas (sBase b)⁻¹ (δ * θ (sBase b))).smul_measure c)
    rw [heq, ← hmap, hκ_map, integral_smul_measure, hf_unip, smul_zero]
  simp_rw [hinner, integral_zero]
end ParabolicCommutator
/-- Conjugation by elements of $P$ preserves `Representation.unipotentRad P π`. -/
theorem conj_mem_unipotentRad {G M : Type*} [Group G] [Group M] (P : Subgroup G) (π : P →* M)
    {p n : G} (hp : p ∈ P) (hn : n ∈ Representation.unipotentRad P π) :
    p * n * p⁻¹ ∈ Representation.unipotentRad P π := by
  rw [Representation.mem_unipotentRad_iff] at hn ⊢
  refine ⟨P.mul_mem (P.mul_mem hp hn.1) (P.inv_mem hp), ?_⟩
  rw [show (⟨p * n * p⁻¹, _⟩ : P) = ⟨p, hp⟩ * ⟨n, hn.1⟩ * ⟨p, hp⟩⁻¹ from Subtype.ext rfl,
    map_mul, map_mul, map_inv, hn.2, mul_one, mul_inv_cancel]

private lemma continuous_matrixCoeff_of_isSmooth' {G V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    (hρ : ρ.IsSmooth) (φ : Module.Dual ℂ V) (x : V) : Continuous (fun g : G ↦ φ (ρ g x)) := by
  rw [continuous_iff_continuousAt]; intro g; obtain ⟨K, hK⟩ := Representation.isSmooth_iff.mp hρ x
  refine tendsto_const_nhds.congr' (Filter.eventually_of_mem (((Homeomorph.mulLeft g).isOpenMap
    _ K.isOpen).mem_nhds ⟨1, K.one_mem, mul_one g⟩) ?_)
  rintro _ ⟨k, hk, rfl⟩; simp only [Homeomorph.coe_mulLeft, map_mul, mul_apply_eq_comp, hK k hk]

/-- Supercuspidal matrix-coefficient vanishing for twisted orbital integrals along $(P, \pi)$. -/
theorem twistedOrbitalIntegral_matrixCoeff_eq_zero_of_supercuspidal {G M V B : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [Group M] {P : Subgroup G} {π : P →* M}
    [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V} (hρ : ρ.IsSmooth)
    (hsc : ρ.IsSupercuspidalAlong P π) (θ : G ≃* G) (δ : G) (hδ : δ ∈ P)
    (hN : IsThetaStableSubgroup θ (Representation.unipotentRad P π))
    [CompactSpace (Representation.unipotentRad P π)]
    [MeasurableSpace (Representation.unipotentRad P π)]
    [BorelSpace (Representation.unipotentRad P π)] (μN : Measure (Representation.unipotentRad P π))
    [IsFiniteMeasure μN] [μN.IsMulRightInvariant] [MeasurableSpace B] (μBase : Measure B)
    (sBase : B → G) [MeasurableSpace (RightCosetQuotient (twistedCentralizer θ δ))]
    (μOrb : Measure (RightCosetQuotient (twistedCentralizer θ δ)))
    (hκ_meas : Measurable (twistedUnipotentCommutator θ δ hδ hN
      (fun _ hp _ hn ↦ conj_mem_unipotentRad P π hp hn))) (c : ℝ≥0∞)
    (hκ_map : Measure.map (twistedUnipotentCommutator θ δ hδ hN
      (fun _ hp _ hn ↦ conj_mem_unipotentRad P π hp hn)) μN = c • μN) (v : V)
    (φ : ρ.dual.smoothSubmodule)
    (h_disint : ∫ q, (φ : Module.Dual ℂ V) (ρ (twistedConjOrbEval θ δ q) v) ∂μOrb =
      ∫ b : B, ∫ n : Representation.unipotentRad P π, (φ : Module.Dual ℂ V)
        (ρ (((n : G) * sBase b)⁻¹ * δ * θ ((n : G) * sBase b)) v) ∂μN ∂μBase) :
    twistedOrbitalIntegral θ δ μOrb (fun g ↦ (φ : Module.Dual ℂ V) (ρ g v)) = 0 :=
  twistedOrbitalIntegral_eq_zero_of_unipotent_vanishing θ δ hδ hN
    (fun _ hp _ hn ↦ conj_mem_unipotentRad P π hp hn) μN μBase sBase μOrb hκ_meas c hκ_map
    (fun x y ↦ (integral_unipotent_matrixCoeff_eq_zero hρ hsc v φ x y).choose_spec
      (Representation.unipotentRad P π) le_rfl (fun u _ ↦ u.2) μN)
    (fun _ _ ↦ ((continuous_matrixCoeff_of_isSmooth' hρ (φ : Module.Dual ℂ V) v).comp
      ((continuous_const.mul continuous_subtype_val).mul continuous_const)).aestronglyMeasurable)
    h_disint

/-- Product-disintegrated version of
`AutomorphicForm.twistedOrbitalIntegral_eq_zero_of_unipotent_vanishing`: when the orbital
quotient factors measurably as $N \times B \simeq G_{\delta,\theta} \backslash G$ via
$(n, b) \mapsto G_{\delta,\theta} n\, s_{\mathrm{base}}(b)$ with pushforward product measure,
unipotent integral vanishing implies vanishing of `twistedOrbitalIntegral`. -/
theorem twistedOrbitalIntegral_eq_zero_of_free_unipotent_product {G : Type*} [Group G]
    {B : Type*} {Nsub Psub : Subgroup G} (θ : G ≃* G) (δ : G) (hδ : δ ∈ Psub)
    (hN : IsThetaStableSubgroup θ Nsub)
    (hNP : ∀ p ∈ Psub, ∀ n ∈ Nsub, p * n * p⁻¹ ∈ Nsub)
    [MeasurableSpace Nsub] (μN : Measure Nsub) [SFinite μN]
    [MeasurableSpace B] (μBase : Measure B) [SFinite μBase] (sBase : B → G)
    [MeasurableSpace (RightCosetQuotient (twistedCentralizer θ δ))]
    (μOrb : Measure (RightCosetQuotient (twistedCentralizer θ δ)))
    (e : Nsub × B ≃ᵐ RightCosetQuotient (twistedCentralizer θ δ))
    (he : ∀ (n : Nsub) (b : B),
      e (n, b) = Quotient.mk (QuotientGroup.rightRel (twistedCentralizer θ δ)) ((n : G) * sBase b))
    (hμ : μOrb = (μN.prod μBase).map e)
    (hκ_meas : Measurable (twistedUnipotentCommutator θ δ hδ hN hNP)) (c : ℝ≥0∞)
    (hκ_map : Measure.map (twistedUnipotentCommutator θ δ hδ hN hNP) μN = c • μN)
    {f : G → ℂ} (hf_unip : ∀ x y : G, ∫ n : Nsub, f (x * (n : G) * y) ∂μN = 0)
    (hf_meas : ∀ x y : G, AEStronglyMeasurable (fun n : Nsub ↦ f (x * (n : G) * y)) μN)
    (hf_int : Integrable (fun q ↦ f (twistedConjOrbEval θ δ q)) μOrb) :
    twistedOrbitalIntegral θ δ μOrb f = 0 := by
  have hf_prod : Integrable (fun p : Nsub × B ↦
      f (twistedConjOrbEval θ δ (e p))) (μN.prod μBase) := by
    change Integrable ((fun q ↦ f (twistedConjOrbEval θ δ q)) ∘ e) (μN.prod μBase)
    exact (integrable_map_measure (hμ ▸ hf_int).aestronglyMeasurable
      e.measurable.aemeasurable).mp (hμ ▸ hf_int)
  have h_disint : ∫ q, f (twistedConjOrbEval θ δ q) ∂μOrb =
      ∫ b : B, ∫ n : Nsub, f (((n : G) * sBase b)⁻¹ * δ * θ ((n : G) * sBase b)) ∂μN ∂μBase := by
    rw [hμ, integral_map_equiv e]
    have hfun (p : Nsub × B) : f (twistedConjOrbEval θ δ (e p)) =
        f (((p.1 : G) * sBase p.2)⁻¹ * δ * θ ((p.1 : G) * sBase p.2)) := by
      rw [he p.1 p.2, twistedConjOrbEval_mk]
    have hf_prod' : Integrable (fun p : Nsub × B ↦
        f (((p.1 : G) * sBase p.2)⁻¹ * δ * θ ((p.1 : G) * sBase p.2))) (μN.prod μBase) :=
      hf_prod.congr (Filter.Eventually.of_forall hfun)
    simp_rw [hfun]
    exact integral_prod_symm _ hf_prod'
  exact twistedOrbitalIntegral_eq_zero_of_unipotent_vanishing θ δ hδ hN hNP μN μBase sBase μOrb
    hκ_meas c hκ_map hf_unip hf_meas h_disint

/-- Non-compact unipotent exhaustion version of
`AutomorphicForm.twistedOrbitalIntegral_matrixCoeff_eq_zero_of_supercuspidal` (covering $p$-adic
unipotent radicals $N(F_v)$): without assuming `CompactSpace (unipotentRad P π)`, if every
orbit slice is supported inside a compact subgroup $U \le N$, the twisted orbital integral of
a supercuspidal matrix coefficient vanishes. -/
theorem twistedOrbitalIntegral_matrixCoeff_eq_zero_of_supercuspidal_exhaustion
    {G M V B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [Group M] {P : Subgroup G} {π : P →* M}
    [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V} (hρ : ρ.IsSmooth)
    (hsc : ρ.IsSupercuspidalAlong P π) (θ : G ≃* G) (δ : G) (hδ : δ ∈ P)
    (hN : IsThetaStableSubgroup θ (Representation.unipotentRad P π))
    [MeasurableSpace (Representation.unipotentRad P π)]
    [BorelSpace (Representation.unipotentRad P π)]
    (μN : Measure (Representation.unipotentRad P π))
    [IsFiniteMeasureOnCompacts μN] [μN.IsMulRightInvariant]
    [MeasurableSpace B] (μBase : Measure B) (sBase : B → G)
    [MeasurableSpace (RightCosetQuotient (twistedCentralizer θ δ))]
    (μOrb : Measure (RightCosetQuotient (twistedCentralizer θ δ)))
    (hκ_meas : Measurable (twistedUnipotentCommutator θ δ hδ hN
      (fun _ hp _ hn ↦ conj_mem_unipotentRad P π hp hn))) (c : ℝ≥0∞)
    (hκ_map : Measure.map (twistedUnipotentCommutator θ δ hδ hN
      (fun _ hp _ hn ↦ conj_mem_unipotentRad P π hp hn)) μN = c • μN)
    (v : V) (φ : ρ.dual.smoothSubmodule)
    (h_exhaust : ∀ (s : Finset (Representation.unipotentRad P π)) (x y : G),
      ∃ (U : Subgroup G), U ≤ Representation.unipotentRad P π ∧ (∀ u ∈ s, (u : G) ∈ U) ∧
        CompactSpace U ∧
        ∀ n : Representation.unipotentRad P π, (n : G) ∉ U →
          (φ : Module.Dual ℂ V) (ρ (x * (n : G) * y) v) = 0)
    (h_disint : ∫ q, (φ : Module.Dual ℂ V) (ρ (twistedConjOrbEval θ δ q) v) ∂μOrb =
      ∫ b : B, ∫ n : Representation.unipotentRad P π, (φ : Module.Dual ℂ V)
        (ρ (((n : G) * sBase b)⁻¹ * δ * θ ((n : G) * sBase b)) v) ∂μN ∂μBase) :
    twistedOrbitalIntegral θ δ μOrb (fun g ↦ (φ : Module.Dual ℂ V) (ρ g v)) = 0 := by
  have hf_unip : ∀ x y : G, ∫ n : Representation.unipotentRad P π,
      (φ : Module.Dual ℂ V) (ρ (x * (n : G) * y) v) ∂μN = 0 := by
    intro x y
    obtain ⟨s, hs⟩ := integral_unipotent_matrixCoeff_eq_zero hρ hsc v φ x y
    obtain ⟨U, hU, hUs, hcompU, hsupp⟩ := h_exhaust s x y
    let _ : CompactSpace U := hcompU
    let _ : MeasurableSpace U := borel U
    let _ : BorelSpace U := ⟨rfl⟩
    let ι : U → Representation.unipotentRad P π := fun u ↦ ⟨u.1, hU u.2⟩
    have hι_cont : Continuous ι := continuous_subtype_val.subtype_mk _
    have hι_inj : Function.Injective ι :=
      fun _ _ h ↦ Subtype.ext (congrArg (fun z : Representation.unipotentRad P π ↦ (z : G)) h)
    have hEmb : MeasurableEmbedding ι := (hι_cont.isClosedEmbedding hι_inj).measurableEmbedding
    let μU : Measure U := μN.comap ι
    have hfinU : IsFiniteMeasure μU := ⟨by
      rw [hEmb.comap_apply, Set.image_univ, ← Set.image_univ]
      exact (isCompact_univ.image hι_cont).measure_lt_top⟩
    have hinvU : μU.IsMulRightInvariant := ⟨fun u₀ ↦ by
      ext A hA
      have hm : Continuous (fun x : U ↦ x * u₀) := continuous_id.mul continuous_const
      rw [Measure.map_apply hm.measurable hA, hEmb.comap_apply, hEmb.comap_apply]
      have hpre : ι '' ((· * u₀) ⁻¹' A) = (· * ι u₀) ⁻¹' (ι '' A) := by
        ext n
        simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact ⟨a * u₀, ha, rfl⟩
        · rintro ⟨a, haA, hna⟩
          have hnU : (n : G) ∈ U := by
            have hmul : (a : G) = (n : G) * (u₀ : G) :=
              congrArg (fun z : Representation.unipotentRad P π ↦ (z : G)) hna
            have heq : (n : G) = (a : G) * (u₀ : G)⁻¹ := eq_mul_inv_of_mul_eq hmul.symm
            rw [heq]
            exact U.mul_mem a.2 (U.inv_mem u₀.2)
          refine ⟨⟨(n : G), hnU⟩, ?_, Subtype.ext rfl⟩
          have hmul : (⟨(n : G), hnU⟩ : U) * u₀ = a := Subtype.ext <|
            (congrArg (fun z : Representation.unipotentRad P π ↦ (z : G)) hna).symm
          rwa [hmul]
      rw [hpre, measure_preimage_mul_right]⟩
    let F : Representation.unipotentRad P π → ℂ :=
      fun n ↦ (φ : Module.Dual ℂ V) (ρ (x * (n : G) * y) v)
    have hind : (Set.range ι).indicator F = F := by
      refine Set.indicator_eq_self.mpr fun n hn ↦ ?_
      by_contra hnot
      exact hn (hsupp n fun hnU ↦ hnot ⟨⟨(n : G), hnU⟩, Subtype.ext rfl⟩)
    rw [show (fun n : Representation.unipotentRad P π ↦
        (φ : Module.Dual ℂ V) (ρ (x * (n : G) * y) v)) = F from rfl,
      ← hind, integral_indicator hEmb.measurableSet_range, ← hEmb.map_comap μN,
      hEmb.integral_map F]
    exact hs U hU hUs μU
  exact twistedOrbitalIntegral_eq_zero_of_unipotent_vanishing θ δ hδ hN
    (fun _ hp _ hn ↦ conj_mem_unipotentRad P π hp hn) μN μBase sBase μOrb hκ_meas c hκ_map
    hf_unip (fun _ _ ↦ ((continuous_matrixCoeff_of_isSmooth' hρ (φ : Module.Dual ℂ V) v).comp
      ((continuous_const.mul continuous_subtype_val).mul continuous_const)).aestronglyMeasurable)
    h_disint

section TraceIntegrabilityAndCentralTrace

/-- Continuity of an individual orbital kernel $K_{f,\theta,o}$ on any compact set $K \subseteq G$
when $\Gamma$ is discrete, $\theta$ is continuous, and $f$ is continuous with compact support. -/
theorem continuousOn_twistedOrbitalKernel_of_compact {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G] (Γ : Subgroup G) [DiscreteTopology Γ]
    (θc : TauCeti.ContinuousAut G) (hΓ : IsThetaStableSubgroup (θc : G ≃* G) Γ)
    (o : TwistedConjClasses hΓ.restrictMulEquiv) {f : G → ℂ} (hf_cont : Continuous f)
    (hf_supp : HasCompactSupport f) {K : Set G} (hK : IsCompact K) :
    ContinuousOn (twistedOrbitalKernel Γ hΓ o f) K := by
  classical
  let θ : G ≃* G := θc; let qΓ := Quotient.mk (twistedConjSetoid hΓ.restrictMulEquiv)
  have hfin := finite_twistedKernelSupport_compact Γ θc hK hK hf_supp.isCompact
  let Fo : Finset {γ : Γ // qΓ γ = o} := hfin.toFinset.subtype (fun γ ↦ qΓ γ = o)
  have hcont : Continuous (fun x : G ↦ ∑ γ ∈ Fo, f (x⁻¹ * (γ.1 : G) * θ x)) :=
    continuous_finsetSum Fo fun _ _ ↦ hf_cont.comp ((continuous_inv.mul continuous_const).mul
      θc.continuous)
  refine hcont.continuousOn.congr fun x hx ↦ ?_; rw [twistedOrbitalKernel_def]
  exact tsum_eq_sum fun γ hγ ↦ Function.notMem_support.mp fun hne ↦ hγ (Finset.mem_subtype.mpr
    (hfin.mem_toFinset.mpr ⟨x, hx, x, hx, subset_tsupport f (Function.mem_support.mpr hne)⟩))

/-- Uniform finite-class decomposition of $K_{f,\theta,\omega}(x, x)$ on compact subsets for
compact central $A \le Z(G)$. -/
theorem twistedCentralKernel_eq_sum_finset_classes_of_compact {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G] (Γ A : Subgroup G)
    [DiscreteTopology Γ] (hA : A ≤ Subgroup.center G) [CompactSpace A] [MeasurableSpace A]
    (μA : Measure A) (ω : A →* ℂˣ) (θc : TauCeti.ContinuousAut G)
    (hΓ : IsThetaStableSubgroup (θc : G ≃* G) Γ) {f : G → ℂ} (hf_supp : HasCompactSupport f)
    {K : Set G} (hK : IsCompact K) :
    ∃ S : Finset (TwistedConjClasses hΓ.restrictMulEquiv), ∀ x ∈ K,
      twistedCentralKernel Γ A μA ω (θc : G ≃* G) f x x =
        ∑ o ∈ S, twistedOrbitalKernel Γ hΓ o (centralCharAvg A μA ω f) x := by
  obtain ⟨S, hS⟩ := twistedAutomorphicKernelDiag_eq_sum_finset_classes_of_compact Γ θc hΓ
    (hasCompactSupport_centralCharAvg_of_compact A μA ω hf_supp) hK
  exact ⟨S, fun x hx ↦ (twistedCentralKernel_eq_twistedAutomorphicKernel Γ A hA μA ω
    (θc : G ≃* G) f x x).trans (by rw [← twistedAutomorphicKernelDiag_def]; exact hS x hx)⟩

/-- **Cocompact Central-Character Twisted Trace Formula**: for discrete cocompact $\theta$-stable
$\Gamma \le G$ and compact central subgroup $A \le Z(G)$, the quotient trace of
$K_{f,\theta,\omega}(x, x)$ expands as a finite sum over $\theta|_\Gamma$-classes of centralizer
covolumes times twisted orbital integrals of
$f_\omega = \mathrm{centralCharAvg}\,A\,\mu_A\,\omega\,f$. -/
theorem cocompact_twistedCentralKernelTrace_eq_sum {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (Γ A : Subgroup G) [DiscreteTopology Γ] [CompactSpace (G ⧸ Γ)]
    (hA : A ≤ Subgroup.center G) [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    (μG : Measure G) [μG.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μG]
    (μA : Measure A) [IsFiniteMeasure μA] (ω : A →* ℂˣ)
    (hω_cont : Continuous (fun a : A ↦ (ω a : ℂ)))
    (θc : TauCeti.ContinuousAut G) (hΓ : IsThetaStableSubgroup (θc : G ≃* G) Γ)
    (rep : TwistedConjClasses hΓ.restrictMulEquiv → Γ)
    (hrep : ∀ o, Quotient.mk (twistedConjSetoid hΓ.restrictMulEquiv) (rep o) = o)
    (μH : ∀ o, Measure (twistedCentralizer (θc : G ≃* G) (rep o : G)))
    (hμH_inv : ∀ o, (μH o).IsMulLeftInvariant) (hμH_sf : ∀ o, SFinite (μH o))
    (μOrb : ∀ o, Measure (RightCosetQuotient (twistedCentralizer (θc : G ≃* G) (rep o : G))))
    (hμOrb_sf : ∀ o, SFinite (μOrb o))
    (sOrb : ∀ o, RightCosetQuotient (twistedCentralizer (θc : G ≃* G) (rep o : G)) → G)
    (hW : ∀ o, IsTwistedWeilQuotientMeasure (twistedCentralizer (θc : G ≃* G) (rep o : G))
      μG (μH o) (μOrb o) (sOrb o))
    (EH : ∀ o, Set (twistedCentralizer (θc : G ≃* G) (rep o : G)))
    (hEH : ∀ o, IsFundamentalDomain (Γ.comap (twistedCentralizer (θc : G ≃* G)
      (rep o : G)).subtype) (EH o) (μH o))
    (hEH_fin : ∀ o, (μH o) (EH o) ≠ ⊤)
    {f : G → ℂ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (hf_int : ∀ o, Integrable (fun q ↦
      centralCharAvg A μA ω f (twistedConjOrbEval (θc : G ≃* G) (rep o : G) q)) (μOrb o)) :
    ∃ S : Finset (TwistedConjClasses hΓ.restrictMulEquiv),
      ∫ q : RightCosetQuotient Γ,
        twistedCentralKernel Γ A μA ω (θc : G ≃* G) f (borelRightCosetSection Γ q)
          (borelRightCosetSection Γ q) ∂rightCosetMeasure Γ μG =
        ∑ o ∈ S, ((μH o).real (EH o) : ℂ) *
          twistedOrbitalIntegral (θc : G ≃* G) (rep o : G) (μOrb o)
            (centralCharAvg A μA ω f) := by
  let fω := centralCharAvg A μA ω f
  have hfω_cont : Continuous fω := continuous_centralCharAvg_of_compact A μA ω hω_cont hf_cont
  have hfω_supp : HasCompactSupport fω := hasCompactSupport_centralCharAvg_of_compact A μA ω hf_supp
  obtain ⟨E, hE_meas, hE_comp, hE_uniq⟩ := exists_strict_compact_fundamentalDomain_noncomm Γ
  have hE_fd : IsFundamentalDomain Γ E μG :=
    IsFundamentalDomain.mk' hE_meas.nullMeasurableSet hE_uniq
  obtain ⟨S, hS⟩ :=
    twistedAutomorphicKernelDiag_eq_sum_finset_classes_of_compact Γ θc hΓ hfω_supp hE_comp
  refine ⟨S, ?_⟩
  have h_eq_diag : (fun q : RightCosetQuotient Γ ↦
      twistedCentralKernel Γ A μA ω (θc : G ≃* G) f (borelRightCosetSection Γ q)
        (borelRightCosetSection Γ q)) = fun q ↦
      twistedAutomorphicKernelDiag Γ (θc : G ≃* G) fω (borelRightCosetSection Γ q) :=
    funext fun q ↦ (twistedCentralKernel_eq_twistedAutomorphicKernel Γ A hA μA ω (θc : G ≃* G) f
      (borelRightCosetSection Γ q) (borelRightCosetSection Γ q)).trans
      (twistedAutomorphicKernelDiag_def Γ (θc : G ≃* G) fω (borelRightCosetSection Γ q)).symm
  have _ : SMulInvariantMeasure Γ G μG := ⟨fun γ _ _ ↦ measure_preimage_mul μG (γ : G) _⟩
  have h_fd_int := integral_rightCosetMeasure_eq_setIntegral_fundamentalDomain Γ μG hE_fd
    (continuous_twistedAutomorphicKernelDiag Γ θc hfω_cont hfω_supp).stronglyMeasurable
    (isLeftSubgroupInvariant_twistedAutomorphicKernelDiag Γ (θc : G ≃* G)
      ((isThetaStableSubgroup_iff (θc : G ≃* G) Γ).mp hΓ) fω)
  rw [h_eq_diag]
  refine h_fd_int.trans ?_
  rw [setIntegral_congr_fun hE_meas fun x hx ↦ hS x (subset_closure hx),
    integral_finsetSum S fun o _ ↦ ((continuousOn_twistedOrbitalKernel_of_compact Γ θc hΓ o
      hfω_cont hfω_supp hE_comp).integrableOn_compact hE_comp).mono_set subset_closure]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  have _ := hμH_inv o; have _ := hμH_sf o; have _ := hμOrb_sf o
  exact integral_twistedOrbitalKernel_eq_vol_mul_orbitalIntegral Γ hΓ o (rep o) (hrep o) μG
    (μH o) (measurable_quotient_mk' (s := QuotientGroup.rightRel _)) (μOrb o) (sOrb o) (hW o)
    hE_fd (hEH o) (hEH_fin o) fω (hf_int o)

/-- Non-cocompact diagonal kernel integrability on a fundamental domain $E_\Gamma$ from a
measurable integrable cusp envelope $\Phi$ on $E_\Gamma \setminus K_{\mathrm{dom}}$ (no
Arthur truncation or cocompactness required). -/
theorem integrableOn_twistedAutomorphicKernelDiag_of_cusp_envelope {G : Type*} [Group G]
    [MeasurableSpace G] (Γ : Subgroup G) (θ : G ≃* G) (μG : Measure G)
    {EΓ K_dom : Set G} (hEΓ : NullMeasurableSet EΓ μG) (hK_meas : MeasurableSet K_dom)
    {f : G → ℂ} (hf_int_dom : IntegrableOn (twistedAutomorphicKernelDiag Γ θ f) (EΓ ∩ K_dom) μG)
    (h_sm_cusp : AEStronglyMeasurable (twistedAutomorphicKernelDiag Γ θ f)
      (μG.restrict (EΓ \ K_dom)))
    {Φ : G → ℝ} (hΦ_int : IntegrableOn Φ (EΓ \ K_dom) μG)
    (h_bound : ∀ x ∈ EΓ \ K_dom, ‖twistedAutomorphicKernelDiag Γ θ f x‖ ≤ Φ x) :
    IntegrableOn (twistedAutomorphicKernelDiag Γ θ f) EΓ μG := by
  obtain ⟨S', hS'_sub, hS'_meas, hS'_ae⟩ :=
    (hEΓ.diff hK_meas.nullMeasurableSet).exists_measurable_subset_ae_eq
  have hΦ_S' : IntegrableOn Φ S' μG := hΦ_int.mono_set hS'_sub
  have hsm_S' : AEStronglyMeasurable (twistedAutomorphicKernelDiag Γ θ f) (μG.restrict S') :=
    (Measure.restrict_congr_set hS'_ae).symm ▸ h_sm_cusp
  have hf_S' : IntegrableOn (twistedAutomorphicKernelDiag Γ θ f) S' μG := by
    refine hΦ_S'.mono' hsm_S' ?_
    filter_upwards [ae_restrict_mem hS'_meas] with x hx
    exact h_bound x (hS'_sub hx)
  have hf_cusp : IntegrableOn (twistedAutomorphicKernelDiag Γ θ f) (EΓ \ K_dom) μG := by
    rw [IntegrableOn, ← Measure.restrict_congr_set hS'_ae]
    exact hf_S'
  exact (hf_int_dom.union hf_cusp).mono_set fun x hx ↦ by
    by_cases hK : x ∈ K_dom
    · exact Or.inl ⟨hx, hK⟩
    · exact Or.inr ⟨hx, hK⟩

/-- Non-cocompact diagonal kernel integrability and cusp isolation from exact vanishing of
$K_{f,\theta}(x, x)$ on $E_\Gamma \setminus K_{\mathrm{dom}}$. -/
theorem integrableOn_twistedAutomorphicKernelDiag_of_cusp_vanishing {G : Type*} [Group G]
    [MeasurableSpace G] (Γ : Subgroup G) (θ : G ≃* G) (μG : Measure G)
    {EΓ K_dom : Set G} (hEΓ : NullMeasurableSet EΓ μG) (hK_meas : MeasurableSet K_dom)
    {f : G → ℂ} (hf_int_dom : IntegrableOn (twistedAutomorphicKernelDiag Γ θ f) (EΓ ∩ K_dom) μG)
    (h_vanish : ∀ x ∈ EΓ \ K_dom, twistedAutomorphicKernelDiag Γ θ f x = 0) :
    IntegrableOn (twistedAutomorphicKernelDiag Γ θ f) EΓ μG ∧
      ∫ x in EΓ, twistedAutomorphicKernelDiag Γ θ f x ∂μG =
        ∫ x in (EΓ ∩ K_dom), twistedAutomorphicKernelDiag Γ θ f x ∂μG := by
  obtain ⟨S', hS'_sub, hS'_meas, hS'_ae⟩ :=
    (hEΓ.diff hK_meas.nullMeasurableSet).exists_measurable_subset_ae_eq
  have hsm_S' : AEStronglyMeasurable (twistedAutomorphicKernelDiag Γ θ f) (μG.restrict S') :=
    (aestronglyMeasurable_zero).congr (by
      filter_upwards [ae_restrict_mem hS'_meas] with x hx
      exact (h_vanish x (hS'_sub hx)).symm)
  have hsm_cusp : AEStronglyMeasurable (twistedAutomorphicKernelDiag Γ θ f)
      (μG.restrict (EΓ \ K_dom)) := by
    rwa [← Measure.restrict_congr_set hS'_ae]
  have hint := integrableOn_twistedAutomorphicKernelDiag_of_cusp_envelope Γ θ μG hEΓ hK_meas
    hf_int_dom hsm_cusp (integrableOn_zero) fun x hx ↦ by rw [h_vanish x hx, norm_zero]
  refine ⟨hint, setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hEΓ Set.inter_subset_left
    (Filter.Eventually.of_forall fun x hx ↦ h_vanish x ⟨hx.1, fun hk ↦ hx.2 ⟨hx.1, hk⟩⟩)⟩

/-- **Non-Cocompact Compact-Domain Twisted Geometric Trace Expansion**: without assuming
`[CompactSpace (G ⧸ Γ)]`, if $E_\Gamma$ is a fundamental domain for discrete $\theta$-stable
$\Gamma \le G$, $K_{\mathrm{dom}} \subseteq G$ is compact, and every summand
$f(x^{-1}\gamma\theta(x))$ vanishes for $x \in E_\Gamma \setminus K_{\mathrm{dom}}$, then the
twisted geometric trace equals a finite sum of centralizer covolumes times twisted orbital
integrals. -/
theorem twistedGeometricTrace_eq_sum_of_compactSupportOnDomain {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) [DiscreteTopology Γ] (μG : Measure G) [μG.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts μG] (θc : TauCeti.ContinuousAut G)
    (hΓ : IsThetaStableSubgroup (θc : G ≃* G) Γ)
    (rep : TwistedConjClasses hΓ.restrictMulEquiv → Γ)
    (hrep : ∀ o, Quotient.mk (twistedConjSetoid hΓ.restrictMulEquiv) (rep o) = o)
    (μH : ∀ o, Measure (twistedCentralizer (θc : G ≃* G) (rep o : G)))
    (hμH_inv : ∀ o, (μH o).IsMulLeftInvariant) (hμH_sf : ∀ o, SFinite (μH o))
    (μOrb : ∀ o, Measure (RightCosetQuotient (twistedCentralizer (θc : G ≃* G) (rep o : G))))
    (hμOrb_sf : ∀ o, SFinite (μOrb o))
    (sOrb : ∀ o, RightCosetQuotient (twistedCentralizer (θc : G ≃* G) (rep o : G)) → G)
    (hW : ∀ o, IsTwistedWeilQuotientMeasure (twistedCentralizer (θc : G ≃* G) (rep o : G))
      μG (μH o) (μOrb o) (sOrb o))
    (EH : ∀ o, Set (twistedCentralizer (θc : G ≃* G) (rep o : G)))
    (hEH : ∀ o, IsFundamentalDomain (Γ.comap (twistedCentralizer (θc : G ≃* G)
      (rep o : G)).subtype) (EH o) (μH o))
    (hEH_fin : ∀ o, (μH o) (EH o) ≠ ⊤)
    {EΓ K_dom : Set G} (hEΓ : IsFundamentalDomain Γ EΓ μG) (hK_comp : IsCompact K_dom)
    {f : G → ℂ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (hf_int : ∀ o, Integrable (fun q ↦ f (twistedConjOrbEval (θc : G ≃* G) (rep o : G) q))
      (μOrb o))
    (h_cusp_term : ∀ x ∈ EΓ \ K_dom, ∀ γ : Γ, f (x⁻¹ * (γ : G) * (θc : G ≃* G) x) = 0) :
    ∃ S : Finset (TwistedConjClasses hΓ.restrictMulEquiv),
      ∫ q : RightCosetQuotient Γ, twistedAutomorphicKernelDiag Γ (θc : G ≃* G) f
        (borelRightCosetSection Γ q) ∂rightCosetMeasure Γ μG =
        ∑ o ∈ S, ((μH o).real (EH o) : ℂ) *
          twistedOrbitalIntegral (θc : G ≃* G) (rep o : G) (μOrb o) f := by
  obtain ⟨S, hS⟩ :=
    twistedAutomorphicKernelDiag_eq_sum_finset_classes_of_compact Γ θc hΓ hf_supp hK_comp
  refine ⟨S, ?_⟩
  have hK_meas : MeasurableSet K_dom := hK_comp.isClosed.measurableSet
  have h_orb_zero : ∀ o (x : G), x ∈ EΓ \ K_dom → twistedOrbitalKernel Γ hΓ o f x = 0 :=
    fun o x hx ↦ by
      rw [twistedOrbitalKernel_def, show (fun γ : {γ : Γ // Quotient.mk
        (twistedConjSetoid hΓ.restrictMulEquiv) γ = o} ↦ f (x⁻¹ * (γ.1 : G) * (θc : G ≃* G) x)) =
        0 from funext fun γ ↦ h_cusp_term x hx γ.1]
      exact tsum_zero
  have h_diag_zero : ∀ x ∈ EΓ \ K_dom, twistedAutomorphicKernelDiag Γ (θc : G ≃* G) f x = 0 :=
    fun x hx ↦ by
      rw [twistedAutomorphicKernelDiag_def, twistedAutomorphicKernel_def,
        show (fun γ : Γ ↦ f (x⁻¹ * (γ : G) * (θc : G ≃* G) x)) = 0 from
          funext fun γ ↦ h_cusp_term x hx γ]
      exact tsum_zero
  have h_eq_E : ∀ x ∈ EΓ, twistedAutomorphicKernelDiag Γ (θc : G ≃* G) f x =
      ∑ o ∈ S, twistedOrbitalKernel Γ hΓ o f x := fun x hx ↦ by
    by_cases hxK : x ∈ K_dom
    · exact hS x hxK
    · rw [h_diag_zero x ⟨hx, hxK⟩]
      exact (Finset.sum_eq_zero fun o _ ↦ h_orb_zero o x ⟨hx, hxK⟩).symm
  have h_orb_int (o : TwistedConjClasses hΓ.restrictMulEquiv) :
      IntegrableOn (twistedOrbitalKernel Γ hΓ o f) EΓ μG := by
    have h_dom : IntegrableOn (twistedOrbitalKernel Γ hΓ o f) (EΓ ∩ K_dom) μG :=
      ((continuousOn_twistedOrbitalKernel_of_compact Γ θc hΓ o hf_cont hf_supp
        hK_comp).integrableOn_compact hK_comp).mono_set Set.inter_subset_right
    obtain ⟨S', hS'_sub, hS'_meas, hS'_ae⟩ :=
      (hEΓ.nullMeasurableSet.diff hK_meas.nullMeasurableSet).exists_measurable_subset_ae_eq
    have h_S' : IntegrableOn (twistedOrbitalKernel Γ hΓ o f) S' μG :=
      (integrableOn_zero).congr_fun_ae (by
        filter_upwards [ae_restrict_mem hS'_meas] with x hx
        exact (h_orb_zero o x (hS'_sub hx)).symm)
    have h_cusp : IntegrableOn (twistedOrbitalKernel Γ hΓ o f) (EΓ \ K_dom) μG := by
      rwa [IntegrableOn, ← Measure.restrict_congr_set hS'_ae]
    exact (h_dom.union h_cusp).mono_set fun x hx ↦ by
      by_cases hxK : x ∈ K_dom
      · exact Or.inl ⟨hx, hxK⟩
      · exact Or.inr ⟨hx, hxK⟩
  obtain ⟨E', hE'_sub, hE'_meas, hE'_ae⟩ :=
    hEΓ.nullMeasurableSet.exists_measurable_subset_ae_eq
  have _ : SMulInvariantMeasure Γ G μG := ⟨fun γ _ _ ↦ measure_preimage_mul μG (γ : G) _⟩
  have h_fd_int := integral_rightCosetMeasure_eq_setIntegral_fundamentalDomain Γ μG hEΓ
    (continuous_twistedAutomorphicKernelDiag Γ θc hf_cont hf_supp).stronglyMeasurable
    (isLeftSubgroupInvariant_twistedAutomorphicKernelDiag Γ (θc : G ≃* G)
      ((isThetaStableSubgroup_iff (θc : G ≃* G) Γ).mp hΓ) f)
  refine h_fd_int.trans ?_
  rw [← Measure.restrict_congr_set hE'_ae,
    setIntegral_congr_fun hE'_meas fun x hx ↦ h_eq_E x (hE'_sub hx),
    integral_finsetSum S fun o _ ↦ (h_orb_int o).mono_set hE'_sub]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [Measure.restrict_congr_set hE'_ae]
  have _ := hμH_inv o; have _ := hμH_sf o; have _ := hμOrb_sf o
  exact integral_twistedOrbitalKernel_eq_vol_mul_orbitalIntegral Γ hΓ o (rep o) (hrep o) μG
    (μH o) (measurable_quotient_mk' (s := QuotientGroup.rightRel _)) (μOrb o) (sOrb o) (hW o)
    hEΓ (hEH o) (hEH_fin o) f (hf_int o)

/-- **Quotient-to-Fundamental-Domain Integrability Bridge**: a $\Gamma$-left-invariant strongly
measurable function $F : G \to E$ is integrable on $\Gamma \backslash G$ against
`MeasureTheory.rightCosetMeasure Γ μG` if and only if it is integrable on any fundamental domain
$E_0$ for $\Gamma$. -/
theorem integrable_rightCosetMeasure_iff_integrableOn_fundamentalDomain
    {G E : Type*} [Group G] [NormedAddCommGroup E]
    [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) [DiscreteTopology Γ] (μG : Measure G)
    [SMulInvariantMeasure Γ G μG] {E₀ : Set G} (hE₀ : IsFundamentalDomain Γ E₀ μG)
    {F : G → E} (hF_meas : StronglyMeasurable F) (hF_inv : IsLeftSubgroupInvariant Γ F) :
    Integrable (fun q : RightCosetQuotient Γ ↦
      F (borelRightCosetSection Γ q)) (rightCosetMeasure Γ μG) ↔ IntegrableOn F E₀ μG := by
  let s := borelFundamentalDomain Γ
  have hs_fd : IsFundamentalDomain Γ s μG := isFundamentalDomain_borelFundamentalDomain Γ μG
  have hs_meas : MeasurableSet s := measurableSet_borelFundamentalDomain Γ
  have hmap : rightCosetMeasure Γ μG = (μG.restrict s).map (rightCosetMk Γ) :=
    rightCosetMeasure_def Γ μG
  have hcomp_meas : AEStronglyMeasurable
      (fun q : RightCosetQuotient Γ ↦ F (borelRightCosetSection Γ q))
      ((μG.restrict s).map (rightCosetMk Γ)) :=
    (hF_meas.comp_measurable (measurable_borelRightCosetSection Γ)).aestronglyMeasurable
  rw [hmap, integrable_map_measure hcomp_meas (measurable_rightCosetMk Γ).aemeasurable]
  have hae : ∀ᵐ x ∂(μG.restrict s),
      F (borelRightCosetSection Γ (rightCosetMk Γ x)) = F x := by
    filter_upwards [ae_restrict_mem hs_meas] with x hx
    rw [borelRightCosetSection_eq_of_mem Γ hx]
  have h_countable : Countable Γ := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  change IntegrableOn (fun x ↦ F (borelRightCosetSection Γ (rightCosetMk Γ x))) s μG ↔
    IntegrableOn F E₀ μG
  rw [integrableOn_congr_fun_ae hae]
  exact hs_fd.integrableOn_iff hE₀ fun γ x ↦ hF_inv (γ : G) γ.2 x

/-- **Global Diagonal-Kernel Integrability without Arthur Truncation**: under the compact-domain
cusp vanishing hypotheses of `twistedGeometricTrace_eq_sum_of_compactSupportOnDomain`, the
descended diagonal kernel $q \mapsto K_{f,\theta}(s(q), s(q))$ is `Integrable` on
$\Gamma \backslash G$ against `rightCosetMeasure Γ μG`. -/
theorem integrable_twistedAutomorphicKernelDiag_quotient_of_compactSupportOnDomain
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) [DiscreteTopology Γ] (μG : Measure G) [μG.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts μG] (θc : TauCeti.ContinuousAut G)
    (hΓ : IsThetaStableSubgroup (θc : G ≃* G) Γ)
    {EΓ K_dom : Set G} (hEΓ : IsFundamentalDomain Γ EΓ μG) (hK_comp : IsCompact K_dom)
    {f : G → ℂ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (h_cusp_term : ∀ x ∈ EΓ \ K_dom, ∀ γ : Γ, f (x⁻¹ * (γ : G) * (θc : G ≃* G) x) = 0) :
    Integrable (fun q : RightCosetQuotient Γ ↦
      twistedAutomorphicKernelDiag Γ (θc : G ≃* G) f (borelRightCosetSection Γ q))
        (rightCosetMeasure Γ μG) := by
  have h_dom : IntegrableOn (twistedAutomorphicKernelDiag Γ (θc : G ≃* G) f)
      (EΓ ∩ K_dom) μG :=
    ((continuous_twistedAutomorphicKernelDiag Γ θc hf_cont
      hf_supp).continuousOn.integrableOn_compact hK_comp).mono_set Set.inter_subset_right
  have h_vanish : ∀ x ∈ EΓ \ K_dom, twistedAutomorphicKernelDiag Γ (θc : G ≃* G) f x = 0 :=
    fun x hx ↦ by
      rw [twistedAutomorphicKernelDiag_def, twistedAutomorphicKernel_def,
        show (fun γ : Γ ↦ f (x⁻¹ * (γ : G) * (θc : G ≃* G) x)) = 0 from
          funext fun γ ↦ h_cusp_term x hx γ]
      exact tsum_zero
  have h_int_E : IntegrableOn (twistedAutomorphicKernelDiag Γ (θc : G ≃* G) f) EΓ μG :=
    (integrableOn_twistedAutomorphicKernelDiag_of_cusp_vanishing Γ (θc : G ≃* G) μG
      hEΓ.nullMeasurableSet hK_comp.isClosed.measurableSet h_dom h_vanish).1
  have _ : SMulInvariantMeasure Γ G μG := ⟨fun γ _ _ ↦ measure_preimage_mul μG (γ : G) _⟩
  exact (integrable_rightCosetMeasure_iff_integrableOn_fundamentalDomain Γ μG hEΓ
    (continuous_twistedAutomorphicKernelDiag Γ θc hf_cont hf_supp).stronglyMeasurable
    (isLeftSubgroupInvariant_twistedAutomorphicKernelDiag Γ (θc : G ≃* G)
      ((isThetaStableSubgroup_iff (θc : G ≃* G) Γ).mp hΓ) f)).mpr h_int_E

end TraceIntegrabilityAndCentralTrace

/-! ### 6. Concrete Non-Degenerate Witness -/
/-- Non-degenerate witness on `Multiplicative ℤ` ($\theta(x) = x^{-1}$, $\Gamma = 2\mathbb{Z}$). -/
theorem exists_ellipticTwistedTrace_multiplicativeInt_witness :
    let θ := MulEquiv.inv (Multiplicative ℤ)
    let Γ : Subgroup (Multiplicative ℤ) := Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))
    let f : Multiplicative ℤ → ℂ := Set.indicator {1} (fun _ ↦ (1 : ℂ))
    ∃ (hΓ : IsThetaStableSubgroup θ Γ) (o : TwistedConjClasses hΓ.restrictMulEquiv)
      (_mQ : MeasurableSpace (RightCosetQuotient (twistedCentralizer θ (1 : Multiplicative ℤ))))
      (_ : DiscreteMeasurableSpace
        (RightCosetQuotient (twistedCentralizer θ (1 : Multiplicative ℤ))))
      (μH : Measure (twistedCentralizer θ (1 : Multiplicative ℤ)))
      (_ : μH.IsMulLeftInvariant)
      (μOrb : Measure (RightCosetQuotient (twistedCentralizer θ (1 : Multiplicative ℤ))))
      (sOrb : RightCosetQuotient (twistedCentralizer θ (1 : Multiplicative ℤ)) →
        Multiplicative ℤ)
      (EΓ : Set (Multiplicative ℤ))
      (EH : Set (twistedCentralizer θ (1 : Multiplicative ℤ))),
      o = Quotient.mk (twistedConjSetoid hΓ.restrictMulEquiv) (1 : Γ) ∧
      IsFundamentalDomain Γ EΓ Measure.count ∧
      IsTwistedWeilQuotientMeasure (twistedCentralizer θ (1 : Multiplicative ℤ))
        Measure.count μH μOrb sOrb ∧
      IsFundamentalDomain (Γ.comap (twistedCentralizer θ (1 : Multiplicative ℤ)).subtype)
        EH μH ∧ μH EH ≠ ⊤ ∧
      twistedAutomorphicKernelDiag Γ θ f 1 =
        ∑' c : TwistedConjClasses hΓ.restrictMulEquiv, twistedOrbitalKernel Γ hΓ c f 1 ∧
      twistedOrbitalIntegral θ (1 : Multiplicative ℤ) μOrb f ≠ 0 ∧
      (∫ x in EΓ, twistedOrbitalKernel Γ hΓ o f x ∂(Measure.count : Measure (Multiplicative ℤ))) =
        twistedOrbitalIntegral θ (1 : Multiplicative ℤ) μOrb f := by
  intro θ Γ f; let H := twistedCentralizer θ (1 : Multiplicative ℤ)
  have hΓ : IsThetaStableSubgroup θ Γ :=
    IsThetaStableSubgroup.iff_forall_mem.mpr fun _ ↦ Subgroup.inv_mem_iff Γ
  have hH_bot : H = ⊥ := Subgroup.ext fun x ↦ by
    rw [mem_twistedCentralizer_one_iff, Subgroup.mem_bot]
    exact ⟨fun hx ↦ Multiplicative.toAdd.injective (by
      have h := congrArg Multiplicative.toAdd (show x⁻¹ = x from hx)
      rw [toAdd_inv] at h; rw [toAdd_one]; omega), fun hx ↦ by simp [hx, θ, MulEquiv.inv_apply]⟩
  have hH_sub (h : H) : h = 1 := Subtype.ext (Subgroup.mem_bot.mp (hH_bot ▸ h.2))
  let mQ : MeasurableSpace (RightCosetQuotient H) := ⊤
  have hmQ_disc : DiscreteMeasurableSpace (RightCosetQuotient H) := ⟨fun _ ↦ trivial⟩
  let qH := Quotient.mk (QuotientGroup.rightRel H); have hmk : Measurable qH := fun _ _ ↦ trivial
  let μOrb : Measure (RightCosetQuotient H) := (Measure.count : Measure (Multiplicative ℤ)).map qH
  let EΓ : Set (Multiplicative ℤ) := {x : Multiplicative ℤ | 0 ≤ x.toAdd ∧ x.toAdd < 2}
  have hq_one (g : Multiplicative ℤ) : qH g = qH 1 ↔ g = 1 := by
    rw [Quotient.eq, QuotientGroup.rightRel_apply, hH_bot, Subgroup.mem_bot, one_mul, inv_eq_one]
  have h_ind_eq : (fun q : RightCosetQuotient H ↦ f (twistedConjOrbEval θ 1 q)) =
      Set.indicator {qH 1} (fun _ ↦ (1 : ℂ)) := funext fun q ↦ Quotient.inductionOn q fun g ↦ by
    rw [twistedConjOrbEval_mk]
    have heq : g⁻¹ * 1 * θ g = 1 ↔ g = 1 := ⟨fun hg ↦ Multiplicative.toAdd.injective (by
      have h := congrArg Multiplicative.toAdd
        (show g⁻¹ * 1 * g⁻¹ = 1 from by simpa [θ, MulEquiv.inv_apply] using hg)
      simp only [mul_one, toAdd_mul, toAdd_inv, toAdd_one] at h; rw [toAdd_one]; omega),
      fun hg ↦ by simp [hg, θ, MulEquiv.inv_apply]⟩
    dsimp only [f]; by_cases hg : g = 1; · simp [hg, θ, MulEquiv.inv_apply, qH]
    · rw [Set.indicator_of_notMem (mt heq.mp hg), Set.indicator_of_notMem (mt (hq_one g).mp hg)]
  have hμ_sing : μOrb {qH 1} = 1 := by rw [Measure.map_apply hmk MeasurableSet.of_discrete,
    show qH ⁻¹' {qH 1} = ({1} : Set (Multiplicative ℤ)) from Set.ext fun g ↦ by
      simpa using hq_one g, Measure.count_singleton]
  have _ : Countable (Multiplicative ℤ) := Multiplicative.toAdd.injective.countable
  have _ : Countable (RightCosetQuotient H) := Quotient.mk_surjective.countable
  let μH : Measure H := Measure.dirac 1
  have hμH_inv : μH.IsMulLeftInvariant := ⟨fun h ↦ by rw [hH_sub h]; simp⟩
  have hs_meas : Measurable (Quotient.out : RightCosetQuotient H → _) := fun _ _ ↦ trivial
  have hW : IsTwistedWeilQuotientMeasure H (Measure.count : Measure (Multiplicative ℤ))
      μH μOrb Quotient.out := ⟨Quotient.out_eq, hs_meas, fun Ψ hΨ ↦ by
    simp_rw [show ∀ q : RightCosetQuotient H, ∫⁻ h : H, Ψ ((h : Multiplicative ℤ) *
      Quotient.out q) ∂μH = Ψ (Quotient.out q) from fun q ↦ by
        rw [show (fun h : H ↦ Ψ ((h : Multiplicative ℤ) * Quotient.out q)) = fun _ ↦
          Ψ (Quotient.out q) from funext fun h ↦ by rw [hH_sub h, Subgroup.coe_one, one_mul],
          lintegral_dirac' 1 measurable_const]]
    change ∫⁻ g, Ψ g ∂Measure.count = ∫⁻ q, (Ψ ∘ Quotient.out) q ∂(Measure.map _ _)
    rw [lintegral_map (hΨ.comp hs_meas) hmk]
    exact lintegral_congr_ae (Filter.Eventually.of_forall fun g ↦ congrArg Ψ
      (eq_of_mul_inv_eq_one (Subgroup.mem_bot.mp (hH_bot ▸ (QuotientGroup.rightRel_apply).mp
        (Quotient.exact (Quotient.out_eq _))))))⟩
  have hEΓ : IsFundamentalDomain Γ EΓ (Measure.count : Measure (Multiplicative ℤ)) :=
    IsFundamentalDomain.mk' (isOpen_discrete EΓ).measurableSet.nullMeasurableSet fun x ↦
      ⟨⟨Multiplicative.ofAdd (2 * -(x.toAdd / 2)), -(x.toAdd / 2), by simp [← ofAdd_zsmul]⟩,
        by change 0 ≤ 2 * -(x.toAdd / 2) + x.toAdd ∧ 2 * -(x.toAdd / 2) + x.toAdd < 2; omega,
        fun ⟨γ, k, hk⟩ hmem ↦ Subtype.ext (by
          have hk' : γ.toAdd = 2 * k := by
            simpa [← ofAdd_zsmul] using (congrArg Multiplicative.toAdd hk).symm
          change 0 ≤ γ.toAdd + x.toAdd ∧ γ.toAdd + x.toAdd < 2 at hmem
          change γ.toAdd = 2 * -(x.toAdd / 2); omega)⟩
  let EH : Set H := Set.univ
  have hEH_fd : IsFundamentalDomain (Γ.comap H.subtype) EH μH :=
    IsFundamentalDomain.mk' MeasurableSet.univ.nullMeasurableSet fun _ ↦
      ⟨1, trivial, fun y _ ↦ Subtype.ext (by rw [hH_sub y.1]; rfl)⟩
  have hEH_fin : μH EH ≠ ⊤ := by simp [μH, EH]
  have h_int : Integrable (fun q : RightCosetQuotient H ↦ f (twistedConjOrbEval θ 1 q)) μOrb :=
    (h_ind_eq ▸ integrable_indicator_iff MeasurableSet.of_discrete).mpr
      (integrableOn_const (by rw [hμ_sing]; exact ENNReal.one_ne_top))
  refine ⟨hΓ, Quotient.mk (twistedConjSetoid hΓ.restrictMulEquiv) 1, mQ, hmQ_disc, μH, hμH_inv,
    μOrb, Quotient.out, EΓ, EH, rfl, hEΓ, hW, hEH_fd, hEH_fin,
    twistedAutomorphicKernelDiag_eq_tsum_twistedOrbitalKernel Γ hΓ _ 1
      (summable_of_ne_finset_zero (s := {1}) fun γ hγ ↦ Set.indicator_of_notMem (fun hm ↦ hγ
        (Finset.mem_singleton.mpr (Subtype.ext (by simpa [θ, MulEquiv.inv_apply] using hm)))) _),
    by rw [twistedOrbitalIntegral_def, h_ind_eq, integral_indicator MeasurableSet.of_discrete,
      setIntegral_const, Complex.real_smul, mul_one, measureReal_def, hμ_sing]; norm_num, ?_⟩
  simpa [μH, EH,
    measureReal_def] using integral_twistedOrbitalKernel_eq_vol_mul_orbitalIntegral Γ hΓ
    (Quotient.mk (twistedConjSetoid hΓ.restrictMulEquiv) 1) (1 : Γ) rfl
    (Measure.count : Measure (Multiplicative ℤ)) μH hmk μOrb Quotient.out hW
    hEΓ hEH_fd hEH_fin _ h_int
end AutomorphicForm
