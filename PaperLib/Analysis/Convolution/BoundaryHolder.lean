module

public import PaperLib.Analysis.Convolution.HolderMollifier

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Topology.MetricSpace.Holder

/-!
# Boundary-to-Global Hölder Regularity via Radial Mollification

Interior $\delta$-shrunk subdomains, closed-ball supremum translations, and near-boundary
$(\kappa, \alpha)$-Hölder continuity (`Metric`), culminating in the Guedj–Kołodziej–Zeriahi
boundary-to-global $C^\alpha(\overline{\Omega})$ equivalence via radial convolution mollification
(`MeasureTheory`).

## Main declarations

* `Metric.shrunkDomain`, `Metric.ballSupTranslate`, `Metric.HasBoundaryHolderOnWith`,
  `IsOpen.shrunkDomain`, `Metric.closedBall_subset_of_mem_shrunkDomain`,
  `Metric.infDist_compl_eq_infDist_frontier`, `Metric.ballSupTranslate_sub_le_of_holderOnWith`,
  `Metric.hasBoundaryHolderOnWith_iff_forall_ball_le`, `Metric.hasBoundaryHolderOnWith_iff_sSup_le`,
  `HolderOnWith.closure_of_hasBoundaryHolderOnWith`.
* `MeasureTheory.exists_holderOnWith_closure_of_radialMollification_sub_le`,
  `MeasureTheory.holderOnWith_closure_tfae_of_hasBoundaryHolderOnWith`,
  `MeasureTheory.norm_sq_lt_radialMollification_normalizedRadialBump`,
  `MeasureTheory.exists_strict_submean_boundaryHolder_witness`,
  `Metric.not_hasBoundaryHolderOnWith_indicator_ball`,
  `Metric.hasBoundaryHolderOnWith_indicator_ball_iff`.
-/

public section
noncomputable section

/-! ### Section 1: Shrunk subdomains, ball-supremum translations, and near-boundary Hölder maps -/
namespace Metric
open Filter Set Topology
open scoped NNReal
section PseudoMetric
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  {Ω Ω₁ Ω₂ : Set X} {δ δ₁ δ₂ : ℝ} {κ κ₁ κ₂ α β : ℝ≥0} {u u₁ u₂ w₁ w₂ : X → ℝ}
/-- Interior $\delta$-shrunk subdomain
$\Omega_\delta = \{x \in \Omega : \Omega = X \vee \delta < \mathrm{infDist}(x, \Omega^c)\}$. -/
def shrunkDomain (Ω : Set X) (δ : ℝ) : Set X := {x ∈ Ω | Ω = univ ∨ δ < infDist x Ωᶜ}

/-- Definitional formula for `Metric.shrunkDomain`. -/
theorem shrunkDomain_def (Ω : Set X) (δ : ℝ) :
    shrunkDomain Ω δ = {x ∈ Ω | Ω = univ ∨ δ < infDist x Ωᶜ} := by rfl

/-- Membership characterization for `Metric.shrunkDomain`. -/
@[simp, grind =] theorem mem_shrunkDomain_iff {x : X} :
    x ∈ shrunkDomain Ω δ ↔ x ∈ Ω ∧ (Ω = univ ∨ δ < infDist x Ωᶜ) := by rfl

/-- The $\delta$-shrunk subdomain of the full space `Set.univ` is `Set.univ`. -/
@[simp, grind =] theorem shrunkDomain_univ (δ : ℝ) :
    shrunkDomain (univ : Set X) δ = univ := by ext x; simp

/-- The $\delta$-shrunk subdomain of the empty set is empty. -/
@[simp, grind =] theorem shrunkDomain_empty (δ : ℝ) :
    shrunkDomain (∅ : Set X) δ = ∅ := by ext x; simp

/-- Every $\delta$-shrunk subdomain is contained in $\Omega$. -/
theorem shrunkDomain_subset (Ω : Set X) (δ : ℝ) : shrunkDomain Ω δ ⊆ Ω := fun _ hx ↦ hx.1

/-- For $\delta < 0$, the $\delta$-shrunk subdomain equals $\Omega$. -/
theorem shrunkDomain_of_neg (hδ : δ < 0) : shrunkDomain Ω δ = Ω := by
  ext x; exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, Or.inr (hδ.trans_le infDist_nonneg)⟩⟩

/-- Antitonicity of `Metric.shrunkDomain` in the shrinking radius $\delta$. -/
theorem shrunkDomain_anti_right (hδ : δ₁ ≤ δ₂) : shrunkDomain Ω δ₂ ⊆ shrunkDomain Ω δ₁ :=
  fun _ ⟨hx, h⟩ ↦ ⟨hx, h.imp_right hδ.trans_lt⟩

/-- Monotonicity of `Metric.shrunkDomain` under domain inclusion $\Omega_1 \subseteq \Omega_2$. -/
theorem shrunkDomain_mono_left (hΩ : Ω₁ ⊆ Ω₂) (δ : ℝ) : shrunkDomain Ω₁ δ ⊆ shrunkDomain Ω₂ δ := by
  intro x ⟨hx, h⟩; refine ⟨hΩ hx, ?_⟩
  rcases eq_or_ne Ω₂ univ with rfl | hΩ₂
  · exact Or.inl rfl
  · exact Or.inr ((h.resolve_left fun h₁ ↦ hΩ₂ (univ_subset_iff.mp (h₁ ▸ hΩ))).trans_le
      (infDist_le_infDist_of_subset (compl_subset_compl.mpr hΩ) (nonempty_compl.mpr hΩ₂)))

/-- Openness of $\Omega_\delta$ whenever $\Omega$ is open. -/
theorem _root_.IsOpen.shrunkDomain (hΩ : IsOpen Ω) (δ : ℝ) : IsOpen (Metric.shrunkDomain Ω δ) := by
  rcases eq_or_ne Ω univ with rfl | hne
  · rw [shrunkDomain_univ]; exact isOpen_univ
  · have h_eq : Metric.shrunkDomain Ω δ = Ω ∩ {x | δ < infDist x Ωᶜ} := by ext x; simp [hne]
    rw [h_eq]; exact hΩ.inter (isOpen_lt continuous_const (continuous_infDist_pt Ωᶜ))

/-- Closed-ball inclusion $\overline{B_\delta(x)} \subseteq \Omega$ for $x \in \Omega_\delta$. -/
theorem closedBall_subset_of_mem_shrunkDomain {x : X} (hx : x ∈ shrunkDomain Ω δ) :
    closedBall x δ ⊆ Ω := fun y hy ↦
  hx.2.elim (fun h ↦ h ▸ mem_univ y) fun hlt ↦ notMem_compl_iff.mp <| notMem_of_dist_lt_infDist <|
    ((dist_comm x y).trans_le (mem_closedBall.mp hy)).trans_lt hlt

/-- Step-shrinking $\overline{B_{\delta_1}(x)} \subseteq \Omega_{\delta_2}$ for
$x \in \Omega_{\delta_1 + \delta_2}$ and $\delta_2 \ge 0$. -/
theorem mem_shrunkDomain_of_mem_closedBall {x z : X} (hδ₂ : 0 ≤ δ₂)
    (hx : x ∈ shrunkDomain Ω (δ₁ + δ₂)) (hz : z ∈ closedBall x δ₁) : z ∈ shrunkDomain Ω δ₂ := by
  refine ⟨closedBall_subset_of_mem_shrunkDomain
    (shrunkDomain_anti_right (le_add_of_nonneg_right hδ₂) hx) hz, hx.2.imp_right fun hlt ↦ ?_⟩
  have htri : infDist x Ωᶜ ≤ infDist z Ωᶜ + dist x z := infDist_le_infDist_add_dist
  have hdz : dist x z ≤ δ₁ := (dist_comm x z).trans_le (mem_closedBall.mp hz)
  linarith

/-- Preimage of a shrunk subdomain under an isometry equivalence $e : X \simeq_{\mathrm{i}} Y$. -/
@[simp] theorem preimage_shrunkDomain_isometryEquiv (e : X ≃ᵢ Y) (Ω : Set Y) (δ : ℝ) :
    e ⁻¹' shrunkDomain Ω δ = shrunkDomain (e ⁻¹' Ω) δ := by
  ext x; simp only [mem_preimage, mem_shrunkDomain_iff]
  have huniv : Ω = univ ↔ e ⁻¹' Ω = univ := ⟨fun h ↦ h ▸ preimage_univ, fun h ↦ by
    ext y; simpa using eq_univ_iff_forall.mp h (e.symm y)⟩
  have hdist : infDist (e x) Ωᶜ = infDist x (e ⁻¹' Ω)ᶜ := by
    rw [← Set.image_preimage_eq Ωᶜ e.surjective, infDist_image e.isometry]; rfl
  rw [huniv, hdist]

/-- Image of a shrunk subdomain under an isometry equivalence $e : X \simeq_{\mathrm{i}} Y$. -/
@[simp] theorem image_shrunkDomain_isometryEquiv (e : X ≃ᵢ Y) (Ω : Set X) (δ : ℝ) :
    e '' shrunkDomain Ω δ = shrunkDomain (e '' Ω) δ := by
  rw [← e.coe_toEquiv, e.toEquiv.image_eq_preimage_symm, e.toEquiv.image_eq_preimage_symm]
  exact preimage_shrunkDomain_isometryEquiv e.symm Ω δ

/-- Closed-ball supremum translation $M_\delta u(x) = \sup_{y \in \overline{B_\delta(x)}} u(y)$. -/
def ballSupTranslate (δ : ℝ) (u : X → ℝ) (x : X) : ℝ := sSup (u '' closedBall x δ)

/-- Definitional formula for `Metric.ballSupTranslate`. -/
theorem ballSupTranslate_def (δ : ℝ) (u : X → ℝ) :
    ballSupTranslate δ u = fun x ↦ sSup (u '' closedBall x δ) := by rfl

/-- Pointwise evaluation of `Metric.ballSupTranslate`. -/
@[simp, grind =] theorem ballSupTranslate_apply (δ : ℝ) (u : X → ℝ) (x : X) :
    ballSupTranslate δ u x = sSup (u '' closedBall x δ) := by rfl

/-- Pointwise bound $u(y) \le M_\delta u(x)$ for $y \in \overline{B_\delta(x)}$ under `BddAbove`. -/
theorem le_ballSupTranslate_of_mem_closedBall {x y : X}
    (hbdd : BddAbove (u '' closedBall x δ)) (hy : y ∈ closedBall x δ) :
    u y ≤ ballSupTranslate δ u x := le_csSup hbdd (mem_image_of_mem u hy)

/-- Lower bound $u(x) \le M_\delta u(x)$ for $\delta \ge 0$ under `BddAbove`. -/
theorem self_le_ballSupTranslate {x : X} (hδ : 0 ≤ δ) (hbdd : BddAbove (u '' closedBall x δ)) :
    u x ≤ ballSupTranslate δ u x :=
  le_ballSupTranslate_of_mem_closedBall hbdd (mem_closedBall_self hδ)

/-- Order characterization of $M_\delta u(x) \le C$ for $\delta \ge 0$ under `BddAbove`. -/
theorem ballSupTranslate_le_iff {x : X} {C : ℝ} (hδ : 0 ≤ δ)
    (hbdd : BddAbove (u '' closedBall x δ)) :
    ballSupTranslate δ u x ≤ C ↔ ∀ y ∈ closedBall x δ, u y ≤ C := by
  rw [ballSupTranslate_apply, csSup_le_iff hbdd ((nonempty_closedBall.mpr hδ).image u),
    forall_mem_image]

/-- Pointwise monotonicity of `Metric.ballSupTranslate` in $u$ for $\delta \ge 0$. -/
theorem ballSupTranslate_mono {x : X} (hδ : 0 ≤ δ) (hbdd : BddAbove (u₂ '' closedBall x δ))
    (h12 : ∀ y ∈ closedBall x δ, u₁ y ≤ u₂ y) :
    ballSupTranslate δ u₁ x ≤ ballSupTranslate δ u₂ x :=
  csSup_le ((nonempty_closedBall.mpr hδ).image u₁) <| forall_mem_image.mpr fun _ hy ↦
    (h12 _ hy).trans (le_ballSupTranslate_of_mem_closedBall hbdd hy)

/-- Monotonicity of `Metric.ballSupTranslate` in the radius $0 \le \delta_1 \le \delta_2$. -/
theorem ballSupTranslate_mono_radius {x : X} (hδ₁ : 0 ≤ δ₁) (hδ : δ₁ ≤ δ₂)
    (hbdd : BddAbove (u '' closedBall x δ₂)) :
    ballSupTranslate δ₁ u x ≤ ballSupTranslate δ₂ u x :=
  csSup_le_csSup hbdd ((nonempty_closedBall.mpr hδ₁).image u)
    (image_mono (closedBall_subset_closedBall hδ))

/-- Isometric equivariance of `Metric.ballSupTranslate` along $e : X \simeq_{\mathrm{i}} Y$. -/
theorem ballSupTranslate_comp_isometryEquiv (e : X ≃ᵢ Y) (δ : ℝ) (u : Y → ℝ) (x : X) :
    ballSupTranslate δ (u ∘ e) x = ballSupTranslate δ u (e x) := by
  rw [ballSupTranslate_apply, ballSupTranslate_apply, Set.image_comp u (⇑e), e.image_closedBall x δ]

private lemma le_add_rpow_of_holderOnWith_closedBall (hu : HolderOnWith κ α u (closure Ω))
    {x y : X} (hx : x ∈ shrunkDomain Ω δ) (hy : y ∈ closedBall x δ) :
    u y ≤ u x + κ * δ ^ (α : ℝ) := by
  have hcb := (closedBall_subset_of_mem_shrunkDomain hx).trans subset_closure
  have hd := Real.dist_eq (u y) (u x) ▸ hu.dist_le (hcb hy) (subset_closure hx.1)
  have hr := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow dist_nonneg (mem_closedBall.mp hy) α.coe_nonneg) κ.coe_nonneg
  linarith [le_abs_self (u y - u x)]

/-- Upper boundedness of $u$ on $\overline{B_\delta(x)}$ for $(\kappa, \alpha)$-Hölder $u$ on
$\overline{\Omega}$ and $x \in \Omega_\delta$. -/
theorem bddAbove_image_closedBall_of_holderOnWith (hu : HolderOnWith κ α u (closure Ω))
    {x : X} (hx : x ∈ shrunkDomain Ω δ) : BddAbove (u '' closedBall x δ) :=
  ⟨u x + κ * δ ^ (α : ℝ),
    forall_mem_image.mpr fun _ hy ↦ le_add_rpow_of_holderOnWith_closedBall hu hx hy⟩

/-- If $u$ is $(\kappa, \alpha)$-Hölder on $\overline{\Omega}$, then
$M_\delta u(x) - u(x) \le \kappa\,\delta^\alpha$ for $\delta \ge 0$ and $x \in \Omega_\delta$. -/
theorem ballSupTranslate_sub_le_of_holderOnWith (hu : HolderOnWith κ α u (closure Ω))
    (hδ : 0 ≤ δ) {x : X} (hx : x ∈ shrunkDomain Ω δ) :
    ballSupTranslate δ u x - u x ≤ κ * δ ^ (α : ℝ) :=
  sub_le_iff_le_add'.mpr ((ballSupTranslate_le_iff hδ
    (bddAbove_image_closedBall_of_holderOnWith hu hx)).mpr fun _ hy ↦
      le_add_rpow_of_holderOnWith_closedBall hu hx hy)

/-- Near-boundary $(\kappa, \alpha)$-Hölder continuity on $\Omega$ at collar scale $\delta_1 > 0$:
$|u(z) - u(\zeta)| \le \kappa\, d(z, \zeta)^\alpha$ for $\zeta \in \partial\Omega$, $z \in \Omega$,
$d(z, \zeta) < \delta_1$. -/
def HasBoundaryHolderOnWith (κ α : ℝ≥0) (δ₁ : ℝ) (u : X → ℝ) (Ω : Set X) : Prop :=
  0 < δ₁ ∧ ∀ ζ ∈ frontier Ω, ∀ z ∈ Ω, dist z ζ < δ₁ → |u z - u ζ| ≤ κ * dist z ζ ^ (α : ℝ)

/-- Definitional characterization of `Metric.HasBoundaryHolderOnWith`. -/
@[simp, grind =] theorem hasBoundaryHolderOnWith_iff :
    HasBoundaryHolderOnWith κ α δ₁ u Ω ↔ 0 < δ₁ ∧
      ∀ ζ ∈ frontier Ω, ∀ z ∈ Ω, dist z ζ < δ₁ → |u z - u ζ| ≤ κ * dist z ζ ^ (α : ℝ) := by rfl

/-- Positivity $\delta_1 > 0$ of the collar scale in `Metric.HasBoundaryHolderOnWith`. -/
theorem HasBoundaryHolderOnWith.pos (h : HasBoundaryHolderOnWith κ α δ₁ u Ω) : 0 < δ₁ := h.1

/-- Pointwise near-boundary Hölder bound $|u(z) - u(\zeta)| \le \kappa\, d(z, \zeta)^\alpha$. -/
theorem HasBoundaryHolderOnWith.abs_sub_le (h : HasBoundaryHolderOnWith κ α δ₁ u Ω)
    {ζ z : X} (hζ : ζ ∈ frontier Ω) (hz : z ∈ Ω) (hd : dist z ζ < δ₁) :
    |u z - u ζ| ≤ κ * dist z ζ ^ (α : ℝ) := h.2 ζ hζ z hz hd

/-- Global $(\kappa, \alpha)$-Hölder maps on $\overline{\Omega}$ are near-boundary Hölder at any
$\delta_1 > 0$. -/
theorem _root_.HolderOnWith.hasBoundaryHolderOnWith (h : HolderOnWith κ α u (closure Ω))
    (hδ₁ : 0 < δ₁) : HasBoundaryHolderOnWith κ α δ₁ u Ω :=
  ⟨hδ₁, fun _ hζ _ hz _ ↦ Real.dist_eq _ _ ▸ h.dist_le (subset_closure hz)
    (frontier_subset_closure hζ)⟩

/-- Collar-ball characterization of `Metric.HasBoundaryHolderOnWith`. -/
theorem hasBoundaryHolderOnWith_iff_forall_ball_le :
    HasBoundaryHolderOnWith κ α δ₁ u Ω ↔ 0 < δ₁ ∧
      ∀ ζ ∈ frontier Ω, ∀ δ ∈ Ioo 0 δ₁, ∀ z ∈ Ω ∩ ball ζ δ, |u z - u ζ| ≤ κ * δ ^ (α : ℝ) := by
  refine ⟨fun ⟨hδ₁, h⟩ ↦ ⟨hδ₁, fun ζ hζ δ hδ z ⟨hzΩ, hzb⟩ ↦ ?_⟩,
    fun ⟨hδ₁, h⟩ ↦ ⟨hδ₁, fun ζ hζ z hzΩ hd ↦ ?_⟩⟩
  · exact (h ζ hζ z hzΩ ((mem_ball.mp hzb).trans hδ.2)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (mem_ball.mp hzb).le α.coe_nonneg) κ.coe_nonneg)
  · have hcont : Continuous fun r : ℝ ↦ (κ : ℝ) * r ^ (α : ℝ) :=
      continuous_const.mul (Real.continuous_rpow_const α.coe_nonneg)
    refine ge_of_tendsto ((hcont.tendsto (dist z ζ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (dist z ζ)))) ?_
    filter_upwards [Ioo_mem_nhdsGT hd] with r hr
    exact h ζ hζ r ⟨dist_nonneg.trans_lt hr.1, hr.2⟩ z ⟨hzΩ, hr.1⟩

/-- Upper boundedness of $|u(\cdot) - u(\zeta)|$ on $\Omega \cap B_\delta(\zeta)$. -/
theorem HasBoundaryHolderOnWith.bddAbove_abs_sub (h : HasBoundaryHolderOnWith κ α δ₁ u Ω)
    {ζ : X} (hζ : ζ ∈ frontier Ω) {δ : ℝ} (hδ : δ ∈ Ioo 0 δ₁) :
    BddAbove ((fun z ↦ |u z - u ζ|) '' (Ω ∩ ball ζ δ)) := by
  refine ⟨κ * δ ^ (α : ℝ), ?_⟩; rintro _ ⟨z, hz, rfl⟩
  exact (hasBoundaryHolderOnWith_iff_forall_ball_le.mp h).2 ζ hζ δ hδ z hz

/-- Collar-supremum bound $\sup_{z \in \Omega \cap B_\delta(\zeta)} |u(z) - u(\zeta)| \le
\kappa\,\delta^\alpha$. -/
theorem HasBoundaryHolderOnWith.sSup_abs_sub_le (h : HasBoundaryHolderOnWith κ α δ₁ u Ω)
    {ζ : X} (hζ : ζ ∈ frontier Ω) {δ : ℝ} (hδ : δ ∈ Ioo 0 δ₁) :
    sSup ((fun z ↦ |u z - u ζ|) '' (Ω ∩ ball ζ δ)) ≤ κ * δ ^ (α : ℝ) := by
  obtain ⟨z₀, hz₀Ω, hz₀d⟩ := Metric.mem_closure_iff.mp (frontier_subset_closure hζ) δ hδ.1
  refine csSup_le (Nonempty.image _ ⟨z₀, hz₀Ω, by rwa [mem_ball, dist_comm]⟩) ?_
  rintro _ ⟨z, hz, rfl⟩; exact (hasBoundaryHolderOnWith_iff_forall_ball_le.mp h).2 ζ hζ δ hδ z hz

/-- Collar-supremum equivalence for `Metric.HasBoundaryHolderOnWith`. -/
theorem hasBoundaryHolderOnWith_iff_sSup_le :
    HasBoundaryHolderOnWith κ α δ₁ u Ω ↔ 0 < δ₁ ∧ ∀ ζ ∈ frontier Ω, ∀ δ ∈ Ioo 0 δ₁,
      BddAbove ((fun z ↦ |u z - u ζ|) '' (Ω ∩ ball ζ δ)) ∧
        sSup ((fun z ↦ |u z - u ζ|) '' (Ω ∩ ball ζ δ)) ≤ κ * δ ^ (α : ℝ) :=
  ⟨fun h ↦ ⟨h.pos, fun _ hζ _ hδ ↦ ⟨h.bddAbove_abs_sub hζ hδ, h.sSup_abs_sub_le hζ hδ⟩⟩,
   fun ⟨hδ₁, h⟩ ↦ hasBoundaryHolderOnWith_iff_forall_ball_le.mpr ⟨hδ₁, fun ζ hζ δ hδ z hz ↦
     (le_csSup (h ζ hζ δ hδ).1 ⟨z, hz, rfl⟩).trans (h ζ hζ δ hδ).2⟩⟩

/-- Monotonicity of `Metric.HasBoundaryHolderOnWith` in the constant $\kappa_1 \le \kappa_2$. -/
theorem HasBoundaryHolderOnWith.mono_const (h : HasBoundaryHolderOnWith κ₁ α δ₁ u Ω)
    (hκ : κ₁ ≤ κ₂) : HasBoundaryHolderOnWith κ₂ α δ₁ u Ω :=
  ⟨h.pos, fun _ hζ _ hz hd ↦ (h.abs_sub_le hζ hz hd).trans
    (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hκ) (Real.rpow_nonneg dist_nonneg _))⟩

/-- Antitonicity of `Metric.HasBoundaryHolderOnWith` in the scale $0 < \delta_1 \le \delta_2$. -/
theorem HasBoundaryHolderOnWith.anti_scale (h : HasBoundaryHolderOnWith κ α δ₂ u Ω)
    (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂) : HasBoundaryHolderOnWith κ α δ₁ u Ω :=
  ⟨hδ₁, fun _ hζ _ hz hd ↦ h.abs_sub_le hζ hz (hd.trans_le hδ)⟩

/-- Exponent lowering from $\alpha$ to $\beta \le \alpha$ at collar scale $\min(\delta_1, 1)$. -/
theorem HasBoundaryHolderOnWith.mono_exponent (h : HasBoundaryHolderOnWith κ α δ₁ u Ω)
    (hβα : β ≤ α) : HasBoundaryHolderOnWith κ β (min δ₁ 1) u Ω :=
  ⟨lt_min h.pos zero_lt_one, fun _ hζ _ hz hd ↦ (h.abs_sub_le hζ hz (lt_min_iff.mp hd).1).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge' dist_nonneg
      (lt_min_iff.mp hd).2.le β.coe_nonneg (NNReal.coe_le_coe.mpr hβα)) κ.coe_nonneg)⟩

/-- Two-sided barrier sandwich rule for `Metric.HasBoundaryHolderOnWith`. -/
theorem HasBoundaryHolderOnWith.of_barrier_sandwich
    (hw₁ : HasBoundaryHolderOnWith κ α δ₁ w₁ Ω) (hw₂ : HasBoundaryHolderOnWith κ α δ₁ w₂ Ω)
    (hle₁ : ∀ z ∈ Ω, w₁ z ≤ u z) (hle₂ : ∀ z ∈ Ω, u z ≤ w₂ z)
    (heq₁ : ∀ ζ ∈ frontier Ω, w₁ ζ = u ζ) (heq₂ : ∀ ζ ∈ frontier Ω, w₂ ζ = u ζ) :
    HasBoundaryHolderOnWith κ α δ₁ u Ω :=
  ⟨hw₁.pos, fun ζ hζ z hz hd ↦ abs_le.mpr
    ⟨by linarith [(abs_le.mp (hw₁.abs_sub_le hζ hz hd)).1, hle₁ z hz, heq₁ ζ hζ],
     by linarith [(abs_le.mp (hw₂.abs_sub_le hζ hz hd)).2, hle₂ z hz, heq₂ ζ hζ]⟩⟩

/-- Isometric precomposition invariance of `Metric.HasBoundaryHolderOnWith`. -/
theorem hasBoundaryHolderOnWith_comp_isometryEquiv_iff (e : X ≃ᵢ Y) {Ω : Set Y} {u : Y → ℝ} :
    HasBoundaryHolderOnWith κ α δ₁ (u ∘ e) (e ⁻¹' Ω) ↔ HasBoundaryHolderOnWith κ α δ₁ u Ω := by
  have hfr : frontier (e ⁻¹' Ω) = e ⁻¹' frontier Ω := (e.toHomeomorph.preimage_frontier Ω).symm
  rw [hasBoundaryHolderOnWith_iff, hasBoundaryHolderOnWith_iff, hfr]
  refine and_congr_right fun _ ↦ ⟨fun h ζ hζ z hz hd ↦ ?_, fun h ζ hζ z hz hd ↦ ?_⟩
  · simpa [e.symm.dist_eq] using h (e.symm ζ) (by simpa using hζ) (e.symm z) (by simpa using hz)
      (by simpa [e.symm.dist_eq] using hd)
  · exact e.dist_eq z ζ ▸ h (e ζ) hζ (e z) hz ((e.dist_eq z ζ).trans_lt hd)

/-- Isometric image invariance of `Metric.HasBoundaryHolderOnWith`. -/
theorem hasBoundaryHolderOnWith_image_isometryEquiv_iff (e : X ≃ᵢ Y) {Ω : Set X} {u : X → ℝ} :
    HasBoundaryHolderOnWith κ α δ₁ (u ∘ e.symm) (e '' Ω) ↔ HasBoundaryHolderOnWith κ α δ₁ u Ω := by
  rw [← e.coe_toEquiv, e.toEquiv.image_eq_preimage_symm]
  exact hasBoundaryHolderOnWith_comp_isometryEquiv_iff e.symm

/-- Extension of $(\kappa, \alpha)$-Hölder continuity ($\alpha > 0$) from $\Omega$ to
$\overline{\Omega}$ under `Metric.HasBoundaryHolderOnWith`, preserving $\kappa$. -/
theorem _root_.HolderOnWith.closure_of_hasBoundaryHolderOnWith {κ_b : ℝ≥0} (hα : 0 < α)
    (hu : HolderOnWith κ α u Ω) (hbdry : HasBoundaryHolderOnWith κ_b α δ₁ u Ω) :
    HolderOnWith κ α u (closure Ω) := by
  have h_approx : ∀ x ∈ closure Ω, ∀ r ∈ Ioo 0 δ₁,
      ∃ z ∈ Ω, dist z x ≤ r ∧ |u z - u x| ≤ κ_b * r ^ (α : ℝ) := fun x hx r hr ↦ by
    by_cases hxΩ : x ∈ Ω
    · exact ⟨x, hxΩ, by simp [hr.1.le],
        by simp [mul_nonneg κ_b.coe_nonneg (Real.rpow_nonneg hr.1.le _)]⟩
    · have hxf : x ∈ frontier Ω := ⟨hx, fun h_int ↦ hxΩ (interior_subset h_int)⟩
      obtain ⟨z, hzΩ, hzx⟩ := Metric.mem_closure_iff.mp hx r hr.1; rw [dist_comm] at hzx
      exact ⟨z, hzΩ, hzx.le, (hbdry.abs_sub_le hxf hzΩ (hzx.trans hr.2)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hzx.le α.coe_nonneg)
          κ_b.coe_nonneg)⟩
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ Real.dist_eq (u x) (u y) ▸ ?_
  let B : ℝ → ℝ := fun r ↦ 2 * (κ_b : ℝ) * r ^ (α : ℝ) + (κ : ℝ) * (dist x y + 2 * r) ^ (α : ℝ)
  have hcont : Continuous B := (continuous_const.mul (Real.continuous_rpow_const α.coe_nonneg)).add
    (continuous_const.mul ((continuous_const.add (continuous_const.mul continuous_id)).rpow_const
      fun _ ↦ Or.inr α.coe_nonneg))
  have htend : Tendsto B (𝓝[>] 0) (𝓝 ((κ : ℝ) * dist x y ^ (α : ℝ))) := by
    have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    dsimp only [B] at hlim
    rwa [Real.zero_rpow (NNReal.coe_pos.mpr hα).ne', mul_zero, zero_add, mul_zero, add_zero] at hlim
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT hbdry.pos] with r hr
  obtain ⟨z₁, hz₁, hdz₁, huz₁⟩ := h_approx x hx r hr
  obtain ⟨z₂, hz₂, hdz₂, huz₂⟩ := h_approx y hy r hr
  have hd := Real.dist_eq (u z₁) (u z₂) ▸ hu.dist_le hz₁ hz₂
  have htri : dist z₁ z₂ ≤ dist x y + 2 * r := by
    linarith [dist_triangle4 z₁ x y z₂, dist_comm y z₂]
  have hz12 := hd.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow dist_nonneg htri α.coe_nonneg) κ.coe_nonneg)
  have h1 := abs_sub_le (u x) (u z₁) (u y); rw [abs_sub_comm (u x) (u z₁)] at h1
  dsimp only [B]; linarith [abs_sub_le (u z₁) (u z₂) (u y)]
end PseudoMetric
section MetricZero
variable {X : Type*} [MetricSpace X]
/-- At zero radius on a metric space, $M_0 u(x) = u(x)$. -/
theorem ballSupTranslate_zero (u : X → ℝ) (x : X) : ballSupTranslate 0 u x = u x := by
  simp [ballSupTranslate_apply]
end MetricZero
section SeminormedFrontier
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set E} {δ : ℝ}
/-- On any real seminormed space $E$, if $\Omega \neq E$ and $x \in \Omega$, then
$\mathrm{infDist}(x, \Omega^c) = \mathrm{infDist}(x, \partial\Omega)$. -/
theorem infDist_compl_eq_infDist_frontier (hΩ : Ω ≠ univ) {x : E} (hx : x ∈ Ω) :
    infDist x Ωᶜ = infDist x (frontier Ω) := by
  have hseg : ∀ y ∈ Ωᶜ, ∃ z ∈ frontier Ω, dist x z ≤ dist x y := fun y hy ↦ by
    let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
    have hγ_cont : Continuous γ := ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
    let T : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∈ Ω}; let t₀ : ℝ := sSup T
    have h0T : (0 : ℝ) ∈ T := ⟨⟨le_rfl, zero_le_one⟩, by simpa [γ] using hx⟩
    have hT_bdd : BddAbove T := ⟨1, fun _ ht ↦ ht.1.2⟩
    have ht₀_nn : 0 ≤ t₀ := le_csSup hT_bdd h0T
    have ht₀_le : t₀ ≤ 1 := csSup_le ⟨0, h0T⟩ fun _ ht ↦ ht.1.2
    have hcl₁ : γ t₀ ∈ closure Ω := mem_closure_iff_nhds.mpr fun U hU ↦ by
      obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hγ_cont.continuousAt.preimage_mem_nhds hU)
      obtain ⟨t, htT, hlt⟩ := exists_lt_of_lt_csSup ⟨0, h0T⟩ (by linarith : t₀ - r < t₀)
      have ht_le : t ≤ t₀ := le_csSup hT_bdd htT
      refine ⟨γ t, hrU (mem_ball.mpr ?_), htT.2⟩
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
    have hcl₂ : γ t₀ ∈ closure Ωᶜ := by
      rcases eq_or_lt_of_le ht₀_le with ht1 | ht1
      · exact (show γ t₀ = y by simp [γ, ht1]) ▸ subset_closure hy
      · refine mem_closure_iff_nhds.mpr fun U hU ↦ ?_
        obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hγ_cont.continuousAt.preimage_mem_nhds hU)
        let s : ℝ := min (t₀ + r / 2) 1; have hs_gt : t₀ < s := lt_min (by linarith) ht1
        refine ⟨γ s, hrU (mem_ball.mpr ?_), fun hsΩ ↦
          (le_csSup hT_bdd ⟨⟨ht₀_nn.trans hs_gt.le, min_le_right _ _⟩, hsΩ⟩).not_gt hs_gt⟩
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [min_le_left (t₀ + r / 2) 1], by linarith [min_le_left (t₀ + r / 2) 1]⟩
    have hsub : x - γ t₀ = t₀ • (x - y) := by
      dsimp only [γ]; rw [sub_smul, one_smul, smul_sub]; abel
    have hfront : γ t₀ ∈ frontier Ω := by
      rw [frontier_eq_closure_inter_closure]; exact ⟨hcl₁, hcl₂⟩
    refine ⟨γ t₀, hfront, ?_⟩
    rw [dist_eq_norm, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht₀_nn]
    exact mul_le_of_le_one_left (norm_nonneg _) ht₀_le
  obtain ⟨y₀, hy₀⟩ := nonempty_compl.mpr hΩ; obtain ⟨z₀, hz₀, -⟩ := hseg y₀ hy₀
  have hfr : frontier Ω ⊆ closure Ωᶜ := by
    rw [frontier_eq_closure_inter_closure]; exact inter_subset_right
  refine le_antisymm (infDist_closure (x := x) (s := Ωᶜ) ▸
    infDist_le_infDist_of_subset hfr ⟨z₀, hz₀⟩)
    ((le_infDist (nonempty_compl.mpr hΩ)).mpr fun y hy ↦ ?_)
  obtain ⟨z, hz, hdz⟩ := hseg y hy; exact (infDist_le_dist_of_mem hz).trans hdz

/-- On a real seminormed space $E$ with $\Omega \neq E$, $x \in \Omega_\delta$ iff $x \in \Omega$
and $\delta < \mathrm{infDist}(x, \partial\Omega)$. -/
theorem mem_shrunkDomain_iff_infDist_frontier (hΩ : Ω ≠ univ) {x : E} :
    x ∈ shrunkDomain Ω δ ↔ x ∈ Ω ∧ δ < infDist x (frontier Ω) := by
  rw [mem_shrunkDomain_iff]
  exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, infDist_compl_eq_infDist_frontier hΩ hx ▸ h.resolve_left hΩ⟩,
    fun ⟨hx, h⟩ ↦ ⟨hx, Or.inr (infDist_compl_eq_infDist_frontier hΩ hx ▸ h)⟩⟩
end SeminormedFrontier
section NormedBallIndicator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
  {κ α : ℝ≥0} {δ₁ : ℝ}
private lemma exists_frontier_and_interior_ball_one {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ ζ z : E, ζ ∈ frontier (ball (0 : E) 1) ∧ ζ ∉ ball (0 : E) 1 ∧ z ∈ ball (0 : E) 1 ∧
      dist z ζ = t := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E); have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let ζ : E := ‖v‖⁻¹ • v; let z : E := (1 - t) • ζ
  have hζ_norm : ‖ζ‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  have hz_mem : z ∈ ball (0 : E) 1 := by
    rw [mem_ball_zero_iff, norm_smul, hζ_norm, mul_one, Real.norm_of_nonneg (by linarith)]; linarith
  have hsub : z - ζ = (-t) • ζ := by dsimp only [z]; rw [sub_smul, one_smul, neg_smul]; abel
  refine ⟨ζ, z, ?_, by simp [hζ_norm], hz_mem, ?_⟩
  · rw [frontier_ball (0 : E) one_ne_zero, mem_sphere_zero_iff_norm]; exact hζ_norm
  · rw [dist_eq_norm, hsub, norm_smul, hζ_norm, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos ht0]

/-- On a nontrivial real normed space $E$, $\mathbf{1}_{B_1(0)}$ fails
`Metric.HasBoundaryHolderOnWith` for every $\alpha > 0$, $\kappa \ge 0$, and $\delta_1$. -/
theorem not_hasBoundaryHolderOnWith_indicator_ball (hα : 0 < α) :
    ¬ HasBoundaryHolderOnWith κ α δ₁ ((ball (0 : E) 1).indicator 1) (ball (0 : E) 1) := by
  intro h
  have hf : Continuous fun t : ℝ ↦ (κ : ℝ) * t ^ (α : ℝ) :=
    continuous_const.mul (Real.continuous_rpow_const α.coe_nonneg)
  have ht_lim : Tendsto (fun t : ℝ ↦ (κ : ℝ) * t ^ (α : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hlim := (hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [Real.zero_rpow (NNReal.coe_pos.mpr hα).ne', mul_zero] at hlim
  obtain ⟨t, ⟨ht0, ht_min⟩, ht_lt⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem (Ioo_mem_nhdsGT (lt_min zero_lt_one h.pos))
      (ht_lim.eventually (gt_mem_nhds zero_lt_one)))
  obtain ⟨ht1, htδ₁⟩ := lt_min_iff.mp ht_min
  obtain ⟨ζ, z, hζ_f, hζ_not, hz_mem, hdist⟩ :=
    exists_frontier_and_interior_ball_one (E := E) ht0 ht1
  have hle := h.abs_sub_le hζ_f hz_mem (hdist ▸ htδ₁)
  simp only [indicator_of_mem hz_mem, indicator_of_notMem hζ_not, Pi.one_apply, sub_zero,
    abs_one, hdist] at hle
  have ht_lt' : (κ : ℝ) * t ^ (α : ℝ) < 1 := ht_lt; linarith

/-- Parameter characterization of `Metric.HasBoundaryHolderOnWith` for $\mathbf{1}_{B_1(0)}$. -/
theorem hasBoundaryHolderOnWith_indicator_ball_iff :
    HasBoundaryHolderOnWith κ α δ₁ ((ball (0 : E) 1).indicator 1) (ball (0 : E) 1) ↔
      0 < δ₁ ∧ α = 0 ∧ 1 ≤ κ := by
  refine ⟨fun h ↦ ?_, fun ⟨hδ₁, hα, hκ⟩ ↦ ⟨hδ₁, fun ζ hζ z hz _ ↦ ?_⟩⟩
  · have hα0 : α = 0 := by
      by_contra hne; exact not_hasBoundaryHolderOnWith_indicator_ball (pos_iff_ne_zero.mpr hne) h
    subst hα0
    obtain ⟨ζ, z, hζ_f, hζ_not, hz_mem, hdist⟩ := exists_frontier_and_interior_ball_one (E := E)
      (t := min (1 / 2) (δ₁ / 2)) (lt_min (by positivity) (half_pos h.pos))
      ((min_le_left _ _).trans_lt (by norm_num))
    have hle := h.abs_sub_le hζ_f hz_mem (hdist ▸ (min_le_right _ _).trans_lt (half_lt_self h.pos))
    simp only [indicator_of_mem hz_mem, indicator_of_notMem hζ_not, Pi.one_apply, sub_zero,
      abs_one, NNReal.coe_zero, Real.rpow_zero, mul_one] at hle
    exact ⟨h.pos, rfl, by exact_mod_cast hle⟩
  · subst hα; rw [frontier_ball (0 : E) one_ne_zero, mem_sphere_zero_iff_norm] at hζ
    have hζ_not : ζ ∉ ball (0 : E) 1 := by simp [hζ]
    simp only [indicator_of_mem hz, indicator_of_notMem hζ_not, Pi.one_apply, sub_zero,
      abs_one, NNReal.coe_zero, Real.rpow_zero, mul_one]; exact_mod_cast hκ

/-- Non-vacuity and non-tautology witness on any nontrivial real normed space $E$ for
$0 < \alpha \le 1$. -/
theorem exists_hasBoundaryHolderOnWith_and_not (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (∃ u : E → ℝ, HasBoundaryHolderOnWith 1 α 1 u (ball (0 : E) 1)) ∧
      (∃ u : E → ℝ, ¬ HasBoundaryHolderOnWith 1 α 1 u (ball (0 : E) 1)) :=
  ⟨⟨fun x ↦ ‖x‖ ^ (α : ℝ),
      ((TauCeti.holderWith_norm_rpow hα1).holderOnWith _).hasBoundaryHolderOnWith zero_lt_one⟩,
    ⟨(ball (0 : E) 1).indicator 1, not_hasBoundaryHolderOnWith_indicator_ball hα0⟩⟩
end NormedBallIndicator
end Metric
/-! ### Section 2: Guedj–Kołodziej–Zeriahi boundary-to-global Hölder equivalence -/
namespace MeasureTheory
open Bornology ContinuousLinearMap Filter Metric Set Topology
open scoped ContDiff NNReal ENNReal
section NormedHelpers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma norm_telescoping_dyadic_le {G : ℕ → E →L[ℝ] ℝ} {B δ : ℝ} {α : ℝ≥0} {m : ℕ}
    (hB : 0 ≤ B) (hδ : 0 < δ) (hα1 : α < 1)
    (hstep : ∀ k < m, ‖G (k + 1) - G k‖ ≤ B * ((2 : ℝ) ^ (k + 1) * δ) ^ ((α : ℝ) - 1)) :
    ‖G 0‖ ≤ ‖G m‖ + B * (1 - (2 : ℝ) ^ ((α : ℝ) - 1))⁻¹ * δ ^ ((α : ℝ) - 1) := by
  have htel : ∀ n : ℕ, ‖G 0‖ ≤ ‖G n‖ + ∑ k ∈ Finset.range n, ‖G (k + 1) - G k‖ := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith [(congr_arg norm (by abel : G n = G (n + 1) - (G (n + 1) - G n))).trans_le
        (norm_sub_le _ _)]
  let q : ℝ := (2 : ℝ) ^ ((α : ℝ) - 1); have hα_lt : (α : ℝ) < 1 := by exact_mod_cast hα1
  have hq_pos : 0 < q := Real.rpow_pos_of_pos zero_lt_two _
  have hq_lt_one : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hterm : ∀ k < m, ‖G (k + 1) - G k‖ ≤ B * q ^ k * δ ^ ((α : ℝ) - 1) := fun k hk ↦ by
    refine (hstep k hk).trans ?_
    rw [Real.mul_rpow (by positivity) hδ.le, ← mul_assoc, ← Real.rpow_natCast,
      ← Real.rpow_mul zero_le_two, mul_comm (↑(k + 1) : ℝ), Real.rpow_mul zero_le_two,
      Real.rpow_natCast, pow_succ']
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (pow_nonneg hq_pos.le k) hq_lt_one.le) hB) (Real.rpow_nonneg hδ.le _)
  have hsum_le : ∑ k ∈ Finset.range m, ‖G (k + 1) - G k‖ ≤
      B * (∑ k ∈ Finset.range m, q ^ k) * δ ^ ((α : ℝ) - 1) := by
    simpa only [Finset.mul_sum, Finset.sum_mul] using
      Finset.sum_le_sum fun k hk ↦ hterm k (Finset.mem_range.mp hk)
  have h1q : 0 < 1 - q := sub_pos.mpr hq_lt_one
  have hgeom : ∑ k ∈ Finset.range m, q ^ k ≤ (1 - q)⁻¹ := by
    rw [← mul_le_mul_iff_left₀ h1q, geom_sum_mul_neg, inv_mul_cancel₀ h1q.ne']
    linarith [pow_nonneg hq_pos.le m]
  linarith [htel m, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgeom hB)
    (Real.rpow_nonneg hδ.le ((α : ℝ) - 1))]
end NormedHelpers
section BoundaryToGlobalHolder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : Set E} {φ u : E → ℝ} {M C δ₀ δ₁ δ r : ℝ} {κ_b α : ℝ≥0}
private lemma integrable_indicator_of_isBounded (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hu_meas : AEStronglyMeasurable u (volume.restrict Ω))
    (hu_bdd : ∀ x ∈ closure Ω, |u x| ≤ M) : Integrable (Ω.indicator u) volume := by
  rw [integrable_indicator_iff hΩ_open.measurableSet]
  refine (integrableOn_const (C := M) (hs := hΩ_bdd.measure_lt_top.ne)).mono' hu_meas ?_
  rw [ae_restrict_iff' hΩ_open.measurableSet]
  exact Eventually.of_forall fun x hx ↦
    (Real.norm_eq_abs (u x)).trans_le (hu_bdd x (subset_closure hx))

private lemma radialMollification_indicator_eq {x : E} (hδ : 0 < δ)
    (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0) (hx : x ∈ shrunkDomain Ω δ) :
    radialMollification φ δ (Ω.indicator u) x = radialMollification φ δ u x := by
  rw [congr_fun (radialMollification_eq_convolution φ δ (Ω.indicator u)) x,
    congr_fun (radialMollification_eq_convolution φ δ u) x]
  exact convolution_indicator_eq_of_forall_sub_mem (lsmul ℝ ℝ) fun y hy ↦
    closedBall_subset_of_mem_shrunkDomain hx <| by
      rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact (mem_ball_zero_iff.mp (support_rescaledMollifier_subset_ball hδ hφ_supp hy)).le

private lemma radialMollification_sub_const {f : E → ℝ} {c : ℝ} {x : E} (hδ : 0 < δ)
    (hφ_cont : Continuous φ) (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0) (hφ_int : ∫ w, φ w = 1)
    (hf : LocallyIntegrable f volume) :
    radialMollification φ δ f x - c = radialMollification φ δ (fun p ↦ f p - c) x := by
  rw [radialMollification_sub hδ hφ_cont hφ_supp hf (locallyIntegrable_const c) x,
    radialMollification_const_of_integral_eq_one hδ hφ_int c x]

private lemma radialMollification_le_of_le_on_closedBall {u₁ u₂ : E → ℝ} {x : E} (hδ : 0 < δ)
    (hφ_cont : Continuous φ) (hφ_nn : ∀ w, 0 ≤ φ w) (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0)
    (hu₁ : LocallyIntegrable u₁ volume) (hu₂ : LocallyIntegrable u₂ volume)
    (hle : ∀ z ∈ closedBall x δ, u₁ z ≤ u₂ z) :
    radialMollification φ δ u₁ x ≤ radialMollification φ δ u₂ x :=
  radialMollification_mono_on_closedBall (u₁ := u₁) (u₂ := u₂) hδ hφ_nn hφ_supp
    (integrable_mul_rescaledMollifier_of_locallyIntegrable (u := u₁) hδ hφ_cont hφ_supp hu₁ x)
    (integrable_mul_rescaledMollifier_of_locallyIntegrable (u := u₂) hδ hφ_cont hφ_supp hu₂ x) hle

private lemma abs_radialMollification_le_of_abs_le_on_closedBall {v : E → ℝ} {B : ℝ} {x : E}
    (hδ : 0 < δ) (hφ_nn : ∀ w, 0 ≤ φ w) (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0)
    (hφ_int : ∫ w, φ w = 1) (hv_le : ∀ z ∈ closedBall x δ, |v z| ≤ B) :
    |radialMollification φ δ v x| ≤ B := by
  rw [congr_fun (radialMollification_eq_convolution φ δ v) x, ← Real.norm_eq_abs]
  exact norm_convolution_lsmul_le_of_forall_norm_le
    (support_rescaledMollifier_subset_ball hδ hφ_supp)
    (rescaledMollifier_nonneg hδ.le hφ_nn) ((integral_rescaledMollifier hδ).trans hφ_int)
    fun z hz ↦ (Real.norm_eq_abs _).trans_le (hv_le z (ball_subset_closedBall hz))

private lemma abs_double_radialMollification_sub_le {p : E} (hδ : δ ∈ Ioo 0 δ₀)
    (hφ_cont : Continuous φ) (hφ_nn : ∀ w, 0 ≤ φ w) (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0)
    (hφ_int : ∫ w, φ w = 1) (hv_int : Integrable (Ω.indicator u) volume)
    (hu_sub : ∀ s > 0, ∀ x ∈ shrunkDomain Ω s, u x ≤ radialMollification φ s u x)
    (h_moll : ∀ s ∈ Ioo 0 δ₀, ∀ x ∈ shrunkDomain Ω s,
      radialMollification φ s u x - u x ≤ C * s ^ (α : ℝ)) (hp : p ∈ shrunkDomain Ω (2 * δ)) :
    |radialMollification φ δ (radialMollification φ δ (Ω.indicator u)) p - u p| ≤
      2 * C * δ ^ (α : ℝ) := by
  let v := Ω.indicator u; let vδ := radialMollification φ δ v
  have hvδ_loc := (integrable_radialMollification hδ.1 hφ_cont hφ_supp hv_int).locallyIntegrable
  have hp2 : p ∈ shrunkDomain Ω (δ + δ) := by rwa [← two_mul]
  have hcb_shrunk : ∀ z ∈ closedBall p δ, z ∈ shrunkDomain Ω δ :=
    fun z hz ↦ mem_shrunkDomain_of_mem_closedBall hδ.1.le hp2 hz
  have hp_shrunk : p ∈ shrunkDomain Ω δ := hcb_shrunk p (mem_closedBall_self hδ.1.le)
  have hv_eq : ∀ z ∈ shrunkDomain Ω δ, vδ z = radialMollification φ δ u z :=
    fun _ hz ↦ radialMollification_indicator_eq hδ.1 hφ_supp hz
  have h_low : u p ≤ radialMollification φ δ vδ p :=
    (hu_sub δ hδ.1 p hp_shrunk).trans ((hv_eq p hp_shrunk).symm.trans_le
      (radialMollification_le_of_le_on_closedBall hδ.1 hφ_cont hφ_nn hφ_supp
        hv_int.locallyIntegrable hvδ_loc fun z hz ↦ by
          have hzs := hcb_shrunk z hz
          dsimp only [v]; rw [indicator_of_mem hzs.1, hv_eq z hzs]; exact hu_sub δ hδ.1 z hzs))
  let B := C * δ ^ (α : ℝ)
  have hle := radialMollification_le_of_le_on_closedBall (u₁ := vδ) (u₂ := fun z ↦ v z + B) hδ.1
    hφ_cont hφ_nn hφ_supp hvδ_loc (hv_int.locallyIntegrable.add (locallyIntegrable_const B))
    fun z hz ↦ by
      have hzs := hcb_shrunk z hz
      dsimp only [v]; rw [indicator_of_mem hzs.1, hv_eq z hzs]; linarith [h_moll δ hδ z hzs]
  rw [radialMollification_add (u₁ := v) hδ.1 hφ_cont hφ_supp hv_int.locallyIntegrable
    (locallyIntegrable_const B) p, radialMollification_const_of_integral_eq_one hδ.1 hφ_int B p]
    at hle
  have heq_p := hv_eq p hp_shrunk; have hmoll_p := h_moll δ hδ p hp_shrunk
  dsimp only [v, vδ, B] at h_low heq_p hle ⊢; exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma norm_fderiv_double_radialMollification_sub_half_le {z : E} (hC : 0 ≤ C)
    (hr : r ∈ Ioo 0 δ₀) (hφ_diff : ContDiff ℝ 1 φ) (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0)
    (hv_int : Integrable (Ω.indicator u) volume)
    (hu_sub : ∀ s > 0, ∀ x ∈ shrunkDomain Ω s, u x ≤ radialMollification φ s u x)
    (h_moll : ∀ s ∈ Ioo 0 δ₀, ∀ x ∈ shrunkDomain Ω s,
      radialMollification φ s u x - u x ≤ C * s ^ (α : ℝ)) (hz : z ∈ shrunkDomain Ω (2 * r)) :
    ‖fderiv ℝ (radialMollification φ r (radialMollification φ r (Ω.indicator u))) z -
        fderiv ℝ (radialMollification φ (r / 2)
          (radialMollification φ (r / 2) (Ω.indicator u))) z‖ ≤
      3 * C * mollifierFirstDerivConst φ * r ^ ((α : ℝ) - 1) := by
  let v := Ω.indicator u; have hr2 : 0 < r / 2 := half_pos hr.1
  have hφ_cont : Continuous φ := hφ_diff.continuous
  let vr := radialMollification φ r v; let vr2 := radialMollification φ (r / 2) v
  let w : E → ℝ := fun q ↦ vr q - vr2 q
  have hvr_loc := (integrable_radialMollification hr.1 hφ_cont hφ_supp hv_int).locallyIntegrable
  have hvr2_loc := (integrable_radialMollification hr2 hφ_cont hφ_supp hv_int).locallyIntegrable
  have hw_loc : LocallyIntegrable w volume := hvr_loc.sub hvr2_loc
  have hcomm := congr_fun (radialMollification_comm hr.1 hr2 hφ_cont hφ_supp hφ_cont hφ_supp hv_int)
  have h_decomp : (fun q ↦ radialMollification φ r vr q - radialMollification φ (r / 2) vr2 q) =
      fun q ↦ radialMollification φ r w q + radialMollification φ (r / 2) w q := by
    ext q; rw [radialMollification_sub hr.1 hφ_cont hφ_supp hvr_loc hvr2_loc q,
      radialMollification_sub hr2 hφ_cont hφ_supp hvr_loc hvr2_loc q, hcomm q]; ring
  have hdf : ∀ {s : ℝ} (hs : 0 < s) {f : E → ℝ} (hf : LocallyIntegrable f volume),
      HasFDerivAt (radialMollification φ s f) (fderiv ℝ (radialMollification φ s f) z) z :=
    fun {_} hs {_} hf ↦ ((contDiff_radialMollification hs hφ_supp hφ_diff hf).differentiable
      one_ne_zero z).hasFDerivAt
  have hfderiv_eq : fderiv ℝ (radialMollification φ r vr) z -
      fderiv ℝ (radialMollification φ (r / 2) vr2) z =
        fderiv ℝ (radialMollification φ r w) z + fderiv ℝ (radialMollification φ (r / 2) w) z := by
    rw [← ((hdf hr.1 hvr_loc).sub (hdf hr2 hvr2_loc)).fderiv,
      ← ((hdf hr.1 hw_loc).add (hdf hr2 hw_loc)).fderiv]
    exact congr_arg (fun g ↦ fderiv ℝ g z) h_decomp
  have hz2 : z ∈ shrunkDomain Ω (r + r) := by rwa [← two_mul]
  have hw_bound : ∀ q ∈ closedBall z r, |w q| ≤ C * r ^ (α : ℝ) := fun q hq ↦ by
    have hq_r : q ∈ shrunkDomain Ω r := mem_shrunkDomain_of_mem_closedBall hr.1.le hz2 hq
    have hq_r2 : q ∈ shrunkDomain Ω (r / 2) := shrunkDomain_anti_right (half_le_self hr.1.le) hq_r
    have heq_r : vr q = radialMollification φ r u q :=
      radialMollification_indicator_eq hr.1 hφ_supp hq_r
    have heq_r2 : vr2 q = radialMollification φ (r / 2) u q :=
      radialMollification_indicator_eq hr2 hφ_supp hq_r2
    have h4 : vr2 q - u q ≤ C * r ^ (α : ℝ) := heq_r2 ▸
      (h_moll (r / 2) ⟨hr2, (half_lt_self hr.1).trans hr.2⟩ q hq_r2).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr2.le (half_le_self hr.1.le) α.coe_nonneg)
          hC)
    dsimp only [w]; exact abs_le.mpr ⟨by linarith [heq_r ▸ hu_sub r hr.1 q hq_r],
      by linarith [heq_r ▸ h_moll r hr q hq_r, heq_r2 ▸ hu_sub (r / 2) hr2 q hq_r2]⟩
  have hb1 := norm_fderiv_radialMollification_le_of_abs_le_on_closedBall hr.1 hφ_supp hφ_diff
    hw_loc hw_bound
  have hb2 := norm_fderiv_radialMollification_le_of_abs_le_on_closedBall hr2 hφ_supp hφ_diff hw_loc
    fun q hq ↦ hw_bound q (closedBall_subset_closedBall (half_le_self hr.1.le) hq)
  rw [hfderiv_eq]; refine (norm_add_le _ _).trans ?_
  have hsum : C * r ^ (α : ℝ) * mollifierFirstDerivConst φ * r⁻¹ +
      C * r ^ (α : ℝ) * mollifierFirstDerivConst φ * (r / 2)⁻¹ =
        3 * C * mollifierFirstDerivConst φ * r ^ ((α : ℝ) - 1) := by
    rw [Real.rpow_sub hr.1, Real.rpow_one]; have hr_ne : r ≠ 0 := hr.1.ne'; field_simp; ring
  linarith

private lemma exists_dyadic_scale_in_Ioc {R : ℝ} (hδ : 0 < δ) (hδR : δ ≤ R) :
    ∃ m : ℕ, R / 2 < (2 : ℝ) ^ m * δ ∧ (2 : ℝ) ^ m * δ ≤ R := by
  classical
  obtain ⟨k, hk⟩ := exists_nat_gt (R / δ)
  have hex : ∃ n : ℕ, R < (2 : ℝ) ^ n * δ :=
    ⟨k, (div_lt_iff₀ hδ).mp (hk.trans (by exact_mod_cast (Nat.lt_two_pow_self : k < 2 ^ k)))⟩
  let k₀ := Nat.find hex; have hk₀_spec : R < (2 : ℝ) ^ k₀ * δ := Nat.find_spec hex
  have hk₀_ne : k₀ ≠ 0 := fun hk0 ↦ by rw [hk0, pow_zero, one_mul] at hk₀_spec; linarith
  refine ⟨k₀ - 1, ?_, not_lt.mp
    (Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hk₀_ne) zero_lt_one))⟩
  have hsucc : k₀ - 1 + 1 = k₀ := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk₀_ne)
  rw [← hsucc, pow_succ', mul_assoc] at hk₀_spec; linarith

private lemma norm_fderiv_double_radialMollification_le_on_closedBall {x ζ z : E} {R₁ : ℝ}
    (hM_nn : 0 ≤ M) (hC : 0 ≤ C) (hδ₀ : 0 < δ₀) (hδ_pos : 0 < δ)
    (hR₁_pos : 0 < R₁) (hR₁_δ₀ : R₁ ≤ δ₀ / 2) (hR₁_δ₁ : R₁ ≤ δ₁ / 16)
    (hφ_diff : ContDiff ℝ 1 φ) (hφ_nn : ∀ w, 0 ≤ φ w) (hφ_supp : ∀ w, 1 ≤ ‖w‖ → φ w = 0)
    (hφ_int : ∫ w, φ w = 1) (hα1 : α < 1)
    (hv_int : Integrable (Ω.indicator u) volume) (hv_abs : ∀ q : E, |(Ω.indicator u) q| ≤ M)
    (hu_sub : ∀ s > 0, ∀ p ∈ shrunkDomain Ω s, u p ≤ radialMollification φ s u p)
    (hu_bdry : HasBoundaryHolderOnWith κ_b α δ₁ u Ω)
    (h_moll : ∀ s ∈ Ioo 0 δ₀, ∀ p ∈ shrunkDomain Ω s,
      radialMollification φ s u p - u p ≤ C * s ^ (α : ℝ))
    (hx : x ∈ Ω) (hζ_front : ζ ∈ frontier Ω) (hζ_dist : infDist x Ωᶜ = dist x ζ)
    (hδR : δ ≤ min (infDist x Ωᶜ / 4) R₁) (hz_cb : z ∈ closedBall x δ) :
    ‖fderiv ℝ (radialMollification φ δ (radialMollification φ δ (Ω.indicator u))) z‖ ≤
      (max (2 * M * mollifierFirstDerivConst φ * R₁⁻¹ * R₁ ^ (1 - (α : ℝ)))
          ((κ_b : ℝ) * 11 ^ (α : ℝ) * mollifierFirstDerivConst φ) +
        3 * C * mollifierFirstDerivConst φ * (1 - (2 : ℝ) ^ ((α : ℝ) - 1))⁻¹) *
        δ ^ ((α : ℝ) - 1) := by
  let v := Ω.indicator u; let dx := infDist x Ωᶜ; let R := min (dx / 4) R₁
  let C₁ := mollifierFirstDerivConst φ
  let K_top := max (2 * M * C₁ * R₁⁻¹ * R₁ ^ (1 - (α : ℝ))) ((κ_b : ℝ) * 11 ^ (α : ℝ) * C₁)
  let F : ℝ → E → ℝ := fun s ↦ radialMollification φ s (radialMollification φ s v)
  have hC₁_nn : 0 ≤ C₁ := mollifierFirstDerivConst_nonneg φ
  have hφ_cont : Continuous φ := hφ_diff.continuous
  have hα_lt : (α : ℝ) < 1 := by exact_mod_cast hα1
  have hzx : dist z x ≤ δ := mem_closedBall.mp hz_cb
  have hfar : δ ≤ dx / 4 := hδR.trans (min_le_left _ _)
  have hz_inf : 3 / 4 * dx ≤ infDist z Ωᶜ := by
    have htri : dx ≤ infDist z Ωᶜ + dist x z := infDist_le_infDist_add_dist
    rw [dist_comm x z] at htri; linarith
  have hzΩ : z ∈ Ω :=
    closedBall_subset_of_mem_shrunkDomain ⟨hx, Or.inr (by linarith : δ < dx)⟩ hz_cb
  obtain ⟨m, hm_gt, hm_le⟩ := exists_dyadic_scale_in_Ioc hδ_pos hδR
  let s : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k * δ
  have hs_pos : ∀ k, 0 < s k := fun k ↦ mul_pos (by positivity) hδ_pos
  have hs0 : F (s 0) = F δ := by simp [s]
  have hstep : ∀ k < m, ‖fderiv ℝ (F (s (k + 1))) z - fderiv ℝ (F (s k)) z‖ ≤
      (3 * C * C₁) * ((2 : ℝ) ^ (k + 1) * δ) ^ ((α : ℝ) - 1) := fun k hk ↦ by
    have hsk1_le : s (k + 1) ≤ R := (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hk)) hδ_pos.le).trans hm_le
    have hsk1_Ioo : s (k + 1) ∈ Ioo 0 δ₀ := ⟨hs_pos (k + 1),
      (hsk1_le.trans (min_le_right _ _)).trans_lt (hR₁_δ₀.trans_lt (half_lt_self hδ₀))⟩
    have half_eq : s (k + 1) / 2 = s k := by dsimp only [s]; rw [pow_succ']; ring
    simpa only [F, half_eq, s] using norm_fderiv_double_radialMollification_sub_half_le hC
      hsk1_Ioo hφ_diff hφ_supp hv_int hu_sub h_moll
      ⟨hzΩ, Or.inr (by linarith [min_le_left (dx / 4) R₁])⟩
  let sm := s m; have hsm_pos : 0 < sm := hs_pos m
  have hsm_ge_δ : δ ≤ sm := le_mul_of_one_le_left hδ_pos.le (one_le_pow₀ one_le_two)
  have hvsm_loc := (integrable_radialMollification hsm_pos hφ_cont hφ_supp hv_int).locallyIntegrable
  have htop : ‖fderiv ℝ (F sm) z‖ ≤ K_top * δ ^ ((α : ℝ) - 1) := by
    rcases le_or_gt R₁ (dx / 4) with hR_macro | hR_bdry
    · have hR_eq : R = R₁ := min_eq_right hR_macro
      have hsm_gt : R₁ / 2 < sm := hR_eq ▸ hm_gt; have hsm_le : sm ≤ R₁ := hR_eq ▸ hm_le
      have hfd := norm_fderiv_radialMollification_le_of_abs_le_on_closedBall (x := z) hsm_pos
        hφ_supp hφ_diff hvsm_loc fun q _ ↦ abs_radialMollification_le_of_abs_le_on_closedBall
          hsm_pos hφ_nn hφ_supp hφ_int fun p _ ↦ hv_abs p
      have hinv : sm⁻¹ ≤ 2 * R₁⁻¹ := by
        have h1 : sm⁻¹ ≤ (R₁ / 2)⁻¹ := inv_anti₀ (half_pos hR₁_pos) hsm_gt.le
        rwa [inv_div, div_eq_mul_inv] at h1
      have hrpow_one : 1 ≤ R₁ ^ (1 - (α : ℝ)) * δ ^ ((α : ℝ) - 1) := by
        have h1 : (1 : ℝ) = δ ^ (1 - (α : ℝ)) * δ ^ ((α : ℝ) - 1) := by
          rw [← Real.rpow_add hδ_pos, sub_add_sub_cancel, sub_self, Real.rpow_zero]
        exact h1.trans_le (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hδ_pos.le (hsm_ge_δ.trans hsm_le) (by linarith))
          (Real.rpow_nonneg hδ_pos.le _))
      have hc1 : M * C₁ * sm⁻¹ ≤ 2 * M * C₁ * R₁⁻¹ := by
        nlinarith [mul_le_mul_of_nonneg_left hinv (mul_nonneg hM_nn hC₁_nn)]
      have hc2 := mul_le_mul_of_nonneg_left hrpow_one (show 0 ≤ 2 * M * C₁ * R₁⁻¹ by positivity)
      have hchain : M * C₁ * sm⁻¹ ≤
          (2 * M * C₁ * R₁⁻¹ * R₁ ^ (1 - (α : ℝ))) * δ ^ ((α : ℝ) - 1) := by linarith
      exact hfd.trans (hchain.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hδ_pos.le _)))
    · have hR_eq : R = dx / 4 := min_eq_left hR_bdry.le
      have hsm_gt : dx / 8 < sm := by have := hR_eq ▸ hm_gt; linarith
      have hsm_le : sm ≤ dx / 4 := hR_eq ▸ hm_le; have hsm_lt : sm < R₁ := hsm_le.trans_lt hR_bdry
      let g : E → ℝ := fun q ↦ radialMollification φ sm v q - u ζ
      have hg_loc : LocallyIntegrable g volume := hvsm_loc.sub (locallyIntegrable_const _)
      have hg_eq : F sm - (fun _ ↦ u ζ) = radialMollification φ sm g := by
        ext p; exact radialMollification_sub_const hsm_pos hφ_cont hφ_supp hφ_int hvsm_loc
      have hsub_fd := (((contDiff_radialMollification hsm_pos hφ_supp hφ_diff
        hvsm_loc).differentiable one_ne_zero z).hasFDerivAt.sub (hasFDerivAt_const (u ζ) z)).fderiv
      rw [sub_zero] at hsub_fd; rw [hsub_fd.symm.trans (congr_arg (fun h ↦ fderiv ℝ h z) hg_eq)]
      have hg_bdd : ∀ q ∈ closedBall z sm, |g q| ≤ (κ_b : ℝ) * 11 ^ (α : ℝ) * sm ^ (α : ℝ) := by
        intro q hq; have hqz : dist q z ≤ sm := mem_closedBall.mp hq
        rw [show g q = radialMollification φ sm (fun p ↦ v p - u ζ) q from
          radialMollification_sub_const hsm_pos hφ_cont hφ_supp hφ_int hv_int.locallyIntegrable]
        refine abs_radialMollification_le_of_abs_le_on_closedBall hsm_pos hφ_nn hφ_supp hφ_int
          fun p hp ↦ ?_
        have hpq : dist p q ≤ sm := mem_closedBall.mp hp
        have hpx : dist p x ≤ 3 * sm := by linarith [dist_triangle p q x, dist_triangle q z x]
        have hpΩ : p ∈ Ω := notMem_compl_iff.mp (notMem_of_dist_lt_infDist
          ((dist_comm x p).trans_le hpx |>.trans_lt (by linarith : 3 * sm < dx)))
        have hpζ : dist p ζ < 11 * sm := by
          have htri := dist_triangle p x ζ; rw [← hζ_dist] at htri; linarith
        dsimp only [v]; rw [indicator_of_mem hpΩ]
        exact (hu_bdry.abs_sub_le hζ_front hpΩ (hpζ.trans_le (by linarith))).trans
          ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hpζ.le α.coe_nonneg)
            κ_b.coe_nonneg).trans_eq (by rw [Real.mul_rpow (by positivity) hsm_pos.le, mul_assoc]))
      have hfd := norm_fderiv_radialMollification_le_of_abs_le_on_closedBall hsm_pos hφ_supp
        hφ_diff hg_loc hg_bdd
      have heq_rpow : ((κ_b : ℝ) * 11 ^ (α : ℝ) * sm ^ (α : ℝ)) * C₁ * sm⁻¹ =
          ((κ_b : ℝ) * 11 ^ (α : ℝ) * C₁) * sm ^ ((α : ℝ) - 1) := by
        rw [Real.rpow_sub hsm_pos, Real.rpow_one, div_eq_mul_inv]; ring
      have hscale : ((κ_b : ℝ) * 11 ^ (α : ℝ) * sm ^ (α : ℝ)) * C₁ * sm⁻¹ ≤
          ((κ_b : ℝ) * 11 ^ (α : ℝ) * C₁) * δ ^ ((α : ℝ) - 1) := heq_rpow ▸
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hδ_pos hsm_ge_δ (by linarith))
          (by positivity)
      exact hfd.trans (hscale.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hδ_pos.le _)))
  have htel := norm_telescoping_dyadic_le (G := fun k ↦ fderiv ℝ (F (s k)) z)
    (mul_nonneg (mul_nonneg (by positivity) hC) hC₁_nn) hδ_pos hα1 hstep
  rw [hs0] at htel; dsimp only [F, K_top, C₁] at htel htop ⊢; linarith

/-- **Guedj–Kołodziej–Zeriahi interior-to-global Hölder upgrade**: on a bounded open subset
$\Omega \subset E$ of a nontrivial finite-dimensional real inner product space $E$, if
$0 < \alpha < 1$, $u$ is measurable on $\Omega$, bounded on $\overline{\Omega}$, sub-mean-value
($u \le u^\delta$ on $\Omega_\delta$), near-boundary $(\kappa_b, \alpha)$-Hölder, and satisfies
$u^\delta - u \le C\,\delta^\alpha$ on $\Omega_\delta$ for $\delta \in (0, \delta_0)$, then $u$ is
globally $\alpha$-Hölder on $\overline{\Omega}$. -/
theorem exists_holderOnWith_closure_of_radialMollification_sub_le [Nontrivial E]
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hφ_diff : ContDiff ℝ 1 φ) (hφ_nn : ∀ w, 0 ≤ φ w) (hφ_supp : ∀ w, 1 ≤ ‖w‖ → φ w = 0)
    (hφ_int : ∫ w, φ w = 1) (hα0 : 0 < α) (hα1 : α < 1)
    (hu_meas : AEStronglyMeasurable u (volume.restrict Ω)) (hu_bdd : ∀ x ∈ closure Ω, |u x| ≤ M)
    (hu_sub : ∀ s > 0, ∀ x ∈ shrunkDomain Ω s, u x ≤ radialMollification φ s u x)
    (hu_bdry : HasBoundaryHolderOnWith κ_b α δ₁ u Ω) (hC : 0 ≤ C) (hδ₀ : 0 < δ₀)
    (h_moll : ∀ s ∈ Ioo 0 δ₀, ∀ x ∈ shrunkDomain Ω s,
      radialMollification φ s u x - u x ≤ C * s ^ (α : ℝ)) :
    ∃ κ : ℝ≥0, HolderOnWith κ α u (closure Ω) := by
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀Ω⟩
  · exact ⟨0, by simp [HolderOnWith]⟩
  have hM_nn : 0 ≤ M := (abs_nonneg (u x₀)).trans (hu_bdd x₀ (subset_closure hx₀Ω))
  have hΩ_ne_univ : Ω ≠ univ := fun h ↦ NormedSpace.unbounded_univ ℝ E (h ▸ hΩ_bdd)
  have hφ_cont : Continuous φ := hφ_diff.continuous; let v := Ω.indicator u
  have hv_int := integrable_indicator_of_isBounded hΩ_open hΩ_bdd hu_meas hu_bdd
  have hv_abs : ∀ q : E, |v q| ≤ M := fun q ↦ by
    by_cases hq : q ∈ Ω
    · simp [v, hq, hu_bdd q (subset_closure hq)]
    · simp [v, hq, hM_nn]
  let R₁ : ℝ := min (δ₀ / 2) (δ₁ / 16)
  have hR₁_pos : 0 < R₁ := lt_min (half_pos hδ₀) (by linarith [hu_bdry.pos])
  let C₁ : ℝ := mollifierFirstDerivConst φ
  let K_top : ℝ := max (2 * M * C₁ * R₁⁻¹ * R₁ ^ (1 - (α : ℝ))) ((κ_b : ℝ) * 11 ^ (α : ℝ) * C₁)
  let K_grad : ℝ := K_top + 3 * C * C₁ * (1 - (2 : ℝ) ^ ((α : ℝ) - 1))⁻¹
  let K_all : ℝ := max (2 * M * R₁ ^ (-(α : ℝ)))
    (max ((κ_b : ℝ) * (4 ^ (α : ℝ) + 5 ^ (α : ℝ))) (4 * C + K_grad))
  have h_pair : ∀ x ∈ Ω, ∀ y ∈ Ω, infDist x Ωᶜ ≤ infDist y Ωᶜ →
      |u x - u y| ≤ K_all * dist x y ^ (α : ℝ) := by
    intro x hx y hy hdxy; let d := dist x y
    rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ d) with hd0 | hd_pos
    · obtain rfl := dist_eq_zero.mp hd0.symm; simp [Real.zero_rpow (NNReal.coe_pos.mpr hα0).ne']
    rcases le_or_gt R₁ d with hR₁_le | hd_lt_R₁
    · have htri := abs_sub_le (u x) 0 (u y); rw [sub_zero, zero_sub, abs_neg] at htri
      have hosc : |u x - u y| ≤ 2 * M := by
        linarith [hu_bdd x (subset_closure hx), hu_bdd y (subset_closure hy)]
      have h1 : 2 * M = (2 * M * R₁ ^ (-(α : ℝ))) * R₁ ^ (α : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hR₁_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      have hscale := h1.trans_le (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hR₁_pos.le hR₁_le α.coe_nonneg) (by positivity))
      exact hosc.trans (hscale.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg hd_pos.le _)))
    obtain ⟨ζ, hζ_front, hζ_dist⟩ := exists_mem_frontier_infDist_compl_eq_dist hx hΩ_ne_univ
    let dx := infDist x Ωᶜ
    have hdx_pos : 0 < dx :=
      (hΩ_open.isClosed_compl.notMem_iff_infDist_pos (nonempty_compl.mpr hΩ_ne_univ)).mp
        (notMem_compl_iff.mpr hx)
    have hd_lt_δ₁ : d < δ₁ / 16 := hd_lt_R₁.trans_le (min_le_right _ _)
    rcases lt_or_ge (dx / 4) d with hnear | hfar
    · have hxζ : dist x ζ < 4 * d := by rw [← hζ_dist]; linarith
      have hyζ : dist y ζ < 5 * d := by
        have htri := dist_triangle y x ζ; rw [dist_comm y x, ← hζ_dist] at htri; linarith
      have huxζ := (hu_bdry.abs_sub_le hζ_front hx (by linarith)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hxζ.le α.coe_nonneg)
          κ_b.coe_nonneg)
      have huyζ := (hu_bdry.abs_sub_le hζ_front hy (by linarith)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hyζ.le α.coe_nonneg)
          κ_b.coe_nonneg)
      rw [Real.mul_rpow (by positivity) hd_pos.le] at huxζ huyζ
      have hsum : |u x - u y| ≤ ((κ_b : ℝ) * (4 ^ (α : ℝ) + 5 ^ (α : ℝ))) * d ^ (α : ℝ) := by
        have htri := abs_sub_le (u x) (u ζ) (u y); rw [abs_sub_comm (u ζ) (u y)] at htri; linarith
      exact hsum.trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (Real.rpow_nonneg hd_pos.le _))
    · let Fd : E → ℝ := radialMollification φ d (radialMollification φ d v)
      have hd_Ioo : d ∈ Ioo 0 δ₀ :=
        ⟨hd_pos, hd_lt_R₁.trans_le ((min_le_left _ _).trans_lt (half_lt_self hδ₀)).le⟩
      have hgrad_cb : ∀ z ∈ closedBall x d, ‖fderiv ℝ Fd z‖ ≤ K_grad * d ^ ((α : ℝ) - 1) :=
        fun z hz_cb ↦ norm_fderiv_double_radialMollification_le_on_closedBall hM_nn hC hδ₀ hd_pos
          hR₁_pos (min_le_left _ _) (min_le_right _ _) hφ_diff hφ_nn hφ_supp hφ_int hα1 hv_int
          hv_abs hu_sub hu_bdry h_moll hx hζ_front hζ_dist (le_min hfar hd_lt_R₁.le) hz_cb
      have hFd_diff : Differentiable ℝ Fd := (contDiff_radialMollification hd_pos hφ_supp hφ_diff
        (integrable_radialMollification hd_pos hφ_cont hφ_supp hv_int).locallyIntegrable
          ).differentiable one_ne_zero
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ hFd_diff.differentiableAt) hgrad_cb (convex_closedBall x d)
        (mem_closedBall_self hd_pos.le) (mem_closedBall.mpr (dist_comm y x).le)
      rw [Real.norm_eq_abs, abs_sub_comm, ← dist_eq_norm, dist_comm y x] at hmvt
      have hmvt' : |Fd x - Fd y| ≤ K_grad * d ^ (α : ℝ) := hmvt.trans_eq <| by
        change K_grad * d ^ ((α : ℝ) - 1) * d = K_grad * d ^ (α : ℝ)
        rw [mul_assoc, ← Real.rpow_add_one hd_pos.ne', sub_add_cancel]
      have herr_x := abs_double_radialMollification_sub_le hd_Ioo hφ_cont hφ_nn hφ_supp hφ_int
        hv_int hu_sub h_moll ⟨hx, Or.inr (by linarith [hfar, hdx_pos])⟩
      have herr_y := abs_double_radialMollification_sub_le hd_Ioo hφ_cont hφ_nn hφ_supp hφ_int
        hv_int hu_sub h_moll ⟨hy, Or.inr (by linarith [hfar, hdx_pos, hdxy])⟩
      have htri : |u x - u y| ≤ (4 * C + K_grad) * d ^ (α : ℝ) := by
        have h1 := abs_sub_le (u x) (Fd x) (u y); rw [abs_sub_comm (u x) (Fd x)] at h1
        linarith [abs_sub_le (Fd x) (Fd y) (u y)]
      exact htri.trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (Real.rpow_nonneg hd_pos.le _))
  let κ : ℝ≥0 := ⟨K_all, le_max_of_le_left (by positivity)⟩
  refine ⟨κ, (HolderOnWith.of_dist_le fun x hx y hy ↦ ?_).closure_of_hasBoundaryHolderOnWith hα0
    hu_bdry⟩
  rw [Real.dist_eq]
  exact (le_total (infDist x Ωᶜ) (infDist y Ωᶜ)).elim (h_pair x hx y hy) fun hle ↦ by
    rw [abs_sub_comm, dist_comm]; exact h_pair y hy x hx hle

/-- **Guedj–Kołodziej–Zeriahi boundary-to-global Hölder equivalence**: global $\alpha$-Hölder
continuity on $\overline{\Omega}$, $O(\delta^\alpha)$ radial mollification error on $\Omega_\delta$,
and $O(\delta^\alpha)$ ball-supremum translation error on $\Omega_\delta$ are equivalent. -/
theorem holderOnWith_closure_tfae_of_hasBoundaryHolderOnWith [Nontrivial E]
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hφ_diff : ContDiff ℝ 1 φ) (hφ_nn : ∀ w, 0 ≤ φ w) (hφ_supp : ∀ w, 1 ≤ ‖w‖ → φ w = 0)
    (hφ_int : ∫ w, φ w = 1) (hα0 : 0 < α) (hα1 : α < 1)
    (hu_meas : AEStronglyMeasurable u (volume.restrict Ω)) (hu_bdd : ∀ x ∈ closure Ω, |u x| ≤ M)
    (hu_sub : ∀ s > 0, ∀ x ∈ shrunkDomain Ω s, u x ≤ radialMollification φ s u x)
    (hu_bdry : HasBoundaryHolderOnWith κ_b α δ₁ u Ω) :
    List.TFAE [
      ∃ κ : ℝ≥0, HolderOnWith κ α u (closure Ω),
      ∃ C : ℝ, 0 ≤ C ∧ ∃ δ₀ > 0, ∀ s ∈ Ioo 0 δ₀, ∀ x ∈ shrunkDomain Ω s,
        radialMollification φ s u x - u x ≤ C * s ^ (α : ℝ),
      ∃ C' : ℝ, 0 ≤ C' ∧ ∃ δ₀ > 0, ∀ s ∈ Ioo 0 δ₀, ∀ x ∈ shrunkDomain Ω s,
        ballSupTranslate s u x - u x ≤ C' * s ^ (α : ℝ)] := by
  tfae_have 1 → 3 := fun ⟨κ, hκ⟩ ↦
    ⟨κ, κ.coe_nonneg, 1, zero_lt_one, fun s hs x hx ↦
      ballSupTranslate_sub_le_of_holderOnWith hκ hs.1.le hx⟩
  tfae_have 3 → 2 := by
    rintro ⟨C', hC', δ₀, hδ₀, hsup⟩; refine ⟨C', hC', δ₀, hδ₀, fun s hs x hx ↦ ?_⟩
    have hv_int := integrable_indicator_of_isBounded hΩ_open hΩ_bdd hu_meas hu_bdd
    have hcb : closedBall x s ⊆ Ω := closedBall_subset_of_mem_shrunkDomain hx
    have h_ind := (radialMollification_indicator_eq (u := u) hs.1 hφ_supp hx).symm
    have hbdd : BddAbove (u '' closedBall x s) := ⟨M, forall_mem_image.mpr fun z hz ↦
      (le_abs_self _).trans (hu_bdd z (subset_closure (hcb hz)))⟩
    let c₀ := u x + C' * s ^ (α : ℝ)
    have hmono := radialMollification_le_of_le_on_closedBall (u₁ := Ω.indicator u)
      (u₂ := fun _ ↦ c₀) hs.1 hφ_diff.continuous hφ_nn hφ_supp hv_int.locallyIntegrable
      (locallyIntegrable_const c₀) fun z hz ↦ by
        rw [indicator_of_mem (hcb hz)]
        linarith [le_ballSupTranslate_of_mem_closedBall hbdd hz, hsup s hs x hx]
    rw [← h_ind, radialMollification_const_of_integral_eq_one hs.1 hφ_int] at hmono; linarith
  tfae_have 2 → 1 := fun ⟨C, hC, δ₀, hδ₀, hmoll⟩ ↦
    exists_holderOnWith_closure_of_radialMollification_sub_le hΩ_open hΩ_bdd hφ_diff hφ_nn
      hφ_supp hφ_int hα0 hα1 hu_meas hu_bdd hu_sub hu_bdry hC hδ₀ hmoll
  tfae_finish

/-! ### Section 3: Strict subharmonic witness and active non-vacuity realization -/

/-- Strict sub-mean-value property $\|x\|^2 < u^\delta(x)$ of $u(x) = \|x\|^2$ against
`MeasureTheory.normalizedRadialBump` on a nontrivial finite-dimensional inner product space. -/
theorem norm_sq_lt_radialMollification_normalizedRadialBump [Nontrivial E] (hδ : 0 < δ) (x : E) :
    ‖x‖ ^ 2 < radialMollification normalizedRadialBump δ (fun z : E ↦ ‖z‖ ^ 2) x := by
  let ψ : E → ℝ := rescaledMollifier normalizedRadialBump δ
  let negE : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have hφ_cont : Continuous (normalizedRadialBump : E → ℝ) :=
    (contDiff_normalizedRadialBump (n := 0)).continuous
  have hψ_cont : Continuous ψ :=
    (contDiff_rescaledMollifier δ (contDiff_normalizedRadialBump (n := 0))).continuous
  have hψ_nn : ∀ y, 0 ≤ ψ y := rescaledMollifier_nonneg hδ.le normalizedRadialBump_nonneg
  have hψ_even : ∀ y, ψ (-y) = ψ y :=
    rescaledMollifier_comp_linearIsometryEquiv δ negE normalizedRadialBump_neg
  have hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → normalizedRadialBump w = 0 :=
    fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm
  have hsq_loc : LocallyIntegrable (fun z : E ↦ ‖z‖ ^ 2) volume :=
    (continuous_norm.pow 2).locallyIntegrable
  have hint_sub := integrable_mul_rescaledMollifier_of_locallyIntegrable hδ hφ_cont hφ_supp
    hsq_loc x
  have hemb := negE.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hint_add : Integrable (fun y : E ↦ ‖x + y‖ ^ 2 * ψ y) volume :=
    ((negE.measurePreserving.integrable_comp_emb hemb).mpr hint_sub).congr
      (Eventually.of_forall fun y ↦ by
        change ‖x - (-y)‖ ^ 2 * ψ (-y) = ‖x + y‖ ^ 2 * ψ y; rw [sub_neg_eq_add, hψ_even])
  have hint_const : Integrable (fun y : E ↦ ‖x‖ ^ 2 * ψ y) volume :=
    integrable_mul_rescaledMollifier_of_locallyIntegrable (u := fun _ ↦ ‖x‖ ^ 2) hδ hφ_cont
      hφ_supp (locallyIntegrable_const (‖x‖ ^ 2)) x
  have hint_norm : Integrable (fun y : E ↦ ‖y‖ ^ 2 * ψ y) volume :=
    (integrable_mul_rescaledMollifier_of_locallyIntegrable hδ hφ_cont hφ_supp hsq_loc 0).congr
      (Eventually.of_forall fun y ↦ by dsimp only; rw [zero_sub, norm_neg])
  have heq_neg : ∫ y : E, ‖x + y‖ ^ 2 * ψ y = ∫ y : E, ‖x - y‖ ^ 2 * ψ y := by
    rw [← negE.measurePreserving.integral_comp hemb]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      change ‖x + (-y)‖ ^ 2 * ψ (-y) = ‖x - y‖ ^ 2 * ψ y; rw [← sub_eq_add_neg, hψ_even])
  have hconst_eq : ∫ y : E, ‖x‖ ^ 2 * ψ y = ‖x‖ ^ 2 := by
    have hc := radialMollification_const_of_integral_eq_one hδ integral_normalizedRadialBump
      (‖x‖ ^ 2) x
    rwa [radialMollification_apply] at hc
  have hint_avg : Integrable
      (fun y : E ↦ (1 / 2 : ℝ) * (‖x - y‖ ^ 2 * ψ y + ‖x + y‖ ^ 2 * ψ y)) volume :=
    (hint_sub.add hint_add).const_mul (1 / 2)
  have hdiff : radialMollification normalizedRadialBump δ (fun z : E ↦ ‖z‖ ^ 2) x - ‖x‖ ^ 2 =
      ∫ y : E, ‖y‖ ^ 2 * ψ y := by
    rw [radialMollification_apply]
    change (∫ y : E, ‖x - y‖ ^ 2 * ψ y) - ‖x‖ ^ 2 = ∫ y : E, ‖y‖ ^ 2 * ψ y
    have havg : ∫ y : E, ‖x - y‖ ^ 2 * ψ y =
        ∫ y : E, (1 / 2 : ℝ) * (‖x - y‖ ^ 2 * ψ y + ‖x + y‖ ^ 2 * ψ y) := by
      rw [integral_const_mul, integral_add hint_sub hint_add, heq_neg]; ring
    rw [havg, ← hconst_eq, ← integral_sub hint_avg hint_const]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [show (1 / 2 : ℝ) * (‖x - y‖ ^ 2 * ψ y + ‖x + y‖ ^ 2 * ψ y) - ‖x‖ ^ 2 * ψ y =
      ((1 / 2 : ℝ) * (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) - ‖x‖ ^ 2) * ψ y by ring,
      parallelogram_law_with_norm ℝ x y]; ring
  suffices hpos : 0 < ∫ y : E, ‖y‖ ^ 2 * ψ y by linarith
  refine lt_of_le_of_ne (integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hψ_nn y)) fun h0 ↦ ?_
  have hψ0 : 0 < ψ 0 := by
    dsimp only [ψ]; rw [rescaledMollifier_apply, smul_zero]
    exact mul_pos (Real.rpow_pos_of_pos hδ _) normalizedRadialBump_pos_at_zero
  obtain ⟨r, hr, hr_pos⟩ := Metric.mem_nhds_iff.mp
    (hψ_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hψ0))
  obtain ⟨v, hv⟩ := exists_ne (0 : E); have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let y₀ : E := ((r / 2) * ‖v‖⁻¹) • v
  have hy₀_norm : ‖y₀‖ = r / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ hv_pos.ne',
      mul_one]
  have hy₀_pos : 0 < ‖y₀‖ ^ 2 * ψ y₀ := mul_pos (by rw [hy₀_norm]; positivity)
    (hr_pos (by rw [mem_ball_zero_iff, hy₀_norm]; linarith))
  have hae := (integral_eq_zero_iff_of_nonneg (fun y ↦ mul_nonneg (sq_nonneg _) (hψ_nn y))
    hint_norm).mp h0.symm
  have hy₀_zero : ‖y₀‖ ^ 2 * ψ y₀ = 0 := congr_fun ((Continuous.ae_eq_iff_eq volume
    ((continuous_norm.pow 2).mul hψ_cont) continuous_const).mp hae) y₀
  linarith

/-- Active non-vacuity witness for
`MeasureTheory.holderOnWith_closure_tfae_of_hasBoundaryHolderOnWith` ($0 < \alpha < 1$) via
$u(x) = \|x\|^2$ on $B_1(0)$ with strict sub-mean-value inequality $u < u^\delta$. -/
theorem exists_strict_submean_boundaryHolder_witness [Nontrivial E]
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ (Ω : Set E) (φ u : E → ℝ), IsOpen Ω ∧ IsBounded Ω ∧ Ω.Nonempty ∧
      ContDiff ℝ 1 φ ∧ (∀ w, 0 ≤ φ w) ∧ (∀ w, 1 ≤ ‖w‖ → φ w = 0) ∧ (∫ w, φ w = 1) ∧
      AEStronglyMeasurable u (volume.restrict Ω) ∧ (∀ x ∈ closure Ω, |u x| ≤ 1) ∧
      (∀ s > 0, ∀ x : E, u x < radialMollification φ s u x) ∧ HasBoundaryHolderOnWith 2 α 1 u Ω ∧
      (∃ κ : ℝ≥0, HolderOnWith κ α u (closure Ω)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∃ δ₀ > 0, ∀ s ∈ Ioo 0 δ₀, ∀ x ∈ shrunkDomain Ω s,
        radialMollification φ s u x - u x ≤ C * s ^ (α : ℝ)) ∧
      (∃ C' : ℝ, 0 ≤ C' ∧ ∃ δ₀ > 0, ∀ s ∈ Ioo 0 δ₀, ∀ x ∈ shrunkDomain Ω s,
        ballSupTranslate s u x - u x ≤ C' * s ^ (α : ℝ)) := by
  let Ω : Set E := ball 0 1; let φ : E → ℝ := normalizedRadialBump; let u : E → ℝ := fun x ↦ ‖x‖ ^ 2
  have hu_cont : Continuous u := continuous_norm.pow 2
  have hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0 := fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm
  have hu_bdd : ∀ x ∈ closure Ω, |u x| ≤ 1 := fun x hx ↦ by
    have hle : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hx)
    dsimp only [u]; rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [norm_nonneg x]
  have hu_lip : HolderOnWith 2 1 u (closure Ω) := HolderOnWith.of_dist_le fun x hx y hy ↦ by
    have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hx)
    have hy1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hy)
    rw [Real.dist_eq, NNReal.coe_one, Real.rpow_one, NNReal.coe_ofNat]
    have hfac : ‖x‖ ^ 2 - ‖y‖ ^ 2 = (‖x‖ + ‖y‖) * (‖x‖ - ‖y‖) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (by positivity)]
    have hnorm : |‖x‖ - ‖y‖| ≤ dist x y := dist_eq_norm x y ▸ abs_norm_sub_norm_le x y
    nlinarith [abs_nonneg (‖x‖ - ‖y‖)]
  have hu_bdry : HasBoundaryHolderOnWith 2 α 1 u Ω := by
    simpa using (hu_lip.hasBoundaryHolderOnWith zero_lt_one).mono_exponent hα1.le
  have hu_holder_α : ∃ κ : ℝ≥0, HolderOnWith κ α u (closure Ω) :=
    ⟨_, HolderOnWith.of_le_of_dist_le (s := closure Ω) (f := u) (K := 2) (D := 2) (δ := 1)
      (β := 1) (γ := α) (fun x hx y hy _ ↦ hu_lip.dist_le hx hy) (fun x hx y hy ↦ by
        rw [Real.dist_eq, NNReal.coe_ofNat]
        have htri := abs_sub_le (u x) 0 (u y); rw [sub_zero, zero_sub, abs_neg] at htri
        linarith [hu_bdd x hx, hu_bdd y hy]) hα1.le zero_lt_one⟩
  have htfae := holderOnWith_closure_tfae_of_hasBoundaryHolderOnWith (Ω := Ω) (φ := φ) (u := u)
    isOpen_ball isBounded_ball contDiff_normalizedRadialBump normalizedRadialBump_nonneg hφ_supp
    integral_normalizedRadialBump hα0 hα1 hu_cont.aestronglyMeasurable hu_bdd
    (fun s hs x _ ↦ (norm_sq_lt_radialMollification_normalizedRadialBump hs x).le) hu_bdry
  have h12 := (htfae _ (List.Mem.head _) _ (List.Mem.tail _ (List.Mem.head _))).mp hu_holder_α
  have h13 := (htfae _ (List.Mem.head _) _
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))).mp hu_holder_α
  exact ⟨Ω, φ, u, isOpen_ball, isBounded_ball, ⟨0, mem_ball_self zero_lt_one⟩,
    contDiff_normalizedRadialBump, normalizedRadialBump_nonneg, hφ_supp,
    integral_normalizedRadialBump, hu_cont.aestronglyMeasurable, hu_bdd,
    fun s hs x ↦ norm_sq_lt_radialMollification_normalizedRadialBump hs x, hu_bdry,
    hu_holder_α, h12, h13⟩
end BoundaryToGlobalHolder
end MeasureTheory
