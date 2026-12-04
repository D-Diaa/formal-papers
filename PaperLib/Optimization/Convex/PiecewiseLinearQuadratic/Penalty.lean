module

public import PaperLib.Optimization.MonotoneOperator.PolyhedralMultifunction
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.Analysis.Convex.Recession.Basic

import PaperLib.Analysis.Convex.FenchelRockafellar
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Affine.AsymptoticCone
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Convex Piecewise Linear–Quadratic Penalties and Recession Qualification

Foundational variational-analytic theory for convex piecewise linear–quadratic (CPLQ) penalties
$$\theta_{\mathcal{P}, B}(y) = \sup_{z \in \mathcal{P}}
  \left\{\langle y, z \rangle - \frac{1}{2}\langle B z, z \rangle\right\}$$
on finite-dimensional real inner product spaces:

1. **CPLQ penalties and Fenchel conjugacy (`PaperLib.Optimization.pwlQuadPenalty`,
   `PaperLib.Optimization.pwlQuadPenaltyConj`)**: extended-real conjugate representation
   $\theta_{\mathcal{P}, B}^*(z) = \iota_{\mathcal{P}}(z) + \frac{1}{2}\langle B z, z \rangle$,
   subtype supremum formula, Fenchel–Moreau biconjugacy, and Moreau–Rockafellar subdifferential
   calculus $\partial \theta_{\mathcal{P}, B}^*(z) = N_{\mathcal{P}}(z) + B z$.
2. **Subdifferential polyhedrality and active normal cones**: graph polyhedrality of
   $\partial \theta_{\mathcal{P}, B}^*$ and $\partial \theta_{\mathcal{P}, B}$ via Robinson's
   polyhedral multifunction calculus, and active-constraint conical hull representation of normal
   cones to finite half-space polyhedra.
3. **Global finiteness and continuity under recession qualification**: using Mathlib's
   `asymptoticCone ℝ P` and TauCeti's `Set.recessionCone ℝ P`, under
   $\mathcal{P}^\infty \cap \mathrm{Ker}\, B = \{0\}$, $\theta_{\mathcal{P}, B}$ is everywhere
   finite-valued, convex, and globally continuous on $E$, illustrated by positive Huber-type and
   unbounded ray counterexample witnesses on $\mathbb{R}$.

## Main definitions

- `PaperLib.Optimization.pwlQuadPenaltyConj`: extended-real conjugate quadratic functional
  $\theta_{\mathcal{P}, B}^*(z) = \iota_{\mathcal{P}}(z) + \frac{1}{2}\langle B z, z \rangle$.
- `PaperLib.Optimization.pwlQuadPenalty`: convex piecewise linear–quadratic penalty
  $\theta_{\mathcal{P}, B}$ defined as the Fenchel conjugate of `pwlQuadPenaltyConj`.

## Main results

- CPLQ penalty & conjugacy: `PaperLib.Optimization.pwlQuadPenaltyConj_def`,
  `PaperLib.Optimization.pwlQuadPenaltyConj_apply`,
  `PaperLib.Optimization.pwlQuadPenaltyConj_of_mem`,
  `PaperLib.Optimization.pwlQuadPenaltyConj_of_notMem`,
  `PaperLib.Optimization.pwlQuadPenaltyConj_ne_bot`,
  `PaperLib.Optimization.isProperPotential_pwlQuadPenaltyConj`,
  `PaperLib.Optimization.pwlQuadPenalty_def`, `PaperLib.Optimization.pwlQuadPenalty_apply`,
  `PaperLib.Optimization.pwlQuadPenalty_eq_iSup_subtype`,
  `PaperLib.Optimization.pwlQuadPenalty_ne_bot`,
  `PaperLib.Optimization.convex_epigraph_pwlQuadPenalty`,
  `PaperLib.Optimization.lowerSemicontinuous_pwlQuadPenalty`,
  `PaperLib.Optimization.fenchelConjugate_pwlQuadPenalty_eq`,
  `PaperLib.Optimization.erealSubdifferential_pwlQuadPenaltyConj`.
- Polyhedrality & active normal cones:
  `PaperLib.Optimization.isPolyhedralMultifunction_erealSubdifferential_pwlQuadPenaltyConj`,
  `PaperLib.Optimization.isPolyhedralMultifunction_erealSubdifferential_pwlQuadPenalty`,
  `PaperLib.Optimization.normalCone_halfspaceInter`.
- Qualification, finiteness & continuity:
  `PaperLib.Optimization.pwlQuadPenalty_ne_top_of_recession_disjoint_ker`,
  `PaperLib.Optimization.pwlQuadPenalty_eq_coe_toReal`,
  `PaperLib.Optimization.convexOn_toReal_pwlQuadPenalty_of_recession_disjoint_ker`,
  `PaperLib.Optimization.continuous_toReal_pwlQuadPenalty_of_recession_disjoint_ker`,
  `PaperLib.Optimization.continuous_toReal_pwlQuadPenalty_of_recessionCone_disjoint_ker`,
  `PaperLib.Optimization.asymptoticCone_inter_ker_eq_zero_of_isCompact`,
  `PaperLib.Optimization.asymptoticCone_inter_ker_eq_zero_of_ker_eq_bot`,
  `PaperLib.Optimization.continuous_toReal_pwlQuadPenalty_of_isCompact`,
  `PaperLib.Optimization.continuous_toReal_pwlQuadPenalty_of_injective`.
- Witnesses: `PaperLib.Optimization.asymptoticCone_Icc_inter_ker_id`,
  `PaperLib.Optimization.toReal_pwlQuadPenalty_Icc_id`,
  `PaperLib.Optimization.continuous_toReal_pwlQuadPenalty_Icc_id`,
  `PaperLib.Optimization.isPolyhedralMultifunction_erealSubdifferential_pwlQuadPenalty_Icc_id`,
  `PaperLib.Optimization.asymptoticCone_Ici_zero`,
  `PaperLib.Optimization.asymptoticCone_Ici_zero_inter_ker_zero`,
  `PaperLib.Optimization.pwlQuadPenalty_Ici_zero_zero_one_eq_top`.

## References

- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer, 1998,
  DOI:10.1007/978-3-642-02431-3.
- R. T. Rockafellar, *Conjugate Duality and Optimization*, Society for Industrial and Applied
  Mathematics, 1974, DOI:10.1137/1.9781611970524.
- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  DOI:10.1515/9781400873173.
-/

public section

open Bornology Filter Metric Set
open scoped InnerProductSpace Topology

namespace PaperLib.Optimization

open _root_.Optimization

private lemma mem_asymptoticCone_of_tendsto_inv_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {P : Set E} {x : ℕ → E} {t : ℕ → ℝ} {d : E}
    (hx : ∀ k, x k ∈ P) (ht : ∀ k, 0 < t k) (ht0 : Filter.Tendsto t Filter.atTop (𝓝 0))
    (htx : Filter.Tendsto (fun k ↦ t k • x k) Filter.atTop (𝓝 d)) :
    d ∈ asymptoticCone ℝ P := by
  rw [_root_.mem_asymptoticCone_iff]
  have hinv : Filter.Tendsto (fun k ↦ (t k)⁻¹) Filter.atTop Filter.atTop :=
    Filter.Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht0
        (Filter.Eventually.of_forall ht))
  have hcomb := hinv.atTop_smul_nhds_tendsto_asymptoticNhds htx
  refine hcomb.frequently (Filter.Eventually.frequently (Filter.Eventually.of_forall fun k ↦ ?_))
  simpa [smul_smul, inv_mul_cancel₀ (ht k).ne', one_smul] using hx k

/-! ### CPLQ Penalties and Extended-Real Conjugates -/

section CPLQPenaltyDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The extended-real convex conjugate functional
$\theta_{\mathcal{P}, B}^*(z) := \iota_{\mathcal{P}}(z) + \frac{1}{2}\langle B z, z \rangle$
associated with a set $\mathcal{P} \subseteq E$ and continuous linear operator $B : E \to_L E$.
-/
noncomputable def pwlQuadPenaltyConj (P : Set E) (B : E →L[ℝ] E) (z : E) : EReal :=
  erealIndicator P z + (((1 / 2 : ℝ) * ⟪B z, z⟫_ℝ : ℝ) : EReal)

/-- Definitional unfolding of `PaperLib.Optimization.pwlQuadPenaltyConj`. -/
theorem pwlQuadPenaltyConj_def (P : Set E) (B : E →L[ℝ] E) (z : E) :
    pwlQuadPenaltyConj P B z =
      erealIndicator P z + (((1 / 2 : ℝ) * ⟪B z, z⟫_ℝ : ℝ) : EReal) := by rfl

/-- Evaluation formula for `PaperLib.Optimization.pwlQuadPenaltyConj`. -/
@[simp, grind =] theorem pwlQuadPenaltyConj_apply (P : Set E) (B : E →L[ℝ] E) (z : E) :
    pwlQuadPenaltyConj P B z =
      erealIndicator P z + (((1 / 2 : ℝ) * ⟪B z, z⟫_ℝ : ℝ) : EReal) := by rfl

/-- On `P`, `PaperLib.Optimization.pwlQuadPenaltyConj P B z` evaluates to
`(((1 / 2 : ℝ) * ⟪B z, z⟫_ℝ : ℝ) : EReal)`. -/
theorem pwlQuadPenaltyConj_of_mem {P : Set E} (B : E →L[ℝ] E) {z : E} (hz : z ∈ P) :
    pwlQuadPenaltyConj P B z = (((1 / 2 : ℝ) * ⟪B z, z⟫_ℝ : ℝ) : EReal) := by
  rw [pwlQuadPenaltyConj_apply, erealIndicator_of_mem hz, zero_add]

/-- Outside `P`, `PaperLib.Optimization.pwlQuadPenaltyConj P B z` evaluates to `⊤`. -/
theorem pwlQuadPenaltyConj_of_notMem {P : Set E} (B : E →L[ℝ] E) {z : E} (hz : z ∉ P) :
    pwlQuadPenaltyConj P B z = ⊤ := by
  rw [pwlQuadPenaltyConj_apply, erealIndicator_of_notMem hz, EReal.top_add_coe]

/-- `PaperLib.Optimization.pwlQuadPenaltyConj` never attains `⊥`. -/
theorem pwlQuadPenaltyConj_ne_bot (P : Set E) (B : E →L[ℝ] E) (z : E) :
    pwlQuadPenaltyConj P B z ≠ ⊥ := by
  by_cases hz : z ∈ P
  · rw [pwlQuadPenaltyConj_of_mem B hz]
    exact EReal.coe_ne_bot _
  · rw [pwlQuadPenaltyConj_of_notMem B hz]
    exact top_ne_bot

/-- When `P` is nonempty, `PaperLib.Optimization.pwlQuadPenaltyConj P B` is a proper
potential. -/
theorem isProperPotential_pwlQuadPenaltyConj {P : Set E} (hPne : P.Nonempty) (B : E →L[ℝ] E) :
    VariationalAnalysis.IsProperPotential (pwlQuadPenaltyConj P B) := by
  obtain ⟨z₀, hz₀⟩ := hPne
  exact ⟨pwlQuadPenaltyConj_ne_bot P B, z₀,
    by rw [pwlQuadPenaltyConj_of_mem B hz₀]; exact EReal.coe_ne_top _⟩

/-- The Rockafellar–Wets convex piecewise linear–quadratic (CPLQ) penalty
$$\theta_{\mathcal{P}, B}(y) := \sup_{z \in \mathcal{P}}
  \left\{ \langle y, z \rangle - \frac{1}{2}\langle B z, z \rangle \right\},$$
defined as the Fenchel conjugate of `PaperLib.Optimization.pwlQuadPenaltyConj P B`. -/
noncomputable def pwlQuadPenalty (P : Set E) (B : E →L[ℝ] E) (y : E) : EReal :=
  TauCeti.fenchelConjugate (innerₗ E) (pwlQuadPenaltyConj P B) y

/-- Definitional unfolding of `PaperLib.Optimization.pwlQuadPenalty`. -/
theorem pwlQuadPenalty_def (P : Set E) (B : E →L[ℝ] E) (y : E) :
    pwlQuadPenalty P B y =
      TauCeti.fenchelConjugate (innerₗ E) (pwlQuadPenaltyConj P B) y := by rfl

/-- Supremum representation of `PaperLib.Optimization.pwlQuadPenalty` over the ambient space
`E`. -/
theorem pwlQuadPenalty_apply (P : Set E) (B : E →L[ℝ] E) (y : E) :
    pwlQuadPenalty P B y = ⨆ z : E, ((⟪y, z⟫_ℝ : EReal) - pwlQuadPenaltyConj P B z) := by
  rw [pwlQuadPenalty_def, TauCeti.fenchelConjugate_apply]
  refine iSup_congr fun z ↦ ?_
  rw [innerₗ_apply_apply, real_inner_comm]

/-- Subtype supremum representation of `PaperLib.Optimization.pwlQuadPenalty` over `z : P`. -/
theorem pwlQuadPenalty_eq_iSup_subtype (P : Set E) (B : E →L[ℝ] E) (y : E) :
    pwlQuadPenalty P B y =
      ⨆ z : P, (((⟪y, z.1⟫_ℝ - (1 / 2 : ℝ) * ⟪B z.1, z.1⟫_ℝ : ℝ) : EReal)) := by
  refine le_antisymm ?_ ?_
  · rw [pwlQuadPenalty_apply]
    refine iSup_le fun z ↦ ?_
    by_cases hz : z ∈ P
    · refine le_trans ?_ (le_iSup _ ⟨z, hz⟩)
      rw [pwlQuadPenaltyConj_of_mem B hz, ← EReal.coe_sub]
    · rw [pwlQuadPenaltyConj_of_notMem B hz, EReal.sub_top]
      exact bot_le
  · refine iSup_le fun z ↦ ?_
    rw [pwlQuadPenalty_apply]
    refine le_trans ?_ (le_iSup _ z.1)
    rw [pwlQuadPenaltyConj_of_mem B z.2, ← EReal.coe_sub]

/-- When `P` is nonempty, `PaperLib.Optimization.pwlQuadPenalty P B y` never attains `⊥`. -/
theorem pwlQuadPenalty_ne_bot {P : Set E} (hPne : P.Nonempty) (B : E →L[ℝ] E) (y : E) :
    pwlQuadPenalty P B y ≠ ⊥ := by
  obtain ⟨z₀, hz₀⟩ := hPne
  rw [pwlQuadPenalty_def]
  refine TauCeti.fenchelConjugate_ne_bot (innerₗ E) (x := z₀) ?_ y
  rw [pwlQuadPenaltyConj_of_mem B hz₀]
  exact EReal.coe_ne_top _

/-- The real epigraph of `PaperLib.Optimization.pwlQuadPenalty P B` is always convex. -/
theorem convex_epigraph_pwlQuadPenalty (P : Set E) (B : E →L[ℝ] E) :
    Convex ℝ {p : E × ℝ | pwlQuadPenalty P B p.1 ≤ p.2} :=
  TauCeti.convex_epigraph_fenchelConjugate (innerₗ E) (pwlQuadPenaltyConj P B)

/-- `PaperLib.Optimization.pwlQuadPenalty P B` is always lower semicontinuous. -/
theorem lowerSemicontinuous_pwlQuadPenalty (P : Set E) (B : E →L[ℝ] E) :
    LowerSemicontinuous (pwlQuadPenalty P B) :=
  TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ (pwlQuadPenaltyConj P B)

end CPLQPenaltyDefs

/-! ### Fenchel Biconjugacy, Subdifferential Calculus, and Polyhedrality -/

section ConjugacyAndSubdifferential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def quadForm (B : E →L[ℝ] E) (z : E) : ℝ :=
  (1 / 2 : ℝ) * ⟪B z, z⟫_ℝ

private lemma continuous_quadForm (B : E →L[ℝ] E) : Continuous (quadForm B) := by
  unfold quadForm
  fun_prop

private lemma quadForm_sub_identity {B : E →L[ℝ] E} (hBsymm : B.toLinearMap.IsSymmetric)
    (x y : E) :
    quadForm B y - (quadForm B x + ⟪B x, y - x⟫_ℝ) = quadForm B (y - x) := by
  unfold quadForm
  have hsym : ⟪B y, x⟫_ℝ = ⟪B x, y⟫_ℝ := by
    rw [hBsymm.apply_clm y x, real_inner_comm]
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsym]
  ring

private lemma convexOn_quadForm {B : E →L[ℝ] E} (hBsymm : B.toLinearMap.IsSymmetric)
    (hBpsd : ∀ z : E, 0 ≤ ⟪B z, z⟫_ℝ) :
    ConvexOn ℝ Set.univ (quadForm B) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z : E := a • x + b • y
  have hx : 0 ≤ quadForm B x - (quadForm B z + ⟪B z, x - z⟫_ℝ) := by
    rw [quadForm_sub_identity hBsymm z x]
    exact mul_nonneg (by norm_num) (hBpsd (x - z))
  have hy : 0 ≤ quadForm B y - (quadForm B z + ⟪B z, y - z⟫_ℝ) := by
    rw [quadForm_sub_identity hBsymm z y]
    exact mul_nonneg (by norm_num) (hBpsd (y - z))
  have hlin : a * ⟪B z, x - z⟫_ℝ + b * ⟪B z, y - z⟫_ℝ = 0 := by
    have hzero : a • (x - z) + b • (y - z) = 0 := by
      dsimp only [z]
      calc a • (x - (a • x + b • y)) + b • (y - (a • x + b • y))
          = (a • x + b • y) - (a + b) • (a • x + b • y) := by module
        _ = 0 := by rw [hab, one_smul, sub_self]
    calc a * ⟪B z, x - z⟫_ℝ + b * ⟪B z, y - z⟫_ℝ
        = ⟪B z, a • (x - z) + b • (y - z)⟫_ℝ := by
            rw [inner_add_right, inner_smul_right, inner_smul_right]
      _ = ⟪B z, 0⟫_ℝ := by rw [hzero]
      _ = 0 := inner_zero_right _
  have ha_mul : 0 ≤ a * (quadForm B x - (quadForm B z + ⟪B z, x - z⟫_ℝ)) :=
    mul_nonneg ha hx
  have hb_mul : 0 ≤ b * (quadForm B y - (quadForm B z + ⟪B z, y - z⟫_ℝ)) :=
    mul_nonneg hb hy
  have hcomb : 0 ≤ a * quadForm B x + b * quadForm B y - (a + b) * quadForm B z := by
    linarith
  rw [hab, one_mul] at hcomb
  simp only [smul_eq_mul]
  linarith

private lemma erealSubdifferential_quadForm_eq_singleton {B : E →L[ℝ] E}
    (hBsymm : B.toLinearMap.IsSymmetric) (hBpsd : ∀ z : E, 0 ≤ ⟪B z, z⟫_ℝ) (z : E) :
    erealSubdifferential (fun w : E ↦ (quadForm B w : EReal)) z = {B z} := by
  ext v
  rw [erealSubdifferential_def, TauCeti.mem_subdifferential_coe_iff, Set.mem_singleton_iff]
  constructor
  · intro hv
    let d : E := v - B z
    let M : ℝ := quadForm B d
    have hM : 0 ≤ M := mul_nonneg (by norm_num) (hBpsd d)
    have hnorm_le : ‖d‖ ^ 2 ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let t : ℝ := ε / (M + 1)
      have ht : 0 < t := div_pos hε (by positivity)
      have hy := hv (z + t • d)
      rw [add_sub_cancel_left, innerₗ_apply_apply, real_inner_smul_left] at hy
      have hid := quadForm_sub_identity hBsymm z (z + t • d)
      rw [add_sub_cancel_left, inner_smul_right] at hid
      have hquad_scale : quadForm B (t • d) = t ^ 2 * M := by
        dsimp only [M]
        unfold quadForm
        rw [map_smul, real_inner_smul_left, real_inner_smul_right]
        ring
      rw [hquad_scale] at hid
      have hd_inner : ⟪d, v⟫_ℝ - ⟪B z, d⟫_ℝ = ‖d‖ ^ 2 := by
        rw [real_inner_comm d (B z), ← inner_sub_right, real_inner_self_eq_norm_sq]
      have hmul : t * ‖d‖ ^ 2 = t * ⟪d, v⟫_ℝ - t * ⟪B z, d⟫_ℝ := by
        rw [← mul_sub, hd_inner]
      have htd : t * ‖d‖ ^ 2 ≤ t ^ 2 * M := by linarith
      have hdiv : ‖d‖ ^ 2 ≤ t * M :=
        le_of_mul_le_mul_left (by nlinarith [htd]) ht
      have htM : t * M ≤ ε := by
        dsimp only [t]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < M + 1)]
        nlinarith
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm_le (sq_nonneg _))))
  · rintro rfl y
    rw [innerₗ_apply_apply, real_inner_comm]
    have hid := quadForm_sub_identity hBsymm z y
    have hnn : 0 ≤ quadForm B (y - z) := mul_nonneg (by norm_num) (hBpsd (y - z))
    linarith

private lemma eq_zero_of_isSymmetric_of_nonneg_of_inner_eq_zero {B : E →L[ℝ] E}
    (hBsymm : B.toLinearMap.IsSymmetric) (hBpsd : ∀ w : E, 0 ≤ ⟪B w, w⟫_ℝ)
    {d : E} (hd : ⟪B d, d⟫_ℝ = 0) : B d = 0 := by
  let w : E := B d
  let M : ℝ := ⟪B w, w⟫_ℝ + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (hBpsd w) zero_lt_one
  let s : ℝ := -(‖w‖ ^ 2) / M
  have hpos := hBpsd (d + s • w)
  have hexp : ⟪B (d + s • w), d + s • w⟫_ℝ =
      ⟪B d, d⟫_ℝ + 2 * s * ‖w‖ ^ 2 + s ^ 2 * ⟪B w, w⟫_ℝ := by
    have hwd : ⟪B w, d⟫_ℝ = ‖w‖ ^ 2 := by
      rw [hBsymm.apply_clm w d, real_inner_comm, real_inner_self_eq_norm_sq]
    have hdw : ⟪B d, w⟫_ℝ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, hwd, hdw]
    ring
  rw [hexp, hd, zero_add] at hpos
  have hsM : s * M = -(‖w‖ ^ 2) := div_mul_cancel₀ _ hM.ne'
  have hBw : s ^ 2 * ⟪B w, w⟫_ℝ ≤ -s * ‖w‖ ^ 2 := by
    have hle : ⟪B w, w⟫_ℝ ≤ M := by linarith
    calc s ^ 2 * ⟪B w, w⟫_ℝ ≤ s ^ 2 * M := mul_le_mul_of_nonneg_left hle (sq_nonneg s)
      _ = s * (s * M) := by ring
      _ = -s * ‖w‖ ^ 2 := by rw [hsM]; ring
  have hsw : 0 ≤ s * ‖w‖ ^ 2 := by linarith
  have hnum : s * ‖w‖ ^ 2 = -(‖w‖ ^ 2 * ‖w‖ ^ 2) / M := by
    dsimp only [s]; ring
  rw [hnum, le_div_iff₀ hM, zero_mul] at hsw
  have hw2 : ‖w‖ ^ 2 = 0 := by nlinarith [sq_nonneg (‖w‖ ^ 2)]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hw2)

private lemma convex_epigraph_pwlQuadPenaltyConj {P : Set E} (hPconv : Convex ℝ P)
    {B : E →L[ℝ] E} (hBsymm : B.toLinearMap.IsSymmetric) (hBpsd : ∀ z : E, 0 ≤ ⟪B z, z⟫_ℝ) :
    Convex ℝ {p : E × ℝ | pwlQuadPenaltyConj P B p.1 ≤ p.2} := by
  have hq : ConvexOn ℝ Set.univ (quadForm B) := convexOn_quadForm hBsymm hBpsd
  have heq : {p : E × ℝ | pwlQuadPenaltyConj P B p.1 ≤ p.2} =
      {p : E × ℝ | p.1 ∈ P ∧ quadForm B p.1 ≤ p.2} := by
    ext ⟨z, r⟩
    simp only [Set.mem_ofPred_eq]
    by_cases hz : z ∈ P
    · rw [pwlQuadPenaltyConj_of_mem B hz]
      change ((quadForm B z : ℝ) : EReal) ≤ (r : EReal) ↔ z ∈ P ∧ quadForm B z ≤ r
      rw [EReal.coe_le_coe_iff]
      exact ⟨fun h ↦ ⟨hz, h⟩, fun h ↦ h.2⟩
    · rw [pwlQuadPenaltyConj_of_notMem B hz]
      simp [hz]
  rw [heq]
  rintro ⟨z₁, r₁⟩ ⟨hz₁, hr₁⟩ ⟨z₂, r₂⟩ ⟨hz₂, hr₂⟩ a b ha hb hab
  refine ⟨hPconv hz₁ hz₂ ha hb hab, ?_⟩
  have hq_ineq := hq.2 (Set.mem_univ z₁) (Set.mem_univ z₂) ha hb hab
  change quadForm B (a • z₁ + b • z₂) ≤ a * r₁ + b * r₂
  simp only [smul_eq_mul] at hq_ineq
  nlinarith

private lemma lowerSemicontinuous_pwlQuadPenaltyConj {P : Set E} (hPclosed : IsClosed P)
    (B : E →L[ℝ] E) : LowerSemicontinuous (pwlQuadPenaltyConj P B) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  induction y using EReal.rec with
  | bot =>
    have hemp : pwlQuadPenaltyConj P B ⁻¹' Set.Iic ⊥ = ∅ := by
      ext z
      simp only [Set.mem_preimage, Set.mem_Iic, le_bot_iff, pwlQuadPenaltyConj_ne_bot,
        Set.mem_empty_iff_false]
    rw [hemp]
    exact isClosed_empty
  | coe r =>
    have heq : pwlQuadPenaltyConj P B ⁻¹' Set.Iic (r : EReal) = P ∩ {z : E | quadForm B z ≤ r} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff, Set.mem_ofPred_eq]
      by_cases hz : z ∈ P
      · rw [pwlQuadPenaltyConj_of_mem B hz]
        change ((quadForm B z : ℝ) : EReal) ≤ (r : EReal) ↔ z ∈ P ∧ quadForm B z ≤ r
        rw [EReal.coe_le_coe_iff]
        exact ⟨fun h ↦ ⟨hz, h⟩, fun h ↦ h.2⟩
      · rw [pwlQuadPenaltyConj_of_notMem B hz]
        simp [hz]
    rw [heq]
    exact hPclosed.inter (isClosed_le (continuous_quadForm B) continuous_const)
  | top =>
    simp [isClosed_univ]

/-- **Fenchel–Moreau biconjugacy for CPLQ penalties**: when `P` is nonempty, closed, and convex,
and `B` is symmetric positive semidefinite, the Fenchel conjugate of `pwlQuadPenalty P B` equals
`pwlQuadPenaltyConj P B`. -/
theorem fenchelConjugate_pwlQuadPenalty_eq [CompleteSpace E] {P : Set E} (hPne : P.Nonempty)
    (hPclosed : IsClosed P) (hPconv : Convex ℝ P) {B : E →L[ℝ] E}
    (hBsymm : B.toLinearMap.IsSymmetric) (hBpsd : ∀ z : E, 0 ≤ ⟪B z, z⟫_ℝ) :
    TauCeti.fenchelConjugate (innerₗ E) (pwlQuadPenalty P B) = pwlQuadPenaltyConj P B := by
  have hfun : pwlQuadPenalty P B = TauCeti.fenchelConjugate (innerₗ E) (pwlQuadPenaltyConj P B) :=
    funext (pwlQuadPenalty_def P B)
  rw [hfun]
  exact TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    (convex_epigraph_pwlQuadPenaltyConj hPconv hBsymm hBpsd)
    (lowerSemicontinuous_pwlQuadPenaltyConj hPclosed B)
    (isProperPotential_pwlQuadPenaltyConj hPne B).ne_bot

/-- **Moreau–Rockafellar subdifferential of `pwlQuadPenaltyConj`**: when `P` is convex and `B` is
symmetric positive semidefinite,
`erealSubdifferential (pwlQuadPenaltyConj P B) z = (· + B z) '' normalCone P z` for every `z : E`.
-/
theorem erealSubdifferential_pwlQuadPenaltyConj [CompleteSpace E] {P : Set E}
    (hPconv : Convex ℝ P) {B : E →L[ℝ] E} (hBsymm : B.toLinearMap.IsSymmetric)
    (hBpsd : ∀ z : E, 0 ≤ ⟪B z, z⟫_ℝ) (z : E) :
    erealSubdifferential (pwlQuadPenaltyConj P B) z = (· + B z) '' normalCone P z := by
  by_cases hPne : P.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hPne
    have hf_epi : Convex ℝ {p : E × ℝ | erealIndicator P p.1 ≤ p.2} := by
      have heq : {p : E × ℝ | erealIndicator P p.1 ≤ p.2} =
          {p : E × ℝ | p.1 ∈ P ∧ 0 ≤ p.2} := by
        ext ⟨w, r⟩
        by_cases hw : w ∈ P <;> simp [hw]
      rw [heq]
      rintro ⟨w₁, r₁⟩ ⟨hw₁, hr₁⟩ ⟨w₂, r₂⟩ ⟨hw₂, hr₂⟩ a b ha hb hab
      exact ⟨hPconv hw₁ hw₂ ha hb hab, add_nonneg (mul_nonneg ha hr₁) (mul_nonneg hb hr₂)⟩
    have hg_epi : Convex ℝ {p : E × ℝ | (quadForm B p.1 : EReal) ≤ p.2} := by
      have hq := convexOn_quadForm hBsymm hBpsd
      rintro ⟨w₁, r₁⟩ hr₁ ⟨w₂, r₂⟩ hr₂ a b ha hb hab
      simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff] at hr₁ hr₂
      have hq_ineq := hq.2 (Set.mem_univ w₁) (Set.mem_univ w₂) ha hb hab
      change ((quadForm B (a • w₁ + b • w₂) : ℝ) : EReal) ≤ ((a * r₁ + b * r₂ : ℝ) : EReal)
      rw [EReal.coe_le_coe_iff]
      simp only [smul_eq_mul] at hq_ineq
      nlinarith
    have hqual : ∃ x₀ : E, erealIndicator P x₀ ≠ ⊤ ∧ (quadForm B x₀ : EReal) ≠ ⊤ ∧
        ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, (quadForm B w : EReal) ≤ M := by
      refine ⟨x₀, by simp [hx₀], EReal.coe_ne_top _, quadForm B x₀ + 1, ?_⟩
      filter_upwards [(continuous_quadForm B).continuousAt.eventually
        (eventually_le_nhds (lt_add_one (quadForm B x₀)))] with w hw
      exact EReal.coe_le_coe_iff.mpr hw
    have hfun : pwlQuadPenaltyConj P B =
        erealIndicator P + fun w : E ↦ (quadForm B w : EReal) := rfl
    have hsum := TauCeti.subdifferential_innerₗ_add_eq hf_epi hg_epi
      (erealIndicator_ne_bot P) (fun w ↦ EReal.coe_ne_bot _) hqual z
    rw [erealSubdifferential_def, hfun, hsum, ← erealSubdifferential_def,
      ← erealSubdifferential_def, erealSubdifferential_erealIndicator_eq_normalCone,
      erealSubdifferential_quadForm_eq_singleton hBsymm hBpsd z, Set.add_singleton]
  · have hPempty : P = ∅ := Set.not_nonempty_iff_eq_empty.mp hPne
    subst hPempty
    have htop : pwlQuadPenaltyConj ∅ B z = ⊤ := pwlQuadPenaltyConj_of_notMem B (Set.notMem_empty z)
    rw [erealSubdifferential_def, TauCeti.subdifferential_eq_empty_of_eq_top (innerₗ E) htop,
      normalCone_of_notMem (Set.notMem_empty z), Set.image_empty]

/-- The subdifferential of `pwlQuadPenaltyConj P B` is a polyhedral multifunction whenever `P` is
a convex polyhedron and `B` is symmetric positive semidefinite. -/
theorem isPolyhedralMultifunction_erealSubdifferential_pwlQuadPenaltyConj
    [FiniteDimensional ℝ E] {P : Set E} (hP : TauCeti.IsConvexPolyhedron P) {B : E →L[ℝ] E}
    (hBsymm : B.toLinearMap.IsSymmetric) (hBpsd : ∀ z : E, 0 ≤ ⟪B z, z⟫_ℝ) :
    MonotoneOperator.IsPolyhedralMultifunction (erealSubdifferential (pwlQuadPenaltyConj P B)) := by
  have hop : erealSubdifferential (pwlQuadPenaltyConj P B) =
      MonotoneOperator.opAdd (VariationalAnalysis.convexNormalCone P)
        (MonotoneOperator.ofFun fun z ↦ B.toContinuousAffineMap z) := by
    funext z; ext w
    rw [erealSubdifferential_pwlQuadPenaltyConj hP.convex hBsymm hBpsd z]
    simp only [Set.mem_image, mem_normalCone_iff, MonotoneOperator.mem_opAdd_iff,
      VariationalAnalysis.mem_convexNormalCone_iff, MonotoneOperator.mem_ofFun_iff,
      ContinuousLinearMap.coe_toContinuousAffineMap]
    exact ⟨fun ⟨u, hu, huw⟩ ↦ ⟨u, hu, B z, rfl, huw⟩,
      fun ⟨u, hu, _, hv, huv⟩ ↦ ⟨u, hu, hv ▸ huv⟩⟩
  rw [hop]
  exact (MonotoneOperator.isPolyhedralMultifunction_convexNormalCone hP).add_continuousAffineMap
    B.toContinuousAffineMap

/-- The subdifferential of the CPLQ penalty `pwlQuadPenalty P B` is a polyhedral multifunction
whenever `P` is a nonempty convex polyhedron and `B` is symmetric positive semidefinite. -/
theorem isPolyhedralMultifunction_erealSubdifferential_pwlQuadPenalty
    [FiniteDimensional ℝ E] {P : Set E} (hPne : P.Nonempty) (hP : TauCeti.IsConvexPolyhedron P)
    {B : E →L[ℝ] E} (hBsymm : B.toLinearMap.IsSymmetric) (hBpsd : ∀ z : E, 0 ≤ ⟪B z, z⟫_ℝ) :
    MonotoneOperator.IsPolyhedralMultifunction (erealSubdifferential (pwlQuadPenalty P B)) := by
  have hfun : pwlQuadPenalty P B = TauCeti.fenchelConjugate (innerₗ E) (pwlQuadPenaltyConj P B) :=
    funext (pwlQuadPenalty_def P B)
  have hop : erealSubdifferential (pwlQuadPenalty P B) =
      MonotoneOperator.opInv (erealSubdifferential (pwlQuadPenaltyConj P B)) := by
    funext y; ext z
    rw [erealSubdifferential_def, hfun, MonotoneOperator.mem_opInv_iff, erealSubdifferential_def]
    have hbiconj := congrFun
      (fenchelConjugate_pwlQuadPenalty_eq hPne hP.isClosed hP.convex hBsymm hBpsd) z
    rw [hfun] at hbiconj
    have hflip : (innerₗ E).flip = innerₗ E := by
      ext u v; simp [innerₗ_apply_apply]
    have hbiconj' : TauCeti.fenchelConjugate (innerₗ E).flip
        (TauCeti.fenchelConjugate (innerₗ E) (pwlQuadPenaltyConj P B)) z =
        pwlQuadPenaltyConj P B z := by
      rw [hflip]; exact hbiconj
    have hrec := TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ E) (y := y) hbiconj'
    rwa [hflip] at hrec
  rw [hop]
  exact (isPolyhedralMultifunction_erealSubdifferential_pwlQuadPenaltyConj hP hBsymm hBpsd).opInv

end ConjugacyAndSubdifferential

/-! ### Active Normal Cones and Global Continuity under Recession Qualification -/

section PolyhedralNormalConeAndQualification

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Active-constraint normal cone of a half-space polyhedron**: at any point `z` of
`P = {z : E | ∀ i : Fin p, ⟪a i, z⟫_ℝ ≤ c i}`, `normalCone P z` equals the conical hull of the
active constraint normals `{v : E | ∃ i : Fin p, ⟪a i, z⟫_ℝ = c i ∧ v = a i}`. -/
theorem normalCone_halfspaceInter {p : ℕ} (a : Fin p → E) (c : Fin p → ℝ)
    {P : Set E} (hP : P = {z : E | ∀ i : Fin p, ⟪a i, z⟫_ℝ ≤ c i}) {z : E} (hz : z ∈ P) :
    normalCone P z =
      (PointedCone.hull ℝ {v : E | ∃ i : Fin p, ⟪a i, z⟫_ℝ = c i ∧ v = a i} : Set E) := by
  subst hP
  let S : Set E := {v : E | ∃ i : Fin p, ⟪a i, z⟫_ℝ = c i ∧ v = a i}
  let C : PointedCone ℝ E := PointedCone.hull ℝ S
  refine Set.Subset.antisymm (fun v hv ↦ ?_) (fun v hv ↦ ?_)
  · rw [mem_normalCone_iff] at hv
    obtain ⟨μ, hμ_nn, hμ_supp, hv_eq⟩ :=
      TauCeti.mem_active_cone_of_forall_inner_le_zero a c hv.1 hv.2
    change v ∈ C
    rw [hv_eq]
    refine C.sum_mem fun i _ ↦ ?_
    by_cases hi : ⟪a i, z⟫_ℝ = c i
    · exact C.smul_mem (hμ_nn i) (PointedCone.subset_hull ⟨i, hi, rfl⟩)
    · rw [hμ_supp i (lt_of_le_of_ne (hz i) hi), zero_smul]
      exact C.zero_mem
  · refine mem_normalCone_iff.mpr ⟨hz, fun y hy ↦ ?_⟩
    change v ∈ Submodule.span (Nonneg ℝ) S at hv
    induction hv using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i, hi, rfl⟩ := hu
      rw [inner_sub_right]
      linarith [hy i, hi]
    | zero =>
      simp
    | add u w _ _ hu hw =>
      rw [inner_add_left]
      exact add_nonpos hu hw
    | smul r u _ hu =>
      rw [show (r • u : E) = (r : ℝ) • u from rfl, real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos r.2 hu

/-- Under the recession qualification condition `asymptoticCone ℝ P ∩ ker B = {0}`, the CPLQ
penalty `pwlQuadPenalty P B y` never attains `⊤`. -/
theorem pwlQuadPenalty_ne_top_of_recession_disjoint_ker {P : Set E} {B : E →L[ℝ] E}
    (hBsymm : B.toLinearMap.IsSymmetric) (hBpsd : ∀ z : E, 0 ≤ ⟪B z, z⟫_ℝ)
    (hqual : _root_.asymptoticCone ℝ P ∩ (LinearMap.ker B.toLinearMap : Set E) = {0}) (y : E) :
    pwlQuadPenalty P B y ≠ ⊤ := by
  intro htop
  let φ : E → ℝ := fun z ↦ ⟪y, z⟫_ℝ - (1 / 2 : ℝ) * ⟪B z, z⟫_ℝ
  have hφ_cont : Continuous φ := by
    dsimp only [φ]
    fun_prop
  have hex : ∀ k : ℕ, ∃ w ∈ P, (k : ℝ) < φ w := by
    intro k
    by_contra hk
    push Not at hk
    have hle : pwlQuadPenalty P B y ≤ (k : EReal) := by
      rw [pwlQuadPenalty_eq_iSup_subtype]
      exact iSup_le fun w ↦ EReal.coe_le_coe_iff.mpr (hk w.1 w.2)
    rw [htop, top_le_iff] at hle
    exact EReal.coe_ne_top k hle
  classical
  choose z hzP hzφ using hex
  have hnorm : Filter.Tendsto (fun k : ℕ ↦ ‖z k‖) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    let R : ℝ := max b 0
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) R).bddAbove_image hφ_cont.continuousOn
    refine ⟨Nat.floor (max M 0) + 1, fun a ha ↦ ?_⟩
    have haM : M < (a : ℝ) := by
      have h1 : max M 0 < (Nat.floor (max M 0) + 1 : ℝ) := Nat.lt_floor_add_one (max M 0)
      have h2 : ((Nat.floor (max M 0) + 1 : ℕ) : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr ha
      push_cast at h2
      linarith [le_max_left M 0]
    have haz : M < φ (z a) := lt_trans haM (hzφ a)
    have hnot : z a ∉ Metric.closedBall (0 : E) R := fun hmem ↦
      not_lt_of_ge (hM ⟨z a, hmem, rfl⟩) haz
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
    exact le_trans (le_max_left b 0) hnot.le
  obtain ⟨K₀, hK₀⟩ := Filter.tendsto_atTop_atTop.mp hnorm 1
  let z' : ℕ → E := fun k ↦ z (k + K₀)
  let t : ℕ → ℝ := fun k ↦ ‖z' k‖⁻¹
  let u : ℕ → E := fun k ↦ t k • z' k
  have hz'P : ∀ k, z' k ∈ P := fun k ↦ hzP (k + K₀)
  have hz'norm_ge : ∀ k, 1 ≤ ‖z' k‖ := fun k ↦ hK₀ (k + K₀) (Nat.le_add_left K₀ k)
  have hz'norm_pos : ∀ k, 0 < ‖z' k‖ := fun k ↦ lt_of_lt_of_le zero_lt_one (hz'norm_ge k)
  have ht_pos : ∀ k, 0 < t k := fun k ↦ inv_pos.mpr (hz'norm_pos k)
  have ht_lim : Filter.Tendsto t Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hnorm.comp (Filter.tendsto_add_atTop_nat K₀))
  have hu_mem : ∀ k, u k ∈ Metric.sphere (0 : E) 1 := fun k ↦ by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (ht_pos k).le,
      inv_mul_cancel₀ (hz'norm_pos k).ne']
  obtain ⟨d, hd_sphere, ψ, hψ, hud⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hu_mem
  have hd_norm : ‖d‖ = 1 := mem_sphere_zero_iff_norm.mp hd_sphere
  have hd_asymp : d ∈ _root_.asymptoticCone ℝ P :=
    mem_asymptoticCone_of_tendsto_inv_smul (fun k ↦ hz'P (ψ k)) (fun k ↦ ht_pos (ψ k))
      (ht_lim.comp hψ.tendsto_atTop) hud
  have hquad_le : ∀ k : ℕ, (1 / 2 : ℝ) * ⟪B (u (ψ k)), u (ψ k)⟫_ℝ ≤ t (ψ k) * ‖y‖ := by
    intro k
    have hpos_k : (0 : ℝ) < φ (z' (ψ k)) := by
      have hcast : (0 : ℝ) ≤ ((ψ k + K₀ : ℕ) : ℝ) := Nat.cast_nonneg _
      exact lt_of_le_of_lt hcast (hzφ (ψ k + K₀))
    have h1 : (1 / 2 : ℝ) * ⟪B (z' (ψ k)), z' (ψ k)⟫_ℝ ≤ ‖y‖ * ‖z' (ψ k)‖ := by
      dsimp only [φ] at hpos_k
      linarith [real_inner_le_norm y (z' (ψ k))]
    have ht2 : 0 ≤ (t (ψ k)) ^ 2 := sq_nonneg _
    have h2 := mul_le_mul_of_nonneg_left h1 ht2
    have hlhs : (t (ψ k)) ^ 2 * ((1 / 2 : ℝ) * ⟪B (z' (ψ k)), z' (ψ k)⟫_ℝ) =
        (1 / 2 : ℝ) * ⟪B (u (ψ k)), u (ψ k)⟫_ℝ := by
      dsimp only [u]
      rw [map_smul, real_inner_smul_left, real_inner_smul_right]
      ring
    have hrhs : (t (ψ k)) ^ 2 * (‖y‖ * ‖z' (ψ k)‖) = t (ψ k) * ‖y‖ := by
      have hinv : t (ψ k) * ‖z' (ψ k)‖ = 1 := inv_mul_cancel₀ (hz'norm_pos (ψ k)).ne'
      calc (t (ψ k)) ^ 2 * (‖y‖ * ‖z' (ψ k)‖)
          = t (ψ k) * ‖y‖ * (t (ψ k) * ‖z' (ψ k)‖) := by ring
        _ = t (ψ k) * ‖y‖ := by rw [hinv, mul_one]
    rwa [hlhs, hrhs] at h2
  have hlim_lhs : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * ⟪B (u (ψ k)), u (ψ k)⟫_ℝ)
      Filter.atTop (𝓝 ((1 / 2 : ℝ) * ⟪B d, d⟫_ℝ)) :=
    (((B.continuous.tendsto d).comp hud).inner hud).const_mul (1 / 2 : ℝ)
  have hlim_rhs : Filter.Tendsto (fun k : ℕ ↦ t (ψ k) * ‖y‖) Filter.atTop (𝓝 0) := by
    simpa using (ht_lim.comp hψ.tendsto_atTop).mul_const ‖y‖
  have hd_inner_le : (1 / 2 : ℝ) * ⟪B d, d⟫_ℝ ≤ 0 :=
    le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs hquad_le
  have hd_inner : ⟪B d, d⟫_ℝ = 0 := le_antisymm (by linarith) (hBpsd d)
  have hd_ker : d ∈ (LinearMap.ker B.toLinearMap : Set E) := by
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    exact eq_zero_of_isSymmetric_of_nonneg_of_inner_eq_zero hBsymm hBpsd hd_inner
  have hd_zero : d = 0 := by
    have hmem : d ∈ ({0} : Set E) := hqual ▸ ⟨hd_asymp, hd_ker⟩
    exact Set.mem_singleton_iff.mp hmem
  rw [hd_zero, norm_zero] at hd_norm
  exact zero_ne_one hd_norm

/-- Under `P.Nonempty` and `asymptoticCone ℝ P ∩ ker B = {0}`, `pwlQuadPenalty P B y` equals the
coercion of its finite real representative `(pwlQuadPenalty P B y).toReal`. -/
theorem pwlQuadPenalty_eq_coe_toReal {P : Set E} (hPne : P.Nonempty) {B : E →L[ℝ] E}
    (hBsymm : B.toLinearMap.IsSymmetric) (hBpsd : ∀ z : E, 0 ≤ ⟪B z, z⟫_ℝ)
    (hqual : _root_.asymptoticCone ℝ P ∩ (LinearMap.ker B.toLinearMap : Set E) = {0}) (y : E) :
    pwlQuadPenalty P B y = ((pwlQuadPenalty P B y).toReal : EReal) :=
  (EReal.coe_toReal (pwlQuadPenalty_ne_top_of_recession_disjoint_ker hBsymm hBpsd hqual y)
    (pwlQuadPenalty_ne_bot hPne B y)).symm

/-- Under `P.Nonempty` and `asymptoticCone ℝ P ∩ ker B = {0}`, the real-valued CPLQ penalty
`y ↦ (pwlQuadPenalty P B y).toReal` is convex on `Set.univ`. -/
theorem convexOn_toReal_pwlQuadPenalty_of_recession_disjoint_ker {P : Set E} (hPne : P.Nonempty)
    {B : E →L[ℝ] E} (hBsymm : B.toLinearMap.IsSymmetric) (hBpsd : ∀ z : E, 0 ≤ ⟪B z, z⟫_ℝ)
    (hqual : _root_.asymptoticCone ℝ P ∩ (LinearMap.ker B.toLinearMap : Set E) = {0}) :
    ConvexOn ℝ Set.univ (fun y ↦ (pwlQuadPenalty P B y).toReal) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  have hepi := convex_epigraph_pwlQuadPenalty P B
  have h₁ : pwlQuadPenalty P B y₁ ≤ ((pwlQuadPenalty P B y₁).toReal : EReal) :=
    (pwlQuadPenalty_eq_coe_toReal hPne hBsymm hBpsd hqual y₁).le
  have h₂ : pwlQuadPenalty P B y₂ ≤ ((pwlQuadPenalty P B y₂).toReal : EReal) :=
    (pwlQuadPenalty_eq_coe_toReal hPne hBsymm hBpsd hqual y₂).le
  have hcomb := hepi (x := (y₁, (pwlQuadPenalty P B y₁).toReal))
    (y := (y₂, (pwlQuadPenalty P B y₂).toReal)) h₁ h₂ ha hb hab
  change pwlQuadPenalty P B (a • y₁ + b • y₂) ≤
    ((a * (pwlQuadPenalty P B y₁).toReal + b * (pwlQuadPenalty P B y₂).toReal : ℝ) : EReal)
    at hcomb
  rw [pwlQuadPenalty_eq_coe_toReal hPne hBsymm hBpsd hqual (a • y₁ + b • y₂),
    EReal.coe_le_coe_iff] at hcomb
  exact hcomb

/-- Under `P.Nonempty` and `asymptoticCone ℝ P ∩ ker B = {0}`, the real-valued CPLQ penalty
`y ↦ (pwlQuadPenalty P B y).toReal` is globally continuous on `E`. -/
theorem continuous_toReal_pwlQuadPenalty_of_recession_disjoint_ker {P : Set E} (hPne : P.Nonempty)
    {B : E →L[ℝ] E} (hBsymm : B.toLinearMap.IsSymmetric) (hBpsd : ∀ z : E, 0 ≤ ⟪B z, z⟫_ℝ)
    (hqual : _root_.asymptoticCone ℝ P ∩ (LinearMap.ker B.toLinearMap : Set E) = {0}) :
    Continuous (fun y ↦ (pwlQuadPenalty P B y).toReal) :=
  continuousOn_univ.mp
    ((convexOn_toReal_pwlQuadPenalty_of_recession_disjoint_ker hPne hBsymm hBpsd hqual).continuousOn
      isOpen_univ)

/-- Recession-cone qualification variant of global continuity for nonempty closed convex sets
`P`. -/
theorem continuous_toReal_pwlQuadPenalty_of_recessionCone_disjoint_ker {P : Set E}
    (hPne : P.Nonempty) (hPclosed : IsClosed P) (hPconv : Convex ℝ P) {B : E →L[ℝ] E}
    (hBsymm : B.toLinearMap.IsSymmetric) (hBpsd : ∀ z : E, 0 ≤ ⟪B z, z⟫_ℝ)
    (hrec : (Set.recessionCone ℝ P : Set E) ∩ (LinearMap.ker B.toLinearMap : Set E) = {0}) :
    Continuous (fun y ↦ (pwlQuadPenalty P B y).toReal) := by
  have hqual : _root_.asymptoticCone ℝ P ∩ (LinearMap.ker B.toLinearMap : Set E) = {0} := by
    rwa [← hPconv.recessionCone_eq_asymptoticCone hPclosed hPne]
  exact continuous_toReal_pwlQuadPenalty_of_recession_disjoint_ker hPne hBsymm hBpsd hqual

omit [FiniteDimensional ℝ E] in
/-- A nonempty compact set `P` satisfies `asymptoticCone ℝ P ∩ ker B = {0}` for every `B`. -/
theorem asymptoticCone_inter_ker_eq_zero_of_isCompact {P : Set E} (hPne : P.Nonempty)
    (hPcomp : IsCompact P) (B : E →L[ℝ] E) :
    _root_.asymptoticCone ℝ P ∩ (LinearMap.ker B.toLinearMap : Set E) = {0} := by
  refine Set.Subset.antisymm
    (fun d ⟨hd, _⟩ ↦ asymptoticCone_subset_singleton_of_bounded hPcomp.isBounded hd) ?_
  rw [Set.singleton_subset_iff]
  exact ⟨_root_.zero_mem_asymptoticCone.mpr hPne, (LinearMap.ker B.toLinearMap).zero_mem⟩

omit [FiniteDimensional ℝ E] in
/-- A nonempty set `P` and injective operator `B` satisfy
`asymptoticCone ℝ P ∩ ker B = {0}`. -/
theorem asymptoticCone_inter_ker_eq_zero_of_ker_eq_bot {P : Set E} (hPne : P.Nonempty)
    {B : E →L[ℝ] E} (hker : LinearMap.ker B.toLinearMap = ⊥) :
    _root_.asymptoticCone ℝ P ∩ (LinearMap.ker B.toLinearMap : Set E) = {0} := by
  refine Set.Subset.antisymm (fun d ⟨_, hd⟩ ↦ ?_) ?_
  · rw [SetLike.mem_coe, hker, Submodule.mem_bot] at hd
    exact hd
  · rw [Set.singleton_subset_iff]
    exact ⟨_root_.zero_mem_asymptoticCone.mpr hPne, (LinearMap.ker B.toLinearMap).zero_mem⟩

/-- Global continuity of `y ↦ (pwlQuadPenalty P B y).toReal` when `P` is nonempty and compact. -/
theorem continuous_toReal_pwlQuadPenalty_of_isCompact {P : Set E} (hPne : P.Nonempty)
    (hPcomp : IsCompact P) {B : E →L[ℝ] E} (hBsymm : B.toLinearMap.IsSymmetric)
    (hBpsd : ∀ z : E, 0 ≤ ⟪B z, z⟫_ℝ) :
    Continuous (fun y ↦ (pwlQuadPenalty P B y).toReal) :=
  continuous_toReal_pwlQuadPenalty_of_recession_disjoint_ker hPne hBsymm hBpsd
    (asymptoticCone_inter_ker_eq_zero_of_isCompact hPne hPcomp B)

/-- Global continuity of `y ↦ (pwlQuadPenalty P B y).toReal` when `P` is nonempty and `B` is
injective. -/
theorem continuous_toReal_pwlQuadPenalty_of_injective {P : Set E} (hPne : P.Nonempty)
    {B : E →L[ℝ] E} (hBsymm : B.toLinearMap.IsSymmetric) (hBpsd : ∀ z : E, 0 ≤ ⟪B z, z⟫_ℝ)
    (hBinj : Function.Injective B) :
    Continuous (fun y ↦ (pwlQuadPenalty P B y).toReal) :=
  continuous_toReal_pwlQuadPenalty_of_recession_disjoint_ker hPne hBsymm hBpsd
    (asymptoticCone_inter_ker_eq_zero_of_ker_eq_bot hPne
      (LinearMap.ker_eq_bot.mpr hBinj))

end PolyhedralNormalConeAndQualification

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness: on `P = [-1, 1]` and `B = id` on `ℝ`, the recession qualification
`asymptoticCone ℝ P ∩ ker id = {0}` holds. -/
theorem asymptoticCone_Icc_inter_ker_id :
    _root_.asymptoticCone ℝ (Set.Icc (-1 : ℝ) 1) ∩
      (LinearMap.ker (ContinuousLinearMap.id ℝ ℝ).toLinearMap : Set ℝ) = {0} := by
  have hasymp : _root_.asymptoticCone ℝ (Set.Icc (-1 : ℝ) 1) = {0} := by
    refine Set.Subset.antisymm
      (asymptoticCone_subset_singleton_of_bounded (Metric.isBounded_Icc (-1 : ℝ) 1)) ?_
    rw [Set.singleton_subset_iff]
    exact _root_.zero_mem_asymptoticCone.mpr ⟨0, by norm_num⟩
  rw [hasymp]
  ext x
  simp

/-- Positive witness: on `P = [-1, 1]` and `B = id` on `ℝ`, `(pwlQuadPenalty P id y).toReal`
equals the Huber-type dual penalty `if |y| ≤ 1 then (1 / 2 : ℝ) * y ^ 2 else |y| - 1 / 2`. -/
theorem toReal_pwlQuadPenalty_Icc_id (y : ℝ) :
    (pwlQuadPenalty (Set.Icc (-1 : ℝ) 1) (ContinuousLinearMap.id ℝ ℝ) y).toReal =
      if |y| ≤ 1 then (1 / 2 : ℝ) * y ^ 2 else |y| - 1 / 2 := by
  let M : ℝ := if |y| ≤ 1 then (1 / 2 : ℝ) * y ^ 2 else |y| - 1 / 2
  have hupper : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      ⟪y, z⟫_ℝ - (1 / 2 : ℝ) * ⟪ContinuousLinearMap.id ℝ ℝ z, z⟫_ℝ ≤ M := by
    intro z hz
    rw [Set.mem_Icc] at hz
    simp only [ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial]
    dsimp only [M]
    split_ifs with hy
    · nlinarith [sq_nonneg (z - y)]
    · rw [not_le, lt_abs] at hy
      rcases hy with hy | hy
      · rw [abs_of_pos (by linarith)]
        nlinarith [hz.2, show (0 : ℝ) ≤ 2 * y - 1 - z by linarith]
      · rw [abs_of_neg (by linarith)]
        nlinarith [hz.1, show (0 : ℝ) ≤ -2 * y - 1 + z by linarith]
  have hattain : ∃ z ∈ Set.Icc (-1 : ℝ) 1,
      ⟪y, z⟫_ℝ - (1 / 2 : ℝ) * ⟪ContinuousLinearMap.id ℝ ℝ z, z⟫_ℝ = M := by
    simp only [ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial]
    dsimp only [M]
    by_cases hy : |y| ≤ 1
    · rw [ite_eq_left hy]
      refine ⟨y, abs_le.mp hy, by ring⟩
    · rw [ite_eq_right hy]
      rw [not_le, lt_abs] at hy
      rcases hy with hy | hy
      · rw [abs_of_pos (by linarith)]
        exact ⟨1, ⟨by norm_num, le_rfl⟩, by ring⟩
      · rw [abs_of_neg (by linarith)]
        exact ⟨-1, ⟨le_rfl, by norm_num⟩, by ring⟩
  have heq : pwlQuadPenalty (Set.Icc (-1 : ℝ) 1) (ContinuousLinearMap.id ℝ ℝ) y = (M : EReal) := by
    rw [pwlQuadPenalty_eq_iSup_subtype]
    refine le_antisymm (iSup_le fun z ↦ EReal.coe_le_coe_iff.mpr (hupper z.1 z.2)) ?_
    obtain ⟨z₀, hz₀, hz₀_eq⟩ := hattain
    calc (M : EReal)
        = (((⟪y, z₀⟫_ℝ - (1 / 2 : ℝ) * ⟪ContinuousLinearMap.id ℝ ℝ z₀, z₀⟫_ℝ : ℝ) : EReal)) := by
            rw [hz₀_eq]
      _ ≤ ⨆ z : Set.Icc (-1 : ℝ) 1,
            (((⟪y, z.1⟫_ℝ - (1 / 2 : ℝ) *
              ⟪ContinuousLinearMap.id ℝ ℝ z.1, z.1⟫_ℝ : ℝ) : EReal)) :=
          le_iSup (fun z : Set.Icc (-1 : ℝ) 1 ↦
            (((⟪y, z.1⟫_ℝ - (1 / 2 : ℝ) *
              ⟪ContinuousLinearMap.id ℝ ℝ z.1, z.1⟫_ℝ : ℝ) : EReal))) ⟨z₀, hz₀⟩
  rw [heq, EReal.toReal_coe]

/-- Positive witness: `(pwlQuadPenalty (Set.Icc (-1 : ℝ) 1) (ContinuousLinearMap.id ℝ ℝ) ·).toReal`
is globally continuous on `ℝ`. -/
theorem continuous_toReal_pwlQuadPenalty_Icc_id :
    Continuous (fun y : ℝ ↦
      (pwlQuadPenalty (Set.Icc (-1 : ℝ) 1) (ContinuousLinearMap.id ℝ ℝ) y).toReal) := by
  have hPne : (Set.Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  have hBsymm : (ContinuousLinearMap.id ℝ ℝ).toLinearMap.IsSymmetric :=
    LinearMap.IsSymmetric.id
  have hBpsd : ∀ z : ℝ, 0 ≤ ⟪ContinuousLinearMap.id ℝ ℝ z, z⟫_ℝ := fun z ↦ by
    simp only [ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial]
    exact mul_self_nonneg z
  exact continuous_toReal_pwlQuadPenalty_of_recession_disjoint_ker
    hPne hBsymm hBpsd asymptoticCone_Icc_inter_ker_id

/-- Positive witness: the subdifferential of
`pwlQuadPenalty (Set.Icc (-1 : ℝ) 1) (ContinuousLinearMap.id ℝ ℝ)` is a polyhedral multifunction.
-/
theorem isPolyhedralMultifunction_erealSubdifferential_pwlQuadPenalty_Icc_id :
    MonotoneOperator.IsPolyhedralMultifunction
      (erealSubdifferential
        (pwlQuadPenalty (Set.Icc (-1 : ℝ) 1) (ContinuousLinearMap.id ℝ ℝ))) := by
  have hPne : (Set.Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  have hPpoly : TauCeti.IsConvexPolyhedron (Set.Icc (-1 : ℝ) 1) :=
    TauCeti.isConvexPolyhedron_Icc (-1) 1
  have hBsymm : (ContinuousLinearMap.id ℝ ℝ).toLinearMap.IsSymmetric :=
    LinearMap.IsSymmetric.id
  have hBpsd : ∀ z : ℝ, 0 ≤ ⟪ContinuousLinearMap.id ℝ ℝ z, z⟫_ℝ := fun z ↦ by
    simp only [ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial]
    exact mul_self_nonneg z
  exact isPolyhedralMultifunction_erealSubdifferential_pwlQuadPenalty
    hPne hPpoly hBsymm hBpsd

/-- Negative sharpness witness: the asymptotic cone of `[0, ∞)` on `ℝ` is `[0, ∞)`. -/
theorem asymptoticCone_Ici_zero :
    _root_.asymptoticCone ℝ (Set.Ici (0 : ℝ)) = Set.Ici (0 : ℝ) := by
  rw [← (convex_Ici (0 : ℝ)).recessionCone_eq_asymptoticCone isClosed_Ici ⟨0, le_rfl⟩]
  ext d
  simp only [SetLike.mem_coe, Set.mem_recessionCone, Set.mem_Ici, smul_eq_mul]
  constructor
  · intro h
    simpa using h 0 le_rfl 1 zero_le_one
  · intro hd x hx t ht
    exact add_nonneg hx (mul_nonneg ht hd)

/-- Negative sharpness witness: for `P = [0, ∞)` and `B = 0` on `ℝ`, the recession qualification
fails since `asymptoticCone ℝ P ∩ ker 0 = [0, ∞) ≠ {0}`. -/
theorem asymptoticCone_Ici_zero_inter_ker_zero :
    _root_.asymptoticCone ℝ (Set.Ici (0 : ℝ)) ∩
      (LinearMap.ker (0 : ℝ →L[ℝ] ℝ).toLinearMap : Set ℝ) ≠ {0} := by
  rw [asymptoticCone_Ici_zero]
  intro heq
  have h1 : (1 : ℝ) ∈ ({0} : Set ℝ) := heq ▸ ⟨by norm_num, by simp⟩
  norm_num at h1

/-- Negative sharpness witness: when `P = [0, ∞)` and `B = 0`, `pwlQuadPenalty P 0 1 = ⊤`, showing
necessity of the recession qualification `asymptoticCone ℝ P ∩ ker B = {0}` for global
finiteness. -/
theorem pwlQuadPenalty_Ici_zero_zero_one_eq_top :
    pwlQuadPenalty (Set.Ici (0 : ℝ)) (0 : ℝ →L[ℝ] ℝ) 1 = ⊤ := by
  rw [pwlQuadPenalty_eq_iSup_subtype, EReal.eq_top_iff_forall_lt]
  intro r
  let z₀ : ℝ := max r 0 + 1
  have hz₀ : z₀ ∈ Set.Ici (0 : ℝ) := by
    rw [Set.mem_Ici]
    linarith [le_max_right r 0]
  have hlt : (r : EReal) <
      (((⟪(1 : ℝ), z₀⟫_ℝ - (1 / 2 : ℝ) * ⟪(0 : ℝ →L[ℝ] ℝ) z₀, z₀⟫_ℝ : ℝ) : EReal)) := by
    simp only [zero_apply, mul_zero, sub_zero, RCLike.inner_apply, conj_trivial, mul_one,
      EReal.coe_lt_coe_iff]
    linarith [le_max_left r 0]
  exact lt_of_lt_of_le hlt (le_iSup (fun z : Set.Ici (0 : ℝ) ↦
    (((⟪(1 : ℝ), z.1⟫_ℝ - (1 / 2 : ℝ) * ⟪(0 : ℝ →L[ℝ] ℝ) z.1, z.1⟫_ℝ : ℝ) : EReal))) ⟨z₀, hz₀⟩)

end Witnesses

end PaperLib.Optimization
