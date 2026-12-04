/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.OptimalTransport.RadialConcentration
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import TauCeti.MeasureTheory.OptimalTransport.Cost.CyclicalMonotonicity
public import TauCeti.MeasureTheory.OptimalTransport.Monge

import PaperLib.MeasureTheory.OptimalTransport.DiagonalAvoidance
import PaperLib.MeasureTheory.OptimalTransport.SupremalTransport
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.OptimalTransport.CTransform.CyclicalMonotonicity
import TauCeti.MeasureTheory.OptimalTransport.Cost.Mixture
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
import TauCeti.MeasureTheory.OptimalTransport.MeasurableSelection

/-!
# Optimal Coulomb Self-Transport Maps and Radial Quantile Reflection

This module establishes existence, uniqueness, and explicit radial formulas for Kantorovich-optimal
Monge self-transport maps under the repulsive two-body Coulomb cost
$c(x, y) = \lVert x - y \rVert^{-1}$ on finite-dimensional real inner product spaces.

## Main declarations

* `MeasureTheory.hasFDerivAt_inv_norm_sub`, `MeasureTheory.fderiv_inv_norm_sub`: Fréchet derivative
  $D_x (\lVert x - y \rVert^{-1}) = -\lVert x - y \rVert^{-3} \langle x - y, \cdot \rangle$ off the
  diagonal $x \neq y$.
* `MeasureTheory.injOn_fderiv_inv_norm_sub`: the off-diagonal twist condition for the Coulomb cost,
  injectivity of $y \mapsto D_x (\lVert x - y \rVert^{-1})$ on $\{y \in E \mid y \neq x\}$.
* `MeasureTheory.ae_volume_subsingleton_fiber_of_isCyclicallyMonotone_inv_dist`,
  `MeasureTheory.ae_volume_subsingleton_fiber_of_isCyclicallyMonotone_real_inv_dist`: for any set
  $S \subseteq E \times E$ uniformly separated from the diagonal
  ($\lVert x - y \rVert \ge \beta > 0$) and cyclically monotone for the Coulomb cost,
  Lebesgue-almost every vertical fiber is a subsingleton.
* `MeasureTheory.exists_kantorovichOptimalTransportMap_inv_dist_self`: every Lebesgue-absolutely
  continuous probability measure $\rho$ on a finite-dimensional real inner product space $E$ admits
  a measurable, $\rho$-preserving Kantorovich-optimal Coulomb self-transport map $T : E \to E$,
  unique $\rho$-almost everywhere, and `TauCeti.graphPlan T ρ` is the unique optimal Coulomb
  self-coupling of $\rho$.
* `MeasureTheory.ennreal_inv_add_eq_lintegral`: double layer-cake integral representation
  $(r + s)^{-1} = \int_0^\infty \int_0^\infty \mathbf{1}_{(r, \infty)}(u)\,
  \mathbf{1}_{(s, \infty)}(v)\,2(u + v)^{-3}\,dv\,du$ in `ℝ≥0∞` for $r, s \ge 0$.
* `MeasureTheory.isKantorovichOptimalTransportMap_quantileReflect_inv_add`: for any atomless
  probability measure $\nu$ on $[0, \infty)$, `quantileReflect ν` is Kantorovich-optimal for the
  one-dimensional self-transport cost $(r, s) \mapsto (r + s)^{-1}$.
* `MeasureTheory.cdf_map_norm_radial_eq_lintegral`,
  `MeasureTheory.cdf_map_norm_radial_eq_integral`: explicit polar-coordinate formulas for the
  radial cumulative distribution function $F(r) = \int_0^r d\,\omega_d\,g(s)\,s^{d-1}\,ds$.
* `MeasureTheory.isKantorovichOptimalTransportMap_antipodal_quantileReflect`: for any radial
  Lebesgue-absolutely continuous probability measure $\rho$ on a nontrivial finite-dimensional real
  inner product space $E$, `antipodalRadialMap (quantileReflect (ρ.map norm))` is the $\rho$-almost
  everywhere unique Kantorovich-optimal Coulomb self-transport map.
* `MeasureTheory.coulombMonge_uniform_Icc_real`,
  `MeasureTheory.coulombMonge_unitBall_euclidean2`,
  `MeasureTheory.not_exists_coulombMonge_threeAtom_real`: concrete 1D and 2D non-vacuity benchmarks
  and a finite-cost atomic counterexample showing `ρ ≪ volume` cannot be dropped.
-/

public section

open Filter ProbabilityTheory Set
open scoped ENNReal Topology RealInnerProductSpace

namespace MeasureTheory

/-! ### Off-diagonal Coulomb twist and subsingleton cyclically monotone fibers -/

section CoulombTwist

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Off the diagonal `x ≠ y`, the Coulomb potential `x' ↦ ‖x' - y‖⁻¹` has Fréchet derivative
`-(‖x - y‖ ^ 3)⁻¹ • innerSL ℝ (x - y)` at `x`. -/
theorem hasFDerivAt_inv_norm_sub {x y : E} (hxy : x ≠ y) :
    HasFDerivAt (fun x' : E ↦ ‖x' - y‖⁻¹)
      (-(‖x - y‖ ^ 3)⁻¹ • innerSL ℝ (x - y)) x := by
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hsq : HasFDerivAt (fun x' : E ↦ ‖x' - y‖ ^ 2)
      (2 • (innerSL ℝ (x - y)).comp (ContinuousLinearMap.id ℝ E)) x :=
    ((hasFDerivAt_id x).sub_const y).norm_sq
  have hnorm : HasFDerivAt (fun x' : E ↦ ‖x' - y‖)
      ((1 / (2 * √(‖x - y‖ ^ 2))) • (2 • (innerSL ℝ (x - y)).comp (ContinuousLinearMap.id ℝ E)))
      x := by
    have heq : (fun x' : E ↦ √(‖x' - y‖ ^ 2)) = fun x' : E ↦ ‖x' - y‖ :=
      funext fun x' ↦ Real.sqrt_sq (norm_nonneg _)
    simpa only [heq] using hsq.sqrt (pow_ne_zero 2 hpos.ne')
  refine ((hasFDerivAt_inv hpos.ne').comp x hnorm).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_apply,
    FunLike.coe_smul, Pi.smul_apply, Pi.mul_apply, Pi.ofNat_apply,
    ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, Real.sqrt_sq hpos.le,
    nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  have hne : ‖x - y‖ ≠ 0 := hpos.ne'
  field_simp

/-- Off the diagonal `x ≠ y`, the Fréchet derivative of `x' ↦ ‖x' - y‖⁻¹` at `x` is
`-(‖x - y‖ ^ 3)⁻¹ • innerSL ℝ (x - y)`. -/
theorem fderiv_inv_norm_sub {x y : E} (hxy : x ≠ y) :
    fderiv ℝ (fun x' : E ↦ ‖x' - y‖⁻¹) x =
      (-(‖x - y‖ ^ 3)⁻¹ • innerSL ℝ (x - y)) :=
  (hasFDerivAt_inv_norm_sub hxy).fderiv

/-- **Off-diagonal twist condition for the Coulomb cost**: for each `x : E`, the map
`y ↦ fderiv ℝ (fun x' ↦ ‖x' - y‖⁻¹) x` is injective on `{y : E | y ≠ x}`. -/
theorem injOn_fderiv_inv_norm_sub (x : E) :
    Set.InjOn (fun y : E ↦ fderiv ℝ (fun x' : E ↦ ‖x' - y‖⁻¹) x) {y : E | y ≠ x} := by
  intro y₁ hy₁ y₂ hy₂ hfd
  have hx₁ : x ≠ y₁ := Ne.symm hy₁
  have hx₂ : x ≠ y₂ := Ne.symm hy₂
  dsimp only at hfd
  rw [fderiv_inv_norm_sub hx₁, fderiv_inv_norm_sub hx₂] at hfd
  have hr₁ : 0 < ‖x - y₁‖ := norm_pos_iff.2 (sub_ne_zero.2 hx₁)
  have hr₂ : 0 < ‖x - y₂‖ := norm_pos_iff.2 (sub_ne_zero.2 hx₂)
  set v₁ : E := (‖x - y₁‖ ^ 3)⁻¹ • (x - y₁)
  set v₂ : E := (‖x - y₂‖ ^ 3)⁻¹ • (x - y₂)
  have hv : v₁ = v₂ := by
    have hneg := congrArg Neg.neg hfd
    rw [neg_smul, neg_neg, neg_smul, neg_neg] at hneg
    have hdiff : ∀ w : E, ⟪v₁ - v₂, w⟫ = 0 := fun w ↦ by
      have hw := DFunLike.congr_fun hneg w
      simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul] at hw
      dsimp only [v₁, v₂]
      rw [inner_sub_left, inner_smul_left, inner_smul_left]
      simpa using sub_eq_zero.2 hw
    exact sub_eq_zero.1 (inner_self_eq_zero.1 (hdiff (v₁ - v₂)))
  have hnorm_v : ∀ {y : E}, x ≠ y → ‖(‖x - y‖ ^ 3)⁻¹ • (x - y)‖ = (‖x - y‖ ^ 2)⁻¹ := by
    intro y hxy
    have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hne : ‖x - y‖ ≠ 0 := hr.ne'
    field_simp
  have hnorm_eq : ‖x - y₁‖ = ‖x - y₂‖ := by
    have hsq_inv : (‖x - y₁‖ ^ 2)⁻¹ = (‖x - y₂‖ ^ 2)⁻¹ :=
      (hnorm_v hx₁).symm.trans ((congrArg norm hv).trans (hnorm_v hx₂))
    exact (sq_eq_sq₀ hr₁.le hr₂.le).1 (inv_inj.1 hsq_inv)
  have hsmul_eq : (‖x - y₂‖ ^ 3)⁻¹ • (x - y₁) = (‖x - y₂‖ ^ 3)⁻¹ • (x - y₂) := by
    simpa only [v₁, v₂, hnorm_eq] using hv
  exact sub_right_injective
    (smul_right_injective E (inv_ne_zero (pow_ne_zero 3 hr₂.ne')) hsmul_eq)

private theorem abs_inv_max_sub_le {δ u v : ℝ} (hδ : 0 < δ) :
    |(max δ u)⁻¹ - (max δ v)⁻¹| ≤ δ⁻¹ ^ 2 * |u - v| := by
  have ha : δ ≤ max δ u := le_max_left δ u
  have hb : δ ≤ max δ v := le_max_left δ v
  have hapos : 0 < max δ u := hδ.trans_le ha
  have hbpos : 0 < max δ v := hδ.trans_le hb
  have hmax : |max δ u - max δ v| ≤ |u - v| := by
    rw [abs_sub_le_iff]
    exact ⟨sub_le_iff_le_add.2 (max_le (by linarith [le_max_left δ v, abs_nonneg (u - v)])
        (by linarith [le_max_right δ v, le_abs_self (u - v)])),
      sub_le_iff_le_add.2 (max_le (by linarith [le_max_left δ u, abs_nonneg (u - v)])
        (by linarith [le_max_right δ u, neg_le_abs (u - v)]))⟩
  rw [inv_sub_inv hapos.ne' hbpos.ne', abs_div, abs_of_pos (mul_pos hapos hbpos), abs_sub_comm]
  calc |max δ u - max δ v| / (max δ u * max δ v)
      ≤ |u - v| / (δ * δ) :=
        div_le_div₀ (abs_nonneg _) hmax (mul_pos hδ hδ) (mul_le_mul ha hb hδ.le hapos.le)
    _ = δ⁻¹ ^ 2 * |u - v| := by ring

/-- Local subsingleton-fiber lemma on a separated patch `U × W` where `dist x' y' ≥ δ > 0`. -/
private theorem ae_subsingleton_fiber_on_separated_patch [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {δ : ℝ} (hδ : 0 < δ) {S : Set (E × E)}
    (hS_cm : TauCeti.IsCyclicallyMonotone
      (fun z : E × E ↦ (ENNReal.ofReal (dist z.1 z.2))⁻¹) S)
    {U W : Set E} (hU_open : IsOpen U) (hUW_sep : ∀ x' ∈ U, ∀ y' ∈ W, δ ≤ dist x' y') :
    ∀ᵐ x ∂(volume : Measure E),
      x ∈ U → ∀ y₁ ∈ W, ∀ y₂ ∈ W, (x, y₁) ∈ S → (x, y₂) ∈ S → y₁ = y₂ := by
  let cLoc : E × ↥W → ℝ := fun z ↦ (max δ (dist z.1 z.2.1))⁻¹
  let SLoc : Set (E × ↥W) := {z | (z.1, z.2.1) ∈ S ∧ z.1 ∈ U}
  rcases SLoc.eq_empty_or_nonempty with hEmpty | ⟨p₀, hp₀⟩
  · refine ae_of_all _ fun x hxU y₁ hy₁W _ _ hxy₁ _ ↦ ?_
    have hmem : (x, (⟨y₁, hy₁W⟩ : ↥W)) ∈ SLoc := ⟨hxy₁, hxU⟩
    rw [hEmpty] at hmem
    exact False.elim hmem
  have hcLoc_eq : ∀ {x' : E} {y : ↥W}, x' ∈ U → cLoc (x', y) = (dist x' y.1)⁻¹ := by
    intro x' y hx'
    dsimp only [cLoc]; rw [max_eq_right (hUW_sep x' hx' y.1 y.2)]
  have hSLoc_cm : TauCeti.IsCyclicallyMonotone cLoc SLoc := by
    refine TauCeti.isCyclicallyMonotone_iff.2 fun n x y hmem σ ↦ ?_
    have hc_eq : ∀ (i : Fin n) (z : ↥W),
        (ENNReal.ofReal (dist (x i) z.1))⁻¹ = ENNReal.ofReal (cLoc (x i, z)) := fun i z ↦ by
      rw [hcLoc_eq (hmem i).2, ENNReal.ofReal_inv_of_pos (hδ.trans_le (hUW_sep _ (hmem i).2 _ z.2))]
    have hsum := hS_cm.sum_le n x (fun i ↦ (y i).1) (fun i ↦ (hmem i).1) σ
    simp_rw [hc_eq] at hsum
    have hnn : ∀ z : E × ↥W, 0 ≤ cLoc z := fun _ ↦ inv_nonneg.2 (hδ.le.trans (le_max_left _ _))
    rwa [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hnn _,
      ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hnn _,
      ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ ↦ hnn _)] at hsum
  let L : ℝ := δ⁻¹ ^ 2
  have hL_nn : 0 ≤ L := by positivity
  have hcLoc_lip : ∀ (y : ↥W) (x₁ x₂ : E), |cLoc (x₁, y) - cLoc (x₂, y)| ≤ L * dist x₁ x₂ :=
    fun y x₁ x₂ ↦ (abs_inv_max_sub_le hδ).trans
      (mul_le_mul_of_nonneg_left (abs_dist_sub_le x₁ x₂ y.1) hL_nn)
  set φ : E → EReal := TauCeti.rockafellarPotential cLoc SLoc p₀
  have hφ_le_add : ∀ x₁ x₂ : E, φ x₁ ≤ φ x₂ + ((L * dist x₁ x₂ : ℝ) : EReal) := by
    intro x₁ x₂
    rw [← EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]
    refine TauCeti.le_rockafellarPotential fun n w hw0 hw ↦ ?_
    have hchain_sub :
        TauCeti.rockafellarChainValue cLoc w x₁ - L * dist x₁ x₂ ≤
          TauCeti.rockafellarChainValue cLoc w x₂ := by
      rw [TauCeti.rockafellarChainValue_def, TauCeti.rockafellarChainValue_def]
      linarith [(le_abs_self _).trans (hcLoc_lip (w (Fin.last n)).2 x₁ x₂)]
    calc φ x₁ - ((L * dist x₁ x₂ : ℝ) : EReal)
        ≤ (TauCeti.rockafellarChainValue cLoc w x₁ : EReal) - ((L * dist x₁ x₂ : ℝ) : EReal) :=
          EReal.sub_le_sub (TauCeti.rockafellarPotential_le hw0 hw x₁) le_rfl
      _ = ((TauCeti.rockafellarChainValue cLoc w x₁ - L * dist x₁ x₂ : ℝ) : EReal) :=
          (EReal.coe_sub _ _).symm
      _ ≤ (TauCeti.rockafellarChainValue cLoc w x₂ : EReal) := EReal.coe_le_coe_iff.2 hchain_sub
  have hφ_zero : φ p₀.1 = 0 := TauCeti.rockafellarPotential_self hSLoc_cm hp₀
  have hφ_coe : ∀ x : E, φ x = ((φ x).toReal : EReal) := fun x ↦ by
    have htop : φ x ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) (TauCeti.rockafellarPotential_le_sub hp₀ x)
    have hbot : φ x ≠ ⊥ := fun hb ↦ by
      have h0 := hφ_le_add p₀.1 x
      rw [hφ_zero, hb, EReal.bot_add] at h0
      exact not_le_of_gt EReal.bot_lt_zero h0
    exact (EReal.coe_toReal htop hbot).symm
  have hφ_lip : LipschitzWith (Real.toNNReal L) (fun x : E ↦ (φ x).toReal) := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    rw [Real.coe_toNNReal L hL_nn, Real.dist_eq, abs_sub_le_iff]
    refine ⟨?_, ?_⟩
    · have h1 := hφ_le_add x₁ x₂
      rw [hφ_coe x₁, hφ_coe x₂, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1; linarith
    · have h2 := hφ_le_add x₂ x₁
      rw [hφ_coe x₂, hφ_coe x₁, ← EReal.coe_add, EReal.coe_le_coe_iff, dist_comm] at h2; linarith
  filter_upwards [hφ_lip.ae_differentiableAt (μ := (volume : Measure E))] with x hdiff
    hxU y₁ hy₁W y₂ hy₂W hxy₁ hxy₂
  have hfderiv_eq : ∀ y : ↥W, (x, y.1) ∈ S →
      fderiv ℝ (fun x' : E ↦ (φ x').toReal) x = fderiv ℝ (fun x' : E ↦ ‖x' - y.1‖⁻¹) x := by
    intro y hyS
    have hq : (x, y) ∈ SLoc := ⟨hyS, hxU⟩
    have hmin : IsLocalMin (fun x' : E ↦ ‖x' - y.1‖⁻¹ - (φ x').toReal) x := by
      filter_upwards [hU_open.mem_nhds hxU] with x' hx'U
      have hdesc : φ x' ≤ φ x + ((cLoc (x', y) - cLoc (x, y) : ℝ) : EReal) :=
        TauCeti.rockafellarPotential_le_add (c := cLoc) (p := p₀) hq x'
      rw [hφ_coe x', hφ_coe x, ← EReal.coe_add, EReal.coe_le_coe_iff,
        hcLoc_eq hx'U, hcLoc_eq hxU, dist_eq_norm, dist_eq_norm] at hdesc
      change ‖x - y.1‖⁻¹ - (φ x).toReal ≤ ‖x' - y.1‖⁻¹ - (φ x').toReal
      linarith
    have hx_ne : x ≠ y.1 := fun heq ↦ by
      have hsep := hUW_sep x hxU y.1 y.2; rw [heq, dist_self] at hsep; linarith
    have hzero := hmin.hasFDerivAt_eq_zero ((hasFDerivAt_inv_norm_sub hx_ne).sub hdiff.hasFDerivAt)
    rw [fderiv_inv_norm_sub hx_ne]
    exact (sub_eq_zero.1 hzero).symm
  have hy₁_ne : y₁ ≠ x := fun heq ↦ by
    have hsep := hUW_sep x hxU y₁ hy₁W; rw [heq, dist_self] at hsep; linarith
  have hy₂_ne : y₂ ≠ x := fun heq ↦ by
    have hsep := hUW_sep x hxU y₂ hy₂W; rw [heq, dist_self] at hsep; linarith
  exact injOn_fderiv_inv_norm_sub x hy₁_ne hy₂_ne
    ((hfderiv_eq ⟨y₁, hy₁W⟩ hxy₁).symm.trans (hfderiv_eq ⟨y₂, hy₂W⟩ hxy₂))

/-- **Subsingleton cyclically monotone fibers for the Coulomb cost**: on a finite-dimensional real
inner product space `E`, if `S ⊆ E × E` is cyclically monotone for the Coulomb cost
`z ↦ (ENNReal.ofReal (dist z.1 z.2))⁻¹` and uniformly separated from the diagonal
(`β ≤ dist z.1 z.2` with `0 < β` for all `z ∈ S`), then for Lebesgue-almost every `x : E` the fiber
`{y : E | (x, y) ∈ S}` contains at most one point. -/
theorem ae_volume_subsingleton_fiber_of_isCyclicallyMonotone_inv_dist
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {β : ℝ} (hβ : 0 < β)
    {S : Set (E × E)}
    (hS_cm : TauCeti.IsCyclicallyMonotone
      (fun z : E × E ↦ (ENNReal.ofReal (dist z.1 z.2))⁻¹) S)
    (hS_sep : ∀ z ∈ S, β ≤ dist z.1 z.2) :
    ∀ᵐ x ∂(volume : Measure E), {y : E | (x, y) ∈ S}.Subsingleton := by
  obtain ⟨zseq, hz_dense⟩ := TopologicalSpace.exists_dense_seq (E × E)
  let a : ℕ → E := fun k ↦ (zseq k).1
  let b : ℕ → E := fun k ↦ (zseq k).2
  let U : ℕ × ℕ → Set E := fun p ↦ Metric.ball (a p.1) (β / 8) ∩ Metric.ball (a p.2) (β / 8)
  let W : ℕ × ℕ → Set E := fun p ↦ Metric.ball (b p.1) (β / 8) ∪ Metric.ball (b p.2) (β / 8)
  have hpatch : ∀ p : ℕ × ℕ, ∀ᵐ x ∂(volume : Measure E),
      3 * β / 4 ≤ dist (a p.1) (b p.1) → 3 * β / 4 ≤ dist (a p.2) (b p.2) →
        x ∈ U p → ∀ y₁ ∈ W p, ∀ y₂ ∈ W p, (x, y₁) ∈ S → (x, y₂) ∈ S → y₁ = y₂ := by
    intro p
    by_cases hdist : 3 * β / 4 ≤ dist (a p.1) (b p.1) ∧ 3 * β / 4 ≤ dist (a p.2) (b p.2)
    · have hsep : ∀ x' ∈ U p, ∀ y' ∈ W p, β / 2 ≤ dist x' y' := by
        rintro x' ⟨hx₁, hx₂⟩ y' (hy₁ | hy₂)
        · rw [Metric.mem_ball] at hx₁ hy₁; rw [dist_comm x' (a p.1)] at hx₁
          linarith [hdist.1, dist_triangle (a p.1) x' (b p.1), dist_triangle x' y' (b p.1)]
        · rw [Metric.mem_ball] at hx₂ hy₂; rw [dist_comm x' (a p.2)] at hx₂
          linarith [hdist.2, dist_triangle (a p.2) x' (b p.2), dist_triangle x' y' (b p.2)]
      filter_upwards [ae_subsingleton_fiber_on_separated_patch (half_pos hβ) hS_cm
        (Metric.isOpen_ball.inter Metric.isOpen_ball) hsep] with x hx _ _ hxU y₁ hy₁ y₂ hy₂ h1 h2
      exact hx hxU y₁ hy₁ y₂ hy₂ h1 h2
    · exact ae_of_all _ fun _ h₁ h₂ ↦ False.elim (hdist ⟨h₁, h₂⟩)
  filter_upwards [ae_all_iff.2 hpatch] with x hx y₁ hy₁S y₂ hy₂S
  have hex_ball : ∀ y : E, (x, y) ∈ S → ∃ k : ℕ,
      x ∈ Metric.ball (a k) (β / 8) ∧ y ∈ Metric.ball (b k) (β / 8) ∧
        3 * β / 4 ≤ dist (a k) (b k) := by
    intro y hyS
    obtain ⟨k, hk⟩ := Metric.mem_closure_range_iff.1 (hz_dense (x, y)) (β / 8) (by positivity)
    rw [dist_comm] at hk
    rw [Prod.dist_eq, max_lt_iff] at hk
    have hxa : dist x (a k) < β / 8 := by rw [dist_comm]; exact hk.1
    have hyb : dist y (b k) < β / 8 := by rw [dist_comm]; exact hk.2
    exact ⟨k, Metric.mem_ball.2 hxa, Metric.mem_ball.2 hyb, by
      have hby : dist (b k) y < β / 8 := hk.2
      linarith [hS_sep (x, y) hyS, dist_triangle x (a k) y, dist_triangle (a k) (b k) y, hxa, hby]⟩
  obtain ⟨k₁, hxk₁, hy₁k₁, hdk₁⟩ := hex_ball y₁ hy₁S
  obtain ⟨k₂, hxk₂, hy₂k₂, hdk₂⟩ := hex_ball y₂ hy₂S
  exact hx (k₁, k₂) hdk₁ hdk₂ ⟨hxk₁, hxk₂⟩ y₁ (Or.inl hy₁k₁) y₂ (Or.inr hy₂k₂) hy₁S hy₂S

/-- Real-valued formulation of `ae_volume_subsingleton_fiber_of_isCyclicallyMonotone_inv_dist` for
the `ℝ`-valued cost `z ↦ (dist z.1 z.2)⁻¹`. -/
theorem ae_volume_subsingleton_fiber_of_isCyclicallyMonotone_real_inv_dist
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {β : ℝ} (hβ : 0 < β)
    {S : Set (E × E)}
    (hS_cm : TauCeti.IsCyclicallyMonotone (fun z : E × E ↦ (dist z.1 z.2)⁻¹) S)
    (hS_sep : ∀ z ∈ S, β ≤ dist z.1 z.2) :
    ∀ᵐ x ∂(volume : Measure E), {y : E | (x, y) ∈ S}.Subsingleton := by
  refine ae_volume_subsingleton_fiber_of_isCyclicallyMonotone_inv_dist hβ
    (TauCeti.isCyclicallyMonotone_iff.2 fun n x y hmem σ ↦ ?_) hS_sep
  have hsum := ENNReal.ofReal_le_ofReal (hS_cm.sum_le n x y hmem σ)
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ inv_nonneg.2 dist_nonneg,
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ inv_nonneg.2 dist_nonneg] at hsum
  calc ∑ i, (ENNReal.ofReal (dist (x i) (y i)))⁻¹
      = ∑ i, ENNReal.ofReal ((dist (x i) (y i))⁻¹) :=
        Finset.sum_congr rfl fun i _ ↦
          (ENNReal.ofReal_inv_of_pos (hβ.trans_le (hS_sep _ (hmem i)))).symm
    _ ≤ ∑ i, ENNReal.ofReal ((dist (x i) (y (σ i)))⁻¹) := hsum
    _ ≤ ∑ i, (ENNReal.ofReal (dist (x i) (y (σ i))))⁻¹ :=
        Finset.sum_le_sum fun i _ ↦ by
          rcases eq_or_lt_of_le (dist_nonneg (x := x i) (y := y (σ i))) with h0 | hpos
          · rw [← h0, inv_zero, ENNReal.ofReal_zero]; exact zero_le
          · exact (ENNReal.ofReal_inv_of_pos hpos).le

end CoulombTwist

/-! ### Existence and uniqueness of optimal Coulomb self-transport maps -/

section CoulombMongeExistence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem exists_graphPlan_of_isOptimalCoupling_inv_dist [Nontrivial E]
    {ρ : Measure E} [IsProbabilityMeasure ρ] (hρ : ρ ≪ (volume : Measure E))
    {α : ℝ} (hα : 0 < α) (hball : ballConcentration ρ α ≤ (1 / 3 : ℝ≥0∞))
    (hfin : TauCeti.transportCost
      (fun z : E × E ↦ (ENNReal.ofReal (dist z.1 z.2))⁻¹) ρ ρ ≠ ∞)
    {π : Measure (E × E)}
    (hπ : TauCeti.IsOptimalCoupling
      (fun z : E × E ↦ (ENNReal.ofReal (dist z.1 z.2))⁻¹) π ρ ρ) :
    ∃ T : E → E, Measurable T ∧ ProbabilityTheory.HasLaw T ρ ρ ∧ π = TauCeti.graphPlan T ρ := by
  let c : E × E → ℝ≥0∞ := fun z ↦ (ENNReal.ofReal (dist z.1 z.2))⁻¹
  have hc_cont : Continuous c :=
    continuous_inv.comp (ENNReal.continuous_ofReal.comp continuous_dist)
  have hπ_prob : IsProbabilityMeasure π := hπ.toIsCoupling.isProbabilityMeasure
  have hS_cm : TauCeti.IsCyclicallyMonotone c π.support :=
    hπ.isCyclicallyMonotone_support hc_cont hfin
  have hS_sep : ∀ z ∈ π.support, α / 3 ≤ dist z.1 z.2 := by
    rintro ⟨x, y⟩ hxy
    by_contra hlt
    push Not at hlt
    let By : Set (E × E) := Metric.closedBall y α ×ˢ Set.univ
    let Bx : Set (E × E) := Set.univ ×ˢ Metric.closedBall x α
    have hBy_le : π By ≤ (1 / 3 : ℝ≥0∞) := by
      rw [hπ.toIsCoupling.measure_prod_univ Metric.isClosed_closedBall.measurableSet]
      exact (le_ballConcentration ρ y α).trans hball
    have hBx_le : π Bx ≤ (1 / 3 : ℝ≥0∞) := by
      rw [hπ.toIsCoupling.measure_univ_prod Metric.isClosed_closedBall.measurableSet]
      exact (le_ballConcentration ρ x α).trans hball
    have hunion_lt : π (By ∪ Bx) < 1 := by
      have h13 : (1 / 3 : ℝ≥0∞) = ENNReal.ofReal (1 / 3) := by simp
      calc π (By ∪ Bx) ≤ π By + π Bx := measure_union_le By Bx
        _ ≤ (1 / 3 : ℝ≥0∞) + (1 / 3 : ℝ≥0∞) := add_le_add hBy_le hBx_le
        _ < 1 := by
          rw [h13, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_one]
          exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by norm_num)
    have hne : (π.support ∩ (By ∪ Bx)ᶜ).Nonempty := by
      refine nonempty_of_measure_ne_zero (μ := π) fun h0 ↦ ?_
      have huniv : π Set.univ ≤ π (By ∪ Bx) := by
        calc π Set.univ ≤ π ((π.support ∩ (By ∪ Bx)ᶜ) ∪ π.supportᶜ ∪ (By ∪ Bx)) :=
              measure_mono fun z _ ↦ by
                by_cases hz1 : z ∈ By ∪ Bx
                · exact Or.inr hz1
                · by_cases hz2 : z ∈ π.support
                  · exact Or.inl (Or.inl ⟨hz2, hz1⟩)
                  · exact Or.inl (Or.inr hz2)
          _ ≤ π (π.support ∩ (By ∪ Bx)ᶜ) + π π.supportᶜ + π (By ∪ Bx) :=
              (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
          _ = π (By ∪ Bx) := by rw [h0, Measure.measure_compl_support, add_zero, zero_add]
      rw [measure_univ] at huniv
      exact not_lt_of_ge huniv hunion_lt
    obtain ⟨⟨x', y'⟩, hx'y'S, hnotMem⟩ := hne
    simp only [mem_compl_iff, mem_union, By, Bx, mem_prod, mem_univ, and_true, true_and,
      Metric.mem_closedBall, not_or, not_le] at hnotMem
    have hswap := hS_cm.add_le_add_swap hxy hx'y'S
    have hc_xy' : c (x, y') ≤ ENNReal.ofReal α⁻¹ := by
      dsimp only [c]
      rw [ENNReal.ofReal_inv_of_pos hα, dist_comm]
      exact ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal hnotMem.2.le)
    have hc_x'y : c (x', y) ≤ ENNReal.ofReal α⁻¹ := by
      dsimp only [c]
      rw [ENNReal.ofReal_inv_of_pos hα]
      exact ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal hnotMem.1.le)
    have hc_xy_gt : ENNReal.ofReal (3 * α⁻¹) < c (x, y) := by
      dsimp only [c]
      have h3 : (ENNReal.ofReal (α / 3))⁻¹ = ENNReal.ofReal (3 * α⁻¹) := by
        rw [← ENNReal.ofReal_inv_of_pos (by positivity)]; congr 1; ring
      rw [← h3]
      exact ENNReal.inv_lt_inv.2 ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hlt)
    have hle_two : ENNReal.ofReal (3 * α⁻¹) < ENNReal.ofReal (2 * α⁻¹) := by
      calc ENNReal.ofReal (3 * α⁻¹) < c (x, y) := hc_xy_gt
        _ ≤ c (x, y) + c (x', y') := le_self_add
        _ ≤ c (x, y') + c (x', y) := hswap
        _ ≤ ENNReal.ofReal α⁻¹ + ENNReal.ofReal α⁻¹ := add_le_add hc_xy' hc_x'y
        _ = ENNReal.ofReal (2 * α⁻¹) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
    linarith [(ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hle_two, inv_pos.2 hα]
  have hae_vol := ae_volume_subsingleton_fiber_of_isCyclicallyMonotone_inv_dist
    (by positivity : 0 < α / 3) hS_cm hS_sep
  have hae_sub : ∀ᵐ x ∂ρ, {y : E | (x, y) ∈ π.support}.Subsingleton := hρ.ae_le hae_vol
  have hae_supp : ∀ᵐ z ∂π, z ∈ π.support := Measure.support_mem_ae (μ := π)
  have hae_dirac := hπ.toIsCoupling.ae_exists_condKernel_eq_dirac hae_supp hae_sub
  exact hπ.toIsCoupling.exists_graphPlan_of_ae_exists_condKernel_eq_dirac
    (hae_dirac.mono fun _ ⟨y, _, hy⟩ ↦ ⟨y, hy⟩)

/-- **Existence and uniqueness of Kantorovich-optimal Coulomb self-transport maps**: for every
Lebesgue-absolutely continuous Borel probability measure `ρ` on a finite-dimensional real inner
product space `E`, there exists a measurable, `ρ`-preserving map `T : E → E` that is
Kantorovich-optimal for the Coulomb cost `z ↦ (ENNReal.ofReal (dist z.1 z.2))⁻¹`, such that
`TauCeti.graphPlan T ρ` is the unique optimal Coulomb self-coupling of `ρ` and `T` is unique up to
`ρ`-almost everywhere equality among Kantorovich-optimal maps. -/
theorem exists_kantorovichOptimalTransportMap_inv_dist_self (ρ : Measure E)
    [IsProbabilityMeasure ρ] (hρ : ρ ≪ (volume : Measure E)) :
    ∃ T : E → E, Measurable T ∧ MeasurePreserving T ρ ρ ∧
      TauCeti.IsKantorovichOptimalTransportMap
        (fun z : E × E ↦ (ENNReal.ofReal (dist z.1 z.2))⁻¹) ρ ρ T ∧
      (∀ π : Measure (E × E),
        TauCeti.IsOptimalCoupling
          (fun z : E × E ↦ (ENNReal.ofReal (dist z.1 z.2))⁻¹) π ρ ρ →
          π = TauCeti.graphPlan T ρ) ∧
      (∀ S : E → E,
        TauCeti.IsKantorovichOptimalTransportMap
          (fun z : E × E ↦ (ENNReal.ofReal (dist z.1 z.2))⁻¹) ρ ρ S →
          S =ᵐ[ρ] T) := by
  let c : E × E → ℝ≥0∞ := fun z ↦ (ENNReal.ofReal (dist z.1 z.2))⁻¹
  have hc_cont : Continuous c :=
    continuous_inv.comp (ENNReal.continuous_ofReal.comp continuous_dist)
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · refine ⟨id, measurable_id, MeasurePreserving.id ρ, ⟨ProbabilityTheory.HasLaw.id, ?_⟩, ?_, ?_⟩
    · have htop_map : TauCeti.transportMapCost c ρ id = ⊤ := by
        rw [TauCeti.transportMapCost_def]
        have hc_top : ∀ x : E, c (x, id x) = ⊤ := fun x ↦ by simp [c]
        simp_rw [hc_top, lintegral_const, measure_univ, mul_one]
      have htop_cost : TauCeti.transportCost c ρ ρ = ⊤ := by
        rw [eq_top_iff]
        refine TauCeti.le_transportCost fun π hπ ↦ ?_
        have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
        have hc_top : ∀ z : E × E, c z = ⊤ := fun z ↦ by
          have heq : z.1 = z.2 := Subsingleton.elim z.1 z.2
          simp [c, heq]
        simp_rw [hc_top, lintegral_const, measure_univ, mul_one]
        exact le_rfl
      rw [htop_map, htop_cost]
    · intro π hπ
      have : IsProbabilityMeasure π := hπ.toIsCoupling.isProbabilityMeasure
      refine Measure.ext fun s _ ↦ ?_
      by_cases h0 : ((0 : E), (0 : E)) ∈ s
      · have hs_univ : s = Set.univ :=
          Set.eq_univ_of_forall fun z ↦ by simpa [Subsingleton.elim z (0, 0)] using h0
        rw [hs_univ, measure_univ, measure_univ]
      · have hs_empty : s = ∅ := Set.eq_empty_of_forall_notMem fun z hz ↦
          h0 (by simpa [Subsingleton.elim z (0, 0)] using hz)
        rw [hs_empty, measure_empty, measure_empty]
    · intro S _
      exact ae_of_all _ fun x ↦ Subsingleton.elim (S x) x
  · have : ProperSpace E := FiniteDimensional.proper ℝ E
    have hnoAtoms_ρ : NullSingletonClass ρ := ⟨fun x ↦ hρ (measure_singleton x)⟩
    have hpt_zero : pointConcentration ρ = 0 :=
      le_antisymm (pointConcentration_le_iff.2 fun x ↦ (measure_singleton x).le) zero_le
    have h13_pos : (0 : ℝ≥0∞) < 1 / 3 := by norm_num
    obtain ⟨α, hα, hball⟩ := exists_ballConcentration_le_of_pointConcentration_lt ρ
      (hpt_zero ▸ h13_pos)
    have hball_half : ∀ x : E, ρ (Metric.closedBall x α) ≤ (1 / 2 : ℝ≥0∞) := fun x ↦ by
      have h13 : (1 / 3 : ℝ≥0∞) = ENNReal.ofReal (1 / 3) := by simp
      have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by simp
      exact (le_ballConcentration ρ x α).trans (hball.trans <| by
        rw [h13, h12]; exact ENNReal.ofReal_le_ofReal (by norm_num))
    obtain ⟨π_feas, hπ_feas, hπ_diag0⟩ :=
      exists_isCoupling_measure_dist_lt_zero_of_closedBall ρ α hball_half
    have hfin : TauCeti.transportCost c ρ ρ ≠ ∞ := by
      have : IsProbabilityMeasure π_feas := hπ_feas.isProbabilityMeasure
      have hae_ge : ∀ᵐ z ∂π_feas, α ≤ dist z.1 z.2 := by
        rw [ae_iff]; simpa [not_le] using hπ_diag0
      have hcost_le : TauCeti.transportCost c ρ ρ ≤ (ENNReal.ofReal α)⁻¹ := by
        calc TauCeti.transportCost c ρ ρ ≤ ∫⁻ z, c z ∂π_feas :=
              TauCeti.transportCost_le_lintegral hπ_feas c
          _ ≤ ∫⁻ _, (ENNReal.ofReal α)⁻¹ ∂π_feas :=
              lintegral_mono_ae (hae_ge.mono fun z hz ↦
                ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal hz))
          _ = (ENNReal.ofReal α)⁻¹ := by simp
      exact ne_top_of_le_ne_top (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hα).ne') hcost_le
    obtain ⟨π₀, hπ₀⟩ := TauCeti.exists_isOptimalCoupling ρ ρ hc_cont.lowerSemicontinuous
    obtain ⟨T, hT_meas, hT_law, hπ₀_eq⟩ :=
      exists_graphPlan_of_isOptimalCoupling_inv_dist hρ hα hball hfin hπ₀
    have hT_mp : MeasurePreserving T ρ ρ := ⟨hT_meas, hT_law.map_eq⟩
    have hT_opt : TauCeti.IsKantorovichOptimalTransportMap c ρ ρ T :=
      (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan hT_law
        hc_cont.measurable.aemeasurable).2 (hπ₀_eq ▸ hπ₀)
    have huniq_plan : ∀ π : Measure (E × E), TauCeti.IsOptimalCoupling c π ρ ρ →
        π = TauCeti.graphPlan T ρ := by
      intro π hπ
      let σ : Measure (E × E) := (1 / 2 : ℝ≥0∞) • (π + π₀)
      have hρ_half : (1 / 2 : ℝ≥0∞) • (ρ + ρ) = ρ := by
        rw [smul_add, ← add_smul, ENNReal.add_halves, one_smul]
      have hσ_opt : TauCeti.IsOptimalCoupling c σ ρ ρ := by
        simpa only [σ, hρ_half] using (hπ.add hπ₀).smul (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ∞)
      obtain ⟨T', hT'_meas, _, hσ_eq⟩ :=
        exists_graphPlan_of_isOptimalCoupling_inv_dist hρ hα hball hfin hσ_opt
      have h_half_ne : (1 / 2 : ℝ≥0∞) ≠ 0 := by norm_num
      have hac_π : π ≪ TauCeti.graphPlan T' ρ :=
        (Measure.absolutelyContinuous_smul h_half_ne).trans
          (Measure.absolutelyContinuous_of_le <| by
            rw [← hσ_eq]; dsimp only [σ]; rw [smul_add]; exact Measure.le_add_right le_rfl)
      have hac_π₀ : π₀ ≪ TauCeti.graphPlan T' ρ :=
        (Measure.absolutelyContinuous_smul h_half_ne).trans
          (Measure.absolutelyContinuous_of_le <| by
            rw [← hσ_eq]; dsimp only [σ]; rw [smul_add]; exact Measure.le_add_left le_rfl)
      have hπ_eq' : π = TauCeti.graphPlan T' ρ := by
        have h := TauCeti.eq_graphPlan_of_absolutelyContinuous hT'_meas.aemeasurable hac_π
        rwa [hπ.toIsCoupling.fst_eq] at h
      have hπ₀_eq' : π₀ = TauCeti.graphPlan T' ρ := by
        have h := TauCeti.eq_graphPlan_of_absolutelyContinuous hT'_meas.aemeasurable hac_π₀
        rwa [hπ₀.toIsCoupling.fst_eq] at h
      exact hπ_eq'.trans (hπ₀_eq'.symm.trans hπ₀_eq)
    refine ⟨T, hT_meas, hT_mp, hT_opt, huniq_plan, fun S hS ↦ ?_⟩
    have hS_plan : TauCeti.IsOptimalCoupling c (TauCeti.graphPlan S ρ) ρ ρ :=
      (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan hS.toHasLaw
        hc_cont.measurable.aemeasurable).1 hS
    exact (TauCeti.graphPlan_eq_graphPlan_iff hS.toHasLaw.aemeasurable hT_meas.aemeasurable).1
      (huniq_plan _ hS_plan)

end CoulombMongeExistence

/-! ### One-dimensional inverse-sum layer-cake and quantile reflection -/

section OneDimInverseAdd

/-- **Double layer-cake identity for `(r + s)⁻¹` in `ℝ≥0∞`**: for `r, s ≥ 0`,
`(ENNReal.ofReal (r + s))⁻¹` equals the double Lebesgue integral over `(r, ∞) × (s, ∞)` of
`2 / (u + v) ^ 3`, including at `r = s = 0` where both sides equal `⊤`. -/
theorem ennreal_inv_add_eq_lintegral {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (ENNReal.ofReal (r + s))⁻¹ =
      ∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ),
        (Ioi r).indicator 1 u * (Ioi s).indicator 1 v *
          ENNReal.ofReal (2 / (u + v) ^ 3) := by
  have hinner : ∀ u : ℝ, 0 < u →
      ∫⁻ v in Ioi (0 : ℝ),
          (Ioi r).indicator 1 u * (Ioi s).indicator 1 v * ENNReal.ofReal (2 / (u + v) ^ 3) =
        (Ioi r).indicator (fun u ↦ ENNReal.ofReal ((u + s) ^ (-2 : ℝ))) u := by
    intro u hu
    by_cases hur : r < u
    · rw [Set.indicator_of_mem hur, Set.indicator_of_mem hur]
      simp only [Pi.one_apply, one_mul]
      have hcongr : ∀ v : ℝ,
          (Ioi s).indicator (1 : ℝ → ℝ≥0∞) v * ENNReal.ofReal (2 / (u + v) ^ 3) =
            (Ioi s).indicator (fun v ↦ ENNReal.ofReal (2 * (u + v) ^ (-3 : ℝ))) v := fun v ↦ by
        by_cases hvs : s < v
        · rw [Set.indicator_of_mem hvs, Set.indicator_of_mem hvs, Pi.one_apply, one_mul]
          congr 1
          have huv : 0 < u + v := by linarith
          rw [div_eq_mul_inv, Real.rpow_neg huv.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]
        · simp [hvs]
      simp_rw [hcongr]
      rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        Set.inter_eq_self_of_subset_left (Ioi_subset_Ioi hs)]
      have hpre : (fun v : ℝ ↦ u + v) ⁻¹' Ioi (u + s) = Ioi s := by ext v; simp
      have hmp := (measurePreserving_add_left (volume : Measure ℝ) u).restrict_preimage
        (s := Ioi (u + s)) measurableSet_Ioi
      rw [hpre] at hmp
      have hf_meas : Measurable fun w : ℝ ↦ ENNReal.ofReal (2 * w ^ (-3 : ℝ)) := by fun_prop
      rw [hmp.lintegral_comp hf_meas]
      have hconst : ∀ w ∈ Ioi (u + s),
          ENNReal.ofReal (2 * w ^ (-3 : ℝ)) =
            ENNReal.ofReal 2 * ENNReal.ofReal (w ^ (-3 : ℝ)) :=
        fun _ _ ↦ ENNReal.ofReal_mul zero_le_two
      rw [setLIntegral_congr_fun measurableSet_Ioi hconst,
        lintegral_const_mul _ (by fun_prop),
        TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by norm_num : (-3 : ℝ) < -1) (by linarith),
        ← ENNReal.ofReal_mul zero_le_two]
      congr 1; norm_num; ring
    · rw [Set.indicator_of_notMem hur, Set.indicator_of_notMem hur]; simp
  rw [setLIntegral_congr_fun measurableSet_Ioi (fun u hu ↦ hinner u hu),
    lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    Set.inter_eq_self_of_subset_left (Ioi_subset_Ioi hr)]
  have hpre2 : (fun u : ℝ ↦ s + u) ⁻¹' Ioi (s + r) = Ioi r := by ext u; simp
  have hmp2 := (measurePreserving_add_left (volume : Measure ℝ) s).restrict_preimage
    (s := Ioi (s + r)) measurableSet_Ioi
  rw [hpre2] at hmp2
  have hf2_meas : Measurable fun w : ℝ ↦ ENNReal.ofReal (w ^ (-2 : ℝ)) := by fun_prop
  have hcomm : ∫⁻ u in Ioi r, ENNReal.ofReal ((u + s) ^ (-2 : ℝ)) =
      ∫⁻ u in Ioi r, ENNReal.ofReal ((s + u) ^ (-2 : ℝ)) :=
    setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [add_comm u s]
  rw [hcomm, hmp2.lintegral_comp hf2_meas, add_comm s r]
  rcases eq_or_lt_of_le (add_nonneg hr hs) with h0 | hpos
  · rw [← h0, ENNReal.ofReal_zero, ENNReal.inv_zero, TauCeti.lintegral_ofReal_rpow_Ioi]
  · rw [TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by norm_num : (-2 : ℝ) < -1) hpos,
      ← ENNReal.ofReal_inv_of_pos hpos]
    congr 1; norm_num; rw [Real.rpow_neg_one]

private theorem lintegral_inv_add_eq_double_layerCake {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_nn : ν (Iio 0) = 0) {γ : Measure (ℝ × ℝ)} (hγ : TauCeti.IsCoupling γ ν ν) :
    ∫⁻ z, (ENNReal.ofReal (z.1 + z.2))⁻¹ ∂γ =
      ∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ),
        γ (Iio u ×ˢ Iio v) * ENNReal.ofReal (2 / (u + v) ^ 3) := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hae_nn : ∀ᵐ z ∂γ, 0 ≤ z.1 ∧ 0 ≤ z.2 := by
    have h1 : γ {z : ℝ × ℝ | ¬ 0 ≤ z.1} = 0 := by
      rw [show {z : ℝ × ℝ | ¬ 0 ≤ z.1} = Iio (0 : ℝ) ×ˢ Set.univ by ext z; simp,
        hγ.measure_prod_univ measurableSet_Iio, hν_nn]
    have h2 : γ {z : ℝ × ℝ | ¬ 0 ≤ z.2} = 0 := by
      rw [show {z : ℝ × ℝ | ¬ 0 ≤ z.2} = Set.univ ×ˢ Iio (0 : ℝ) by ext z; simp,
        hγ.measure_univ_prod measurableSet_Iio, hν_nn]
    exact (ae_iff.2 h1).and (ae_iff.2 h2)
  rw [lintegral_congr_ae (hae_nn.mono fun z ⟨hz1, hz2⟩ ↦ ennreal_inv_add_eq_lintegral hz1 hz2)]
  let K : (ℝ × ℝ) → ℝ → ℝ → ℝ≥0∞ := fun z u v ↦
    (Ioi z.1).indicator 1 u * (Ioi z.2).indicator 1 v * ENNReal.ofReal (2 / (u + v) ^ 3)
  have hK_meas : Measurable (Function.uncurry (Function.uncurry K)) := by
    have hm1 : Measurable fun p : ((ℝ × ℝ) × ℝ) × ℝ ↦
        (Ioi p.1.1.1).indicator (1 : ℝ → ℝ≥0∞) p.1.2 := by
      have heq : (fun p : ((ℝ × ℝ) × ℝ) × ℝ ↦ (Ioi p.1.1.1).indicator (1 : ℝ → ℝ≥0∞) p.1.2) =
          {p : ((ℝ × ℝ) × ℝ) × ℝ | p.1.1.1 < p.1.2}.indicator 1 := by
        ext p; simp [Set.indicator_apply]
      rw [heq]
      exact measurable_one.indicator
        (measurableSet_lt (measurable_fst.comp (measurable_fst.comp measurable_fst))
          (measurable_snd.comp measurable_fst))
    have hm2 : Measurable fun p : ((ℝ × ℝ) × ℝ) × ℝ ↦
        (Ioi p.1.1.2).indicator (1 : ℝ → ℝ≥0∞) p.2 := by
      have heq : (fun p : ((ℝ × ℝ) × ℝ) × ℝ ↦ (Ioi p.1.1.2).indicator (1 : ℝ → ℝ≥0∞) p.2) =
          {p : ((ℝ × ℝ) × ℝ) × ℝ | p.1.1.2 < p.2}.indicator 1 := by
        ext p; simp [Set.indicator_apply]
      rw [heq]
      exact measurable_one.indicator
        (measurableSet_lt (measurable_snd.comp (measurable_fst.comp measurable_fst)) measurable_snd)
    have hm3 : Measurable fun p : ((ℝ × ℝ) × ℝ) × ℝ ↦
        ENNReal.ofReal (2 / (p.1.2 + p.2) ^ 3) :=
      ENNReal.measurable_ofReal.comp (measurable_const.div
        (((measurable_snd.comp measurable_fst).add measurable_snd).pow_const 3))
    exact (hm1.mul hm2).mul hm3
  rw [lintegral_lintegral_swap hK_meas.lintegral_prod_right'.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  have hKv_meas : Measurable (Function.uncurry fun z v ↦ K z u v) :=
    hK_meas.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  rw [lintegral_lintegral_swap hKv_meas.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
  have hz_ind : ∀ z : ℝ × ℝ,
      K z u v = (Iio u ×ˢ Iio v).indicator (fun _ ↦ ENNReal.ofReal (2 / (u + v) ^ 3)) z := by
    intro z; dsimp only [K]
    by_cases h1 : z.1 < u <;> by_cases h2 : z.2 < v <;>
      simp [Set.mem_prod, mem_Ioi, mem_Iio, h1, h2]
  simp_rw [hz_ind]
  rw [lintegral_indicator (measurableSet_Iio.prod measurableSet_Iio), lintegral_const,
    Measure.restrict_apply_univ, mul_comm]

/-- **Kantorovich optimality of quantile reflection for `(r + s)⁻¹` on `[0, ∞)`**: for any
atomless Borel probability measure `ν` on `ℝ` supported on `[0, ∞)` (`ν (Iio 0) = 0`),
`quantileReflect ν` is a Kantorovich-optimal self-transport map for `(r, s) ↦ (r + s)⁻¹`. -/
theorem isKantorovichOptimalTransportMap_quantileReflect_inv_add (ν : Measure ℝ)
    [IsProbabilityMeasure ν] [NullSingletonClass ν] (hν : ν (Iio 0) = 0) :
    TauCeti.IsKantorovichOptimalTransportMap
      (fun z : ℝ × ℝ ↦ (ENNReal.ofReal (z.1 + z.2))⁻¹) ν ν (quantileReflect ν) := by
  let c : ℝ × ℝ → ℝ≥0∞ := fun z ↦ (ENNReal.ofReal (z.1 + z.2))⁻¹
  have hc_meas : Measurable c :=
    measurable_inv.comp (ENNReal.measurable_ofReal.comp (measurable_fst.add measurable_snd))
  have hmp : MeasurePreserving (quantileReflect ν) ν ν := measurePreserving_quantileReflect ν
  have hLaw : ProbabilityTheory.HasLaw (quantileReflect ν) ν ν := hmp.hasLaw
  refine ⟨hLaw, le_antisymm ?_ ?_⟩
  swap
  · rw [TauCeti.transportMapCost_def]
    exact TauCeti.transportCost_le_lintegral_of_hasLaw hLaw c
  rw [TauCeti.transportMapCost_eq_lintegral_graphPlan hLaw.aemeasurable hc_meas.aemeasurable]
  refine TauCeti.le_transportCost fun γ hγ ↦ ?_
  have hγ_star : TauCeti.IsCoupling (TauCeti.graphPlan (quantileReflect ν) ν) ν ν :=
    TauCeti.isCoupling_graphPlan hLaw
  rw [lintegral_inv_add_eq_double_layerCake hν hγ_star,
    lintegral_inv_add_eq_double_layerCake hν hγ]
  refine setLIntegral_mono' measurableSet_Ioi fun u _ ↦
    setLIntegral_mono' measurableSet_Ioi fun v _ ↦ mul_le_mul_left ?_ _
  let F : ℝ → ℝ := cdf ν
  have hF_meas : Measurable F := (monotone_cdf ν).measurable
  have hmap_F : ν.map F = volume.restrict (Icc (0 : ℝ) 1) := Measure.cdf_map_eq_volume_restrict ν
  have hae_Ioo : ∀ᵐ r ∂ν, F r ∈ Ioo (0 : ℝ) 1 := by
    rw [ae_iff, show {r : ℝ | ¬ F r ∈ Ioo (0 : ℝ) 1} = F ⁻¹' (Ioo (0 : ℝ) 1)ᶜ from rfl,
      ← Measure.map_apply hF_meas measurableSet_Ioo.compl, hmap_F,
      ← MeasureTheory.restrict_Ioo_eq_restrict_Icc, Measure.restrict_apply measurableSet_Ioo.compl,
      compl_inter_self, measure_empty]
  have hgraph_le : TauCeti.graphPlan (quantileReflect ν) ν (Iio u ×ˢ Iio v) ≤
      ENNReal.ofReal (F u + F v - 1) := by
    rw [TauCeti.graphPlan_prod (measurable_quantileReflect ν).aemeasurable
      measurableSet_Iio measurableSet_Iio]
    have hsub_ae : ((Iio u ∩ quantileReflect ν ⁻¹' Iio v) : Set ℝ) ≤ᵐ[ν]
        F ⁻¹' Icc (1 - F v) (F u) := by
      filter_upwards [hae_Ioo] with r hr ⟨hru, hqv⟩
      rw [mem_preimage, quantileReflect_eq_quantile, mem_Iio] at hqv
      have hFv : 1 - F r ≤ F v :=
        (Measure.quantile_le_iff ν (sub_pos.2 hr.2) (sub_lt_self 1 hr.1)).1 hqv.le
      exact ⟨by linarith, monotone_cdf ν hru.le⟩
    calc ν (Iio u ∩ quantileReflect ν ⁻¹' Iio v)
        ≤ ν (F ⁻¹' Icc (1 - F v) (F u)) := measure_mono_ae hsub_ae
      _ = (ν.map F) (Icc (1 - F v) (F u)) := (Measure.map_apply hF_meas measurableSet_Icc).symm
      _ = (volume.restrict (Icc (0 : ℝ) 1)) (Icc (1 - F v) (F u)) := by rw [hmap_F]
      _ ≤ volume (Icc (1 - F v) (F u)) := Measure.restrict_le_self _
      _ = ENNReal.ofReal (F u + F v - 1) := by rw [Real.volume_Icc]; ring_nf
  have hfrechet_ge : ENNReal.ofReal (F u + F v - 1) ≤ γ (Iio u ×ˢ Iio v) := by
    by_cases hpos : 0 ≤ F u + F v - 1
    · refine (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 ?_
      have hFu : ENNReal.ofReal (F u) = ν (Iio u) :=
        (ofReal_cdf ν u).trans (measure_congr Iio_ae_eq_Iic.symm)
      have hFv : ENNReal.ofReal (F v) = ν (Iio v) :=
        (ofReal_cdf ν v).trans (measure_congr Iio_ae_eq_Iic.symm)
      calc ENNReal.ofReal (F u + F v - 1) + 1
          = ENNReal.ofReal (F u + F v - 1) + ENNReal.ofReal 1 := by simp
        _ = ENNReal.ofReal (F u + F v) := by
            rw [← ENNReal.ofReal_add hpos zero_le_one]; ring_nf
        _ = ENNReal.ofReal (F u) + ENNReal.ofReal (F v) :=
            ENNReal.ofReal_add (cdf_nonneg ν u) (cdf_nonneg ν v)
        _ = ν (Iio u) + ν (Iio v) := by rw [hFu, hFv]
        _ ≤ γ (Iio u ×ˢ Iio v) + 1 :=
            hγ.add_le_measure_prod_add_one measurableSet_Iio measurableSet_Iio
    · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hpos)]
      exact zero_le
  exact hgraph_le.trans hfrechet_ge

end OneDimInverseAdd

/-! ### Explicit antipodal quantile-reflection map for radial densities -/

section RadialCoulombMonge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- For a finite radial density on a nontrivial finite-dimensional real inner product space `E`,
pushing forward along `norm` yields a measure on `ℝ` with null singletons. -/
private theorem nullSingletonClass_map_norm_radial {g : ℝ → ℝ} (hg : Measurable g)
    [IsFiniteMeasure ((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (g ‖x‖))] :
    NullSingletonClass
      (((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (g ‖x‖)).map norm) := by
  let ρ : Measure E := (volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (g ‖x‖)
  refine ⟨fun r ↦ ?_⟩
  rw [Measure.map_apply continuous_norm.measurable (measurableSet_singleton r)]
  have hsub : (norm : E → ℝ) ⁻¹' {r} ⊆ Metric.closedBall (0 : E) r \ Metric.ball (0 : E) r := by
    intro x hx
    rw [mem_preimage, mem_singleton_iff] at hx
    rw [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, hx]
    exact ⟨le_rfl, lt_irrefl r⟩
  have heq_ball : ρ (Metric.closedBall (0 : E) r) = ρ (Metric.ball (0 : E) r) := by
    rw [withDensity_apply _ Metric.isClosed_closedBall.measurableSet,
      withDensity_apply _ Metric.isOpen_ball.measurableSet,
      setLIntegral_closedBall_zero_radial (g := fun s ↦ ENNReal.ofReal (g s))
        (ENNReal.measurable_ofReal.comp hg) r,
      setLIntegral_openBall_zero_radial (g := fun s ↦ ENNReal.ofReal (g s))
        (ENNReal.measurable_ofReal.comp hg) r]
  refine measure_mono_null hsub ?_
  rw [measure_sdiff Metric.ball_subset_closedBall Metric.isOpen_ball.measurableSet.nullMeasurableSet
    (measure_ne_top ρ _), heq_ball, tsub_self]

/-- **Polar-coordinate Lebesgue-integral formula for the radial CDF**: for a radial probability
measure `ρ = volume.withDensity (fun x ↦ ENNReal.ofReal (g ‖x‖))` on `E`, the cumulative
distribution function of `ρ.map norm` at `r` satisfies
`ENNReal.ofReal (cdf (ρ.map norm) r) = d * vol(B(0, 1)) * ∫⁻ s in (0, r), s ^ (d - 1) * g(s)`. -/
theorem cdf_map_norm_radial_eq_lintegral {g : ℝ → ℝ} (hg : Measurable g)
    [IsProbabilityMeasure ((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (g ‖x‖))]
    (r : ℝ) :
    ENNReal.ofReal
        (cdf (((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (g ‖x‖)).map norm) r) =
      (Module.finrank ℝ E : ℝ≥0∞) * (volume : Measure E) (Metric.ball 0 1) *
        ∫⁻ s in Ioo (0 : ℝ) r,
          ENNReal.ofReal (s ^ (Module.finrank ℝ E - 1)) * ENNReal.ofReal (g s) := by
  let ρ : Measure E := (volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (g ‖x‖)
  have hnm : Measurable (norm : E → ℝ) := continuous_norm.measurable
  have : IsProbabilityMeasure (ρ.map norm) :=
    (Measure.isProbabilityMeasure_map_iff hnm.aemeasurable).2 inferInstance
  have hpre : (norm : E → ℝ) ⁻¹' Iic r = Metric.closedBall (0 : E) r := by
    ext x; simp [Metric.mem_closedBall]
  rw [ofReal_cdf (ρ.map norm) r, Measure.map_apply hnm measurableSet_Iic, hpre,
    withDensity_apply _ Metric.isClosed_closedBall.measurableSet,
    setLIntegral_closedBall_zero_radial (g := fun s ↦ ENNReal.ofReal (g s))
      (ENNReal.measurable_ofReal.comp hg) r,
    (volume : Measure E).toSphere_apply_univ]

/-- **Polar-coordinate Bochner-integral formula for the radial CDF**: for `r ≥ 0` and a radial
probability measure `ρ = volume.withDensity (fun x ↦ ENNReal.ofReal (g ‖x‖))` on `E`,
`cdf (ρ.map norm) r = ∫ s in 0..r, d * vol(B(0, 1)) * max (g s) 0 * s ^ (d - 1)`. -/
theorem cdf_map_norm_radial_eq_integral {g : ℝ → ℝ} (hg : Measurable g)
    [IsProbabilityMeasure ((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (g ‖x‖))]
    {r : ℝ} (hr : 0 ≤ r) :
    cdf (((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (g ‖x‖)).map norm) r =
      ∫ s in (0 : ℝ)..r,
        (Module.finrank ℝ E : ℝ) * (volume : Measure E).real (Metric.ball 0 1) *
          max (g s) 0 * s ^ (Module.finrank ℝ E - 1) := by
  let ρ : Measure E := (volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (g ‖x‖)
  let d : ℕ := Module.finrank ℝ E
  have hnm : Measurable (norm : E → ℝ) := continuous_norm.measurable
  have : IsProbabilityMeasure (ρ.map norm) :=
    (Measure.isProbabilityMeasure_map_iff hnm.aemeasurable).2 inferInstance
  have hc0 : (volume : Measure E).toSphere univ ≠ 0 := fun h0 ↦
    (volume : Measure E).toSphere_ne_zero (Measure.measure_univ_eq_zero.1 h0)
  have hlhs := cdf_map_norm_radial_eq_lintegral (E := E) hg r
  rw [← (volume : Measure E).toSphere_apply_univ] at hlhs
  have hcongr : ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (s ^ (d - 1)) * ENNReal.ofReal (g s) =
      ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (max (g s) 0 * s ^ (d - 1)) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hpow : 0 ≤ s ^ (d - 1) := pow_nonneg hs.1.le _
    rw [show ENNReal.ofReal (g s) = ENNReal.ofReal (max (g s) 0) by
      rcases le_total 0 (g s) with h | h
      · rw [max_eq_left h]
      · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero],
      ← ENNReal.ofReal_mul hpow, mul_comm]
  rw [hcongr] at hlhs
  have hlt_top : ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (max (g s) 0 * s ^ (d - 1)) ≠ ⊤ := by
    intro htop; rw [htop, ENNReal.mul_top hc0] at hlhs; exact ENNReal.ofReal_ne_top hlhs
  have hf_meas : Measurable fun s : ℝ ↦ max (g s) 0 * s ^ (d - 1) :=
    (hg.max measurable_const).mul (measurable_id.pow_const _)
  have hf_nn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) r)] fun s : ℝ ↦ max (g s) 0 * s ^ (d - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact mul_nonneg (le_max_right _ _) (pow_nonneg hs.1.le _)
  have hint : IntegrableOn (fun s : ℝ ↦ max (g s) 0 * s ^ (d - 1)) (Ioo (0 : ℝ) r) volume :=
    (lintegral_ofReal_ne_top_iff_integrable hf_meas.aestronglyMeasurable hf_nn).1 hlt_top
  rw [← ofReal_integral_eq_lintegral_ofReal hint hf_nn] at hlhs
  have hts : (volume : Measure E).toSphere univ =
      ENNReal.ofReal ((d : ℝ) * (volume : Measure E).real (Metric.ball 0 1)) := by
    rw [← (volume : Measure E).toSphere_real_apply_univ, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hts_nn : 0 ≤ (d : ℝ) * (volume : Measure E).real (Metric.ball 0 1) :=
    mul_nonneg (Nat.cast_nonneg d) measureReal_nonneg
  rw [hts, ← ENNReal.ofReal_mul hts_nn] at hlhs
  have hint_nn : 0 ≤ ∫ s in Ioo (0 : ℝ) r, max (g s) 0 * s ^ (d - 1) :=
    setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      mul_nonneg (le_max_right _ _) (pow_nonneg hs.1.le _)
  have heq_real : cdf (ρ.map norm) r =
      (d : ℝ) * (volume : Measure E).real (Metric.ball 0 1) *
        ∫ s in Ioo (0 : ℝ) r, max (g s) 0 * s ^ (d - 1) :=
    (ENNReal.ofReal_eq_ofReal_iff (cdf_nonneg _ r) (mul_nonneg hts_nn hint_nn)).1 hlhs
  rw [heq_real, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr,
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun s _ ↦ by dsimp only [d]; ring

/-- **Explicit antipodal quantile-reflection optimal Coulomb self-transport map**: for any radial
probability measure `ρ = volume.withDensity (fun x ↦ ENNReal.ofReal (g ‖x‖))` on a nontrivial
finite-dimensional real inner product space `E`, `antipodalRadialMap (quantileReflect (ρ.map norm))`
is `ρ`-preserving, Kantorovich-optimal for the Coulomb cost `z ↦ (ENNReal.ofReal (dist z.1 z.2))⁻¹`,
and `ρ`-almost everywhere unique among Kantorovich-optimal self-transport maps. -/
theorem isKantorovichOptimalTransportMap_antipodal_quantileReflect {g : ℝ → ℝ} (hg : Measurable g)
    [IsProbabilityMeasure ((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (g ‖x‖))] :
    let ρ : Measure E := (volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (g ‖x‖)
    let T : E → E := antipodalRadialMap (E := E) (quantileReflect (ρ.map norm))
    MeasurePreserving T ρ ρ ∧
      TauCeti.IsKantorovichOptimalTransportMap
        (fun z : E × E ↦ (ENNReal.ofReal (dist z.1 z.2))⁻¹) ρ ρ T ∧
      ∀ S : E → E,
        TauCeti.IsKantorovichOptimalTransportMap
          (fun z : E × E ↦ (ENNReal.ofReal (dist z.1 z.2))⁻¹) ρ ρ S →
          S =ᵐ[ρ] T := by
  intro ρ T
  let ν : Measure ℝ := ρ.map norm
  let τ : ℝ → ℝ := quantileReflect ν
  let c : E × E → ℝ≥0∞ := fun z ↦ (ENNReal.ofReal (dist z.1 z.2))⁻¹
  let c1 : ℝ × ℝ → ℝ≥0∞ := fun w ↦ (ENNReal.ofReal (w.1 + w.2))⁻¹
  have hnm : Measurable (norm : E → ℝ) := continuous_norm.measurable
  have hρ_ac : ρ ≪ (volume : Measure E) := withDensity_absolutelyContinuous (volume : Measure E) _
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hnm.aemeasurable).2 inferInstance
  have hν_noAtoms : NullSingletonClass ν := nullSingletonClass_map_norm_radial hg
  have hν_nn : ν (Iio 0) = 0 := by
    have hempty : (norm : E → ℝ) ⁻¹' Iio (0 : ℝ) = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ not_lt_of_ge (norm_nonneg x) hx
    rw [Measure.map_apply hnm measurableSet_Iio, hempty, measure_empty]
  have hτ_mp : MeasurePreserving τ ν ν := measurePreserving_quantileReflect ν
  have hT_mp : MeasurePreserving T ρ ρ :=
    measurePreserving_antipodalRadialMap (g := fun s ↦ ENNReal.ofReal (g s))
      (ENNReal.measurable_ofReal.comp hg) hτ_mp
  have hτ_opt : TauCeti.IsKantorovichOptimalTransportMap c1 ν ν τ :=
    isKantorovichOptimalTransportMap_quantileReflect_inv_add ν hν_nn
  have hT_opt : TauCeti.IsKantorovichOptimalTransportMap c ρ ρ T := by
    refine ⟨hT_mp.hasLaw, le_antisymm ?_ ?_⟩
    swap
    · rw [TauCeti.transportMapCost_def]
      exact TauCeti.transportCost_le_lintegral_of_hasLaw hT_mp.hasLaw c
    have hae_x0 : ∀ᵐ x ∂ρ, x ≠ 0 := by
      rw [ae_iff]; simp [hρ_ac (measure_singleton (0 : E))]
    have hae_τ_nn : ∀ᵐ x ∂ρ, 0 ≤ τ ‖x‖ := by
      have hae_r : ∀ᵐ r ∂ν, 0 ≤ r := ae_iff.2 (by convert hν_nn using 2; ext r; simp)
      exact ae_of_ae_map hnm.aemeasurable (hτ_mp.quasiMeasurePreserving.ae hae_r)
    have hc1_meas : Measurable c1 :=
      measurable_inv.comp (ENNReal.measurable_ofReal.comp (measurable_fst.add measurable_snd))
    have hmap_cost : TauCeti.transportMapCost c ρ T = TauCeti.transportMapCost c1 ν τ := by
      rw [TauCeti.transportMapCost_def, TauCeti.transportMapCost_def]
      have hcongr : ∫⁻ x, c (x, T x) ∂ρ = ∫⁻ x, (ENNReal.ofReal (‖x‖ + τ ‖x‖))⁻¹ ∂ρ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae_x0, hae_τ_nn] with x hx0 hτx
        dsimp only [c, T]; rw [dist_self_antipodalRadialMap hx0 hτx]
      have hf1_meas : Measurable fun r : ℝ ↦ c1 (r, τ r) :=
        hc1_meas.comp (measurable_id.prodMk (measurable_quantileReflect ν))
      rw [hcongr, ← lintegral_map hf1_meas hnm]
    rw [hmap_cost, hτ_opt.transportMapCost_eq]
    refine TauCeti.le_transportCost fun π hπ ↦ ?_
    let γ : Measure (ℝ × ℝ) := π.map (Prod.map norm norm)
    have hprod_nm : Measurable (Prod.map (norm : E → ℝ) (norm : E → ℝ)) := hnm.prodMap hnm
    have hγ : TauCeti.IsCoupling γ ν ν := ⟨by
      rw [Measure.fst, Measure.map_map measurable_fst hprod_nm,
        show Prod.fst ∘ Prod.map (norm : E → ℝ) (norm : E → ℝ) = norm ∘ Prod.fst from rfl,
        ← Measure.map_map hnm measurable_fst, ← Measure.fst, hπ.fst_eq], by
      rw [Measure.snd, Measure.map_map measurable_snd hprod_nm,
        show Prod.snd ∘ Prod.map (norm : E → ℝ) (norm : E → ℝ) = norm ∘ Prod.snd from rfl,
        ← Measure.map_map hnm measurable_snd, ← Measure.snd, hπ.snd_eq]⟩
    calc TauCeti.transportCost c1 ν ν
        ≤ ∫⁻ w, c1 w ∂γ := TauCeti.transportCost_le_lintegral hγ c1
      _ = ∫⁻ z, (ENNReal.ofReal (‖z.1‖ + ‖z.2‖))⁻¹ ∂π := lintegral_map hc1_meas hprod_nm
      _ ≤ ∫⁻ z, c z ∂π :=
          lintegral_mono fun z ↦ ENNReal.inv_le_inv.2
            (ENNReal.ofReal_le_ofReal (by rw [dist_eq_norm]; exact norm_sub_le z.1 z.2))
  obtain ⟨T₀, _, _, _, _, huniq₀⟩ := exists_kantorovichOptimalTransportMap_inv_dist_self ρ hρ_ac
  exact ⟨hT_mp, hT_opt, fun S hS ↦ (huniq₀ S hS).trans (huniq₀ T hT_opt).symm⟩

end RadialCoulombMonge

/-! ### Non-vacuity benchmarks and hypothesis-sharpness counterexamples -/

section Witnesses

/-- **1D uniform benchmark on `[-1, 1]`**: for the uniform probability measure
`ρ = volume.withDensity ((Icc (-1) 1).indicator (1 / 2))` on `ℝ` (radial profile
`g = (Icc 0 1).indicator (1 / 2)`), `quantileReflect (ρ.map norm) r = 1 - r` on `(0, 1)`, the
optimal Coulomb self-transport map sends `x ∈ (0, 1)` to `x - 1` and `x ∈ (-1, 0)` to `x + 1`, and
both the Kantorovich and Monge Coulomb values equal `1`. -/
theorem coulombMonge_uniform_Icc_real :
    let g : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator fun _ ↦ (1 / 2 : ℝ)
    let ρ : Measure ℝ := (volume : Measure ℝ).withDensity fun x ↦ ENNReal.ofReal (g ‖x‖)
    let ν : Measure ℝ := ρ.map norm
    let T : ℝ → ℝ := antipodalRadialMap (E := ℝ) (quantileReflect ν)
    let c : ℝ × ℝ → ℝ≥0∞ := fun z ↦ (ENNReal.ofReal (dist z.1 z.2))⁻¹
    IsProbabilityMeasure ρ ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, quantileReflect ν r = 1 - r) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, T x = x - 1) ∧
      (∀ x ∈ Ioo (-1 : ℝ) 0, T x = x + 1) ∧
      TauCeti.IsKantorovichOptimalTransportMap c ρ ρ T ∧
      TauCeti.transportCost c ρ ρ = 1 ∧
      TauCeti.mongeCost c ρ ρ = 1 := by
  intro g ρ ν T c
  have hg_meas : Measurable g := measurable_const.indicator measurableSet_Icc
  have hdens_eq : (fun x : ℝ ↦ ENNReal.ofReal (g ‖x‖)) =
      (Icc (-1 : ℝ) 1).indicator fun _ ↦ (1 / 2 : ℝ≥0∞) := by
    ext x; simp only [g, Real.norm_eq_abs]
    by_cases hx : |x| ≤ 1
    · have hx1 : |x| ∈ Icc (0 : ℝ) 1 := ⟨abs_nonneg x, hx⟩
      have hx2 : x ∈ Icc (-1 : ℝ) 1 := abs_le.1 hx
      rw [Set.indicator_of_mem hx1, Set.indicator_of_mem hx2]; simp
    · have hx1 : |x| ∉ Icc (0 : ℝ) 1 := fun h ↦ hx h.2
      have hx2 : x ∉ Icc (-1 : ℝ) 1 := fun h ↦ hx (abs_le.2 h)
      rw [Set.indicator_of_notMem hx1, Set.indicator_of_notMem hx2, ENNReal.ofReal_zero]
  have hρ_prob : IsProbabilityMeasure ρ := ⟨by
    change (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (g ‖x‖)) Set.univ = 1
    rw [hdens_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_indicator measurableSet_Icc, lintegral_const, Measure.restrict_apply_univ,
      Real.volume_Icc, show (1 - -1 : ℝ) = 2 by norm_num, ENNReal.ofReal_ofNat, one_div,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩
  have hnm : Measurable (norm : ℝ → ℝ) := continuous_norm.measurable
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hnm.aemeasurable).2 inferInstance
  have hν_noAtoms : NullSingletonClass ν := nullSingletonClass_map_norm_radial (E := ℝ) hg_meas
  have hcdf_Icc : ∀ r ∈ Icc (0 : ℝ) 1, cdf ν r = r := by
    intro r hr
    have hl := cdf_map_norm_radial_eq_lintegral (E := ℝ) hg_meas r
    have hball_real : (volume : Measure ℝ) (Metric.ball 0 1) = 2 := by
      rw [Real.ball_eq_Ioo, Real.volume_Ioo]; norm_num
    have hint_r : ∫⁻ s in Ioo (0 : ℝ) r,
        ENNReal.ofReal (s ^ (Module.finrank ℝ ℝ - 1)) * ENNReal.ofReal (g s) =
          (1 / 2 : ℝ≥0∞) * ENNReal.ofReal r := by
      have hcongr : ∀ s ∈ Ioo (0 : ℝ) r,
          ENNReal.ofReal (s ^ (Module.finrank ℝ ℝ - 1)) * ENNReal.ofReal (g s) =
            (1 / 2 : ℝ≥0∞) := fun s hs ↦ by
        have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le.trans hr.2⟩
        simp only [Module.finrank_self, Nat.sub_self, pow_zero, ENNReal.ofReal_one, one_mul, g,
          Set.indicator_of_mem hs_mem]
        simp
      rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, lintegral_const,
        Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
    rw [hint_r, Module.finrank_self, Nat.cast_one, one_mul, hball_real, ← mul_assoc, one_div,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul] at hl
    exact (ENNReal.ofReal_eq_ofReal_iff (cdf_nonneg ν r) hr.1).1 hl
  have hν_Icc : ∀ᵐ r ∂ν, r ∈ Icc (0 : ℝ) 1 := by
    rw [ae_iff]; change (ρ.map norm) (Icc (0 : ℝ) 1)ᶜ = 0
    rw [Measure.map_apply hnm measurableSet_Icc.compl,
      show (norm : ℝ → ℝ) ⁻¹' (Icc (0 : ℝ) 1)ᶜ = (Icc (-1 : ℝ) 1)ᶜ by
        ext x; simp [Real.norm_eq_abs, abs_le]]
    change (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (g ‖x‖)) (Icc (-1 : ℝ) 1)ᶜ = 0
    rw [hdens_eq, withDensity_apply _ measurableSet_Icc.compl,
      lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
      inter_compl_self, Measure.restrict_empty, lintegral_zero_measure]
  have hmono_cdf : StrictMonoOn (cdf ν) (Icc (0 : ℝ) 1) := fun a ha b hb hab ↦ by
    rw [hcdf_Icc a ha, hcdf_Icc b hb]; exact hab
  have hqr : ∀ r ∈ Ioo (0 : ℝ) 1, quantileReflect ν r = 1 - r := fun r hr ↦ by
    rw [quantileReflect_eq_quantile, hcdf_Icc r ⟨hr.1.le, hr.2.le⟩]
    exact (Measure.quantile_eq_iff_of_ae_mem_of_strictMonoOn ν ordConnected_Icc hν_Icc
      (Measure.continuous_cdf_of_noAtoms ν) hmono_cdf
      ⟨by linarith [hr.2], by linarith [hr.1]⟩).2
      ⟨⟨by linarith [hr.2], by linarith [hr.1]⟩,
        hcdf_Icc (1 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩⟩
  have hT_pos : ∀ x ∈ Ioo (0 : ℝ) 1, T x = x - 1 := fun x hx ↦ by
    dsimp only [T]
    rw [antipodalRadialMap_def, Real.norm_of_nonneg hx.1.le, hqr x hx, smul_eq_mul]
    field_simp [hx.1.ne']; ring
  have hT_neg : ∀ x ∈ Ioo (-1 : ℝ) 0, T x = x + 1 := fun x hx ↦ by
    have hnx : ‖x‖ = -x := by rw [Real.norm_eq_abs, abs_of_neg hx.2]
    dsimp only [T]
    rw [antipodalRadialMap_def, hnx, hqr (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩, smul_eq_mul]
    field_simp [hx.2.ne]; ring
  obtain ⟨_, hT_opt, _⟩ :=
    isKantorovichOptimalTransportMap_antipodal_quantileReflect (E := ℝ) hg_meas
  have hcost_eq_one : TauCeti.transportCost c ρ ρ = 1 := by
    rw [← hT_opt.transportMapCost_eq, TauCeti.transportMapCost_def]
    have hae_union : ∀ᵐ x ∂ρ, x ∈ Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1 := by
      have hcompl : (Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1)ᶜ = (Icc (-1 : ℝ) 1)ᶜ ∪ {-1, 0, 1} := by
        ext x
        simp only [mem_compl_iff, mem_union, mem_Ioo, mem_Icc, mem_insert_iff, mem_singleton_iff]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · by_cases hx : -1 ≤ x ∧ x ≤ 1
          · right
            rcases eq_or_lt_of_le hx.1 with rfl | h1
            · exact Or.inl rfl
            · rcases eq_or_lt_of_le hx.2 with rfl | h2
              · exact Or.inr (Or.inr rfl)
              · rcases lt_trichotomy x 0 with hneg | rfl | hpos
                · exact False.elim (h (Or.inl ⟨h1, hneg⟩))
                · exact Or.inr (Or.inl rfl)
                · exact False.elim (h (Or.inr ⟨hpos, h2⟩))
          · exact Or.inl hx
        · rcases h with hx | rfl | rfl | rfl
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact hx ⟨by linarith, by linarith⟩
          all_goals norm_num
      rw [ae_iff]; change ρ (Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1)ᶜ = 0; rw [hcompl]
      refine measure_union_null ?_
        (withDensity_absolutelyContinuous (volume : Measure ℝ) _
          (((Set.finite_singleton (1 : ℝ)).insert 0).insert (-1) |>.measure_zero _))
      change (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (g ‖x‖)) (Icc (-1 : ℝ) 1)ᶜ = 0
      rw [hdens_eq, withDensity_apply _ measurableSet_Icc.compl,
        lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
        inter_compl_self, Measure.restrict_empty, lintegral_zero_measure]
    have hcongr : ∀ᵐ x ∂ρ, c (x, T x) = 1 := by
      filter_upwards [hae_union] with x hx
      rcases hx with hx | hx
      · dsimp only [c]; rw [hT_neg x hx, Real.dist_eq]; norm_num
      · dsimp only [c]; rw [hT_pos x hx, Real.dist_eq]; norm_num
    rw [lintegral_congr_ae hcongr, lintegral_const, measure_univ, one_mul]
  exact ⟨hρ_prob, hqr, hT_pos, hT_neg, hT_opt, hcost_eq_one,
    hT_opt.mongeCost_eq_transportCost.trans hcost_eq_one⟩

/-- **2D unit-disk benchmark on `EuclideanSpace ℝ (Fin 2)`**: for the uniform probability measure
`ρ` on the unit disk `Metric.ball 0 1` in `EuclideanSpace ℝ (Fin 2)`, the radial CDF on `[0, 1]` is
`r ↦ r ^ 2`, `quantileReflect (ρ.map norm) r = √(1 - r ^ 2)` on `(0, 1)`, and the antipodal radial
map `x ↦ -(√(1 - ‖x‖ ^ 2) / ‖x‖) • x` is Kantorovich-optimal with finite positive Coulomb cost. -/
theorem coulombMonge_unitBall_euclidean2 :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let V : ℝ := (volume : Measure E2).real (Metric.ball (0 : E2) 1)
    let g : ℝ → ℝ := (Iio (1 : ℝ)).indicator fun _ ↦ V⁻¹
    let ρ : Measure E2 := (volume : Measure E2).withDensity fun x ↦ ENNReal.ofReal (g ‖x‖)
    let ν : Measure ℝ := ρ.map norm
    let T : E2 → E2 := antipodalRadialMap (E := E2) (quantileReflect ν)
    let c : E2 × E2 → ℝ≥0∞ := fun z ↦ (ENNReal.ofReal (dist z.1 z.2))⁻¹
    IsProbabilityMeasure ρ ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, quantileReflect ν r = √(1 - r ^ 2)) ∧
      TauCeti.IsKantorovichOptimalTransportMap c ρ ρ T ∧
      0 < TauCeti.transportCost c ρ ρ ∧
      TauCeti.transportCost c ρ ρ < ⊤ := by
  intro E2 V g ρ ν T c
  have hnt : Nontrivial E2 := ⟨0, EuclideanSpace.single 0 1, fun h ↦ by
    have := congrArg (fun v : E2 ↦ v 0) h; simp at this⟩
  have hvol_pos : 0 < (volume : Measure E2) (Metric.ball (0 : E2) 1) :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have hvol_fin : (volume : Measure E2) (Metric.ball (0 : E2) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hV_pos : 0 < V := ENNReal.toReal_pos hvol_pos.ne' hvol_fin
  have hofReal_V : ENNReal.ofReal V = (volume : Measure E2) (Metric.ball (0 : E2) 1) :=
    ENNReal.ofReal_toReal hvol_fin
  have hg_meas : Measurable g := measurable_const.indicator measurableSet_Iio
  have hdens_eq : (fun x : E2 ↦ ENNReal.ofReal (g ‖x‖)) =
      (Metric.ball (0 : E2) 1).indicator fun _ ↦ ENNReal.ofReal V⁻¹ := by
    ext x
    by_cases hx : ‖x‖ < 1
    · rw [Set.indicator_of_mem (by simpa [Metric.mem_ball] using hx)]; dsimp only [g]
      rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem (by simpa [Metric.mem_ball] using hx)]; dsimp only [g]
      rw [Set.indicator_of_notMem hx, ENNReal.ofReal_zero]
  have hρ_prob : IsProbabilityMeasure ρ := ⟨by
    change (volume : Measure E2).withDensity (fun x ↦ ENNReal.ofReal (g ‖x‖)) Set.univ = 1
    rw [hdens_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_indicator Metric.isOpen_ball.measurableSet, lintegral_const,
      Measure.restrict_apply_univ, ← hofReal_V, ← ENNReal.ofReal_mul (inv_nonneg.2 hV_pos.le),
      inv_mul_cancel₀ hV_pos.ne', ENNReal.ofReal_one]⟩
  have hnm : Measurable (norm : E2 → ℝ) := continuous_norm.measurable
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hnm.aemeasurable).2 inferInstance
  have hν_noAtoms : NullSingletonClass ν := nullSingletonClass_map_norm_radial (E := E2) hg_meas
  have hfinrank : Module.finrank ℝ E2 = 2 := by simp [E2]
  have hcdf_Icc : ∀ r ∈ Icc (0 : ℝ) 1, cdf ν r = r ^ 2 := by
    intro r hr
    have hl := cdf_map_norm_radial_eq_lintegral (E := E2) hg_meas r
    have hint_r : ∫⁻ s in Ioo (0 : ℝ) r,
        ENNReal.ofReal (s ^ (Module.finrank ℝ E2 - 1)) * ENNReal.ofReal (g s) =
          ENNReal.ofReal V⁻¹ * ENNReal.ofReal (r ^ 2 / 2) := by
      have hcongr : ∀ s ∈ Ioo (0 : ℝ) r,
          ENNReal.ofReal (s ^ (Module.finrank ℝ E2 - 1)) * ENNReal.ofReal (g s) =
            ENNReal.ofReal V⁻¹ * ENNReal.ofReal (s ^ 1) := fun s hs ↦ by
        rw [hfinrank, show 2 - 1 = 1 from rfl]; dsimp only [g]
        rw [Set.indicator_of_mem (hs.2.trans_le hr.2), mul_comm]
      rw [setLIntegral_congr_fun measurableSet_Ioo hcongr,
        lintegral_const_mul _ (by fun_prop), TauCeti.lintegral_ofReal_pow_Ioo 1 hr.1]
      norm_num
    rw [hint_r, hfinrank, Nat.cast_ofNat, ← hofReal_V] at hl
    have hsimp : (2 : ℝ≥0∞) * ENNReal.ofReal V * (ENNReal.ofReal V⁻¹ * ENNReal.ofReal (r ^ 2 / 2)) =
        ENNReal.ofReal (r ^ 2) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_mul (inv_nonneg.2 hV_pos.le),
        ← ENNReal.ofReal_mul (mul_nonneg zero_le_two hV_pos.le)]
      congr 1; field_simp [hV_pos.ne']
    rw [hsimp] at hl
    exact (ENNReal.ofReal_eq_ofReal_iff (cdf_nonneg ν r) (sq_nonneg r)).1 hl
  have hν_Icc : ∀ᵐ r ∂ν, r ∈ Icc (0 : ℝ) 1 := by
    rw [ae_iff]; change (ρ.map norm) (Icc (0 : ℝ) 1)ᶜ = 0
    rw [Measure.map_apply hnm measurableSet_Icc.compl]
    have hsub : (norm : E2 → ℝ) ⁻¹' (Icc (0 : ℝ) 1)ᶜ ⊆ (Metric.ball (0 : E2) 1)ᶜ := fun x hx ↦ by
      simp only [mem_preimage, mem_compl_iff, mem_Icc, Metric.mem_ball, dist_zero_right] at hx ⊢
      exact fun hlt ↦ hx ⟨norm_nonneg x, hlt.le⟩
    refine measure_mono_null hsub ?_
    change (volume : Measure E2).withDensity (fun x ↦ ENNReal.ofReal (g ‖x‖))
      (Metric.ball (0 : E2) 1)ᶜ = 0
    rw [hdens_eq, withDensity_apply _ Metric.isOpen_ball.measurableSet.compl,
      lintegral_indicator Metric.isOpen_ball.measurableSet,
      Measure.restrict_restrict Metric.isOpen_ball.measurableSet, inter_compl_self,
      Measure.restrict_empty, lintegral_zero_measure]
  obtain ⟨hT_mp, hT_opt, _⟩ :=
    isKantorovichOptimalTransportMap_antipodal_quantileReflect (E := E2) hg_meas
  have hmono_cdf : StrictMonoOn (cdf ν) (Icc (0 : ℝ) 1) := fun a ha b hb hab ↦ by
    rw [hcdf_Icc a ha, hcdf_Icc b hb]; nlinarith [ha.1, hb.1]
  have hqr : ∀ r ∈ Ioo (0 : ℝ) 1, quantileReflect ν r = √(1 - r ^ 2) := fun r hr ↦ by
    have hsq_lt : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
    have hsq_pos : 0 < r ^ 2 := sq_pos_of_pos hr.1
    have hsqrt_mem : √(1 - r ^ 2) ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.2 (by linarith)⟩
    rw [quantileReflect_eq_quantile, hcdf_Icc r ⟨hr.1.le, hr.2.le⟩]
    exact (Measure.quantile_eq_iff_of_ae_mem_of_strictMonoOn ν ordConnected_Icc hν_Icc
      (Measure.continuous_cdf_of_noAtoms ν) hmono_cdf ⟨by linarith, by linarith⟩).2
      ⟨hsqrt_mem, by rw [hcdf_Icc _ hsqrt_mem, Real.sq_sqrt (by linarith)]⟩
  have hcost_pos : 0 < TauCeti.transportCost c ρ ρ := by
    rw [← hT_opt.transportMapCost_eq, TauCeti.transportMapCost_def]
    have hae_ball : ∀ᵐ x ∂ρ, x ∈ Metric.ball (0 : E2) 1 := by
      rw [ae_iff]
      change (volume : Measure E2).withDensity (fun x ↦ ENNReal.ofReal (g ‖x‖))
        (Metric.ball (0 : E2) 1)ᶜ = 0
      rw [hdens_eq, withDensity_apply _ Metric.isOpen_ball.measurableSet.compl,
        lintegral_indicator Metric.isOpen_ball.measurableSet,
        Measure.restrict_restrict Metric.isOpen_ball.measurableSet, inter_compl_self,
        Measure.restrict_empty, lintegral_zero_measure]
    have hae_ge : ∀ᵐ x ∂ρ, (1 / 2 : ℝ≥0∞) ≤ c (x, T x) := by
      filter_upwards [hae_ball, hT_mp.quasiMeasurePreserving.ae hae_ball] with x hx hTx
      rw [Metric.mem_ball, dist_zero_right] at hx hTx
      have hdist_le : dist x (T x) ≤ 2 := by
        calc dist x (T x) = ‖x - T x‖ := dist_eq_norm x (T x)
          _ ≤ ‖x‖ + ‖T x‖ := norm_sub_le x (T x)
          _ ≤ 2 := by linarith
      dsimp only [c]
      rw [show (1 / 2 : ℝ≥0∞) = (ENNReal.ofReal 2)⁻¹ by norm_num]
      exact ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal hdist_le)
    calc (0 : ℝ≥0∞) < 1 / 2 := by norm_num
      _ = ∫⁻ _, (1 / 2 : ℝ≥0∞) ∂ρ := by simp
      _ ≤ ∫⁻ x, c (x, T x) ∂ρ := lintegral_mono_ae hae_ge
  have hcost_fin : TauCeti.transportCost c ρ ρ < ⊤ := by
    rw [← hT_opt.transportMapCost_eq, TauCeti.transportMapCost_def]
    have hae_Ioo : ∀ᵐ x ∂ρ, ‖x‖ ∈ Ioo (0 : ℝ) 1 := by
      have hae_r : ∀ᵐ r ∂ν, r ∈ Ioo (0 : ℝ) 1 := by
        filter_upwards [hν_Icc, Measure.ae_ne ν 0, Measure.ae_ne ν 1] with r hr h0 h1
        exact ⟨lt_of_le_of_ne hr.1 (Ne.symm h0), lt_of_le_of_ne hr.2 h1⟩
      exact ae_of_ae_map hnm.aemeasurable hae_r
    have hae_le : ∀ᵐ x ∂ρ, c (x, T x) ≤ 1 := by
      filter_upwards [hae_Ioo] with x hx
      have hx0 : x ≠ 0 := norm_pos_iff.1 hx.1
      have hτ_nn : 0 ≤ quantileReflect ν ‖x‖ := by rw [hqr ‖x‖ hx]; exact Real.sqrt_nonneg _
      have hdist_ge : 1 ≤ dist x (T x) := by
        dsimp only [T]
        rw [dist_self_antipodalRadialMap hx0 hτ_nn, hqr ‖x‖ hx]
        have hsqrt_ge : 1 - ‖x‖ ≤ √(1 - ‖x‖ ^ 2) := by
          rw [Real.le_sqrt (by linarith [hx.2]) (by nlinarith [hx.1, hx.2])]
          nlinarith [hx.1, hx.2]
        linarith
      dsimp only [c]
      simpa using ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal hdist_ge)
    calc ∫⁻ x, c (x, T x) ∂ρ ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂ρ := lintegral_mono_ae hae_le
      _ = 1 := by simp
      _ < ⊤ := ENNReal.one_lt_top
  exact ⟨hρ_prob, hqr, hT_opt, hcost_pos, hcost_fin⟩

/-- **Hypothesis-sharpness counterexample (`ρ ≪ volume` cannot be dropped)**: the symmetric atomic
probability measure `ρ = (1 / 2) • δ₀ + (1 / 4) • δ₋₁ + (1 / 4) • δ₁` on `ℝ` has finite Kantorovich
Coulomb self-transport cost (`≤ 1`), yet its Monge Coulomb value is `⊤` and it admits no
Kantorovich-optimal Monge self-transport map. -/
theorem not_exists_coulombMonge_threeAtom_real :
    let ρ : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 +
      (1 / 4 : ℝ≥0∞) • Measure.dirac (-1) + (1 / 4 : ℝ≥0∞) • Measure.dirac 1
    let c : ℝ × ℝ → ℝ≥0∞ := fun z ↦ (ENNReal.ofReal (dist z.1 z.2))⁻¹
    IsProbabilityMeasure ρ ∧
      TauCeti.transportCost c ρ ρ ≤ 1 ∧
      TauCeti.mongeCost c ρ ρ = ⊤ ∧
      ¬ ∃ T : ℝ → ℝ, TauCeti.IsKantorovichOptimalTransportMap c ρ ρ T := by
  intro ρ c
  have h14_add : (1 / 4 : ℝ≥0∞) + (1 / 4 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) := by
    have h14 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by simp
    have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by simp
    rw [h14, h12, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    norm_num
  have h4_inv : (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    simpa only [one_div] using h14_add
  have h2_inv : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
    simpa only [one_div] using ENNReal.add_halves (1 : ℝ≥0∞)
  have hprob : IsProbabilityMeasure ρ := ⟨by
    simp only [ρ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, one_div]
    rw [add_assoc, h4_inv, h2_inv]⟩
  let π : Measure (ℝ × ℝ) :=
    (1 / 4 : ℝ≥0∞) • Measure.dirac (0, 1) + (1 / 4 : ℝ≥0∞) • Measure.dirac (0, -1) +
      (1 / 4 : ℝ≥0∞) • Measure.dirac (1, 0) + (1 / 4 : ℝ≥0∞) • Measure.dirac (-1, 0)
  have hπ_coupl : TauCeti.IsCoupling π ρ ρ := ⟨by
    simp only [Measure.fst, π, ρ, Measure.map_add _ _ measurable_fst,
      Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_dirac' measurable_fst, one_div]
    rw [← add_smul, h4_inv]; abel, by
    simp only [Measure.snd, π, ρ, Measure.map_add _ _ measurable_snd,
      Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_dirac' measurable_snd, one_div]
    rw [add_assoc, ← add_smul, h4_inv]; abel⟩
  have hcost_le : TauCeti.transportCost c ρ ρ ≤ 1 := by
    calc TauCeti.transportCost c ρ ρ ≤ ∫⁻ z, c z ∂π :=
          TauCeti.transportCost_le_lintegral hπ_coupl c
      _ = 1 := by
          simp only [π, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
            smul_eq_mul, c, Real.dist_eq, one_div]
          norm_num
          rw [h4_inv, add_assoc, h4_inv, h2_inv]
  have hmonge_top : TauCeti.mongeCost c ρ ρ = ⊤ := by
    rw [eq_top_iff]
    refine TauCeti.le_mongeCost fun T hT ↦ ?_
    have hρ0 : (1 / 2 : ℝ≥0∞) ≤ ρ {0} := by
      simp [ρ]
    have hT0_mass : (1 / 2 : ℝ≥0∞) ≤ ρ {T 0} := by
      calc (1 / 2 : ℝ≥0∞) ≤ ρ {0} := hρ0
        _ ≤ ρ (T ⁻¹' {T 0}) := measure_mono (Set.singleton_subset_iff.2 rfl)
        _ = (ρ.map T) {T 0} :=
            (Measure.map_apply_of_aemeasurable hT.aemeasurable (measurableSet_singleton _)).symm
        _ = ρ {T 0} := by rw [hT.map_eq]
    have hT0_eq : T 0 = 0 := by
      by_contra hne
      have hle_quarter : ρ {T 0} ≤ (1 / 4 : ℝ≥0∞) := by
        simp only [ρ, add_apply, smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ (measurableSet_singleton (T 0)), Set.indicator_apply,
          mem_singleton_iff, Ne.symm hne, ↓reduceIte, mul_zero, zero_add]
        by_cases hm1 : (-1 : ℝ) = T 0
        · rw [← hm1]; norm_num
        · by_cases h1 : (1 : ℝ) = T 0
          · rw [← h1]; norm_num
          · simp [hm1, h1]
      have hlt : (1 / 4 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) := by
        have h14 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by simp
        have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by simp
        rw [h14, h12]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by norm_num)
      exact not_lt_of_ge (hT0_mass.trans hle_quarter) hlt
    have hle_ρ : (1 / 2 : ℝ≥0∞) • Measure.dirac 0 ≤ ρ :=
      Measure.le_add_right (Measure.le_add_right le_rfl)
    rw [TauCeti.transportMapCost_def]
    calc (⊤ : ℝ≥0∞)
        = (1 / 2 : ℝ≥0∞) * c (0, T 0) := by
            rw [hT0_eq]; dsimp only [c]
            rw [dist_self, ENNReal.ofReal_zero, ENNReal.inv_zero, ENNReal.mul_top (by norm_num)]
      _ = ∫⁻ x, c (x, T x) ∂((1 / 2 : ℝ≥0∞) • Measure.dirac 0) := by
            rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
      _ ≤ ∫⁻ x, c (x, T x) ∂ρ := lintegral_mono' hle_ρ le_rfl
  refine ⟨hprob, hcost_le, hmonge_top, fun ⟨T, hT⟩ ↦ ?_⟩
  have h1 : (⊤ : ℝ≥0∞) ≤ 1 := by
    calc (⊤ : ℝ≥0∞) = TauCeti.mongeCost c ρ ρ := hmonge_top.symm
      _ = TauCeti.transportCost c ρ ρ := hT.mongeCost_eq_transportCost
      _ ≤ 1 := hcost_le
  exact not_lt_of_ge h1 ENNReal.one_lt_top

end Witnesses

end MeasureTheory
