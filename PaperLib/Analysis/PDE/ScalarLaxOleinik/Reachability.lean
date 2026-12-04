module

public import PaperLib.Analysis.PDE.ScalarLaxOleinik.KruzkovBridge

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Adimurthi–Ghoshal–Gowda Terminal-State Reachability for 1D Scalar Conservation Laws

Characterizes reachable terminal profiles at time $T > 0$ for one-dimensional scalar conservation
laws $\partial_t u + \partial_x (f(u)) = 0$ with strictly convex $C^2$ flux $f : \mathbb{R} \to
\mathbb{R}$ via monotonicity of the backward characteristic foot map
$y(x) := x - T f'(h(x))$.

Given any bounded terminal state $h : \mathbb{R} \to \mathbb{R}$ ($|h| \le M$) whose backward foot
map $y(x) = x - T f'(h(x))$ is monotone nondecreasing, the generalized inverse
$x_*(z) := \inf \{x \in \mathbb{R} \mid z \le y(x)\}$ generates the explicit $L^\infty$ initial
datum $u_0(z) := (\tilde{f}^*)'((x_*(z) - z)/T)$ with $|u_0(z)| \le M$ everywhere, whose canonical
Lax–Oleinik / Kružkov entropy solution satisfies $u(T, \cdot) = h$ almost everywhere, and
pointwise everywhere whenever $h$ is continuous. Conversely, every 1D Kružkov entropy solution with
continuous $x \mapsto f'(u(T, x))$ must have a monotone nondecreasing backward foot map at time $T$.

## Main declarations

* `TauCeti.PDE.backwardFoot`: backward characteristic foot map $x \mapsto x - T f'(h(x))$.
* `TauCeti.PDE.backwardFootInv`: generalized inverse
  $z \mapsto \inf \{x \in \mathbb{R} \mid z \le y(x)\}$.
* `TauCeti.PDE.reachabilityInitialData`: explicit $L^\infty$ initial datum realizing a monotone
  backward-foot profile at time $T$.
* `TauCeti.PDE.reachability_ae_eq_of_monotone`: Adimurthi–Ghoshal–Gowda reachability (a.e.
  terminal realization for every bounded $h$ with monotone backward foot map).
* `TauCeti.PDE.reachability_eq_of_continuous_monotone`: pointwise terminal realization for every
  bounded continuous $h$ with monotone backward foot map.
* `TauCeti.PDE.monotone_backwardFoot_of_kruzkovEntropySolution1D_continuous`: necessity of backward
  foot monotonicity for Kružkov entropy solutions with continuous terminal flux derivative.
* `TauCeti.PDE.burgers_rarefaction_reachable_witness` and
  `TauCeti.PDE.burgers_steep_profile_unreachable_witness`: sharp positive and negative Burgers
  reachability witnesses.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal

/-! ### Section 1: Backward Foot Map, Generalized Inverse, and Reachability Datum -/

section ReachabilityDefs

/-- Backward characteristic foot map `x ↦ x - T * deriv f (h x)` associated to a terminal profile
`h : ℝ → ℝ` at time `T` for flux `f`. -/
def backwardFoot (f : ℝ → ℝ) (T : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  x - T * deriv f (h x)

@[simp, grind =]
lemma backwardFoot_apply (f : ℝ → ℝ) (T : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    backwardFoot f T h x = x - T * deriv f (h x) := rfl

/-- Generalized left-continuous inverse `z ↦ sInf {x : ℝ | z ≤ y x}` of a monotone map
`y : ℝ → ℝ`. -/
def backwardFootInv (y : ℝ → ℝ) (z : ℝ) : ℝ :=
  sInf {x : ℝ | z ≤ y x}

@[simp, grind =]
lemma backwardFootInv_apply (y : ℝ → ℝ) (z : ℝ) :
    backwardFootInv y z = sInf {x : ℝ | z ≤ y x} := rfl

/-- Explicit initial datum `u₀(z) = (f̃*)'((x_*(z) - z) / T)` constructed from the generalized
inverse `x_*` of the backward foot map `x ↦ x - T * deriv f (h x)`. -/
def reachabilityInitialData (f : ℝ → ℝ) (M T : ℝ) (h : ℝ → ℝ) (z : ℝ) : ℝ :=
  let ft := modifiedSuperlinearFlux f (max M 0 + 1)
  deriv (scalarLegendre ft) ((backwardFootInv (backwardFoot f T h) z - z) / T)

@[simp, grind =]
lemma reachabilityInitialData_apply (f : ℝ → ℝ) (M T : ℝ) (h : ℝ → ℝ) (z : ℝ) :
    reachabilityInitialData f M T h z =
      deriv (scalarLegendre (modifiedSuperlinearFlux f (max M 0 + 1)))
        ((backwardFootInv (backwardFoot f T h) z - z) / T) := rfl

private lemma backwardFoot_sublevel_nonempty {f h : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : StrictConvexOn ℝ univ f) {M T : ℝ} (hT : 0 < T) (hb : ∀ x, |h x| ≤ M) (z : ℝ) :
    {x : ℝ | z ≤ backwardFoot f T h x}.Nonempty := by
  have hsm := strictMono_deriv_of_strictConvexOn (hf.of_le (by norm_num)) hfc
  refine ⟨z + T * deriv f M, ?_⟩
  rw [Set.mem_ofPred_eq, backwardFoot_apply]
  have hle : deriv f (h (z + T * deriv f M)) ≤ deriv f M :=
    hsm.monotone (abs_le.mp (hb _)).2
  nlinarith

private lemma backwardFoot_sublevel_bddBelow {f h : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : StrictConvexOn ℝ univ f) {M T : ℝ} (hT : 0 < T) (hb : ∀ x, |h x| ≤ M) (z : ℝ) :
    BddBelow {x : ℝ | z ≤ backwardFoot f T h x} := by
  have hsm := strictMono_deriv_of_strictConvexOn (hf.of_le (by norm_num)) hfc
  refine ⟨z + T * deriv f (-M), fun x hx ↦ ?_⟩
  rw [Set.mem_ofPred_eq, backwardFoot_apply] at hx
  have hge : deriv f (-M) ≤ deriv f (h x) := hsm.monotone (abs_le.mp (hb x)).1
  nlinarith

/-- Sharp linear bounds `z + T * deriv f (-M) ≤ x_*(z) ≤ z + T * deriv f M` for the generalized
inverse of the backward foot map. -/
lemma backwardFootInv_bounds {f h : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : StrictConvexOn ℝ univ f) {M T : ℝ} (hT : 0 < T) (hb : ∀ x, |h x| ≤ M) (z : ℝ) :
    z + T * deriv f (-M) ≤ backwardFootInv (backwardFoot f T h) z ∧
      backwardFootInv (backwardFoot f T h) z ≤ z + T * deriv f M := by
  have hsm := strictMono_deriv_of_strictConvexOn (hf.of_le (by norm_num)) hfc
  have hne := backwardFoot_sublevel_nonempty hf hfc hT hb z
  have hbdd := backwardFoot_sublevel_bddBelow hf hfc hT hb z
  constructor
  · refine le_csInf hne fun x hx ↦ ?_
    rw [Set.mem_ofPred_eq, backwardFoot_apply] at hx
    have hge : deriv f (-M) ≤ deriv f (h x) := hsm.monotone (abs_le.mp (hb x)).1
    nlinarith
  · refine csInf_le hbdd ?_
    rw [Set.mem_ofPred_eq, backwardFoot_apply]
    have hle : deriv f (h (z + T * deriv f M)) ≤ deriv f M :=
      hsm.monotone (abs_le.mp (hb _)).2
    nlinarith

/-- Monotonicity of the generalized inverse `backwardFootInv (backwardFoot f T h)`. -/
lemma monotone_backwardFootInv {f h : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : StrictConvexOn ℝ univ f) {M T : ℝ} (hT : 0 < T) (hb : ∀ x, |h x| ≤ M) :
    Monotone (backwardFootInv (backwardFoot f T h)) := by
  intro z₁ z₂ hz
  exact csInf_le_csInf (backwardFoot_sublevel_bddBelow hf hfc hT hb z₁)
    (backwardFoot_sublevel_nonempty hf hfc hT hb z₂)
    fun x hx ↦ hz.trans hx

/-- If `y(x₀) < s` and `y` is monotone, then `x₀ ≤ x_*(s)`. -/
lemma le_backwardFootInv_of_lt {f h : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : StrictConvexOn ℝ univ f) {M T : ℝ} (hT : 0 < T) (hb : ∀ x, |h x| ≤ M)
    (hmono : Monotone (backwardFoot f T h)) {x₀ s : ℝ} (hs : backwardFoot f T h x₀ < s) :
    x₀ ≤ backwardFootInv (backwardFoot f T h) s := by
  refine le_csInf (backwardFoot_sublevel_nonempty hf hfc hT hb s) fun x hx ↦ ?_
  by_contra hlt
  have hle : backwardFoot f T h x ≤ backwardFoot f T h x₀ := hmono (le_of_not_ge hlt)
  exact not_lt_of_ge hx (hle.trans_lt hs)

/-- If `s ≤ y(x₀)`, then `x_*(s) ≤ x₀`. -/
lemma backwardFootInv_le_of_le {f h : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : StrictConvexOn ℝ univ f) {M T : ℝ} (hT : 0 < T) (hb : ∀ x, |h x| ≤ M)
    {x₀ s : ℝ} (hs : s ≤ backwardFoot f T h x₀) :
    backwardFootInv (backwardFoot f T h) s ≤ x₀ :=
  csInf_le (backwardFoot_sublevel_bddBelow hf hfc hT hb s) hs

private lemma modifiedFluxLegendre_setup {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : StrictConvexOn ℝ univ f) (M : ℝ) :
    let R : ℝ := max M 0 + 1
    let ft := modifiedSuperlinearFlux f R
    let L := scalarLegendre ft
    0 < R ∧ ContDiff ℝ 1 ft ∧ StrictConvexOn ℝ univ ft ∧
      Tendsto (deriv ft) atTop atTop ∧ Tendsto (deriv ft) atBot atBot ∧
      ContDiff ℝ 1 L ∧ StrictConvexOn ℝ univ L ∧ StrictMono (deriv L) := by
  intro R ft L
  have hR : 0 < R := by dsimp only [R]; positivity
  have hft1 : ContDiff ℝ 1 ft := (contDiff_modifiedSuperlinearFlux hf hR).of_le (by norm_num)
  have hft_sc : StrictConvexOn ℝ univ ft := strictConvexOn_modifiedSuperlinearFlux hf hfc hR
  have hft_Top := tendsto_deriv_modifiedSuperlinearFlux_atTop hf hfc hR
  have hft_Bot := tendsto_deriv_modifiedSuperlinearFlux_atBot hf hfc hR
  have hL1 : ContDiff ℝ 1 L := contDiff_scalarLegendre hft1 hft_sc hft_Top hft_Bot
  have hLsc : StrictConvexOn ℝ univ L := strictConvexOn_scalarLegendre hft1 hft_sc hft_Top hft_Bot
  have hsm_L' : StrictMono (deriv L) := by
    rw [show deriv L = scalarFluxDerivInv ft from
      funext (deriv_scalarLegendre hft1 hft_sc hft_Top hft_Bot)]
    exact strictMono_scalarFluxDerivInv hft1 hft_sc hft_Top hft_Bot
  exact ⟨hR, hft1, hft_sc, hft_Top, hft_Bot, hL1, hLsc, hsm_L'⟩

/-- Pointwise $L^\infty$ bound `|reachabilityInitialData f M T h z| ≤ M` everywhere on `ℝ`. -/
lemma abs_reachabilityInitialData_le {f h : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : StrictConvexOn ℝ univ f) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 < T)
    (hb : ∀ x, |h x| ≤ M) (z : ℝ) :
    |reachabilityInitialData f M T h z| ≤ M := by
  let R : ℝ := max M 0 + 1
  let ft := modifiedSuperlinearFlux f R
  obtain ⟨hR, hft1, hft_sc, hft_Top, hft_Bot, _, _, _⟩ := modifiedFluxLegendre_setup hf hfc M
  have hL'_eq : ∀ v, deriv (scalarLegendre ft) v = scalarFluxDerivInv ft v :=
    deriv_scalarLegendre hft1 hft_sc hft_Top hft_Bot
  have hsm_inv := strictMono_scalarFluxDerivInv hft1 hft_sc hft_Top hft_Bot
  have hbd := backwardFootInv_bounds hf hfc hT hb z
  have hdiv_lo : deriv f (-M) ≤ (backwardFootInv (backwardFoot f T h) z - z) / T := by
    rw [le_div_iff₀ hT]; linarith [hbd.1]
  have hdiv_hi : (backwardFootInv (backwardFoot f T h) z - z) / T ≤ deriv f M := by
    rw [div_le_iff₀ hT]; linarith [hbd.2]
  have hM_mem : M ∈ Icc (-R) R :=
    ⟨by dsimp only [R]; linarith [le_max_left M 0], by dsimp only [R]; linarith [le_max_left M 0]⟩
  have hnM_mem : -M ∈ Icc (-R) R :=
    ⟨by dsimp only [R]; linarith [le_max_left M 0], by dsimp only [R]; linarith [le_max_left M 0]⟩
  have hdM : deriv ft M = deriv f M := deriv_modifiedSuperlinearFlux_eq_of_mem_Icc hf hR hM_mem
  have hdnM : deriv ft (-M) = deriv f (-M) :=
    deriv_modifiedSuperlinearFlux_eq_of_mem_Icc hf hR hnM_mem
  rw [reachabilityInitialData_apply, hL'_eq, abs_le]
  constructor
  · have h1 := hsm_inv.monotone (hdnM.symm ▸ hdiv_lo)
    rwa [scalarFluxDerivInv_deriv hft1 hft_sc] at h1
  · have h2 := hsm_inv.monotone (hdM.symm ▸ hdiv_hi)
    rwa [scalarFluxDerivInv_deriv hft1 hft_sc] at h2

/-- Measurability of `reachabilityInitialData f M T h`. -/
lemma measurable_reachabilityInitialData {f h : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : StrictConvexOn ℝ univ f) {M T : ℝ} (hT : 0 < T) (hb : ∀ x, |h x| ≤ M) :
    Measurable (reachabilityInitialData f M T h) := by
  obtain ⟨_, _, _, _, _, hL1, _, _⟩ := modifiedFluxLegendre_setup hf hfc M
  have hm_inv : Measurable (backwardFootInv (backwardFoot f T h)) :=
    (monotone_backwardFootInv hf hfc hT hb).measurable
  exact (hL1.continuous_deriv le_rfl).measurable.comp ((hm_inv.sub measurable_id).div_const T)

/-- `reachabilityInitialData f M T h` belongs to `L^∞(ℝ)`. -/
lemma memLp_top_reachabilityInitialData {f h : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : StrictConvexOn ℝ univ f) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 < T)
    (hb : ∀ x, |h x| ≤ M) :
    MemLp (reachabilityInitialData f M T h) ∞ volume :=
  memLp_top_of_bound (measurable_reachabilityInitialData hf hfc hT hb).aestronglyMeasurable M
    (Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs]; exact abs_reachabilityInitialData_le hf hfc hM hT hb z)

end ReachabilityDefs

/-! ### Section 2: Adimurthi–Ghoshal–Gowda Reachability Theorem -/

section ReachabilityTheorem

private lemma laxOleinikFunctional_diff_reachability {f h : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : StrictConvexOn ℝ univ f) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 < T)
    (hb : ∀ x, |h x| ≤ M) (x₀ z : ℝ) :
    let R : ℝ := max M 0 + 1
    let L := scalarLegendre (modifiedSuperlinearFlux f R)
    let u₀ := reachabilityInitialData f M T h
    let U₀ : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, u₀ s
    laxOleinikFunctional L U₀ T x₀ z - laxOleinikFunctional L U₀ T x₀ (backwardFoot f T h x₀) =
      ∫ s in (backwardFoot f T h x₀)..z, (u₀ s - deriv L ((x₀ - s) / T)) := by
  intro R L u₀ U₀
  obtain ⟨_, _, _, _, _, hL1, _, _⟩ := modifiedFluxLegendre_setup hf hfc M
  have hu₀_loc : LocallyIntegrable u₀ volume :=
    (memLp_top_reachabilityInitialData hf hfc hM hT hb).locallyIntegrable le_top
  have hu₀_ii : ∀ a b, IntervalIntegrable u₀ volume a b := fun a b ↦
    (hu₀_loc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hU₀_diff : U₀ z - U₀ (backwardFoot f T h x₀) =
      ∫ s in (backwardFoot f T h x₀)..z, u₀ s := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hu₀_ii 0 (backwardFoot f T h x₀)) (hu₀_ii (backwardFoot f T h x₀) z)
    dsimp only [U₀]; linarith
  have hftc : ∫ s in (backwardFoot f T h x₀)..z, deriv L ((x₀ - s) / T) =
      -T * L ((x₀ - z) / T) - (-T * L ((x₀ - backwardFoot f T h x₀) / T)) := by
    have hderiv : ∀ s ∈ uIcc (backwardFoot f T h x₀) z,
        HasDerivAt (fun r ↦ -T * L ((x₀ - r) / T)) (deriv L ((x₀ - s) / T)) s := fun s _ ↦ by
      have harg : HasDerivAt (fun r ↦ (x₀ - r) / T) (-1 / T) s :=
        ((hasDerivAt_id s).const_sub x₀).div_const T
      have hcomp := ((hL1.differentiable one_ne_zero _).hasDerivAt).comp s harg
      have hmul := hcomp.const_mul (-T)
      have hval : -T * (deriv L ((x₀ - s) / T) * (-1 / T)) = deriv L ((x₀ - s) / T) := by
        have hTne : T ≠ 0 := hT.ne'; field_simp
      rwa [hval] at hmul
    have hint : IntervalIntegrable (fun s ↦ deriv L ((x₀ - s) / T)) volume
        (backwardFoot f T h x₀) z :=
      ((hL1.continuous_deriv le_rfl).comp
        ((continuous_const.sub continuous_id).div_const T)).intervalIntegrable _ _
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hint_sub : ∫ s in (backwardFoot f T h x₀)..z, (u₀ s - deriv L ((x₀ - s) / T)) =
      (∫ s in (backwardFoot f T h x₀)..z, u₀ s) -
        ∫ s in (backwardFoot f T h x₀)..z, deriv L ((x₀ - s) / T) :=
    intervalIntegral.integral_sub (hu₀_ii (backwardFoot f T h x₀) z)
      (((hL1.continuous_deriv le_rfl).comp
        (((continuous_const (y := x₀)).sub continuous_id).div_const T)).intervalIntegrable _ _)
  rw [hint_sub, laxOleinikFunctional_apply, laxOleinikFunctional_apply]
  linarith [hU₀_diff, hftc]

/-- Every point `backwardFoot f T h x₀` minimizes the Lax–Oleinik functional at `(T, x₀)` for
`u₀ = reachabilityInitialData f M T h` whenever `backwardFoot f T h` is monotone. -/
lemma backwardFoot_mem_laxOleinikArgmin_reachability {f h : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : StrictConvexOn ℝ univ f) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 < T)
    (hb : ∀ x, |h x| ≤ M) (hmono : Monotone (backwardFoot f T h)) (x₀ : ℝ) :
    let R : ℝ := max M 0 + 1
    let L := scalarLegendre (modifiedSuperlinearFlux f R)
    let U₀ : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, reachabilityInitialData f M T h s
    backwardFoot f T h x₀ ∈ laxOleinikArgmin L U₀ T x₀ := by
  intro R L U₀
  obtain ⟨_, hft1, hft_sc, hft_Top, hft_Bot, _, _, hsm_L'⟩ := modifiedFluxLegendre_setup hf hfc M
  have hu₀_loc : LocallyIntegrable (reachabilityInitialData f M T h) volume :=
    (memLp_top_reachabilityInitialData hf hfc hM hT hb).locallyIntegrable le_top
  have hu₀_bd : ∀ᵐ z ∂volume, |reachabilityInitialData f M T h z| ≤ M :=
    Eventually.of_forall (abs_reachabilityInitialData_le hf hfc hM hT hb)
  have hU₀ : LipschitzWith ⟨M, hM⟩ U₀ :=
    lipschitzWith_primitive_of_ae_abs_le hM hu₀_loc hu₀_bd
  obtain ⟨C, hC⟩ := exists_linear_le_scalarLegendre hft1 hft_sc hft_Top hft_Bot ((M : ℝ) + 1)
  rw [mem_laxOleinikArgmin_iff]
  refine le_antisymm ?_ (laxOleinikValue_le hU₀ hC hT x₀ (backwardFoot f T h x₀))
  rw [laxOleinikValue_def]
  refine le_ciInf fun z ↦ ?_
  have hdiff := laxOleinikFunctional_diff_reachability hf hfc hM hT hb x₀ z
  suffices hnn : 0 ≤ ∫ s in (backwardFoot f T h x₀)..z,
      (reachabilityInitialData f M T h s - deriv L ((x₀ - s) / T)) by
    linarith
  rcases le_total (backwardFoot f T h x₀) z with hle | hle
  · rw [intervalIntegral.integral_of_le hle]
    refine setIntegral_nonneg measurableSet_Ioc fun s hs ↦ ?_
    have hinv_ge : x₀ ≤ backwardFootInv (backwardFoot f T h) s :=
      le_backwardFootInv_of_lt hf hfc hT hb hmono hs.1
    have hdiv : (x₀ - s) / T ≤ (backwardFootInv (backwardFoot f T h) s - s) / T :=
      div_le_div_of_nonneg_right (by linarith) hT.le
    have h1 := hsm_L'.monotone hdiv
    rw [reachabilityInitialData_apply]
    linarith
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg hle fun s hs ↦ ?_
    have hinv_le : backwardFootInv (backwardFoot f T h) s ≤ x₀ :=
      backwardFootInv_le_of_le hf hfc hT hb hs.2
    have hdiv : (backwardFootInv (backwardFoot f T h) s - s) / T ≤ (x₀ - s) / T :=
      div_le_div_of_nonneg_right (by linarith) hT.le
    have h1 := hsm_L'.monotone hdiv
    rw [reachabilityInitialData_apply]
    linarith

/-- **Adimurthi–Ghoshal–Gowda Terminal-State Reachability (a.e. form)**: for any strictly convex
$C^2$ flux `f`, time `T > 0`, and bounded terminal profile `h` (`|h x| ≤ M`) whose backward foot
map `x ↦ x - T * deriv f (h x)` is monotone nondecreasing, the explicit $L^\infty$ initial datum
`u₀ := reachabilityInitialData f M T h` satisfies `|u₀| ≤ M` everywhere, its canonical Lax–Oleinik
solution `u := laxOleinikCanonicalSol f M u₀` is a global 1D Kružkov entropy solution, and
`u T =ᵐ[volume] h`. -/
theorem reachability_ae_eq_of_monotone {f h : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : StrictConvexOn ℝ univ f) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 < T)
    (hb : ∀ x, |h x| ≤ M) (hmono : Monotone (backwardFoot f T h)) :
    let u₀ := reachabilityInitialData f M T h
    let u := laxOleinikCanonicalSol f M u₀
    (∀ z, |u₀ z| ≤ M) ∧
      MemLp u₀ ∞ volume ∧
      IsKruzkovEntropySolution1D f u₀ u ∧
      u T =ᵐ[volume] h := by
  intro u₀ u
  have hbd_u₀ : ∀ z, |u₀ z| ≤ M := abs_reachabilityInitialData_le hf hfc hM hT hb
  have hmem : MemLp u₀ ∞ volume := memLp_top_reachabilityInitialData hf hfc hM hT hb
  have hu_sol : IsKruzkovEntropySolution1D f u₀ u :=
    isKruzkovEntropySolution1D_laxOleinik hf hfc hM (hmem.locallyIntegrable le_top)
      (Eventually.of_forall hbd_u₀)
  refine ⟨hbd_u₀, hmem, hu_sol, ?_⟩
  let R : ℝ := max M 0 + 1
  let ft := modifiedSuperlinearFlux f R
  let L := scalarLegendre ft
  obtain ⟨hR, hft1, hft_sc, hft_Top, hft_Bot, hL1, hLsc, _⟩ := modifiedFluxLegendre_setup hf hfc M
  let U₀ : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, u₀ s
  have hU₀ : LipschitzWith ⟨M, hM⟩ U₀ :=
    lipschitzWith_primitive_of_ae_abs_le hM (hmem.locallyIntegrable le_top)
      (Eventually.of_forall hbd_u₀)
  obtain ⟨C, hC⟩ := exists_linear_le_scalarLegendre hft1 hft_sc hft_Top hft_Bot ((M : ℝ) + 1)
  have hcnt := countable_laxOleinikMinArg_ne_maxArg hL1.continuous hLsc hU₀ hC hT
  have hae_eq : ∀ᵐ x ∂volume, laxOleinikMinArg L U₀ T x = laxOleinikMaxArg L U₀ T x := by
    rw [ae_iff]; simpa [not_not] using hcnt.measure_zero volume
  filter_upwards [hae_eq] with x hx_eq
  have hmem_arg := backwardFoot_mem_laxOleinikArgmin_reachability hf hfc hM hT hb hmono x
  have hmin_le := laxOleinikMinArg_le_of_mem hL1.continuous hU₀ hC hT hmem_arg
  have hy_eq : laxOleinikMinArg L U₀ T x = backwardFoot f T h x := by
    linarith [hmin_le.1, hmin_le.2]
  have hx_mem : h x ∈ Icc (-R) R :=
    ⟨by dsimp only [R]; linarith [(abs_le.mp (hb x)).1, le_max_left M 0],
     by dsimp only [R]; linarith [(abs_le.mp (hb x)).2, le_max_left M 0]⟩
  have hderiv_eq : deriv ft (h x) = deriv f (h x) :=
    deriv_modifiedSuperlinearFlux_eq_of_mem_Icc hf hR hx_mem
  have hquot : (x - backwardFoot f T h x) / T = deriv ft (h x) := by
    rw [backwardFoot_apply, hderiv_eq]
    have hTne : T ≠ 0 := hT.ne'; field_simp; ring
  rw [show u T x = laxOleinikSol L U₀ T x from laxOleinikCanonicalSol_of_pos hT x,
    laxOleinikSol_apply, hy_eq, hquot, deriv_scalarLegendre hft1 hft_sc hft_Top hft_Bot,
    scalarFluxDerivInv_deriv hft1 hft_sc]

/-- **Adimurthi–Ghoshal–Gowda Terminal-State Reachability (pointwise continuous form)**: if in
addition `h` is continuous on `ℝ`, then `u T x = h x` holds pointwise for EVERY `x ∈ ℝ`. -/
theorem reachability_eq_of_continuous_monotone {f h : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : StrictConvexOn ℝ univ f) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 < T)
    (hb : ∀ x, |h x| ≤ M) (hcont : Continuous h) (hmono : Monotone (backwardFoot f T h)) :
    let u₀ := reachabilityInitialData f M T h
    let u := laxOleinikCanonicalSol f M u₀
    (∀ z, |u₀ z| ≤ M) ∧
      MemLp u₀ ∞ volume ∧
      IsKruzkovEntropySolution1D f u₀ u ∧
      ∀ x, u T x = h x := by
  intro u₀ u
  obtain ⟨hbd_u₀, hmem, hu_sol, _⟩ := reachability_ae_eq_of_monotone hf hfc hM hT hb hmono
  refine ⟨hbd_u₀, hmem, hu_sol, fun x₀ ↦ ?_⟩
  let R : ℝ := max M 0 + 1
  let ft := modifiedSuperlinearFlux f R
  let L := scalarLegendre ft
  obtain ⟨hR, hft1, hft_sc, hft_Top, hft_Bot, hL1, _, hsm_L'⟩ := modifiedFluxLegendre_setup hf hfc M
  have hL'_eq : ∀ v, deriv L v = scalarFluxDerivInv ft v :=
    deriv_scalarLegendre hft1 hft_sc hft_Top hft_Bot
  let U₀ : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, u₀ s
  have hU₀ : LipschitzWith ⟨M, hM⟩ U₀ :=
    lipschitzWith_primitive_of_ae_abs_le hM (hmem.locallyIntegrable le_top)
      (Eventually.of_forall hbd_u₀)
  obtain ⟨C, hC⟩ := exists_linear_le_scalarLegendre hft1 hft_sc hft_Top hft_Bot ((M : ℝ) + 1)
  have hy_mem := backwardFoot_mem_laxOleinikArgmin_reachability hf hfc hM hT hb hmono x₀
  have hz_le : laxOleinikMinArg L U₀ T x₀ ≤ backwardFoot f T h x₀ :=
    (laxOleinikMinArg_le_of_mem hL1.continuous hU₀ hC hT hy_mem).1
  have hz_eq : laxOleinikMinArg L U₀ T x₀ = backwardFoot f T h x₀ := by
    refine le_antisymm hz_le ?_
    by_contra hlt
    push Not at hlt
    set z := laxOleinikMinArg L U₀ T x₀
    set y₀ := backwardFoot f T h x₀
    have hz_mem : z ∈ laxOleinikArgmin L U₀ T x₀ :=
      laxOleinikMinArg_mem hL1.continuous hU₀ hC hT x₀
    have hdiff0 : laxOleinikFunctional L U₀ T x₀ z - laxOleinikFunctional L U₀ T x₀ y₀ = 0 := by
      rw [hz_mem, hy_mem, sub_self]
    have hint_zero : ∫ s in z..y₀, (deriv L ((x₀ - s) / T) - u₀ s) = 0 := by
      have h1 := laxOleinikFunctional_diff_reachability hf hfc hM hT hb x₀ z
      dsimp only at h1
      change laxOleinikFunctional L U₀ T x₀ z - laxOleinikFunctional L U₀ T x₀ y₀ =
        ∫ s in y₀..z, (u₀ s - deriv L ((x₀ - s) / T)) at h1
      rw [hdiff0] at h1
      have h2 : ∫ s in z..y₀, (deriv L ((x₀ - s) / T) - u₀ s) =
          ∫ s in y₀..z, (u₀ s - deriv L ((x₀ - s) / T)) := by
        rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
        congr 1; ext s; ring
      linarith
    set m : ℝ := (z + y₀) / 2
    have hzm : z < m := by dsimp only [m]; linarith
    have hmy : m < y₀ := by dsimp only [m]; linarith
    have hy_cont : Continuous (backwardFoot f T h) :=
      continuous_id.sub (continuous_const.mul ((hf.continuous_deriv (by norm_num)).comp hcont))
    have hev : ∀ᶠ x in 𝓝 x₀, m < backwardFoot f T h x :=
      hy_cont.continuousAt.eventually (Ioi_mem_nhds hmy)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
    have hm_lt_y : m < backwardFoot f T h (x₀ - δ / 2) :=
      hδ (by rw [Real.dist_eq]; simp [abs_of_pos (half_pos hδ_pos), half_lt_self hδ_pos])
    let g : ℝ → ℝ := fun s ↦ deriv L ((x₀ - s) / T) - deriv L ((x₀ - δ / 2 - s) / T)
    have hg_cont : Continuous g :=
      ((hL1.continuous_deriv le_rfl).comp ((continuous_const.sub continuous_id).div_const T)).sub
        ((hL1.continuous_deriv le_rfl).comp ((continuous_const.sub continuous_id).div_const T))
    have hg_pos : ∀ s, 0 < g s := fun s ↦
      sub_pos.mpr (hsm_L' (div_lt_div_of_pos_right (by linarith) hT))
    obtain ⟨s₀, hs₀_mem, hs₀_min⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hzm.le) hg_cont.continuousOn
    set c : ℝ := g s₀
    have hc_pos : 0 < c := hg_pos s₀
    have hu₀_loc : LocallyIntegrable u₀ volume := hmem.locallyIntegrable le_top
    have hint_diff : ∀ a b, IntervalIntegrable (fun s ↦ deriv L ((x₀ - s) / T) - u₀ s) volume a b :=
      fun a b ↦
        (((hL1.continuous_deriv le_rfl).comp
          ((continuous_const.sub continuous_id).div_const T)).intervalIntegrable a b).sub
          ((hu₀_loc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable)
    have hlow_zm : c * (m - z) ≤ ∫ s in z..m, (deriv L ((x₀ - s) / T) - u₀ s) := by
      have hconst : ∫ _ in z..m, c = c * (m - z) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hzm.le intervalIntegrable_const (hint_diff z m)
        fun s hs ↦ ?_
      have hinv_le : backwardFootInv (backwardFoot f T h) s ≤ x₀ - δ / 2 :=
        backwardFootInv_le_of_le hf hfc hT hb (hs.2.trans hm_lt_y.le)
      have hdiv : (backwardFootInv (backwardFoot f T h) s - s) / T ≤ (x₀ - δ / 2 - s) / T :=
        div_le_div_of_nonneg_right (by linarith) hT.le
      have hu₀_le : u₀ s ≤ deriv L ((x₀ - δ / 2 - s) / T) := hsm_L'.monotone hdiv
      have hc_le : c ≤ g s := hs₀_min hs
      dsimp only [g] at hc_le
      linarith
    have hnn_my : 0 ≤ ∫ s in m..y₀, (deriv L ((x₀ - s) / T) - u₀ s) := by
      refine intervalIntegral.integral_nonneg hmy.le fun s hs ↦ ?_
      have hinv_le : backwardFootInv (backwardFoot f T h) s ≤ x₀ :=
        backwardFootInv_le_of_le hf hfc hT hb hs.2
      have hdiv : (backwardFootInv (backwardFoot f T h) s - s) / T ≤ (x₀ - s) / T :=
        div_le_div_of_nonneg_right (by linarith) hT.le
      have h1 := hsm_L'.monotone hdiv
      rw [show u₀ s = deriv L ((backwardFootInv (backwardFoot f T h) s - s) / T) from rfl]
      linarith
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint_diff z m) (hint_diff m y₀)
    have hpos_prod : 0 < c * (m - z) := mul_pos hc_pos (sub_pos.mpr hzm)
    linarith
  have hx_mem : h x₀ ∈ Icc (-R) R :=
    ⟨by dsimp only [R]; linarith [(abs_le.mp (hb x₀)).1, le_max_left M 0],
     by dsimp only [R]; linarith [(abs_le.mp (hb x₀)).2, le_max_left M 0]⟩
  have hderiv_eq : deriv ft (h x₀) = deriv f (h x₀) :=
    deriv_modifiedSuperlinearFlux_eq_of_mem_Icc hf hR hx_mem
  have hquot : (x₀ - backwardFoot f T h x₀) / T = deriv ft (h x₀) := by
    rw [backwardFoot_apply, hderiv_eq]
    have hTne : T ≠ 0 := hT.ne'; field_simp; ring
  rw [show u T x₀ = laxOleinikSol L U₀ T x₀ from laxOleinikCanonicalSol_of_pos hT x₀,
    laxOleinikSol_apply, hz_eq, hquot, hL'_eq, scalarFluxDerivInv_deriv hft1 hft_sc]

/-- **Necessity of backward foot monotonicity**: if `u` is a 1D Kružkov entropy solution for a
strictly convex $C^2$ flux `f` with $L^\infty$ datum `u₀` (`|u₀ x| ≤ M` a.e.) and `deriv f ∘ u T`
is continuous at `T > 0`, then `backwardFoot f T (u T)` is monotone nondecreasing. -/
theorem monotone_backwardFoot_of_kruzkovEntropySolution1D_continuous {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : StrictConvexOn ℝ univ f) {M : ℝ} (hM : 0 ≤ M) {u₀ : ℝ → ℝ}
    (hu₀ : MemLp u₀ ∞ volume) (hu₀_bd : ∀ᵐ x ∂volume, |u₀ x| ≤ M)
    {u : ℝ → ℝ → ℝ} (hu : IsKruzkovEntropySolution1D f u₀ u) {T : ℝ} (hT : 0 < T)
    (hcont : Continuous (fun x ↦ deriv f (u T x))) :
    Monotone (backwardFoot f T (u T)) := by
  have hres := kruzkovEntropySolution1D_characteristics_of_continuous_fluxDeriv
    hf hfc hM hu₀ hu₀_bd hu hT hcont
  have heq : backwardFoot f T (u T) = laxOleinikCharMap f (u T) T 0 := by
    ext x; rw [backwardFoot_apply, laxOleinikCharMap_apply, sub_zero]
  rw [heq]
  exact hres.2.2.2.1

end ReachabilityTheorem

/-! ### Section 3: Concrete Positive and Negative Burgers Witnesses -/

section BurgersWitnesses

private lemma contDiff_burgersFlux_two : ContDiff ℝ 2 burgersFlux := by
  rw [show burgersFlux = fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ 2 from funext burgersFlux_apply]
  exact contDiff_const.mul (contDiff_id.pow 2)

/-- **Positive reachability witness for inviscid Burgers' equation**: for any `T > 0`, the bounded
continuous clamped rarefaction profile `h(x) = max (-1) (min 1 (x / (T + 1)))` is attained
pointwise everywhere at time `T` by a global 1D Kružkov entropy solution with `|u₀| ≤ 1`. -/
theorem burgers_rarefaction_reachable_witness {T : ℝ} (hT : 0 < T) :
    let h : ℝ → ℝ := fun x ↦ max (-1) (min 1 (x / (T + 1)))
    ∃ u₀ : ℝ → ℝ, (∀ z, |u₀ z| ≤ 1) ∧ MemLp u₀ ∞ volume ∧
      IsKruzkovEntropySolution1D burgersFlux u₀ (laxOleinikCanonicalSol burgersFlux 1 u₀) ∧
      ∀ x, laxOleinikCanonicalSol burgersFlux 1 u₀ T x = h x := by
  intro h
  have hb : ∀ x, |h x| ≤ 1 := fun x ↦ by
    dsimp only [h]
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hcont : Continuous h :=
    continuous_const.max (continuous_const.min (continuous_id.div_const (T + 1)))
  have hmono : Monotone (backwardFoot burgersFlux T h) := by
    intro x₁ x₂ hx
    rw [backwardFoot_apply, backwardFoot_apply, deriv_burgersFlux, deriv_burgersFlux]
    have hdiff : h x₂ - h x₁ ≤ (x₂ - x₁) / (T + 1) := by
      dsimp only [h]
      have hlip_min : min 1 (x₂ / (T + 1)) - min 1 (x₁ / (T + 1)) ≤ (x₂ - x₁) / (T + 1) := by
        rcases le_total 1 (x₁ / (T + 1)) with h1 | h1
        · have h2 : 1 ≤ x₂ / (T + 1) :=
            h1.trans (div_le_div_of_nonneg_right hx (by positivity))
          rw [min_eq_left h1, min_eq_left h2, sub_self]
          exact div_nonneg (sub_nonneg.mpr hx) (by positivity)
        · rw [min_eq_right h1]
          have h2 : min 1 (x₂ / (T + 1)) ≤ x₂ / (T + 1) := min_le_right _ _
          linarith [show x₂ / (T + 1) - x₁ / (T + 1) = (x₂ - x₁) / (T + 1) by ring]
      rcases le_total (-1) (min 1 (x₁ / (T + 1))) with h1 | h1
      · have h2 : (-1 : ℝ) ≤ min 1 (x₂ / (T + 1)) := by
          refine h1.trans (min_le_min le_rfl (div_le_div_of_nonneg_right hx (by positivity)))
        rw [max_eq_right h1, max_eq_right h2]
        exact hlip_min
      · rw [max_eq_left h1]
        rcases le_total (-1) (min 1 (x₂ / (T + 1))) with h2 | h2
        · rw [max_eq_right h2]; linarith
        · rw [max_eq_left h2, sub_self]; exact div_nonneg (sub_nonneg.mpr hx) (by positivity)
    have hT_le : T / (T + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hmul : T * (h x₂ - h x₁) ≤ x₂ - x₁ := by
      calc T * (h x₂ - h x₁) ≤ T * ((x₂ - x₁) / (T + 1)) :=
            mul_le_mul_of_nonneg_left hdiff hT.le
        _ = (T / (T + 1)) * (x₂ - x₁) := by ring
        _ ≤ 1 * (x₂ - x₁) := mul_le_mul_of_nonneg_right hT_le (sub_nonneg.mpr hx)
        _ = x₂ - x₁ := one_mul _
    linarith
  obtain ⟨h1, h2, h3, h4⟩ := reachability_eq_of_continuous_monotone contDiff_burgersFlux_two
    strictConvexOn_burgersFlux zero_le_one hT hb hcont hmono
  exact ⟨reachabilityInitialData burgersFlux 1 T h, h1, h2, h3, h4⟩

/-- **Negative reachability witness (sharpness of monotonicity)**: for any `T > 0`, the bounded
continuous steep profile `h(x) = max (-1) (min 1 ((2 / T) * x))` violates monotonicity of the
backward foot map `x ↦ x - T * h(x)`, and therefore NO 1D Kružkov entropy solution of inviscid
Burgers' equation with $L^\infty$ datum can satisfy `u T = h`. -/
theorem burgers_steep_profile_unreachable_witness {T : ℝ} (hT : 0 < T) :
    let h : ℝ → ℝ := fun x ↦ max (-1) (min 1 ((2 / T) * x))
    ¬ Monotone (backwardFoot burgersFlux T h) ∧
      ∀ (M : ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
        0 ≤ M → MemLp u₀ ∞ volume → (∀ᵐ x ∂volume, |u₀ x| ≤ M) →
        IsKruzkovEntropySolution1D burgersFlux u₀ u → u T ≠ h := by
  intro h
  have hnot_mono : ¬ Monotone (backwardFoot burgersFlux T h) := by
    intro hm
    have hle := hm (show (0 : ℝ) ≤ T / 2 by positivity)
    rw [backwardFoot_apply, backwardFoot_apply, deriv_burgersFlux, deriv_burgersFlux] at hle
    have h0 : h 0 = 0 := by dsimp only [h]; norm_num
    have h1 : h (T / 2) = 1 := by
      dsimp only [h]
      have hmul : (2 / T) * (T / 2) = 1 := by have hne : T ≠ 0 := hT.ne'; field_simp
      rw [hmul]; norm_num
    rw [h0, h1] at hle
    linarith
  refine ⟨hnot_mono, fun M u₀ u hM hu₀ hu₀_bd hu hEq ↦ ?_⟩
  have hcont : Continuous (fun x ↦ deriv burgersFlux (u T x)) := by
    rw [hEq]
    have heq : (fun x ↦ deriv burgersFlux (h x)) = h := funext fun x ↦ deriv_burgersFlux (h x)
    rw [heq]
    exact continuous_const.max (continuous_const.min (continuous_const.mul continuous_id))
  have hm := monotone_backwardFoot_of_kruzkovEntropySolution1D_continuous
    contDiff_burgersFlux_two strictConvexOn_burgersFlux hM hu₀ hu₀_bd hu hT hcont
  rw [hEq] at hm
  exact hnot_mono hm

end BurgersWitnesses

end TauCeti.PDE
