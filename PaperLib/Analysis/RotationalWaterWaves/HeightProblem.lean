module

public import PaperLib.Analysis.RotationalWaterWaves.LaminarProfile
public import PaperLib.Analysis.RotationalWaterWaves.StripHolder
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Unit-Strip Dubreil–Jacotin Height Problem and Hodograph Flow-Force Conservation

This module develops the classical $C^{2,\gamma}(\overline{S})$ Dubreil–Jacotin elliptic height
boundary-value problem on the unit strip $\overline{S} = \mathbb{R} \times [0, 1]$ for steady
two-dimensional rotational gravity water waves: the quasilinear elliptic height operator
`dubreilJacotinOp`, the solution predicate `IsDubreilJacotinHeightSolution`, boundary extension of
the PDE and automatic $\gamma$-Hölder upgrade of the vorticity profile $\omega$, laminar shear
solutions `laminarStripHeight`, horizontal translation/reflection/translate-limit closure, and
spatial conservation and limit invariance of the hodograph wave flow force `waveFlowForce`.

## Main declarations

- `WaterWave.dubreilJacotinOp`, `WaterWave.IsDubreilJacotinHeightSolution`,
  `WaterWave.IsDubreilJacotinHeightSolution.continuousOn_slice_jet`,
  `WaterWave.continuousOn_dubreilJacotinOp`, `WaterWave.IsDubreilJacotinHeightSolution.pde_closed`,
  `WaterWave.IsDubreilJacotinHeightSolution.vorticity_eq`,
  `WaterWave.IsDubreilJacotinHeightSolution.isStripHolderVorticity`: Dubreil–Jacotin operator,
  classical $C^{2,\gamma}(\overline{S})$ solutions, boundary PDE extension, and vorticity upgrade.
- `WaterWave.laminarStripHeight`, `WaterWave.memStripC2Holder_laminarStripHeight`,
  `WaterWave.isDubreilJacotinHeightSolution_laminarStripHeight`,
  `WaterWave.isDubreilJacotinHeightSolution_irrotational`,
  `WaterWave.exists_isDubreilJacotinHeightSolution`,
  `WaterWave.not_isDubreilJacotinHeightSolution_const_one`,
  `WaterWave.exists_not_isDubreilJacotinHeightSolution`,
  `WaterWave.IsDubreilJacotinHeightSolution.horizShift`,
  `WaterWave.IsDubreilJacotinHeightSolution.horizReflect`,
  `WaterWave.IsDubreilJacotinHeightSolution.of_isStripTranslateLimit`: laminar shear solutions,
  non-vacuity and negative witnesses, symmetries, and translate-limit closure.
- `WaterWave.waveFlowForce`, `WaterWave.exists_flux_for_hodographFlowForceIntegrand`,
  `WaterWave.IsDubreilJacotinHeightSolution.hodographFlowForce_eq_waveFlowForce`,
  `WaterWave.waveFlowForce_laminarStripHeight`,
  `WaterWave.IsDubreilJacotinHeightSolution.waveFlowForce_horizShift`,
  `WaterWave.waveFlowForce_horizReflect`,
  `WaterWave.IsDubreilJacotinHeightSolution.waveFlowForce_of_isStripTranslateLimit`: hodograph
  wave flow-force conservation, laminar evaluation, and symmetry/translate-limit invariance.
-/

@[expose] public section

namespace WaterWave

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

private lemma hasDerivAt_stripDerivQ_self {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) closedUnitStrip) {q p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun q' ↦ u q' p) (stripDerivQ u q p) q := by
  have hd := hasDerivAt_stripDerivQ_of_contDiffOn_one hu (q := q) hp
  rwa [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one hu hp] at hd

private lemma hasDerivWithinAt_stripDerivP_self {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) closedUnitStrip) {q p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun p' ↦ u q p') (stripDerivP u q p) (Icc (0 : ℝ) 1) p := by
  have hd := hasDerivWithinAt_stripDerivP_of_contDiffOn_one hu (q := q) hp
  rwa [← stripDerivP_eq_fderivWithin_of_contDiffOn_one hu hp] at hd

/-! ### Dubreil–Jacotin operator and classical $C^{2,\gamma}(\overline{S})$ height problem -/

section DubreilJacotinHeightBVP

/-- The quasilinear Dubreil–Jacotin elliptic height operator
$\frac{1 + h_q^2}{h_p^2} h_{pp} - 2 \frac{h_q}{h_p} h_{qp} + h_{qq} - \omega(p) h_p$ on
$\overline{S}$. -/
noncomputable def dubreilJacotinOp (ω : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (q p : ℝ) : ℝ :=
  (1 + (stripDerivQ h q p) ^ 2) / (stripDerivP h q p) ^ 2 * stripDerivPP h q p -
    2 * (stripDerivQ h q p / stripDerivP h q p) * stripDerivQP h q p +
    stripDerivQQ h q p - ω p * stripDerivP h q p

/-- Definitional function formula for `dubreilJacotinOp`. -/
lemma dubreilJacotinOp_def (ω : ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    dubreilJacotinOp ω h = fun q p ↦
      (1 + (stripDerivQ h q p) ^ 2) / (stripDerivP h q p) ^ 2 * stripDerivPP h q p -
        2 * (stripDerivQ h q p / stripDerivP h q p) * stripDerivQP h q p +
        stripDerivQQ h q p - ω p * stripDerivP h q p := rfl

/-- Pointwise evaluation of `dubreilJacotinOp`. -/
@[simp, grind =] lemma dubreilJacotinOp_apply (ω : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (q p : ℝ) :
    dubreilJacotinOp ω h q p =
      (1 + (stripDerivQ h q p) ^ 2) / (stripDerivP h q p) ^ 2 * stripDerivPP h q p -
        2 * (stripDerivQ h q p / stripDerivP h q p) * stripDerivQP h q p +
        stripDerivQQ h q p - ω p * stripDerivP h q p := rfl

/-- Classical $C^{2,\gamma}(\overline{S})$ solution of the Dubreil–Jacotin free-surface height
boundary-value problem with vorticity $\omega$ and dimensionless Bernoulli constant $r$. -/
def IsDubreilJacotinHeightSolution (γ : ℝ) (ω : ℝ → ℝ) (r : ℝ) (h : ℝ → ℝ → ℝ) : Prop :=
  MemStripC2Holder γ h ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ closedUnitStrip, δ ≤ stripDerivP h z.1 z.2) ∧
    (∀ z ∈ openUnitStrip, dubreilJacotinOp ω h z.1 z.2 = 0) ∧
    (∀ q : ℝ, (1 + (stripDerivQ h q 1) ^ 2) / (2 * (stripDerivP h q 1) ^ 2) + h q 1 = r) ∧
    (∀ q : ℝ, h q 0 = 0)

/-- Definitional unfolding of `IsDubreilJacotinHeightSolution`. -/
@[simp, grind =] lemma isDubreilJacotinHeightSolution_iff (γ : ℝ) (ω : ℝ → ℝ) (r : ℝ)
    (h : ℝ → ℝ → ℝ) :
    IsDubreilJacotinHeightSolution γ ω r h ↔
      MemStripC2Holder γ h ∧
        (∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ closedUnitStrip, δ ≤ stripDerivP h z.1 z.2) ∧
        (∀ z ∈ openUnitStrip, dubreilJacotinOp ω h z.1 z.2 = 0) ∧
        (∀ q : ℝ, (1 + (stripDerivQ h q 1) ^ 2) / (2 * (stripDerivP h q 1) ^ 2) + h q 1 = r) ∧
        (∀ q : ℝ, h q 0 = 0) := Iff.rfl

/-- Strip $C^{2,\gamma}(\overline{S})$ regularity extracted from `IsDubreilJacotinHeightSolution`.
-/
lemma IsDubreilJacotinHeightSolution.memStripC2Holder {γ : ℝ} {ω : ℝ → ℝ} {r : ℝ} {h : ℝ → ℝ → ℝ}
    (hh : IsDubreilJacotinHeightSolution γ ω r h) : MemStripC2Holder γ h := hh.1

/-- Uniform lower bound $\inf_{\overline{S}} h_p > 0$ extracted from
`IsDubreilJacotinHeightSolution`. -/
lemma IsDubreilJacotinHeightSolution.exists_pos_le_stripDerivP {γ : ℝ} {ω : ℝ → ℝ} {r : ℝ}
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ closedUnitStrip, δ ≤ stripDerivP h z.1 z.2 := hh.2.1

/-- Strict positivity $h_p(q, p) > 0$ on $\overline{S}$ for any Dubreil–Jacotin height solution. -/
lemma IsDubreilJacotinHeightSolution.stripDerivP_pos {γ : ℝ} {ω : ℝ → ℝ} {r : ℝ} {h : ℝ → ℝ → ℝ}
    (hh : IsDubreilJacotinHeightSolution γ ω r h) {q p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    0 < stripDerivP h q p := by
  obtain ⟨δ, hδ, hle⟩ := hh.exists_pos_le_stripDerivP
  exact hδ.trans_le (hle (q, p) ⟨mem_univ q, hp⟩)

/-- Non-vanishing $h_p(q, p) \ne 0$ on $\overline{S}$ for any Dubreil–Jacotin height solution. -/
lemma IsDubreilJacotinHeightSolution.stripDerivP_ne_zero {γ : ℝ} {ω : ℝ → ℝ} {r : ℝ}
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h) {q p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) : stripDerivP h q p ≠ 0 := (hh.stripDerivP_pos hp).ne'

/-- Interior Dubreil–Jacotin PDE on $S = \mathbb{R} \times (0, 1)$. -/
lemma IsDubreilJacotinHeightSolution.pde_open {γ : ℝ} {ω : ℝ → ℝ} {r : ℝ} {h : ℝ → ℝ → ℝ}
    (hh : IsDubreilJacotinHeightSolution γ ω r h) {z : ℝ × ℝ} (hz : z ∈ openUnitStrip) :
    dubreilJacotinOp ω h z.1 z.2 = 0 := hh.2.2.1 z hz

/-- Top Bernoulli boundary condition at $p = 1$. -/
lemma IsDubreilJacotinHeightSolution.top_bernoulli {γ : ℝ} {ω : ℝ → ℝ} {r : ℝ} {h : ℝ → ℝ → ℝ}
    (hh : IsDubreilJacotinHeightSolution γ ω r h) (q : ℝ) :
    (1 + (stripDerivQ h q 1) ^ 2) / (2 * (stripDerivP h q 1) ^ 2) + h q 1 = r := hh.2.2.2.1 q

/-- Bottom flat-bed boundary condition $h(q, 0) = 0$. -/
lemma IsDubreilJacotinHeightSolution.bot_zero {γ : ℝ} {ω : ℝ → ℝ} {r : ℝ} {h : ℝ → ℝ → ℝ}
    (hh : IsDubreilJacotinHeightSolution γ ω r h) (q : ℝ) : h q 0 = 0 := hh.2.2.2.2 q

/-- Vanishing of the bottom horizontal derivative $h_q(q, 0) = 0$. -/
lemma IsDubreilJacotinHeightSolution.stripDerivQ_zero {γ : ℝ} {ω : ℝ → ℝ} {r : ℝ} {h : ℝ → ℝ → ℝ}
    (hh : IsDubreilJacotinHeightSolution γ ω r h) (q : ℝ) : stripDerivQ h q 0 = 0 := by
  simp [stripDerivQ_apply, hh.bot_zero]

/-- Vanishing of the second bottom horizontal derivative $h_{qq}(q, 0) = 0$. -/
lemma IsDubreilJacotinHeightSolution.stripDerivQQ_zero {γ : ℝ} {ω : ℝ → ℝ} {r : ℝ}
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h) (q : ℝ) :
    stripDerivQQ h q 0 = 0 := by simp [stripDerivQQ_apply, hh.stripDerivQ_zero]

/-- Continuity on $[0, 1]$ of the vertical $1$-jet $(h(q, \cdot), h_q(q, \cdot), h_p(q, \cdot))$
along any slice $q \in \mathbb{R}$. -/
theorem IsDubreilJacotinHeightSolution.continuousOn_slice_jet {γ : ℝ} {ω : ℝ → ℝ} {r : ℝ}
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h) (q : ℝ) :
    ContinuousOn (h q) (Icc (0 : ℝ) 1) ∧ ContinuousOn (stripDerivQ h q) (Icc (0 : ℝ) 1) ∧
      ContinuousOn (stripDerivP h q) (Icc (0 : ℝ) 1) := by
  have hcd := hh.memStripC2Holder.contDiffOn
  have hemb : ContinuousOn (fun p : ℝ ↦ (q, p)) (Icc (0 : ℝ) 1) :=
    continuousOn_const.prodMk continuousOn_id
  have hm : MapsTo (fun p : ℝ ↦ (q, p)) (Icc (0 : ℝ) 1) closedUnitStrip :=
    fun _ hp ↦ ⟨mem_univ q, hp⟩
  exact ⟨hcd.continuousOn.comp hemb hm,
    (contDiffOn_stripDerivQ_of_contDiffOn_two hcd).continuousOn.comp hemb hm,
    (contDiffOn_stripDerivP_of_contDiffOn_two hcd).continuousOn.comp hemb hm⟩

/-- Continuity of `dubreilJacotinOp` on $\overline{S}$ when $\omega$ is continuous on $[0, 1]$ and
$h \in C^2(\overline{S})$ has $h_p \ne 0$ on $\overline{S}$. -/
theorem continuousOn_dubreilJacotinOp {ω : ℝ → ℝ} (hω : ContinuousOn ω (Icc (0 : ℝ) 1))
    {h : ℝ → ℝ → ℝ} (hh_cd : ContDiffOn ℝ 2 (Function.uncurry h) closedUnitStrip)
    (hh_p_ne : ∀ z ∈ closedUnitStrip, stripDerivP h z.1 z.2 ≠ 0) :
    ContinuousOn (Function.uncurry (dubreilJacotinOp ω h)) closedUnitStrip := by
  have hQ1 := contDiffOn_stripDerivQ_of_contDiffOn_two hh_cd
  have hP1 := contDiffOn_stripDerivP_of_contDiffOn_two hh_cd
  have hcontω : ContinuousOn (fun z : ℝ × ℝ ↦ ω z.2) closedUnitStrip :=
    hω.comp continuousOn_snd fun _ hz ↦ mem_closedUnitStrip_iff.mp hz
  have hterm1 := ((continuousOn_const (c := (1 : ℝ)).add (hQ1.continuousOn.pow 2)).div
    (hP1.continuousOn.pow 2) fun z hz ↦ pow_ne_zero 2 (hh_p_ne z hz)).mul
    (continuousOn_stripDerivP_of_contDiffOn_one hP1)
  have hterm2 := (continuousOn_const (c := (2 : ℝ)).mul
    (hQ1.continuousOn.div hP1.continuousOn hh_p_ne)).mul
    (continuousOn_stripDerivQ_of_contDiffOn_one hP1)
  exact ((hterm1.sub hterm2).add (continuousOn_stripDerivQ_of_contDiffOn_one hQ1)).sub
    (hcontω.mul hP1.continuousOn)

/-- Extension of the Dubreil–Jacotin PDE from $S$ to the closed strip $\overline{S}$ when $\omega$
is continuous on $[0, 1]$. -/
theorem IsDubreilJacotinHeightSolution.pde_closed {γ : ℝ} {ω : ℝ → ℝ}
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) {r : ℝ} {h : ℝ → ℝ → ℝ}
    (hh : IsDubreilJacotinHeightSolution γ ω r h) {q p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    dubreilJacotinOp ω h q p = 0 := by
  have hcont := continuousOn_dubreilJacotinOp hω hh.memStripC2Holder.contDiffOn
    fun _ hz ↦ hh.stripDerivP_ne_zero (mem_closedUnitStrip_iff.mp hz)
  obtain ⟨zSeq, hz_mem, hz_tend⟩ := mem_closure_iff_seq_limit.mp
    (show (q, p) ∈ closure openUnitStrip by rw [closure_openUnitStrip]; exact ⟨mem_univ q, hp⟩)
  have ht_within := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_tend
    (Eventually.of_forall fun n ↦ openUnitStrip_subset_closedUnitStrip (hz_mem n))
  have hzero : (Function.uncurry (dubreilJacotinOp ω h) ∘ zSeq) = fun _ ↦ 0 :=
    funext fun n ↦ hh.pde_open (hz_mem n)
  exact tendsto_nhds_unique ((hcont (q, p) ⟨mem_univ q, hp⟩).tendsto.comp ht_within)
    (hzero ▸ tendsto_const_nhds)

/-- Explicit solved-for-vorticity formula across the closed strip $\overline{S}$ for a classical
Dubreil–Jacotin height solution when $\omega$ is continuous on $[0, 1]$. -/
theorem IsDubreilJacotinHeightSolution.vorticity_eq {γ : ℝ} {ω : ℝ → ℝ}
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) {r : ℝ} {h : ℝ → ℝ → ℝ}
    (hh : IsDubreilJacotinHeightSolution γ ω r h) (q : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    ω p = ((1 + (stripDerivQ h q p) ^ 2) / (stripDerivP h q p) ^ 2 * stripDerivPP h q p -
      2 * (stripDerivQ h q p / stripDerivP h q p) * stripDerivQP h q p +
      stripDerivQQ h q p) / stripDerivP h q p := by
  have hpde := hh.pde_closed hω (q := q) hp
  rw [dubreilJacotinOp_apply] at hpde
  exact (eq_div_iff (hh.stripDerivP_ne_zero (q := q) hp)).mpr (by linarith)

/-- Automatic vorticity Hölder upgrade: if $\omega$ is continuous on $[0, 1]$ and a classical
$C^{2,\gamma}(\overline{S})$ Dubreil–Jacotin solution exists, then $\omega$ automatically belongs
to `IsStripHolderVorticity`. -/
theorem IsDubreilJacotinHeightSolution.isStripHolderVorticity {γ : ℝ} {ω : ℝ → ℝ}
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) {r : ℝ} {h : ℝ → ℝ → ℝ}
    (hh : IsDubreilJacotinHeightSolution γ ω r h) : IsStripHolderVorticity γ ω := by
  have hγ₀ := hh.memStripC2Holder.gamma_pos; have hγ₁ := hh.memStripC2Holder.gamma_lt_one
  have hcd := hh.memStripC2Holder.contDiffOn
  obtain ⟨_, H, _, hH, _, hhold⟩ := hh.memStripC2Holder.exists_common_bounds
  obtain ⟨δ, hδ, hδ_le⟩ := hh.exists_pos_le_stripDerivP
  have hQ1 := contDiffOn_stripDerivQ_of_contDiffOn_two hcd
  have hP1 := contDiffOn_stripDerivP_of_contDiffOn_two hcd
  have hemb : ContinuousOn (fun p : ℝ ↦ ((0 : ℝ), p)) (Icc (0 : ℝ) 1) :=
    continuousOn_const.prodMk continuousOn_id
  have hmaps : MapsTo (fun p : ℝ ↦ ((0 : ℝ), p)) (Icc (0 : ℝ) 1) closedUnitStrip :=
    fun _ hp ↦ ⟨mem_univ 0, hp⟩
  have hQ_hold : IsStripHolderVorticity γ (fun p ↦ stripDerivQ h 0 p) :=
    isStripHolderVorticity_of_hasDerivWithinAt hγ₀ hγ₁ (fun _ hp ↦ by
      have hd := hasDerivWithinAt_stripDerivP_self hQ1 (q := 0) hp
      rwa [stripDerivP_apply, derivWithin_stripDerivQ_eq_stripDerivQP hcd hp] at hd)
      ((continuousOn_stripDerivQ_of_contDiffOn_one hP1).comp hemb hmaps)
  have hP_hold : IsStripHolderVorticity γ (fun p ↦ stripDerivP h 0 p) :=
    isStripHolderVorticity_of_hasDerivWithinAt hγ₀ hγ₁
      (fun _ hp ↦ hasDerivWithinAt_stripDerivP_self hP1 (q := 0) hp)
      ((continuousOn_stripDerivP_of_contDiffOn_one hP1).comp hemb hmaps)
  have hd0 : ∀ p₁ p₂ : ℝ, dist ((0 : ℝ), p₁) ((0 : ℝ), p₂) = |p₁ - p₂| :=
    fun _ _ ↦ by simp [Prod.dist_eq, Real.dist_eq]
  have h2 := fun p₁ hp₁ p₂ hp₂ ↦
    hd0 p₁ p₂ ▸ hhold (0, p₁) ⟨mem_univ 0, hp₁⟩ (0, p₂) ⟨mem_univ 0, hp₂⟩
  have hQQ_hold : IsStripHolderVorticity γ (fun p ↦ stripDerivQQ h 0 p) :=
    ⟨hγ₀, hγ₁, H, hH, fun p₁ hp₁ p₂ hp₂ ↦ (h2 p₁ hp₁ p₂ hp₂).1⟩
  have hQP_hold : IsStripHolderVorticity γ (fun p ↦ stripDerivQP h 0 p) :=
    ⟨hγ₀, hγ₁, H, hH, fun p₁ hp₁ p₂ hp₂ ↦ (h2 p₁ hp₁ p₂ hp₂).2.1⟩
  have hPP_hold : IsStripHolderVorticity γ (fun p ↦ stripDerivPP h 0 p) :=
    ⟨hγ₀, hγ₁, H, hH, fun p₁ hp₁ p₂ hp₂ ↦ (h2 p₁ hp₁ p₂ hp₂).2.2⟩
  have hinvP : IsStripHolderVorticity γ (fun p ↦ (stripDerivP h 0 p)⁻¹) :=
    hP_hold.inv_of_ge_pos hδ fun p hp ↦ (hδ_le (0, p) ⟨mem_univ 0, hp⟩).trans (le_abs_self _)
  have hrhs := (((((isStripHolderVorticity_const hγ₀ hγ₁ 1).add
      (hQ_hold.mul hQ_hold)).mul (hinvP.mul hinvP)).mul hPP_hold).sub
      (((hQ_hold.const_mul 2).mul hinvP).mul hQP_hold)).add hQQ_hold |>.mul hinvP
  rcases hrhs with ⟨_, _, C, hC, hcrhs⟩
  refine ⟨hγ₀, hγ₁, C, hC, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  have hω_eq : ∀ p ∈ Icc (0 : ℝ) 1, ω p =
      (((1 + stripDerivQ h 0 p * stripDerivQ h 0 p) *
        ((stripDerivP h 0 p)⁻¹ * (stripDerivP h 0 p)⁻¹)) * stripDerivPP h 0 p -
        ((2 * stripDerivQ h 0 p) * (stripDerivP h 0 p)⁻¹) * stripDerivQP h 0 p +
        stripDerivQQ h 0 p) * (stripDerivP h 0 p)⁻¹ := fun p hp ↦ by
    rw [hh.vorticity_eq hω 0 hp]; field_simp [hh.stripDerivP_ne_zero (q := 0) hp]
  rw [hω_eq p₁ hp₁, hω_eq p₂ hp₂]; exact hcrhs p₁ hp₁ p₂ hp₂

end DubreilJacotinHeightBVP

/-! ### Laminar shear solutions, symmetries, and translate-limit closure -/

section LaminarSolutionsAndSymmetries

/-- The horizontally uniform laminar strip height $h_{\mathrm{lam}}(q, p) := H(p; s)$. -/
noncomputable def laminarStripHeight (Ω : ℝ → ℝ) (s : ℝ) : ℝ → ℝ → ℝ :=
  fun _ p ↦ laminarHeightProfile Ω s p

/-- Definitional function formula for `laminarStripHeight`. -/
lemma laminarStripHeight_def (Ω : ℝ → ℝ) (s : ℝ) :
    laminarStripHeight Ω s = fun _ p ↦ laminarHeightProfile Ω s p := rfl

/-- Pointwise evaluation of `laminarStripHeight`. -/
@[simp, grind =] lemma laminarStripHeight_apply (Ω : ℝ → ℝ) (s q p : ℝ) :
    laminarStripHeight Ω s q p = laminarHeightProfile Ω s p := rfl

/-- Vanishing horizontal derivative of `laminarStripHeight`. -/
@[simp, grind =] lemma stripDerivQ_laminarStripHeight (Ω : ℝ → ℝ) (s q p : ℝ) :
    stripDerivQ (laminarStripHeight Ω s) q p = 0 := by
  simp [stripDerivQ_apply, laminarStripHeight_apply]

/-- Vertical derivative of `laminarStripHeight` on $[0, 1]$. -/
theorem stripDerivP_laminarStripHeight {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) (q : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    stripDerivP (laminarStripHeight Ω s) q p = laminarDerivProfile Ω s p := by
  rw [stripDerivP_apply]
  exact (hasDerivWithinAt_laminarHeightProfile hΩ hs hp).derivWithin
    (uniqueDiffOn_Icc zero_lt_one p hp)

/-- Vanishing second horizontal derivative of `laminarStripHeight`. -/
@[simp, grind =] lemma stripDerivQQ_laminarStripHeight (Ω : ℝ → ℝ) (s q p : ℝ) :
    stripDerivQQ (laminarStripHeight Ω s) q p = 0 := by simp [stripDerivQQ_apply]

/-- Vanishing mixed derivative of `laminarStripHeight`. -/
@[simp, grind =] lemma stripDerivQP_laminarStripHeight (Ω : ℝ → ℝ) (s q p : ℝ) :
    stripDerivQP (laminarStripHeight Ω s) q p = 0 := by
  have hconst : (fun q' ↦ stripDerivP (laminarStripHeight Ω s) q' p) =
      fun _ ↦ derivWithin (laminarHeightProfile Ω s) (Icc (0 : ℝ) 1) p :=
    funext fun _ ↦ by rw [stripDerivP_apply]; rfl
  rw [stripDerivQP_apply, hconst, deriv_const]

/-- Second vertical derivative of `laminarStripHeight` on $[0, 1]$ when
$\Omega = \int_0^p \omega$. -/
theorem stripDerivPP_laminarStripHeight {ω : ℝ → ℝ} (hω : ContinuousOn ω (Icc (0 : ℝ) 1))
    {s : ℝ} (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s) (q : ℝ) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) :
    stripDerivPP (laminarStripHeight (vorticityPrimitive ω) s) q p =
      ω p * (laminarDerivProfile (vorticityPrimitive ω) s p) ^ 3 := by
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have heq : EqOn (fun p' ↦ stripDerivP (laminarStripHeight (vorticityPrimitive ω) s) q p')
      (laminarDerivProfile (vorticityPrimitive ω) s) (Icc (0 : ℝ) 1) :=
    fun _ hp' ↦ stripDerivP_laminarStripHeight hΩ hs q hp'
  rw [stripDerivPP_apply, derivWithin_congr heq (heq hp)]
  exact (hasDerivWithinAt_laminarDerivProfile_Icc hω hs hp).derivWithin
    (uniqueDiffOn_Icc zero_lt_one p hp)

/-- Strip $C^{2,\gamma}(\overline{S})$ regularity of `laminarStripHeight` when
$\omega \in C^{0,\gamma}([0, 1])$ and $s$ is admissible. -/
theorem memStripC2Holder_laminarStripHeight {γ : ℝ} {ω : ℝ → ℝ}
    (hω : IsStripHolderVorticity γ ω) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s) :
    MemStripC2Holder γ (laminarStripHeight (vorticityPrimitive ω) s) := by
  set Ω := vorticityPrimitive ω; have hω_cont := hω.continuousOn
  have hΩ := continuousOn_vorticityPrimitive_Icc hω_cont
  have hcd : ContDiffOn ℝ 2 (Function.uncurry (laminarStripHeight Ω s)) closedUnitStrip :=
    (contDiffOn_two_laminarHeightProfile hω_cont hs).comp contDiff_snd.contDiffOn
      fun _ hz ↦ mem_closedUnitStrip_iff.mp hz
  have hHp_hold : IsStripHolderVorticity γ (laminarDerivProfile Ω s) :=
    isStripHolderVorticity_of_hasDerivWithinAt hω.gamma_pos hω.gamma_lt_one
      (fun _ hp ↦ hasDerivWithinAt_laminarDerivProfile_Icc hω_cont hs hp)
      (hω_cont.mul ((continuousOn_laminarDerivProfile hΩ hs).pow 3))
  have hHp3 : IsStripHolderVorticity γ (fun p ↦ (laminarDerivProfile Ω s p) ^ 3) :=
    (show (fun p ↦ (laminarDerivProfile Ω s p * laminarDerivProfile Ω s p) *
      laminarDerivProfile Ω s p) = fun p ↦ (laminarDerivProfile Ω s p) ^ 3 by ext p; ring) ▸
      ((hHp_hold.mul hHp_hold).mul hHp_hold)
  have hHpp_hold := hω.mul hHp3
  obtain ⟨MH, hMH, hbH⟩ := (isStripHolderVorticity_of_hasDerivWithinAt hω.gamma_pos
    hω.gamma_lt_one (fun _ hp ↦ hasDerivWithinAt_laminarHeightProfile hΩ hs hp)
    (continuousOn_laminarDerivProfile hΩ hs)).exists_abs_le
  obtain ⟨MHp, _, hbHp⟩ := hHp_hold.exists_abs_le
  obtain ⟨MHpp, _, hbHpp⟩ := hHpp_hold.exists_abs_le
  rcases hHpp_hold with ⟨hγ₀, hγ₁, C, hC, hcHpp⟩
  let B : ℝ := max (max MH MHp) MHpp
  have hB : 0 ≤ B := le_trans hMH (le_trans (le_max_left _ _) (le_max_left _ _))
  refine memStripC2Holder_of_common_bounds hγ₀ hγ₁ hcd hB hC (fun z hz ↦ ?_)
    (fun z₁ hz₁ z₂ hz₂ ↦ ?_)
  · have hp : z.2 ∈ Icc (0 : ℝ) 1 := mem_closedUnitStrip_iff.mp hz
    rw [laminarStripHeight_apply, stripDerivQ_laminarStripHeight,
      stripDerivP_laminarStripHeight hΩ hs z.1 hp, stripDerivQQ_laminarStripHeight,
      stripDerivQP_laminarStripHeight, stripDerivPP_laminarStripHeight hω_cont hs z.1 hp]
    exact ⟨(hbH z.2 hp).trans (le_trans (le_max_left _ _) (le_max_left _ _)),
      by simpa only [abs_zero] using hB,
      (hbHp z.2 hp).trans (le_trans (le_max_right _ _) (le_max_left _ _)),
      by simpa only [abs_zero] using hB, by simpa only [abs_zero] using hB,
      (hbHpp z.2 hp).trans (le_max_right _ _)⟩
  · have hp₁ := mem_closedUnitStrip_iff.mp hz₁; have hp₂ := mem_closedUnitStrip_iff.mp hz₂
    have hd_nn : 0 ≤ dist z₁ z₂ ^ γ := Real.rpow_nonneg dist_nonneg γ
    refine ⟨by simpa using mul_nonneg hC hd_nn, by simpa using mul_nonneg hC hd_nn, ?_⟩
    rw [stripDerivPP_laminarStripHeight hω_cont hs z₁.1 hp₁,
      stripDerivPP_laminarStripHeight hω_cont hs z₂.1 hp₂]
    have hd_snd : |z₁.2 - z₂.2| ≤ dist z₁ z₂ := by
      rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
    exact (hcHpp z₁.2 hp₁ z₂.2 hp₂).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hd_snd hγ₀.le) hC)

/-- Every admissible laminar shear profile `laminarStripHeight` solves the Dubreil–Jacotin BVP with
Bernoulli constant `laminarBernoulli`. -/
theorem isDubreilJacotinHeightSolution_laminarStripHeight {γ : ℝ} {ω : ℝ → ℝ}
    (hω : IsStripHolderVorticity γ ω) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s) :
    IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s)
      (laminarStripHeight (vorticityPrimitive ω) s) := by
  set Ω := vorticityPrimitive ω; have hω_cont := hω.continuousOn
  have hΩ := continuousOn_vorticityPrimitive_Icc hω_cont
  obtain ⟨p₀, hp₀, hp₀_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) (continuousOn_laminarDerivProfile hΩ hs)
  refine ⟨memStripC2Holder_laminarStripHeight hω hs,
    ⟨laminarDerivProfile Ω s p₀, laminarDerivProfile_pos (hs.radicand_pos hp₀), fun z hz ↦ ?_⟩,
    fun z hz ↦ ?_, fun q ↦ ?_, fun _ ↦ laminarHeightProfile_zero Ω s⟩
  · have hp : z.2 ∈ Icc (0 : ℝ) 1 := mem_closedUnitStrip_iff.mp hz
    rw [stripDerivP_laminarStripHeight hΩ hs z.1 hp]; exact hp₀_min hp
  · have hp : z.2 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (mem_openUnitStrip_iff.mp hz)
    have hne : laminarDerivProfile (vorticityPrimitive ω) s z.2 ≠ 0 :=
      (laminarDerivProfile_pos (hs.radicand_pos hp)).ne'
    rw [dubreilJacotinOp_apply, stripDerivQ_laminarStripHeight,
      stripDerivP_laminarStripHeight hΩ hs z.1 hp, stripDerivQQ_laminarStripHeight,
      stripDerivQP_laminarStripHeight, stripDerivPP_laminarStripHeight hω_cont hs z.1 hp]
    field_simp [hne]; ring
  · have hp1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
    rw [laminarStripHeight_apply, stripDerivQ_laminarStripHeight,
      stripDerivP_laminarStripHeight hΩ hs q hp1, laminarBernoulli_apply, laminarDepth_apply]
    linarith [interior_bernoulli_laminarDerivProfile (hs.radicand_pos hp1)]

/-- Explicit irrotational laminar height witness $h(q, p) = p$ for $\omega = 0$, $s = 1$,
$r = 3 / 2$. -/
theorem isDubreilJacotinHeightSolution_irrotational {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    IsDubreilJacotinHeightSolution γ (fun _ ↦ 0) (3 / 2) (fun _ p ↦ p) := by
  have hprim : vorticityPrimitive (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 :=
    funext vorticityPrimitive_const_zero
  have hadm : IsAdmissibleLaminarSpeed (vorticityPrimitive (fun _ ↦ 0)) 1 := by
    rw [hprim]; exact (isAdmissibleLaminarSpeed_zero_iff 1).mpr zero_lt_one
  have hsol := isDubreilJacotinHeightSolution_laminarStripHeight
    (isStripHolderVorticity_const hγ₀ hγ₁ 0) hadm
  have hbern : laminarBernoulli (vorticityPrimitive (fun _ ↦ 0)) 1 = 3 / 2 := by
    rw [hprim, laminarBernoulli_zero zero_lt_one]; norm_num
  have hfun : laminarStripHeight (vorticityPrimitive (fun _ ↦ 0)) 1 = fun _ p ↦ p := by
    ext q p
    rw [laminarStripHeight_apply, hprim, laminarHeightProfile_zero_vorticity zero_lt_one, div_one]
  rwa [hbern, hfun] at hsol

/-- Existential non-vacuity witness for `IsDubreilJacotinHeightSolution`. -/
theorem exists_isDubreilJacotinHeightSolution {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    ∃ (ω : ℝ → ℝ) (r : ℝ) (h : ℝ → ℝ → ℝ), IsDubreilJacotinHeightSolution γ ω r h :=
  ⟨fun _ ↦ 0, 3 / 2, fun _ p ↦ p, isDubreilJacotinHeightSolution_irrotational hγ₀ hγ₁⟩

/-- Constant $h(q, p) = 1$ fails `IsDubreilJacotinHeightSolution` since $h(0, 0) \ne 0$. -/
theorem not_isDubreilJacotinHeightSolution_const_one (γ : ℝ) (ω : ℝ → ℝ) (r : ℝ) :
    ¬ IsDubreilJacotinHeightSolution γ ω r (fun _ _ ↦ 1) := by
  intro hh; have h0 := hh.bot_zero 0; norm_num at h0

/-- Existential negative witness for `IsDubreilJacotinHeightSolution`. -/
theorem exists_not_isDubreilJacotinHeightSolution (γ : ℝ) :
    ∃ (ω : ℝ → ℝ) (r : ℝ) (h : ℝ → ℝ → ℝ), ¬ IsDubreilJacotinHeightSolution γ ω r h :=
  ⟨fun _ ↦ 0, 3 / 2, fun _ _ ↦ 1, not_isDubreilJacotinHeightSolution_const_one γ _ _⟩

/-- Horizontal translation invariance of `IsDubreilJacotinHeightSolution`. -/
theorem IsDubreilJacotinHeightSolution.horizShift {γ : ℝ} {ω : ℝ → ℝ} {r : ℝ} {h : ℝ → ℝ → ℝ}
    (hh : IsDubreilJacotinHeightSolution γ ω r h) (q₀ : ℝ) :
    IsDubreilJacotinHeightSolution γ ω r (WaterWave.horizShift q₀ h) := by
  obtain ⟨δ, hδ, hδ_le⟩ := hh.exists_pos_le_stripDerivP
  refine ⟨memStripC2Holder_horizShift q₀ hh.memStripC2Holder,
    ⟨δ, hδ, ?_⟩, ?_, fun q ↦ ?_, fun q ↦ hh.bot_zero (q + q₀)⟩
  · rintro ⟨q, p⟩ hz; rw [stripDerivP_horizShift]
    exact hδ_le (q + q₀, p) ⟨mem_univ _, mem_closedUnitStrip_iff.mp hz⟩
  · rintro ⟨q, p⟩ hz
    have hpde := hh.pde_open (z := (q + q₀, p)) ⟨mem_univ _, mem_openUnitStrip_iff.mp hz⟩
    dsimp only at hpde ⊢
    rw [dubreilJacotinOp_apply, stripDerivQ_horizShift, stripDerivP_horizShift,
      stripDerivQQ_horizShift, stripDerivQP_horizShift, stripDerivPP_horizShift]
    exact hpde
  · rw [horizShift_apply, stripDerivQ_horizShift, stripDerivP_horizShift]
    exact hh.top_bernoulli (q + q₀)

/-- Horizontal reflection invariance of `IsDubreilJacotinHeightSolution`. -/
theorem IsDubreilJacotinHeightSolution.horizReflect {γ : ℝ} {ω : ℝ → ℝ} {r : ℝ} {h : ℝ → ℝ → ℝ}
    (hh : IsDubreilJacotinHeightSolution γ ω r h) :
    IsDubreilJacotinHeightSolution γ ω r (WaterWave.horizReflect h) := by
  obtain ⟨δ, hδ, hδ_le⟩ := hh.exists_pos_le_stripDerivP
  refine ⟨memStripC2Holder_horizReflect hh.memStripC2Holder,
    ⟨δ, hδ, ?_⟩, ?_, fun q ↦ ?_, fun q ↦ hh.bot_zero (-q)⟩
  · rintro ⟨q, p⟩ hz; rw [stripDerivP_horizReflect]
    exact hδ_le (-q, p) ⟨mem_univ _, mem_closedUnitStrip_iff.mp hz⟩
  · rintro ⟨q, p⟩ hz
    have hpde := hh.pde_open (z := (-q, p)) ⟨mem_univ _, mem_openUnitStrip_iff.mp hz⟩
    dsimp only at hpde ⊢
    rw [dubreilJacotinOp_apply] at hpde ⊢
    rw [stripDerivQ_horizReflect, stripDerivP_horizReflect, stripDerivQQ_horizReflect,
      stripDerivQP_horizReflect, stripDerivPP_horizReflect]
    linear_combination hpde
  · have htop := hh.top_bernoulli (-q)
    simp only [horizReflect_apply, stripDerivQ_horizReflect, stripDerivP_horizReflect]
    linear_combination htop

/-- Closure of `IsDubreilJacotinHeightSolution` under horizontal translate limits
`IsStripTranslateLimit`. -/
theorem IsDubreilJacotinHeightSolution.of_isStripTranslateLimit {γ : ℝ} {ω : ℝ → ℝ}
    {r : ℝ} {h hLim : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h)
    (hlim : IsStripTranslateLimit γ h hLim) :
    IsDubreilJacotinHeightSolution γ ω r hLim := by
  obtain ⟨δ, hδ, hδ_le⟩ := hh.exists_pos_le_stripDerivP
  have hδ_lim : ∀ z ∈ closedUnitStrip, δ ≤ stripDerivP hLim z.1 z.2 := by
    rintro ⟨q, p⟩ hz; have hp : p ∈ Icc (0 : ℝ) 1 := mem_closedUnitStrip_iff.mp hz
    have hcont : Continuous fun j : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ j.2.2.1 - δ := by fun_prop
    have hnonneg := jet_nonneg_of_isStripTranslateLimit (F := fun j ↦ j.2.2.1 - δ) hlim hp
      (fun q' ↦ by rw [stripJet_apply]; exact sub_nonneg.mpr (hδ_le (q', p) ⟨mem_univ q', hp⟩))
      q hcont.continuousAt
    rw [stripJet_apply] at hnonneg; linarith
  have hp_ne_lim : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, stripDerivP hLim q p ≠ 0 := fun q p hp ↦
    (hδ.trans_le (hδ_lim (q, p) ⟨mem_univ q, hp⟩)).ne'
  refine ⟨hlim.memStripC2Holder_lim, ⟨δ, hδ, hδ_lim⟩, ?_, fun q ↦ ?_, fun q ↦ ?_⟩
  · rintro ⟨q, p⟩ hz
    have hp_Ioo : p ∈ Ioo (0 : ℝ) 1 := mem_openUnitStrip_iff.mp hz
    have hp_Icc : p ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hp_Ioo
    let F_pde : (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) → ℝ := fun j ↦
      (1 + j.2.1 ^ 2) / j.2.2.1 ^ 2 * j.2.2.2.2.2 -
        2 * (j.2.1 / j.2.2.1) * j.2.2.2.2.1 + j.2.2.2.1 - ω p * j.2.2.1
    have hP_ne : (stripJet hLim q p).2.2.1 ≠ 0 := by rw [stripJet_apply]; exact hp_ne_lim q p hp_Icc
    have hcontF : ContinuousAt F_pde (stripJet hLim q p) := by
      have hP2_ne : (stripJet hLim q p).2.2.1 ^ 2 ≠ 0 := pow_ne_zero 2 hP_ne
      fun_prop (disch := assumption)
    have h0 := jet_eq_zero_of_isStripTranslateLimit (F := F_pde) hlim hp_Icc
      (fun q' ↦ by
        dsimp only [F_pde]; rw [stripJet_apply]
        exact hh.pde_open (z := (q', p)) ⟨mem_univ q', hp_Ioo⟩) q hcontF
    dsimp only [F_pde] at h0; rw [stripJet_apply] at h0
    simpa only [dubreilJacotinOp_apply] using h0
  · have hp1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
    let F_top : (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) → ℝ := fun j ↦
      (1 + j.2.1 ^ 2) / (2 * j.2.2.1 ^ 2) + j.1 - r
    have hP2_ne : 2 * (stripJet hLim q 1).2.2.1 ^ 2 ≠ 0 := by
      rw [stripJet_apply]; exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (hp_ne_lim q 1 hp1))
    have hcont_top : ContinuousAt F_top (stripJet hLim q 1) := by fun_prop (disch := exact hP2_ne)
    have h0 := jet_eq_zero_of_isStripTranslateLimit (F := F_top) hlim hp1
      (fun q' ↦ by
        dsimp only [F_top]; rw [stripJet_apply]; exact sub_eq_zero.mpr (hh.top_bernoulli q'))
      q hcont_top
    dsimp only [F_top] at h0; rw [stripJet_apply] at h0; linarith
  · have hp0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
    have hcont0 : Continuous fun j : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ j.1 := by fun_prop
    have h0 := jet_eq_zero_of_isStripTranslateLimit (F := fun j ↦ j.1) hlim hp0
      (fun q' ↦ by rw [stripJet_apply]; exact hh.bot_zero q') q hcont0.continuousAt
    rwa [stripJet_apply] at h0

end LaminarSolutionsAndSymmetries

/-! ### Hodograph wave flow-force conservation and limit invariance -/

section WaveFlowForceConservation

/-- The Dubreil–Jacotin wave flow-force constant $\mathcal{S}(h)$, evaluated at $q = 0$ via
`hodographFlowForce`. -/
noncomputable def waveFlowForce (ω : ℝ → ℝ) (r : ℝ) (h : ℝ → ℝ → ℝ) : ℝ :=
  hodographFlowForce (vorticityPrimitive ω) r h (stripDerivQ h) (stripDerivP h) 0

/-- Definitional function formula for `waveFlowForce`. -/
lemma waveFlowForce_def (ω : ℝ → ℝ) (r : ℝ) :
    waveFlowForce ω r = fun h ↦
      hodographFlowForce (vorticityPrimitive ω) r h (stripDerivQ h) (stripDerivP h) 0 := rfl

/-- Pointwise evaluation of `waveFlowForce`. -/
@[simp, grind =] lemma waveFlowForce_apply (ω : ℝ → ℝ) (r : ℝ) (h : ℝ → ℝ → ℝ) :
    waveFlowForce ω r h =
      hodographFlowForce (vorticityPrimitive ω) r h (stripDerivQ h) (stripDerivP h) 0 := rfl

/-- Divergence identity for the horizontal derivative of `hodographFlowForceIntegrand` along a
solution of `IsDubreilJacotinHeightSolution`: there exist $G, D$ on $\overline{S}$ with $D$
continuous on $\overline{S}$, $\partial_q F = D = \partial_p G$, and $G(q, 0) = G(q, 1) = 0$. -/
theorem exists_flux_for_hodographFlowForceIntegrand {γ : ℝ} {ω : ℝ → ℝ}
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) {r : ℝ} {h : ℝ → ℝ → ℝ}
    (hh : IsDubreilJacotinHeightSolution γ ω r h) :
    ∃ G D : ℝ → ℝ → ℝ, ContinuousOn (Function.uncurry D) closedUnitStrip ∧
      (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun q' ↦ hodographFlowForceIntegrand (vorticityPrimitive ω) r
          (h q' p) (stripDerivQ h q' p) (stripDerivP h q' p) p) (D q p) q) ∧
      (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (G q) (D q p) (Icc (0 : ℝ) 1) p) ∧
      (∀ q : ℝ, G q 0 = 0 ∧ G q 1 = 0) := by
  set Ω := vorticityPrimitive ω
  let G : ℝ → ℝ → ℝ := fun q p ↦ stripDerivQ h q p *
    (-(1 + (stripDerivQ h q p) ^ 2) / (2 * (stripDerivP h q p) ^ 2) - h q p - Ω p + Ω 1 + r)
  let D : ℝ → ℝ → ℝ := fun q p ↦
    stripDerivQP h q p *
      (-(1 + (stripDerivQ h q p) ^ 2) / (2 * (stripDerivP h q p) ^ 2) - h q p - Ω p + Ω 1 + r) +
    stripDerivQ h q p *
      (-(stripDerivQ h q p * stripDerivQP h q p) / (stripDerivP h q p) ^ 2 +
        (1 + (stripDerivQ h q p) ^ 2) / (stripDerivP h q p) ^ 3 * stripDerivPP h q p -
        stripDerivP h q p - ω p)
  have hcd := hh.memStripC2Holder.contDiffOn
  have hQ1 := contDiffOn_stripDerivQ_of_contDiffOn_two hcd
  have hP1 := contDiffOn_stripDerivP_of_contDiffOn_two hcd
  have hΩ_cont := continuousOn_vorticityPrimitive_Icc hω
  refine ⟨G, D, ?_, fun q p hp ↦ ?_, fun q p hp ↦ ?_, fun q ↦ ?_⟩
  · have hc_Q := hQ1.continuousOn; have hc_P := hP1.continuousOn
    have hc_QP := continuousOn_stripDerivQ_of_contDiffOn_one hP1
    have hc_Ω : ContinuousOn (fun z : ℝ × ℝ ↦ Ω z.2) closedUnitStrip :=
      hΩ_cont.comp continuousOn_snd fun _ hz ↦ mem_closedUnitStrip_iff.mp hz
    have hc_ω : ContinuousOn (fun z : ℝ × ℝ ↦ ω z.2) closedUnitStrip :=
      hω.comp continuousOn_snd fun _ hz ↦ mem_closedUnitStrip_iff.mp hz
    have hp_ne : ∀ z ∈ closedUnitStrip, stripDerivP h z.1 z.2 ≠ 0 :=
      fun _ hz ↦ hh.stripDerivP_ne_zero (mem_closedUnitStrip_iff.mp hz)
    exact (hc_QP.mul (((((((continuousOn_const.add (hc_Q.pow 2)).neg).div
        (continuousOn_const.mul (hc_P.pow 2))
        fun z hz ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hp_ne z hz))).sub hcd.continuousOn).sub
        hc_Ω).add continuousOn_const).add continuousOn_const)).add
      (hc_Q.mul (((((hc_Q.mul hc_QP).neg.div (hc_P.pow 2)
        fun z hz ↦ pow_ne_zero 2 (hp_ne z hz)).add
        (((continuousOn_const.add (hc_Q.pow 2)).div (hc_P.pow 3)
          fun z hz ↦ pow_ne_zero 3 (hp_ne z hz)).mul
            (continuousOn_stripDerivP_of_contDiffOn_one hP1))).sub hc_P).sub hc_ω))
  · have hdh := hasDerivAt_stripDerivQ_self (hcd.of_le one_le_two) (q := q) hp
    have hdQ : HasDerivAt (fun q' ↦ stripDerivQ h q' p) (stripDerivQQ h q p) q :=
      hasDerivAt_stripDerivQ_self hQ1 (q := q) hp
    have hdP : HasDerivAt (fun q' ↦ stripDerivP h q' p) (stripDerivQP h q p) q :=
      hasDerivAt_stripDerivQ_self hP1 (q := q) hp
    have hp_ne := hh.stripDerivP_ne_zero (q := q) hp
    have h2p2_ne : 2 * (stripDerivP h q p) ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hp_ne)
    have hd_num : HasDerivAt (fun q' ↦ 1 - (stripDerivQ h q' p) ^ 2)
        (-(2 * stripDerivQ h q p * stripDerivQQ h q p)) q := by
      simpa using ((hdQ.pow 2).const_sub 1).congr_deriv (by ring)
    have hd_den : HasDerivAt (fun q' ↦ 2 * (stripDerivP h q' p) ^ 2)
        (4 * stripDerivP h q p * stripDerivQP h q p) q := by
      simpa using ((hdP.pow 2).const_mul 2).congr_deriv (by ring)
    have hd_prod := (((((hd_num.div hd_den h2p2_ne).sub hdh).sub_const (Ω p)).add_const
      (Ω 1)).add_const r).mul hdP
    have hpde := hh.pde_closed hω (q := q) hp; rw [dubreilJacotinOp_apply] at hpde
    have hqq : stripDerivQQ h q p =
        -((1 + (stripDerivQ h q p) ^ 2) / (stripDerivP h q p) ^ 2 * stripDerivPP h q p) +
          2 * (stripDerivQ h q p / stripDerivP h q p) * stripDerivQP h q p +
          ω p * stripDerivP h q p := by linarith
    have heq_fun : (fun q' ↦
        hodographFlowForceIntegrand Ω r (h q' p) (stripDerivQ h q' p) (stripDerivP h q' p) p) =
        fun q' ↦ ((1 - (stripDerivQ h q' p) ^ 2) / (2 * (stripDerivP h q' p) ^ 2) -
          h q' p - Ω p + Ω 1 + r) * stripDerivP h q' p :=
      funext fun _ ↦ hodographFlowForceIntegrand_apply _ _ _ _ _ _
    rw [heq_fun]; refine hd_prod.congr_deriv ?_
    dsimp only [D]; simp only [Pi.div_apply, Pi.sub_apply]; rw [hqq]; field_simp [hp_ne]; ring
  · have hdh := hasDerivWithinAt_stripDerivP_self (hcd.of_le one_le_two) (q := q) hp
    have hdQ : HasDerivWithinAt (fun p' ↦ stripDerivQ h q p') (stripDerivQP h q p) (Icc 0 1) p := by
      have hd := hasDerivWithinAt_stripDerivP_self hQ1 (q := q) hp
      rwa [stripDerivP_apply, derivWithin_stripDerivQ_eq_stripDerivQP hcd hp] at hd
    have hdP : HasDerivWithinAt (fun p' ↦ stripDerivP h q p') (stripDerivPP h q p) (Icc 0 1) p :=
      hasDerivWithinAt_stripDerivP_self hP1 (q := q) hp
    have hp_ne := hh.stripDerivP_ne_zero (q := q) hp
    have h2p2_ne : 2 * (stripDerivP h q p) ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hp_ne)
    have hd_num : HasDerivWithinAt (fun p' ↦ -(1 + (stripDerivQ h q p') ^ 2))
        (-(2 * stripDerivQ h q p * stripDerivQP h q p)) (Icc 0 1) p :=
      (((hdQ.pow 2).const_add 1).neg).congr_deriv (by ring)
    have hd_den : HasDerivWithinAt (fun p' ↦ 2 * (stripDerivP h q p') ^ 2)
        (4 * stripDerivP h q p * stripDerivPP h q p) (Icc 0 1) p :=
      ((hdP.pow 2).const_mul 2).congr_deriv (by ring)
    have hd_brk := ((((hd_num.div hd_den h2p2_ne).sub hdh).sub
      (hasDerivWithinAt_vorticityPrimitive_Icc hω hp)).add_const (Ω 1)).add_const r
    refine (hdQ.mul hd_brk).congr_deriv ?_
    dsimp only [D]; simp only [Pi.div_apply, Pi.sub_apply]; field_simp [hp_ne]; ring
  · refine ⟨by simp [G, hh.stripDerivQ_zero q], ?_⟩
    have htop := hh.top_bernoulli q; dsimp only [G]
    have hzero : -(1 + (stripDerivQ h q 1) ^ 2) / (2 * (stripDerivP h q 1) ^ 2) -
        h q 1 - Ω 1 + Ω 1 + r = 0 := by rw [neg_div]; linarith
    rw [hzero, mul_zero]

/-- Spatial constancy of `hodographFlowForce` along $\mathbb{R}$ for every solution of
`IsDubreilJacotinHeightSolution` with continuous vorticity $\omega$. -/
theorem IsDubreilJacotinHeightSolution.hodographFlowForce_eq_waveFlowForce {γ : ℝ} {ω : ℝ → ℝ}
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) {r : ℝ} {h : ℝ → ℝ → ℝ}
    (hh : IsDubreilJacotinHeightSolution γ ω r h) (q : ℝ) :
    hodographFlowForce (vorticityPrimitive ω) r h (stripDerivQ h) (stripDerivP h) q =
      waveFlowForce ω r h := by
  set Ω := vorticityPrimitive ω
  obtain ⟨G, D, hD_cont, hdF, hdG, hG_bc⟩ := exists_flux_for_hodographFlowForceIntegrand hω hh
  have hΩ_cont := continuousOn_vorticityPrimitive_Icc hω
  have hsub_box : uIcc (0 : ℝ) q ×ˢ Icc (0 : ℝ) 1 ⊆ closedUnitStrip :=
    fun z hz ↦ ⟨mem_univ z.1, hz.2⟩
  have hint_prod : IntegrableOn (Function.uncurry D) (uIoc (0 : ℝ) q ×ˢ uIoc (0 : ℝ) 1) :=
    ((hD_cont.mono hsub_box).integrableOn_compact (isCompact_uIcc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self))
  have hF_int : ∀ q' : ℝ, IntervalIntegrable
      (fun p ↦ hodographFlowForceIntegrand Ω r (h q' p) (stripDerivQ h q' p) (stripDerivP h q' p) p)
      volume 0 1 := fun q' ↦ by
    obtain ⟨hc_h, hc_Q, hc_P⟩ := hh.continuousOn_slice_jet q'
    exact (((((((continuousOn_const.sub (hc_Q.pow 2)).div (continuousOn_const.mul (hc_P.pow 2))
      fun _ hp ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hh.stripDerivP_ne_zero hp))).sub
      hc_h).sub hΩ_cont).add continuousOn_const).add continuousOn_const).mul
      hc_P).intervalIntegrable_of_Icc zero_le_one
  have hdiff : hodographFlowForce Ω r h (stripDerivQ h) (stripDerivP h) q -
      waveFlowForce ω r h = 0 := by
    rw [waveFlowForce_apply, hodographFlowForce_apply, hodographFlowForce_apply,
      ← integral_sub (hF_int q) (hF_int 0)]
    have hcongr1 : EqOn
        (fun p ↦
          hodographFlowForceIntegrand Ω r (h q p) (stripDerivQ h q p) (stripDerivP h q p) p -
          hodographFlowForceIntegrand Ω r (h 0 p) (stripDerivQ h 0 p) (stripDerivP h 0 p) p)
        (fun p ↦ ∫ q' in (0 : ℝ)..q, D q' p) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]; intro p hp; symm
      exact integral_eq_sub_of_hasDerivAt (fun q' _ ↦ hdF q' p hp)
        (hD_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun q' _ ↦ ⟨mem_univ q', hp⟩).intervalIntegrable
    rw [integral_congr hcongr1, ← intervalIntegral_intervalIntegral_swap hint_prod]
    have hzero_inner : ∀ q' : ℝ, (∫ p in (0 : ℝ)..1, D q' p) = 0 := fun q' ↦ by
      have hcD : ContinuousOn (D q') (Icc (0 : ℝ) 1) :=
        hD_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ q', hp⟩
      rw [integral_eq_sub_of_hasDerivWithinAt_Icc zero_le_one (hdG q') hcD,
        (hG_bc q').1, (hG_bc q').2, sub_zero]
    simp [hzero_inner]
  linarith

/-- Evaluation of `waveFlowForce` on a laminar shear profile `laminarStripHeight` equals
`laminarAuxSigma`. -/
theorem waveFlowForce_laminarStripHeight {ω : ℝ → ℝ} (hω : ContinuousOn ω (Icc (0 : ℝ) 1))
    (r : ℝ) {s : ℝ} (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s) :
    waveFlowForce ω r (laminarStripHeight (vorticityPrimitive ω) s) =
      laminarAuxSigma (vorticityPrimitive ω) r s := by
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  rw [waveFlowForce_apply, hodographFlowForce_apply, laminarAuxSigma_apply]
  refine integral_congr ?_; rw [uIcc_of_le zero_le_one]; intro p hp; dsimp only
  rw [laminarStripHeight_apply, stripDerivQ_laminarStripHeight,
    stripDerivP_laminarStripHeight hΩ hs 0 hp, hodographFlowForceIntegrand_apply,
    laminarAuxSigmaIntegrand_apply]; ring

/-- Invariance of `waveFlowForce` under horizontal shift for any solution of
`IsDubreilJacotinHeightSolution` with continuous vorticity $\omega$. -/
theorem IsDubreilJacotinHeightSolution.waveFlowForce_horizShift {γ : ℝ} {ω : ℝ → ℝ}
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) {r : ℝ} {h : ℝ → ℝ → ℝ}
    (hh : IsDubreilJacotinHeightSolution γ ω r h) (q₀ : ℝ) :
    waveFlowForce ω r (WaterWave.horizShift q₀ h) = waveFlowForce ω r h := by
  rw [← hh.hodographFlowForce_eq_waveFlowForce hω q₀, waveFlowForce_apply,
    hodographFlowForce_apply, hodographFlowForce_apply]
  exact integral_congr fun _ _ ↦ by
    simp [horizShift_apply, stripDerivQ_horizShift, stripDerivP_horizShift]

/-- Invariance of `waveFlowForce` under horizontal reflection `horizReflect`. -/
theorem waveFlowForce_horizReflect (ω : ℝ → ℝ) (r : ℝ) (h : ℝ → ℝ → ℝ) :
    waveFlowForce ω r (horizReflect h) = waveFlowForce ω r h := by
  rw [waveFlowForce_apply, waveFlowForce_apply, hodographFlowForce_apply, hodographFlowForce_apply]
  exact integral_congr fun _ _ ↦ by
    simp [horizReflect_apply, stripDerivQ_horizReflect, stripDerivP_horizReflect]

/-- Preservation of `waveFlowForce` across horizontal translate limits `IsStripTranslateLimit` for
solutions of `IsDubreilJacotinHeightSolution` with continuous vorticity $\omega$. -/
theorem IsDubreilJacotinHeightSolution.waveFlowForce_of_isStripTranslateLimit {γ : ℝ} {ω : ℝ → ℝ}
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) {r : ℝ} {h hLim : ℝ → ℝ → ℝ}
    (hh : IsDubreilJacotinHeightSolution γ ω r h) (hlim : IsStripTranslateLimit γ h hLim) :
    waveFlowForce ω r hLim = waveFlowForce ω r h := by
  set Ω := vorticityPrimitive ω; have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hh_lim := hh.of_isStripTranslateLimit hlim
  let U : Set (ℝ × ℝ × ℝ) := {w | 0 < w.2.2}
  let Φ : ℝ → ℝ × ℝ × ℝ → ℝ := fun p w ↦ hodographFlowForceIntegrand Ω r w.1 w.2.1 w.2.2 p
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
  have hΦ : ContinuousOn (Function.uncurry Φ) (Icc (0 : ℝ) 1 ×ˢ U) := by
    have hcΩ : ContinuousOn (fun x : ℝ × (ℝ × ℝ × ℝ) ↦ Ω x.1) (Icc (0 : ℝ) 1 ×ˢ U) :=
      hΩ.comp continuousOn_fst fun _ hx ↦ hx.1
    have hc0 : ContinuousOn (fun x : ℝ × (ℝ × ℝ × ℝ) ↦ x.2.1) (Icc (0 : ℝ) 1 ×ˢ U) := by fun_prop
    have hcQ : ContinuousOn (fun x : ℝ × (ℝ × ℝ × ℝ) ↦ x.2.2.1) (Icc (0 : ℝ) 1 ×ˢ U) := by fun_prop
    have hcP : ContinuousOn (fun x : ℝ × (ℝ × ℝ × ℝ) ↦ x.2.2.2) (Icc (0 : ℝ) 1 ×ˢ U) := by fun_prop
    exact ((((((continuousOn_const.sub (hcQ.pow 2)).div (continuousOn_const.mul (hcP.pow 2))
      fun _ hx ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 hx.2.ne')).sub hc0).sub hcΩ).add
      continuousOn_const).add continuousOn_const).mul hcP
  rw [waveFlowForce_apply, hodographFlowForce_apply]
  exact intervalIntegral_eq_of_isStripTranslateLimit (q := 0)
    (hh.memStripC2Holder.contDiffOn.of_le one_le_two) hlim hU hΦ
    (fun _ hp ↦ hh_lim.stripDerivP_pos hp) (fun q' ↦ hh.hodographFlowForce_eq_waveFlowForce hω q')

end WaveFlowForceConservation

end WaterWave
