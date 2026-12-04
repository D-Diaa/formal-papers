module

public import PaperLib.Geometry.StrebelDessinModuli.ConeStrebelInverse
public import PaperLib.Geometry.StrebelDessinModuli.ConeComplexLimits

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Perturbed Ring-Domain Chart Continuity

Develops the complex-analytic perturbation theory for unit-circumference Jenkins--Strebel
ring-domain charts at a normalized pole `0` (with `∞` also a pole). Given a sequence of
unit-circumference Strebel differentials whose normalized holomorphic factor `z² q_n(z)` converges
locally uniformly to `z² q_*(z)`, we prove:

* Eventual containment of compact subdisks of the limit ring domain in the perturbed ring domains
  (`PoleConvergence.eventually_closedBall_subset_U`);
* Convergence of the relative chart scale `‖cSeq n‖ → 1` via Montel, Hurwitz, and
  `not_holomorphic_extension_past_unitDisk` (`PoleConvergence.tendsto_norm_cSeq_one`);
* Pointwise convergence of `strebelDensityOf` along moving points in the limit ring domain
  (`PoleConvergence.tendsto_strebelDensity_of_mem`);
* Eventual radial lower bound near the boundary for points outside the limit ring domain
  (`PoleConvergence.eventually_norm_ψ_ge_of_notMem`).
-/

public noncomputable section

open Complex Filter Function IsManifold Matrix Metric OnePoint Set Topology
open scoped Manifold MatrixGroups NNReal

namespace TauCeti.RiemannSurface

/-! ### 1. Convergence Structure at a Normalized Pole `0` -/

/-- Convergence hypotheses for a sequence of unit-circumference Strebel differentials normalized so
that `0` and `∞` are poles of every `q n` and `qStar`. -/
structure PoleConvergence where
  /-- Sequence of Strebel quadratic differentials. -/
  q : ℕ → QuadraticDifferential (OnePoint ℂ)
  /-- Limit Strebel quadratic differential. -/
  qStar : QuadraticDifferential (OnePoint ℂ)
  /-- Pole finsets of `q n`. -/
  poles : ℕ → Finset (OnePoint ℂ)
  /-- Pole finset of `qStar`. -/
  polesStar : Finset (OnePoint ℂ)
  /-- Each `poles n` has at least three poles. -/
  cardPoles : ∀ n, 3 ≤ (poles n).card
  /-- `polesStar` has at least three poles. -/
  cardPolesStar : 3 ≤ polesStar.card
  /-- Unit-circumference Strebel hypothesis for each `q n`. -/
  isStrebel : ∀ n, (q n).IsStrebelOn (poles n) (fun _ ↦ 1)
  /-- Unit-circumference Strebel hypothesis for `qStar`. -/
  isStrebelStar : qStar.IsStrebelOn polesStar (fun _ ↦ 1)
  /-- Ring-domain atlases for each `q n`. -/
  atlas : ∀ n, RingAtlas (q n) (poles n)
  /-- Ring-domain atlas for `qStar`. -/
  atlasStar : RingAtlas qStar polesStar
  /-- `0` is a pole of every `q n`. -/
  zeroMem : ∀ n, ((0 : ℂ) : OnePoint ℂ) ∈ poles n
  /-- `0` is a pole of `qStar`. -/
  zeroMemStar : ((0 : ℂ) : OnePoint ℂ) ∈ polesStar
  /-- `∞` is a pole of every `q n`. -/
  inftyMem : ∀ n, (∞ : OnePoint ℂ) ∈ poles n
  /-- `∞` is a pole of `qStar`. -/
  inftyMemStar : (∞ : OnePoint ℂ) ∈ polesStar
  /-- Open domain around `0` avoiding the other limit poles. -/
  dom : Set ℂ
  /-- `dom` is open. -/
  isOpenDom : IsOpen dom
  /-- `0 ∈ dom`. -/
  zeroMemDom : (0 : ℂ) ∈ dom
  /-- Every finite point outside `polesStar` lies in `dom`. -/
  memDomOfNotMemPolesStar : ∀ z : ℂ, (z : OnePoint ℂ) ∉ polesStar → z ∈ dom
  /-- `dom \ {0}` avoids `polesStar`. -/
  domAvoid : ∀ z ∈ dom, z ≠ 0 → (z : OnePoint ℂ) ∉ polesStar
  /-- Normalized holomorphic factor `z² q_n(z)` on `dom`. -/
  factor : ℕ → ℂ → ℂ
  /-- Limit normalized holomorphic factor `z² q_*(z)` on `dom`. -/
  factorStar : ℂ → ℂ
  /-- Value of `factor n` at `0`. -/
  factorZero : ∀ n, factor n 0 = -(1 / (4 * (Real.pi : ℂ) ^ 2))
  /-- Value of `factorStar` at `0`. -/
  factorStarZero : factorStar 0 = -(1 / (4 * (Real.pi : ℂ) ^ 2))
  /-- Agreement of `factor n` with `z² q_n(z)` off `poles n`. -/
  factorEq : ∀ n, ∀ z : ℂ, (z : OnePoint ℂ) ∉ poles n →
    z ^ 2 * (q n).coeff affineChart z = factor n z
  /-- Agreement of `factorStar` with `z² q_*(z)` off `polesStar`. -/
  factorStarEq : ∀ z : ℂ, (z : OnePoint ℂ) ∉ polesStar →
    z ^ 2 * qStar.coeff affineChart z = factorStar z
  /-- Holomorphy of `factorStar` on `dom`. -/
  diffFactorStar : DifferentiableOn ℂ factorStar dom
  /-- Eventual holomorphy and pole avoidance of `factor n` on neighborhoods of compacts in `dom`. -/
  diffFactor : ∀ K : Set ℂ, IsCompact K → K ⊆ dom →
    ∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ ∀ᶠ n in atTop,
      DifferentiableOn ℂ (factor n) V ∧ (∀ z ∈ V, z ≠ 0 → (z : OnePoint ℂ) ∉ poles n)
  /-- Locally uniform convergence of `factor n` to `factorStar` on `dom`. -/
  unifFactor : ∀ K : Set ℂ, IsCompact K → K ⊆ dom → TendstoUniformlyOn factor factorStar atTop K

namespace PoleConvergence

/-- The pole `0` as an element of `C.poles n`. -/
@[expose] def zeroPole (C : PoleConvergence) (n : ℕ) : C.poles n :=
  ⟨((0 : ℂ) : OnePoint ℂ), C.zeroMem n⟩

/-- The pole `0` as an element of `C.polesStar`. -/
@[expose] def zeroPoleStar (C : PoleConvergence) : C.polesStar :=
  ⟨((0 : ℂ) : OnePoint ℂ), C.zeroMemStar⟩

@[simp] lemma val_zeroPole (C : PoleConvergence) (n : ℕ) :
    (C.zeroPole n : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := rfl

@[simp] lemma val_zeroPoleStar (C : PoleConvergence) :
    (C.zeroPoleStar : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := rfl

private def φAff (C : PoleConvergence) (w : ℂ) : ℂ :=
  affineChart (C.atlasStar.φ C.zeroPoleStar w)

/-- Relative derivative scale at `0` comparing the `n`-th ring chart to the limit ring chart. -/
@[expose] def cSeq (C : PoleConvergence) (n : ℕ) : ℂ :=
  deriv (fun w : ℂ ↦ (C.atlas n).ψ (C.zeroPole n) (C.atlasStar.φ C.zeroPoleStar w)) 0

private lemma neg_inv_four_pi_sq_ne_zero : -(1 / (4 * (Real.pi : ℂ) ^ 2)) ≠ 0 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact neg_ne_zero.mpr (div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hpi)))

private lemma φStar_ne_infty (C : PoleConvergence) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    C.atlasStar.φ C.zeroPoleStar w ≠ ∞ := by
  intro hinf
  have hmem : (∞ : OnePoint ℂ) ∈ C.atlasStar.U C.zeroPoleStar :=
    hinf ▸ C.atlasStar.mapsTo_φ C.zeroPoleStar hw
  have hne : C.zeroPoleStar ≠ ⟨∞, C.inftyMemStar⟩ := fun h ↦
    OnePoint.coe_ne_infty (0 : ℂ) (congrArg Subtype.val h)
  exact Set.disjoint_left.mp (C.atlasStar.pairwise_disjoint hne) hmem
    (C.atlasStar.isOpen_mem ⟨∞, C.inftyMemStar⟩).2

private lemma φ_n_ne_infty (C : PoleConvergence) (n : ℕ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (C.atlas n).φ (C.zeroPole n) w ≠ ∞ := by
  intro hinf
  have hmem : (∞ : OnePoint ℂ) ∈ (C.atlas n).U (C.zeroPole n) :=
    hinf ▸ (C.atlas n).mapsTo_φ (C.zeroPole n) hw
  have hne : C.zeroPole n ≠ ⟨∞, C.inftyMem n⟩ := fun h ↦
    OnePoint.coe_ne_infty (0 : ℂ) (congrArg Subtype.val h)
  exact Set.disjoint_left.mp ((C.atlas n).pairwise_disjoint hne) hmem
    ((C.atlas n).isOpen_mem ⟨∞, C.inftyMem n⟩).2

private lemma coe_φAff (C : PoleConvergence) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ((C.φAff w : ℂ) : OnePoint ℂ) = C.atlasStar.φ C.zeroPoleStar w := by
  dsimp only [φAff]
  cases h : C.atlasStar.φ C.zeroPoleStar w with
  | infty => exact absurd h (C.φStar_ne_infty hw)
  | coe z => simp

private lemma coe_affine_φ_n (C : PoleConvergence) (n : ℕ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ((affineChart ((C.atlas n).φ (C.zeroPole n) w) : ℂ) : OnePoint ℂ) =
      (C.atlas n).φ (C.zeroPole n) w := by
  cases h : (C.atlas n).φ (C.zeroPole n) w with
  | infty => exact absurd h (C.φ_n_ne_infty n hw)
  | coe z => simp

private lemma φAff_zero (C : PoleConvergence) : C.φAff 0 = 0 := by
  have h := C.coe_φAff (mem_ball_self one_pos)
  rw [C.atlasStar.φ_zero] at h
  exact OnePoint.coe_injective h

private lemma φAff_eq_zero_iff (C : PoleConvergence) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    C.φAff w = 0 ↔ w = 0 := by
  constructor
  · intro h
    have h1 : C.atlasStar.φ C.zeroPoleStar w = ((0 : ℂ) : OnePoint ℂ) := by
      rw [← C.coe_φAff hw, h]
    exact (C.atlasStar.φ_eq_pole_iff C.zeroPoleStar hw).mp h1
  · rintro rfl; exact C.φAff_zero

private lemma differentiableOn_φAff (C : PoleConvergence) :
    DifferentiableOn ℂ C.φAff (ball 0 1) := fun _ hw ↦
  (C.atlasStar.differentiableAt_affine_comp_φ C.zeroPoleStar hw
    (C.coe_φAff hw).symm).1.differentiableWithinAt

private lemma φAff_notMem_polesStar (C : PoleConvergence) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hw0 : w ≠ 0) : ((C.φAff w : ℂ) : OnePoint ℂ) ∉ C.polesStar := by
  intro hp
  have hmem : ((C.φAff w : ℂ) : OnePoint ℂ) ∈ C.atlasStar.U C.zeroPoleStar := by
    rw [C.coe_φAff hw]; exact C.atlasStar.mapsTo_φ C.zeroPoleStar hw
  have hpeq : (⟨((C.φAff w : ℂ) : OnePoint ℂ), hp⟩ : C.polesStar) = C.zeroPoleStar := by
    by_contra hne
    exact Set.disjoint_left.mp (C.atlasStar.pairwise_disjoint hne)
      (C.atlasStar.isOpen_mem ⟨_, hp⟩).2 hmem
  exact hw0 ((C.φAff_eq_zero_iff hw).mp (OnePoint.coe_injective (congrArg Subtype.val hpeq)))

private lemma φAff_mem_dom (C : PoleConvergence) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    C.φAff w ∈ C.dom := by
  by_cases hw0 : w = 0
  · subst hw0; rw [C.φAff_zero]; exact C.zeroMemDom
  · exact C.memDomOfNotMemPolesStar (C.φAff w) (C.φAff_notMem_polesStar hw hw0)

private lemma φAff_pullback_sq (C : PoleConvergence) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hw0 : w ≠ 0) :
    C.qStar.coeff affineChart (C.φAff w) * (deriv C.φAff w) ^ 2 =
      -(((1 : ℂ) / (2 * Real.pi)) ^ 2) / w ^ 2 := by
  have hpb := C.atlasStar.pullback_coeff C.zeroPoleStar w ⟨hw, hw0⟩
  have h1 := C.qStar.coeff_pullback (φ := C.atlasStar.φ C.zeroPoleStar) (x := w)
    (e := chartAt ℂ w) (d := affineChart)
    (chart_mem_maximalAtlas w) affineChart_mem_maxAtlas (mem_chart_source ℂ w)
    (by rw [OnePoint.affineChart_source]; exact C.φStar_ne_infty hw)
    (C.atlasStar.mdiffAt_φ C.zeroPoleStar hw)
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.refl_symm,
    id_eq, comp_id] at h1
  exact h1.symm.trans hpb

private lemma factorStar_φAff_ne_zero (C : PoleConvergence) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    C.factorStar (C.φAff w) ≠ 0 := by
  by_cases hw0 : w = 0
  · subst hw0
    rw [C.φAff_zero, C.factorStarZero]
    exact neg_inv_four_pi_sq_ne_zero
  · rw [← C.factorStarEq (C.φAff w) (C.φAff_notMem_polesStar hw hw0)]
    refine mul_ne_zero (pow_ne_zero 2 (mt (C.φAff_eq_zero_iff hw).mp hw0)) ?_
    have hmem : ((C.φAff w : ℂ) : OnePoint ℂ) ∈ C.atlasStar.U C.zeroPoleStar := by
      rw [C.coe_φAff hw]; exact C.atlasStar.mapsTo_φ C.zeroPoleStar hw
    exact C.atlasStar.coeff_affineChart_ne_zero C.zeroPoleStar hmem
      (by rw [C.coe_φAff hw]; exact mt (C.atlasStar.φ_eq_pole_iff C.zeroPoleStar hw).mp hw0)

private lemma coeff_pullback_coe {q : QuadraticDifferential (OnePoint ℂ)} {f : ℂ → ℂ} {w : ℂ}
    (hf : DifferentiableAt ℂ f w) :
    (q.pullback (fun t ↦ (f t : OnePoint ℂ))).coeff (OpenPartialHomeomorph.refl ℂ) w =
      q.coeff affineChart (f w) * (deriv f w) ^ 2 := by
  have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun t ↦ (f t : OnePoint ℂ)) w :=
    ((OnePoint.contMDiff_coe (𝕜 := ℂ) _).mdifferentiableAt (by simp)).comp w hf.mdifferentiableAt
  have h1 := q.coeff_pullback (φ := fun t ↦ (f t : OnePoint ℂ)) (x := w)
    (e := chartAt ℂ w) (d := affineChart)
    (chart_mem_maximalAtlas w) affineChart_mem_maxAtlas (mem_chart_source ℂ w)
    (by rw [OnePoint.affineChart_source]; exact OnePoint.coe_ne_infty _) hmd
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.refl_symm,
    id_eq, comp_id, OnePoint.affineChart_coe] at h1
  have hcomp : (affineChart ∘ fun t ↦ (f t : OnePoint ℂ)) = f := funext fun t ↦ by simp
  rwa [hcomp] at h1

/-! ### 2. Local Perturbation and Compact Containment -/

private lemma perturbed_ringChart_exists (C : PoleConvergence)
    {R' R'' : ℝ} (hR'0 : 0 < R') (hR' : R' < R'') (hR''1 : R'' < 1) :
    ∃ (Ψ Γ : ℕ → ℂ → ℂ),
      TendstoUniformlyOn Ψ id atTop (closedBall 0 R'') ∧
      (∀ᶠ n in atTop,
        DifferentiableOn ℂ (Ψ n) (ball 0 ((R'' + 1) / 2)) ∧
        C.cSeq n ≠ 0 ∧ ‖C.cSeq n‖ * R' ≤ 1 ∧
        MapsTo (Γ n) (ball 0 R') (ball 0 R'') ∧
        (∀ u ∈ ball (0 : ℂ) R', Ψ n (Γ n u) = u) ∧
        (∀ w ∈ closedBall (0 : ℂ) R'', Ψ n w ∈ ball (0 : ℂ) R' → Γ n (Ψ n w) = w) ∧
        (∀ u ∈ ball (0 : ℂ) R',
          C.atlasStar.φ C.zeroPoleStar (Γ n u) = (C.atlas n).φ (C.zeroPole n) (C.cSeq n * u))) := by
  set R₂ : ℝ := (R'' + 1) / 2 with hR₂_def
  set R₃ : ℝ := (R₂ + 1) / 2 with hR₃_def
  have hR''_R₂ : R'' < R₂ := by linarith
  have hR₂_R₃ : R₂ < R₃ := by linarith
  have hR₃_1 : R₃ < 1 := by linarith
  have hR₂_pos : 0 < R₂ := by linarith
  let K₃ : Set ℂ := C.φAff '' closedBall 0 R₃
  have hK₃_comp : IsCompact K₃ :=
    (isCompact_closedBall (0 : ℂ) R₃).image_of_continuousOn
      (C.differentiableOn_φAff.continuousOn.mono (closedBall_subset_ball hR₃_1))
  have hK₃_sub : K₃ ⊆ C.dom := by
    rintro _ ⟨w, hw, rfl⟩; exact C.φAff_mem_dom (closedBall_subset_ball hR₃_1 hw)
  obtain ⟨V, _, hK₃_V, hFn_ev⟩ := C.diffFactor K₃ hK₃_comp hK₃_sub
  have hFn_unif : TendstoUniformlyOn C.factor C.factorStar atTop K₃ :=
    C.unifFactor K₃ hK₃_comp hK₃_sub
  let g : ℕ → ℂ → ℂ := fun n w ↦ C.factor n (C.φAff w) / C.factorStar (C.φAff w)
  have hg_unif : TendstoUniformlyOn g (fun _ ↦ (1 : ℂ)) atTop (closedBall 0 R₃) := by
    have hcont_FStar : ContinuousOn (fun w ↦ ‖C.factorStar (C.φAff w)‖) (closedBall 0 R₃) :=
      ((C.diffFactorStar.continuousOn.comp
        (C.differentiableOn_φAff.continuousOn.mono (closedBall_subset_ball hR₃_1))
        fun w hw ↦ C.φAff_mem_dom (closedBall_subset_ball hR₃_1 hw))).norm
    obtain ⟨w_min, hw_min, hmin⟩ := (isCompact_closedBall (0 : ℂ) R₃).exists_isMinOn
      ⟨0, mem_closedBall_self (by linarith)⟩ hcont_FStar
    set m : ℝ := ‖C.factorStar (C.φAff w_min)‖
    have hm_pos : 0 < m :=
      norm_pos_iff.mpr (C.factorStar_φAff_ne_zero (closedBall_subset_ball hR₃_1 hw_min))
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hFn_unif (ε * m) (mul_pos hε hm_pos)]
      with n hn w hw
    have hmw : m ≤ ‖C.factorStar (C.φAff w)‖ := hmin hw
    have hne : C.factorStar (C.φAff w) ≠ 0 :=
      C.factorStar_φAff_ne_zero (closedBall_subset_ball hR₃_1 hw)
    have hdiff_F : ‖C.factorStar (C.φAff w) - C.factor n (C.φAff w)‖ < ε * m := by
      simpa [dist_eq_norm] using hn (C.φAff w) ⟨w, hw, rfl⟩
    rw [dist_eq_norm, show (1 : ℂ) - g n w = (C.factorStar (C.φAff w) - C.factor n (C.φAff w)) /
        C.factorStar (C.φAff w) by dsimp [g]; field_simp [hne]]
    rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr hne)]
    calc ‖C.factorStar (C.φAff w) - C.factor n (C.φAff w)‖ < ε * m := hdiff_F
      _ ≤ ε * ‖C.factorStar (C.φAff w)‖ := mul_le_mul_of_nonneg_left hmw hε.le
  let s : ℕ → ℂ → ℂ := fun n w ↦ Complex.exp (Complex.log (g n w) / 2)
  have hs0 : ∀ n, s n 0 = 1 := fun n ↦ by
    have hg0 : g n 0 = 1 := by
      dsimp only [g]; rw [C.φAff_zero, C.factorZero, C.factorStarZero]
      exact div_self neg_inv_four_pi_sq_ne_zero
    simp [s, hg0]
  have hs_unif : TendstoUniformlyOn s (fun _ ↦ (1 : ℂ)) atTop (closedBall 0 R₃) := by
    have hcont : ContinuousAt (fun z : ℂ ↦ Complex.exp (Complex.log z / 2)) 1 := by
      have hslit : (1 : ℂ) ∈ Complex.slitPlane := Or.inl one_pos
      exact ((Complex.hasDerivAt_log hslit).continuousAt.div_const 2).cexp
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ_map⟩ := Metric.continuousAt_iff.mp hcont ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hg_unif δ hδ] with n hn w hw
    have h1 := hδ_map (by rw [dist_comm]; exact hn w hw)
    rw [dist_comm]
    simpa [s] using h1
  let k : ℕ → ℂ → ℂ := fun n ↦ dslope (s n) 0
  have hgn_small : ∀ᶠ n in atTop, ∀ w ∈ closedBall (0 : ℂ) R₃, ‖g n w - 1‖ < 1 / 2 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hg_unif (1 / 2) (by norm_num)] with n hn w hw
    simpa [dist_eq_norm, norm_sub_rev] using hn w hw
  have hs_diff : ∀ᶠ n in atTop, DifferentiableOn ℂ (s n) (ball 0 R₃) ∧
      (∀ w ∈ ball (0 : ℂ) R₃, s n w ^ 2 = g n w) := by
    filter_upwards [hFn_ev, hgn_small] with n ⟨hFn_d, _⟩ hsm
    have hg_d : DifferentiableOn ℂ (g n) (ball 0 R₃) := by
      refine (hFn_d.comp (C.differentiableOn_φAff.mono (ball_subset_ball hR₃_1.le))
        fun w hw ↦ hK₃_V ⟨w, ball_subset_closedBall hw, rfl⟩).div ?_ ?_
      · exact C.diffFactorStar.comp (C.differentiableOn_φAff.mono (ball_subset_ball hR₃_1.le))
          fun w hw ↦ C.φAff_mem_dom (ball_subset_ball hR₃_1.le hw)
      · exact fun w hw ↦ C.factorStar_φAff_ne_zero (ball_subset_ball hR₃_1.le hw)
    refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · have hdist := hsm w (ball_subset_closedBall hw)
      have hslit : g n w ∈ Complex.slitPlane := by
        left
        have hre : (g n w - 1).re > -1 / 2 := by
          have := (Complex.abs_re_le_norm (g n w - 1)).trans_lt hdist
          linarith [neg_abs_le (g n w - 1).re]
        simp only [Complex.sub_re, Complex.one_re] at hre; linarith
      exact (((Complex.hasDerivAt_log hslit).differentiableAt.comp w
        (hg_d.differentiableAt (isOpen_ball.mem_nhds hw))).div_const 2).cexp.differentiableWithinAt
    · have hdist := hsm w (ball_subset_closedBall hw)
      have hne : g n w ≠ 0 := by
        intro h0; rw [h0, zero_sub, norm_neg, norm_one] at hdist; norm_num at hdist
      dsimp only [s]
      rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hne]
  have hk_diff : ∀ᶠ n in atTop, DifferentiableOn ℂ (k n) (ball 0 R₃) := by
    filter_upwards [hs_diff] with n ⟨hsd, _⟩
    exact (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self (by linarith)))).mpr
      hsd
  have hk_unif : TendstoUniformlyOn k (fun _ ↦ (0 : ℂ)) atTop (closedBall 0 R₂) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hk_diff, Metric.tendstoUniformlyOn_iff.mp hs_unif (ε * R₂ / 2) (by positivity)]
      with n hkd hsu w hw
    have hdc : DiffContOnCl ℂ (k n) (ball 0 R₂) :=
      ⟨hkd.mono (ball_subset_ball hR₂_R₃.le),
        (hkd.mono (closedBall_subset_ball hR₂_R₃)).continuousOn.mono
          (by rw [closure_ball (0 : ℂ) hR₂_pos.ne'])⟩
    have hfront : ∀ z ∈ frontier (ball (0 : ℂ) R₂), ‖k n z‖ ≤ ε / 2 := by
      intro z hz
      have hzs : z ∈ sphere (0 : ℂ) R₂ := frontier_ball_subset_sphere hz
      have hzn : ‖z‖ = R₂ := by simpa [Metric.mem_sphere, dist_zero_right] using hzs
      have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hzn]; exact hR₂_pos.ne')
      have h1 : ‖s n z - 1‖ < ε * R₂ / 2 := by
        have hcb : z ∈ closedBall (0 : ℂ) R₃ :=
          closedBall_subset_closedBall hR₂_R₃.le (sphere_subset_closedBall hzs)
        simpa [dist_eq_norm, norm_sub_rev] using hsu z hcb
      dsimp only [k]
      rw [dslope_of_ne _ hz0, slope_def_field, sub_zero, hs0 n, norm_div, hzn,
        div_le_iff₀ hR₂_pos]
      linarith
    have hle := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc hfront
      (by rwa [closure_ball (0 : ℂ) hR₂_pos.ne'])
    rw [dist_zero_left]
    linarith
  classical
  let K : ℕ → ℂ → ℂ := fun n ↦
    if h : DifferentiableOn ℂ (k n) (ball 0 R₂) then
      fun w ↦ h.isExactOn_ball.choose w - h.isExactOn_ball.choose 0
    else fun _ ↦ 0
  have hK_deriv : ∀ᶠ n in atTop, K n 0 = 0 ∧
      ∀ w ∈ ball (0 : ℂ) R₂, HasDerivAt (K n) (k n w) w := by
    filter_upwards [hk_diff] with n hkd
    have hkd2 : DifferentiableOn ℂ (k n) (ball 0 R₂) := hkd.mono (ball_subset_ball hR₂_R₃.le)
    refine ⟨by simp [K, hkd2], fun w hw ↦ ?_⟩
    have hEq : K n = fun t ↦ hkd2.isExactOn_ball.choose t - hkd2.isExactOn_ball.choose 0 := by
      ext t; simp [K, hkd2]
    rw [hEq]
    exact (hkd2.isExactOn_ball.choose_spec w hw).sub_const _
  have hK_unif : TendstoUniformlyOn K (fun _ ↦ (0 : ℂ)) atTop (closedBall 0 R'') := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hR''_add : 0 < R'' + 1 := by linarith
    filter_upwards [hK_deriv, Metric.tendstoUniformlyOn_iff.mp hk_unif (ε / (R'' + 1))
      (div_pos hε hR''_add)] with n ⟨hK0, hKd⟩ hkb w hw
    have hle := (convex_closedBall (0 : ℂ) R'').norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (hKd t (closedBall_subset_ball hR''_R₂ ht)).hasDerivWithinAt)
      (fun t ht ↦ le_of_lt (by
        simpa [dist_zero_left] using hkb t (closedBall_subset_closedBall hR''_R₂.le ht)))
      (mem_closedBall_self (by linarith)) hw
    rw [hK0, sub_zero, sub_zero] at hle
    have hwn : ‖w‖ ≤ R'' := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    rw [dist_zero_left]
    calc ‖K n w‖ ≤ ε / (R'' + 1) * ‖w‖ := hle
      _ ≤ ε / (R'' + 1) * R'' := mul_le_mul_of_nonneg_left hwn (div_pos hε hR''_add).le
      _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hR''_add]
          nlinarith
  let Ψ : ℕ → ℂ → ℂ := fun n w ↦ w * Complex.exp (K n w)
  have hΨ_hasDeriv : ∀ᶠ n in atTop,
      DifferentiableOn ℂ (Ψ n) (ball 0 R₂) ∧
      ∀ w ∈ ball (0 : ℂ) R₂, HasDerivAt (Ψ n) (Complex.exp (K n w) * s n w) w := by
    filter_upwards [hK_deriv] with n ⟨_, hKd⟩
    have hd : ∀ w ∈ ball (0 : ℂ) R₂, HasDerivAt (Ψ n) (Complex.exp (K n w) * s n w) w := by
      intro w hw
      have h1 : HasDerivAt (Ψ n)
          (1 * Complex.exp (K n w) + w * (Complex.exp (K n w) * k n w)) w :=
        (hasDerivAt_id w).mul ((hKd w hw).cexp)
      refine h1.congr_deriv ?_
      have hw_slope : w * k n w = s n w - 1 := by
        by_cases hw0 : w = 0
        · subst hw0; simp [hs0]
        · dsimp only [k]; rw [dslope_of_ne _ hw0, slope_def_field, sub_zero, hs0,
            mul_div_cancel₀ _ hw0]
      linear_combination Complex.exp (K n w) * hw_slope
    exact ⟨fun w hw ↦ (hd w hw).differentiableAt.differentiableWithinAt, hd⟩
  have hΨ_unif : TendstoUniformlyOn Ψ id atTop (closedBall 0 R'') := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hR''_add : 0 < R'' + 1 := by linarith
    have hcont : ContinuousAt Complex.exp 0 := Complex.continuous_exp.continuousAt
    obtain ⟨δ, hδ, hδ_map⟩ := Metric.continuousAt_iff.mp hcont (ε / (R'' + 1)) (div_pos hε hR''_add)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hK_unif δ hδ] with n hn w hw
    have hK_lt : ‖K n w‖ < δ := by simpa [dist_zero_left] using hn w hw
    have hexp_lt : ‖Complex.exp (K n w) - 1‖ < ε / (R'' + 1) := by
      simpa [dist_eq_norm, Complex.exp_zero] using hδ_map (by simpa [dist_zero_right] using hK_lt)
    have hwn : ‖w‖ ≤ R'' := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    rw [dist_comm, dist_eq_norm]
    calc ‖Ψ n w - w‖ = ‖w * (Complex.exp (K n w) - 1)‖ := by dsimp [Ψ]; ring_nf
      _ = ‖w‖ * ‖Complex.exp (K n w) - 1‖ := norm_mul _ _
      _ ≤ R'' * ‖Complex.exp (K n w) - 1‖ := mul_le_mul_of_nonneg_right hwn (norm_nonneg _)
      _ ≤ R'' * (ε / (R'' + 1)) := mul_le_mul_of_nonneg_left hexp_lt.le (by linarith)
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ hR''_add]
          nlinarith
  have hΨ_der_unif : TendstoUniformlyOn (fun n ↦ deriv (Ψ n)) (fun _ ↦ (1 : ℂ)) atTop
      (closedBall 0 R'') := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hcont : ContinuousAt Complex.exp 0 := Complex.continuous_exp.continuousAt
    obtain ⟨δ, hδ, hδ_map⟩ := Metric.continuousAt_iff.mp hcont (min (ε / 4) 1)
      (lt_min (by positivity) one_pos)
    filter_upwards [hΨ_hasDeriv, Metric.tendstoUniformlyOn_iff.mp hK_unif δ hδ,
      Metric.tendstoUniformlyOn_iff.mp hs_unif (ε / 4) (by positivity)] with n ⟨_, hd⟩ hKn hsn w hw
    rw [(hd w (closedBall_subset_ball hR''_R₂ hw)).deriv]
    have hexp_lt : ‖Complex.exp (K n w) - 1‖ < min (ε / 4) 1 := by
      have hK_lt : ‖K n w‖ < δ := by simpa [dist_zero_left] using hKn w hw
      simpa [dist_eq_norm, Complex.exp_zero] using hδ_map (by simpa [dist_zero_right] using hK_lt)
    have hexp_bd : ‖Complex.exp (K n w)‖ ≤ 2 := by
      have h1 : ‖Complex.exp (K n w) - 1‖ < 1 := lt_of_lt_of_le hexp_lt (min_le_right _ _)
      calc ‖Complex.exp (K n w)‖ = ‖(Complex.exp (K n w) - 1) + 1‖ := by ring_nf
        _ ≤ ‖Complex.exp (K n w) - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ 2 := by rw [norm_one]; linarith
    have hs_lt : ‖s n w - 1‖ < ε / 4 := by
      have hcb3 : w ∈ closedBall (0 : ℂ) R₃ :=
        closedBall_subset_closedBall (by linarith) hw
      simpa [dist_eq_norm, norm_sub_rev] using hsn w hcb3
    have hexp_ε : ‖Complex.exp (K n w) - 1‖ < ε / 4 := lt_of_lt_of_le hexp_lt (min_le_left _ _)
    rw [dist_comm, dist_eq_norm]
    calc ‖Complex.exp (K n w) * s n w - 1‖
        = ‖Complex.exp (K n w) * (s n w - 1) + (Complex.exp (K n w) - 1)‖ := by ring_nf
      _ ≤ ‖Complex.exp (K n w)‖ * ‖s n w - 1‖ + ‖Complex.exp (K n w) - 1‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ 2 * (ε / 4) + ε / 4 := by nlinarith [norm_nonneg (s n w - 1)]
      _ < ε := by linarith
  have hinv_ev : ∀ᶠ n in atTop,
      ∃ Γ_n : ℂ → ℂ, MapsTo Γ_n (ball 0 R') (ball 0 R'') ∧
        (∀ u ∈ ball (0 : ℂ) R', Ψ n (Γ_n u) = u) ∧
        (∀ w ∈ closedBall (0 : ℂ) R'', Ψ n w ∈ ball (0 : ℂ) R' → Γ_n (Ψ n w) = w) ∧
        Γ_n 0 = 0 ∧ DifferentiableOn ℂ Γ_n (ball 0 R') ∧ InjOn Γ_n (ball 0 R') ∧
        ∀ u ∈ ball (0 : ℂ) R', HasDerivAt Γ_n (deriv (Ψ n) (Γ_n u))⁻¹ u := by
    filter_upwards [hΨ_hasDeriv,
      Metric.tendstoUniformlyOn_iff.mp hΨ_unif ((R'' - R') / 2) (by linarith),
      Metric.tendstoUniformlyOn_iff.mp hΨ_der_unif (1 / 2) (by norm_num)] with n ⟨hΨd, _⟩ hcl hde
    exact local_inverse_near_id hR'0 hR' hR''_R₂ hΨd (by simp [Ψ])
      (fun w hw ↦ le_of_lt (by simpa [dist_eq_norm, norm_sub_rev] using hcl w hw))
      (fun w hw ↦ le_of_lt (by simpa [dist_eq_norm, norm_sub_rev] using hde w hw))
  let Γ : ℕ → ℂ → ℂ := fun n ↦
    if h : ∃ Γ_n : ℂ → ℂ, MapsTo Γ_n (ball 0 R') (ball 0 R'') ∧
        (∀ u ∈ ball (0 : ℂ) R', Ψ n (Γ_n u) = u) ∧
        (∀ w ∈ closedBall (0 : ℂ) R'', Ψ n w ∈ ball (0 : ℂ) R' → Γ_n (Ψ n w) = w) ∧
        Γ_n 0 = 0 ∧ DifferentiableOn ℂ Γ_n (ball 0 R') ∧ InjOn Γ_n (ball 0 R') ∧
        ∀ u ∈ ball (0 : ℂ) R', HasDerivAt Γ_n (deriv (Ψ n) (Γ_n u))⁻¹ u
    then h.choose else id
  refine ⟨Ψ, Γ, hΨ_unif, ?_⟩
  filter_upwards [hinv_ev, hΨ_hasDeriv, hs_diff, hK_deriv, hFn_ev] with
    n hinv ⟨hΨd, hΨhd⟩ ⟨_, hs_sq⟩ ⟨hK0, _⟩ ⟨_, hVn_avoid⟩
  have hΓ_spec : MapsTo (Γ n) (ball 0 R') (ball 0 R'') ∧
      (∀ u ∈ ball (0 : ℂ) R', Ψ n (Γ n u) = u) ∧
      (∀ w ∈ closedBall (0 : ℂ) R'', Ψ n w ∈ ball (0 : ℂ) R' → Γ n (Ψ n w) = w) ∧
      Γ n 0 = 0 ∧ DifferentiableOn ℂ (Γ n) (ball 0 R') ∧ InjOn (Γ n) (ball 0 R') ∧
      ∀ u ∈ ball (0 : ℂ) R', HasDerivAt (Γ n) (deriv (Ψ n) (Γ n u))⁻¹ u := by
    simpa only [Γ, hinv, ↓reduceDIte] using hinv.choose_spec
  obtain ⟨hΓ_maps, hΓ_right, hΓ_left, hΓ0, hΓ_diff, hΓ_inj, hΓ_hd⟩ := hΓ_spec
  let Φ_n : ℂ → OnePoint ℂ := fun u ↦ ((C.φAff (Γ n u) : ℂ) : OnePoint ℂ)
  have hΦ_eq : ∀ u ∈ ball (0 : ℂ) R', Φ_n u = C.atlasStar.φ C.zeroPoleStar (Γ n u) := fun u hu ↦
    C.coe_φAff (ball_subset_ball hR''1.le (hΓ_maps hu))
  have hΦ_diff : DifferentiableOn ℂ (fun u ↦ C.φAff (Γ n u)) (ball 0 R') :=
    C.differentiableOn_φAff.comp hΓ_diff (fun u hu ↦ ball_subset_ball hR''1.le (hΓ_maps hu))
  have hΦ_mdiff : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Φ_n (ball 0 R') := fun u hu ↦
    MDifferentiableAt.mdifferentiableWithinAt
      (((OnePoint.contMDiff_coe (𝕜 := ℂ)).mdifferentiable (by simp) _).comp u
        (hΦ_diff.differentiableAt (isOpen_ball.mem_nhds hu)).mdifferentiableAt)
  have hΦ_inj : InjOn Φ_n (ball 0 R') := by
    intro u₁ hu₁ u₂ hu₂ heq
    rw [hΦ_eq u₁ hu₁, hΦ_eq u₂ hu₂] at heq
    exact hΓ_inj hu₁ hu₂ (C.atlasStar.φ_injOn C.zeroPoleStar
      (ball_subset_ball hR''1.le (hΓ_maps hu₁)) (ball_subset_ball hR''1.le (hΓ_maps hu₂)) heq)
  have hΦ_pb : ∀ u ∈ ball (0 : ℂ) R' \ {0},
      ((C.q n).pullback Φ_n).coeff (OpenPartialHomeomorph.refl ℂ) u =
        -(((1 : ℂ) / (2 * Real.pi)) ^ 2) / u ^ 2 := by
    intro u ⟨hu, hu0⟩
    rw [coeff_pullback_coe (hΦ_diff.differentiableAt (isOpen_ball.mem_nhds hu))]
    let w : ℂ := Γ n u
    have hw_R'' : w ∈ ball (0 : ℂ) R'' := hΓ_maps hu
    have hw_R₂ : w ∈ ball (0 : ℂ) R₂ := ball_subset_ball hR''_R₂.le hw_R''
    have hw_R₃ : w ∈ ball (0 : ℂ) R₃ := ball_subset_ball hR₂_R₃.le hw_R₂
    have hw_1 : w ∈ ball (0 : ℂ) 1 := ball_subset_ball hR''1.le hw_R''
    have hw0 : w ≠ 0 := by
      intro h0; exact hu0 (by rw [← hΓ_right u hu, show Γ n u = 0 from h0]; simp [Ψ])
    have hφw_ne : C.φAff w ≠ 0 := mt (C.φAff_eq_zero_iff hw_1).mp hw0
    have hφw_V : C.φAff w ∈ V := hK₃_V ⟨w, ball_subset_closedBall hw_R₃, rfl⟩
    have hφw_notP : ((C.φAff w : ℂ) : OnePoint ℂ) ∉ C.poles n := hVn_avoid (C.φAff w) hφw_V hφw_ne
    have hqn_eq : (C.q n).coeff affineChart (C.φAff w) =
        g n w * C.qStar.coeff affineChart (C.φAff w) := by
      have h1 := C.factorEq n (C.φAff w) hφw_notP
      have h2 := C.factorStarEq (C.φAff w) (C.φAff_notMem_polesStar hw_1 hw0)
      have hne_F : C.factorStar (C.φAff w) ≠ 0 := C.factorStar_φAff_ne_zero hw_1
      have hne_z2 : C.φAff w ^ 2 ≠ 0 := pow_ne_zero 2 hφw_ne
      have hne_q : C.qStar.coeff affineChart (C.φAff w) ≠ 0 :=
        right_ne_zero_of_mul (h2.symm ▸ hne_F)
      dsimp only [g]
      rw [← h1, ← h2]; field_simp [hne_q, hne_z2]
    have hder_comp : deriv (fun t ↦ C.φAff (Γ n t)) u =
        deriv C.φAff w * (deriv (Ψ n) w)⁻¹ := by
      have hc :=
        (C.differentiableOn_φAff.differentiableAt (isOpen_ball.mem_nhds hw_1)).hasDerivAt.comp
          u (hΓ_hd u hu)
      exact hc.deriv
    have hΨw_eq : Ψ n w = u := hΓ_right u hu
    have hΨw_der : deriv (Ψ n) w = Complex.exp (K n w) * s n w := (hΨhd w hw_R₂).deriv
    have hΨ_der_sq : (deriv (Ψ n) w) ^ 2 = u ^ 2 * g n w / w ^ 2 := by
      rw [hΨw_der, mul_pow, hs_sq w hw_R₃]
      have hu_eq : u = w * Complex.exp (K n w) := hΨw_eq.symm
      rw [hu_eq]; field_simp [hw0]
    rw [hqn_eq, hder_comp, mul_pow, inv_pow, mul_assoc,
      show C.qStar.coeff affineChart (C.φAff w) * (deriv C.φAff w ^ 2 * ((deriv (Ψ n) w) ^ 2)⁻¹) =
        (C.qStar.coeff affineChart (C.φAff w) * deriv C.φAff w ^ 2) / (deriv (Ψ n) w) ^ 2 by ring,
      C.φAff_pullback_sq hw_1 hw0, hΨ_der_sq]
    have hg_ne : g n w ≠ 0 := by rw [← hs_sq w hw_R₃]; exact pow_ne_zero 2 (Complex.exp_ne_zero _)
    field_simp [hw0, hu0, hg_ne]
  have hΦ0 : Φ_n 0 = ((0 : ℂ) : OnePoint ℂ) := by
    rw [hΦ_eq 0 (mem_ball_self hR'0), hΓ0, C.atlasStar.φ_zero]; rfl
  have hcont_Φ : ContinuousAt Φ_n 0 :=
    (hΦ_mdiff.mdifferentiableAt (ball_mem_nhds 0 hR'0)).continuousAt
  have hmem_U : Φ_n ⁻¹' (C.atlas n).U (C.zeroPole n) ∈ 𝓝 (0 : ℂ) :=
    hcont_Φ.preimage_mem_nhds (((C.atlas n).isOpen_mem (C.zeroPole n)).1.mem_nhds
      (hΦ0.symm ▸ ((C.atlas n).isOpen_mem (C.zeroPole n)).2))
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := Metric.mem_nhds_iff.mp hmem_U
  set ρ : ℝ := min ρ₀ R'
  have hρ_pos : 0 < ρ := lt_min hρ₀_pos hR'0
  have hρ_U : ∀ u ∈ ball (0 : ℂ) ρ, Φ_n u ∈ (C.atlas n).U (C.zeroPole n) := fun u hu ↦
    hρ₀_sub (ball_subset_ball (min_le_left _ _) hu)
  let fn : ℂ → ℂ := fun u ↦ (C.atlas n).ψ (C.zeroPole n) (Φ_n u)
  have hfn_diff : DifferentiableOn ℂ fn (ball 0 ρ) := fun u hu ↦ by
    have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) fn u :=
      ((C.atlas n).mdiffAt_ψ (C.zeroPole n) (hρ_U u hu)).comp u
        (hΦ_mdiff.mdifferentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (min_le_right _ _) hu)))
    exact (mdifferentiableAt_iff_differentiableAt.mp hmd).differentiableWithinAt
  have hfn_0 : fn 0 = 0 := by dsimp [fn]; rw [hΦ0]; exact (C.atlas n).ψ_pole (C.zeroPole n)
  have hfn_ne : ∀ u ∈ ball (0 : ℂ) ρ \ {0}, fn u ≠ 0 := fun u ⟨hu, hu0⟩ h0 ↦ by
    have h1 := ((C.atlas n).ψ_eq_zero_iff (C.zeroPole n) (hρ_U u hu)).mp h0
    exact hu0 (hΦ_inj (ball_subset_ball (min_le_right _ _) hu) (mem_ball_self hR'0)
      (h1.trans hΦ0.symm))
  have hfn_ode : ∀ u ∈ ball (0 : ℂ) ρ \ {0}, (deriv fn u) ^ 2 = (fn u / u) ^ 2 := by
    intro u ⟨hu, hu0⟩
    have huR' : u ∈ ball (0 : ℂ) R' := ball_subset_ball (min_le_right _ _) hu
    have hzp : Φ_n u ≠ (C.zeroPole n).1 := fun h ↦
      hu0 (hΦ_inj huR' (mem_ball_self hR'0) (h.trans hΦ0.symm))
    have hder_fn : deriv fn u =
        deriv (fun t : ℂ ↦ (C.atlas n).ψ (C.zeroPole n) (t : OnePoint ℂ)) (C.φAff (Γ n u)) *
          deriv (fun t ↦ C.φAff (Γ n t)) u := by
      have h1 := ((C.atlas n).differentiableAt_ψ_coe (C.zeroPole n) (hρ_U u hu)).hasDerivAt.comp u
        (hΦ_diff.differentiableAt (isOpen_ball.mem_nhds huR')).hasDerivAt
      exact h1.deriv
    have hsq1 := (C.atlas n).deriv_ψ_coe_sq (C.zeroPole n) (hρ_U u hu) hzp
    have hsq2 : (C.q n).coeff affineChart (C.φAff (Γ n u)) *
        (deriv (fun t ↦ C.φAff (Γ n t)) u) ^ 2 = -(((1 : ℂ) / (2 * Real.pi)) ^ 2) / u ^ 2 := by
      rw [← coeff_pullback_coe (hΦ_diff.differentiableAt (isOpen_ball.mem_nhds huR'))]
      exact hΦ_pb u ⟨huR', hu0⟩
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [hder_fn, mul_pow, hsq1]
    calc -(4 * (Real.pi : ℂ) ^ 2) * (C.q n).coeff affineChart (C.φAff (Γ n u)) * (fn u) ^ 2 *
          deriv (fun t ↦ C.φAff (Γ n t)) u ^ 2
        = -(4 * (Real.pi : ℂ) ^ 2) * (fn u) ^ 2 *
            ((C.q n).coeff affineChart (C.φAff (Γ n u)) *
              deriv (fun t ↦ C.φAff (Γ n t)) u ^ 2) := by ring
      _ = -(4 * (Real.pi : ℂ) ^ 2) * (fn u) ^ 2 *
            (-(((1 : ℂ) / (2 * Real.pi)) ^ 2) / u ^ 2) := by rw [hsq2]
      _ = (fn u / u) ^ 2 := by field_simp [hpi, hu0]; ring
  have hball_eq : ball (0 : ℂ) ρ \ {0} = {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < ρ} := by
    ext w
    simp only [Set.mem_sdiff, Metric.mem_ball, dist_zero_right, mem_singleton_iff, mem_ofPred_eq,
      norm_pos_iff]
    tauto
  have hpre : IsPreconnected (ball (0 : ℂ) ρ \ {0}) := by
    rw [hball_eq]; exact isPreconnected_annulus le_rfl hρ_pos
  obtain ⟨a, ha0, hcase⟩ := eq_mul_or_div_of_deriv_sq_eq (isOpen_ball.sdiff isClosed_singleton) hpre
    (by simp) (hfn_diff.mono sdiff_subset) hfn_ne hfn_ode
  have hfn_mul : ∀ u ∈ ball (0 : ℂ) ρ, fn u = a * u := by
    rcases hcase with hmul | hdiv
    · intro u hu
      by_cases hu0 : u = 0
      · subst hu0; simp [hfn_0]
      · exact hmul u ⟨hu, hu0⟩
    · exfalso
      have hcont_ufn : ContinuousAt (fun u : ℂ ↦ u * fn u) 0 :=
        continuousAt_id.mul (hfn_diff.differentiableAt (ball_mem_nhds 0 hρ_pos)).continuousAt
      have ht1 : Tendsto (fun u : ℂ ↦ u * fn u) (𝓝[≠] 0) (𝓝 (0 * fn 0)) :=
        hcont_ufn.tendsto.mono_left nhdsWithin_le_nhds
      have ht2 : Tendsto (fun u : ℂ ↦ u * fn u) (𝓝[≠] 0) (𝓝 a) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds 0 hρ_pos), self_mem_nhdsWithin]
          with u hu hu0
        rw [hdiv u ⟨hu, hu0⟩, mul_div_cancel₀ _ hu0]
      have ha_zero : a = 0 := by simpa using tendsto_nhds_unique ht2 ht1
      exact ha0 ha_zero
  have ha_eq : a = C.cSeq n := by
    have hd_fn : deriv fn 0 = a := by
      have hev : fn =ᶠ[𝓝 (0 : ℂ)] fun u ↦ a * u :=
        Filter.eventually_of_mem (ball_mem_nhds 0 hρ_pos) hfn_mul
      rw [hev.deriv_eq]; simp
    have hcomp_ev : fn =ᶠ[𝓝 (0 : ℂ)]
        (fun w ↦ (C.atlas n).ψ (C.zeroPole n) (C.atlasStar.φ C.zeroPoleStar w)) ∘ Γ n := by
      filter_upwards [ball_mem_nhds 0 hρ_pos] with u hu
      dsimp only [fn, Function.comp_apply]
      rw [hΦ_eq u (ball_subset_ball (min_le_right _ _) hu)]
    have hmd_psi : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (fun w ↦ (C.atlas n).ψ (C.zeroPole n) (C.atlasStar.φ C.zeroPoleStar w)) 0 :=
      ((C.atlas n).mdiffAt_ψ (C.zeroPole n)
        (by rw [C.atlasStar.φ_zero]; exact ((C.atlas n).isOpen_mem (C.zeroPole n)).2)).comp 0
        (C.atlasStar.mdiffAt_φ C.zeroPoleStar (mem_ball_self one_pos))
    have hd_psi : HasDerivAt
        (fun w ↦ (C.atlas n).ψ (C.zeroPole n) (C.atlasStar.φ C.zeroPoleStar w))
        (deriv (fun w ↦ (C.atlas n).ψ (C.zeroPole n) (C.atlasStar.φ C.zeroPoleStar w)) (Γ n 0))
        (Γ n 0) := by
      rw [hΓ0]
      exact (mdifferentiableAt_iff_differentiableAt.mp hmd_psi).hasDerivAt
    have hd_Γ0 : HasDerivAt (Γ n) 1 0 := by
      have h1 := hΓ_hd 0 (mem_ball_self hR'0)
      have hΨ0' : deriv (Ψ n) 0 = 1 := by
        rw [(hΨhd 0 (mem_ball_self hR₂_pos)).deriv, hK0, Complex.exp_zero, hs0 n, mul_one]
      simpa [hΓ0, hΨ0'] using h1
    have hchain := (hd_psi.comp 0 hd_Γ0).deriv
    rw [← hcomp_ev.deriv_eq, hd_fn, hΓ0, mul_one] at hchain
    exact hchain
  have hc_ne : C.cSeq n ≠ 0 := ha_eq ▸ ha0
  have hc_pos : 0 < ‖C.cSeq n‖ := norm_pos_iff.mpr hc_ne
  set R₀ : ℝ := ‖C.cSeq n‖ * R'
  have hR₀_pos : 0 < R₀ := mul_pos hc_pos hR'0
  let φ₀ : ℂ → OnePoint ℂ := fun t ↦ Φ_n ((C.cSeq n)⁻¹ * t)
  have hscale_maps : ∀ t ∈ ball (0 : ℂ) R₀, (C.cSeq n)⁻¹ * t ∈ ball (0 : ℂ) R' := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right] at ht ⊢
    rw [norm_mul, norm_inv]
    exact (inv_mul_lt_iff₀ hc_pos).mpr ht
  have hφ₀_diff_aff : DifferentiableOn ℂ (fun t ↦ C.φAff (Γ n ((C.cSeq n)⁻¹ * t))) (ball 0 R₀) :=
    hΦ_diff.comp (differentiableOn_const _ |>.mul differentiableOn_id) hscale_maps
  have hφ₀_mdiff : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ₀ (ball 0 R₀) := fun t ht ↦
    MDifferentiableAt.mdifferentiableWithinAt
      (((OnePoint.contMDiff_coe (𝕜 := ℂ)).mdifferentiable (by simp) _).comp t
        (hφ₀_diff_aff.differentiableAt (isOpen_ball.mem_nhds ht)).mdifferentiableAt)
  have hφ₀_inj : InjOn φ₀ (ball 0 R₀) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have h1 := hΦ_inj (hscale_maps t₁ ht₁) (hscale_maps t₂ ht₂) heq
    exact mul_left_cancel₀ (inv_ne_zero hc_ne) h1
  have hφ₀_pb : ∀ t ∈ ball (0 : ℂ) R₀ \ {0},
      ((C.q n).pullback φ₀).coeff (OpenPartialHomeomorph.refl ℂ) t =
        -(((1 : ℂ) / (2 * Real.pi)) ^ 2) / t ^ 2 := by
    intro t ⟨ht, ht0⟩
    rw [coeff_pullback_coe (hφ₀_diff_aff.differentiableAt (isOpen_ball.mem_nhds ht))]
    let u : ℂ := (C.cSeq n)⁻¹ * t
    have hu : u ∈ ball (0 : ℂ) R' := hscale_maps t ht
    have hu0 : u ≠ 0 := mul_ne_zero (inv_ne_zero hc_ne) ht0
    have hd_comp : deriv (fun s ↦ C.φAff (Γ n ((C.cSeq n)⁻¹ * s))) t =
        deriv (fun s ↦ C.φAff (Γ n s)) u * (C.cSeq n)⁻¹ := by
      have h1 : HasDerivAt (fun s ↦ C.φAff (Γ n ((C.cSeq n)⁻¹ * s)))
          (deriv (fun s ↦ C.φAff (Γ n s)) u * (C.cSeq n)⁻¹) t :=
        (hΦ_diff.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt.comp t
          (((hasDerivAt_id' t).const_mul (C.cSeq n)⁻¹).congr_deriv (mul_one _))
      exact h1.deriv
    have hsq := hΦ_pb u ⟨hu, hu0⟩
    rw [coeff_pullback_coe (hΦ_diff.differentiableAt (isOpen_ball.mem_nhds hu))] at hsq
    rw [hd_comp, mul_pow, ← mul_assoc, hsq]
    have hu_eq : C.cSeq n * u = t := mul_inv_cancel_left₀ hc_ne t
    rw [← hu_eq]; field_simp [hc_ne, hu0]
  set Rmin : ℝ := min R₀ 1
  have hRmin_pos : 0 < Rmin := lt_min hR₀_pos one_pos
  have hφ₀_eq_min : EqOn φ₀ ((C.atlas n).φ (C.zeroPole n)) (ball 0 Rmin) := by
    have haff1 : AnalyticOnNhd ℂ (fun t ↦ C.φAff (Γ n ((C.cSeq n)⁻¹ * t))) (ball 0 Rmin) :=
      (hφ₀_diff_aff.mono (ball_subset_ball (min_le_left _ _))).analyticOnNhd isOpen_ball
    have haff2 : AnalyticOnNhd ℂ (fun t ↦ affineChart ((C.atlas n).φ (C.zeroPole n) t))
        (ball 0 Rmin) := by
      refine DifferentiableOn.analyticOnNhd (fun t ht ↦ ?_) isOpen_ball
      have ht1 : t ∈ ball (0 : ℂ) 1 := ball_subset_ball (min_le_right _ _) ht
      exact ((C.atlas n).differentiableAt_affine_comp_φ (C.zeroPole n) ht1
        (C.coe_affine_φ_n n ht1).symm).1.differentiableWithinAt
    have hev : (fun t ↦ C.φAff (Γ n ((C.cSeq n)⁻¹ * t))) =ᶠ[𝓝 (0 : ℂ)]
        fun t ↦ affineChart ((C.atlas n).φ (C.zeroPole n) t) := by
      set ρ' : ℝ := min (‖C.cSeq n‖ * ρ) Rmin
      have hρ'_pos : 0 < ρ' := lt_min (mul_pos hc_pos hρ_pos) hRmin_pos
      filter_upwards [ball_mem_nhds 0 hρ'_pos] with t ht
      have hu_ρ : (C.cSeq n)⁻¹ * t ∈ ball (0 : ℂ) ρ := by
        rw [Metric.mem_ball, dist_zero_right] at ht ⊢
        rw [norm_mul, norm_inv]
        exact (inv_mul_lt_iff₀ hc_pos).mpr (lt_of_lt_of_le ht (min_le_left _ _))
      have hfn_t : (C.atlas n).ψ (C.zeroPole n) (φ₀ t) = t := by
        change fn ((C.cSeq n)⁻¹ * t) = t
        rw [hfn_mul _ hu_ρ, ha_eq, mul_inv_cancel_left₀ hc_ne]
      have hφ_eq_t : (C.atlas n).φ (C.zeroPole n) t = φ₀ t := calc
        (C.atlas n).φ (C.zeroPole n) t =
            (C.atlas n).φ (C.zeroPole n) ((C.atlas n).ψ (C.zeroPole n) (φ₀ t)) :=
          congrArg _ hfn_t.symm
        _ = φ₀ t := (C.atlas n).rightInvOn (C.zeroPole n) (hρ_U _ hu_ρ)
      rw [hφ_eq_t]
      simp [φ₀, Φ_n]
    have hall := haff1.eqOn_of_preconnected_of_eventuallyEq haff2
      (convex_ball 0 Rmin).isPreconnected (mem_ball_self hRmin_pos) hev
    intro t ht
    have ht1 : t ∈ ball (0 : ℂ) 1 := ball_subset_ball (min_le_right _ _) ht
    have h1 : C.φAff (Γ n ((C.cSeq n)⁻¹ * t)) = affineChart ((C.atlas n).φ (C.zeroPole n) t) :=
      hall ht
    calc φ₀ t = ((C.φAff (Γ n ((C.cSeq n)⁻¹ * t)) : ℂ) : OnePoint ℂ) := rfl
      _ = ((affineChart ((C.atlas n).φ (C.zeroPole n) t) : ℂ) : OnePoint ℂ) :=
        congrArg (fun z : ℂ ↦ (z : OnePoint ℂ)) h1
      _ = (C.atlas n).φ (C.zeroPole n) t := C.coe_affine_φ_n n ht1
  have hR₀_le : R₀ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hRmin_eq : Rmin = 1 := min_eq_right hgt.le
    exact not_holomorphic_extension_past_unitDisk (C.cardPoles n) (C.isStrebel n) (C.atlas n)
      (C.zeroPole n) hgt hφ₀_mdiff hφ₀_inj (hRmin_eq ▸ hφ₀_eq_min) hφ₀_pb
  refine ⟨hΨd, hc_ne, hR₀_le, hΓ_maps, hΓ_right, hΓ_left, fun u hu ↦ ?_⟩
  have hcu_min : C.cSeq n * u ∈ ball (0 : ℂ) Rmin := by
    rw [show Rmin = R₀ from min_eq_left hR₀_le, Metric.mem_ball, dist_zero_right, norm_mul]
    rw [Metric.mem_ball, dist_zero_right] at hu
    exact mul_lt_mul_of_pos_left hu hc_pos
  have h1 := hφ₀_eq_min hcu_min
  have h2 : φ₀ (C.cSeq n * u) = C.atlasStar.φ C.zeroPoleStar (Γ n u) := by
    dsimp only [φ₀]
    rw [inv_mul_cancel_left₀ hc_ne]
    exact hΦ_eq u hu
  exact h2.symm.trans h1

/-- Every compact subdisk `closedBall 0 R₁` (`R₁ < 1`) of the limit ring chart eventually lies
inside the perturbed ring domain `(C.atlas n).U (C.zeroPole n)`. -/
theorem eventually_closedBall_subset_U (C : PoleConvergence) {R₁ : ℝ} (hR₁0 : 0 < R₁)
    (hR₁1 : R₁ < 1) :
    ∀ᶠ n in atTop, ∀ w ∈ closedBall (0 : ℂ) R₁,
      C.atlasStar.φ C.zeroPoleStar w ∈ (C.atlas n).U (C.zeroPole n) := by
  set R' : ℝ := (R₁ + 1) / 2 with hR'_def
  set R'' : ℝ := (R' + 1) / 2 with hR''_def
  obtain ⟨Ψ, Γ, hΨ_unif, hev⟩ := C.perturbed_ringChart_exists (R' := R') (R'' := R'')
    (by linarith) (by linarith) (by linarith)
  have hΨ_in : ∀ᶠ n in atTop, ∀ w ∈ closedBall (0 : ℂ) R₁, Ψ n w ∈ ball (0 : ℂ) R' := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hΨ_unif (R' - R₁) (by linarith)] with n hn w hw
    have hw'' : w ∈ closedBall (0 : ℂ) R'' := closedBall_subset_closedBall (by linarith) hw
    have hd : ‖Ψ n w - w‖ < R' - R₁ := by simpa [dist_eq_norm, norm_sub_rev] using hn w hw''
    have hwn : ‖w‖ ≤ R₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖Ψ n w‖ = ‖(Ψ n w - w) + w‖ := by ring_nf
      _ ≤ ‖Ψ n w - w‖ + ‖w‖ := norm_add_le _ _
      _ < R' := by linarith
  filter_upwards [hev, hΨ_in] with n ⟨_, _, hle, _, _, hΓ_left, hφ_eq⟩ hΨw w hw
  have hΨ_b : Ψ n w ∈ ball (0 : ℂ) R' := hΨw w hw
  have hw'' : w ∈ closedBall (0 : ℂ) R'' := closedBall_subset_closedBall (by linarith) hw
  have hΓ_w : Γ n (Ψ n w) = w := hΓ_left w hw'' hΨ_b
  have hφ := hφ_eq (Ψ n w) hΨ_b
  rw [hΓ_w] at hφ
  rw [hφ]
  refine (C.atlas n).mapsTo_φ (C.zeroPole n) ?_
  rw [Metric.mem_ball, dist_zero_right, norm_mul]
  rw [Metric.mem_ball, dist_zero_right] at hΨ_b
  have hc_nn : 0 ≤ ‖C.cSeq n‖ := norm_nonneg _
  by_cases hc0 : ‖C.cSeq n‖ = 0
  · rw [hc0, zero_mul]; exact one_pos
  · exact (mul_lt_mul_of_pos_left hΨ_b (lt_of_le_of_ne hc_nn (Ne.symm hc0))).trans_le hle

/-! ### 3. Relative Scale Convergence, Density Convergence, and Boundary Bound -/

private lemma eventually_norm_cSeq_le (C : PoleConvergence) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ‖C.cSeq n‖ ≤ 1 + ε := by
  set R' : ℝ := 1 / (1 + ε) with hR'_def
  have hR'0 : 0 < R' := by positivity
  have hR'1 : R' < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  set R'' : ℝ := (R' + 1) / 2 with hR''_def
  obtain ⟨_, _, _, hev⟩ := C.perturbed_ringChart_exists (R' := R') (R'' := R'')
    hR'0 (by linarith) (by linarith)
  filter_upwards [hev] with n ⟨_, _, hle, _⟩
  have h1 : ‖C.cSeq n‖ * (1 / (1 + ε)) ≤ 1 := hle
  rwa [mul_one_div, div_le_one (by linarith)] at h1

/-- If the perturbed ring-domain images remain inside a fixed compact subset `K ⊆ C.dom`, then the
relative chart scale satisfies `‖C.cSeq n‖ → 1`. -/
theorem tendsto_norm_cSeq_one (C : PoleConvergence)
    (hcompact : ∃ K : Set ℂ, IsCompact K ∧ K ⊆ C.dom ∧
      ∀ᶠ n in atTop, ∀ w ∈ ball (0 : ℂ) 1, affineChart ((C.atlas n).φ (C.zeroPole n) w) ∈ K) :
    Tendsto (fun n ↦ ‖C.cSeq n‖) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hupper := C.eventually_norm_cSeq_le (by linarith : (0 : ℝ) < ε / 2)
  suffices hlower : ∀ᶠ n in atTop, 1 - ε < ‖C.cSeq n‖ by
    refine Filter.eventually_atTop.mp ?_
    filter_upwards [hupper, hlower] with n hu hl
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  by_contra hnot
  have hfreq : ∃ᶠ n in atTop, ‖C.cSeq n‖ ≤ 1 - ε :=
    (Filter.not_eventually.mp hnot).mono fun _ h ↦ not_lt.mp h
  set c₀ : ℝ := max (1 - ε) (1 / 2)
  have hc₀_lt : c₀ < 1 := max_lt (by linarith) (by norm_num)
  obtain ⟨K, hK_comp, hK_sub, hK_ev⟩ := hcompact
  obtain ⟨Ψ, Γ, hΨ_unif, hpert_ev⟩ := C.perturbed_ringChart_exists
    (R' := 1 / 2) (R'' := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hΨ_in : ∀ᶠ n in atTop, ∀ w ∈ closedBall (0 : ℂ) (1 / 4), Ψ n w ∈ ball (0 : ℂ) (1 / 2) := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hΨ_unif (1 / 4) (by norm_num)] with n hn w hw
    have hw'' : w ∈ closedBall (0 : ℂ) (3 / 4) := closedBall_subset_closedBall (by norm_num) hw
    have hd : ‖Ψ n w - w‖ < 1 / 4 := by simpa [dist_eq_norm, norm_sub_rev] using hn w hw''
    have hwn : ‖w‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖Ψ n w‖ = ‖(Ψ n w - w) + w‖ := by ring_nf
      _ ≤ ‖Ψ n w - w‖ + ‖w‖ := norm_add_le _ _
      _ < 1 / 2 := by linarith
  obtain ⟨V, _, hK_V, hFn_ev⟩ := C.diffFactor K hK_comp hK_sub
  have hFn_unif : TendstoUniformlyOn C.factor C.factorStar atTop K := C.unifFactor K hK_comp hK_sub
  have hgood : ∀ᶠ n in atTop,
      (∀ w ∈ ball (0 : ℂ) 1, affineChart ((C.atlas n).φ (C.zeroPole n) w) ∈ K) ∧
      C.cSeq n ≠ 0 ∧
      (∀ w ∈ closedBall (0 : ℂ) (1 / 4),
        C.φAff w = affineChart ((C.atlas n).φ (C.zeroPole n) (C.cSeq n * Ψ n w))) ∧
      (∀ z ∈ V, z ≠ 0 → (z : OnePoint ℂ) ∉ C.poles n) := by
    filter_upwards [hK_ev, hpert_ev, hΨ_in, hFn_ev] with n hKn ⟨_, hc_ne, _, _, _, hΓ_left, hφ_eq⟩
      hΨw ⟨_, hVn⟩
    refine ⟨hKn, hc_ne, fun w hw ↦ ?_, hVn⟩
    have hw'' : w ∈ closedBall (0 : ℂ) (3 / 4) := closedBall_subset_closedBall (by norm_num) hw
    have h1 := hφ_eq (Ψ n w) (hΨw w hw)
    rw [hΓ_left w hw'' (hΨw w hw)] at h1
    exact congrArg affineChart h1
  have hfreq_all : ∃ᶠ n in atTop, ‖C.cSeq n‖ ≤ c₀ ∧
      (∀ w ∈ ball (0 : ℂ) 1, affineChart ((C.atlas n).φ (C.zeroPole n) w) ∈ K) ∧
      C.cSeq n ≠ 0 ∧
      (∀ w ∈ closedBall (0 : ℂ) (1 / 4),
        C.φAff w = affineChart ((C.atlas n).φ (C.zeroPole n) (C.cSeq n * Ψ n w))) ∧
      (∀ z ∈ V, z ≠ 0 → (z : OnePoint ℂ) ∉ C.poles n) :=
    (hfreq.and_eventually hgood).mono fun _ ⟨h1, h2⟩ ↦ ⟨h1.trans (le_max_left _ _), h2⟩
  obtain ⟨α, hα_mono, hα_prop⟩ := Filter.extraction_of_frequently_atTop hfreq_all
  obtain ⟨M, hM⟩ := hK_comp.isBounded.subset_closedBall (0 : ℂ)
  let h : ℕ → ℂ → ℂ := fun k w ↦ affineChart ((C.atlas (α k)).φ (C.zeroPole (α k)) w)
  have hh_diff : ∀ k, DifferentiableOn ℂ (h k) (ball 0 1) := fun k _ hw ↦
    ((C.atlas (α k)).differentiableAt_affine_comp_φ (C.zeroPole (α k)) hw
      (C.coe_affine_φ_n (α k) hw).symm).1.differentiableWithinAt
  have hh_inj : ∀ k, InjOn (h k) (ball 0 1) := fun k w₁ hw₁ w₂ hw₂ heq ↦ by
    apply (C.atlas (α k)).φ_injOn (C.zeroPole (α k)) hw₁ hw₂
    rw [← C.coe_affine_φ_n (α k) hw₁, ← C.coe_affine_φ_n (α k) hw₂]
    exact congrArg (fun z : ℂ ↦ (z : OnePoint ℂ)) heq
  have hh_bd : ∀ k, ∀ w ∈ ball (0 : ℂ) 1, ‖h k w‖ ≤ M := fun k w hw ↦ by
    have hmem : h k w ∈ closedBall (0 : ℂ) M := hM ((hα_prop k).2.1 w hw)
    simpa [Metric.mem_closedBall, dist_zero_right] using hmem
  obtain ⟨β, hStar, hβ_mono, hStar_diff, htend_β⟩ := montel_ball_zero hh_diff hh_bd
  have hc_mem : ∀ k, C.cSeq (α (β k)) ∈ closedBall (0 : ℂ) c₀ := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; exact (hα_prop (β k)).1
  obtain ⟨cStar, hcStar_cb, σ, hσ_mono, hcStar_lim⟩ :=
    (isCompact_closedBall (0 : ℂ) c₀).tendsto_subseq hc_mem
  let τ : ℕ → ℕ := fun k ↦ α (β (σ k))
  have hτ_mono : StrictMono τ := hα_mono.comp (hβ_mono.comp hσ_mono)
  let H : ℕ → ℂ → ℂ := fun k ↦ h (β (σ k))
  have hH_diff : ∀ k, DifferentiableOn ℂ (H k) (ball 0 1) := fun k ↦ hh_diff (β (σ k))
  have hH_inj : ∀ k, InjOn (H k) (ball 0 1) := fun k ↦ hh_inj (β (σ k))
  have hH_tend : TendstoLocallyUniformlyOn H hStar atTop (ball 0 1) := fun u hu x hx ↦
    let ⟨t, ht, h⟩ := htend_β u hu x hx
    ⟨t, ht, hσ_mono.tendsto_atTop.eventually h⟩
  have hH_der_tend : TendstoLocallyUniformlyOn (fun k ↦ deriv (H k)) (deriv hStar) atTop
      (ball 0 1) := hH_tend.deriv (Eventually.of_forall hH_diff) isOpen_ball
  have hH_0 : ∀ k, H k 0 = 0 := fun k ↦ by
    dsimp only [H, h]
    rw [(C.atlas (τ k)).φ_zero]
    simp
  have hStar_0 : hStar 0 = 0 := by
    have ht := hH_tend.tendsto_at (mem_ball_self one_pos)
    exact tendsto_nhds_unique ht (by simp [hH_0])
  have hStar_K : ∀ w ∈ ball (0 : ℂ) 1, hStar w ∈ K := fun w hw ↦
    hK_comp.isClosed.mem_of_tendsto (hH_tend.tendsto_at hw)
      (Eventually.of_forall fun k ↦ (hα_prop (β (σ k))).2.1 w hw)
  have hmul_0 : ∀ k, C.cSeq (τ k) * deriv (H k) 0 = deriv C.φAff 0 := by
    intro k
    have hψ_at0 : DifferentiableAt ℂ
        (fun z : ℂ ↦ (C.atlas (τ k)).ψ (C.zeroPole (τ k)) (z : OnePoint ℂ)) 0 :=
      (C.atlas (τ k)).differentiableAt_ψ_coe (C.zeroPole (τ k))
        ((C.atlas (τ k)).isOpen_mem (C.zeroPole (τ k))).2
    have hφ_at0 : DifferentiableAt ℂ C.φAff 0 :=
      C.differentiableOn_φAff.differentiableAt (ball_mem_nhds 0 one_pos)
    have hev_c :
        (fun w ↦ (C.atlas (τ k)).ψ (C.zeroPole (τ k)) (C.atlasStar.φ C.zeroPoleStar w)) =ᶠ[𝓝 0]
        (fun z : ℂ ↦ (C.atlas (τ k)).ψ (C.zeroPole (τ k)) (z : OnePoint ℂ)) ∘ C.φAff := by
      filter_upwards [ball_mem_nhds 0 one_pos] with w hw
      simp [C.coe_φAff hw]
    have hc_chain : C.cSeq (τ k) =
        deriv (fun z : ℂ ↦ (C.atlas (τ k)).ψ (C.zeroPole (τ k)) (z : OnePoint ℂ)) 0 *
          deriv C.φAff 0 := by
      rw [cSeq, hev_c.deriv_eq]
      have hψ_at : HasDerivAt
          (fun z : ℂ ↦ (C.atlas (τ k)).ψ (C.zeroPole (τ k)) (z : OnePoint ℂ))
          (deriv (fun z : ℂ ↦ (C.atlas (τ k)).ψ (C.zeroPole (τ k)) (z : OnePoint ℂ)) (C.φAff 0))
          (C.φAff 0) := by
        rw [C.φAff_zero]; exact hψ_at0.hasDerivAt
      have := (hψ_at.comp 0 hφ_at0.hasDerivAt).deriv
      simpa [C.φAff_zero] using this
    have hinv_0 : deriv (fun z : ℂ ↦ (C.atlas (τ k)).ψ (C.zeroPole (τ k)) (z : OnePoint ℂ)) 0 *
        deriv (H k) 0 = 1 := by
      have h1 := ((C.atlas (τ k)).differentiableAt_affine_comp_φ (C.zeroPole (τ k))
        (mem_ball_self one_pos) (C.coe_affine_φ_n (τ k) (mem_ball_self one_pos)).symm).2
      have hH0_eq : affineChart ((C.atlas (τ k)).φ (C.zeroPole (τ k)) 0) = 0 := hH_0 k
      rw [hH0_eq] at h1
      exact h1
    rw [hc_chain, mul_right_comm, hinv_0, one_mul]
  have hmul_lim : cStar * deriv hStar 0 = deriv C.φAff 0 := by
    have ht := hcStar_lim.mul (hH_der_tend.tendsto_at (mem_ball_self one_pos))
    have ht2 : Tendsto (fun k ↦ C.cSeq (τ k) * deriv (H k) 0) atTop (𝓝 (deriv C.φAff 0)) := by
      simp only [hmul_0]; exact tendsto_const_nhds
    exact tendsto_nhds_unique ht ht2
  have hder_φAff_ne : deriv C.φAff 0 ≠ 0 := by
    have h1 := (C.atlasStar.differentiableAt_affine_comp_φ C.zeroPoleStar
      (mem_ball_self one_pos) (C.coe_φAff (mem_ball_self one_pos)).symm).2
    exact right_ne_zero_of_mul (h1.symm ▸ one_ne_zero)
  have hcStar_ne : cStar ≠ 0 := left_ne_zero_of_mul (hmul_lim.symm ▸ hder_φAff_ne)
  have hder_hStar_ne : deriv hStar 0 ≠ 0 := right_ne_zero_of_mul (hmul_lim.symm ▸ hder_φAff_ne)
  have hnc : ¬ ∀ w ∈ ball (0 : ℂ) 1, hStar w = hStar 0 := by
    intro hconst
    have hev : hStar =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ hStar 0 :=
      Filter.eventually_of_mem (ball_mem_nhds 0 one_pos) hconst
    rw [hev.deriv_eq, deriv_const] at hder_hStar_ne
    exact hder_hStar_ne rfl
  have hStar_inj : InjOn hStar (ball 0 1) := hurwitz_injOn_ball hH_diff hH_inj hH_tend hnc
  have hStar_pb : ∀ w ∈ ball (0 : ℂ) 1 \ {0},
      C.qStar.coeff affineChart (hStar w) * (deriv hStar w) ^ 2 =
        -(((1 : ℂ) / (2 * Real.pi)) ^ 2) / w ^ 2 := by
    intro w ⟨hw, hw0⟩
    have hEq_k : ∀ k, C.factor (τ k) (H k w) * (deriv (H k) w) ^ 2 =
        -(((1 : ℂ) / (2 * Real.pi)) ^ 2) * (H k w) ^ 2 / w ^ 2 := by
      intro k
      have hHkw_ne : H k w ≠ 0 := fun h0 ↦
        hw0 (hH_inj k hw (mem_ball_self one_pos) (h0.trans (hH_0 k).symm))
      have hHkw_notP : ((H k w : ℂ) : OnePoint ℂ) ∉ C.poles (τ k) :=
        (hα_prop (β (σ k))).2.2.2.2 (H k w) (hK_V ((hα_prop (β (σ k))).2.1 w hw)) hHkw_ne
      have hfac := C.factorEq (τ k) (H k w) hHkw_notP
      have hpb_k : (C.q (τ k)).coeff affineChart (H k w) * (deriv (H k) w) ^ 2 =
          -(((1 : ℂ) / (2 * Real.pi)) ^ 2) / w ^ 2 := by
        have h1 := (C.atlas (τ k)).pullback_coeff (C.zeroPole (τ k)) w ⟨hw, hw0⟩
        have h2 := (C.q (τ k)).coeff_pullback (φ := (C.atlas (τ k)).φ (C.zeroPole (τ k))) (x := w)
          (e := chartAt ℂ w) (d := affineChart)
          (chart_mem_maximalAtlas w) affineChart_mem_maxAtlas (mem_chart_source ℂ w)
          (by rw [OnePoint.affineChart_source]; exact C.φ_n_ne_infty (τ k) hw)
          ((C.atlas (τ k)).mdiffAt_φ (C.zeroPole (τ k)) hw)
        simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
          OpenPartialHomeomorph.refl_symm, id_eq, comp_id] at h2
        exact h2.symm.trans h1
      rw [← hfac]
      calc H k w ^ 2 * (C.q (τ k)).coeff affineChart (H k w) * deriv (H k) w ^ 2
          = H k w ^ 2 * ((C.q (τ k)).coeff affineChart (H k w) * deriv (H k) w ^ 2) := by ring
        _ = H k w ^ 2 * (-(((1 : ℂ) / (2 * Real.pi)) ^ 2) / w ^ 2) := by rw [hpb_k]
        _ = -(((1 : ℂ) / (2 * Real.pi)) ^ 2) * H k w ^ 2 / w ^ 2 := by ring
    have hF_lim : Tendsto (fun k ↦ C.factor (τ k) (H k w)) atTop (𝓝 (C.factorStar (hStar w))) := by
      have hunif_τ : TendstoUniformlyOn (fun k ↦ C.factor (τ k)) C.factorStar atTop K :=
        Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
          hτ_mono.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp hFn_unif ε hε)
      have hcont_F : ContinuousAt C.factorStar (hStar w) :=
        C.diffFactorStar.continuousOn.continuousAt (C.isOpenDom.mem_nhds (hK_sub (hStar_K w hw)))
      rw [Metric.tendsto_atTop]
      intro δ hδ
      have h1 := Metric.tendstoUniformlyOn_iff.mp hunif_τ (δ / 2) (by positivity)
      have h2 := Metric.tendsto_atTop.mp (hcont_F.tendsto.comp (hH_tend.tendsto_at hw))
        (δ / 2) (by positivity)
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp h1
      obtain ⟨N₂, hN₂⟩ := h2
      refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
      have ha := hN₁ k (le_trans (le_max_left _ _) hk) (H k w) ((hα_prop (β (σ k))).2.1 w hw)
      have hb := hN₂ k (le_trans (le_max_right _ _) hk)
      rw [dist_eq_norm, norm_sub_rev] at ha
      rw [dist_eq_norm] at hb ⊢
      calc ‖C.factor (τ k) (H k w) - C.factorStar (hStar w)‖
          = ‖(C.factor (τ k) (H k w) - C.factorStar (H k w)) +
              (C.factorStar (H k w) - C.factorStar (hStar w))‖ := by ring_nf
        _ ≤ ‖C.factor (τ k) (H k w) - C.factorStar (H k w)‖ +
              ‖C.factorStar (H k w) - C.factorStar (hStar w)‖ := norm_add_le _ _
        _ < δ / 2 + δ / 2 := add_lt_add ha hb
        _ = δ := by ring
    have hLHS : Tendsto (fun k ↦ C.factor (τ k) (H k w) * (deriv (H k) w) ^ 2) atTop
        (𝓝 (C.factorStar (hStar w) * (deriv hStar w) ^ 2)) :=
      hF_lim.mul ((hH_der_tend.tendsto_at hw).pow 2)
    have hRHS : Tendsto (fun k ↦ -(((1 : ℂ) / (2 * Real.pi)) ^ 2) * (H k w) ^ 2 / w ^ 2) atTop
        (𝓝 (-(((1 : ℂ) / (2 * Real.pi)) ^ 2) * (hStar w) ^ 2 / w ^ 2)) :=
      (tendsto_const_nhds.mul ((hH_tend.tendsto_at hw).pow 2)).div_const (w ^ 2)
    have hlim_eq : C.factorStar (hStar w) * (deriv hStar w) ^ 2 =
        -(((1 : ℂ) / (2 * Real.pi)) ^ 2) * (hStar w) ^ 2 / w ^ 2 :=
      tendsto_nhds_unique hLHS (by simpa [hEq_k] using hRHS)
    have hStar_ne : hStar w ≠ 0 := fun h0 ↦
      hw0 (hStar_inj hw (mem_ball_self one_pos) (h0.trans hStar_0.symm))
    have hStar_notP : ((hStar w : ℂ) : OnePoint ℂ) ∉ C.polesStar :=
      C.domAvoid (hStar w) (hK_sub (hStar_K w hw)) hStar_ne
    rw [← C.factorStarEq (hStar w) hStar_notP] at hlim_eq
    have hsq_ne : hStar w ^ 2 ≠ 0 := pow_ne_zero 2 hStar_ne
    apply mul_left_cancel₀ hsq_ne
    calc hStar w ^ 2 * (C.qStar.coeff affineChart (hStar w) * deriv hStar w ^ 2)
        = hStar w ^ 2 * C.qStar.coeff affineChart (hStar w) * deriv hStar w ^ 2 := by ring
      _ = -(((1 : ℂ) / (2 * Real.pi)) ^ 2) * hStar w ^ 2 / w ^ 2 := hlim_eq
      _ = hStar w ^ 2 * (-(((1 : ℂ) / (2 * Real.pi)) ^ 2) / w ^ 2) := by ring
  have hcStar_norm_pos : 0 < ‖cStar‖ := norm_pos_iff.mpr hcStar_ne
  have hcStar_norm_lt : ‖cStar‖ < 1 := by
    have : ‖cStar‖ ≤ c₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hcStar_cb
    linarith
  set R : ℝ := 1 / ‖cStar‖
  have hR_gt : 1 < R := (one_lt_div hcStar_norm_pos).mpr hcStar_norm_lt
  have hmul_maps : ∀ w ∈ ball (0 : ℂ) R, cStar * w ∈ ball (0 : ℂ) 1 := fun w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw ⊢
    rw [norm_mul]
    calc ‖cStar‖ * ‖w‖ < ‖cStar‖ * R := mul_lt_mul_of_pos_left hw hcStar_norm_pos
      _ = 1 := mul_one_div_cancel hcStar_norm_pos.ne'
  let φ₀ : ℂ → OnePoint ℂ := fun w ↦ ((hStar (cStar * w) : ℂ) : OnePoint ℂ)
  have hφ₀_aff_diff : DifferentiableOn ℂ (fun w ↦ hStar (cStar * w)) (ball 0 R) :=
    hStar_diff.comp (differentiableOn_const cStar |>.mul differentiableOn_id) hmul_maps
  have hφ₀_mdiff : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ₀ (ball 0 R) := fun w hw ↦
    MDifferentiableAt.mdifferentiableWithinAt
      (((OnePoint.contMDiff_coe (𝕜 := ℂ)).mdifferentiable (by simp) _).comp w
        (hφ₀_aff_diff.differentiableAt (isOpen_ball.mem_nhds hw)).mdifferentiableAt)
  have hφ₀_inj : InjOn φ₀ (ball 0 R) := fun w₁ hw₁ w₂ hw₂ heq ↦
    mul_left_cancel₀ hcStar_ne
      (hStar_inj (hmul_maps w₁ hw₁) (hmul_maps w₂ hw₂) (OnePoint.coe_injective heq))
  have hφ₀_pb : ∀ w ∈ ball (0 : ℂ) R \ {0},
      (C.qStar.pullback φ₀).coeff (OpenPartialHomeomorph.refl ℂ) w =
        -(((1 : ℂ) / (2 * Real.pi)) ^ 2) / w ^ 2 := by
    intro w ⟨hw, hw0⟩
    rw [coeff_pullback_coe (hφ₀_aff_diff.differentiableAt (isOpen_ball.mem_nhds hw))]
    have hcw : cStar * w ∈ ball (0 : ℂ) 1 := hmul_maps w hw
    have hcw0 : cStar * w ≠ 0 := mul_ne_zero hcStar_ne hw0
    have hd_comp : deriv (fun t ↦ hStar (cStar * t)) w = deriv hStar (cStar * w) * cStar := by
      have h1 : HasDerivAt (fun t ↦ hStar (cStar * t)) (deriv hStar (cStar * w) * cStar) w :=
        (hStar_diff.differentiableAt (isOpen_ball.mem_nhds hcw)).hasDerivAt.comp w
          (((hasDerivAt_id' w).const_mul cStar).congr_deriv (mul_one _))
      exact h1.deriv
    rw [hd_comp, mul_pow, ← mul_assoc, hStar_pb (cStar * w) ⟨hcw, hcw0⟩]
    field_simp [hcStar_ne, hw0]
  have hφ₀_eq_small : ∀ w ∈ ball (0 : ℂ) (1 / 4), hStar (cStar * w) = C.φAff w := by
    intro w hw
    have hw_cb : w ∈ closedBall (0 : ℂ) (1 / 4) := ball_subset_closedBall hw
    have hcw : cStar * w ∈ ball (0 : ℂ) 1 := hmul_maps w (ball_subset_ball (by linarith) hw)
    have hΨw_lim : Tendsto (fun k ↦ Ψ (τ k) w) atTop (𝓝 w) := by
      have h1 := hΨ_unif.tendsto_at (closedBall_subset_closedBall (by norm_num) hw_cb)
      exact h1.comp hτ_mono.tendsto_atTop
    have harg_lim : Tendsto (fun k ↦ C.cSeq (τ k) * Ψ (τ k) w) atTop (𝓝 (cStar * w)) :=
      hcStar_lim.mul hΨw_lim
    have hH_arg_lim : Tendsto (fun k ↦ H k (C.cSeq (τ k) * Ψ (τ k) w)) atTop
        (𝓝 (hStar (cStar * w))) := by
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_ball (cStar * w) hcw
      have hcb_sub : closedBall (cStar * w) (r / 2) ⊆ ball (0 : ℂ) 1 :=
        (closedBall_subset_ball (by linarith)).trans hr_sub
      have hunif_loc : TendstoUniformlyOn H hStar atTop (closedBall (cStar * w) (r / 2)) :=
        (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hH_tend _ hcb_sub
          (isCompact_closedBall _ _)
      have hcont_hStar : ContinuousAt hStar (cStar * w) :=
        (hStar_diff.differentiableAt (isOpen_ball.mem_nhds hcw)).continuousAt
      rw [Metric.tendsto_atTop]
      intro δ hδ
      have h1 := Metric.tendstoUniformlyOn_iff.mp hunif_loc (δ / 2) (by positivity)
      have h2 := Metric.tendsto_atTop.mp (hcont_hStar.tendsto.comp harg_lim) (δ / 2) (by positivity)
      have h3 := Metric.tendsto_atTop.mp harg_lim (r / 2) (by positivity)
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp h1
      obtain ⟨N₂, hN₂⟩ := h2
      obtain ⟨N₃, hN₃⟩ := h3
      refine ⟨max (max N₁ N₂) N₃, fun k hk ↦ ?_⟩
      have hk1 : N₁ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
      have hk2 : N₂ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
      have hk3 : N₃ ≤ k := le_trans (le_max_right _ _) hk
      have hmem_cb : C.cSeq (τ k) * Ψ (τ k) w ∈ closedBall (cStar * w) (r / 2) := (hN₃ k hk3).le
      have ha := hN₁ k hk1 _ hmem_cb
      have hb := hN₂ k hk2
      rw [dist_eq_norm, norm_sub_rev] at ha
      rw [dist_eq_norm] at hb ⊢
      calc ‖H k (C.cSeq (τ k) * Ψ (τ k) w) - hStar (cStar * w)‖
          = ‖(H k (C.cSeq (τ k) * Ψ (τ k) w) - hStar (C.cSeq (τ k) * Ψ (τ k) w)) +
              (hStar (C.cSeq (τ k) * Ψ (τ k) w) - hStar (cStar * w))‖ := by ring_nf
        _ ≤ ‖H k (C.cSeq (τ k) * Ψ (τ k) w) - hStar (C.cSeq (τ k) * Ψ (τ k) w)‖ +
              ‖hStar (C.cSeq (τ k) * Ψ (τ k) w) - hStar (cStar * w)‖ := norm_add_le _ _
        _ < δ / 2 + δ / 2 := add_lt_add ha hb
        _ = δ := by ring
    have hconst_lim : Tendsto (fun k ↦ H k (C.cSeq (τ k) * Ψ (τ k) w)) atTop (𝓝 (C.φAff w)) := by
      have heq_k : ∀ k, H k (C.cSeq (τ k) * Ψ (τ k) w) = C.φAff w := fun k ↦
        ((hα_prop (β (σ k))).2.2.2.1 w hw_cb).symm
      simp [heq_k]
    exact tendsto_nhds_unique hH_arg_lim hconst_lim
  have hφ₀_eq : EqOn φ₀ (C.atlasStar.φ C.zeroPoleStar) (ball 0 1) := by
    have han1 : AnalyticOnNhd ℂ (fun w ↦ hStar (cStar * w)) (ball 0 1) :=
      (hφ₀_aff_diff.mono (ball_subset_ball hR_gt.le)).analyticOnNhd isOpen_ball
    have han2 : AnalyticOnNhd ℂ C.φAff (ball 0 1) :=
      C.differentiableOn_φAff.analyticOnNhd isOpen_ball
    have hall := han1.eqOn_of_preconnected_of_eventuallyEq han2 (convex_ball 0 1).isPreconnected
      (mem_ball_self one_pos)
      (Filter.eventually_of_mem (ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 4)) hφ₀_eq_small)
    intro w hw
    have h1 : hStar (cStar * w) = C.φAff w := hall hw
    calc φ₀ w = ((hStar (cStar * w) : ℂ) : OnePoint ℂ) := rfl
      _ = ((C.φAff w : ℂ) : OnePoint ℂ) := congrArg (fun z : ℂ ↦ (z : OnePoint ℂ)) h1
      _ = C.atlasStar.φ C.zeroPoleStar w := C.coe_φAff hw
  exact not_holomorphic_extension_past_unitDisk C.cardPolesStar C.isStrebelStar C.atlasStar
    C.zeroPoleStar hR_gt hφ₀_mdiff hφ₀_inj hφ₀_eq hφ₀_pb

/-- Pointwise convergence of `strebelDensityOf (C.atlas n) (zSeq n)` along any sequence
`zSeq n → z` when `(z : OnePoint ℂ)` lies in the limit ring domain around `0`. -/
theorem tendsto_strebelDensity_of_mem (C : PoleConvergence)
    (hc : Tendsto (fun n ↦ ‖C.cSeq n‖) atTop (𝓝 1))
    {z : ℂ} (hz : (z : OnePoint ℂ) ∈ C.atlasStar.U C.zeroPoleStar)
    {zSeq : ℕ → ℂ} (hzSeq : Tendsto zSeq atTop (𝓝 z)) :
    Tendsto (fun n ↦ strebelDensityOf (C.atlas n) (zSeq n)) atTop
      (𝓝 (strebelDensityOf C.atlasStar z)) := by
  let w₀ : ℂ := C.atlasStar.ψ C.zeroPoleStar (z : OnePoint ℂ)
  have hw₀_ball : w₀ ∈ ball (0 : ℂ) 1 := C.atlasStar.mapsTo_ψ C.zeroPoleStar hz
  have hw₀_norm : ‖w₀‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw₀_ball
  set R₁ : ℝ := (‖w₀‖ + 1) / 2 with hR₁_def
  set R' : ℝ := (R₁ + 1) / 2 with hR'_def
  set R'' : ℝ := (R' + 1) / 2 with hR''_def
  have hR₁_gt : ‖w₀‖ < R₁ := by linarith
  have hR₁_pos : 0 < R₁ := lt_of_le_of_lt (norm_nonneg w₀) hR₁_gt
  obtain ⟨Ψ, Γ, hΨ_unif, hpert_ev⟩ := C.perturbed_ringChart_exists (R' := R') (R'' := R'')
    (by linarith) (by linarith) (by linarith)
  have hΨ_loc : TendstoLocallyUniformlyOn Ψ id atTop (ball 0 R'') :=
    (hΨ_unif.mono ball_subset_closedBall).tendstoLocallyUniformlyOn
  have hΨ_der_loc : TendstoLocallyUniformlyOn (fun n ↦ deriv (Ψ n)) (fun _ ↦ (1 : ℂ)) atTop
      (ball 0 R'') := by
    have hdiff_ev : ∀ᶠ n in atTop, DifferentiableOn ℂ (Ψ n) (ball 0 R'') :=
      hpert_ev.mono fun n hn ↦ hn.1.mono (ball_subset_ball (by linarith))
    have h1 : TendstoLocallyUniformlyOn (fun n ↦ deriv (Ψ n)) (deriv (id : ℂ → ℂ)) atTop
        (ball 0 R'') := hΨ_loc.deriv hdiff_ev isOpen_ball
    rwa [show deriv (id : ℂ → ℂ) = fun _ ↦ 1 from funext fun _ ↦ deriv_id _] at h1
  have hΨ_in : ∀ᶠ n in atTop, ∀ w ∈ closedBall (0 : ℂ) R₁, Ψ n w ∈ ball (0 : ℂ) R' := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hΨ_unif (R' - R₁) (by linarith)] with n hn w hw
    have hw'' : w ∈ closedBall (0 : ℂ) R'' := closedBall_subset_closedBall (by linarith) hw
    have hd : ‖Ψ n w - w‖ < R' - R₁ := by simpa [dist_eq_norm, norm_sub_rev] using hn w hw''
    have hwn : ‖w‖ ≤ R₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖Ψ n w‖ = ‖(Ψ n w - w) + w‖ := by ring_nf
      _ ≤ ‖Ψ n w - w‖ + ‖w‖ := norm_add_le _ _
      _ < R' := by linarith
  let W : Set ℂ := {t : ℂ | (t : OnePoint ℂ) ∈ C.atlasStar.U C.zeroPoleStar ∧
    C.atlasStar.ψ C.zeroPoleStar (t : OnePoint ℂ) ∈ ball (0 : ℂ) R₁}
  have hW_open : IsOpen W := by
    have hU_open : IsOpen {t : ℂ | (t : OnePoint ℂ) ∈ C.atlasStar.U C.zeroPoleStar} :=
      (C.atlasStar.isOpen_mem C.zeroPoleStar).1.preimage OnePoint.continuous_coe
    have hcont_ψ : ContinuousOn (fun t : ℂ ↦ C.atlasStar.ψ C.zeroPoleStar (t : OnePoint ℂ))
        {t : ℂ | (t : OnePoint ℂ) ∈ C.atlasStar.U C.zeroPoleStar} := fun t ht ↦
      (C.atlasStar.differentiableAt_ψ_coe C.zeroPoleStar ht).continuousAt.continuousWithinAt
    exact hcont_ψ.isOpen_inter_preimage hU_open isOpen_ball
  have hz_W : z ∈ W := ⟨hz, by simpa [Metric.mem_ball, dist_zero_right, w₀] using hR₁_gt⟩
  have hzSeq_W : ∀ᶠ n in atTop, zSeq n ∈ W := hzSeq.eventually (hW_open.mem_nhds hz_W)
  let wSeq : ℕ → ℂ := fun n ↦ C.atlasStar.ψ C.zeroPoleStar (zSeq n : OnePoint ℂ)
  have hwSeq_lim : Tendsto wSeq atTop (𝓝 w₀) :=
    (C.atlasStar.differentiableAt_ψ_coe C.zeroPoleStar hz).continuousAt.tendsto.comp hzSeq
  have hΨ_wSeq : Tendsto (fun n ↦ Ψ n (wSeq n)) atTop (𝓝 w₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h1 := Metric.tendstoUniformlyOn_iff.mp hΨ_unif (ε / 2) (by positivity)
    have h2 := Metric.tendsto_atTop.mp hwSeq_lim (ε / 2) (by positivity)
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp h1
    obtain ⟨N₂, hN₂⟩ := h2
    obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp hzSeq_W
    refine ⟨max (max N₁ N₂) N₃, fun n hn ↦ ?_⟩
    have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn3 : N₃ ≤ n := le_trans (le_max_right _ _) hn
    have hw_cb : wSeq n ∈ closedBall (0 : ℂ) R'' :=
      closedBall_subset_closedBall (by linarith) (ball_subset_closedBall (hN₃ n hn3).2)
    have ha := hN₁ n hn1 (wSeq n) hw_cb
    have hb := hN₂ n hn2
    rw [dist_eq_norm, norm_sub_rev] at ha
    rw [dist_eq_norm] at hb ⊢
    calc ‖Ψ n (wSeq n) - w₀‖ = ‖(Ψ n (wSeq n) - wSeq n) + (wSeq n - w₀)‖ := by ring_nf
      _ ≤ ‖Ψ n (wSeq n) - wSeq n‖ + ‖wSeq n - w₀‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add ha hb
      _ = ε := by ring
  have hΨ_der_wSeq : Tendsto (fun n ↦ deriv (Ψ n) (wSeq n)) atTop (𝓝 1) := by
    have hunif_R₁ : TendstoUniformlyOn (fun n ↦ deriv (Ψ n)) (fun _ ↦ (1 : ℂ)) atTop
        (closedBall 0 R₁) :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hΨ_der_loc _
        (closedBall_subset_ball (by linarith)) (isCompact_closedBall 0 R₁)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif_R₁ ε hε)
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hzSeq_W
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have ha := hN₁ n (le_trans (le_max_left _ _) hn) (wSeq n)
      (ball_subset_closedBall (hN₂ n (le_trans (le_max_right _ _) hn)).2)
    simpa [dist_comm] using ha
  have hψ_der_lim : Tendsto
      (fun n ↦ deriv (fun t : ℂ ↦ C.atlasStar.ψ C.zeroPoleStar (t : OnePoint ℂ)) (zSeq n))
      atTop (𝓝 (deriv (fun t : ℂ ↦ C.atlasStar.ψ C.zeroPoleStar (t : OnePoint ℂ)) z)) := by
    have hdiff_W : DifferentiableOn ℂ
        (fun t : ℂ ↦ C.atlasStar.ψ C.zeroPoleStar (t : OnePoint ℂ)) W :=
      fun t ht ↦ (C.atlasStar.differentiableAt_ψ_coe C.zeroPoleStar ht.1).differentiableWithinAt
    have hcont_der : ContinuousAt
        (deriv (fun t : ℂ ↦ C.atlasStar.ψ C.zeroPoleStar (t : OnePoint ℂ))) z :=
      ((hdiff_W.deriv hW_open).differentiableAt (hW_open.mem_nhds hz_W)).continuousAt
    exact hcont_der.tendsto.comp hzSeq
  have hform_ev : ∀ᶠ n in atTop,
      strebelDensityOf (C.atlas n) (zSeq n) =
        (4 / (1 + (‖C.cSeq n‖ * ‖Ψ n (wSeq n)‖) ^ 2) ^ 2) *
          (‖C.cSeq n‖ * ‖deriv (Ψ n) (wSeq n)‖ *
            ‖deriv (fun t : ℂ ↦ C.atlasStar.ψ C.zeroPoleStar (t : OnePoint ℂ)) (zSeq n)‖) ^ 2 := by
    filter_upwards [hpert_ev, hΨ_in, hzSeq_W] with n ⟨hΨd, hc_ne, hle, _, _, hΓ_left, hφ_eq⟩
      hΨw hznW
    have hψ_eq_on_W : ∀ t ∈ W, (t : OnePoint ℂ) ∈ (C.atlas n).U (C.zeroPole n) ∧
        (C.atlas n).ψ (C.zeroPole n) (t : OnePoint ℂ) =
          C.cSeq n * Ψ n (C.atlasStar.ψ C.zeroPoleStar (t : OnePoint ℂ)) := by
      intro t ⟨htU, htw⟩
      have htw_cb : C.atlasStar.ψ C.zeroPoleStar (t : OnePoint ℂ) ∈ closedBall (0 : ℂ) R₁ :=
        ball_subset_closedBall htw
      have hΨt := hΨw _ htw_cb
      have h1 := hφ_eq _ hΨt
      rw [hΓ_left _ (closedBall_subset_closedBall (by linarith) htw_cb) hΨt,
        C.atlasStar.rightInvOn C.zeroPoleStar htU] at h1
      have hcΨ_b :
          C.cSeq n * Ψ n (C.atlasStar.ψ C.zeroPoleStar (t : OnePoint ℂ)) ∈ ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul]
        rw [Metric.mem_ball, dist_zero_right] at hΨt
        exact (mul_lt_mul_of_pos_left hΨt (norm_pos_iff.mpr hc_ne)).trans_le hle
      refine ⟨h1.symm ▸ (C.atlas n).mapsTo_φ (C.zeroPole n) hcΨ_b, ?_⟩
      calc (C.atlas n).ψ (C.zeroPole n) (t : OnePoint ℂ)
          = (C.atlas n).ψ (C.zeroPole n) ((C.atlas n).φ (C.zeroPole n)
              (C.cSeq n * Ψ n (C.atlasStar.ψ C.zeroPoleStar (t : OnePoint ℂ)))) := congrArg _ h1
        _ = C.cSeq n * Ψ n (C.atlasStar.ψ C.zeroPoleStar (t : OnePoint ℂ)) :=
          (C.atlas n).leftInvOn (C.zeroPole n) hcΨ_b
    have hzn_mem : (zSeq n : OnePoint ℂ) ∈ (C.atlas n).U (C.zeroPole n) := (hψ_eq_on_W _ hznW).1
    have hzn_val : (C.atlas n).ψ (C.zeroPole n) (zSeq n : OnePoint ℂ) = C.cSeq n * Ψ n (wSeq n) :=
      (hψ_eq_on_W _ hznW).2
    have hder_eq : deriv (fun t : ℂ ↦ (C.atlas n).ψ (C.zeroPole n) (t : OnePoint ℂ)) (zSeq n) =
        C.cSeq n * deriv (Ψ n) (wSeq n) *
          deriv (fun t : ℂ ↦ C.atlasStar.ψ C.zeroPoleStar (t : OnePoint ℂ)) (zSeq n) := by
      have hev_t : (fun t : ℂ ↦ (C.atlas n).ψ (C.zeroPole n) (t : OnePoint ℂ)) =ᶠ[𝓝 (zSeq n)]
          fun t ↦ C.cSeq n * Ψ n (C.atlasStar.ψ C.zeroPoleStar (t : OnePoint ℂ)) :=
        Filter.eventually_of_mem (hW_open.mem_nhds hznW) fun t ht ↦ (hψ_eq_on_W t ht).2
      rw [hev_t.deriv_eq]
      have hd1 : HasDerivAt (Ψ n) (deriv (Ψ n) (wSeq n)) (wSeq n) :=
        (hΨd.differentiableAt (isOpen_ball.mem_nhds
          (ball_subset_ball (by linarith) hznW.2))).hasDerivAt
      have hd2 : HasDerivAt (fun t : ℂ ↦ C.atlasStar.ψ C.zeroPoleStar (t : OnePoint ℂ))
          (deriv (fun t : ℂ ↦ C.atlasStar.ψ C.zeroPoleStar (t : OnePoint ℂ)) (zSeq n)) (zSeq n) :=
        (C.atlasStar.differentiableAt_ψ_coe C.zeroPoleStar hznW.1).hasDerivAt
      simpa [mul_assoc] using ((hd1.comp (zSeq n) hd2).const_mul (C.cSeq n)).deriv
    rw [strebelDensityOf_of_mem (C.atlas n) hzn_mem, roundSphereDensity_def, hzn_val, hder_eq,
      norm_mul, norm_mul, norm_mul]
  have hlim : Tendsto (fun n ↦
      (4 / (1 + (‖C.cSeq n‖ * ‖Ψ n (wSeq n)‖) ^ 2) ^ 2) *
        (‖C.cSeq n‖ * ‖deriv (Ψ n) (wSeq n)‖ *
          ‖deriv (fun t : ℂ ↦ C.atlasStar.ψ C.zeroPoleStar (t : OnePoint ℂ)) (zSeq n)‖) ^ 2)
      atTop (𝓝 ((4 / (1 + (1 * ‖w₀‖) ^ 2) ^ 2) *
        (1 * ‖(1 : ℂ)‖ *
          ‖deriv (fun t : ℂ ↦ C.atlasStar.ψ C.zeroPoleStar (t : OnePoint ℂ)) z‖) ^ 2)) := by
    have hden_ne : (1 + (1 * ‖w₀‖) ^ 2) ^ 2 ≠ 0 := by positivity
    refine (tendsto_const_nhds.div (((tendsto_const_nhds.add
      ((hc.mul hΨ_wSeq.norm).pow 2)).pow 2)) hden_ne).mul
      (((hc.mul hΨ_der_wSeq.norm).mul hψ_der_lim.norm).pow 2)
  rw [strebelDensityOf_of_mem C.atlasStar hz, roundSphereDensity_def]
  exact hlim.congr' (hform_ev.mono fun _ h ↦ h.symm) |>.trans (by simp [w₀])

/-- If `zSeq n → z` where `(z : OnePoint ℂ)` lies outside the limit ring domain around `0`, then
whenever `(zSeq n : OnePoint ℂ)` enters the `n`-th ring domain around `0`, its radial coordinate
eventually exceeds any prescribed `R₁ < 1`. -/
theorem eventually_norm_ψ_ge_of_notMem (C : PoleConvergence)
    (hc : Tendsto (fun n ↦ ‖C.cSeq n‖) atTop (𝓝 1))
    {z : ℂ} (hz : (z : OnePoint ℂ) ∉ C.atlasStar.U C.zeroPoleStar)
    {zSeq : ℕ → ℂ} (hzSeq : Tendsto zSeq atTop (𝓝 z))
    {R₁ : ℝ} (hR₁0 : 0 < R₁) (hR₁1 : R₁ < 1) :
    ∀ᶠ n in atTop, (zSeq n : OnePoint ℂ) ∈ (C.atlas n).U (C.zeroPole n) →
      R₁ ≤ ‖(C.atlas n).ψ (C.zeroPole n) (zSeq n : OnePoint ℂ)‖ := by
  set R' : ℝ := (R₁ + 1) / 2 with hR'_def
  set R'' : ℝ := (R' + 1) / 2 with hR''_def
  obtain ⟨Ψ, Γ, _, hpert_ev⟩ := C.perturbed_ringChart_exists (R' := R') (R'' := R'')
    (by linarith) (by linarith) (by linarith)
  let K : Set ℂ := C.φAff '' closedBall 0 R''
  have hK_closed : IsClosed K :=
    ((isCompact_closedBall (0 : ℂ) R'').image_of_continuousOn
      (C.differentiableOn_φAff.continuousOn.mono (closedBall_subset_ball (by linarith)))).isClosed
  have hz_notK : z ∉ K := by
    rintro ⟨w, hw, rfl⟩
    have hw1 : w ∈ ball (0 : ℂ) 1 := closedBall_subset_ball (by linarith) hw
    exact hz (C.coe_φAff hw1 ▸ C.atlasStar.mapsTo_φ C.zeroPoleStar hw1)
  have hzSeq_notK : ∀ᶠ n in atTop, zSeq n ∉ K :=
    hzSeq.eventually (hK_closed.isOpen_compl.mem_nhds hz_notK)
  have hc_gt : ∀ᶠ n in atTop, R₁ < ‖C.cSeq n‖ * R' := by
    have ht : Tendsto (fun n ↦ ‖C.cSeq n‖ * R') atTop (𝓝 (1 * R')) :=
      hc.mul tendsto_const_nhds
    exact ht.eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [hpert_ev, hzSeq_notK, hc_gt] with n ⟨_, hc_ne, _, hΓ_maps, _, _, hφ_eq⟩
    hnotK hgt hmem
  by_contra hlt
  push Not at hlt
  let u : ℂ := (C.cSeq n)⁻¹ * (C.atlas n).ψ (C.zeroPole n) (zSeq n : OnePoint ℂ)
  have hu_b : u ∈ ball (0 : ℂ) R' := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_inv]
    exact (inv_mul_lt_iff₀ (norm_pos_iff.mpr hc_ne)).mpr (hlt.trans hgt)
  have h1 := hφ_eq u hu_b
  rw [mul_inv_cancel_left₀ hc_ne, (C.atlas n).rightInvOn (C.zeroPole n) hmem] at h1
  have hΓ_cb : Γ n u ∈ closedBall (0 : ℂ) R'' := ball_subset_closedBall (hΓ_maps hu_b)
  have h2 : zSeq n = C.φAff (Γ n u) :=
    OnePoint.coe_injective (h1.symm.trans (C.coe_φAff (ball_subset_ball (by linarith)
      (hΓ_maps hu_b))).symm)
  exact hnotK ⟨Γ n u, hΓ_cb, h2.symm⟩

end PoleConvergence

end TauCeti.RiemannSurface
