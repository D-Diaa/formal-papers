/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.LiaoSemicontinuity

/-!
# Extended-Real Regularization for Liao's Semicontinuity Theorem

Extended-real (`EReal`) counterparts of `TauCeti.PDE.essInfOnReal`, `TauCeti.PDE.lscReg`, and
`TauCeti.PDE.uscReg` (`essInfOnEReal`, `essSupOnEReal`, `lscRegEReal`, `uscRegEReal`), proving
Liao's semicontinuity theorem (`LowerSemicontinuousOn`, radial convergence
`essInfOnEReal (Metric.ball x r) u → lscRegEReal Ω u x`, pointwise recovery at every Lebesgue
point, and almost-everywhere agreement) unconditionally under only local integrability, local
essential lower boundedness, and Property $(\mathcal{D})$ — without any local upper boundedness
guard (avoiding `Real.sSup Set.univ = 0` totalization at $+\infty$ poles).

## Main declarations

* `PaperLib.PDE.essInfOnEReal`, `PaperLib.PDE.essSupOnEReal`:
  extended-real essential infimum and supremum of `u : E → ℝ` on `S : Set E`, with
  `essInfOnEReal_eq_coe` / `essSupOnEReal_eq_coe` bridges to `essInfOnReal` / `essSupOnReal`.
* `PaperLib.PDE.lscRegEReal`, `PaperLib.PDE.uscRegEReal`: extended-real
  lower and upper semicontinuous regularizations on `Ω`, with `lscRegEReal_eq_coe` /
  `uscRegEReal_eq_coe` bridges.
* `PaperLib.PDE.tendsto_essInfOnEReal_ball_lscRegEReal`,
  `PaperLib.PDE.lowerSemicontinuousOn_lscRegEReal`: unconditional radial convergence
  and lower semicontinuity of `lscRegEReal Ω u` on `Ω` under `LocallyEssBddBelowOn Ω u` alone.
* `PaperLib.PDE.eq_lscRegEReal_on_lebesguePointSet_of_satisfiesPropertyD`,
  `PaperLib.PDE.lscRegEReal_ae_eq_and_lowerSemicontinuousOn_of_satisfiesPropertyD`,
  `PaperLib.PDE.eq_uscRegEReal_on_lebesguePointSet_of_satisfiesPropertyD_neg`,
  `PaperLib.PDE.uscRegEReal_ae_eq_and_upperSemicontinuousOn_of_satisfiesPropertyD_neg`:
  unconditional extended-real Liao semicontinuity theorems.
* `PaperLib.PDE.lscRegEReal_inv_norm_zero_eq_top`: concrete sharpness witness showing
  `lscRegEReal Set.univ (fun x ↦ 1 + ‖x‖⁻¹) 0 = ⊤` on `ℝ³` (whereas real `lscReg` evaluates to `0`).

## References

* N. Liao, *Regularity of weak supersolutions to elliptic and parabolic equations: Lower
  semicontinuity and pointwise behavior*, J. Math. Pures Appl. **147** (2021), 179–204,
  DOI `10.1016/j.matpur.2021.01.008`.
* T. Kilpeläinen and J. Malý, *The Wiener test and potential estimates for quasilinear elliptic
  equations*, Acta Math. **172** (1994), 137–161, DOI `10.1007/bf02392793`.
* J. Malý and W. P. Ziemer, *Fine Regularity of Solutions of Elliptic Partial Differential
  Equations*, Mathematical Surveys and Monographs, vol. 51, Amer. Math. Soc., 1997,
  DOI `10.1090/surv/051`.
* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Revised
  Edition, CRC Press, 2015, DOI `10.1201/b18333`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace PaperLib.PDE

open TauCeti.PDE

/-! ### Extended-real essential infimum and supremum -/

section EssInfSupEReal

variable {E : Type*} [MeasureSpace E]

/-- The extended-real essential infimum of `u : E → ℝ` on `S : Set E` with respect to `volume`:
`sSup {a : EReal | ∀ᵐ x ∂volume.restrict S, a ≤ (u x : EReal)}`. -/
def essInfOnEReal (S : Set E) (u : E → ℝ) : EReal :=
  sSup {a : EReal | ∀ᵐ x ∂volume.restrict S, a ≤ (u x : EReal)}

/-- Definitional unfolding of `essInfOnEReal`. -/
theorem essInfOnEReal_def (S : Set E) (u : E → ℝ) :
    essInfOnEReal S u = sSup {a : EReal | ∀ᵐ x ∂volume.restrict S, a ≤ (u x : EReal)} := by rfl

/-- The extended-real essential supremum of `u : E → ℝ` on `S : Set E` with respect to `volume`:
`-essInfOnEReal S (-u)`. -/
def essSupOnEReal (S : Set E) (u : E → ℝ) : EReal :=
  -essInfOnEReal S (-u)

/-- Definitional unfolding of `essSupOnEReal`. -/
theorem essSupOnEReal_def (S : Set E) (u : E → ℝ) :
    essSupOnEReal S u = -essInfOnEReal S (-u) := by rfl

/-- Negation duality between `essInfOnEReal` and `essSupOnEReal`. -/
@[simp, grind =] theorem essInfOnEReal_neg_eq_neg_essSupOnEReal (S : Set E) (u : E → ℝ) :
    essInfOnEReal S (-u) = -essSupOnEReal S u := by
  rw [essSupOnEReal_def, neg_neg]

/-- Negation duality between `essSupOnEReal` and `essInfOnEReal`. -/
@[simp, grind =] theorem essSupOnEReal_neg_eq_neg_essInfOnEReal (S : Set E) (u : E → ℝ) :
    essSupOnEReal S (-u) = -essInfOnEReal S u := by
  rw [essSupOnEReal_def, neg_neg]

/-- Congruence of `essInfOnEReal` under almost-everywhere equality on `S`. -/
theorem essInfOnEReal_congr_ae {S : Set E} {u₁ u₂ : E → ℝ}
    (h : u₁ =ᵐ[volume.restrict S] u₂) : essInfOnEReal S u₁ = essInfOnEReal S u₂ := by
  rw [essInfOnEReal_def, essInfOnEReal_def]
  congr 1; ext a; simp only [Set.mem_ofPred_eq]
  exact ⟨fun h1 ↦ (h1.and h).mono fun _ ⟨h1x, hx⟩ ↦ hx ▸ h1x,
    fun h2 ↦ (h2.and h.symm).mono fun _ ⟨h2x, hx⟩ ↦ hx ▸ h2x⟩

/-- Congruence of `essSupOnEReal` under almost-everywhere equality on `S`. -/
theorem essSupOnEReal_congr_ae {S : Set E} {u₁ u₂ : E → ℝ}
    (h : u₁ =ᵐ[volume.restrict S] u₂) : essSupOnEReal S u₁ = essSupOnEReal S u₂ := by
  rw [essSupOnEReal_def, essSupOnEReal_def, essInfOnEReal_congr_ae h.neg]

/-- Every a.e. lower bound `a : EReal` on `S` is bounded above by `essInfOnEReal S u`. -/
theorem le_essInfOnEReal_of_ae_le {S : Set E} {u : E → ℝ} {a : EReal}
    (ha : ∀ᵐ x ∂volume.restrict S, a ≤ (u x : EReal)) : a ≤ essInfOnEReal S u :=
  le_sSup ha

/-- Almost-everywhere attainment `essInfOnEReal S u ≤ (u x : EReal)` on `S`. -/
theorem essInfOnEReal_ae_le {S : Set E} {u : E → ℝ} :
    ∀ᵐ x ∂volume.restrict S, essInfOnEReal S u ≤ (u x : EReal) := by
  by_cases hS : volume S = 0
  · have h0 : volume.restrict S = 0 := Measure.restrict_eq_zero.mpr hS
    simp [h0]
  have hne : (ae (volume.restrict S)).NeBot := ae_restrict_neBot.mpr hS
  have hnot_top : essInfOnEReal S u ≠ ⊤ := by
    intro htop
    have hfor : ∀ n : ℕ, ∀ᵐ x ∂volume.restrict S, ((n : ℝ) : EReal) ≤ (u x : EReal) := fun n ↦ by
      have hlt : ((n : ℝ) : EReal) < essInfOnEReal S u := htop ▸ EReal.coe_lt_top (n : ℝ)
      obtain ⟨a, ha, hna⟩ := lt_sSup_iff.mp hlt
      exact ha.mono fun _ hx ↦ hna.le.trans hx
    obtain ⟨x, hx⟩ := (ae_all_iff.mpr hfor).exists
    obtain ⟨n, hn⟩ := exists_nat_gt (u x)
    exact not_lt.mpr (EReal.coe_le_coe_iff.mp (hx n)) hn
  by_cases hbot : essInfOnEReal S u = ⊥
  · exact ae_of_all _ fun _ ↦ hbot ▸ bot_le
  set m : ℝ := (essInfOnEReal S u).toReal
  have hm : essInfOnEReal S u = (m : EReal) := (EReal.coe_toReal hnot_top hbot).symm
  have hfor : ∀ n : ℕ, ∀ᵐ x ∂volume.restrict S, m - 1 / ((n : ℝ) + 1) ≤ u x := fun n ↦ by
    have hlt : ((m - 1 / ((n : ℝ) + 1) : ℝ) : EReal) < essInfOnEReal S u := by
      rw [hm, EReal.coe_lt_coe_iff]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    obtain ⟨a, ha, hla⟩ := lt_sSup_iff.mp hlt
    exact ha.mono fun _ hx ↦ EReal.coe_le_coe_iff.mp (hla.le.trans hx)
  filter_upwards [ae_all_iff.mpr hfor] with x hx
  rw [hm, EReal.coe_le_coe_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  linarith [hx n]

/-- Universal characterization of `essInfOnEReal S u`: `a ≤ essInfOnEReal S u` if and only if
`a ≤ (u x : EReal)` almost everywhere on `S`. -/
theorem le_essInfOnEReal_iff {S : Set E} {u : E → ℝ} {a : EReal} :
    a ≤ essInfOnEReal S u ↔ ∀ᵐ x ∂volume.restrict S, a ≤ (u x : EReal) :=
  ⟨fun h ↦ essInfOnEReal_ae_le.mono fun _ hx ↦ h.trans hx, le_essInfOnEReal_of_ae_le⟩

/-- Bridge to `essInfOnReal`: when `volume S ≠ 0` and `u` is essentially bounded below on `S`,
`essInfOnEReal S u = (essInfOnReal S u : EReal)`. -/
theorem essInfOnEReal_eq_coe {S : Set E} {u : E → ℝ} (hS : volume S ≠ 0)
    (hlo : ∃ m : ℝ, ∀ᵐ x ∂volume.restrict S, m ≤ u x) :
    essInfOnEReal S u = (essInfOnReal S u : EReal) := by
  refine le_antisymm ?_ ?_
  · have : (ae (volume.restrict S)).NeBot := ae_restrict_neBot.mpr hS
    refine sSup_le fun a ha ↦ ?_
    induction a using EReal.rec with
    | bot => exact bot_le
    | top =>
      have ha' : ∀ᵐ x ∂volume.restrict S, (⊤ : EReal) ≤ (u x : EReal) := ha
      obtain ⟨x, hx⟩ := Filter.Eventually.exists ha'
      exact absurd (top_le_iff.mp hx) (EReal.coe_ne_top (u x))
    | coe c =>
      have ha' : ∀ᵐ x ∂volume.restrict S, (c : EReal) ≤ (u x : EReal) := ha
      rw [EReal.coe_le_coe_iff]
      exact (le_essInfOnReal_iff hS hlo).mpr (ha'.mono fun _ hx ↦ EReal.coe_le_coe_iff.mp hx)
  · exact le_essInfOnEReal_of_ae_le ((essInfOnReal_ae_le hlo).mono fun _ hx ↦
      EReal.coe_le_coe_iff.mpr hx)

/-- Bridge to `essSupOnReal`: when `volume S ≠ 0` and `u` is essentially bounded above on `S`,
`essSupOnEReal S u = (essSupOnReal S u : EReal)`. -/
theorem essSupOnEReal_eq_coe {S : Set E} {u : E → ℝ} (hS : volume S ≠ 0)
    (hup : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict S, u x ≤ M) :
    essSupOnEReal S u = (essSupOnReal S u : EReal) := by
  obtain ⟨M, hM⟩ := hup
  have hlo : ∃ m : ℝ, ∀ᵐ x ∂volume.restrict S, m ≤ (-u) x :=
    ⟨-M, hM.mono fun _ hx ↦ neg_le_neg hx⟩
  rw [essSupOnEReal_def, essInfOnEReal_eq_coe hS hlo, essInfOnReal_neg_eq_neg_essSupOnReal,
    ← EReal.coe_neg, neg_neg]

end EssInfSupEReal

/-! ### Extended-real lower and upper semicontinuous regularizations -/

section RegularizationEReal

variable {E : Type*} [PseudoMetricSpace E] [MeasureSpace E]

/-- Extended-real lower semicontinuous regularization `u_* : E → EReal` of `u : E → ℝ` on `Ω`:
the supremum in `EReal` of a.e. lower bounds of `u` on balls `Metric.ball x r ⊆ Ω` (`r > 0`).
Unlike real-valued `lscReg`, this takes the genuine value `⊤` at `+∞` poles without collapsing to
`0`. -/
def lscRegEReal (Ω : Set E) (u : E → ℝ) (x : E) : EReal :=
  sSup {a : EReal | ∃ r > 0, Metric.ball x r ⊆ Ω ∧
    ∀ᵐ y ∂volume.restrict (Metric.ball x r), a ≤ (u y : EReal)}

/-- Definitional unfolding of `lscRegEReal`. -/
theorem lscRegEReal_def (Ω : Set E) (u : E → ℝ) (x : E) :
    lscRegEReal Ω u x = sSup {a : EReal | ∃ r > 0, Metric.ball x r ⊆ Ω ∧
      ∀ᵐ y ∂volume.restrict (Metric.ball x r), a ≤ (u y : EReal)} := by rfl

/-- Extended-real upper semicontinuous regularization `u^* : E → EReal` of `u : E → ℝ` on `Ω`:
`-lscRegEReal Ω (-u) x`. -/
def uscRegEReal (Ω : Set E) (u : E → ℝ) (x : E) : EReal :=
  -lscRegEReal Ω (-u) x

/-- Definitional unfolding of `uscRegEReal`. -/
theorem uscRegEReal_def (Ω : Set E) (u : E → ℝ) (x : E) :
    uscRegEReal Ω u x = -lscRegEReal Ω (-u) x := by rfl

/-- Congruence of `lscRegEReal` under almost-everywhere equality on `Ω`. -/
theorem lscRegEReal_congr_ae {Ω : Set E} {u₁ u₂ : E → ℝ}
    (h : u₁ =ᵐ[volume.restrict Ω] u₂) : lscRegEReal Ω u₁ = lscRegEReal Ω u₂ := by
  ext x; rw [lscRegEReal_def, lscRegEReal_def]
  refine congrArg sSup (Set.ext fun a ↦ exists_congr fun r ↦
    and_congr_right fun _ ↦ and_congr_right fun hsub ↦ ?_)
  have hs : u₁ =ᵐ[volume.restrict (Metric.ball x r)] u₂ :=
    ae_mono (Measure.restrict_mono hsub le_rfl) h
  exact ⟨fun ha ↦ (ha.and hs).mono fun _ ⟨h1, h2⟩ ↦ h2 ▸ h1,
    fun ha ↦ (ha.and hs.symm).mono fun _ ⟨h1, h2⟩ ↦ h2 ▸ h1⟩

/-- Congruence of `uscRegEReal` under almost-everywhere equality on `Ω`. -/
theorem uscRegEReal_congr_ae {Ω : Set E} {u₁ u₂ : E → ℝ}
    (h : u₁ =ᵐ[volume.restrict Ω] u₂) : uscRegEReal Ω u₁ = uscRegEReal Ω u₂ := by
  ext x; simp only [uscRegEReal_def, lscRegEReal_congr_ae h.neg]

/-- Unconditional lower semicontinuity of `lscRegEReal Ω u` on `Ω` (requiring no upper-boundedness
hypothesis). -/
theorem lowerSemicontinuousOn_lscRegEReal (Ω : Set E) (u : E → ℝ) :
    LowerSemicontinuousOn (lscRegEReal Ω u) Ω := by
  intro x _ b hb
  obtain ⟨a, ⟨r, hr, hB, ha⟩, hba⟩ := lt_sSup_iff.mp (lscRegEReal_def Ω u x ▸ hb)
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x (half_pos hr))] with x' hx'
  have hsub : Metric.ball x' (r / 2) ⊆ Metric.ball x r := fun y hy ↦ by
    rw [Metric.mem_ball] at hy hx' ⊢; linarith [dist_triangle y x' x]
  have hmem : a ∈ {d : EReal | ∃ s > 0, Metric.ball x' s ⊆ Ω ∧
      ∀ᵐ y ∂volume.restrict (Metric.ball x' s), d ≤ (u y : EReal)} :=
    ⟨r / 2, half_pos hr, hsub.trans hB, ae_mono (Measure.restrict_mono hsub le_rfl) ha⟩
  exact hba.trans_le (le_sSup hmem)

/-- Unconditional upper semicontinuity of `uscRegEReal Ω u` on `Ω` (requiring no lower-boundedness
hypothesis). -/
theorem upperSemicontinuousOn_uscRegEReal (Ω : Set E) (u : E → ℝ) :
    UpperSemicontinuousOn (uscRegEReal Ω u) Ω := by
  intro x hx b hb
  have h1 : -b < lscRegEReal Ω (-u) x := by
    rw [uscRegEReal_def] at hb
    simpa only [neg_neg] using EReal.neg_lt_neg_iff.mpr hb
  filter_upwards [lowerSemicontinuousOn_lscRegEReal Ω (-u) x hx (-b) h1] with x' hx'
  rw [uscRegEReal_def]
  simpa only [neg_neg] using EReal.neg_lt_neg_iff.mpr hx'

/-- Unconditional radial limit `essInfOnEReal (Metric.ball x r) u → lscRegEReal Ω u x` as
`r → 0⁺` for every `x ∈ Ω` (requiring only openness of `Ω`, with no upper-boundedness guard). -/
theorem tendsto_essInfOnEReal_ball_lscRegEReal {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    {x : E} (hx : x ∈ Ω) :
    Tendsto (fun r ↦ essInfOnEReal (Metric.ball x r) u) (𝓝[>] 0) (𝓝 (lscRegEReal Ω u x)) := by
  obtain ⟨r₀, hr₀, hB₀⟩ := Metric.isOpen_iff.mp hΩ x hx
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨c, ⟨r₁, hr₁, _, hc⟩, hac⟩ := lt_sSup_iff.mp (lscRegEReal_def Ω u x ▸ ha)
    filter_upwards [Ioo_mem_nhdsGT hr₁] with r ⟨_, hrr₁⟩
    have hsub : Metric.ball x r ⊆ Metric.ball x r₁ := Metric.ball_subset_ball hrr₁.le
    exact hac.trans_le (le_essInfOnEReal_of_ae_le (ae_mono (Measure.restrict_mono hsub le_rfl) hc))
  · filter_upwards [Ioo_mem_nhdsGT hr₀] with r ⟨hrpos, hrr₀⟩
    have hsub : Metric.ball x r ⊆ Ω := (Metric.ball_subset_ball hrr₀.le).trans hB₀
    have hmem : essInfOnEReal (Metric.ball x r) u ∈ {d : EReal | ∃ s > 0, Metric.ball x s ⊆ Ω ∧
        ∀ᵐ y ∂volume.restrict (Metric.ball x s), d ≤ (u y : EReal)} :=
      ⟨r, hrpos, hsub, essInfOnEReal_ae_le⟩
    exact (le_sSup hmem).trans_lt (lscRegEReal_def Ω u x ▸ hb)

/-- Unconditional radial limit `essSupOnEReal (Metric.ball x r) u → uscRegEReal Ω u x` as
`r → 0⁺` for every `x ∈ Ω`. -/
theorem tendsto_essSupOnEReal_ball_uscRegEReal {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    {x : E} (hx : x ∈ Ω) :
    Tendsto (fun r ↦ essSupOnEReal (Metric.ball x r) u) (𝓝[>] 0) (𝓝 (uscRegEReal Ω u x)) := by
  have hinf := tendsto_order.mp (tendsto_essInfOnEReal_ball_lscRegEReal (u := -u) hΩ hx)
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hlt : lscRegEReal Ω (-u) x < -a := by
      rw [uscRegEReal_def] at ha
      exact EReal.neg_lt_neg_iff.mp (by rwa [neg_neg])
    filter_upwards [hinf.2 (-a) hlt] with r hr
    rw [essSupOnEReal_def]
    exact EReal.neg_lt_neg_iff.mp (by rwa [neg_neg])
  · have hlt : -b < lscRegEReal Ω (-u) x := by
      rw [uscRegEReal_def] at hb
      exact EReal.neg_lt_neg_iff.mp (by rwa [neg_neg])
    filter_upwards [hinf.1 (-b) hlt] with r hr
    rw [essSupOnEReal_def]
    exact EReal.neg_lt_neg_iff.mp (by rwa [neg_neg])

/-- Bridge between `lscRegEReal` and real-valued `lscReg` at any point `x ∈ Ω` where `u` is
locally essentially bounded below and the defining set is bounded above. -/
theorem lscRegEReal_eq_coe [(volume : Measure E).IsOpenPosMeasure] {Ω : Set E} {u : E → ℝ}
    {x : E} (hx : x ∈ Ω) (hlo : LocallyEssBddBelowOn Ω u)
    (hup : BddAbove {c : ℝ | ∃ r > 0, Metric.ball x r ⊆ Ω ∧
      ∀ᵐ y ∂volume.restrict (Metric.ball x r), c ≤ u y}) :
    lscRegEReal Ω u x = (lscReg Ω u x : EReal) := by
  refine le_antisymm ?_ ?_
  · refine sSup_le fun a ⟨r, hr, hB, ha⟩ ↦ ?_
    induction a using EReal.rec with
    | bot => exact bot_le
    | top =>
      have : (ae (volume.restrict (Metric.ball x r))).NeBot :=
        ae_restrict_neBot.mpr (Metric.measure_ball_pos volume x hr).ne'
      obtain ⟨y, hy⟩ := Filter.Eventually.exists ha
      exact absurd (top_le_iff.mp hy) (EReal.coe_ne_top (u y))
    | coe c =>
      rw [EReal.coe_le_coe_iff, lscReg_def]
      exact le_csSup hup ⟨r, hr, hB, ha.mono fun _ hy ↦ EReal.coe_le_coe_iff.mp hy⟩
  · obtain ⟨r₀, hr₀, hB₀, m₀, hm₀⟩ := (locallyEssBddBelowOn_def Ω u).mp hlo x hx
    have hne : {c : ℝ | ∃ r > 0, Metric.ball x r ⊆ Ω ∧
        ∀ᵐ y ∂volume.restrict (Metric.ball x r), c ≤ u y}.Nonempty :=
      ⟨m₀, r₀, hr₀, hB₀, hm₀⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
    obtain ⟨d, ⟨r, hr, hB, hd⟩, hcd⟩ :=
      exists_lt_of_lt_csSup hne (lscReg_def Ω u x ▸ EReal.coe_lt_coe_iff.mp hc2)
    have hmem : (d : EReal) ≤ lscRegEReal Ω u x :=
      le_sSup ⟨r, hr, hB, hd.mono fun _ hy ↦ EReal.coe_le_coe_iff.mpr hy⟩
    exact not_lt.mpr (hmem.trans hc1.le) (EReal.coe_lt_coe_iff.mpr hcd)

/-- Bridge between `lscRegEReal` and `lscReg` under `LocallyEssBddBelowOn` and
`LocallyEssBddAboveOn`. -/
theorem lscRegEReal_eq_coe_of_locallyEssBdd [(volume : Measure E).IsOpenPosMeasure]
    {Ω : Set E} {u : E → ℝ} {x : E} (hx : x ∈ Ω)
    (hlo : LocallyEssBddBelowOn Ω u) (hup : LocallyEssBddAboveOn Ω u) :
    lscRegEReal Ω u x = (lscReg Ω u x : EReal) := by
  refine lscRegEReal_eq_coe hx hlo ?_
  obtain ⟨r₀, hr₀, _, M, hM⟩ := (locallyEssBddAboveOn_def Ω u).mp hup x hx
  refine ⟨M, fun c ⟨r, hr, _, hc⟩ ↦ ?_⟩
  have hρ : 0 < min r r₀ := lt_min hr hr₀
  have : (ae (volume.restrict (Metric.ball x (min r r₀)))).NeBot :=
    ae_restrict_neBot.mpr (Metric.measure_ball_pos volume x hρ).ne'
  have hc' : ∀ᵐ y ∂volume.restrict (Metric.ball x (min r r₀)), c ≤ u y :=
    ae_mono (Measure.restrict_mono (Metric.ball_subset_ball (min_le_left r r₀)) le_rfl) hc
  have hM' : ∀ᵐ y ∂volume.restrict (Metric.ball x (min r r₀)), u y ≤ M :=
    ae_mono (Measure.restrict_mono (Metric.ball_subset_ball (min_le_right r r₀)) le_rfl) hM
  obtain ⟨y, hy1, hy2⟩ := Filter.Eventually.exists (hc'.and hM')
  exact hy1.trans hy2

/-- Bridge between `uscRegEReal` and `uscReg` under `LocallyEssBddBelowOn` and
`LocallyEssBddAboveOn`. -/
theorem uscRegEReal_eq_coe_of_locallyEssBdd [(volume : Measure E).IsOpenPosMeasure]
    {Ω : Set E} {u : E → ℝ} {x : E} (hx : x ∈ Ω)
    (hlo : LocallyEssBddBelowOn Ω u) (hup : LocallyEssBddAboveOn Ω u) :
    uscRegEReal Ω u x = (uscReg Ω u x : EReal) := by
  rw [uscRegEReal_def, lscRegEReal_eq_coe_of_locallyEssBdd hx
    ((locallyEssBddBelowOn_neg_iff Ω u).mpr hup) ((locallyEssBddAboveOn_neg_iff Ω u).mpr hlo),
    uscReg_def, EReal.coe_neg]

end RegularizationEReal

/-! ### Unconditional extended-real Liao semicontinuity theorem -/

section LiaoTheoremEReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

omit [BorelSpace E] in
private lemma bddAbove_lscRegSet_of_mem_lebesguePointSet {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : LocallyIntegrableOn u Ω volume) {x : E}
    (hx : x ∈ lebesguePointSet Ω u) :
    BddAbove {c : ℝ | ∃ r > 0, Metric.ball x r ⊆ Ω ∧
      ∀ᵐ y ∂volume.restrict (Metric.ball x r), c ≤ u y} := by
  obtain ⟨hxΩ, hleb⟩ := mem_lebesguePointSet_iff.mp hx
  have hex : ∃ r₀ > 0, Metric.ball x r₀ ⊆ Ω ∧ IntegrableOn u (Metric.ball x r₀) volume := by
    obtain ⟨s, hs, hs_int⟩ := hu x hxΩ
    obtain ⟨t, ht_open, hxt, hts⟩ := mem_nhdsWithin.mp hs
    obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp (hΩ.inter ht_open) x ⟨hxΩ, hxt⟩
    exact ⟨r₀, hr₀, fun y hy ↦ (hball hy).1,
      hs_int.mono_set fun y hy ↦ hts ⟨(hball hy).2, (hball hy).1⟩⟩
  obtain ⟨r₀, hr₀, _, hint⟩ := hex
  refine ⟨u x, fun c ⟨r₁, hr₁, _, hc⟩ ↦ ?_⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), (⨍ y in Metric.ball x r, |u x - u y| ∂volume) < ε :=
    hleb.eventually (gt_mem_nhds hε)
  obtain ⟨r, hr_lt, hrpos, hr_min⟩ := (hsmall.and (Ioo_mem_nhdsGT (lt_min hr₀ hr₁))).exists
  have hBpos : 0 < (volume : Measure E).real (Metric.ball x r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x hrpos).ne' measure_ball_lt_top.ne
  have hsub0 : Metric.ball x r ⊆ Metric.ball x r₀ :=
    Metric.ball_subset_ball (hr_min.le.trans (min_le_left _ _))
  have hsub1 : Metric.ball x r ⊆ Metric.ball x r₁ :=
    Metric.ball_subset_ball (hr_min.le.trans (min_le_right _ _))
  have hc₀ : ∀ᵐ y ∂volume.restrict (Metric.ball x r), c ≤ u y :=
    ae_mono (Measure.restrict_mono hsub1 le_rfl) hc
  have hc' : ∀ᵐ y ∂volume.restrict (Metric.ball x r), c - u x ≤ |u x - u y| :=
    hc₀.mono fun y hy ↦ by linarith [neg_le_abs (u x - u y)]
  have hint_abs : IntegrableOn (fun y ↦ |u x - u y|) (Metric.ball x r) volume :=
    ((integrableOn_const (hs := measure_ball_lt_top.ne)).sub (hint.mono_set hsub0)).norm
  have havg : c - u x ≤ ⨍ y in Metric.ball x r, |u x - u y| ∂volume := by
    rw [setAverage_eq, smul_eq_mul, le_inv_mul_iff₀ hBpos]
    calc (volume : Measure E).real (Metric.ball x r) * (c - u x)
        = ∫ _ in Metric.ball x r, (c - u x) ∂volume := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ y in Metric.ball x r, |u x - u y| ∂volume :=
          integral_mono_ae (integrableOn_const (hs := measure_ball_lt_top.ne)) hint_abs hc'
  linarith

/-- **Unconditional Liao semicontinuity theorem (pointwise at Lebesgue points, `EReal` form).**
Under only `IsOpen Ω`, `LocallyIntegrableOn u Ω volume`, and `SatisfiesPropertyD Ω u` (no upper
boundedness hypothesis), `(u x : EReal) = lscRegEReal Ω u x` for every Lebesgue point
`x ∈ lebesguePointSet Ω u`. -/
theorem eq_lscRegEReal_on_lebesguePointSet_of_satisfiesPropertyD
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω volume) (hD : SatisfiesPropertyD Ω u) :
    ∀ x ∈ lebesguePointSet Ω u, (u x : EReal) = lscRegEReal Ω u x := by
  intro x hx
  have hxΩ : x ∈ Ω := (mem_lebesguePointSet_iff.mp hx).1
  have hlo : LocallyEssBddBelowOn Ω u := ((satisfiesPropertyD_iff Ω u).mp hD).1
  rw [lscRegEReal_eq_coe hxΩ hlo (bddAbove_lscRegSet_of_mem_lebesguePointSet hΩ hu hx),
    EReal.coe_eq_coe_iff]
  exact eq_lscReg_on_lebesguePointSet_of_satisfiesPropertyD hΩ hu hD x hx

/-- **Unconditional Liao semicontinuity theorem (`EReal` representative).**
Under only `IsOpen Ω`, `LocallyIntegrableOn u Ω volume`, and `SatisfiesPropertyD Ω u` (no upper
boundedness hypothesis), `lscRegEReal Ω u` is a lower semicontinuous `EReal`-valued representative
of `u` on `Ω`, agreeing with `(u x : EReal)` at every Lebesgue point and almost everywhere on `Ω`,
and satisfying `essInfOnEReal (Metric.ball x r) u → lscRegEReal Ω u x` as `r → 0⁺` for every
`x ∈ Ω`. -/
theorem lscRegEReal_ae_eq_and_lowerSemicontinuousOn_of_satisfiesPropertyD
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω volume) (hD : SatisfiesPropertyD Ω u) :
    lscRegEReal Ω u =ᵐ[volume.restrict Ω] (fun x ↦ (u x : EReal)) ∧
      LowerSemicontinuousOn (lscRegEReal Ω u) Ω :=
  ⟨(ae_eventually_mem_lebesguePointSet hΩ hu).mono fun x hx ↦
      (eq_lscRegEReal_on_lebesguePointSet_of_satisfiesPropertyD hΩ hu hD x hx).symm,
    lowerSemicontinuousOn_lscRegEReal Ω u⟩

/-- **Unconditional dual upper semicontinuity theorem (pointwise at Lebesgue points, `EReal`).** -/
theorem eq_uscRegEReal_on_lebesguePointSet_of_satisfiesPropertyD_neg
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω volume) (hD : SatisfiesPropertyD Ω (-u)) :
    ∀ x ∈ lebesguePointSet Ω u, (u x : EReal) = uscRegEReal Ω u x := by
  intro x hx
  have h1 := eq_lscRegEReal_on_lebesguePointSet_of_satisfiesPropertyD hΩ hu.neg hD x
    (mem_lebesguePointSet_neg.mpr hx)
  rw [uscRegEReal_def, ← h1]
  change (u x : EReal) = -((-(u x) : ℝ) : EReal)
  rw [EReal.coe_neg, neg_neg]

/-- **Unconditional dual upper semicontinuity theorem (`EReal` representative).** -/
theorem uscRegEReal_ae_eq_and_upperSemicontinuousOn_of_satisfiesPropertyD_neg
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω volume) (hD : SatisfiesPropertyD Ω (-u)) :
    uscRegEReal Ω u =ᵐ[volume.restrict Ω] (fun x ↦ (u x : EReal)) ∧
      UpperSemicontinuousOn (uscRegEReal Ω u) Ω :=
  ⟨(ae_eventually_mem_lebesguePointSet hΩ hu).mono fun x hx ↦
      (eq_uscRegEReal_on_lebesguePointSet_of_satisfiesPropertyD_neg hΩ hu hD x hx).symm,
    upperSemicontinuousOn_uscRegEReal Ω u⟩

end LiaoTheoremEReal

/-! ### Sharpness witness at a `+∞` pole -/

section PoleWitness

/-- At the integrable pole `x = 0` of `u(x) = 1 + ‖x‖⁻¹` on `ℝ³`, the extended-real regularization
`lscRegEReal` faithfully evaluates to `⊤` (whereas real-valued `lscReg` collapses to `0`). -/
theorem lscRegEReal_inv_norm_zero_eq_top :
    lscRegEReal (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) (fun x ↦ 1 + ‖x‖⁻¹) 0 = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt fun a ha ↦ ?_
  obtain ⟨c, hac, _⟩ := EReal.lt_iff_exists_real_btwn.mp ha
  refine hac.trans_le (le_sSup ?_)
  set r : ℝ := (max c 1)⁻¹
  have hMpos : 0 < max c 1 := lt_of_lt_of_le zero_lt_one (le_max_right c 1)
  have hr : 0 < r := inv_pos.mpr hMpos
  refine ⟨r, hr, Set.subset_univ _, ?_⟩
  have hne0 : ∀ᵐ y : EuclideanSpace ℝ (Fin 3) ∂volume, y ≠ 0 := by
    rw [ae_iff]
    have hset : {y : EuclideanSpace ℝ (Fin 3) | ¬ y ≠ 0} = {0} := by ext y; simp
    rw [hset, measure_singleton]
  filter_upwards [ae_restrict_of_ae hne0, ae_restrict_mem measurableSet_ball] with y hy0 hy
  have hy_lt : ‖y‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hy
  have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have h1 : max c 1 * ‖y‖ < 1 := by
    have hlt := mul_lt_mul_of_pos_left hy_lt hMpos
    rwa [mul_inv_cancel₀ hMpos.ne'] at hlt
  have hinv : max c 1 < ‖y‖⁻¹ := by rw [inv_eq_one_div, lt_div_iff₀ hpos]; exact h1
  exact EReal.coe_le_coe_iff.mpr (by linarith [le_max_left c 1])

end PoleWitness

end PaperLib.PDE
