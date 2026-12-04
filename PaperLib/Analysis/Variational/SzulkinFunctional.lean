/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.ClarkeCalculus

/-!
# Szulkin Variational Functionals, Critical Points, and Weak Palais–Smale

Abstract nonsmooth critical-point setup for singular Szulkin decompositions
`I = ψ + Φ : X → (-∞, +∞]` on real normed spaces:

1. **Szulkin decomposition (`TauCeti.SzulkinFunctional`)**: bundles `psi : X → EReal` (proper
   on `domPsi ∩ domPhi`, never `⊥`, convex epigraph, lower semicontinuous on `X`, continuous on
   nonempty compact sets where `psi` is bounded above) and `phiFun : X → ℝ` locally Lipschitz on
   an open set `domPhi`, with boundary blow-up `I(xₙ) → ⊤` as
   `infEDist (xₙ) (frontier domPhi) → 0`.
   Proves `lowerSemicontinuous_action`, `isClosed_sublevel_action`, `Metric.infDist` equivalence,
   and uniform open-domain safety margins on sublevel sets.
2. **Nonsmooth critical points and weak Palais–Smale (`TauCeti.IsSzulkinCriticalPoint`,
   `TauCeti.IsSzulkinPSSeq`, `TauCeti.IsWeakPalaisSmaleAt`)**: variational inequality formulation
   with `clarkeDirDeriv` and continuous linear embeddings `ι : X →L[ℝ] Y`.

## Main declarations

* `TauCeti.SzulkinFunctional`, `TauCeti.SzulkinFunctional.domPsi`,
  `TauCeti.SzulkinFunctional.domAction`, `TauCeti.SzulkinFunctional.phi`,
  `TauCeti.SzulkinFunctional.action`, `TauCeti.SzulkinFunctional.lowerSemicontinuous_action`,
  `TauCeti.SzulkinFunctional.isClosed_sublevel_action`,
  `TauCeti.SzulkinFunctional.tendsto_action_atTop_of_tendsto_infDist`.
* `TauCeti.IsSzulkinCriticalPoint`, `TauCeti.IsSzulkinPSSeq`, `TauCeti.IsWeakPalaisSmaleAt`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology Metric
open scoped ENNReal NNReal

namespace TauCeti

/-! ### Szulkin decomposition and structural properties -/

section SzulkinFunctionalDef

/-- A *Szulkin functional* `I = ψ + Φ` on a real normed space `X`, where `ψ : X → EReal` is
lower semicontinuous with convex epigraph and avoids `⊥`, `Φ` extends a locally Lipschitz
real-valued function `phiFun` on an open set `domPhi` by `⊤` outside `domPhi`, `ψ` is continuous
on nonempty compact sets where it is bounded above, and `I` blows up to `⊤` along sequences in
`domPsi ∩ domPhi` approaching `frontier domPhi`. -/
structure SzulkinFunctional (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  /-- The convex lower semicontinuous extended-real part `ψ : X → EReal`. -/
  psi : X → EReal
  /-- The real-valued locally Lipschitz part `Φ` on `domPhi`. -/
  phiFun : X → ℝ
  /-- The open domain `D_Φ` on which `Φ` is finite and locally Lipschitz. -/
  domPhi : Set X
  /-- `domPhi` is open in `X`. -/
  isOpen_domPhi : IsOpen domPhi
  /-- The effective domain `D_ψ ∩ D_Φ` of `I = ψ + Φ` is nonempty. -/
  nonempty_dom : ({x : X | psi x < ⊤} ∩ domPhi).Nonempty
  /-- `ψ` never takes the value `⊥`. -/
  psi_ne_bot : ∀ x : X, psi x ≠ ⊥
  /-- The real epigraph of `ψ` is convex. -/
  convex_epigraph_psi : Convex ℝ {p : X × ℝ | psi p.1 ≤ p.2}
  /-- `ψ` is lower semicontinuous on `X`. -/
  lowerSemicontinuous_psi : LowerSemicontinuous psi
  /-- `ψ` is continuous on any nonempty compact subset on which it is bounded above. -/
  continuousOn_psi_of_isCompact : ∀ {A : Set X}, A.Nonempty → IsCompact A →
    (∃ M : ℝ, ∀ x ∈ A, psi x ≤ (M : EReal)) → ContinuousOn psi A
  /-- `phiFun` is locally Lipschitz on `domPhi`. -/
  locallyLipschitzOn_phiFun : LocallyLipschitzOn domPhi phiFun
  /-- Boundary blow-up: sequences in `D_ψ ∩ D_Φ` tending in extended distance to
  `frontier domPhi` send `I = ψ + Φ` to `⊤`. -/
  tendsto_boundary : ∀ x : ℕ → X, (∀ n, x n ∈ {y : X | psi y < ⊤} ∩ domPhi) →
    Tendsto (fun n ↦ Metric.infEDist (x n) (frontier domPhi)) atTop (𝓝 0) →
    Tendsto (fun n ↦ psi (x n) + (phiFun (x n) : EReal)) atTop (𝓝 ⊤)

namespace SzulkinFunctional

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (F : SzulkinFunctional X)

/-- The effective domain `D_ψ = {x : X | F.psi x < ⊤}` of `F.psi`. -/
def domPsi : Set X := {x : X | F.psi x < ⊤}

/-- Definitional formula for `SzulkinFunctional.domPsi`. -/
theorem domPsi_def : F.domPsi = {x : X | F.psi x < ⊤} := rfl

@[simp, grind =]
theorem mem_domPsi_iff {x : X} : x ∈ F.domPsi ↔ F.psi x < ⊤ := Iff.rfl

/-- The effective domain `D_I = D_ψ ∩ D_Φ` of the Szulkin action functional. -/
def domAction : Set X := F.domPsi ∩ F.domPhi

/-- Definitional formula for `SzulkinFunctional.domAction`. -/
theorem domAction_def : F.domAction = F.domPsi ∩ F.domPhi := rfl

@[simp, grind =]
theorem mem_domAction_iff {x : X} :
    x ∈ F.domAction ↔ F.psi x < ⊤ ∧ x ∈ F.domPhi := Iff.rfl

theorem nonempty_domAction : F.domAction.Nonempty := F.nonempty_dom

/-- The extended-real functional `Φ : X → EReal` equal to `(F.phiFun x : EReal)` on `F.domPhi`
and `⊤` outside `F.domPhi`. -/
def phi (x : X) : EReal := by classical exact if x ∈ F.domPhi then (F.phiFun x : EReal) else ⊤

/-- Definitional formula for `SzulkinFunctional.phi`. -/
theorem phi_def (x : X) :
    F.phi x = @ite EReal (x ∈ F.domPhi) (Classical.propDecidable _) (F.phiFun x : EReal) ⊤ :=
  rfl

@[simp, grind =]
theorem phi_of_mem {x : X} (hx : x ∈ F.domPhi) : F.phi x = (F.phiFun x : EReal) := by
  rw [phi_def]; exact ite_eq_left hx

@[simp, grind =]
theorem phi_of_notMem {x : X} (hx : x ∉ F.domPhi) : F.phi x = ⊤ := by
  rw [phi_def]; exact ite_eq_right hx

@[simp]
theorem phi_ne_bot (x : X) : F.phi x ≠ ⊥ := by
  by_cases hx : x ∈ F.domPhi <;> simp [hx]

/-- The total Szulkin action functional `I(x) = ψ(x) + Φ(x)`. -/
def action (x : X) : EReal := F.psi x + F.phi x

/-- Definitional formula for `SzulkinFunctional.action`. -/
theorem action_def (x : X) : F.action x = F.psi x + F.phi x := rfl

@[simp, grind =]
theorem action_of_mem {x : X} (hx : x ∈ F.domPhi) :
    F.action x = F.psi x + (F.phiFun x : EReal) := by
  rw [action_def, phi_of_mem F hx]

@[simp, grind =]
theorem action_of_notMem {x : X} (hx : x ∉ F.domPhi) : F.action x = ⊤ := by
  rw [action_def, phi_of_notMem F hx, EReal.add_top_of_ne_bot (F.psi_ne_bot x)]

@[simp]
theorem action_ne_bot (x : X) : F.action x ≠ ⊥ := by
  rw [action_def]
  exact EReal.add_ne_bot_iff.mpr ⟨F.psi_ne_bot x, F.phi_ne_bot x⟩

theorem action_lt_top_iff {x : X} : F.action x < ⊤ ↔ x ∈ F.domAction := by
  by_cases hx : x ∈ F.domPhi
  · simp only [action_of_mem F hx, mem_domAction_iff, hx, and_true]
    constructor
    · intro hlt
      by_contra htop
      rw [not_lt_top_iff.mp htop, EReal.top_add_coe] at hlt
      exact lt_irrefl _ hlt
    · intro hlt
      exact EReal.add_lt_top (lt_top_iff_ne_top.mp hlt) (EReal.coe_ne_top _)
  · simp [hx]

theorem action_ne_top_iff {x : X} : F.action x ≠ ⊤ ↔ x ∈ F.domAction := by
  rw [← lt_top_iff_ne_top, action_lt_top_iff]

theorem mem_domAction_of_action_le {x : X} {c : ℝ} (hx : F.action x ≤ (c : EReal)) :
    x ∈ F.domAction :=
  (action_lt_top_iff F).mp (hx.trans_lt (EReal.coe_lt_top c))

theorem sublevel_subset_domAction (c : ℝ) :
    {x : X | F.action x ≤ (c : EReal)} ⊆ F.domAction :=
  fun _ hx ↦ F.mem_domAction_of_action_le hx

theorem action_eq_coe_add_coe {x : X} (hx : x ∈ F.domAction) :
    F.action x = (((F.psi x).toReal + F.phiFun x : ℝ) : EReal) := by
  have h1 : F.psi x = ((F.psi x).toReal : EReal) :=
    (EReal.coe_toReal hx.1.ne (F.psi_ne_bot x)).symm
  rw [action_of_mem F hx.2]
  conv_lhs => rw [h1, ← EReal.coe_add]

theorem psi_eq_coe_toReal {x : X} (hx : x ∈ F.domPsi) :
    F.psi x = ((F.psi x).toReal : EReal) :=
  (EReal.coe_toReal hx.ne (F.psi_ne_bot x)).symm

theorem action_toReal_eq {x : X} (hx : x ∈ F.domAction) :
    (F.action x).toReal = (F.psi x).toReal + F.phiFun x := by
  rw [action_eq_coe_add_coe F hx, EReal.toReal_coe]

theorem coe_action_toReal {x : X} (hx : x ∈ F.domAction) :
    ((F.action x).toReal : EReal) = F.action x :=
  EReal.coe_toReal (F.action_ne_top_iff.mpr hx) (F.action_ne_bot x)

theorem tendsto_action_atTop_of_tendsto_infEDist {x : ℕ → X} (hx : ∀ n, x n ∈ F.domAction)
    (htend : Tendsto (fun n ↦ Metric.infEDist (x n) (frontier F.domPhi)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ F.action (x n)) atTop (𝓝 ⊤) := by
  have heq : (fun n ↦ F.action (x n)) = fun n ↦ F.psi (x n) + (F.phiFun (x n) : EReal) :=
    funext fun n ↦ F.action_of_mem (hx n).2
  rw [heq]
  exact F.tendsto_boundary x hx htend

/-- Boundary blow-up in terms of real `Metric.infDist`, guarded by `(frontier F.domPhi).Nonempty`.
-/
theorem tendsto_action_atTop_of_tendsto_infDist {x : ℕ → X} (hx : ∀ n, x n ∈ F.domAction)
    (hfr : (frontier F.domPhi).Nonempty)
    (htend : Tendsto (fun n ↦ Metric.infDist (x n) (frontier F.domPhi)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ F.action (x n)) atTop (𝓝 ⊤) := by
  refine F.tendsto_action_atTop_of_tendsto_infEDist hx ?_
  have hconv : (fun n ↦ Metric.infEDist (x n) (frontier F.domPhi)) =
      fun n ↦ ENNReal.ofReal (Metric.infDist (x n) (frontier F.domPhi)) :=
    funext fun n ↦ by
      rw [Metric.infDist, ENNReal.ofReal_toReal (Metric.infEDist_ne_top hfr)]
  rw [hconv, ← ENNReal.ofReal_zero]
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend

/-- Equivalence between `infEDist` and `infDist` boundary blow-up when `frontier F.domPhi` is
nonempty. -/
theorem tendsto_infEDist_frontier_iff_infDist (hfr : (frontier F.domPhi).Nonempty) (x : ℕ → X) :
    Tendsto (fun n ↦ Metric.infEDist (x n) (frontier F.domPhi)) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ Metric.infDist (x n) (frontier F.domPhi)) atTop (𝓝 0) := by
  have h1 : (fun n ↦ Metric.infDist (x n) (frontier F.domPhi)) =
      fun n ↦ (Metric.infEDist (x n) (frontier F.domPhi)).toReal := rfl
  refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
  · rw [h1, ← ENNReal.toReal_zero]
    exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
  · have h2 : (fun n ↦ Metric.infEDist (x n) (frontier F.domPhi)) =
        fun n ↦ ENNReal.ofReal (Metric.infDist (x n) (frontier F.domPhi)) :=
      funext fun n ↦ by
        rw [Metric.infDist, ENNReal.ofReal_toReal (Metric.infEDist_ne_top hfr)]
    rw [h2, ← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht

/-- `F.action` is lower semicontinuous on the entire ambient space `X`. -/
theorem lowerSemicontinuous_action : LowerSemicontinuous F.action := by
  intro x a ha
  by_cases hx_dom : x ∈ F.domPhi
  · induction a with
    | bot => exact Eventually.of_forall fun y ↦ bot_lt_iff_ne_bot.mpr (F.action_ne_bot y)
    | top => exact False.elim (not_top_lt ha)
    | coe M =>
      rw [F.action_of_mem hx_dom] at ha
      have hu : ∃ u : ℝ, (u : EReal) < F.psi x ∧ M < u + F.phiFun x := by
        by_cases hx_top : F.psi x = ⊤
        · exact ⟨M - F.phiFun x + 1, hx_top ▸ EReal.coe_lt_top _, by linarith⟩
        · have hx_psi : x ∈ F.domPsi := lt_top_iff_ne_top.mpr hx_top
          let r : ℝ := (F.psi x).toReal
          have hr_eq : F.psi x = (r : EReal) := F.psi_eq_coe_toReal hx_psi
          rw [hr_eq, ← EReal.coe_add] at ha
          have ha' : M < r + F.phiFun x := EReal.coe_lt_coe_iff.mp ha
          refine ⟨(r + (M - F.phiFun x)) / 2, ?_, by linarith⟩
          rw [hr_eq, EReal.coe_lt_coe_iff]
          linarith
      obtain ⟨u, hu_lt, hM_lt⟩ := hu
      let ε : ℝ := (u + F.phiFun x - M) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      have hpsi_nhds : ∀ᶠ y in 𝓝 x, (u : EReal) < F.psi y :=
        F.lowerSemicontinuous_psi x u hu_lt
      have hphi_cont : ContinuousAt F.phiFun x :=
        F.locallyLipschitzOn_phiFun.continuousOn.continuousAt (F.isOpen_domPhi.mem_nhds hx_dom)
      have hphi_nhds : ∀ᶠ y in 𝓝 x, F.phiFun x - ε < F.phiFun y :=
        hphi_cont.tendsto.eventually (lt_mem_nhds (by linarith))
      have hdom_nhds : F.domPhi ∈ 𝓝 x := F.isOpen_domPhi.mem_nhds hx_dom
      filter_upwards [hpsi_nhds, hphi_nhds, hdom_nhds] with y hy_psi hy_phi hy_dom
      rw [F.action_of_mem hy_dom]
      have hM_lt_sum : (M : EReal) < (u : EReal) + ((F.phiFun x - ε : ℝ) : EReal) := by
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; dsimp [ε]; linarith
      exact hM_lt_sum.trans (EReal.add_lt_add hy_psi (EReal.coe_lt_coe_iff.mpr hy_phi))
  · by_cases hx_cl : x ∈ closure F.domPhi
    · have hx_fr : x ∈ frontier F.domPhi := ⟨hx_cl, by rwa [F.isOpen_domPhi.interior_eq]⟩
      induction a with
      | bot => exact Eventually.of_forall fun y ↦ bot_lt_iff_ne_bot.mpr (F.action_ne_bot y)
      | top => exact False.elim (lt_irrefl ⊤ (F.action_of_notMem hx_dom ▸ ha))
      | coe M =>
        by_contra hnot
        have hfreq : ∀ n : ℕ, ∃ y ∈ Metric.ball x (1 / ((n : ℝ) + 1)),
            F.action y ≤ (M : EReal) := fun n ↦ by
          have hball := Metric.ball_mem_nhds x (one_div_pos.mpr (by positivity : (0 : ℝ) < n + 1))
          by_contra hnone
          push Not at hnone
          exact hnot (Filter.Eventually.mono hball hnone)
        choose y hy_ball hy_le using hfreq
        have hy_dom : ∀ n, y n ∈ F.domAction := fun n ↦ F.mem_domAction_of_action_le (hy_le n)
        have hupper : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1)))
            atTop (𝓝 0) := by
          rw [← ENNReal.ofReal_zero]
          exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            tendsto_one_div_add_atTop_nhds_zero_nat
        have htend0 :
            Tendsto (fun n ↦ Metric.infEDist (y n) (frontier F.domPhi)) atTop (𝓝 0) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
            (fun _ ↦ bot_le) fun n ↦ (Metric.infEDist_le_edist_of_mem hx_fr).trans
              (by
                rw [edist_dist]
                exact ENNReal.ofReal_le_ofReal (Metric.mem_ball.mp (hy_ball n)).le)
        have htop := F.tendsto_action_atTop_of_tendsto_infEDist hy_dom htend0
        have hev := htop.eventually (Ioi_mem_nhds (EReal.coe_lt_top M))
        obtain ⟨n, hn⟩ := hev.exists
        exact absurd (hn.trans_le (hy_le n)) (lt_irrefl _)
    · have hnhds : (closure F.domPhi)ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hx_cl
      filter_upwards [hnhds] with y hy
      have hyn : y ∉ F.domPhi := fun h ↦ hy (subset_closure h)
      rwa [F.action_of_notMem hyn, ← F.action_of_notMem hx_dom]

/-- Every sublevel set `{x | F.action x ≤ c}` (`c : EReal`) is closed in `X`. -/
theorem isClosed_sublevel_action (c : EReal) : IsClosed {x : X | F.action x ≤ c} :=
  F.lowerSemicontinuous_action.isClosed_preimage c

/-- Continuous on nonempty compact subsets where `F.action` is bounded above. -/
theorem continuousOn_action_of_isCompact {A : Set X} (hAne : A.Nonempty) (hAc : IsCompact A)
    (hAbdd : ∃ M : ℝ, ∀ x ∈ A, F.action x ≤ (M : EReal)) : ContinuousOn F.action A := by
  obtain ⟨M, hM⟩ := hAbdd
  have hAdom : A ⊆ F.domAction := fun _ hx ↦ F.mem_domAction_of_action_le (hM _ hx)
  have hphi_cont : ContinuousOn F.phi A := by
    have h1 : ContinuousOn (fun x ↦ (F.phiFun x : EReal)) A :=
      continuous_coe_real_ereal.continuousOn.comp
        (F.locallyLipschitzOn_phiFun.continuousOn.mono fun _ hx ↦ (hAdom hx).2)
        (mapsTo_image _ _)
    exact h1.congr fun x hx ↦ F.phi_of_mem (hAdom hx).2
  have hphi_bdd : ∃ K : ℝ, ∀ x ∈ A, K ≤ F.phiFun x := by
    have hcont_fun : ContinuousOn F.phiFun A :=
      F.locallyLipschitzOn_phiFun.continuousOn.mono fun _ hx ↦ (hAdom hx).2
    obtain ⟨x₀, -, hx₀⟩ := hAc.exists_isMinOn hAne hcont_fun
    exact ⟨F.phiFun x₀, fun x hx ↦ hx₀ hx⟩
  obtain ⟨K, hK⟩ := hphi_bdd
  have hpsi_bdd : ∃ M' : ℝ, ∀ x ∈ A, F.psi x ≤ (M' : EReal) := ⟨M - K, fun x hx ↦ by
    have hxI := hM x hx
    rw [F.action_of_mem (hAdom hx).2, F.psi_eq_coe_toReal (hAdom hx).1, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hxI
    rw [F.psi_eq_coe_toReal (hAdom hx).1, EReal.coe_le_coe_iff]
    linarith [hK x hx]⟩
  have hpsi_cont := F.continuousOn_psi_of_isCompact hAne hAc hpsi_bdd
  intro x hx
  refine ContinuousWithinAt.congr ?_ (fun y _ ↦ (F.action_def y).symm) (F.action_def x).symm
  have hadd : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2) (F.psi x, F.phi x) := by
    rw [F.phi_of_mem (hAdom hx).2]
    exact EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inl (F.psi_ne_bot x))
  exact hadd.tendsto.comp ((hpsi_cont x hx).prodMk (hphi_cont x hx)).tendsto

/-- On any real sublevel `{x | F.action x ≤ M}`, there is a uniform positive radius `δ₀ > 0`
keeping closed balls inside `F.domPhi`. -/
theorem exists_pos_closedBall_subset_domPhi (M : ℝ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ y : X, F.action y ≤ (M : EReal) → Metric.closedBall y δ₀ ⊆ F.domPhi := by
  by_cases hfr : (frontier F.domPhi).Nonempty
  · by_contra hno
    push Not at hno
    have hseq (n : ℕ) : ∃ y z : X, F.action y ≤ (M : EReal) ∧
        z ∈ Metric.closedBall y (1 / ((n : ℝ) + 1)) ∧ z ∉ F.domPhi := by
      obtain ⟨y, hy_le, hnot⟩ := hno (1 / ((n : ℝ) + 1)) (one_div_pos.mpr (by positivity))
      rw [not_subset] at hnot
      obtain ⟨z, hz_ball, hz_not⟩ := hnot
      exact ⟨y, z, hy_le, hz_ball, hz_not⟩
    choose y z hy_le hz_ball hz_not using hseq
    have hupper :
        Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        tendsto_one_div_add_atTop_nhds_zero_nat
    have htend : Tendsto (fun n ↦ Metric.infEDist (y n) (frontier F.domPhi)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
        (fun _ ↦ bot_le) fun n ↦ ?_
      · let γ : ℝ → X := fun t ↦ (1 - t) • y n + t • z n
        have hγ_cont : Continuous γ := by fun_prop
        have hy_mem : y n ∈ F.domPhi := (F.mem_domAction_of_action_le (hy_le n)).2
        have h0_mem : (0 : ℝ) ∈ {t ∈ Icc (0 : ℝ) 1 | γ t ∈ F.domPhi} :=
          ⟨left_mem_Icc.mpr zero_le_one, by simpa [γ] using hy_mem⟩
        have hS_ne : {t ∈ Icc (0 : ℝ) 1 | γ t ∈ F.domPhi}.Nonempty := ⟨0, h0_mem⟩
        have hS_bdd : BddAbove {t ∈ Icc (0 : ℝ) 1 | γ t ∈ F.domPhi} :=
          ⟨1, fun _ ht ↦ ht.1.2⟩
        let t₀ := sSup {t ∈ Icc (0 : ℝ) 1 | γ t ∈ F.domPhi}
        have ht₀_mem : t₀ ∈ Icc (0 : ℝ) 1 := by
          refine ⟨le_trans (left_mem_Icc.mpr zero_le_one).1 (le_csSup hS_bdd h0_mem),
            csSup_le hS_ne fun _ ht ↦ ht.1.2⟩
        have ht₀_fr : γ t₀ ∈ frontier F.domPhi := by
          refine ⟨?_, ?_⟩
          · have hmem_cl : t₀ ∈ closure {t ∈ Icc (0 : ℝ) 1 | γ t ∈ F.domPhi} :=
              csSup_mem_closure hS_ne hS_bdd
            have himg : γ t₀ ∈ closure (γ '' {t ∈ Icc (0 : ℝ) 1 | γ t ∈ F.domPhi}) :=
              hγ_cont.continuousOn.image_closure (mem_image_of_mem γ hmem_cl)
            have himg_sub : γ '' {t ∈ Icc (0 : ℝ) 1 | γ t ∈ F.domPhi} ⊆ F.domPhi := by
              rintro _ ⟨t, ht, rfl⟩; exact ht.2
            exact closure_mono himg_sub himg
          · rw [F.isOpen_domPhi.interior_eq]
            intro h_in
            have hopen : IsOpen (γ ⁻¹' F.domPhi) := F.isOpen_domPhi.preimage hγ_cont
            obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen t₀ h_in
            have ht₀_lt : t₀ < 1 := by
              rcases ht₀_mem.2.eq_or_lt with h1 | hlt
              · have : γ 1 = z n := by simp [γ]
                rw [h1, this] at h_in
                exact absurd h_in (hz_not n)
              · exact hlt
            let t₁ := min 1 (t₀ + r / 2)
            have ht₁_mem : t₁ ∈ {t ∈ Icc (0 : ℝ) 1 | γ t ∈ F.domPhi} := by
              refine ⟨⟨ht₀_mem.1.trans (le_min ht₀_lt.le (by linarith)), min_le_left _ _⟩,
                hball (Metric.mem_ball.mpr ?_)⟩
              rw [Real.dist_eq, abs_lt]
              constructor
              · linarith [le_min ht₀_lt.le (by linarith : t₀ ≤ t₀ + r / 2)]
              · linarith [min_le_right 1 (t₀ + r / 2)]
            have ht₁_le : t₁ ≤ t₀ := le_csSup hS_bdd ht₁_mem
            have : t₀ < t₁ := lt_min ht₀_lt (by linarith)
            linarith
        have hdist_le : dist (y n) (γ t₀) ≤ 1 / ((n : ℝ) + 1) := by
          have hsub : y n - γ t₀ = (-t₀) • (z n - y n) := by
            simp only [γ]; rw [sub_smul, one_smul, smul_sub, neg_smul, neg_smul]; abel
          rw [dist_eq_norm, hsub]
          rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht₀_mem.1]
          calc t₀ * ‖z n - y n‖ ≤ 1 * ‖z n - y n‖ :=
                mul_le_mul_of_nonneg_right ht₀_mem.2 (norm_nonneg _)
            _ = dist (z n) (y n) := by rw [one_mul, dist_eq_norm]
            _ ≤ 1 / ((n : ℝ) + 1) := Metric.mem_closedBall.mp (hz_ball n)
        exact (Metric.infEDist_le_edist_of_mem ht₀_fr).trans
          (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hdist_le)
    have htop := F.tendsto_action_atTop_of_tendsto_infEDist
      (fun n ↦ F.mem_domAction_of_action_le (hy_le n)) htend
    obtain ⟨n, hn⟩ := (htop.eventually (Ioi_mem_nhds (EReal.coe_lt_top M))).exists
    exact absurd (hn.trans_le (hy_le n)) (lt_irrefl _)
  · rw [not_nonempty_iff_eq_empty] at hfr
    have hdom_univ : F.domPhi = univ := by
      have hclopen : IsClopen F.domPhi := ⟨by
        rw [← frontier_subset_iff_isClosed, hfr]; exact empty_subset _, F.isOpen_domPhi⟩
      obtain ⟨x₀, hx₀⟩ := F.nonempty_dom
      exact hclopen.eq_univ ⟨x₀, hx₀.2⟩
    exact ⟨1, one_pos, fun _ _ _ _ ↦ hdom_univ ▸ mem_univ _⟩

end SzulkinFunctional

end SzulkinFunctionalDef

/-! ### Critical points, Palais–Smale sequences, and weak Palais–Smale -/

section CriticalAndPS

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A point `x` is a *Szulkin critical point* of `F` if `x ∈ F.domAction` and
`F.psi x ≤ clarkeDirDeriv F.phiFun x (z - x) + F.psi z` for all `z : X`. -/
def IsSzulkinCriticalPoint (F : SzulkinFunctional X) (x : X) : Prop :=
  x ∈ F.domAction ∧ ∀ z : X,
    F.psi x ≤ (clarkeDirDeriv F.phiFun x (z - x) : EReal) + F.psi z

/-- Definitional formula for `TauCeti.IsSzulkinCriticalPoint`. -/
theorem isSzulkinCriticalPoint_def (F : SzulkinFunctional X) (x : X) :
    IsSzulkinCriticalPoint F x = (x ∈ F.domAction ∧ ∀ z : X,
      F.psi x ≤ (clarkeDirDeriv F.phiFun x (z - x) : EReal) + F.psi z) := rfl

/-- Simp characterization of `TauCeti.IsSzulkinCriticalPoint`. -/
@[simp, grind =]
theorem isSzulkinCriticalPoint_iff {F : SzulkinFunctional X} {x : X} :
    IsSzulkinCriticalPoint F x ↔ x ∈ F.domAction ∧ ∀ z : X,
      F.psi x ≤ (clarkeDirDeriv F.phiFun x (z - x) : EReal) + F.psi z := Iff.rfl

/-- Real-valued characterization of `TauCeti.IsSzulkinCriticalPoint` over `z ∈ F.domPsi`. -/
theorem isSzulkinCriticalPoint_iff_real {F : SzulkinFunctional X} {x : X} :
    IsSzulkinCriticalPoint F x ↔ x ∈ F.domAction ∧ ∀ z ∈ F.domPsi,
      0 ≤ clarkeDirDeriv F.phiFun x (z - x) + (F.psi z).toReal - (F.psi x).toReal := by
  refine ⟨fun ⟨hx, h⟩ ↦ ⟨hx, fun z hz ↦ ?_⟩,
    fun ⟨hx, h⟩ ↦ ⟨hx, fun z ↦ ?_⟩⟩
  · have hzx := h z
    rw [F.psi_eq_coe_toReal hx.1, F.psi_eq_coe_toReal hz, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hzx
    linarith
  · by_cases hz : z ∈ F.domPsi
    · have hzr := h z hz
      rw [F.psi_eq_coe_toReal hx.1, F.psi_eq_coe_toReal hz, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      linarith
    · have htop : F.psi z = ⊤ := by
        simpa [SzulkinFunctional.domPsi_def, not_lt_top_iff] using hz
      rw [htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top

/-- When `F.psi` vanishes identically, `IsSzulkinCriticalPoint` reduces to `0 ∈ clarkeSubdiff`. -/
theorem isSzulkinCriticalPoint_iff_zero_mem_clarkeSubdiff {F : SzulkinFunctional X}
    (hpsi : F.psi = 0) {x : X} :
    IsSzulkinCriticalPoint F x ↔
      x ∈ F.domPhi ∧ (0 : X →L[ℝ] ℝ) ∈ clarkeSubdiff F.phiFun x := by
  simp only [isSzulkinCriticalPoint_iff, SzulkinFunctional.mem_domAction_iff, hpsi, Pi.zero_apply,
    EReal.zero_lt_top, true_and, add_zero, EReal.coe_nonneg, mem_clarkeSubdiff_iff, zero_apply]
  refine ⟨fun ⟨hx, h⟩ ↦ ⟨hx, fun u ↦ by simpa using h (x + u)⟩,
    fun ⟨hx, h⟩ ↦ ⟨hx, fun z ↦ h (z - x)⟩⟩

/-- A sequence `x : ℕ → X` is a *Szulkin Palais–Smale sequence* at real level `c` if
`x n ∈ F.domAction`, `F.action (x n) → c`, and there exists `εₙ → 0⁺` such that
`F.psi (x n) ≤ clarkeDirDeriv F.phiFun (x n) (z - x n) + F.psi z + εₙ * ‖z - x n‖` for all
`n, z`. -/
def IsSzulkinPSSeq (F : SzulkinFunctional X) (c : ℝ) (x : ℕ → X) : Prop :=
  Tendsto (fun n ↦ F.action (x n)) atTop (𝓝 (c : EReal)) ∧
    ∃ eps : ℕ → ℝ, (∀ n, 0 ≤ eps n) ∧ Tendsto eps atTop (𝓝 0) ∧
      ∀ n, x n ∈ F.domAction ∧ ∀ z : X,
        F.psi (x n) ≤ (clarkeDirDeriv F.phiFun (x n) (z - x n) : EReal) +
          F.psi z + ((eps n * ‖z - x n‖ : ℝ) : EReal)

/-- Definitional formula for `TauCeti.IsSzulkinPSSeq`. -/
theorem isSzulkinPSSeq_def (F : SzulkinFunctional X) (c : ℝ) (x : ℕ → X) :
    IsSzulkinPSSeq F c x = (Tendsto (fun n ↦ F.action (x n)) atTop (𝓝 (c : EReal)) ∧
      ∃ eps : ℕ → ℝ, (∀ n, 0 ≤ eps n) ∧ Tendsto eps atTop (𝓝 0) ∧
        ∀ n, x n ∈ F.domAction ∧ ∀ z : X,
          F.psi (x n) ≤ (clarkeDirDeriv F.phiFun (x n) (z - x n) : EReal) +
            F.psi z + ((eps n * ‖z - x n‖ : ℝ) : EReal)) := rfl

@[simp, grind =]
theorem isSzulkinPSSeq_iff {F : SzulkinFunctional X} {c : ℝ} {x : ℕ → X} :
    IsSzulkinPSSeq F c x ↔ Tendsto (fun n ↦ F.action (x n)) atTop (𝓝 (c : EReal)) ∧
      ∃ eps : ℕ → ℝ, (∀ n, 0 ≤ eps n) ∧ Tendsto eps atTop (𝓝 0) ∧
        ∀ n, x n ∈ F.domAction ∧ ∀ z : X,
          F.psi (x n) ≤ (clarkeDirDeriv F.phiFun (x n) (z - x n) : EReal) +
            F.psi z + ((eps n * ‖z - x n‖ : ℝ) : EReal) := Iff.rfl

/-- Subsequence stability of `TauCeti.IsSzulkinPSSeq`. -/
theorem IsSzulkinPSSeq.comp_strictMono {F : SzulkinFunctional X} {c : ℝ} {x : ℕ → X}
    (hx : IsSzulkinPSSeq F c x) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsSzulkinPSSeq F c (x ∘ φ) := by
  obtain ⟨ht, eps, heps0, heps, hall⟩ := hx
  exact ⟨ht.comp hφ.tendsto_atTop, eps ∘ φ, fun n ↦ heps0 (φ n),
    heps.comp hφ.tendsto_atTop, fun n ↦ hall (φ n)⟩

/-- `F` satisfies the *weak Palais–Smale condition* at level `c : ℝ` relative to
`ι : X →L[ℝ] Y` if every Szulkin Palais–Smale sequence at level `c` admits a subsequence
converging in `Y` under `ι` to `ι x⋆` for some critical point `x⋆` with
`F.action x⋆ = c`. -/
def IsWeakPalaisSmaleAt (F : SzulkinFunctional X) (ι : X →L[ℝ] Y) (c : ℝ) : Prop :=
  ∀ x : ℕ → X, IsSzulkinPSSeq F c x →
    ∃ xstar : X, IsSzulkinCriticalPoint F xstar ∧ F.action xstar = (c : EReal) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k ↦ ι (x (φ k))) atTop (𝓝 (ι xstar))

/-- Definitional formula for `TauCeti.IsWeakPalaisSmaleAt`. -/
theorem isWeakPalaisSmaleAt_def (F : SzulkinFunctional X) (ι : X →L[ℝ] Y) (c : ℝ) :
    IsWeakPalaisSmaleAt F ι c = (∀ x : ℕ → X, IsSzulkinPSSeq F c x →
      ∃ xstar : X, IsSzulkinCriticalPoint F xstar ∧ F.action xstar = (c : EReal) ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Tendsto (fun k ↦ ι (x (φ k))) atTop (𝓝 (ι xstar))) := rfl

@[simp, grind =]
theorem isWeakPalaisSmaleAt_iff {F : SzulkinFunctional X} {ι : X →L[ℝ] Y} {c : ℝ} :
    IsWeakPalaisSmaleAt F ι c ↔ ∀ x : ℕ → X, IsSzulkinPSSeq F c x →
      ∃ xstar : X, IsSzulkinCriticalPoint F xstar ∧ F.action xstar = (c : EReal) ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Tendsto (fun k ↦ ι (x (φ k))) atTop (𝓝 (ι xstar)) := Iff.rfl

end CriticalAndPS

end TauCeti
