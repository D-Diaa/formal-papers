module

public import PaperLib.Geometry.StrebelDessinModuli.ClosedTrajectoryObstruction
public import PaperLib.Geometry.StrebelDessinModuli.FlatChartOps

/-!
# Unit-Speed Regular Critical Trajectories for Strebel Differentials

Properties of unit-speed regular critical trajectories (`IsRegularTraj`) avoiding a finite marked
vertex set `V`: translation, reversal, gluing, uniqueness from a germ, constant side-pole data with
linear phase rotation (`IsRegularTraj.side_data`), uniform circumference length bound
(`IsRegularTraj.length_le`), and injectivity (`IsRegularTraj.injOn`).

## Main declarations

* `TauCeti.RiemannSurface.IsRegularTraj`.
* `TauCeti.RiemannSurface.IsRegularTraj.side_data`,
  `TauCeti.RiemannSurface.IsRegularTraj.length_le`,
  `TauCeti.RiemannSurface.IsRegularTraj.injOn`.
-/

@[expose] public noncomputable section

open Filter IsManifold Set Topology Metric
open scoped Manifold

namespace TauCeti.RiemannSurface

section RegularTrajectories

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A unit-speed regular critical trajectory on `(a, b)` avoiding a finite marked set `V`:
every `γ t` (`t ∈ (a, b)`) lies in `W.criticalSet \ V` and admits a local flat chart
(`q.coeff e ≡ 1`) in which `γ (t + s) = e.symm (s : ℂ)` locally. -/
def IsRegularTraj {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    (W : StrebelWitness q P L) (V : Finset X) (a b : ℝ) (γ : ℝ → X) : Prop :=
  ∀ t ∈ Set.Ioo a b,
    γ t ∈ W.criticalSet ∧ γ t ∉ V ∧
    ∃ (r : ℝ) (e : OpenPartialHomeomorph X ℂ),
      0 < r ∧ e ∈ maximalAtlas 𝓘(ℂ) 1 X ∧ γ t ∈ e.source ∧ e (γ t) = 0 ∧
      e.target = Metric.ball 0 r ∧ e.source ⊆ (P : Set X)ᶜ ∧
      (∀ w ∈ Metric.ball (0 : ℂ) r, q.coeff e w = 1) ∧
      (∀ s : ℝ, |s| < r → t + s ∈ Set.Ioo a b → γ (t + s) = e.symm (s : ℂ))

/-- Definitional characterization of `IsRegularTraj`. -/
@[simp] theorem isRegularTraj_iff {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    (W : StrebelWitness q P L) (V : Finset X) (a b : ℝ) (γ : ℝ → X) :
    IsRegularTraj W V a b γ ↔
      ∀ t ∈ Set.Ioo a b,
        γ t ∈ W.criticalSet ∧ γ t ∉ V ∧
        ∃ (r : ℝ) (e : OpenPartialHomeomorph X ℂ),
          0 < r ∧ e ∈ maximalAtlas 𝓘(ℂ) 1 X ∧ γ t ∈ e.source ∧ e (γ t) = 0 ∧
          e.target = Metric.ball 0 r ∧ e.source ⊆ (P : Set X)ᶜ ∧
          (∀ w ∈ Metric.ball (0 : ℂ) r, q.coeff e w = 1) ∧
          (∀ s : ℝ, |s| < r → t + s ∈ Set.Ioo a b → γ (t + s) = e.symm (s : ℂ)) := Iff.rfl

/-- An `IsRegularTraj` restricts to any subinterval. -/
theorem IsRegularTraj.mono {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    {W : StrebelWitness q P L} {V : Finset X} {a b a' b' : ℝ} {γ : ℝ → X}
    (hγ : IsRegularTraj W V a b γ) (ha : a ≤ a') (hb : b' ≤ b) :
    IsRegularTraj W V a' b' γ := fun t ht ↦ by
  have ht' : t ∈ Set.Ioo a b := ⟨lt_of_le_of_lt ha ht.1, lt_of_lt_of_le ht.2 hb⟩
  obtain ⟨hc, hv, r, e, hr, hmax, hsrc, he0, htgt, hpol, hcoeff, hloc⟩ := hγ t ht'
  exact ⟨hc, hv, r, e, hr, hmax, hsrc, he0, htgt, hpol, hcoeff,
    fun s hs hts ↦ hloc s hs ⟨lt_of_le_of_lt ha hts.1, lt_of_lt_of_le hts.2 hb⟩⟩

/-- Translating time preserves `IsRegularTraj`. -/
theorem IsRegularTraj.shift {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    {W : StrebelWitness q P L} {V : Finset X} {a b c : ℝ} {γ : ℝ → X}
    (hγ : IsRegularTraj W V a b γ) :
    IsRegularTraj W V (a - c) (b - c) (fun t ↦ γ (t + c)) := fun t ht ↦ by
  have htc : t + c ∈ Set.Ioo a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨hc, hv, r, e, hr, hmax, hsrc, he0, htgt, hpol, hcoeff, hloc⟩ := hγ (t + c) htc
  refine ⟨hc, hv, r, e, hr, hmax, hsrc, he0, htgt, hpol, hcoeff, fun s hs hts ↦ ?_⟩
  have h1 := hloc s hs ⟨by linarith [hts.1], by linarith [hts.2]⟩
  rwa [show t + c + s = t + s + c by ring] at h1

/-- Reversing time `t ↦ γ (c - t)` preserves `IsRegularTraj` (using `negChart`). -/
theorem IsRegularTraj.rev [IsManifold 𝓘(ℂ) 1 X]
    {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    {W : StrebelWitness q P L} {V : Finset X} {a b c : ℝ} {γ : ℝ → X}
    (hγ : IsRegularTraj W V a b γ) :
    IsRegularTraj W V (c - b) (c - a) (fun t ↦ γ (c - t)) := fun t ht ↦ by
  have hct : c - t ∈ Set.Ioo a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨hc, hv, r, e, hr, hmax, hsrc, he0, htgt, hpol, hcoeff, hloc⟩ := hγ (c - t) hct
  refine ⟨hc, hv, r, negChart e, hr, negChart_mem_maximalAtlas hmax, by simpa using hsrc,
    by simp [he0], negChart_target htgt, by simpa using hpol, ?_, ?_⟩
  · intro w hw
    have hw_t : w ∈ (negChart e).target := (negChart_target htgt).symm ▸ hw
    rw [coeff_negChart q hmax hw_t]
    exact hcoeff (-w) (by simpa [mem_ball_zero_iff] using hw)
  · intro s hs hts
    have h1 := hloc (-s) (by rwa [abs_neg]) ⟨by linarith [hts.2], by linarith [hts.1]⟩
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h1

/-- An `IsRegularTraj` is continuous on `(a, b)`. -/
theorem IsRegularTraj.continuousOn {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    {W : StrebelWitness q P L} {V : Finset X} {a b : ℝ} {γ : ℝ → X}
    (hγ : IsRegularTraj W V a b γ) : ContinuousOn γ (Set.Ioo a b) := fun t ht ↦ by
  obtain ⟨_, _, r, e, hr, _, _, _, htgt, _, _, hloc⟩ := hγ t ht
  let δ : ℝ := min r (min (t - a) (b - t))
  have hδ_pos : 0 < δ := lt_min hr (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2))
  have hcont : ContinuousAt (fun u : ℝ ↦ e.symm ((u - t : ℝ) : ℂ)) t := by
    have h1 : ContinuousAt (fun u : ℝ ↦ ((u - t : ℝ) : ℂ)) t :=
      Complex.continuous_ofReal.continuousAt.comp (continuous_id.sub continuous_const).continuousAt
    have h2 : ContinuousAt e.symm ((fun u : ℝ ↦ ((u - t : ℝ) : ℂ)) t) := by
      dsimp only; rw [sub_self, Complex.ofReal_zero]
      exact e.continuousAt_symm (htgt.symm ▸ Metric.mem_ball_self hr)
    exact ContinuousAt.comp (g := e.symm) (f := fun u : ℝ ↦ ((u - t : ℝ) : ℂ)) h2 h1
  have hev : γ =ᶠ[𝓝 t] fun u : ℝ ↦ e.symm ((u - t : ℝ) : ℂ) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)] with u hu
    have hdist : |u - t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hu
    have hsr : |u - t| < r := lt_of_lt_of_le hdist (min_le_left _ _)
    have hmem : t + (u - t) ∈ Set.Ioo a b := by
      rw [add_sub_cancel]
      have h1 := lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_left _ _))
      have h2 := lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_right _ _))
      exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h2).2]⟩
    simpa [add_sub_cancel] using hloc (u - t) hsr hmem
  exact (hcont.congr hev.symm).continuousWithinAt

/-- Gluing two `IsRegularTraj` curves that agree on an overlapping open interval `(b, c)`. -/
theorem IsRegularTraj.glue [IsManifold 𝓘(ℂ) 1 X]
    {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    {W : StrebelWitness q P L} {V : Finset X} {a b c d : ℝ} {γ₁ γ₂ : ℝ → X}
    (hbc : b < c) (h₁ : IsRegularTraj W V a c γ₁) (h₂ : IsRegularTraj W V b d γ₂)
    (heq : Set.EqOn γ₁ γ₂ (Set.Ioo b c)) :
    IsRegularTraj W V a d (fun t ↦ if t < c then γ₁ t else γ₂ t) := fun t ht ↦ by
  dsimp only
  by_cases htc : t < c
  · have ht1 : t ∈ Set.Ioo a c := ⟨ht.1, htc⟩
    obtain ⟨hc, hv, r, e, hr, hmax, hsrc, he0, htgt, hpol, hcoeff, hloc⟩ := h₁ t ht1
    let δ : ℝ := min r (c - t)
    have hδ_pos : 0 < δ := lt_min hr (sub_pos.mpr htc)
    let er := restrBallChart e δ
    have her_tgt : er.target = Metric.ball 0 δ := restrBallChart_target htgt (min_le_left _ _)
    simp only [htc, ↓reduceIte]
    refine ⟨hc, hv, δ, er, hδ_pos, ?_, ?_, ?_, her_tgt, ?_, ?_, ?_⟩
    · exact restrBallChart_mem_maximalAtlas hmax δ
    · exact ⟨hsrc, by
        change e (γ₁ t) ∈ Metric.ball 0 δ; rw [he0]; exact Metric.mem_ball_self hδ_pos⟩
    · exact he0
    · exact (restrBallChart_source_subset e δ).trans hpol
    · intro w hw
      have h1 := coeff_restrBallChart q hmax (her_tgt.symm ▸ hw)
      exact h1.trans (hcoeff w (Metric.ball_subset_ball (min_le_left _ _) hw))
    · intro s hs hts
      have hltc : t + s < c := by
        have := lt_of_lt_of_le hs (min_le_right _ _); linarith [(abs_lt.mp this).2]
      simp only [hltc, ↓reduceIte]
      exact hloc s (lt_of_lt_of_le hs (min_le_left _ _)) ⟨hts.1, hltc⟩
  · have ht2 : t ∈ Set.Ioo b d := ⟨lt_of_lt_of_le hbc (not_lt.mp htc), ht.2⟩
    obtain ⟨hc, hv, r, e, hr, hmax, hsrc, he0, htgt, hpol, hcoeff, hloc⟩ := h₂ t ht2
    let δ : ℝ := min r (t - b)
    have hδ_pos : 0 < δ := lt_min hr (sub_pos.mpr ht2.1)
    let er := restrBallChart e δ
    have her_tgt : er.target = Metric.ball 0 δ := restrBallChart_target htgt (min_le_left _ _)
    simp only [htc, ↓reduceIte]
    refine ⟨hc, hv, δ, er, hδ_pos, ?_, ?_, ?_, her_tgt, ?_, ?_, ?_⟩
    · exact restrBallChart_mem_maximalAtlas hmax δ
    · exact ⟨hsrc, by
        change e (γ₂ t) ∈ Metric.ball 0 δ; rw [he0]; exact Metric.mem_ball_self hδ_pos⟩
    · exact he0
    · exact (restrBallChart_source_subset e δ).trans hpol
    · intro w hw
      have h1 := coeff_restrBallChart q hmax (her_tgt.symm ▸ hw)
      exact h1.trans (hcoeff w (Metric.ball_subset_ball (min_le_left _ _) hw))
    · intro s hs hts
      have hgtb : b < t + s := by
        have := lt_of_lt_of_le hs (min_le_right _ _); linarith [(abs_lt.mp this).1]
      have h2 := hloc s (lt_of_lt_of_le hs (min_le_left _ _)) ⟨hgtb, hts.2⟩
      split_ifs with hltc
      · exact (heq ⟨hgtb, hltc⟩).trans h2
      · exact h2

/-- Two `IsRegularTraj` curves on `(a, b)` that agree on a neighborhood of some `t₀ ∈ (a, b)`
agree everywhere on `(a, b)`. -/
theorem IsRegularTraj.eqOn_of_eventuallyEq [T2Space X]
    {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    {W : StrebelWitness q P L} {V : Finset X} {a b t₀ : ℝ} {γ₁ γ₂ : ℝ → X}
    (h₁ : IsRegularTraj W V a b γ₁) (h₂ : IsRegularTraj W V a b γ₂)
    (ht₀ : t₀ ∈ Set.Ioo a b) (hev : γ₁ =ᶠ[𝓝 t₀] γ₂) :
    Set.EqOn γ₁ γ₂ (Set.Ioo a b) := by
  let A : Set ℝ := {t ∈ Set.Ioo a b | γ₁ =ᶠ[𝓝 t] γ₂}
  have hsub := subset_of_isPreconnected_clopen (S := Set.Ioo a b) (A := A)
    isPreconnected_Ioo (fun _ ht ↦ ht.1) ⟨ht₀, hev⟩
    (fun t ht ↦ by
      obtain ⟨U, hUeq, hUopen, htU⟩ := _root_.eventually_nhds_iff.mp ht.2
      exact ⟨U, hUopen, htU, fun s ⟨hsI, hsU⟩ ↦
        ⟨hsI, Filter.eventually_of_mem (hUopen.mem_nhds hsU) hUeq⟩⟩)
    (fun t ht hcl ↦ by
      have hγeq : γ₁ t = γ₂ t := by
        by_contra hne
        obtain ⟨U₁, U₂, hU₁, hU₂, hx₁, hx₂, hdisj⟩ := t2_separation hne
        have hopen1 : IsOpen (Set.Ioo a b ∩ γ₁ ⁻¹' U₁) :=
          h₁.continuousOn.isOpen_inter_preimage isOpen_Ioo hU₁
        have hopen2 : IsOpen (Set.Ioo a b ∩ γ₂ ⁻¹' U₂) :=
          h₂.continuousOn.isOpen_inter_preimage isOpen_Ioo hU₂
        obtain ⟨s, ⟨⟨_, hs1⟩, ⟨_, hs2⟩⟩, hsA⟩ :=
          mem_closure_iff.mp hcl _ (hopen1.inter hopen2) ⟨⟨ht, hx₁⟩, ⟨ht, hx₂⟩⟩
        exact Set.disjoint_left.mp hdisj hs1 (hsA.2.self_of_nhds ▸ hs2)
      obtain ⟨_, _, r₁, e₁, hr₁, hmax₁, hsrc₁, he₁0, htgt₁, _, hc₁, hloc₁⟩ := h₁ t ht
      obtain ⟨_, _, r₂, e₂, hr₂, hmax₂, hsrc₂, he₂0, htgt₂, _, hc₂, hloc₂⟩ := h₂ t ht
      rw [← hγeq] at hsrc₂ he₂0
      obtain ⟨δ, hδ_pos, hδ_le, hpm⟩ := flatChart_transition_eq_self_or_neg hr₁ hr₂ hmax₁ hmax₂
        hsrc₁ hsrc₂ he₁0 he₂0 htgt₁ htgt₂ hc₁ hc₂
      let η : ℝ := min δ (min (t - a) (b - t))
      have hη_pos : 0 < η := lt_min hδ_pos (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2))
      rcases hpm with hplus | hminus
      · refine ⟨ht, ?_⟩
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη_pos)] with u hu
        have hdist : |u - t| < η := by simpa [Metric.mem_ball, Real.dist_eq] using hu
        have hδu : |u - t| < δ := lt_of_lt_of_le hdist (min_le_left _ _)
        have huI : t + (u - t) ∈ Set.Ioo a b := by
          rw [add_sub_cancel]
          have h1 := lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_left _ _))
          have h2 := lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_right _ _))
          exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h2).2]⟩
        have h1 := hloc₁ (u - t) (lt_of_lt_of_le hδu (le_trans hδ_le (min_le_left _ _))) huI
        have h2 := hloc₂ (u - t) (lt_of_lt_of_le hδu (le_trans hδ_le (min_le_right _ _))) huI
        rw [add_sub_cancel] at h1 h2
        rw [h1, h2, hplus ((u - t : ℝ) : ℂ)
          (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hδu)]
      · exfalso
        obtain ⟨s, hsball, hsA⟩ := mem_closure_iff.mp hcl _ Metric.isOpen_ball
          (Metric.mem_ball_self hη_pos)
        obtain ⟨U, hUeq, hUopen, hsU⟩ := _root_.eventually_nhds_iff.mp hsA.2
        obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hUopen s hsU
        have hdist_s : |s - t| < η := by simpa [Metric.mem_ball, Real.dist_eq] using hsball
        let u : ℝ := if s = t then s + min (ε / 2) (η / 2) else s
        have hu_ne : u ≠ t := by
          dsimp only [u]; split_ifs with hst
          · have hpos : 0 < min (ε / 2) (η / 2) := lt_min (half_pos hε_pos) (half_pos hη_pos)
            linarith
          · exact hst
        have hu_eq : γ₁ u = γ₂ u := hUeq u (hε_sub (by
          dsimp only [u]; split_ifs
          · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left,
              abs_of_pos (lt_min (half_pos hε_pos) (half_pos hη_pos))]
            exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos)
          · exact Metric.mem_ball_self hε_pos))
        have hu_dist : |u - t| < η := by
          dsimp only [u]; split_ifs with hst
          · rw [hst, add_sub_cancel_left,
              abs_of_pos (lt_min (half_pos hε_pos) (half_pos hη_pos))]
            exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη_pos)
          · exact hdist_s
        have hδu : |u - t| < δ := lt_of_lt_of_le hu_dist (min_le_left _ _)
        have huI : t + (u - t) ∈ Set.Ioo a b := by
          rw [add_sub_cancel]
          have h1 := lt_of_lt_of_le hu_dist (le_trans (min_le_right _ _) (min_le_left _ _))
          have h2 := lt_of_lt_of_le hu_dist (le_trans (min_le_right _ _) (min_le_right _ _))
          exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h2).2]⟩
        have h1 := hloc₁ (u - t) (lt_of_lt_of_le hδu (le_trans hδ_le (min_le_left _ _))) huI
        have h2 := hloc₂ (u - t) (lt_of_lt_of_le hδu (le_trans hδ_le (min_le_right _ _))) huI
        rw [add_sub_cancel] at h1 h2
        rw [h1, h2, hminus ((u - t : ℝ) : ℂ)
          (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hδu)] at hu_eq
        have h1b : ((u - t : ℝ) : ℂ) ∈ e₁.target := by
          rw [htgt₁, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
          exact lt_of_lt_of_le hδu (le_trans hδ_le (min_le_left _ _))
        have h2b : -((u - t : ℝ) : ℂ) ∈ e₁.target := by
          rw [htgt₁, mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_eq_abs]
          exact lt_of_lt_of_le hδu (le_trans hδ_le (min_le_left _ _))
        have hce : ((u - t : ℝ) : ℂ) = -((u - t : ℝ) : ℂ) := e₁.symm.injOn h1b h2b hu_eq
        have hre := congrArg Complex.re hce
        simp only [Complex.ofReal_re, Complex.neg_re] at hre
        exact hu_ne (by linarith))
  exact fun t ht ↦ (hsub ht).2.self_of_nhds

/-- Two flat charts matching the same `IsRegularTraj` at the same time `t ∈ (a, b)` agree on
`Metric.ball 0 (min r₁ r₂)`. -/
theorem IsRegularTraj.charts_eq_symm [T2Space X] [IsManifold 𝓘(ℂ) 1 X]
    {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    {W : StrebelWitness q P L} {V : Finset X} {a b t : ℝ} {γ : ℝ → X}
    (_hγ : IsRegularTraj W V a b γ)
    (ht : t ∈ Set.Ioo a b) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {e₁ e₂ : OpenPartialHomeomorph X ℂ}
    (hmax₁ : e₁ ∈ maximalAtlas 𝓘(ℂ) 1 X) (hmax₂ : e₂ ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (hsrc₁ : γ t ∈ e₁.source) (hsrc₂ : γ t ∈ e₂.source)
    (he₁0 : e₁ (γ t) = 0) (he₂0 : e₂ (γ t) = 0)
    (htgt₁ : e₁.target = Metric.ball 0 r₁) (htgt₂ : e₂.target = Metric.ball 0 r₂)
    (hc₁ : ∀ w ∈ Metric.ball (0 : ℂ) r₁, q.coeff e₁ w = 1)
    (hc₂ : ∀ w ∈ Metric.ball (0 : ℂ) r₂, q.coeff e₂ w = 1)
    (hloc₁ : ∀ s : ℝ, |s| < r₁ → t + s ∈ Set.Ioo a b → γ (t + s) = e₁.symm (s : ℂ))
    (hloc₂ : ∀ s : ℝ, |s| < r₂ → t + s ∈ Set.Ioo a b → γ (t + s) = e₂.symm (s : ℂ)) :
    ∀ w ∈ Metric.ball (0 : ℂ) (min r₁ r₂), e₂.symm w = e₁.symm w := by
  obtain ⟨δ, hδ_pos, hδ_le, hpm⟩ := flatChart_transition_eq_self_or_neg hr₁ hr₂ hmax₁ hmax₂
    hsrc₁ hsrc₂ he₁0 he₂0 htgt₁ htgt₂ hc₁ hc₂
  have hplus : ∀ w ∈ Metric.ball (0 : ℂ) δ, e₂.symm w = e₁.symm w := by
    rcases hpm with h | hm
    · exact h
    · exfalso
      let u : ℝ := min δ (min (t - a) (b - t)) / 2
      have hu_pos : 0 < u := by
        have h1 : 0 < min (t - a) (b - t) := lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
        have h2 : 0 < min δ (min (t - a) (b - t)) := lt_min hδ_pos h1
        exact half_pos h2
      have hu_δ : |u| < δ := by
        rw [abs_of_pos hu_pos]
        exact lt_of_lt_of_le (half_lt_self (lt_min hδ_pos (lt_min (sub_pos.mpr ht.1)
          (sub_pos.mpr ht.2)))) (min_le_left _ _)
      have huI : t + u ∈ Set.Ioo a b := by
        have h1 : u < t - a := lt_of_lt_of_le (lt_of_lt_of_le (half_lt_self (lt_min hδ_pos
          (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)))) (min_le_right _ _)) (min_le_left _ _)
        have h2 : u < b - t := lt_of_lt_of_le (lt_of_lt_of_le (half_lt_self (lt_min hδ_pos
          (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)))) (min_le_right _ _)) (min_le_right _ _)
        exact ⟨by linarith, by linarith⟩
      have h1 := hloc₁ u (lt_of_lt_of_le hu_δ (le_trans hδ_le (min_le_left _ _))) huI
      have h2 := hloc₂ u (lt_of_lt_of_le hu_δ (le_trans hδ_le (min_le_right _ _))) huI
      have h3 := hm (u : ℂ)
        (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hu_δ)
      have heq : e₁.symm (u : ℂ) = e₁.symm (-(u : ℂ)) := h1.symm.trans (h2.trans h3)
      have h1b : (u : ℂ) ∈ e₁.target := by
        rw [htgt₁, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
        exact lt_of_lt_of_le hu_δ (le_trans hδ_le (min_le_left _ _))
      have h2b : -(u : ℂ) ∈ e₁.target := by
        rw [htgt₁, mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        exact lt_of_lt_of_le hu_δ (le_trans hδ_le (min_le_left _ _))
      have hce := congrArg Complex.re (e₁.symm.injOn h1b h2b heq)
      simp only [Complex.ofReal_re, Complex.neg_re] at hce
      linarith
  have hev : e₂.symm =ᶠ[𝓝 (0 : ℂ)] e₁.symm :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)) hplus
  have hmd₂ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e₂.symm (Metric.ball (0 : ℂ) (min r₁ r₂)) :=
    fun w hw ↦ (mdifferentiableAt_symm_of_mem_maximalAtlas hmax₂
      (htgt₂.symm ▸ Metric.ball_subset_ball (min_le_right _ _) hw)).mdifferentiableWithinAt
  have hmd₁ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e₁.symm (Metric.ball (0 : ℂ) (min r₁ r₂)) :=
    fun w hw ↦ (mdifferentiableAt_symm_of_mem_maximalAtlas hmax₁
      (htgt₁.symm ▸ Metric.ball_subset_ball (min_le_left _ _) hw)).mdifferentiableWithinAt
  exact eqOn_of_mdifferentiableOn_of_eventuallyEq Metric.isOpen_ball
    (convex_ball 0 (min r₁ r₂)).isPreconnected hmd₂ hmd₁
    (Metric.mem_ball_self (lt_min hr₁ hr₂)) hev

/-- Along any `IsRegularTraj W V a b γ` (`a < b`), the left and right ring-domain poles `pHi, pLo`
are constant and the boundary phases rotate linearly at rates `± 2π / L pHi, ∓ 2π / L pLo` in EVERY
admissible local flat chart along `(a, b)`. -/
theorem IsRegularTraj.side_data [T2Space X] [IsManifold 𝓘(ℂ) 1 X]
    {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    (hq : q.IsStrebelOn P L) {W : StrebelWitness q P L} {V : Finset X}
    {a b : ℝ} (hab : a < b) {γ : ℝ → X} (hγ : IsRegularTraj W V a b γ) :
    ∃ (pHi pLo : P) (CHi CLo : ℂ), ‖CHi‖ = 1 ∧ ‖CLo‖ = 1 ∧
      ∀ t ∈ Set.Ioo a b, ∀ {r : ℝ} {e : OpenPartialHomeomorph X ℂ},
        0 < r → e ∈ maximalAtlas 𝓘(ℂ) 1 X → γ t ∈ e.source → e (γ t) = 0 →
        e.target = Metric.ball 0 r → e.source ⊆ (P : Set X)ᶜ →
        (∀ w ∈ Metric.ball (0 : ℂ) r, q.coeff e w = 1) →
        (∀ s : ℝ, |s| < r → t + s ∈ Set.Ioo a b → γ (t + s) = e.symm (s : ℂ)) →
        (∀ w ∈ Metric.ball (0 : ℂ) r, 0 < w.im →
          e.symm w ∈ W.U pHi ∧
          W.ψ pHi (e.symm w) = CHi *
            Complex.exp (Complex.I * ((2 * Real.pi / L pHi.1 : ℝ) : ℂ) * ((t : ℂ) + w))) ∧
        (∀ w ∈ Metric.ball (0 : ℂ) r, w.im < 0 →
          e.symm w ∈ W.U pLo ∧
          W.ψ pLo (e.symm w) = CLo *
            Complex.exp (-Complex.I * ((2 * Real.pi / L pLo.1 : ℝ) : ℂ) * ((t : ℂ) + w))) := by
  classical
  have hex : ∀ t : Set.Ioo a b, ∃ (r : ℝ) (e : OpenPartialHomeomorph X ℂ),
      0 < r ∧ e ∈ maximalAtlas 𝓘(ℂ) 1 X ∧ γ t.1 ∈ e.source ∧ e (γ t.1) = 0 ∧
      e.target = Metric.ball 0 r ∧ e.source ⊆ (P : Set X)ᶜ ∧
      (∀ w ∈ Metric.ball (0 : ℂ) r, q.coeff e w = 1) ∧
      (∀ s : ℝ, |s| < r → t.1 + s ∈ Set.Ioo a b → γ (t.1 + s) = e.symm (s : ℂ)) :=
    fun t ↦ (hγ t.1 t.2).2.2
  let r_of : Set.Ioo a b → ℝ := fun t ↦ (hex t).choose
  let e_of : Set.Ioo a b → OpenPartialHomeomorph X ℂ := fun t ↦ (hex t).choose_spec.choose
  have hspec : ∀ t : Set.Ioo a b, 0 < r_of t ∧ e_of t ∈ maximalAtlas 𝓘(ℂ) 1 X ∧
      γ t.1 ∈ (e_of t).source ∧ e_of t (γ t.1) = 0 ∧
      (e_of t).target = Metric.ball 0 (r_of t) ∧ (e_of t).source ⊆ (P : Set X)ᶜ ∧
      (∀ w ∈ Metric.ball (0 : ℂ) (r_of t), q.coeff (e_of t) w = 1) ∧
      (∀ s : ℝ, |s| < r_of t → t.1 + s ∈ Set.Ioo a b → γ (t.1 + s) = (e_of t).symm (s : ℂ)) :=
    fun t ↦ (hex t).choose_spec.choose_spec
  have hloc : ∀ t : Set.Ioo a b,
      (∃ (pL : P) (CL : ℂ), ‖CL‖ = 1 ∧ ∀ w ∈ Metric.ball (0 : ℂ) (r_of t), 0 < w.im →
        (e_of t).symm w ∈ W.U pL ∧
        W.ψ pL ((e_of t).symm w) =
          CL * Complex.exp (Complex.I * ((2 * Real.pi / L pL.1 : ℝ) : ℂ) * w)) ∧
      (∃ (pR : P) (CR : ℂ), ‖CR‖ = 1 ∧ ∀ w ∈ Metric.ball (0 : ℂ) (r_of t), w.im < 0 →
        (e_of t).symm w ∈ W.U pR ∧
        W.ψ pR ((e_of t).symm w) =
          CR * Complex.exp (-Complex.I * ((2 * Real.pi / L pR.1 : ℝ) : ℂ) * w)) := fun t ↦ by
    have hs := hspec t
    have h := localStructure_regularCritical hq W (hγ t.1 t.2).1 hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
      hs.2.2.2.2.1 hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.1
    exact ⟨h.1, h.2.1⟩
  let p_hi : Set.Ioo a b → P := fun t ↦ (hloc t).1.choose
  let C_hi : Set.Ioo a b → ℂ := fun t ↦ (hloc t).1.choose_spec.choose
  let p_lo : Set.Ioo a b → P := fun t ↦ (hloc t).2.choose
  let C_lo : Set.Ioo a b → ℂ := fun t ↦ (hloc t).2.choose_spec.choose
  have hhi_norm : ∀ t, ‖C_hi t‖ = 1 := fun t ↦ (hloc t).1.choose_spec.choose_spec.1
  have hlo_norm : ∀ t, ‖C_lo t‖ = 1 := fun t ↦ (hloc t).2.choose_spec.choose_spec.1
  have hhi_eq : ∀ t w, w ∈ Metric.ball (0 : ℂ) (r_of t) → 0 < w.im →
      (e_of t).symm w ∈ W.U (p_hi t) ∧ W.ψ (p_hi t) ((e_of t).symm w) =
        C_hi t * Complex.exp (Complex.I * ((2 * Real.pi / L (p_hi t).1 : ℝ) : ℂ) * w) :=
    fun t ↦ (hloc t).1.choose_spec.choose_spec.2
  have hlo_eq : ∀ t w, w ∈ Metric.ball (0 : ℂ) (r_of t) → w.im < 0 →
      (e_of t).symm w ∈ W.U (p_lo t) ∧ W.ψ (p_lo t) ((e_of t).symm w) =
        C_lo t * Complex.exp (-Complex.I * ((2 * Real.pi / L (p_lo t).1 : ℝ) : ℂ) * w) :=
    fun t ↦ (hloc t).2.choose_spec.choose_spec.2
  -- Overlap compatibility between `e_of t` and `e_of t'` when `|t' - t| < r_of t`.
  have hstep : ∀ (t t' : Set.Ioo a b), |t'.1 - t.1| < r_of t →
      p_hi t' = p_hi t ∧ p_lo t' = p_lo t ∧
      C_hi t' = C_hi t *
        Complex.exp (Complex.I * ((2 * Real.pi / L (p_hi t).1 : ℝ) : ℂ) * ((t'.1 - t.1 : ℝ) : ℂ)) ∧
      C_lo t' = C_lo t *
        Complex.exp (-Complex.I * ((2 * Real.pi / L (p_lo t).1 : ℝ) : ℂ) *
          ((t'.1 - t.1 : ℝ) : ℂ)) := by
    intro t t' hdist
    let s : ℝ := t'.1 - t.1
    let δ : ℝ := min (r_of t') (r_of t - |s|)
    have hδ_pos : 0 < δ := lt_min (hspec t').1 (sub_pos.mpr hdist)
    have hball_sub : Metric.ball (s : ℂ) δ ⊆ (e_of t).target := by
      rw [(hspec t).2.2.2.2.1]
      intro z hz
      rw [mem_ball_zero_iff]
      have h1 : ‖z - (s : ℂ)‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      calc ‖z‖ = ‖(s : ℂ) + (z - (s : ℂ))‖ := by ring_nf
        _ ≤ ‖(s : ℂ)‖ + ‖z - (s : ℂ)‖ := norm_add_le _ _
        _ = |s| + ‖z - (s : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
        _ < r_of t := by linarith [min_le_right (r_of t') (r_of t - |s|)]
    let es := shiftBallChart (e_of t) (s : ℂ) δ
    have hes_tgt : es.target = Metric.ball 0 δ := shiftBallChart_target hball_sub
    have hγt'_eq : γ t'.1 = (e_of t).symm (s : ℂ) := by
      have hts : t.1 + s = t'.1 := by dsimp only [s]; ring
      have h := (hspec t).2.2.2.2.2.2.2 s hdist (hts ▸ t'.2)
      rwa [hts] at h
    have hγt'_src : γ t'.1 ∈ es.source := by
      rw [hγt'_eq]
      have h1 : (0 : ℂ) ∈ es.target := hes_tgt.symm ▸ Metric.mem_ball_self hδ_pos
      have h2 := es.map_target h1
      simpa [es, shiftBallChart_symm_apply] using h2
    have hes0 : es (γ t'.1) = 0 := by
      rw [hγt'_eq, shiftBallChart_apply,
        (e_of t).right_inv (hball_sub (Metric.mem_ball_self hδ_pos)), sub_self]
    have hce : ∀ w ∈ Metric.ball (0 : ℂ) δ, q.coeff es w = 1 := fun w hw ↦ by
      rw [coeff_shiftBallChart q (hspec t).2.1 (hes_tgt.symm ▸ hw)]
      have hws : w + (s : ℂ) ∈ Metric.ball (0 : ℂ) (r_of t) := by
        rw [← (hspec t).2.2.2.2.1]; apply hball_sub
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]; exact mem_ball_zero_iff.mp hw
      exact (hspec t).2.2.2.2.2.2.1 _ hws
    have hloce : ∀ u : ℝ, |u| < δ → t'.1 + u ∈ Set.Ioo a b → γ (t'.1 + u) = es.symm (u : ℂ) :=
      fun u hu htu ↦ by
        have hsu : |s + u| < r_of t := by
          have h1 := lt_of_lt_of_le hu (min_le_right _ _)
          calc |s + u| ≤ |s| + |u| := abs_add_le s u
            _ < r_of t := by linarith
        have htsu : t.1 + (s + u) = t'.1 + u := by dsimp only [s]; ring
        have h := (hspec t).2.2.2.2.2.2.2 (s + u) hsu (htsu ▸ htu)
        rw [htsu] at h
        refine h.trans ?_
        dsimp only [es, shiftBallChart_symm_apply]
        congr 1; push_cast; ring
    have hsymm_eq := hγ.charts_eq_symm t'.2 hδ_pos (hspec t').1
      (shiftBallChart_mem_maximalAtlas (hspec t).2.1 (s : ℂ) δ) (hspec t').2.1
      hγt'_src (hspec t').2.2.1 hes0 (hspec t').2.2.2.1 hes_tgt (hspec t').2.2.2.2.1
      hce (hspec t').2.2.2.2.2.2.1 hloce (hspec t').2.2.2.2.2.2.2
    have hmin_eq : min δ (r_of t') = δ := min_eq_left (min_le_left _ _)
    let ζhi : ℂ := Complex.I * ((δ / 2 : ℝ) : ℂ)
    let ζlo : ℂ := -Complex.I * ((δ / 2 : ℝ) : ℂ)
    have hζhi_b : ζhi ∈ Metric.ball (0 : ℂ) δ := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (half_pos hδ_pos).le]; linarith
    have hζlo_b : ζlo ∈ Metric.ball (0 : ℂ) δ := by
      rw [mem_ball_zero_iff, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (half_pos hδ_pos).le]; linarith
    have hζhi_t : ζhi + (s : ℂ) ∈ Metric.ball (0 : ℂ) (r_of t) := by
      rw [← (hspec t).2.2.2.2.1]; apply hball_sub
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]; exact mem_ball_zero_iff.mp hζhi_b
    have hζlo_t : ζlo + (s : ℂ) ∈ Metric.ball (0 : ℂ) (r_of t) := by
      rw [← (hspec t).2.2.2.2.1]; apply hball_sub
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]; exact mem_ball_zero_iff.mp hζlo_b
    have h1hi := hhi_eq t' ζhi (Metric.ball_subset_ball (min_le_left _ _) hζhi_b)
      (by simp [ζhi, half_pos hδ_pos])
    have h2hi := hhi_eq t (ζhi + (s : ℂ)) hζhi_t (by simp [ζhi, half_pos hδ_pos])
    have h1lo := hlo_eq t' ζlo (Metric.ball_subset_ball (min_le_left _ _) hζlo_b)
      (by simp [ζlo, half_pos hδ_pos])
    have h2lo := hlo_eq t (ζlo + (s : ℂ)) hζlo_t (by simp [ζlo, half_pos hδ_pos])
    have heq_hi : (e_of t').symm ζhi = (e_of t).symm (ζhi + (s : ℂ)) :=
      hsymm_eq ζhi (hmin_eq.symm ▸ hζhi_b)
    have heq_lo : (e_of t').symm ζlo = (e_of t).symm (ζlo + (s : ℂ)) :=
      hsymm_eq ζlo (hmin_eq.symm ▸ hζlo_b)
    rw [heq_hi] at h1hi
    rw [heq_lo] at h1lo
    have hp_hi_eq : p_hi t' = p_hi t := by
      by_contra hne; exact Set.disjoint_left.mp (W.pairwise_disjoint hne) h1hi.1 h2hi.1
    have hp_lo_eq : p_lo t' = p_lo t := by
      by_contra hne; exact Set.disjoint_left.mp (W.pairwise_disjoint hne) h1lo.1 h2lo.1
    refine ⟨hp_hi_eq, hp_lo_eq, ?_, ?_⟩
    · rw [hp_hi_eq] at h1hi
      have hψ := h1hi.2.symm.trans h2hi.2
      rw [add_comm ζhi (s : ℂ), mul_add, Complex.exp_add, ← mul_assoc (C_hi t)] at hψ
      exact mul_right_cancel₀ (Complex.exp_ne_zero _) hψ
    · rw [hp_lo_eq] at h1lo
      have hψ := h1lo.2.symm.trans h2lo.2
      rw [add_comm ζlo (s : ℂ), mul_add, Complex.exp_add, ← mul_assoc (C_lo t)] at hψ
      exact mul_right_cancel₀ (Complex.exp_ne_zero _) hψ
  -- Globalize from the midpoint `t₀ = (a + b) / 2 ∈ (a, b)`.
  let t₀ : Set.Ioo a b := ⟨(a + b) / 2, ⟨by linarith, by linarith⟩⟩
  let pHi : P := p_hi t₀
  let pLo : P := p_lo t₀
  let αHi : ℝ := 2 * Real.pi / L pHi.1
  let αLo : ℝ := 2 * Real.pi / L pLo.1
  let CHi : ℂ := C_hi t₀ * Complex.exp (-(Complex.I * (αHi : ℂ) * (t₀.1 : ℂ)))
  let CLo : ℂ := C_lo t₀ * Complex.exp (Complex.I * (αLo : ℂ) * (t₀.1 : ℂ))
  have hCHi_norm : ‖CHi‖ = 1 := by
    dsimp only [CHi]; rw [norm_mul, hhi_norm t₀, one_mul,
      show -(Complex.I * (αHi : ℂ) * (t₀.1 : ℂ)) = ((-(αHi * t₀.1) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hCLo_norm : ‖CLo‖ = 1 := by
    dsimp only [CLo]; rw [norm_mul, hlo_norm t₀, one_mul,
      show Complex.I * (αLo : ℂ) * (t₀.1 : ℂ) = (((αLo * t₀.1 : ℝ) : ℂ)) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hglobal : ∀ t : Set.Ioo a b, p_hi t = pHi ∧ p_lo t = pLo ∧
      C_hi t = CHi * Complex.exp (Complex.I * (αHi : ℂ) * (t.1 : ℂ)) ∧
      C_lo t = CLo * Complex.exp (-Complex.I * (αLo : ℂ) * (t.1 : ℂ)) := by
    let A : Set ℝ := {x : ℝ | ∃ hx : x ∈ Set.Ioo a b,
      p_hi ⟨x, hx⟩ = pHi ∧ p_lo ⟨x, hx⟩ = pLo ∧
      C_hi ⟨x, hx⟩ = CHi * Complex.exp (Complex.I * (αHi : ℂ) * (x : ℂ)) ∧
      C_lo ⟨x, hx⟩ = CLo * Complex.exp (-Complex.I * (αLo : ℂ) * (x : ℂ))}
    have ht₀A : t₀.1 ∈ A := by
      refine ⟨t₀.2, rfl, rfl, ?_, ?_⟩
      · dsimp only [CHi]; rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
          mul_one]
      · dsimp only [CLo]; rw [mul_assoc, ← Complex.exp_add,
          show Complex.I * (αLo : ℂ) * (t₀.1 : ℂ) + -Complex.I * (αLo : ℂ) * (t₀.1 : ℂ) = 0 by
            ring, Complex.exp_zero, mul_one]
    have hsub := subset_of_isPreconnected_clopen (S := Set.Ioo a b) (A := A) isPreconnected_Ioo
      (fun _ hx ↦ hx.1) ht₀A
      (fun x hx ↦ by
        obtain ⟨hxI, hp1, hp2, hc1, hc2⟩ := hx
        refine ⟨Metric.ball x (r_of ⟨x, hxI⟩), Metric.isOpen_ball,
          Metric.mem_ball_self (hspec ⟨x, hxI⟩).1, fun y ⟨hyI, hyb⟩ ↦ ?_⟩
        have hdist : |y - x| < r_of ⟨x, hxI⟩ := by simpa [Metric.mem_ball, Real.dist_eq] using hyb
        have hst := hstep ⟨x, hxI⟩ ⟨y, hyI⟩ hdist
        refine ⟨hyI, hst.1.trans hp1, hst.2.1.trans hp2, ?_, ?_⟩
        · rw [hst.2.2.1, hp1, hc1, mul_assoc CHi, ← Complex.exp_add]
          congr 2; dsimp only [αHi]; push_cast; ring
        · rw [hst.2.2.2, hp2, hc2, mul_assoc CLo, ← Complex.exp_add]
          congr 2; dsimp only [αLo]; push_cast; ring)
      (fun x hxI hcl ↦ by
        obtain ⟨y, hyA, hdist⟩ := Metric.mem_closure_iff.mp hcl (r_of ⟨x, hxI⟩) (hspec ⟨x, hxI⟩).1
        obtain ⟨hyI, hp1, hp2, hc1, hc2⟩ := hyA
        have hdist' : |y - x| < r_of ⟨x, hxI⟩ := by rwa [Real.dist_eq, abs_sub_comm] at hdist
        have hst := hstep ⟨x, hxI⟩ ⟨y, hyI⟩ hdist'
        have hpx : p_hi ⟨x, hxI⟩ = pHi := hst.1.symm.trans hp1
        have hpx2 : p_lo ⟨x, hxI⟩ = pLo := hst.2.1.symm.trans hp2
        refine ⟨hxI, hpx, hpx2, ?_, ?_⟩
        · have h1 := hst.2.2.1
          rw [hc1, hpx] at h1
          let e1 := Complex.exp (-(Complex.I * (αHi : ℂ) * ((y - x : ℝ) : ℂ)))
          have h2 := congrArg (fun z ↦ z * e1) h1
          dsimp only [e1, αHi] at h2 ⊢
          rw [mul_assoc CHi, ← Complex.exp_add, mul_assoc (C_hi ⟨x, hxI⟩), ← Complex.exp_add,
            add_neg_cancel, Complex.exp_zero, mul_one] at h2
          rw [← h2]; congr 2; push_cast; ring
        · have h1 := hst.2.2.2
          rw [hc2, hpx2] at h1
          let e2 := Complex.exp (-(-Complex.I * (αLo : ℂ) * ((y - x : ℝ) : ℂ)))
          have h2 := congrArg (fun z ↦ z * e2) h1
          dsimp only [e2, αLo] at h2 ⊢
          rw [mul_assoc CLo, ← Complex.exp_add, mul_assoc (C_lo ⟨x, hxI⟩), ← Complex.exp_add,
            add_neg_cancel, Complex.exp_zero, mul_one] at h2
          rw [← h2]; congr 2; push_cast; ring)
    exact fun t ↦ (hsub t.2).2
  refine ⟨pHi, pLo, CHi, CLo, hCHi_norm, hCLo_norm, ?_⟩
  intro t ht r e hr hmax hsrc he0 htgt hpol hcoeff hloc_e
  have hs := hspec ⟨t, ht⟩
  have hsymm := hγ.charts_eq_symm ht hs.1 hr hs.2.1 hmax hs.2.2.1 hsrc hs.2.2.2.1 he0
    hs.2.2.2.2.1 htgt hs.2.2.2.2.2.2.1 hcoeff hs.2.2.2.2.2.2.2 hloc_e
  have hloc' := localStructure_regularCritical hq W (hγ t ht).1 hr hmax hsrc he0 htgt hpol hcoeff
  obtain ⟨pL, CL, hCL, hLe⟩ := hloc'.1
  obtain ⟨pR, CR, hCR, hRe⟩ := hloc'.2.1
  have hgl := hglobal ⟨t, ht⟩
  let δ : ℝ := min (r_of ⟨t, ht⟩) r
  have hδ_pos : 0 < δ := lt_min hs.1 hr
  let ζhi : ℂ := Complex.I * ((δ / 2 : ℝ) : ℂ)
  let ζlo : ℂ := -Complex.I * ((δ / 2 : ℝ) : ℂ)
  have hζhi_b : ζhi ∈ Metric.ball (0 : ℂ) δ := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (half_pos hδ_pos).le]; linarith
  have hζlo_b : ζlo ∈ Metric.ball (0 : ℂ) δ := by
    rw [mem_ball_zero_iff, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (half_pos hδ_pos).le]; linarith
  have h1hi := hLe ζhi (Metric.ball_subset_ball (min_le_right _ _) hζhi_b)
    (by simp [ζhi, half_pos hδ_pos])
  have h2hi := hhi_eq ⟨t, ht⟩ ζhi (Metric.ball_subset_ball (min_le_left _ _) hζhi_b)
    (by simp [ζhi, half_pos hδ_pos])
  rw [hsymm ζhi hζhi_b] at h1hi
  have hpL_eq : pL = pHi := by
    rw [← hgl.1]; by_contra hne
    exact Set.disjoint_left.mp (W.pairwise_disjoint hne) h1hi.1 h2hi.1
  have hCL_eq : CL = C_hi ⟨t, ht⟩ := by
    rw [hpL_eq, ← hgl.1] at h1hi
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) (h1hi.2.symm.trans h2hi.2)
  have h1lo := hRe ζlo (Metric.ball_subset_ball (min_le_right _ _) hζlo_b)
    (by simp [ζlo, half_pos hδ_pos])
  have h2lo := hlo_eq ⟨t, ht⟩ ζlo (Metric.ball_subset_ball (min_le_left _ _) hζlo_b)
    (by simp [ζlo, half_pos hδ_pos])
  rw [hsymm ζlo hζlo_b] at h1lo
  have hpR_eq : pR = pLo := by
    rw [← hgl.2.1]; by_contra hne
    exact Set.disjoint_left.mp (W.pairwise_disjoint hne) h1lo.1 h2lo.1
  have hCR_eq : CR = C_lo ⟨t, ht⟩ := by
    rw [hpR_eq, ← hgl.2.1] at h1lo
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) (h1lo.2.symm.trans h2lo.2)
  refine ⟨fun w hw him ↦ ?_, fun w hw him ↦ ?_⟩
  · have h := hLe w hw him
    rw [hpL_eq, hCL_eq, hgl.2.2.1, mul_assoc, ← Complex.exp_add] at h
    refine ⟨h.1, ?_⟩
    rw [h.2]; congr 2; dsimp only [αHi]; ring
  · have h := hRe w hw him
    rw [hpR_eq, hCR_eq, hgl.2.2.2, mul_assoc, ← Complex.exp_add] at h
    refine ⟨h.1, ?_⟩
    rw [h.2]; congr 2; dsimp only [αLo]; ring

/-- Helper: if an `IsRegularTraj W V a b γ` satisfies `e₂.symm = e₁.symm` on a small ball around `0`
at two times `a < t₁ < t₂ < b`, it extends to a periodic regular trajectory on `ℝ`, contradicting
`StrebelWitness.no_closed_regular_trajectory`. -/
private theorem IsRegularTraj.not_same_germ [T2Space X] [IsManifold 𝓘(ℂ) 1 X]
    [PreconnectedSpace X] {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    (hq : q.IsStrebelOn P L) (hP : 3 ≤ P.card) {W : StrebelWitness q P L} {V : Finset X}
    {a b t₁ t₂ : ℝ} {γ : ℝ → X} (hγ : IsRegularTraj W V a b γ)
    (ht₁ : t₁ ∈ Set.Ioo a b) (ht₂ : t₂ ∈ Set.Ioo a b) (hlt : t₁ < t₂)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : t₁ - δ ∈ Set.Ioo a b) (_hδ2 : t₂ + δ ∈ Set.Ioo a b)
    (heq : ∀ s : ℝ, |s| < δ → γ (t₂ + s) = γ (t₁ + s)) : False := by
  let T : ℝ := t₂ - t₁
  have hT : 0 < T := sub_pos.mpr hlt
  let γp : ℝ → X := fun u ↦ γ (t₁ + (u - (Int.floor (u / T) : ℝ) * T))
  have hper : ∀ u : ℝ, γp (u + T) = γp u := fun u ↦ by
    dsimp only [γp]
    have hfl : Int.floor ((u + T) / T) = Int.floor (u / T) + 1 := by
      rw [add_div, div_self hT.ne', Int.floor_add_one]
    rw [hfl, Int.cast_add, Int.cast_one]; congr 1; ring
  have hrem_mem : ∀ u : ℝ, u - (Int.floor (u / T) : ℝ) * T ∈ Set.Ico 0 T := fun u ↦ by
    have h1 := Int.floor_le (u / T)
    have h2 := Int.lt_floor_add_one (u / T)
    exact ⟨by nlinarith [(le_div_iff₀ hT).mp h1], by nlinarith [(div_lt_iff₀ hT).mp h2]⟩
  have hcrit : ∀ u : ℝ, γp u ∈ W.criticalSet := fun u ↦ by
    have hr := hrem_mem u
    exact (hγ _ ⟨by linarith [ht₁.1, hr.1], by linarith [ht₂.2, hr.2]⟩).1
  refine W.no_closed_regular_trajectory hq hP hT hper hcrit ?_
  intro u
  let u₀ : ℝ := u - (Int.floor (u / T) : ℝ) * T
  have hu₀ : u₀ ∈ Set.Ico 0 T := hrem_mem u
  by_cases h0 : u₀ = 0
  · obtain ⟨_, _, r, e, hr, hmax, hsrc, he0, htgt, hpol, hcoeff, hloc⟩ := hγ t₁ ht₁
    let ρ : ℝ := min (min r δ) (min (T / 2) (min (t₁ - a) (b - t₂)))
    have hρ_pos : 0 < ρ :=
      lt_min (lt_min hr hδ) (lt_min (half_pos hT) (lt_min (sub_pos.mpr ht₁.1) (sub_pos.mpr ht₂.2)))
    let er := restrBallChart e ρ
    have her_tgt : er.target = Metric.ball 0 ρ :=
      restrBallChart_target htgt (le_trans (min_le_left _ _) (min_le_left _ _))
    have hγpu : γp u = γ t₁ := by dsimp only [γp]; change γ (t₁ + u₀) = γ t₁; rw [h0, add_zero]
    rw [hγpu]
    refine ⟨ρ, er, hρ_pos, restrBallChart_mem_maximalAtlas hmax ρ,
      ⟨hsrc, by change e (γ t₁) ∈ Metric.ball 0 ρ; rw [he0]; exact Metric.mem_ball_self hρ_pos⟩,
      he0, her_tgt,
      (restrBallChart_source_subset e ρ).trans hpol,
      fun w hw ↦ (coeff_restrBallChart q hmax (her_tgt.symm ▸ hw)).trans
        (hcoeff w (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_left _ _)) hw)), ?_⟩
    intro s hs
    have hsr : |s| < r := lt_of_lt_of_le hs (le_trans (min_le_left _ _) (min_le_left _ _))
    have hsδ : |s| < δ := lt_of_lt_of_le hs (le_trans (min_le_left _ _) (min_le_right _ _))
    have hsT : |s| < T / 2 := lt_of_lt_of_le hs (le_trans (min_le_right _ _) (min_le_left _ _))
    have hu_eq : u = (Int.floor (u / T) : ℝ) * T := by
      have : u - (Int.floor (u / T) : ℝ) * T = 0 := h0; linarith
    rcases le_or_gt 0 s with hs0 | hs0
    · have hfl : Int.floor ((u + s) / T) = Int.floor (u / T) := by
        rw [Int.floor_eq_iff, le_div_iff₀ hT, div_lt_iff₀ hT]
        exact ⟨by linarith [hu_eq], by linarith [hu_eq, (abs_lt.mp hsT).2]⟩
      have hγus : γp (u + s) = γ (t₁ + s) := by
        dsimp only [γp]; rw [hfl]; congr 1; linarith [hu_eq]
      rw [hγus]
      exact hloc s hsr ⟨by linarith [ht₁.1], by linarith [ht₂.2, (abs_lt.mp hsT).2]⟩
    · have hfl : Int.floor ((u + s) / T) = Int.floor (u / T) - 1 := by
        rw [Int.floor_eq_iff, Int.cast_sub, Int.cast_one, sub_add_cancel, le_div_iff₀ hT,
          div_lt_iff₀ hT]
        exact ⟨by linarith [hu_eq, (abs_lt.mp hsT).1], by linarith [hu_eq]⟩
      have hγus : γp (u + s) = γ (t₂ + s) := by
        dsimp only [γp]; rw [hfl, Int.cast_sub, Int.cast_one]; congr 1
        dsimp only [T] at hu_eq ⊢; linarith [hu_eq]
      rw [hγus, heq s hsδ]
      exact hloc s hsr ⟨by linarith [hδ1.1, (abs_lt.mp hsδ).1], by linarith [ht₂.2]⟩
  · have hu₀_pos : 0 < u₀ := lt_of_le_of_ne hu₀.1 (Ne.symm h0)
    have ht1u : t₁ + u₀ ∈ Set.Ioo a b := ⟨by linarith [ht₁.1], by linarith [ht₂.2, hu₀.2]⟩
    obtain ⟨_, _, r, e, hr, hmax, hsrc, he0, htgt, hpol, hcoeff, hloc⟩ := hγ (t₁ + u₀) ht1u
    let ρ : ℝ := min r (min u₀ (T - u₀))
    have hρ_pos : 0 < ρ := lt_min hr (lt_min hu₀_pos (sub_pos.mpr hu₀.2))
    let er := restrBallChart e ρ
    have her_tgt : er.target = Metric.ball 0 ρ := restrBallChart_target htgt (min_le_left _ _)
    refine ⟨ρ, er, hρ_pos, restrBallChart_mem_maximalAtlas hmax ρ,
      ⟨hsrc, by
        change e (γ (t₁ + u₀)) ∈ Metric.ball 0 ρ; rw [he0]; exact Metric.mem_ball_self hρ_pos⟩,
      he0, her_tgt,
      (restrBallChart_source_subset e ρ).trans hpol,
      fun w hw ↦ (coeff_restrBallChart q hmax (her_tgt.symm ▸ hw)).trans
        (hcoeff w (Metric.ball_subset_ball (min_le_left _ _) hw)), ?_⟩
    intro s hs
    have hsr : |s| < r := lt_of_lt_of_le hs (min_le_left _ _)
    have hs1 : |s| < u₀ := lt_of_lt_of_le hs (le_trans (min_le_right _ _) (min_le_left _ _))
    have hs2 : |s| < T - u₀ := lt_of_lt_of_le hs (le_trans (min_le_right _ _) (min_le_right _ _))
    have hfl : Int.floor ((u + s) / T) = Int.floor (u / T) := by
      rw [Int.floor_eq_iff, le_div_iff₀ hT, div_lt_iff₀ hT]
      dsimp only [u₀] at hs1 hs2
      exact ⟨by linarith [(abs_lt.mp hs1).1], by linarith [(abs_lt.mp hs2).2]⟩
    have hγus : γp (u + s) = γ (t₁ + u₀ + s) := by
      dsimp only [γp]; rw [hfl]; congr 1; dsimp only [u₀]; ring
    rw [hγus]
    exact hloc s hsr ⟨by linarith [ht₁.1, (abs_lt.mp hs1).1],
      by linarith [ht₂.2, (abs_lt.mp hs2).2]⟩

/-- Any unit-speed regular critical trajectory on `(a, b)` has length bounded by both side-pole
circumferences: `b - a ≤ L pHi` and `b - a ≤ L pLo`. -/
theorem IsRegularTraj.length_le [IsManifold 𝓘(ℂ) 1 X] [PreconnectedSpace X] [T2Space X]
    {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    (hq : q.IsStrebelOn P L) (hP : 3 ≤ P.card) {W : StrebelWitness q P L} {V : Finset X}
    {a b : ℝ} (hab : a < b) {γ : ℝ → X} (hγ : IsRegularTraj W V a b γ)
    {pHi pLo : P} {CHi CLo : ℂ}
    (hside : ∀ t ∈ Set.Ioo a b, ∀ {r : ℝ} {e : OpenPartialHomeomorph X ℂ},
      0 < r → e ∈ maximalAtlas 𝓘(ℂ) 1 X → γ t ∈ e.source → e (γ t) = 0 →
      e.target = Metric.ball 0 r → e.source ⊆ (P : Set X)ᶜ →
      (∀ w ∈ Metric.ball (0 : ℂ) r, q.coeff e w = 1) →
      (∀ s : ℝ, |s| < r → t + s ∈ Set.Ioo a b → γ (t + s) = e.symm (s : ℂ)) →
      (∀ w ∈ Metric.ball (0 : ℂ) r, 0 < w.im →
        e.symm w ∈ W.U pHi ∧
        W.ψ pHi (e.symm w) = CHi *
          Complex.exp (Complex.I * ((2 * Real.pi / L pHi.1 : ℝ) : ℂ) * ((t : ℂ) + w))) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) r, w.im < 0 →
        e.symm w ∈ W.U pLo ∧
        W.ψ pLo (e.symm w) = CLo *
          Complex.exp (-Complex.I * ((2 * Real.pi / L pLo.1 : ℝ) : ℂ) * ((t : ℂ) + w)))) :
    b - a ≤ L pHi.1 ∧ b - a ≤ L pLo.1 := by
  have _ := hab
  have hbound : ∀ (p : P) (C : ℂ) (sgn : ℝ), sgn = 1 ∨ sgn = -1 →
      (∀ t ∈ Set.Ioo a b, ∀ {r : ℝ} {e : OpenPartialHomeomorph X ℂ},
        0 < r → e ∈ maximalAtlas 𝓘(ℂ) 1 X → γ t ∈ e.source → e (γ t) = 0 →
        e.target = Metric.ball 0 r → e.source ⊆ (P : Set X)ᶜ →
        (∀ w ∈ Metric.ball (0 : ℂ) r, q.coeff e w = 1) →
        (∀ s : ℝ, |s| < r → t + s ∈ Set.Ioo a b → γ (t + s) = e.symm (s : ℂ)) →
        ∀ w ∈ Metric.ball (0 : ℂ) r, 0 < sgn * w.im →
          e.symm w ∈ W.U p ∧ W.ψ p (e.symm w) =
            C * Complex.exp ((sgn : ℂ) * Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) *
              ((t : ℂ) + w))) →
      b - a ≤ L p.1 := by
    intro p C sgn hsgn hside_p
    by_contra hlt; push Not at hlt
    have hLp : 0 < L p.1 := (hq.isStrebelRingPole p.2).1
    let t₁ : ℝ := (a + b - L p.1) / 2
    let t₂ : ℝ := t₁ + L p.1
    have ht₁ : t₁ ∈ Set.Ioo a b := by dsimp only [t₁]; exact ⟨by linarith, by linarith⟩
    have ht₂ : t₂ ∈ Set.Ioo a b := by dsimp only [t₂, t₁]; exact ⟨by linarith, by linarith⟩
    obtain ⟨_, _, r₁, e₁, hr₁, hmax₁, hsrc₁, he₁0, htgt₁, hpol₁, hc₁, hloc₁⟩ := hγ t₁ ht₁
    obtain ⟨_, _, r₂, e₂, hr₂, hmax₂, hsrc₂, he₂0, htgt₂, hpol₂, hc₂, hloc₂⟩ := hγ t₂ ht₂
    have hs1 := hside_p t₁ ht₁ hr₁ hmax₁ hsrc₁ he₁0 htgt₁ hpol₁ hc₁ hloc₁
    have hs2 := hside_p t₂ ht₂ hr₂ hmax₂ hsrc₂ he₂0 htgt₂ hpol₂ hc₂ hloc₂
    let ρ : ℝ := min r₁ r₂
    have hρ_pos : 0 < ρ := lt_min hr₁ hr₂
    have hhalf_eq : ∀ w ∈ Metric.ball (0 : ℂ) ρ, 0 < sgn * w.im → e₂.symm w = e₁.symm w := by
      intro w hw him
      have h1 := hs1 w (Metric.ball_subset_ball (min_le_left _ _) hw) him
      have h2 := hs2 w (Metric.ball_subset_ball (min_le_right _ _) hw) him
      have hψeq : W.ψ p (e₂.symm w) = W.ψ p (e₁.symm w) := by
        rw [h2.2, h1.2]
        congr 1
        have harg : (sgn : ℂ) * Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) * ((t₂ : ℂ) + w) =
            (sgn : ℂ) * Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) * ((t₁ : ℂ) + w) +
            (sgn : ℂ) * (2 * Real.pi * Complex.I) := by
          dsimp only [t₂]; push_cast
          field_simp [Complex.ofReal_ne_zero.mpr hLp.ne']; ring
        rw [harg, Complex.exp_add]
        rcases hsgn with rfl | rfl
        · simp [Complex.exp_two_pi_mul_I]
        · simp [Complex.exp_neg, Complex.exp_two_pi_mul_I]
      exact W.injOn_ψ p h2.1 h1.1 hψeq
    let w₀ : ℂ := Complex.I * ((sgn * (ρ / 2) : ℝ) : ℂ)
    have hw₀_b : w₀ ∈ Metric.ball (0 : ℂ) ρ := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_mul]
      rcases hsgn with rfl | rfl <;> simp [abs_of_pos (half_pos hρ_pos)] <;> linarith
    have hw₀_im : 0 < sgn * w₀.im := by
      rcases hsgn with rfl | rfl <;> simp [w₀, half_pos hρ_pos]
    have hopen_h : IsOpen {w ∈ Metric.ball (0 : ℂ) ρ | 0 < sgn * w.im} :=
      Metric.isOpen_ball.inter
        (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im))
    have hev : e₂.symm =ᶠ[𝓝 w₀] e₁.symm :=
      Filter.eventually_of_mem (hopen_h.mem_nhds ⟨hw₀_b, hw₀_im⟩) fun w hw ↦ hhalf_eq w hw.1 hw.2
    have hmd₂ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e₂.symm (Metric.ball (0 : ℂ) ρ) :=
      fun w hw ↦ (mdifferentiableAt_symm_of_mem_maximalAtlas hmax₂
        (htgt₂.symm ▸ Metric.ball_subset_ball (min_le_right _ _) hw)).mdifferentiableWithinAt
    have hmd₁ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e₁.symm (Metric.ball (0 : ℂ) ρ) :=
      fun w hw ↦ (mdifferentiableAt_symm_of_mem_maximalAtlas hmax₁
        (htgt₁.symm ▸ Metric.ball_subset_ball (min_le_left _ _) hw)).mdifferentiableWithinAt
    have hball_eq := eqOn_of_mdifferentiableOn_of_eventuallyEq Metric.isOpen_ball
      (convex_ball 0 ρ).isPreconnected hmd₂ hmd₁ hw₀_b hev
    let δ : ℝ := min ρ (min (t₁ - a) (b - t₂)) / 2
    have hδ_pos : 0 < δ := half_pos (lt_min hρ_pos (lt_min (sub_pos.mpr ht₁.1) (sub_pos.mpr ht₂.2)))
    have hδ_le_ρ : δ ≤ ρ := le_trans (half_le_self (le_of_lt (lt_min hρ_pos
      (lt_min (sub_pos.mpr ht₁.1) (sub_pos.mpr ht₂.2))))) (min_le_left _ _)
    have hδ_lt_t1 : δ < t₁ - a := lt_of_lt_of_le (half_lt_self (lt_min hρ_pos
      (lt_min (sub_pos.mpr ht₁.1) (sub_pos.mpr ht₂.2))))
      (le_trans (min_le_right _ _) (min_le_left _ _))
    have hδ_lt_t2 : δ < b - t₂ := lt_of_lt_of_le (half_lt_self (lt_min hρ_pos
      (lt_min (sub_pos.mpr ht₁.1) (sub_pos.mpr ht₂.2))))
      (le_trans (min_le_right _ _) (min_le_right _ _))
    exact hγ.not_same_germ hq hP ht₁ ht₂ (by linarith) hδ_pos
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ fun s hs ↦ by
        have hsρ : |s| < ρ := lt_of_lt_of_le hs hδ_le_ρ
        have h1 := hloc₁ s (lt_of_lt_of_le hsρ (min_le_left _ _))
          ⟨by linarith [(abs_lt.mp hs).1], by linarith [(abs_lt.mp hs).2]⟩
        have h2 := hloc₂ s (lt_of_lt_of_le hsρ (min_le_right _ _))
          ⟨by linarith [(abs_lt.mp hs).1], by linarith [(abs_lt.mp hs).2]⟩
        rw [h2, h1]
        exact hball_eq (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hsρ)
  refine ⟨hbound pHi CHi 1 (Or.inl rfl) ?_, hbound pLo CLo (-1) (Or.inr rfl) ?_⟩
  · intro t ht r e hr hmax hsrc he0 htgt hpol hc hloc w hw him
    have h := (hside t ht hr hmax hsrc he0 htgt hpol hc hloc).1 w hw (by linarith)
    simpa using h
  · intro t ht r e hr hmax hsrc he0 htgt hpol hc hloc w hw him
    have h := (hside t ht hr hmax hsrc he0 htgt hpol hc hloc).2 w hw (by linarith)
    simpa [neg_mul] using h

/-- Every unit-speed regular critical trajectory is strictly injective on `(a, b)`. -/
theorem IsRegularTraj.injOn [T2Space X] [IsManifold 𝓘(ℂ) 1 X] [PreconnectedSpace X]
    {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    (hq : q.IsStrebelOn P L) (hP : 3 ≤ P.card) {W : StrebelWitness q P L} {V : Finset X}
    {a b : ℝ} {γ : ℝ → X} (hγ : IsRegularTraj W V a b γ) :
    Set.InjOn γ (Set.Ioo a b) := by
  intro t₁ ht₁ t₂ ht₂ hEq
  by_contra hne
  wlog hlt : t₁ < t₂ generalizing t₁ t₂
  · exact this ht₂ ht₁ hEq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  obtain ⟨_, _, r₁, e₁, hr₁, hmax₁, hsrc₁, he₁0, htgt₁, _, hc₁, hloc₁⟩ := hγ t₁ ht₁
  obtain ⟨_, _, r₂, e₂, hr₂, hmax₂, hsrc₂, he₂0, htgt₂, _, hc₂, hloc₂⟩ := hγ t₂ ht₂
  rw [← hEq] at hsrc₂ he₂0
  obtain ⟨δ, hδ_pos, hδ_le, hpm⟩ := flatChart_transition_eq_self_or_neg hr₁ hr₂ hmax₁ hmax₂
    hsrc₁ hsrc₂ he₁0 he₂0 htgt₁ htgt₂ hc₁ hc₂
  let ρ : ℝ := min δ (min (t₁ - a) (b - t₂)) / 2
  have hρ_pos : 0 < ρ := half_pos (lt_min hδ_pos (lt_min (sub_pos.mpr ht₁.1) (sub_pos.mpr ht₂.2)))
  have hρ_le_δ : ρ ≤ δ := le_trans (half_le_self (le_of_lt (lt_min hδ_pos
    (lt_min (sub_pos.mpr ht₁.1) (sub_pos.mpr ht₂.2))))) (min_le_left _ _)
  have hρ_lt1 : ρ < t₁ - a := lt_of_lt_of_le (half_lt_self (lt_min hδ_pos
    (lt_min (sub_pos.mpr ht₁.1) (sub_pos.mpr ht₂.2))))
    (le_trans (min_le_right _ _) (min_le_left _ _))
  have hρ_lt2 : ρ < b - t₂ := lt_of_lt_of_le (half_lt_self (lt_min hδ_pos
    (lt_min (sub_pos.mpr ht₁.1) (sub_pos.mpr ht₂.2))))
    (le_trans (min_le_right _ _) (min_le_right _ _))
  rcases hpm with hplus | hminus
  · exact hγ.not_same_germ hq hP ht₁ ht₂ hlt hρ_pos
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ fun s hs ↦ by
        have hsδ : |s| < δ := lt_of_lt_of_le hs hρ_le_δ
        have h1 := hloc₁ s (lt_of_lt_of_le hsδ (le_trans hδ_le (min_le_left _ _)))
          ⟨by linarith [(abs_lt.mp hs).1], by linarith [(abs_lt.mp hs).2]⟩
        have h2 := hloc₂ s (lt_of_lt_of_le hsδ (le_trans hδ_le (min_le_right _ _)))
          ⟨by linarith [(abs_lt.mp hs).1], by linarith [(abs_lt.mp hs).2]⟩
        rw [h2, h1]
        exact hplus (s : ℂ)
          (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hsδ)
  · -- Reversed germ: `γ (t₁ + t₂ - u) = γ u` near `t₁`, hence globally on `(t₁ - ρ, t₂ + ρ)`,
    -- forcing a fold `γ (m - ε) = γ (m + ε)` at midpoint `m = (t₁ + t₂) / 2`.
    let γrev : ℝ → X := fun u ↦ γ (t₁ + t₂ - u)
    have hγrev : IsRegularTraj W V (t₁ + t₂ - b) (t₁ + t₂ - a) γrev := hγ.rev
    let a' : ℝ := max a (t₁ + t₂ - b)
    let b' : ℝ := min b (t₁ + t₂ - a)
    have ht₁' : t₁ ∈ Set.Ioo a' b' := ⟨max_lt ht₁.1 (by linarith [ht₂.2]),
      lt_min ht₁.2 (by linarith [ht₂.1])⟩
    have hev : γ =ᶠ[𝓝 t₁] γrev := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ_pos)] with u hu
      have hs : |u - t₁| < ρ := by simpa [Metric.mem_ball, Real.dist_eq] using hu
      have hsδ : |u - t₁| < δ := lt_of_lt_of_le hs hρ_le_δ
      have h1 := hloc₁ (u - t₁) (lt_of_lt_of_le hsδ (le_trans hδ_le (min_le_left _ _)))
        ⟨by linarith [(abs_lt.mp hs).1], by linarith [(abs_lt.mp hs).2]⟩
      have h2 := hloc₂ (-(u - t₁)) (by
          rw [abs_neg]; exact lt_of_lt_of_le hsδ (le_trans hδ_le (min_le_right _ _)))
        ⟨by linarith [(abs_lt.mp hs).2], by linarith [(abs_lt.mp hs).1]⟩
      rw [add_sub_cancel] at h1
      have harg : t₂ + -(u - t₁) = t₁ + t₂ - u := by ring
      rw [harg, Complex.ofReal_neg] at h2
      have h3 := hminus ((-(u - t₁) : ℝ) : ℂ) (by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_neg]; exact hsδ)
      rw [Complex.ofReal_neg, neg_neg] at h3
      exact h1.trans (h3.symm.trans h2.symm)
    have hEqOn := (hγ.mono (le_max_left _ _) (min_le_left _ _)).eqOn_of_eventuallyEq
      (hγrev.mono (le_max_right _ _) (min_le_right _ _)) ht₁' hev
    let m : ℝ := (t₁ + t₂) / 2
    have hm : m ∈ Set.Ioo a b := by dsimp only [m]; exact ⟨by linarith [ht₁.1, ht₂.1],
      by linarith [ht₁.2, ht₂.2]⟩
    obtain ⟨_, _, rm, em, hrm, _, _, _, htgtm, _, _, hlocm⟩ := hγ m hm
    let ε : ℝ := min rm (min (m - a') (b' - m)) / 2
    have hm' : m ∈ Set.Ioo a' b' := by
      refine ⟨max_lt hm.1 ?_, lt_min hm.2 ?_⟩
      · dsimp only [m]; linarith [ht₁.2, ht₂.2]
      · dsimp only [m]; linarith [ht₁.1, ht₂.1]
    have hε_pos : 0 < ε := half_pos (lt_min hrm (lt_min (sub_pos.mpr hm'.1) (sub_pos.mpr hm'.2)))
    have hε_rm : ε < rm := lt_of_lt_of_le (half_lt_self (lt_min hrm
      (lt_min (sub_pos.mpr hm'.1) (sub_pos.mpr hm'.2)))) (min_le_left _ _)
    have hε_a' : ε < m - a' := lt_of_lt_of_le (half_lt_self (lt_min hrm
      (lt_min (sub_pos.mpr hm'.1) (sub_pos.mpr hm'.2))))
      (le_trans (min_le_right _ _) (min_le_left _ _))
    have hε_b' : ε < b' - m := lt_of_lt_of_le (half_lt_self (lt_min hrm
      (lt_min (sub_pos.mpr hm'.1) (sub_pos.mpr hm'.2))))
      (le_trans (min_le_right _ _) (min_le_right _ _))
    have hm_sub : m - ε ∈ Set.Ioo a' b' := ⟨by linarith, by linarith⟩
    have hfold : γ (m - ε) = γ (m + ε) := by
      have h := hEqOn hm_sub
      dsimp only [γrev] at h
      rwa [show t₁ + t₂ - (m - ε) = m + ε by dsimp only [m]; ring] at h
    have ha_a' : a ≤ a' := le_max_left _ _
    have hb'_b : b' ≤ b := min_le_left _ _
    have h1 := hlocm (-ε) (by rw [abs_neg, abs_of_pos hε_pos]; exact hε_rm)
      ⟨by linarith [hm_sub.1], by linarith [hm.2]⟩
    have h2 := hlocm ε (by rw [abs_of_pos hε_pos]; exact hε_rm)
      ⟨by linarith [hm.1], by linarith [hε_b']⟩
    rw [show m + -ε = m - ε by ring] at h1
    have hsymm : em.symm ((-ε : ℝ) : ℂ) = em.symm (ε : ℂ) := h1.symm.trans (hfold.trans h2)
    have h1b : ((-ε : ℝ) : ℂ) ∈ em.target := by
      rw [htgtm, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hε_pos]
      exact hε_rm
    have h2b : (ε : ℂ) ∈ em.target := by
      rw [htgtm, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos]
      exact hε_rm
    have hce := congrArg Complex.re (em.symm.injOn h1b h2b hsymm)
    simp only [Complex.ofReal_re] at hce
    linarith

end RegularTrajectories

end TauCeti.RiemannSurface
