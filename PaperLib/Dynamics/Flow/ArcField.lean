module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Metric-Space Arc Fields, Mutational Solutions, and Global Flows

Theory of arc fields (mutational equations) on metric spaces following Calcaterra and Bleecker
(2000), *Generating flows on metric spaces*, *J. Math. Anal. Appl.* 248(2), 645–677, under
standard Lean axioms.

## Main declarations

* `Dynamics.arcSpeedENNReal`, `Dynamics.arcBallSpeedENNReal`, `Dynamics.arcSpeed`,
  `Dynamics.arcBallSpeed`, `Dynamics.ArcField`: speeds and bundled metric-space arc fields.
* `Dynamics.HasArcDerivAt`, `Dynamics.timeInterval`, `Dynamics.ArcField.IsSolutionOnIco`,
  `Dynamics.ArcField.IsGlobalSolution`, `Dynamics.ArcField.IsSolution`: mutational solutions.
* `Dynamics.ConditionAL`, `Dynamics.ConditionBL`: local spatial Lipschitz and commutator bounds.
* `Dynamics.ArcField.HasShortTimeUniqueSolutions`, `Dynamics.ArcField.eqOn_of_conditionAL`,
  `Dynamics.ArcField.eqOn_of_shortTimeUnique`,
  `Dynamics.ArcField.exists_maximal_solution_of_shortTimeUnique`: uniqueness and maximal gluing.
* `Dynamics.ArcField.hasShortTimeUniqueSolutions_of_al_bl`,
  `Dynamics.ArcField.exists_maximal_solution_of_al_bl`,
  `Dynamics.ArcField.lipschitzOn_of_speed_le`,
  `Dynamics.ArcField.not_bddAbove_speed_of_maximal_lt_top`,
  `Dynamics.ArcField.existsUnique_globalSolution_of_bounded_speed`,
  `Dynamics.ArcField.HasLinearSpeedGrowth`,
  `Dynamics.ArcField.existsUnique_globalSolution_of_linearSpeedGrowth`: Euler existence and flows.
* `Dynamics.ArcField.ofLipschitzVectorField`, `Dynamics.quadraticArcField`,
  `Dynamics.not_exists_isGlobalSolution_quadraticArcField_one`: Banach and blow-up witnesses.
-/

@[expose] public section

namespace Dynamics

open Set Filter Topology
open scoped ENNReal unitInterval

section Speeds
variable {M : Type*} [PseudoMetricSpace M]

/-- The extended-nonnegative Lipschitz speed of an arc family `Φ` at `x`. -/
noncomputable def arcSpeedENNReal (Φ : M → unitInterval → M) (x : M) : ℝ≥0∞ :=
  ⨆ (t : unitInterval) (s : unitInterval) (_ : t ≠ s),
    ENNReal.ofReal (dist (Φ x t) (Φ x s) / |(t : ℝ) - (s : ℝ)|)
lemma arcSpeedENNReal_def (Φ : M → unitInterval → M) (x : M) :
    arcSpeedENNReal Φ x = ⨆ (t : unitInterval) (s : unitInterval) (_ : t ≠ s),
      ENNReal.ofReal (dist (Φ x t) (Φ x s) / |(t : ℝ) - (s : ℝ)|) := rfl

/-- The extended-nonnegative supremum speed of an arc family `Φ` over `Metric.ball x r`. -/
noncomputable def arcBallSpeedENNReal (Φ : M → unitInterval → M) (x : M) (r : ℝ) : ℝ≥0∞ :=
  ⨆ v ∈ Metric.ball x r, arcSpeedENNReal Φ v
lemma arcBallSpeedENNReal_def (Φ : M → unitInterval → M) (x : M) (r : ℝ) :
    arcBallSpeedENNReal Φ x r = ⨆ v ∈ Metric.ball x r, arcSpeedENNReal Φ v := rfl

/-- The real-valued Lipschitz speed of an arc family `Φ` at `x` (guarded by `arcSpeedENNReal`). -/
noncomputable def arcSpeed (Φ : M → unitInterval → M) (x : M) : ℝ := (arcSpeedENNReal Φ x).toReal
lemma arcSpeed_def (Φ : M → unitInterval → M) (x : M) :
    arcSpeed Φ x = (arcSpeedENNReal Φ x).toReal := rfl

/-- The real-valued ball speed of an arc family `Φ` on `Metric.ball x r`. -/
noncomputable def arcBallSpeed (Φ : M → unitInterval → M) (x : M) (r : ℝ) : ℝ :=
  (arcBallSpeedENNReal Φ x r).toReal
lemma arcBallSpeed_def (Φ : M → unitInterval → M) (x : M) (r : ℝ) :
    arcBallSpeed Φ x r = (arcBallSpeedENNReal Φ x r).toReal := rfl
lemma arcSpeed_nonneg (Φ : M → unitInterval → M) (x : M) : 0 ≤ arcSpeed Φ x := ENNReal.toReal_nonneg
lemma arcBallSpeed_nonneg (Φ : M → unitInterval → M) (x : M) (r : ℝ) : 0 ≤ arcBallSpeed Φ x r :=
  ENNReal.toReal_nonneg
lemma arcBallSpeedENNReal_mono (Φ : M → unitInterval → M) (x : M) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    arcBallSpeedENNReal Φ x r₁ ≤ arcBallSpeedENNReal Φ x r₂ :=
  iSup₂_le fun v hv ↦ le_iSup₂_of_le v (Metric.ball_subset_ball hr hv) le_rfl
lemma le_arcBallSpeedENNReal (Φ : M → unitInterval → M) {x v : M} {r : ℝ}
    (hv : v ∈ Metric.ball x r) : arcSpeedENNReal Φ v ≤ arcBallSpeedENNReal Φ x r :=
  le_iSup₂_of_le v hv le_rfl

/-- If the extended speed at `x` is finite, then `t ↦ Φ x t` is `arcSpeed Φ x`-Lipschitz. -/
theorem dist_le_arcSpeed_mul {Φ : M → unitInterval → M} {x : M}
    (hfin : arcSpeedENNReal Φ x ≠ ⊤) (t s : unitInterval) :
    dist (Φ x t) (Φ x s) ≤ arcSpeed Φ x * |(t : ℝ) - (s : ℝ)| := by
  by_cases hts : t = s
  · simp [hts]
  · have hpos : 0 < |(t : ℝ) - (s : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hts (Subtype.ext h))
    exact (div_le_iff₀ hpos).mp ((ENNReal.ofReal_le_iff_le_toReal hfin).mp
      (le_iSup_of_le t <| le_iSup_of_le s <| le_iSup_of_le hts le_rfl))

/-- A uniform Lipschitz bound `C` on `t ↦ Φ x t` bounds `arcSpeedENNReal Φ x`. -/
theorem arcSpeedENNReal_le_ofReal {Φ : M → unitInterval → M} {x : M} {C : ℝ}
    (h : ∀ t s : unitInterval, dist (Φ x t) (Φ x s) ≤ C * |(t : ℝ) - (s : ℝ)|) :
    arcSpeedENNReal Φ x ≤ ENNReal.ofReal C :=
  iSup_le fun t ↦ iSup_le fun s ↦ iSup_le fun hts ↦ ENNReal.ofReal_le_ofReal <|
    (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr fun h' ↦ hts (Subtype.ext h')))).mpr (h t s)

/-- A nonnegative Lipschitz bound `C` on `t ↦ Φ x t` bounds `arcSpeed Φ x` by `C`. -/
theorem arcSpeed_le_of_dist_le {Φ : M → unitInterval → M} {x : M} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t s : unitInterval, dist (Φ x t) (Φ x s) ≤ C * |(t : ℝ) - (s : ℝ)|) :
    arcSpeed Φ x ≤ C := by
  rw [arcSpeed_def, ← ENNReal.toReal_ofReal hC]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (arcSpeedENNReal_le_ofReal h)

/-- A uniform Lipschitz bound `C` across `Metric.ball x r` bounds `arcBallSpeedENNReal Φ x r`. -/
theorem arcBallSpeedENNReal_le_ofReal {Φ : M → unitInterval → M} {x : M} {r C : ℝ}
    (h : ∀ v ∈ Metric.ball x r, ∀ t s : unitInterval,
      dist (Φ v t) (Φ v s) ≤ C * |(t : ℝ) - (s : ℝ)|) :
    arcBallSpeedENNReal Φ x r ≤ ENNReal.ofReal C :=
  iSup₂_le fun v hv ↦ arcSpeedENNReal_le_ofReal (h v hv)

/-- A nonnegative uniform Lipschitz bound `C` on `Metric.ball x r` bounds `arcBallSpeed Φ x r`. -/
theorem arcBallSpeed_le_of_dist_le {Φ : M → unitInterval → M} {x : M} {r C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v ∈ Metric.ball x r, ∀ t s : unitInterval,
      dist (Φ v t) (Φ v s) ≤ C * |(t : ℝ) - (s : ℝ)|) :
    arcBallSpeed Φ x r ≤ C := by
  rw [arcBallSpeed_def, ← ENNReal.toReal_ofReal hC]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (arcBallSpeedENNReal_le_ofReal h)

/-- Pointwise speed is bounded by ball speed whenever the ball speed is finite. -/
theorem arcSpeed_le_arcBallSpeed {Φ : M → unitInterval → M} {x v : M} {r : ℝ}
    (hv : v ∈ Metric.ball x r) (hfin : arcBallSpeedENNReal Φ x r < ⊤) :
    arcSpeed Φ v ≤ arcBallSpeed Φ x r :=
  ENNReal.toReal_mono hfin.ne (le_arcBallSpeedENNReal Φ hv)

/-- Real-valued ball speed is monotone in the radius when the larger ball speed is finite. -/
theorem arcBallSpeed_mono {Φ : M → unitInterval → M} {x : M} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    (hfin : arcBallSpeedENNReal Φ x r₂ < ⊤) : arcBallSpeed Φ x r₁ ≤ arcBallSpeed Φ x r₂ :=
  ENNReal.toReal_mono hfin.ne (arcBallSpeedENNReal_mono Φ x hr)

end Speeds

/-- An arc field on a metric space `M` assigns to each point `x : M` a Lipschitz arc
`Φ x : [0, 1] → M` starting at `Φ x 0 = x` with locally bounded speed on open balls. -/
@[ext] structure ArcField (M : Type*) [MetricSpace M] where
  /-- The underlying map assigning to each point and unit-interval time a point of `M`. -/
  toFun : M → unitInterval → M
  /-- Every arc starts at its base point at time `0`. -/
  map_zero' : ∀ x : M, toFun x 0 = x
  /-- Around every point there is a ball on which the arc speeds are uniformly bounded. -/
  locally_bounded_speed' : ∀ x : M, ∃ r > 0, arcBallSpeedENNReal toFun x r < ⊤

section ArcFieldAPI
variable {M : Type*} [MetricSpace M]

/-- Coercion from `ArcField M` to `M → unitInterval → M`. -/
instance instCoeFunArcField : CoeFun (ArcField M) (fun _ ↦ M → unitInterval → M) := ⟨ArcField.toFun⟩
@[simp] theorem ArcField.coe_mk (f : M → unitInterval → M) (h0 : ∀ x, f x 0 = x)
    (hb : ∀ x, ∃ r > 0, arcBallSpeedENNReal f x r < ⊤) :
    ((⟨f, h0, hb⟩ : ArcField M) : M → unitInterval → M) = f := rfl
@[simp, grind =] theorem ArcField.map_zero (Φ : ArcField M) (x : M) : Φ x 0 = x := Φ.map_zero' x

/-- The real-valued Lipschitz speed of an arc field `Φ` at `x`. -/
noncomputable def ArcField.speed (Φ : ArcField M) (x : M) : ℝ := arcSpeed Φ x
lemma ArcField.speed_def (Φ : ArcField M) (x : M) : Φ.speed x = arcSpeed Φ x := rfl

/-- The real-valued ball speed of an arc field `Φ` on `Metric.ball x r`. -/
noncomputable def ArcField.ballSpeed (Φ : ArcField M) (x : M) (r : ℝ) : ℝ := arcBallSpeed Φ x r
lemma ArcField.ballSpeed_def (Φ : ArcField M) (x : M) (r : ℝ) :
    Φ.ballSpeed x r = arcBallSpeed Φ x r := rfl
lemma ArcField.speed_nonneg (Φ : ArcField M) (x : M) : 0 ≤ Φ.speed x := arcSpeed_nonneg Φ x
lemma ArcField.ballSpeed_nonneg (Φ : ArcField M) (x : M) (r : ℝ) : 0 ≤ Φ.ballSpeed x r :=
  arcBallSpeed_nonneg Φ x r

/-- Every arc field has finite extended speed at every point. -/
theorem ArcField.speedENNReal_lt_top (Φ : ArcField M) (x : M) : arcSpeedENNReal Φ x < ⊤ := by
  obtain ⟨r, hr, hfin⟩ := Φ.locally_bounded_speed' x
  exact lt_of_le_of_lt (le_arcBallSpeedENNReal Φ (Metric.mem_ball_self hr)) hfin

/-- Every arc of an arc field is Lipschitz with constant `Φ.speed x`. -/
theorem ArcField.dist_le_speed_mul (Φ : ArcField M) (x : M) (t s : unitInterval) :
    dist (Φ x t) (Φ x s) ≤ Φ.speed x * |(t : ℝ) - (s : ℝ)| :=
  dist_le_arcSpeed_mul (Φ.speedENNReal_lt_top x).ne t s

/-- Distance from the base point along an arc is bounded by `Φ.speed x * t`. -/
theorem ArcField.dist_le_speed_mul_self (Φ : ArcField M) (x : M) (t : unitInterval) :
    dist (Φ x t) x ≤ Φ.speed x * (t : ℝ) := by
  simpa [Φ.map_zero, Set.Icc.coe_zero, abs_of_nonneg t.2.1] using Φ.dist_le_speed_mul x t 0

/-- Around every point `a`, an arc field admits a ball with uniformly bounded speed `R ≥ 0`. -/
theorem ArcField.exists_ball_lipschitz (Φ : ArcField M) (a : M) :
    ∃ r > 0, ∃ R ≥ 0, ∀ x ∈ Metric.ball a r,
      Φ.speed x ≤ R ∧ ∀ t s : unitInterval, dist (Φ x t) (Φ x s) ≤ R * |(t : ℝ) - (s : ℝ)| := by
  obtain ⟨r, hr, hfin⟩ := Φ.locally_bounded_speed' a
  refine ⟨r, hr, Φ.ballSpeed a r, Φ.ballSpeed_nonneg a r, fun x hx ↦ ?_⟩
  have hsp : Φ.speed x ≤ Φ.ballSpeed a r := arcSpeed_le_arcBallSpeed hx hfin
  exact ⟨hsp, fun t s ↦ (Φ.dist_le_speed_mul x t s).trans
    (mul_le_mul_of_nonneg_right hsp (abs_nonneg _))⟩

end ArcFieldAPI

section Solutions
variable {M : Type*} [MetricSpace M]

/-- Right-hand mutational derivative condition for `γ` along `Φ` at `t`:
`dist (γ (t + s)) (Φ (γ t) s) / s → 0` as `s → 0⁺`. -/
def HasArcDerivAt (Φ : M → unitInterval → M) (γ : ℝ → M) (t : ℝ) : Prop :=
  Tendsto (fun s : ℝ ↦ dist (γ (t + s)) (Φ (γ t) (Set.projIcc 0 1 zero_le_one s)) / s)
    (𝓝[>] 0) (𝓝 0)
lemma hasArcDerivAt_def (Φ : M → unitInterval → M) (γ : ℝ → M) (t : ℝ) :
    HasArcDerivAt Φ γ t =
      Tendsto (fun s : ℝ ↦ dist (γ (t + s)) (Φ (γ t) (Set.projIcc 0 1 zero_le_one s)) / s)
        (𝓝[>] 0) (𝓝 0) := rfl

theorem hasArcDerivAt_iff {Φ : M → unitInterval → M} {γ : ℝ → M} {t : ℝ} :
    HasArcDerivAt Φ γ t ↔
      ∀ ε > 0, ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ s : unitInterval, 0 < (s : ℝ) → (s : ℝ) < δ →
        dist (γ (t + (s : ℝ))) (Φ (γ t) s) / (s : ℝ) < ε := by
  rw [hasArcDerivAt_def, Metric.tendsto_nhdsWithin_nhds]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hdist⟩ := h ε hε
    refine ⟨min δ (1 / 2), ⟨lt_min hδ (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩,
      fun s hs0 hsδ ↦ ?_⟩
    have hsδ' : dist (s : ℝ) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs0]; exact hsδ.trans_le (min_le_left _ _)
    simpa [Set.projIcc_val, Real.dist_eq, abs_of_pos hs0] using hdist hs0 hsδ'
  · obtain ⟨δ, ⟨hδ0, hδ1⟩, hbound⟩ := h ε hε
    refine ⟨δ, hδ0, fun s (hs : 0 < s) hsδ ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hs] at hsδ
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨hs.le, (hsδ.trans hδ1).le⟩
    simpa [Set.projIcc_of_mem zero_le_one hs_mem, Real.dist_eq, abs_of_pos hs] using
      hbound ⟨s, hs_mem⟩ hs hsδ

/-- `HasArcDerivAt` depends only on `γ t` and values of `γ (t + s)` for small `s > 0`. -/
theorem HasArcDerivAt.congr_eventually {Φ : M → unitInterval → M} {γ₁ γ₂ : ℝ → M} {t : ℝ}
    (h₁ : HasArcDerivAt Φ γ₁ t) (h0 : γ₁ t = γ₂ t)
    (heq : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ₁ (t + s) = γ₂ (t + s)) : HasArcDerivAt Φ γ₂ t :=
  h₁.congr' (by filter_upwards [heq] with s hs; rw [hs, h0])

/-- The half-open time interval `[0, T)` associated with an extended horizon `T : ℝ≥0∞`. -/
def timeInterval (T : ℝ≥0∞) : Set ℝ := {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T}
lemma timeInterval_def (T : ℝ≥0∞) : timeInterval T = {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T} := rfl
@[simp, grind =] theorem mem_timeInterval {T : ℝ≥0∞} {t : ℝ} :
    t ∈ timeInterval T ↔ 0 ≤ t ∧ ENNReal.ofReal t < T := Iff.rfl
/-- Time `0` lies in `timeInterval T` whenever `0 < T`. -/
theorem zero_mem_timeInterval {T : ℝ≥0∞} (hT : 0 < T) : (0 : ℝ) ∈ timeInterval T := by simp [hT]
@[simp, grind =] theorem timeInterval_ofReal {T : ℝ} (hT : 0 < T) :
    timeInterval (ENNReal.ofReal T) = Ico 0 T := by
  ext t; simp only [mem_timeInterval, mem_Ico, ENNReal.ofReal_lt_ofReal_iff hT]
@[simp, grind =] theorem timeInterval_top : timeInterval (⊤ : ℝ≥0∞) = Ici 0 := by
  ext t; simp [ENNReal.ofReal_lt_top]
/-- For a finite positive horizon `T < ⊤`, `timeInterval T = Ico 0 T.toReal`. -/
theorem timeInterval_eq_Ico_toReal {T : ℝ≥0∞} (hT0 : 0 < T) (hTtop : T < ⊤) :
    timeInterval T = Ico 0 T.toReal := by
  rw [← timeInterval_ofReal (ENNReal.toReal_pos hT0.ne' hTtop.ne), ENNReal.ofReal_toReal hTtop.ne]
/-- Monotonicity of `timeInterval` in the horizon. -/
theorem timeInterval_mono {T₁ T₂ : ℝ≥0∞} (h : T₁ ≤ T₂) : timeInterval T₁ ⊆ timeInterval T₂ :=
  fun _ ht ↦ ⟨ht.1, lt_of_lt_of_le ht.2 h⟩
/-- Intersection of two `timeInterval`s is the `timeInterval` of the minimum horizon. -/
theorem timeInterval_min (T₁ T₂ : ℝ≥0∞) :
    timeInterval (min T₁ T₂) = timeInterval T₁ ∩ timeInterval T₂ := by
  ext t; simp [lt_min_iff, and_assoc, and_left_comm, and_comm]

/-- A curve `γ` is a solution of `Φ` from `a` on `[0, T)`. -/
def ArcField.IsSolutionOnIco (Φ : ArcField M) (a : M) (T : ℝ) (γ : ℝ → M) : Prop :=
  0 < T ∧ ContinuousOn γ (Ico 0 T) ∧ γ 0 = a ∧ ∀ t ∈ Ico 0 T, HasArcDerivAt Φ γ t
lemma ArcField.isSolutionOnIco_def (Φ : ArcField M) (a : M) (T : ℝ) (γ : ℝ → M) :
    Φ.IsSolutionOnIco a T γ =
      (0 < T ∧ ContinuousOn γ (Ico 0 T) ∧ γ 0 = a ∧ ∀ t ∈ Ico 0 T, HasArcDerivAt Φ γ t) := rfl

/-- A curve `γ` is a global solution of `Φ` from `a` on `[0, ∞)`. -/
def ArcField.IsGlobalSolution (Φ : ArcField M) (a : M) (γ : ℝ → M) : Prop :=
  ContinuousOn γ (Ici 0) ∧ γ 0 = a ∧ ∀ t ∈ Ici 0, HasArcDerivAt Φ γ t
lemma ArcField.isGlobalSolution_def (Φ : ArcField M) (a : M) (γ : ℝ → M) :
    Φ.IsGlobalSolution a γ =
      (ContinuousOn γ (Ici 0) ∧ γ 0 = a ∧ ∀ t ∈ Ici 0, HasArcDerivAt Φ γ t) := rfl

/-- A curve `γ` is a solution of `Φ` from `a` on the extended horizon `[0, T)`. -/
def ArcField.IsSolution (Φ : ArcField M) (a : M) (T : ℝ≥0∞) (γ : ℝ → M) : Prop :=
  0 < T ∧ ContinuousOn γ (timeInterval T) ∧ γ 0 = a ∧ ∀ t ∈ timeInterval T, HasArcDerivAt Φ γ t
lemma ArcField.isSolution_def (Φ : ArcField M) (a : M) (T : ℝ≥0∞) (γ : ℝ → M) :
    Φ.IsSolution a T γ = (0 < T ∧ ContinuousOn γ (timeInterval T) ∧ γ 0 = a ∧
      ∀ t ∈ timeInterval T, HasArcDerivAt Φ γ t) := rfl
@[simp, grind =] theorem ArcField.isSolution_ofReal_iff (Φ : ArcField M) (a : M) {T : ℝ}
    (hT : 0 < T) (γ : ℝ → M) : Φ.IsSolution a (ENNReal.ofReal T) γ ↔ Φ.IsSolutionOnIco a T γ := by
  simp [isSolution_def, isSolutionOnIco_def, hT]
@[simp, grind =] theorem ArcField.isSolution_top_iff (Φ : ArcField M) (a : M) (γ : ℝ → M) :
    Φ.IsSolution a ⊤ γ ↔ Φ.IsGlobalSolution a γ := by
  simp [isSolution_def, isGlobalSolution_def]

/-- Restricting a solution to a shorter positive extended horizon. -/
theorem ArcField.IsSolution.mono {Φ : ArcField M} {a : M} {T₁ T₂ : ℝ≥0∞} {γ : ℝ → M}
    (hγ : Φ.IsSolution a T₂ γ) (hT₁ : 0 < T₁) (hle : T₁ ≤ T₂) : Φ.IsSolution a T₁ γ :=
  ⟨hT₁, hγ.2.1.mono (timeInterval_mono hle), hγ.2.2.1,
    fun t ht ↦ hγ.2.2.2 t (timeInterval_mono hle ht)⟩
/-- Restricting a finite-horizon solution to a shorter positive horizon. -/
theorem ArcField.IsSolutionOnIco.mono {Φ : ArcField M} {a : M} {T₁ T₂ : ℝ} {γ : ℝ → M}
    (hγ : Φ.IsSolutionOnIco a T₂ γ) (hT₁ : 0 < T₁) (hle : T₁ ≤ T₂) : Φ.IsSolutionOnIco a T₁ γ :=
  ⟨hT₁, hγ.2.1.mono (Ico_subset_Ico_right hle), hγ.2.2.1,
    fun t ht ↦ hγ.2.2.2 t (Ico_subset_Ico_right hle ht)⟩

/-- Time-shift invariance on a finite horizon. -/
theorem ArcField.IsSolutionOnIco.shift {Φ : ArcField M} {a : M} {T s : ℝ} {γ : ℝ → M}
    (hγ : Φ.IsSolutionOnIco a T γ) (hs : s ∈ Ico 0 T) :
    Φ.IsSolutionOnIco (γ s) (T - s) (fun t ↦ γ (s + t)) := by
  refine ⟨sub_pos.mpr hs.2, hγ.2.1.comp (continuous_const.add continuous_id).continuousOn
    (fun t ht ↦ ⟨add_nonneg hs.1 ht.1, by linarith [ht.2]⟩), by simp, fun t ht ↦ ?_⟩
  simpa [HasArcDerivAt, add_assoc] using hγ.2.2.2 (s + t) ⟨add_nonneg hs.1 ht.1, by linarith [ht.2]⟩

/-- Time-shift invariance on an extended horizon. -/
theorem ArcField.IsSolution.shift {Φ : ArcField M} {a : M} {T : ℝ≥0∞} {s : ℝ} {γ : ℝ → M}
    (hγ : Φ.IsSolution a T γ) (hs : s ∈ timeInterval T) :
    Φ.IsSolution (γ s) (T - ENNReal.ofReal s) (fun t ↦ γ (s + t)) := by
  have hmap : MapsTo (fun t : ℝ ↦ s + t)
      (timeInterval (T - ENNReal.ofReal s)) (timeInterval T) := fun t ht ↦
    ⟨add_nonneg hs.1 ht.1, by rw [ENNReal.ofReal_add hs.1 ht.1]; exact lt_tsub_iff_left.mp ht.2⟩
  refine ⟨tsub_pos_of_lt hs.2, hγ.2.1.comp (continuous_const.add continuous_id).continuousOn hmap,
    by simp, fun t ht ↦ ?_⟩
  simpa [HasArcDerivAt, add_assoc] using hγ.2.2.2 (s + t) (hmap ht)

/-- Concatenation of two finite-horizon solutions when the first has left limit `b` at `T₁` and
the second starts at `b`. -/
theorem ArcField.IsSolutionOnIco.concat {Φ : ArcField M} {a b : M} {T₁ T₂ : ℝ} {γ₁ γ₂ : ℝ → M}
    (h₁ : Φ.IsSolutionOnIco a T₁ γ₁) (hlim : Tendsto γ₁ (𝓝[<] T₁) (𝓝 b))
    (h₂ : Φ.IsSolutionOnIco b T₂ γ₂) :
    Φ.IsSolutionOnIco a (T₁ + T₂) (fun t ↦ if t < T₁ then γ₁ t else γ₂ (t - T₁)) := by
  set γ : ℝ → M := fun t ↦ if t < T₁ then γ₁ t else γ₂ (t - T₁)
  have hshiftCont : ∀ t : ℝ, T₁ ≤ t → t < T₁ + T₂ →
      Tendsto (fun u ↦ γ₂ (u - T₁)) (𝓝[Ico T₁ (T₁ + T₂)] t) (𝓝 (γ₂ (t - T₁))) := fun t ht1 ht2 ↦
    ((h₂.2.1 (t - T₁) ⟨sub_nonneg.mpr ht1, by linarith⟩).comp_of_eq (f := fun u : ℝ ↦ u - T₁)
      (continuous_id.sub continuous_const).continuousWithinAt
      (fun u (hu : u ∈ Ico T₁ (T₁ + T₂)) ↦ ⟨sub_nonneg.mpr hu.1, by linarith [hu.2]⟩) rfl)
  have hcont : ContinuousOn γ (Ico 0 (T₁ + T₂)) := fun t ht ↦ by
    rcases lt_trichotomy t T₁ with hlt | rfl | hgt
    · have hopen : Iio T₁ ∈ 𝓝[Ico 0 (T₁ + T₂)] t :=
        mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hlt)
      have hsub : Ico 0 T₁ ∈ 𝓝[Ico 0 (T₁ + T₂)] t := by
        filter_upwards [self_mem_nhdsWithin, hopen] with u hu1 hu2 using ⟨hu1.1, hu2⟩
      refine ((h₁.2.1 t ⟨ht.1, hlt⟩).mono_of_mem_nhdsWithin hsub).congr_of_eventuallyEq ?_
        (by simp [γ, hlt])
      filter_upwards [hopen] with u (hu : u < T₁); simp [γ, hu]
    · rw [ContinuousWithinAt, show γ t = b by simp [γ, h₂.2.2.1]]
      have hle : 𝓝[Ico 0 (t + T₂)] t ≤ 𝓝[<] t ⊔ 𝓝[Ico t (t + T₂)] t := by
        rw [← nhdsWithin_union]
        exact nhdsWithin_mono t fun u hu ↦
          if h : u < t then Or.inl h else Or.inr ⟨not_lt.mp h, hu.2⟩
      have hsh : Tendsto (fun u ↦ γ₂ (u - t)) (𝓝[Ico t (t + T₂)] t) (𝓝 b) := by
        simpa [h₂.2.2.1] using hshiftCont t le_rfl (by linarith [h₂.1])
      refine Tendsto.mono_left (tendsto_sup.mpr ⟨hlim.congr' ?_, hsh.congr' ?_⟩) hle
      · filter_upwards [self_mem_nhdsWithin] with u (hu : u < t); simp [γ, hu]
      · filter_upwards [self_mem_nhdsWithin] with u (hu : u ∈ Ico t (t + T₂))
        simp [γ, not_lt.mpr hu.1]
    · rw [ContinuousWithinAt, show γ t = γ₂ (t - T₁) by simp [γ, not_lt.mpr hgt.le]]
      have hopen : Ioi T₁ ∈ 𝓝[Ico 0 (T₁ + T₂)] t :=
        mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hgt)
      have hsub : Ico T₁ (T₁ + T₂) ∈ 𝓝[Ico 0 (T₁ + T₂)] t := by
        filter_upwards [self_mem_nhdsWithin, hopen] with u hu1 (hu2 : T₁ < u) using ⟨hu2.le, hu1.2⟩
      refine ((hshiftCont t hgt.le ht.2).mono_left (nhdsWithin_le_iff.mpr hsub)).congr' ?_
      filter_upwards [hopen] with u (hu : T₁ < u); simp [γ, not_lt.mpr hu.le]
  refine ⟨add_pos h₁.1 h₂.1, hcont, by simp [γ, h₁.1, h₁.2.2.1], fun t ht ↦ ?_⟩
  by_cases hlt : t < T₁
  · refine (h₁.2.2.2 t ⟨ht.1, hlt⟩).congr_eventually (by simp [γ, hlt]) ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hlt)] with s hs
    simp [γ, show t + s < T₁ by linarith [hs.2]]
  · have hge : T₁ ≤ t := not_lt.mp hlt
    have hder' : HasArcDerivAt Φ (fun u ↦ γ₂ (u - T₁)) t := by
      simpa [HasArcDerivAt, add_sub_right_comm] using
        h₂.2.2.2 (t - T₁) ⟨sub_nonneg.mpr hge, by linarith [ht.2]⟩
    refine hder'.congr_eventually (by simp [γ, not_lt.mpr hge]) ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    simp [γ, not_lt.mpr (show T₁ ≤ t + s by linarith)]

end Solutions

section Conditions
variable {M : Type*} [MetricSpace M]

/-- Condition AL: around every point there exist a ball and time threshold on which
`d(Φ(x, t), Φ(v, t)) ≤ d(x, v) (1 + t Λ(x, v, t))` with `Λ` bounded above. -/
def ConditionAL (Φ : M → unitInterval → M) : Prop :=
  ∃ Λ : M → M → unitInterval → ℝ, ∀ a : M, ∃ r > 0, ∃ ε > 0, ∃ C : ℝ,
    ∀ x ∈ Metric.ball a r, ∀ v ∈ Metric.ball a r, ∀ t : unitInterval, (t : ℝ) < ε →
      dist (Φ x t) (Φ v t) ≤ dist x v * (1 + (t : ℝ) * Λ x v t) ∧ Λ x v t ≤ C
lemma conditionAL_def (Φ : M → unitInterval → M) :
    ConditionAL Φ = (∃ Λ : M → M → unitInterval → ℝ, ∀ a : M, ∃ r > 0, ∃ ε > 0, ∃ C : ℝ,
      ∀ x ∈ Metric.ball a r, ∀ v ∈ Metric.ball a r, ∀ t : unitInterval, (t : ℝ) < ε →
        dist (Φ x t) (Φ v t) ≤ dist x v * (1 + (t : ℝ) * Λ x v t) ∧ Λ x v t ≤ C) := rfl

/-- Condition AL is equivalent to local existence of `r > 0`, `ε ∈ (0, 1/2]`, and `L ≥ 0` with
`dist (Φ x t) (Φ v t) ≤ dist x v * (1 + L * t)` on `Metric.ball a r` for `t < ε`. -/
theorem conditionAL_iff_exists_local_lipschitz {Φ : M → unitInterval → M} :
    ConditionAL Φ ↔ ∀ a : M, ∃ r > 0, ∃ ε ∈ Ioc (0 : ℝ) (1 / 2), ∃ L ≥ 0,
      ∀ x ∈ Metric.ball a r, ∀ v ∈ Metric.ball a r, ∀ t : unitInterval, (t : ℝ) < ε →
        dist (Φ x t) (Φ v t) ≤ dist x v * (1 + L * (t : ℝ)) := by
  constructor
  · rintro ⟨Λ, hΛ⟩ a
    obtain ⟨r, hr, ε, hε, C, hbound⟩ := hΛ a
    refine ⟨r, hr, min ε (1 / 2), ⟨lt_min hε (by norm_num), min_le_right _ _⟩,
      max C 0, le_max_right _ _, fun x hx v hv t ht ↦ ?_⟩
    obtain ⟨hd, hC⟩ := hbound x hx v hv t (ht.trans_le (min_le_left _ _))
    exact hd.trans (mul_le_mul_of_nonneg_left (by nlinarith [t.2.1, hC.trans (le_max_left C 0)])
      dist_nonneg)
  · intro h; classical
    choose r hr ε hε L hL hbound using h
    refine ⟨fun x v t ↦ if x = v then 0 else ((dist (Φ x t) (Φ v t) / dist x v) - 1) / (t : ℝ),
      fun a ↦ ⟨r a, hr a, ε a, (hε a).1, L a, fun x hx v hv t ht ↦ ?_⟩⟩
    by_cases hxv : x = v
    · subst hxv; simp [hL a]
    · have hpos : 0 < dist x v := dist_pos.mpr hxv
      have hb := hbound a x hx v hv t ht
      by_cases ht0 : (t : ℝ) = 0
      · exact ⟨by simpa [hxv, ht0] using hb, by simp [hxv, ht0, hL a]⟩
      · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
        simp only [hxv, ↓reduceIte]
        have hdiv : dist (Φ x t) (Φ v t) / dist x v ≤ 1 + L a * (t : ℝ) :=
          (div_le_iff₀ hpos).mpr (by linarith [hb])
        refine ⟨by rw [show dist x v * (1 + (t : ℝ) * ((dist (Φ x t) (Φ v t) / dist x v - 1) /
          (t : ℝ))) = dist (Φ x t) (Φ v t) by field_simp [hpos.ne', htpos.ne']; ring], ?_⟩
        rw [div_le_iff₀ htpos]; linarith

/-- Condition BL: around every point there exist a ball and time threshold on which
`d(Φ(x, t + s), Φ(Φ(x, t), s)) ≤ t * s * Ω(x, t, s)` with `Ω ≥ 0` bounded above. -/
def ConditionBL (Φ : M → unitInterval → M) : Prop :=
  ∃ Ω : M → unitInterval → unitInterval → ℝ, (∀ x t s, 0 ≤ Ω x t s) ∧
    ∀ a : M, ∃ r > 0, ∃ ε > 0, ∃ C : ℝ,
      ∀ x ∈ Metric.ball a r, ∀ t s : unitInterval, (t : ℝ) < ε → (s : ℝ) < ε →
        ∀ hts : (t : ℝ) + (s : ℝ) ∈ Icc (0 : ℝ) 1,
          dist (Φ x ⟨(t : ℝ) + (s : ℝ), hts⟩) (Φ (Φ x t) s) ≤ (t : ℝ) * (s : ℝ) * Ω x t s ∧
            Ω x t s ≤ C
lemma conditionBL_def (Φ : M → unitInterval → M) :
    ConditionBL Φ = (∃ Ω : M → unitInterval → unitInterval → ℝ, (∀ x t s, 0 ≤ Ω x t s) ∧
      ∀ a : M, ∃ r > 0, ∃ ε > 0, ∃ C : ℝ,
        ∀ x ∈ Metric.ball a r, ∀ t s : unitInterval, (t : ℝ) < ε → (s : ℝ) < ε →
          ∀ hts : (t : ℝ) + (s : ℝ) ∈ Icc (0 : ℝ) 1,
            dist (Φ x ⟨(t : ℝ) + (s : ℝ), hts⟩) (Φ (Φ x t) s) ≤ (t : ℝ) * (s : ℝ) * Ω x t s ∧
              Ω x t s ≤ C) := rfl

/-- Condition BL is equivalent to local existence of `r > 0`, `ε ∈ (0, 1/2]`, and `M₀ ≥ 0` with
`dist (Φ x (t + s)) (Φ (Φ x t) s) ≤ M₀ * t * s` on `Metric.ball a r` for `t, s < ε`. -/
theorem conditionBL_iff_exists_local_commutator {Φ : M → unitInterval → M} :
    ConditionBL Φ ↔ ∀ a : M, ∃ r > 0, ∃ ε ∈ Ioc (0 : ℝ) (1 / 2), ∃ M₀ ≥ 0,
      ∀ x ∈ Metric.ball a r, ∀ t s : unitInterval, (t : ℝ) < ε → (s : ℝ) < ε →
        ∀ hts : (t : ℝ) + (s : ℝ) ∈ Icc (0 : ℝ) 1,
          dist (Φ x ⟨(t : ℝ) + (s : ℝ), hts⟩) (Φ (Φ x t) s) ≤ M₀ * (t : ℝ) * (s : ℝ) := by
  constructor
  · rintro ⟨Ω, _, hΩ⟩ a
    obtain ⟨r, hr, ε, hε, C, hbound⟩ := hΩ a
    refine ⟨r, hr, min ε (1 / 2), ⟨lt_min hε (by norm_num), min_le_right _ _⟩,
      max C 0, le_max_right _ _, fun x hx t s ht hs hts ↦ ?_⟩
    obtain ⟨hd, hC⟩ := hbound x hx t s (ht.trans_le (min_le_left _ _))
      (hs.trans_le (min_le_left _ _)) hts
    nlinarith [mul_nonneg t.2.1 s.2.1, hC.trans (le_max_left C 0)]
  · intro h; classical
    choose r hr ε hε M₀ hM₀ hbound using h
    refine ⟨fun x t s ↦ if hts : (t : ℝ) + (s : ℝ) ∈ Icc (0 : ℝ) 1 then
        dist (Φ x ⟨(t : ℝ) + (s : ℝ), hts⟩) (Φ (Φ x t) s) / ((t : ℝ) * (s : ℝ)) else 0,
      fun x t s ↦ by
        dsimp only; split_ifs; exacts [div_nonneg dist_nonneg (mul_nonneg t.2.1 s.2.1), le_rfl],
      fun a ↦ ⟨r a, hr a, ε a, (hε a).1, M₀ a, fun x hx t s ht hs hts ↦ ?_⟩⟩
    have hb := hbound a x hx t s ht hs hts
    by_cases hts0 : (t : ℝ) * (s : ℝ) = 0
    · rw [mul_assoc, hts0, mul_zero] at hb
      have heq : Φ x ⟨(t : ℝ) + (s : ℝ), hts⟩ = Φ (Φ x t) s := dist_le_zero.mp hb
      simp [hts, hts0, heq, hM₀ a]
    · have hpos : 0 < (t : ℝ) * (s : ℝ) := lt_of_le_of_ne (mul_nonneg t.2.1 s.2.1) (Ne.symm hts0)
      exact ⟨by simp only [hts, ↓reduceDIte]; rw [mul_div_cancel₀ _ hpos.ne'],
        by simp only [hts, ↓reduceDIte]; rw [div_le_iff₀ hpos]; linarith⟩

end Conditions

section UniquenessAndMaximal
variable {M : Type*} [MetricSpace M]

/-- An arc field has short-time unique solutions if from every point `a : M` there exists `T > 0`
admitting a solution on `[0, T)` such that any two solutions on positive horizons `T₁, T₂` agree
on `[0, min (min T₁ T₂) T)`. -/
def ArcField.HasShortTimeUniqueSolutions (Φ : ArcField M) : Prop :=
  ∀ a : M, ∃ T > (0 : ℝ), (∃ γ, Φ.IsSolutionOnIco a T γ) ∧
    ∀ T₁ > (0 : ℝ), ∀ T₂ > (0 : ℝ), ∀ γ₁ γ₂,
      Φ.IsSolutionOnIco a T₁ γ₁ → Φ.IsSolutionOnIco a T₂ γ₂ →
        EqOn γ₁ γ₂ (Ico 0 (min (min T₁ T₂) T))
lemma ArcField.hasShortTimeUniqueSolutions_def (Φ : ArcField M) :
    Φ.HasShortTimeUniqueSolutions = (∀ a : M, ∃ T > (0 : ℝ), (∃ γ, Φ.IsSolutionOnIco a T γ) ∧
      ∀ T₁ > (0 : ℝ), ∀ T₂ > (0 : ℝ), ∀ γ₁ γ₂, Φ.IsSolutionOnIco a T₁ γ₁ →
        Φ.IsSolutionOnIco a T₂ γ₂ → EqOn γ₁ γ₂ (Ico 0 (min (min T₁ T₂) T))) := rfl

private lemma tendsto_sub_nhdsGT (t : ℝ) : Tendsto (fun z : ℝ ↦ z - t) (𝓝[>] t) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · simpa using ((continuous_sub_right t).tendsto t).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z (hz : t < z) using sub_pos.mpr hz

private lemma right_dini_dist_le_of_conditionAL {Φ : ArcField M} {γ₁ γ₂ : ℝ → M} {a : M}
    {r ε L : ℝ} (hε0 : 0 < ε)
    (hAL : ∀ x ∈ Metric.ball a r, ∀ v ∈ Metric.ball a r, ∀ s : unitInterval, (s : ℝ) < ε →
      dist (Φ x s) (Φ v s) ≤ dist x v * (1 + L * (s : ℝ)))
    {t : ℝ} (h1 : HasArcDerivAt Φ γ₁ t) (h2 : HasArcDerivAt Φ γ₂ t)
    (hb1 : γ₁ t ∈ Metric.ball a r) (hb2 : γ₂ t ∈ Metric.ball a r)
    {c : ℝ} (hc : L * dist (γ₁ t) (γ₂ t) < c) :
    ∃ᶠ z in 𝓝[>] t, (z - t)⁻¹ * (dist (γ₁ z) (γ₂ z) - dist (γ₁ t) (γ₂ t)) < c := by
  have hdiff : 0 < (c - L * dist (γ₁ t) (γ₂ t)) / 2 := by linarith
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      s⁻¹ * (dist (γ₁ (t + s)) (γ₂ (t + s)) - dist (γ₁ t) (γ₂ t)) < c := by
    filter_upwards [(tendsto_order.mp h1).2 _ hdiff, (tendsto_order.mp h2).2 _ hdiff,
      Ioo_mem_nhdsGT (lt_min hε0 zero_lt_one)] with s hs1 hs2 hsm
    let u : unitInterval := ⟨s, hsm.1.le, (hsm.2.trans_le (min_le_right _ _)).le⟩
    rw [Set.projIcc_of_mem zero_le_one u.2] at hs1 hs2
    have ht1 := dist_triangle (γ₁ (t + s)) (Φ (γ₂ t) u) (γ₂ (t + s))
    rw [dist_comm (Φ (γ₂ t) u)] at ht1; rw [inv_mul_eq_div]; refine (div_lt_iff₀ hsm.1).mpr ?_
    linarith [dist_triangle (γ₁ (t + s)) (Φ (γ₁ t) u) (Φ (γ₂ t) u),
      hAL (γ₁ t) hb1 (γ₂ t) hb2 u (hsm.2.trans_le (min_le_left _ _)),
      (div_lt_iff₀ hsm.1).mp hs1, (div_lt_iff₀ hsm.1).mp hs2]
  exact ((tendsto_sub_nhdsGT t).eventually hev).frequently.mono fun z hz ↦ by
    simpa [add_sub_cancel] using hz

private lemma eqOn_of_local_agree {Φ : ArcField M} {a : M} {T₁ T₂ : ℝ≥0∞} {γ₁ γ₂ : ℝ → M}
    (h₁ : Φ.IsSolution a T₁ γ₁) (h₂ : Φ.IsSolution a T₂ γ₂)
    (hstep : ∀ t ∈ timeInterval (min T₁ T₂), ∀ t₀ ∈ Ico 0 t, γ₁ t₀ = γ₂ t₀ →
      ∃ δ > (0 : ℝ), ∀ u ∈ Icc t₀ (min (t₀ + δ) t), γ₁ u = γ₂ u) :
    EqOn γ₁ γ₂ (timeInterval (min T₁ T₂)) := by
  intro t ht; by_contra hne
  let S : Set ℝ := {u ∈ Icc 0 t | γ₁ u ≠ γ₂ u}
  have hSne : S.Nonempty := ⟨t, ⟨ht.1, le_rfl⟩, hne⟩
  have hSbd : BddBelow S := ⟨0, fun _ hu ↦ hu.1.1⟩
  let t₀ : ℝ := sInf S
  have ht₀_ge : 0 ≤ t₀ := le_csInf hSne fun _ hu ↦ hu.1.1
  have ht₀_le : t₀ ≤ t := csInf_le hSbd ⟨⟨ht.1, le_rfl⟩, hne⟩
  have hIcc_sub : Icc 0 t ⊆ timeInterval (min T₁ T₂) := fun u hu ↦
    ⟨hu.1, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hu.2) ht.2⟩
  have heq_t₀ : γ₁ t₀ = γ₂ t₀ := by
    by_cases hz : t₀ = 0
    · rw [hz, h₁.2.2.1, h₂.2.2.1]
    · have hpos : 0 < t₀ := lt_of_le_of_ne ht₀_ge (Ne.symm hz)
      have hsub : Icc 0 t ∈ 𝓝[<] t₀ := by
        filter_upwards [Ioo_mem_nhdsLT hpos] with u hu using ⟨hu.1.le, hu.2.le.trans ht₀_le⟩
      have hl1 := (h₁.2.1.mono (hIcc_sub.trans (timeInterval_mono (min_le_left _ _))) t₀
        ⟨ht₀_ge, ht₀_le⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr hsub)
      have hl2 := (h₂.2.1.mono (hIcc_sub.trans (timeInterval_mono (min_le_right _ _))) t₀
        ⟨ht₀_ge, ht₀_le⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr hsub)
      refine tendsto_nhds_unique hl1 (hl2.congr' ?_)
      filter_upwards [Ioo_mem_nhdsLT hpos] with u hu
      exact by_contra fun hneq ↦ not_le_of_gt hu.2 (csInf_le hSbd ⟨⟨hu.1.le, hu.2.le.trans ht₀_le⟩,
        Ne.symm hneq⟩)
  have ht₀_lt : t₀ < t := lt_of_le_of_ne ht₀_le fun h ↦ hne (h ▸ heq_t₀)
  obtain ⟨δ, hδ, hag⟩ := hstep t ht t₀ ⟨ht₀_ge, ht₀_lt⟩ heq_t₀
  obtain ⟨u, huS, hu_lt⟩ := exists_lt_of_csInf_lt hSne
    (lt_add_of_pos_right t₀ (lt_min hδ (sub_pos.mpr ht₀_lt)))
  exact huS.2 (hag u ⟨csInf_le hSbd huS, le_min (by linarith [min_le_left δ (t - t₀)])
    (by linarith [min_le_right δ (t - t₀)])⟩)

/-- Under Condition AL, any two solutions starting from `a` agree on `timeInterval (min T₁ T₂)`. -/
theorem ArcField.eqOn_of_conditionAL {Φ : ArcField M} (hAL : ConditionAL Φ) {a : M}
    {T₁ T₂ : ℝ≥0∞} {γ₁ γ₂ : ℝ → M} (h₁ : Φ.IsSolution a T₁ γ₁) (h₂ : Φ.IsSolution a T₂ γ₂) :
    EqOn γ₁ γ₂ (timeInterval (min T₁ T₂)) := by
  have hAL' := conditionAL_iff_exists_local_lipschitz.mp hAL
  refine eqOn_of_local_agree h₁ h₂ fun t ht t₀ ht₀ heq_t₀ ↦ ?_
  have hIcc_sub : Icc 0 t ⊆ timeInterval (min T₁ T₂) := fun u hu ↦
    ⟨hu.1, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hu.2) ht.2⟩
  have hc1 := h₁.2.1.mono (hIcc_sub.trans (timeInterval_mono (min_le_left _ _)))
  have hc2 := h₂.2.1.mono (hIcc_sub.trans (timeInterval_mono (min_le_right _ _)))
  obtain ⟨r, hr, ε, hε, L, _, hALloc⟩ := hAL' (γ₁ t₀)
  obtain ⟨δ₁, hδ₁, hb1⟩ := Metric.nhdsWithin_basis_ball.mem_iff.mp
    (((hc1.mono (Icc_subset_Icc_left ht₀.1)) t₀ ⟨le_rfl, ht₀.2.le⟩).tendsto
      (Metric.ball_mem_nhds (γ₁ t₀) hr))
  obtain ⟨δ₂, hδ₂, hb2⟩ := Metric.nhdsWithin_basis_ball.mem_iff.mp
    (((hc2.mono (Icc_subset_Icc_left ht₀.1)) t₀ ⟨le_rfl, ht₀.2.le⟩).tendsto
      (heq_t₀ ▸ Metric.ball_mem_nhds (γ₁ t₀) hr))
  let δ : ℝ := min (min δ₁ δ₂ / 2) (t - t₀)
  have hδpos : 0 < δ := lt_min (half_pos (lt_min hδ₁ hδ₂)) (sub_pos.mpr ht₀.2)
  have hδ_le_t : t₀ + δ ≤ t := by linarith [min_le_right (min δ₁ δ₂ / 2) (t - t₀)]
  have hgron : ∀ u ∈ Icc t₀ (t₀ + δ), dist (γ₁ u) (γ₂ u) ≤ gronwallBound 0 L 0 (u - t₀) := by
    refine le_gronwallBound_of_liminf_deriv_right_le
      (f := fun u ↦ dist (γ₁ u) (γ₂ u)) (f' := fun u ↦ L * dist (γ₁ u) (γ₂ u))
      (continuous_dist.comp_continuousOn ((hc1.mono (Icc_subset_Icc ht₀.1 hδ_le_t)).prodMk
        (hc2.mono (Icc_subset_Icc ht₀.1 hδ_le_t))))
      ?_ (by simp [heq_t₀]) (fun _ _ ↦ by linarith)
    intro u hu c hc; have hu_mem : u ∈ Icc t₀ t := ⟨hu.1, hu.2.le.trans hδ_le_t⟩
    have hu_dist : dist u t₀ < min δ₁ δ₂ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
      linarith [hu.2, min_le_left (min δ₁ δ₂ / 2) (t - t₀), lt_min hδ₁ hδ₂]
    have hu_int := hIcc_sub ⟨ht₀.1.trans hu.1, hu_mem.2⟩
    exact right_dini_dist_le_of_conditionAL hε.1 hALloc
      (h₁.2.2.2 u (timeInterval_min T₁ T₂ ▸ hu_int).1)
      (h₂.2.2.2 u (timeInterval_min T₁ T₂ ▸ hu_int).2)
      (hb1 ⟨hu_dist.trans_le (min_le_left _ _), hu_mem⟩)
      (heq_t₀.symm ▸ hb2 ⟨hu_dist.trans_le (min_le_right _ _), hu_mem⟩) hc
  refine ⟨δ, hδpos, fun u hu ↦ dist_le_zero.mp ?_⟩
  simpa [gronwallBound_ε0_δ0] using hgron u ⟨hu.1, hu.2.trans (min_le_left _ _)⟩

/-- Short-time uniqueness implies uniqueness on the intersection of any two solution domains. -/
theorem ArcField.eqOn_of_shortTimeUnique {Φ : ArcField M} (huniq : Φ.HasShortTimeUniqueSolutions)
    {a : M} {T₁ T₂ : ℝ≥0∞} {γ₁ γ₂ : ℝ → M} (h₁ : Φ.IsSolution a T₁ γ₁)
    (h₂ : Φ.IsSolution a T₂ γ₂) : EqOn γ₁ γ₂ (timeInterval (min T₁ T₂)) := by
  refine eqOn_of_local_agree h₁ h₂ fun t ht t₀ ht₀ heq_t₀ ↦ ?_
  obtain ⟨T_b, hTb, _, hloc⟩ := huniq (γ₁ t₀)
  have ht₀_mem : t₀ ∈ timeInterval (min T₁ T₂) :=
    ⟨ht₀.1, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ht₀.2.le) ht.2⟩
  set δ := t - t₀; have hδpos : 0 < δ := sub_pos.mpr ht₀.2
  have hsub_le : ∀ {T : ℝ≥0∞}, t₀ ∈ timeInterval T → t ∈ timeInterval T →
      ENNReal.ofReal δ ≤ T - ENNReal.ofReal t₀ := fun ht₀T htT ↦ by
    rw [ENNReal.le_sub_iff_add_le_right ENNReal.ofReal_ne_top ht₀T.2.le,
      ← ENNReal.ofReal_add hδpos.le ht₀.1, add_comm, add_sub_cancel]; exact htT.2.le
  have hico1 := (Φ.isSolution_ofReal_iff (γ₁ t₀) hδpos _).mp
    ((h₁.shift (timeInterval_min T₁ T₂ ▸ ht₀_mem).1).mono (ENNReal.ofReal_pos.mpr hδpos)
      (hsub_le (timeInterval_min T₁ T₂ ▸ ht₀_mem).1 (timeInterval_min T₁ T₂ ▸ ht).1))
  have hico2 := (Φ.isSolution_ofReal_iff (γ₁ t₀) hδpos _).mp
    ((by rw [heq_t₀]; exact h₂.shift (timeInterval_min T₁ T₂ ▸ ht₀_mem).2 :
      Φ.IsSolution (γ₁ t₀) _ _).mono (ENNReal.ofReal_pos.mpr hδpos)
      (hsub_le (timeInterval_min T₁ T₂ ▸ ht₀_mem).2 (timeInterval_min T₁ T₂ ▸ ht).2))
  have heq_loc := hloc δ hδpos δ hδpos _ _ hico1 hico2
  refine ⟨min δ T_b / 2, half_pos (lt_min hδpos hTb), fun u hu ↦ ?_⟩
  have hsame : γ₁ (t₀ + (u - t₀)) = γ₂ (t₀ + (u - t₀)) := heq_loc ⟨sub_nonneg.mpr hu.1,
    by rw [min_self]; linarith [hu.2.trans (min_le_left _ _), lt_min hδpos hTb]⟩
  rwa [add_sub_cancel] at hsame

/-- Maximal solution gluing (Calcaterra–Bleecker): if `Φ` has short-time unique solutions, then
every initial point `a : M` admits a maximal solution `γ*` on `[0, T*)` (`0 < T* ≤ ⊤`) extending
every solution starting at `a`. -/
theorem ArcField.exists_maximal_solution_of_shortTimeUnique {Φ : ArcField M}
    (huniq : Φ.HasShortTimeUniqueSolutions) (a : M) :
    ∃ (Tstar : ℝ≥0∞) (γstar : ℝ → M), 0 < Tstar ∧ Φ.IsSolution a Tstar γstar ∧
      ∀ (T : ℝ≥0∞) (γ : ℝ → M), Φ.IsSolution a T γ →
        T ≤ Tstar ∧ EqOn γ γstar (timeInterval T) := by
  classical
  let Tstar : ℝ≥0∞ := ⨆ (T : ℝ≥0∞) (_ : ∃ γ, Φ.IsSolution a T γ), T
  obtain ⟨T₀, hT₀, ⟨γ₀, hγ₀⟩, _⟩ := huniq a
  have hT₀_sol := (Φ.isSolution_ofReal_iff a hT₀ γ₀).mpr hγ₀
  have hTstar_pos : 0 < Tstar := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hT₀)
    (le_iSup₂_of_le (ENNReal.ofReal T₀) ⟨γ₀, hT₀_sol⟩ le_rfl)
  have hex_at : ∀ t ∈ timeInterval Tstar, ∃ T γ, Φ.IsSolution a T γ ∧ t ∈ timeInterval T :=
    fun t ht ↦ by
      obtain ⟨T, hT⟩ := lt_iSup_iff.mp ht.2
      obtain ⟨hex, hlt⟩ := lt_iSup_iff.mp hT; obtain ⟨γ, hγ⟩ := hex
      exact ⟨T, γ, hγ, ht.1, hlt⟩
  let γstar : ℝ → M := fun t ↦
    if ht : t ∈ timeInterval Tstar then (hex_at t ht).choose_spec.choose t else a
  have hagree : ∀ (T : ℝ≥0∞) (γ : ℝ → M), Φ.IsSolution a T γ →
      T ≤ Tstar ∧ EqOn γ γstar (timeInterval T) := fun T γ hγ ↦ by
    have hleT : T ≤ Tstar := le_iSup₂_of_le T ⟨γ, hγ⟩ le_rfl
    refine ⟨hleT, fun t ht ↦ ?_⟩
    have htstar := timeInterval_mono hleT ht
    simp only [γstar, htstar, ↓reduceDIte]
    have hspec := (hex_at t htstar).choose_spec.choose_spec
    exact Φ.eqOn_of_shortTimeUnique huniq hγ hspec.1 (timeInterval_min _ _ ▸ ⟨ht, hspec.2⟩)
  have hupper : ∀ (T : ℝ≥0∞) (γ : ℝ → M), Φ.IsSolution a T γ → ∀ t ∈ timeInterval T,
      ∃ b > t, ∀ u : ℝ, 0 ≤ u → u < b → u ∈ timeInterval T := fun T γ hγ t htT ↦ by
    by_cases htop : T = ⊤
    · exact ⟨t + 1, by linarith, fun u hu _ ↦ by rw [htop, timeInterval_top]; exact hu⟩
    · rw [timeInterval_eq_Ico_toReal hγ.1 (lt_top_iff_ne_top.mpr htop)] at htT
      refine ⟨T.toReal, htT.2, fun u hu0 hult ↦ ?_⟩
      rw [timeInterval_eq_Ico_toReal hγ.1 (lt_top_iff_ne_top.mpr htop)]; exact ⟨hu0, hult⟩
  refine ⟨Tstar, γstar, hTstar_pos, ⟨hTstar_pos, fun t ht ↦ ?_, ?_, fun t ht ↦ ?_⟩, hagree⟩
  · obtain ⟨T, γ, hγ, htT⟩ := hex_at t ht; obtain ⟨b, hbt, hb⟩ := hupper T γ hγ t htT
    have hsub : timeInterval T ∈ 𝓝[timeInterval Tstar] t := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hbt)] with u hu hult using hb u hu.1 hult
    refine ((hγ.2.1 t htT).mono_of_mem_nhdsWithin hsub).congr_of_eventuallyEq ?_
      ((hagree T γ hγ).2 htT).symm
    filter_upwards [hsub] with u hu using ((hagree T γ hγ).2 hu).symm
  · rw [← (hagree _ γ₀ hT₀_sol).2 (zero_mem_timeInterval (ENNReal.ofReal_pos.mpr hT₀)),
      hT₀_sol.2.2.1]
  · obtain ⟨T, γ, hγ, htT⟩ := hex_at t ht; obtain ⟨b, hbt, hb⟩ := hupper T γ hγ t htT
    refine (hγ.2.2.2 t htT).congr_eventually ((hagree T γ hγ).2 htT) ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hbt)] with s hs
    exact (hagree T γ hγ).2 (hb (t + s) (by linarith [htT.1, hs.1]) (by linarith [hs.2]))

end UniquenessAndMaximal

section EulerExistence
variable {M : Type*} [MetricSpace M]

private noncomputable def eulerSteps (Φ : ArcField M) (steps : List ℝ) (y : M) : M :=
  steps.foldl (fun z δ ↦ Φ z (Set.projIcc 0 1 zero_le_one δ)) y

private lemma eulerSteps_append (Φ : ArcField M) (s₁ s₂ : List ℝ) (y : M) :
    eulerSteps Φ (s₁ ++ s₂) y = eulerSteps Φ s₂ (eulerSteps Φ s₁ y) := by
  simp [eulerSteps, List.foldl_append]

private lemma list_sum_nonneg {l : List ℝ} (hl : ∀ x ∈ l, 0 ≤ x) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih => exact add_nonneg (hl a (by simp)) (ih fun x hx ↦ hl x (by simp [hx]))

private lemma eulerSteps_ball_and_dist {Φ : ArcField M} {a : M} {r R : ℝ} (hR : 0 ≤ R)
    (hsp : ∀ z ∈ Metric.ball a r, Φ.speed z ≤ R) {steps : List ℝ}
    (hsteps : ∀ δ ∈ steps, 0 ≤ δ ∧ δ ≤ 1) {y : M} (hy : dist y a + R * steps.sum < r) :
    eulerSteps Φ steps y ∈ Metric.ball a r ∧ dist (eulerSteps Φ steps y) y ≤ R * steps.sum := by
  induction steps generalizing y with
  | nil => simpa [eulerSteps, Metric.mem_ball] using hy
  | cons δ rest ih =>
    have hδ := hsteps δ (by simp)
    have hrest : ∀ d ∈ rest, 0 ≤ d ∧ d ≤ 1 := fun d hd ↦ hsteps d (by simp [hd])
    have hrest_sum := list_sum_nonneg fun d hd ↦ (hrest d hd).1
    simp only [List.sum_cons] at hy ⊢
    have hy_b : y ∈ Metric.ball a r :=
      Metric.mem_ball.mpr (by linarith [mul_nonneg hR (add_nonneg hδ.1 hrest_sum)])
    let u : unitInterval := ⟨δ, hδ.1, hδ.2⟩
    have hstep : dist (Φ y u) y ≤ R * δ := (Φ.dist_le_speed_mul_self y u).trans
      (mul_le_mul_of_nonneg_right (hsp y hy_b) hδ.1)
    obtain ⟨hmem, hdist⟩ := ih hrest (y := Φ y u) (by linarith [dist_triangle (Φ y u) y a])
    change eulerSteps Φ rest (Φ y (Set.projIcc 0 1 zero_le_one δ)) ∈ Metric.ball a r ∧
      dist (eulerSteps Φ rest (Φ y (Set.projIcc 0 1 zero_le_one δ))) y ≤ R * (δ + rest.sum)
    rw [Set.projIcc_of_mem zero_le_one u.2]
    exact ⟨hmem, (dist_triangle _ (Φ y u) _).trans (by linarith)⟩

private lemma eulerSteps_lipschitz {Φ : ArcField M} {a : M} {r ε₀ R L : ℝ}
    (hε₀_le : ε₀ ≤ 1) (hR : 0 ≤ R) (hsp : ∀ z ∈ Metric.ball a r, Φ.speed z ≤ R)
    (hAL : ∀ x ∈ Metric.ball a r, ∀ v ∈ Metric.ball a r, ∀ t : unitInterval, (t : ℝ) < ε₀ →
      dist (Φ x t) (Φ v t) ≤ dist x v * (1 + L * (t : ℝ))) {steps : List ℝ}
    (hsteps : ∀ δ ∈ steps, 0 ≤ δ ∧ δ < ε₀) {y₁ y₂ : M}
    (hy₁ : dist y₁ a + R * steps.sum < r) (hy₂ : dist y₂ a + R * steps.sum < r) :
    dist (eulerSteps Φ steps y₁) (eulerSteps Φ steps y₂) ≤
      Real.exp (L * steps.sum) * dist y₁ y₂ := by
  induction steps generalizing y₁ y₂ with
  | nil => simp [eulerSteps]
  | cons δ rest ih =>
    have hδ := hsteps δ (by simp)
    have hrest : ∀ d ∈ rest, 0 ≤ d ∧ d < ε₀ := fun d hd ↦ hsteps d (by simp [hd])
    have hpos_prod := mul_nonneg hR (add_nonneg hδ.1 (list_sum_nonneg fun d hd ↦ (hrest d hd).1))
    simp only [List.sum_cons] at hy₁ hy₂ ⊢
    have hy₁_b : y₁ ∈ Metric.ball a r := Metric.mem_ball.mpr (by linarith)
    have hy₂_b : y₂ ∈ Metric.ball a r := Metric.mem_ball.mpr (by linarith)
    let u : unitInterval := ⟨δ, hδ.1, hδ.2.le.trans hε₀_le⟩
    have hs1 : dist (Φ y₁ u) y₁ ≤ R * δ := (Φ.dist_le_speed_mul_self y₁ u).trans
      (mul_le_mul_of_nonneg_right (hsp y₁ hy₁_b) hδ.1)
    have hs2 : dist (Φ y₂ u) y₂ ≤ R * δ := (Φ.dist_le_speed_mul_self y₂ u).trans
      (mul_le_mul_of_nonneg_right (hsp y₂ hy₂_b) hδ.1)
    have hih := ih hrest (y₁ := Φ y₁ u) (y₂ := Φ y₂ u)
      (by linarith [dist_triangle (Φ y₁ u) y₁ a]) (by linarith [dist_triangle (Φ y₂ u) y₂ a])
    have hexp : 1 + L * δ ≤ Real.exp (L * δ) := by
      simpa [add_comm] using Real.add_one_le_exp (L * δ)
    change dist (eulerSteps Φ rest (Φ y₁ (Set.projIcc 0 1 zero_le_one δ)))
      (eulerSteps Φ rest (Φ y₂ (Set.projIcc 0 1 zero_le_one δ))) ≤ _
    rw [Set.projIcc_of_mem zero_le_one u.2]
    calc dist (eulerSteps Φ rest (Φ y₁ u)) (eulerSteps Φ rest (Φ y₂ u))
        ≤ Real.exp (L * rest.sum) * (dist y₁ y₂ * (1 + L * δ)) :=
          hih.trans (mul_le_mul_of_nonneg_left (hAL y₁ hy₁_b y₂ hy₂_b u hδ.2) (Real.exp_pos _).le)
      _ ≤ Real.exp (L * rest.sum) * (dist y₁ y₂ * Real.exp (L * δ)) := by gcongr
      _ = Real.exp (L * (δ + rest.sum)) * dist y₁ y₂ := by rw [mul_add, Real.exp_add]; ring

private lemma eulerSteps_single_refinement {Φ : ArcField M} {a : M} {r ε₀ R L M₀ : ℝ}
    (hε₀_le : ε₀ ≤ 1 / 2) (hR : 0 ≤ R) (hL : 0 ≤ L) (hM₀ : 0 ≤ M₀)
    (hsp : ∀ z ∈ Metric.ball a r, Φ.speed z ≤ R)
    (hBL : ∀ x ∈ Metric.ball a r, ∀ t s : unitInterval, (t : ℝ) < ε₀ → (s : ℝ) < ε₀ →
      ∀ hts : (t : ℝ) + (s : ℝ) ∈ Icc (0 : ℝ) 1,
        dist (Φ x ⟨(t : ℝ) + (s : ℝ), hts⟩) (Φ (Φ x t) s) ≤ M₀ * (t : ℝ) * (s : ℝ))
    {steps : List ℝ} (hsteps : ∀ δ ∈ steps, 0 ≤ δ) (hsum_lt : steps.sum < ε₀) {y : M}
    (hy : dist y a + R * steps.sum < r) :
    dist (Φ y (Set.projIcc 0 1 zero_le_one steps.sum)) (eulerSteps Φ steps y) ≤
      (1 / 2) * M₀ * Real.exp (L * steps.sum) * steps.sum ^ 2 := by
  induction steps generalizing y with
  | nil => simp [eulerSteps, Set.projIcc_left, Φ.map_zero]
  | cons δ rest ih =>
    have hδ0 : 0 ≤ δ := hsteps δ (by simp)
    have hrest0 : ∀ d ∈ rest, 0 ≤ d := fun d hd ↦ hsteps d (by simp [hd])
    have hrest_sum0 := list_sum_nonneg hrest0; simp only [List.sum_cons] at hsum_lt hy ⊢
    have hy_b : y ∈ Metric.ball a r :=
      Metric.mem_ball.mpr (by linarith [mul_nonneg hR (add_nonneg hδ0 hrest_sum0)])
    let u : unitInterval := ⟨δ, hδ0, by linarith⟩
    let v : unitInterval := ⟨rest.sum, hrest_sum0, by linarith⟩
    have htot : (u : ℝ) + (v : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨add_nonneg hδ0 hrest_sum0, by linarith⟩
    have hstep_y : dist (Φ y u) y ≤ R * δ := (Φ.dist_le_speed_mul_self y u).trans
      (mul_le_mul_of_nonneg_right (hsp y hy_b) hδ0)
    have hih := ih hrest0 (by linarith) (y := Φ y u) (by linarith [dist_triangle (Φ y u) y a])
    rw [Set.projIcc_of_mem zero_le_one v.2] at hih
    have hbl := hBL y hy_b u v (by linarith) (by linarith) htot
    change dist (Φ y (Set.projIcc 0 1 zero_le_one (δ + rest.sum)))
      (eulerSteps Φ rest (Φ y (Set.projIcc 0 1 zero_le_one δ))) ≤ _
    rw [Set.projIcc_of_mem zero_le_one htot, Set.projIcc_of_mem zero_le_one u.2]
    have hexp_mono : Real.exp (L * rest.sum) ≤ Real.exp (L * (δ + rest.sum)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hexp_ge1 := Real.one_le_exp (mul_nonneg hL (add_nonneg hδ0 hrest_sum0))
    have h1 : M₀ * δ * rest.sum ≤
        (1 / 2) * M₀ * Real.exp (L * (δ + rest.sum)) * (2 * δ * rest.sum) := by
      nlinarith [mul_nonneg (mul_nonneg hM₀ hδ0) hrest_sum0]
    have h2 : (1 / 2) * M₀ * Real.exp (L * rest.sum) * rest.sum ^ 2 ≤
        (1 / 2) * M₀ * Real.exp (L * (δ + rest.sum)) * rest.sum ^ 2 := by gcongr
    have h3 : (1 / 2) * M₀ * Real.exp (L * (δ + rest.sum)) * (2 * δ * rest.sum + rest.sum ^ 2) ≤
        (1 / 2) * M₀ * Real.exp (L * (δ + rest.sum)) * (δ + rest.sum) ^ 2 := by
      gcongr; nlinarith [sq_nonneg δ]
    have htri := (dist_triangle _ (Φ (Φ y u) v) _).trans (add_le_add hbl hih)
    change dist (Φ y ⟨(u : ℝ) + (v : ℝ), htot⟩) (eulerSteps Φ rest (Φ y u)) ≤ _ at htri
    linarith

private inductive IsStepRefinement : List ℝ → List ℝ → Prop
  | nil : IsStepRefinement [] []
  | cons {G R P : List ℝ} {δ : ℝ} :
      (∀ d ∈ G, 0 ≤ d) → G.sum = δ → IsStepRefinement R P → IsStepRefinement (G ++ R) (δ :: P)

private lemma isStepRefinement_sum_eq {Q P : List ℝ} (h : IsStepRefinement Q P) :
    Q.sum = P.sum := by
  induction h with | nil => rfl | cons _ hsum _ ih => simp [List.sum_append, hsum, ih]

private lemma isStepRefinement_mem {Q P : List ℝ} {ε₀ : ℝ}
    (h : IsStepRefinement Q P) (hP : ∀ δ ∈ P, δ < ε₀) : ∀ d ∈ Q, 0 ≤ d ∧ d < ε₀ := by
  induction h with
  | nil => simp
  | @cons G R P' δ hG hsum _ ih =>
    intro d hd; rcases List.mem_append.mp hd with h1 | h2
    · exact ⟨hG d h1, (List.single_le_sum hG d h1).trans_lt (by linarith [hP δ (by simp)])⟩
    · exact ih (fun x hx ↦ hP x (by simp [hx])) d h2

private lemma eulerSteps_refinement_dist {Φ : ArcField M} {a : M} {r ε₀ R L M₀ : ℝ}
    (hε₀_le : ε₀ ≤ 1 / 2) (hR : 0 ≤ R) (hL : 0 ≤ L) (hM₀ : 0 ≤ M₀)
    (hsp : ∀ z ∈ Metric.ball a r, Φ.speed z ≤ R)
    (hAL : ∀ x ∈ Metric.ball a r, ∀ v ∈ Metric.ball a r, ∀ t : unitInterval, (t : ℝ) < ε₀ →
      dist (Φ x t) (Φ v t) ≤ dist x v * (1 + L * (t : ℝ)))
    (hBL : ∀ x ∈ Metric.ball a r, ∀ t s : unitInterval, (t : ℝ) < ε₀ → (s : ℝ) < ε₀ →
      ∀ hts : (t : ℝ) + (s : ℝ) ∈ Icc (0 : ℝ) 1,
        dist (Φ x ⟨(t : ℝ) + (s : ℝ), hts⟩) (Φ (Φ x t) s) ≤ M₀ * (t : ℝ) * (s : ℝ))
    {Q P : List ℝ} (href : IsStepRefinement Q P) (hP : ∀ δ ∈ P, 0 ≤ δ ∧ δ < ε₀) {y : M}
    (hy : dist y a + R * P.sum < r) : dist (eulerSteps Φ P y) (eulerSteps Φ Q y) ≤
      (1 / 2) * M₀ * Real.exp (L * P.sum) * (P.map (· ^ 2)).sum := by
  induction href generalizing y with
  | nil => simp [eulerSteps]
  | @cons G R' P' δ hG hGsum href' ih =>
    have hδ := hP δ (by simp)
    have hP' : ∀ x ∈ P', 0 ≤ x ∧ x < ε₀ := fun x hx ↦ hP x (by simp [hx])
    have hP'_sum0 := list_sum_nonneg fun x hx ↦ (hP' x hx).1
    have hR'_sum := isStepRefinement_sum_eq href'; simp only [List.sum_cons] at hy ⊢
    have hy_b : y ∈ Metric.ball a r :=
      Metric.mem_ball.mpr (by linarith [mul_nonneg hR (add_nonneg hδ.1 hP'_sum0)])
    have hyG : dist y a + R * G.sum < r := by rw [hGsum]; linarith [mul_nonneg hR hP'_sum0]
    have hG_dist : dist (eulerSteps Φ G y) y ≤ R * δ := by
      simpa [hGsum] using (eulerSteps_ball_and_dist hR hsp
        (fun d hd ↦ ⟨hG d hd, (List.single_le_sum hG d hd).trans (by linarith)⟩) hyG).2
    let u : unitInterval := ⟨δ, hδ.1, by linarith⟩
    have hproj : Set.projIcc 0 1 zero_le_one δ = u := Set.projIcc_of_mem zero_le_one u.2
    have hstep_y : dist (Φ y u) y ≤ R * δ := (Φ.dist_le_speed_mul_self y u).trans
      (mul_le_mul_of_nonneg_right (hsp y hy_b) hδ.1)
    have hih := ih hP' (y := Φ y u) (by linarith [dist_triangle (Φ y u) y a])
    have hlip := eulerSteps_lipschitz (by linarith : ε₀ ≤ 1) hR hsp hAL
      (isStepRefinement_mem href' fun x hx ↦ (hP' x hx).2) (y₁ := Φ y u) (y₂ := eulerSteps Φ G y)
      (by rw [hR'_sum]; linarith [dist_triangle (Φ y u) y a])
      (by rw [hR'_sum]; linarith [dist_triangle (eulerSteps Φ G y) y a])
    rw [hR'_sum] at hlip
    have hsingle := eulerSteps_single_refinement hε₀_le hR hL hM₀ hsp hBL hG (hGsum ▸ hδ.2) hyG
    rw [hGsum, hproj] at hsingle
    change dist (eulerSteps Φ P' (Φ y (Set.projIcc 0 1 zero_le_one δ)))
      (eulerSteps Φ (G ++ R') y) ≤ _
    rw [hproj, eulerSteps_append]; simp only [List.map_cons, List.sum_cons]
    have hsq_nn : 0 ≤ (P'.map (· ^ 2)).sum :=
      list_sum_nonneg fun x hx ↦ by rcases List.mem_map.mp hx with ⟨a', _, rfl⟩; exact sq_nonneg a'
    have hexp_mono : Real.exp (L * P'.sum) ≤ Real.exp (L * (δ + P'.sum)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc dist (eulerSteps Φ P' (Φ y u)) (eulerSteps Φ R' (eulerSteps Φ G y))
        ≤ (1 / 2) * M₀ * Real.exp (L * P'.sum) * (P'.map (· ^ 2)).sum +
            Real.exp (L * P'.sum) * dist (Φ y u) (eulerSteps Φ G y) :=
          (dist_triangle _ (eulerSteps Φ R' (Φ y u)) _).trans (add_le_add hih hlip)
      _ ≤ (1 / 2) * M₀ * Real.exp (L * (δ + P'.sum)) * (P'.map (· ^ 2)).sum +
            Real.exp (L * P'.sum) * ((1 / 2) * M₀ * Real.exp (L * δ) * δ ^ 2) := by gcongr
      _ = (1 / 2) * M₀ * Real.exp (L * (δ + P'.sum)) * (δ ^ 2 + (P'.map (· ^ 2)).sum) := by
          rw [mul_add, Real.exp_add]; ring

private lemma isStepRefinement_nil_of_sum_zero {P : List ℝ} (hP : ∀ d ∈ P, 0 ≤ d) (h0 : P.sum = 0) :
    IsStepRefinement [] P := by
  induction P with
  | nil => exact .nil
  | cons p P' ih =>
    have hp0 := hP p (by simp); have hP' : ∀ d ∈ P', 0 ≤ d := fun d hd ↦ hP d (by simp [hd])
    simp only [List.sum_cons] at h0; have := list_sum_nonneg hP'
    simpa using IsStepRefinement.cons (G := []) (by simp) (by simp; linarith) (ih hP' (by linarith))

private lemma refine_cons_of_sub {p₁ p₂ : ℝ} {P₁' P₂' Q : List ℝ} (hp₁ : 0 ≤ p₁)
    (hQ1 : IsStepRefinement Q P₁') (hQ2 : IsStepRefinement Q ((p₂ - p₁) :: P₂')) :
    ∃ Q', IsStepRefinement Q' (p₁ :: P₁') ∧ IsStepRefinement Q' (p₂ :: P₂') := by
  cases hQ2 with
  | @cons G R _ _ hG hGsum hR =>
    refine ⟨(p₁ :: G) ++ R, ?_, .cons (List.forall_mem_cons.mpr ⟨hp₁, hG⟩) (by simp [hGsum]) hR⟩
    rw [show (p₁ :: G) ++ R = [p₁] ++ (G ++ R) by simp]; exact .cons (by simp [hp₁]) (by simp) hQ1

private lemma exists_common_refinement : ∀ n : ℕ, ∀ P₁ P₂ : List ℝ, P₁.length + P₂.length ≤ n →
    (∀ d ∈ P₁, 0 ≤ d) → (∀ d ∈ P₂, 0 ≤ d) → P₁.sum = P₂.sum →
    ∃ Q : List ℝ, IsStepRefinement Q P₁ ∧ IsStepRefinement Q P₂ := by
  intro n; induction n with
  | zero =>
    intro P₁ P₂ hlen _ _ _
    obtain rfl := List.eq_nil_of_length_eq_zero (l := P₁) (by omega)
    obtain rfl := List.eq_nil_of_length_eq_zero (l := P₂) (by omega)
    exact ⟨[], .nil, .nil⟩
  | succ n ih =>
    intro P₁ P₂ hlen hP₁ hP₂ hsum
    cases P₁ with
    | nil => exact ⟨[], .nil, isStepRefinement_nil_of_sum_zero hP₂ (by simpa using hsum.symm)⟩
    | cons p₁ P₁' =>
      cases P₂ with
      | nil => exact ⟨[], isStepRefinement_nil_of_sum_zero hP₁ (by simpa using hsum), .nil⟩
      | cons p₂ P₂' =>
        have hp₁0 := hP₁ p₁ (by simp); have hp₂0 := hP₂ p₂ (by simp)
        have hP₁' : ∀ d ∈ P₁', 0 ≤ d := fun d hd ↦ hP₁ d (by simp [hd])
        have hP₂' : ∀ d ∈ P₂', 0 ≤ d := fun d hd ↦ hP₂ d (by simp [hd])
        simp only [List.sum_cons] at hsum
        rcases lt_trichotomy p₁ p₂ with hlt | rfl | hgt
        · obtain ⟨Q, hQ1, hQ2⟩ := ih P₁' ((p₂ - p₁) :: P₂') (by simp at hlen ⊢; omega) hP₁'
            (List.forall_mem_cons.mpr ⟨by linarith, hP₂'⟩) (by simp; linarith)
          exact refine_cons_of_sub hp₁0 hQ1 hQ2
        · obtain ⟨Q, hQ1, hQ2⟩ := ih P₁' P₂' (by simp at hlen ⊢; omega) hP₁' hP₂' (by linarith)
          exact ⟨[p₁] ++ Q, .cons (by simp [hp₁0]) (by simp) hQ1,
            .cons (by simp [hp₁0]) (by simp) hQ2⟩
        · obtain ⟨Q, hQ1, hQ2⟩ := ih ((p₁ - p₂) :: P₁') P₂' (by simp at hlen ⊢; omega)
            (List.forall_mem_cons.mpr ⟨by linarith, hP₁'⟩) hP₂' (by simp; linarith)
          obtain ⟨Q', h1, h2⟩ := refine_cons_of_sub hp₂0 hQ2 hQ1; exact ⟨Q', h2, h1⟩

private lemma eulerSteps_compare {Φ : ArcField M} {a : M} {r ε₀ R L M₀ : ℝ}
    (hε₀_le : ε₀ ≤ 1 / 2) (hR : 0 ≤ R) (hL : 0 ≤ L) (hM₀ : 0 ≤ M₀)
    (hsp : ∀ z ∈ Metric.ball a r, Φ.speed z ≤ R)
    (hAL : ∀ x ∈ Metric.ball a r, ∀ v ∈ Metric.ball a r, ∀ t : unitInterval, (t : ℝ) < ε₀ →
      dist (Φ x t) (Φ v t) ≤ dist x v * (1 + L * (t : ℝ)))
    (hBL : ∀ x ∈ Metric.ball a r, ∀ t s : unitInterval, (t : ℝ) < ε₀ → (s : ℝ) < ε₀ →
      ∀ hts : (t : ℝ) + (s : ℝ) ∈ Icc (0 : ℝ) 1,
        dist (Φ x ⟨(t : ℝ) + (s : ℝ), hts⟩) (Φ (Φ x t) s) ≤ M₀ * (t : ℝ) * (s : ℝ))
    {P₁ P₂ : List ℝ} (hP₁ : ∀ δ ∈ P₁, 0 ≤ δ ∧ δ < ε₀) (hP₂ : ∀ δ ∈ P₂, 0 ≤ δ ∧ δ < ε₀)
    (hsum : P₁.sum = P₂.sum) {y : M} (hy : dist y a + R * P₁.sum < r) :
    dist (eulerSteps Φ P₁ y) (eulerSteps Φ P₂ y) ≤
      (1 / 2) * M₀ * Real.exp (L * P₁.sum) * ((P₁.map (· ^ 2)).sum + (P₂.map (· ^ 2)).sum) := by
  obtain ⟨Q, hQ1, hQ2⟩ := exists_common_refinement (P₁.length + P₂.length) P₁ P₂ le_rfl
    (fun d hd ↦ (hP₁ d hd).1) (fun d hd ↦ (hP₂ d hd).1) hsum
  have h1 := eulerSteps_refinement_dist hε₀_le hR hL hM₀ hsp hAL hBL hQ1 hP₁ hy
  have h2 := eulerSteps_refinement_dist hε₀_le hR hL hM₀ hsp hAL hBL hQ2 hP₂ (hsum ▸ hy)
  rw [← hsum] at h2
  linarith [dist_triangle_right (eulerSteps Φ P₁ y) (eulerSteps Φ P₂ y) (eulerSteps Φ Q y)]

private noncomputable def unifSteps (n : ℕ) (s : ℝ) : List ℝ :=
  List.replicate (n + 1) (s / ((n : ℝ) + 1))

private lemma unifSteps_sum (n : ℕ) (s : ℝ) : (unifSteps n s).sum = s := by
  simp only [unifSteps, List.sum_replicate, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  exact mul_div_cancel₀ s (by positivity)

private lemma unifSteps_sum_sq (n : ℕ) (s : ℝ) :
    ((unifSteps n s).map (· ^ 2)).sum = s ^ 2 / ((n : ℝ) + 1) := by
  simp only [unifSteps, List.map_replicate, List.sum_replicate, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  field_simp [hpos.ne']

private lemma unifSteps_mem {n : ℕ} {s ε₀ : ℝ} (hs0 : 0 ≤ s) (hsε : s < ε₀) :
    ∀ δ ∈ unifSteps n s, 0 ≤ δ ∧ δ < ε₀ := by
  intro δ hδ; rw [unifSteps, List.mem_replicate] at hδ; rw [hδ.2]
  exact ⟨div_nonneg hs0 (by positivity),
    (div_le_self hs0 (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans_lt hsε⟩

private lemma tendsto_div_nat_succ (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  simpa using
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma exists_local_solution_of_al_bl [CompleteSpace M] {Φ : ArcField M} (a : M)
    {r ε₀ R L M₀ : ℝ} (hr : 0 < r) (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ 1 / 2) (hR : 0 ≤ R)
    (hL : 0 ≤ L) (hM₀ : 0 ≤ M₀) (hsp : ∀ z ∈ Metric.ball a r, Φ.speed z ≤ R)
    (hAL : ∀ x ∈ Metric.ball a r, ∀ v ∈ Metric.ball a r, ∀ t : unitInterval, (t : ℝ) < ε₀ →
      dist (Φ x t) (Φ v t) ≤ dist x v * (1 + L * (t : ℝ)))
    (hBL : ∀ x ∈ Metric.ball a r, ∀ t s : unitInterval, (t : ℝ) < ε₀ → (s : ℝ) < ε₀ →
      ∀ hts : (t : ℝ) + (s : ℝ) ∈ Icc (0 : ℝ) 1,
        dist (Φ x ⟨(t : ℝ) + (s : ℝ), hts⟩) (Φ (Φ x t) s) ≤ M₀ * (t : ℝ) * (s : ℝ)) :
    ∃ T₀ > (0 : ℝ), ∃ γ : ℝ → M, Φ.IsSolutionOnIco a T₀ γ := by
  let T₀ : ℝ := min (ε₀ / 2) (r / (4 * (R + 1)))
  have hT₀_pos : 0 < T₀ := lt_min (half_pos hε₀) (div_pos hr (by positivity))
  have hT₀_lt_ε₀ : T₀ < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
  have hRT₀ : R * T₀ < r / 4 := (mul_le_mul_of_nonneg_left (min_le_right _ _) hR).trans_lt
    (by rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]; nlinarith)
  have hball_bd : ∀ {s : ℝ} {y : M}, s ∈ Icc 0 T₀ → y ∈ Metric.ball a (r / 2) →
      dist y a + R * s < r := fun hs hy ↦ by
    linarith [Metric.mem_ball.mp hy, mul_le_mul_of_nonneg_left hs.2 hR]
  have hcauchy : ∀ s ∈ Icc 0 T₀, ∀ y ∈ Metric.ball a (r / 2),
      ∃ z : M, Tendsto (fun n : ℕ ↦ eulerSteps Φ (unifSteps n s) y) atTop (𝓝 z) := by
    intro s hs y hy; refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun η hη ↦ ?_)
    let C : ℝ := (1 / 2) * M₀ * Real.exp (L * s) * s ^ 2
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * C / η); refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hsε := hs.2.trans_lt hT₀_lt_ε₀
    have hcmp := eulerSteps_compare (P₁ := unifSteps m s) (P₂ := unifSteps n s) (y := y)
      hε₀_le hR hL hM₀ hsp hAL hBL (unifSteps_mem hs.1 hsε) (unifSteps_mem hs.1 hsε)
      (by rw [unifSteps_sum, unifSteps_sum]) (by rw [unifSteps_sum]; exact hball_bd hs hy)
    rw [unifSteps_sum, unifSteps_sum_sq, unifSteps_sum_sq] at hcmp
    have hdiv_lt : ∀ k : ℕ, N ≤ k → C / ((k : ℝ) + 1) < η / 2 := fun k hk ↦ by
      have hNk : (N : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hk
      have hN' := (div_lt_iff₀ hη).mp (hN.trans_le hNk)
      rw [div_lt_iff₀ (by positivity)]; linarith
    have hrhs : (1 / 2) * M₀ * Real.exp (L * s) *
        (s ^ 2 / ((m : ℝ) + 1) + s ^ 2 / ((n : ℝ) + 1)) =
        C / ((m : ℝ) + 1) + C / ((n : ℝ) + 1) := by dsimp [C]; ring
    linarith [hdiv_lt m hm, hdiv_lt n hn]
  classical
  let localFlow : ℝ → M → M := fun s y ↦
    if h : s ∈ Icc 0 T₀ ∧ y ∈ Metric.ball a (r / 2) then (hcauchy s h.1 y h.2).choose else y
  have hflow_lim : ∀ s ∈ Icc 0 T₀, ∀ y ∈ Metric.ball a (r / 2),
      Tendsto (fun n : ℕ ↦ eulerSteps Φ (unifSteps n s) y) atTop (𝓝 (localFlow s y)) :=
    fun s hs y hy ↦ by
      simp only [localFlow, hs, hy, and_self, ↓reduceDIte]; exact (hcauchy s hs y hy).choose_spec
  have hflow_dist : ∀ s ∈ Icc 0 T₀, ∀ y ∈ Metric.ball a (r / 2), dist (localFlow s y) y ≤ R * s :=
    fun s hs y hy ↦ le_of_tendsto ((hflow_lim s hs y hy).dist tendsto_const_nhds)
      (Eventually.of_forall fun n ↦ by
        have hm := unifSteps_mem (n := n) hs.1 (hs.2.trans_lt hT₀_lt_ε₀)
        simpa [unifSteps_sum] using (eulerSteps_ball_and_dist (steps := unifSteps n s) (y := y)
          hR hsp (fun δ hδ ↦ ⟨(hm δ hδ).1, (hm δ hδ).2.le.trans (by linarith)⟩)
          (by rw [unifSteps_sum]; exact hball_bd hs hy)).2)
  have hflow_one : ∀ s ∈ Icc 0 T₀, ∀ y ∈ Metric.ball a (r / 2),
      dist (localFlow s y) (Φ y (Set.projIcc 0 1 zero_le_one s)) ≤
        (1 / 2) * M₀ * Real.exp (L * s) * s ^ 2 := fun s hs y hy ↦ by
    have hsε := hs.2.trans_lt hT₀_lt_ε₀
    have hlim_r : Tendsto (fun n : ℕ ↦ (1 / 2) * M₀ * Real.exp (L * s) *
        (s ^ 2 / ((n : ℝ) + 1) + s ^ 2)) atTop (𝓝 ((1 / 2) * M₀ * Real.exp (L * s) * s ^ 2)) := by
      simpa using ((tendsto_div_nat_succ (s ^ 2)).add
        (tendsto_const_nhds (x := s ^ 2))).const_mul ((1 / 2) * M₀ * Real.exp (L * s))
    refine le_of_tendsto_of_tendsto ((hflow_lim s hs y hy).dist tendsto_const_nhds) hlim_r
      (Eventually.of_forall fun n ↦ ?_)
    have hcmp := eulerSteps_compare (P₁ := unifSteps n s) (P₂ := [s]) (y := y)
      hε₀_le hR hL hM₀ hsp hAL hBL (unifSteps_mem hs.1 hsε) (by simp [hs.1, hsε])
      (by simp [unifSteps_sum]) (by rw [unifSteps_sum]; exact hball_bd hs hy)
    rw [unifSteps_sum, unifSteps_sum_sq] at hcmp; simpa [eulerSteps] using hcmp
  have hta_ball : ∀ t ∈ Icc 0 T₀, localFlow t a ∈ Metric.ball a (r / 2) := fun t ht ↦
    Metric.mem_ball.mpr (by linarith [hflow_dist t ht a (Metric.mem_ball_self (half_pos hr)),
      mul_le_mul_of_nonneg_left ht.2 hR])
  have hflow_semi : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → t + s ≤ T₀ →
      localFlow (t + s) a = localFlow s (localFlow t a) := by
    intro t s ht0 hs0 hts
    have ht_m : t ∈ Icc 0 T₀ := ⟨ht0, by linarith⟩; have hs_m : s ∈ Icc 0 T₀ := ⟨hs0, by linarith⟩
    have hts_m : t + s ∈ Icc 0 T₀ := ⟨add_nonneg ht0 hs0, hts⟩
    have ha_b : a ∈ Metric.ball a (r / 2) := Metric.mem_ball_self (half_pos hr)
    have h2 : Tendsto (fun n : ℕ ↦ eulerSteps Φ (unifSteps n t ++ unifSteps n s) a)
        atTop (𝓝 (localFlow s (localFlow t a))) := by
      rw [Metric.tendsto_atTop]; intro η hη; have hexp_pos : 0 < Real.exp (L * s) := Real.exp_pos _
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hflow_lim t ht_m a ha_b)
        (min (r / 4) (η / (2 * Real.exp (L * s))))
        (lt_min (by positivity) (div_pos hη (by positivity)))
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
        (hflow_lim s hs_m (localFlow t a) (hta_ball t ht_m)) (η / 2) (half_pos hη)
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      have hn1 := hN₁ n (le_of_max_le_left hn); have hn2 := hN₂ n (le_of_max_le_right hn)
      rw [eulerSteps_append]
      have hlip := eulerSteps_lipschitz (steps := unifSteps n s)
        (y₁ := eulerSteps Φ (unifSteps n t) a) (y₂ := localFlow t a)
        (by linarith : ε₀ ≤ 1) hR hsp hAL (unifSteps_mem hs0 (hs_m.2.trans_lt hT₀_lt_ε₀))
        (by rw [unifSteps_sum]
            linarith [dist_triangle (eulerSteps Φ (unifSteps n t) a) (localFlow t a) a,
              hn1.trans_le (min_le_left _ _), Metric.mem_ball.mp (hta_ball t ht_m),
              mul_le_mul_of_nonneg_left hs_m.2 hR])
        (by rw [unifSteps_sum]; exact hball_bd hs_m (hta_ball t ht_m))
      rw [unifSteps_sum] at hlip
      have hlt : Real.exp (L * s) *
          dist (eulerSteps Φ (unifSteps n t) a) (localFlow t a) < η / 2 :=
        calc Real.exp (L * s) * dist (eulerSteps Φ (unifSteps n t) a) (localFlow t a)
            < Real.exp (L * s) * (η / (2 * Real.exp (L * s))) :=
              mul_lt_mul_of_pos_left (hn1.trans_le (min_le_right _ _)) hexp_pos
          _ = η / 2 := by field_simp [hexp_pos.ne']
      exact (dist_triangle _ (eulerSteps Φ (unifSteps n s) (localFlow t a)) _).trans_lt
        (by linarith)
    have hdist0 : Tendsto (fun n : ℕ ↦ dist (eulerSteps Φ (unifSteps n (t + s)) a)
        (eulerSteps Φ (unifSteps n t ++ unifSteps n s) a)) atTop (𝓝 0) := by
      let g : ℕ → ℝ := fun n ↦ (1 / 2) * M₀ * Real.exp (L * (t + s)) *
        ((t + s) ^ 2 / ((n : ℝ) + 1) + (t ^ 2 / ((n : ℝ) + 1) + s ^ 2 / ((n : ℝ) + 1)))
      refine squeeze_zero (g := g) (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
        (by simpa [g] using ((tendsto_div_nat_succ _).add ((tendsto_div_nat_succ _).add
          (tendsto_div_nat_succ _))).const_mul ((1 / 2) * M₀ * Real.exp (L * (t + s))))
      have hcmp := eulerSteps_compare (P₁ := unifSteps n (t + s))
        (P₂ := unifSteps n t ++ unifSteps n s) (y := a) hε₀_le hR hL hM₀ hsp hAL hBL
        (unifSteps_mem (add_nonneg ht0 hs0) (hts.trans_lt hT₀_lt_ε₀))
        (fun δ hδ ↦ (List.mem_append.mp hδ).elim
          (unifSteps_mem ht0 (ht_m.2.trans_lt hT₀_lt_ε₀) δ)
          (unifSteps_mem hs0 (hs_m.2.trans_lt hT₀_lt_ε₀) δ))
        (by simp [List.sum_append, unifSteps_sum])
        (by rw [unifSteps_sum]; exact hball_bd hts_m ha_b)
      rwa [unifSteps_sum, List.map_append, List.sum_append,
        unifSteps_sum_sq, unifSteps_sum_sq, unifSteps_sum_sq] at hcmp
    exact dist_eq_zero.mp (tendsto_nhds_unique ((hflow_lim (t + s) hts_m a ha_b).dist h2) hdist0)
  let γ : ℝ → M := fun t ↦ localFlow t a
  have hord : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v < T₀ → dist (γ v) (γ u) ≤ R * (v - u) :=
    fun u v hu0 huv hvT ↦ by
      have hsemi := hflow_semi u (v - u) hu0 (sub_nonneg.mpr huv) (by linarith)
      rw [add_sub_cancel] at hsemi
      simpa [γ, hsemi] using hflow_dist (v - u) ⟨sub_nonneg.mpr huv, by linarith⟩
        (localFlow u a) (hta_ball u ⟨hu0, by linarith⟩)
  have hγ_lip : ∀ t₁ ∈ Ico 0 T₀, ∀ t₂ ∈ Ico 0 T₀, dist (γ t₁) (γ t₂) ≤ R * |t₁ - t₂| :=
    fun t₁ ht₁ t₂ ht₂ ↦ (le_total t₁ t₂).elim
      (fun h ↦ by
        rw [dist_comm, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]; exact hord t₁ t₂ ht₁.1 h ht₂.2)
      (fun h ↦ by rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact hord t₂ t₁ ht₂.1 h ht₁.2)
  have hγ_cont : ContinuousOn γ (Ico 0 T₀) := Metric.continuousOn_iff.mpr fun t ht η hη ↦
    ⟨η / (R + 1), div_pos hη (by positivity), fun u hu hdist ↦ by
      rw [Real.dist_eq] at hdist
      calc dist (γ u) (γ t) ≤ (R + 1) * |u - t| :=
            (hγ_lip u hu t ht).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
        _ < (R + 1) * (η / (R + 1)) := mul_lt_mul_of_pos_left hdist (by positivity)
        _ = η := mul_div_cancel₀ η (by positivity)⟩
  have hγ0 : γ 0 = a := dist_le_zero.mp (by
    simpa using hflow_dist 0 ⟨le_rfl, hT₀_pos.le⟩ a (Metric.mem_ball_self (half_pos hr)))
  refine ⟨T₀, hT₀_pos, γ, hT₀_pos, hγ_cont, hγ0, fun t ht ↦ ?_⟩
  refine squeeze_zero' (g := fun s : ℝ ↦ (1 / 2) * M₀ * Real.exp (L * T₀) * s) ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s) using div_nonneg dist_nonneg hs.le
  · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht.2)] with s hs
    have hsemi := hflow_semi t s ht.1 hs.1.le (by linarith [hs.2])
    have h1 := hflow_one s ⟨hs.1.le, by linarith [ht.1, hs.2]⟩ (localFlow t a)
      (hta_ball t ⟨ht.1, ht.2.le⟩)
    change dist (localFlow (t + s) a) (Φ (localFlow t a) (Set.projIcc 0 1 zero_le_one s)) / s ≤ _
    rw [hsemi, div_le_iff₀ hs.1]
    have hexp : Real.exp (L * s) ≤ Real.exp (L * T₀) :=
      Real.exp_le_exp.mpr (by nlinarith [ht.1, hs.2])
    calc dist (localFlow s (localFlow t a)) (Φ (localFlow t a) (Set.projIcc 0 1 zero_le_one s))
        ≤ (1 / 2) * M₀ * Real.exp (L * T₀) * s ^ 2 := h1.trans (by gcongr)
      _ = (1 / 2) * M₀ * Real.exp (L * T₀) * s * s := by ring
  · have hid : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using hid.const_mul ((1 / 2) * M₀ * Real.exp (L * T₀))

/-- Under Conditions AL and BL on a complete metric space, an arc field has short-time unique
solutions (Calcaterra–Bleecker). -/
theorem ArcField.hasShortTimeUniqueSolutions_of_al_bl [CompleteSpace M] {Φ : ArcField M}
    (hAL : ConditionAL Φ) (hBL : ConditionBL Φ) : Φ.HasShortTimeUniqueSolutions := by
  intro a
  obtain ⟨r₁, hr₁, R, hR, hball_sp⟩ := Φ.exists_ball_lipschitz a
  obtain ⟨r₂, hr₂, ε₁, hε₁, L, hL, hALloc⟩ := conditionAL_iff_exists_local_lipschitz.mp hAL a
  obtain ⟨r₃, hr₃, ε₂, hε₂, M₀, hM₀, hBLloc⟩ := conditionBL_iff_exists_local_commutator.mp hBL a
  obtain ⟨T₀, hT₀, γ, hγ⟩ := exists_local_solution_of_al_bl a
    (lt_min hr₁ (lt_min hr₂ hr₃)) (lt_min hε₁.1 hε₂.1) ((min_le_left _ _).trans hε₁.2) hR hL hM₀
    (fun z hz ↦ (hball_sp z (Metric.ball_subset_ball (min_le_left _ _) hz)).1)
    (fun x hx v hv t ht ↦ hALloc x
      (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hx) v
      (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hv) t
      (ht.trans_le (min_le_left _ _)))
    (fun x hx t s ht hs hts ↦ hBLloc x
      (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hx) t s
      (ht.trans_le (min_le_right _ _)) (hs.trans_le (min_le_right _ _)) hts)
  refine ⟨T₀, hT₀, ⟨γ, hγ⟩, fun T₁ hT₁ T₂ hT₂ γ₁ γ₂ h₁ h₂ t ht ↦ ?_⟩
  refine Φ.eqOn_of_conditionAL hAL ((Φ.isSolution_ofReal_iff a hT₁ γ₁).mpr h₁)
    ((Φ.isSolution_ofReal_iff a hT₂ γ₂).mpr h₂) ?_
  rw [← ENNReal.ofReal_min T₁ T₂, timeInterval_ofReal (lt_min hT₁ hT₂)]
  exact ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩

/-- Maximal solution existence under Conditions AL and BL on a complete metric space
(Calcaterra–Bleecker). -/
theorem ArcField.exists_maximal_solution_of_al_bl [CompleteSpace M] {Φ : ArcField M}
    (hAL : ConditionAL Φ) (hBL : ConditionBL Φ) (a : M) :
    ∃ (Tstar : ℝ≥0∞) (γstar : ℝ → M), 0 < Tstar ∧ Φ.IsSolution a Tstar γstar ∧
      ∀ (T : ℝ≥0∞) (γ : ℝ → M), Φ.IsSolution a T γ →
        T ≤ Tstar ∧ EqOn γ γstar (timeInterval T) :=
  Φ.exists_maximal_solution_of_shortTimeUnique (Φ.hasShortTimeUniqueSolutions_of_al_bl hAL hBL) a

end EulerExistence

section GlobalFlows

variable {M : Type*} [MetricSpace M]

private lemma right_dini_dist_le_speed {Φ : ArcField M} {γ : ℝ → M} {t : ℝ}
    (hder : HasArcDerivAt Φ γ t) (y : M) {c : ℝ} (hc : Φ.speed (γ t) < c) :
    ∃ᶠ z in 𝓝[>] t, (z - t)⁻¹ * (dist (γ z) y - dist (γ t) y) < c := by
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s⁻¹ * (dist (γ (t + s)) y - dist (γ t) y) < c := by
    filter_upwards [(tendsto_order.mp hder).2 _ (sub_pos.mpr hc), Ioo_mem_nhdsGT zero_lt_one]
      with s hs1 hsm
    let u : unitInterval := ⟨s, hsm.1.le, hsm.2.le⟩
    have hsp_u : dist (Φ (γ t) u) (γ t) ≤ Φ.speed (γ t) * s := Φ.dist_le_speed_mul_self (γ t) u
    rw [Set.projIcc_of_mem zero_le_one u.2] at hs1
    rw [inv_mul_eq_div]; refine (div_lt_iff₀ hsm.1).mpr ?_
    linarith [dist_triangle (γ (t + s)) (γ t) y, dist_triangle (γ (t + s)) (Φ (γ t) u) (γ t),
      hsp_u, (div_lt_iff₀ hsm.1).mp hs1]
  exact ((tendsto_sub_nhdsGT t).eventually hev).frequently.mono fun z hz ↦ by
    simpa [add_sub_cancel] using hz

/-- Any finite-horizon solution with arc speeds bounded above by `B` is `max B 0`-Lipschitz. -/
theorem ArcField.lipschitzOn_of_speed_le {Φ : ArcField M} {a : M} {T B : ℝ} {γ : ℝ → M}
    (hγ : Φ.IsSolutionOnIco a T γ) (hB : ∀ t ∈ Ico 0 T, Φ.speed (γ t) ≤ B) :
    ∀ t₁ ∈ Ico 0 T, ∀ t₂ ∈ Ico 0 T, dist (γ t₁) (γ t₂) ≤ max B 0 * |t₁ - t₂| := by
  have hord : ∀ u v : ℝ, u ∈ Ico 0 T → v ∈ Ico 0 T → u ≤ v →
      dist (γ v) (γ u) ≤ max B 0 * (v - u) := fun u v hu hv huv ↦ by
    have hsub : Icc u v ⊆ Ico 0 T := fun w hw ↦ ⟨hu.1.trans hw.1, hw.2.trans_lt hv.2⟩
    have hgron := le_gronwallBound_of_liminf_deriv_right_le
      (f := fun w ↦ dist (γ w) (γ u)) (f' := fun w ↦ Φ.speed (γ w))
      (δ := 0) (K := 0) (ε := max B 0) (a := u) (b := v)
      (continuous_dist.comp_continuousOn ((hγ.2.1.mono hsub).prodMk continuousOn_const))
      (fun w hw _ hc ↦ right_dini_dist_le_speed (hγ.2.2.2 w (hsub ⟨hw.1, hw.2.le⟩)) (γ u) hc)
      (by simp) (fun w hw ↦ by
        simpa using (hB w (hsub ⟨hw.1, hw.2.le⟩)).trans (le_max_left _ _)) v ⟨huv, le_rfl⟩
    simpa [gronwallBound_K0] using hgron
  exact fun t₁ ht₁ t₂ ht₂ ↦ (le_total t₁ t₂).elim
    (fun h ↦ by
      rw [dist_comm, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]; exact hord t₁ t₂ ht₁ ht₂ h)
    (fun h ↦ by rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact hord t₂ t₁ ht₂ ht₁ h)

/-- Speed blow-up alternative: on a complete metric space, if `Φ` has short-time unique solutions
and a maximal solution has finite horizon `T* < ⊤`, then its speed is unbounded above. -/
theorem ArcField.not_bddAbove_speed_of_maximal_lt_top [CompleteSpace M] {Φ : ArcField M}
    (huniq : Φ.HasShortTimeUniqueSolutions) {a : M} {Tstar : ℝ≥0∞} {γstar : ℝ → M}
    (hsol : Φ.IsSolution a Tstar γstar)
    (hmax : ∀ (T : ℝ≥0∞) (γ : ℝ → M), Φ.IsSolution a T γ → T ≤ Tstar) (hlt : Tstar < ⊤) :
    ¬ BddAbove (Φ.speed '' (γstar '' Ico 0 Tstar.toReal)) := by
  rintro ⟨B, hB⟩
  have hTpos : 0 < Tstar.toReal := ENNReal.toReal_pos hsol.1.ne' hlt.ne
  have hico : Φ.IsSolutionOnIco a Tstar.toReal γstar := by
    rwa [← Φ.isSolution_ofReal_iff a hTpos, ENNReal.ofReal_toReal hlt.ne]
  have hlip := Φ.lipschitzOn_of_speed_le hico fun t ht ↦ hB ⟨γstar t, ⟨t, ht, rfl⟩, rfl⟩
  have hcauchy : Cauchy ((𝓝[<] Tstar.toReal).map γstar) := by
    rw [Metric.cauchy_iff]
    refine ⟨(inferInstance : (𝓝[<] Tstar.toReal).NeBot).map γstar, fun ε hε ↦ ?_⟩
    set L := max B 0 + 1; have hLpos : 0 < L := by positivity
    let δ : ℝ := min Tstar.toReal (ε / L)
    refine ⟨γstar '' Ioo (Tstar.toReal - δ) Tstar.toReal,
      image_mem_map (Ioo_mem_nhdsLT (sub_lt_self _ (lt_min hTpos (div_pos hε hLpos)))), ?_⟩
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
    have habs : |t₁ - t₂| < δ := abs_lt.mpr ⟨by linarith [ht₁.1, ht₂.2], by linarith [ht₁.2, ht₂.1]⟩
    calc dist (γstar t₁) (γstar t₂)
        ≤ L * |t₁ - t₂| := (hlip t₁ ⟨by linarith [ht₁.1, min_le_left Tstar.toReal (ε / L)], ht₁.2⟩
            t₂ ⟨by linarith [ht₂.1, min_le_left Tstar.toReal (ε / L)], ht₂.2⟩).trans
            (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (abs_nonneg _))
      _ < L * (ε / L) := (mul_lt_mul_of_pos_left habs hLpos).trans_le
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hLpos.le)
      _ = ε := mul_div_cancel₀ ε hLpos.ne'
  obtain ⟨b, hlim⟩ := cauchy_map_iff_exists_tendsto.mp hcauchy
  obtain ⟨T_b, hTb, ⟨γ_b, hγb⟩, _⟩ := huniq b
  have hle := hmax _ _
    ((Φ.isSolution_ofReal_iff a (add_pos hTpos hTb) _).mpr (hico.concat hlim hγb))
  refine not_lt_of_ge hle ?_
  conv_lhs => rw [← ENNReal.ofReal_toReal hlt.ne]
  rw [ENNReal.ofReal_lt_ofReal_iff (add_pos hTpos hTb)]; linarith

/-- Bounded finite-horizon speeds yield a unique global continuous solution from every point on a
complete metric space with short-time unique solutions. -/
theorem ArcField.existsUnique_globalSolution_of_bounded_speed [CompleteSpace M] {Φ : ArcField M}
    (huniq : Φ.HasShortTimeUniqueSolutions)
    (hbdd : ∀ a : M, ∀ T > (0 : ℝ), ∀ γ : ℝ → M, Φ.IsSolutionOnIco a T γ →
      BddAbove (Φ.speed '' (γ '' Ico 0 T))) (a : M) :
    ∃ γ : ℝ → M, Φ.IsGlobalSolution a γ ∧
      ∀ γ' : ℝ → M, Φ.IsGlobalSolution a γ' → EqOn γ' γ (Ici 0) := by
  obtain ⟨Tstar, γstar, hTpos, hsol, hmax⟩ := Φ.exists_maximal_solution_of_shortTimeUnique huniq a
  have htop : Tstar = ⊤ := by
    by_contra hne
    have hpos : 0 < Tstar.toReal := ENNReal.toReal_pos hTpos.ne' hne
    exact Φ.not_bddAbove_speed_of_maximal_lt_top huniq hsol (fun T γ h ↦ (hmax T γ h).1)
      (lt_top_iff_ne_top.mpr hne) (hbdd a Tstar.toReal hpos γstar
        (by rwa [← Φ.isSolution_ofReal_iff a hpos, ENNReal.ofReal_toReal hne]))
  subst htop
  exact ⟨γstar, (Φ.isSolution_top_iff a γstar).mp hsol, fun γ' hγ' ↦ by
    simpa [timeInterval_top] using (hmax ⊤ γ' ((Φ.isSolution_top_iff a γ').mpr hγ')).2⟩

/-- Linear speed growth condition (Calcaterra–Bleecker): there exist `x₀ : M` and `C₁, C₂ : ℝ`
such that on every open ball `Metric.ball x₀ r` (`r > 0`), the extended ball speed is finite and
satisfies `Φ.ballSpeed x₀ r ≤ C₁ * r + C₂`. -/
def ArcField.HasLinearSpeedGrowth (Φ : ArcField M) : Prop :=
  ∃ x₀ : M, ∃ C₁ C₂ : ℝ, ∀ r > 0,
    arcBallSpeedENNReal Φ x₀ r < ⊤ ∧ Φ.ballSpeed x₀ r ≤ C₁ * r + C₂

lemma ArcField.hasLinearSpeedGrowth_def (Φ : ArcField M) :
    Φ.HasLinearSpeedGrowth = (∃ x₀ : M, ∃ C₁ C₂ : ℝ, ∀ r > 0,
      arcBallSpeedENNReal Φ x₀ r < ⊤ ∧ Φ.ballSpeed x₀ r ≤ C₁ * r + C₂) := rfl

/-- Global existence and uniqueness under Conditions AL, BL, and linear speed growth on a complete
metric space (Calcaterra–Bleecker). -/
theorem ArcField.existsUnique_globalSolution_of_linearSpeedGrowth [CompleteSpace M]
    {Φ : ArcField M} (hAL : ConditionAL Φ) (hBL : ConditionBL Φ)
    (hlin : Φ.HasLinearSpeedGrowth) (a : M) :
    ∃ γ : ℝ → M, Φ.IsGlobalSolution a γ ∧
      ∀ γ' : ℝ → M, Φ.IsGlobalSolution a γ' → EqOn γ' γ (Ici 0) := by
  obtain ⟨x₀, C₁, C₂, hgrowth⟩ := hlin
  refine Φ.existsUnique_globalSolution_of_bounded_speed
    (Φ.hasShortTimeUniqueSolutions_of_al_bl hAL hBL) (fun a' T _ γ hγ ↦ ?_) a
  let K : ℝ := max C₁ 0; let E : ℝ := K + |C₂| + 1
  have hspeed_bound : ∀ y : M, Φ.speed y ≤ K * dist y x₀ + E := fun y ↦ by
    obtain ⟨hfin, hle⟩ := hgrowth (dist y x₀ + 1) (by positivity)
    have hsp : Φ.speed y ≤ Φ.ballSpeed x₀ (dist y x₀ + 1) :=
      arcSpeed_le_arcBallSpeed (Metric.mem_ball.mpr (by linarith)) hfin
    have hC1 := mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (by positivity : 0 ≤ dist y x₀ + 1)
    dsimp [K, E] at hC1 ⊢; linarith [le_abs_self C₂]
  refine ⟨K * gronwallBound (dist a' x₀) K E T + E, ?_⟩
  rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  have hsub : Icc 0 t ⊆ Ico 0 T := fun u hu ↦ ⟨hu.1, hu.2.trans_lt ht.2⟩
  have h1 := le_gronwallBound_of_liminf_deriv_right_le
    (f := fun u ↦ dist (γ u) x₀) (f' := fun u ↦ Φ.speed (γ u))
    (δ := dist a' x₀) (K := K) (ε := E) (a := 0) (b := t)
    (continuous_dist.comp_continuousOn ((hγ.2.1.mono hsub).prodMk continuousOn_const))
    (fun u hu _ hc ↦ right_dini_dist_le_speed (hγ.2.2.2 u (hsub ⟨hu.1, hu.2.le⟩)) x₀ hc)
    (by simp [hγ.2.2.1]) (fun u _ ↦ hspeed_bound (γ u)) t ⟨ht.1, le_rfl⟩
  rw [sub_zero] at h1
  have hdist := h1.trans (gronwallBound_mono dist_nonneg (by dsimp [K, E]; positivity)
    (le_max_right _ _) ht.2.le)
  exact (hspeed_bound (γ t)).trans (by gcongr)

end GlobalFlows

section Witnesses

private lemma norm_apply_le_of_lipschitz {E : Type*} [NormedAddCommGroup E] {V : E → E}
    {K : NNReal} (hV : LipschitzWith K V) {v a : E} {r : ℝ} (hv : v ∈ Metric.ball a r) :
    ‖V v‖ ≤ ‖V a‖ + (K : ℝ) * r := by
  have hlip := hV.dist_le_mul v a; rw [dist_eq_norm] at hlip
  linarith [norm_le_insert' (V v) (V a),
    mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hv).le K.coe_nonneg]

/-- An arc field on a real normed vector space generated by Euler segments `x + s • V x` of a
globally `K`-Lipschitz vector field `V`. -/
noncomputable def ArcField.ofLipschitzVectorField {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V : E → E} {K : NNReal} (hV : LipschitzWith K V) : ArcField E where
  toFun x s := x + (s : ℝ) • V x
  map_zero' x := by simp
  locally_bounded_speed' x := by
    refine ⟨1, zero_lt_one, lt_of_le_of_lt
      (arcBallSpeedENNReal_le_ofReal (C := ‖V x‖ + (K : ℝ)) fun v hv t s ↦ ?_)
      ENNReal.ofReal_lt_top⟩
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
    nlinarith [norm_apply_le_of_lipschitz hV hv, abs_nonneg ((t : ℝ) - (s : ℝ))]

@[simp, grind =] theorem ArcField.ofLipschitzVectorField_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V : E → E} {K : NNReal} (hV : LipschitzWith K V) (x : E)
    (s : unitInterval) : ArcField.ofLipschitzVectorField hV x s = x + (s : ℝ) • V x := rfl

/-- The arc field of a globally `K`-Lipschitz vector field satisfies Condition AL, Condition BL,
and linear speed growth. -/
theorem ArcField.ofLipschitzVectorField_al_bl_linear {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V : E → E} {K : NNReal} (hV : LipschitzWith K V) :
    ConditionAL (ArcField.ofLipschitzVectorField hV) ∧
      ConditionBL (ArcField.ofLipschitzVectorField hV) ∧
      (ArcField.ofLipschitzVectorField hV).HasLinearSpeedGrowth := by
  refine ⟨conditionAL_iff_exists_local_lipschitz.mpr fun a ↦ ⟨1, zero_lt_one, 1 / 2,
    ⟨by norm_num, le_rfl⟩, (K : ℝ), K.coe_nonneg, fun x _ v _ t _ ↦ ?_⟩,
    conditionBL_iff_exists_local_commutator.mpr fun a ↦ ⟨1, zero_lt_one, 1 / 2,
      ⟨by norm_num, le_rfl⟩, (K : ℝ) * (‖V a‖ + (K : ℝ)), by positivity, fun x hx t s _ _ _ ↦ ?_⟩,
    ⟨0, (K : ℝ), ‖V 0‖, fun r _ ↦ ?_⟩⟩
  · simp only [ofLipschitzVectorField_apply, dist_eq_norm]
    have hlip := hV.dist_le_mul x v; rw [dist_eq_norm, dist_eq_norm] at hlip
    rw [show (x + (t : ℝ) • V x) - (v + (t : ℝ) • V v) = (x - v) + (t : ℝ) • (V x - V v) by
      rw [smul_sub]; abel]
    calc ‖(x - v) + (t : ℝ) • (V x - V v)‖
        ≤ ‖x - v‖ + (t : ℝ) * ‖V x - V v‖ := by
          simpa [norm_smul, abs_of_nonneg t.2.1] using norm_add_le (x - v) ((t : ℝ) • (V x - V v))
      _ ≤ ‖x - v‖ + (t : ℝ) * ((K : ℝ) * ‖x - v‖) := by gcongr; exact t.2.1
      _ = ‖x - v‖ * (1 + (K : ℝ) * (t : ℝ)) := by ring
  · simp only [ofLipschitzVectorField_apply, dist_eq_norm]
    rw [show (x + ((t : ℝ) + (s : ℝ)) • V x) -
      ((x + (t : ℝ) • V x) + (s : ℝ) • V (x + (t : ℝ) • V x)) =
      (s : ℝ) • (V x - V (x + (t : ℝ) • V x)) by rw [add_smul, smul_sub]; abel,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg s.2.1]
    have hlip := hV.dist_le_mul x (x + (t : ℝ) • V x)
    rw [dist_eq_norm, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg t.2.1] at hlip
    have h1 : ‖V x - V (x + (t : ℝ) • V x)‖ ≤ (K : ℝ) * ((t : ℝ) * (‖V a‖ + (K : ℝ))) :=
      hlip.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (by simpa using norm_apply_le_of_lipschitz hV hx) t.2.1) K.coe_nonneg)
    linarith [mul_le_mul_of_nonneg_left h1 s.2.1]
  · have hbound : ∀ v ∈ Metric.ball (0 : E) r, ∀ t s : unitInterval,
        dist (ArcField.ofLipschitzVectorField hV v t) (ArcField.ofLipschitzVectorField hV v s) ≤
          ((K : ℝ) * r + ‖V 0‖) * |(t : ℝ) - (s : ℝ)| := fun v hv t s ↦ by
      simp only [ofLipschitzVectorField_apply, dist_eq_norm, add_sub_add_left_eq_sub,
        ← sub_smul, norm_smul, Real.norm_eq_abs]
      nlinarith [norm_apply_le_of_lipschitz hV hv, abs_nonneg ((t : ℝ) - (s : ℝ))]
    exact ⟨lt_of_le_of_lt (arcBallSpeedENNReal_le_ofReal hbound) ENNReal.ofReal_lt_top,
      arcBallSpeed_le_of_dist_le (by positivity) hbound⟩

/-- Every globally Lipschitz vector field on a Banach space generates a unique global mutational
solution from every initial point. -/
theorem ArcField.existsUnique_globalSolution_ofLipschitzVectorField {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {V : E → E} {K : NNReal} (hV : LipschitzWith K V) (a : E) :
    ∃ γ : ℝ → E, (ArcField.ofLipschitzVectorField hV).IsGlobalSolution a γ ∧
      ∀ γ' : ℝ → E, (ArcField.ofLipschitzVectorField hV).IsGlobalSolution a γ' →
        EqOn γ' γ (Ici 0) := by
  obtain ⟨hAL, hBL, hlin⟩ := ArcField.ofLipschitzVectorField_al_bl_linear hV
  exact (ArcField.ofLipschitzVectorField hV).existsUnique_globalSolution_of_linearSpeedGrowth
    hAL hBL hlin a

private lemma abs_le_of_mem_ball_one {v a : ℝ} (hv : v ∈ Metric.ball a 1) : |v| ≤ |a| + 1 := by
  have hv' : |v - a| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hv
  linarith [abs_sub_abs_le_abs_sub v a]

/-- The quadratic blow-up arc field `Φ(x, s) = x + s * x ^ 2` on `ℝ`, witnessing that Conditions AL
and BL alone do not guarantee global existence. -/
noncomputable def quadraticArcField : ArcField ℝ where
  toFun x s := x + (s : ℝ) * x ^ 2
  map_zero' x := by simp
  locally_bounded_speed' x := by
    refine ⟨1, zero_lt_one, lt_of_le_of_lt
      (arcBallSpeedENNReal_le_ofReal (C := (|x| + 1) ^ 2) fun v hv t s ↦ ?_) ENNReal.ofReal_lt_top⟩
    have hv2 : v ^ 2 ≤ (|x| + 1) ^ 2 := by
      rw [← sq_abs v]; exact pow_le_pow_left₀ (abs_nonneg v) (abs_le_of_mem_ball_one hv) 2
    rw [Real.dist_eq, show (v + (t : ℝ) * v ^ 2) - (v + (s : ℝ) * v ^ 2) =
      ((t : ℝ) - (s : ℝ)) * v ^ 2 by ring, abs_mul, abs_of_nonneg (sq_nonneg v)]
    nlinarith [abs_nonneg ((t : ℝ) - (s : ℝ))]

@[simp, grind =] theorem quadraticArcField_apply (x : ℝ) (s : unitInterval) :
    quadraticArcField x s = x + (s : ℝ) * x ^ 2 := rfl

/-- `quadraticArcField` satisfies Condition AL. -/
theorem conditionAL_quadraticArcField : ConditionAL quadraticArcField :=
  conditionAL_iff_exists_local_lipschitz.mpr fun a ↦
    ⟨1, zero_lt_one, 1 / 2, ⟨by norm_num, le_rfl⟩, 2 * (|a| + 1), by positivity,
      fun x hx v hv t _ ↦ by
        simp only [quadraticArcField_apply, Real.dist_eq]
        rw [show (x + (t : ℝ) * x ^ 2) - (v + (t : ℝ) * v ^ 2) =
          (x - v) * (1 + (t : ℝ) * (x + v)) by ring, abs_mul]
        have hsum : |x + v| ≤ 2 * (|a| + 1) := (abs_add_le x v).trans
          (by linarith [abs_le_of_mem_ball_one hx, abs_le_of_mem_ball_one hv])
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc |1 + (t : ℝ) * (x + v)| ≤ 1 + (t : ℝ) * |x + v| := by
              simpa [abs_mul, abs_of_nonneg t.2.1] using abs_add_le 1 ((t : ℝ) * (x + v))
          _ ≤ 1 + (t : ℝ) * (2 * (|a| + 1)) := by gcongr; exact t.2.1
          _ = 1 + 2 * (|a| + 1) * (t : ℝ) := by ring⟩

/-- `quadraticArcField` satisfies Condition BL. -/
theorem conditionBL_quadraticArcField : ConditionBL quadraticArcField :=
  conditionBL_iff_exists_local_commutator.mpr fun a ↦ by
    let B : ℝ := |a| + 1
    refine ⟨1, zero_lt_one, 1 / 2, ⟨by norm_num, le_rfl⟩, 2 * B ^ 3 + B ^ 4, by positivity,
      fun x hx t s _ _ _ ↦ ?_⟩
    simp only [quadraticArcField_apply, Real.dist_eq]
    have hx' : |x| ≤ B := abs_le_of_mem_ball_one hx
    rw [show (x + ((t : ℝ) + (s : ℝ)) * x ^ 2) -
        ((x + (t : ℝ) * x ^ 2) + (s : ℝ) * (x + (t : ℝ) * x ^ 2) ^ 2) =
        -((t : ℝ) * (s : ℝ) * (2 * x ^ 3 + (t : ℝ) * x ^ 4)) by ring,
      abs_neg, abs_mul, abs_mul, abs_of_nonneg t.2.1, abs_of_nonneg s.2.1]
    have hx3 : |x| ^ 3 ≤ B ^ 3 := pow_le_pow_left₀ (abs_nonneg x) hx' 3
    have hx4 : |x| ^ 4 ≤ B ^ 4 := pow_le_pow_left₀ (abs_nonneg x) hx' 4
    have hbound : |2 * x ^ 3 + (t : ℝ) * x ^ 4| ≤ 2 * B ^ 3 + B ^ 4 := by
      have htri := abs_add_le (2 * x ^ 3) ((t : ℝ) * x ^ 4)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow, abs_mul,
        abs_of_nonneg t.2.1, abs_pow] at htri
      linarith [mul_le_mul t.2.2 hx4 (pow_nonneg (abs_nonneg x) 4) zero_le_one]
    nlinarith [mul_nonneg t.2.1 s.2.1]

private lemma le_of_hasDerivWithinAt_nonpos {f f' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hfc : ContinuousOn f (Icc 0 b)) (hfd : ∀ u ∈ Ico 0 b, HasDerivWithinAt f (f' u) (Ici u) u)
    (hf' : ∀ u ∈ Ico 0 b, f' u ≤ 0) : f b ≤ f 0 := by
  have h := le_gronwallBound_of_liminf_deriv_right_le
    (f := f) (f' := f') (δ := f 0) (K := 0) (ε := 0) (a := 0) (b := b) hfc
    (fun u hu r hr ↦ by
      have hd := hfd u hu
      rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hd
      exact ((tendsto_order.mp hd).2 r hr).frequently.mono fun z hz ↦ by
        simpa [slope_def_field, inv_mul_eq_div] using hz)
    le_rfl (fun u hu ↦ by simpa using hf' u hu) b ⟨hb, le_rfl⟩
  simpa [gronwallBound_K0] using h

/-- Sharpness of linear speed growth: `quadraticArcField` has no global solution starting at `1`
(any solution blows up by time `t = 1`). -/
theorem not_exists_isGlobalSolution_quadraticArcField_one :
    ¬ ∃ γ : ℝ → ℝ, quadraticArcField.IsGlobalSolution 1 γ := by
  rintro ⟨γ, hcont, hγ0, hder⟩
  have hderiv_right : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt γ (γ t ^ 2) (Ici t) t := fun t ht ↦ by
    rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' (by simp),
      Metric.tendsto_nhdsWithin_nhds]
    intro ε hε; obtain ⟨δ, hδ, hb⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hder t ht) ε hε
    refine ⟨min δ 1, lt_min hδ zero_lt_one, fun z (hz : t < z) hdist ↦ ?_⟩
    have hs0 : 0 < z - t := sub_pos.mpr hz
    have hdist' : z - t < min δ 1 := by rwa [Real.dist_eq, abs_of_pos hs0] at hdist
    have hstep := hb hs0 (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs0]; exact hdist'.trans_le (min_le_left _ _))
    rw [Set.projIcc_of_mem zero_le_one ⟨hs0.le, (hdist'.trans_le (min_le_right _ _)).le⟩,
      quadraticArcField_apply, add_sub_cancel, Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg dist_nonneg hs0.le), Real.dist_eq] at hstep
    rwa [slope_def_field, Real.dist_eq,
      show (γ z - γ t) / (z - t) - γ t ^ 2 = (γ z - (γ t + (z - t) * γ t ^ 2)) / (z - t) by
        field_simp [hs0.ne']; ring, abs_div, abs_of_pos hs0]
  have hpos : ∀ t ∈ Ici (0 : ℝ), 0 < γ t := fun t ht ↦ by
    have h := le_of_hasDerivWithinAt_nonpos ht (hcont.mono Icc_subset_Ici_self).neg
      (fun u hu ↦ (hderiv_right u hu.1).neg) (fun u _ ↦ neg_nonpos.mpr (sq_nonneg _))
    simp only [Pi.neg_apply, hγ0] at h; linarith
  let g : ℝ → ℝ := γ⁻¹ + id
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    (ContinuousOn.inv₀ (hcont.mono Icc_subset_Ici_self)
      fun t (ht : t ∈ Icc (0 : ℝ) 1) ↦ (hpos t ht.1).ne').add continuousOn_id
  have hg_deriv : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt g 0 (Ici t) t := fun t ht ↦ by
    have hne : γ t ≠ 0 := (hpos t ht.1).ne'
    have h0 : -(γ t ^ 2) / γ t ^ 2 + (1 : ℝ) = 0 := by field_simp [hne]; ring
    exact h0 ▸ ((hderiv_right t ht.1).inv hne).add (hasDerivWithinAt_id t (Ici t))
  have hup := le_of_hasDerivWithinAt_nonpos zero_le_one hg_cont hg_deriv (fun _ _ ↦ le_rfl)
  have hdn := le_of_hasDerivWithinAt_nonpos zero_le_one hg_cont.neg
    (fun u hu ↦ (neg_zero (G := ℝ)) ▸ (hg_deriv u hu).neg) (fun _ _ ↦ le_rfl)
  have hg1 : (γ 1)⁻¹ = 0 := by
    have hgt : g 1 = g 0 := le_antisymm hup (neg_le_neg_iff.mp hdn)
    simp only [g, Pi.add_apply, Pi.inv_apply, id_eq, hγ0, inv_one, add_zero] at hgt; linarith
  exact (inv_pos.mpr (hpos 1 zero_le_one)).ne' hg1

end Witnesses

end Dynamics
