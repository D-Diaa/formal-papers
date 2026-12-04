module

public import PaperLib.Analysis.ODE.RetardedWellPosedness
public import PaperLib.Analysis.ODE.NonautonomousFlow
public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.Analysis.SpecialFunctions.LambertWBranches

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Small-Delay Inertial Manifolds and Special Solutions

This module develops the global small-delay theory (under standard Lean axioms) for nonautonomous
retarded functional differential equations `y'(t) = F (t, historySlice τ y t)` on a real Banach
space `E` when the spatial Lipschitz constant `K > 0`, delay `τ > 0`, and global bound `A ≥ 0`
on `‖F (t, 0)‖` satisfy the smallness condition `K * τ * Real.exp 1 < 1`.

## Main declarations

* `ODE.IsBoundedWeaklyNonlinearWith`, `ODE.IsBoundedWeaklyNonlinear`,
  `ODE.norm_historySlice_nonautRetardedSol_le_driver`, `ODE.norm_nonautRetardedSol_le_driver`:
  globally spatially Lipschitz vector fields with bounded zero-history growth and Driver's sharp
  exponential growth estimate.
* `ODE.smallDelayCharRoot` (`Real.lambertW (-K * τ) / τ`),
  `ODE.smallDelayCharRoot_eq_neg_mul_exp`, `ODE.eq_smallDelayCharRoot_iff`: principal
  characteristic root of `λ = -K * exp (-λ * τ)`.
* `ODE.IsSpecialSol`, `ODE.specialSol`, `ODE.existsUnique_isSpecialSol`, `ODE.specialSol_trans`:
  Ryabov--Driver special solutions on `ℝ` with sub-`exp (|t| / τ)` growth, existence and
  uniqueness via Bielecki contraction on `ℝ →ᵇ E`, and cocycle law.
* `ODE.norm_specialSol_sub_le_of_le`, `ODE.exp_neg_mul_norm_sub_le_specialSol`,
  `ODE.norm_historySlice_specialSol_sub_le`, `ODE.norm_specialSol_sub_le_of_ge`,
  `ODE.specialODEField`, `ODE.norm_specialODEField_sub_le`,
  `ODE.continuous_uncurry_specialODEField`, `ODE.hasDerivAt_specialSol_specialODEField`,
  `ODE.specialSol_eq_nonautFlowGlobal`:
  Driver's two-sided exponential distance estimates and Chicone's generating ODE.
* `ODE.linearPureDelayField`, `ODE.isBoundedWeaklyNonlinearWith_linearPureDelay`,
  `ODE.specialSol_linearPureDelay`, `ODE.isAllTimeNonautRetardedSol_lambertWNeg_linearPureDelay`,
  `ODE.not_isSpecialSol_lambertWNeg_linearPureDelay`,
  `ODE.one_lt_abs_mul_delay_mul_exp_neg_pi_div_two`, `ODE.isSpecialSol_harmonicPureDelay`,
  `ODE.not_unique_isSpecialSol_harmonicPureDelay`:
  linear pure-delay exact witnesses (principal `W_0` special solution and secondary `W_{-1}`
  super-exponential solution) and harmonic non-uniqueness witness at `K₀ * τ = -π / 2`.
-/

public section

open Filter Function MeasureTheory Metric Real Set intervalIntegral
open scoped BoundedContinuousFunction NNReal Topology

namespace ODE

local notation "H[" τ ", " E "]" => C(Icc (-τ) 0, E)

private abbrev zeroHistPt {τ : ℝ} (hτ : 0 ≤ τ) : Icc (-τ) 0 := ⟨0, neg_nonpos.mpr hτ, le_rfl⟩

/-! ### 1. Bounded Weakly Nonlinear Vector Fields and Sharp Driver Growth Bound -/

section BoundedWeaklyNonlinear

variable {E : Type*} [NormedAddCommGroup E] {τ : ℝ}

/-- Global spatial `K`-Lipschitz retarded vector field with `‖F (t, 0)‖ ≤ A` (`K > 0`,
`A ≥ 0`). -/
def IsBoundedWeaklyNonlinearWith (K A : ℝ) (F : ℝ × H[τ, E] → E) : Prop :=
  0 < K ∧ 0 ≤ A ∧ Continuous F ∧ (∀ t : ℝ, ‖F (t, 0)‖ ≤ A) ∧
    ∀ t u v, ‖F (t, u) - F (t, v)‖ ≤ K * ‖u - v‖

/-- Equivalence unfolding `ODE.IsBoundedWeaklyNonlinearWith`. -/
@[simp, grind =]
theorem isBoundedWeaklyNonlinearWith_iff (K A : ℝ) (F : ℝ × H[τ, E] → E) :
    IsBoundedWeaklyNonlinearWith K A F ↔
      0 < K ∧ 0 ≤ A ∧ Continuous F ∧ (∀ t : ℝ, ‖F (t, 0)‖ ≤ A) ∧
        ∀ t u v, ‖F (t, u) - F (t, v)‖ ≤ K * ‖u - v‖ := by rfl

/-- Retarded vector field satisfying `ODE.IsBoundedWeaklyNonlinearWith K A F` for some `K > 0`
and `A ≥ 0`. -/
def IsBoundedWeaklyNonlinear (F : ℝ × H[τ, E] → E) : Prop :=
  ∃ K > 0, ∃ A ≥ 0, IsBoundedWeaklyNonlinearWith K A F

/-- Equivalence unfolding `ODE.IsBoundedWeaklyNonlinear`. -/
@[simp, grind =]
theorem isBoundedWeaklyNonlinear_iff (F : ℝ × H[τ, E] → E) :
    IsBoundedWeaklyNonlinear F ↔ ∃ K > 0, ∃ A ≥ 0, IsBoundedWeaklyNonlinearWith K A F := by rfl

theorem IsBoundedWeaklyNonlinearWith.pos {K A : ℝ} {F : ℝ × H[τ, E] → E}
    (hF : IsBoundedWeaklyNonlinearWith K A F) : 0 < K := hF.1

theorem IsBoundedWeaklyNonlinearWith.nonneg {K A : ℝ} {F : ℝ × H[τ, E] → E}
    (hF : IsBoundedWeaklyNonlinearWith K A F) : 0 ≤ A := hF.2.1

theorem IsBoundedWeaklyNonlinearWith.continuous {K A : ℝ} {F : ℝ × H[τ, E] → E}
    (hF : IsBoundedWeaklyNonlinearWith K A F) : Continuous F := hF.2.2.1

theorem IsBoundedWeaklyNonlinearWith.norm_zero_le {K A : ℝ} {F : ℝ × H[τ, E] → E}
    (hF : IsBoundedWeaklyNonlinearWith K A F) (t : ℝ) : ‖F (t, 0)‖ ≤ A := hF.2.2.2.1 t

theorem IsBoundedWeaklyNonlinearWith.lip {K A : ℝ} {F : ℝ × H[τ, E] → E}
    (hF : IsBoundedWeaklyNonlinearWith K A F) (t : ℝ) (u v : H[τ, E]) :
    ‖F (t, u) - F (t, v)‖ ≤ K * ‖u - v‖ := hF.2.2.2.2 t u v

theorem IsBoundedWeaklyNonlinearWith.norm_le {K A : ℝ} {F : ℝ × H[τ, E] → E}
    (hF : IsBoundedWeaklyNonlinearWith K A F) (t : ℝ) (u : H[τ, E]) :
    ‖F (t, u)‖ ≤ K * ‖u‖ + A := by
  have htri : ‖F (t, u)‖ ≤ ‖F (t, u) - F (t, 0)‖ + ‖F (t, 0)‖ := by
    simpa [sub_add_cancel] using norm_add_le (F (t, u) - F (t, 0)) (F (t, 0))
  have h1 : ‖F (t, u) - F (t, 0)‖ ≤ K * ‖u‖ := by simpa using hF.lip t u 0
  linarith [hF.norm_zero_le t]

theorem IsBoundedWeaklyNonlinearWith.isWeaklyNonlinearWith_univ {K A : ℝ} {F : ℝ × H[τ, E] → E}
    (hF : IsBoundedWeaklyNonlinearWith K A F) : IsWeaklyNonlinearWith K univ F :=
  ⟨hF.pos.le, hF.continuous.continuousOn, fun t u v _ _ ↦ hF.lip t u v⟩

theorem IsBoundedWeaklyNonlinearWith.isWeaklyNonlinearWith_Ici {K A : ℝ} {F : ℝ × H[τ, E] → E}
    (hF : IsBoundedWeaklyNonlinearWith K A F) (t₀ : ℝ) :
    IsWeaklyNonlinearWith K (Ici t₀ ×ˢ univ) F :=
  ⟨hF.pos.le, hF.continuous.continuousOn, fun t u v _ _ ↦ hF.lip t u v⟩

theorem IsBoundedWeaklyNonlinearWith.isWeaklyNonlinear_Ici {K A : ℝ} {F : ℝ × H[τ, E] → E}
    (hF : IsBoundedWeaklyNonlinearWith K A F) (t₀ : ℝ) :
    IsWeaklyNonlinear (Ici t₀ ×ˢ univ) F :=
  ⟨K, hF.pos, hF.isWeaklyNonlinearWith_Ici t₀⟩

theorem IsBoundedWeaklyNonlinearWith.isBoundedWeaklyNonlinear {K A : ℝ} {F : ℝ × H[τ, E] → E}
    (hF : IsBoundedWeaklyNonlinearWith K A F) : IsBoundedWeaklyNonlinear F :=
  ⟨K, hF.pos, A, hF.nonneg, hF⟩

theorem IsBoundedWeaklyNonlinear.isWeaklyNonlinear_Ici {F : ℝ × H[τ, E] → E}
    (hF : IsBoundedWeaklyNonlinear F) (t₀ : ℝ) : IsWeaklyNonlinear (Ici t₀ ×ˢ univ) F :=
  let ⟨_, _, _, _, h⟩ := hF; h.isWeaklyNonlinear_Ici t₀

end BoundedWeaklyNonlinear

section DriverGrowthSharp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Driver's sharp exponential growth estimate on the history slice of
`ODE.nonautRetardedSol`. -/
theorem norm_historySlice_nonautRetardedSol_le_driver {τ K A t₀ t : ℝ}
    {F : ℝ × H[τ, E] → E} (hτ : 0 ≤ τ) (hF : IsBoundedWeaklyNonlinearWith K A F)
    (u : H[τ, E]) (ht : t₀ ≤ t) :
    ‖historySlice τ (nonautRetardedSol τ F t₀ u) t‖ ≤
      ‖u‖ * Real.exp (K * (t - t₀)) + (A / K) * (Real.exp (K * (t - t₀)) - 1) := by
  let y := nonautRetardedSol τ F t₀ u
  have hyc : Continuous y := continuous_nonautRetardedSol hτ (hF.isWeaklyNonlinear_Ici t₀) u
  have hsol : IsNonautRetardedSolOn τ F t₀ t u y :=
    isNonautRetardedSolOn_nonautRetardedSol hτ ht (hF.isWeaklyNonlinear_Ici t₀) u
  have hFc : Continuous fun s ↦ F (s, historySlice τ y s) :=
    hF.continuous.comp (continuous_id.prodMk (continuous_historySlice hyc))
  have hHcont : Continuous fun s ↦ K * ‖historySlice τ y s‖ + A :=
    (continuous_const.mul (continuous_norm.comp (continuous_historySlice hyc))).add
      continuous_const
  let g (r : ℝ) : ℝ := ‖u‖ + ∫ s in t₀..r, (K * ‖historySlice τ y s‖ + A)
  have hg_cont : Continuous g :=
    continuous_const.add (intervalIntegral.continuous_primitive (fun a b ↦
      hHcont.intervalIntegrable a b) t₀)
  have hg_mono {q r : ℝ} (hq : t₀ ≤ q) (hqr : q ≤ r) : g q ≤ g r := by
    refine add_le_add_right ?_ ‖u‖
    rw [← intervalIntegral.integral_add_adjacent_intervals (hHcont.intervalIntegrable t₀ q)
      (hHcont.intervalIntegrable q r)]
    refine le_add_of_nonneg_right (intervalIntegral.integral_nonneg hqr fun s _ ↦ ?_)
    exact add_nonneg (mul_nonneg hF.pos.le (norm_nonneg _)) hF.nonneg
  have hg_nn {r : ℝ} (hr : t₀ ≤ r) : 0 ≤ g r := (norm_nonneg u).trans (by
    simpa [g] using hg_mono le_rfl hr)
  have hslice_le {r : ℝ} (hr : r ∈ Icc t₀ t) : ‖historySlice τ y r‖ ≤ g r := by
    refine norm_historySlice_le_of_continuousOn (hg_nn hr.1) hyc.continuousOn fun q hq ↦ ?_
    rcases le_or_gt q t₀ with hqt | hqt
    · let θ : Icc (-τ) 0 := ⟨q - t₀, by linarith [hq.1, hr.1], by linarith⟩
      have hye : y q = u θ := by
        have hqeq : q = t₀ + θ.1 := by dsimp [θ]; ring
        rw [hqeq]
        exact nonautRetardedSol_init_apply (t₀ := t₀) hτ F u θ
      calc ‖y q‖ = ‖u θ‖ := by rw [hye]
        _ ≤ ‖u‖ := u.norm_coe_le_norm θ
        _ = g t₀ := by simp [g]
        _ ≤ g r := hg_mono le_rfl hr.1
    · have hqb : q ∈ Icc t₀ t := ⟨hqt.le, hq.2.trans hr.2⟩
      have hyq := ((isNonautRetardedSolOn_iff_integral hτ ht hyc.continuousOn
        hFc.continuousOn).mp hsol).2 q hqb
      rw [hyq]
      have hint_bd : ‖∫ s in t₀..q, F (s, historySlice τ y s)‖ ≤
          ∫ s in t₀..q, (K * ‖historySlice τ y s‖ + A) :=
        (intervalIntegral.norm_integral_le_integral_norm hqb.1).trans
          (intervalIntegral.integral_mono_on hqb.1 (hFc.norm.intervalIntegrable _ _)
            (hHcont.intervalIntegrable _ _) fun s _ ↦ hF.norm_le s _)
      calc ‖u (zeroHistPt hτ) + ∫ s in t₀..q, F (s, historySlice τ y s)‖
          ≤ ‖u (zeroHistPt hτ)‖ + ‖∫ s in t₀..q, F (s, historySlice τ y s)‖ := norm_add_le _ _
        _ ≤ ‖u‖ + ∫ s in t₀..q, (K * ‖historySlice τ y s‖ + A) :=
            add_le_add (u.norm_coe_le_norm _) hint_bd
        _ = g q := rfl
        _ ≤ g r := hg_mono hqb.1 hq.2
  have hg_deriv (x : ℝ) : HasDerivAt g (K * ‖historySlice τ y x‖ + A) x :=
    (hHcont.integral_hasStrictDerivAt t₀ x).hasDerivAt.const_add ‖u‖
  have hgron := le_gronwallBound_of_liminf_deriv_right_le
    (f := g) (f' := fun x ↦ K * ‖historySlice τ y x‖ + A) (δ := ‖u‖) (K := K) (ε := A)
    hg_cont.continuousOn
    (fun x _ r hr ↦ by
      have hts : Tendsto (slope g x) (𝓝[>] x) (𝓝 (K * ‖historySlice τ y x‖ + A)) :=
        (hasDerivAt_iff_tendsto_slope_left_right.mp (hg_deriv x)).2
      exact (hts.eventually (Iio_mem_nhds hr)).frequently.mono fun z hz ↦ by
        simpa [slope_def_field, div_eq_inv_mul] using hz)
    (by simp [g])
    (fun x hx ↦ add_le_add
      (mul_le_mul_of_nonneg_left (hslice_le (Ico_subset_Icc_self hx)) hF.pos.le)
      le_rfl) t ⟨ht, le_rfl⟩
  rw [gronwallBound_of_K_ne_0 hF.pos.ne'] at hgron
  exact (hslice_le ⟨ht, le_rfl⟩).trans hgron

/-- Driver's sharp exponential growth estimate for `ODE.nonautRetardedSol`. -/
theorem norm_nonautRetardedSol_le_driver {τ K A t₀ t : ℝ} {F : ℝ × H[τ, E] → E}
    (hτ : 0 ≤ τ) (hF : IsBoundedWeaklyNonlinearWith K A F) (u : H[τ, E]) (ht : t₀ ≤ t) :
    ‖nonautRetardedSol τ F t₀ u t‖ ≤
      ‖u‖ * Real.exp (K * (t - t₀)) + (A / K) * (Real.exp (K * (t - t₀)) - 1) :=
  (norm_le_norm_historySlice hτ
    (continuous_nonautRetardedSol hτ (hF.isWeaklyNonlinear_Ici t₀) u).continuousOn).trans
    (norm_historySlice_nonautRetardedSol_le_driver hτ hF u ht)

end DriverGrowthSharp

/-! ### 2. Small-Delay Characteristic Root -/

section CharRoot

/-- Principal characteristic root `λ₁ = Real.lambertW (-K * τ) / τ` solving
`λ = -K * exp (-λ * τ)` in the small-delay regime `K * τ * Real.exp 1 < 1`. -/
noncomputable def smallDelayCharRoot (K τ : ℝ) : ℝ := Real.lambertW (-K * τ) / τ

/-- Definitional unfolding of `ODE.smallDelayCharRoot`. -/
theorem smallDelayCharRoot_def (K τ : ℝ) :
    smallDelayCharRoot K τ = Real.lambertW (-K * τ) / τ := by rfl

private lemma neg_exp_neg_one_lt_neg_mul {K τ : ℝ} (_hK : 0 < K) (_hτ : 0 < τ)
    (hsmall : K * τ * Real.exp 1 < 1) : -Real.exp (-1) < -K * τ := by
  have h1 : K * τ < Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos 1)]
    exact hsmall
  linarith

private lemma neg_mul_lt_zero {K τ : ℝ} (hK : 0 < K) (hτ : 0 < τ) : -K * τ < 0 := by nlinarith

/-- Lower bound `-1 / τ < smallDelayCharRoot K τ`. -/
theorem neg_one_div_lt_smallDelayCharRoot {K τ : ℝ} (hK : 0 < K) (hτ : 0 < τ)
    (hsmall : K * τ * Real.exp 1 < 1) : -1 / τ < smallDelayCharRoot K τ := by
  rw [smallDelayCharRoot_def]
  exact div_lt_div_of_pos_right (Real.lambertW_neg_one_lt (neg_exp_neg_one_lt_neg_mul hK hτ hsmall))
    hτ

/-- Strict negativity `smallDelayCharRoot K τ < 0`. -/
theorem smallDelayCharRoot_neg {K τ : ℝ} (hK : 0 < K) (hτ : 0 < τ)
    (hsmall : K * τ * Real.exp 1 < 1) : smallDelayCharRoot K τ < 0 := by
  have hW : Real.lambertW (-K * τ) < 0 := by
    by_contra hge
    push Not at hge
    have hc : 0 ≤ -K * τ :=
      (Real.lambertW_nonneg_iff (neg_exp_neg_one_lt_neg_mul hK hτ hsmall).le).mp hge
    linarith [neg_mul_lt_zero hK hτ]
  rw [smallDelayCharRoot_def]
  exact div_neg_of_neg_of_pos hW hτ

/-- Characteristic root identity `smallDelayCharRoot K τ = -K * exp (-smallDelayCharRoot K τ * τ)`.
-/
theorem smallDelayCharRoot_eq_neg_mul_exp {K τ : ℝ} (hK : 0 < K) (hτ : 0 < τ)
    (hsmall : K * τ * Real.exp 1 < 1) :
    smallDelayCharRoot K τ = -K * Real.exp (-smallDelayCharRoot K τ * τ) := by
  have hW : Real.lambertW (-K * τ) * Real.exp (Real.lambertW (-K * τ)) = -K * τ :=
    Real.lambertW_mul_exp (neg_exp_neg_one_lt_neg_mul hK hτ hsmall).le
  have hτ0 : τ ≠ 0 := hτ.ne'
  have hexp_eq : -smallDelayCharRoot K τ * τ = -Real.lambertW (-K * τ) := by
    rw [smallDelayCharRoot_def]
    field_simp [hτ0]
  rw [hexp_eq, smallDelayCharRoot_def]
  have hmul : (Real.lambertW (-K * τ) / τ) * Real.exp (Real.lambertW (-K * τ)) = -K := by
    field_simp [hτ0]
    rw [← neg_mul]
    exact hW
  calc Real.lambertW (-K * τ) / τ
      = (Real.lambertW (-K * τ) / τ) * Real.exp (Real.lambertW (-K * τ)) *
          Real.exp (-Real.lambertW (-K * τ)) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = -K * Real.exp (-Real.lambertW (-K * τ)) := by rw [hmul]

/-- Magnitude equation `|smallDelayCharRoot K τ| = K * exp (|smallDelayCharRoot K τ| * τ)`. -/
theorem abs_smallDelayCharRoot_eq {K τ : ℝ} (hK : 0 < K) (hτ : 0 < τ)
    (hsmall : K * τ * Real.exp 1 < 1) :
    |smallDelayCharRoot K τ| = K * Real.exp (|smallDelayCharRoot K τ| * τ) := by
  have hneg := smallDelayCharRoot_neg hK hτ hsmall
  have heq := smallDelayCharRoot_eq_neg_mul_exp hK hτ hsmall
  rw [abs_of_neg hneg, neg_mul]
  calc -smallDelayCharRoot K τ
      = -(-K * Real.exp (-smallDelayCharRoot K τ * τ)) := congrArg Neg.neg heq
    _ = K * Real.exp (-(smallDelayCharRoot K τ * τ)) := by ring_nf

/-- Strict lower bound `K < |smallDelayCharRoot K τ|`. -/
theorem lt_abs_smallDelayCharRoot {K τ : ℝ} (hK : 0 < K) (hτ : 0 < τ)
    (hsmall : K * τ * Real.exp 1 < 1) : K < |smallDelayCharRoot K τ| := by
  have hpos : 0 < |smallDelayCharRoot K τ| := abs_pos.mpr (smallDelayCharRoot_neg hK hτ hsmall).ne
  rw [abs_smallDelayCharRoot_eq hK hτ hsmall]
  exact lt_mul_of_one_lt_right hK (Real.one_lt_exp_iff.mpr (mul_pos hpos hτ))

/-- Smallness bound `|smallDelayCharRoot K τ| * τ < 1`. -/
theorem abs_smallDelayCharRoot_mul_lt_one {K τ : ℝ} (hK : 0 < K) (hτ : 0 < τ)
    (hsmall : K * τ * Real.exp 1 < 1) : |smallDelayCharRoot K τ| * τ < 1 := by
  have hneg := smallDelayCharRoot_neg hK hτ hsmall
  have hlo := neg_one_div_lt_smallDelayCharRoot hK hτ hsmall
  rw [abs_of_neg hneg]
  have hlt : -smallDelayCharRoot K τ < 1 / τ := by
    rw [neg_div] at hlo
    linarith
  exact (lt_div_iff₀ hτ).mp hlt

/-- Upper bound `|smallDelayCharRoot K τ| < 1 / τ`. -/
theorem abs_smallDelayCharRoot_lt_one_div {K τ : ℝ} (hK : 0 < K) (hτ : 0 < τ)
    (hsmall : K * τ * Real.exp 1 < 1) : |smallDelayCharRoot K τ| < 1 / τ :=
  (lt_div_iff₀ hτ).mpr (abs_smallDelayCharRoot_mul_lt_one hK hτ hsmall)

/-- Upper bound `|smallDelayCharRoot K τ| < K * Real.exp 1`. -/
theorem abs_smallDelayCharRoot_lt {K τ : ℝ} (hK : 0 < K) (hτ : 0 < τ)
    (hsmall : K * τ * Real.exp 1 < 1) : |smallDelayCharRoot K τ| < K * Real.exp 1 := by
  rw [abs_smallDelayCharRoot_eq hK hτ hsmall]
  exact mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (abs_smallDelayCharRoot_mul_lt_one hK hτ hsmall)) hK

/-- Uniqueness of the characteristic root in `(-1 / τ, ∞)`. -/
theorem eq_smallDelayCharRoot_iff {K τ μ : ℝ} (hK : 0 < K) (hτ : 0 < τ)
    (hsmall : K * τ * Real.exp 1 < 1) (hμ : -1 / τ < μ) :
    μ = -K * Real.exp (-μ * τ) ↔ μ = smallDelayCharRoot K τ := by
  have hτ0 : τ ≠ 0 := hτ.ne'
  have hc1 : -Real.exp (-1) < -K * τ := neg_exp_neg_one_lt_neg_mul hK hτ hsmall
  have hc2 : -K * τ < 0 := neg_mul_lt_zero hK hτ
  have hmul : μ = -K * Real.exp (-μ * τ) ↔ (μ * τ) * Real.exp (μ * τ) = -K * τ := by
    constructor <;> intro h
    · calc (μ * τ) * Real.exp (μ * τ)
          = (-K * Real.exp (-μ * τ) * τ) * Real.exp (μ * τ) := by rw [← h]
        _ = -K * τ * (Real.exp (-μ * τ) * Real.exp (μ * τ)) := by ring
        _ = -K * τ := by
          rw [← Real.exp_add, show -μ * τ + μ * τ = 0 by ring, Real.exp_zero, mul_one]
    · have h2 : μ * Real.exp (μ * τ) = -K := by
        calc μ * Real.exp (μ * τ) = ((μ * τ) * Real.exp (μ * τ)) / τ := by field_simp
          _ = (-K * τ) / τ := by rw [h]
          _ = -K := by field_simp
      calc μ = (μ * Real.exp (μ * τ)) * Real.exp (-μ * τ) := by
            rw [mul_assoc, ← Real.exp_add, show μ * τ + -μ * τ = 0 by ring, Real.exp_zero, mul_one]
        _ = -K * Real.exp (-μ * τ) := by rw [h2]
  rw [hmul, Real.mul_exp_eq_iff_of_neg_exp_neg_one_lt hc1 hc2]
  have hμτ : -1 < μ * τ := (div_lt_iff₀ hτ).mp hμ
  have hneg_lt : Real.lambertWNeg (-K * τ) < -1 := Real.lambertWNeg_lt_neg_one hc1 hc2
  constructor
  · rintro (h | h)
    · rw [smallDelayCharRoot_def, ← h, mul_div_cancel_right₀ _ hτ0]
    · linarith
  · intro h
    left
    rw [h, smallDelayCharRoot_def, div_mul_cancel₀ _ hτ0]

end CharRoot

/-! ### 3. Special Solutions: Existence, Uniqueness, and Cocycle Law -/

section SpecialSolutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Special solution on `ℝ` of `y'(t) = F (t, historySlice τ y t)` with sub-`exp (|t| / τ)`
growth (`0 < τ`). -/
def IsSpecialSol (τ : ℝ) (F : ℝ × H[τ, E] → E) (y : ℝ → E) : Prop :=
  0 < τ ∧ IsAllTimeNonautRetardedSol τ F y ∧
    ∃ C ≥ 0, ∀ t : ℝ, Real.exp (-|t| / τ) * ‖y t‖ ≤ C

/-- Equivalence unfolding `ODE.IsSpecialSol`. -/
@[simp, grind =]
theorem isSpecialSol_iff (τ : ℝ) (F : ℝ × H[τ, E] → E) (y : ℝ → E) :
    IsSpecialSol τ F y ↔
      0 < τ ∧ IsAllTimeNonautRetardedSol τ F y ∧
        ∃ C ≥ 0, ∀ t : ℝ, Real.exp (-|t| / τ) * ‖y t‖ ≤ C := by rfl

/-- Centered exponential growth characterization of `ODE.IsSpecialSol` at any base time `t₀`. -/
theorem isSpecialSol_iff_centered (τ : ℝ) (F : ℝ × H[τ, E] → E) (t₀ : ℝ) (y : ℝ → E) :
    IsSpecialSol τ F y ↔
      0 < τ ∧ IsAllTimeNonautRetardedSol τ F y ∧
        ∃ C ≥ 0, ∀ t : ℝ, Real.exp (-|t - t₀| / τ) * ‖y t‖ ≤ C := by
  rw [isSpecialSol_iff]
  constructor
  · rintro ⟨hτ, hsol, C, hC, hbd⟩
    refine ⟨hτ, hsol, C * Real.exp (|t₀| / τ), mul_nonneg hC (Real.exp_pos _).le, fun t ↦ ?_⟩
    have htri : |t| ≤ |t - t₀| + |t₀| := by simpa [sub_add_cancel] using abs_add_le (t - t₀) t₀
    have hexp : Real.exp (-|t - t₀| / τ) ≤ Real.exp (|t₀| / τ) * Real.exp (-|t| / τ) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : (-|t - t₀|) / τ ≤ (|t₀| - |t|) / τ :=
        div_le_div_of_nonneg_right (by linarith) hτ.le
      have h2 : (|t₀| - |t|) / τ = |t₀| / τ + -|t| / τ := by ring
      linarith [neg_div |t - t₀| τ]
    calc Real.exp (-|t - t₀| / τ) * ‖y t‖
        ≤ (Real.exp (|t₀| / τ) * Real.exp (-|t| / τ)) * ‖y t‖ :=
          mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
      _ = Real.exp (|t₀| / τ) * (Real.exp (-|t| / τ) * ‖y t‖) := by ring
      _ ≤ Real.exp (|t₀| / τ) * C := mul_le_mul_of_nonneg_left (hbd t) (Real.exp_pos _).le
      _ = C * Real.exp (|t₀| / τ) := mul_comm _ _
  · rintro ⟨hτ, hsol, C, hC, hbd⟩
    refine ⟨hτ, hsol, C * Real.exp (|t₀| / τ), mul_nonneg hC (Real.exp_pos _).le, fun t ↦ ?_⟩
    have htri : |t - t₀| ≤ |t| + |t₀| := abs_sub t t₀
    have hexp : Real.exp (-|t| / τ) ≤ Real.exp (|t₀| / τ) * Real.exp (-|t - t₀| / τ) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : (-|t|) / τ ≤ (|t₀| - |t - t₀|) / τ :=
        div_le_div_of_nonneg_right (by linarith) hτ.le
      have h2 : (|t₀| - |t - t₀|) / τ = |t₀| / τ + -|t - t₀| / τ := by ring
      linarith [neg_div |t| τ]
    calc Real.exp (-|t| / τ) * ‖y t‖
        ≤ (Real.exp (|t₀| / τ) * Real.exp (-|t - t₀| / τ)) * ‖y t‖ :=
          mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
      _ = Real.exp (|t₀| / τ) * (Real.exp (-|t - t₀| / τ) * ‖y t‖) := by ring
      _ ≤ Real.exp (|t₀| / τ) * C := mul_le_mul_of_nonneg_left (hbd t) (Real.exp_pos _).le
      _ = C * Real.exp (|t₀| / τ) := mul_comm _ _

/-- Canonical special solution passing through `(t₀, y₀)` when one exists, defaulting to
`fun _ ↦ y₀` otherwise. -/
noncomputable def specialSol (τ : ℝ) (F : ℝ × H[τ, E] → E) (t₀ : ℝ) (y₀ : E) : ℝ → E :=
  @dite _ (∃ y : ℝ → E, IsSpecialSol τ F y ∧ y t₀ = y₀) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ _ ↦ y₀)

/-- Definitional unfolding of `ODE.specialSol`. -/
theorem specialSol_def (τ : ℝ) (F : ℝ × H[τ, E] → E) (t₀ : ℝ) (y₀ : E) :
    specialSol τ F t₀ y₀ =
      @dite _ (∃ y : ℝ → E, IsSpecialSol τ F y ∧ y t₀ = y₀) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ _ ↦ y₀) := by rfl

/-- `ODE.specialSol` always satisfies the initial condition `y(t₀) = y₀`. -/
@[simp, grind =]
theorem specialSol_init (τ : ℝ) (F : ℝ × H[τ, E] → E) (t₀ : ℝ) (y₀ : E) :
    specialSol τ F t₀ y₀ t₀ = y₀ := by
  rw [specialSol_def]
  by_cases h : ∃ y : ℝ → E, IsSpecialSol τ F y ∧ y t₀ = y₀
  · rw [dite_eq_left h]
    exact h.choose_spec.2
  · rw [dite_eq_right h]

private lemma norm_intervalIntegral_le_exp_abs {g : ℝ → E} {μ C B : ℝ}
    (hμ : 0 < μ) (_hC : 0 ≤ C) (_hB : 0 ≤ B) (hg_cont : Continuous g) (t₀ t : ℝ)
    (hg : ∀ s ∈ uIcc t₀ t, ‖g s‖ ≤ C * Real.exp (μ * |s - t₀|) + B) :
    ‖∫ s in t₀..t, g s‖ ≤ C * ((Real.exp (μ * |t - t₀|) - 1) / μ) + B * |t - t₀| := by
  have hRHS : Continuous fun s : ℝ ↦ C * Real.exp (μ * |s - t₀|) + B := by fun_prop
  rcases le_total t₀ t with ht | ht
  · have hint1 : ‖∫ s in t₀..t, g s‖ ≤ ∫ s in t₀..t, (C * Real.exp (μ * |s - t₀|) + B) :=
      (intervalIntegral.norm_integral_le_integral_norm ht).trans
        (intervalIntegral.integral_mono_on ht (hg_cont.norm.intervalIntegrable _ _)
          (hRHS.intervalIntegrable _ _) fun s hs ↦ hg s (uIcc_of_le ht ▸ hs))
    have heq : ∫ s in t₀..t, (C * Real.exp (μ * |s - t₀|) + B) =
        ∫ s in t₀..t, (C * Real.exp (μ * (s - t₀)) + B) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht] at hs
        rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
    have hderiv : ∀ s ∈ uIcc t₀ t, HasDerivAt (fun r ↦ C / μ * Real.exp (μ * (r - t₀)) + B * r)
        (C * Real.exp (μ * (s - t₀)) + B) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun r ↦ μ * (r - t₀)) μ s := by
        simpa using ((hasDerivAt_id' s).sub_const t₀).const_mul μ
      have h2 : HasDerivAt (fun r ↦ B * r) B s := by
        simpa using (hasDerivAt_id' s).const_mul B
      exact ((h1.exp.const_mul (C / μ)).add h2).congr_deriv (by field_simp [hμ.ne'])
    have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [heq, heval] at hint1
    rw [abs_of_nonneg (sub_nonneg.mpr ht)]
    refine hint1.trans_eq ?_
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
    field_simp [hμ.ne']
    ring
  · rw [intervalIntegral.integral_symm, norm_neg]
    have hint1 : ‖∫ s in t..t₀, g s‖ ≤ ∫ s in t..t₀, (C * Real.exp (μ * |s - t₀|) + B) :=
      (intervalIntegral.norm_integral_le_integral_norm ht).trans
        (intervalIntegral.integral_mono_on ht (hg_cont.norm.intervalIntegrable _ _)
          (hRHS.intervalIntegrable _ _) fun s hs ↦ hg s (uIcc_of_ge ht ▸ hs))
    have heq : ∫ s in t..t₀, (C * Real.exp (μ * |s - t₀|) + B) =
        ∫ s in t..t₀, (C * Real.exp (μ * (t₀ - s)) + B) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht] at hs
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)]
    have hderiv : ∀ s ∈ uIcc t t₀, HasDerivAt (fun r ↦ -(C / μ * Real.exp (μ * (t₀ - r))) + B * r)
        (C * Real.exp (μ * (t₀ - s)) + B) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun r ↦ μ * (t₀ - r)) (-μ) s := by
        simpa using ((hasDerivAt_const s t₀).sub (hasDerivAt_id' s)).const_mul μ
      have h2 : HasDerivAt (fun r ↦ B * r) B s := by
        simpa using (hasDerivAt_id' s).const_mul B
      exact ((h1.exp.const_mul (C / μ)).neg.add h2).congr_deriv (by field_simp [hμ.ne'])
    have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [heq, heval] at hint1
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht)]
    refine hint1.trans_eq ?_
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
    field_simp [hμ.ne']
    ring

private noncomputable def specialWeightedCurve (τ t₀ : ℝ) (g : ℝ →ᵇ E) (t : ℝ) : E :=
  Real.exp (|t - t₀| / τ) • g t

private lemma continuous_specialWeightedCurve (τ t₀ : ℝ) (g : ℝ →ᵇ E) :
    Continuous (specialWeightedCurve τ t₀ g) :=
  (Real.continuous_exp.comp
    ((continuous_abs.comp (continuous_id.sub continuous_const)).div_const τ)).smul g.continuous

private lemma specialWeightedCurve_sub (τ t₀ : ℝ) (g₁ g₂ : ℝ →ᵇ E) :
    specialWeightedCurve τ t₀ g₁ - specialWeightedCurve τ t₀ g₂ =
      specialWeightedCurve τ t₀ (g₁ - g₂) := by
  ext t
  simp [specialWeightedCurve, smul_sub]

private lemma norm_historySlice_specialWeightedCurve_le {τ : ℝ} (hτ : 0 < τ) (t₀ : ℝ)
    (g : ℝ →ᵇ E) (s : ℝ) :
    ‖historySlice τ (specialWeightedCurve τ t₀ g) s‖ ≤
      Real.exp 1 * Real.exp (|s - t₀| / τ) * ‖g‖ := by
  refine norm_historySlice_le_of_continuousOn (by positivity)
    (continuous_specialWeightedCurve τ t₀ g).continuousOn fun q hq ↦ ?_
  have htri : |q - t₀| ≤ |s - t₀| + τ := by
    have h1 : |q - t₀| ≤ |q - s| + |s - t₀| := by
      simpa [sub_add_sub_cancel] using abs_add_le (q - s) (s - t₀)
    have hqs : |q - s| ≤ τ := abs_le.mpr ⟨by linarith [hq.1], by linarith [hq.2]⟩
    linarith
  have hexp : Real.exp (|q - t₀| / τ) ≤ Real.exp 1 * Real.exp (|s - t₀| / τ) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    calc |q - t₀| / τ ≤ (|s - t₀| + τ) / τ := div_le_div_of_nonneg_right htri hτ.le
      _ = 1 + |s - t₀| / τ := by field_simp [hτ.ne']; ring
  calc ‖specialWeightedCurve τ t₀ g q‖
      = Real.exp (|q - t₀| / τ) * ‖g q‖ := by
        rw [specialWeightedCurve, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    _ ≤ (Real.exp 1 * Real.exp (|s - t₀| / τ)) * ‖g‖ :=
        mul_le_mul hexp (g.norm_coe_le_norm q) (norm_nonneg _) (by positivity)
    _ = Real.exp 1 * Real.exp (|s - t₀| / τ) * ‖g‖ := by ring

private lemma abs_mul_exp_neg_le_one {x : ℝ} (_hx : 0 ≤ x) : x * Real.exp (-x) ≤ 1 := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  linarith [(Real.exp_pos (-x)).le]

private noncomputable def specialPicardOp {τ K A : ℝ} (hτ : 0 < τ)
    {F : ℝ × H[τ, E] → E} (hF : IsBoundedWeaklyNonlinearWith K A F) (t₀ : ℝ) (y₀ : E)
    (g : ℝ →ᵇ E) : ℝ →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t ↦ Real.exp (-|t - t₀| / τ) •
      (y₀ + ∫ s in t₀..t, F (s, historySlice τ (specialWeightedCurve τ t₀ g) s)))
    (by
      have hFc : Continuous fun s ↦ F (s, historySlice τ (specialWeightedCurve τ t₀ g) s) :=
        hF.continuous.comp (continuous_id.prodMk
          (continuous_historySlice (continuous_specialWeightedCurve τ t₀ g)))
      exact (Real.continuous_exp.comp
        (((continuous_abs.comp (continuous_id.sub continuous_const)).neg).div_const τ)).smul
        (continuous_const.add
          (intervalIntegral.continuous_primitive (fun a b ↦ hFc.intervalIntegrable a b) t₀)))
    (‖y₀‖ + (K * τ * Real.exp 1) * ‖g‖ + A * τ)
    (fun t ↦ by
      have hFc : Continuous fun s ↦ F (s, historySlice τ (specialWeightedCurve τ t₀ g) s) :=
        hF.continuous.comp (continuous_id.prodMk
          (continuous_historySlice (continuous_specialWeightedCurve τ t₀ g)))
      have hKnn : 0 ≤ K * Real.exp 1 * ‖g‖ :=
        mul_nonneg (mul_nonneg hF.pos.le (Real.exp_pos _).le) (norm_nonneg _)
      have hint := norm_intervalIntegral_le_exp_abs (μ := 1 / τ) (C := K * Real.exp 1 * ‖g‖)
        (B := A) (one_div_pos.mpr hτ) hKnn hF.nonneg hFc t₀ t fun s _ ↦ by
        refine (hF.norm_le s _).trans (add_le_add ?_ le_rfl)
        calc K * ‖historySlice τ (specialWeightedCurve τ t₀ g) s‖
            ≤ K * (Real.exp 1 * Real.exp (|s - t₀| / τ) * ‖g‖) :=
              mul_le_mul_of_nonneg_left (norm_historySlice_specialWeightedCurve_le hτ t₀ g s)
                hF.pos.le
          _ = K * Real.exp 1 * ‖g‖ * Real.exp (1 / τ * |s - t₀|) := by
              rw [one_div_mul_eq_div]; ring
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have h1 : Real.exp (-|t - t₀| / τ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _))
          hτ.le)
      have hdiv_eq : (Real.exp (1 / τ * |t - t₀|) - 1) / (1 / τ) =
          (Real.exp (|t - t₀| / τ) - 1) * τ := by
        rw [one_div_mul_eq_div]
        field_simp [hτ.ne']
      have h2 : Real.exp (-|t - t₀| / τ) *
          (K * Real.exp 1 * ‖g‖ * ((Real.exp (1 / τ * |t - t₀|) - 1) / (1 / τ))) ≤
          K * τ * Real.exp 1 * ‖g‖ := by
        rw [hdiv_eq]
        have hsub : Real.exp (-|t - t₀| / τ) * (Real.exp (|t - t₀| / τ) - 1) ≤ 1 := by
          rw [mul_sub, mul_one, ← Real.exp_add, show -|t - t₀| / τ + |t - t₀| / τ = 0 by ring,
            Real.exp_zero]
          linarith [(Real.exp_pos (-|t - t₀| / τ)).le]
        have hKτnn : 0 ≤ K * τ * Real.exp 1 * ‖g‖ :=
          mul_nonneg (mul_nonneg (mul_nonneg hF.pos.le hτ.le) (Real.exp_pos _).le) (norm_nonneg _)
        calc Real.exp (-|t - t₀| / τ) *
              (K * Real.exp 1 * ‖g‖ * ((Real.exp (|t - t₀| / τ) - 1) * τ))
            = (K * τ * Real.exp 1 * ‖g‖) *
                (Real.exp (-|t - t₀| / τ) * (Real.exp (|t - t₀| / τ) - 1)) := by ring
          _ ≤ (K * τ * Real.exp 1 * ‖g‖) * 1 := mul_le_mul_of_nonneg_left hsub hKτnn
          _ = K * τ * Real.exp 1 * ‖g‖ := mul_one _
      have h3 : Real.exp (-|t - t₀| / τ) * (A * |t - t₀|) ≤ A * τ := by
        have hx := abs_mul_exp_neg_le_one (div_nonneg (abs_nonneg (t - t₀)) hτ.le)
        calc Real.exp (-|t - t₀| / τ) * (A * |t - t₀|)
            = A * τ * ((|t - t₀| / τ) * Real.exp (-(|t - t₀| / τ))) := by
              rw [neg_div]; field_simp [hτ.ne']
          _ ≤ A * τ * 1 := mul_le_mul_of_nonneg_left hx (mul_nonneg hF.nonneg hτ.le)
          _ = A * τ := mul_one _
      calc Real.exp (-|t - t₀| / τ) *
            ‖y₀ + ∫ s in t₀..t, F (s, historySlice τ (specialWeightedCurve τ t₀ g) s)‖
          ≤ Real.exp (-|t - t₀| / τ) *
            (‖y₀‖ + (K * Real.exp 1 * ‖g‖ * ((Real.exp (1 / τ * |t - t₀|) - 1) / (1 / τ)) +
              A * |t - t₀|)) := by
            gcongr; exact (norm_add_le _ _).trans (by gcongr)
        _ = Real.exp (-|t - t₀| / τ) * ‖y₀‖ +
              Real.exp (-|t - t₀| / τ) *
                (K * Real.exp 1 * ‖g‖ * ((Real.exp (1 / τ * |t - t₀|) - 1) / (1 / τ))) +
              Real.exp (-|t - t₀| / τ) * (A * |t - t₀|) := by ring
        _ ≤ 1 * ‖y₀‖ + K * τ * Real.exp 1 * ‖g‖ + A * τ :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h2) h3
        _ = ‖y₀‖ + (K * τ * Real.exp 1) * ‖g‖ + A * τ := by ring)

private lemma contractingWith_specialPicardOp {τ K A : ℝ} (hτ : 0 < τ)
    {F : ℝ × H[τ, E] → E} (hF : IsBoundedWeaklyNonlinearWith K A F)
    (hsmall : K * τ * Real.exp 1 < 1) (t₀ : ℝ) (y₀ : E) :
    ContractingWith ⟨K * τ * Real.exp 1,
        mul_nonneg (mul_nonneg hF.pos.le hτ.le) (Real.exp_pos _).le⟩
      (specialPicardOp hτ hF t₀ y₀) := by
  refine ⟨by exact_mod_cast hsmall, LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_⟩
  change dist (specialPicardOp hτ hF t₀ y₀ g₁) (specialPicardOp hτ hF t₀ y₀ g₂) ≤
    (K * τ * Real.exp 1) * dist g₁ g₂
  have hqnn : 0 ≤ K * τ * Real.exp 1 :=
    mul_nonneg (mul_nonneg hF.pos.le hτ.le) (Real.exp_pos _).le
  rw [dist_eq_norm, dist_eq_norm,
    BoundedContinuousFunction.norm_le (mul_nonneg hqnn (norm_nonneg _))]
  intro t
  have hFc (g : ℝ →ᵇ E) :
      Continuous fun s ↦ F (s, historySlice τ (specialWeightedCurve τ t₀ g) s) :=
    hF.continuous.comp (continuous_id.prodMk
      (continuous_historySlice (continuous_specialWeightedCurve τ t₀ g)))
  have hsub : (specialPicardOp hτ hF t₀ y₀ g₁ - specialPicardOp hτ hF t₀ y₀ g₂) t =
      Real.exp (-|t - t₀| / τ) • ∫ s in t₀..t,
        (F (s, historySlice τ (specialWeightedCurve τ t₀ g₁) s) -
          F (s, historySlice τ (specialWeightedCurve τ t₀ g₂) s)) := by
    simp only [FunLike.coe_sub, Pi.sub_apply, specialPicardOp,
      BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    rw [← smul_sub, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub ((hFc g₁).intervalIntegrable _ _)
        ((hFc g₂).intervalIntegrable _ _)]
  rw [hsub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hKnn : 0 ≤ K * Real.exp 1 * ‖g₁ - g₂‖ :=
    mul_nonneg (mul_nonneg hF.pos.le (Real.exp_pos _).le) (norm_nonneg _)
  have hint := norm_intervalIntegral_le_exp_abs (μ := 1 / τ) (C := K * Real.exp 1 * ‖g₁ - g₂‖)
    (B := 0) (one_div_pos.mpr hτ) hKnn le_rfl ((hFc g₁).sub (hFc g₂)) t₀ t fun s _ ↦ by
    have hslice_sub :
        historySlice τ (specialWeightedCurve τ t₀ g₁) s -
          historySlice τ (specialWeightedCurve τ t₀ g₂) s =
        historySlice τ (specialWeightedCurve τ t₀ (g₁ - g₂)) s := by
      rw [← specialWeightedCurve_sub, historySlice_sub_of_continuousOn
        (continuous_specialWeightedCurve τ t₀ g₁).continuousOn
        (continuous_specialWeightedCurve τ t₀ g₂).continuousOn]
    calc ‖F (s, historySlice τ (specialWeightedCurve τ t₀ g₁) s) -
            F (s, historySlice τ (specialWeightedCurve τ t₀ g₂) s)‖
        ≤ K * ‖historySlice τ (specialWeightedCurve τ t₀ g₁) s -
            historySlice τ (specialWeightedCurve τ t₀ g₂) s‖ := hF.lip s _ _
      _ = K * ‖historySlice τ (specialWeightedCurve τ t₀ (g₁ - g₂)) s‖ := by rw [hslice_sub]
      _ ≤ K * (Real.exp 1 * Real.exp (|s - t₀| / τ) * ‖g₁ - g₂‖) :=
          mul_le_mul_of_nonneg_left (norm_historySlice_specialWeightedCurve_le hτ t₀ (g₁ - g₂) s)
            hF.pos.le
      _ = K * Real.exp 1 * ‖g₁ - g₂‖ * Real.exp (1 / τ * |s - t₀|) + 0 := by
          rw [one_div_mul_eq_div, add_zero]; ring
  have hdiv_eq : (Real.exp (1 / τ * |t - t₀|) - 1) / (1 / τ) =
      (Real.exp (|t - t₀| / τ) - 1) * τ := by
    rw [one_div_mul_eq_div]
    field_simp [hτ.ne']
  rw [zero_mul, add_zero, hdiv_eq] at hint
  have hle : Real.exp (-|t - t₀| / τ) * (Real.exp (|t - t₀| / τ) - 1) ≤ 1 := by
    rw [mul_sub, mul_one, ← Real.exp_add, show -|t - t₀| / τ + |t - t₀| / τ = 0 by ring,
      Real.exp_zero]
    linarith [(Real.exp_pos (-|t - t₀| / τ)).le]
  calc Real.exp (-|t - t₀| / τ) *
        ‖∫ s in t₀..t, (F (s, historySlice τ (specialWeightedCurve τ t₀ g₁) s) -
          F (s, historySlice τ (specialWeightedCurve τ t₀ g₂) s))‖
      ≤ Real.exp (-|t - t₀| / τ) *
          (K * Real.exp 1 * ‖g₁ - g₂‖ * ((Real.exp (|t - t₀| / τ) - 1) * τ)) :=
        mul_le_mul_of_nonneg_left hint (Real.exp_pos _).le
    _ = (K * τ * Real.exp 1 * ‖g₁ - g₂‖) *
          (Real.exp (-|t - t₀| / τ) * (Real.exp (|t - t₀| / τ) - 1)) := by ring
    _ ≤ (K * τ * Real.exp 1 * ‖g₁ - g₂‖) * 1 :=
        mul_le_mul_of_nonneg_left hle (mul_nonneg hqnn (norm_nonneg _))
    _ = K * τ * Real.exp 1 * ‖g₁ - g₂‖ := mul_one _

section ExistsUniqueSpecial

variable [CompleteSpace E]

/-- Existence and uniqueness of a special solution through any `(t₀, y₀)` in the small-delay
regime `K * τ * Real.exp 1 < 1`. -/
theorem existsUnique_isSpecialSol {τ K A : ℝ} (hτ : 0 < τ) {F : ℝ × H[τ, E] → E}
    (hF : IsBoundedWeaklyNonlinearWith K A F) (hsmall : K * τ * Real.exp 1 < 1)
    (t₀ : ℝ) (y₀ : E) :
    ∃! y : ℝ → E, IsSpecialSol τ F y ∧ y t₀ = y₀ := by
  have hcontr := contractingWith_specialPicardOp hτ hF hsmall t₀ y₀
  let gstar : ℝ →ᵇ E := hcontr.fixedPoint (specialPicardOp hτ hF t₀ y₀)
  let ystar : ℝ → E := specialWeightedCurve τ t₀ gstar
  have hy_int (t : ℝ) : ystar t = y₀ + ∫ s in t₀..t, F (s, historySlice τ ystar s) := by
    have hfp := congrArg (fun g : ℝ →ᵇ E ↦ g t) hcontr.fixedPoint_isFixedPt
    change Real.exp (-|t - t₀| / τ) • (y₀ + ∫ s in t₀..t, F (s, historySlice τ ystar s)) =
      gstar t at hfp
    calc ystar t = Real.exp (|t - t₀| / τ) • gstar t := rfl
      _ = Real.exp (|t - t₀| / τ) • (Real.exp (-|t - t₀| / τ) •
            (y₀ + ∫ s in t₀..t, F (s, historySlice τ ystar s))) := by rw [hfp]
      _ = (Real.exp (|t - t₀| / τ) * Real.exp (-|t - t₀| / τ)) •
            (y₀ + ∫ s in t₀..t, F (s, historySlice τ ystar s)) := smul_smul _ _ _
      _ = y₀ + ∫ s in t₀..t, F (s, historySlice τ ystar s) := by
          rw [← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero, one_smul]
  have hy_cont : Continuous ystar := continuous_specialWeightedCurve τ t₀ gstar
  have hy_spec : IsSpecialSol τ F ystar := by
    rw [isSpecialSol_iff_centered τ F t₀ ystar]
    refine ⟨hτ, ⟨hτ.le, hy_cont, fun t ↦ ?_⟩, ‖gstar‖, norm_nonneg _, fun t ↦ ?_⟩
    · have hFc : Continuous fun s ↦ F (s, historySlice τ ystar s) :=
        hF.continuous.comp (continuous_id.prodMk (continuous_historySlice hy_cont))
      exact ((hFc.integral_hasStrictDerivAt t₀ t).hasDerivAt.const_add y₀).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ hy_int r)
    · calc Real.exp (-|t - t₀| / τ) * ‖ystar t‖
          = Real.exp (-|t - t₀| / τ) * (Real.exp (|t - t₀| / τ) * ‖gstar t‖) := by
            simp only [ystar, specialWeightedCurve, norm_smul,
              Real.norm_of_nonneg (Real.exp_pos _).le]
        _ = (Real.exp (-|t - t₀| / τ) * Real.exp (|t - t₀| / τ)) * ‖gstar t‖ := by ring
        _ = ‖gstar t‖ := by
            rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero, one_mul]
        _ ≤ ‖gstar‖ := gstar.norm_coe_le_norm t
  refine ⟨ystar, ⟨hy_spec, by simpa using hy_int t₀⟩, fun z ⟨hz_spec, hzt₀⟩ ↦ ?_⟩
  rw [isSpecialSol_iff_centered τ F t₀ z] at hz_spec
  obtain ⟨_, ⟨_, hzc, hzderiv⟩, C, hC, hzbd⟩ := hz_spec
  let gz : ℝ →ᵇ E := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t ↦ Real.exp (-|t - t₀| / τ) • z t)
    ((Real.continuous_exp.comp
      (((continuous_abs.comp (continuous_id.sub continuous_const)).neg).div_const τ)).smul hzc) C
    (fun t ↦ by simpa [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] using hzbd t)
  have hzg : specialWeightedCurve τ t₀ gz = z := by
    ext t
    change Real.exp (|t - t₀| / τ) • (Real.exp (-|t - t₀| / τ) • z t) = z t
    rw [smul_smul, ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero, one_smul]
  have hz_int (t : ℝ) : z t = y₀ + ∫ s in t₀..t, F (s, historySlice τ z s) := by
    have hFc : Continuous fun s ↦ F (s, historySlice τ z s) :=
      hF.continuous.comp (continuous_id.prodMk (continuous_historySlice hzc))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hzderiv s) (hFc.intervalIntegrable t₀ t)
    rw [hzt₀] at hftc
    exact eq_add_of_sub_eq' hftc.symm
  have hfpz : IsFixedPt (specialPicardOp hτ hF t₀ y₀) gz := by
    ext t
    change Real.exp (-|t - t₀| / τ) •
        (y₀ + ∫ s in t₀..t, F (s, historySlice τ (specialWeightedCurve τ t₀ gz) s)) =
      Real.exp (-|t - t₀| / τ) • z t
    rw [hzg, ← hz_int t]
  have hgeq : gz = gstar := hcontr.fixedPoint_unique hfpz
  calc z = specialWeightedCurve τ t₀ gz := hzg.symm
    _ = specialWeightedCurve τ t₀ gstar := by rw [hgeq]

/-- In the small-delay regime, `ODE.specialSol τ F t₀ y₀` is a special solution. -/
theorem isSpecialSol_specialSol {τ K A : ℝ} (hτ : 0 < τ) {F : ℝ × H[τ, E] → E}
    (hF : IsBoundedWeaklyNonlinearWith K A F) (hsmall : K * τ * Real.exp 1 < 1)
    (t₀ : ℝ) (y₀ : E) :
    IsSpecialSol τ F (specialSol τ F t₀ y₀) := by
  have hex : ∃ y : ℝ → E, IsSpecialSol τ F y ∧ y t₀ = y₀ :=
    let ⟨y, hy, _⟩ := existsUnique_isSpecialSol hτ hF hsmall t₀ y₀; ⟨y, hy⟩
  rw [specialSol_def, dite_eq_left hex]
  exact hex.choose_spec.1

/-- Any special solution taking value `y₀` at `t₀` equals `ODE.specialSol τ F t₀ y₀`. -/
theorem eq_specialSol_of_isSpecialSol {τ K A : ℝ} (hτ : 0 < τ) {F : ℝ × H[τ, E] → E}
    (hF : IsBoundedWeaklyNonlinearWith K A F) (hsmall : K * τ * Real.exp 1 < 1)
    {t₀ : ℝ} {y₀ : E} {z : ℝ → E} (hz : IsSpecialSol τ F z) (hzt₀ : z t₀ = y₀) :
    z = specialSol τ F t₀ y₀ := by
  obtain ⟨y, _, hyu⟩ := existsUnique_isSpecialSol hτ hF hsmall t₀ y₀
  exact (hyu z ⟨hz, hzt₀⟩).trans (hyu (specialSol τ F t₀ y₀)
    ⟨isSpecialSol_specialSol hτ hF hsmall t₀ y₀, specialSol_init τ F t₀ y₀⟩).symm

/-- Cocycle / groupoid law for `ODE.specialSol`. -/
theorem specialSol_trans {τ K A : ℝ} (hτ : 0 < τ) {F : ℝ × H[τ, E] → E}
    (hF : IsBoundedWeaklyNonlinearWith K A F) (hsmall : K * τ * Real.exp 1 < 1)
    (t₀ t₁ : ℝ) (y₀ : E) :
    specialSol τ F t₁ (specialSol τ F t₀ y₀ t₁) = specialSol τ F t₀ y₀ :=
  (eq_specialSol_of_isSpecialSol hτ hF hsmall (isSpecialSol_specialSol hτ hF hsmall t₀ y₀) rfl).symm

/-- Forward agreement of `ODE.specialSol` with `ODE.nonautRetardedSol` on `[t₀ - τ, ∞)`. -/
theorem specialSol_eqOn_nonautRetardedSol {τ K A : ℝ} (hτ : 0 < τ) {F : ℝ × H[τ, E] → E}
    (hF : IsBoundedWeaklyNonlinearWith K A F) (hsmall : K * τ * Real.exp 1 < 1)
    (t₀ : ℝ) (y₀ : E) :
    EqOn (specialSol τ F t₀ y₀)
      (nonautRetardedSol τ F t₀ (historySlice τ (specialSol τ F t₀ y₀) t₀)) (Ici (t₀ - τ)) :=
  eqOn_nonautRetardedSol_of_isGlobalNonautRetardedSol (hF.isWeaklyNonlinear_Ici t₀)
    ((isSpecialSol_specialSol hτ hF hsmall t₀ y₀).2.1.isGlobalNonautRetardedSol t₀)

/-- Integral equation satisfied by `ODE.specialSol` on all of `ℝ`. -/
theorem specialSol_eq_integral {τ K A : ℝ} (hτ : 0 < τ) {F : ℝ × H[τ, E] → E}
    (hF : IsBoundedWeaklyNonlinearWith K A F) (hsmall : K * τ * Real.exp 1 < 1)
    (t₀ : ℝ) (y₀ : E) (t : ℝ) :
    specialSol τ F t₀ y₀ t =
      y₀ + ∫ s in t₀..t, F (s, historySlice τ (specialSol τ F t₀ y₀) s) := by
  have hy := (isSpecialSol_specialSol hτ hF hsmall t₀ y₀).2.1
  have hFc : Continuous fun s ↦ F (s, historySlice τ (specialSol τ F t₀ y₀) s) :=
    hF.continuous.comp (continuous_id.prodMk (continuous_historySlice hy.2.1))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hy.2.2 s) (hFc.intervalIntegrable t₀ t)
  rw [specialSol_init] at hftc
  exact eq_add_of_sub_eq' hftc.symm

end ExistsUniqueSpecial

end SpecialSolutions

/-! ### 4. Driver's Exponential Distance Bounds and Chicone's Generating ODE -/

section DriverGeneratingODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Driver's backward exponential bound for special solutions**: for `t ≤ t₀` in the small-delay
regime `K * τ * Real.exp 1 < 1`, two special solutions satisfy
`‖specialSol τ F t₀ y₀ t - specialSol τ F t₀ z₀ t‖ ≤
  ‖y₀ - z₀‖ * Real.exp (|smallDelayCharRoot K τ| * (t₀ - t))`. -/
theorem norm_specialSol_sub_le_of_le {τ K A : ℝ} (hτ : 0 < τ) {F : ℝ × H[τ, E] → E}
    (hF : IsBoundedWeaklyNonlinearWith K A F) (hsmall : K * τ * Real.exp 1 < 1)
    {t₀ t : ℝ} (ht : t ≤ t₀) (y₀ z₀ : E) :
    ‖specialSol τ F t₀ y₀ t - specialSol τ F t₀ z₀ t‖ ≤
      ‖y₀ - z₀‖ * Real.exp (|smallDelayCharRoot K τ| * (t₀ - t)) := by
  let y₁ := specialSol τ F t₀ y₀
  let y₂ := specialSol τ F t₀ z₀
  let μ := |smallDelayCharRoot K τ|
  let q := K * τ * Real.exp 1
  have hμ_pos : 0 < μ := abs_pos.mpr (smallDelayCharRoot_neg hF.pos hτ hsmall).ne
  have hμ_eq : K * Real.exp (μ * τ) = μ := (abs_smallDelayCharRoot_eq hF.pos hτ hsmall).symm
  have hq_nn : 0 ≤ q := mul_nonneg (mul_nonneg hF.pos.le hτ.le) (Real.exp_pos _).le
  have hy₁_sp := (isSpecialSol_iff_centered τ F t₀ y₁).mp
    (isSpecialSol_specialSol hτ hF hsmall t₀ y₀)
  have hy₂_sp := (isSpecialSol_iff_centered τ F t₀ y₂).mp
    (isSpecialSol_specialSol hτ hF hsmall t₀ z₀)
  obtain ⟨_, hy₁_all, C₁, hC₁, hbd₁⟩ := hy₁_sp
  obtain ⟨_, hy₂_all, C₂, hC₂, hbd₂⟩ := hy₂_sp
  let B₀ := C₁ + C₂
  have hB₀ : 0 ≤ B₀ := add_nonneg hC₁ hC₂
  have hind : ∀ n : ℕ, ∀ r ≤ t₀,
      ‖y₁ r - y₂ r‖ ≤ ‖y₀ - z₀‖ * Real.exp (μ * (t₀ - r)) +
        (q ^ n * B₀) * Real.exp ((t₀ - r) / τ) := by
    intro n
    induction n with
    | zero =>
      intro r hr
      have habs : |r - t₀| = t₀ - r := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hr)]
      have h1 : ‖y₁ r‖ ≤ C₁ * Real.exp ((t₀ - r) / τ) := by
        have h := mul_le_mul_of_nonneg_right (hbd₁ r) (Real.exp_pos ((t₀ - r) / τ)).le
        rwa [habs, mul_assoc, mul_comm ‖y₁ r‖, ← mul_assoc, ← Real.exp_add,
          show -(t₀ - r) / τ + (t₀ - r) / τ = 0 by ring, Real.exp_zero, one_mul] at h
      have h2 : ‖y₂ r‖ ≤ C₂ * Real.exp ((t₀ - r) / τ) := by
        have h := mul_le_mul_of_nonneg_right (hbd₂ r) (Real.exp_pos ((t₀ - r) / τ)).le
        rwa [habs, mul_assoc, mul_comm ‖y₂ r‖, ← mul_assoc, ← Real.exp_add,
          show -(t₀ - r) / τ + (t₀ - r) / τ = 0 by ring, Real.exp_zero, one_mul] at h
      have hnn : 0 ≤ ‖y₀ - z₀‖ * Real.exp (μ * (t₀ - r)) :=
        mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
      calc ‖y₁ r - y₂ r‖ ≤ ‖y₁ r‖ + ‖y₂ r‖ := norm_sub_le _ _
        _ ≤ C₁ * Real.exp ((t₀ - r) / τ) + C₂ * Real.exp ((t₀ - r) / τ) := add_le_add h1 h2
        _ = (q ^ 0 * B₀) * Real.exp ((t₀ - r) / τ) := by simp [B₀, add_mul]
        _ ≤ ‖y₀ - z₀‖ * Real.exp (μ * (t₀ - r)) + (q ^ 0 * B₀) * Real.exp ((t₀ - r) / τ) :=
            le_add_of_nonneg_left hnn
    | succ n ih =>
      intro r hr
      have hF₁c : Continuous fun s ↦ F (s, historySlice τ y₁ s) :=
        hF.continuous.comp (continuous_id.prodMk (continuous_historySlice hy₁_all.2.1))
      have hF₂c : Continuous fun s ↦ F (s, historySlice τ y₂ s) :=
        hF.continuous.comp (continuous_id.prodMk (continuous_historySlice hy₂_all.2.1))
      have hdiff : y₁ r - y₂ r =
          (y₀ - z₀) - ∫ s in r..t₀, (F (s, historySlice τ y₁ s) - F (s, historySlice τ y₂ s)) := by
        dsimp only [y₁, y₂]
        rw [specialSol_eq_integral hτ hF hsmall t₀ y₀ r,
          specialSol_eq_integral hτ hF hsmall t₀ z₀ r, add_sub_add_comm,
          ← intervalIntegral.integral_sub (hF₁c.intervalIntegrable _ _)
            (hF₂c.intervalIntegrable _ _),
          intervalIntegral.integral_symm r t₀]
        abel
      have hBn : 0 ≤ q ^ n * B₀ := mul_nonneg (pow_nonneg hq_nn n) hB₀
      let R (s : ℝ) : ℝ :=
        (‖y₀ - z₀‖ * μ) * Real.exp (μ * (t₀ - s)) +
          (K * Real.exp 1 * (q ^ n * B₀)) * Real.exp ((t₀ - s) / τ)
      have hR_cont : Continuous R := by fun_prop
      have hslice_bd : ∀ s ∈ Icc r t₀,
          ‖F (s, historySlice τ y₁ s) - F (s, historySlice τ y₂ s)‖ ≤ R s := by
        intro s hs
        have hsl : ‖historySlice τ y₁ s - historySlice τ y₂ s‖ ≤
            (‖y₀ - z₀‖ * Real.exp (μ * τ)) * Real.exp (μ * (t₀ - s)) +
              (Real.exp 1 * (q ^ n * B₀)) * Real.exp ((t₀ - s) / τ) := by
          rw [← historySlice_sub_of_continuousOn hy₁_all.2.1.continuousOn hy₂_all.2.1.continuousOn]
          refine norm_historySlice_le_of_continuousOn (by positivity)
            (hy₁_all.2.1.sub hy₂_all.2.1).continuousOn fun w hw ↦ ?_
          have hwt₀ : w ≤ t₀ := hw.2.trans hs.2
          have hw_sub : t₀ - w ≤ (t₀ - s) + τ := by linarith [hw.1]
          have hexp1 : Real.exp (μ * (t₀ - w)) ≤ Real.exp (μ * τ) * Real.exp (μ * (t₀ - s)) := by
            rw [← Real.exp_add]
            exact Real.exp_le_exp.mpr (by nlinarith)
          have hexp2 : Real.exp ((t₀ - w) / τ) ≤ Real.exp 1 * Real.exp ((t₀ - s) / τ) := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            calc (t₀ - w) / τ ≤ ((t₀ - s) + τ) / τ := div_le_div_of_nonneg_right hw_sub hτ.le
              _ = 1 + (t₀ - s) / τ := by field_simp [hτ.ne']; ring
          refine (ih w hwt₀).trans ?_
          have ht1 : ‖y₀ - z₀‖ * Real.exp (μ * (t₀ - w)) ≤
              (‖y₀ - z₀‖ * Real.exp (μ * τ)) * Real.exp (μ * (t₀ - s)) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hexp1 (norm_nonneg _)
          have ht2 : (q ^ n * B₀) * Real.exp ((t₀ - w) / τ) ≤
              (Real.exp 1 * (q ^ n * B₀)) * Real.exp ((t₀ - s) / τ) := by
            calc (q ^ n * B₀) * Real.exp ((t₀ - w) / τ)
                ≤ (q ^ n * B₀) * (Real.exp 1 * Real.exp ((t₀ - s) / τ)) :=
                  mul_le_mul_of_nonneg_left hexp2 hBn
              _ = (Real.exp 1 * (q ^ n * B₀)) * Real.exp ((t₀ - s) / τ) := by ring
          exact add_le_add ht1 ht2
        calc ‖F (s, historySlice τ y₁ s) - F (s, historySlice τ y₂ s)‖
            ≤ K * ‖historySlice τ y₁ s - historySlice τ y₂ s‖ := hF.lip s _ _
          _ ≤ K * ((‖y₀ - z₀‖ * Real.exp (μ * τ)) * Real.exp (μ * (t₀ - s)) +
                (Real.exp 1 * (q ^ n * B₀)) * Real.exp ((t₀ - s) / τ)) :=
              mul_le_mul_of_nonneg_left hsl hF.pos.le
          _ = R s := by
              dsimp [R]
              rw [mul_add, show K * ((‖y₀ - z₀‖ * Real.exp (μ * τ)) * Real.exp (μ * (t₀ - s))) =
                (‖y₀ - z₀‖ * (K * Real.exp (μ * τ))) * Real.exp (μ * (t₀ - s)) by ring, hμ_eq]
              ring
      let P (s : ℝ) : ℝ :=
        -(‖y₀ - z₀‖ * Real.exp (μ * (t₀ - s)) + (q ^ (n + 1) * B₀) * Real.exp ((t₀ - s) / τ))
      have hP_deriv : ∀ s ∈ uIcc r t₀, HasDerivAt P (R s) s := fun s _ ↦ by
        have hd1 : HasDerivAt (fun x ↦ μ * (t₀ - x)) (-μ) s := by
          simpa using ((hasDerivAt_const s t₀).sub (hasDerivAt_id' s)).const_mul μ
        have hd2 : HasDerivAt (fun x ↦ (t₀ - x) / τ) (-(1 / τ)) s := by
          simpa [div_eq_mul_inv] using
            ((hasDerivAt_const s t₀).sub (hasDerivAt_id' s)).div_const τ
        refine (((hd1.exp.const_mul ‖y₀ - z₀‖).add
          (hd2.exp.const_mul (q ^ (n + 1) * B₀))).neg).congr_deriv ?_
        dsimp [R, q]
        rw [pow_succ]
        field_simp [hτ.ne']
        ring
      have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hP_deriv
        (hR_cont.intervalIntegrable r t₀)
      have hint_le : ‖∫ s in r..t₀, (F (s, historySlice τ y₁ s) - F (s, historySlice τ y₂ s))‖ ≤
          ∫ s in r..t₀, R s :=
        (intervalIntegral.norm_integral_le_integral_norm hr).trans
          (intervalIntegral.integral_mono_on hr
            ((hF₁c.sub hF₂c).norm.intervalIntegrable _ _) (hR_cont.intervalIntegrable _ _)
            fun s hs ↦ hslice_bd s hs)
      rw [hint_eq] at hint_le
      have hBsucc : 0 ≤ q ^ (n + 1) * B₀ := mul_nonneg (pow_nonneg hq_nn (n + 1)) hB₀
      calc ‖y₁ r - y₂ r‖
          ≤ ‖y₀ - z₀‖ +
              ‖∫ s in r..t₀, (F (s, historySlice τ y₁ s) - F (s, historySlice τ y₂ s))‖ := by
            rw [hdiff]; exact norm_sub_le _ _
        _ ≤ ‖y₀ - z₀‖ + (P t₀ - P r) := add_le_add le_rfl hint_le
        _ = ‖y₀ - z₀‖ * Real.exp (μ * (t₀ - r)) +
              (q ^ (n + 1) * B₀) * Real.exp ((t₀ - r) / τ) - (q ^ (n + 1) * B₀) := by
            simp only [P, sub_self, mul_zero, zero_div, Real.exp_zero, mul_one]
            ring
        _ ≤ ‖y₀ - z₀‖ * Real.exp (μ * (t₀ - r)) +
              (q ^ (n + 1) * B₀) * Real.exp ((t₀ - r) / τ) := sub_le_self _ hBsucc
  have htend : Tendsto
      (fun n : ℕ ↦ ‖y₀ - z₀‖ * Real.exp (μ * (t₀ - t)) +
        (q ^ n * B₀) * Real.exp ((t₀ - t) / τ))
      atTop (𝓝 (‖y₀ - z₀‖ * Real.exp (μ * (t₀ - t)) + (0 * B₀) * Real.exp ((t₀ - t) / τ))) :=
    tendsto_const_nhds.add
      (((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hsmall).mul_const B₀).mul_const _)
  simpa using ge_of_tendsto' htend (fun n ↦ hind n t ht)

/-- **Forward lower bound for special solutions**: for `t₀ ≤ t` in the small-delay regime
`K * τ * Real.exp 1 < 1`, special solutions separate at least as fast as
`‖y₀ - z₀‖ * Real.exp (-|smallDelayCharRoot K τ| * (t - t₀))`. -/
theorem exp_neg_mul_norm_sub_le_specialSol {τ K A : ℝ} (hτ : 0 < τ) {F : ℝ × H[τ, E] → E}
    (hF : IsBoundedWeaklyNonlinearWith K A F) (hsmall : K * τ * Real.exp 1 < 1)
    {t₀ t : ℝ} (ht : t₀ ≤ t) (y₀ z₀ : E) :
    ‖y₀ - z₀‖ * Real.exp (-|smallDelayCharRoot K τ| * (t - t₀)) ≤
      ‖specialSol τ F t₀ y₀ t - specialSol τ F t₀ z₀ t‖ := by
  have hback := norm_specialSol_sub_le_of_le hτ hF hsmall ht
    (specialSol τ F t₀ y₀ t) (specialSol τ F t₀ z₀ t)
  rw [specialSol_trans hτ hF hsmall t₀ t y₀, specialSol_trans hτ hF hsmall t₀ t z₀,
    specialSol_init, specialSol_init] at hback
  have hm := mul_le_mul_of_nonneg_right hback
    (Real.exp_pos (-|smallDelayCharRoot K τ| * (t - t₀))).le
  rwa [mul_assoc, ← Real.exp_add,
    show |smallDelayCharRoot K τ| * (t - t₀) + -|smallDelayCharRoot K τ| * (t - t₀) = 0 by ring,
    Real.exp_zero, mul_one] at hm

/-- **History-slice Lipschitz bound for special solutions**: for `t ≤ t₀` in the small-delay
regime, the history slice at `t` satisfies
`‖historySlice τ (specialSol τ F t₀ y₀) t - historySlice τ (specialSol τ F t₀ z₀) t‖ ≤
  ‖y₀ - z₀‖ * Real.exp (|smallDelayCharRoot K τ| * (t₀ - t + τ))`. -/
theorem norm_historySlice_specialSol_sub_le {τ K A : ℝ} (hτ : 0 < τ) {F : ℝ × H[τ, E] → E}
    (hF : IsBoundedWeaklyNonlinearWith K A F) (hsmall : K * τ * Real.exp 1 < 1)
    {t₀ t : ℝ} (ht : t ≤ t₀) (y₀ z₀ : E) :
    ‖historySlice τ (specialSol τ F t₀ y₀) t - historySlice τ (specialSol τ F t₀ z₀) t‖ ≤
      ‖y₀ - z₀‖ * Real.exp (|smallDelayCharRoot K τ| * (t₀ - t + τ)) := by
  have hy₁c := (isSpecialSol_specialSol hτ hF hsmall t₀ y₀).2.1.2.1
  have hy₂c := (isSpecialSol_specialSol hτ hF hsmall t₀ z₀).2.1.2.1
  rw [← historySlice_sub_of_continuousOn hy₁c.continuousOn hy₂c.continuousOn]
  have hμ_nn : 0 ≤ |smallDelayCharRoot K τ| := abs_nonneg _
  refine norm_historySlice_le_of_continuousOn
    (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (hy₁c.sub hy₂c).continuousOn fun s hs ↦ ?_
  refine (norm_specialSol_sub_le_of_le hτ hF hsmall (hs.2.trans ht) y₀ z₀).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left (by linarith [hs.1]) hμ_nn

/-- **Driver's forward exponential bound for special solutions**: for `t₀ ≤ t` in the small-delay
regime `K * τ * Real.exp 1 < 1`, two special solutions satisfy
`‖specialSol τ F t₀ y₀ t - specialSol τ F t₀ z₀ t‖ ≤
  ‖y₀ - z₀‖ * Real.exp (|smallDelayCharRoot K τ| * τ + K * (t - t₀))`. -/
theorem norm_specialSol_sub_le_of_ge {τ K A : ℝ} (hτ : 0 < τ) {F : ℝ × H[τ, E] → E}
    (hF : IsBoundedWeaklyNonlinearWith K A F) (hsmall : K * τ * Real.exp 1 < 1)
    {t₀ t : ℝ} (ht : t₀ ≤ t) (y₀ z₀ : E) :
    ‖specialSol τ F t₀ y₀ t - specialSol τ F t₀ z₀ t‖ ≤
      ‖y₀ - z₀‖ * Real.exp (|smallDelayCharRoot K τ| * τ + K * (t - t₀)) := by
  let y₁ := specialSol τ F t₀ y₀
  let y₂ := specialSol τ F t₀ z₀
  have hy₁ := (isSpecialSol_specialSol hτ hF hsmall t₀ y₀).2.1
  have hy₂ := (isSpecialSol_specialSol hτ hF hsmall t₀ z₀).2.1
  have hsol₁ := isGlobalNonautRetardedSol_iff_forall_Icc.mp (hy₁.isGlobalNonautRetardedSol t₀) t ht
  have hsol₂ := isGlobalNonautRetardedSol_iff_forall_Icc.mp (hy₂.isGlobalNonautRetardedSol t₀) t ht
  have hFc₁ : ContinuousOn (fun s ↦ F (s, historySlice τ y₁ s)) (Icc t₀ t) :=
    (hF.continuous.comp (continuous_id.prodMk (continuous_historySlice hy₁.2.1))).continuousOn
  have hFc₂ : ContinuousOn (fun s ↦ F (s, historySlice τ y₂ s)) (Icc t₀ t) :=
    (hF.continuous.comp (continuous_id.prodMk (continuous_historySlice hy₂.2.1))).continuousOn
  have hbd := norm_sub_le_of_perturbed_isNonautRetardedSolOn hsol₁ hsol₂ hFc₁ hFc₂
    hF.pos.le le_rfl (fun s _ ↦ hF.lip s _ _) (fun _ _ ↦ by simp) ⟨ht, le_rfl⟩
  have hsl₀ : ‖historySlice τ y₁ t₀ - historySlice τ y₂ t₀‖ ≤
      ‖y₀ - z₀‖ * Real.exp (|smallDelayCharRoot K τ| * τ) := by
    simpa using norm_historySlice_specialSol_sub_le hτ hF hsmall le_rfl y₀ z₀
  calc ‖y₁ t - y₂ t‖
      ≤ ‖historySlice τ y₁ t₀ - historySlice τ y₂ t₀‖ * Real.exp (K * (t - t₀)) := by
        simpa using hbd
    _ ≤ (‖y₀ - z₀‖ * Real.exp (|smallDelayCharRoot K τ| * τ)) * Real.exp (K * (t - t₀)) :=
        mul_le_mul_of_nonneg_right hsl₀ (Real.exp_pos _).le
    _ = ‖y₀ - z₀‖ * Real.exp (|smallDelayCharRoot K τ| * τ + K * (t - t₀)) := by
        rw [mul_assoc, ← Real.exp_add]

/-- **Chicone's generating ODE vector field**: `specialODEField τ F t x =
F (t, [specialSol τ F t x]_t)`. -/
noncomputable def specialODEField (τ : ℝ) (F : ℝ × H[τ, E] → E) (t : ℝ) (x : E) : E :=
  F (t, historySlice τ (specialSol τ F t x) t)

omit [CompleteSpace E] in
/-- Definitional unfolding of `ODE.specialODEField`. -/
theorem specialODEField_def (τ : ℝ) (F : ℝ × H[τ, E] → E) (t : ℝ) (x : E) :
    specialODEField τ F t x = F (t, historySlice τ (specialSol τ F t x) t) := by rfl

/-- Global spatial Lipschitz bound `|smallDelayCharRoot K τ|` for `ODE.specialODEField`. -/
theorem norm_specialODEField_sub_le {τ K A : ℝ} (hτ : 0 < τ) {F : ℝ × H[τ, E] → E}
    (hF : IsBoundedWeaklyNonlinearWith K A F) (hsmall : K * τ * Real.exp 1 < 1)
    (t : ℝ) (x y : E) :
    ‖specialODEField τ F t x - specialODEField τ F t y‖ ≤
      |smallDelayCharRoot K τ| * ‖x - y‖ := by
  have hsl : ‖historySlice τ (specialSol τ F t x) t - historySlice τ (specialSol τ F t y) t‖ ≤
      ‖x - y‖ * Real.exp (|smallDelayCharRoot K τ| * τ) := by
    simpa using norm_historySlice_specialSol_sub_le hτ hF hsmall le_rfl x y
  calc ‖specialODEField τ F t x - specialODEField τ F t y‖
      ≤ K * ‖historySlice τ (specialSol τ F t x) t - historySlice τ (specialSol τ F t y) t‖ :=
        hF.lip t _ _
    _ ≤ K * (‖x - y‖ * Real.exp (|smallDelayCharRoot K τ| * τ)) :=
        mul_le_mul_of_nonneg_left hsl hF.pos.le
    _ = (K * Real.exp (|smallDelayCharRoot K τ| * τ)) * ‖x - y‖ := by ring
    _ = |smallDelayCharRoot K τ| * ‖x - y‖ := by
        rw [← abs_smallDelayCharRoot_eq hF.pos hτ hsmall]

/-- Joint continuity of `(t, x) ↦ ODE.specialODEField τ F t x` on `ℝ × E`. -/
theorem continuous_uncurry_specialODEField {τ K A : ℝ} (hτ : 0 < τ) {F : ℝ × H[τ, E] → E}
    (hF : IsBoundedWeaklyNonlinearWith K A F) (hsmall : K * τ * Real.exp 1 < 1) :
    Continuous (uncurry (specialODEField τ F)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, x₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  let y₀ := specialSol τ F t₀ x₀
  have hy₀_c : Continuous y₀ := (isSpecialSol_specialSol hτ hF hsmall t₀ x₀).2.1.2.1
  have hFy_c : Continuous fun s ↦ F (s, historySlice τ y₀ s) :=
    hF.continuous.comp (continuous_id.prodMk (continuous_historySlice hy₀_c))
  have hFy_at : ContinuousAt (fun s ↦ F (s, historySlice τ y₀ s)) t₀ := hFy_c.continuousAt
  have hy₀_at : ContinuousAt y₀ t₀ := hy₀_c.continuousAt
  let μ := |smallDelayCharRoot K τ|
  have hμ_pos : 0 < μ := abs_pos.mpr (smallDelayCharRoot_neg hF.pos hτ hsmall).ne
  obtain ⟨δ₁, hδ₁, hd₁⟩ := Metric.continuousAt_iff.mp hFy_at (ε / 3) (by linarith)
  obtain ⟨δ₂, hδ₂, hd₂⟩ := Metric.continuousAt_iff.mp hy₀_at (ε / (3 * μ))
    (div_pos (by linarith) (by positivity))
  refine ⟨min δ₁ (min δ₂ (ε / (3 * μ))),
    lt_min hδ₁ (lt_min hδ₂ (div_pos (by linarith) (by positivity))), ?_⟩
  rintro ⟨t, x⟩ hdist
  have ht_lt₁ : dist t t₀ < δ₁ :=
    (le_max_left _ _).trans_lt (lt_of_lt_of_le hdist (min_le_left _ _))
  have ht_lt₂ : dist t t₀ < δ₂ :=
    (le_max_left _ _).trans_lt
      (lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_left _ _)))
  have hx_lt : dist x x₀ < ε / (3 * μ) :=
    (le_max_right _ _).trans_lt
      (lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_right _ _)))
  have htrans : specialODEField τ F t (y₀ t) = F (t, historySlice τ y₀ t) := by
    simp only [specialODEField_def, y₀, specialSol_trans hτ hF hsmall t₀ t x₀]
  have h1 : ‖specialODEField τ F t x - specialODEField τ F t (y₀ t)‖ ≤
      μ * (‖x - x₀‖ + ‖x₀ - y₀ t‖) := by
    refine (norm_specialODEField_sub_le hτ hF hsmall t x (y₀ t)).trans
      (mul_le_mul_of_nonneg_left ?_ hμ_pos.le)
    simpa [sub_add_sub_cancel] using norm_add_le (x - x₀) (x₀ - y₀ t)
  have hx_bd : ‖x - x₀‖ < ε / (3 * μ) := by rwa [← dist_eq_norm]
  have hy_bd : ‖x₀ - y₀ t‖ < ε / (3 * μ) := by
    rw [← dist_eq_norm, dist_comm, ← specialSol_init τ F t₀ x₀]
    exact hd₂ ht_lt₂
  have h1_lt : ‖specialODEField τ F t x - F (t, historySlice τ y₀ t)‖ < 2 * ε / 3 := by
    rw [← htrans]
    calc ‖specialODEField τ F t x - specialODEField τ F t (y₀ t)‖
        ≤ μ * (‖x - x₀‖ + ‖x₀ - y₀ t‖) := h1
      _ < μ * (ε / (3 * μ) + ε / (3 * μ)) :=
          mul_lt_mul_of_pos_left (add_lt_add hx_bd hy_bd) hμ_pos
      _ = 2 * ε / 3 := by field_simp [hμ_pos.ne']; ring
  have h2_lt : ‖F (t, historySlice τ y₀ t) - specialODEField τ F t₀ x₀‖ < ε / 3 := by
    simpa [specialODEField_def, y₀, dist_eq_norm] using hd₁ ht_lt₁
  rw [uncurry_apply_pair, uncurry_apply_pair, dist_eq_norm]
  calc ‖specialODEField τ F t x - specialODEField τ F t₀ x₀‖
      ≤ ‖specialODEField τ F t x - F (t, historySlice τ y₀ t)‖ +
          ‖F (t, historySlice τ y₀ t) - specialODEField τ F t₀ x₀‖ := by
        simpa [sub_add_sub_cancel] using
          norm_add_le (specialODEField τ F t x - F (t, historySlice τ y₀ t))
            (F (t, historySlice τ y₀ t) - specialODEField τ F t₀ x₀)
    _ < 2 * ε / 3 + ε / 3 := add_lt_add h1_lt h2_lt
    _ = ε := by ring

/-- Every special solution solves the generating ODE `z'(t) = specialODEField τ F t (z t)`. -/
theorem hasDerivAt_specialSol_specialODEField {τ K A : ℝ} (hτ : 0 < τ) {F : ℝ × H[τ, E] → E}
    (hF : IsBoundedWeaklyNonlinearWith K A F) (hsmall : K * τ * Real.exp 1 < 1)
    (t₀ : ℝ) (y₀ : E) (t : ℝ) :
    HasDerivAt (specialSol τ F t₀ y₀) (specialODEField τ F t (specialSol τ F t₀ y₀ t)) t := by
  have hd := (isSpecialSol_specialSol hτ hF hsmall t₀ y₀).2.1.2.2 t
  rwa [specialODEField_def, specialSol_trans hτ hF hsmall t₀ t y₀]

/-- **Chicone's generating ODE theorem**: in the small-delay regime `K * τ * Real.exp 1 < 1`,
`ODE.specialSol τ F t₀ y₀` coincides everywhere on `ℝ` with the unique global solution
`ODE.nonautFlowGlobal (ODE.specialODEField τ F) t₀ y₀` of
`z'(t) = F (t, [specialSol τ F t (z t)]_t)` with `z(t₀) = y₀`. -/
theorem specialSol_eq_nonautFlowGlobal {τ K A : ℝ} (hτ : 0 < τ) {F : ℝ × H[τ, E] → E}
    (hF : IsBoundedWeaklyNonlinearWith K A F) (hsmall : K * τ * Real.exp 1 < 1)
    (t₀ : ℝ) (y₀ : E) (t : ℝ) :
    specialSol τ F t₀ y₀ t = nonautFlowGlobal (specialODEField τ F) t₀ y₀ t :=
  eq_nonautFlowGlobal_of_hasDerivAt (continuous_uncurry_specialODEField hτ hF hsmall)
    (norm_specialODEField_sub_le hτ hF hsmall) (specialSol_init τ F t₀ y₀)
    (hasDerivAt_specialSol_specialODEField hτ hF hsmall t₀ y₀) t

end DriverGeneratingODE

/-! ### 5. Exact Linear Pure-Delay and Harmonic Non-Uniqueness Witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pure-delay linear retarded vector field `F(t, u) = K₀ • u(-τ)` (`0 ≤ τ`). -/
def linearPureDelayField {τ : ℝ} (hτ : 0 ≤ τ) (K₀ : ℝ) (p : ℝ × H[τ, E]) : E :=
  K₀ • p.2 ⟨-τ, le_rfl, neg_nonpos.mpr hτ⟩

/-- Definitional unfolding of `ODE.linearPureDelayField`. -/
theorem linearPureDelayField_def {τ : ℝ} (hτ : 0 ≤ τ) (K₀ : ℝ) :
    linearPureDelayField (E := E) hτ K₀ = fun p ↦ K₀ • p.2 ⟨-τ, le_rfl, neg_nonpos.mpr hτ⟩ := by
  rfl

/-- For any `K₀` and any `K ≥ |K₀|` with `0 < K`, `ODE.linearPureDelayField` satisfies
`ODE.IsBoundedWeaklyNonlinearWith K 0`. -/
theorem isBoundedWeaklyNonlinearWith_linearPureDelay {τ K₀ K : ℝ} (hτ : 0 ≤ τ)
    (hK : 0 < K) (hle : |K₀| ≤ K) :
    IsBoundedWeaklyNonlinearWith K 0 (linearPureDelayField (E := E) hτ K₀) := by
  let pt : Icc (-τ) 0 := ⟨-τ, le_rfl, neg_nonpos.mpr hτ⟩
  refine ⟨hK, le_rfl,
    continuous_const.smul ((ContinuousMap.evalCLM (R := ℝ) pt).continuous.comp continuous_snd),
    fun _ ↦ by simp [linearPureDelayField], fun _ u v ↦ ?_⟩
  simp only [linearPureDelayField, ← smul_sub, norm_smul, Real.norm_eq_abs]
  calc |K₀| * ‖u pt - v pt‖
      ≤ |K₀| * ‖u - v‖ := mul_le_mul_of_nonneg_left ((u - v).norm_coe_le_norm pt) (abs_nonneg K₀)
    _ ≤ K * ‖u - v‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)

/-- **Exact witness 1 (`W_0` branch)**: when `0 < τ` and `|K₀| * τ * Real.exp 1 < 1`, the unique
special solution of `y'(t) = K₀ • y(t - τ)` through `(t₀, y₀)` on any Banach space `E` is
`t ↦ Real.exp ((Real.lambertW (K₀ * τ) / τ) * (t - t₀)) • y₀`. -/
theorem specialSol_linearPureDelay [CompleteSpace E] {τ K₀ : ℝ} (hτ : 0 < τ)
    (hsmall : |K₀| * τ * Real.exp 1 < 1) (t₀ : ℝ) (y₀ : E) (t : ℝ) :
    specialSol τ (linearPureDelayField hτ.le K₀) t₀ y₀ t =
      Real.exp ((Real.lambertW (K₀ * τ) / τ) * (t - t₀)) • y₀ := by
  let K : ℝ := max |K₀| (1 / (2 * τ * Real.exp 1))
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hK_small : K * τ * Real.exp 1 < 1 := by
    rcases max_choice |K₀| (1 / (2 * τ * Real.exp 1)) with hmax | hmax
    · dsimp only [K]; rw [hmax]; exact hsmall
    · dsimp only [K]; rw [hmax]
      have : 1 / (2 * τ * Real.exp 1) * τ * Real.exp 1 = (1 : ℝ) / 2 := by
        field_simp [hτ.ne', (Real.exp_pos 1).ne']
      linarith
  have hF := isBoundedWeaklyNonlinearWith_linearPureDelay (E := E) hτ.le hK_pos (le_max_left _ _)
  let w : ℝ := Real.lambertW (K₀ * τ)
  let lam : ℝ := w / τ
  have hlt_exp : |K₀ * τ| < Real.exp (-1) := by
    rw [abs_mul, abs_of_pos hτ, Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos 1)]
    exact hsmall
  have hc_lo : -Real.exp (-1) < K₀ * τ := (abs_lt.mp hlt_exp).1
  have hw_eq : w * Real.exp w = K₀ * τ := Real.lambertW_mul_exp hc_lo.le
  have hw_abs : |w| ≤ 1 := by
    rw [abs_le]
    refine ⟨(Real.lambertW_neg_one_lt hc_lo).le, ?_⟩
    by_cases hw0 : w ≤ 0
    · linarith
    · push Not at hw0
      have hexp1 : 1 ≤ Real.exp w := Real.one_le_exp hw0.le
      have hle_x : w ≤ K₀ * τ := by
        calc w = w * 1 := (mul_one w).symm
          _ ≤ w * Real.exp w := mul_le_mul_of_nonneg_left hexp1 hw0.le
          _ = K₀ * τ := hw_eq
      have he1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      linarith [(abs_lt.mp hlt_exp).2]
  let y (s : ℝ) : E := Real.exp (lam * (s - t₀)) • y₀
  have hy_cont : Continuous y := by
    dsimp [y]; fun_prop
  have hlam_eq : lam = K₀ * Real.exp (-lam * τ) := by
    have hτ0 : τ ≠ 0 := hτ.ne'
    have hm : lam * Real.exp w = K₀ := by
      dsimp [lam]; field_simp; linarith [hw_eq]
    calc lam = (lam * Real.exp w) * Real.exp (-w) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ = K₀ * Real.exp (-lam * τ) := by
          rw [hm]; dsimp [lam]; rw [neg_mul, div_mul_cancel₀ _ hτ0]
  have hy_spec : IsSpecialSol τ (linearPureDelayField hτ.le K₀) y := by
    rw [isSpecialSol_iff_centered τ _ t₀ y]
    refine ⟨hτ, ⟨hτ.le, hy_cont, fun s ↦ ?_⟩, ‖y₀‖, norm_nonneg y₀, fun s ↦ ?_⟩
    · have hd1 : HasDerivAt (fun r ↦ lam * (r - t₀)) lam s := by
        simpa using ((hasDerivAt_id' s).sub_const t₀).const_mul lam
      have hd := (hd1.exp).smul_const y₀
      refine hd.congr_deriv ?_
      dsimp only [linearPureDelayField]
      rw [historySlice_apply_of_continuous hy_cont]
      dsimp only [y]
      calc (Real.exp (lam * (s - t₀)) * lam) • y₀
          = (K₀ * (Real.exp (lam * (s - t₀)) * Real.exp (-lam * τ))) • y₀ := by
            congr 1; nth_rw 2 [hlam_eq]; ring
        _ = (K₀ * Real.exp (lam * (s + -τ - t₀))) • y₀ := by
            rw [← Real.exp_add]; congr 3; ring
        _ = K₀ • (Real.exp (lam * (s + -τ - t₀)) • y₀) := (smul_smul _ _ _).symm
    · dsimp [y]
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
      have hexp_le : Real.exp (-|s - t₀| / τ + lam * (s - t₀)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have h1 : lam * (s - t₀) ≤ |lam| * |s - t₀| :=
          (le_abs_self _).trans_eq (abs_mul _ _)
        have h2 : |lam| ≤ 1 / τ := by
          dsimp [lam]; rw [abs_div, abs_of_pos hτ]
          exact div_le_div_of_nonneg_right hw_abs hτ.le
        have h3 : |lam| * |s - t₀| ≤ |s - t₀| / τ := by
          calc |lam| * |s - t₀| ≤ (1 / τ) * |s - t₀| :=
                mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
            _ = |s - t₀| / τ := one_div_mul_eq_div _ _
        have hneg : -|s - t₀| / τ = -(|s - t₀| / τ) := neg_div _ _
        linarith
      exact (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg y₀)).trans_eq (one_mul _)
  exact congrFun (eq_specialSol_of_isSpecialSol hτ hF hK_small hy_spec
    (by simp [y])).symm t

/-- **Exact witness 2 (`W_{-1}` branch)**: when `0 < τ`, `K₀ < 0`, and `|K₀| * τ * Real.exp 1 < 1`,
the secondary root `lam₂ = Real.lambertWNeg (K₀ * τ) / τ` yields a second all-time solution
`t ↦ Real.exp (lam₂ * (t - t₀)) • y₀` through `(t₀, y₀)` on `ℝ`. -/
theorem isAllTimeNonautRetardedSol_lambertWNeg_linearPureDelay {τ K₀ : ℝ} (hτ : 0 < τ)
    (hK₀ : K₀ < 0) (hsmall : |K₀| * τ * Real.exp 1 < 1) (t₀ : ℝ) (y₀ : E) :
    IsAllTimeNonautRetardedSol τ (linearPureDelayField hτ.le K₀)
      (fun t ↦ Real.exp ((Real.lambertWNeg (K₀ * τ) / τ) * (t - t₀)) • y₀) := by
  let w₂ : ℝ := Real.lambertWNeg (K₀ * τ)
  let lam₂ : ℝ := w₂ / τ
  have hc1 : -Real.exp (-1) < K₀ * τ := by
    have h1 : (-K₀) * τ < Real.exp (-1) := by
      rw [abs_of_neg hK₀] at hsmall
      rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos 1)]
      exact hsmall
    linarith
  have hc2 : K₀ * τ < 0 := mul_neg_of_neg_of_pos hK₀ hτ
  have hw₂_eq : w₂ * Real.exp w₂ = K₀ * τ := Real.lambertWNeg_mul_exp hc1.le hc2
  have hlam₂_eq : lam₂ = K₀ * Real.exp (-lam₂ * τ) := by
    have hτ0 : τ ≠ 0 := hτ.ne'
    have hm : lam₂ * Real.exp w₂ = K₀ := by
      dsimp [lam₂]; field_simp; linarith [hw₂_eq]
    calc lam₂ = (lam₂ * Real.exp w₂) * Real.exp (-w₂) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ = K₀ * Real.exp (-lam₂ * τ) := by
          rw [hm]; dsimp [lam₂]; rw [neg_mul, div_mul_cancel₀ _ hτ0]
  let y₂ (s : ℝ) : E := Real.exp (lam₂ * (s - t₀)) • y₀
  have hy₂_c : Continuous y₂ := by dsimp [y₂]; fun_prop
  refine ⟨hτ.le, hy₂_c, fun s ↦ ?_⟩
  have hd1 : HasDerivAt (fun r ↦ lam₂ * (r - t₀)) lam₂ s := by
    simpa using ((hasDerivAt_id' s).sub_const t₀).const_mul lam₂
  refine ((hd1.exp).smul_const y₀).congr_deriv ?_
  change _ = linearPureDelayField hτ.le K₀ (s, historySlice τ y₂ s)
  dsimp only [linearPureDelayField]
  rw [historySlice_apply_of_continuous hy₂_c]
  dsimp only [y₂]
  calc (Real.exp (lam₂ * (s - t₀)) * lam₂) • y₀
      = (K₀ * (Real.exp (lam₂ * (s - t₀)) * Real.exp (-lam₂ * τ))) • y₀ := by
        congr 1; nth_rw 2 [hlam₂_eq]; ring
    _ = (K₀ * Real.exp (lam₂ * (s + -τ - t₀))) • y₀ := by
        rw [← Real.exp_add]; congr 3; ring
    _ = K₀ • (Real.exp (lam₂ * (s + -τ - t₀)) • y₀) := (smul_smul _ _ _).symm

/-- The secondary `W_{-1}` all-time solution violates the sub-`exp (|t| / τ)` growth condition
whenever `y₀ ≠ 0`, confirming sharpness of the growth condition in `ODE.IsSpecialSol`. -/
theorem not_isSpecialSol_lambertWNeg_linearPureDelay {τ K₀ : ℝ} (hτ : 0 < τ)
    (hK₀ : K₀ < 0) (hsmall : |K₀| * τ * Real.exp 1 < 1) (t₀ : ℝ) {y₀ : E} (hy₀ : y₀ ≠ 0) :
    ¬ IsSpecialSol τ (linearPureDelayField hτ.le K₀)
      (fun t ↦ Real.exp ((Real.lambertWNeg (K₀ * τ) / τ) * (t - t₀)) • y₀) := by
  intro hspec
  rw [isSpecialSol_iff_centered τ _ t₀] at hspec
  obtain ⟨_, _, C, hC, hbd⟩ := hspec
  have hc1 : -Real.exp (-1) < K₀ * τ := by
    have h1 : (-K₀) * τ < Real.exp (-1) := by
      rw [abs_of_neg hK₀] at hsmall
      rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos 1)]
      exact hsmall
    linarith
  have hc2 : K₀ * τ < 0 := mul_neg_of_neg_of_pos hK₀ hτ
  let w₂ : ℝ := Real.lambertWNeg (K₀ * τ)
  have hw₂_lt : w₂ < -1 := Real.lambertWNeg_lt_neg_one hc1 hc2
  let δ : ℝ := (-1 - w₂) / τ
  have hδ : 0 < δ := div_pos (by linarith) hτ
  have hy₀_pos : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀
  let R : ℝ := max 1 ((Real.log ((C + 1) / ‖y₀‖) + 1) / δ)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ht := hbd (t₀ - R)
  have habs : |(t₀ - R) - t₀| = R := by
    rw [show (t₀ - R) - t₀ = -R by ring, abs_neg, abs_of_pos hR_pos]
  rw [habs, show (t₀ - R) - t₀ = -R by ring, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add] at ht
  have hexp_eq : -R / τ + w₂ / τ * -R = δ * R := by
    dsimp [δ]; field_simp [hτ.ne']; ring
  rw [hexp_eq] at ht
  have hδR : Real.log ((C + 1) / ‖y₀‖) < δ * R := by
    have hge : (Real.log ((C + 1) / ‖y₀‖) + 1) / δ ≤ R := le_max_right _ _
    have hm := (div_le_iff₀ hδ).mp hge
    linarith
  have hgt : C + 1 < Real.exp (δ * R) * ‖y₀‖ := by
    have hpos_div : 0 < (C + 1) / ‖y₀‖ := div_pos (by linarith) hy₀_pos
    have hexp_lt := Real.exp_lt_exp.mpr hδR
    rw [Real.exp_log hpos_div, div_lt_iff₀ hy₀_pos] at hexp_lt
    exact hexp_lt
  linarith

/-- At the critical oscillatory coupling `K₀ = -π / (2 * τ)` (`0 < τ`), the small-delay product
`|-π / (2 * τ)| * τ * Real.exp 1 = (π / 2) * Real.exp 1` strictly exceeds `1`. -/
theorem one_lt_abs_mul_delay_mul_exp_neg_pi_div_two {τ : ℝ} (hτ : 0 < τ) :
    1 < |-Real.pi / (2 * τ)| * τ * Real.exp 1 := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  rw [abs_div, abs_neg, abs_of_pos Real.pi_pos, abs_of_pos (by positivity : 0 < 2 * τ)]
  have hsimp : Real.pi / (2 * τ) * τ = Real.pi / 2 := by field_simp [hτ.ne']
  rw [hsimp]
  nlinarith

/-- **Harmonic non-uniqueness witness (`K₀ * τ = -π / 2`)**: every linear combination
`(a * cos (π / (2 * τ) * (t - t₀)) + b * sin (π / (2 * τ) * (t - t₀))) • y₀` is a bounded special
solution of `y'(t) = (-π / (2 * τ)) • y(t - τ)`. -/
theorem isSpecialSol_harmonicPureDelay {τ : ℝ} (hτ : 0 < τ) (t₀ a b : ℝ) (y₀ : E) :
    IsSpecialSol τ (linearPureDelayField hτ.le (-Real.pi / (2 * τ)))
      (fun t ↦ (a * Real.cos (Real.pi / (2 * τ) * (t - t₀)) +
        b * Real.sin (Real.pi / (2 * τ) * (t - t₀))) • y₀) := by
  let ω : ℝ := Real.pi / (2 * τ)
  let y (t : ℝ) : E := (a * Real.cos (ω * (t - t₀)) + b * Real.sin (ω * (t - t₀))) • y₀
  have hy_c : Continuous y := by dsimp [y]; fun_prop
  refine ⟨hτ, ⟨hτ.le, hy_c, fun t ↦ ?_⟩, (|a| + |b|) * ‖y₀‖, by positivity, fun t ↦ ?_⟩
  · have hlin : HasDerivAt (fun r ↦ ω * (r - t₀)) ω t := by
      simpa using ((hasDerivAt_id' t).sub_const t₀).const_mul ω
    have hd := (((hlin.cos.const_mul a).add (hlin.sin.const_mul b)).smul_const y₀)
    refine hd.congr_deriv ?_
    change _ = linearPureDelayField hτ.le (-Real.pi / (2 * τ)) (t, historySlice τ y t)
    dsimp only [linearPureDelayField]
    rw [historySlice_apply_of_continuous hy_c]
    dsimp only [y]
    rw [smul_smul]
    congr 1
    have hshift : ω * (t + -τ - t₀) = ω * (t - t₀) - Real.pi / 2 := by
      dsimp [ω]; field_simp [hτ.ne']; ring
    rw [hshift, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
    dsimp [ω]
    ring
  · have hexp : Real.exp (-|t| / τ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg t)) hτ.le)
    have htrig : |a * Real.cos (ω * (t - t₀)) + b * Real.sin (ω * (t - t₀))| ≤ |a| + |b| := by
      calc |a * Real.cos (ω * (t - t₀)) + b * Real.sin (ω * (t - t₀))|
          ≤ |a * Real.cos (ω * (t - t₀))| + |b * Real.sin (ω * (t - t₀))| := abs_add_le _ _
        _ = |a| * |Real.cos (ω * (t - t₀))| + |b| * |Real.sin (ω * (t - t₀))| := by
            rw [abs_mul, abs_mul]
        _ ≤ |a| * 1 + |b| * 1 := add_le_add
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg a))
            (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg b))
        _ = |a| + |b| := by ring
    dsimp [y]
    rw [norm_smul, Real.norm_eq_abs]
    calc Real.exp (-|t| / τ) * (|a * Real.cos (ω * (t - t₀)) + b * Real.sin (ω * (t - t₀))| * ‖y₀‖)
        ≤ 1 * ((|a| + |b|) * ‖y₀‖) := mul_le_mul hexp
          (mul_le_mul_of_nonneg_right htrig (norm_nonneg y₀)) (by positivity) zero_le_one
      _ = (|a| + |b|) * ‖y₀‖ := one_mul _

/-- When `K₀ = -π / (2 * τ)` (`0 < τ`) and `y₀ ≠ 0`, there exist at least two distinct special
solutions passing through `(t₀, y₀)`, showing that uniqueness of special solutions fails once
`K * τ * Real.exp 1 < 1` is violated. -/
theorem not_unique_isSpecialSol_harmonicPureDelay {τ : ℝ} (hτ : 0 < τ) (t₀ : ℝ) {y₀ : E}
    (hy₀ : y₀ ≠ 0) :
    ∃ y₁ y₂ : ℝ → E, y₁ ≠ y₂ ∧
      (IsSpecialSol τ (linearPureDelayField hτ.le (-Real.pi / (2 * τ))) y₁ ∧ y₁ t₀ = y₀) ∧
      (IsSpecialSol τ (linearPureDelayField hτ.le (-Real.pi / (2 * τ))) y₂ ∧ y₂ t₀ = y₀) := by
  let y₁ : ℝ → E := fun t ↦ (1 * Real.cos (Real.pi / (2 * τ) * (t - t₀)) +
    0 * Real.sin (Real.pi / (2 * τ) * (t - t₀))) • y₀
  let y₂ : ℝ → E := fun t ↦ (1 * Real.cos (Real.pi / (2 * τ) * (t - t₀)) +
    1 * Real.sin (Real.pi / (2 * τ) * (t - t₀))) • y₀
  refine ⟨y₁, y₂, ?_, ⟨isSpecialSol_harmonicPureDelay hτ t₀ 1 0 y₀, by simp [y₁]⟩,
    ⟨isSpecialSol_harmonicPureDelay hτ t₀ 1 1 y₀, by simp [y₂]⟩⟩
  intro heq
  have hval := congrFun heq (t₀ + τ)
  have harg : Real.pi / (2 * τ) * (t₀ + τ - t₀) = Real.pi / 2 := by
    field_simp [hτ.ne']; ring
  simp only [y₁, y₂, harg, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, add_zero,
    zero_smul, mul_one, zero_add, one_smul] at hval
  exact hy₀ hval.symm

end Witnesses

end ODE
end
