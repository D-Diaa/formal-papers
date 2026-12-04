module

public import PaperLib.Analysis.BoundaryGreen.CollarBarrier
public import PaperLib.Analysis.BoundaryGreen.DirichletGreenComparison
public import PaperLib.Analysis.BoundaryGreen.DirichletGreenGradient
import PaperLib.Analysis.BoundaryGreen.GreenCollarCutoff
import PaperLib.Analysis.EllipticPDE.DomainGeometry
import TauCeti.Analysis.InnerProductSpace.Harmonic.Convergence
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple
import TauCeti.Analysis.PDE.Perron.Poisson

/-!
# Boundary-Distance Weight Profiles and Non-Critical Green Potential Bounds

Defines the boundary-distance weight profile $\varrho_\tau$ (`TauCeti.PDE.powerWeightProfile`) and
proves two-sided Dirichlet Green potential bounds on bounded $C^2$ domains
$\Omega \subset \mathbb{R}^N$ ($N \ge 1$) for unit forcing
(`TauCeti.PDE.IsC2Domain.exists_dirichletGreenOp_one_linear_bounds`) and all non-critical power
weights $\tau \in (0, 2) \setminus \{1\}$
(`TauCeti.PDE.IsC2Domain.exists_dirichletGreenOp_rpow_upper_bound_of_ne_one`).
-/

public section
noncomputable section
open Filter InnerProductSpace Laplacian MeasureTheory Metric Module PaperLib.PDE Real Set Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace
namespace TauCeti.PDE
private lemma nontrivial_euclideanSpace {N : ℕ} (hN : 1 ≤ N) :
    Nontrivial (EuclideanSpace ℝ (Fin N)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
/-! ### 1. Boundary-Distance Weight Profile `ϱ_τ` -/
section WeightProfile

/-- Boundary-distance weight profile `ϱ_τ(x)` associated with `𝔾_Ω[ρ^{τ - 2}]` for `τ ∈ (0, 2)`:
`ρ(x) ^ min 1 τ` when `τ ≠ 1`, and `s * log (1 / s)` with `s = min (ρ(x)) (1 / 2)` when `τ = 1`
and `ρ(x) > 0` (totalized to `0` when `ρ(x) ≤ 0`). -/
def powerWeightProfile (N : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin N))) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  if τ ≠ 1 then
    Metric.boundaryDist Ω x ^ min 1 τ
  else
    if 0 < min (Metric.boundaryDist Ω x) (1 / 2) then
      min (Metric.boundaryDist Ω x) (1 / 2) *
        Real.log (1 / min (Metric.boundaryDist Ω x) (1 / 2))
    else 0

/-- Unfolding equality for `TauCeti.PDE.powerWeightProfile`. -/
theorem powerWeightProfile_def (N : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin N))) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    powerWeightProfile N Ω τ x =
      if τ ≠ 1 then Metric.boundaryDist Ω x ^ min 1 τ
      else if 0 < min (Metric.boundaryDist Ω x) (1 / 2) then
        min (Metric.boundaryDist Ω x) (1 / 2) *
          Real.log (1 / min (Metric.boundaryDist Ω x) (1 / 2))
      else 0 := by
  unfold powerWeightProfile; rfl

/-- Evaluation of `powerWeightProfile` when `τ ≠ 1`. -/
@[simp]
theorem powerWeightProfile_of_ne_one (N : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin N))) {τ : ℝ}
    (hτ : τ ≠ 1) (x : EuclideanSpace ℝ (Fin N)) :
    powerWeightProfile N Ω τ x = Metric.boundaryDist Ω x ^ min 1 τ := by
  simp [powerWeightProfile_def, hτ]

/-- Evaluation of `powerWeightProfile` when `τ = 1` and `0 < Metric.boundaryDist Ω x`. -/
theorem powerWeightProfile_one_of_pos (N : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    {x : EuclideanSpace ℝ (Fin N)} (hx : 0 < Metric.boundaryDist Ω x) :
    powerWeightProfile N Ω 1 x =
      min (Metric.boundaryDist Ω x) (1 / 2) *
        Real.log (1 / min (Metric.boundaryDist Ω x) (1 / 2)) := by
  simp [powerWeightProfile_def, hx]

/-- Evaluation of `powerWeightProfile` when `τ = 1` and `Metric.boundaryDist Ω x ≤ 0`. -/
theorem powerWeightProfile_one_of_nonpos (N : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    {x : EuclideanSpace ℝ (Fin N)} (hx : Metric.boundaryDist Ω x ≤ 0) :
    powerWeightProfile N Ω 1 x = 0 := by
  simp [powerWeightProfile_def, not_lt.mpr hx]

/-- Nonnegativity of `powerWeightProfile` for `0 < τ`. -/
theorem powerWeightProfile_nonneg (N : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin N))) {τ : ℝ}
    (hτ : 0 < τ) (x : EuclideanSpace ℝ (Fin N)) : 0 ≤ powerWeightProfile N Ω τ x := by
  by_cases hτ1 : τ = 1
  · subst hτ1
    rcases le_or_gt (Metric.boundaryDist Ω x) 0 with hle | hgt
    · rw [powerWeightProfile_one_of_nonpos N Ω hle]
    · rw [powerWeightProfile_one_of_pos N Ω hgt]
      set s := min (Metric.boundaryDist Ω x) (1 / 2)
      have hs_pos : 0 < s := lt_min hgt (by norm_num)
      have hs_le : s ≤ 1 / 2 := min_le_right _ _
      exact mul_nonneg hs_pos.le (Real.log_nonneg ((one_le_div hs_pos).mpr (by linarith)))
  · rw [powerWeightProfile_of_ne_one N Ω hτ1]
    exact Real.rpow_nonneg (Metric.boundaryDist_nonneg Ω x) _

/-- Strict positivity of `powerWeightProfile` at interior points `x ∈ Ω` for `0 < τ`. -/
theorem powerWeightProfile_pos {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    (hne : Ωᶜ.Nonempty) {τ : ℝ} (hτ : 0 < τ) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    0 < powerWeightProfile N Ω τ x := by
  have hd_pos : 0 < Metric.boundaryDist Ω x := Metric.boundaryDist_pos_of_isOpen hΩ hne hx
  by_cases hτ1 : τ = 1
  · subst hτ1; rw [powerWeightProfile_one_of_pos N Ω hd_pos]
    set s := min (Metric.boundaryDist Ω x) (1 / 2)
    have hs_pos : 0 < s := lt_min hd_pos (by norm_num)
    have hs_le : s ≤ 1 / 2 := min_le_right _ _
    exact mul_pos hs_pos (Real.log_pos ((one_lt_div hs_pos).mpr (by linarith)))
  · rw [powerWeightProfile_of_ne_one N Ω hτ1]; exact Real.rpow_pos_of_pos hd_pos _

/-- Outside `Ω`, `powerWeightProfile` vanishes for `0 < τ`. -/
theorem powerWeightProfile_eq_zero_of_notMem {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {τ : ℝ} (hτ : 0 < τ) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∉ Ω) :
    powerWeightProfile N Ω τ x = 0 := by
  have hd0 : Metric.boundaryDist Ω x = 0 := Metric.boundaryDist_eq_zero_of_notMem hx
  by_cases hτ1 : τ = 1
  · subst hτ1; rw [powerWeightProfile_one_of_nonpos N Ω hd0.le]
  · rw [powerWeightProfile_of_ne_one N Ω hτ1, hd0, Real.zero_rpow (lt_min zero_lt_one hτ).ne']

/-- Elementary bound `t * log (1 / t) ≤ 2 * √t` for `t > 0`. -/
theorem mul_log_one_div_le_two_mul_sqrt {t : ℝ} (ht : 0 < t) :
    t * Real.log (1 / t) ≤ 2 * Real.sqrt t := by
  have hsqrt_pos : 0 < Real.sqrt (1 / t) := Real.sqrt_pos.mpr (one_div_pos.mpr ht)
  have hlog : Real.log (1 / t) ≤ 2 * Real.sqrt (1 / t) := by
    calc Real.log (1 / t) = Real.log (Real.sqrt (1 / t) ^ 2) := by
          rw [Real.sq_sqrt (one_div_nonneg.mpr ht.le)]
      _ = 2 * Real.log (Real.sqrt (1 / t)) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * Real.sqrt (1 / t) := by linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
  calc t * Real.log (1 / t) ≤ t * (2 * Real.sqrt (1 / t)) := mul_le_mul_of_nonneg_left hlog ht.le
    _ = 2 * ((Real.sqrt t * Real.sqrt t) * Real.sqrt (1 / t)) := by
        rw [Real.mul_self_sqrt ht.le]; ring
    _ = 2 * (Real.sqrt t * (Real.sqrt t * Real.sqrt (1 / t))) := by ring
    _ = 2 * (Real.sqrt t * Real.sqrt (t * (1 / t))) := by rw [← Real.sqrt_mul ht.le]
    _ = 2 * Real.sqrt t := by rw [mul_one_div_cancel ht.ne', Real.sqrt_one, mul_one]

/-- Global continuity of `powerWeightProfile N Ω τ` on `ℝ^N` for `0 < τ`. -/
theorem continuous_powerWeightProfile (N : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin N))) {τ : ℝ}
    (hτ : 0 < τ) : Continuous (powerWeightProfile N Ω τ) := by
  by_cases hτ1 : τ = 1
  · subst hτ1
    let g : ℝ → ℝ := fun s ↦ if 0 < s then s * Real.log (1 / s) else 0
    have hg_cont : Continuous g := by
      rw [continuous_iff_continuousAt]; intro s
      rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [isOpen_Iio.mem_nhds hs_neg] with t ht; simp [g, not_lt.mpr ht.le]
      · rw [Metric.continuousAt_iff]; intro ε hε
        let δ : ℝ := min (1 / 2) ((ε / 2) ^ 2)
        refine ⟨δ, lt_min (by norm_num) (by positivity), fun t ht ↦ ?_⟩
        rw [Real.dist_eq, show g 0 = 0 by simp [g], sub_zero]
        rcases le_or_gt t 0 with ht_le | ht_pos
        · simp [g, not_lt.mpr ht_le, hε]
        · have ht_lt_δ : t < δ := by
            have h1 := Real.dist_eq t 0 ▸ ht; rwa [sub_zero, abs_of_pos ht_pos] at h1
          have hlog_pos : 0 < Real.log (1 / t) :=
            Real.log_pos ((one_lt_div ht_pos).mpr (by linarith [min_le_left (1 / 2) ((ε / 2) ^ 2)]))
          have hsqrt_lt : Real.sqrt t < ε / 2 := by
            rw [Real.sqrt_lt' (by positivity)]; exact ht_lt_δ.trans_le (min_le_right _ _)
          simp only [g, ht_pos, ↓reduceIte, abs_of_pos (mul_pos ht_pos hlog_pos)]
          linarith [mul_log_one_div_le_two_mul_sqrt ht_pos]
      · have hcont : ContinuousAt (fun t : ℝ ↦ t * Real.log (1 / t)) s :=
          continuousAt_id.mul ((Real.continuousAt_log (one_div_ne_zero hs_pos.ne')).comp
            (continuousAt_const.div continuousAt_id hs_pos.ne'))
        refine hcont.congr ?_
        filter_upwards [isOpen_Ioi.mem_nhds hs_pos] with t ht
        simp only [g, mem_Ioi.mp ht, ↓reduceIte]
    have heq : powerWeightProfile N Ω 1 = g ∘ fun x ↦ min (Metric.boundaryDist Ω x) (1 / 2) := by
      ext x; dsimp [powerWeightProfile, g]; simp
    rw [heq]; exact hg_cont.comp ((Metric.continuous_boundaryDist Ω).min continuous_const)
  · rw [show powerWeightProfile N Ω τ = fun x ↦ Metric.boundaryDist Ω x ^ min 1 τ from
      funext (powerWeightProfile_of_ne_one N Ω hτ1)]
    exact (Metric.continuous_boundaryDist Ω).rpow_const fun _ ↦ Or.inr (lt_min zero_lt_one hτ).le

/-- Domination `ϱ_{2 - 2γ}(x) ≤ C_w ρ(x)^γ` on a bounded open set `Ω` for `γ ∈ (0, 2 / 3]`. -/
theorem powerWeightProfile_le_rpow_of_le {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hne : Ωᶜ.Nonempty) {γ : ℝ} (hγ0 : 0 < γ) (hγ23 : γ ≤ 2 / 3) :
    ∃ C_w > 0, ∀ x ∈ Ω,
      powerWeightProfile N Ω (2 - 2 * γ) x ≤ C_w * Metric.boundaryDist Ω x ^ γ := by
  let D : ℝ := Metric.diam Ω + 1
  have hD_pos : 0 < D := by linarith [Metric.diam_nonneg (s := Ω)]
  have hdist_le : ∀ x ∈ Ω, Metric.boundaryDist Ω x ≤ D := fun x hx ↦
    (Metric.boundaryDist_le_diam_of_isBounded hb hx).trans (by dsimp [D]; linarith)
  by_cases hγ_half : γ = 1 / 2
  · subst hγ_half; refine ⟨2, by norm_num, fun x hx ↦ ?_⟩
    have hd_pos : 0 < Metric.boundaryDist Ω x := Metric.boundaryDist_pos_of_isOpen hΩ hne hx
    have hτ1 : (2 - 2 * (1 / 2 : ℝ)) = 1 := by norm_num
    rw [hτ1, powerWeightProfile_one_of_pos N Ω hd_pos]
    set s := min (Metric.boundaryDist Ω x) (1 / 2)
    have hs_pos : 0 < s := lt_min hd_pos (by norm_num)
    calc s * Real.log (1 / s) ≤ 2 * Real.sqrt s := mul_log_one_div_le_two_mul_sqrt hs_pos
      _ = 2 * s ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow]
      _ ≤ 2 * Metric.boundaryDist Ω x ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hs_pos.le (min_le_left _ _) (by norm_num)) (by norm_num)
  · have hτ_ne : 2 - 2 * γ ≠ 1 := fun h ↦ hγ_half (by linarith)
    have hexp_ge : γ ≤ min 1 (2 - 2 * γ) := le_min (by linarith) (by linarith)
    refine ⟨D ^ (min 1 (2 - 2 * γ) - γ), Real.rpow_pos_of_pos hD_pos _, fun x hx ↦ ?_⟩
    have hd_pos : 0 < Metric.boundaryDist Ω x := Metric.boundaryDist_pos_of_isOpen hΩ hne hx
    rw [powerWeightProfile_of_ne_one N Ω hτ_ne]
    calc Metric.boundaryDist Ω x ^ min 1 (2 - 2 * γ)
        = Metric.boundaryDist Ω x ^ ((min 1 (2 - 2 * γ) - γ) + γ) := by congr 1; ring
      _ = Metric.boundaryDist Ω x ^ (min 1 (2 - 2 * γ) - γ) * Metric.boundaryDist Ω x ^ γ :=
          Real.rpow_add hd_pos _ _
      _ ≤ D ^ (min 1 (2 - 2 * γ) - γ) * Metric.boundaryDist Ω x ^ γ :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hd_pos.le (hdist_le x hx) (sub_nonneg.mpr hexp_ge))
            (Real.rpow_nonneg hd_pos.le _)

end WeightProfile

/-! ### 2. Two-Sided Power-Weight Green Potential Bounds -/

section WeightedSandwich

/-- Any real power `Metric.boundaryDist Ω y ^ α` is locally `(1/2)`-Hölder on an open set `Ω`
with nonempty complement. -/
theorem locallyHolder_boundaryDist_rpow {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hne : Ωᶜ.Nonempty) (α : ℝ) :
    ∀ x ∈ Ω, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K (1 / 2 : ℝ≥0)
      (fun y ↦ Metric.boundaryDist Ω y ^ α) T := by
  intro x hx
  have hd_pos : 0 < Metric.boundaryDist Ω x := Metric.boundaryDist_pos_of_isOpen hΩ hne hx
  obtain ⟨r, hr, _⟩ := Metric.isOpen_iff.mp hΩ x hx
  let s : ℝ := min r (Metric.boundaryDist Ω x / 2)
  have hs_pos : 0 < s := lt_min hr (half_pos hd_pos)
  refine ⟨Metric.ball x s, Metric.ball_mem_nhds x hs_pos, ?_⟩
  have hd_lo : ∀ y ∈ Metric.ball x s, Metric.boundaryDist Ω x / 2 ≤ Metric.boundaryDist Ω y := by
    intro y hy
    have hlip := (abs_le.mp (Metric.abs_boundaryDist_sub_le Ω x y)).2
    have hxy : dist x y < Metric.boundaryDist Ω x / 2 :=
      (by rw [dist_comm]; exact Metric.mem_ball.mp hy : dist x y < s).trans_le (min_le_right _ _)
    linarith
  have hd_hi : ∀ y ∈ Metric.ball x s, Metric.boundaryDist Ω y ≤ 2 * Metric.boundaryDist Ω x := by
    intro y hy
    have hlip := (abs_le.mp (Metric.abs_boundaryDist_sub_le Ω x y)).1
    have hxy : dist x y < Metric.boundaryDist Ω x / 2 :=
      (by rw [dist_comm]; exact Metric.mem_ball.mp hy : dist x y < s).trans_le (min_le_right _ _)
    linarith
  let d_lo : ℝ := Metric.boundaryDist Ω x / 2
  let d_hi : ℝ := 2 * Metric.boundaryDist Ω x
  have hd_lo_pos : 0 < d_lo := half_pos hd_pos
  have hd_hi_pos : 0 < d_hi := by positivity
  let M_der : ℝ := |α| * max (d_lo ^ (α - 1)) (d_hi ^ (α - 1))
  have hM_nn : 0 ≤ M_der := by positivity
  let D_diam : ℝ := 2 * s + 1
  let K : ℝ≥0 := ⟨M_der * Real.sqrt D_diam, by positivity⟩
  refine ⟨K, fun y hy z hz ↦ ?_⟩
  have h_rpow_lip : |Metric.boundaryDist Ω y ^ α - Metric.boundaryDist Ω z ^ α| ≤
      M_der * |Metric.boundaryDist Ω y - Metric.boundaryDist Ω z| := by
    have h_ordered : ∀ {a b : ℝ}, d_lo ≤ a → a ≤ b → b ≤ d_hi →
        |a ^ α - b ^ α| ≤ M_der * |a - b| := by
      intro a b ha_lo hab hb_hi
      have ha_pos : 0 < a := hd_lo_pos.trans_le ha_lo
      have hdiff_on : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (fun u : ℝ ↦ u ^ α) t :=
        fun t ht ↦ Real.differentiableAt_rpow_const_of_ne α (ha_pos.trans_le ht.1).ne'
      have hbd : ∀ t ∈ Set.Icc a b, ‖deriv (fun u : ℝ ↦ u ^ α) t‖ ≤ M_der := by
        intro t ht
        have ht_pos : 0 < t := ha_pos.trans_le ht.1
        rw [(Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).deriv, Real.norm_eq_abs, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rcases le_or_gt 0 (α - 1) with hα1 | hα1
        · exact (Real.rpow_le_rpow ht_pos.le (ht.2.trans hb_hi) hα1).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos hd_lo_pos (ha_lo.trans ht.1) hα1.le).trans
            (le_max_left _ _)
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiff_on hbd (convex_Icc a b)
        (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm (b ^ α), abs_sub_comm b] at hmvt
      exact hmvt
    rcases le_total (Metric.boundaryDist Ω y) (Metric.boundaryDist Ω z) with hle | hle
    · exact h_ordered (hd_lo y hy) hle (hd_hi z hz)
    · rw [abs_sub_comm, abs_sub_comm (Metric.boundaryDist Ω y)]
      exact h_ordered (hd_lo z hz) hle (hd_hi y hy)
  have hdist_yz : dist y z ≤ D_diam := by
    have h1 : dist y x < s := Metric.mem_ball.mp hy
    have h2 : dist x z < s := by rw [dist_comm]; exact Metric.mem_ball.mp hz
    dsimp [D_diam]; linarith [dist_triangle y x z]
  have hdist_rpow : dist y z ≤ Real.sqrt D_diam * dist y z ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    calc dist y z = Real.sqrt (dist y z) * Real.sqrt (dist y z) :=
          (Real.mul_self_sqrt dist_nonneg).symm
      _ ≤ Real.sqrt D_diam * Real.sqrt (dist y z) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hdist_yz) (Real.sqrt_nonneg _)
  have hhalf_coe : (((1 / 2 : ℝ≥0) : ℝ)) = (1 / 2 : ℝ) := by norm_num
  calc edist (Metric.boundaryDist Ω y ^ α) (Metric.boundaryDist Ω z ^ α)
      = ENNReal.ofReal |Metric.boundaryDist Ω y ^ α - Metric.boundaryDist Ω z ^ α| := by
        rw [edist_dist, Real.dist_eq]
    _ ≤ ENNReal.ofReal ((K : ℝ) * dist y z ^ (1 / 2 : ℝ)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc |Metric.boundaryDist Ω y ^ α - Metric.boundaryDist Ω z ^ α|
            ≤ M_der * |Metric.boundaryDist Ω y - Metric.boundaryDist Ω z| := h_rpow_lip
          _ ≤ M_der * dist y z :=
              mul_le_mul_of_nonneg_left (Metric.abs_boundaryDist_sub_le Ω y z) hM_nn
          _ ≤ M_der * (Real.sqrt D_diam * dist y z ^ (1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hdist_rpow hM_nn
          _ = (K : ℝ) * dist y z ^ (1 / 2 : ℝ) := by
              change M_der * (Real.sqrt D_diam * dist y z ^ (1 / 2 : ℝ)) =
                (M_der * Real.sqrt D_diam) * dist y z ^ (1 / 2 : ℝ)
              ring
    _ = ENNReal.ofReal (K : ℝ) * ENNReal.ofReal (dist y z ^ (1 / 2 : ℝ)) :=
        ENNReal.ofReal_mul K.coe_nonneg
    _ = (K : ℝ≥0∞) * (edist y z) ^ ((1 / 2 : ℝ≥0) : ℝ) := by
        rw [ENNReal.ofReal_coe_nnreal, edist_dist, hhalf_coe,
          ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num)]

/-- Truncation `y ↦ min (f y) M` preserves `HolderOnWith K α`. -/
theorem holderOnWith_min_const {E : Type*} [PseudoMetricSpace E] {f : E → ℝ} {T : Set E}
    {K : ℝ≥0} {α : ℝ≥0} (hf : HolderOnWith K α f T) (M : ℝ) :
    HolderOnWith K α (fun x ↦ min (f x) M) T := by
  intro y hy z hz
  have hlip : edist (min (f y) M) (min (f z) M) ≤ edist (f y) (f z) := by
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    exact (abs_min_sub_min_le_max (f y) M (f z) M).trans_eq (by simp)
  exact hlip.trans (hf y hy z hz)

/-- The Laplacian `Δ w` of a `C²` function `w` on an open set `U` is continuous on `U`. -/
theorem continuousOn_laplacian_of_contDiffOn {N : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {w : EuclideanSpace ℝ (Fin N) → ℝ} (hw : ContDiffOn ℝ 2 w U) :
    ContinuousOn (Δ w) U := by
  intro z hz
  obtain ⟨ψ, hψ_cd, _, hψ_one, _, hψ_tsupp⟩ :=
    (isCompact_singleton (x := z)).exists_contDiff_cutoff hU (singleton_subset_iff.mpr hz)
  have h_ext : ContDiff ℝ 2 (fun y ↦ w y * ψ y) :=
    (ContinuousLinearMap.mul ℝ ℝ).contDiff_of_tsupport_subset_right hw
      (hψ_cd.of_le (by simp)).contDiffOn hU hψ_tsupp
  have hev : Δ (fun y ↦ w y * ψ y) =ᶠ[𝓝 z] Δ w := by
    have hψ1 : ∀ᶠ y in 𝓝 z, ψ =ᶠ[𝓝 y] 1 :=
      eventually_eventually_nhds.mpr (mem_interior_iff_mem_nhds.mp (hψ_one (mem_singleton z)))
    filter_upwards [hψ1] with y hy
    have hw_eq : (fun v ↦ w v * ψ v) =ᶠ[𝓝 y] w := by
      filter_upwards [hy] with v hv; simp [hv]
    exact (laplacian_congr_nhds hw_eq).self_of_nhds
  exact (h_ext.continuous_laplacian.continuousAt.congr_of_eventuallyEq hev.symm).continuousWithinAt

/-- Classical Dirichlet Poisson solvability `-Δ u = f` in `Ω`, `u = 0` on `frontier Ω`, and
Green representation `u = dirichletGreenOp N Ω f` for bounded locally `α`-Hölder `f`. -/
theorem exists_classical_poisson_of_bounded_holder {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hfb : Bornology.IsBounded (f '' Ω))
    (hfH : ∀ x ∈ Ω, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α f T) :
    ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiffOn ℝ 2 u Ω ∧ ContinuousOn u (closure Ω) ∧
      (∀ z ∈ frontier Ω, u z = 0) ∧ (∀ x ∈ Ω, -Δ u x = f x) ∧
      ∀ x ∈ closure Ω, u x = dirichletGreenOp N Ω f x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hfb_neg : Bornology.IsBounded ((fun y ↦ -f y) '' Ω) := by
    obtain ⟨R, hR⟩ := hfb.subset_closedBall (0 : ℝ)
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := R)).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    have hyR : ‖f y - 0‖ ≤ R := hR ⟨y, hy, rfl⟩
    simpa [norm_neg] using hyR
  have hfH_neg : ∀ x ∈ Ω, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α (fun y ↦ -f y) T := by
    intro x hx
    obtain ⟨T, hT, K, hK⟩ := hfH x hx
    exact ⟨T, hT, K, fun y hy z hz ↦ by simpa [edist_neg_neg] using hK y hy z hz⟩
  obtain ⟨u, hu_cd, hu_cont, hu_lap, hu_fr, _⟩ :=
    exists_contDiffOn_laplacian_eq_continuousOn_closure_eqOn_frontier hα0 hα1 hΩ.isOpen
      hΩ.isBounded (exists_isBarrier_of_isC2AlphaDomain hΩ.isC2AlphaDomain_zero)
      hfb_neg hfH_neg continuousOn_const
  have hu_neg_lap : ∀ x ∈ Ω, -Δ u x = f x := fun x hx ↦ by rw [hu_lap x hx, neg_neg]
  have hu_green := dirichletGreenOp_neg_laplacian_eq hΩ hu_cont hu_cd
    (fun z hz ↦ hu_fr hz)
    (Or.inr (by
      obtain ⟨M, hM⟩ := hfb.subset_closedBall (0 : ℝ)
      have hM_nn : 0 ≤ M := by
        obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
        exact (abs_nonneg _).trans (mem_closedBall_zero_iff.mp (hM ⟨x₀, hx₀, rfl⟩))
      have hdom : IntegrableOn (fun y ↦ Metric.boundaryDist Ω y * M) Ω volume :=
        ((IsC2Domain.integrableOn_boundaryDist_rpow hΩ (by norm_num : (-1 : ℝ) < 1)).congr_fun
          (fun y _ ↦ Real.rpow_one _) hΩ.isOpen.measurableSet).mul_const M
      refine hdom.mono' ((Metric.continuous_boundaryDist Ω).aestronglyMeasurable.mul
        ((continuousOn_laplacian_of_contDiffOn hΩ.isOpen hu_cd).aestronglyMeasurable
          hΩ.isOpen.measurableSet)) ?_
      filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with y hy
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Metric.boundaryDist_nonneg Ω y)]
      refine mul_le_mul_of_nonneg_left ?_ (Metric.boundaryDist_nonneg Ω y)
      rw [hu_lap y hy, abs_neg]
      exact mem_closedBall_zero_iff.mp (hM ⟨y, hy, rfl⟩)))
  refine ⟨u, hu_cd, hu_cont, fun z hz ↦ hu_fr hz, hu_neg_lap, fun x hx ↦ ?_⟩
  have h1 := hu_green.2 x hx
  have h2 : dirichletGreenOp (n + 1) Ω (fun y ↦ -Δ u y) x = dirichletGreenOp (n + 1) Ω f x := by
    simp only [dirichletGreenOp_apply]
    exact setIntegral_congr_fun hΩ.isOpen.measurableSet fun y hy ↦ by rw [hu_neg_lap y hy]
  exact h1.trans h2

private lemma exists_classical_torsion_poisson {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω) :
    ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiffOn ℝ 2 u Ω ∧ ContinuousOn u (closure Ω) ∧
      (∀ z ∈ frontier Ω, u z = 0) ∧ (∀ x ∈ Ω, -Δ u x = 1) ∧
      ∀ x ∈ closure Ω, u x = dirichletGreenOp N Ω (fun _ ↦ 1) x :=
  exists_classical_poisson_of_bounded_holder hΩ (α := 1 / 2) (by norm_num) (by norm_num)
    (f := fun _ ↦ (1 : ℝ))
    ((Metric.isBounded_closedBall (x := (1 : ℝ)) (r := 0)).subset
      (by rintro _ ⟨y, _, rfl⟩; simp))
    (fun y _ ↦ ⟨univ, univ_mem, 0, fun _ _ _ _ ↦ by simp⟩)

/-- For every interior pole `x ∈ Ω`, `boundaryGreenKernel N Ω x` is integrable on `Ω`. -/
theorem integrableOn_boundaryGreenKernel_one {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    IntegrableOn (boundaryGreenKernel N Ω x) Ω volume := by
  obtain ⟨u₁, hu₁_cd, hu₁_cont, hu₁_fr, hu₁_lap, _⟩ := exists_classical_torsion_poisson hΩ
  have hrep := (dirichletGreenOp_neg_laplacian_eq hΩ hu₁_cont hu₁_cd hu₁_fr
    (Or.inl fun y hy ↦ by rw [hu₁_lap y hy]; norm_num)).1 x hx
  exact hrep.congr_fun
    (fun y hy ↦ by dsimp only; rw [hu₁_lap y hy, mul_one]) hΩ.isOpen.measurableSet

/-- For every `τ ∈ (0, 2)` and `x ∈ Ω`,
`y ↦ boundaryGreenKernel N Ω x y * boundaryDist Ω y ^ (τ - 2)` is integrable on `Ω`. -/
theorem integrableOn_boundaryGreenKernel_mul_boundaryDist_rpow {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ2 : τ < 2)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    IntegrableOn (fun y ↦ boundaryGreenKernel N Ω x y * Metric.boundaryDist Ω y ^ (τ - 2))
      Ω volume := by
  obtain ⟨δ_b, C_x, _, hδ_b, hC_x, _, _, hbd_x⟩ :=
    IsC2Domain.exists_linear_boundary_and_grad_bound_boundaryGreenKernel hΩ hx
  let S : Set (EuclideanSpace ℝ (Fin N)) := Metric.boundaryStrip Ω δ_b
  have hS_meas : MeasurableSet S := Metric.measurableSet_boundaryStrip hΩ.isOpen.measurableSet δ_b
  have hS_sub : S ⊆ Ω := Metric.boundaryStrip_subset Ω δ_b
  have hG_meas : AEStronglyMeasurable (boundaryGreenKernel N Ω x) (volume.restrict Ω) :=
    (integrableOn_boundaryGreenKernel_one hΩ hx).aestronglyMeasurable
  have hrpow_meas : AEStronglyMeasurable (fun y ↦ Metric.boundaryDist Ω y ^ (τ - 2))
      (volume.restrict Ω) :=
    ((Metric.continuous_boundaryDist Ω).measurable.pow_const _).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable
      (fun y ↦ boundaryGreenKernel N Ω x y * Metric.boundaryDist Ω y ^ (τ - 2))
      (volume.restrict Ω) := hG_meas.mul hrpow_meas
  have h_strip_int : IntegrableOn
      (fun y ↦ boundaryGreenKernel N Ω x y * Metric.boundaryDist Ω y ^ (τ - 2)) S volume := by
    have hdom : IntegrableOn (fun y ↦ C_x * Metric.boundaryDist Ω y ^ (τ - 1)) S volume :=
      IntegrableOn.mono_set
        ((IsC2Domain.integrableOn_boundaryDist_rpow hΩ (by linarith)).const_mul C_x) hS_sub
    refine hdom.mono' (hmeas.mono_set hS_sub) ?_
    filter_upwards [ae_restrict_mem hS_meas] with y hy
    have hd_pos : 0 < Metric.boundaryDist Ω y :=
      Metric.boundaryDist_pos_of_isOpen hΩ.isOpen hΩ.compl_nonempty (hS_sub hy)
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (boundaryGreenKernel_nonneg hΩ x y) (Real.rpow_nonneg hd_pos.le _))]
    calc boundaryGreenKernel N Ω x y * Metric.boundaryDist Ω y ^ (τ - 2)
        ≤ (C_x * Metric.boundaryDist Ω y) * Metric.boundaryDist Ω y ^ (τ - 2) :=
          mul_le_mul_of_nonneg_right (hbd_x y hy).1 (Real.rpow_nonneg hd_pos.le _)
      _ = C_x * (Metric.boundaryDist Ω y ^ (1 : ℝ) * Metric.boundaryDist Ω y ^ (τ - 2)) := by
          rw [Real.rpow_one]; ring
      _ = C_x * Metric.boundaryDist Ω y ^ (τ - 1) := by
          rw [← Real.rpow_add hd_pos]; congr 2; ring
  have h_compl_int : IntegrableOn
      (fun y ↦ boundaryGreenKernel N Ω x y * Metric.boundaryDist Ω y ^ (τ - 2))
      (Ω \ S) volume := by
    have hdom : IntegrableOn (fun y ↦ δ_b ^ (τ - 2) * boundaryGreenKernel N Ω x y)
        (Ω \ S) volume :=
      IntegrableOn.mono_set
        ((integrableOn_boundaryGreenKernel_one hΩ hx).const_mul (δ_b ^ (τ - 2)))
        sdiff_subset
    refine hdom.mono' (hmeas.mono_set sdiff_subset) ?_
    filter_upwards [ae_restrict_mem (hΩ.isOpen.measurableSet.diff hS_meas)] with y hy
    have hd_pos : 0 < Metric.boundaryDist Ω y :=
      Metric.boundaryDist_pos_of_isOpen hΩ.isOpen hΩ.compl_nonempty hy.1
    have hd_ge : δ_b ≤ Metric.boundaryDist Ω y := by
      by_contra hlt
      exact hy.2 (Metric.mem_boundaryStrip_iff.mpr ⟨hy.1, not_le.mp hlt⟩)
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (boundaryGreenKernel_nonneg hΩ x y) (Real.rpow_nonneg hd_pos.le _)), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hδ_b hd_ge (by linarith))
      (boundaryGreenKernel_nonneg hΩ x y)
  have h_union := h_strip_int.union h_compl_int
  rwa [union_sdiff_cancel hS_sub] at h_union

/-- Truncated weighted kernel integrability on `Ω` for `0 ≤ M`. -/
theorem integrableOn_boundaryGreenKernel_mul_min_rpow {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ2 : τ < 2) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω)
    {M : ℝ} (hM : 0 ≤ M) :
    IntegrableOn
      (fun y ↦ boundaryGreenKernel N Ω x y * min (Metric.boundaryDist Ω y ^ (τ - 2)) M)
      Ω volume := by
  refine (integrableOn_boundaryGreenKernel_mul_boundaryDist_rpow hΩ hτ0 hτ2 hx).mono'
    (((integrableOn_boundaryGreenKernel_one hΩ hx).aestronglyMeasurable).mul
      ((((Metric.continuous_boundaryDist Ω).measurable.pow_const _).min
        measurable_const).aestronglyMeasurable))
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (boundaryGreenKernel_nonneg hΩ x y)
    (le_min (Real.rpow_nonneg (Metric.boundaryDist_nonneg Ω y) _) hM))]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) (boundaryGreenKernel_nonneg hΩ x y)

/-- Collar comparison helper on `closure (Metric.boundaryStrip Ω (δ / 2))`:
interior points lie in `Metric.boundaryStrip Ω δ`, and frontier points either lie in
`frontier Ω` or lie in `Ω` with `Metric.boundaryDist Ω z = δ / 2`. -/
theorem le_on_boundaryStrip_half_of_laplacian_le {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {δ : ℝ} (hδ : 0 < δ) {w : EuclideanSpace ℝ (Fin N) → ℝ}
    (hw_cont : ContinuousOn w (closure (Metric.boundaryStrip Ω (δ / 2))))
    (hw_cd : ∀ ⦃x⦄, x ∈ Metric.boundaryStrip Ω δ → ContDiffAt ℝ 2 w x)
    (hw_lap : ∀ ⦃x⦄, x ∈ Metric.boundaryStrip Ω δ → 0 ≤ Δ w x)
    (hw_fr : ∀ z ∈ frontier Ω, w z ≤ 0)
    (hw_iface : ∀ z ∈ Ω, Metric.boundaryDist Ω z = δ / 2 → w z ≤ 0) :
    ∀ x ∈ Metric.boundaryStrip Ω (δ / 2), w x ≤ 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN
  let S := Metric.boundaryStrip Ω (δ / 2)
  have hS_open : IsOpen S := hΩ.isOpen.boundaryStrip (δ / 2)
  have hS_sub_Ω : S ⊆ Ω := Metric.boundaryStrip_subset Ω (δ / 2)
  have hK_cpt : IsCompact (closure S) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_closure (closure_mono hS_sub_Ω)
  have hdist_le_half : ∀ y ∈ closure S, Metric.boundaryDist Ω y ≤ δ / 2 :=
    closure_minimal (fun z hz ↦ (Metric.mem_boundaryStrip_iff.mp hz).2.le)
      (isClosed_le (Metric.continuous_boundaryDist Ω) continuous_const)
  have hint_sub : interior (closure S) ⊆ Metric.boundaryStrip Ω δ := by
    intro y hy
    have hy_cl : y ∈ closure S := interior_subset hy
    have hyΩ : y ∈ Ω := by
      rw [← hΩ.interior_closure_eq]
      exact interior_mono (closure_mono hS_sub_Ω) hy
    exact Metric.mem_boundaryStrip_iff.mpr ⟨hyΩ, (hdist_le_half y hy_cl).trans_lt (half_lt_self hδ)⟩
  have hfr_sub : ∀ z ∈ frontier (closure S), w z ≤ 0 := by
    intro z hz
    have hz_cl : z ∈ closure S := by simpa [closure_closure] using hz.1
    have hz_clΩ : z ∈ closure Ω := closure_mono hS_sub_Ω hz_cl
    by_cases hz_fr : z ∈ frontier Ω
    · exact hw_fr z hz_fr
    · have hzΩ : z ∈ Ω := by
        rw [hΩ.isOpen.frontier_eq] at hz_fr
        by_contra hnot
        exact hz_fr ⟨hz_clΩ, hnot⟩
      have hz_not_S : z ∉ S := fun hzS ↦ hz.2 (mem_interior_iff_mem_nhds.mpr
        (Filter.mem_of_superset (hS_open.mem_nhds hzS) subset_closure))
      have hz_ge : δ / 2 ≤ Metric.boundaryDist Ω z := by
        by_contra hlt
        exact hz_not_S (Metric.mem_boundaryStrip_iff.mpr ⟨hzΩ, not_le.mp hlt⟩)
      exact hw_iface z hzΩ (le_antisymm (hdist_le_half z hz_cl) hz_ge)
  intro x hx
  exact TauCeti.le_of_laplacian_nonneg_le_frontier hK_cpt hw_cont
    (fun _ hy ↦ hw_cd (hint_sub hy)) (fun _ hy ↦ hw_lap (hint_sub hy)) hfr_sub (subset_closure hx)

private lemma laplacian_collar_quad {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (_hΩ : IsC2Domain hN Ω)
    {δ₀ : ℝ} {W : Set (EuclideanSpace ℝ (Fin N))} {ρ_tilde : EuclideanSpace ℝ (Fin N) → ℝ}
    {c₁ c₂ c₃ c₄ M₀ : ℝ} (hW : IsOpen W) (hclW : closure (Metric.boundaryStrip Ω δ₀) ⊆ W)
    (hρ_cd : ContDiffOn ℝ 2 ρ_tilde W)
    (_hstrip : ∀ x ∈ Metric.boundaryStrip Ω δ₀,
      c₁ * Metric.boundaryDist Ω x ≤ ρ_tilde x ∧ ρ_tilde x ≤ c₂ * Metric.boundaryDist Ω x ∧
      c₃ ≤ ‖∇ ρ_tilde x‖ ∧ ‖∇ ρ_tilde x‖ ≤ c₄ ∧ |Δ ρ_tilde x| ≤ M₀)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.boundaryStrip Ω δ₀) (a b : ℝ) :
    ContDiffAt ℝ 2 (fun y ↦ a * ρ_tilde y - b * ρ_tilde y ^ 2) x ∧
      -Δ (fun y ↦ a * ρ_tilde y - b * ρ_tilde y ^ 2) x =
        2 * b * ‖∇ ρ_tilde x‖ ^ 2 + (2 * b * ρ_tilde x - a) * Δ ρ_tilde x := by
  have hρ_at : ContDiffAt ℝ 2 ρ_tilde x := hρ_cd.contDiffAt (hW.mem_nhds (hclW (subset_closure hx)))
  let F : ℝ → ℝ := fun t ↦ t ^ 2
  have hF : ContDiffAt ℝ 2 F (ρ_tilde x) := contDiffAt_id.pow 2
  have hsq_at : ContDiffAt ℝ 2 (F ∘ ρ_tilde) x := hF.comp x hρ_at
  have hlap_sq' : Δ (F ∘ ρ_tilde) x =
      2 * ‖∇ ρ_tilde x‖ ^ 2 + 2 * ρ_tilde x * Δ ρ_tilde x := by
    have h1 := hF.laplacian_comp hρ_at
    have hd1 : deriv F (ρ_tilde x) = 2 * ρ_tilde x := by dsimp [F]; simp
    have hd2 : deriv (deriv F) (ρ_tilde x) = 2 := by
      have hev : deriv F = fun t : ℝ ↦ 2 * t := by ext t; dsimp [F]; simp
      rw [hev]; simp
    rw [h1, hd1, hd2]
  have ha_cd : ContDiffAt ℝ 2 (fun y ↦ a * ρ_tilde y) x := contDiffAt_const.mul hρ_at
  have hb_cd : ContDiffAt ℝ 2 (fun y ↦ (-b) * (F ∘ ρ_tilde) y) x := contDiffAt_const.mul hsq_at
  have heq : (fun y ↦ a * ρ_tilde y - b * ρ_tilde y ^ 2) =
      (fun y ↦ a * ρ_tilde y) + (fun y ↦ (-b) * (F ∘ ρ_tilde) y) := by
    ext y; dsimp [F]; ring
  have hs1 := laplacian_smul a hρ_at
  have hs2 := laplacian_smul (-b) hsq_at
  have hlin : Δ (fun y ↦ a * ρ_tilde y - b * ρ_tilde y ^ 2) x =
      a * Δ ρ_tilde x - b * Δ (F ∘ ρ_tilde) x := by
    rw [heq, ha_cd.laplacian_add hb_cd]
    change Δ (a • ρ_tilde) x + Δ ((-b) • (F ∘ ρ_tilde)) x = _
    rw [hs1, hs2, smul_eq_mul, smul_eq_mul, sub_eq_add_neg, neg_mul]
  refine ⟨by rw [heq]; exact ha_cd.add hb_cd, ?_⟩
  rw [hlin, hlap_sq']
  set G2 : ℝ := ‖∇ ρ_tilde x‖ ^ 2; set L : ℝ := Δ ρ_tilde x; set R : ℝ := ρ_tilde x; ring

private lemma exists_dirichletGreenOp_one_lower_bound {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {u₁ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu₁_cd : ContDiffOn ℝ 2 u₁ Ω) (hu₁_cont : ContinuousOn u₁ (closure Ω))
    (hu₁_fr : ∀ z ∈ frontier Ω, u₁ z = 0) (hu₁_lap : ∀ x ∈ Ω, -Δ u₁ x = 1)
    (hu₁_pos : ∀ z ∈ Ω, 0 < u₁ z) :
    ∃ c_lo > 0, ∀ x ∈ Ω, c_lo * Metric.boundaryDist Ω x ≤ u₁ x := by
  obtain ⟨δ₀, W, ρ_tilde, c₁, c₂, c₃, c₄, M₀, hδ₀, hW, _, hclW, hρ_cd, hρ_fr,
    hc₁, hc₁₂, hc₃, hc₃₄, hM₀, hstrip⟩ := hΩ.exists_collarDefiningFunction
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  have hc₄ : 0 < c₄ := hc₃.trans_le hc₃₄
  let D : ℝ := Metric.diam Ω + 1
  have hD_pos : 0 < D := by linarith [Metric.diam_nonneg (s := Ω)]
  let M_q : ℝ := 1 / (4 * c₄ ^ 2 + 2 * M₀ + 1)
  have hMq_pos : 0 < M_q := by positivity
  let δ_sub : ℝ := min δ₀ (1 / (2 * c₂ * M_q + 1))
  have hδ_sub_pos : 0 < δ_sub := lt_min hδ₀ (by positivity)
  have hδ_sub_le : δ_sub ≤ δ₀ := min_le_left _ _
  let K_sub : Set (EuclideanSpace ℝ (Fin N)) :=
    {z ∈ closure Ω | Metric.boundaryDist Ω z = δ_sub / 2}
  have hK_sub_cpt : IsCompact K_sub :=
    hΩ.isCompact_closure.inter_right
      (isClosed_eq (Metric.continuous_boundaryDist Ω) continuous_const)
  obtain ⟨m_sub, hm_sub_pos, hm_sub_le⟩ : ∃ m_sub > 0, ∀ z ∈ K_sub, m_sub ≤ u₁ z := by
    by_cases hKne : K_sub.Nonempty
    · obtain ⟨z₀, hz₀K, hz₀_min⟩ :=
        hK_sub_cpt.exists_isMinOn hKne (hu₁_cont.mono (fun z hz ↦ hz.1))
      have hz₀Ω : z₀ ∈ Ω := by
        by_contra hnot
        have hd0 := hz₀K.2
        rw [Metric.boundaryDist_eq_zero_of_notMem hnot] at hd0
        linarith
      exact ⟨u₁ z₀, hu₁_pos z₀ hz₀Ω, fun z hz ↦ hz₀_min hz⟩
    · rw [not_nonempty_iff_eq_empty] at hKne
      exact ⟨1, zero_lt_one, fun z hz ↦ by rw [hKne] at hz; exact False.elim hz⟩
  let ε_sub : ℝ := 1 / (2 * M₀ + 2)
  let α_lo : ℝ := min ε_sub (m_sub / (c₂ * δ_sub + 1))
  have hα_lo_pos : 0 < α_lo := lt_min (by positivity) (by positivity)
  have h_lo_strip : ∀ x ∈ Metric.boundaryStrip Ω (δ_sub / 2),
      (α_lo * (c₁ / 2)) * Metric.boundaryDist Ω x ≤ u₁ x := by
    let v_sub : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun y ↦ α_lo * ρ_tilde y - (α_lo * M_q) * ρ_tilde y ^ 2
    have hS_sub_W : closure (Metric.boundaryStrip Ω (δ_sub / 2)) ⊆ W :=
      (closure_mono (Metric.boundaryStrip_mono_right Ω
        ((half_lt_self hδ_sub_pos).le.trans hδ_sub_le))).trans hclW
    have hw_cont : ContinuousOn (fun y ↦ v_sub y - u₁ y)
        (closure (Metric.boundaryStrip Ω (δ_sub / 2))) :=
      (((hρ_cd.continuousOn.const_mul α_lo).sub
        ((hρ_cd.continuousOn.pow 2).const_mul (α_lo * M_q))).mono hS_sub_W).sub
        (hu₁_cont.mono (closure_mono (Metric.boundaryStrip_subset Ω _)))
    have hcomp := le_on_boundaryStrip_half_of_laplacian_le hΩ hδ_sub_pos hw_cont
      (fun x hx ↦ (laplacian_collar_quad hΩ hW hclW hρ_cd hstrip
        (Metric.boundaryStrip_mono_right Ω hδ_sub_le hx) _ _).1.sub
        (hu₁_cd.contDiffAt (hΩ.isOpen.mem_nhds (Metric.boundaryStrip_subset Ω _ hx))))
      (fun x hx ↦ by
        have hx₀ := Metric.boundaryStrip_mono_right Ω hδ_sub_le hx
        obtain ⟨hcd1, hlap1⟩ :=
          laplacian_collar_quad hΩ hW hclW hρ_cd hstrip hx₀ α_lo (α_lo * M_q)
        have hcd2 : ContDiffAt ℝ 2 u₁ x :=
          hu₁_cd.contDiffAt (hΩ.isOpen.mem_nhds (Metric.boundaryStrip_subset Ω _ hx))
        obtain ⟨hρ_lo, hρ_hi, _, _, hΔ_hi⟩ := hstrip x hx₀
        have hρ_nn : 0 ≤ ρ_tilde x :=
          (mul_nonneg hc₁.le (Metric.boundaryDist_nonneg Ω x)).trans hρ_lo
        have hρ_le_δ : 2 * M_q * ρ_tilde x ≤ 1 := by
          have h1 : ρ_tilde x ≤ c₂ * δ_sub :=
            hρ_hi.trans (mul_le_mul_of_nonneg_left (Metric.mem_boundaryStrip_iff.mp hx).2.le hc₂.le)
          have h2 : δ_sub ≤ 1 / (2 * c₂ * M_q + 1) := min_le_right _ _
          calc 2 * M_q * ρ_tilde x ≤ (2 * c₂ * M_q) * δ_sub := by nlinarith
            _ ≤ (2 * c₂ * M_q) * (1 / (2 * c₂ * M_q + 1)) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
        have hlap_v : -Δ v_sub x ≤ 1 := by
          rw [hlap1]
          have h1 : 2 * (α_lo * M_q) * ‖∇ ρ_tilde x‖ ^ 2 ≤ α_lo * (1 / 2) := by
            calc 2 * (α_lo * M_q) * ‖∇ ρ_tilde x‖ ^ 2 ≤ 2 * (α_lo * M_q) * c₄ ^ 2 := by gcongr
              _ = α_lo * ((2 * c₄ ^ 2) / (4 * c₄ ^ 2 + 2 * M₀ + 1)) := by dsimp [M_q]; ring
              _ ≤ α_lo * (1 / 2) := mul_le_mul_of_nonneg_left
                  (by rw [div_le_div_iff₀ (by positivity) two_pos]; linarith) hα_lo_pos.le
          have h2 : (2 * (α_lo * M_q) * ρ_tilde x - α_lo) * Δ ρ_tilde x ≤ α_lo * M₀ := by
            have habs : |2 * (α_lo * M_q) * ρ_tilde x - α_lo| ≤ α_lo := by
              set p := 2 * M_q * ρ_tilde x
              have hp_nn : 0 ≤ p := mul_nonneg (by positivity) hρ_nn
              have hfac : 2 * (α_lo * M_q) * ρ_tilde x = α_lo * p := by dsimp [p]; ring
              rw [hfac, abs_le]; constructor <;> nlinarith
            calc (2 * (α_lo * M_q) * ρ_tilde x - α_lo) * Δ ρ_tilde x
                ≤ |2 * (α_lo * M_q) * ρ_tilde x - α_lo| * |Δ ρ_tilde x| :=
                  (le_abs_self _).trans_eq (abs_mul _ _)
              _ ≤ α_lo * M₀ := mul_le_mul habs hΔ_hi (abs_nonneg _) hα_lo_pos.le
          have h3 : α_lo ≤ 1 / (2 * M₀ + 2) := min_le_left _ _
          have hne : 2 * M₀ + 2 ≠ 0 := by positivity
          have h4 : α_lo * (1 / 2 + M₀) ≤ 1 / 2 := by
            calc α_lo * (1 / 2 + M₀) ≤ (1 / (2 * M₀ + 2)) * (1 / 2 + M₀) :=
                  mul_le_mul_of_nonneg_right h3 (by positivity)
              _ = (2 * M₀ + 1) / (2 * (2 * M₀ + 2)) := by field_simp [hne]; ring
              _ ≤ (2 * M₀ + 2) / (2 * (2 * M₀ + 2)) := by gcongr; linarith
              _ = 1 / 2 := by field_simp [hne]
          linarith
        have hdiff_eq : (fun y ↦ v_sub y - u₁ y) = v_sub + (fun y ↦ (-1 : ℝ) • u₁ y) := by
          ext y; simp [sub_eq_add_neg]
        have hs_u1 := laplacian_smul (-1 : ℝ) hcd2
        change Δ (fun y ↦ (-1 : ℝ) • u₁ y) x = (-1 : ℝ) • Δ u₁ x at hs_u1
        have hlu1 : Δ u₁ x = -1 := by
          linarith [hu₁_lap x (Metric.boundaryStrip_subset Ω _ hx)]
        rw [hdiff_eq, hcd1.laplacian_add (hcd2.const_smul (-1)), hs_u1, smul_eq_mul, hlu1]
        linarith)
      (fun z hz ↦ by simp [v_sub, hρ_fr z hz, hu₁_fr z hz])
      (fun z hzΩ hzd ↦ by
        have hz₀ : z ∈ Metric.boundaryStrip Ω δ₀ :=
          Metric.mem_boundaryStrip_iff.mpr ⟨hzΩ, by linarith [half_lt_self hδ_sub_pos]⟩
        obtain ⟨_, hρ_hi, _, _, _⟩ := hstrip z hz₀
        set r := ρ_tilde z
        have hr_le : r ≤ c₂ * δ_sub :=
          hρ_hi.trans (mul_le_mul_of_nonneg_left (by linarith [half_lt_self hδ_sub_pos]) hc₂.le)
        have hv_le : v_sub z ≤ m_sub := by
          rw [show v_sub z = α_lo * r - α_lo * M_q * r ^ 2 from rfl]
          have hsub_nn : 0 ≤ α_lo * M_q * r ^ 2 := by positivity
          calc α_lo * r - α_lo * M_q * r ^ 2 ≤ α_lo * r := by linarith
            _ ≤ α_lo * (c₂ * δ_sub) := mul_le_mul_of_nonneg_left hr_le hα_lo_pos.le
            _ ≤ (m_sub / (c₂ * δ_sub + 1)) * (c₂ * δ_sub) :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
            _ ≤ m_sub := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
        linarith [hm_sub_le z ⟨subset_closure hzΩ, hzd⟩])
    intro x hx
    have hx₀ : x ∈ Metric.boundaryStrip Ω δ₀ :=
      Metric.boundaryStrip_mono_right Ω ((half_lt_self hδ_sub_pos).le.trans hδ_sub_le) hx
    obtain ⟨hρ_lo, hρ_hi, _, _, _⟩ := hstrip x hx₀
    have hρ_nn : 0 ≤ ρ_tilde x :=
      (mul_nonneg hc₁.le (Metric.boundaryDist_nonneg Ω x)).trans hρ_lo
    set r := ρ_tilde x
    have hMq_ρ : M_q * r ≤ 1 / 2 := by
      have h1 : r ≤ c₂ * δ_sub :=
        hρ_hi.trans (mul_le_mul_of_nonneg_left
          ((Metric.mem_boundaryStrip_iff.mp hx).2.le.trans (half_lt_self hδ_sub_pos).le) hc₂.le)
      have h2 : δ_sub ≤ 1 / (2 * c₂ * M_q + 1) := min_le_right _ _
      calc M_q * r ≤ (c₂ * M_q) * δ_sub := by nlinarith
        _ ≤ (c₂ * M_q) * (1 / (2 * c₂ * M_q + 1)) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ 1 / 2 := by rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]; linarith
    have hv_ge : (α_lo * (c₁ / 2)) * Metric.boundaryDist Ω x ≤ v_sub x := by
      rw [show v_sub x = α_lo * r - α_lo * M_q * r ^ 2 from rfl]
      have hprod_nn : 0 ≤ α_lo * r := mul_nonneg hα_lo_pos.le hρ_nn
      calc (α_lo * (c₁ / 2)) * Metric.boundaryDist Ω x
          = α_lo * (1 / 2) * (c₁ * Metric.boundaryDist Ω x) := by ring
        _ ≤ α_lo * (1 / 2) * r := mul_le_mul_of_nonneg_left hρ_lo (by positivity)
        _ ≤ α_lo * (1 - M_q * r) * r := by nlinarith
        _ = α_lo * r - α_lo * M_q * r ^ 2 := by ring
    linarith [hcomp x hx]
  let K_int : Set (EuclideanSpace ℝ (Fin N)) :=
    {z ∈ closure Ω | δ_sub / 2 ≤ Metric.boundaryDist Ω z}
  have hK_int_cpt : IsCompact K_int :=
    hΩ.isCompact_closure.inter_right (isClosed_Ici.preimage (Metric.continuous_boundaryDist Ω))
  have hK_int_Ω : K_int ⊆ Ω := by
    intro z ⟨_, hzd⟩
    by_contra hnot
    rw [Metric.boundaryDist_eq_zero_of_notMem hnot] at hzd
    linarith
  obtain ⟨m_int, hm_int_pos, hm_int_le⟩ : ∃ m_int > 0, ∀ z ∈ K_int, m_int ≤ u₁ z := by
    by_cases hKne : K_int.Nonempty
    · obtain ⟨z₀, hz₀K, hz₀_min⟩ :=
        hK_int_cpt.exists_isMinOn hKne (hu₁_cont.mono (fun z hz ↦ hz.1))
      exact ⟨u₁ z₀, hu₁_pos z₀ (hK_int_Ω hz₀K), fun z hz ↦ hz₀_min hz⟩
    · rw [not_nonempty_iff_eq_empty] at hKne
      exact ⟨1, zero_lt_one, fun z hz ↦ by rw [hKne] at hz; exact False.elim hz⟩
  let c_lo : ℝ := min (α_lo * (c₁ / 2)) (m_int / D)
  refine ⟨c_lo, lt_min (by positivity) (by positivity), fun x hxΩ ↦ ?_⟩
  have hd_pos : 0 < Metric.boundaryDist Ω x :=
    Metric.boundaryDist_pos_of_isOpen hΩ.isOpen hΩ.compl_nonempty hxΩ
  have hd_le_D : Metric.boundaryDist Ω x ≤ D :=
    (Metric.boundaryDist_le_diam_of_isBounded hΩ.isBounded hxΩ).trans (by dsimp [D]; linarith)
  by_cases hx_s : x ∈ Metric.boundaryStrip Ω (δ_sub / 2)
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hd_pos.le).trans (h_lo_strip x hx_s)
  · have hd_ge : δ_sub / 2 ≤ Metric.boundaryDist Ω x := by
      by_contra hlt; exact hx_s (Metric.mem_boundaryStrip_iff.mpr ⟨hxΩ, not_le.mp hlt⟩)
    calc c_lo * Metric.boundaryDist Ω x ≤ (m_int / D) * D :=
          mul_le_mul (min_le_right _ _) hd_le_D hd_pos.le (by positivity)
      _ = m_int := div_mul_cancel₀ _ hD_pos.ne'
      _ ≤ u₁ x := hm_int_le x ⟨subset_closure hxΩ, hd_ge⟩

private lemma exists_dirichletGreenOp_one_upper_bound {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {u₁ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu₁_cd : ContDiffOn ℝ 2 u₁ Ω) (hu₁_cont : ContinuousOn u₁ (closure Ω))
    (hu₁_fr : ∀ z ∈ frontier Ω, u₁ z = 0) (hu₁_lap : ∀ x ∈ Ω, -Δ u₁ x = 1) :
    ∃ c_hi > 0, ∀ x ∈ Ω, u₁ x ≤ c_hi * Metric.boundaryDist Ω x := by
  obtain ⟨δ₀, W, ρ_tilde, c₁, c₂, c₃, c₄, M₀, hδ₀, hW, _, hclW, hρ_cd, hρ_fr,
    hc₁, hc₁₂, hc₃, hc₃₄, hM₀, hstrip⟩ := hΩ.exists_collarDefiningFunction
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  obtain ⟨M₁, hM₁⟩ := (hΩ.isCompact_closure.bddAbove_image hu₁_cont).exists_ge 1
  have hM₁_pos : 0 < M₁ := zero_lt_one.trans_le hM₁.1
  let m_q : ℝ := (M₀ + 1) / c₃ ^ 2
  have hmq_pos : 0 < m_q := by positivity
  have hm_q_eq : m_q = (M₀ + 1) / c₃ ^ 2 := rfl
  let δ_sup : ℝ := min δ₀ (1 / (2 * c₂ * m_q + 1))
  have hδ_sup_pos : 0 < δ_sup := lt_min hδ₀ (by positivity)
  have hδ_sup_le : δ_sup ≤ δ₀ := min_le_left _ _
  have hδ_sup_min : δ_sup ≤ 1 / (2 * c₂ * m_q + 1) := min_le_right _ _
  let A_hi : ℝ := max 1 (M₁ / ((c₁ / 4) * δ_sup))
  have hA_pos : 0 < A_hi := zero_lt_one.trans_le (le_max_left _ _)
  have hA_right : M₁ / ((c₁ / 4) * δ_sup) ≤ A_hi := le_max_right _ _
  have h_hi_strip : ∀ x ∈ Metric.boundaryStrip Ω (δ_sup / 2),
      u₁ x ≤ (A_hi * c₂) * Metric.boundaryDist Ω x := by
    let v_sup : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun y ↦ A_hi * ρ_tilde y - (A_hi * m_q) * ρ_tilde y ^ 2
    have hS_sup_W : closure (Metric.boundaryStrip Ω (δ_sup / 2)) ⊆ W :=
      (closure_mono (Metric.boundaryStrip_mono_right Ω
        ((half_lt_self hδ_sup_pos).le.trans hδ_sup_le))).trans hclW
    have hw_cont : ContinuousOn (fun y ↦ u₁ y - v_sup y)
        (closure (Metric.boundaryStrip Ω (δ_sup / 2))) :=
      (hu₁_cont.mono (closure_mono (Metric.boundaryStrip_subset Ω _))).sub
        (((hρ_cd.continuousOn.const_mul A_hi).sub
          ((hρ_cd.continuousOn.pow 2).const_mul (A_hi * m_q))).mono hS_sup_W)
    have hcomp := le_on_boundaryStrip_half_of_laplacian_le hΩ hδ_sup_pos hw_cont
      (fun x hx ↦ (hu₁_cd.contDiffAt (hΩ.isOpen.mem_nhds (Metric.boundaryStrip_subset Ω _ hx))).sub
        (laplacian_collar_quad hΩ hW hclW hρ_cd hstrip
          (Metric.boundaryStrip_mono_right Ω hδ_sup_le hx) _ _).1)
      (fun x hx ↦ by
        have hx₀ := Metric.boundaryStrip_mono_right Ω hδ_sup_le hx
        obtain ⟨hcd1, hlap1⟩ :=
          laplacian_collar_quad hΩ hW hclW hρ_cd hstrip hx₀ A_hi (A_hi * m_q)
        have hcd2 : ContDiffAt ℝ 2 u₁ x :=
          hu₁_cd.contDiffAt (hΩ.isOpen.mem_nhds (Metric.boundaryStrip_subset Ω _ hx))
        obtain ⟨hρ_lo, hρ_hi, hg_lo, _, hΔ_hi⟩ := hstrip x hx₀
        have hρ_nn : 0 ≤ ρ_tilde x :=
          (mul_nonneg hc₁.le (Metric.boundaryDist_nonneg Ω x)).trans hρ_lo
        have hρ_le_δ : 2 * m_q * ρ_tilde x ≤ 1 := by
          have h1 : ρ_tilde x ≤ c₂ * δ_sup :=
            hρ_hi.trans (mul_le_mul_of_nonneg_left (Metric.mem_boundaryStrip_iff.mp hx).2.le hc₂.le)
          calc 2 * m_q * ρ_tilde x ≤ (2 * c₂ * m_q) * δ_sup := by nlinarith
            _ ≤ (2 * c₂ * m_q) * (1 / (2 * c₂ * m_q + 1)) :=
                mul_le_mul_of_nonneg_left hδ_sup_min (by positivity)
            _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
        have hlap_v : 1 ≤ -Δ v_sup x := by
          rw [hlap1]
          have h1 : 2 * (A_hi * m_q) * c₃ ^ 2 ≤ 2 * (A_hi * m_q) * ‖∇ ρ_tilde x‖ ^ 2 := by gcongr
          have h2 : 2 * (A_hi * m_q) * c₃ ^ 2 = A_hi * (2 * M₀ + 2) := by
            rw [hm_q_eq]; field_simp [hc₃.ne']
          have h3 : -(A_hi * (2 * M₀)) ≤ (2 * (A_hi * m_q) * ρ_tilde x - A_hi) * Δ ρ_tilde x := by
            set p := 2 * m_q * ρ_tilde x
            have hp_nn : 0 ≤ p := mul_nonneg (by positivity) hρ_nn
            have hfac : 2 * (A_hi * m_q) * ρ_tilde x = A_hi * p := by dsimp [p]; ring
            have habs : |2 * (A_hi * m_q) * ρ_tilde x - A_hi| ≤ 2 * A_hi := by
              rw [hfac, abs_le]; constructor <;> nlinarith
            have hprod := mul_le_mul habs hΔ_hi (abs_nonneg _) (by positivity)
            rw [← abs_mul] at hprod
            linarith [(abs_le.mp hprod).1]
          nlinarith [le_max_left (1 : ℝ) (M₁ / ((c₁ / 4) * δ_sup))]
        have hdiff_eq : (fun y ↦ u₁ y - v_sup y) = u₁ + (fun y ↦ (-1 : ℝ) • v_sup y) := by
          ext y; simp [sub_eq_add_neg]
        have hs_v := laplacian_smul (-1 : ℝ) hcd1
        change Δ (fun y ↦ (-1 : ℝ) • v_sup y) x = (-1 : ℝ) • Δ v_sup x at hs_v
        have hlu1 : Δ u₁ x = -1 := by
          linarith [hu₁_lap x (Metric.boundaryStrip_subset Ω _ hx)]
        rw [hdiff_eq, hcd2.laplacian_add (hcd1.const_smul (-1)), hs_v, smul_eq_mul, hlu1]
        linarith)
      (fun z hz ↦ by simp [v_sup, hρ_fr z hz, hu₁_fr z hz])
      (fun z hzΩ hzd ↦ by
        have hz₀ : z ∈ Metric.boundaryStrip Ω δ₀ :=
          Metric.mem_boundaryStrip_iff.mpr ⟨hzΩ, by linarith [half_lt_self hδ_sup_pos]⟩
        obtain ⟨hρ_lo, hρ_hi, _, _, _⟩ := hstrip z hz₀
        have hρ_nn : 0 ≤ ρ_tilde z :=
          (mul_nonneg hc₁.le (Metric.boundaryDist_nonneg Ω z)).trans hρ_lo
        set r := ρ_tilde z
        have hr_le : r ≤ c₂ * δ_sup :=
          hρ_hi.trans (mul_le_mul_of_nonneg_left (by linarith [half_lt_self hδ_sup_pos]) hc₂.le)
        have hmq_ρ : m_q * r ≤ 1 / 2 := by
          calc m_q * r ≤ (c₂ * m_q) * δ_sup := by nlinarith
            _ ≤ (c₂ * m_q) * (1 / (2 * c₂ * m_q + 1)) :=
                mul_le_mul_of_nonneg_left hδ_sup_min (by positivity)
            _ ≤ 1 / 2 := by rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]; linarith
        have hden_ne : (c₁ / 4) * δ_sup ≠ 0 := by positivity
        have hv_ge : M₁ ≤ v_sup z := by
          rw [show v_sup z = A_hi * r - A_hi * m_q * r ^ 2 from rfl]
          have hprod_nn : 0 ≤ A_hi * r := mul_nonneg hA_pos.le hρ_nn
          calc M₁ = (M₁ / ((c₁ / 4) * δ_sup)) * ((c₁ / 4) * δ_sup) :=
                (div_mul_cancel₀ _ hden_ne).symm
            _ ≤ A_hi * ((c₁ / 4) * δ_sup) :=
                mul_le_mul_of_nonneg_right hA_right (by positivity)
            _ = A_hi * (1 / 2) * (c₁ * (δ_sup / 2)) := by ring
            _ ≤ A_hi * (1 / 2) * r :=
                mul_le_mul_of_nonneg_left (hzd ▸ hρ_lo) (by positivity)
            _ ≤ A_hi * (1 - m_q * r) * r := by nlinarith
            _ = A_hi * r - A_hi * m_q * r ^ 2 := by ring
        linarith [hM₁.2 (u₁ z) ⟨z, subset_closure hzΩ, rfl⟩])
    intro x hx
    have hx₀ : x ∈ Metric.boundaryStrip Ω δ₀ :=
      Metric.boundaryStrip_mono_right Ω ((half_lt_self hδ_sup_pos).le.trans hδ_sup_le) hx
    obtain ⟨_, hρ_hi, _, _, _⟩ := hstrip x hx₀
    have hv_le : v_sup x ≤ (A_hi * c₂) * Metric.boundaryDist Ω x := by
      have hquad_nn : 0 ≤ A_hi * m_q * ρ_tilde x ^ 2 := by positivity
      calc v_sup x ≤ A_hi * ρ_tilde x := by dsimp [v_sup]; linarith
        _ ≤ A_hi * (c₂ * Metric.boundaryDist Ω x) := mul_le_mul_of_nonneg_left hρ_hi hA_pos.le
        _ = (A_hi * c₂) * Metric.boundaryDist Ω x := by ring
    linarith [hcomp x hx]
  let c_hi : ℝ := max (A_hi * c₂) (M₁ / (δ_sup / 2))
  refine ⟨c_hi, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun x hxΩ ↦ ?_⟩
  by_cases hx_s : x ∈ Metric.boundaryStrip Ω (δ_sup / 2)
  · exact (h_hi_strip x hx_s).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Metric.boundaryDist_nonneg Ω x))
  · have hd_ge : δ_sup / 2 ≤ Metric.boundaryDist Ω x := by
      by_contra hlt; exact hx_s (Metric.mem_boundaryStrip_iff.mpr ⟨hxΩ, not_le.mp hlt⟩)
    calc u₁ x ≤ M₁ := hM₁.2 (u₁ x) ⟨x, subset_closure hxΩ, rfl⟩
      _ = (M₁ / (δ_sup / 2)) * (δ_sup / 2) := (div_mul_cancel₀ _ (by positivity)).symm
      _ ≤ c_hi * Metric.boundaryDist Ω x :=
          mul_le_mul (le_max_right _ _) hd_ge (by positivity) (by positivity)

/-- **Two-sided linear boundary bounds for `dirichletGreenOp N Ω 1`**: on a bounded `C²` domain
`Ω ⊆ ℝ^N` (`1 ≤ N`), `c_lo * ρ(x) ≤ dirichletGreenOp N Ω 1 x ≤ c_hi * ρ(x)` for all `x ∈ Ω`. -/
theorem IsC2Domain.exists_dirichletGreenOp_one_linear_bounds {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω) :
    ∃ (c_lo c_hi : ℝ), 0 < c_lo ∧ c_lo ≤ c_hi ∧
      ∀ x ∈ Ω, c_lo * Metric.boundaryDist Ω x ≤ dirichletGreenOp N Ω (fun _ ↦ 1) x ∧
        dirichletGreenOp N Ω (fun _ ↦ 1) x ≤ c_hi * Metric.boundaryDist Ω x := by
  obtain ⟨u₁, hu₁_cd, hu₁_cont, hu₁_fr, hu₁_lap, hu₁_rep⟩ := exists_classical_torsion_poisson hΩ
  have hu₁_pos : ∀ z ∈ Ω, 0 < u₁ z := fun z hz ↦ by
    rw [hu₁_rep z (subset_closure hz)]
    exact dirichletGreenOp_pos_of_continuousOn_pos hΩ (fun _ _ ↦ zero_lt_one) hz
      ((integrableOn_boundaryGreenKernel_one hΩ hz).congr_fun
        (fun y _ ↦ (mul_one _).symm) hΩ.isOpen.measurableSet)
  obtain ⟨c_lo, hc_lo_pos, h_lo_bound⟩ :=
    exists_dirichletGreenOp_one_lower_bound hΩ hu₁_cd hu₁_cont hu₁_fr hu₁_lap hu₁_pos
  obtain ⟨c_hi0, _, h_hi_bound⟩ :=
    exists_dirichletGreenOp_one_upper_bound hΩ hu₁_cd hu₁_cont hu₁_fr hu₁_lap
  let c_hi : ℝ := max (c_lo + 1) c_hi0
  refine ⟨c_lo, c_hi, hc_lo_pos, by linarith [le_max_left (c_lo + 1) c_hi0], fun x hxΩ ↦ ?_⟩
  rw [← hu₁_rep x (subset_closure hxΩ)]
  exact ⟨h_lo_bound x hxΩ, (h_hi_bound x hxΩ).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Metric.boundaryDist_nonneg Ω x))⟩

/-- Interior upper bound for `dirichletGreenOp N Ω (fun y ↦ boundaryDist Ω y ^ (τ - 2))`
at points `z ∈ Ω` with `δ_bar ≤ boundaryDist Ω z`. -/
theorem IsC2Domain.exists_dirichletGreenOp_rpow_upper_bound_away_from_frontier {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ2 : τ < 2) {δ_bar : ℝ} (hδ_bar : 0 < δ_bar) :
    ∃ M_int > 0, ∀ z ∈ Ω, δ_bar ≤ Metric.boundaryDist Ω z →
      dirichletGreenOp N Ω (fun y ↦ Metric.boundaryDist Ω y ^ (τ - 2)) z ≤ M_int := by
  obtain ⟨C₀, hC₀_pos, h_kel1, h_kel2, h_kel3⟩ :=
    IsC2Domain.exists_boundaryGreenKernel_kelvin_bound hΩ
  obtain ⟨c_lo1, c_hi1, hc_lo1_pos, hc_le1, h_one_bd⟩ :=
    exists_dirichletGreenOp_one_linear_bounds hΩ
  have hc_hi1_pos : 0 < c_hi1 := hc_lo1_pos.trans_le hc_le1
  let D : ℝ := Metric.diam Ω + 1
  have hD_pos : 0 < D := by linarith [Metric.diam_nonneg (s := Ω)]
  let r₀ : ℝ := δ_bar / 4
  have hr₀_pos : 0 < r₀ := by positivity
  let S₀ : Set (EuclideanSpace ℝ (Fin N)) := Metric.boundaryStrip Ω r₀
  have hS₀_meas : MeasurableSet S₀ := Metric.measurableSet_boundaryStrip hΩ.isOpen.measurableSet r₀
  have hS₀_sub : S₀ ⊆ Ω := Metric.boundaryStrip_subset Ω r₀
  have h_rho_int : IntegrableOn (fun y ↦ Metric.boundaryDist Ω y ^ (τ - 1)) Ω volume :=
    IsC2Domain.integrableOn_boundaryDist_rpow hΩ (by linarith : (-1 : ℝ) < τ - 1)
  let I_strip : ℝ := ∫ y in S₀, Metric.boundaryDist Ω y ^ (τ - 1)
  have hI_strip_nn : 0 ≤ I_strip :=
    setIntegral_nonneg hS₀_meas fun y _ ↦ Real.rpow_nonneg (Metric.boundaryDist_nonneg Ω y) _
  let C_ker : ℝ :=
    max (C₀ + 1) (max (3 * C₀ / r₀ + 1)
      (C₀ * max (r₀ ^ (1 - (N : ℝ))) (D ^ (1 - (N : ℝ))) + 1))
  have hC_ker_pos : 0 < C_ker := lt_of_lt_of_le (by positivity : (0 : ℝ) < C₀ + 1) (le_max_left _ _)
  let M_int : ℝ := C_ker * I_strip + r₀ ^ (τ - 2) * (c_hi1 * D) + 1
  have hM_int_pos : 0 < M_int := by dsimp [M_int]; positivity
  refine ⟨M_int, hM_int_pos, fun z hz hdz ↦ ?_⟩
  have h_far : ∀ y ∈ S₀, r₀ ≤ ‖z - y‖ := by
    intro y hy
    set dz := Metric.boundaryDist Ω z
    set dy := Metric.boundaryDist Ω y
    set dzy := dist z y
    have hlip : dz - dy ≤ dzy := (abs_le.mp (Metric.abs_boundaryDist_sub_le Ω z y)).2
    rw [← dist_eq_norm]
    have hy_lt : dy < r₀ := (Metric.mem_boundaryStrip_iff.mp hy).2
    have hdz4 : 4 * r₀ ≤ dz := by
      have : 4 * r₀ = δ_bar := by dsimp [r₀]; ring
      linarith
    change r₀ ≤ dzy
    linarith [hr₀_pos]
  have hG_strip_bd : ∀ y ∈ S₀, y ≠ z →
      boundaryGreenKernel N Ω z y ≤ C_ker * Metric.boundaryDist Ω y := by
    intro y hy hyz
    have hyΩ : y ∈ Ω := hS₀_sub hy
    have hzy_ge : r₀ ≤ ‖z - y‖ := h_far y hy
    have hdy_nn : 0 ≤ Metric.boundaryDist Ω y := Metric.boundaryDist_nonneg Ω y
    rcases (by omega : N = 1 ∨ N = 2 ∨ 3 ≤ N) with hN1 | hN2 | hN3
    · have h1 := (h_kel1 hN1 hz hyΩ hyz.symm).1
      have hle0 : C₀ ≤ C_ker := by
        have h1' : C₀ + 1 ≤ C_ker := le_max_left _ _
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right hle0 hdy_nn)
    · have hy_le_2r : Metric.boundaryDist Ω y ≤ 2 * ‖z - y‖ := by
        have hy_lt : Metric.boundaryDist Ω y < r₀ := (Metric.mem_boundaryStrip_iff.mp hy).2
        linarith
      have h2 := (h_kel2 hN2 hz hyΩ hyz.symm).2 hy_le_2r
      calc boundaryGreenKernel N Ω z y
          ≤ 3 * C₀ * (Metric.boundaryDist Ω y / ‖z - y‖) := h2
        _ ≤ 3 * C₀ * (Metric.boundaryDist Ω y / r₀) := by gcongr
        _ = (3 * C₀ / r₀) * Metric.boundaryDist Ω y := by ring
        _ ≤ C_ker * Metric.boundaryDist Ω y :=
            mul_le_mul_of_nonneg_right ((by linarith : 3 * C₀ / r₀ ≤ 3 * C₀ / r₀ + 1).trans
              ((le_max_left _ _).trans (le_max_right _ _))) hdy_nn
    · have h3 := (h_kel3 hN3 hz hyΩ hyz.symm).trans
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₀_pos.le)
      have hzy_le_D : ‖z - y‖ ≤ D := by
        rw [← dist_eq_norm]
        exact (Metric.dist_le_diam_of_mem hΩ.isBounded hz hyΩ).trans (by dsimp [D]; linarith)
      have hrpow_le : ‖z - y‖ ^ (1 - (N : ℝ)) ≤
          max (r₀ ^ (1 - (N : ℝ))) (D ^ (1 - (N : ℝ))) := by
        have hexp : 1 - (N : ℝ) ≤ 0 := by
          have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
          linarith
        exact (Real.rpow_le_rpow_of_nonpos hr₀_pos hzy_ge hexp).trans (le_max_left _ _)
      calc boundaryGreenKernel N Ω z y
          ≤ C₀ * (Metric.boundaryDist Ω y * ‖z - y‖ ^ (1 - (N : ℝ))) := h3
        _ ≤ C₀ * (Metric.boundaryDist Ω y *
              max (r₀ ^ (1 - (N : ℝ))) (D ^ (1 - (N : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_le hdy_nn) hC₀_pos.le
        _ = (C₀ * max (r₀ ^ (1 - (N : ℝ))) (D ^ (1 - (N : ℝ)))) * Metric.boundaryDist Ω y := by ring
        _ ≤ C_ker * Metric.boundaryDist Ω y := by
            have hle1 : C₀ * max (r₀ ^ (1 - (N : ℝ))) (D ^ (1 - (N : ℝ))) + 1 ≤ C_ker :=
              (le_max_right _ _).trans (le_max_right _ _)
            exact mul_le_mul_of_nonneg_right (by linarith) hdy_nn
  have hint_all := integrableOn_boundaryGreenKernel_mul_boundaryDist_rpow hΩ hτ0 hτ2 hz
  have hunion : S₀ ∪ (Ω \ S₀) = Ω := union_sdiff_cancel hS₀_sub
  have h_int_eq : ∫ y in Ω, boundaryGreenKernel N Ω z y * Metric.boundaryDist Ω y ^ (τ - 2) =
      ∫ y in S₀ ∪ (Ω \ S₀), boundaryGreenKernel N Ω z y * Metric.boundaryDist Ω y ^ (τ - 2) := by
    rw [hunion]
  rw [dirichletGreenOp_apply, h_int_eq,
    setIntegral_union disjoint_sdiff_self_right (hΩ.isOpen.measurableSet.diff hS₀_meas)
      (hint_all.mono_set hS₀_sub) (hint_all.mono_set sdiff_subset)]
  have h1 : ∫ y in S₀, boundaryGreenKernel N Ω z y * Metric.boundaryDist Ω y ^ (τ - 2) ≤
      C_ker * I_strip := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hint_all.mono_set hS₀_sub)
      ((h_rho_int.mono_set hS₀_sub).const_mul C_ker) hS₀_meas fun y hy ↦ ?_
    have hd_pos : 0 < Metric.boundaryDist Ω y :=
      Metric.boundaryDist_pos_of_isOpen hΩ.isOpen hΩ.compl_nonempty (hS₀_sub hy)
    by_cases hyz : y = z
    · subst hyz
      rw [boundaryGreenKernel_self, zero_mul]
      exact mul_nonneg hC_ker_pos.le (Real.rpow_nonneg hd_pos.le _)
    · calc boundaryGreenKernel N Ω z y * Metric.boundaryDist Ω y ^ (τ - 2)
          ≤ (C_ker * Metric.boundaryDist Ω y) * Metric.boundaryDist Ω y ^ (τ - 2) :=
            mul_le_mul_of_nonneg_right (hG_strip_bd y hy hyz) (Real.rpow_nonneg hd_pos.le _)
        _ = C_ker * (Metric.boundaryDist Ω y ^ (1 : ℝ) * Metric.boundaryDist Ω y ^ (τ - 2)) := by
            rw [Real.rpow_one]; ring
        _ = C_ker * Metric.boundaryDist Ω y ^ (τ - 1) := by
            rw [← Real.rpow_add hd_pos]; congr 2; ring
  have h2 : ∫ y in Ω \ S₀, boundaryGreenKernel N Ω z y * Metric.boundaryDist Ω y ^ (τ - 2) ≤
      r₀ ^ (τ - 2) * (c_hi1 * D) := by
    have hsub1 : ∫ y in Ω \ S₀, boundaryGreenKernel N Ω z y * Metric.boundaryDist Ω y ^ (τ - 2) ≤
        ∫ y in Ω \ S₀, r₀ ^ (τ - 2) * boundaryGreenKernel N Ω z y := by
      refine setIntegral_mono_on (hint_all.mono_set sdiff_subset)
        (((integrableOn_boundaryGreenKernel_one hΩ hz).mono_set sdiff_subset).const_mul _)
        (hΩ.isOpen.measurableSet.diff hS₀_meas) fun y hy ↦ ?_
      have hd_ge : r₀ ≤ Metric.boundaryDist Ω y := by
        by_contra hlt; exact hy.2 (Metric.mem_boundaryStrip_iff.mpr ⟨hy.1, not_le.mp hlt⟩)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hr₀_pos hd_ge (by linarith))
        (boundaryGreenKernel_nonneg hΩ z y)
    have hsub2 : ∫ y in Ω \ S₀, r₀ ^ (τ - 2) * boundaryGreenKernel N Ω z y ≤
        ∫ y in Ω, r₀ ^ (τ - 2) * boundaryGreenKernel N Ω z y :=
      setIntegral_mono_set ((integrableOn_boundaryGreenKernel_one hΩ hz).const_mul _)
        (Eventually.of_forall fun y ↦ mul_nonneg (Real.rpow_nonneg hr₀_pos.le _)
          (boundaryGreenKernel_nonneg hΩ z y)) sdiff_subset.eventuallySubset
    have hsub3 : ∫ y in Ω, r₀ ^ (τ - 2) * boundaryGreenKernel N Ω z y =
        r₀ ^ (τ - 2) * dirichletGreenOp N Ω (fun _ ↦ 1) z := by
      rw [integral_const_mul, dirichletGreenOp_apply]
      congr 1
      exact setIntegral_congr_fun hΩ.isOpen.measurableSet fun y _ ↦ by ring
    have hdz_le_D : Metric.boundaryDist Ω z ≤ D :=
      (Metric.boundaryDist_le_diam_of_isBounded hΩ.isBounded hz).trans (by dsimp [D]; linarith)
    calc ∫ y in Ω \ S₀, boundaryGreenKernel N Ω z y * Metric.boundaryDist Ω y ^ (τ - 2)
        ≤ r₀ ^ (τ - 2) * dirichletGreenOp N Ω (fun _ ↦ 1) z := hsub1.trans (hsub2.trans_eq hsub3)
      _ ≤ r₀ ^ (τ - 2) * (c_hi1 * D) :=
          mul_le_mul_of_nonneg_left
            ((h_one_bd z hz).2.trans (mul_le_mul_of_nonneg_left hdz_le_D hc_hi1_pos.le))
            (Real.rpow_nonneg hr₀_pos.le _)
  dsimp [M_int]
  linarith

/-- Regularity and upper bound on `-Δ` of the shifted logarithmic barrier
`y ↦ (ρ_tilde y + a_ε) * Real.log (1 / (ρ_tilde y + a_ε)) - a_ε * Real.log (1 / a_ε)`. -/
theorem neg_laplacian_shifted_log_le {N : ℕ} {ρ_tilde : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hρ : ContDiffAt ℝ 2 ρ_tilde x)
    {a_ε : ℝ} (ha : 0 < a_ε) (hρ_nn : 0 ≤ ρ_tilde x) (hρ_lt1 : ρ_tilde x + a_ε < 1)
    {c₄ M₀ : ℝ} (hg_hi : ‖∇ ρ_tilde x‖ ≤ c₄) (hΔ_hi : |Δ ρ_tilde x| ≤ M₀) :
    ContDiffAt ℝ 2
        (fun y ↦ (ρ_tilde y + a_ε) * Real.log (1 / (ρ_tilde y + a_ε)) -
          a_ε * Real.log (1 / a_ε)) x ∧
      -Δ (fun y ↦ (ρ_tilde y + a_ε) * Real.log (1 / (ρ_tilde y + a_ε)) -
          a_ε * Real.log (1 / a_ε)) x ≤
        (c₄ ^ 2 + 2 * M₀) / (ρ_tilde x + a_ε) := by
  let g : ℝ → ℝ := fun t ↦ (t + a_ε) * Real.log (1 / (t + a_ε)) - a_ε * Real.log (1 / a_ε)
  have hs_pos : 0 < ρ_tilde x + a_ε := by linarith
  have hg_cd : ContDiffAt ℝ 2 g (ρ_tilde x) := by
    have h1 : ContDiffAt ℝ 2 (fun t : ℝ ↦ t + a_ε) (ρ_tilde x) :=
      contDiffAt_id.add contDiffAt_const
    have h2 : ContDiffAt ℝ 2 (fun t : ℝ ↦ Real.log (1 / (t + a_ε))) (ρ_tilde x) :=
      ContDiffAt.comp (g := Real.log) (f := fun t : ℝ ↦ 1 / (t + a_ε)) (ρ_tilde x)
        (Real.contDiffAt_log.mpr (one_div_ne_zero hs_pos.ne'))
        (contDiffAt_const.div h1 hs_pos.ne')
    exact (h1.mul h2).sub contDiffAt_const
  have hg_deriv : ∀ t : ℝ, 0 < t + a_ε →
      deriv g t = Real.log (1 / (t + a_ε)) - 1 := by
    intro t ht
    have hd1 : HasDerivAt (fun s : ℝ ↦ s + a_ε) 1 t := (hasDerivAt_id t).add_const a_ε
    have hd2 : HasDerivAt (fun s : ℝ ↦ 1 / (s + a_ε)) (-1 / (t + a_ε) ^ 2) t :=
      ((hasDerivAt_const t (1 : ℝ)).div hd1 ht.ne').congr_deriv (by ring)
    have hd3 : HasDerivAt (fun s : ℝ ↦ Real.log (1 / (s + a_ε))) (-1 / (t + a_ε)) t := by
      have hcomp := (Real.hasDerivAt_log (one_div_ne_zero ht.ne')).comp t hd2
      exact hcomp.congr_deriv (by field_simp [ht.ne'])
    have hprod := (hd1.mul hd3).sub_const (a_ε * Real.log (1 / a_ε))
    exact hprod.deriv.trans (by field_simp [ht.ne']; ring)
  have hg_deriv2 : deriv (deriv g) (ρ_tilde x) = -1 / (ρ_tilde x + a_ε) := by
    have hev : deriv g =ᶠ[𝓝 (ρ_tilde x)] fun t : ℝ ↦ Real.log (1 / (t + a_ε)) - 1 := by
      have hopen : IsOpen {t : ℝ | 0 < t + a_ε} :=
        isOpen_lt continuous_const (continuous_id.add continuous_const)
      filter_upwards [hopen.mem_nhds hs_pos] with t ht
      exact hg_deriv t ht
    rw [hev.deriv_eq]
    have hd1 :
        HasDerivAt (fun s : ℝ ↦ 1 / (s + a_ε)) (-1 / (ρ_tilde x + a_ε) ^ 2) (ρ_tilde x) :=
      ((hasDerivAt_const (ρ_tilde x) (1 : ℝ)).div ((hasDerivAt_id (ρ_tilde x)).add_const a_ε)
        hs_pos.ne').congr_deriv (by simp)
    have hcomp :=
      ((Real.hasDerivAt_log (one_div_ne_zero hs_pos.ne')).comp (ρ_tilde x) hd1).sub_const 1
    exact hcomp.deriv.trans (by field_simp [hs_pos.ne'])
  have hcomp_cd : ContDiffAt ℝ 2 (g ∘ ρ_tilde) x := hg_cd.comp x hρ
  have hlap_eq : -Δ (g ∘ ρ_tilde) x =
      (1 / (ρ_tilde x + a_ε)) * ‖∇ ρ_tilde x‖ ^ 2 +
        (1 - Real.log (1 / (ρ_tilde x + a_ε))) * Δ ρ_tilde x := by
    rw [hg_cd.laplacian_comp hρ, hg_deriv (ρ_tilde x) hs_pos, hg_deriv2]
    ring
  set s_inv := 1 / (ρ_tilde x + a_ε)
  set L := Real.log s_inv
  have h1s_gt1 : 1 < s_inv := (one_lt_div hs_pos).mpr hρ_lt1
  have hlog_pos : 0 < L := Real.log_pos h1s_gt1
  have hlog_le : L ≤ s_inv := by
    linarith [Real.log_le_sub_one_of_pos (one_div_pos.mpr hs_pos)]
  have h_coeff_abs : |1 - L| ≤ 2 * s_inv := by
    rw [abs_le]; constructor <;> linarith
  have hterm1 : s_inv * ‖∇ ρ_tilde x‖ ^ 2 ≤ c₄ ^ 2 * s_inv := by
    calc s_inv * ‖∇ ρ_tilde x‖ ^ 2 ≤ s_inv * c₄ ^ 2 := by gcongr
      _ = c₄ ^ 2 * s_inv := by ring
  have hterm2 : (1 - L) * Δ ρ_tilde x ≤ (2 * M₀) * s_inv := by
    calc (1 - L) * Δ ρ_tilde x
        ≤ |1 - L| * |Δ ρ_tilde x| := (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ (2 * s_inv) * M₀ := mul_le_mul h_coeff_abs hΔ_hi (abs_nonneg _) (by positivity)
      _ = (2 * M₀) * s_inv := by ring
  refine ⟨hcomp_cd, ?_⟩
  change -Δ (g ∘ ρ_tilde) x ≤ (c₄ ^ 2 + 2 * M₀) / (ρ_tilde x + a_ε)
  rw [hlap_eq]
  have hrhs : (c₄ ^ 2 + 2 * M₀) / (ρ_tilde x + a_ε) = c₄ ^ 2 * s_inv + (2 * M₀) * s_inv := by
    dsimp [s_inv]; ring
  linarith

/-- **Power-weight Green potential upper bounds for `τ ≠ 1`**: on a bounded `C²` domain
`Ω ⊆ ℝ^N` (`1 ≤ N`), for every `τ ∈ (0, 2) \ {1}`, there exists `c_τ > 1` such that for every
`x ∈ Ω`, `(1 / c_τ) * Metric.boundaryDist Ω x ≤
dirichletGreenOp N Ω (fun y ↦ Metric.boundaryDist Ω y ^ (τ - 2)) x ≤
c_τ * powerWeightProfile N Ω τ x`. -/
theorem IsC2Domain.exists_dirichletGreenOp_rpow_upper_bound_of_ne_one {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ2 : τ < 2) (hτ_ne1 : τ ≠ 1) :
    ∃ c_τ : ℝ, 1 < c_τ ∧
      ∀ x ∈ Ω,
        IntegrableOn (fun y ↦ boundaryGreenKernel N Ω x y * Metric.boundaryDist Ω y ^ (τ - 2))
          Ω volume ∧
        (1 / c_τ) * Metric.boundaryDist Ω x ≤
          dirichletGreenOp N Ω (fun y ↦ Metric.boundaryDist Ω y ^ (τ - 2)) x ∧
        dirichletGreenOp N Ω (fun y ↦ Metric.boundaryDist Ω y ^ (τ - 2)) x ≤
          c_τ * powerWeightProfile N Ω τ x := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN
  let D : ℝ := Metric.diam Ω + 1
  have hD_pos : 0 < D := by linarith [Metric.diam_nonneg (s := Ω)]
  have hdist_le_D : ∀ x ∈ Ω, Metric.boundaryDist Ω x ≤ D := fun x hx ↦
    (Metric.boundaryDist_le_diam_of_isBounded hΩ.isBounded hx).trans (by dsimp [D]; linarith)
  let f : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ Metric.boundaryDist Ω y ^ (τ - 2)
  let f_k : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun k y ↦ min (f y) ((k : ℝ) + 1)
  have hf_k_sol : ∀ k : ℕ, ∃ u_k : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiffOn ℝ 2 u_k Ω ∧ ContinuousOn u_k (closure Ω) ∧
      (∀ z ∈ frontier Ω, u_k z = 0) ∧ (∀ x ∈ Ω, -Δ u_k x = f_k k x) ∧
      ∀ x ∈ closure Ω, u_k x = dirichletGreenOp N Ω (f_k k) x := by
    intro k
    have hfb : Bornology.IsBounded ((f_k k) '' Ω) := by
      refine isBounded_Icc (0 : ℝ) ((k : ℝ) + 1) |>.subset ?_
      rintro _ ⟨y, _, rfl⟩
      refine ⟨le_min (Real.rpow_nonneg (Metric.boundaryDist_nonneg Ω y) _) (by positivity),
        min_le_right _ _⟩
    have hfH : ∀ x ∈ Ω, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K (1 / 2 : ℝ≥0) (f_k k) T := by
      intro x hx
      obtain ⟨T, hT, K, hK⟩ :=
        locallyHolder_boundaryDist_rpow hΩ.isOpen hΩ.compl_nonempty (τ - 2) x hx
      exact ⟨T, hT, K, holderOnWith_min_const hK ((k : ℝ) + 1)⟩
    exact exists_classical_poisson_of_bounded_holder hΩ (α := 1 / 2) (by norm_num) (by norm_num)
      hfb hfH
  choose u_k hu_k_cd hu_k_cont hu_k_fr hu_k_lap hu_k_rep using hf_k_sol
  have hu_k_tendsto : ∀ x ∈ Ω,
      Tendsto (fun k : ℕ ↦ u_k k x) atTop (𝓝 (dirichletGreenOp N Ω f x)) := by
    intro x hx
    have hint_lim := integrableOn_boundaryGreenKernel_mul_boundaryDist_rpow hΩ hτ0 hτ2 hx
    have h_eq : (fun k : ℕ ↦ u_k k x) =
        fun k : ℕ ↦ ∫ y in Ω, boundaryGreenKernel N Ω x y * f_k k y :=
      funext fun k ↦ by rw [hu_k_rep k x (subset_closure hx), dirichletGreenOp_apply]
    rw [h_eq, dirichletGreenOp_apply]
    refine tendsto_integral_of_dominated_convergence
      (fun y ↦ boundaryGreenKernel N Ω x y * Metric.boundaryDist Ω y ^ (τ - 2)) ?_ hint_lim ?_ ?_
    · intro k
      exact ((integrableOn_boundaryGreenKernel_one hΩ hx).aestronglyMeasurable).mul
        ((((Metric.continuous_boundaryDist Ω).measurable.pow_const _).min
          measurable_const).aestronglyMeasurable)
    · intro k
      filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with y hy
      have hf_nn : 0 ≤ f_k k y :=
        le_min (Real.rpow_nonneg (Metric.boundaryDist_nonneg Ω y) _) (by positivity)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (boundaryGreenKernel_nonneg hΩ x y) hf_nn)]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (boundaryGreenKernel_nonneg hΩ x y)
    · filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with y hy
      have h_min_tendsto : Tendsto (fun k : ℕ ↦ f_k k y) atTop (𝓝 (f y)) := by
        rw [Metric.tendsto_atTop']
        intro ε hε
        obtain ⟨N₀, hN₀⟩ := exists_nat_ge (f y)
        refine ⟨N₀, fun k hk ↦ ?_⟩
        have hle : f y ≤ (k : ℝ) + 1 := hN₀.trans (by
          exact_mod_cast (Nat.le_add_right N₀ 1).trans (Nat.add_le_add_right hk.le 1))
        dsimp [f_k]
        rw [min_eq_left hle, dist_self]
        exact hε
      exact tendsto_const_nhds.mul h_min_tendsto
  obtain ⟨c_lo1, c_hi1, hc_lo1_pos, _, h_one_bd⟩ :=
    IsC2Domain.exists_dirichletGreenOp_one_linear_bounds hΩ
  let c_f0 : ℝ := min (D ^ (τ - 2)) 1
  have hc_f0_pos : 0 < c_f0 := lt_min (Real.rpow_pos_of_pos hD_pos _) zero_lt_one
  let C_lo : ℝ := c_f0 * c_lo1
  have hC_lo_pos : 0 < C_lo := mul_pos hc_f0_pos hc_lo1_pos
  have hu0_ge_rho : ∀ x ∈ Ω, C_lo * Metric.boundaryDist Ω x ≤ dirichletGreenOp N Ω f x := by
    intro x hx
    have h_f0_le : ∀ y ∈ Ω, c_f0 ≤ f_k 0 y := fun y hy ↦
      le_min ((Real.rpow_le_rpow_of_nonpos
        (Metric.boundaryDist_pos_of_isOpen hΩ.isOpen hΩ.compl_nonempty hy)
        (hdist_le_D y hy) (by linarith)).trans' (min_le_left _ _))
        (by norm_num [c_f0])
    have hint_f0 : IntegrableOn (fun y ↦ boundaryGreenKernel N Ω x y * f_k 0 y) Ω volume :=
      integrableOn_boundaryGreenKernel_mul_min_rpow hΩ hτ0 hτ2 hx (by positivity)
    have h_op_f0 : c_f0 * dirichletGreenOp N Ω (fun _ ↦ 1) x ≤ dirichletGreenOp N Ω (f_k 0) x := by
      rw [← dirichletGreenOp_const_mul]
      exact dirichletGreenOp_mono_of_nonneg hΩ
        (IntegrableOn.congr_fun ((integrableOn_boundaryGreenKernel_one hΩ hx).const_mul c_f0)
          (fun y _ ↦ by ring) hΩ.isOpen.measurableSet)
        hint_f0 fun y hy ↦ by simpa [mul_comm] using h_f0_le y hy
    have h_op_f : dirichletGreenOp N Ω (f_k 0) x ≤ dirichletGreenOp N Ω f x :=
      dirichletGreenOp_mono_of_nonneg hΩ hint_f0
        (integrableOn_boundaryGreenKernel_mul_boundaryDist_rpow hΩ hτ0 hτ2 hx)
        fun y _ ↦ min_le_left _ _
    calc C_lo * Metric.boundaryDist Ω x
        = c_f0 * (c_lo1 * Metric.boundaryDist Ω x) := by dsimp [C_lo]; ring
      _ ≤ c_f0 * dirichletGreenOp N Ω (fun _ ↦ 1) x :=
          mul_le_mul_of_nonneg_left (h_one_bd x hx).1 hc_f0_pos.le
      _ ≤ dirichletGreenOp N Ω f x := h_op_f0.trans h_op_f
  obtain ⟨δ₀, W, ρ_tilde, c₁, c₂, _, _, _, δ_τ, α₁, _, hδ₀, hW, _, hclW, hρ_cd, hρ_fr,
    hc₁, hc₁₂, _, _, _, hstrip, hδ_τ_mem, hα₁_pos, _, hbar⟩ :=
    IsC2Domain.exists_collar_rpow_barrier hΩ hτ0 hτ2 hτ_ne1
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  obtain ⟨M_int, hM_int_pos, hM_int_bd⟩ :=
    IsC2Domain.exists_dirichletGreenOp_rpow_upper_bound_away_from_frontier hΩ
      hτ0 hτ2 (half_pos hδ_τ_mem.1)
  have hhalf_le_δ0 : δ_τ / 2 ≤ δ₀ := by linarith [half_lt_self hδ_τ_mem.1, hδ_τ_mem.2]
  have hS_sub_W : closure (Metric.boundaryStrip Ω (δ_τ / 2)) ⊆ W :=
    (closure_mono (Metric.boundaryStrip_mono_right Ω hhalf_le_δ0)).trans hclW
  have hρ_nn_cl : ∀ y ∈ closure (Metric.boundaryStrip Ω (δ_τ / 2)), 0 ≤ ρ_tilde y := by
    intro y hy
    by_cases hyΩ : y ∈ Ω
    · have hdist_le : Metric.boundaryDist Ω y ≤ δ_τ / 2 :=
        closure_minimal (fun z hz ↦ (Metric.mem_boundaryStrip_iff.mp hz).2.le)
          (isClosed_le (Metric.continuous_boundaryDist Ω) continuous_const) hy
      have hy₀ : y ∈ Metric.boundaryStrip Ω δ₀ :=
        Metric.boundaryStrip_mono_right Ω hδ_τ_mem.2
          (Metric.mem_boundaryStrip_iff.mpr ⟨hyΩ, hdist_le.trans_lt (half_lt_self hδ_τ_mem.1)⟩)
      exact (mul_nonneg hc₁.le (Metric.boundaryDist_nonneg Ω y)).trans (hstrip y hy₀).1
    · have hy_fr' : y ∈ frontier Ω := hΩ.isOpen.frontier_eq ▸ ⟨closure_mono
        (Metric.boundaryStrip_subset Ω _) hy, hyΩ⟩
      rw [hρ_fr y hy_fr']
  obtain ⟨C_hi, h_uk_hi⟩ : ∃ C_hi : ℝ, ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin N)), x ∈ Ω →
      u_k k x ≤ C_hi * powerWeightProfile N Ω τ x := by
    have hinv_α₁_pos : 0 < 1 / α₁ := one_div_pos.mpr hα₁_pos
    have hhalf_δ_pos : 0 < δ_τ / 2 := half_pos hδ_τ_mem.1
    rcases lt_or_gt_of_ne hτ_ne1 with hτ_lt1 | hτ_gt1
    · have hc₁_half_pos : 0 < c₁ * (δ_τ / 2) := mul_pos hc₁ hhalf_δ_pos
      let C_sup : ℝ := max (1 / α₁) (M_int / ((c₁ * (δ_τ / 2)) ^ τ))
      have hC_sup_pos : 0 < C_sup := lt_of_lt_of_le hinv_α₁_pos (le_max_left _ _)
      refine ⟨max (C_sup * c₂ ^ τ) (M_int / ((δ_τ / 2) ^ τ)), fun k x hx ↦ ?_⟩
      rw [powerWeightProfile_of_ne_one N Ω hτ_ne1, min_eq_right hτ_lt1.le]
      by_cases hx_s : x ∈ Metric.boundaryStrip Ω (δ_τ / 2)
      · have hw_cont : ContinuousOn (fun y ↦ u_k k y - C_sup * ρ_tilde y ^ τ)
            (closure (Metric.boundaryStrip Ω (δ_τ / 2))) :=
          (hu_k_cont k |>.mono (closure_mono (Metric.boundaryStrip_subset Ω _))).sub
            (((hρ_cd.continuousOn.mono hS_sub_W).rpow_const
              (fun _ _ ↦ Or.inr hτ0.le)).const_mul C_sup)
        have hcomp := le_on_boundaryStrip_half_of_laplacian_le hΩ hδ_τ_mem.1 hw_cont
          (fun y hy ↦ (hu_k_cd k |>.contDiffAt (hΩ.isOpen.mem_nhds
            (Metric.boundaryStrip_subset Ω _ hy))).sub ((hbar y hy).1.const_smul C_sup))
          (fun y hy ↦ by
            have hyΩ := Metric.boundaryStrip_subset Ω _ hy
            have hcd1 : ContDiffAt ℝ 2 (u_k k) y := hu_k_cd k |>.contDiffAt (hΩ.isOpen.mem_nhds hyΩ)
            have hcd2 : ContDiffAt ℝ 2 ((-C_sup) • fun z ↦ ρ_tilde z ^ τ) y :=
              (hbar y hy).1.const_smul (-C_sup)
            have h_eq' : (fun z ↦ u_k k z - C_sup * ρ_tilde z ^ τ) =
                u_k k + (-C_sup) • fun z ↦ ρ_tilde z ^ τ := by ext z; simp [sub_eq_add_neg]
            have hlap_uk : Δ (u_k k) y = -f_k k y := by linarith [hu_k_lap k y hyΩ]
            rw [h_eq', hcd1.laplacian_add hcd2,
              laplacian_smul (-C_sup) (hbar y hy).1, smul_eq_mul, hlap_uk]
            have h1 : f_k k y ≤ Metric.boundaryDist Ω y ^ (τ - 2) := min_le_left _ _
            have h2 : Metric.boundaryDist Ω y ^ (τ - 2) ≤
                C_sup * (α₁ * Metric.boundaryDist Ω y ^ (τ - 2)) := by
              calc Metric.boundaryDist Ω y ^ (τ - 2)
                  = (1 / α₁) * (α₁ * Metric.boundaryDist Ω y ^ (τ - 2)) := by
                      field_simp [hα₁_pos.ne']
                _ ≤ C_sup * (α₁ * Metric.boundaryDist Ω y ^ (τ - 2)) :=
                    mul_le_mul_of_nonneg_right (le_max_left _ _)
                      (mul_nonneg hα₁_pos.le (Real.rpow_nonneg (Metric.boundaryDist_nonneg Ω y) _))
            have h3 := ((hbar y hy).2.1 hτ_lt1).1
            nlinarith)
          (fun z hz ↦ by
            rw [hu_k_fr k z hz, hρ_fr z hz, Real.zero_rpow hτ0.ne', mul_zero, sub_zero])
          (fun z hzΩ hzd ↦ by
            have hz₀ : z ∈ Metric.boundaryStrip Ω δ₀ :=
              Metric.mem_boundaryStrip_iff.mpr ⟨hzΩ,
                (by linarith : Metric.boundaryDist Ω z < δ_τ).trans_le hδ_τ_mem.2⟩
            have hρ_ge : c₁ * (δ_τ / 2) ≤ ρ_tilde z := hzd ▸ (hstrip z hz₀).1
            have huk_le : u_k k z ≤ M_int := by
              rw [hu_k_rep k z (subset_closure hzΩ)]
              exact (dirichletGreenOp_mono_of_nonneg hΩ
                (integrableOn_boundaryGreenKernel_mul_min_rpow hΩ hτ0 hτ2 hzΩ (by positivity))
                (integrableOn_boundaryGreenKernel_mul_boundaryDist_rpow hΩ hτ0 hτ2 hzΩ)
                fun y _ ↦ min_le_left _ _).trans (hM_int_bd z hzΩ (by linarith))
            have hbar_ge : M_int ≤ C_sup * ρ_tilde z ^ τ := by
              calc M_int = (M_int / ((c₁ * (δ_τ / 2)) ^ τ)) * ((c₁ * (δ_τ / 2)) ^ τ) :=
                    (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hc₁_half_pos _).ne').symm
                _ ≤ C_sup * ((c₁ * (δ_τ / 2)) ^ τ) :=
                    mul_le_mul_of_nonneg_right (le_max_right _ _)
                      (Real.rpow_nonneg hc₁_half_pos.le _)
                _ ≤ C_sup * ρ_tilde z ^ τ :=
                    mul_le_mul_of_nonneg_left
                      (Real.rpow_le_rpow hc₁_half_pos.le hρ_ge hτ0.le) hC_sup_pos.le
            linarith)
        have hx₀ : x ∈ Metric.boundaryStrip Ω δ₀ :=
          Metric.boundaryStrip_mono_right Ω hhalf_le_δ0 hx_s
        have hρ_le : ρ_tilde x ^ τ ≤ c₂ ^ τ * Metric.boundaryDist Ω x ^ τ := by
          rw [← Real.mul_rpow hc₂.le (Metric.boundaryDist_nonneg Ω x)]
          exact Real.rpow_le_rpow ((mul_nonneg hc₁.le (Metric.boundaryDist_nonneg Ω x)).trans
            (hstrip x hx₀).1) (hstrip x hx₀).2.1 hτ0.le
        calc u_k k x ≤ C_sup * ρ_tilde x ^ τ := by linarith [hcomp x hx_s]
          _ ≤ (C_sup * c₂ ^ τ) * Metric.boundaryDist Ω x ^ τ := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hρ_le hC_sup_pos.le
          _ ≤ max (C_sup * c₂ ^ τ) (M_int / ((δ_τ / 2) ^ τ)) * Metric.boundaryDist Ω x ^ τ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _)
                (Real.rpow_nonneg (Metric.boundaryDist_nonneg Ω x) _)
      · have hd_ge : δ_τ / 2 ≤ Metric.boundaryDist Ω x := by
          by_contra hlt; exact hx_s (Metric.mem_boundaryStrip_iff.mpr ⟨hx, not_le.mp hlt⟩)
        have huk_le : u_k k x ≤ M_int := by
          rw [hu_k_rep k x (subset_closure hx)]
          exact (dirichletGreenOp_mono_of_nonneg hΩ
            (integrableOn_boundaryGreenKernel_mul_min_rpow hΩ hτ0 hτ2 hx (by positivity))
            (integrableOn_boundaryGreenKernel_mul_boundaryDist_rpow hΩ hτ0 hτ2 hx)
            fun y _ ↦ min_le_left _ _).trans (hM_int_bd x hx hd_ge)
        calc u_k k x ≤ M_int := huk_le
          _ = (M_int / ((δ_τ / 2) ^ τ)) * ((δ_τ / 2) ^ τ) :=
              (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hhalf_δ_pos _).ne').symm
          _ ≤ (M_int / ((δ_τ / 2) ^ τ)) * Metric.boundaryDist Ω x ^ τ :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow hhalf_δ_pos.le hd_ge hτ0.le)
                (div_nonneg hM_int_pos.le (Real.rpow_nonneg hhalf_δ_pos.le _))
          _ ≤ max (C_sup * c₂ ^ τ) (M_int / ((δ_τ / 2) ^ τ)) * Metric.boundaryDist Ω x ^ τ :=
              mul_le_mul_of_nonneg_right (le_max_right _ _)
                (Real.rpow_nonneg (Metric.boundaryDist_nonneg Ω x) _)
    · have hlo1_half_pos : 0 < c_lo1 * (δ_τ / 2) := mul_pos hc_lo1_pos hhalf_δ_pos
      obtain ⟨u₁_sol, hu₁_cd, hu₁_cont, hu₁_fr, hu₁_lap, hu₁_rep⟩ :=
        exists_classical_poisson_of_bounded_holder hΩ (α := 1 / 2) (by norm_num) (by norm_num)
          (f := fun _ ↦ (1 : ℝ))
          ((Metric.isBounded_closedBall (x := (1 : ℝ)) (r := 0)).subset
            (by rintro _ ⟨y, _, rfl⟩; simp))
          (fun y _ ↦ ⟨univ, univ_mem, 0, fun _ _ _ _ ↦ by simp⟩)
      let A_sup : ℝ := max 1 ((M_int + (1 / α₁) * (c₂ * δ_τ) ^ τ) / (c_lo1 * (δ_τ / 2)))
      have hA_pos : 0 < A_sup := zero_lt_one.trans_le (le_max_left _ _)
      refine ⟨max (A_sup * c_hi1) (M_int / (δ_τ / 2)), fun k x hx ↦ ?_⟩
      rw [powerWeightProfile_of_ne_one N Ω hτ_ne1, min_eq_left hτ_gt1.le, Real.rpow_one]
      by_cases hx_s : x ∈ Metric.boundaryStrip Ω (δ_τ / 2)
      · let v_sup : EuclideanSpace ℝ (Fin N) → ℝ :=
          fun y ↦ A_sup * u₁_sol y - (1 / α₁) * ρ_tilde y ^ τ
        have hw_cont : ContinuousOn (fun y ↦ u_k k y - v_sup y)
            (closure (Metric.boundaryStrip Ω (δ_τ / 2))) :=
          (hu_k_cont k |>.mono (closure_mono (Metric.boundaryStrip_subset Ω _))).sub
            (((hu₁_cont.mono (closure_mono (Metric.boundaryStrip_subset Ω _))).const_mul A_sup).sub
              (((hρ_cd.continuousOn.mono hS_sub_W).rpow_const
                (fun _ _ ↦ Or.inr hτ0.le)).const_mul (1 / α₁)))
        have hcomp := le_on_boundaryStrip_half_of_laplacian_le hΩ hδ_τ_mem.1 hw_cont
          (fun y hy ↦ (hu_k_cd k |>.contDiffAt (hΩ.isOpen.mem_nhds
            (Metric.boundaryStrip_subset Ω _ hy))).sub
            (((hu₁_cd.contDiffAt (hΩ.isOpen.mem_nhds
              (Metric.boundaryStrip_subset Ω _ hy))).const_smul A_sup).sub
              ((hbar y hy).1.const_smul (1 / α₁))))
          (fun y hy ↦ by
            have hyΩ := Metric.boundaryStrip_subset Ω _ hy
            have hcd1 : ContDiffAt ℝ 2 (u_k k) y := hu_k_cd k |>.contDiffAt (hΩ.isOpen.mem_nhds hyΩ)
            have hcd2 : ContDiffAt ℝ 2 ((-A_sup) • u₁_sol) y :=
              (hu₁_cd.contDiffAt (hΩ.isOpen.mem_nhds hyΩ)).const_smul (-A_sup)
            have hcd3 : ContDiffAt ℝ 2 ((1 / α₁) • fun z ↦ ρ_tilde z ^ τ) y :=
              (hbar y hy).1.const_smul (1 / α₁)
            have hsum : ContDiffAt ℝ 2 ((-A_sup) • u₁_sol + (1 / α₁) • fun z ↦ ρ_tilde z ^ τ) y :=
              hcd2.add hcd3
            have h_eq' : (fun z ↦ u_k k z - v_sup z) =
                u_k k + ((-A_sup) • u₁_sol + (1 / α₁) • fun z ↦ ρ_tilde z ^ τ) := by
              ext z; dsimp [v_sup]; simp [sub_eq_add_neg]; ring
            rw [h_eq', hcd1.laplacian_add hsum, hcd2.laplacian_add hcd3,
              laplacian_smul (-A_sup) (hu₁_cd.contDiffAt (hΩ.isOpen.mem_nhds hyΩ)),
              laplacian_smul (1 / α₁) (hbar y hy).1, smul_eq_mul, smul_eq_mul]
            have hlap_uk : Δ (u_k k) y = -f_k k y := by linarith [hu_k_lap k y hyΩ]
            have hlap_u1 : Δ u₁_sol y = -1 := by linarith [hu₁_lap y hyΩ]
            have hlap_rho : α₁ * Metric.boundaryDist Ω y ^ (τ - 2) ≤
                Δ (fun z ↦ ρ_tilde z ^ τ) y := by linarith [((hbar y hy).2.2 hτ_gt1).2]
            have hf_le : f_k k y ≤ Metric.boundaryDist Ω y ^ (τ - 2) := min_le_left _ _
            have hA1 : 1 ≤ A_sup := le_max_left _ _
            have hmul_ge : Metric.boundaryDist Ω y ^ (τ - 2) ≤
                (1 / α₁) * Δ (fun z ↦ ρ_tilde z ^ τ) y := by
              calc Metric.boundaryDist Ω y ^ (τ - 2)
                  = (1 / α₁) * (α₁ * Metric.boundaryDist Ω y ^ (τ - 2)) := by
                      field_simp [hα₁_pos.ne']
                _ ≤ (1 / α₁) * Δ (fun z ↦ ρ_tilde z ^ τ) y :=
                    mul_le_mul_of_nonneg_left hlap_rho hinv_α₁_pos.le
            rw [hlap_uk, hlap_u1]; linarith)
          (fun z hz ↦ by
            simp [v_sup, hu_k_fr k z hz, hu₁_fr z hz, hρ_fr z hz, Real.zero_rpow hτ0.ne'])
          (fun z hzΩ hzd ↦ by
            have hz₀ : z ∈ Metric.boundaryStrip Ω δ₀ :=
              Metric.mem_boundaryStrip_iff.mpr ⟨hzΩ,
                (by linarith : Metric.boundaryDist Ω z < δ_τ).trans_le hδ_τ_mem.2⟩
            obtain ⟨hρ_lo, hρ_hi, _, _, _⟩ := hstrip z hz₀
            have hρ_nn : 0 ≤ ρ_tilde z :=
              (mul_nonneg hc₁.le (Metric.boundaryDist_nonneg Ω z)).trans hρ_lo
            have hρ_le_δ : ρ_tilde z ≤ c₂ * δ_τ := by
              have h1 : ρ_tilde z ≤ c₂ * (δ_τ / 2) := hzd ▸ hρ_hi
              have h2 : c₂ * (δ_τ / 2) ≤ c₂ * δ_τ := by nlinarith
              linarith
            have hu1_ge : c_lo1 * (δ_τ / 2) ≤ u₁_sol z := by
              rw [hu₁_rep z (subset_closure hzΩ), ← hzd]; exact (h_one_bd z hzΩ).1
            have huk_le : u_k k z ≤ M_int := by
              rw [hu_k_rep k z (subset_closure hzΩ)]
              exact (dirichletGreenOp_mono_of_nonneg hΩ
                (integrableOn_boundaryGreenKernel_mul_min_rpow hΩ hτ0 hτ2 hzΩ (by positivity))
                (integrableOn_boundaryGreenKernel_mul_boundaryDist_rpow hΩ hτ0 hτ2 hzΩ)
                fun y _ ↦ min_le_left _ _).trans (hM_int_bd z hzΩ (by linarith))
            have hv_ge : M_int ≤ v_sup z := by
              dsimp [v_sup]
              have h1 : M_int + (1 / α₁) * (c₂ * δ_τ) ^ τ ≤ A_sup * (c_lo1 * (δ_τ / 2)) := by
                calc M_int + (1 / α₁) * (c₂ * δ_τ) ^ τ
                    = ((M_int + (1 / α₁) * (c₂ * δ_τ) ^ τ) / (c_lo1 * (δ_τ / 2))) *
                        (c_lo1 * (δ_τ / 2)) := (div_mul_cancel₀ _ hlo1_half_pos.ne').symm
                  _ ≤ A_sup * (c_lo1 * (δ_τ / 2)) :=
                      mul_le_mul_of_nonneg_right (le_max_right _ _) hlo1_half_pos.le
              have h2 : A_sup * (c_lo1 * (δ_τ / 2)) ≤ A_sup * u₁_sol z :=
                mul_le_mul_of_nonneg_left hu1_ge hA_pos.le
              have h3 : (1 / α₁) * ρ_tilde z ^ τ ≤ (1 / α₁) * (c₂ * δ_τ) ^ τ :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hρ_nn hρ_le_δ hτ0.le) hinv_α₁_pos.le
              linarith
            linarith)
        have hx₀ : x ∈ Metric.boundaryStrip Ω δ₀ :=
          Metric.boundaryStrip_mono_right Ω hhalf_le_δ0 hx_s
        have hρ_nn : 0 ≤ ρ_tilde x :=
          (mul_nonneg hc₁.le (Metric.boundaryDist_nonneg Ω x)).trans (hstrip x hx₀).1
        have hu1_le : u₁_sol x ≤ c_hi1 * Metric.boundaryDist Ω x := by
          rw [hu₁_rep x (subset_closure hx)]; exact (h_one_bd x hx).2
        calc u_k k x ≤ v_sup x := by linarith [hcomp x hx_s]
          _ ≤ A_sup * u₁_sol x := by
              dsimp [v_sup]; linarith [mul_nonneg hinv_α₁_pos.le (Real.rpow_nonneg hρ_nn τ)]
          _ ≤ (A_sup * c_hi1) * Metric.boundaryDist Ω x := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hu1_le hA_pos.le
          _ ≤ max (A_sup * c_hi1) (M_int / (δ_τ / 2)) * Metric.boundaryDist Ω x :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Metric.boundaryDist_nonneg Ω x)
      · have hd_ge : δ_τ / 2 ≤ Metric.boundaryDist Ω x := by
          by_contra hlt; exact hx_s (Metric.mem_boundaryStrip_iff.mpr ⟨hx, not_le.mp hlt⟩)
        have huk_le : u_k k x ≤ M_int := by
          rw [hu_k_rep k x (subset_closure hx)]
          exact (dirichletGreenOp_mono_of_nonneg hΩ
            (integrableOn_boundaryGreenKernel_mul_min_rpow hΩ hτ0 hτ2 hx (by positivity))
            (integrableOn_boundaryGreenKernel_mul_boundaryDist_rpow hΩ hτ0 hτ2 hx)
            fun y _ ↦ min_le_left _ _).trans (hM_int_bd x hx hd_ge)
        calc u_k k x ≤ M_int := huk_le
          _ = (M_int / (δ_τ / 2)) * (δ_τ / 2) := (div_mul_cancel₀ _ hhalf_δ_pos.ne').symm
          _ ≤ (M_int / (δ_τ / 2)) * Metric.boundaryDist Ω x :=
              mul_le_mul_of_nonneg_left hd_ge (div_nonneg hM_int_pos.le hhalf_δ_pos.le)
          _ ≤ max (A_sup * c_hi1) (M_int / (δ_τ / 2)) * Metric.boundaryDist Ω x :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Metric.boundaryDist_nonneg Ω x)
  let c_τ : ℝ := max 2 (max C_hi (1 / C_lo))
  have hc_τ_gt1 : 1 < c_τ := by linarith [le_max_left (2 : ℝ) (max C_hi (1 / C_lo))]
  have h_lo_le : 1 / c_τ ≤ C_lo := by
    rw [div_le_iff₀ (zero_lt_one.trans hc_τ_gt1)]
    have h2 := mul_le_mul_of_nonneg_left
      ((le_max_right C_hi (1 / C_lo)).trans (le_max_right (2 : ℝ) _)) hC_lo_pos.le
    rwa [mul_div_cancel₀ _ hC_lo_pos.ne'] at h2
  refine ⟨c_τ, hc_τ_gt1, fun x hx ↦
    ⟨integrableOn_boundaryGreenKernel_mul_boundaryDist_rpow hΩ hτ0 hτ2 hx,
      (mul_le_mul_of_nonneg_right h_lo_le
        (Metric.boundaryDist_pos_of_isOpen hΩ.isOpen hΩ.compl_nonempty hx).le).trans
        (hu0_ge_rho x hx),
      le_of_tendsto' (hu_k_tendsto x hx) fun k ↦ (h_uk_hi k x hx).trans
        (mul_le_mul_of_nonneg_right ((le_max_left C_hi (1 / C_lo)).trans (le_max_right (2 : ℝ) _))
          (powerWeightProfile_nonneg N Ω hτ0 x))⟩⟩
end WeightedSandwich
end TauCeti.PDE
