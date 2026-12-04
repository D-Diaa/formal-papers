module

public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.Semigroups.GrowthBound

import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Stiff Global Convergence of Exponential Euler and Two-Stage ExpRK Integrators

Unconditional stiff global error bounds on real Banach spaces over
`TauCeti.Semigroups.StronglyContinuousSemigroup`: stiff order-$1$ convergence for Exponential Euler
and the Hochbruck–Ostermann stiff order-$2$ convergence theorem for the canonical two-stage
explicit Exponential Runge–Kutta scheme, with explicit generator-independent error constants.

## Main declarations

- `TauCeti.Semigroups.hochbruckOstermannConst`,
  `TauCeti.Semigroups.hochbruckOstermannConst_pos`,
  `TauCeti.Semigroups.hochbruckOstermannConst_max_zero`: explicit positive generator-independent
  error constant for the Hochbruck–Ostermann stiff order-$2$ theorem.
- `TauCeti.Semigroups.StronglyContinuousSemigroup.norm_expEulerIter_sub_le`: unconditional stiff
  order-$1$ global convergence bound for Exponential Euler iterates.
- `TauCeti.Semigroups.StronglyContinuousSemigroup.norm_expRK2Iter_sub_le`,
  `TauCeti.Semigroups.exists_hochbruckOstermann_exprk2_bound`: Hochbruck–Ostermann stiff order-$2$
  global convergence theorem and its uniform existential formulation.
-/

@[expose] public section
open MeasureTheory
open scoped NNReal Topology

namespace TauCeti.Semigroups

/-- Explicit positive global-error constant $C_{\mathrm{HO}}(M_A, \omega, L_g, c_2, T) > 0$ for the
Hochbruck–Ostermann stiff order-2 theorem, depending only on $(M_A, \max(\omega, 0), L_g, c_2, T)$
and completely independent of the unbounded generator $A$. -/
noncomputable def hochbruckOstermannConst (M_A ω L_g c₂ T : ℝ) : ℝ :=
  let Lpos := max L_g 0; let Tpos := max T 0; let invc := |c₂|⁻¹
  let E := max M_A 1 * Real.exp (max ω 0 * Tpos)
  let C₂ := (E * invc / 2) * (Lpos * E * (1 / 2 + Tpos / 6) + 1 / 2) + E / 6
  let Lstar := (1 + invc / 2) * E * Lpos + (E ^ 2 * invc / 2) * Lpos * (1 + Tpos * Lpos)
  Real.exp (Tpos * Lstar) * (E + Tpos * C₂)

/-- Definitional unfolding of `hochbruckOstermannConst`. -/
theorem hochbruckOstermannConst_def (M_A ω L_g c₂ T : ℝ) : hochbruckOstermannConst M_A ω L_g c₂ T =
    let Lpos := max L_g 0; let Tpos := max T 0; let invc := |c₂|⁻¹
    let E := max M_A 1 * Real.exp (max ω 0 * Tpos)
    let C₂ := (E * invc / 2) * (Lpos * E * (1 / 2 + Tpos / 6) + 1 / 2) + E / 6
    let Lstar := (1 + invc / 2) * E * Lpos + (E ^ 2 * invc / 2) * Lpos * (1 + Tpos * Lpos)
    Real.exp (Tpos * Lstar) * (E + Tpos * C₂) := rfl

/-- The Hochbruck–Ostermann global error constant is strictly positive for all real parameters. -/
theorem hochbruckOstermannConst_pos (M_A ω L_g c₂ T : ℝ) :
    0 < hochbruckOstermannConst M_A ω L_g c₂ T := by
  rw [hochbruckOstermannConst_def]; dsimp only
  have hE : (0 : ℝ) < max M_A 1 * Real.exp (max ω 0 * max T 0) :=
    mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (Real.exp_pos _)
  exact mul_pos (Real.exp_pos _) (add_pos_of_pos_of_nonneg hE (by positivity))

/-- `hochbruckOstermannConst` depends on $\omega$ only through $\max(\omega, 0)$. -/
@[simp, grind =]
theorem hochbruckOstermannConst_max_zero (M_A ω L_g c₂ T : ℝ) :
    hochbruckOstermannConst M_A (max ω 0) L_g c₂ T = hochbruckOstermannConst M_A ω L_g c₂ T := by
  simp only [hochbruckOstermannConst_def, max_assoc, max_self]

private theorem discrete_gronwall_sum_le {η : ℕ → ℝ} {α μ : ℝ} (hα : 0 ≤ α) (hμ : 0 ≤ μ) (n : ℕ)
    (hrec : ∀ m ≤ n, η m ≤ α + μ * ∑ j ∈ Finset.range m, η j) :
    η n ≤ α * Real.exp ((n : ℝ) * μ) := by
  have hpow : ∀ m ≤ n, α + μ * ∑ j ∈ Finset.range m, η j ≤ α * (1 + μ) ^ m := by
    intro m hm; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add]
      calc α + (μ * ∑ j ∈ Finset.range m, η j + μ * η m)
          ≤ (1 + μ) * (α + μ * ∑ j ∈ Finset.range m, η j) := by
            linarith [mul_le_mul_of_nonneg_left (hrec m (Nat.le_of_succ_le hm)) hμ]
        _ ≤ (1 + μ) * (α * (1 + μ) ^ m) :=
            mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hm)) (by linarith)
        _ = α * (1 + μ) ^ (m + 1) := by ring
  calc η n ≤ α * (1 + μ) ^ n := (hrec n le_rfl).trans (hpow n le_rfl)
    _ ≤ α * (Real.exp μ) ^ n := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp μ]) n) hα
    _ = α * Real.exp ((n : ℝ) * μ) := by rw [← Real.exp_nat_mul]

private theorem continuousOn_affine_comp {Y : Type*} [TopologicalSpace Y] {f : ℝ → Y} {T t c : ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T)) (ht : 0 ≤ t) (hc : 0 ≤ c) (htc : t + c ≤ T) :
    ContinuousOn (fun θ : ℝ ↦ f (t + θ * c)) (Set.Icc 0 1) :=
  hf.comp (Continuous.continuousOn (by fun_prop)) fun _ ⟨h0, h1⟩ ↦ ⟨by nlinarith, by nlinarith⟩

section NormedSpace
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace StronglyContinuousSemigroup

private theorem semigroup_discrete_duhamel (S : StronglyContinuousSemigroup X) {h : ℝ} (hh : 0 ≤ h)
    (e r : ℕ → X) (m : ℕ) (hstep : ∀ j < m, e (j + 1) = S.realOperator h (e j) + r j) :
    e m = S.realOperator ((m : ℝ) * h) (e 0) +
      ∑ j ∈ Finset.range m, S.realOperator (((m - 1 - j : ℕ) : ℝ) * h) (r j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [hstep m (Nat.lt_succ_self m), ih (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)),
      _root_.map_add, map_sum, Finset.sum_range_succ]
    have hinit : S.realOperator h (S.realOperator ((m : ℝ) * h) (e 0)) =
        S.realOperator (((m + 1 : ℕ) : ℝ) * h) (e 0) := by
      rw [← S.realOperator_add_apply h ((m : ℝ) * h) hh (by positivity)]; push_cast; ring_nf
    have hsum : ∑ x ∈ Finset.range m,
          S.realOperator h (S.realOperator (((m - 1 - x : ℕ) : ℝ) * h) (r x)) =
        ∑ x ∈ Finset.range m, S.realOperator (((m + 1 - 1 - x : ℕ) : ℝ) * h) (r x) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have := Finset.mem_range.mp hj
        rw [← S.realOperator_add_apply h _ hh (by positivity),
          show (m + 1 - 1 - j : ℕ) = (m - 1 - j) + 1 by omega]; push_cast; ring_nf
    simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.cast_zero, zero_mul, S.realOperator_zero,
      ContinuousLinearMap.id_apply, hinit, hsum, add_assoc]

private theorem discrete_semigroup_gronwall_bound (S : StronglyContinuousSemigroup X)
    {h ωr E₀ μr δr : ℝ} (hh : 0 ≤ h) (hE₀ : 0 ≤ E₀) (hμr : 0 ≤ μr) (hδr : 0 ≤ δr)
    (e r : ℕ → X) (n : ℕ) (hstep : ∀ j < n, e (j + 1) = S.realOperator h (e j) + r j)
    (hinit : ∀ m ≤ n,
      ‖S.realOperator ((m : ℝ) * h) (e 0)‖ ≤ E₀ * Real.exp (ωr * ((m : ℝ) * h)) * ‖e 0‖)
    (hterm : ∀ m ≤ n, ∀ j < m, ‖S.realOperator (((m - 1 - j : ℕ) : ℝ) * h) (r j)‖ ≤
      Real.exp (ωr * ((m : ℝ) * h)) *
        (h * μr * (Real.exp (-(ωr * ((j : ℝ) * h))) * ‖e j‖) + h * δr)) :
    ‖e n‖ ≤ Real.exp ((ωr + μr) * ((n : ℝ) * h)) * (E₀ * ‖e 0‖ + ((n : ℝ) * h) * δr) := by
  set η : ℕ → ℝ := fun m ↦ Real.exp (-(ωr * ((m : ℝ) * h))) * ‖e m‖
  set α : ℝ := E₀ * ‖e 0‖ + ((n : ℝ) * h) * δr
  have hrec : ∀ m ≤ n, η m ≤ α + (h * μr) * ∑ j ∈ Finset.range m, η j := fun m hm ↦ by
    have hm_eq := S.semigroup_discrete_duhamel hh e r m (fun j hj ↦ hstep j (lt_of_lt_of_le hj hm))
    have hnorm : ‖e m‖ ≤ Real.exp (ωr * ((m : ℝ) * h)) *
        (E₀ * ‖e 0‖ + ((m : ℝ) * h) * δr + (h * μr) * ∑ j ∈ Finset.range m, η j) := by
      rw [hm_eq]
      refine ((norm_add_le _ _).trans (add_le_add (hinit m hm) ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun j hj ↦ hterm m hm j (Finset.mem_range.mp hj))))).trans_eq ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← Finset.mul_sum]; ring
    have hmul : η m ≤ E₀ * ‖e 0‖ + ((m : ℝ) * h) * δr + (h * μr) * ∑ j ∈ Finset.range m, η j :=
      (mul_le_mul_of_nonneg_left hnorm (Real.exp_nonneg _)).trans_eq
        (by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul])
    have hle_m := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hm : (m : ℝ) ≤ n) hh) hδr
    dsimp only [α]; linarith
  have hgron := discrete_gronwall_sum_le (by positivity) (by positivity) n hrec
  rw [show ‖e n‖ = Real.exp (ωr * ((n : ℝ) * h)) * η n by
    dsimp only [η]; rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]]
  refine (mul_le_mul_of_nonneg_left hgron (Real.exp_nonneg _)).trans_eq ?_
  rw [mul_left_comm, ← Real.exp_add, mul_comm α]; congr 2; ring

private theorem norm_sub_le_of_contDiffOn_one {f : ℝ → X} {T G₁ : ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 T))
    (hG₁ : ∀ t ∈ Set.Icc 0 T, ‖derivWithin f (Set.Icc 0 T) t‖ ≤ G₁)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 T) (hy : y ∈ Set.Icc 0 T) : ‖f y - f x‖ ≤ G₁ * |y - x| := by
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ ((hf.differentiableOn one_ne_zero) t ht).hasDerivWithinAt)
    hG₁ (convex_Icc 0 T) hx hy

end StronglyContinuousSemigroup

end NormedSpace

section CompleteSpace
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

namespace StronglyContinuousSemigroup

private theorem continuousOn_realOperator_one_sub_mul (S : StronglyContinuousSemigroup X) (τ : ℝ)
    {q : ℝ → X} (hq : ContinuousOn q (Set.Icc 0 1)) :
    IntervalIntegrable (fun θ : ℝ ↦ S.realOperator ((1 - θ) * τ) (q θ)) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le zero_le_one]
  exact S.continuousOn_realOperator_apply
    ((continuousOn_const.sub continuousOn_id).mul continuousOn_const) hq

private theorem norm_realOperator_smul_integral_le (S : StronglyContinuousSemigroup X) {ω M_A : ℝ}
    (t₀ τ T_ub K : ℝ) (hb : S.HasGrowthBound ω M_A) (ht₀ : 0 ≤ t₀) (hτ : 0 ≤ τ)
    (ht_ub : t₀ + τ ≤ T_ub) (p : ℕ) {q : ℝ → X} (hq_cont : ContinuousOn q (Set.Icc 0 1))
    (hq : ∀ θ ∈ Set.Icc 0 1, ‖q θ‖ ≤ K * θ ^ p) :
    ‖S.realOperator t₀ (τ • ∫ θ in (0 : ℝ)..1, S.realOperator ((1 - θ) * τ) (q θ))‖ ≤
      M_A * Real.exp (max ω 0 * T_ub) * τ * K / ((p : ℝ) + 1) := by
  have hM_nn : 0 ≤ M_A := zero_le_one.trans hb.one_le
  have hint_q := S.continuousOn_realOperator_one_sub_mul τ hq_cont
  rw [_root_.map_smul, ← (S.realOperator t₀).intervalIntegral_comp_comm hint_q, norm_smul,
    Real.norm_of_nonneg hτ]
  set C : ℝ := M_A * Real.exp (max ω 0 * T_ub) * K
  have hgi : IntervalIntegrable (fun θ : ℝ ↦ C * θ ^ p) volume 0 1 :=
    (continuous_const.mul (continuous_pow p)).intervalIntegrable 0 1
  have hle : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖S.realOperator t₀ (S.realOperator ((1 - θ) * τ) (q θ))‖ ≤ C * θ ^ p := fun θ ⟨hθ0, hθ1⟩ ↦ by
    rw [← S.realOperator_add_apply _ _ ht₀ (mul_nonneg (sub_nonneg.mpr hθ1) hτ)]
    have hop := hb.norm_le_mul_exp_max_zero_mul_of_le (t := t₀ + (1 - θ) * τ) (t₀ := T_ub)
      (by positivity) (by nlinarith)
    exact ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hop (hq θ ⟨hθ0, hθ1⟩) (norm_nonneg _) (by positivity))).trans_eq
      (by dsimp [C]; ring)
  refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall fun θ hθ ↦ hle θ ⟨hθ.1.le, hθ.2⟩) hgi) hτ).trans_eq ?_
  rw [intervalIntegral.integral_const_mul, integral_pow p, zero_pow (Nat.succ_ne_zero p),
    sub_zero, one_pow]; dsimp [C]; ring

private theorem norm_taylor_two_le_of_contDiffOn_two {f : ℝ → X} {T G₂ : ℝ} (hT : 0 < T)
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 T))
    (hG₂ : ∀ t ∈ Set.Icc 0 T, ‖iteratedDerivWithin 2 f (Set.Icc 0 T) t‖ ≤ G₂)
    {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 ≤ τ) (htτ : t + τ ≤ T) :
    ‖f (t + τ) - f t - τ • derivWithin f (Set.Icc 0 T) t‖ ≤ (G₂ / 2) * τ ^ 2 := by
  set s := Set.Icc (0 : ℝ) T; set f' := derivWithin f s
  have hf' : ContDiffOn ℝ 1 f' s := hf.derivWithin (uniqueDiffOn_Icc hT) (by norm_num)
  have hG₂' : ∀ u ∈ s, ‖derivWithin f' s u‖ ≤ G₂ := fun u hu ↦ by
    have heq : derivWithin f' s u = iteratedDerivWithin 2 f s u := by
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    rw [heq]; exact hG₂ u hu
  set Q : ℝ → X := fun r ↦ f (t + r) - f t - r • f' t
  have hshift : Set.MapsTo (fun r : ℝ ↦ t + r) (Set.Icc 0 τ) s :=
    fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hQ_deriv : ∀ r ∈ Set.Ioo 0 τ, HasDerivAt Q (f' (t + r) - f' t) r := fun r ⟨hr0, hrτ⟩ ↦ by
    have hdf_at := (((hf.differentiableOn (by norm_num)) (t + r)
      ⟨by linarith, by linarith⟩).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds (by linarith) (by linarith))
    have h1 : HasDerivAt (fun u : ℝ ↦ f (t + u)) (f' (t + r)) r := by
      simpa [Function.comp_def] using hdf_at.scomp r ((hasDerivAt_const r t).add (hasDerivAt_id r))
    have h2 : HasDerivAt (fun u : ℝ ↦ u • f' t) (f' t) r := by
      simpa using (hasDerivAt_id r).smul_const (f' t)
    exact ((h1.sub_const (f t)).sub h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hint : IntervalIntegrable (fun r ↦ f' (t + r) - f' t) volume 0 τ := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hτ]
    exact (hf'.continuousOn.comp (continuous_const.add continuous_id).continuousOn hshift).sub
      continuousOn_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f := Q) hτ
    (((hf.continuousOn.comp (continuous_const.add continuous_id).continuousOn hshift).sub
      continuousOn_const).sub (continuousOn_id.smul continuousOn_const))
    (fun r hr ↦ (hQ_deriv r hr).hasDerivWithinAt) hint
  rw [show Q 0 = 0 by simp [Q], sub_zero] at hftc
  have hle : ∀ r ∈ Set.Icc 0 τ, ‖f' (t + r) - f' t‖ ≤ G₂ * r := fun r ⟨hr0, hrτ⟩ ↦ by
    have hb := norm_sub_le_of_contDiffOn_one hf' hG₂' (x := t) (y := t + r)
      ⟨ht, by linarith⟩ ⟨by linarith, by linarith⟩
    rwa [add_sub_cancel_left, abs_of_nonneg hr0] at hb
  change ‖Q τ‖ ≤ (G₂ / 2) * τ ^ 2; rw [← hftc]
  refine (intervalIntegral.norm_integral_le_of_norm_le hτ
    (Filter.Eventually.of_forall fun r hr ↦ hle r ⟨hr.1.le, hr.2⟩)
    ((continuous_const.mul continuous_id).intervalIntegrable 0 τ)).trans_eq ?_
  rw [intervalIntegral.integral_const_mul,
    show (fun x : ℝ ↦ x) = fun x : ℝ ↦ x ^ 1 by ext x; simp, integral_pow 1]; ring

/-- Unconditional stiff order-1 global convergence of Exponential Euler: for any $C_0$-semigroup
with growth bound $(\omega, M_A)$, $L_g$-Lipschitz nonlinearity $g$ on $[0, T] \times X$, mild
solution $u$ on $[0, T]$ whose trajectory nonlinearity $t \mapsto g(t, u(t))$ is $C^1$ on $[0, T]$
with derivative bounded by $G_1$, step size $h > 0$, and step count $n \ge 0$ with $n h \le T$,
$\|u_n - u(n h)\| \le M_A e^{(\omega_+ + M_A L_g) n h} \|u_0 - u(0)\| +
\frac{M_A G_1}{2} (n h) h e^{(\omega_+ + M_A L_g) n h}$. -/
theorem norm_expEulerIter_sub_le (S : StronglyContinuousSemigroup X)
    {ω M_A L_g T G₁ : ℝ} {g : ℝ → X → X} {u : ℝ → X} (hb : S.HasGrowthBound ω M_A) (hLg : 0 ≤ L_g)
    (hg : ∀ t ∈ Set.Icc 0 T, ∀ u₁ u₂ : X, ‖g t u₁ - g t u₂‖ ≤ L_g * ‖u₁ - u₂‖)
    (hu : S.IsMildSolution g (u 0) T u) (hf : ContDiffOn ℝ 1 (fun t ↦ g t (u t)) (Set.Icc 0 T))
    (hG₁ : ∀ t ∈ Set.Icc 0 T, ‖derivWithin (fun s ↦ g s (u s)) (Set.Icc 0 T) t‖ ≤ G₁)
    (u₀ : X) {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : (n : ℝ) * h ≤ T) :
    ‖S.expEulerIter g h u₀ n - u ((n : ℝ) * h)‖ ≤
      M_A * Real.exp ((max ω 0 + M_A * L_g) * ((n : ℝ) * h)) * ‖u₀ - u 0‖ +
        (M_A * G₁ / 2) * ((n : ℝ) * h) * h * Real.exp ((max ω 0 + M_A * L_g) * ((n : ℝ) * h)) := by
  have hM_nn : 0 ≤ M_A := zero_le_one.trans hb.one_le
  have hG₁_nn : 0 ≤ G₁ := (norm_nonneg _).trans (hG₁ 0 ⟨le_rfl, hu.nonneg_time⟩)
  set f : ℝ → X := fun t ↦ g t (u t); set ωpos : ℝ := max ω 0
  set e : ℕ → X := fun m ↦ S.expEulerIter g h u₀ m - u ((m : ℝ) * h)
  set Δg : ℕ → X := fun j ↦ g ((j : ℝ) * h) (S.expEulerIter g h u₀ j) - f ((j : ℝ) * h)
  set δ : ℕ → X := fun j ↦ h • ∫ θ in (0 : ℝ)..1,
    S.realOperator ((1 - θ) * h) (f ((j : ℝ) * h + θ * h) - f ((j : ℝ) * h))
  have he_step : ∀ j < n,
      e (j + 1) = S.realOperator h (e j) + (h • S.phiOperator 1 h (Δg j) - δ j) := fun j hj ↦ by
    have hj1_le : (j : ℝ) * h + h ≤ T := by
      have := mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.succ_le_of_lt hj : ((j : ℝ) + 1) ≤ n) hh.le
      linarith
    have hint_tot := S.continuousOn_realOperator_one_sub_mul h
      (continuousOn_affine_comp hf.continuousOn (by positivity) hh.le hj1_le)
    have hint_c : IntervalIntegrable
        (fun θ : ℝ ↦ S.realOperator ((1 - θ) * h) (f ((j : ℝ) * h))) volume 0 1 := by
      simpa using S.intervalIntegrable_phiIntegrand 0 h (f ((j : ℝ) * h))
    have hsplit : ∫ θ in (0 : ℝ)..1, S.realOperator ((1 - θ) * h) (f ((j : ℝ) * h + θ * h)) =
        S.phiOperator 1 h (f ((j : ℝ) * h)) + ∫ θ in (0 : ℝ)..1,
          S.realOperator ((1 - θ) * h) (f ((j : ℝ) * h + θ * h) - f ((j : ℝ) * h)) := by
      rw [show (fun θ : ℝ ↦
            S.realOperator ((1 - θ) * h) (f ((j : ℝ) * h + θ * h) - f ((j : ℝ) * h))) =
          fun θ : ℝ ↦ S.realOperator ((1 - θ) * h) (f ((j : ℝ) * h + θ * h)) -
            S.realOperator ((1 - θ) * h) (f ((j : ℝ) * h)) by ext θ; rw [map_sub],
        intervalIntegral.integral_sub hint_tot hint_c]
      simp only [phiOperator_succ_apply, pow_zero, Nat.factorial_zero, Nat.cast_one,
        div_self one_ne_zero, one_smul]; abel
    dsimp only [e]
    rw [expEulerIter_succ, expEulerStep_def, show ((j + 1 : ℕ) : ℝ) * h = (j : ℝ) * h + h by
      push_cast; ring, hu.apply_add_eq hf.continuousOn (by positivity) hh hj1_le, hsplit, smul_add,
      map_sub, map_sub, smul_sub]
    dsimp only [Δg, δ, f]; abel
  have hterm : ∀ m ≤ n, ∀ j < m,
      ‖S.realOperator (((m - 1 - j : ℕ) : ℝ) * h) (h • S.phiOperator 1 h (Δg j) - δ j)‖ ≤
        Real.exp (ωpos * ((m : ℝ) * h)) *
          (h * (M_A * L_g) * (Real.exp (-(ωpos * ((j : ℝ) * h))) * ‖e j‖) +
            h * ((M_A * G₁ / 2) * h)) := fun m hm j hj_lt_m ↦ by
    have hj_lt_n : j < n := lt_of_lt_of_le hj_lt_m hm
    set k : ℕ := m - 1 - j
    have hk1 : ((k : ℝ) + 1) * h = ((m - j : ℕ) : ℝ) * h := by
      rw [← Nat.cast_one, ← Nat.cast_add, show k + 1 = m - j by omega]
    have hj1_le : (j : ℝ) * h + h ≤ T := by
      have := mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.succ_le_of_lt hj_lt_n : ((j : ℝ) + 1) ≤ n) hh.le
      linarith
    have hop := S.norm_realOperator_comp_phiOperator_le hb 1 k hh.le
    simp only [Nat.factorial_one, Nat.cast_one, div_one] at hop
    have hexp_split : Real.exp (ωpos * (((k : ℝ) + 1) * h)) =
        Real.exp (ωpos * ((m : ℝ) * h)) * Real.exp (-(ωpos * ((j : ℝ) * h))) := by
      rw [← Real.exp_add, hk1]; congr 1; rw [Nat.cast_sub hj_lt_m.le]; ring
    have h_lip : ‖S.realOperator ((k : ℝ) * h) (h • S.phiOperator 1 h (Δg j))‖ ≤
        Real.exp (ωpos * ((m : ℝ) * h)) *
          (h * (M_A * L_g) * (Real.exp (-(ωpos * ((j : ℝ) * h))) * ‖e j‖)) := by
      rw [_root_.map_smul, norm_smul, Real.norm_of_nonneg hh.le, ← ContinuousLinearMap.comp_apply]
      refine (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hop (hg ((j : ℝ) * h) ⟨by positivity, by linarith⟩ _ _)
          (norm_nonneg _) (by positivity))) hh.le).trans_eq ?_
      rw [hexp_split]; ring
    have hk_le_m : (k : ℝ) * h + h ≤ (m : ℝ) * h := (by rw [← hk1]; ring :
      (k : ℝ) * h + h = ((m - j : ℕ) : ℝ) * h).trans_le
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m j) hh.le)
    have hq_bd : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        ‖f ((j : ℝ) * h + θ * h) - f ((j : ℝ) * h)‖ ≤ (G₁ * h) * θ ^ 1 := fun θ ⟨hθ0, hθ1⟩ ↦ by
      have hdf := norm_sub_le_of_contDiffOn_one hf hG₁ (x := (j : ℝ) * h)
        (y := (j : ℝ) * h + θ * h) ⟨by positivity, by linarith⟩ ⟨by nlinarith, by nlinarith⟩
      rw [add_sub_cancel_left, abs_of_nonneg (by positivity)] at hdf
      simpa [pow_one, mul_assoc, mul_comm θ h] using hdf
    have h_def : ‖S.realOperator ((k : ℝ) * h) (δ j)‖ ≤
        Real.exp (ωpos * ((m : ℝ) * h)) * (h * ((M_A * G₁ / 2) * h)) :=
      (S.norm_realOperator_smul_integral_le ((k : ℝ) * h) h ((m : ℝ) * h) (G₁ * h) hb
        (by positivity) hh.le hk_le_m 1
        ((continuousOn_affine_comp hf.continuousOn (by positivity) hh.le hj1_le).sub
          continuousOn_const) hq_bd).trans_eq (by dsimp [ωpos]; ring)
    rw [map_sub]; exact (norm_sub_le _ _).trans ((add_le_add h_lip h_def).trans_eq (by ring))
  have hmain := S.discrete_semigroup_gronwall_bound (ωr := ωpos) (E₀ := M_A)
    (μr := M_A * L_g) (δr := (M_A * G₁ / 2) * h) hh.le hM_nn (by positivity) (by positivity)
    e (fun j ↦ h • S.phiOperator 1 h (Δg j) - δ j) n he_step
    (fun m _ ↦ (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (hb.norm_le_mul_exp_max_zero_mul_of_le (by positivity) le_rfl) (norm_nonneg _))) hterm
  rw [show e 0 = u₀ - u 0 by simp [e]] at hmain; exact hmain.trans_eq (by ring)

private theorem duhamel_taylor_two_step (S : StronglyContinuousSemigroup X)
    {g : ℝ → X → X} {T : ℝ} {u : ℝ → X} (hu : S.IsMildSolution g (u 0) T u)
    (hf : ContDiffOn ℝ 2 (fun t ↦ g t (u t)) (Set.Icc 0 T))
    {t γ h : ℝ} (ht : 0 ≤ t) (hγ : 0 < γ) (hh : 0 < h) (htγ : t + γ * h ≤ T) :
    u (t + γ * h) = S.realOperator (γ * h) (u t) + (γ * h) • S.phiOperator 1 (γ * h) (g t (u t)) +
      (γ ^ 2 * h ^ 2) • S.phiOperator 2 (γ * h) (derivWithin (fun s ↦ g s (u s)) (Set.Icc 0 T) t) +
      (γ * h) • ∫ θ in (0 : ℝ)..1, S.realOperator ((1 - θ) * (γ * h))
        (g (t + θ * (γ * h)) (u (t + θ * (γ * h))) - g t (u t) -
          (θ * (γ * h)) • derivWithin (fun s ↦ g s (u s)) (Set.Icc 0 T) t) := by
  set f : ℝ → X := fun s ↦ g s (u s); set f' : ℝ → X := derivWithin f (Set.Icc 0 T)
  have hint_tot := S.continuousOn_realOperator_one_sub_mul (γ * h)
    (continuousOn_affine_comp hf.continuousOn ht (by positivity) htγ)
  have hint0 : IntervalIntegrable
      (fun θ : ℝ ↦ S.realOperator ((1 - θ) * (γ * h)) (f t)) volume 0 1 := by
    simpa using S.intervalIntegrable_phiIntegrand 0 (γ * h) (f t)
  have hint1 : IntervalIntegrable
      (fun θ : ℝ ↦ (γ * h) • (θ • S.realOperator ((1 - θ) * (γ * h)) (f' t))) volume 0 1 := by
    have hb : IntervalIntegrable
        (fun θ : ℝ ↦ θ • S.realOperator ((1 - θ) * (γ * h)) (f' t)) volume 0 1 := by
      simpa using S.intervalIntegrable_phiIntegrand 1 (γ * h) (f' t)
    exact hb.smul (γ * h)
  have hcongr : (fun θ : ℝ ↦ S.realOperator ((1 - θ) * (γ * h))
        (f (t + θ * (γ * h)) - f t - (θ * (γ * h)) • f' t)) =
      fun θ : ℝ ↦ S.realOperator ((1 - θ) * (γ * h)) (f (t + θ * (γ * h))) -
        S.realOperator ((1 - θ) * (γ * h)) (f t) -
        (γ * h) • (θ • S.realOperator ((1 - θ) * (γ * h)) (f' t)) := by
    ext θ; rw [map_sub, map_sub, _root_.map_smul, mul_comm θ (γ * h), mul_smul]
  change u (t + γ * h) = S.realOperator (γ * h) (u t) +
    (γ * h) • S.phiOperator 1 (γ * h) (f t) + (γ ^ 2 * h ^ 2) • S.phiOperator 2 (γ * h) (f' t) +
    (γ * h) • ∫ θ in (0 : ℝ)..1,
      S.realOperator ((1 - θ) * (γ * h)) (f (t + θ * (γ * h)) - f t - (θ * (γ * h)) • f' t)
  rw [hu.apply_add_eq hf.continuousOn ht (mul_pos hγ hh) htγ, hcongr,
    intervalIntegral.integral_sub (hint_tot.sub hint0) hint1,
    intervalIntegral.integral_sub hint_tot hint0, intervalIntegral.integral_smul,
    show ∫ θ in (0 : ℝ)..1, S.realOperator ((1 - θ) * (γ * h)) (f t) =
      S.phiOperator 1 (γ * h) (f t) by simp [phiOperator_succ_apply],
    show ∫ θ in (0 : ℝ)..1, θ • S.realOperator ((1 - θ) * (γ * h)) (f' t) =
      S.phiOperator 2 (γ * h) (f' t) by simp [phiOperator_succ_apply],
    smul_sub, smul_sub, smul_smul, show (γ * h) * (γ * h) = γ ^ 2 * h ^ 2 by ring]; abel

private theorem norm_duhamel_taylor_rem_le (S : StronglyContinuousSemigroup X) {ω M_A T G₂ : ℝ}
    {f : ℝ → X} (hb : S.HasGrowthBound ω M_A) (hT : 0 < T) (hf : ContDiffOn ℝ 2 f (Set.Icc 0 T))
    (hG₂ : ∀ t ∈ Set.Icc 0 T, ‖iteratedDerivWithin 2 f (Set.Icc 0 T) t‖ ≤ G₂)
    {t₀ t τ : ℝ} (ht₀ : 0 ≤ t₀) (ht : 0 ≤ t) (hτ : 0 ≤ τ) (ht₀τ : t₀ + τ ≤ T) (htτ : t + τ ≤ T) :
    ‖S.realOperator t₀ (τ • ∫ θ in (0 : ℝ)..1, S.realOperator ((1 - θ) * τ)
      (f (t + θ * τ) - f t - (θ * τ) • derivWithin f (Set.Icc 0 T) t))‖ ≤
      (M_A * Real.exp (max ω 0 * T) / 6) * G₂ * τ ^ 3 := by
  have hq_cont : ContinuousOn
      (fun θ : ℝ ↦ f (t + θ * τ) - f t - (θ * τ) • derivWithin f (Set.Icc 0 T) t) (Set.Icc 0 1) :=
    ((continuousOn_affine_comp hf.continuousOn ht hτ htτ).sub continuousOn_const).sub
      ((continuousOn_id.mul continuousOn_const).smul continuousOn_const)
  have hq_bd : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖f (t + θ * τ) - f t - (θ * τ) • derivWithin f (Set.Icc 0 T) t‖ ≤
        ((G₂ / 2) * τ ^ 2) * θ ^ 2 := fun θ ⟨hθ0, _⟩ ↦
    (norm_taylor_two_le_of_contDiffOn_two hT hf hG₂ ht (mul_nonneg hθ0 hτ)
      (by nlinarith)).trans_eq (by ring)
  exact (S.norm_realOperator_smul_integral_le t₀ τ T ((G₂ / 2) * τ ^ 2) hb ht₀ hτ ht₀τ 2
    hq_cont hq_bd).trans_eq (by ring)

private theorem norm_hochbruckOstermann_ops_le (S : StronglyContinuousSemigroup X)
    {ω M_A c₂ T h : ℝ} (hb : S.HasGrowthBound ω M_A) (hc₂ : c₂ ∈ Set.Ioc 0 1)
    (hh : h ∈ Set.Ioc 0 T) : let E := M_A * Real.exp (max ω 0 * T)
    ‖S.hochbruckOstermannA21 c₂ h‖ ≤ c₂ * E ∧ (∀ k : ℕ, ((k : ℝ) + 1) * h ≤ T →
        ‖(S.realOperator ((k : ℝ) * h)).comp (S.hochbruckOstermannB2 c₂ h)‖ ≤ E * c₂⁻¹ / 2) ∧
      (∀ k : ℕ, ((k : ℝ) + 1) * h ≤ T →
        ‖(S.realOperator ((k : ℝ) * h)).comp (S.hochbruckOstermannB1 c₂ h)‖ ≤
          (1 + c₂⁻¹ / 2) * E) := by
  rcases hc₂ with ⟨hc₂_pos, hc₂_le⟩; rcases hh with ⟨hh_pos, hh_le⟩
  have hM_nn : 0 ≤ M_A := zero_le_one.trans hb.one_le
  intro E
  have ha : ‖S.hochbruckOstermannA21 c₂ h‖ ≤ c₂ * E := by
    rw [hochbruckOstermannA21_def, norm_smul, Real.norm_of_nonneg hc₂_pos.le]
    have hp := S.norm_phiOperator_le hb 1 (mul_nonneg hc₂_pos.le hh_pos.le)
    simp only [Nat.factorial_one, Nat.cast_one, div_one] at hp
    exact mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by nlinarith) (le_max_right ω 0))) hM_nn))
      hc₂_pos.le
  have hb₂ : ∀ k : ℕ, ((k : ℝ) + 1) * h ≤ T →
      ‖(S.realOperator ((k : ℝ) * h)).comp (S.hochbruckOstermannB2 c₂ h)‖ ≤ E * c₂⁻¹ / 2 :=
    fun k hkT ↦ by
      rw [show (S.realOperator ((k : ℝ) * h)).comp (S.hochbruckOstermannB2 c₂ h) =
          c₂⁻¹ • (S.realOperator ((k : ℝ) * h)).comp (S.phiOperator 2 h) by
        ext v; simp [hochbruckOstermannB2_def],
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc₂_pos.le)]
      have hp := S.norm_realOperator_comp_phiOperator_le hb 2 k hh_pos.le
      rw [show ((2 : ℕ).factorial : ℝ) = 2 by norm_num] at hp
      exact (mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hkT (le_max_right ω 0))) (by positivity)))
        (inv_nonneg.mpr hc₂_pos.le)).trans_eq (by dsimp [E]; ring)
  refine ⟨ha, hb₂, fun k hkT ↦ ?_⟩
  rw [show (S.realOperator ((k : ℝ) * h)).comp (S.hochbruckOstermannB1 c₂ h) =
      (S.realOperator ((k : ℝ) * h)).comp (S.phiOperator 1 h) -
        (S.realOperator ((k : ℝ) * h)).comp (S.hochbruckOstermannB2 c₂ h) by
    ext v; simp [hochbruckOstermannB1_def, hochbruckOstermannB2_def]]
  have hp := S.norm_realOperator_comp_phiOperator_le hb 1 k hh_pos.le
  simp only [Nat.factorial_one, Nat.cast_one, div_one] at hp
  exact (norm_sub_le _ _).trans ((add_le_add (hp.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hkT (le_max_right ω 0))) hM_nn))
    (hb₂ k hkT)).trans_eq (by ring))

private theorem expRK2_local_truncation_le (S : StronglyContinuousSemigroup X)
    {ω M_A L_g c₂ T G₁ G₂ h : ℝ} {g : ℝ → X → X} {u : ℝ → X}
    (hb : S.HasGrowthBound ω M_A) (hLg : 0 ≤ L_g)
    (hg : ∀ t ∈ Set.Icc 0 T, ∀ u₁ u₂ : X, ‖g t u₁ - g t u₂‖ ≤ L_g * ‖u₁ - u₂‖)
    (hu : S.IsMildSolution g (u 0) T u) (hf : ContDiffOn ℝ 2 (fun t ↦ g t (u t)) (Set.Icc 0 T))
    (hG₁ : ∀ t ∈ Set.Icc 0 T, ‖derivWithin (fun s ↦ g s (u s)) (Set.Icc 0 T) t‖ ≤ G₁)
    (hG₂ : ∀ t ∈ Set.Icc 0 T, ‖iteratedDerivWithin 2 (fun s ↦ g s (u s)) (Set.Icc 0 T) t‖ ≤ G₂)
    (hc₂ : c₂ ∈ Set.Ioc 0 1) (hh : h ∈ Set.Ioc 0 T)
    {j k : ℕ} (hj1 : ((j : ℝ) + 1) * h ≤ T) (hkT : ((k : ℝ) + 1) * h ≤ T) :
    let E := M_A * Real.exp (max ω 0 * T)
    let C₁ := L_g * E * (1 / 2 + T / 6) + 1 / 2; let C₂ := (E * c₂⁻¹ / 2) * C₁ + E / 6
    let uHat := S.expRK2Step c₂ (S.hochbruckOstermannA21 c₂ h)
      (S.hochbruckOstermannB1 c₂ h) (S.hochbruckOstermannB2 c₂ h)
      g ((j : ℝ) * h) h (u ((j : ℝ) * h))
    ‖S.realOperator ((k : ℝ) * h) (uHat - u (((j + 1 : ℕ) : ℝ) * h))‖ ≤ C₂ * (G₁ + G₂) * h ^ 3 := by
  obtain ⟨_, hcomp_b₂, _⟩ := S.norm_hochbruckOstermann_ops_le hb hc₂ hh
  rcases hc₂ with ⟨hc₂_pos, hc₂_le⟩; rcases hh with ⟨hh_pos, hh_le⟩
  have hT_pos : 0 < T := lt_of_lt_of_le hh_pos hh_le
  have hM_nn : 0 ≤ M_A := zero_le_one.trans hb.one_le
  have hG₁_nn : 0 ≤ G₁ := (norm_nonneg _).trans (hG₁ 0 ⟨le_rfl, hT_pos.le⟩)
  have hG₂_nn : 0 ≤ G₂ := (norm_nonneg _).trans (hG₂ 0 ⟨le_rfl, hT_pos.le⟩)
  intro E C₁ C₂ uHat
  have hE_pos : 0 < E := mul_pos (zero_lt_one.trans_le hb.one_le) (Real.exp_pos _)
  set f : ℝ → X := fun t ↦ g t (u t); set f' : ℝ → X := derivWithin f (Set.Icc 0 T)
  set tj : ℝ := (j : ℝ) * h
  have htj_nn : 0 ≤ tj := by positivity
  have htjc_le : tj + c₂ * h ≤ T := by nlinarith
  set Rc : X := (c₂ * h) • ∫ θ in (0 : ℝ)..1,
    S.realOperator ((1 - θ) * (c₂ * h)) (f (tj + θ * (c₂ * h)) - f tj - (θ * (c₂ * h)) • f' tj)
  set R1 : X := h • ∫ θ in (0 : ℝ)..1,
    S.realOperator ((1 - θ) * h) (f (tj + θ * h) - f tj - (θ * h) • f' tj)
  have hRc_norm : ‖Rc‖ ≤ (E / 6) * G₂ * T * h ^ 2 := by
    have h0 := S.norm_duhamel_taylor_rem_le hb hT_pos hf hG₂ (t₀ := 0) le_rfl htj_nn
      (by positivity) (by linarith) htjc_le
    rw [S.realOperator_zero, ContinuousLinearMap.id_apply, mul_pow] at h0
    have hh3 : h ^ 3 ≤ T * h ^ 2 := (by ring : h ^ 3 = h * h ^ 2).trans_le
      (mul_le_mul_of_nonneg_right hh_le (sq_nonneg h))
    exact (h0.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (pow_le_one₀ hc₂_pos.le hc₂_le) hh3 (by positivity) zero_le_one)
      (by positivity))).trans_eq (by ring)
  have hSR1_norm : ‖S.realOperator ((k : ℝ) * h) R1‖ ≤ (E / 6) * G₂ * h ^ 3 :=
    S.norm_duhamel_taylor_rem_le hb hT_pos hf hG₂ (by positivity) htj_nn hh_pos.le
      (by linarith) (by linarith)
  set U₂Hat : X := S.expRK2Stage c₂ (S.hochbruckOstermannA21 c₂ h) g tj h (u tj)
  have hstage_norm : ‖U₂Hat - u (tj + c₂ * h)‖ ≤ E * (1 / 2 + T / 6) * (G₁ + G₂) * h ^ 2 := by
    have ha_app : h • S.hochbruckOstermannA21 c₂ h (f tj) =
        (c₂ * h) • S.phiOperator 1 (c₂ * h) (f tj) := by
      rw [hochbruckOstermannA21_def, FunLike.coe_smul, Pi.smul_apply, smul_smul, mul_comm h c₂]
    have herr : U₂Hat - u (tj + c₂ * h) =
        - ((c₂ ^ 2 * h ^ 2) • S.phiOperator 2 (c₂ * h) (f' tj)) - Rc := by
      dsimp only [U₂Hat]; rw [expRK2Stage_def]
      change S.realOperator (c₂ * h) (u tj) + h • S.hochbruckOstermannA21 c₂ h (f tj) -
        u (tj + c₂ * h) = _
      rw [ha_app, S.duhamel_taylor_two_step hu hf htj_nn hc₂_pos hh_pos htjc_le]
      change S.realOperator (c₂ * h) (u tj) + (c₂ * h) • S.phiOperator 1 (c₂ * h) (f tj) -
        (S.realOperator (c₂ * h) (u tj) + (c₂ * h) • S.phiOperator 1 (c₂ * h) (f tj) +
          (c₂ ^ 2 * h ^ 2) • S.phiOperator 2 (c₂ * h) (f' tj) + Rc) = _; abel
    rw [herr]
    have hp2 := S.norm_phiOperator_le hb 2 (mul_nonneg hc₂_pos.le hh_pos.le)
    rw [show ((2 : ℕ).factorial : ℝ) = 2 by norm_num] at hp2
    have hch_le : c₂ * h ≤ T := by nlinarith
    have hphi2_E : ‖S.phiOperator 2 (c₂ * h)‖ ≤ E / 2 := (hp2.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hch_le (le_max_right ω 0)))
      (by positivity))).trans_eq (by dsimp [E]; ring)
    have hterm1 : ‖(c₂ ^ 2 * h ^ 2) • S.phiOperator 2 (c₂ * h) (f' tj)‖ ≤ (E / 2) * G₁ * h ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_one₀ hc₂_pos.le hc₂_le) (sq_nonneg h))
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hphi2_E (hG₁ tj ⟨htj_nn, by linarith⟩) (norm_nonneg _) (by positivity)))
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have htri : ‖- ((c₂ ^ 2 * h ^ 2) • S.phiOperator 2 (c₂ * h) (f' tj)) - Rc‖ ≤
        ‖(c₂ ^ 2 * h ^ 2) • S.phiOperator 2 (c₂ * h) (f' tj)‖ + ‖Rc‖ := by
      simpa [sub_eq_add_neg] using
        norm_add_le (- ((c₂ ^ 2 * h ^ 2) • S.phiOperator 2 (c₂ * h) (f' tj))) (- Rc)
    refine (htri.trans (add_le_add hterm1 hRc_norm)).trans ?_
    have : 0 ≤ E * ((T / 6) * G₁ + (1 / 2) * G₂) * h ^ 2 := by positivity
    linarith
  set dTilde : X := g (tj + c₂ * h) U₂Hat - f tj - (c₂ * h) • f' tj
  have hdTilde_norm : ‖dTilde‖ ≤ C₁ * (G₁ + G₂) * h ^ 2 := by
    rw [show dTilde = (g (tj + c₂ * h) U₂Hat - g (tj + c₂ * h) (u (tj + c₂ * h))) +
      (f (tj + c₂ * h) - f tj - (c₂ * h) • f' tj) by dsimp [dTilde, f]; abel]
    have hlip_d := (hg (tj + c₂ * h) ⟨by positivity, htjc_le⟩ _ _).trans
      (mul_le_mul_of_nonneg_left hstage_norm hLg)
    have hq := norm_taylor_two_le_of_contDiffOn_two hT_pos hf hG₂ htj_nn (by positivity) htjc_le
    rw [mul_pow] at hq
    have hq_c : ‖f (tj + c₂ * h) - f tj - (c₂ * h) • f' tj‖ ≤ (1 / 2) * (G₁ + G₂) * h ^ 2 := by
      have := hq.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_one₀ hc₂_pos.le hc₂_le) (sq_nonneg h)) (by positivity))
      nlinarith [sq_nonneg h]
    exact (norm_add_le _ _).trans ((add_le_add hlip_d hq_c).trans_eq (by dsimp [C₁]; ring))
  have huHat_sub : uHat - u (((j + 1 : ℕ) : ℝ) * h) =
      h • S.hochbruckOstermannB2 c₂ h dTilde - R1 := by
    have hstep_hat : uHat = S.realOperator h (u tj) + h • S.phiOperator 1 h (f tj) +
        (h ^ 2) • S.phiOperator 2 h (f' tj) + h • S.hochbruckOstermannB2 c₂ h dTilde := by
      dsimp only [uHat]; rw [expRK2Step_def]
      change S.realOperator h (u tj) + h • S.hochbruckOstermannB1 c₂ h (f tj) +
        h • S.hochbruckOstermannB2 c₂ h (g (tj + c₂ * h) U₂Hat) = _
      rw [show g (tj + c₂ * h) U₂Hat = f tj + (c₂ * h) • f' tj + dTilde by dsimp [dTilde]; abel,
        _root_.map_add, _root_.map_add, _root_.map_smul, smul_add, smul_add]
      have hb12 : h • S.hochbruckOstermannB1 c₂ h (f tj) +
          h • S.hochbruckOstermannB2 c₂ h (f tj) = h • S.phiOperator 1 h (f tj) := by
        rw [← smul_add, ← Pi.add_apply, ← FunLike.coe_add, S.hochbruckOstermannB1_add_B2 c₂ h]
      have hcb2 : h • ((c₂ * h) • S.hochbruckOstermannB2 c₂ h (f' tj)) =
          (h ^ 2) • S.phiOperator 2 h (f' tj) := by
        have hc_smul : c₂ • S.hochbruckOstermannB2 c₂ h (f' tj) = S.phiOperator 2 h (f' tj) := by
          rw [← Pi.smul_apply, ← FunLike.coe_smul, S.smul_hochbruckOstermannB2 hc₂_pos.ne' h]
        rw [mul_comm c₂ h, mul_smul, hc_smul, ← mul_smul, sq]
      rw [← add_assoc, ← add_assoc,
        add_assoc (S.realOperator h (u tj)) (h • S.hochbruckOstermannB1 c₂ h (f tj)) _, hb12, hcb2]
    have hduh_1' : u (tj + 1 * h) = S.realOperator h (u tj) + h • S.phiOperator 1 h (f tj) +
        (h ^ 2) • S.phiOperator 2 h (f' tj) + R1 := by
      simpa [one_mul, one_pow, f, f', R1] using
        S.duhamel_taylor_two_step hu hf htj_nn zero_lt_one hh_pos (by linarith)
    rw [hstep_hat, show ((j + 1 : ℕ) : ℝ) * h = tj + 1 * h by dsimp [tj]; push_cast; ring, hduh_1']
    abel
  rw [huHat_sub, map_sub, _root_.map_smul, ← ContinuousLinearMap.comp_apply]
  have hb2_d := (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul (hcomp_b₂ k hkT) hdTilde_norm (norm_nonneg _) (by positivity))
  have hsub_tri : ‖h • ((S.realOperator ((k : ℝ) * h)).comp (S.hochbruckOstermannB2 c₂ h)) dTilde -
      S.realOperator ((k : ℝ) * h) R1‖ ≤
      h * ‖((S.realOperator ((k : ℝ) * h)).comp (S.hochbruckOstermannB2 c₂ h)) dTilde‖ +
        ‖S.realOperator ((k : ℝ) * h) R1‖ := by
    simpa [norm_smul, Real.norm_of_nonneg hh_pos.le] using norm_sub_le
      (h • ((S.realOperator ((k : ℝ) * h)).comp (S.hochbruckOstermannB2 c₂ h)) dTilde)
      (S.realOperator ((k : ℝ) * h) R1)
  refine (hsub_tri.trans (add_le_add (mul_le_mul_of_nonneg_left hb2_d hh_pos.le)
    hSR1_norm)).trans ?_
  dsimp [C₂]; have : 0 ≤ (E / 6) * G₁ * h ^ 3 := by positivity
  linarith

private theorem expRK2_stability_step_le (S : StronglyContinuousSemigroup X)
    {ω M_A L_g c₂ T h : ℝ} {g : ℝ → X → X} (hb : S.HasGrowthBound ω M_A) (hLg : 0 ≤ L_g)
    (hg : ∀ t ∈ Set.Icc 0 T, ∀ u₁ u₂ : X, ‖g t u₁ - g t u₂‖ ≤ L_g * ‖u₁ - u₂‖)
    (hc₂ : c₂ ∈ Set.Ioc 0 1) (hh : h ∈ Set.Ioc 0 T) {t : ℝ} (ht : 0 ≤ t) (ht1 : t + h ≤ T)
    {k : ℕ} (hkT : ((k : ℝ) + 1) * h ≤ T) (w₁ w₂ : X) : let E := M_A * Real.exp (max ω 0 * T)
    let Lstar := (1 + c₂⁻¹ / 2) * E * L_g + (E ^ 2 * c₂⁻¹ / 2) * L_g * (1 + T * L_g)
    let a₂₁ := S.hochbruckOstermannA21 c₂ h
    let ψ := S.hochbruckOstermannB1 c₂ h (g t w₁ - g t w₂) +
      S.hochbruckOstermannB2 c₂ h (g (t + c₂ * h) (S.expRK2Stage c₂ a₂₁ g t h w₁) -
        g (t + c₂ * h) (S.expRK2Stage c₂ a₂₁ g t h w₂))
    ‖S.realOperator ((k : ℝ) * h) ψ‖ ≤ Lstar * ‖w₁ - w₂‖ := by
  obtain ⟨ha₂₁_norm, hcomp_b₂, hcomp_b₁⟩ := S.norm_hochbruckOstermann_ops_le hb hc₂ hh
  rcases hc₂ with ⟨hc₂_pos, hc₂_le⟩; rcases hh with ⟨hh_pos, hh_le⟩
  have hT_pos : 0 < T := lt_of_lt_of_le hh_pos hh_le
  intro E Lstar a₂₁ ψ
  have hE_pos : 0 < E := mul_pos (zero_lt_one.trans_le hb.one_le) (Real.exp_pos _)
  have hlip1 : ‖g t w₁ - g t w₂‖ ≤ L_g * ‖w₁ - w₂‖ := hg t ⟨ht, by linarith⟩ w₁ w₂
  have hU2_norm : ‖S.expRK2Stage c₂ a₂₁ g t h w₁ - S.expRK2Stage c₂ a₂₁ g t h w₂‖ ≤
      E * (1 + T * L_g) * ‖w₁ - w₂‖ := by
    rw [expRK2Stage_def, expRK2Stage_def, show S.realOperator (c₂ * h) w₁ + h • a₂₁ (g t w₁) -
        (S.realOperator (c₂ * h) w₂ + h • a₂₁ (g t w₂)) =
      S.realOperator (c₂ * h) (w₁ - w₂) + h • a₂₁ (g t w₁ - g t w₂) by
      rw [map_sub, map_sub, smul_sub]; abel]
    have hop_c := hb.norm_le_mul_exp_max_zero_mul_of_le (by positivity) (by nlinarith : c₂ * h ≤ T)
    have hcT : h * (c₂ * E) ≤ T * (1 * E) :=
      mul_le_mul hh_le (mul_le_mul_of_nonneg_right hc₂_le hE_pos.le) (by positivity) hT_pos.le
    have ha_term : ‖h • a₂₁ (g t w₁ - g t w₂)‖ ≤ E * T * L_g * ‖w₁ - w₂‖ := by
      rw [norm_smul, Real.norm_of_nonneg hh_pos.le]
      have h1 := mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul ha₂₁_norm hlip1 (norm_nonneg _) (by positivity))) hh_pos.le
      exact ((by linarith : h * ‖a₂₁ (g t w₁ - g t w₂)‖ ≤ (h * (c₂ * E)) * (L_g * ‖w₁ - w₂‖)).trans
        (mul_le_mul_of_nonneg_right hcT (by positivity))).trans_eq (by ring)
    exact (norm_add_le _ _).trans ((add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hop_c (norm_nonneg _))) ha_term).trans_eq (by ring))
  have hlip2 := (hg (t + c₂ * h) ⟨by positivity, by nlinarith⟩ _ _).trans
    (mul_le_mul_of_nonneg_left hU2_norm hLg)
  dsimp only [ψ]
  rw [_root_.map_add, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply]
  exact (norm_add_le _ _).trans ((add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hcomp_b₁ k hkT) hlip1 (norm_nonneg _) (by positivity)))
    ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hcomp_b₂ k hkT) hlip2 (norm_nonneg _) (by positivity)))).trans_eq
    (by dsimp [Lstar]; ring))

/-- Hochbruck–Ostermann stiff order-2 global convergence theorem: for any $C_0$-semigroup with
growth bound $(\omega, M_A)$, $L_g$-Lipschitz nonlinearity $g$ on $[0, T] \times X$, mild solution
$u$ with $t \mapsto g(t, u(t))$ $C^2$ on $[0, T]$ of first/second derivatives bounded by $G_1, G_2$,
node $c_2 \in (0, 1]$, $h \in (0, T]$, and $n h \le T$, the canonical two-stage ExpRK iterates
satisfy $\|u_n - u(n h)\| \le C_{\mathrm{HO}}(\|u_0 - u(0)\| + (G_1 + G_2) h^2)$. -/
theorem norm_expRK2Iter_sub_le (S : StronglyContinuousSemigroup X)
    {ω M_A L_g c₂ T G₁ G₂ : ℝ} {g : ℝ → X → X} {u : ℝ → X}
    (hb : S.HasGrowthBound ω M_A) (hLg : 0 ≤ L_g)
    (hg : ∀ t ∈ Set.Icc 0 T, ∀ u₁ u₂ : X, ‖g t u₁ - g t u₂‖ ≤ L_g * ‖u₁ - u₂‖)
    (hu : S.IsMildSolution g (u 0) T u) (hf : ContDiffOn ℝ 2 (fun t ↦ g t (u t)) (Set.Icc 0 T))
    (hG₁ : ∀ t ∈ Set.Icc 0 T, ‖derivWithin (fun s ↦ g s (u s)) (Set.Icc 0 T) t‖ ≤ G₁)
    (hG₂ : ∀ t ∈ Set.Icc 0 T, ‖iteratedDerivWithin 2 (fun s ↦ g s (u s)) (Set.Icc 0 T) t‖ ≤ G₂)
    (hc₂ : c₂ ∈ Set.Ioc 0 1) {h : ℝ} (hh : h ∈ Set.Ioc 0 T) (u₀ : X) {n : ℕ}
    (hn : (n : ℝ) * h ≤ T) : ‖S.expRK2Iter c₂ (S.hochbruckOstermannA21 c₂ h)
        (S.hochbruckOstermannB1 c₂ h) (S.hochbruckOstermannB2 c₂ h) g h u₀ n - u ((n : ℝ) * h)‖ ≤
      hochbruckOstermannConst M_A ω L_g c₂ T * (‖u₀ - u 0‖ + (G₁ + G₂) * h ^ 2) := by
  have hc₂_pos : 0 < c₂ := hc₂.1; have hh_pos : 0 < h := hh.1
  have hT_pos : 0 < T := lt_of_lt_of_le hh.1 hh.2
  have hM_nn : 0 ≤ M_A := zero_le_one.trans hb.one_le
  have hG₁_nn : 0 ≤ G₁ := (norm_nonneg _).trans (hG₁ 0 ⟨le_rfl, hT_pos.le⟩)
  have hG₂_nn : 0 ≤ G₂ := (norm_nonneg _).trans (hG₂ 0 ⟨le_rfl, hT_pos.le⟩)
  set E : ℝ := M_A * Real.exp (max ω 0 * T)
  set C₁ : ℝ := L_g * E * (1 / 2 + T / 6) + 1 / 2; set C₂ : ℝ := (E * c₂⁻¹ / 2) * C₁ + E / 6
  set Lstar : ℝ := (1 + c₂⁻¹ / 2) * E * L_g + (E ^ 2 * c₂⁻¹ / 2) * L_g * (1 + T * L_g)
  have hconst_eq : hochbruckOstermannConst M_A ω L_g c₂ T =
      Real.exp (T * Lstar) * (E + T * C₂) := by
    rw [hochbruckOstermannConst_def]
    simp only [max_eq_left hb.one_le, max_eq_left hLg, max_eq_left hT_pos.le, abs_of_pos hc₂_pos]
    rfl
  set a₂₁ := S.hochbruckOstermannA21 c₂ h; set b₁ := S.hochbruckOstermannB1 c₂ h
  set b₂ := S.hochbruckOstermannB2 c₂ h
  set uNum : ℕ → X := S.expRK2Iter c₂ a₂₁ b₁ b₂ g h u₀
  set e : ℕ → X := fun m ↦ uNum m - u ((m : ℝ) * h)
  set uHat : ℕ → X := fun j ↦ S.expRK2Step c₂ a₂₁ b₁ b₂ g ((j : ℝ) * h) h (u ((j : ℝ) * h))
  set Ψ : ℕ → X := fun j ↦ b₁ (g ((j : ℝ) * h) (uNum j) - g ((j : ℝ) * h) (u ((j : ℝ) * h))) +
    b₂ (g ((j : ℝ) * h + c₂ * h) (S.expRK2Stage c₂ a₂₁ g ((j : ℝ) * h) h (uNum j)) -
      g ((j : ℝ) * h + c₂ * h) (S.expRK2Stage c₂ a₂₁ g ((j : ℝ) * h) h (u ((j : ℝ) * h))))
  have he_step : ∀ j < n,
      e (j + 1) = S.realOperator h (e j) + (h • Ψ j + (uHat j - u (((j + 1 : ℕ) : ℝ) * h))) := by
    intro j _; dsimp only [e, uNum, uHat, Ψ]
    rw [expRK2Iter_succ, expRK2Step_def, expRK2Step_def, map_sub, smul_add, map_sub, map_sub,
      smul_sub, smul_sub]; abel
  have hLstar_nn : 0 ≤ Lstar := by positivity
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have hmain := S.discrete_semigroup_gronwall_bound (ωr := 0) (E₀ := E) (μr := Lstar)
    (δr := C₂ * (G₁ + G₂) * h ^ 2) hh_pos.le (by positivity) hLstar_nn (by positivity) e
    (fun j ↦ h • Ψ j + (uHat j - u (((j + 1 : ℕ) : ℝ) * h))) n he_step
    (fun m hm ↦ by
      have hmh_le :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hm : (m : ℝ) ≤ n) hh_pos.le).trans hn
      simpa [zero_mul, Real.exp_zero, mul_one] using (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right
          (hb.norm_le_mul_exp_max_zero_mul_of_le (by positivity) hmh_le) (norm_nonneg _)))
    (fun m hm j hj_lt_m ↦ by
      have hj_lt_n : j < n := lt_of_lt_of_le hj_lt_m hm
      have hj1 := (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.succ_le_of_lt hj_lt_n : ((j : ℝ) + 1) ≤ n) hh_pos.le).trans hn
      have hkT : (((m - 1 - j : ℕ) : ℝ) + 1) * h ≤ T := by
        have hnat : (m - 1 - j : ℕ) + 1 ≤ m := by omega
        have h1 := mul_le_mul_of_nonneg_right
          (by exact_mod_cast hnat : (((m - 1 - j : ℕ) + 1 : ℕ) : ℝ) ≤ m) hh_pos.le
        have h2 := (mul_le_mul_of_nonneg_right (by exact_mod_cast hm : (m : ℝ) ≤ n) hh_pos.le).trans
          hn
        push_cast at h1; linarith
      have hψ := S.expRK2_stability_step_le hb hLg hg hc₂ hh (t := (j : ℝ) * h) (by positivity)
        (by linarith) hkT (uNum j) (u ((j : ℝ) * h))
      have htr := S.expRK2_local_truncation_le hb hLg hg hu hf hG₁ hG₂ hc₂ hh hj1 hkT
      rw [_root_.map_add, _root_.map_smul]
      have htri : ‖h • S.realOperator (((m - 1 - j : ℕ) : ℝ) * h) (Ψ j) +
          S.realOperator (((m - 1 - j : ℕ) : ℝ) * h) (uHat j - u (((j + 1 : ℕ) : ℝ) * h))‖ ≤
          h * ‖S.realOperator (((m - 1 - j : ℕ) : ℝ) * h) (Ψ j)‖ +
            ‖S.realOperator (((m - 1 - j : ℕ) : ℝ) * h) (uHat j - u (((j + 1 : ℕ) : ℝ) * h))‖ := by
        simpa [norm_smul, Real.norm_of_nonneg hh_pos.le] using norm_add_le
          (h • S.realOperator (((m - 1 - j : ℕ) : ℝ) * h) (Ψ j))
          (S.realOperator (((m - 1 - j : ℕ) : ℝ) * h) (uHat j - u (((j + 1 : ℕ) : ℝ) * h)))
      simpa [zero_mul, neg_zero, Real.exp_zero, one_mul] using
        htri.trans ((add_le_add (mul_le_mul_of_nonneg_left hψ hh_pos.le) htr).trans_eq (by ring)))
  simp only [zero_add, show e 0 = u₀ - u 0 by simp [e, uNum]] at hmain
  have hexp_le : Real.exp (Lstar * ((n : ℝ) * h)) ≤ Real.exp (T * Lstar) :=
    Real.exp_le_exp.mpr (by calc Lstar * ((n : ℝ) * h) = ((n : ℝ) * h) * Lstar := by ring
      _ ≤ T * Lstar := mul_le_mul_of_nonneg_right hn hLstar_nn)
  have hlin_le : E * ‖u₀ - u 0‖ + ((n : ℝ) * h) * (C₂ * (G₁ + G₂) * h ^ 2) ≤
      (E + T * C₂) * (‖u₀ - u 0‖ + (G₁ + G₂) * h ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ C₂ * (G₁ + G₂) * h ^ 2)
    have h2 : 0 ≤ E * ((G₁ + G₂) * h ^ 2) + T * C₂ * ‖u₀ - u 0‖ := by positivity
    linarith
  rw [hconst_eq, mul_assoc]
  exact hmain.trans (mul_le_mul hexp_le hlin_le (by positivity) (Real.exp_nonneg _))

end StronglyContinuousSemigroup

/-- Uniform existential Hochbruck–Ostermann stiff order-2 theorem: for $L_g \ge 0$ and
$c_2 \in (0, 1]$, there exists $C_{\mathrm{HO}} > 0$ depending only on $(M_A, \omega, L_g, c_2, T)$
(independent of $S$) bounding
$\|u_n - u(n h)\| \le C_{\mathrm{HO}}(\|u_0 - u(0)\| + (G_1 + G_2) h^2)$
whenever $h \in (0, T]$ and $n h \le T$. -/
theorem exists_hochbruckOstermann_exprk2_bound (M_A ω L_g c₂ T : ℝ)
    (hLg : 0 ≤ L_g) (hc₂ : c₂ ∈ Set.Ioc 0 1) : ∃ C_HO > 0,
      ∀ (S : StronglyContinuousSemigroup X), S.HasGrowthBound ω M_A →
      ∀ {g : ℝ → X → X} {G₁ G₂ : ℝ} {u : ℝ → X},
        (∀ t ∈ Set.Icc 0 T, ∀ u₁ u₂ : X, ‖g t u₁ - g t u₂‖ ≤ L_g * ‖u₁ - u₂‖) →
        S.IsMildSolution g (u 0) T u → ContDiffOn ℝ 2 (fun t ↦ g t (u t)) (Set.Icc 0 T) →
        (∀ t ∈ Set.Icc 0 T, ‖derivWithin (fun s ↦ g s (u s)) (Set.Icc 0 T) t‖ ≤ G₁) →
        (∀ t ∈ Set.Icc 0 T, ‖iteratedDerivWithin 2 (fun s ↦ g s (u s)) (Set.Icc 0 T) t‖ ≤ G₂) →
        ∀ {h : ℝ}, h ∈ Set.Ioc 0 T → ∀ (u₀ : X) {n : ℕ}, (n : ℝ) * h ≤ T →
          ‖S.expRK2Iter c₂ (S.hochbruckOstermannA21 c₂ h)
              (S.hochbruckOstermannB1 c₂ h) (S.hochbruckOstermannB2 c₂ h) g h u₀ n -
            u ((n : ℝ) * h)‖ ≤ C_HO * (‖u₀ - u 0‖ + (G₁ + G₂) * h ^ 2) :=
  ⟨hochbruckOstermannConst M_A ω L_g c₂ T, hochbruckOstermannConst_pos M_A ω L_g c₂ T,
    fun S hb _ _ _ _ hg hu hf hG₁ hG₂ _ hh u₀ _ hn ↦
      S.norm_expRK2Iter_sub_le hb hLg hg hu hf hG₁ hG₂ hc₂ hh u₀ hn⟩

end CompleteSpace

end TauCeti.Semigroups
