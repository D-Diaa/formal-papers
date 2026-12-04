module

public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.Defs
public import TauCeti.Analysis.Semigroups.Identity

import TauCeti.Analysis.Semigroups.Generator.Closed

/-!
# Mild-Solution Duhamel Theory, Uniform Stiff $\varphi$-Bounds, and Generator Recurrence

Stepwise Duhamel variation of constants and nontrivial separation witnesses for `IsMildSolution`,
together with uniform stiff operator-norm bounds for $S(m h) \circ \varphi_k(h A)$ and the exact
unbounded generator recurrence $h A \varphi_{k+1}(h A) v = \varphi_k(h A) v - \frac{1}{k!} v$ on
real Banach spaces over `TauCeti.Semigroups.StronglyContinuousSemigroup`.

## Main declarations

- `TauCeti.Semigroups.StronglyContinuousSemigroup.isMildSolution_of_continuousOn`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.IsMildSolution.apply_add_eq`: continuous-forcing
  constructor and stepwise Duhamel variation-of-constants identity for mild solutions.
- `TauCeti.Semigroups.StronglyContinuousSemigroup.id_isMildSolution_const`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.exists_isMildSolution`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.exists_not_isMildSolution`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.id_phiOperator`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.exists_phiOperator_ne_zero`: nontrivial positive
  and negative separation witnesses for `IsMildSolution` and nontrivial evaluation witnesses for
  `phiOperator`.
- `TauCeti.Semigroups.StronglyContinuousSemigroup.norm_realOperator_comp_phiOperator_le`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.norm_phiOperator_le`: uniform stiff operator-norm
  bounds for $S(m h) \circ \varphi_k(h A)$ and $\varphi_k(h A)$.
- `TauCeti.Semigroups.StronglyContinuousSemigroup.phiOperator_succ_smul_generator`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.phiOperator_succ_mem_domain`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.smul_generator_phiOperator_succ`: exact unbounded
  generator recurrence on $D(A)$ and extension to all of $X$ via closedness of $A$.
-/

@[expose] public section
open MeasureTheory
open scoped NNReal Topology

namespace TauCeti.Semigroups

private theorem integral_pow_div_factorial (k : ℕ) :
    ∫ θ in (0 : ℝ)..1, θ ^ k / (k.factorial : ℝ) = (((k + 1).factorial : ℝ))⁻¹ := by
  rw [intervalIntegral.integral_div, integral_pow]
  have : (k : ℝ) + 1 ≠ 0 := by positivity
  have : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [zero_pow (Nat.succ_ne_zero k), sub_zero, one_pow, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]; field_simp

section CompleteSpace
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

namespace StronglyContinuousSemigroup

private theorem continuous_realOperator_one_sub_mul (S : StronglyContinuousSemigroup X) (h : ℝ)
    (v : X) : Continuous fun θ : ℝ ↦ S.realOperator ((1 - θ) * h) v :=
  (S.continuous_realOperator_apply v).comp (by fun_prop)

/-- Constructor for `IsMildSolution` when $s \mapsto g(s, u(s))$ is continuous on $[0, T]$. -/
theorem isMildSolution_of_continuousOn (S : StronglyContinuousSemigroup X) {g : ℝ → X → X}
    {u₀ : X} {T : ℝ} {u : ℝ → X} (hT : 0 ≤ T) (hu_cont : ContinuousOn u (Set.Icc 0 T))
    (hg_cont : ContinuousOn (fun s ↦ g s (u s)) (Set.Icc 0 T)) (hduhamel : ∀ t ∈ Set.Icc 0 T,
      u t = S.realOperator t u₀ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (g s (u s))) :
    S.IsMildSolution g u₀ T u := by
  rw [isMildSolution_iff]
  refine ⟨hT, hu_cont, fun t ht ↦ ⟨ContinuousOn.intervalIntegrable ?_, hduhamel t ht⟩⟩
  rw [Set.uIcc_of_le ht.1]
  exact S.continuousOn_realOperator_apply (continuousOn_const.sub continuousOn_id)
    (hg_cont.mono (Set.Icc_subset_Icc_right ht.2))

/-- Stepwise Duhamel variation-of-constants identity on $[t, t + \tau] \subseteq [0, T]$
($t \ge 0$, $\tau > 0$). -/
theorem IsMildSolution.apply_add_eq {S : StronglyContinuousSemigroup X} {g : ℝ → X → X}
    {u₀ : X} {T : ℝ} {u : ℝ → X} (hu : S.IsMildSolution g u₀ T u)
    (hf : ContinuousOn (fun s ↦ g s (u s)) (Set.Icc 0 T))
    {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 < τ) (htτ : t + τ ≤ T) : u (t + τ) = S.realOperator τ (u t) +
      τ • ∫ θ in (0 : ℝ)..1, S.realOperator ((1 - θ) * τ) (g (t + θ * τ) (u (t + θ * τ))) := by
  set f : ℝ → X := fun s ↦ g s (u s)
  have ht_mem : t ∈ Set.Icc 0 T := ⟨ht, by linarith⟩
  have hcont_all : ContinuousOn (fun s ↦ S.realOperator (t + τ - s) (f s)) (Set.Icc 0 (t + τ)) :=
    S.continuousOn_realOperator_apply (continuousOn_const.sub continuousOn_id)
      (hf.mono (Set.Icc_subset_Icc_right htτ))
  have hint_0t : IntervalIntegrable (fun s ↦ S.realOperator (t + τ - s) (f s)) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le ht]
    exact hcont_all.mono (Set.Icc_subset_Icc_right (by linarith))
  have hint_t : IntervalIntegrable (fun s ↦ S.realOperator (t + τ - s) (f s)) volume t (t + τ) := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le (by linarith)]
    exact hcont_all.mono (Set.Icc_subset_Icc_left ht)
  rw [hu.duhamel_eq ⟨by linarith, htτ⟩,
    ← intervalIntegral.integral_add_adjacent_intervals hint_0t hint_t]
  have hfirst : ∫ s in (0 : ℝ)..t, S.realOperator (t + τ - s) (f s) =
      S.realOperator τ (∫ s in (0 : ℝ)..t, S.realOperator (t - s) (f s)) := by
    rw [← (S.realOperator τ).intervalIntegral_comp_comm (hu.intervalIntegrable ht_mem)]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht] at hs
    rw [show t + τ - s = τ + (t - s) by ring,
      S.realOperator_add_apply τ (t - s) hτ.le (sub_nonneg.mpr hs.2)]
  have hcomp := intervalIntegral.integral_comp_mul_add
    (fun s ↦ S.realOperator (t + τ - s) (f s)) hτ.ne' t (a := 0) (b := 1)
  simp only [mul_zero, zero_add, mul_one] at hcomp; rw [add_comm τ t] at hcomp
  rw [hfirst, show S.realOperator (t + τ) u₀ = S.realOperator τ (S.realOperator t u₀) by
    rw [add_comm t τ, S.realOperator_add_apply τ t hτ.le ht], ← add_assoc, ← _root_.map_add,
    ← hu.duhamel_eq ht_mem, ← show τ • ∫ x in (0 : ℝ)..1,
      S.realOperator (t + τ - (τ * x + t)) (f (τ * x + t)) =
      ∫ x in t..(t + τ), S.realOperator (t + τ - x) (f x) by rw [hcomp, smul_inv_smul₀ hτ.ne']]
  congr 2; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [show t + τ - (τ * θ + t) = (1 - θ) * τ by ring, show τ * θ + t = t + θ * τ by ring]

/-- For the identity semigroup $S(t) = I_X$ and constant forcing $g(t, u) = v$, the affine curve
$t \mapsto u_0 + t \cdot v$ is a mild solution on $[0, T]$ for every $T \ge 0$. -/
theorem id_isMildSolution_const {T : ℝ} (hT : 0 ≤ T) (u₀ v : X) :
    (StronglyContinuousSemigroup.id X).IsMildSolution (fun _ _ ↦ v) u₀ T (fun t ↦ u₀ + t • v) := by
  refine (StronglyContinuousSemigroup.id X).isMildSolution_of_continuousOn hT
    (Continuous.continuousOn (by fun_prop)) continuousOn_const fun t _ ↦ ?_
  simp [StronglyContinuousSemigroup.realOperator_def]

/-- Positive separation witness on any nontrivial real Banach space: there exist a $C_0$-semigroup
with contraction growth bound $(0, 1)$, a forcing $g$, and a non-constant trajectory $u$ on $[0, 1]$
satisfying `IsMildSolution`. -/
theorem exists_isMildSolution [Nontrivial X] :
    ∃ (S : StronglyContinuousSemigroup X) (g : ℝ → X → X) (u₀ : X) (u : ℝ → X),
      S.HasGrowthBound 0 1 ∧ u 1 ≠ u 0 ∧ S.IsMildSolution g u₀ 1 u := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  exact ⟨StronglyContinuousSemigroup.id X, fun _ _ ↦ v, 0, fun t ↦ 0 + t • v,
    StronglyContinuousSemigroup.id_hasGrowthBound, by simpa using hv,
    id_isMildSolution_const zero_le_one 0 v⟩

/-- Negative separation witness on any nontrivial real Banach space: there exist a $C_0$-semigroup
with contraction growth bound $(0, 1)$, a forcing $g$, and a continuous curve $u$ on $[0, 1]$ with
$u(0) = u_0$ that fails Duhamel's mild-solution equation. -/
theorem exists_not_isMildSolution [Nontrivial X] :
    ∃ (S : StronglyContinuousSemigroup X) (g : ℝ → X → X) (u₀ : X) (u : ℝ → X),
      S.HasGrowthBound 0 1 ∧ ContinuousOn u (Set.Icc 0 1) ∧ u 0 = u₀ ∧
        ¬ S.IsMildSolution g u₀ 1 u := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  refine ⟨StronglyContinuousSemigroup.id X, fun _ _ ↦ v, 0, fun _ ↦ 0,
    StronglyContinuousSemigroup.id_hasGrowthBound, continuousOn_const, rfl, fun h ↦ hv ?_⟩
  simpa [StronglyContinuousSemigroup.realOperator_def] using
    (h.duhamel_eq (t := 1) ⟨zero_le_one, le_rfl⟩).symm

/-- For the identity semigroup $S(t) = I_X$, $\varphi_k(h \cdot 0) = \frac{1}{k!} I_X$ for every
$k \in \mathbb{N}$ and $h \in \mathbb{R}$. -/
theorem id_phiOperator (k : ℕ) (h : ℝ) :
    (StronglyContinuousSemigroup.id X).phiOperator k h =
      (k.factorial : ℝ)⁻¹ • ContinuousLinearMap.id ℝ X := by
  ext v; rcases k with _ | k
  · simp [StronglyContinuousSemigroup.realOperator_def]
  · simp only [phiOperator_succ_apply, StronglyContinuousSemigroup.realOperator_def,
      StronglyContinuousSemigroup.id_apply_apply, ContinuousLinearMap.id_apply, FunLike.coe_smul,
      Pi.smul_apply]
    rw [intervalIntegral.integral_smul_const, integral_pow_div_factorial]

/-- Nontrivial evaluation witness for `phiOperator` on any nontrivial real Banach space: for every
$k \in \mathbb{N}$ and $h \in \mathbb{R}$, there exist a contraction $C_0$-semigroup $S$ and a
vector $v \in X$ with $\varphi_k(h A) v \ne 0$. -/
theorem exists_phiOperator_ne_zero [Nontrivial X] (k : ℕ) (h : ℝ) :
    ∃ (S : StronglyContinuousSemigroup X) (v : X),
      S.HasGrowthBound 0 1 ∧ S.phiOperator k h v ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  refine ⟨StronglyContinuousSemigroup.id X, v, StronglyContinuousSemigroup.id_hasGrowthBound, ?_⟩
  rw [id_phiOperator, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply]
  exact smul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero)) hv

/-! ### Uniform Stiff Operator Bounds and Unbounded Generator Recurrence -/

/-- Uniform stiff operator-norm bound for $S(m h) \circ \varphi_k(h A)$ ($k, m \ge 0$, $h \ge 0$)
under growth bound $\|S(t)\| \le M_A e^{\omega t}$:
$\|S(m h) \circ \varphi_k(h A)\| \le \frac{M_A}{k!} e^{\max(\omega, 0)(m + 1) h}$. -/
theorem norm_realOperator_comp_phiOperator_le (S : StronglyContinuousSemigroup X) {ω M_A : ℝ}
    (hb : S.HasGrowthBound ω M_A) (k m : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    ‖(S.realOperator ((m : ℝ) * h)).comp (S.phiOperator k h)‖ ≤
      (M_A / (k.factorial : ℝ)) * Real.exp (max ω 0 * (((m : ℝ) + 1) * h)) := by
  have hM_nn : 0 ≤ M_A := zero_le_one.trans hb.one_le
  have hmh_nn : 0 ≤ (m : ℝ) * h := by positivity
  rcases k with _ | k
  · rw [phiOperator_zero, ← S.realOperator_add _ _ hmh_nn hh,
      show (m : ℝ) * h + h = ((m : ℝ) + 1) * h by ring, Nat.factorial_zero, Nat.cast_one, div_one]
    exact hb.norm_le_mul_exp_max_zero_mul_of_le (by positivity) le_rfl
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [ContinuousLinearMap.comp_apply, phiOperator_succ_apply,
      ← (S.realOperator ((m : ℝ) * h)).intervalIntegral_comp_comm
        (S.intervalIntegrable_phiIntegrand k h v)]
    set B := M_A * Real.exp (max ω 0 * (((m : ℝ) + 1) * h)) * ‖v‖
    have hgi : IntervalIntegrable (fun θ : ℝ ↦ (θ ^ k / (k.factorial : ℝ)) * B) volume 0 1 :=
      (((continuous_pow k).div_const _).mul continuous_const).intervalIntegrable 0 1
    have hle : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ‖S.realOperator ((m : ℝ) * h)
          ((θ ^ k / (k.factorial : ℝ)) • S.realOperator ((1 - θ) * h) v)‖ ≤
          (θ ^ k / (k.factorial : ℝ)) * B := fun θ ⟨hθ0, hθ1⟩ ↦ by
      have h1θ := mul_nonneg (sub_nonneg.mpr hθ1) hh
      rw [_root_.map_smul, ← S.realOperator_add_apply _ _ hmh_nn h1θ,
        show (m : ℝ) * h + (1 - θ) * h = ((m : ℝ) + 1 - θ) * h by ring, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (((S.realOperator _).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hb.norm_le_mul_exp_max_zero_mul_of_le (by nlinarith)
          (mul_le_mul_of_nonneg_right (by linarith) hh)) (norm_nonneg v))) (by positivity)
    refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun θ hθ ↦ hle θ ⟨hθ.1.le, hθ.2⟩) hgi).trans_eq ?_
    rw [intervalIntegral.integral_mul_const, integral_pow_div_factorial]; dsimp [B]; ring

/-- Uniform stiff operator-norm bound $\|\varphi_k(h A)\| \le \frac{M_A}{k!} e^{\max(\omega, 0) h}$
for every $k \ge 0$ and $h \ge 0$. -/
theorem norm_phiOperator_le (S : StronglyContinuousSemigroup X) {ω M_A : ℝ}
    (hb : S.HasGrowthBound ω M_A) (k : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    ‖S.phiOperator k h‖ ≤ (M_A / (k.factorial : ℝ)) * Real.exp (max ω 0 * h) := by
  simpa using S.norm_realOperator_comp_phiOperator_le hb k 0 hh

/-- Exact generator recurrence on the generator domain: for every $k \ge 0$, $h > 0$, and
$v \in D(A)$, $\varphi_{k+1}(h A)(h A v) = \varphi_k(h A) v - \frac{1}{k!} v$. -/
theorem phiOperator_succ_smul_generator (S : StronglyContinuousSemigroup X) (k : ℕ) {h : ℝ}
    (hh : 0 < h) (v : S.domain) :
    S.phiOperator (k + 1) h (h • S.generator ⟨v, by rw [S.generator_domain]; exact v.property⟩) =
      S.phiOperator k h v - (k.factorial : ℝ)⁻¹ • (v : X) := by
  let Av : X := S.generator ⟨v, by rw [S.generator_domain]; exact v.property⟩
  have horbit_deriv : ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ S.realOperator ((1 - s) * h) (v : X))
        (- S.realOperator ((1 - θ) * h) (h • Av)) θ := fun θ ⟨_, hθ1⟩ ↦ by
    have hs_pos : 0 < (1 - θ) * h := mul_pos (sub_pos.mpr hθ1) hh
    have hd := S.realOperator_hasDerivWithinAt_Ici v hs_pos.le
    rw [S.realOperator_generator_map v] at hd
    have hlin : HasDerivAt (fun s : ℝ ↦ (1 - s) * h) (-h) θ := by
      simpa using ((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id θ)).mul_const h
    exact ((hd.hasDerivAt (Ici_mem_nhds hs_pos)).scomp θ hlin).congr_deriv
      (by rw [neg_smul, ← _root_.map_smul])
  rcases k with _ | m
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
      (f := fun θ : ℝ ↦ S.realOperator ((1 - θ) * h) (v : X)) zero_le_one
      (S.continuous_realOperator_one_sub_mul h v).continuousOn
      (fun θ hθ ↦ (horbit_deriv θ hθ).hasDerivWithinAt)
      ((S.continuous_realOperator_one_sub_mul h (h • Av)).neg.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_neg, show ((1 : ℝ) - 0) * h = h by ring, sub_self, zero_mul,
      S.realOperator_zero, ContinuousLinearMap.id_apply] at hftc
    simp only [phiOperator_succ_apply, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_self one_ne_zero, one_smul, phiOperator_zero, inv_one]
    exact neg_inj.mp (by rw [neg_sub]; exact hftc)
  · set F : ℝ → X := fun θ ↦
      (θ ^ (m + 1) / ((m + 1).factorial : ℝ)) • S.realOperator ((1 - θ) * h) (v : X)
    have hF_deriv : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F
        ((θ ^ m / (m.factorial : ℝ)) • S.realOperator ((1 - θ) * h) (v : X) -
          (θ ^ (m + 1) / ((m + 1).factorial : ℝ)) • S.realOperator ((1 - θ) * h) (h • Av)) θ :=
      fun θ hθ ↦ by
        have hscal : HasDerivAt (fun s : ℝ ↦ s ^ (m + 1) / ((m + 1).factorial : ℝ))
            (θ ^ m / (m.factorial : ℝ)) θ :=
          ((hasDerivAt_pow (m + 1) θ).div_const ((m + 1).factorial : ℝ)).congr_deriv (by
            have : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
            have : (m : ℝ) + 1 ≠ 0 := by positivity
            rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
            field_simp)
        exact (hscal.smul (horbit_deriv θ hθ)).congr_deriv (by rw [smul_neg]; abel)
    have hint1 := S.intervalIntegrable_phiIntegrand m h (v : X)
    have hint2 := S.intervalIntegrable_phiIntegrand (m + 1) h (h • Av)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f := F) zero_le_one
      (((continuous_pow (m + 1)).div_const _).smul
        (S.continuous_realOperator_one_sub_mul h v)).continuousOn
      (fun θ hθ ↦ (hF_deriv θ hθ).hasDerivWithinAt) (hint1.sub hint2)
    rw [intervalIntegral.integral_sub hint1 hint2,
      show F 1 = (((m + 1).factorial : ℝ)⁻¹) • (v : X) by simp [F, one_div],
      show F 0 = 0 by simp [F, zero_pow (Nat.succ_ne_zero m)], sub_zero] at hftc
    simp only [phiOperator_succ_apply] at hftc ⊢; rw [← hftc]; abel

private theorem map_phiOperator_comm (S : StronglyContinuousSemigroup X) (k : ℕ) {h : ℝ}
    (hh : 0 ≤ h) (s : ℝ≥0) (v : X) : S s (S.phiOperator k h v) = S.phiOperator k h (S s v) := by
  rw [← S.realOperator_coe s]
  rcases k with _ | k
  · rw [phiOperator_zero, ← S.realOperator_add_apply _ _ s.coe_nonneg hh, add_comm,
      S.realOperator_add_apply _ _ hh s.coe_nonneg]
  · rw [phiOperator_succ_apply, phiOperator_succ_apply,
      ← (S.realOperator (s : ℝ)).intervalIntegral_comp_comm
        (S.intervalIntegrable_phiIntegrand k h v)]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hθ
    have h1θ : 0 ≤ (1 - θ) * h := mul_nonneg (sub_nonneg.mpr hθ.2) hh
    rw [_root_.map_smul, ← S.realOperator_add_apply _ _ s.coe_nonneg h1θ, add_comm,
      S.realOperator_add_apply _ _ h1θ s.coe_nonneg]

private theorem phiOperator_succ_mem_generator_graph (S : StronglyContinuousSemigroup X) (k : ℕ)
    {h : ℝ} (hh : 0 < h) (v : X) : (S.phiOperator (k + 1) h v,
      h⁻¹ • (S.phiOperator k h v - (k.factorial : ℝ)⁻¹ • v)) ∈ S.generator.graph := by
  let Φ : X → X × X := fun w ↦
    (S.phiOperator (k + 1) h w, h⁻¹ • (S.phiOperator k h w - (k.factorial : ℝ)⁻¹ • w))
  refine closure_minimal (fun w hw ↦ ?_)
    (S.isClosed_generator.preimage (f := Φ) (by fun_prop)) (S.dense_domain v)
  obtain ⟨hmem, hgen⟩ := S.generator_commute_of_commute (S.phiOperator (k + 1) h)
    (S.map_phiOperator_comm (k + 1) hh.le) ⟨w, hw⟩
  change Φ w ∈ (S.generator.graph : Set (X × X))
  rw [SetLike.mem_coe, LinearPMap.mem_graph_iff]
  refine ⟨⟨S.phiOperator (k + 1) h w, by rw [S.generator_domain]; exact hmem⟩, rfl, ?_⟩
  have hrec := S.phiOperator_succ_smul_generator k hh ⟨w, hw⟩
  rw [_root_.map_smul] at hrec; exact hgen.trans ((eq_inv_smul_iff₀ hh.ne').mpr hrec)

/-- For every $k \ge 0$, $h > 0$, and $v \in X$, $\varphi_{k+1}(h A) v$ belongs to the generator
domain $D(A)$. -/
theorem phiOperator_succ_mem_domain (S : StronglyContinuousSemigroup X) (k : ℕ) {h : ℝ}
    (hh : 0 < h) (v : X) : S.phiOperator (k + 1) h v ∈ S.domain := by
  have hgraph := S.phiOperator_succ_mem_generator_graph k hh v
  rw [LinearPMap.mem_graph_iff] at hgraph; obtain ⟨z, hz, _⟩ := hgraph; dsimp only at hz
  rw [← S.generator_domain, ← hz]; exact z.property

/-- Exact unbounded generator recurrence on all of $X$: for every $k \ge 0$, $h > 0$, and
$v \in X$, $h A(\varphi_{k+1}(h A) v) = \varphi_k(h A) v - \frac{1}{k!} v$. -/
theorem smul_generator_phiOperator_succ (S : StronglyContinuousSemigroup X) (k : ℕ) {h : ℝ}
    (hh : 0 < h) (v : X) : h • S.generator ⟨S.phiOperator (k + 1) h v,
        by rw [S.generator_domain]; exact S.phiOperator_succ_mem_domain k hh v⟩ =
      S.phiOperator k h v - (k.factorial : ℝ)⁻¹ • v := by
  have hgraph := S.phiOperator_succ_mem_generator_graph k hh v
  rw [LinearPMap.mem_graph_iff] at hgraph; obtain ⟨z, hz, hgz⟩ := hgraph; dsimp only at hz hgz
  have hzeq : (⟨S.phiOperator (k + 1) h v,
      by rw [S.generator_domain]; exact S.phiOperator_succ_mem_domain k hh v⟩ :
        S.generator.domain) = z := Subtype.ext hz.symm
  rw [hzeq, hgz, smul_inv_smul₀ hh.ne']

end StronglyContinuousSemigroup

end CompleteSpace

end TauCeti.Semigroups
