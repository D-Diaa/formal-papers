module

public import PaperLib.Analysis.PDE.PLaplaceHarnack.Caccioppoli
public import PaperLib.Analysis.PDE.PLaplaceHarnack.IterationCore

import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Moser Iteration and Unit-Ball Normalized Serrin Harnack Inequality for the `p`-Laplacian

This module combines the power Caccioppoli and John–Nirenberg crossover estimates from
`Caccioppoli.lean` with the iteration and affine-rescaling machinery from `IterationCore.lean`
to establish the Moser iteration estimates and the normalized unit-ball Serrin Harnack
inequality for weak solutions of `-Δ_p u = g` (`1 < p < ∞`):

## Main results

1. `PaperLib.NonlinearPotentialPDE.pLaplace_moser_one_step`: one-step reverse Hölder / Moser gain
   from `L^q(B_R(0))` to `L^{qχ}(B_r(0))` for any `0 < r < R ≤ 3 / 4` and `q ≠ 0, p - 1`.
2. `PaperLib.NonlinearPotentialPDE.pLaplace_upper_Lp_to_Linf`: upper Moser iteration `L^p → L^∞`
   with explicit `(R - r)^{-α}` singular radius dependence.
3. `PaperLib.NonlinearPotentialPDE.pLaplace_upper_Lsmall_to_Linf`: Giaquinta-interpolated upper
   bound `L^{p₀} → L^∞` for any `0 < p₀ < p`.
4. `PaperLib.NonlinearPotentialPDE.pLaplace_lower_Lneg_to_Linf`: negative-exponent Moser iteration
   `L^{-p₀} → L^{-∞}` for any `0 < p₀`.
5. `PaperLib.NonlinearPotentialPDE.serrin_harnack_normalized_smallBall`: normalized Harnack
   inequality on the inner ball `B_{1 / (16 √N)}(0) ⊂ B_1(0)`.
6. `PaperLib.NonlinearPotentialPDE.serrin_harnack_normalized_ball_one`: full normalized unit-ball
   Serrin Harnack inequality on `B_{1/2}(0) ⊂ B_1(0)` via affine rescaling and a Harnack chain.

## References

- J. Serrin, *Local behavior of solutions of quasi-linear equations*, Acta Math. **111** (1964),
  247–302, Theorems 6 and 9.
- N. S. Trudinger, *On Harnack type inequalities and their application to quasilinear elliptic
  equations*, Comm. Pure Appl. Math. **20** (1967), 721–743.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology TauCeti TauCeti.PDE
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace PaperLib.NonlinearPotentialPDE

/-! ### Auxiliary pointwise and measure-theoretic lemmas -/

private lemma add_rpow_le_two_rpow_mul_add {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  rcases le_total a b with hab | hba
  · calc (a + b) ^ p
        ≤ (2 * b) ^ p := Real.rpow_le_rpow (by linarith) (by linarith) hp
      _ = 2 ^ p * b ^ p := Real.mul_rpow zero_le_two hb
      _ ≤ 2 ^ p * (a ^ p + b ^ p) := by
          gcongr
          exact le_add_of_nonneg_left (Real.rpow_nonneg ha p)
  · calc (a + b) ^ p
        ≤ (2 * a) ^ p := Real.rpow_le_rpow (by linarith) (by linarith) hp
      _ = 2 ^ p * a ^ p := Real.mul_rpow zero_le_two ha
      _ ≤ 2 ^ p * (a ^ p + b ^ p) := by
          gcongr
          exact le_add_of_nonneg_right (Real.rpow_nonneg hb p)

private lemma norm_add_rpow_le {E : Type*} [SeminormedAddCommGroup E] (x y : E) {p : ℝ}
    (hp : 0 ≤ p) :
    ‖x + y‖ ^ p ≤ 2 ^ p * (‖x‖ ^ p + ‖y‖ ^ p) :=
  (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le x y) hp).trans
    (add_rpow_le_two_rpow_mul_add (norm_nonneg x) (norm_nonneg y) hp)

private lemma rpow_le_self_of_Icc {t p : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hp : 1 ≤ p) :
    t ^ p ≤ t := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · rw [Real.zero_rpow (by linarith)]
  · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 hp

private lemma rpow_le_max_Icc {a b t : ℝ} (ha : 0 < a) (hlo : a ≤ t) (hhi : t ≤ b) (α : ℝ) :
    t ^ α ≤ max (a ^ α) (b ^ α) := by
  rcases le_total 0 α with hα | hα
  · exact (Real.rpow_le_rpow (ha.le.trans hlo) hhi hα).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos ha hlo hα).trans (le_max_left _ _)

private lemma gradient_eq_zero_of_notMem_tsupport {N : ℕ}
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∉ tsupport ψ) : ∇ ψ x = 0 := by
  have hev : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
  have hfd : fderiv ℝ ψ x = 0 := by
    rw [hev.fderiv_eq]
    exact (hasFDerivAt_const (0 : ℝ) x).fderiv
  simp only [_root_.gradient, hfd, map_zero]

private lemma integrableOn_rpow_of_bounds {N : ℕ} {s : Set (EuclideanSpace ℝ (Fin N))}
    (hs : volume s ≠ ⊤) {w : EuclideanSpace ℝ (Fin N) → ℝ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict s)) {M_u : ℝ}
    (hw_lo : ∀ᵐ x ∂volume.restrict s, 1 ≤ w x) (hw_hi : ∀ᵐ x ∂volume.restrict s, w x ≤ M_u)
    (q : ℝ) :
    IntegrableOn (fun x ↦ w x ^ q) s volume := by
  have : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.2 hs
  have hmeas : AEStronglyMeasurable (fun x ↦ w x ^ q) (volume.restrict s) :=
    (hw_meas.aemeasurable.pow_const q).aestronglyMeasurable
  refine (integrable_const (max ((1 : ℝ) ^ q) (M_u ^ q))).mono' hmeas ?_
  filter_upwards [hw_lo, hw_hi] with x hlo hhi
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) q)]
  exact rpow_le_max_Icc zero_lt_one hlo hhi q

private lemma integrableOn_v_rpow_ball {N : ℕ} (r : ℝ) (hr : r ≤ 7 / 8)
    {v : EuclideanSpace ℝ (Fin N) → ℝ} {M_u : ℝ}
    (hv_cont : ContinuousOn v (ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8)))
    (hv_lo : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8), 1 ≤ v x)
    (hv_hi : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8), v x ≤ M_u) (q : ℝ) :
    IntegrableOn (fun x ↦ v x ^ q) (ball (0 : EuclideanSpace ℝ (Fin N)) r) volume := by
  have hsub : ball (0 : EuclideanSpace ℝ (Fin N)) r ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8) :=
    ball_subset_ball hr
  refine integrableOn_rpow_of_bounds measure_ball_lt_top.ne
    ((hv_cont.mono hsub).aestronglyMeasurable measurableSet_ball)
    (ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦ hv_lo x (hsub hx))
    (ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦ hv_hi x (hsub hx)) q

private lemma rpow_natPow_comm {a p : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    (a ^ n) ^ p = (a ^ p) ^ n := by
  rw [← Real.rpow_natCast a n, ← Real.rpow_mul ha, mul_comm (n : ℝ) p,
    Real.rpow_mul ha, Real.rpow_natCast]

private lemma one_div_div_two_pow_rpow {a p : ℝ} (ha : 0 < a) (n : ℕ) :
    1 / (a / (2 : ℝ) ^ (n + 1)) ^ p = a ^ (-p) * 2 ^ p * (2 ^ p) ^ n := by
  rw [Real.div_rpow ha.le (by positivity), one_div_div, pow_succ,
    Real.mul_rpow (by positivity) zero_le_two, rpow_natPow_comm zero_le_two n,
    div_eq_mul_inv, ← Real.rpow_neg ha.le]
  ring

private lemma setIntegral_eq_of_tsupport_subset {N : ℕ}
    {s₁ s₂ : Set (EuclideanSpace ℝ (Fin N))} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (h1 : ∀ x ∉ s₁, f x = 0) (h2 : ∀ x ∉ s₂, f x = 0) :
    ∫ x in s₁, f x = ∫ x in s₂, f x := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h1,
    setIntegral_eq_integral_of_forall_compl_eq_zero h2]

private lemma pLaplace_weakEq_restrict {N : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω₁ Ω₂ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N))} (hsub : Ω₂ ≤ Ω₁)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} {u : W1p volume Ω₁ (ENNReal.ofReal p)}
    (hpde : ∀ φ : 𝓓(Ω₁, ℝ),
      ∫ x in (Ω₁ : Set (EuclideanSpace ℝ (Fin N))),
        ⟪pLaplaceVec p (W1p.gradient u x), ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
      ∫ x in (Ω₁ : Set (EuclideanSpace ℝ (Fin N))), g x * φ x) :
    ∀ φ : 𝓓(Ω₂, ℝ),
      ∫ x in (Ω₂ : Set (EuclideanSpace ℝ (Fin N))),
        ⟪pLaplaceVec p (W1p.gradient (W1p.restrictL hsub u) x),
          ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
      ∫ x in (Ω₂ : Set (EuclideanSpace ℝ (Fin N))), g x * φ x := by
  intro φ
  let φ₁ : 𝓓(Ω₁, ℝ) := ⟨(φ : EuclideanSpace ℝ (Fin N) → ℝ), φ.contDiff, φ.hasCompactSupport,
    φ.tsupport_subset.trans hsub⟩
  have hlhs_grad :
      ∫ x in (Ω₂ : Set (EuclideanSpace ℝ (Fin N))),
        ⟪pLaplaceVec p (W1p.gradient (W1p.restrictL hsub u) x),
          ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
      ∫ x in (Ω₂ : Set (EuclideanSpace ℝ (Fin N))),
        ⟪pLaplaceVec p (W1p.gradient u x),
          ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ :=
    integral_congr_ae ((W1p.gradient_restrictL_ae hsub u).mono fun x hx ↦ by dsimp only; rw [hx])
  have hlhs_ext :
      ∫ x in (Ω₂ : Set (EuclideanSpace ℝ (Fin N))),
        ⟪pLaplaceVec p (W1p.gradient u x),
          ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
      ∫ x in (Ω₁ : Set (EuclideanSpace ℝ (Fin N))),
        ⟪pLaplaceVec p (W1p.gradient u x),
          ∇ (φ₁ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ :=
    setIntegral_eq_of_tsupport_subset
      (fun x hx ↦ by
        rw [gradient_eq_zero_of_notMem_tsupport (fun h ↦ hx (φ.tsupport_subset h)),
          inner_zero_right])
      (fun x hx ↦ by
        rw [gradient_eq_zero_of_notMem_tsupport (fun h ↦ hx (hsub (φ.tsupport_subset h))),
          inner_zero_right])
  have hrhs_ext :
      ∫ x in (Ω₁ : Set (EuclideanSpace ℝ (Fin N))), g x * φ₁ x =
      ∫ x in (Ω₂ : Set (EuclideanSpace ℝ (Fin N))), g x * φ x :=
    setIntegral_eq_of_tsupport_subset
      (fun x hx ↦ by
        change g x * φ x = 0
        rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hsub (φ.tsupport_subset h))), mul_zero])
      (fun x hx ↦ by
        change g x * φ x = 0
        rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (φ.tsupport_subset h)), mul_zero])
  rw [hlhs_grad, hlhs_ext, hpde φ₁, hrhs_ext]

/-! ### 1. One-Step Moser Iteration Inequality -/

/-- Pointwise gradient split for `η = ψ^m u^{q/p}` in the one-step Moser inequality. -/
private lemma moser_one_step_grad_pointwise {N : ℕ} {p q β s t : ℝ} (hp : 1 < p)
    (hβ : β = q - (p - 1)) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht : 1 ≤ t) {m : ℕ}
    (gu gψ : EuclideanSpace ℝ (Fin N)) :
    ‖((q / p) * s ^ m * t ^ (q / p - 1)) • gu + ((m : ℝ) * s ^ (m - 1) * t ^ (q / p)) • gψ‖ ^ p ≤
      2 ^ p * ((|q| / p) ^ p * (s ^ m * (t ^ (β - 1) * ‖gu‖ ^ p)) +
        (m : ℝ) ^ p * (‖gψ‖ ^ p * t ^ q)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine (norm_add_rpow_le _ _ hp0.le).trans ?_
  gcongr
  · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_pos hp0,
      abs_of_nonneg (pow_nonneg hs0 m), abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.mul_rpow (by positivity) (norm_nonneg _),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg (by linarith) _),
      Real.mul_rpow (by positivity) (pow_nonneg hs0 m), ← Real.rpow_mul (by linarith)]
    have hqp : (q / p - 1) * p = β - 1 := by rw [hβ]; field_simp [hp0.ne']; ring
    have hψp : (s ^ m) ^ p ≤ s ^ m :=
      rpow_le_self_of_Icc (pow_nonneg hs0 m) (pow_le_one₀ hs0 hs1) hp.le
    rw [hqp]
    have heq : (|q| / p) ^ p * (s ^ m) ^ p * t ^ (β - 1) * ‖gu‖ ^ p =
        (|q| / p) ^ p * ((s ^ m) ^ p * (t ^ (β - 1) * ‖gu‖ ^ p)) := by ring
    rw [heq]; gcongr
  · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg m), abs_of_nonneg (pow_nonneg hs0 (m - 1)),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.mul_rpow (by positivity) (norm_nonneg _),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg (by linarith) _),
      Real.mul_rpow (Nat.cast_nonneg m) (pow_nonneg hs0 (m - 1)),
      ← Real.rpow_mul (by linarith), div_mul_cancel₀ q hp0.ne']
    have hψ1' : (s ^ (m - 1)) ^ p ≤ 1 :=
      Real.rpow_le_one (pow_nonneg hs0 _) (pow_le_one₀ hs0 hs1) hp0.le
    calc (m : ℝ) ^ p * (s ^ (m - 1)) ^ p * t ^ q * ‖gψ‖ ^ p
        ≤ (m : ℝ) ^ p * 1 * t ^ q * ‖gψ‖ ^ p := by gcongr
      _ = (m : ℝ) ^ p * (‖gψ‖ ^ p * t ^ q) := by ring

/-- Pure real-algebraic combination of the Sobolev, gradient-split, and Caccioppoli bounds
in the one-step Moser inequality. -/
private lemma moser_one_step_algebra {p S c_cut q β d I L J₁ J₂ : ℝ} {m : ℕ}
    (hp : 1 < p) (hS : 0 < S) (hc_cut : 0 ≤ c_cut) (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hI : 0 ≤ I)
    (hL : L ≤ S * (2 ^ p * ((|q| / p) ^ p * J₁ + (m : ℝ) ^ p * J₂)))
    (hJ₁ : J₁ ≤ (2 / |β|) * I + (2 * (m : ℝ) / |β|) ^ p * J₂)
    (hJ₂ : J₂ ≤ ((2 * c_cut) ^ p / d ^ p) * I) :
    L ≤ (S * 2 ^ p * (2 + (2 * (m : ℝ)) ^ p * (2 * c_cut) ^ p +
          (m : ℝ) ^ p * (2 * c_cut) ^ p) / d ^ p) *
        (1 + |q| ^ p / |β| + |q| ^ p / |β| ^ p) * I := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  set A : ℝ := S * 2 ^ p *
    (2 + (2 * (m : ℝ)) ^ p * (2 * c_cut) ^ p + (m : ℝ) ^ p * (2 * c_cut) ^ p)
  have h1_le_inv_d : (1 : ℝ) ≤ 1 / d ^ p :=
    (one_le_div (Real.rpow_pos_of_pos hd0 p)).2 (Real.rpow_le_one hd0.le hd1 hp0.le)
  have hinv_p_le : (1 : ℝ) / p ^ p ≤ 1 :=
    (div_le_one (Real.rpow_pos_of_pos hp0 p)).2 (Real.one_le_rpow hp.le hp0.le)
  have hqp_div : (|q| / p) ^ p = (1 / p ^ p) * |q| ^ p := by
    rw [Real.div_rpow (abs_nonneg q) hp0.le]; ring
  have h2m_div : (2 * (m : ℝ) / |β|) ^ p = (2 * (m : ℝ)) ^ p / |β| ^ p :=
    Real.div_rpow (by positivity) (abs_nonneg β) p
  have hJ₁_bound : J₁ ≤
      ((2 / |β|) * (1 / d ^ p) + (2 * (m : ℝ)) ^ p * (2 * c_cut) ^ p / d ^ p / |β| ^ p) * I := by
    calc J₁ ≤ (2 / |β|) * I + (2 * (m : ℝ) / |β|) ^ p * (((2 * c_cut) ^ p / d ^ p) * I) := by
          refine hJ₁.trans ?_; gcongr
      _ ≤ (2 / |β|) * ((1 / d ^ p) * I) +
            (2 * (m : ℝ) / |β|) ^ p * (((2 * c_cut) ^ p / d ^ p) * I) := by
          gcongr; exact le_mul_of_one_le_left hI h1_le_inv_d
      _ = ((2 / |β|) * (1 / d ^ p) +
            (2 * (m : ℝ)) ^ p * (2 * c_cut) ^ p / d ^ p / |β| ^ p) * I := by
          rw [h2m_div]; ring
  have hc1 : S * 2 ^ p * (1 / p ^ p * 2) ≤ A := by
    have h1 : 1 / p ^ p * 2 ≤ 2 := by nlinarith
    have h2 : (2 : ℝ) ≤ 2 + (2 * (m : ℝ)) ^ p * (2 * c_cut) ^ p +
        (m : ℝ) ^ p * (2 * c_cut) ^ p := by
      have : 0 ≤ (2 * (m : ℝ)) ^ p * (2 * c_cut) ^ p + (m : ℝ) ^ p * (2 * c_cut) ^ p := by
        positivity
      linarith
    simp only [A]; gcongr; exact h1.trans h2
  have hc2 : S * 2 ^ p * (1 / p ^ p * ((2 * (m : ℝ)) ^ p * (2 * c_cut) ^ p)) ≤ A := by
    have h1 : 1 / p ^ p * ((2 * (m : ℝ)) ^ p * (2 * c_cut) ^ p) ≤
        (2 * (m : ℝ)) ^ p * (2 * c_cut) ^ p :=
      mul_le_of_le_one_left (by positivity) hinv_p_le
    have h2 : (2 * (m : ℝ)) ^ p * (2 * c_cut) ^ p ≤
        2 + (2 * (m : ℝ)) ^ p * (2 * c_cut) ^ p + (m : ℝ) ^ p * (2 * c_cut) ^ p := by
      have : 0 ≤ (m : ℝ) ^ p * (2 * c_cut) ^ p := by positivity
      linarith
    simp only [A]; gcongr; exact h1.trans h2
  have hc3 : S * 2 ^ p * ((m : ℝ) ^ p * (2 * c_cut) ^ p) ≤ A := by
    have h2 : (m : ℝ) ^ p * (2 * c_cut) ^ p ≤
        2 + (2 * (m : ℝ)) ^ p * (2 * c_cut) ^ p + (m : ℝ) ^ p * (2 * c_cut) ^ p := by
      have : 0 ≤ (2 * (m : ℝ)) ^ p * (2 * c_cut) ^ p := by positivity
      linarith
    simp only [A]; gcongr
  calc L ≤ S * (2 ^ p * ((|q| / p) ^ p * J₁ + (m : ℝ) ^ p * J₂)) := hL
    _ ≤ S * (2 ^ p * ((|q| / p) ^ p *
          (((2 / |β|) * (1 / d ^ p) +
            (2 * (m : ℝ)) ^ p * (2 * c_cut) ^ p / d ^ p / |β| ^ p) * I) +
          (m : ℝ) ^ p * (((2 * c_cut) ^ p / d ^ p) * I))) := by gcongr
    _ = (S * 2 ^ p * ((m : ℝ) ^ p * (2 * c_cut) ^ p) * 1 +
          S * 2 ^ p * (1 / p ^ p * 2) * (|q| ^ p / |β|) +
          S * 2 ^ p * (1 / p ^ p * ((2 * (m : ℝ)) ^ p * (2 * c_cut) ^ p)) *
            (|q| ^ p / |β| ^ p)) / d ^ p * I := by
        rw [hqp_div]; ring
    _ ≤ (A * 1 + A * (|q| ^ p / |β|) + A * (|q| ^ p / |β| ^ p)) / d ^ p * I := by gcongr
    _ = (A / d ^ p) * (1 + |q| ^ p / |β| + |q| ^ p / |β| ^ p) * I := by ring

/-- Integral gradient-splitting bound for the test function `η = ψ^m u^{q/p}` on `Ω`. -/
private lemma moser_one_step_grad_integral {N : ℕ} {p q β M_u Mψ : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin N))) ≠ ⊤)
    (hβ : β = q - (p - 1)) {u η : W1p volume Ω (ENNReal.ofReal p)}
    (hu_lo : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 1 ≤ W1p.value u x)
    (hu_hi : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), W1p.value u x ≤ M_u)
    {m : ℕ} {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ0 : ∀ x, 0 ≤ ψ x) (hψ1 : ∀ x, ψ x ≤ 1) (hgradψ : ∀ x, ‖∇ ψ x‖ ≤ Mψ)
    (hη_grad : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      W1p.gradient η x =
        ((q / p) * ψ x ^ m * W1p.value u x ^ (q / p - 1)) • W1p.gradient u x +
        ((m : ℝ) * ψ x ^ (m - 1) * W1p.value u x ^ (q / p)) • ∇ ψ x) :
    Integrable (fun x ↦ ‖∇ ψ x‖ ^ p * W1p.value u x ^ q)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ∧
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), ‖W1p.gradient η x‖ ^ p ≤
      2 ^ p * ((|q| / p) ^ p *
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
            ψ x ^ m * (W1p.value u x ^ (β - 1) * ‖W1p.gradient u x‖ ^ p)) +
        (m : ℝ) ^ p *
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
            ‖∇ ψ x‖ ^ p * W1p.value u x ^ q)) := by
  let E := EuclideanSpace ℝ (Fin N)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) := isFiniteMeasure_restrict.2 hΩ
  have hη_grad_int : Integrable (fun x ↦ ‖W1p.gradient η x‖ ^ p) (volume.restrict (Ω : Set E)) := by
    have h := (Lp.memLp (W1p.gradient η)).integrable_norm_rpow
      (ENNReal.ofReal_ne_zero_iff.2 hp0) ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hp0.le] at h
  have hu_grad_int : Integrable (fun x ↦ ‖W1p.gradient u x‖ ^ p) (volume.restrict (Ω : Set E)) := by
    have h := (Lp.memLp (W1p.gradient u)).integrable_norm_rpow
      (ENNReal.ofReal_ne_zero_iff.2 hp0) ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hp0.le] at h
  have hT₁_int : Integrable
      (fun x ↦ ψ x ^ m * (W1p.value u x ^ (β - 1) * ‖W1p.gradient u x‖ ^ p))
      (volume.restrict (Ω : Set E)) := by
    have hmeas : AEStronglyMeasurable (fun x ↦ ψ x ^ m * W1p.value u x ^ (β - 1))
        (volume.restrict (Ω : Set E)) :=
      (hψ.continuous.pow m).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable (W1p.value u)).aemeasurable.pow_const _).aestronglyMeasurable
    have heq : (fun x ↦ ψ x ^ m * (W1p.value u x ^ (β - 1) * ‖W1p.gradient u x‖ ^ p)) =
        fun x ↦ (ψ x ^ m * W1p.value u x ^ (β - 1)) * ‖W1p.gradient u x‖ ^ p := by ext x; ring
    rw [heq]
    refine hu_grad_int.bdd_mul hmeas (c := max ((1 : ℝ) ^ (β - 1)) (M_u ^ (β - 1))) ?_
    filter_upwards [hu_lo, hu_hi] with x hlo hhi
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (hψ0 x) m)
      (Real.rpow_nonneg (by linarith) _))]
    calc ψ x ^ m * W1p.value u x ^ (β - 1)
        ≤ 1 * max ((1 : ℝ) ^ (β - 1)) (M_u ^ (β - 1)) :=
          mul_le_mul (pow_le_one₀ (hψ0 x) (hψ1 x))
            (rpow_le_max_Icc zero_lt_one hlo hhi (β - 1))
            (Real.rpow_nonneg (by linarith) _) zero_le_one
      _ = max ((1 : ℝ) ^ (β - 1)) (M_u ^ (β - 1)) := one_mul _
  have hgψ_cont : Continuous (∇ ψ) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hψ.continuous_fderiv (by decide))
  have hR₂_int : Integrable (fun x ↦ ‖∇ ψ x‖ ^ p * W1p.value u x ^ q)
      (volume.restrict (Ω : Set E)) := by
    have hMψ : 0 ≤ Mψ := (norm_nonneg _).trans (hgradψ 0)
    have hmeas : AEStronglyMeasurable (fun x ↦ ‖∇ ψ x‖ ^ p * W1p.value u x ^ q)
        (volume.restrict (Ω : Set E)) :=
      (hgψ_cont.norm.rpow_const fun _ ↦ Or.inr hp0.le).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable (W1p.value u)).aemeasurable.pow_const q).aestronglyMeasurable
    refine (integrable_const (Mψ ^ p * max ((1 : ℝ) ^ q) (M_u ^ q))).mono' hmeas ?_
    filter_upwards [hu_lo, hu_hi] with x hlo hhi
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
      (Real.rpow_nonneg (by linarith) q))]
    exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) (hgradψ x) hp0.le)
      (rpow_le_max_Icc zero_lt_one hlo hhi q) (Real.rpow_nonneg (by linarith) q)
      (Real.rpow_nonneg hMψ p)
  refine ⟨hR₂_int, ?_⟩
  have hrhs_int : Integrable
      (fun x ↦ 2 ^ p * ((|q| / p) ^ p *
        (ψ x ^ m * (W1p.value u x ^ (β - 1) * ‖W1p.gradient u x‖ ^ p)) +
        (m : ℝ) ^ p * (‖∇ ψ x‖ ^ p * W1p.value u x ^ q)))
      (volume.restrict (Ω : Set E)) :=
    ((hT₁_int.const_mul _).add (hR₂_int.const_mul _)).const_mul _
  calc ∫ x in (Ω : Set E), ‖W1p.gradient η x‖ ^ p
      ≤ ∫ x in (Ω : Set E), 2 ^ p * ((|q| / p) ^ p *
          (ψ x ^ m * (W1p.value u x ^ (β - 1) * ‖W1p.gradient u x‖ ^ p)) +
          (m : ℝ) ^ p * (‖∇ ψ x‖ ^ p * W1p.value u x ^ q)) := by
        refine integral_mono_ae hη_grad_int hrhs_int ?_
        filter_upwards [hη_grad, hu_lo] with x hgx hlo
        rw [hgx]
        exact moser_one_step_grad_pointwise hp hβ (hψ0 x) (hψ1 x) hlo _ _
    _ = 2 ^ p * ((|q| / p) ^ p *
          (∫ x in (Ω : Set E), ψ x ^ m * (W1p.value u x ^ (β - 1) * ‖W1p.gradient u x‖ ^ p)) +
        (m : ℝ) ^ p * (∫ x in (Ω : Set E), ‖∇ ψ x‖ ^ p * W1p.value u x ^ q)) := by
        rw [integral_const_mul, integral_add (hT₁_int.const_mul _) (hR₂_int.const_mul _),
          integral_const_mul, integral_const_mul]

/-- **One-step Moser iteration inequality** on `B_{7/8}(0)`: given a subcritical Sobolev gain
`χ > 1` and constant `S > 0` on `W^{1,p}_0(B_{7/8}(0))`, there exists `A > 0` depending only on
`N, p, χ, S` such that every normalized weak solution `u` of `-Δ_p u = g` (`1 ≤ u ≤ M_u`,
`|g| ≤ 1` a.e.) satisfies the reverse Hölder gain from `B_R(0)` to `B_r(0)` for every
`0 < r < R ≤ 3 / 4` and every `q ≠ 0, p - 1`. -/
theorem pLaplace_moser_one_step {N : ℕ} {p χ S : ℝ} (hp : 1 < p)
    (hχ : 1 < χ) (hS : 0 < S)
    (hsob : ∀ [Fact (1 ≤ ENNReal.ofReal p)]
      (η : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8), isOpen_ball⟩
        (ENNReal.ofReal p)),
      η ∈ w1p0Submodule volume ⟨ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8), isOpen_ball⟩
        (ENNReal.ofReal p) →
      IntegrableOn (fun x ↦ |W1p.value η x| ^ (p * χ))
        (ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8)) volume ∧
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8), |W1p.value η x| ^ (p * χ)) ^ (1 / χ) ≤
        S * ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8), ‖W1p.gradient η x‖ ^ p) :
    ∃ A : ℝ, 0 < A ∧
      ∀ [Fact (1 ≤ ENNReal.ofReal p)]
        {g : EuclideanSpace ℝ (Fin N) → ℝ},
        AEStronglyMeasurable g (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8))) →
        (∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8)), |g x| ≤ 1) →
        ∀ {u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8), isOpen_ball⟩
            (ENNReal.ofReal p)} {M_u : ℝ},
          1 ≤ M_u →
          (∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8)),
            1 ≤ W1p.value u x) →
          (∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8)),
            W1p.value u x ≤ M_u) →
          (∀ φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8), isOpen_ball⟩, ℝ),
            ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8),
              ⟪pLaplaceVec p (W1p.gradient u x), ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
            ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8), g x * φ x) →
          ∀ {r R q : ℝ}, 0 < r → r < R → R ≤ 3 / 4 → q ≠ 0 → q ≠ p - 1 →
            (∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) r, W1p.value u x ^ (q * χ)) ^ (1 / χ) ≤
              (A / (R - r) ^ p) *
                (1 + |q| ^ p / |q - (p - 1)| + |q| ^ p / |q - (p - 1)| ^ p) *
                (∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) R, W1p.value u x ^ q) := by
  let E := EuclideanSpace ℝ (Fin N)
  let Ω : TopologicalSpace.Opens E := ⟨ball (0 : E) (7 / 8), isOpen_ball⟩
  have hΩ : volume (Ω : Set E) ≠ ⊤ := measure_ball_lt_top.ne
  obtain ⟨c_cut, hc_cut, hcut⟩ := TauCeti.exists_forall_contDiff_cutoff_closedBall (E := E)
  set m : ℕ := Nat.ceil p
  have hm : p ≤ (m : ℝ) := Nat.le_ceil p
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hχ0 : 0 < χ := zero_lt_one.trans hχ
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) < (m : ℝ) := hp.trans_le hm
    exact_mod_cast this.le
  have hm0 : m ≠ 0 := by omega
  refine ⟨S * 2 ^ p *
    (2 + (2 * (m : ℝ)) ^ p * (2 * c_cut) ^ p + (m : ℝ) ^ p * (2 * c_cut) ^ p),
    by positivity, ?_⟩
  intro _ g hg_meas hg_bdd u M_u hMu hu_lo hu_hi hpde r R q hr hrR hR34 _hq0 hqβ
  have hdiff_pos : 0 < R - r := sub_pos.2 hrR
  have hBRΩ : ball (0 : E) R ⊆ (Ω : Set E) := ball_subset_ball (by linarith)
  have hBrΩ : ball (0 : E) r ⊆ (Ω : Set E) := (ball_subset_ball hrR.le).trans hBRΩ
  obtain ⟨ψ, hψ, hψ_range, hψ_one, hψ_ts, hψ_grad, _⟩ :=
    hcut 0 hr.le (by linarith : r < (r + R) / 2)
  have hψ0 : ∀ x, 0 ≤ ψ x := fun x ↦ (hψ_range (mem_range_self x)).1
  have hψ1 : ∀ x, ψ x ≤ 1 := fun x ↦ (hψ_range (mem_range_self x)).2
  have hcpt : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ((r + R) / 2))
      ((subset_tsupport ψ).trans hψ_ts)
  have hts_R : tsupport ψ ⊆ ball (0 : E) R :=
    hψ_ts.trans (closedBall_subset_ball (by linarith : (r + R) / 2 < R))
  have hts_Ω : tsupport ψ ⊆ (Ω : Set E) := hts_R.trans hBRΩ
  have hgradψ_le : ∀ x, ‖∇ ψ x‖ ≤ 2 * c_cut / (R - r) := fun x ↦ by
    have h1 := hψ_grad x
    have hgap : (r + R) / 2 - r = (R - r) / 2 := by ring
    rw [hgap, div_div_eq_mul_div, mul_comm c_cut 2] at h1
    exact h1
  obtain ⟨η, hη_mem, hη_val, hη_grad⟩ :=
    exists_w1p0_pow_mul_rpow hp hΩ zero_lt_one hMu hu_lo hu_hi m hm1 (q / p) hψ hcpt hts_Ω
  obtain ⟨hη_int, hη_sob⟩ := hsob η hη_mem
  have hlhs_le_sob :
      (∫ x in ball (0 : E) r, W1p.value u x ^ (q * χ)) ^ (1 / χ) ≤
        S * ∫ x in (Ω : Set E), ‖W1p.gradient η x‖ ^ p := by
    have hval_r : ∀ᵐ x ∂volume.restrict (ball (0 : E) r),
        W1p.value u x ^ (q * χ) = |W1p.value η x| ^ (p * χ) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hBrΩ hη_val,
        ae_restrict_of_ae_restrict_of_subset hBrΩ hu_lo,
        ae_restrict_mem measurableSet_ball] with x hηx hlo hx
      have hψx : ψ x = 1 := hψ_one (ball_subset_closedBall hx)
      rw [hηx, hψx, one_pow, one_mul,
        abs_of_nonneg (Real.rpow_nonneg (by linarith) _), ← Real.rpow_mul (by linarith)]
      congr 1; field_simp [hp0.ne']
    have hI_le : ∫ x in ball (0 : E) r, W1p.value u x ^ (q * χ) ≤
        ∫ x in (Ω : Set E), |W1p.value η x| ^ (p * χ) := by
      rw [integral_congr_ae hval_r]
      exact setIntegral_mono_set hη_int
        (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (Filter.Eventually.of_forall hBrΩ)
    have hI_nn : 0 ≤ ∫ x in ball (0 : E) r, W1p.value u x ^ (q * χ) :=
      integral_nonneg_of_ae ((ae_restrict_of_ae_restrict_of_subset hBrΩ hu_lo).mono
        fun x hlo ↦ Real.rpow_nonneg (by linarith) _)
    exact (Real.rpow_le_rpow hI_nn hI_le (by positivity)).trans hη_sob
  obtain ⟨hR₂_int, hgrad_split⟩ :=
    moser_one_step_grad_integral hp hΩ rfl hu_lo hu_hi hψ hψ0 hψ1 hgradψ_le hη_grad
  have hβ : q - (p - 1) ≠ 0 := sub_ne_zero.2 hqβ
  have hcacc := pLaplace_power_caccioppoli hp hΩ hg_meas hg_bdd hMu hu_lo hu_hi hpde hm hβ
    hψ hψ0 hψ1 hcpt hts_Ω
  have hβ_add : q - (p - 1) + p - 1 = q := by ring
  rw [hβ_add] at hcacc
  have huq_int_R : IntegrableOn (fun x ↦ W1p.value u x ^ q) (ball (0 : E) R) volume :=
    integrableOn_rpow_of_bounds measure_ball_lt_top.ne
      ((Lp.aestronglyMeasurable (W1p.value u)).mono_measure (Measure.restrict_mono hBRΩ le_rfl))
      (ae_restrict_of_ae_restrict_of_subset hBRΩ hu_lo)
      (ae_restrict_of_ae_restrict_of_subset hBRΩ hu_hi) q
  have hI_nn : 0 ≤ ∫ x in ball (0 : E) R, W1p.value u x ^ q :=
    integral_nonneg_of_ae ((ae_restrict_of_ae_restrict_of_subset hBRΩ hu_lo).mono
      fun x hlo ↦ Real.rpow_nonneg (by linarith) q)
  have hR₁_le : ∫ x in (Ω : Set E), ψ x ^ m * W1p.value u x ^ q ≤
      ∫ x in ball (0 : E) R, W1p.value u x ^ q := by
    rw [setIntegral_eq_of_tsupport_subset
      (fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hts_Ω h)), zero_pow hm0, zero_mul])
      (fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hts_R h)), zero_pow hm0, zero_mul])]
    refine integral_mono_ae
      (huq_int_R.bdd_mul (hψ.continuous.pow m).aestronglyMeasurable (c := 1)
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hψ0 x) m)]
          exact pow_le_one₀ (hψ0 x) (hψ1 x)))
      huq_int_R ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hBRΩ hu_lo] with x hlo
    exact mul_le_of_le_one_left (Real.rpow_nonneg (by linarith) q) (pow_le_one₀ (hψ0 x) (hψ1 x))
  have hR₂_le : ∫ x in (Ω : Set E), ‖∇ ψ x‖ ^ p * W1p.value u x ^ q ≤
      ((2 * c_cut) ^ p / (R - r) ^ p) * ∫ x in ball (0 : E) R, W1p.value u x ^ q := by
    rw [setIntegral_eq_of_tsupport_subset
      (fun x hx ↦ by
        rw [gradient_eq_zero_of_notMem_tsupport (fun h ↦ hx (hts_Ω h)),
          norm_zero, Real.zero_rpow hp0.ne', zero_mul])
      (fun x hx ↦ by
        rw [gradient_eq_zero_of_notMem_tsupport (fun h ↦ hx (hts_R h)),
          norm_zero, Real.zero_rpow hp0.ne', zero_mul]),
      ← integral_const_mul]
    refine integral_mono_ae (hR₂_int.mono_measure (Measure.restrict_mono hBRΩ le_rfl))
      (huq_int_R.const_mul _) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hBRΩ hu_lo] with x hlo
    have hgp : ‖∇ ψ x‖ ^ p ≤ (2 * c_cut) ^ p / (R - r) ^ p := by
      rw [← Real.div_rpow (by positivity) hdiff_pos.le]
      exact Real.rpow_le_rpow (norm_nonneg _) (hgradψ_le x) hp0.le
    exact mul_le_mul_of_nonneg_right hgp (Real.rpow_nonneg (by linarith) q)
  have hJ₁ : ∫ x in (Ω : Set E),
      ψ x ^ m * (W1p.value u x ^ (q - (p - 1) - 1) * ‖W1p.gradient u x‖ ^ p) ≤
      (2 / |q - (p - 1)|) * (∫ x in ball (0 : E) R, W1p.value u x ^ q) +
      (2 * (m : ℝ) / |q - (p - 1)|) ^ p *
        ∫ x in (Ω : Set E), ‖∇ ψ x‖ ^ p * W1p.value u x ^ q := by
    refine hcacc.trans ?_
    gcongr
  exact moser_one_step_algebra hp hS hc_cut hdiff_pos (by linarith) hI_nn
    (hlhs_le_sob.trans (mul_le_mul_of_nonneg_left hgrad_split hS.le)) hJ₁ hR₂_le


/-! ### 2. Upper Moser Iteration (`L^p → L^∞`) -/

/-- **Upper Moser iteration (`L^p → L^∞`)** on `B_{7/8}(0)`: for every `N ≥ 1` and `p > 1`, there
exist `α > 0` and `M > 0` depending only on `N, p` such that every normalized continuous weak
solution `(u, v, g)` on `B_{7/8}(0)` satisfies
`v(x) ≤ M (R - r)^{-α} (∫_{B_R(0)} v^p)^{1/p}` for all `0 < r < R ≤ 3 / 4` and `x ∈ B_r(0)`. -/
theorem pLaplace_upper_Lp_to_Linf {N : ℕ} [NeZero N] {p : ℝ} (hp : 1 < p) :
    ∃ α M : ℝ, 0 < α ∧ 0 < M ∧
      ∀ [Fact (1 ≤ ENNReal.ofReal p)]
        {g : EuclideanSpace ℝ (Fin N) → ℝ},
        AEStronglyMeasurable g (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8))) →
        (∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8)), |g x| ≤ 1) →
        ∀ {u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8), isOpen_ball⟩
            (ENNReal.ofReal p)}
          {v : EuclideanSpace ℝ (Fin N) → ℝ} {M_u : ℝ},
          1 ≤ M_u →
          ContinuousOn v (ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8)) →
          W1p.value u =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8))] v →
          (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8), 1 ≤ v x) →
          (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8), v x ≤ M_u) →
          (∀ φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8), isOpen_ball⟩, ℝ),
            ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8),
              ⟪pLaplaceVec p (W1p.gradient u x), ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
            ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8), g x * φ x) →
          ∀ {r R : ℝ}, 0 < r → r < R → R ≤ 3 / 4 →
            ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) r,
              v x ≤ M * (R - r) ^ (-α) *
                (∫ y in ball (0 : EuclideanSpace ℝ (Fin N)) R, v y ^ p) ^ (1 / p) := by
  let E := EuclideanSpace ℝ (Fin N)
  obtain ⟨χ, S, hχ, hS, hsob⟩ :=
    exists_subcritical_sobolev_ball (N := N) hp (r := 7 / 8) (by norm_num)
  obtain ⟨A, hA, hstep⟩ := pLaplace_moser_one_step hp hχ hS hsob
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hχ0 : 0 < χ := zero_lt_one.trans hχ
  have h1mχ : 0 < 1 - χ⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hχ)
  set α : ℝ := 1 / (1 - χ⁻¹)
  have hα : 0 < α := by positivity
  set B₀ : ℝ := max 1 (A * (2 + p ^ p) * (2 * p) ^ p)
  have hB₀ : 1 ≤ B₀ := le_max_left _ _
  set D : ℝ := (2 * χ) ^ p
  have hD : 1 ≤ D := Real.one_le_rpow (by linarith) hp0.le
  set M : ℝ := B₀ ^ (1 / (p * (1 - χ⁻¹))) * D ^ (1 / (p * χ * (1 - χ⁻¹) ^ 2))
  have hM : 0 < M := mul_pos (Real.rpow_pos_of_pos (by linarith) _)
    (Real.rpow_pos_of_pos (by linarith) _)
  refine ⟨α, M, hα, hM, ?_⟩
  intro _ g hg_meas hg_bdd u v M_u hMu hv_cont huv hv_lo hv_hi hpde r R hr hrR hR34
  have hu_lo : ∀ᵐ x ∂volume.restrict (ball (0 : E) (7 / 8)), 1 ≤ W1p.value u x := by
    filter_upwards [huv, ae_restrict_mem measurableSet_ball] with x hxv hx
    rw [hxv]; exact hv_lo x hx
  have hu_hi : ∀ᵐ x ∂volume.restrict (ball (0 : E) (7 / 8)), W1p.value u x ≤ M_u := by
    filter_upwards [huv, ae_restrict_mem measurableSet_ball] with x hxv hx
    rw [hxv]; exact hv_hi x hx
  have hdiff_pos : 0 < R - r := sub_pos.2 hrR
  have hdiff_le1 : R - r ≤ 1 := by linarith
  let q : ℕ → ℝ := fun n ↦ p * χ ^ n
  let ρ : ℕ → ℝ := fun n ↦ r + (R - r) * (2 : ℝ)⁻¹ ^ n
  let a : ℕ → ℝ := fun n ↦ (∫ y in ball (0 : E) (ρ n), v y ^ q n) ^ (1 / q n)
  have hq_ge_p : ∀ n, p ≤ q n := fun n ↦ by
    simpa only [q, mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ hχ.le) hp0.le
  have hq_pos : ∀ n, 0 < q n := fun n ↦ hp0.trans_le (hq_ge_p n)
  have hρ0 : ρ 0 = R := by simp [ρ]
  have hρ_gt : ∀ n, r < ρ n := fun n ↦ by
    have : 0 < (R - r) * (2 : ℝ)⁻¹ ^ n := by positivity
    simp only [ρ]; linarith
  have hρ_le_R : ∀ n, ρ n ≤ R := fun n ↦ by
    have hpow : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    simp only [ρ]; nlinarith
  have hρ_diff : ∀ n, ρ n - ρ (n + 1) = (R - r) / (2 : ℝ) ^ (n + 1) := fun n ↦ by
    simp only [ρ, pow_succ, inv_pow]; ring
  have hρ_lt : ∀ n, ρ (n + 1) < ρ n := fun n ↦ by
    have : 0 < (R - r) / (2 : ℝ) ^ (n + 1) := by positivity
    linarith [hρ_diff n]
  have hcongr_int : ∀ (s : ℝ) (t : ℝ), s ≤ 7 / 8 →
      ∫ y in ball (0 : E) s, W1p.value u y ^ t = ∫ y in ball (0 : E) s, v y ^ t := by
    intro s t hs
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hs) huv] with y hy
    rw [hy]
  set B : ℝ := B₀ * (R - r) ^ (-p)
  have hB : 1 ≤ B := by
    have h1 : (1 : ℝ) ≤ (R - r) ^ (-p) := by
      rw [Real.rpow_neg hdiff_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos hdiff_pos p)]
      exact Real.rpow_le_one hdiff_pos.le hdiff_le1 hp0.le
    exact one_le_mul_of_one_le_of_one_le hB₀ h1
  have ha0 : ∀ n, 0 ≤ a n := fun n ↦
    Real.rpow_nonneg (setIntegral_nonneg measurableSet_ball fun y hy ↦
      Real.rpow_nonneg (by linarith [hv_lo y (ball_subset_ball (by linarith [hρ_le_R n]) hy)]) _) _
  have hrec : ∀ n, a (n + 1) ≤ (B * D ^ n) ^ (1 / (p * χ ^ n)) * a n := by
    intro n
    have hqn_ge : p ≤ q n := hq_ge_p n
    have hqn_pos : 0 < q n := hq_pos n
    have hβ_ge1 : 1 ≤ q n - (p - 1) := by linarith
    have hβ_pos : 0 < q n - (p - 1) := by linarith
    have hq_div_β : q n / (q n - (p - 1)) ≤ p := by
      rw [div_le_iff₀ hβ_pos]
      nlinarith
    have hq_p_ge1 : 1 ≤ q n ^ p := Real.one_le_rpow (by linarith) hp0.le
    have hpoly : 1 + |q n| ^ p / |q n - (p - 1)| + |q n| ^ p / |q n - (p - 1)| ^ p ≤
        (2 + p ^ p) * q n ^ p := by
      rw [abs_of_pos hqn_pos, abs_of_pos hβ_pos]
      have h1 : q n ^ p / (q n - (p - 1)) ≤ q n ^ p := div_le_self (by positivity) hβ_ge1
      have h2 : q n ^ p / (q n - (p - 1)) ^ p ≤ p ^ p * q n ^ p := by
        rw [← Real.div_rpow hqn_pos.le hβ_pos.le]
        calc (q n / (q n - (p - 1))) ^ p
            ≤ p ^ p := Real.rpow_le_rpow (by positivity) hq_div_β hp0.le
          _ ≤ p ^ p * q n ^ p := le_mul_of_one_le_right (by positivity) hq_p_ge1
      linarith
    have hs := hstep hg_meas hg_bdd hMu hu_lo hu_hi hpde
      (hr.trans (hρ_gt (n + 1))) (hρ_lt n) ((hρ_le_R n).trans hR34)
      hqn_pos.ne' (sub_ne_zero.1 hβ_pos.ne')
    have hq_succ : q n * χ = q (n + 1) := by simp only [q, pow_succ]; ring
    rw [hq_succ, hcongr_int (ρ (n + 1)) (q (n + 1)) (by linarith [hρ_le_R (n + 1)]),
      hcongr_int (ρ n) (q n) (by linarith [hρ_le_R n])] at hs
    have hIn_nn : 0 ≤ ∫ y in ball (0 : E) (ρ n), v y ^ q n :=
      setIntegral_nonneg measurableSet_ball fun y hy ↦
        Real.rpow_nonneg (by linarith [hv_lo y (ball_subset_ball (by linarith [hρ_le_R n]) hy)]) _
    have hIn1_nn : 0 ≤ ∫ y in ball (0 : E) (ρ (n + 1)), v y ^ q (n + 1) :=
      setIntegral_nonneg measurableSet_ball fun y hy ↦
        Real.rpow_nonneg
          (by linarith [hv_lo y (ball_subset_ball (by linarith [hρ_le_R (n + 1)]) hy)]) _
    have hcoef_le : (A / (ρ n - ρ (n + 1)) ^ p) *
        (1 + |q n| ^ p / |q n - (p - 1)| + |q n| ^ p / |q n - (p - 1)| ^ p) ≤ B * D ^ n := by
      have hρ_sub_pos : 0 < ρ n - ρ (n + 1) := sub_pos.2 (hρ_lt n)
      have hdiff_eq : 1 / (ρ n - ρ (n + 1)) ^ p =
          (R - r) ^ (-p) * 2 ^ p * (2 ^ p) ^ n := by
        rw [hρ_diff n]
        exact one_div_div_two_pow_rpow hdiff_pos n
      have hqp_eq : q n ^ p = p ^ p * (χ ^ p) ^ n := by
        simp only [q]
        rw [Real.mul_rpow hp0.le (by positivity), rpow_natPow_comm hχ0.le n]
      have hDn_eq : (2 ^ p) ^ n * (χ ^ p) ^ n = D ^ n := by
        rw [← mul_pow, ← Real.mul_rpow zero_le_two hχ0.le]
      calc (A / (ρ n - ρ (n + 1)) ^ p) *
            (1 + |q n| ^ p / |q n - (p - 1)| + |q n| ^ p / |q n - (p - 1)| ^ p)
          ≤ (A / (ρ n - ρ (n + 1)) ^ p) * ((2 + p ^ p) * q n ^ p) :=
            mul_le_mul_of_nonneg_left hpoly (by positivity)
        _ = (A * (2 + p ^ p) * (2 * p) ^ p) * (R - r) ^ (-p) * ((2 ^ p) ^ n * (χ ^ p) ^ n) := by
            rw [div_eq_mul_one_div, hdiff_eq, hqp_eq, Real.mul_rpow zero_le_two hp0.le]; ring
        _ ≤ B₀ * (R - r) ^ (-p) * D ^ n := by
            rw [hDn_eq]
            gcongr
            exact le_max_right _ _
        _ = B * D ^ n := by simp only [B]
    have hhs : (∫ y in ball (0 : E) (ρ (n + 1)), v y ^ q (n + 1)) ^ (1 / χ) ≤
        (B * D ^ n) * ∫ y in ball (0 : E) (ρ n), v y ^ q n :=
      hs.trans (mul_le_mul_of_nonneg_right hcoef_le hIn_nn)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hIn1_nn _) hhs (by positivity : 0 ≤ 1 / q n)
    rw [← Real.rpow_mul hIn1_nn,
      show (1 / χ) * (1 / q n) = 1 / q (n + 1) by
        rw [← hq_succ]; field_simp [hχ0.ne', hqn_pos.ne'],
      Real.mul_rpow (by positivity) hIn_nn] at hpow
    exact hpow
  have hprod : ∀ n, a n ≤ M * (R - r) ^ (-α) * a 0 := by
    intro n
    have hmb := moser_geom_product_bound hB hD hp0 hχ ha0 hrec n
    have hB_split : B ^ (1 / (p * (1 - χ⁻¹))) =
        B₀ ^ (1 / (p * (1 - χ⁻¹))) * (R - r) ^ (-α) := by
      simp only [B]
      rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg hdiff_pos.le _),
        ← Real.rpow_mul hdiff_pos.le]
      congr 2
      simp only [α]; field_simp [hp0.ne', h1mχ.ne']
    rw [hB_split] at hmb
    have hrew : B₀ ^ (1 / (p * (1 - χ⁻¹))) * (R - r) ^ (-α) *
        D ^ (1 / (p * χ * (1 - χ⁻¹) ^ 2)) * a 0 = M * (R - r) ^ (-α) * a 0 := by
      simp only [M]; ring
    rwa [hrew] at hmb
  have hbound_r : ∀ n, (∫ y in ball (0 : E) r, v y ^ q n) ^ (1 / q n) ≤
      M * (R - r) ^ (-α) * (∫ y in ball (0 : E) R, v y ^ p) ^ (1 / p) := by
    intro n
    have hsub_n : ball (0 : E) r ⊆ ball (0 : E) (ρ n) := ball_subset_ball (hρ_gt n).le
    have hint_n := integrableOn_v_rpow_ball (ρ n) (by linarith [hρ_le_R n])
      hv_cont hv_lo hv_hi (q n)
    have hI_le : ∫ y in ball (0 : E) r, v y ^ q n ≤ ∫ y in ball (0 : E) (ρ n), v y ^ q n :=
      setIntegral_mono_set hint_n
        (ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦
          Real.rpow_nonneg
            (by linarith [hv_lo y (ball_subset_ball (by linarith [hρ_le_R n]) hy)]) _)
        (Filter.Eventually.of_forall hsub_n)
    have hIr_nn : 0 ≤ ∫ y in ball (0 : E) r, v y ^ q n :=
      setIntegral_nonneg measurableSet_ball fun y hy ↦
        Real.rpow_nonneg (by linarith [hv_lo y (ball_subset_ball (by linarith) hy)]) _
    have h1 : (∫ y in ball (0 : E) r, v y ^ q n) ^ (1 / q n) ≤ a n :=
      Real.rpow_le_rpow hIr_nn hI_le (by positivity)
    have ha0_eq : a 0 = (∫ y in ball (0 : E) R, v y ^ p) ^ (1 / p) := by
      simp [a, hρ0, q]
    exact (h1.trans (hprod n)).trans_eq (by rw [ha0_eq])
  have hq_top : Tendsto q atTop atTop :=
    Tendsto.const_mul_atTop hp0 (tendsto_pow_atTop_atTop_of_one_lt hχ)
  exact le_of_tendsto_setIntegral_rpow_le hr
    (hv_cont.mono (ball_subset_ball (by linarith)))
    (fun y hy ↦ by linarith [hv_lo y (ball_subset_ball (by linarith) hy)])
    hq_pos hq_top
    (fun n ↦ integrableOn_v_rpow_ball r (by linarith) hv_cont hv_lo hv_hi (q n))
    hbound_r

/-! ### 3. Interpolated Upper Bound (`L^{p₀} → L^∞`) -/

/-- **Interpolated upper Moser bound (`L^{p₀} → L^∞`)**: for every `0 < p₀ < p` and
`0 < r₀ < R₁ ≤ 3 / 4`, there exists `C_up > 0` depending only on `N, p, p₀, r₀, R₁` such that
every normalized continuous weak solution `(u, v, g)` on `B_{7/8}(0)` satisfies
`v(x) ≤ C_up (⨍_{B_{R₁}(0)} v^{p₀})^{1 / p₀}` for all `x ∈ B_{r₀}(0)`. -/
theorem pLaplace_upper_Lsmall_to_Linf {N : ℕ} [NeZero N] {p p₀ r₀ R₁ : ℝ}
    (hp : 1 < p) (hp₀ : 0 < p₀) (hp₀_lt : p₀ < p)
    (hr₀ : 0 < r₀) (hr₀R₁ : r₀ < R₁) (hR₁ : R₁ ≤ 3 / 4) :
    ∃ C_up : ℝ, 0 < C_up ∧
      ∀ [Fact (1 ≤ ENNReal.ofReal p)]
        {g : EuclideanSpace ℝ (Fin N) → ℝ},
        AEStronglyMeasurable g (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8))) →
        (∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8)), |g x| ≤ 1) →
        ∀ {u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8), isOpen_ball⟩
            (ENNReal.ofReal p)}
          {v : EuclideanSpace ℝ (Fin N) → ℝ} {M_u : ℝ},
          1 ≤ M_u →
          ContinuousOn v (ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8)) →
          W1p.value u =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8))] v →
          (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8), 1 ≤ v x) →
          (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8), v x ≤ M_u) →
          (∀ φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8), isOpen_ball⟩, ℝ),
            ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8),
              ⟪pLaplaceVec p (W1p.gradient u x), ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
            ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8), g x * φ x) →
          ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) r₀,
            v x ≤ C_up *
              (⨍ y in ball (0 : EuclideanSpace ℝ (Fin N)) R₁, v y ^ p₀) ^ (1 / p₀) := by
  let E := EuclideanSpace ℝ (Fin N)
  obtain ⟨α, M, hα, hM, hupper⟩ := pLaplace_upper_Lp_to_Linf (N := N) hp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hR₁_pos : 0 < R₁ := hr₀.trans hr₀R₁
  set θ : ℝ := 1 - p₀ / p
  have hθ0 : 0 < θ := sub_pos.2 ((div_lt_one hp0).2 hp₀_lt)
  have hθ1 : θ < 1 := sub_lt_self 1 (div_pos hp₀ hp0)
  have h1mθ : 1 - θ = p₀ / p := by simp only [θ]; ring
  have hvol_pos : 0 < volume.real (ball (0 : E) R₁) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) hR₁_pos).ne' measure_ball_lt_top.ne
  set C_up : ℝ :=
    (M * (R₁ - r₀) ^ (-α)) ^ (1 / (1 - θ)) * (2 : ℝ) ^ (α / (1 - θ) ^ 2) *
      volume.real (ball (0 : E) R₁) ^ (1 / p₀)
  have hCup_pos : 0 < C_up := by
    have hdiff : 0 < R₁ - r₀ := sub_pos.2 hr₀R₁
    positivity
  refine ⟨C_up, hCup_pos, ?_⟩
  intro _ g hg_meas hg_bdd u v M_u hMu hv_cont huv hv_lo hv_hi hpde
  let f : ℝ → ℝ := fun r ↦ sSup (v '' ball (0 : E) r)
  have hf_bdd_above : ∀ r, r ≤ R₁ → BddAbove (v '' ball (0 : E) r) := by
    intro r hr
    refine ⟨M_u, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hv_hi y (ball_subset_ball (by linarith) hy)
  have hf_nonempty : ∀ r, r₀ ≤ r → (v '' ball (0 : E) r).Nonempty := fun r hr ↦
    ⟨v 0, 0, mem_ball_self (hr₀.trans_le hr), rfl⟩
  have hf_bdd : ∀ r, r₀ ≤ r → r ≤ R₁ → 1 ≤ f r ∧ f r ≤ M_u := by
    intro r hr_lo hr_hi
    refine ⟨?_, ?_⟩
    · exact (hv_lo 0 (mem_ball_self (by norm_num))).trans
        (le_csSup (hf_bdd_above r hr_hi) ⟨0, mem_ball_self (hr₀.trans_le hr_lo), rfl⟩)
    · exact csSup_le (hf_nonempty r hr_lo) fun _ ⟨y, hy, hy_eq⟩ ↦
        hy_eq ▸ hv_hi y (ball_subset_ball (by linarith) hy)
  have hI_int_pos : 0 < ∫ y in ball (0 : E) R₁, v y ^ p₀ := by
    have hint := integrableOn_v_rpow_ball R₁ (by linarith) hv_cont hv_lo hv_hi p₀
    have h1 : volume.real (ball (0 : E) R₁) ≤ ∫ y in ball (0 : E) R₁, v y ^ p₀ := by
      have hc : ∫ _ in ball (0 : E) R₁, (1 : ℝ) ∂volume = volume.real (ball (0 : E) R₁) := by simp
      rw [← hc]
      refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hint
        measurableSet_ball fun y hy ↦ ?_
      exact Real.one_le_rpow (hv_lo y (ball_subset_ball (by linarith) hy)) hp₀.le
    exact hvol_pos.trans_le h1
  set I : ℝ := (∫ y in ball (0 : E) R₁, v y ^ p₀) ^ (1 / p₀)
  have hI_pos : 0 < I := Real.rpow_pos_of_pos hI_int_pos _
  have hstep : ∀ r R, r₀ ≤ r → r < R → R ≤ R₁ →
      f r ≤ M * (R - r) ^ (-α) * f R ^ θ * I ^ (1 - θ) := by
    intro r R hr_lo hrR hR_hi
    have hfR_ge1 : 1 ≤ f R := (hf_bdd R (hr_lo.trans hrR.le) hR_hi).1
    have hint_p := integrableOn_v_rpow_ball R (by linarith) hv_cont hv_lo hv_hi p
    have hint_p₀_R := integrableOn_v_rpow_ball R (by linarith) hv_cont hv_lo hv_hi p₀
    have hint_p₀_R₁ := integrableOn_v_rpow_ball R₁ (by linarith) hv_cont hv_lo hv_hi p₀
    have hInt_le : ∫ y in ball (0 : E) R, v y ^ p ≤
        f R ^ (p - p₀) * ∫ y in ball (0 : E) R₁, v y ^ p₀ := by
      calc ∫ y in ball (0 : E) R, v y ^ p
          ≤ ∫ y in ball (0 : E) R, f R ^ (p - p₀) * v y ^ p₀ := by
            refine setIntegral_mono_on hint_p (hint_p₀_R.const_mul _) measurableSet_ball
              fun y hy ↦ ?_
            have hvy_ge1 : 1 ≤ v y := hv_lo y (ball_subset_ball (by linarith) hy)
            have hvy_le : v y ≤ f R :=
              le_csSup (hf_bdd_above R hR_hi) ⟨y, hy, rfl⟩
            have hsplit : v y ^ p = v y ^ (p - p₀) * v y ^ p₀ := by
              rw [← Real.rpow_add (by linarith), sub_add_cancel]
            rw [hsplit]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (by linarith) hvy_le (by linarith))
              (Real.rpow_nonneg (by linarith) p₀)
        _ = f R ^ (p - p₀) * ∫ y in ball (0 : E) R, v y ^ p₀ := integral_const_mul _ _
        _ ≤ f R ^ (p - p₀) * ∫ y in ball (0 : E) R₁, v y ^ p₀ := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by linarith) _)
            exact setIntegral_mono_set hint_p₀_R₁
              (ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦
                Real.rpow_nonneg (by linarith [hv_lo y (ball_subset_ball (by linarith) hy)]) p₀)
              (Filter.Eventually.of_forall (ball_subset_ball hR_hi))
    have hInt_p_nn : 0 ≤ ∫ y in ball (0 : E) R, v y ^ p :=
      setIntegral_nonneg measurableSet_ball fun y hy ↦
        Real.rpow_nonneg (by linarith [hv_lo y (ball_subset_ball (by linarith) hy)]) p
    have hLp_le : (∫ y in ball (0 : E) R, v y ^ p) ^ (1 / p) ≤ f R ^ θ * I ^ (1 - θ) := by
      have hpow := Real.rpow_le_rpow hInt_p_nn hInt_le (by positivity : 0 ≤ 1 / p)
      rw [Real.mul_rpow (Real.rpow_nonneg (by linarith) _) hI_int_pos.le,
        ← Real.rpow_mul (by linarith)] at hpow
      have he1 : (p - p₀) * (1 / p) = θ := by simp only [θ]; field_simp [hp0.ne']
      have he2 : (∫ y in ball (0 : E) R₁, v y ^ p₀) ^ (1 / p) = I ^ (1 - θ) := by
        simp only [I]
        rw [← Real.rpow_mul hI_int_pos.le, h1mθ]
        congr 1; field_simp [hp₀.ne', hp0.ne']
      rwa [he1, he2] at hpow
    refine csSup_le (hf_nonempty r hr_lo) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx_up := hupper hg_meas hg_bdd hMu hv_cont huv hv_lo hv_hi hpde
      (hr₀.trans_le hr_lo) hrR (hR_hi.trans hR₁) x hx
    calc v x ≤ M * (R - r) ^ (-α) * (∫ y in ball (0 : E) R, v y ^ p) ^ (1 / p) := hx_up
      _ ≤ M * (R - r) ^ (-α) * (f R ^ θ * I ^ (1 - θ)) := by gcongr
      _ = M * (R - r) ^ (-α) * f R ^ θ * I ^ (1 - θ) := by ring
  have hgq := giaquinta_mult_iter_bound hr₀R₁ hθ0 hθ1 hα hM hI_pos hf_bdd hstep
  have hI_avg : I = volume.real (ball (0 : E) R₁) ^ (1 / p₀) *
      (⨍ y in ball (0 : E) R₁, v y ^ p₀) ^ (1 / p₀) := by
    have havg_nn : 0 ≤ ⨍ y in ball (0 : E) R₁, v y ^ p₀ := by
      rw [setAverage_eq, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 hvol_pos.le) hI_int_pos.le
    have hmul : ∫ y in ball (0 : E) R₁, v y ^ p₀ =
        volume.real (ball (0 : E) R₁) * ⨍ y in ball (0 : E) R₁, v y ^ p₀ := by
      rw [setAverage_eq, smul_eq_mul, mul_inv_cancel_left₀ hvol_pos.ne']
    simp only [I]
    rw [hmul, Real.mul_rpow hvol_pos.le havg_nn]
  intro x hx
  calc v x ≤ f r₀ := le_csSup (hf_bdd_above r₀ hr₀R₁.le) ⟨x, hx, rfl⟩
    _ ≤ (M * (R₁ - r₀) ^ (-α)) ^ (1 / (1 - θ)) * (2 : ℝ) ^ (α / (1 - θ) ^ 2) * I := hgq
    _ = C_up * (⨍ y in ball (0 : E) R₁, v y ^ p₀) ^ (1 / p₀) := by
        rw [hI_avg]; simp only [C_up]; ring

/-! ### 4. Negative-Exponent Moser Iteration (`L^{-p₀} → L^{-∞}`) -/

/-- **Lower Moser iteration (`L^{-p₀} → L^{-∞}`)**: for every `p₀ > 0` and `0 < r₀ < R₁ ≤ 3 / 4`,
there exists `C_lo > 0` depending only on `N, p, p₀, r₀, R₁` such that every normalized continuous
weak solution `(u, v, g)` on `B_{7/8}(0)` satisfies
`(v y)⁻¹ ≤ C_lo (⨍_{B_{R₁}(0)} v^{-p₀})^{1 / p₀}` for all `y ∈ B_{r₀}(0)`. -/
theorem pLaplace_lower_Lneg_to_Linf {N : ℕ} [NeZero N] {p p₀ r₀ R₁ : ℝ}
    (hp : 1 < p) (hp₀ : 0 < p₀) (hr₀ : 0 < r₀) (hr₀R₁ : r₀ < R₁) (hR₁ : R₁ ≤ 3 / 4) :
    ∃ C_lo : ℝ, 0 < C_lo ∧
      ∀ [Fact (1 ≤ ENNReal.ofReal p)]
        {g : EuclideanSpace ℝ (Fin N) → ℝ},
        AEStronglyMeasurable g (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8))) →
        (∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8)), |g x| ≤ 1) →
        ∀ {u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8), isOpen_ball⟩
            (ENNReal.ofReal p)}
          {v : EuclideanSpace ℝ (Fin N) → ℝ} {M_u : ℝ},
          1 ≤ M_u →
          ContinuousOn v (ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8)) →
          W1p.value u =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8))] v →
          (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8), 1 ≤ v x) →
          (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8), v x ≤ M_u) →
          (∀ φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8), isOpen_ball⟩, ℝ),
            ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8),
              ⟪pLaplaceVec p (W1p.gradient u x), ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
            ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8), g x * φ x) →
          ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) r₀,
            (v y)⁻¹ ≤ C_lo *
              (⨍ z in ball (0 : EuclideanSpace ℝ (Fin N)) R₁, v z ^ (-p₀)) ^ (1 / p₀) := by
  let E := EuclideanSpace ℝ (Fin N)
  obtain ⟨χ, S, hχ, hS, hsob⟩ :=
    exists_subcritical_sobolev_ball (N := N) hp (r := 7 / 8) (by norm_num)
  obtain ⟨A, hA, hstep⟩ := pLaplace_moser_one_step hp hχ hS hsob
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hχ0 : 0 < χ := zero_lt_one.trans hχ
  have hdiff_pos : 0 < R₁ - r₀ := sub_pos.2 hr₀R₁
  have hR₁_pos : 0 < R₁ := hr₀.trans hr₀R₁
  have hvol_pos : 0 < volume.real (ball (0 : E) R₁) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) hR₁_pos).ne' measure_ball_lt_top.ne
  set B : ℝ := max 1 (3 * A * 2 ^ p * (1 + p₀) ^ p / (R₁ - r₀) ^ p)
  have hB : 1 ≤ B := le_max_left _ _
  set D : ℝ := (2 * χ) ^ p
  have hD : 1 ≤ D := Real.one_le_rpow (by linarith) hp0.le
  set M_lo : ℝ := B ^ (1 / (p₀ * (1 - χ⁻¹))) * D ^ (1 / (p₀ * χ * (1 - χ⁻¹) ^ 2))
  set C_lo : ℝ := M_lo * volume.real (ball (0 : E) R₁) ^ (1 / p₀)
  have hClo_pos : 0 < C_lo := by
    have hM_lo : 0 < M_lo := mul_pos (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_pos_of_pos (by linarith) _)
    positivity
  refine ⟨C_lo, hClo_pos, ?_⟩
  intro _ g hg_meas hg_bdd u v M_u hMu hv_cont huv hv_lo hv_hi hpde
  have hu_lo : ∀ᵐ x ∂volume.restrict (ball (0 : E) (7 / 8)), 1 ≤ W1p.value u x := by
    filter_upwards [huv, ae_restrict_mem measurableSet_ball] with x hxv hx
    rw [hxv]; exact hv_lo x hx
  have hu_hi : ∀ᵐ x ∂volume.restrict (ball (0 : E) (7 / 8)), W1p.value u x ≤ M_u := by
    filter_upwards [huv, ae_restrict_mem measurableSet_ball] with x hxv hx
    rw [hxv]; exact hv_hi x hx
  let γ : ℕ → ℝ := fun n ↦ p₀ * χ ^ n
  let ρ : ℕ → ℝ := fun n ↦ r₀ + (R₁ - r₀) * (2 : ℝ)⁻¹ ^ n
  let a : ℕ → ℝ := fun n ↦ (∫ z in ball (0 : E) (ρ n), (v z)⁻¹ ^ γ n) ^ (1 / γ n)
  have hγ_pos : ∀ n, 0 < γ n := fun n ↦ by simp only [γ]; positivity
  have hρ0 : ρ 0 = R₁ := by simp [ρ]
  have hρ_gt : ∀ n, r₀ < ρ n := fun n ↦ by
    have : 0 < (R₁ - r₀) * (2 : ℝ)⁻¹ ^ n := by positivity
    simp only [ρ]; linarith
  have hρ_le : ∀ n, ρ n ≤ R₁ := fun n ↦ by
    have hpow : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    simp only [ρ]; nlinarith
  have hρ_diff : ∀ n, ρ n - ρ (n + 1) = (R₁ - r₀) / (2 : ℝ) ^ (n + 1) := fun n ↦ by
    simp only [ρ, pow_succ, inv_pow]; ring
  have hρ_lt : ∀ n, ρ (n + 1) < ρ n := fun n ↦ by
    have : 0 < (R₁ - r₀) / (2 : ℝ) ^ (n + 1) := by positivity
    linarith [hρ_diff n]
  have hinv_congr : ∀ (s t : ℝ), s ≤ 7 / 8 →
      ∫ z in ball (0 : E) s, W1p.value u z ^ (-t) = ∫ z in ball (0 : E) s, (v z)⁻¹ ^ t := by
    intro s t hs
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hs) huv,
      ae_restrict_mem measurableSet_ball] with z hzv hz
    have hvz : 0 ≤ v z := by linarith [hv_lo z (ball_subset_ball hs hz)]
    rw [hzv, Real.rpow_neg hvz, Real.inv_rpow hvz]
  have ha0 : ∀ n, 0 ≤ a n := fun n ↦
    Real.rpow_nonneg (setIntegral_nonneg measurableSet_ball fun z hz ↦
      Real.rpow_nonneg (inv_nonneg.2 (by
        linarith [hv_lo z (ball_subset_ball (by linarith [hρ_le n]) hz)])) _) _
  have hrec : ∀ n, a (n + 1) ≤ (B * D ^ n) ^ (1 / (p₀ * χ ^ n)) * a n := by
    intro n
    have hγn : 0 < γ n := hγ_pos n
    have hq_ne0 : -γ n ≠ 0 := neg_ne_zero.2 hγn.ne'
    have hβ_neg : -γ n - (p - 1) < 0 := by linarith
    have hq_ne_β : -γ n ≠ p - 1 := by linarith
    have habs_q : |-γ n| = γ n := by rw [abs_neg, abs_of_pos hγn]
    have habs_β : |-γ n - (p - 1)| = γ n + (p - 1) := by
      rw [abs_of_neg hβ_neg]; ring
    have hpoly : 1 + |-γ n| ^ p / |-γ n - (p - 1)| + |-γ n| ^ p / |-γ n - (p - 1)| ^ p ≤
        3 * (1 + γ n) ^ p := by
      rw [habs_q, habs_β]
      have h1 : (1 : ℝ) ≤ (1 + γ n) ^ p := Real.one_le_rpow (by linarith) hp0.le
      have h2 : γ n ^ p / (γ n + (p - 1)) ≤ (1 + γ n) ^ p := by
        calc γ n ^ p / (γ n + (p - 1))
            ≤ γ n ^ p / γ n := by gcongr; linarith
          _ = γ n ^ (p - 1) := by
              rw [Real.rpow_sub hγn, Real.rpow_one]
          _ ≤ (1 + γ n) ^ (p - 1) := Real.rpow_le_rpow hγn.le (by linarith) (by linarith)
          _ ≤ (1 + γ n) ^ p := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h3 : γ n ^ p / (γ n + (p - 1)) ^ p ≤ (1 + γ n) ^ p := by
        have hle1 : γ n ^ p / (γ n + (p - 1)) ^ p ≤ 1 := by
          rw [← Real.div_rpow hγn.le (by linarith)]
          exact Real.rpow_le_one (by positivity) ((div_le_one (by linarith)).2 (by linarith)) hp0.le
        exact hle1.trans h1
      linarith
    have hs := hstep hg_meas hg_bdd hMu hu_lo hu_hi hpde
      (hr₀.trans (hρ_gt (n + 1))) (hρ_lt n) ((hρ_le n).trans hR₁) hq_ne0 hq_ne_β
    have hγ_succ : -γ n * χ = -γ (n + 1) := by simp only [γ, pow_succ]; ring
    rw [hγ_succ, hinv_congr (ρ (n + 1)) (γ (n + 1)) (by linarith [hρ_le (n + 1)]),
      hinv_congr (ρ n) (γ n) (by linarith [hρ_le n])] at hs
    have h1pγ : (1 + γ n) ^ p ≤ (1 + p₀) ^ p * (χ ^ p) ^ n := by
      have hle : 1 + γ n ≤ (1 + p₀) * χ ^ n := by
        have h1χ : (1 : ℝ) ≤ χ ^ n := one_le_pow₀ hχ.le
        simp only [γ]; linarith
      calc (1 + γ n) ^ p
          ≤ ((1 + p₀) * χ ^ n) ^ p := Real.rpow_le_rpow (by positivity) hle hp0.le
        _ = (1 + p₀) ^ p * (χ ^ p) ^ n := by
            rw [Real.mul_rpow (by positivity) (by positivity), rpow_natPow_comm hχ0.le n]
    have hρ_sub_pos : 0 < ρ n - ρ (n + 1) := sub_pos.2 (hρ_lt n)
    have hdiff_eq : 1 / (ρ n - ρ (n + 1)) ^ p =
        (1 / (R₁ - r₀) ^ p) * 2 ^ p * (2 ^ p) ^ n := by
      rw [hρ_diff n, one_div_div_two_pow_rpow hdiff_pos n, Real.rpow_neg hdiff_pos.le, one_div]
    have hDn_eq : (2 ^ p) ^ n * (χ ^ p) ^ n = D ^ n := by
      rw [← mul_pow, ← Real.mul_rpow zero_le_two hχ0.le]
    have hcoef_le : (A / (ρ n - ρ (n + 1)) ^ p) *
        (1 + |-γ n| ^ p / |-γ n - (p - 1)| + |-γ n| ^ p / |-γ n - (p - 1)| ^ p) ≤ B * D ^ n := by
      calc (A / (ρ n - ρ (n + 1)) ^ p) *
            (1 + |-γ n| ^ p / |-γ n - (p - 1)| + |-γ n| ^ p / |-γ n - (p - 1)| ^ p)
          ≤ (A / (ρ n - ρ (n + 1)) ^ p) * (3 * (1 + γ n) ^ p) :=
            mul_le_mul_of_nonneg_left hpoly (by positivity)
        _ ≤ (A / (ρ n - ρ (n + 1)) ^ p) * (3 * ((1 + p₀) ^ p * (χ ^ p) ^ n)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1pγ zero_le_three)
              (by positivity)
        _ = (3 * A * 2 ^ p * (1 + p₀) ^ p / (R₁ - r₀) ^ p) * ((2 ^ p) ^ n * (χ ^ p) ^ n) := by
            rw [div_eq_mul_one_div A, hdiff_eq]; ring
        _ ≤ B * D ^ n := by
            rw [hDn_eq]
            gcongr
            exact le_max_right _ _
    have hIn_nn : 0 ≤ ∫ z in ball (0 : E) (ρ n), (v z)⁻¹ ^ γ n :=
      setIntegral_nonneg measurableSet_ball fun z hz ↦
        Real.rpow_nonneg (inv_nonneg.2 (by
          linarith [hv_lo z (ball_subset_ball (by linarith [hρ_le n]) hz)])) _
    have hIn1_nn : 0 ≤ ∫ z in ball (0 : E) (ρ (n + 1)), (v z)⁻¹ ^ γ (n + 1) :=
      setIntegral_nonneg measurableSet_ball fun z hz ↦
        Real.rpow_nonneg (inv_nonneg.2 (by
          linarith [hv_lo z (ball_subset_ball (by linarith [hρ_le (n + 1)]) hz)])) _
    have hhs : (∫ z in ball (0 : E) (ρ (n + 1)), (v z)⁻¹ ^ γ (n + 1)) ^ (1 / χ) ≤
        (B * D ^ n) * ∫ z in ball (0 : E) (ρ n), (v z)⁻¹ ^ γ n :=
      hs.trans (mul_le_mul_of_nonneg_right hcoef_le hIn_nn)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hIn1_nn _) hhs (by positivity : 0 ≤ 1 / γ n)
    have hγ_mul : γ n * χ = γ (n + 1) := by simp only [γ, pow_succ]; ring
    rw [← Real.rpow_mul hIn1_nn,
      show (1 / χ) * (1 / γ n) = 1 / γ (n + 1) by
        rw [← hγ_mul]; field_simp [hχ0.ne', hγn.ne'],
      Real.mul_rpow (by positivity) hIn_nn] at hpow
    exact hpow
  have hprod : ∀ n, a n ≤ M_lo * a 0 := fun n ↦
    moser_geom_product_bound hB hD hp₀ hχ ha0 hrec n
  have hint_inv : ∀ (s : ℝ) (t : ℝ), s ≤ 7 / 8 →
      IntegrableOn (fun z ↦ (v z)⁻¹ ^ t) (ball (0 : E) s) volume := by
    intro s t hs
    refine (integrableOn_v_rpow_ball s hs hv_cont hv_lo hv_hi (-t)).congr_fun
      (fun z hz ↦ ?_) measurableSet_ball
    have hvz : 0 ≤ v z := by linarith [hv_lo z (ball_subset_ball hs hz)]
    dsimp only
    rw [Real.rpow_neg hvz, Real.inv_rpow hvz]
  have ha0_eq : M_lo * a 0 =
      C_lo * (⨍ z in ball (0 : E) R₁, v z ^ (-p₀)) ^ (1 / p₀) := by
    have hI0_eq : ∫ z in ball (0 : E) R₁, (v z)⁻¹ ^ p₀ =
        ∫ z in ball (0 : E) R₁, v z ^ (-p₀) :=
      setIntegral_congr_fun measurableSet_ball fun z hz ↦ by
        have hvz : 0 ≤ v z := by linarith [hv_lo z (ball_subset_ball (by linarith) hz)]
        rw [Real.rpow_neg hvz, Real.inv_rpow hvz]
    have hI0_nn : 0 ≤ ∫ z in ball (0 : E) R₁, v z ^ (-p₀) :=
      setIntegral_nonneg measurableSet_ball fun z hz ↦
        Real.rpow_nonneg (by linarith [hv_lo z (ball_subset_ball (by linarith) hz)]) _
    have havg_nn : 0 ≤ ⨍ z in ball (0 : E) R₁, v z ^ (-p₀) := by
      rw [setAverage_eq, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 hvol_pos.le) hI0_nn
    have hmul : ∫ z in ball (0 : E) R₁, v z ^ (-p₀) =
        volume.real (ball (0 : E) R₁) * ⨍ z in ball (0 : E) R₁, v z ^ (-p₀) := by
      rw [setAverage_eq, smul_eq_mul, mul_inv_cancel_left₀ hvol_pos.ne']
    have ha0_rew : a 0 = volume.real (ball (0 : E) R₁) ^ (1 / p₀) *
        (⨍ z in ball (0 : E) R₁, v z ^ (-p₀)) ^ (1 / p₀) := by
      simp only [a, hρ0, γ, pow_zero, mul_one, hI0_eq]
      rw [hmul, Real.mul_rpow hvol_pos.le havg_nn]
    rw [ha0_rew]; simp only [C_lo]; ring
  have hbound_r₀ : ∀ n, (∫ z in ball (0 : E) r₀, (v z)⁻¹ ^ γ n) ^ (1 / γ n) ≤
      C_lo * (⨍ z in ball (0 : E) R₁, v z ^ (-p₀)) ^ (1 / p₀) := by
    intro n
    have hI_le : ∫ z in ball (0 : E) r₀, (v z)⁻¹ ^ γ n ≤
        ∫ z in ball (0 : E) (ρ n), (v z)⁻¹ ^ γ n :=
      setIntegral_mono_set (hint_inv (ρ n) (γ n) (by linarith [hρ_le n]))
        (ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦
          Real.rpow_nonneg (inv_nonneg.2 (by
            linarith [hv_lo z (ball_subset_ball (by linarith [hρ_le n]) hz)])) _)
        (Filter.Eventually.of_forall (ball_subset_ball (hρ_gt n).le))
    have hIr_nn : 0 ≤ ∫ z in ball (0 : E) r₀, (v z)⁻¹ ^ γ n :=
      setIntegral_nonneg measurableSet_ball fun z hz ↦
        Real.rpow_nonneg (inv_nonneg.2 (by
          linarith [hv_lo z (ball_subset_ball (by linarith) hz)])) _
    have h1 : (∫ z in ball (0 : E) r₀, (v z)⁻¹ ^ γ n) ^ (1 / γ n) ≤ a n :=
      Real.rpow_le_rpow hIr_nn hI_le (by positivity)
    exact (h1.trans (hprod n)).trans_eq ha0_eq
  have hγ_top : Tendsto γ atTop atTop :=
    Tendsto.const_mul_atTop hp₀ (tendsto_pow_atTop_atTop_of_one_lt hχ)
  exact le_of_tendsto_setIntegral_rpow_le hr₀
    ((hv_cont.mono (ball_subset_ball (by linarith))).inv₀ fun z hz ↦
      (show (0 : ℝ) < v z by linarith [hv_lo z (ball_subset_ball (by linarith) hz)]).ne')
    (fun z hz ↦ inv_nonneg.2 (by linarith [hv_lo z (ball_subset_ball (by linarith) hz)]))
    hγ_pos hγ_top
    (fun n ↦ hint_inv r₀ (γ n) (by linarith))
    hbound_r₀

/-! ### 5. Small-Ball Normalized Serrin Harnack Inequality -/

/-- **Small-ball normalized Serrin Harnack inequality**: for every `N ≥ 1` and `p > 1`, there
exists `C₀ ≥ 1` depending only on `N, p` such that every normalized continuous weak solution
`(u, v, g)` of `-Δ_p u = g` on `B_1(0)` (`1 ≤ v`, `|g| ≤ 1` a.e.) satisfies `v x ≤ C₀ * v y`
for all `x, y ∈ B_{1 / (16 √N)}(0)`. -/
theorem serrin_harnack_normalized_smallBall {N : ℕ} [NeZero N] {p : ℝ} (hp : 1 < p) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧
      ∀ [Fact (1 ≤ ENNReal.ofReal p)]
        {g : EuclideanSpace ℝ (Fin N) → ℝ},
        AEStronglyMeasurable g (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 1)) →
        (∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 1), |g x| ≤ 1) →
        ∀ {u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin N)) 1, isOpen_ball⟩
            (ENNReal.ofReal p)}
          {v : EuclideanSpace ℝ (Fin N) → ℝ},
          ContinuousOn v (ball (0 : EuclideanSpace ℝ (Fin N)) 1) →
          W1p.value u =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 1)] v →
          (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 1, 1 ≤ v x) →
          (∀ φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin N)) 1, isOpen_ball⟩, ℝ),
            ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1,
              ⟪pLaplaceVec p (W1p.gradient u x), ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
            ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1, g x * φ x) →
          ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) (1 / (16 * √(N : ℝ))),
          ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) (1 / (16 * √(N : ℝ))),
            v x ≤ C₀ * v y := by
  let E := EuclideanSpace ℝ (Fin N)
  obtain ⟨p₀, K, hp₀_pos, hp₀_lt, hK_pos, hcross⟩ := pLaplace_crossover_on_ball (N := N) hp
  have hsqrt_ge1 : (1 : ℝ) ≤ √(N : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.pos N)
  have hsqrt_pos : (0 : ℝ) < √(N : ℝ) := by linarith
  set R₁ : ℝ := 1 / (8 * √(N : ℝ))
  set r₀ : ℝ := 1 / (16 * √(N : ℝ))
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_lt_R₁ : r₀ < R₁ := by
    simp only [r₀, R₁]
    gcongr
    linarith
  have hR₁_le : R₁ ≤ 3 / 4 := by
    have : R₁ ≤ 1 / 8 := by
      simp only [R₁]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    linarith
  obtain ⟨C_up, hCup_pos, hup⟩ :=
    pLaplace_upper_Lsmall_to_Linf (N := N) hp hp₀_pos hp₀_lt hr₀_pos hr₀_lt_R₁ hR₁_le
  obtain ⟨C_lo, hClo_pos, hlo⟩ :=
    pLaplace_lower_Lneg_to_Linf (N := N) hp hp₀_pos hr₀_pos hr₀_lt_R₁ hR₁_le
  set C₀ : ℝ := max 1 (C_up * C_lo * K ^ (1 / p₀))
  refine ⟨C₀, le_max_left _ _, ?_⟩
  intro _ g hg_meas hg_bdd u v hv_cont huv hv_lo hpde x hx y hy
  let Ω₁ : TopologicalSpace.Opens E := ⟨ball (0 : E) 1, isOpen_ball⟩
  let Ω₇₈ : TopologicalSpace.Opens E := ⟨ball (0 : E) (7 / 8), isOpen_ball⟩
  have hsub : Ω₇₈ ≤ Ω₁ := ball_subset_ball (by norm_num)
  let u' : W1p volume Ω₇₈ (ENNReal.ofReal p) := W1p.restrictL hsub u
  have hu'v : W1p.value u' =ᵐ[volume.restrict (ball (0 : E) (7 / 8))] v :=
    (W1p.value_restrictL_ae hsub u).trans (ae_restrict_of_ae_restrict_of_subset hsub huv)
  have hg_meas' : AEStronglyMeasurable g (volume.restrict (ball (0 : E) (7 / 8))) :=
    hg_meas.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hg_bdd' : ∀ᵐ z ∂volume.restrict (ball (0 : E) (7 / 8)), |g z| ≤ 1 :=
    ae_restrict_of_ae_restrict_of_subset hsub hg_bdd
  have hpde' : ∀ φ : 𝓓(Ω₇₈, ℝ),
      ∫ z in ball (0 : E) (7 / 8),
        ⟪pLaplaceVec p (W1p.gradient u' z), ∇ (φ : E → ℝ) z⟫_ℝ =
      ∫ z in ball (0 : E) (7 / 8), g z * φ z :=
    pLaplace_weakEq_restrict hsub hpde
  have hcb_sub : closedBall (0 : E) (7 / 8) ⊆ ball (0 : E) 1 := closedBall_subset_ball (by norm_num)
  obtain ⟨M_raw, hM_raw⟩ :=
    (isCompact_closedBall (0 : E) (7 / 8)).exists_bound_of_continuousOn (hv_cont.mono hcb_sub)
  set M_u : ℝ := max 1 M_raw
  have hMu : 1 ≤ M_u := le_max_left _ _
  have hv_lo' : ∀ z ∈ ball (0 : E) (7 / 8), 1 ≤ v z := fun z hz ↦ hv_lo z (hsub hz)
  have hv_hi' : ∀ z ∈ ball (0 : E) (7 / 8), v z ≤ M_u := fun z hz ↦
    calc v z ≤ |v z| := le_abs_self (v z)
      _ = ‖v z‖ := (Real.norm_eq_abs _).symm
      _ ≤ M_raw := hM_raw z (ball_subset_closedBall hz)
      _ ≤ M_u := le_max_right _ _
  have hu'_lo : ∀ᵐ z ∂volume.restrict (ball (0 : E) (7 / 8)), 1 ≤ W1p.value u' z := by
    filter_upwards [hu'v, ae_restrict_mem measurableSet_ball] with z hzv hz
    rw [hzv]; exact hv_lo' z hz
  have hu'_hi : ∀ᵐ z ∂volume.restrict (ball (0 : E) (7 / 8)), W1p.value u' z ≤ M_u := by
    filter_upwards [hu'v, ae_restrict_mem measurableSet_ball] with z hzv hz
    rw [hzv]; exact hv_hi' z hz
  have hv_cont' : ContinuousOn v (ball (0 : E) (7 / 8)) := hv_cont.mono hsub
  have hux := hup hg_meas' hg_bdd' hMu hv_cont' hu'v hv_lo' hv_hi' hpde' x hx
  have huy := hlo hg_meas' hg_bdd' hMu hv_cont' hu'v hv_lo' hv_hi' hpde' y hy
  have hcr := hcross hg_meas' hg_bdd' hMu hu'_lo hu'_hi hpde'
  have hBR₁_sub : ball (0 : E) R₁ ⊆ ball (0 : E) (7 / 8) := ball_subset_ball (by linarith)
  have havg_eq (t : ℝ) :
      ⨍ z in ball (0 : E) R₁, W1p.value u' z ^ t = ⨍ z in ball (0 : E) R₁, v z ^ t :=
    average_congr ((ae_restrict_of_ae_restrict_of_subset hBR₁_sub hu'v).mono
      fun z hz ↦ by dsimp only; rw [hz])
  rw [havg_eq p₀, havg_eq (-p₀)] at hcr
  have havg_pos_nn : 0 ≤ ⨍ z in ball (0 : E) R₁, v z ^ p₀ := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
      (setIntegral_nonneg measurableSet_ball fun z hz ↦
        Real.rpow_nonneg (by linarith [hv_lo' z (hBR₁_sub hz)]) _)
  have havg_neg_nn : 0 ≤ ⨍ z in ball (0 : E) R₁, v z ^ (-p₀) := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
      (setIntegral_nonneg measurableSet_ball fun z hz ↦
        Real.rpow_nonneg (by linarith [hv_lo' z (hBR₁_sub hz)]) _)
  have hvx_nn : 0 ≤ v x := by
    linarith [hv_lo x (ball_subset_ball (by linarith : r₀ ≤ 1) hx)]
  have hvy_pos : 0 < v y := by
    linarith [hv_lo y (ball_subset_ball (by linarith : r₀ ≤ 1) hy)]
  have hmul_le : v x * (v y)⁻¹ ≤ C₀ := by
    calc v x * (v y)⁻¹
        ≤ (C_up * (⨍ z in ball (0 : E) R₁, v z ^ p₀) ^ (1 / p₀)) *
            (C_lo * (⨍ z in ball (0 : E) R₁, v z ^ (-p₀)) ^ (1 / p₀)) :=
          mul_le_mul hux huy (inv_nonneg.2 hvy_pos.le) (by positivity)
      _ = C_up * C_lo *
            ((⨍ z in ball (0 : E) R₁, v z ^ p₀) *
              (⨍ z in ball (0 : E) R₁, v z ^ (-p₀))) ^ (1 / p₀) := by
          rw [Real.mul_rpow havg_pos_nn havg_neg_nn]; ring
      _ ≤ C_up * C_lo * K ^ (1 / p₀) := by
          gcongr
      _ ≤ C₀ := le_max_right _ _
  have hfinal := mul_le_mul_of_nonneg_right hmul_le hvy_pos.le
  rwa [mul_assoc, inv_mul_cancel₀ hvy_pos.ne', mul_one] at hfinal

/-! ### 6. Full Unit-Ball Normalized Serrin Harnack Inequality -/

/-- **Unit-ball normalized Serrin Harnack inequality**: for every `N ≥ 1` and `p > 1`, there
exists `C ≥ 1` depending only on `N, p` such that every normalized continuous weak solution
`(u, v, g)` of `-Δ_p u = g` on `B_1(0)` (`1 ≤ v`, `|g| ≤ 1` a.e.) satisfies `v x ≤ C * v y`
for all `x, y ∈ B_{1/2}(0)`. -/
theorem serrin_harnack_normalized_ball_one {N : ℕ} [NeZero N] {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ [Fact (1 ≤ ENNReal.ofReal p)]
        {g : EuclideanSpace ℝ (Fin N) → ℝ},
        AEStronglyMeasurable g (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 1)) →
        (∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 1), |g x| ≤ 1) →
        ∀ {u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin N)) 1, isOpen_ball⟩
            (ENNReal.ofReal p)}
          {v : EuclideanSpace ℝ (Fin N) → ℝ},
          ContinuousOn v (ball (0 : EuclideanSpace ℝ (Fin N)) 1) →
          W1p.value u =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 1)] v →
          (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 1, 1 ≤ v x) →
          (∀ φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin N)) 1, isOpen_ball⟩, ℝ),
            ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1,
              ⟪pLaplaceVec p (W1p.gradient u x), ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
            ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1, g x * φ x) →
          ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2),
          ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2),
            v x ≤ C * v y := by
  let E := EuclideanSpace ℝ (Fin N)
  have hsqrt_ge1 : (1 : ℝ) ≤ √(N : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.pos N)
  set r₀ : ℝ := 1 / (16 * √(N : ℝ))
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_le : r₀ ≤ 1 / 4 := by
    have : r₀ ≤ 1 / 16 := by
      simp only [r₀]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    linarith
  obtain ⟨C₀, hC₀, hsmall⟩ := serrin_harnack_normalized_smallBall (N := N) hp
  set C : ℝ := C₀ ^ (Nat.ceil (4 / r₀) + 1)
  refine ⟨C, one_le_pow₀ hC₀, ?_⟩
  intro _ g hg_meas hg_bdd u v hv_cont huv hv_lo hpde
  have hloc : ∀ z ∈ ball (0 : E) (1 / 2),
      ∀ a ∈ ball z (r₀ / 2), ∀ b ∈ ball z (r₀ / 2), v a ≤ C₀ * v b := by
    intro z hz a ha b hb
    let Ω₁ : TopologicalSpace.Opens E := ⟨ball (0 : E) 1, isOpen_ball⟩
    let Ω_z : TopologicalSpace.Opens E := ⟨ball z (1 / 2), isOpen_ball⟩
    have hsub : Ω_z ≤ Ω₁ := by
      refine ball_subset_ball' ?_
      have hdz : dist z 0 < 1 / 2 := mem_ball.1 hz
      linarith
    let u_z : W1p volume Ω_z (ENNReal.ofReal p) := W1p.restrictL hsub u
    have hu_zv : W1p.value u_z =ᵐ[volume.restrict (ball z (1 / 2))] v :=
      (W1p.value_restrictL_ae hsub u).trans (ae_restrict_of_ae_restrict_of_subset hsub huv)
    have hpde_z := pLaplace_weakEq_restrict hsub hpde
    obtain ⟨u', hv'_cont, hu'v, hg'_meas, hg'_bdd_raw, hpde'⟩ :=
      pLaplace_affine_rescale hp (x₀ := z) (R := 1 / 2) (M_f := 1)
        (by norm_num) zero_le_one
        (hg_meas.mono_measure (Measure.restrict_mono hsub le_rfl))
        (ae_restrict_of_ae_restrict_of_subset hsub hg_bdd)
        (hv_cont.mono hsub) hu_zv hpde_z
    have hg'_bdd : ∀ᵐ w ∂volume.restrict (ball (0 : E) 1),
        |(1 / 2 : ℝ) ^ p * g (z + (1 / 2 : ℝ) • w)| ≤ 1 := by
      filter_upwards [hg'_bdd_raw] with w hw
      have hhalf_p : (1 / 2 : ℝ) ^ p ≤ 1 :=
        Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)
      linarith
    have hv'_lo : ∀ w ∈ ball (0 : E) 1, 1 ≤ v (z + (1 / 2 : ℝ) • w) := by
      intro w hw
      refine hv_lo _ (hsub ?_)
      change z + (1 / 2 : ℝ) • w ∈ ball z (1 / 2)
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by norm_num)]
      have hw' : ‖w‖ < 1 := by simpa [mem_ball, dist_zero_right] using hw
      linarith
    set a' : E := (2 : ℝ) • (a - z)
    set b' : E := (2 : ℝ) • (b - z)
    have ha'_mem : a' ∈ ball (0 : E) r₀ := by
      rw [mem_ball, dist_zero_right]
      simp only [a', norm_smul, Real.norm_of_nonneg zero_le_two]
      have ha' : ‖a - z‖ < r₀ / 2 := by simpa [mem_ball, dist_eq_norm] using ha
      linarith
    have hb'_mem : b' ∈ ball (0 : E) r₀ := by
      rw [mem_ball, dist_zero_right]
      simp only [b', norm_smul, Real.norm_of_nonneg zero_le_two]
      have hb' : ‖b - z‖ < r₀ / 2 := by simpa [mem_ball, dist_eq_norm] using hb
      linarith
    have hcomp := hsmall hg'_meas hg'_bdd hv'_cont hu'v hv'_lo hpde' a' ha'_mem b' hb'_mem
    have ha_eq : z + (1 / 2 : ℝ) • a' = a := by
      simp only [a', smul_smul]; norm_num
    have hb_eq : z + (1 / 2 : ℝ) • b' = b := by
      simp only [b', smul_smul]; norm_num
    rwa [ha_eq, hb_eq] at hcomp
  exact harnack_chain_ball_half hr₀_pos hr₀_le hC₀ hloc

end PaperLib.NonlinearPotentialPDE
