module

public import TauCeti.Analysis.SpecialFunctions.QPochhammer
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import PaperLib.NumberTheory.QSeries.ThetaIdentities
import TauCeti.NumberTheory.ModularForms.JacobiTheta.QTheta

/-!
# Modular Transformation of `TauCeti.qTheta` and Punctured-Plane Liouville Theorems

This module develops the general Jacobi modular transformation for `TauCeti.qTheta` and
punctured-plane complex-analytic rigidity theorems on `ℂ \ {0}`, proved under standard Lean
axioms:

1. **General Jacobi modular identity for `TauCeti.qTheta`**: For any `b : ℂ` with
   `0 < (b ^ 2).im` and all `x : ℂ`,
   $$\theta_{q^2}(e^{2\pi b x}) =
     \exp\Bigl(\pi i \bigl(x + \tfrac{b - b^{-1}}{2i}\bigr)^2
       + \pi i \tfrac{b^2 + b^{-2}}{12}\Bigr)\,
     \theta_{(q^*)^2}(e^{2\pi b^{-1} x}),$$
   where $q^2 = e^{2\pi i b^2}$ and $(q^*)^2 = e^{-2\pi i b^{-2}}$, in both cleared-of-denominators
   (`PaperLib.Complex.qTheta_modular_eq`) and quotient (`PaperLib.Complex.qTheta_modular_div_star`)
   forms.
2. **Punctured-plane $q$-periodic Liouville theorem and quasi-periodic factorization**:
   `PaperLib.Complex.const_of_mul_q_eq` proves that any holomorphic function on `ℂ \ {0}`
   invariant under `u ↦ q * u` (for `0 < ‖q‖ < 1`) is constant on `ℂ \ {0}`. Using removable
   singularities along the zero locus `q ^ ℤ` and `TauCeti.hasDerivAt_qTheta_one`,
   `PaperLib.Complex.eq_const_mul_qTheta_of_quasiperiodic` proves that any holomorphic function on
   `ℂ \ {0}` satisfying `f 1 = 0` and `f u = -u * f (q * u)` is a constant multiple of
   `TauCeti.qTheta q`.

## Main declarations

* `PaperLib.Complex.qTheta_modular_eq`, `PaperLib.Complex.qTheta_modular_div_star`:
  modular transformation of `TauCeti.qTheta` for `0 < (b ^ 2).im`.
* `PaperLib.Complex.const_of_mul_q_eq`: $q$-periodic Liouville theorem on `ℂ \ {0}`.
* `PaperLib.Complex.eq_const_mul_qTheta_of_quasiperiodic`: factorization of quasi-periodic
  holomorphic functions on `ℂ \ {0}` in terms of `TauCeti.qTheta`.

## References

* T. M. Apostol, *Modular Functions and Dirichlet Series in Number Theory*, Springer, 1990.
* J.-i. Igusa, *Theta Functions*, Springer, 1972.
* D. Mumford, *Tata Lectures on Theta I*, Birkhäuser, 1983.
* S. Cooper, *Ramanujan's Theta Functions*, Springer, 2017.
-/

open Filter Topology

namespace PaperLib.Complex

private lemma neg_inv_sq_im_pos {b : ℂ} (hb : 0 < (b ^ 2).im) :
    0 < (-(b⁻¹ ^ 2)).im := by
  have hb_sq : b ^ 2 ≠ 0 := fun h ↦ by simp [h] at hb
  have hnorm : 0 < Complex.normSq (b ^ 2) := Complex.normSq_pos.mpr hb_sq
  rw [inv_pow, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos hb hnorm

private lemma zpow_mul_apply_eq {q : ℂ} (hq₀ : q ≠ 0) {f : ℂ → ℂ}
    (hper : ∀ u : ℂ, u ≠ 0 → f (q * u) = f u) (k : ℤ) {u : ℂ} (hu : u ≠ 0) :
    f (q ^ k * u) = f u := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one₀ hq₀, show q ^ (n : ℤ) * q * u = q * (q ^ (n : ℤ) * u) by ring,
      hper _ (mul_ne_zero (zpow_ne_zero _ hq₀) hu), ih]
  | pred n ih =>
    have hne : q ^ (-(n : ℤ) - 1) * u ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq₀) hu
    have hstep := hper _ hne
    rw [show q * (q ^ (-(n : ℤ) - 1) * u) = q ^ (-(n : ℤ)) * u by
      rw [← mul_assoc, ← zpow_one_add₀ hq₀, show (1 : ℤ) + (-(n : ℤ) - 1) = -(n : ℤ) by omega],
      ih] at hstep
    exact hstep.symm

section

open scoped Real

/-- General Jacobi modular transformation for `TauCeti.qTheta` for any `b : ℂ` with
`0 < (b ^ 2).im`:
$$\theta_{\exp(2\pi i b^2)}(e^{2\pi b x}) =
  \exp\Bigl(\pi i \bigl(x + \tfrac{b - b^{-1}}{2i}\bigr)^2
    + \pi i \tfrac{b^2 + b^{-2}}{12}\Bigr)\,
  \theta_{\exp(-2\pi i b^{-2})}(e^{2\pi b^{-1} x}).$$ -/
public theorem qTheta_modular_eq {b : ℂ} (hb : 0 < (b ^ 2).im) (x : ℂ) :
    TauCeti.qTheta (Complex.exp (2 * π * Complex.I * b ^ 2)) (Complex.exp (2 * π * b * x)) =
      Complex.exp (π * Complex.I * (x + (b - b⁻¹) / (2 * Complex.I)) ^ 2 +
          π * Complex.I * ((b ^ 2 + b⁻¹ ^ 2) / 12)) *
        TauCeti.qTheta (Complex.exp (-2 * π * Complex.I * b⁻¹ ^ 2))
          (Complex.exp (2 * π * b⁻¹ * x)) := by
  have hb0 : b ≠ 0 := fun h ↦ by simp [h] at hb
  set τ : ℂ := -(b⁻¹ ^ 2)
  set z : ℂ := Complex.I * b⁻¹ * x
  have hτ_im : 0 < τ.im := neg_inv_sq_im_pos hb
  have hq_eq : Complex.exp (2 * π * Complex.I * (-1 / τ)) =
      Complex.exp (2 * π * Complex.I * b ^ 2) := by
    congr 1
    have hinv : -1 / τ = b ^ 2 := by
      dsimp only [τ]
      field_simp [hb0]
    rw [hinv]
  have hqs_eq : Complex.exp (2 * π * Complex.I * τ) =
      Complex.exp (-2 * π * Complex.I * b⁻¹ ^ 2) := by
    congr 1
    dsimp only [τ]
    ring
  have hu_eq : Complex.exp (2 * π * Complex.I * (z / τ)) = Complex.exp (2 * π * b * x) := by
    congr 1
    dsimp only [z, τ]
    field_simp [hb0]
    ring_nf
    rw [Complex.I_sq]
    ring
  have huStar_inv : Complex.exp (2 * π * Complex.I * z) =
      (Complex.exp (2 * π * b⁻¹ * x))⁻¹ := by
    rw [← Complex.exp_neg]
    congr 1
    dsimp only [z]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hmod := TauCeti.qTheta_exp_neg_one_div hτ_im z
  rw [hq_eq, hqs_eq, hu_eq, huStar_inv,
    TauCeti.qTheta_inv_right _ (Complex.exp_ne_zero (2 * π * b⁻¹ * x))] at hmod
  rw [hmod, ← Complex.exp_neg]
  have hI : (-Complex.I : ℂ) * (-Complex.exp (-(2 * π * b⁻¹ * x))) =
      Complex.exp (π / 2 * Complex.I + -(2 * π * b⁻¹ * x)) := by
    rw [neg_mul_neg, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ, Complex.I_sq]
    ring
  have hexp :
      Complex.exp (π * Complex.I * ((z ^ 2 + z + 1 / 6) / τ + τ / 6 - z)) *
          (-Complex.I * -Complex.exp (-(2 * π * b⁻¹ * x))) =
        Complex.exp (π * Complex.I * (x + (b - b⁻¹) / (2 * Complex.I)) ^ 2 +
          π * Complex.I * ((b ^ 2 + b⁻¹ ^ 2) / 12)) := by
    rw [hI, ← Complex.exp_add]
    congr 1
    dsimp only [z, τ]
    field_simp [hb0, Complex.I_ne_zero]
    ring_nf
    simp only [Complex.I_sq, hI3, Complex.I_pow_four]
    ring
  calc -Complex.I * Complex.exp (π * Complex.I * ((z ^ 2 + z + 1 / 6) / τ + τ / 6 - z)) *
          (-Complex.exp (-(2 * π * b⁻¹ * x)) *
            TauCeti.qTheta (Complex.exp (-2 * π * Complex.I * b⁻¹ ^ 2))
              (Complex.exp (2 * π * b⁻¹ * x)))
      = (Complex.exp (π * Complex.I * ((z ^ 2 + z + 1 / 6) / τ + τ / 6 - z)) *
            (-Complex.I * -Complex.exp (-(2 * π * b⁻¹ * x)))) *
          TauCeti.qTheta (Complex.exp (-2 * π * Complex.I * b⁻¹ ^ 2))
            (Complex.exp (2 * π * b⁻¹ * x)) := by ring
    _ = _ := by rw [hexp]

/-- Quotient form of the Jacobi modular transformation for `TauCeti.qTheta` wherever the dual
theta factor $\theta_{\exp(-2\pi i b^{-2})}(e^{2\pi b^{-1} x})$ is nonzero. -/
public theorem qTheta_modular_div_star {b : ℂ} (hb : 0 < (b ^ 2).im) {x : ℂ}
    (hx : TauCeti.qTheta (Complex.exp (-2 * π * Complex.I * b⁻¹ ^ 2))
      (Complex.exp (2 * π * b⁻¹ * x)) ≠ 0) :
    TauCeti.qTheta (Complex.exp (2 * π * Complex.I * b ^ 2)) (Complex.exp (2 * π * b * x)) /
        TauCeti.qTheta (Complex.exp (-2 * π * Complex.I * b⁻¹ ^ 2))
          (Complex.exp (2 * π * b⁻¹ * x)) =
      Complex.exp (π * Complex.I * (x + (b - b⁻¹) / (2 * Complex.I)) ^ 2 +
        π * Complex.I * ((b ^ 2 + b⁻¹ ^ 2) / 12)) := by
  rw [qTheta_modular_eq hb x, mul_div_cancel_right₀ _ hx]

end

/-- **Punctured-plane $q$-periodic Liouville theorem**: any holomorphic function on
$\mathbb{C} \setminus \{0\}$ invariant under $u \mapsto q u$ for $0 < \lVert q \rVert < 1$ is
constant on $\mathbb{C} \setminus \{0\}$. -/
public theorem const_of_mul_q_eq {q : ℂ} (hq₀ : 0 < ‖q‖) (hq₁ : ‖q‖ < 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {0}ᶜ) (hper : ∀ u : ℂ, u ≠ 0 → f (q * u) = f u)
    {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) : f u = f v := by
  have hq_ne : q ≠ 0 := norm_pos_iff.mp hq₀
  let K : Set ℂ := {w : ℂ | ‖q‖ ≤ ‖w‖ ∧ ‖w‖ ≤ 1}
  have hK_closed : IsClosed K :=
    (isClosed_Ici.preimage continuous_norm).inter (isClosed_Iic.preimage continuous_norm)
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hK_closed fun w hw ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hw.2
  have hK_ne : K.Nonempty := ⟨1, by simpa [K] using hq₁.le⟩
  have hK_sub : K ⊆ ({0}ᶜ : Set ℂ) := fun w hw ↦ by
    rw [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact norm_pos_iff.mp (hq₀.trans_le hw.1)
  have hK_cont : ContinuousOn (norm ∘ f) K := (hf.continuousOn.mono hK_sub).norm
  obtain ⟨w₀, hw₀K, hw₀max⟩ := hK_compact.exists_isMaxOn hK_ne hK_cont
  have hlogq_neg : Real.log ‖q‖ < 0 := Real.log_neg hq₀ hq₁
  have hneg_logq_pos : 0 < -Real.log ‖q‖ := neg_pos.mpr hlogq_neg
  have hw₀max_all : IsMaxOn (norm ∘ f) {0}ᶜ w₀ := by
    intro z hz
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hz
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    set k : ℤ := ⌈Real.log ‖z‖ / (-Real.log ‖q‖)⌉
    have hk_ge : Real.log ‖z‖ / (-Real.log ‖q‖) ≤ (k : ℝ) := Int.le_ceil _
    have hk_lt : (k : ℝ) < Real.log ‖z‖ / (-Real.log ‖q‖) + 1 := Int.ceil_lt_add_one _
    have hmul_le : (k : ℝ) * Real.log ‖q‖ + Real.log ‖z‖ ≤ 0 := by
      have h1 : Real.log ‖z‖ ≤ (k : ℝ) * (-Real.log ‖q‖) :=
        (div_le_iff₀ hneg_logq_pos).mp hk_ge
      linarith
    have hmul_gt : Real.log ‖q‖ < (k : ℝ) * Real.log ‖q‖ + Real.log ‖z‖ := by
      have h3 := mul_lt_mul_of_pos_right hk_lt hneg_logq_pos
      rw [add_mul, div_mul_cancel₀ _ hneg_logq_pos.ne', one_mul] at h3
      linarith
    have hnorm_eq : ‖q ^ k * z‖ = Real.exp ((k : ℝ) * Real.log ‖q‖ + Real.log ‖z‖) := by
      rw [norm_mul, norm_zpow, Real.exp_add, Real.exp_log hz_pos,
        ← Real.rpow_intCast ‖q‖ k, Real.rpow_def_of_pos hq₀]
      ring_nf
    have hqzK : q ^ k * z ∈ K := by
      refine ⟨?_, ?_⟩
      · calc ‖q‖ = Real.exp (Real.log ‖q‖) := (Real.exp_log hq₀).symm
          _ ≤ Real.exp ((k : ℝ) * Real.log ‖q‖ + Real.log ‖z‖) := Real.exp_le_exp.mpr hmul_gt.le
          _ = ‖q ^ k * z‖ := hnorm_eq.symm
      · rw [hnorm_eq, Real.exp_le_one_iff]
        exact hmul_le
    have hfk : ‖f (q ^ k * z)‖ ≤ ‖f w₀‖ := hw₀max hqzK
    rw [zpow_mul_apply_eq hq_ne hper k hz] at hfk
    exact hfk
  have hconn : IsPreconnected ({0}ᶜ : Set ℂ) :=
    (isPathConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) (0 : ℂ)).isConnected.isPreconnected
  have heq : Set.EqOn f (Function.const ℂ (f w₀)) {0}ᶜ :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hconn isOpen_compl_singleton hf (hK_sub hw₀K)
      hw₀max_all
  exact (heq hu).trans (heq hv).symm

/-- **Quasi-periodic theta factorization**: any holomorphic function on
$\mathbb{C} \setminus \{0\}$ satisfying $f(1) = 0$ and $f(u) = -u f(q u)$
(for $0 < \lVert q \rVert < 1$) is a constant scalar multiple of `TauCeti.qTheta q` on
$\mathbb{C} \setminus \{0\}$. -/
public theorem eq_const_mul_qTheta_of_quasiperiodic {q : ℂ} (hq₀ : 0 < ‖q‖) (hq₁ : ‖q‖ < 1)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {0}ᶜ) (hf1 : f 1 = 0)
    (hqp : ∀ u : ℂ, u ≠ 0 → f u = -u * f (q * u)) :
    ∃ c : ℂ, ∀ u : ℂ, u ≠ 0 → f u = c * TauCeti.qTheta q u := by
  classical
  have hq_ne : q ≠ 0 := norm_pos_iff.mp hq₀
  let g : ℂ → ℂ := TauCeti.qTheta q
  have hg_diff : DifferentiableOn ℂ g {0}ᶜ := TauCeti.differentiableOn_qTheta hq₁
  have hg_qp : ∀ u : ℂ, u ≠ 0 → g u = -u * g (q * u) := fun u hu ↦ by
    have h := TauCeti.qTheta_mul_left hq₁ hq_ne hu
    change g (q * u) = -u⁻¹ * g u at h
    rw [h]
    field_simp [hu]
  have hf_zpow : ∀ k : ℤ, f (q ^ k) = 0 := fun k ↦ by
    induction k using Int.induction_on with
    | zero => simpa using hf1
    | succ n ih =>
      have hstep := hqp (q ^ (n : ℤ)) (zpow_ne_zero _ hq_ne)
      rw [ih, ← zpow_one_add₀ hq_ne, add_comm (1 : ℤ) (n : ℤ)] at hstep
      have hne : -(q ^ (n : ℤ)) ≠ 0 := neg_ne_zero.mpr (zpow_ne_zero _ hq_ne)
      exact eq_zero_of_ne_zero_of_mul_left_eq_zero hne hstep.symm
    | pred n ih =>
      have hstep := hqp (q ^ (-(n : ℤ) - 1)) (zpow_ne_zero _ hq_ne)
      rw [show q * q ^ (-(n : ℤ) - 1) = q ^ (-(n : ℤ)) by
        rw [← zpow_one_add₀ hq_ne, show (1 : ℤ) + (-(n : ℤ) - 1) = -(n : ℤ) by omega],
        ih, mul_zero] at hstep
      exact hstep
  set L₂ : ℂ := -(∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2
  have hL₂ : L₂ ≠ 0 :=
    neg_ne_zero.mpr (pow_ne_zero 2 (TauCeti.tprod_one_sub_pow_ne_zero hq₁))
  set c : ℂ := deriv f 1 / L₂
  let H : ℂ → ℂ := fun u ↦ if g u = 0 then c else f u / g u
  have hH_per : ∀ u : ℂ, u ≠ 0 → H (q * u) = H u := fun u hu ↦ by
    have hmul : g (q * u) = -u⁻¹ * g u := TauCeti.qTheta_mul_left hq₁ hq_ne hu
    by_cases hgu : g u = 0
    · have hguq : g (q * u) = 0 := by rw [hmul, hgu, mul_zero]
      simp only [H, hgu, hguq, ↓reduceIte]
    · have hinv_ne : -u⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hu)
      have hguq : g (q * u) ≠ 0 := by rw [hmul]; exact mul_ne_zero hinv_ne hgu
      simp only [H, hgu, hguq, ↓reduceIte]
      have hfu := hqp u hu
      have hgu_eq := hg_qp u hu
      rw [hfu, hgu_eq]
      field_simp [hu]
  have hdiv_tendsto_one : Tendsto (fun u : ℂ ↦ f u / g u) (𝓝[≠] 1) (𝓝 c) := by
    have hf_d : HasDerivAt f (deriv f 1) 1 :=
      (hf.differentiableAt (isOpen_compl_singleton.mem_nhds one_ne_zero)).hasDerivAt
    have hg_d : HasDerivAt g L₂ 1 := TauCeti.hasDerivAt_qTheta_one hq₁
    have hsl_f : Tendsto (slope f 1) (𝓝[≠] 1) (𝓝 (deriv f 1)) :=
      hasDerivAt_iff_tendsto_slope.mp hf_d
    have hsl_g : Tendsto (slope g 1) (𝓝[≠] 1) (𝓝 L₂) :=
      hasDerivAt_iff_tendsto_slope.mp hg_d
    have hq_tend : Tendsto (fun u : ℂ ↦ slope f 1 u / slope g 1 u) (𝓝[≠] 1) (𝓝 c) :=
      hsl_f.div hsl_g hL₂
    refine hq_tend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu1 : u - 1 ≠ 0 := sub_ne_zero.mpr hu
    simp only [slope_def_field, hf1, TauCeti.qTheta_one, g, sub_zero]
    exact div_div_div_cancel_right₀ hu1 _ _
  have hAnn_open (k : ℤ) : IsOpen {u : ℂ | ‖q‖ ^ (k + 1) < ‖u‖ ∧ ‖u‖ < ‖q‖ ^ (k - 1)} :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hAnn_mem (k : ℤ) :
      q ^ k ∈ {u : ℂ | ‖q‖ ^ (k + 1) < ‖u‖ ∧ ‖u‖ < ‖q‖ ^ (k - 1)} := by
    have hstrict := zpow_right_strictAnti₀ hq₀ hq₁
    refine ⟨?_, ?_⟩
    · simpa [norm_zpow] using hstrict (by omega : k < k + 1)
    · simpa [norm_zpow] using hstrict (by omega : k - 1 < k)
  have hAnn_sub (k : ℤ) :
      {u : ℂ | ‖q‖ ^ (k + 1) < ‖u‖ ∧ ‖u‖ < ‖q‖ ^ (k - 1)} ⊆ ({0}ᶜ : Set ℂ) := by
    intro u hu
    rw [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact norm_pos_iff.mp ((zpow_pos hq₀ _).trans hu.1)
  have hAnn_g_ne (k : ℤ) {u : ℂ}
      (hu : u ∈ {u : ℂ | ‖q‖ ^ (k + 1) < ‖u‖ ∧ ‖u‖ < ‖q‖ ^ (k - 1)} \ {q ^ k}) :
      g u ≠ 0 := by
    intro h0
    have hu0 : u ≠ 0 := hAnn_sub k hu.1
    obtain ⟨m, rfl⟩ := (TauCeti.qTheta_eq_zero_iff hq₁ hu0).mp h0
    have hstrict := zpow_right_strictAnti₀ hq₀ hq₁
    have hm1 : m < k + 1 := hstrict.lt_iff_gt.mp (by simpa [norm_zpow] using hu.1.1)
    have hm2 : k - 1 < m := hstrict.lt_iff_gt.mp (by simpa [norm_zpow] using hu.1.2)
    have hmk : m = k := by omega
    exact hu.2 (by simp [hmk])
  have hH_tendsto_one : Tendsto H (𝓝[≠] 1) (𝓝 c) := by
    refine hdiv_tendsto_one.congr' ?_
    have hmem0 : (1 : ℂ) ∈ {u : ℂ | ‖q‖ ^ ((0 : ℤ) + 1) < ‖u‖ ∧ ‖u‖ < ‖q‖ ^ ((0 : ℤ) - 1)} := by
      simpa using hAnn_mem 0
    have hA0 : {u : ℂ | ‖q‖ ^ ((0 : ℤ) + 1) < ‖u‖ ∧ ‖u‖ < ‖q‖ ^ ((0 : ℤ) - 1)} \ {(1 : ℂ)} ∈
        𝓝[≠] (1 : ℂ) := by
      rw [Set.sdiff_eq, Set.inter_comm]
      exact inter_mem_nhdsWithin _ ((hAnn_open 0).mem_nhds hmem0)
    filter_upwards [hA0] with u hu
    have hgu : g u ≠ 0 := hAnn_g_ne 0 (by simpa using hu)
    simp only [H, hgu, ↓reduceIte]
  have hH_diff : DifferentiableOn ℂ H {0}ᶜ := by
    intro u₀ hu₀
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hu₀
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases hgu₀ : g u₀ = 0
    · obtain ⟨k, rfl⟩ := (TauCeti.qTheta_eq_zero_iff hq₁ hu₀).mp hgu₀
      let A : Set ℂ := {u : ℂ | ‖q‖ ^ (k + 1) < ‖u‖ ∧ ‖u‖ < ‖q‖ ^ (k - 1)}
      have hA_diff : DifferentiableOn ℂ H (A \ {q ^ k}) := by
        intro u hu
        have hgu : g u ≠ 0 := hAnn_g_ne k hu
        have hfg : DifferentiableAt ℂ (fun v ↦ f v / g v) u :=
          (hf.differentiableAt (isOpen_compl_singleton.mem_nhds (hAnn_sub k hu.1))).div
            (hg_diff.differentiableAt (isOpen_compl_singleton.mem_nhds (hAnn_sub k hu.1))) hgu
        have hnhds : {v : ℂ | g v ≠ 0} ∈ 𝓝 u :=
          (hg_diff.continuousOn.continuousAt
            (isOpen_compl_singleton.mem_nhds (hAnn_sub k hu.1))).preimage_mem_nhds
            (isOpen_ne.mem_nhds hgu)
        refine (hfg.congr_of_eventuallyEq ?_).differentiableWithinAt
        filter_upwards [hnhds] with v hv
        have hv' : g v ≠ 0 := hv
        dsimp only [H]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hv'
      have hHq : H (q ^ k) = c := by
        have hgk : g (q ^ k) = 0 := TauCeti.qTheta_zpow_eq_zero hq₁ hq_ne k
        simp only [H, hgk, ↓reduceIte]
      have hmap : Tendsto (fun u : ℂ ↦ q ^ (-k) * u) (𝓝[≠] (q ^ k)) (𝓝[≠] 1) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hc : ContinuousAt (fun u : ℂ ↦ q ^ (-k) * u) (q ^ k) :=
            (continuous_const.mul continuous_id).continuousAt
          have hmul1 : q ^ (-k) * q ^ k = 1 := by
            rw [← zpow_add₀ hq_ne, neg_add_cancel, zpow_zero]
          rw [← hmul1]
          exact hc.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with u hu
          intro h1
          apply hu
          have hmul1 : q ^ k * (q ^ (-k) * u) = q ^ k * 1 := congrArg (q ^ k * ·) h1
          rw [← mul_assoc, ← zpow_add₀ hq_ne, add_neg_cancel, zpow_zero, one_mul,
            mul_one] at hmul1
          exact hmul1
      have hH_tend : Tendsto H (𝓝[≠] (q ^ k)) (𝓝 (H (q ^ k))) := by
        rw [hHq]
        refine (hH_tendsto_one.comp hmap).congr' ?_
        have hne0 : ∀ᶠ u in 𝓝[≠] (q ^ k), u ≠ 0 :=
          nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hu₀)
        filter_upwards [hne0] with u hu
        exact zpow_mul_apply_eq hq_ne hH_per (-k) hu
      have hH_cont : ContinuousAt H (q ^ k) :=
        continuousWithinAt_compl_self.mp hH_tend
      have hA_all := (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
        ((hAnn_open k).mem_nhds (hAnn_mem k))).mp ⟨hA_diff, hH_cont⟩
      exact hA_all.differentiableAt ((hAnn_open k).mem_nhds (hAnn_mem k))
    · have hfg : DifferentiableAt ℂ (fun v ↦ f v / g v) u₀ :=
        (hf.differentiableAt (isOpen_compl_singleton.mem_nhds hu₀)).div
          (hg_diff.differentiableAt (isOpen_compl_singleton.mem_nhds hu₀)) hgu₀
      have hnhds : {v : ℂ | g v ≠ 0} ∈ 𝓝 u₀ :=
        (hg_diff.continuousOn.continuousAt
          (isOpen_compl_singleton.mem_nhds hu₀)).preimage_mem_nhds (isOpen_ne.mem_nhds hgu₀)
      exact hfg.congr_of_eventuallyEq (by
        filter_upwards [hnhds] with v hv
        have hv' : g v ≠ 0 := hv
        dsimp only [H]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hv')
  refine ⟨c, fun u hu ↦ ?_⟩
  by_cases hgu : g u = 0
  · obtain ⟨k, rfl⟩ := (TauCeti.qTheta_eq_zero_iff hq₁ hu).mp hgu
    rw [hf_zpow k]
    change 0 = c * g (q ^ k)
    rw [hgu, mul_zero]
  · have hHu : H u = H 1 := const_of_mul_q_eq hq₀ hq₁ hH_diff hH_per hu one_ne_zero
    have hH1 : H 1 = c := by simp only [H, g, TauCeti.qTheta_one, ↓reduceIte]
    have hHu_eq : H u = f u / g u := ite_eq_right_iff.mpr fun h ↦ absurd h hgu
    rw [hH1, hHu_eq] at hHu
    exact (div_eq_iff hgu).mp hHu

/-! ### Sanity checks -/

section

open scoped Real

example :
    TauCeti.qTheta (Complex.exp (2 * π * Complex.I * (1 + Complex.I) ^ 2))
        (Complex.exp (2 * π * (1 + Complex.I) * 0)) =
      Complex.exp (π * Complex.I * (0 + ((1 + Complex.I) - (1 + Complex.I)⁻¹) /
            (2 * Complex.I)) ^ 2 +
          π * Complex.I * (((1 + Complex.I) ^ 2 + (1 + Complex.I)⁻¹ ^ 2) / 12)) *
        TauCeti.qTheta (Complex.exp (-2 * π * Complex.I * (1 + Complex.I)⁻¹ ^ 2))
          (Complex.exp (2 * π * (1 + Complex.I)⁻¹ * 0)) :=
  qTheta_modular_eq (by
    have him : ((1 + Complex.I) ^ 2).im = 2 := by
      simp [pow_two, mul_add, add_mul]; norm_num
    linarith) 0

example :
    ∃ c : ℂ, ∀ u : ℂ, u ≠ 0 →
      (3 * TauCeti.qTheta (1 / 2 : ℂ) u) = c * TauCeti.qTheta (1 / 2 : ℂ) u :=
  eq_const_mul_qTheta_of_quasiperiodic (q := (1 / 2 : ℂ)) (by norm_num) (by norm_num)
    ((differentiableOn_const 3).mul (TauCeti.differentiableOn_qTheta (by norm_num)))
    (by simp)
    (fun u hu ↦ by
      rw [TauCeti.qTheta_mul_left (by norm_num) (by norm_num) hu]
      field_simp [hu])

end

end PaperLib.Complex
