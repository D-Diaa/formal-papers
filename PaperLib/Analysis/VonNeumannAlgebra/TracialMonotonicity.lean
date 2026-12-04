module

public import PaperLib.Analysis.VonNeumannAlgebra.TracialSubadditivity

import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Spectral Tail Comparison and Tracial Power Monotonicity

This module proves spectral tail comparison and tracial power monotonicity for positive elements
`0 ≤ b ≤ a` in a concrete von Neumann algebra `M : VonNeumannAlgebra H`:

1. For all real numbers `lam < mu`, the spectral projections satisfy
   $e_{(\mu, \infty)}(b) \wedge e_{[0, \lambda]}(a) = 0$
   (`VonNeumannAlgebra.projMeet_spectralProjGt_spectralProjLe_eq_zero`), and for every tracial state
   `τ` on `M`, $\tau(e_{(\mu, \infty)}(b)) \le \tau(e_{(\lambda, \infty)}(a))$
   (`VonNeumannAlgebra.trace_spectralProjGt_le_of_le`).
2. Integrating convex power increments via the Borel functional calculus yields $\tau(b^n) \le
   \tau(a^n)$ for every `n : ℕ` (`VonNeumannAlgebra.trace_pow_le_of_le`, together with
   `VonNeumannAlgebra.re_trace_pow_le_of_le` and `VonNeumannAlgebra.im_trace_pow_eq_zero`), without
   requiring normality of `τ`.
3. On $H_2 = \mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`) and $M_2 = \top$, explicit positive
   non-commuting operators `0 ≤ b ≤ a` witness that operator-order power monotonicity fails already
   at `n = 2` (`¬ (b ^ 2 ≤ a ^ 2)`), whereas $\tau(b^2) \le \tau(a^2)$ holds for every tracial
   state `τ` on $M_2$.

## Main declarations

* `VonNeumannAlgebra.projMeet_spectralProjGt_spectralProjLe_eq_zero`: spectral tail-lower meet
  vanishing $e_{(\mu, \infty)}(b) \wedge e_{[0, \lambda]}(a) = 0$ for $0 \le b \le a$ and
  $\lambda < \mu$.
* `VonNeumannAlgebra.trace_spectralProjGt_le_of_le`: tracial spectral tail comparison
  $\tau(e_{(\mu, \infty)}(b)) \le \tau(e_{(\lambda, \infty)}(a))$ for $0 \le b \le a$ and
  $\lambda < \mu$.
* `VonNeumannAlgebra.im_trace_pow_eq_zero`, `VonNeumannAlgebra.trace_pow_le_of_le`,
  `VonNeumannAlgebra.re_trace_pow_le_of_le`: reality of positive power traces and tracial power
  monotonicity $\tau(b^n) \le \tau(a^n)$ for all $n \in \mathbb{N}$.
* `VonNeumannAlgebra.sqCounterexampleLowerMat`, `VonNeumannAlgebra.sqCounterexampleUpperMat`,
  `VonNeumannAlgebra.sqCounterexampleLower`, `VonNeumannAlgebra.sqCounterexampleUpper`,
  `VonNeumannAlgebra.sqCounterexample_nonneg_and_le`,
  `VonNeumannAlgebra.not_sq_le_sqCounterexample`,
  `VonNeumannAlgebra.trace_sq_le_sqCounterexample`,
  `VonNeumannAlgebra.exists_nonneg_le_not_sq_le_and_trace_sq_le`: explicit $2 \times 2$
  counterexample to operator-order square monotonicity on $\mathbb{C}^2$ satisfying tracial square
  monotonicity.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder Matrix MatrixOrder
open TauCeti

namespace VonNeumannAlgebra

/-! ### Section 1: Spectral Tail Comparison -/

section InnerHelpers
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma starProjection_congr {U V : Submodule ℂ H}
    [hU : U.HasOrthogonalProjection] [hV : V.HasOrthogonalProjection] (h : U = V) :
    U.starProjection = V.starProjection := by
  subst h; exact congrArg (@Submodule.starProjection ℂ H _ _ _ U) (Subsingleton.elim hU hV)

private lemma inner_le_inner_of_le {A B : H →L[ℂ] H} (hAB : A ≤ B) (ξ : H) :
    ⟪ξ, A ξ⟫_ℂ ≤ ⟪ξ, B ξ⟫_ℂ := by
  have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hAB)
  have h0 : (0 : ℂ) ≤ ⟪ξ, (B - A) ξ⟫_ℂ := hpos.inner_nonneg_right ξ
  rwa [sub_apply, inner_sub_right, sub_nonneg] at h0

end InnerHelpers

section SpectralTailComparison
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

private lemma apply_eq_self_of_mem_closure_range {p : M} (hp : IsStarProjection p) {ξ : H}
    (hξ : ξ ∈ (p : H →L[ℂ] H).range.topologicalClosure) : (p : H →L[ℂ] H) ξ = ξ := by
  have hp_idem : IsIdempotentElem (p : H →L[ℂ] H) := congrArg Subtype.val hp.isIdempotentElem
  rw [(ContinuousLinearMap.IsIdempotentElem.isClosed_range
    hp_idem).submodule_topologicalClosure_eq] at hξ
  rcases hξ with ⟨u, rfl⟩
  exact congrFun (congrArg DFunLike.coe hp_idem.eq) u

private lemma inner_proj_mul_proj_eq {p x : M} (hp : IsStarProjection p) {ξ : H}
    (hξ : (p : H →L[ℂ] H) ξ = ξ) :
    ⟪ξ, ((p * x * p : M) : H →L[ℂ] H) ξ⟫_ℂ = ⟪ξ, (x : H →L[ℂ] H) ξ⟫_ℂ := by
  have hp_adj : (p : H →L[ℂ] H).adjoint = (p : H →L[ℂ] H) := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact congrArg Subtype.val hp.isSelfAdjoint.star_eq
  change ⟪ξ, (p : H →L[ℂ] H) ((x : H →L[ℂ] H) ((p : H →L[ℂ] H) ξ))⟫_ℂ = _
  rw [← ContinuousLinearMap.adjoint_inner_left, hp_adj, hξ]

/-- For positive elements $0 \le b \le a$ in a concrete von Neumann algebra $M$ and real thresholds
$\lambda < \mu$, the spectral projections satisfy
$e_{(\mu, \infty)}(b) \wedge e_{[0, \lambda]}(a) = 0$. -/
theorem projMeet_spectralProjGt_spectralProjLe_eq_zero {a b : M} (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hba : b ≤ a) {lam mu : ℝ} (h : lam < mu) :
    projMeet (spectralProjGt b hb mu) (spectralProjLe a ha lam) = 0 := by
  let p := spectralProjGt b hb mu
  let q := spectralProjLe a ha lam
  have hp : IsStarProjection p := isStarProjection_spectralProjGt b hb mu
  have hq : IsStarProjection q := isStarProjection_spectralProjLe a ha lam
  let U := (p : H →L[ℂ] H).range.topologicalClosure
  let V := (q : H →L[ℂ] H).range.topologicalClosure
  let _ := hasOrthogonalProjection_inf U V
  have hbot : U ⊓ V = ⊥ := by
    rw [eq_bot_iff]
    intro ξ hξ
    rw [Submodule.mem_bot]
    have hpξ : (p : H →L[ℂ] H) ξ = ξ := apply_eq_self_of_mem_closure_range hp hξ.1
    have hqξ : (q : H →L[ℂ] H) ξ = ξ := apply_eq_self_of_mem_closure_range hq hξ.2
    have hlow : (mu : ℂ) * ⟪ξ, ξ⟫_ℂ ≤ ⟪ξ, (b : H →L[ℂ] H) ξ⟫_ℂ := by
      have h1 := inner_le_inner_of_le (Subtype.coe_le_coe.mpr (le_spectralProjGt_mul b hb mu)) ξ
      rwa [inner_proj_mul_proj_eq hp hpξ, show (((mu : ℂ) • p : M) : H →L[ℂ] H) ξ =
        (mu : ℂ) • (p : H →L[ℂ] H) ξ from rfl, hpξ, inner_smul_right] at h1
    have hmid : ⟪ξ, (b : H →L[ℂ] H) ξ⟫_ℂ ≤ ⟪ξ, (a : H →L[ℂ] H) ξ⟫_ℂ :=
      inner_le_inner_of_le (Subtype.coe_le_coe.mpr hba) ξ
    have hhigh : ⟪ξ, (a : H →L[ℂ] H) ξ⟫_ℂ ≤ (lam : ℂ) * ⟪ξ, ξ⟫_ℂ := by
      have h3 := inner_le_inner_of_le (Subtype.coe_le_coe.mpr (spectralProjLe_mul_le a ha lam)) ξ
      rwa [inner_proj_mul_proj_eq hq hqξ, show (((lam : ℂ) • q : M) : H →L[ℂ] H) ξ =
        (lam : ℂ) • (q : H →L[ℂ] H) ξ from rfl, hqξ, inner_smul_right] at h3
    have hineq : (mu : ℂ) * ⟪ξ, ξ⟫_ℂ ≤ (lam : ℂ) * ⟪ξ, ξ⟫_ℂ := hlow.trans (hmid.trans hhigh)
    rw [inner_self_eq_norm_sq_to_K] at hineq
    have hre : mu * ‖ξ‖ ^ 2 ≤ lam * ‖ξ‖ ^ 2 := by
      have hcast : (((mu * ‖ξ‖ ^ 2 : ℝ) : ℂ) ≤ ((lam * ‖ξ‖ ^ 2 : ℝ) : ℂ)) := by
        simpa [Complex.ofReal_mul, Complex.ofReal_pow] using hineq
      exact (Complex.le_def.mp hcast).1
    have hsq_nonneg : 0 ≤ ‖ξ‖ ^ 2 := sq_nonneg ‖ξ‖
    have hsq_zero : ‖ξ‖ ^ 2 = 0 := le_antisymm (by nlinarith) hsq_nonneg
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
  apply Subtype.ext
  change ((projMeet p q : M) : H →L[ℂ] H) = 0
  rw [projMeet_def, starProjection_congr hbot, Submodule.starProjection_bot]

/-- Under a tracial state $\tau$ on $M$, if $0 \le b \le a$ and $\lambda < \mu$, then
$\tau(e_{(\mu, \infty)}(b)) \le \tau(e_{(\lambda, \infty)}(a))$. -/
theorem trace_spectralProjGt_le_of_le {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) {a b : M}
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hba : b ≤ a) {lam mu : ℝ} (h : lam < mu) :
    τ (spectralProjGt b hb mu) ≤ τ (spectralProjGt a ha lam) := by
  let p := spectralProjGt b hb mu
  let q := spectralProjLe a ha lam
  have hmod := trace_projJoin_add_projMeet hτ (isStarProjection_spectralProjGt b hb mu)
    (isStarProjection_spectralProjLe a ha lam)
  rw [projMeet_spectralProjGt_spectralProjLe_eq_zero hb ha hba h, map_zero, add_zero] at hmod
  have hjoin_le : projJoin p q ≤ 1 :=
    sub_nonneg.mp (isStarProjection_projJoin p q).one_sub.nonneg
  have h1_decomp : τ 1 = τ (spectralProjGt a ha lam) + τ q := by
    rw [← map_add, spectralProjGt_def, sub_add_cancel]
  have hsum_le : τ p + τ q ≤ τ (spectralProjGt a ha lam) + τ q := by
    rw [← hmod, ← h1_decomp]
    exact τ.monotone hjoin_le
  simpa using add_le_add_right hsum_le (-τ q)

end SpectralTailComparison

/-! ### Section 2: Convex Step Approximation and Tracial Power Monotonicity -/

section PowerMonotonicity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma pow_add_sub_pow_mono {u v δ : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hδ : 0 ≤ δ) :
    ∀ n : ℕ, (u + δ) ^ n - u ^ n ≤ (v + δ) ^ n - v ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := pow_add_sub_pow_mono hu huv hδ n
    have hdiff_nn : 0 ≤ (u + δ) ^ n - u ^ n :=
      sub_nonneg.mpr (pow_le_pow_left₀ hu (by linarith) n)
    have hterm1 : u * ((u + δ) ^ n - u ^ n) ≤ v * ((v + δ) ^ n - v ^ n) :=
      mul_le_mul huv ih hdiff_nn (hu.trans huv)
    have hterm2 : δ * (u + δ) ^ n ≤ δ * (v + δ) ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) n) hδ
    calc (u + δ) ^ (n + 1) - u ^ (n + 1)
        = u * ((u + δ) ^ n - u ^ n) + δ * (u + δ) ^ n := by ring
      _ ≤ v * ((v + δ) ^ n - v ^ n) + δ * (v + δ) ^ n := add_le_add hterm1 hterm2
      _ = (v + δ) ^ (n + 1) - v ^ (n + 1) := by ring

private lemma pow_add_sub_pow_le {u δ R : ℝ} (hu : 0 ≤ u) (hδ : 0 ≤ δ) (huR : u + δ ≤ R) :
    ∀ d : ℕ, (u + δ) ^ (d + 1) - u ^ (d + 1) ≤ (d + 1 : ℝ) * R ^ d * δ
  | 0 => by simp
  | d + 1 => by
    have ih := pow_add_sub_pow_le hu hδ huR d
    have hR : 0 ≤ R := by linarith
    have hdiff_nn : 0 ≤ (u + δ) ^ (d + 1) - u ^ (d + 1) :=
      sub_nonneg.mpr (pow_le_pow_left₀ hu (by linarith) (d + 1))
    have hterm1 : u * ((u + δ) ^ (d + 1) - u ^ (d + 1)) ≤ R * ((d + 1 : ℝ) * R ^ d * δ) :=
      mul_le_mul (by linarith) ih hdiff_nn hR
    have hterm2 : δ * (u + δ) ^ (d + 1) ≤ δ * R ^ (d + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) huR (d + 1)) hδ
    calc (u + δ) ^ (d + 2) - u ^ (d + 2)
        = u * ((u + δ) ^ (d + 1) - u ^ (d + 1)) + δ * (u + δ) ^ (d + 1) := by ring
      _ ≤ R * ((d + 1 : ℝ) * R ^ d * δ) + δ * R ^ (d + 1) := add_le_add hterm1 hterm2
      _ = ((d + 1 : ℕ) + 1 : ℝ) * R ^ (d + 1) * δ := by push_cast; ring

private lemma pow_le_step_upper {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    ∀ (M : ℕ), 1 ≤ M → ∀ {s : ℝ}, 0 ≤ s → s ≤ (M : ℝ) * δ →
      s ^ n ≤ (((1 : ℕ) : ℝ) * δ) ^ n + ∑ k ∈ Finset.Ico 1 M,
        (((((k + 1 : ℕ) : ℝ) * δ) ^ n - ((k : ℝ) * δ) ^ n) *
          if (k : ℝ) * δ < s then 1 else 0)
  | 0, hM, _, _, _ => absurd hM (by omega)
  | 1, _, s, hs0, hs1 => by
    simpa using pow_le_pow_left₀ hs0 hs1 n
  | M + 2, _, s, hs0, hsM => by
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ M + 1)]
    by_cases hlt : ((M + 1 : ℕ) : ℝ) * δ < s
    · have hall : ∀ k ∈ Finset.Ico 1 (M + 1), (k : ℝ) * δ < s := fun k hk ↦ by
        have hk_le : (k : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).2.le
        exact (mul_le_mul_of_nonneg_right hk_le hδ).trans_lt hlt
      have hsum : ∑ k ∈ Finset.Ico 1 (M + 1),
          (((((k + 1 : ℕ) : ℝ) * δ) ^ n - ((k : ℝ) * δ) ^ n) *
            if (k : ℝ) * δ < s then 1 else 0) =
          (((M + 1 : ℕ) : ℝ) * δ) ^ n - (((1 : ℕ) : ℝ) * δ) ^ n := by
        calc ∑ k ∈ Finset.Ico 1 (M + 1), _
            = ∑ k ∈ Finset.Ico 1 (M + 1),
                ((((k + 1 : ℕ) : ℝ) * δ) ^ n - ((k : ℝ) * δ) ^ n) :=
              Finset.sum_congr rfl fun k hk ↦ by rw [ite_eq_left (hall k hk), mul_one]
          _ = (((M + 1 : ℕ) : ℝ) * δ) ^ n - (((1 : ℕ) : ℝ) * δ) ^ n :=
              Finset.sum_Ico_sub (fun k : ℕ ↦ ((k : ℝ) * δ) ^ n) (by omega : 1 ≤ M + 1)
      rw [ite_eq_left hlt, mul_one, hsum]
      have hrhs : (((1 : ℕ) : ℝ) * δ) ^ n +
          ((((M + 1 : ℕ) : ℝ) * δ) ^ n - (((1 : ℕ) : ℝ) * δ) ^ n) +
          ((((M + 1 + 1 : ℕ) : ℝ) * δ) ^ n - (((M + 1 : ℕ) : ℝ) * δ) ^ n) =
          (((M + 2 : ℕ) : ℝ) * δ) ^ n := by push_cast; ring
      rw [← add_assoc, hrhs]
      exact pow_le_pow_left₀ hs0 hsM n
    · rw [ite_eq_right hlt, mul_zero, add_zero]
      exact pow_le_step_upper hδ n (M + 1) (by omega) hs0 (le_of_not_gt hlt)

private lemma step_lower_le_pow {δ : ℝ} (hδ : 0 ≤ δ) (d : ℕ) :
    ∀ (M : ℕ) {s : ℝ}, 0 ≤ s →
      ∑ m ∈ Finset.range M,
        (((((m + 1 : ℕ) : ℝ) * δ) ^ (d + 1) - ((m : ℝ) * δ) ^ (d + 1)) *
          if ((m + 1 : ℕ) : ℝ) * δ < s then 1 else 0) ≤ s ^ (d + 1)
  | 0, s, hs0 => by simpa using pow_nonneg hs0 (d + 1)
  | M + 1, s, hs0 => by
    rw [Finset.sum_range_succ]
    by_cases hlt : ((M + 1 : ℕ) : ℝ) * δ < s
    · have hall : ∀ m ∈ Finset.range M, ((m + 1 : ℕ) : ℝ) * δ < s := fun m hm ↦ by
        have hm_nat : m + 1 ≤ M + 1 := by
          have := Finset.mem_range.mp hm
          omega
        have hm_le : ((m + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast hm_nat
        exact (mul_le_mul_of_nonneg_right hm_le hδ).trans_lt hlt
      have hsum : ∑ m ∈ Finset.range M,
          (((((m + 1 : ℕ) : ℝ) * δ) ^ (d + 1) - ((m : ℝ) * δ) ^ (d + 1)) *
            if ((m + 1 : ℕ) : ℝ) * δ < s then 1 else 0) =
          (((M : ℕ) : ℝ) * δ) ^ (d + 1) - (((0 : ℕ) : ℝ) * δ) ^ (d + 1) := by
        calc ∑ m ∈ Finset.range M, _
            = ∑ m ∈ Finset.range M,
                ((((m + 1 : ℕ) : ℝ) * δ) ^ (d + 1) - ((m : ℝ) * δ) ^ (d + 1)) :=
              Finset.sum_congr rfl fun m hm ↦ by rw [ite_eq_left (hall m hm), mul_one]
          _ = (((M : ℕ) : ℝ) * δ) ^ (d + 1) - (((0 : ℕ) : ℝ) * δ) ^ (d + 1) :=
              Finset.sum_range_sub (fun m : ℕ ↦ ((m : ℝ) * δ) ^ (d + 1)) M
      rw [ite_eq_left hlt, mul_one, hsum]
      have hrhs : (((M : ℕ) : ℝ) * δ) ^ (d + 1) - (((0 : ℕ) : ℝ) * δ) ^ (d + 1) +
          ((((M + 1 : ℕ) : ℝ) * δ) ^ (d + 1) - ((M : ℝ) * δ) ^ (d + 1)) =
          (((M + 1 : ℕ) : ℝ) * δ) ^ (d + 1) := by simp [zero_pow (Nat.succ_ne_zero d)]
      rw [hrhs]
      exact pow_le_pow_left₀ (by positivity) hlt.le (d + 1)
    · rw [ite_eq_right hlt, mul_zero, add_zero]
      exact step_lower_le_pow hδ d M hs0

private lemma borelCalculus_nonneg_of_real_nonneg (a : H →L[ℂ] H) [IsStarNormal a]
    {f : BoundedBorelFunction (spectrum ℂ a)}
    (hf : ∀ z : spectrum ℂ a, ∃ r : ℝ, 0 ≤ r ∧ f z = (r : ℂ)) :
    0 ≤ a.borelCalculus f := by
  have hg_meas : Measurable (fun z : spectrum ℂ a ↦ (Real.sqrt ((f z).re) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp (Complex.continuous_re.measurable.comp f.measurable))
  have hg_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : spectrum ℂ a, ‖(Real.sqrt ((f z).re) : ℂ)‖ ≤ C := by
    obtain ⟨C, _, hC⟩ := f.exists_bound
    refine ⟨Real.sqrt C, Real.sqrt_nonneg C, fun z ↦ ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((Complex.re_le_norm (f z)).trans (hC z))
  let g : BoundedBorelFunction (spectrum ℂ a) := BoundedBorelFunction.ofFunction _ hg_meas hg_bdd
  have hfg : f = star g * g := by
    apply BoundedBorelFunction.ext; intro z
    obtain ⟨r, hr, hfz⟩ := hf z
    rw [BoundedBorelFunction.mul_apply, BoundedBorelFunction.star_apply,
      BoundedBorelFunction.ofFunction_apply, hfz, Complex.ofReal_re, RCLike.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hr]
  rw [hfg, map_mul, map_star]
  exact star_mul_self_nonneg _

private lemma boundedBorel_sum_apply {X : Type*} [MeasurableSpace X] {ι : Type*} (s : Finset ι)
    (f : ι → BoundedBorelFunction X) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma boundedBorel_pow_apply {X : Type*} [MeasurableSpace X]
    (f : BoundedBorelFunction X) : ∀ (n : ℕ) (x : X), (f ^ n) x = (f x) ^ n
  | 0, _ => rfl
  | n + 1, x => by
    rw [pow_succ, pow_succ, BoundedBorelFunction.mul_apply, boundedBorel_pow_apply f n x]

variable {M : VonNeumannAlgebra H}

private lemma pow_nonneg_of_nonneg {x : M} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ x ^ n := by
  let s : M := CFC.sqrt x
  have hs_sa : IsSelfAdjoint s := (CFC.sqrt_nonneg x).isSelfAdjoint
  have hs_mul : s * s = x := CFC.sqrt_mul_sqrt_self x hx
  have hpow : x ^ n = star (s ^ n) * s ^ n := by
    rw [← hs_mul, (Commute.refl s).mul_pow, (hs_sa.pow n).star_eq]
  rw [hpow]
  exact star_mul_self_nonneg (s ^ n)

/-- Under any positive linear functional $\tau : M \to \mathbb{C}$, every natural power of a
positive element $x \ge 0$ in $M$ has real value $\mathrm{Im}\,\tau(x^n) = 0$. -/
theorem im_trace_pow_eq_zero (τ : M →ₚ[ℂ] ℂ) {x : M} (hx : 0 ≤ x) (n : ℕ) :
    (τ (x ^ n)).im = 0 :=
  ((Complex.le_def.mp (map_nonneg τ (pow_nonneg_of_nonneg hx n))).2).symm

private lemma spectral_pow_le_step {x : M} (hx : 0 ≤ x) {R : ℝ} (hR : 0 < R)
    (hxR : ‖x‖ ≤ R) (d K : ℕ) :
    let δ : ℝ := R / (K + 2 : ℕ)
    let t : ℕ → ℝ := fun j ↦ (j : ℝ) * δ
    let w : ℕ → ℝ := fun j ↦ (t (j + 1)) ^ (d + 1) - (t j) ^ (d + 1)
    x ^ (d + 1) ≤ (((t 1) ^ (d + 1) : ℝ) : ℂ) • (1 : M) +
      ∑ k ∈ Finset.Ico 1 (K + 2), ((w k : ℝ) : ℂ) • spectralProjGt x hx (t k) := by
  intro δ t w
  let a : H →L[ℂ] H := x
  have ha : 0 ≤ a := Subtype.coe_le_coe.mpr hx
  let _ : IsStarNormal a := ha.isSelfAdjoint.isStarNormal
  have hsr : SpectrumRestricts a Complex.reCLM := ha.isSelfAdjoint.spectrumRestricts
  have hreal : ∀ z : spectrum ℂ a, ((z : ℂ).re : ℂ) = (z : ℂ) := fun z ↦ hsr.rightInvOn z.2
  have hz_bounds : ∀ z : spectrum ℂ a, 0 ≤ (z : ℂ).re ∧ (z : ℂ).re ≤ R := fun z ↦ by
    rcases (hsr.algebraMap_image.symm ▸ z.2 : (z : ℂ) ∈ algebraMap ℝ ℂ '' spectrum ℝ a) with
      ⟨r, hr, hrz⟩
    have hre : (z : ℂ).re = r := by rw [← hrz]; simp
    refine ⟨hre ▸ spectrum_nonneg_of_nonneg ha hr, ?_⟩
    by_cases hH : Nontrivial H
    · exact (Complex.re_le_norm (z : ℂ)).trans ((spectrum.norm_le_norm_of_mem z.2).trans hxR)
    · have _ : Subsingleton H := not_nontrivial_iff_subsingleton.mp hH
      exact False.elim (z.2 (isUnit_of_subsingleton _))
  have hδ_nn : 0 ≤ δ := div_nonneg hR.le (Nat.cast_nonneg _)
  have htR : ((K + 2 : ℕ) : ℝ) * δ = R := mul_div_cancel₀ R (by positivity)
  let indGt : ℝ → BoundedBorelFunction (spectrum ℂ a) := fun r ↦
    BoundedBorelFunction.indicator (spectralSetLe a r)ᶜ (measurableSet_spectralSetLe a r).compl 1
  have hbc_gt : ∀ r : ℝ, a.borelCalculus (indGt r) = (spectralProjGt x hx r : H →L[ℂ] H) :=
    fun r ↦ by
      rw [a.borelCalculus_indicator (measurableSet_spectralSetLe a r).compl,
        a.spectralPVM.proj_compl _ (measurableSet_spectralSetLe a r),
        spectralProjGt_def, AddSubgroupClass.coe_sub, OneMemClass.coe_one, spectralProjLe_def]
      rfl
  have hind_val : ∀ (r : ℝ) (z : spectrum ℂ a),
      indGt r z = ((if r < (z : ℂ).re then (1 : ℝ) else 0 : ℝ) : ℂ) := fun r z ↦ by
    have hmem : z ∈ (spectralSetLe a r)ᶜ ↔ r < (z : ℂ).re :=
      ⟨fun h ↦ lt_of_not_ge fun hle ↦ h ⟨(hz_bounds z).1, hle⟩,
        fun h hmem ↦ not_lt_of_ge hmem.2 h⟩
    by_cases h : r < (z : ℂ).re
    · simp [indGt, Set.indicator_of_mem (hmem.mpr h), h]
    · simp [indGt, Set.indicator_of_notMem (mt hmem.mp h), h]
  let idSym := BoundedBorelFunction.ofContinuousMap ((ContinuousMap.id ℂ).restrict (spectrum ℂ a))
  have hidSym : ∀ z : spectrum ℂ a, idSym z = (z : ℂ) := fun z ↦ by simp [idSym]
  have hcoe_sum : ∀ (s : Finset ℕ) (g : ℕ → M),
      ((∑ i ∈ s, g i : M) : H →L[ℂ] H) = ∑ i ∈ s, (g i : H →L[ℂ] H) := fun s g ↦
    map_sum M.toStarSubalgebra.subtype g s
  apply Subtype.coe_le_coe.mp; apply sub_nonneg.mp
  let fUp : BoundedBorelFunction (spectrum ℂ a) :=
    (((t 1) ^ (d + 1) : ℝ) : ℂ) • 1 +
      (∑ k ∈ Finset.Ico 1 (K + 2), ((w k : ℝ) : ℂ) • indGt (t k)) - idSym ^ (d + 1)
  have hpos := borelCalculus_nonneg_of_real_nonneg a (f := fUp) fun z ↦ by
    obtain ⟨hz0, hzR⟩ := hz_bounds z
    refine ⟨(t 1) ^ (d + 1) + (∑ k ∈ Finset.Ico 1 (K + 2),
        w k * if t k < (z : ℂ).re then 1 else 0) - (z : ℂ).re ^ (d + 1),
      sub_nonneg.mpr (pow_le_step_upper hδ_nn (d + 1) (K + 2) (by omega) hz0 (htR.symm ▸ hzR)),
      ?_⟩
    rw [BoundedBorelFunction.sub_apply, BoundedBorelFunction.add_apply,
      BoundedBorelFunction.smul_apply, BoundedBorelFunction.one_apply,
      boundedBorel_pow_apply, boundedBorel_sum_apply, hidSym, ← hreal z]
    simp only [hind_val, BoundedBorelFunction.smul_apply, mul_one]
    push_cast; rfl
  rw [map_sub, map_add, map_smul, map_one, map_sum, map_pow, a.borelCalculus_restrict_id] at hpos
  change 0 ≤ (((((t 1) ^ (d + 1) : ℝ) : ℂ) • (1 : M) +
    ∑ k ∈ Finset.Ico 1 (K + 2), ((w k : ℝ) : ℂ) • spectralProjGt x hx (t k) : M) :
    H →L[ℂ] H) - (a ^ (d + 1))
  rw [AddMemClass.coe_add, hcoe_sum]
  simpa only [map_smul, hbc_gt, SetLike.val_smul, OneMemClass.coe_one] using hpos

private lemma step_le_spectral_pow {x : M} (hx : 0 ≤ x) {δ : ℝ} (hδ : 0 ≤ δ) (d K : ℕ) :
    let t : ℕ → ℝ := fun j ↦ (j : ℝ) * δ
    let w : ℕ → ℝ := fun j ↦ (t (j + 1)) ^ (d + 1) - (t j) ^ (d + 1)
    ∑ m ∈ Finset.range K, ((w m : ℝ) : ℂ) • spectralProjGt x hx (t (m + 1)) ≤ x ^ (d + 1) := by
  intro t w
  let a : H →L[ℂ] H := x
  have ha : 0 ≤ a := Subtype.coe_le_coe.mpr hx
  let _ : IsStarNormal a := ha.isSelfAdjoint.isStarNormal
  have hsr : SpectrumRestricts a Complex.reCLM := ha.isSelfAdjoint.spectrumRestricts
  have hreal : ∀ z : spectrum ℂ a, ((z : ℂ).re : ℂ) = (z : ℂ) := fun z ↦ hsr.rightInvOn z.2
  have hz0 : ∀ z : spectrum ℂ a, 0 ≤ (z : ℂ).re := fun z ↦ by
    rcases (hsr.algebraMap_image.symm ▸ z.2 : (z : ℂ) ∈ algebraMap ℝ ℂ '' spectrum ℝ a) with
      ⟨r, hr, hrz⟩
    exact (by rw [← hrz]; simp : (z : ℂ).re = r) ▸ spectrum_nonneg_of_nonneg ha hr
  let indGt : ℝ → BoundedBorelFunction (spectrum ℂ a) := fun r ↦
    BoundedBorelFunction.indicator (spectralSetLe a r)ᶜ (measurableSet_spectralSetLe a r).compl 1
  have hbc_gt : ∀ r : ℝ, a.borelCalculus (indGt r) = (spectralProjGt x hx r : H →L[ℂ] H) :=
    fun r ↦ by
      rw [a.borelCalculus_indicator (measurableSet_spectralSetLe a r).compl,
        a.spectralPVM.proj_compl _ (measurableSet_spectralSetLe a r),
        spectralProjGt_def, AddSubgroupClass.coe_sub, OneMemClass.coe_one, spectralProjLe_def]
      rfl
  have hind_val : ∀ (r : ℝ) (z : spectrum ℂ a),
      indGt r z = ((if r < (z : ℂ).re then (1 : ℝ) else 0 : ℝ) : ℂ) := fun r z ↦ by
    have hmem : z ∈ (spectralSetLe a r)ᶜ ↔ r < (z : ℂ).re :=
      ⟨fun h ↦ lt_of_not_ge fun hle ↦ h ⟨hz0 z, hle⟩,
        fun h hmem ↦ not_lt_of_ge hmem.2 h⟩
    by_cases h : r < (z : ℂ).re
    · simp [indGt, Set.indicator_of_mem (hmem.mpr h), h]
    · simp [indGt, Set.indicator_of_notMem (mt hmem.mp h), h]
  let idSym := BoundedBorelFunction.ofContinuousMap ((ContinuousMap.id ℂ).restrict (spectrum ℂ a))
  have hidSym : ∀ z : spectrum ℂ a, idSym z = (z : ℂ) := fun z ↦ by simp [idSym]
  have hcoe_sum : ∀ (s : Finset ℕ) (g : ℕ → M),
      ((∑ i ∈ s, g i : M) : H →L[ℂ] H) = ∑ i ∈ s, (g i : H →L[ℂ] H) := fun s g ↦
    map_sum M.toStarSubalgebra.subtype g s
  apply Subtype.coe_le_coe.mp; apply sub_nonneg.mp
  let fLow : BoundedBorelFunction (spectrum ℂ a) :=
    idSym ^ (d + 1) - ∑ m ∈ Finset.range K, ((w m : ℝ) : ℂ) • indGt (t (m + 1))
  have hpos := borelCalculus_nonneg_of_real_nonneg a (f := fLow) fun z ↦ by
    refine ⟨(z : ℂ).re ^ (d + 1) - ∑ m ∈ Finset.range K,
        w m * if t (m + 1) < (z : ℂ).re then 1 else 0,
      sub_nonneg.mpr (step_lower_le_pow hδ d K (hz0 z)), ?_⟩
    rw [BoundedBorelFunction.sub_apply, boundedBorel_pow_apply, boundedBorel_sum_apply,
      hidSym, ← hreal z]
    simp only [hind_val, BoundedBorelFunction.smul_apply]
    push_cast; rfl
  rw [map_sub, map_pow, map_sum, a.borelCalculus_restrict_id] at hpos
  change 0 ≤ (a ^ (d + 1)) - ((∑ m ∈ Finset.range K,
    ((w m : ℝ) : ℂ) • spectralProjGt x hx (t (m + 1)) : M) : H →L[ℂ] H)
  rw [hcoe_sum]
  simpa only [map_smul, hbc_gt, SetLike.val_smul] using hpos

private lemma re_map_real_smul (τ : M →ₚ[ℂ] ℂ) (r : ℝ) (y : M) :
    (τ ((r : ℂ) • y)).re = r * (τ y).re := by
  rw [map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]

private lemma re_map_sum_real_smul {ι : Type*} (τ : M →ₚ[ℂ] ℂ) (s : Finset ι) (r : ι → ℝ)
    (y : ι → M) :
    (τ (∑ i ∈ s, (r i : ℂ) • y i)).re = ∑ i ∈ s, r i * (τ (y i)).re := by
  rw [map_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ re_map_real_smul τ (r i) (y i)

private lemma sum_ico_one_succ_two (F : ℕ → ℝ) :
    ∀ K : ℕ, ∑ k ∈ Finset.Ico 1 (K + 2), F k = F 1 + ∑ m ∈ Finset.range K, F (m + 2)
  | 0 => by simp
  | K + 1 => by
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ K + 2), sum_ico_one_succ_two F K,
      Finset.sum_range_succ, add_assoc]

private lemma telescope_shifted_diff (f : ℕ → ℝ) (hf0 : f 0 = 0) :
    ∀ K : ℕ, f 2 + ∑ m ∈ Finset.range K, ((f (m + 3) - f (m + 2)) - (f (m + 1) - f m)) =
      f (K + 2) - f K
  | 0 => by simp [hf0]
  | K + 1 => by
    rw [Finset.sum_range_succ, ← add_assoc, telescope_shifted_diff f hf0 K]
    ring

/-- **Tracial power monotonicity:** under a tracial state $\tau$ on $M$, if $0 \le b \le a$ in $M$,
then $\tau(b^n) \le \tau(a^n)$ for every $n \in \mathbb{N}$. -/
theorem trace_pow_le_of_le {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) {a b : M} (hb : 0 ≤ b)
    (ha : 0 ≤ a) (hba : b ≤ a) : ∀ n : ℕ, τ (b ^ n) ≤ τ (a ^ n)
  | 0 => by simp
  | d + 1 => by
    rw [Complex.le_def]
    refine ⟨?_, (im_trace_pow_eq_zero τ hb (d + 1)).trans (im_trace_pow_eq_zero τ ha (d + 1)).symm⟩
    let R : ℝ := max 1 (max ‖a‖ ‖b‖)
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have haR : ‖a‖ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
    have hbR : ‖b‖ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
    have hstep : ∀ K : ℕ, (τ (b ^ (d + 1))).re ≤
        (τ (a ^ (d + 1))).re + 2 * (d + 1 : ℝ) * R ^ (d + 1) / (K + 2 : ℕ) := fun K ↦ by
      let δ : ℝ := R / (K + 2 : ℕ)
      have hδ_pos : 0 < δ := div_pos hR_pos (by positivity)
      let t : ℕ → ℝ := fun j ↦ (j : ℝ) * δ
      let w : ℕ → ℝ := fun j ↦ (t (j + 1)) ^ (d + 1) - (t j) ^ (d + 1)
      have ht_nn : ∀ j : ℕ, 0 ≤ t j := fun j ↦ mul_nonneg (Nat.cast_nonneg j) hδ_pos.le
      have ht_mono : ∀ j : ℕ, t j ≤ t (j + 1) := fun j ↦
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hδ_pos.le
      have hw_nn : ∀ j : ℕ, 0 ≤ w j := fun j ↦
        sub_nonneg.mpr (pow_le_pow_left₀ (ht_nn j) (ht_mono j) (d + 1))
      have hw_mono2 : ∀ m : ℕ, w m ≤ w (m + 2) := fun m ↦ by
        have ht_succ : ∀ j : ℕ, t (j + 1) = t j + δ := fun j ↦ by dsimp [t]; push_cast; ring
        have hstep_w : ∀ j : ℕ, w j ≤ w (j + 1) := fun j ↦ by
          have hlhs : w j = (t j + δ) ^ (d + 1) - (t j) ^ (d + 1) := by dsimp [w]; rw [ht_succ j]
          have hrhs : w (j + 1) = (t (j + 1) + δ) ^ (d + 1) - (t (j + 1)) ^ (d + 1) := by
            dsimp [w]; rw [ht_succ (j + 1)]
          rw [hlhs, hrhs]
          exact pow_add_sub_pow_mono (ht_nn j) (ht_mono j) hδ_pos.le (d + 1)
        exact (hstep_w m).trans (hstep_w (m + 1))
      have hproj_re_le_one : ∀ {p : M}, IsStarProjection p → (τ p).re ≤ 1 := fun {p} hp ↦ by
        have hle1 : τ p ≤ τ 1 := OrderHomClass.mono τ (sub_nonneg.mp hp.one_sub.nonneg)
        rw [hτ.map_one] at hle1
        simpa using (Complex.le_def.mp hle1).1
      have hb_up := spectral_pow_le_step hb hR_pos hbR d K
      have ha_low := step_le_spectral_pow ha hδ_pos.le d K
      have hre_b : (τ (b ^ (d + 1))).re ≤ (t 1) ^ (d + 1) +
          ∑ k ∈ Finset.Ico 1 (K + 2), w k * (τ (spectralProjGt b hb (t k))).re := by
        have hmono := (Complex.le_def.mp (OrderHomClass.mono τ hb_up)).1
        rwa [map_add, Complex.add_re, re_map_real_smul, hτ.map_one, Complex.one_re, mul_one,
          re_map_sum_real_smul] at hmono
      have hre_a : ∑ m ∈ Finset.range K, w m * (τ (spectralProjGt a ha (t (m + 1)))).re ≤
          (τ (a ^ (d + 1))).re := by
        have hmono := (Complex.le_def.mp (OrderHomClass.mono τ ha_low)).1
        rwa [re_map_sum_real_smul] at hmono
      rw [sum_ico_one_succ_two
        (fun k ↦ w k * (τ (spectralProjGt b hb (t k))).re) K] at hre_b
      have hterm1_le : (t 1) ^ (d + 1) + w 1 * (τ (spectralProjGt b hb (t 1))).re ≤
          (t 2) ^ (d + 1) := by
        have hp1 := hproj_re_le_one (isStarProjection_spectralProjGt b hb (t 1))
        have hm1 : w 1 * (τ (spectralProjGt b hb (t 1))).re ≤ w 1 * 1 :=
          mul_le_mul_of_nonneg_left hp1 (hw_nn 1)
        have hw1 : w 1 = (t 2) ^ (d + 1) - (t 1) ^ (d + 1) := rfl
        linarith
      have hterm_m : ∀ m ∈ Finset.range K,
          w (m + 2) * (τ (spectralProjGt b hb (t (m + 2)))).re ≤
            w m * (τ (spectralProjGt a ha (t (m + 1)))).re + (w (m + 2) - w m) := fun m _ ↦ by
        have ht_lt : t (m + 1) < t (m + 2) :=
          mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self (m + 1)) hδ_pos
        have htail : (τ (spectralProjGt b hb (t (m + 2)))).re ≤
            (τ (spectralProjGt a ha (t (m + 1)))).re :=
          (Complex.le_def.mp (trace_spectralProjGt_le_of_le hτ hb ha hba ht_lt)).1
        have hp_le1 : (τ (spectralProjGt a ha (t (m + 1)))).re ≤ 1 :=
          hproj_re_le_one (isStarProjection_spectralProjGt a ha (t (m + 1)))
        have h1 : w (m + 2) * (τ (spectralProjGt b hb (t (m + 2)))).re ≤
            w (m + 2) * (τ (spectralProjGt a ha (t (m + 1)))).re :=
          mul_le_mul_of_nonneg_left htail (hw_nn (m + 2))
        have h2 : (w (m + 2) - w m) * (τ (spectralProjGt a ha (t (m + 1)))).re ≤
            (w (m + 2) - w m) * 1 :=
          mul_le_mul_of_nonneg_left hp_le1 (sub_nonneg.mpr (hw_mono2 m))
        linarith
      have hsum_m := Finset.sum_le_sum hterm_m
      rw [Finset.sum_add_distrib] at hsum_m
      have htel : (t 2) ^ (d + 1) + ∑ m ∈ Finset.range K, (w (m + 2) - w m) =
          (t (K + 2)) ^ (d + 1) - (t K) ^ (d + 1) :=
        telescope_shifted_diff (fun j ↦ (t j) ^ (d + 1))
          (by simp [t, zero_pow (Nat.succ_ne_zero d)]) K
      have herr : (t (K + 2)) ^ (d + 1) - (t K) ^ (d + 1) ≤
          2 * (d + 1 : ℝ) * R ^ (d + 1) / (K + 2 : ℕ) := by
        have htK2 : t (K + 2) = t K + 2 * δ := by dsimp [t]; push_cast; ring
        have htKR : t K + 2 * δ ≤ R := by
          have h1 : ((K + 2 : ℕ) : ℝ) * δ = R := mul_div_cancel₀ R (by positivity)
          have h2 : t K + 2 * δ = ((K + 2 : ℕ) : ℝ) * δ := by dsimp [t]; push_cast; ring
          linarith
        rw [htK2]
        calc (t K + 2 * δ) ^ (d + 1) - (t K) ^ (d + 1)
            ≤ (d + 1 : ℝ) * R ^ d * (2 * δ) :=
              pow_add_sub_pow_le (ht_nn K) (by positivity) htKR d
          _ = 2 * (d + 1 : ℝ) * R ^ (d + 1) / (K + 2 : ℕ) := by
              dsimp [δ]; rw [pow_succ]; ring
      linarith
    by_contra hnot
    push Not at hnot
    set ε : ℝ := (τ (b ^ (d + 1))).re - (τ (a ^ (d + 1))).re
    have hε : 0 < ε := sub_pos.mpr hnot
    obtain ⟨K, hK⟩ := exists_nat_gt (2 * (d + 1 : ℝ) * R ^ (d + 1) / ε)
    have hK2_gt : 2 * (d + 1 : ℝ) * R ^ (d + 1) / ε < (K + 2 : ℕ) :=
      hK.trans (by exact_mod_cast Nat.lt_add_of_pos_right (by omega))
    have hdiv_lt : 2 * (d + 1 : ℝ) * R ^ (d + 1) / (K + 2 : ℕ) < ε := by
      have hmul : 2 * (d + 1 : ℝ) * R ^ (d + 1) < (K + 2 : ℕ) * ε :=
        (div_lt_iff₀ hε).mp hK2_gt
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (K + 2 : ℕ))]
      linarith
    have hK_bound := hstep K
    linarith

/-- Real-part form of tracial power monotonicity: under a tracial state $\tau$ on $M$, if
$0 \le b \le a$ in $M$, then $\mathrm{Re}\,\tau(b^n) \le \mathrm{Re}\,\tau(a^n)$ for every
$n \in \mathbb{N}$. -/
theorem re_trace_pow_le_of_le {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) {a b : M} (hb : 0 ≤ b)
    (ha : 0 ≤ a) (hba : b ≤ a) (n : ℕ) :
    (τ (b ^ n)).re ≤ (τ (a ^ n)).re :=
  (Complex.le_def.mp (trace_pow_le_of_le hτ hb ha hba n)).1

end PowerMonotonicity

/-! ### Section 3: Counterexample to Operator-Order Square Monotonicity on $\mathbb{C}^2$ -/

section Counterexample

/-- Lower positive $2 \times 2$ matrix $B = \bigl(\begin{smallmatrix} 1 & 0 \\ 0 & 0
\end{smallmatrix}\bigr) \in \mathrm{M}_2(\mathbb{C})$. -/
def sqCounterexampleLowerMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

/-- Definitional unfolding of `sqCounterexampleLowerMat`. -/
lemma sqCounterexampleLowerMat_def :
    sqCounterexampleLowerMat = Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0 := rfl

@[simp, grind =]
lemma sqCounterexampleLowerMat_apply (i j : Fin 2) :
    sqCounterexampleLowerMat i j = if i = 0 ∧ j = 0 then 1 else 0 := rfl

/-- Upper positive $2 \times 2$ matrix $A = \bigl(\begin{smallmatrix} 2 & 1 \\ 1 & 1
\end{smallmatrix}\bigr) \in \mathrm{M}_2(\mathbb{C})$. -/
def sqCounterexampleUpperMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else 1

/-- Definitional unfolding of `sqCounterexampleUpperMat`. -/
lemma sqCounterexampleUpperMat_def :
    sqCounterexampleUpperMat = Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else 1 := rfl

@[simp, grind =]
lemma sqCounterexampleUpperMat_apply (i j : Fin 2) :
    sqCounterexampleUpperMat i j = if i = 0 ∧ j = 0 then 2 else 1 := rfl

/-- Bounded operator $b \in \mathcal{B}(\mathbb{C}^2) = \top$ represented by
$\bigl(\begin{smallmatrix} 1 & 0 \\ 0 & 0 \end{smallmatrix}\bigr)$. -/
noncomputable def sqCounterexampleLower : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) :=
  ⟨(Matrix.toEuclideanLin sqCounterexampleLowerMat).toContinuousLinearMap, mem_top⟩

/-- Definitional unfolding of `sqCounterexampleLower`. -/
lemma sqCounterexampleLower_def :
    sqCounterexampleLower =
      ⟨(Matrix.toEuclideanLin sqCounterexampleLowerMat).toContinuousLinearMap, mem_top⟩ := rfl

@[simp, grind =]
lemma coe_sqCounterexampleLower :
    (sqCounterexampleLower : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      (Matrix.toEuclideanLin sqCounterexampleLowerMat).toContinuousLinearMap := rfl

/-- Bounded operator $a \in \mathcal{B}(\mathbb{C}^2) = \top$ represented by
$\bigl(\begin{smallmatrix} 2 & 1 \\ 1 & 1 \end{smallmatrix}\bigr)$. -/
noncomputable def sqCounterexampleUpper : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) :=
  ⟨(Matrix.toEuclideanLin sqCounterexampleUpperMat).toContinuousLinearMap, mem_top⟩

/-- Definitional unfolding of `sqCounterexampleUpper`. -/
lemma sqCounterexampleUpper_def :
    sqCounterexampleUpper =
      ⟨(Matrix.toEuclideanLin sqCounterexampleUpperMat).toContinuousLinearMap, mem_top⟩ := rfl

@[simp, grind =]
lemma coe_sqCounterexampleUpper :
    (sqCounterexampleUpper : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      (Matrix.toEuclideanLin sqCounterexampleUpperMat).toContinuousLinearMap := rfl

private lemma toEuclideanCLM_eq_toContinuousLinearMap (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) X :
      EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      (Matrix.toEuclideanLin X).toContinuousLinearMap := rfl

private def sqCounterexampleDiffFactorMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 0

@[simp]
private lemma sqCounterexampleDiffFactorMat_apply (i j : Fin 2) :
    sqCounterexampleDiffFactorMat i j = if i = 0 then 1 else 0 := rfl

private lemma star_mul_self_lowerMat :
    star sqCounterexampleLowerMat * sqCounterexampleLowerMat = sqCounterexampleLowerMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma star_mul_self_diffFactorMat :
    star sqCounterexampleDiffFactorMat * sqCounterexampleDiffFactorMat =
      sqCounterexampleUpperMat - sqCounterexampleLowerMat := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply]; norm_num
  · simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply]

/-- On $\mathbb{C}^2$, the explicit operators $b = \mathrm{sqCounterexampleLower}$ and
$a = \mathrm{sqCounterexampleUpper}$ satisfy $0 \le b$, $0 \le a$, $b \le a$, and $a b \ne b a$. -/
theorem sqCounterexample_nonneg_and_le :
    0 ≤ sqCounterexampleLower ∧ 0 ≤ sqCounterexampleUpper ∧
      sqCounterexampleLower ≤ sqCounterexampleUpper ∧
      sqCounterexampleUpper * sqCounterexampleLower ≠
        sqCounterexampleLower * sqCounterexampleUpper := by
  let Φ := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
  have hb_eq : (sqCounterexampleLower : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      Φ sqCounterexampleLowerMat := (toEuclideanCLM_eq_toContinuousLinearMap _).symm
  have ha_eq : (sqCounterexampleUpper : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      Φ sqCounterexampleUpperMat := (toEuclideanCLM_eq_toContinuousLinearMap _).symm
  have hb : 0 ≤ sqCounterexampleLower := by
    apply Subtype.coe_le_coe.mp
    rw [hb_eq, ← star_mul_self_lowerMat, map_mul, map_star]
    exact star_mul_self_nonneg _
  have hba : sqCounterexampleLower ≤ sqCounterexampleUpper := by
    apply Subtype.coe_le_coe.mp; apply sub_nonneg.mp
    change 0 ≤ (sqCounterexampleUpper : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) -
      (sqCounterexampleLower : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    rw [ha_eq, hb_eq, ← map_sub, ← star_mul_self_diffFactorMat, map_mul, map_star]
    exact star_mul_self_nonneg _
  have hne : sqCounterexampleUpper * sqCounterexampleLower ≠
      sqCounterexampleLower * sqCounterexampleUpper := by
    intro hcomm
    have hclm : Φ (sqCounterexampleUpperMat * sqCounterexampleLowerMat) =
        Φ (sqCounterexampleLowerMat * sqCounterexampleUpperMat) := by
      rw [map_mul, map_mul, ← ha_eq, ← hb_eq]
      exact congrArg Subtype.val hcomm
    have hmat := Φ.injective hclm
    have h10 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ X 1 0) hmat
    simp [Matrix.mul_apply] at h10
  exact ⟨hb, hb.trans hba, hba, hne⟩

/-- Operator-order power monotonicity fails at $n = 2$: on $\mathbb{C}^2$,
$0 \le b \le a$ holds while $b^2 \not\le a^2$ (witnessed at $v = (2, -3)$). -/
theorem not_sq_le_sqCounterexample :
    ¬ (sqCounterexampleLower ^ 2 ≤ sqCounterexampleUpper ^ 2) := by
  intro hle
  let Φ := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
  have hb_eq : (sqCounterexampleLower : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      Φ sqCounterexampleLowerMat := (toEuclideanCLM_eq_toContinuousLinearMap _).symm
  have ha_eq : (sqCounterexampleUpper : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      Φ sqCounterexampleUpperMat := (toEuclideanCLM_eq_toContinuousLinearMap _).symm
  have hpos_clm : 0 ≤ Φ (sqCounterexampleUpperMat ^ 2 - sqCounterexampleLowerMat ^ 2) := by
    rw [map_sub, map_pow, map_pow, ← ha_eq, ← hb_eq]
    exact sub_nonneg.mpr (Subtype.coe_le_coe.mpr hle)
  let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![2, -3]
  have hinner :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hpos_clm).inner_nonneg_right v
  have hval : ⟪v, Φ (sqCounterexampleUpperMat ^ 2 - sqCounterexampleLowerMat ^ 2) v⟫_ℂ =
      (-2 : ℂ) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [Φ, v, sq, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
      RCLike.inner_apply, map_ofNat]
    norm_num
  rw [hval] at hinner
  have hre := (Complex.le_def.mp hinner).1
  norm_num at hre

/-- Every tracial state $\tau$ on $\mathcal{B}(\mathbb{C}^2) = \top$ satisfies
$\tau(b^2) \le \tau(a^2)$ on the square-order counterexample pair $(b, a)$. -/
theorem trace_sq_le_sqCounterexample
    {τ : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) :
    τ (sqCounterexampleLower ^ 2) ≤ τ (sqCounterexampleUpper ^ 2) := by
  obtain ⟨hb, ha, hba, _⟩ := sqCounterexample_nonneg_and_le
  exact trace_pow_le_of_le hτ hb ha hba 2

/-- Complete sharpness and joint non-vacuity witness on $\mathcal{B}(\mathbb{C}^2) = \top$ and
$\mathrm{M}_2(\mathbb{C})$: there exist a faithful tracial state $\tau$ on
$\mathcal{B}(\mathbb{C}^2)$ and positive non-commuting operators $0 \le b \le a$ such that
$b^2 \not\le a^2$ while $\tau(b^2) = \frac{1}{2} \le \frac{7}{2} = \tau(a^2)$, and similarly in
$\mathrm{M}_2(\mathbb{C})$ under $\frac{1}{2}\mathrm{tr}$. -/
theorem exists_nonneg_le_not_sq_le_and_trace_sq_le :
    (∃ (τ : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) →ₚ[ℂ] ℂ)
        (a b : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))),
        τ.IsTracialState ∧ τ.IsFaithful ∧ 0 ≤ b ∧ 0 ≤ a ∧ b ≤ a ∧ a * b ≠ b * a ∧
          ¬ (b ^ 2 ≤ a ^ 2) ∧ τ (b ^ 2) ≤ τ (a ^ 2) ∧
          τ (b ^ 2) = (2⁻¹ : ℂ) ∧ τ (a ^ 2) = (7 / 2 : ℂ)) ∧
      (0 ≤ sqCounterexampleLowerMat ∧ 0 ≤ sqCounterexampleUpperMat ∧
        sqCounterexampleLowerMat ≤ sqCounterexampleUpperMat ∧
        ¬ (sqCounterexampleLowerMat ^ 2 ≤ sqCounterexampleUpperMat ^ 2) ∧
        Matrix.normalizedTrace 2 (sqCounterexampleLowerMat ^ 2) ≤
          Matrix.normalizedTrace 2 (sqCounterexampleUpperMat ^ 2)) := by
  let Φ := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
  let τ₂ : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) →ₚ[ℂ] ℂ :=
    PositiveLinearMap.mk₀
      { toFun := fun T ↦ Matrix.normalizedTrace 2 (Φ.symm T.1)
        map_add' := fun T S ↦ by
          change Matrix.normalizedTrace 2 (Φ.symm (T.1 + S.1)) = _
          rw [map_add, map_add]
        map_smul' := fun c T ↦ by
          change Matrix.normalizedTrace 2 (Φ.symm (c • T.1)) = _
          rw [map_smul, map_smul]; rfl }
      fun T hT ↦ by
        change 0 ≤ Matrix.normalizedTrace 2 (Φ.symm T.1)
        let s := CFC.sqrt T
        have hs_sa : IsSelfAdjoint s := (CFC.sqrt_nonneg T).isSelfAdjoint
        have hT_eq : T.1 = star s.1 * s.1 := by
          rw [← StarMemClass.coe_star, hs_sa.star_eq]
          exact congrArg Subtype.val (CFC.sqrt_mul_sqrt_self T hT).symm
        have hΦ_star : Φ.symm (star s.1) = star (Φ.symm s.1) := map_star Φ.symm s.1
        rw [hT_eq, _root_.map_mul Φ.symm, hΦ_star, Matrix.star_eq_conjTranspose]
        exact map_nonneg (Matrix.normalizedTrace 2)
          (Matrix.posSemidef_conjTranspose_mul_self (Φ.symm s.1)).nonneg
  have hτ₂_apply : ∀ T : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))),
      τ₂ T = Matrix.normalizedTrace 2 (Φ.symm T.1) := fun _ ↦ rfl
  have hτ₂_tr : τ₂.IsTracialState := by
    rw [PositiveLinearMap.isTracialState_iff]
    refine ⟨?_, fun x y ↦ ?_⟩
    · rw [hτ₂_apply, OneMemClass.coe_one, map_one]
      exact (Matrix.isTracialState_normalizedTrace 2).map_one
    · rw [hτ₂_apply, hτ₂_apply, MulMemClass.coe_mul, MulMemClass.coe_mul,
        _root_.map_mul Φ.symm, _root_.map_mul Φ.symm]
      exact (Matrix.isTracialState_normalizedTrace 2).map_mul_comm _ _
  have hτ₂_faith : τ₂.IsFaithful := by
    rw [PositiveLinearMap.isFaithful_iff]
    intro x hx
    have hΦ_star : Φ.symm (star x.1) = star (Φ.symm x.1) := map_star Φ.symm x.1
    rw [hτ₂_apply, MulMemClass.coe_mul, StarMemClass.coe_star, _root_.map_mul Φ.symm,
      hΦ_star] at hx
    have h0 := Matrix.isFaithful_normalizedTrace 2 (Φ.symm x.1) hx
    exact Subtype.ext (Φ.symm.injective (by simpa using h0))
  obtain ⟨hb, ha, hba, hne⟩ := sqCounterexample_nonneg_and_le
  have hb_mat_eq : Φ.symm sqCounterexampleLower.1 = sqCounterexampleLowerMat :=
    Φ.symm_apply_eq.mpr (toEuclideanCLM_eq_toContinuousLinearMap _).symm
  have ha_mat_eq : Φ.symm sqCounterexampleUpper.1 = sqCounterexampleUpperMat :=
    Φ.symm_apply_eq.mpr (toEuclideanCLM_eq_toContinuousLinearMap _).symm
  have hτb : τ₂ (sqCounterexampleLower ^ 2) = (2⁻¹ : ℂ) := by
    rw [hτ₂_apply, SubmonoidClass.coe_pow, map_pow, hb_mat_eq, Matrix.normalizedTrace_apply,
      Matrix.trace, Fin.sum_univ_two]
    simp [sq, Matrix.mul_apply]
  have hτa : τ₂ (sqCounterexampleUpper ^ 2) = (7 / 2 : ℂ) := by
    rw [hτ₂_apply, SubmonoidClass.coe_pow, map_pow, ha_mat_eq, Matrix.normalizedTrace_apply,
      Matrix.trace, Fin.sum_univ_two]
    simp [sq, Matrix.mul_apply]
    norm_num
  have hb_mat_nn : 0 ≤ sqCounterexampleLowerMat := by
    rw [← star_mul_self_lowerMat, Matrix.star_eq_conjTranspose]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).nonneg
  have hba_mat : sqCounterexampleLowerMat ≤ sqCounterexampleUpperMat := by
    rw [← sub_nonneg, ← star_mul_self_diffFactorMat, Matrix.star_eq_conjTranspose]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).nonneg
  have hnot_sq_mat : ¬ (sqCounterexampleLowerMat ^ 2 ≤ sqCounterexampleUpperMat ^ 2) := by
    intro hle_mat
    rw [← sub_nonneg, Matrix.nonneg_iff_posSemidef] at hle_mat
    have hv := hle_mat.dotProduct_mulVec_nonneg ![2, -3]
    have hcalc : star (![2, -3] : Fin 2 → ℂ) ⬝ᵥ
        ((sqCounterexampleUpperMat ^ 2 - sqCounterexampleLowerMat ^ 2) *ᵥ ![2, -3]) = (-2 : ℂ) := by
      simp [sq, dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]
      norm_num
    rw [hcalc] at hv
    have hre := (Complex.le_def.mp hv).1
    norm_num at hre
  have htr_mat : Matrix.normalizedTrace 2 (sqCounterexampleLowerMat ^ 2) ≤
      Matrix.normalizedTrace 2 (sqCounterexampleUpperMat ^ 2) := by
    have h1 : Matrix.normalizedTrace 2 (sqCounterexampleLowerMat ^ 2) = (2⁻¹ : ℂ) := by
      rw [← hb_mat_eq, ← map_pow, ← SubmonoidClass.coe_pow, ← hτ₂_apply, hτb]
    have h2 : Matrix.normalizedTrace 2 (sqCounterexampleUpperMat ^ 2) = (7 / 2 : ℂ) := by
      rw [← ha_mat_eq, ← map_pow, ← SubmonoidClass.coe_pow, ← hτ₂_apply, hτa]
    rw [h1, h2, Complex.le_def]
    constructor <;> norm_num
  exact ⟨⟨τ₂, sqCounterexampleUpper, sqCounterexampleLower, hτ₂_tr, hτ₂_faith, hb, ha, hba, hne,
    not_sq_le_sqCounterexample, trace_sq_le_sqCounterexample hτ₂_tr, hτb, hτa⟩,
    ⟨hb_mat_nn, hb_mat_nn.trans hba_mat, hba_mat, hnot_sq_mat, htr_mat⟩⟩

end Counterexample

end VonNeumannAlgebra
