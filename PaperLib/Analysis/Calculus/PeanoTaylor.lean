module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Pointwise Higher-Order Differentiability and Peano Taylor Expansions

Pointwise $n$-th order differentiability `Calculus.HasIteratedDerivAt` at a base point $x_0 \in
\mathbb{R}$ and Taylor's theorem with the Peano remainder $o((x - x_0)^n)$ without requiring local
$C^n$ continuity of the top derivative.

## Main declarations

- `Calculus.HasIteratedDerivAt`: pointwise $n$-th order differentiability of `f : ℝ → E` at `x₀`.
- `Calculus.hasIteratedDerivAt_def`, `Calculus.hasIteratedDerivAt_zero`,
  `Calculus.hasIteratedDerivAt_one`, `Calculus.hasIteratedDerivAt_add_two`,
  `Calculus.hasIteratedDerivAt_iff_iteratedDeriv`, `Calculus.HasIteratedDerivAt.of_le`,
  `Calculus.HasIteratedDerivAt.differentiableAt`, `Calculus.HasIteratedDerivAt.continuousAt`,
  `Calculus.HasIteratedDerivAt.iteratedDeriv`, `Calculus.HasIteratedDerivAt.congr_of_eventuallyEq`,
  `Calculus.HasIteratedDerivAt.add`, `Calculus.HasIteratedDerivAt.neg`,
  `Calculus.HasIteratedDerivAt.sub`, `Calculus.HasIteratedDerivAt.const_smul`,
  `Calculus.HasIteratedDerivAt.const`, `Calculus.contDiffAt_hasIteratedDerivAt`: structural and
  algebraic API.
- `Calculus.taylorWithinEval_univ_eq_sum`: explicit finite-sum formula for
  `taylorWithinEval f n Set.univ x₀ x`.
- `Calculus.taylorWithinEval_isLittleO_of_hasIteratedDerivAt_pos`,
  `Calculus.taylorWithinEval_isLittleO_of_hasIteratedDerivAt`,
  `Calculus.tendsto_sub_taylorWithinEval_div_pow`: Taylor's theorem with Peano remainder under
  pointwise `HasIteratedDerivAt` (resp. `ContinuousAt` at order `0`).
- `Calculus.exists_hasIteratedDerivAt_one_not_contDiffAt`: concrete separation witness
  $x^2 \sin(1 / x)$ exhibiting `HasIteratedDerivAt 1` without `ContDiffAt ℝ 1`.
-/

public section

open Filter Set Topology

namespace Calculus

section HasIteratedDerivAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise $n$-th order differentiability of `f : ℝ → E` at `x₀ : ℝ`: vacuous at order `0`,
`DifferentiableAt ℝ f x₀` at order `1`, and at order `n + 2` differentiability of `f` on a
neighborhood of `x₀` together with `(n + 1)`-th order differentiability of `deriv f` at `x₀`. -/
def HasIteratedDerivAt : ℕ → (ℝ → E) → ℝ → Prop
  | 0, _, _ => True
  | 1, f, x₀ => DifferentiableAt ℝ f x₀
  | n + 2, f, x₀ =>
      (∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ f y) ∧ HasIteratedDerivAt (n + 1) (deriv f) x₀

/-- Definitional unfolding of `Calculus.HasIteratedDerivAt`. -/
theorem hasIteratedDerivAt_def (n : ℕ) (f : ℝ → E) (x₀ : ℝ) :
    HasIteratedDerivAt n f x₀ =
      match n with
      | 0 => True
      | 1 => DifferentiableAt ℝ f x₀
      | m + 2 =>
          (∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ f y) ∧ HasIteratedDerivAt (m + 1) (deriv f) x₀ := by
  rcases n with _ | _ | m <;> rfl

/-- Order-$0$ pointwise differentiability is trivially satisfied. -/
@[simp]
theorem hasIteratedDerivAt_zero (f : ℝ → E) (x₀ : ℝ) : HasIteratedDerivAt 0 f x₀ ↔ True :=
  Iff.rfl

/-- Order-$1$ pointwise differentiability reduces to `DifferentiableAt ℝ f x₀`. -/
@[simp]
theorem hasIteratedDerivAt_one (f : ℝ → E) (x₀ : ℝ) :
    HasIteratedDerivAt 1 f x₀ ↔ DifferentiableAt ℝ f x₀ :=
  Iff.rfl

/-- Recursive characterization of `HasIteratedDerivAt (n + 2) f x₀`. -/
theorem hasIteratedDerivAt_add_two (n : ℕ) (f : ℝ → E) (x₀ : ℝ) :
    HasIteratedDerivAt (n + 2) f x₀ ↔
      (∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ f y) ∧ HasIteratedDerivAt (n + 1) (deriv f) x₀ :=
  Iff.rfl

/-- Characterization of `HasIteratedDerivAt n f x₀` for `1 ≤ n` in terms of `iteratedDeriv`. -/
theorem hasIteratedDerivAt_iff_iteratedDeriv {n : ℕ} (hn : 1 ≤ n) (f : ℝ → E) (x₀ : ℝ) :
    HasIteratedDerivAt n f x₀ ↔
      (∀ k < n - 1, ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ (iteratedDeriv k f) y) ∧
        DifferentiableAt ℝ (iteratedDeriv (n - 1) f) x₀ := by
  induction n, hn using Nat.le_induction generalizing f with
  | base => simp
  | succ m hm ih =>
    rcases m with _ | k
    · omega
    · rw [Nat.add_sub_cancel, hasIteratedDerivAt_add_two, ih (f := deriv f)]
      constructor
      · rintro ⟨h0, hk, htop⟩
        refine ⟨fun j hj ↦ ?_, ?_⟩
        · rcases j with _ | j
          · simpa using h0
          · rw [iteratedDeriv_succ']
            exact hk j (by omega)
        · rw [iteratedDeriv_succ']
          simpa using htop
      · rintro ⟨hall, htop⟩
        refine ⟨by simpa using hall 0 (by omega), fun j hj ↦ ?_, ?_⟩
        · rw [← iteratedDeriv_succ']
          exact hall (j + 1) (by omega)
        · rw [← iteratedDeriv_succ']
          simpa using htop

/-- Monotonicity of `HasIteratedDerivAt` in the differentiation order `m ≤ n`. -/
theorem HasIteratedDerivAt.of_le {m n : ℕ} {f : ℝ → E} {x₀ : ℝ}
    (hmn : m ≤ n) (hf : HasIteratedDerivAt n f x₀) : HasIteratedDerivAt m f x₀ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · trivial
  · have hn : 1 ≤ n := by omega
    rw [hasIteratedDerivAt_iff_iteratedDeriv hm]
    rw [hasIteratedDerivAt_iff_iteratedDeriv hn] at hf
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact hf
    · exact ⟨fun k hk ↦ hf.1 k (by omega), (hf.1 (m - 1) (by omega)).self_of_nhds⟩

/-- Pointwise differentiability of order `1 ≤ n` implies `DifferentiableAt ℝ f x₀`. -/
theorem HasIteratedDerivAt.differentiableAt {n : ℕ} {f : ℝ → E} {x₀ : ℝ}
    (hn : 1 ≤ n) (hf : HasIteratedDerivAt n f x₀) : DifferentiableAt ℝ f x₀ :=
  hf.of_le hn

/-- Pointwise differentiability of order `1 ≤ n` implies `ContinuousAt f x₀`. -/
theorem HasIteratedDerivAt.continuousAt {n : ℕ} {f : ℝ → E} {x₀ : ℝ}
    (hn : 1 ≤ n) (hf : HasIteratedDerivAt n f x₀) : ContinuousAt f x₀ :=
  (hf.differentiableAt hn).continuousAt

/-- For `k < n`, `iteratedDeriv k f` is differentiable at `x₀`. -/
theorem HasIteratedDerivAt.iteratedDeriv {k n : ℕ} {f : ℝ → E} {x₀ : ℝ}
    (hkn : k < n) (hf : HasIteratedDerivAt n f x₀) :
    DifferentiableAt ℝ (iteratedDeriv k f) x₀ := by
  have hn : 1 ≤ n := by omega
  rw [hasIteratedDerivAt_iff_iteratedDeriv hn] at hf
  rcases Nat.lt_or_eq_of_le (Nat.le_pred_of_lt hkn) with hk | rfl
  · exact (hf.1 k hk).self_of_nhds
  · exact hf.2

private lemma eventuallyEq_iteratedDeriv_of_eventuallyEq {f g : ℝ → E} {x₀ : ℝ}
    (hfg : f =ᶠ[𝓝 x₀] g) (k : ℕ) :
    ∀ᶠ y in 𝓝 x₀, iteratedDeriv k f =ᶠ[𝓝 y] iteratedDeriv k g :=
  eventually_eventually_nhds.mpr (hfg.iteratedDeriv k)

/-- Local congruence of `HasIteratedDerivAt` under `f =ᶠ[𝓝 x₀] g`. -/
theorem HasIteratedDerivAt.congr_of_eventuallyEq {n : ℕ} {f g : ℝ → E} {x₀ : ℝ}
    (hf : HasIteratedDerivAt n f x₀) (hfg : f =ᶠ[𝓝 x₀] g) : HasIteratedDerivAt n g x₀ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · trivial
  · rw [hasIteratedDerivAt_iff_iteratedDeriv hn] at hf ⊢
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · filter_upwards [hf.1 k hk, eventuallyEq_iteratedDeriv_of_eventuallyEq hfg k] with y hdy heq
      exact hdy.congr_of_eventuallyEq heq.symm
    · have heq := (eventuallyEq_iteratedDeriv_of_eventuallyEq hfg (n - 1)).self_of_nhds
      exact hf.2.congr_of_eventuallyEq heq.symm

/-- Constant functions admit pointwise derivatives of every order. -/
theorem HasIteratedDerivAt.const (n : ℕ) (c : E) (x₀ : ℝ) :
    HasIteratedDerivAt n (fun _ ↦ c) x₀ := by
  induction n generalizing c with
  | zero => trivial
  | succ m ih =>
    rcases m with _ | k
    · exact differentiableAt_const c
    · refine ⟨Eventually.of_forall fun _ ↦ differentiableAt_const c, ?_⟩
      simpa [deriv_const'] using ih 0

/-- Sum of two functions admitting `n`-th order derivatives at `x₀`. -/
theorem HasIteratedDerivAt.add {n : ℕ} {f g : ℝ → E} {x₀ : ℝ}
    (hf : HasIteratedDerivAt n f x₀) (hg : HasIteratedDerivAt n g x₀) :
    HasIteratedDerivAt n (fun x ↦ f x + g x) x₀ := by
  induction n generalizing f g with
  | zero => trivial
  | succ m ih =>
    rcases m with _ | k
    · exact (hf.differentiableAt le_rfl).add (hg.differentiableAt le_rfl)
    · rw [hasIteratedDerivAt_add_two] at hf hg ⊢
      refine ⟨?_, ?_⟩
      · filter_upwards [hf.1, hg.1] with y hfy hgy
        exact hfy.add hgy
      · have heq : (fun y ↦ deriv f y + deriv g y) =ᶠ[𝓝 x₀] deriv (fun x ↦ f x + g x) := by
          filter_upwards [hf.1, hg.1] with y hfy hgy
          exact (deriv_add hfy hgy).symm
        exact (ih hf.2 hg.2).congr_of_eventuallyEq heq

/-- Constant scalar multiple of a function admitting `n`-th order derivative at `x₀`. -/
theorem HasIteratedDerivAt.const_smul {n : ℕ} (c : ℝ) {f : ℝ → E} {x₀ : ℝ}
    (hf : HasIteratedDerivAt n f x₀) : HasIteratedDerivAt n (fun x ↦ c • f x) x₀ := by
  induction n generalizing f with
  | zero => trivial
  | succ m ih =>
    rcases m with _ | k
    · exact (hf.differentiableAt le_rfl).const_smul c
    · rw [hasIteratedDerivAt_add_two] at hf ⊢
      refine ⟨hf.1.mono fun y hy ↦ hy.const_smul c, ?_⟩
      have heq : (fun y ↦ c • deriv f y) =ᶠ[𝓝 x₀] deriv (fun x ↦ c • f x) := by
        filter_upwards [hf.1] with y hy
        exact (deriv_const_smul c hy).symm
      exact (ih hf.2).congr_of_eventuallyEq heq

/-- Negation of a function admitting `n`-th order derivative at `x₀`. -/
theorem HasIteratedDerivAt.neg {n : ℕ} {f : ℝ → E} {x₀ : ℝ}
    (hf : HasIteratedDerivAt n f x₀) : HasIteratedDerivAt n (fun x ↦ -f x) x₀ := by
  simpa only [neg_one_smul] using hf.const_smul (-1 : ℝ)

/-- Difference of two functions admitting `n`-th order derivatives at `x₀`. -/
theorem HasIteratedDerivAt.sub {n : ℕ} {f g : ℝ → E} {x₀ : ℝ}
    (hf : HasIteratedDerivAt n f x₀) (hg : HasIteratedDerivAt n g x₀) :
    HasIteratedDerivAt n (fun x ↦ f x - g x) x₀ := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- `ContDiffAt ℝ n f x₀` implies pointwise `HasIteratedDerivAt n f x₀`. -/
theorem contDiffAt_hasIteratedDerivAt {n : ℕ} {f : ℝ → E} {x₀ : ℝ}
    (hf : ContDiffAt ℝ n f x₀) : HasIteratedDerivAt n f x₀ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · trivial
  · obtain ⟨u, hu_open, hx₀u, hcu⟩ := hf.contDiffOn' le_rfl (by simp)
    rw [Set.insert_eq_of_mem (Set.mem_univ x₀), Set.univ_inter] at hcu
    have hdiff : ∀ k < n, DifferentiableOn ℝ (iteratedDeriv k f) u := by
      intro k hk
      have hdw :=
        ((contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hu_open.uniqueDiffOn).mp hcu).2
          k hk
      exact hdw.congr fun y hy ↦ (iteratedDerivWithin_of_isOpen hu_open hy).symm
    rw [hasIteratedDerivAt_iff_iteratedDeriv hn]
    refine ⟨fun k hk ↦ ?_, (hdiff (n - 1) (by omega)).differentiableAt (hu_open.mem_nhds hx₀u)⟩
    filter_upwards [hu_open.mem_nhds hx₀u] with y hy
    exact (hdiff k (by omega)).differentiableAt (hu_open.mem_nhds hy)

end HasIteratedDerivAt

section PeanoTaylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Explicit finite-sum form of `taylorWithinEval f n Set.univ x₀ x`. -/
theorem taylorWithinEval_univ_eq_sum (f : ℝ → E) (n : ℕ) (x₀ x : ℝ) :
    taylorWithinEval f n Set.univ x₀ x =
      ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℝ)⁻¹ * (x - x₀) ^ k) • iteratedDeriv k f x₀ := by
  rw [taylor_within_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDerivWithin_univ]

/-- **Taylor's theorem with the Peano remainder** for `1 ≤ n` under pointwise `HasIteratedDerivAt`:
$f(x) - T_n f(x_0; x) = o((x - x_0)^n)$ as $x \to x_0$. -/
theorem taylorWithinEval_isLittleO_of_hasIteratedDerivAt_pos {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → E} {x₀ : ℝ} (hf : HasIteratedDerivAt n f x₀) :
    (fun x ↦ f x - taylorWithinEval f n Set.univ x₀ x) =o[𝓝 x₀] fun x ↦ (x - x₀) ^ n := by
  induction n, hn using Nat.le_induction generalizing f with
  | base =>
    have hdiff : DifferentiableAt ℝ f x₀ := hf
    have hlo := hasDerivAt_iff_isLittleO.mp hdiff.hasDerivAt
    refine hlo.congr (fun x ↦ ?_) (fun x ↦ ?_)
    · rw [taylorWithinEval_univ_eq_sum, Finset.sum_range_succ, Finset.sum_range_one]
      simp [sub_sub]
    · rw [pow_one]
  | succ m hm ih =>
    rcases m with _ | k
    · omega
    · rw [hasIteratedDerivAt_add_two] at hf
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hf.1
      set s : Set ℝ := Metric.ball x₀ δ
      have hs_conv : Convex ℝ s := convex_ball x₀ δ
      have hx₀s : x₀ ∈ s := Metric.mem_ball_self hδ
      have hs_nhds : s ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ hδ
      have hnhds : 𝓝[s] x₀ = 𝓝 x₀ := nhdsWithin_eq_nhds.mpr hs_nhds
      let g : ℝ → E := fun x ↦ f x - taylorWithinEval f (k + 2) Set.univ x₀ x
      let g' : ℝ → E := fun x ↦ deriv f x - taylorWithinEval (deriv f) (k + 1) Set.univ x₀ x
      have hgg' : ∀ x ∈ s, HasDerivWithinAt g (g' x) s x := by
        intro x hx
        have hfx : HasDerivAt f (deriv f x) x := (hball (Metric.mem_ball.mp hx)).hasDerivAt
        have htx : HasDerivAt (taylorWithinEval f (k + 2) Set.univ x₀)
            (taylorWithinEval (deriv f) (k + 1) Set.univ x₀ x) x := by
          have hraw := hasDerivAt_taylorWithinEval_succ (x₀ := x₀) (x := x) (s := Set.univ) f
            (k + 1)
          simpa only [derivWithin_univ] using hraw
        exact (hfx.sub htx).hasDerivWithinAt
      have hg' : g' =o[𝓝[s] x₀] fun x ↦ (x - x₀) ^ (k + 1) := by
        rw [hnhds]
        exact ih hf.2
      have hres := hs_conv.isLittleO_pow_succ_real hx₀s hgg' hg'
      rw [hnhds] at hres
      refine hres.congr (fun x ↦ ?_) (fun _ ↦ rfl)
      simp [g, taylorWithinEval_self]

/-- **Taylor's theorem with the Peano remainder** for every `n : ℕ`: at order `n = 0` assuming
`ContinuousAt f x₀`, and for `1 ≤ n` assuming pointwise `HasIteratedDerivAt n f x₀`. -/
theorem taylorWithinEval_isLittleO_of_hasIteratedDerivAt {n : ℕ} {f : ℝ → E} {x₀ : ℝ}
    (hf : 1 ≤ n → HasIteratedDerivAt n f x₀) (h0 : n = 0 → ContinuousAt f x₀) :
    (fun x ↦ f x - taylorWithinEval f n Set.univ x₀ x) =o[𝓝 x₀] fun x ↦ (x - x₀) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [taylor_within_zero_eval] using (h0 rfl).isLittleO (F := ℝ)
  · exact taylorWithinEval_isLittleO_of_hasIteratedDerivAt_pos hn (hf hn)

/-- Division limit form of Taylor's theorem with the Peano remainder for real-valued functions:
$(f(x) - T_n f(x_0; x)) / (x - x_0)^n \to 0$ as $x \to x_0$ with $x \ne x_0$. -/
theorem tendsto_sub_taylorWithinEval_div_pow {n : ℕ} {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : 1 ≤ n → HasIteratedDerivAt n f x₀) (h0 : n = 0 → ContinuousAt f x₀) :
    Tendsto (fun x ↦ (f x - taylorWithinEval f n Set.univ x₀ x) / (x - x₀) ^ n)
      (𝓝[≠] x₀) (𝓝 0) := by
  have hlo : (fun x ↦ f x - taylorWithinEval f n Set.univ x₀ x) =o[𝓝[≠] x₀]
      fun x ↦ (x - x₀) ^ n :=
    (taylorWithinEval_isLittleO_of_hasIteratedDerivAt hf h0).mono nhdsWithin_le_nhds
  rw [Asymptotics.isLittleO_iff_tendsto'] at hlo
  · exact hlo
  · refine eventually_nhdsWithin_of_forall fun x hx hpow ↦ ?_
    exact absurd (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow)) (Set.mem_compl_singleton_iff.mp hx)

end PeanoTaylor

section SeparationWitness

private noncomputable def oscWave (x : ℝ) : ℝ :=
  if x = 0 then 0 else x ^ 2 * Real.sin (1 / x)

private lemma oscWave_hasDerivAt_zero : HasDerivAt oscWave 0 0 := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with x hx
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [oscWave]
  · have hsin : |Real.sin (1 / x)| ≤ 1 := Real.abs_sin_le_one _
    simp only [oscWave, hx0, ↓reduceIte, sub_zero, smul_eq_mul, mul_zero,
      Real.norm_eq_abs, abs_mul, abs_pow]
    calc
      |x| ^ 2 * |Real.sin (1 / x)| ≤ |x| ^ 2 * 1 := by gcongr
      _ = |x| * |x| := by ring
      _ ≤ c * |x| := by gcongr

private lemma oscWave_deriv_at_ne {x : ℝ} (hx : x ≠ 0) :
    deriv oscWave x = 2 * x * Real.sin (1 / x) - Real.cos (1 / x) := by
  have heq : oscWave =ᶠ[𝓝 x] fun t ↦ t ^ 2 * Real.sin (1 / t) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with t ht
    simp [oscWave, Set.mem_compl_singleton_iff.mp ht]
  rw [heq.deriv_eq]
  have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    have hmul := (hasDerivAt_id x).fun_mul (hasDerivAt_id x)
    simpa [pow_two, two_mul] using hmul
  have hd_inv : HasDerivAt (fun t : ℝ ↦ 1 / t) (-x ^ (-2 : ℤ)) x := by
    simpa [one_div] using hasDerivAt_inv hx
  have hd2 : HasDerivAt (fun t : ℝ ↦ Real.sin (1 / t))
      (Real.cos (1 / x) * (-(x ^ 2)⁻¹)) x := by
    have hcomp := (Real.hasDerivAt_sin (1 / x)).comp x hd_inv
    simpa [Function.comp_def, zpow_neg, zpow_two] using hcomp
  have hmul := hd1.fun_mul hd2
  rw [hmul.deriv]
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  field_simp [hx2]
  ring

/-- Separation witness on `ℝ`: the oscillatory map $x \mapsto x^2 \sin(1 / x)$ (with value $0$ at
$0$) satisfies `Calculus.HasIteratedDerivAt 1 f 0` (so Peano Taylor holds at order $1$), whereas its
derivative fails to be continuous at $0$ and therefore `¬ ContDiffAt ℝ 1 f 0`. -/
theorem exists_hasIteratedDerivAt_one_not_contDiffAt :
    ∃ f : ℝ → ℝ, HasIteratedDerivAt 1 f 0 ∧ deriv f 0 = 0 ∧ ¬ ContDiffAt ℝ 1 f 0 := by
  refine ⟨oscWave, oscWave_hasDerivAt_zero.differentiableAt, oscWave_hasDerivAt_zero.deriv, ?_⟩
  intro hcd
  have hcont : ContinuousAt (deriv oscWave) 0 := by
    obtain ⟨u, hu_open, hx₀u, hcu⟩ := hcd.contDiffOn' le_rfl (by simp)
    rw [Set.insert_eq_of_mem (Set.mem_univ 0), Set.univ_inter] at hcu
    have hcon := ((contDiffOn_nat_iff_continuousOn_differentiableOn_deriv
      hu_open.uniqueDiffOn).mp hcu).1 1 le_rfl
    have hcon' : ContinuousOn (deriv oscWave) u :=
      hcon.congr fun y hy ↦ by
        rw [iteratedDerivWithin_of_isOpen hu_open hy, iteratedDeriv_one]
    exact hcon'.continuousAt (hu_open.mem_nhds hx₀u)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (1 / 2 : ℝ) (by norm_num)
  obtain ⟨k : ℕ, hk⟩ := exists_nat_gt (1 / (2 * Real.pi * δ))
  have hk_pos : 0 < (k : ℝ) := by
    have : (0 : ℝ) < 1 / (2 * Real.pi * δ) := by positivity
    exact this.trans hk
  let xk : ℝ := 1 / (2 * Real.pi * (k : ℝ))
  have hxk_pos : 0 < xk := by positivity
  have hxk_lt : xk < δ := by
    dsimp [xk]
    rw [div_lt_iff₀ (by positivity)]
    have hk' : 1 / (2 * Real.pi * δ) < (k : ℝ) := hk
    rw [div_lt_iff₀ (by positivity)] at hk'
    linarith
  have hdist : dist xk 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hxk_pos]
    exact hxk_lt
  have hval := hball hdist
  rw [Real.dist_eq, oscWave_hasDerivAt_zero.deriv, sub_zero,
    oscWave_deriv_at_ne hxk_pos.ne'] at hval
  have hinv : 1 / xk = ((2 * k : ℕ) : ℝ) * Real.pi := by
    dsimp [xk]
    push_cast
    field_simp [Real.pi_ne_zero, hk_pos.ne']
  rw [hinv, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi] at hval
  simp only [mul_zero, zero_sub, abs_neg, pow_mul, neg_one_sq, one_pow, abs_one] at hval
  norm_num at hval

end SeparationWitness

end Calculus

end
