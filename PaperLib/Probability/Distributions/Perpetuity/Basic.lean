module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.InfinitePi
public import PaperLib.Probability.Coupling.StochasticOrder

import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Probability.Independence.ZeroOne
import PaperLib.Probability.BorelCantelli.Conditional
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.StochasticOrder
import TauCeti.Probability.StrongLaw

/-!
# Stochastic Perpetuities, Affine Random Recursions, and Stochastic Monotonicity

This module develops the theory of one-dimensional affine stochastic recursions
$X_{n+1} = A_n X_n + B_n$ and their perpetuity fixed-point laws $X \stackrel{d}{=} A X + B$
($(A, B) \perp X$):

1. **Affine recursions and backward perpetuity series** (`affineRecursion`, `perpetuityPartialSum`,
   `perpetuitySeries`): closed-form variation-of-constants expansion, cocycle shift, linear
   sensitivity, Borel/a.e.-measurability, and i.i.d. time-reversal distributional duality.
2. **Perpetuity fixed-point predicates** (`IsPerpetuityLaw`, `IsPerpetuityFun`): law–variable
   equivalence bridge, step independence, and stationarity along i.i.d.-driven recursions.
3. **Extended negative log-drift and positive log-moments** (`HasNegLogDrift`,
   `HasFinitePosLogMoment`): totalization-safe formulations guarding `Real.log 0 = 0`, pushforward
   and `IdentDistrib` invariance, sub-unit criteria, and integrable `∫ log A < 0` equivalence.
4. **Vervaat–Kesten existence, uniqueness, support, and weak convergence** (`perpetuityLaw`):
   almost-sure product contraction and series summability, `[0, ∞)` support, weak
   `ProbabilityMeasure ℝ` convergence, uniqueness, and almost-sure nonnegativity.
5. **Stochastic dominance monotonicity**: tail/CDF characterizations, weak-limit preservation,
   one-step affine monotonicity under `0 ≤ᵐ A`, trajectory induction, and pass-to-limit bounds.

## Main declarations

* `PaperLib.ProbabilityTheory.affineRecursion`, `PaperLib.ProbabilityTheory.perpetuityPartialSum`,
  `PaperLib.ProbabilityTheory.perpetuitySeries`, `PaperLib.ProbabilityTheory.affineRecursion_eq`,
  `PaperLib.ProbabilityTheory.affineRecursion_add`,
  `PaperLib.ProbabilityTheory.affineRecursion_sub_affineRecursion`,
  `PaperLib.ProbabilityTheory.identDistrib_affineRecursion_zero_perpetuityPartialSum`,
  `PaperLib.ProbabilityTheory.identDistrib_affineRecursion_mul_add_perpetuityPartialSum`.
* `PaperLib.ProbabilityTheory.IsPerpetuityLaw`, `PaperLib.ProbabilityTheory.IsPerpetuityFun`,
  `PaperLib.ProbabilityTheory.isPerpetuityFun_iff_isPerpetuityLaw`,
  `PaperLib.ProbabilityTheory.indepFun_step_affineRecursion`,
  `PaperLib.ProbabilityTheory.map_affineRecursion_eq_of_isPerpetuityLaw`,
  `PaperLib.ProbabilityTheory.HasNegLogDrift`, `PaperLib.ProbabilityTheory.HasFinitePosLogMoment`,
  `PaperLib.ProbabilityTheory.hasNegLogDrift_of_ae_nonneg_le_one`,
  `PaperLib.ProbabilityTheory.hasNegLogDrift_of_ae_mem_Ico_zero_one`,
  `PaperLib.ProbabilityTheory.hasNegLogDrift_iff_integral_log_neg`.
* `PaperLib.ProbabilityTheory.perpetuityLaw`,
  `PaperLib.ProbabilityTheory.ae_tendsto_prod_zero_of_hasNegLogDrift`,
  `PaperLib.ProbabilityTheory.ae_summable_perpetuity_of_hasNegLogDrift`,
  `PaperLib.ProbabilityTheory.isPerpetuityLaw_perpetuityLaw`,
  `PaperLib.ProbabilityTheory.perpetuityLaw_Iio_zero`,
  `PaperLib.ProbabilityTheory.tendsto_probabilityMeasure_affineRecursion_perpetuityLaw`,
  `PaperLib.ProbabilityTheory.IsPerpetuityLaw.eq_perpetuityLaw`,
  `PaperLib.ProbabilityTheory.IsPerpetuityFun.ae_nonneg`.
* `PaperLib.ProbabilityTheory.IsStochasticallyDominated.affineStep_measure`,
  `PaperLib.ProbabilityTheory.IsStochasticallyDominated.affineStep_map`,
  `PaperLib.ProbabilityTheory.isStochasticallyDominated_affineRecursion_pred_le`,
  `PaperLib.ProbabilityTheory.isStochasticallyDominated_affineRecursion_le_pred`,
  `PaperLib.ProbabilityTheory.isStochasticallyDominated_affineRecursion_limit_right`,
  `PaperLib.ProbabilityTheory.isStochasticallyDominated_affineRecursion_limit_left`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace PaperLib.ProbabilityTheory

/-! ### 1. Affine Stochastic Recursion and Perpetuity Series -/

section AffineRecursion

variable {Ω : Type*}

/-- Forward affine recursion `X_0 = X₀`, `X_{n+1}(ω) = A_n(ω) X_n(ω) + B_n(ω)`. -/
def affineRecursion (A B : ℕ → Ω → ℝ) (X₀ : Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => X₀
  | n + 1 => fun ω ↦ A n ω * affineRecursion A B X₀ n ω + B n ω

/-- Definitional characterization of `affineRecursion` via `Nat.rec`. -/
theorem affineRecursion_def (A B : ℕ → Ω → ℝ) (X₀ : Ω → ℝ) (n : ℕ) :
    affineRecursion A B X₀ n = Nat.rec X₀ (fun k Xk ω ↦ A k ω * Xk ω + B k ω) n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [affineRecursion, ih]

@[simp, grind =]
theorem affineRecursion_zero (A B : ℕ → Ω → ℝ) (X₀ : Ω → ℝ) :
    affineRecursion A B X₀ 0 = X₀ := by rfl

@[simp, grind =]
theorem affineRecursion_succ (A B : ℕ → Ω → ℝ) (X₀ : Ω → ℝ) (n : ℕ) (ω : Ω) :
    affineRecursion A B X₀ (n + 1) ω = A n ω * affineRecursion A B X₀ n ω + B n ω := by rfl

/-- Function-level one-step recurrence for `affineRecursion`. -/
theorem affineRecursion_succ_fn (A B : ℕ → Ω → ℝ) (X₀ : Ω → ℝ) (n : ℕ) :
    affineRecursion A B X₀ (n + 1) = fun ω ↦ A n ω * affineRecursion A B X₀ n ω + B n ω := by rfl

/-- Closed-form variation-of-constants expansion for `affineRecursion`. -/
theorem affineRecursion_eq (A B : ℕ → Ω → ℝ) (X₀ : Ω → ℝ) (n : ℕ) (ω : Ω) :
    affineRecursion A B X₀ n ω =
      (∏ j ∈ Finset.range n, A j ω) * X₀ ω +
        ∑ k ∈ Finset.range n, B k ω * ∏ j ∈ Finset.Ico (k + 1) n, A j ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [affineRecursion_succ, ih, mul_add, Finset.mul_sum, Finset.sum_range_succ,
      Finset.prod_range_succ, Finset.Ico_self, Finset.prod_empty, mul_one]
    have hsum : ∑ k ∈ Finset.range n, A n ω * (B k ω * ∏ j ∈ Finset.Ico (k + 1) n, A j ω) =
        ∑ k ∈ Finset.range n, B k ω * ∏ j ∈ Finset.Ico (k + 1) (n + 1), A j ω :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.prod_Ico_succ_top (Nat.succ_le_of_lt (Finset.mem_range.mp hk)) (fun j ↦ A j ω)]
        ring
    rw [hsum]; ring

/-- Cocycle shift identity for `affineRecursion`. -/
theorem affineRecursion_add (A B : ℕ → Ω → ℝ) (X₀ : Ω → ℝ) (m n : ℕ) :
    affineRecursion A B X₀ (m + n) =
      affineRecursion (fun k ↦ A (m + k)) (fun k ↦ B (m + k)) (affineRecursion A B X₀ m) n := by
  induction n with
  | zero => rfl
  | succ n ih => ext ω; rw [Nat.add_succ, affineRecursion_succ, affineRecursion_succ, ih]

/-- Linear sensitivity of `affineRecursion` to the initial condition. -/
theorem affineRecursion_sub_affineRecursion (A B : ℕ → Ω → ℝ) (X₀ Y₀ : Ω → ℝ) (n : ℕ) (ω : Ω) :
    affineRecursion A B X₀ n ω - affineRecursion A B Y₀ n ω =
      (∏ k ∈ Finset.range n, A k ω) * (X₀ ω - Y₀ ω) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [affineRecursion_succ, affineRecursion_succ, Finset.prod_range_succ]
    linear_combination A n ω * ih

/-- Backward perpetuity partial sum `∑_{k < n} B_k(ω) ∏_{j < k} A_j(ω)`. -/
def perpetuityPartialSum (A B : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, B k ω * ∏ j ∈ Finset.range k, A j ω

/-- Definitional unfolding of `perpetuityPartialSum`. -/
theorem perpetuityPartialSum_def (A B : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    perpetuityPartialSum A B n ω = ∑ k ∈ Finset.range n, B k ω * ∏ j ∈ Finset.range k, A j ω := by
  rfl

@[simp, grind =]
theorem perpetuityPartialSum_zero (A B : ℕ → Ω → ℝ) (ω : Ω) :
    perpetuityPartialSum A B 0 ω = 0 := by simp [perpetuityPartialSum]

@[simp, grind =]
theorem perpetuityPartialSum_succ (A B : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    perpetuityPartialSum A B (n + 1) ω =
      perpetuityPartialSum A B n ω + B n ω * ∏ j ∈ Finset.range n, A j ω := by
  simp [perpetuityPartialSum, Finset.sum_range_succ]

/-- Infinite perpetuity series `∑'_{k : ℕ} B_k(ω) ∏_{j < k} A_j(ω)`. -/
def perpetuitySeries (A B : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑' k : ℕ, B k ω * ∏ j ∈ Finset.range k, A j ω

/-- Definitional unfolding of `perpetuitySeries`. -/
theorem perpetuitySeries_def (A B : ℕ → Ω → ℝ) (ω : Ω) :
    perpetuitySeries A B ω = ∑' k : ℕ, B k ω * ∏ j ∈ Finset.range k, A j ω := by rfl

/-- Deterministic reflection identity relating `affineRecursion A B 0 n` to `perpetuityPartialSum`
with reversed innovations `(n - 1 - k)`. -/
theorem affineRecursion_zero_eq_perpetuityPartialSum_reflect (A B : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    affineRecursion A B 0 n ω =
      perpetuityPartialSum (fun k ↦ A (n - 1 - k)) (fun k ↦ B (n - 1 - k)) n ω := by
  rw [affineRecursion_eq, Pi.zero_apply, mul_zero, zero_add, perpetuityPartialSum_def,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k < n := Finset.mem_range.mp hk
  congr 1
  refine Finset.prod_bij (fun j _ ↦ n - 1 - j)
    (fun j hj ↦ by rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega)
    (fun j₁ hj₁ j₂ hj₂ _ ↦ by rw [Finset.mem_Ico] at hj₁ hj₂; omega)
    (fun i hi ↦ ⟨n - 1 - i, by rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega,
      by rw [Finset.mem_range] at hi; omega⟩)
    (fun j hj ↦ by rw [Finset.mem_Ico] at hj; congr 2; omega)

end AffineRecursion

section AffineMeasurable

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Measurability of `affineRecursion` using only coordinates `k < n`. -/
theorem measurable_affineRecursion_of_lt {A B : ℕ → Ω → ℝ} {X₀ : Ω → ℝ} {n : ℕ}
    (hA : ∀ k < n, Measurable (A k)) (hB : ∀ k < n, Measurable (B k)) (hX₀ : Measurable X₀) :
    Measurable (affineRecursion A B X₀ n) := by
  induction n with
  | zero => exact hX₀
  | succ n ih =>
    rw [affineRecursion_succ_fn]
    exact ((hA n (Nat.lt_succ_self n)).mul (ih (fun k hk ↦ hA k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hB k (Nat.lt_succ_of_lt hk)))).add (hB n (Nat.lt_succ_self n))

/-- Measurability of `affineRecursion` when all innovations and `X₀` are measurable. -/
theorem measurable_affineRecursion {A B : ℕ → Ω → ℝ} {X₀ : Ω → ℝ}
    (hA : ∀ k, Measurable (A k)) (hB : ∀ k, Measurable (B k)) (hX₀ : Measurable X₀) (n : ℕ) :
    Measurable (affineRecursion A B X₀ n) :=
  measurable_affineRecursion_of_lt (fun k _ ↦ hA k) (fun k _ ↦ hB k) hX₀

/-- Almost-everywhere measurability of `affineRecursion`. -/
theorem aemeasurable_affineRecursion {A B : ℕ → Ω → ℝ} {X₀ : Ω → ℝ}
    (hA : ∀ k, AEMeasurable (A k) P) (hB : ∀ k, AEMeasurable (B k) P)
    (hX₀ : AEMeasurable X₀ P) (n : ℕ) :
    AEMeasurable (affineRecursion A B X₀ n) P := by
  induction n with
  | zero => exact hX₀
  | succ n ih => rw [affineRecursion_succ_fn]; exact ((hA n).mul ih).add (hB n)

/-- Measurability of `perpetuityPartialSum`. -/
theorem measurable_perpetuityPartialSum {A B : ℕ → Ω → ℝ}
    (hA : ∀ k, Measurable (A k)) (hB : ∀ k, Measurable (B k)) (n : ℕ) :
    Measurable (perpetuityPartialSum A B n) := by unfold perpetuityPartialSum; fun_prop

/-- Almost-everywhere measurability of `perpetuityPartialSum`. -/
theorem aemeasurable_perpetuityPartialSum {A B : ℕ → Ω → ℝ}
    (hA : ∀ k, AEMeasurable (A k) P) (hB : ∀ k, AEMeasurable (B k) P) (n : ℕ) :
    AEMeasurable (perpetuityPartialSum A B n) P := by unfold perpetuityPartialSum; fun_prop

/-- Measurability of `perpetuitySeries`. -/
theorem measurable_perpetuitySeries {A B : ℕ → Ω → ℝ}
    (hA : ∀ k, Measurable (A k)) (hB : ∀ k, Measurable (B k)) :
    Measurable (perpetuitySeries A B) := by
  unfold perpetuitySeries; exact Measurable.tsum fun k ↦ by fun_prop

/-- Almost-everywhere measurability of `perpetuitySeries`. -/
theorem aemeasurable_perpetuitySeries {A B : ℕ → Ω → ℝ}
    (hA : ∀ k, AEMeasurable (A k) P) (hB : ∀ k, AEMeasurable (B k) P) :
    AEMeasurable (perpetuitySeries A B) P := by
  unfold perpetuitySeries; exact AEMeasurable.tsum fun k ↦ by fun_prop

private lemma identDistrib_fin_tuple_of_iid {β : Type*} [MeasurableSpace β] {Z : ℕ → Ω → β}
    (hIndep : iIndepFun Z P) (hIdent : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    {n : ℕ} {g₁ g₂ : Fin n → ℕ} (hg₁ : Function.Injective g₁) (hg₂ : Function.Injective g₂) :
    IdentDistrib (fun ω (i : Fin n) ↦ Z (g₁ i) ω) (fun ω (i : Fin n) ↦ Z (g₂ i) ω) P P := by
  have hm : ∀ k, AEMeasurable (Z k) P := fun k ↦ (hIdent k).aemeasurable_fst
  refine ⟨aemeasurable_pi_iff.2 fun i ↦ hm (g₁ i), aemeasurable_pi_iff.2 fun i ↦ hm (g₂ i), ?_⟩
  rw [(hIndep.precomp hg₁).map_fun_eq_pi_map (fun i ↦ hm (g₁ i)),
    (hIndep.precomp hg₂).map_fun_eq_pi_map (fun i ↦ hm (g₂ i))]
  congr 1; funext i; exact ((hIdent (g₁ i)).map_eq).trans (hIdent (g₂ i)).map_eq.symm

private lemma fin_rev_val_injective (n : ℕ) :
    Function.Injective (fun i : Fin n ↦ n - 1 - i.1) := by
  intro i₁ i₂ h; dsimp only at h; have hi₁ := i₁.2; have hi₂ := i₂.2; ext; omega

private lemma prod_filter_lt_eq_prod_range (a : ℕ → ℝ) {n : ℕ} (k : Fin n) :
    ∏ j ∈ Finset.univ.filter (· < k), a j.1 = ∏ j ∈ Finset.range k.1, a j := by
  rw [← Fin.prod_univ_eq_prod_range a k.1]
  symm
  refine Finset.prod_bij (fun (j : Fin k.1) _ ↦ (⟨j.1, Nat.lt_trans j.2 k.2⟩ : Fin n)) ?_
    (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)) ?_ (fun _ _ ↦ rfl)
  · intro j _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, j.2⟩
  · intro j hj
    rw [Finset.mem_filter] at hj
    exact ⟨⟨j.1, hj.2⟩, Finset.mem_univ _, rfl⟩

/-- For an i.i.d. sequence `(A_k, B_k)`, `affineRecursion A B 0 n` has the same distribution as
`perpetuityPartialSum A B n`. -/
theorem identDistrib_affineRecursion_zero_perpetuityPartialSum {A B : ℕ → Ω → ℝ}
    (hIndep : iIndepFun (fun k ω ↦ (A k ω, B k ω)) P)
    (hIdent : ∀ k, IdentDistrib (fun ω ↦ (A k ω, B k ω)) (fun ω ↦ (A 0 ω, B 0 ω)) P P)
    (n : ℕ) :
    IdentDistrib (affineRecursion A B 0 n) (perpetuityPartialSum A B n) P P := by
  let Φ : (Fin n → ℝ × ℝ) → ℝ := fun z ↦
    ∑ k : Fin n, (z k).2 * ∏ j ∈ Finset.univ.filter (· < k), (z j).1
  have hΦ : Measurable Φ := Finset.measurable_sum _ fun k _ ↦
    (measurable_snd.comp (measurable_pi_apply k)).mul
      (Finset.measurable_prod _ fun j _ ↦ measurable_fst.comp (measurable_pi_apply j))
  have hcomp := (identDistrib_fin_tuple_of_iid hIndep hIdent (fin_rev_val_injective n)
    Fin.val_injective).comp hΦ
  have hL : Φ ∘ (fun ω (i : Fin n) ↦ (A (n - 1 - i.1) ω, B (n - 1 - i.1) ω)) =
      affineRecursion A B 0 n := by
    ext ω
    simp only [Function.comp_apply, Φ, affineRecursion_zero_eq_perpetuityPartialSum_reflect,
      perpetuityPartialSum_def, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [prod_filter_lt_eq_prod_range (fun j ↦ A (n - 1 - j) ω) k]
  have hR : Φ ∘ (fun ω (i : Fin n) ↦ (A i.1 ω, B i.1 ω)) = perpetuityPartialSum A B n := by
    ext ω
    simp only [Function.comp_apply, Φ, perpetuityPartialSum_def, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [prod_filter_lt_eq_prod_range (fun j ↦ A j ω) k]
  rwa [hL, hR] at hcomp

/-- When `X₀` is a.e.-measurable and independent of the i.i.d. sequence `(A_k, B_k)`,
`affineRecursion A B X₀ n` has the same distribution as
`(∏ j < n, A_j) * X₀ + perpetuityPartialSum A B n`. -/
theorem identDistrib_affineRecursion_mul_add_perpetuityPartialSum {A B : ℕ → Ω → ℝ} {X₀ : Ω → ℝ}
    (hIndep : iIndepFun (fun k ω ↦ (A k ω, B k ω)) P)
    (hIdent : ∀ k, IdentDistrib (fun ω ↦ (A k ω, B k ω)) (fun ω ↦ (A 0 ω, B 0 ω)) P P)
    (hX₀ : AEMeasurable X₀ P)
    (hX₀_indep : IndepFun X₀ (fun ω k ↦ (A k ω, B k ω)) P) (n : ℕ) :
    IdentDistrib (affineRecursion A B X₀ n)
      (fun ω ↦ (∏ j ∈ Finset.range n, A j ω) * X₀ ω + perpetuityPartialSum A B n ω) P P := by
  let _ : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  let W : Ω → ℕ → ℝ × ℝ := fun ω k ↦ (A k ω, B k ω)
  have htuple := identDistrib_fin_tuple_of_iid hIndep hIdent (fin_rev_val_injective n)
    Fin.val_injective
  let r₁ : (ℕ → ℝ × ℝ) → (Fin n → ℝ × ℝ) := fun z i ↦ z (n - 1 - i.1)
  let r₂ : (ℕ → ℝ × ℝ) → (Fin n → ℝ × ℝ) := fun z i ↦ z i.1
  have hr₁ : Measurable r₁ := measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
  have hr₂ : Measurable r₂ := measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
  have hind₁ : IndepFun X₀ (r₁ ∘ W) P := hX₀_indep.comp measurable_id hr₁
  have hind₂ : IndepFun X₀ (r₂ ∘ W) P := hX₀_indep.comp measurable_id hr₂
  have hpair : IdentDistrib (fun ω ↦ (X₀ ω, r₁ (W ω))) (fun ω ↦ (X₀ ω, r₂ (W ω))) P P := by
    refine ⟨hX₀.prodMk htuple.aemeasurable_fst, hX₀.prodMk htuple.aemeasurable_snd, ?_⟩
    rw [hind₁.map_prod_eq_prod_map_map hX₀ htuple.aemeasurable_fst,
      hind₂.map_prod_eq_prod_map_map hX₀ htuple.aemeasurable_snd]
    exact congrArg ((P.map X₀).prod ·) htuple.map_eq
  let Ψ : ℝ × (Fin n → ℝ × ℝ) → ℝ := fun p ↦
    (∏ j : Fin n, (p.2 j).1) * p.1 +
      ∑ k : Fin n, (p.2 k).2 * ∏ j ∈ Finset.univ.filter (· < k), (p.2 j).1
  have hΨ : Measurable Ψ :=
    ((Finset.measurable_prod _ fun j _ ↦
        measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)).mul measurable_fst).add
      (Finset.measurable_sum _ fun k _ ↦
        (measurable_snd.comp ((measurable_pi_apply k).comp measurable_snd)).mul
          (Finset.measurable_prod _ fun j _ ↦
            measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)))
  have hcomp := hpair.comp hΨ
  have hL : Ψ ∘ (fun ω ↦ (X₀ ω, r₁ (W ω))) = affineRecursion A B X₀ n := by
    ext ω
    have hsub := affineRecursion_sub_affineRecursion A B X₀ 0 n ω
    have hprod_rev : ∏ j : Fin n, A (n - 1 - j.1) ω = ∏ j ∈ Finset.range n, A j ω := by
      rw [Fin.prod_univ_eq_prod_range (fun j ↦ A (n - 1 - j) ω) n]
      exact Finset.prod_range_reflect (fun j ↦ A j ω) n
    simp only [Function.comp_apply, Ψ, r₁, W, hprod_rev]
    rw [show affineRecursion A B X₀ n ω =
        (∏ k ∈ Finset.range n, A k ω) * X₀ ω + affineRecursion A B 0 n ω by
      simp only [Pi.zero_apply, sub_zero] at hsub; linarith,
      affineRecursion_zero_eq_perpetuityPartialSum_reflect, perpetuityPartialSum_def]
    congr 1; rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [prod_filter_lt_eq_prod_range (fun j ↦ A (n - 1 - j) ω) k]
  have hR : Ψ ∘ (fun ω ↦ (X₀ ω, r₂ (W ω))) =
      fun ω ↦ (∏ j ∈ Finset.range n, A j ω) * X₀ ω + perpetuityPartialSum A B n ω := by
    ext ω
    simp only [Function.comp_apply, Ψ, r₂, W, perpetuityPartialSum_def,
      Fin.prod_univ_eq_prod_range (fun j ↦ A j ω) n]
    congr 1; rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [prod_filter_lt_eq_prod_range (fun j ↦ A j ω) k]
  rwa [hL, hR] at hcomp

end AffineMeasurable

/-! ### 2. Perpetuity Fixed-Point Predicates -/

section PerpetuityFixedPoint

/-- Measure-level perpetuity fixed-point predicate: `μAB` and `μX` are Borel probability measures
satisfying `μX = (μAB.prod μX).map (fun p ↦ p.1.1 * p.2 + p.1.2)`. -/
def IsPerpetuityLaw (μAB : Measure (ℝ × ℝ)) (μX : Measure ℝ) : Prop :=
  IsProbabilityMeasure μAB ∧ IsProbabilityMeasure μX ∧
    μX = (μAB.prod μX).map (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1 * p.2 + p.1.2)

/-- Definitional unfolding of `IsPerpetuityLaw`. -/
theorem isPerpetuityLaw_def (μAB : Measure (ℝ × ℝ)) (μX : Measure ℝ) :
    IsPerpetuityLaw μAB μX = (IsProbabilityMeasure μAB ∧ IsProbabilityMeasure μX ∧
      μX = (μAB.prod μX).map (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1 * p.2 + p.1.2)) := by rfl

@[grind =]
theorem isPerpetuityLaw_iff {μAB : Measure (ℝ × ℝ)} {μX : Measure ℝ} :
    IsPerpetuityLaw μAB μX ↔ IsProbabilityMeasure μAB ∧ IsProbabilityMeasure μX ∧
      μX = (μAB.prod μX).map (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1 * p.2 + p.1.2) := by rfl

/-- First probability-measure projection of `IsPerpetuityLaw`. -/
theorem IsPerpetuityLaw.isProbabilityMeasure_left {μAB : Measure (ℝ × ℝ)} {μX : Measure ℝ}
    (h : IsPerpetuityLaw μAB μX) : IsProbabilityMeasure μAB := h.1

/-- Second probability-measure projection of `IsPerpetuityLaw`. -/
theorem IsPerpetuityLaw.isProbabilityMeasure_right {μAB : Measure (ℝ × ℝ)} {μX : Measure ℝ}
    (h : IsPerpetuityLaw μAB μX) : IsProbabilityMeasure μX := h.2.1

/-- Distributional fixed-point identity of `IsPerpetuityLaw`. -/
theorem IsPerpetuityLaw.map_eq {μAB : Measure (ℝ × ℝ)} {μX : Measure ℝ}
    (h : IsPerpetuityLaw μAB μX) :
    μX = (μAB.prod μX).map (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1 * p.2 + p.1.2) := h.2.2

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Random-variable perpetuity fixed-point predicate: `A`, `B`, `X` are `P`-a.e. measurable,
`(A, B)` is independent of `X`, and `X` has the same distribution as `A * X + B`. -/
def IsPerpetuityFun (A B X : Ω → ℝ) (P : Measure Ω) : Prop :=
  AEMeasurable A P ∧ AEMeasurable B P ∧ AEMeasurable X P ∧
    IndepFun (fun ω ↦ (A ω, B ω)) X P ∧ IdentDistrib X (fun ω ↦ A ω * X ω + B ω) P P

/-- Definitional unfolding of `IsPerpetuityFun`. -/
theorem isPerpetuityFun_def (A B X : Ω → ℝ) (P : Measure Ω) :
    IsPerpetuityFun A B X P = (AEMeasurable A P ∧ AEMeasurable B P ∧ AEMeasurable X P ∧
      IndepFun (fun ω ↦ (A ω, B ω)) X P ∧ IdentDistrib X (fun ω ↦ A ω * X ω + B ω) P P) := by rfl

@[grind =]
theorem isPerpetuityFun_iff {A B X : Ω → ℝ} {P : Measure Ω} :
    IsPerpetuityFun A B X P ↔ AEMeasurable A P ∧ AEMeasurable B P ∧ AEMeasurable X P ∧
      IndepFun (fun ω ↦ (A ω, B ω)) X P ∧ IdentDistrib X (fun ω ↦ A ω * X ω + B ω) P P := by rfl

/-- Equivalence bridge between `IsPerpetuityFun` and `IsPerpetuityLaw` on a probability space. -/
theorem isPerpetuityFun_iff_isPerpetuityLaw {A B X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] :
    IsPerpetuityFun A B X P ↔ AEMeasurable A P ∧ AEMeasurable B P ∧ AEMeasurable X P ∧
      IndepFun (fun ω ↦ (A ω, B ω)) X P ∧
      IsPerpetuityLaw (P.map (fun ω ↦ (A ω, B ω))) (P.map X) := by
  let φ : (ℝ × ℝ) × ℝ → ℝ := fun p ↦ p.1.1 * p.2 + p.1.2
  have hφ : Measurable φ := by fun_prop
  refine ⟨fun ⟨hA, hB, hX, hIndep, hId⟩ ↦ ⟨hA, hB, hX, hIndep, inferInstance, inferInstance, ?_⟩,
    fun ⟨hA, hB, hX, hIndep, hLaw⟩ ↦ ⟨hA, hB, hX, hIndep, hX, (hA.mul hX).add hB, ?_⟩⟩
  · have hAB := hA.prodMk hB
    rw [← hIndep.map_prod_eq_prod_map_map hAB hX,
      AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable (hAB.prodMk hX)]
    exact hId.map_eq
  · have hAB := hA.prodMk hB
    have hmap := hLaw.map_eq
    rwa [← hIndep.map_prod_eq_prod_map_map hAB hX,
      AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable (hAB.prodMk hX)] at hmap

/-- Independence of `(A_k, B_k)` from `affineRecursion A B X₀ k` when `X₀` is independent of the
i.i.d. sequence `(A_n, B_n)`. -/
theorem indepFun_step_affineRecursion {A B : ℕ → Ω → ℝ} {X₀ : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hA : ∀ n, AEMeasurable (A n) P) (hB : ∀ n, AEMeasurable (B n) P) (hX₀ : AEMeasurable X₀ P)
    (hIndep : iIndepFun (fun n ω ↦ (A n ω, B n ω)) P)
    (hX₀_indep : IndepFun X₀ (fun ω n ↦ (A n ω, B n ω)) P) (k : ℕ) :
    IndepFun (fun ω ↦ (A k ω, B k ω)) (affineRecursion A B X₀ k) P := by
  let W : Ω → ℕ → ℝ × ℝ := fun ω n ↦ (A n ω, B n ω)
  have hW_i : ∀ n, AEMeasurable (fun ω ↦ (A n ω, B n ω)) P := fun n ↦ (hA n).prodMk (hB n)
  have hW : AEMeasurable W P := aemeasurable_pi_iff.2 hW_i
  let Q := Measure.infinitePi fun n ↦ P.map (fun ω ↦ (A n ω, B n ω))
  have hmapXW : P.map (fun ω ↦ (X₀ ω, W ω)) = (P.map X₀).prod Q := by
    rw [hX₀_indep.map_prod_eq_prod_map_map hX₀ hW, hIndep.map_fun_eq_infinitePi_map₀' hW_i]
  let S : Set ℕ := {j | j < k}
  let T : Set ℕ := {k}
  have hST : Disjoint S T := by rw [Set.disjoint_singleton_right]; simp [S]
  have hindQ : IndepFun (fun z : ℕ → ℝ × ℝ ↦ T.domRestrict z)
      (fun z : ℕ → ℝ × ℝ ↦ S.domRestrict z) Q :=
    (TauCeti.Probability.indepFun_domRestrict_infinitePi _ hST).symm
  let gX : ℝ × (S → ℝ × ℝ) → ℝ :=
    affineRecursion (fun j (q : ℝ × (S → ℝ × ℝ)) ↦ if hj : j < k then (q.2 ⟨j, hj⟩).1 else 0)
      (fun j (q : ℝ × (S → ℝ × ℝ)) ↦ if hj : j < k then (q.2 ⟨j, hj⟩).2 else 0) Prod.fst k
  have hgX : Measurable gX := by
    refine measurable_affineRecursion_of_lt (fun j hj ↦ ?_) (fun j hj ↦ ?_) measurable_fst
    · have h_eq : (fun q : ℝ × (S → ℝ × ℝ) ↦ if h : j < k then (q.2 ⟨j, h⟩).1 else 0) =
          fun q ↦ (q.2 (⟨j, hj⟩ : S)).1 := funext fun _ ↦ dite_eq_left hj
      rw [h_eq]; exact measurable_fst.comp ((measurable_pi_apply (⟨j, hj⟩ : S)).comp measurable_snd)
    · have h_eq : (fun q : ℝ × (S → ℝ × ℝ) ↦ if h : j < k then (q.2 ⟨j, h⟩).2 else 0) =
          fun q ↦ (q.2 (⟨j, hj⟩ : S)).2 := funext fun _ ↦ dite_eq_left hj
      rw [h_eq]; exact measurable_snd.comp ((measurable_pi_apply (⟨j, hj⟩ : S)).comp measurable_snd)
  let kT : T := ⟨k, rfl⟩
  let f₁ : ℝ × (ℕ → ℝ × ℝ) → ℝ × ℝ := fun r ↦ T.domRestrict r.2 kT
  let f₂ : ℝ × (ℕ → ℝ × ℝ) → ℝ := fun r ↦ gX (r.1, S.domRestrict r.2)
  have hf₁ : Measurable f₁ :=
    (measurable_pi_apply kT).comp ((Set.measurable_restrict T).comp measurable_snd)
  have hf₂ : Measurable f₂ :=
    hgX.comp (measurable_fst.prodMk ((Set.measurable_restrict S).comp measurable_snd))
  have hind_prod : IndepFun f₁ f₂ ((P.map X₀).prod Q) := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s₁ s₂ hs₁ hs₂
    rw [Measure.prod_apply ((hf₁ hs₁).inter (hf₂ hs₂)), Measure.prod_apply (hf₁ hs₁),
      Measure.prod_apply (hf₂ hs₂)]
    have hslice : ∀ x : ℝ, Q (Prod.mk x ⁻¹' (f₁ ⁻¹' s₁ ∩ f₂ ⁻¹' s₂)) =
        Q {z | T.domRestrict z kT ∈ s₁} * Q (Prod.mk x ⁻¹' (f₂ ⁻¹' s₂)) := fun x ↦
      indepFun_iff_measure_inter_preimage_eq_mul.mp
        (hindQ.comp (measurable_pi_apply kT) (hgX.comp (measurable_const.prodMk measurable_id)))
        s₁ s₂ hs₁ hs₂
    have hslice₁ : ∀ x : ℝ, Q (Prod.mk x ⁻¹' (f₁ ⁻¹' s₁)) = Q {z | T.domRestrict z kT ∈ s₁} :=
      fun _ ↦ rfl
    simp_rw [hslice, hslice₁]
    rw [lintegral_const_mul _ (measurable_measure_prodMk_left (hf₂ hs₂)),
      lintegral_const, measure_univ, mul_one]
  have h_eval : ∀ ω, f₂ (X₀ ω, W ω) = affineRecursion A B X₀ k ω := fun ω ↦ by
    have haux : ∀ m ≤ k,
        affineRecursion (fun j (q : ℝ × (S → ℝ × ℝ)) ↦ if hj : j < k then (q.2 ⟨j, hj⟩).1 else 0)
          (fun j (q : ℝ × (S → ℝ × ℝ)) ↦ if hj : j < k then (q.2 ⟨j, hj⟩).2 else 0)
          Prod.fst m (X₀ ω, S.domRestrict (W ω)) = affineRecursion A B X₀ m ω := by
      intro m hm; induction m with
      | zero => rfl
      | succ m ih =>
        have hmk : m < k := Nat.lt_of_succ_le hm
        rw [affineRecursion_succ, affineRecursion_succ, ih (Nat.le_of_succ_le hm),
          dite_eq_left hmk, dite_eq_left hmk]; rfl
    exact haux k le_rfl
  rw [indepFun_iff_map_prod_eq_prod_map_map (hW_i k) (aemeasurable_affineRecursion hA hB hX₀ k)]
  have h1 : (fun ω ↦ ((A k ω, B k ω), affineRecursion A B X₀ k ω)) =
      (fun r ↦ (f₁ r, f₂ r)) ∘ (fun ω ↦ (X₀ ω, W ω)) := by ext ω <;> simp [f₁, h_eval, W, kT]
  have h2 : (fun ω ↦ (A k ω, B k ω)) = f₁ ∘ (fun ω ↦ (X₀ ω, W ω)) := rfl
  have h3 : affineRecursion A B X₀ k = f₂ ∘ (fun ω ↦ (X₀ ω, W ω)) := funext fun ω ↦ (h_eval ω).symm
  rw [h1, h2, h3,
    ← AEMeasurable.map_map_of_aemeasurable (hf₁.prodMk hf₂).aemeasurable (hX₀.prodMk hW),
    ← AEMeasurable.map_map_of_aemeasurable hf₁.aemeasurable (hX₀.prodMk hW),
    ← AEMeasurable.map_map_of_aemeasurable hf₂.aemeasurable (hX₀.prodMk hW), hmapXW]
  exact hind_prod.map_prod_eq_prod_map_map hf₁.aemeasurable hf₂.aemeasurable

/-- Stationarity of `affineRecursion`: if `IsPerpetuityLaw μAB μX`, `(A_n, B_n)` is i.i.d. with law
`μAB`, and `X₀` has law `μX` independently of `(A_n, B_n)`, then every iterate has law `μX`. -/
theorem map_affineRecursion_eq_of_isPerpetuityLaw {A B : ℕ → Ω → ℝ} {X₀ : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {μAB : Measure (ℝ × ℝ)} {μX : Measure ℝ}
    (hLaw : IsPerpetuityLaw μAB μX)
    (hAB_meas : ∀ n, AEMeasurable (fun ω ↦ (A n ω, B n ω)) P)
    (hAB_map : ∀ n, P.map (fun ω ↦ (A n ω, B n ω)) = μAB)
    (hIndep : iIndepFun (fun n ω ↦ (A n ω, B n ω)) P)
    (hX₀ : AEMeasurable X₀ P) (hX₀_map : P.map X₀ = μX)
    (hX₀_indep : IndepFun X₀ (fun ω n ↦ (A n ω, B n ω)) P) (n : ℕ) :
    P.map (affineRecursion A B X₀ n) = μX := by
  have hA : ∀ k, AEMeasurable (A k) P := fun k ↦ measurable_fst.comp_aemeasurable (hAB_meas k)
  have hB : ∀ k, AEMeasurable (B k) P := fun k ↦ measurable_snd.comp_aemeasurable (hAB_meas k)
  induction n with
  | zero => exact hX₀_map
  | succ k ih =>
    let φ : (ℝ × ℝ) × ℝ → ℝ := fun p ↦ p.1.1 * p.2 + p.1.2
    have hφ : Measurable φ := by fun_prop
    have hind := indepFun_step_affineRecursion hA hB hX₀ hIndep hX₀_indep k
    have hXk := aemeasurable_affineRecursion hA hB hX₀ k
    change P.map (φ ∘ fun ω ↦ ((A k ω, B k ω), affineRecursion A B X₀ k ω)) = μX
    rw [← AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable ((hAB_meas k).prodMk hXk),
      hind.map_prod_eq_prod_map_map (hAB_meas k) hXk, hAB_map k, ih, ← hLaw.map_eq]

end PerpetuityFixedPoint

/-! ### 3. Extended Logarithmic Drift and Positive Logarithmic Moments -/

section LogDrift

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Extended negative logarithmic drift for `A : Ω → ℝ` under `P`, separating `{A = 0}` and
restricting negative log-parts to `{0 < A}` to guard against `Real.log 0 = 0`. -/
def HasNegLogDrift (A : Ω → ℝ) (P : Measure Ω) : Prop :=
  (∀ᵐ ω ∂P, 0 ≤ A ω) ∧ (∫⁻ ω, ENNReal.ofReal (Real.log (A ω)) ∂P < ⊤) ∧
    (P {ω | A ω = 0} ≠ 0 ∨ ∫⁻ ω, ENNReal.ofReal (Real.log (A ω)) ∂P <
      ∫⁻ ω in {ω | 0 < A ω}, ENNReal.ofReal (-Real.log (A ω)) ∂P)

/-- Definitional unfolding of `HasNegLogDrift`. -/
theorem hasNegLogDrift_def (A : Ω → ℝ) (P : Measure Ω) :
    HasNegLogDrift A P = ((∀ᵐ ω ∂P, 0 ≤ A ω) ∧ (∫⁻ ω, ENNReal.ofReal (Real.log (A ω)) ∂P < ⊤) ∧
      (P {ω | A ω = 0} ≠ 0 ∨ ∫⁻ ω, ENNReal.ofReal (Real.log (A ω)) ∂P <
        ∫⁻ ω in {ω | 0 < A ω}, ENNReal.ofReal (-Real.log (A ω)) ∂P)) := by rfl

@[grind =]
theorem hasNegLogDrift_iff {A : Ω → ℝ} {P : Measure Ω} :
    HasNegLogDrift A P ↔ (∀ᵐ ω ∂P, 0 ≤ A ω) ∧ (∫⁻ ω, ENNReal.ofReal (Real.log (A ω)) ∂P < ⊤) ∧
      (P {ω | A ω = 0} ≠ 0 ∨ ∫⁻ ω, ENNReal.ofReal (Real.log (A ω)) ∂P <
        ∫⁻ ω in {ω | 0 < A ω}, ENNReal.ofReal (-Real.log (A ω)) ∂P) := by rfl

/-- Finite positive logarithmic moment for `B : Ω → ℝ` under `P`. -/
def HasFinitePosLogMoment (B : Ω → ℝ) (P : Measure Ω) : Prop :=
  (∀ᵐ ω ∂P, 0 ≤ B ω) ∧ ∫⁻ ω, ENNReal.ofReal (max (Real.log (B ω)) 0) ∂P < ⊤

/-- Definitional unfolding of `HasFinitePosLogMoment`. -/
theorem hasFinitePosLogMoment_def (B : Ω → ℝ) (P : Measure Ω) :
    HasFinitePosLogMoment B P =
      ((∀ᵐ ω ∂P, 0 ≤ B ω) ∧ ∫⁻ ω, ENNReal.ofReal (max (Real.log (B ω)) 0) ∂P < ⊤) := by rfl

@[grind =]
theorem hasFinitePosLogMoment_iff {B : Ω → ℝ} {P : Measure Ω} :
    HasFinitePosLogMoment B P ↔
      (∀ᵐ ω ∂P, 0 ≤ B ω) ∧ ∫⁻ ω, ENNReal.ofReal (max (Real.log (B ω)) 0) ∂P < ⊤ := by rfl

/-- Pushforward characterization of `HasNegLogDrift`. -/
theorem hasNegLogDrift_id_map_iff {A : Ω → ℝ} {P : Measure Ω} (hA : AEMeasurable A P) :
    HasNegLogDrift id (P.map A) ↔ HasNegLogDrift A P := by
  have h1 : (∀ᵐ x ∂P.map A, 0 ≤ x) ↔ ∀ᵐ ω ∂P, 0 ≤ A ω := ae_map_iff hA measurableSet_Ici
  have h2 := lintegral_map' Real.measurable_log.ennreal_ofReal.aemeasurable hA
  have h3 : (P.map A) {x : ℝ | x = 0} = P {ω | A ω = 0} :=
    Measure.map_apply_of_aemeasurable hA (measurableSet_singleton 0)
  let g : ℝ → ℝ≥0∞ := (Ioi (0 : ℝ)).indicator (fun x ↦ ENNReal.ofReal (-Real.log x))
  have hg : Measurable g := (Real.measurable_log.neg.ennreal_ofReal).indicator measurableSet_Ioi
  have h4 : ∫⁻ x in {x : ℝ | 0 < x}, ENNReal.ofReal (-Real.log x) ∂P.map A =
      ∫⁻ ω in {ω | 0 < A ω}, ENNReal.ofReal (-Real.log (A ω)) ∂P := by
    change ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (-Real.log x) ∂P.map A =
      ∫⁻ ω in A ⁻¹' Ioi (0 : ℝ), ENNReal.ofReal (-Real.log (A ω)) ∂P
    rw [← lintegral_indicator measurableSet_Ioi,
      ← lintegral_indicator₀ (hA.nullMeasurableSet_preimage measurableSet_Ioi)]
    have hcomp : ((A ⁻¹' Ioi (0 : ℝ)).indicator fun ω ↦ ENNReal.ofReal (-Real.log (A ω))) =
        fun ω ↦ g (A ω) := by ext ω; by_cases h : 0 < A ω <;> simp [g, h]
    rw [hcomp]; exact lintegral_map' hg.aemeasurable hA
  simp only [hasNegLogDrift_iff, id_eq, h1, h2, h3, h4]

/-- Invariance of `HasNegLogDrift` under `IdentDistrib`. -/
theorem IdentDistrib.hasNegLogDrift_iff {A₁ : Ω → ℝ} {A₂ : Ω' → ℝ} {P₁ : Measure Ω}
    {P₂ : Measure Ω'} (h : IdentDistrib A₁ A₂ P₁ P₂) :
    HasNegLogDrift A₁ P₁ ↔ HasNegLogDrift A₂ P₂ := by
  rw [← hasNegLogDrift_id_map_iff h.aemeasurable_fst, h.map_eq,
    hasNegLogDrift_id_map_iff h.aemeasurable_snd]

/-- Pushforward characterization of `HasFinitePosLogMoment`. -/
theorem hasFinitePosLogMoment_id_map_iff {B : Ω → ℝ} {P : Measure Ω} (hB : AEMeasurable B P) :
    HasFinitePosLogMoment id (P.map B) ↔ HasFinitePosLogMoment B P := by
  have h1 : (∀ᵐ x ∂P.map B, 0 ≤ x) ↔ ∀ᵐ ω ∂P, 0 ≤ B ω := ae_map_iff hB measurableSet_Ici
  have hm : Measurable (fun x : ℝ ↦ ENNReal.ofReal (max (Real.log x) 0)) :=
    (Real.measurable_log.max measurable_const).ennreal_ofReal
  simp only [hasFinitePosLogMoment_iff, id_eq, h1, lintegral_map' hm.aemeasurable hB]

/-- Invariance of `HasFinitePosLogMoment` under `IdentDistrib`. -/
theorem IdentDistrib.hasFinitePosLogMoment_iff {B₁ : Ω → ℝ} {B₂ : Ω' → ℝ} {P₁ : Measure Ω}
    {P₂ : Measure Ω'} (h : IdentDistrib B₁ B₂ P₁ P₂) :
    HasFinitePosLogMoment B₁ P₁ ↔ HasFinitePosLogMoment B₂ P₂ := by
  rw [← hasFinitePosLogMoment_id_map_iff h.aemeasurable_fst, h.map_eq,
    hasFinitePosLogMoment_id_map_iff h.aemeasurable_snd]

/-- If `0 ≤ A ≤ 1` a.e. on a probability space and `P {A < 1} ≠ 0`, then `HasNegLogDrift A P`. -/
theorem hasNegLogDrift_of_ae_nonneg_le_one {A : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hA_meas : AEMeasurable A P) (hA : ∀ᵐ ω ∂P, 0 ≤ A ω ∧ A ω ≤ 1)
    (hA_lt : P {ω | A ω < 1} ≠ 0) :
    HasNegLogDrift A P := by
  have hlog_pos_zero : (fun ω ↦ ENNReal.ofReal (Real.log (A ω))) =ᵐ[P] 0 := by
    filter_upwards [hA] with ω ⟨h0, h1⟩
    rcases eq_or_lt_of_le h0 with h_eq | _h_pos
    · simp [← h_eq]
    · exact ENNReal.ofReal_eq_zero.2 (Real.log_nonpos h0 h1)
  have hlint_zero : ∫⁻ ω, ENNReal.ofReal (Real.log (A ω)) ∂P = 0 := by
    simp [lintegral_congr_ae hlog_pos_zero]
  refine ⟨hA.mono fun _ h ↦ h.1, hlint_zero ▸ ENNReal.zero_lt_top, ?_⟩
  by_cases h0 : P {ω | A ω = 0} ≠ 0
  · exact Or.inl h0
  · push Not at h0
    refine Or.inr ?_
    rw [hlint_zero, pos_iff_ne_zero]
    have hae_pos : ∀ᵐ ω ∂P, 0 < A ω := by
      have hae_ne : ∀ᵐ ω ∂P, A ω ≠ 0 := by rw [ae_iff]; simpa using h0
      filter_upwards [hA, hae_ne] with ω ⟨hnn, _⟩ hne using lt_of_le_of_ne hnn hne.symm
    have hset_eq : ({ω | 0 < A ω} : Set Ω) =ᵐ[P] univ := by
      filter_upwards [hae_pos] with ω hω; simp [hω]
    rw [Measure.restrict_congr_set hset_eq, Measure.restrict_univ]
    intro h_eq_zero
    have hg_zero : (fun ω ↦ ENNReal.ofReal (-Real.log (A ω))) =ᵐ[P] 0 :=
      (lintegral_eq_zero_iff'
        ((Real.measurable_log.neg.ennreal_ofReal).comp_aemeasurable hA_meas)).mp h_eq_zero
    refine hA_lt (measure_mono_null (t := {ω | ¬ (0 < A ω ∧ ENNReal.ofReal (-Real.log (A ω)) = 0)})
      (fun ω hlt ⟨hpos, hzero⟩ ↦ ?_) ?_)
    · linarith [ENNReal.ofReal_eq_zero.1 hzero, Real.log_neg hpos hlt]
    · rw [← ae_iff]; filter_upwards [hae_pos, hg_zero] with ω hpos hzero using ⟨hpos, hzero⟩

/-- Any a.e.-measurable `A` on a probability space with `A ∈ [0, 1)` a.e. has `HasNegLogDrift`. -/
theorem hasNegLogDrift_of_ae_mem_Ico_zero_one {A : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hA_meas : AEMeasurable A P) (hA : ∀ᵐ ω ∂P, A ω ∈ Set.Ico (0 : ℝ) 1) :
    HasNegLogDrift A P := by
  refine hasNegLogDrift_of_ae_nonneg_le_one hA_meas (hA.mono fun _ h ↦ ⟨h.1, h.2.le⟩) fun h0 ↦ ?_
  have hcompl : P {ω | A ω < 1}ᶜ = 0 := ae_iff.mp (hA.mono fun _ h ↦ h.2)
  have huniv : P univ ≤ P {ω | A ω < 1} + P {ω | A ω < 1}ᶜ := by
    simpa only [union_compl_self] using measure_union_le {ω | A ω < 1} {ω | A ω < 1}ᶜ
  simp [h0, hcompl] at huniv

/-- When `0 < A` a.e. and `Real.log ∘ A` is `P`-integrable, `HasNegLogDrift A P` is equivalent to
`∫ ω, Real.log (A ω) ∂P < 0`. -/
theorem hasNegLogDrift_iff_integral_log_neg {A : Ω → ℝ} {P : Measure Ω}
    (hA_pos : ∀ᵐ ω ∂P, 0 < A ω) (hInt : Integrable (fun ω ↦ Real.log (A ω)) P) :
    HasNegLogDrift A P ↔ ∫ ω, Real.log (A ω) ∂P < 0 := by
  have h0_null : P {ω | A ω = 0} = 0 :=
    measure_mono_null (t := {ω | ¬ 0 < A ω})
      (fun ω hω hpos ↦ by rw [Set.mem_ofPred_eq] at hω; linarith) (ae_iff.mp hA_pos)
  have hset_eq : ({ω | 0 < A ω} : Set Ω) =ᵐ[P] univ := by
    filter_upwards [hA_pos] with ω hω; simp [hω]
  have hpos_lt := lintegral_ofReal_le_lintegral_eNorm (fun ω ↦ Real.log (A ω)) |>.trans_lt hInt.2
  have hneg_lt :=
    lintegral_ofReal_le_lintegral_eNorm (fun ω ↦ -Real.log (A ω)) |>.trans_lt hInt.neg.2
  rw [hasNegLogDrift_iff, Measure.restrict_congr_set hset_eq, Measure.restrict_univ,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hInt]
  simp only [hA_pos.mono fun _ h ↦ h.le, hpos_lt, h0_null, ne_eq, not_true_eq_false, false_or,
    true_and, sub_neg]
  exact (ENNReal.toReal_lt_toReal hpos_lt.ne hneg_lt.ne).symm

end LogDrift

/-! ### 4. Existence, Uniqueness, Series Representation, and Weak Convergence -/

section ExistenceUniqueness

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma ae_exists_eq_zero_of_prob_zero_ne_zero [IsProbabilityMeasure P]
    {A : Ω → ℝ} {Aseq : ℕ → Ω → ℝ} (hA : AEMeasurable A P) (hp : P {ω | A ω = 0} ≠ 0)
    (hIndep : iIndepFun Aseq P) (hIdent : ∀ j, IdentDistrib (Aseq j) A P P) :
    ∀ᵐ ω ∂P, ∃ j : ℕ, Aseq j ω = 0 := by
  rw [ae_iff]; push Not
  let μA := P.map A
  have hμA_zero : μA {(0 : ℝ)} ≠ 0 := by
    rwa [Measure.map_apply_of_aemeasurable hA (measurableSet_singleton 0)]
  have hμA_compl_lt : μA ({(0 : ℝ)}ᶜ) < 1 := by
    rw [prob_compl_eq_one_sub (measurableSet_singleton 0)]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hμA_zero
  have hbound : ∀ n : ℕ, P {ω | ∀ j, Aseq j ω ≠ 0} ≤ (μA ({(0 : ℝ)}ᶜ)) ^ n := fun n ↦ by
    have hm : ∀ i : Fin n, AEMeasurable (Aseq i.1) P := fun i ↦ (hIdent i.1).aemeasurable_fst
    have hpi : P.map (fun ω (i : Fin n) ↦ Aseq i.1 ω) = Measure.pi (fun _ : Fin n ↦ μA) := by
      rw [(hIndep.precomp Fin.val_injective).map_fun_eq_pi_map hm]
      congr 1; funext i; exact (hIdent i.1).map_eq
    have hsub : {ω | ∀ j, Aseq j ω ≠ 0} ⊆
        (fun ω (i : Fin n) ↦ Aseq i.1 ω) ⁻¹' (Set.univ.pi fun _ : Fin n ↦ ({(0 : ℝ)}ᶜ)) :=
      fun ω hω ↦ by rw [Set.mem_preimage, Set.mem_pi]; exact fun i _ ↦ hω i.1
    calc P {ω | ∀ j, Aseq j ω ≠ 0}
      _ ≤ P ((fun ω (i : Fin n) ↦ Aseq i.1 ω) ⁻¹' (Set.univ.pi fun _ : Fin n ↦ ({(0 : ℝ)}ᶜ))) :=
        measure_mono hsub
      _ = (P.map (fun ω (i : Fin n) ↦ Aseq i.1 ω)) (Set.univ.pi fun _ : Fin n ↦ ({(0 : ℝ)}ᶜ)) := by
        rw [Measure.map_apply_of_aemeasurable (aemeasurable_pi_iff.2 hm)
          (.univ_pi fun _ ↦ (measurableSet_singleton 0).compl)]
      _ = (μA ({(0 : ℝ)}ᶜ)) ^ n := by rw [hpi, Measure.pi_pi]; simp
  exact nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hμA_compl_lt) hbound)

private lemma ae_eventually_sum_log_le_neg_mul [IsProbabilityMeasure P]
    {A : Ω → ℝ} {Aseq : ℕ → Ω → ℝ} (hA : AEMeasurable A P) (hDrift : HasNegLogDrift A P)
    (h0 : P {ω | A ω = 0} = 0) (hIndep : iIndepFun Aseq P)
    (hIdent : ∀ j, IdentDistrib (Aseq j) A P P) :
    ∃ c > (0 : ℝ), ∀ᵐ ω ∂P, (∀ j, 0 < Aseq j ω) ∧
      ∀ᶠ n : ℕ in atTop, ∑ j ∈ Finset.range n, Real.log (Aseq j ω) ≤ -c * n := by
  have hA_pos : ∀ᵐ ω ∂P, 0 < A ω := by
    have hne : ∀ᵐ ω ∂P, A ω ≠ 0 := by rw [ae_iff]; simpa using h0
    filter_upwards [hDrift.1, hne] with ω hnn hne' using lt_of_le_of_ne hnn hne'.symm
  have hAseq_pos : ∀ᵐ ω ∂P, ∀ j, 0 < Aseq j ω :=
    ae_all_iff.2 fun j ↦ (hIdent j).symm.ae_snd measurableSet_Ioi hA_pos
  have hset_eq : ({ω | 0 < A ω} : Set Ω) =ᵐ[P] univ := by
    filter_upwards [hA_pos] with ω hω; simp [hω]
  have hlt : ∫⁻ ω, ENNReal.ofReal (Real.log (A ω)) ∂P <
      ∫⁻ ω, ENNReal.ofReal (-Real.log (A ω)) ∂P := by
    have h3 := hDrift.2.2.resolve_left (by simp [h0])
    rwa [Measure.restrict_congr_set hset_eq, Measure.restrict_univ] at h3
  let lp : ℝ → ℝ := fun x ↦ max (Real.log x) 0
  let lm : ℝ → ℝ := fun x ↦ max (-Real.log x) 0
  have hlp_meas : Measurable lp := Real.measurable_log.max measurable_const
  have hlm_meas : Measurable lm := Real.measurable_log.neg.max measurable_const
  have hsub_log : ∀ x : ℝ, lp x - lm x = Real.log x := fun x ↦ by
    simp only [lp, lm, max_def]; split_ifs <;> linarith
  have hofReal_lp : ∀ x : ℝ, ENNReal.ofReal (lp x) = ENNReal.ofReal (Real.log x) := fun x ↦ by
    dsimp only [lp]; rw [ENNReal.ofReal_max]; simp
  have hofReal_lm : ∀ x : ℝ, ENNReal.ofReal (lm x) = ENNReal.ofReal (-Real.log x) := fun x ↦ by
    dsimp only [lm]; rw [ENNReal.ofReal_max]; simp
  have hint_lpA : Integrable (fun ω ↦ lp (A ω)) P := by
    refine ⟨(hlp_meas.comp_aemeasurable hA).aestronglyMeasurable, ?_⟩
    have hnn : 0 ≤ᵐ[P] fun ω ↦ lp (A ω) := ae_of_all _ fun _ ↦ le_max_right _ _
    rw [hasFiniteIntegral_iff_ofReal hnn]
    simpa only [hofReal_lp] using hDrift.2.1
  have hid_lp : ∀ j, IdentDistrib (fun ω ↦ lp (Aseq j ω)) (fun ω ↦ lp (A ω)) P P :=
    fun j ↦ (hIdent j).comp hlp_meas
  have hid_lm : ∀ j, IdentDistrib (fun ω ↦ lm (Aseq j ω)) (fun ω ↦ lm (A ω)) P P :=
    fun j ↦ (hIdent j).comp hlm_meas
  have hint_lp0 : Integrable (fun ω ↦ lp (Aseq 0 ω)) P := (hid_lp 0).integrable_iff.mpr hint_lpA
  have hslln_lp : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range n, lp (Aseq j ω)) / n)
      atTop (𝓝 (∫ ω', lp (Aseq 0 ω') ∂P)) :=
    strong_law_ae_real (fun j ↦ lp ∘ Aseq j) hint_lp0
      (fun i j hij ↦ (hIndep.comp (fun _ ↦ lp) fun _ ↦ hlp_meas).indepFun hij)
      (fun j ↦ (hid_lp j).trans (hid_lp 0).symm)
  by_cases hneg_top : ∫⁻ ω, ENNReal.ofReal (-Real.log (A ω)) ∂P = ⊤
  · refine ⟨1, zero_lt_one, ?_⟩
    have hlm0_top : ∫⁻ ω, ENNReal.ofReal (lm (Aseq 0 ω)) ∂P = ⊤ := by
      have heq := lintegral_map' hlm_meas.ennreal_ofReal.aemeasurable (hIdent 0).aemeasurable_fst
      have heqA := lintegral_map' hlm_meas.ennreal_ofReal.aemeasurable hA
      rw [← heq, (hIdent 0).map_eq, heqA]; simpa only [hofReal_lm] using hneg_top
    have hslln_lm : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range n, lm (Aseq j ω)) / n)
        atTop atTop :=
      TauCeti.Probability.strong_law_ae_real_of_lintegral_eq_top (fun j ω ↦ lm (Aseq j ω))
        (fun i j hij ↦ (hIndep.comp (fun _ ↦ lm) fun _ ↦ hlm_meas).indepFun hij)
        (fun j ↦ (hid_lm j).trans (hid_lm 0).symm)
        (by
          rw [lintegral_congr fun _ ↦
            ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (le_max_right _ _))]
          simp)
        hlm0_top
    filter_upwards [hAseq_pos, hslln_lp, hslln_lm] with ω hpos hlim_p hlim_m
    refine ⟨hpos, ?_⟩
    let m0 := ∫ ω', lp (Aseq 0 ω') ∂P
    filter_upwards [Ici_mem_atTop 1, hlim_p.eventually (gt_mem_nhds (by linarith : m0 < m0 + 1)),
      hlim_m.eventually_gt_atTop (m0 + 2)] with n hn hp_lt hm_gt
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hdiff : (∑ j ∈ Finset.range n, Real.log (Aseq j ω)) / n < -1 := by
      simp_rw [← hsub_log, Finset.sum_sub_distrib, sub_div]; linarith
    linarith [(div_lt_iff₀ hn_pos).mp hdiff]
  · have hneg_lt : ∫⁻ ω, ENNReal.ofReal (-Real.log (A ω)) ∂P < ⊤ := lt_top_iff_ne_top.mpr hneg_top
    have hint_lmA : Integrable (fun ω ↦ lm (A ω)) P := by
      refine ⟨(hlm_meas.comp_aemeasurable hA).aestronglyMeasurable, ?_⟩
      have hnn : 0 ≤ᵐ[P] fun ω ↦ lm (A ω) := ae_of_all _ fun _ ↦ le_max_right _ _
      rw [hasFiniteIntegral_iff_ofReal hnn]
      simpa only [hofReal_lm] using hneg_lt
    have hint_lm0 : Integrable (fun ω ↦ lm (Aseq 0 ω)) P := (hid_lm 0).integrable_iff.mpr hint_lmA
    have hslln_lm : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range n, lm (Aseq j ω)) / n)
        atTop (𝓝 (∫ ω', lm (Aseq 0 ω') ∂P)) :=
      strong_law_ae_real (fun j ↦ lm ∘ Aseq j) hint_lm0
        (fun i j hij ↦ (hIndep.comp (fun _ ↦ lm) fun _ ↦ hlm_meas).indepFun hij)
        (fun j ↦ (hid_lm j).trans (hid_lm 0).symm)
    have hmean_lt : ∫ ω', lp (Aseq 0 ω') ∂P < ∫ ω', lm (Aseq 0 ω') ∂P := by
      rw [(hid_lp 0).integral_eq, (hid_lm 0).integral_eq,
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (le_max_right _ _ : 0 ≤ lp _))
          hint_lpA.aestronglyMeasurable,
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (le_max_right _ _ : 0 ≤ lm _))
          hint_lmA.aestronglyMeasurable]
      rw [lintegral_congr fun ω ↦ hofReal_lp (A ω), lintegral_congr fun ω ↦ hofReal_lm (A ω)]
      exact (ENNReal.toReal_lt_toReal hDrift.2.1.ne hneg_lt.ne).mpr hlt
    let c := (∫ ω', lm (Aseq 0 ω') ∂P - ∫ ω', lp (Aseq 0 ω') ∂P) / 2
    refine ⟨c, by dsimp [c]; linarith, ?_⟩
    filter_upwards [hAseq_pos, hslln_lp, hslln_lm] with ω hpos hlim_p hlim_m
    refine ⟨hpos, ?_⟩
    have hev := (hlim_p.sub hlim_m).eventually (gt_mem_nhds (show
        ∫ ω', lp (Aseq 0 ω') ∂P - ∫ ω', lm (Aseq 0 ω') ∂P < -c by dsimp [c]; linarith))
    filter_upwards [Ici_mem_atTop 1, hev] with n hn hlt_n
    have hdiff : (∑ j ∈ Finset.range n, Real.log (Aseq j ω)) / n < -c := by
      have hsum_eq : ∑ j ∈ Finset.range n, Real.log (Aseq j ω) =
          ∑ j ∈ Finset.range n, lp (Aseq j ω) - ∑ j ∈ Finset.range n, lm (Aseq j ω) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ (hsub_log _).symm
      rw [hsum_eq, sub_div]; exact hlt_n
    exact ((div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp hdiff).le

/-- Under `HasNegLogDrift A P`, partial products `∏ j < n, Aseq j ω` of i.i.d. copies of `A`
converge almost surely to `0`. -/
theorem ae_tendsto_prod_zero_of_hasNegLogDrift [IsProbabilityMeasure P]
    {A : Ω → ℝ} {Aseq : ℕ → Ω → ℝ} (hA : AEMeasurable A P) (hDrift : HasNegLogDrift A P)
    (hIndep : iIndepFun Aseq P) (hIdent : ∀ j, IdentDistrib (Aseq j) A P P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∏ j ∈ Finset.range n, Aseq j ω) atTop (𝓝 0) := by
  by_cases h0 : P {ω | A ω = 0} ≠ 0
  · filter_upwards [ae_exists_eq_zero_of_prob_zero_ne_zero hA h0 hIndep hIdent] with ω ⟨j₀, hj₀⟩
    exact tendsto_atTop_of_eventually_const (i₀ := j₀ + 1) fun n hn ↦
      Finset.prod_eq_zero (Finset.mem_range.mpr hn) hj₀
  · push Not at h0
    obtain ⟨c, hc_pos, hae⟩ := ae_eventually_sum_log_le_neg_mul hA hDrift h0 hIndep hIdent
    filter_upwards [hae] with ω ⟨hpos, hev⟩
    have hexp_lim : Tendsto (fun n : ℕ ↦ Real.exp (-c * n)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      exact (tendsto_neg_atTop_atBot.comp
        (Filter.Tendsto.const_mul_atTop hc_pos tendsto_natCast_atTop_atTop)).congr
        fun n ↦ by simp [neg_mul]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim
      (Eventually.of_forall fun n ↦ Finset.prod_nonneg fun j _ ↦ (hpos j).le) ?_
    filter_upwards [hev] with n hn
    rw [show ∏ j ∈ Finset.range n, Aseq j ω =
        Real.exp (∑ j ∈ Finset.range n, Real.log (Aseq j ω)) by
      rw [Real.exp_sum]; exact Finset.prod_congr rfl fun j _ ↦ (Real.exp_log (hpos j)).symm]
    exact Real.exp_le_exp.mpr hn

/-- Under `HasNegLogDrift A P` and `HasFinitePosLogMoment B P`, the perpetuity series for an i.i.d.
sequence `(Aseq, Bseq)` of copies of `(A, B)` is almost surely summable in `ℝ`. -/
theorem ae_summable_perpetuity_of_hasNegLogDrift [IsProbabilityMeasure P]
    {A B : Ω → ℝ} {Aseq Bseq : ℕ → Ω → ℝ}
    (hA : AEMeasurable A P) (hB : AEMeasurable B P)
    (hDrift : HasNegLogDrift A P) (hMom : HasFinitePosLogMoment B P)
    (hIndep : iIndepFun (fun k ω ↦ (Aseq k ω, Bseq k ω)) P)
    (hIdent : ∀ k, IdentDistrib (fun ω ↦ (Aseq k ω, Bseq k ω)) (fun ω ↦ (A ω, B ω)) P P) :
    ∀ᵐ ω ∂P, Summable (fun k : ℕ ↦ Bseq k ω * ∏ j ∈ Finset.range k, Aseq j ω) := by
  have hIndepA : iIndepFun Aseq P := hIndep.comp (fun _ ↦ Prod.fst) fun _ ↦ measurable_fst
  have hIdentA : ∀ j, IdentDistrib (Aseq j) A P P := fun j ↦ (hIdent j).comp measurable_fst
  have hIdentB : ∀ k, IdentDistrib (Bseq k) B P P := fun k ↦ (hIdent k).comp measurable_snd
  by_cases h0 : P {ω | A ω = 0} ≠ 0
  · filter_upwards [ae_exists_eq_zero_of_prob_zero_ne_zero hA h0 hIndepA hIdentA] with ω ⟨j₀, hj₀⟩
    refine summable_of_ne_finset_zero (s := Finset.range (j₀ + 1)) fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr hk) hj₀, mul_zero]
  · push Not at h0
    obtain ⟨c, hc_pos, haeA⟩ := ae_eventually_sum_log_le_neg_mul hA hDrift h0 hIndepA hIdentA
    have hB_nn : ∀ᵐ ω ∂P, ∀ k, 0 ≤ Bseq k ω :=
      ae_all_iff.2 fun k ↦ (hIdentB k).symm.ae_snd measurableSet_Ici hMom.1
    let g : ℝ → ℝ := fun x ↦ (2 / c) * max (Real.log x) 0
    have hg_meas : Measurable g := measurable_const.mul (Real.measurable_log.max measurable_const)
    have hY_int : Integrable (fun ω ↦ g (B ω)) P := by
      have hm0 : Integrable (fun ω ↦ max (Real.log (B ω)) 0) P :=
        ⟨((Real.measurable_log.max measurable_const).comp_aemeasurable hB).aestronglyMeasurable,
          (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ le_max_right _ _)).mpr hMom.2⟩
      exact hm0.const_mul (2 / c)
    have htsum_B : (∑' k : ℕ, P {ω | (k : ℝ) < g (B ω)}) < ⊤ := by
      let _ : MeasureSpace Ω := ⟨P⟩
      exact tsum_prob_mem_Ioi_lt_top hY_int (fun _ ↦ mul_nonneg (by positivity) (le_max_right _ _))
    have htsum_seq : (∑' k : ℕ, P {ω | (k : ℝ) < g (Bseq k ω)}) < ⊤ := by
      have heq : ∀ k : ℕ, P {ω | (k : ℝ) < g (Bseq k ω)} = P {ω | (k : ℝ) < g (B ω)} := fun k ↦ by
        have hid_g := (hIdentB k).comp hg_meas
        change P ((g ∘ Bseq k) ⁻¹' Ioi (k : ℝ)) = P ((g ∘ B) ⁻¹' Ioi (k : ℝ))
        rw [← Measure.map_apply_of_aemeasurable hid_g.aemeasurable_fst measurableSet_Ioi,
          ← Measure.map_apply_of_aemeasurable hid_g.aemeasurable_snd measurableSet_Ioi,
          hid_g.map_eq]
      simpa only [heq] using htsum_B
    have hbc : ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop, g (Bseq k ω) ≤ k := by
      have hae_not : ∀ᵐ ω ∂P, ω ∉ limsup (fun k : ℕ ↦ {ω' | (k : ℝ) < g (Bseq k ω')}) atTop := by
        rw [ae_iff]; simpa using measure_limsup_atTop_eq_zero htsum_seq.ne
      filter_upwards [hae_not] with ω hω
      rw [mem_limsup_iff_frequently_mem, Filter.not_frequently] at hω
      filter_upwards [hω] with k hk using not_lt.mp hk
    filter_upwards [haeA, hB_nn, hbc] with ω ⟨hposA, hevA⟩ hnnB hevB
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hevA.and hevB)
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le
      (fun m ↦ mul_nonneg (hnnB _) (Finset.prod_nonneg fun j _ ↦ (hposA j).le)) (fun m ↦ ?_)
      ((summable_geometric_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (by linarith : -(c / 2) < 0))).mul_left (Real.exp (-(c / 2)) ^ N))
    obtain ⟨hA_m, hB_m⟩ := hN (m + N) (Nat.le_add_left N m)
    have hB_exp : Bseq (m + N) ω ≤ Real.exp ((c / 2) * (m + N : ℕ)) := by
      have hmax_le : max (Real.log (Bseq (m + N) ω)) 0 ≤ (c / 2) * (m + N : ℕ) := by
        dsimp only [g] at hB_m
        have h1 := (le_div_iff₀' (by positivity : (0 : ℝ) < 2 / c)).mpr hB_m
        linarith [show ((m + N : ℕ) : ℝ) / (2 / c) = (c / 2) * (m + N : ℕ) by field_simp]
      by_cases hb1 : Bseq (m + N) ω ≤ 1
      · exact hb1.trans (Real.one_le_exp (by positivity))
      · push Not at hb1
        rw [← Real.exp_log (by linarith : 0 < Bseq (m + N) ω)]
        exact Real.exp_le_exp.mpr ((le_max_left _ _).trans hmax_le)
    have hA_exp : ∏ j ∈ Finset.range (m + N), Aseq j ω ≤ Real.exp (-c * (m + N : ℕ)) := by
      rw [show ∏ j ∈ Finset.range (m + N), Aseq j ω =
          Real.exp (∑ j ∈ Finset.range (m + N), Real.log (Aseq j ω)) by
        rw [Real.exp_sum]; exact Finset.prod_congr rfl fun j _ ↦ (Real.exp_log (hposA j)).symm]
      exact Real.exp_le_exp.mpr hA_m
    calc Bseq (m + N) ω * ∏ j ∈ Finset.range (m + N), Aseq j ω
      _ ≤ Real.exp ((c / 2) * (m + N : ℕ)) * Real.exp (-c * (m + N : ℕ)) :=
        mul_le_mul hB_exp hA_exp (Finset.prod_nonneg fun j _ ↦ (hposA j).le) (Real.exp_nonneg _)
      _ = Real.exp (-(c / 2)) ^ N * Real.exp (-(c / 2)) ^ m := by
        rw [← Real.exp_add, ← pow_add, Nat.add_comm N m, ← Real.exp_nat_mul]; push_cast; ring_nf

/-- Canonical perpetuity law associated with `μAB` on `ℝ × ℝ`, defined as the pushforward of
`Measure.infinitePi (fun _ : ℕ ↦ μAB)` under `perpetuitySeries`. -/
def perpetuityLaw (μAB : Measure (ℝ × ℝ)) : Measure ℝ :=
  (Measure.infinitePi fun _ : ℕ ↦ μAB).map
    (perpetuitySeries (fun k z ↦ (z k).1) (fun k z ↦ (z k).2))

/-- Definitional unfolding of `perpetuityLaw`. -/
theorem perpetuityLaw_def (μAB : Measure (ℝ × ℝ)) :
    perpetuityLaw μAB = (Measure.infinitePi fun _ : ℕ ↦ μAB).map
      (perpetuitySeries (fun k z ↦ (z k).1) (fun k z ↦ (z k).2)) := by rfl

instance isProbabilityMeasure_perpetuityLaw (μAB : Measure (ℝ × ℝ)) [IsProbabilityMeasure μAB] :
    IsProbabilityMeasure (perpetuityLaw μAB) := by rw [perpetuityLaw_def]; infer_instance

/-- When `μAB` is supported on `[0, ∞) × [0, ∞)` a.e., `perpetuityLaw μAB` assigns zero mass to
`(-∞, 0)`. -/
theorem perpetuityLaw_Iio_zero_of_ae_nonneg (μAB : Measure (ℝ × ℝ)) [IsProbabilityMeasure μAB]
    (hA : ∀ᵐ p ∂μAB, 0 ≤ p.1) (hB : ∀ᵐ p ∂μAB, 0 ≤ p.2) :
    perpetuityLaw μAB (Iio 0) = 0 := by
  let Q := Measure.infinitePi fun _ : ℕ ↦ μAB
  have hS_meas : Measurable (perpetuitySeries (fun k (z : ℕ → ℝ × ℝ) ↦ (z k).1)
      (fun k z ↦ (z k).2)) := measurable_perpetuitySeries
    (fun k ↦ measurable_fst.comp (measurable_pi_apply k))
    (fun k ↦ measurable_snd.comp (measurable_pi_apply k))
  rw [perpetuityLaw_def, Measure.map_apply hS_meas measurableSet_Iio]
  have hae : ∀ᵐ z ∂Q, ∀ k : ℕ, 0 ≤ (z k).1 ∧ 0 ≤ (z k).2 := by
    rw [ae_all_iff]; intro k
    have hidk : IdentDistrib (fun z : ℕ → ℝ × ℝ ↦ z k) id Q μAB :=
      ⟨(measurable_pi_apply k).aemeasurable, measurable_id.aemeasurable,
        (Measure.infinitePi_map_eval _ k).trans Measure.map_id.symm⟩
    exact (hidk.symm.ae_snd (measurableSet_le measurable_const measurable_fst) hA).and
      (hidk.symm.ae_snd (measurableSet_le measurable_const measurable_snd) hB)
  refine measure_mono_null (t := {z | ¬ ∀ k : ℕ, 0 ≤ (z k).1 ∧ 0 ≤ (z k).2}) (fun z hz hall ↦ ?_)
    (ae_iff.mp hae)
  rw [mem_preimage, mem_Iio, perpetuitySeries_def] at hz
  exact hz.not_ge (tsum_nonneg fun k ↦
    mul_nonneg (hall k).2 (Finset.prod_nonneg fun j _ ↦ (hall j).1))

/-- Under `HasNegLogDrift` and `HasFinitePosLogMoment`, `perpetuityLaw μAB` is supported on
`[0, ∞)`. -/
theorem perpetuityLaw_Iio_zero (μAB : Measure (ℝ × ℝ)) [IsProbabilityMeasure μAB]
    (hDrift : HasNegLogDrift Prod.fst μAB) (hMom : HasFinitePosLogMoment Prod.snd μAB) :
    perpetuityLaw μAB (Iio 0) = 0 :=
  perpetuityLaw_Iio_zero_of_ae_nonneg μAB hDrift.1 hMom.1

/-- Under `HasNegLogDrift` and `HasFinitePosLogMoment`, `perpetuityLaw μAB` satisfies
`IsPerpetuityLaw μAB (perpetuityLaw μAB)`. -/
theorem isPerpetuityLaw_perpetuityLaw (μAB : Measure (ℝ × ℝ)) [IsProbabilityMeasure μAB]
    (hDrift : HasNegLogDrift Prod.fst μAB) (hMom : HasFinitePosLogMoment Prod.snd μAB) :
    IsPerpetuityLaw μAB (perpetuityLaw μAB) := by
  let Q := Measure.infinitePi fun _ : ℕ ↦ μAB
  let A_can : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun k z ↦ (z k).1
  let B_can : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun k z ↦ (z k).2
  let S := perpetuitySeries A_can B_can
  have hS_meas : Measurable S := measurable_perpetuitySeries
    (fun k ↦ measurable_fst.comp (measurable_pi_apply k))
    (fun k ↦ measurable_snd.comp (measurable_pi_apply k))
  let θ : (ℕ → ℝ × ℝ) → (ℕ → ℝ × ℝ) := fun z m ↦ z (m + 1)
  have hθ_meas : Measurable θ := measurable_pi_iff.2 fun m ↦ measurable_pi_apply (m + 1)
  have hIndep_can : iIndepFun (fun k z ↦ (A_can k z, B_can k z)) Q :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μAB)
  have hIdent_can : ∀ k, IdentDistrib (fun z ↦ (A_can k z, B_can k z))
      (fun z ↦ (A_can 0 z, B_can 0 z)) Q Q :=
    fun k ↦ Measure.identDistrib_eval_infinitePi μAB k 0
  have hid0 : IdentDistrib (fun z : ℕ → ℝ × ℝ ↦ z 0) id Q μAB :=
    ⟨(measurable_pi_apply 0).aemeasurable, measurable_id.aemeasurable,
      (Measure.infinitePi_map_eval _ 0).trans Measure.map_id.symm⟩
  have hSum : ∀ᵐ z ∂Q, Summable (fun k : ℕ ↦ B_can k z * ∏ j ∈ Finset.range k, A_can j z) :=
    ae_summable_perpetuity_of_hasNegLogDrift
      (measurable_fst.comp (measurable_pi_apply 0)).aemeasurable
      (measurable_snd.comp (measurable_pi_apply 0)).aemeasurable
      ((IdentDistrib.hasNegLogDrift_iff (hid0.comp measurable_fst)).mpr hDrift)
      ((IdentDistrib.hasFinitePosLogMoment_iff (hid0.comp measurable_snd)).mpr hMom)
      hIndep_can hIdent_can
  have hae_rec : S =ᵐ[Q] fun z ↦ A_can 0 z * S (θ z) + B_can 0 z := by
    filter_upwards [hSum] with z hz
    dsimp only [S, perpetuitySeries, A_can, B_can, θ]
    rw [hz.tsum_eq_zero_add, Finset.range_zero, Finset.prod_empty, mul_one]
    have hshift : ∀ m : ℕ, (z (m + 1)).2 * ∏ j ∈ Finset.range (m + 1), (z j).1 =
        (z 0).1 * ((z (m + 1)).2 * ∏ j ∈ Finset.range m, (z (j + 1)).1) := fun m ↦ by
      rw [Finset.prod_range_succ']; ring
    rw [tsum_congr hshift, tsum_mul_left]; ring
  have hdisj : Disjoint (Set.range (fun _ : Unit ↦ (0 : ℕ))) (Set.range Nat.succ) := by
    rw [Set.disjoint_left]; rintro _ ⟨⟨⟩, rfl⟩ ⟨m, hm⟩; exact Nat.succ_ne_zero m hm
  have hpair_unit := TauCeti.Probability.infinitePi_map_pair_comp (fun _ : ℕ ↦ μAB)
    Nat.succ_injective hdisj
  let eu : (Unit → ℝ × ℝ) → ℝ × ℝ := fun u ↦ u ()
  have heu : Measurable eu := measurable_pi_apply ()
  have hmap_u : (Q.map fun z (_ : Unit) ↦ z 0).map eu = μAB := by
    rw [Measure.map_map heu (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply 0)]
    exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ μAB) 0
  have hmap_pair : Q.map (fun z ↦ (z 0, S (θ z))) = μAB.prod (perpetuityLaw μAB) := by
    change Q.map (Prod.map eu S ∘ fun z ↦ (fun _ : Unit ↦ z 0, θ z)) = _
    rw [← Measure.map_map (heu.prodMap hS_meas)
      ((measurable_pi_iff.2 fun _ ↦ measurable_pi_apply 0).prodMk hθ_meas),
      hpair_unit, ← Measure.map_prod_map _ _ heu hS_meas, hmap_u, perpetuityLaw_def]
  refine ⟨inferInstance, inferInstance, ?_⟩
  let φ : (ℝ × ℝ) × ℝ → ℝ := fun p ↦ p.1.1 * p.2 + p.1.2
  have hφ : Measurable φ := by fun_prop
  calc perpetuityLaw μAB
    _ = Q.map (fun z ↦ A_can 0 z * S (θ z) + B_can 0 z) := Measure.map_congr hae_rec
    _ = (Q.map (fun z ↦ (z 0, S (θ z)))).map φ :=
      (Measure.map_map hφ ((measurable_pi_apply 0).prodMk (hS_meas.comp hθ_meas))).symm
    _ = (μAB.prod (perpetuityLaw μAB)).map φ := by rw [hmap_pair]

/-- Weak convergence in `ProbabilityMeasure ℝ` of `affineRecursion Aseq Bseq X₀ n` to
`perpetuityLaw (P.map (fun ω ↦ (A ω, B ω)))` for any a.e.-measurable `X₀`. -/
theorem tendsto_probabilityMeasure_affineRecursion_perpetuityLaw [IsProbabilityMeasure P]
    {A B : Ω → ℝ} {Aseq Bseq : ℕ → Ω → ℝ} {X₀ : Ω → ℝ}
    (hA : AEMeasurable A P) (hB : AEMeasurable B P)
    (hDrift : HasNegLogDrift A P) (hMom : HasFinitePosLogMoment B P)
    (hIndep : iIndepFun (fun k ω ↦ (Aseq k ω, Bseq k ω)) P)
    (hIdent : ∀ k, IdentDistrib (fun ω ↦ (Aseq k ω, Bseq k ω)) (fun ω ↦ (A ω, B ω)) P P)
    (hX₀ : AEMeasurable X₀ P) :
    Tendsto (fun n ↦ (P.map (affineRecursion Aseq Bseq X₀ n)).toProbabilityMeasure) atTop
      (𝓝 (perpetuityLaw (P.map (fun ω ↦ (A ω, B ω)))).toProbabilityMeasure) := by
  have hAseq_m : ∀ k, AEMeasurable (Aseq k) P :=
    fun k ↦ measurable_fst.comp_aemeasurable (hIdent k).aemeasurable_fst
  have hBseq_m : ∀ k, AEMeasurable (Bseq k) P :=
    fun k ↦ measurable_snd.comp_aemeasurable (hIdent k).aemeasurable_fst
  have hProd := ae_tendsto_prod_zero_of_hasNegLogDrift hA hDrift
    (hIndep.comp (fun _ ↦ Prod.fst) fun _ ↦ measurable_fst)
    (fun j ↦ (hIdent j).comp measurable_fst)
  have hSum := ae_summable_perpetuity_of_hasNegLogDrift hA hB hDrift hMom hIndep hIdent
  have htd_part : TendstoInDistribution (perpetuityPartialSum Aseq Bseq) atTop
      (perpetuitySeries Aseq Bseq) (fun _ ↦ P) P :=
    tendstoInDistribution_of_ae_tendsto (aemeasurable_perpetuityPartialSum hAseq_m hBseq_m)
      (aemeasurable_perpetuitySeries hAseq_m hBseq_m)
      (hSum.mono fun _ hω ↦ hω.hasSum.tendsto_sum_nat)
  have hIdent0 : ∀ k, IdentDistrib (fun ω ↦ (Aseq k ω, Bseq k ω))
      (fun ω ↦ (Aseq 0 ω, Bseq 0 ω)) P P := fun k ↦ (hIdent k).trans (hIdent 0).symm
  have htd_zero : TendstoInDistribution (affineRecursion Aseq Bseq 0) atTop
      (perpetuitySeries Aseq Bseq) (fun _ ↦ P) P := by
    refine ⟨aemeasurable_affineRecursion hAseq_m hBseq_m aemeasurable_const,
      aemeasurable_perpetuitySeries hAseq_m hBseq_m, ?_⟩
    have heq_fn : (fun n : ℕ ↦ (⟨P.map (affineRecursion Aseq Bseq 0 n), inferInstance⟩ :
        ProbabilityMeasure ℝ)) =
        fun n ↦ ⟨P.map (perpetuityPartialSum Aseq Bseq n), inferInstance⟩ :=
      funext fun n ↦ Subtype.ext
        (identDistrib_affineRecursion_zero_perpetuityPartialSum hIndep hIdent0 n).map_eq
    rw [heq_fn]; exact htd_part.tendsto
  have hae_diff : ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ (affineRecursion Aseq Bseq X₀ n - affineRecursion Aseq Bseq 0 n) ω) atTop
      (𝓝 ((0 : Ω → ℝ) ω)) := by
    filter_upwards [hProd] with ω hω
    have hmul := hω.mul_const (X₀ ω); rw [zero_mul] at hmul
    refine hmul.congr fun n ↦ ?_
    have hsub := affineRecursion_sub_affineRecursion Aseq Bseq X₀ 0 n ω
    simp only [Pi.sub_apply, Pi.zero_apply, sub_zero] at hsub ⊢; exact hsub.symm
  have htd_X : TendstoInDistribution (affineRecursion Aseq Bseq X₀) atTop
      (perpetuitySeries Aseq Bseq) (fun _ ↦ P) P :=
    tendstoInDistribution_of_tendstoInMeasure_sub (affineRecursion Aseq Bseq X₀)
      (perpetuitySeries Aseq Bseq) htd_zero
      (tendstoInMeasure_of_tendsto_ae (fun n ↦
        ((aemeasurable_affineRecursion hAseq_m hBseq_m hX₀ n).sub
          (aemeasurable_affineRecursion hAseq_m hBseq_m aemeasurable_const n)).aestronglyMeasurable)
        hae_diff)
      (aemeasurable_affineRecursion hAseq_m hBseq_m hX₀)
  have hmap_series : P.map (perpetuitySeries Aseq Bseq) =
      perpetuityLaw (P.map (fun ω ↦ (A ω, B ω))) := by
    let W : Ω → ℕ → ℝ × ℝ := fun ω k ↦ (Aseq k ω, Bseq k ω)
    have hW_i : ∀ k, AEMeasurable (fun ω ↦ (Aseq k ω, Bseq k ω)) P :=
      fun k ↦ (hIdent k).aemeasurable_fst
    have hmapW : P.map W = Measure.infinitePi (fun _ : ℕ ↦ P.map (fun ω ↦ (A ω, B ω))) := by
      rw [hIndep.map_fun_eq_infinitePi_map₀' hW_i]
      congr 1; funext k; exact (hIdent k).map_eq
    have hS_can : Measurable (perpetuitySeries (fun k (z : ℕ → ℝ × ℝ) ↦ (z k).1)
        (fun k z ↦ (z k).2)) := measurable_perpetuitySeries
      (fun k ↦ measurable_fst.comp (measurable_pi_apply k))
      (fun k ↦ measurable_snd.comp (measurable_pi_apply k))
    change P.map (perpetuitySeries (fun k (z : ℕ → ℝ × ℝ) ↦ (z k).1) (fun k z ↦ (z k).2) ∘ W) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hS_can.aemeasurable (aemeasurable_pi_iff.2 hW_i),
      hmapW, ← perpetuityLaw_def]
  have hlim := htd_X.tendsto
  rwa [show (⟨P.map (perpetuitySeries Aseq Bseq), inferInstance⟩ : ProbabilityMeasure ℝ) =
      (perpetuityLaw (P.map (fun ω ↦ (A ω, B ω)))).toProbabilityMeasure from
    Subtype.ext hmap_series] at hlim

/-- Uniqueness of the perpetuity law under `HasNegLogDrift` and `HasFinitePosLogMoment`. -/
theorem IsPerpetuityLaw.eq_perpetuityLaw {μAB : Measure (ℝ × ℝ)} {μX : Measure ℝ}
    (hLaw : IsPerpetuityLaw μAB μX) (hDrift : HasNegLogDrift Prod.fst μAB)
    (hMom : HasFinitePosLogMoment Prod.snd μAB) :
    μX = perpetuityLaw μAB := by
  let _ : IsProbabilityMeasure μAB := hLaw.isProbabilityMeasure_left
  let _ : IsProbabilityMeasure μX := hLaw.isProbabilityMeasure_right
  let Q := Measure.infinitePi fun _ : ℕ ↦ μAB
  let Pstar := μX.prod Q
  let Aseq : ℕ → ℝ × (ℕ → ℝ × ℝ) → ℝ := fun k p ↦ (p.2 k).1
  let Bseq : ℕ → ℝ × (ℕ → ℝ × ℝ) → ℝ := fun k p ↦ (p.2 k).2
  have hsnd_Pstar : Pstar.map Prod.snd = Q := Measure.snd_prod
  have hAB_map : ∀ k, Pstar.map (fun p ↦ (Aseq k p, Bseq k p)) = μAB := fun k ↦ by
    change Pstar.map ((fun z : ℕ → ℝ × ℝ ↦ z k) ∘ Prod.snd) = μAB
    rw [← Measure.map_map (measurable_pi_apply k) measurable_snd, hsnd_Pstar,
      Measure.infinitePi_map_eval]
  have hSeq_indep : iIndepFun (fun k (p : ℝ × (ℕ → ℝ × ℝ)) ↦ (Aseq k p, Bseq k p)) Pstar := by
    have hm : ∀ k, Measurable (fun p : ℝ × (ℕ → ℝ × ℝ) ↦ (Aseq k p, Bseq k p)) :=
      fun k ↦ (measurable_pi_apply k).comp measurable_snd
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm]
    simpa only [Aseq, Bseq, Prod.mk.eta, hAB_map] using hsnd_Pstar
  have hstat : ∀ n : ℕ, Pstar.map (affineRecursion Aseq Bseq Prod.fst n) = μX :=
    map_affineRecursion_eq_of_isPerpetuityLaw hLaw
      (fun k ↦ ((measurable_pi_apply k).comp measurable_snd).aemeasurable) hAB_map hSeq_indep
      measurable_fst.aemeasurable Measure.fst_prod (indepFun_prod measurable_id measurable_id)
  have hIdent : ∀ k, IdentDistrib (fun p ↦ (Aseq k p, Bseq k p))
      (fun p ↦ (Aseq 0 p, Bseq 0 p)) Pstar Pstar := fun k ↦
    ⟨((measurable_pi_apply k).comp measurable_snd).aemeasurable,
      ((measurable_pi_apply 0).comp measurable_snd).aemeasurable,
      (hAB_map k).trans (hAB_map 0).symm⟩
  have hid0 : IdentDistrib (fun p : ℝ × (ℕ → ℝ × ℝ) ↦ p.2 0) id Pstar μAB :=
    ⟨((measurable_pi_apply 0).comp measurable_snd).aemeasurable, measurable_id.aemeasurable,
      (hAB_map 0).trans Measure.map_id.symm⟩
  have hlim := tendsto_probabilityMeasure_affineRecursion_perpetuityLaw
    (A := Aseq 0) (B := Bseq 0)
    (measurable_fst.comp ((measurable_pi_apply 0).comp measurable_snd)).aemeasurable
    (measurable_snd.comp ((measurable_pi_apply 0).comp measurable_snd)).aemeasurable
    ((IdentDistrib.hasNegLogDrift_iff (hid0.comp measurable_fst)).mpr hDrift)
    ((IdentDistrib.hasFinitePosLogMoment_iff (hid0.comp measurable_snd)).mpr hMom)
    hSeq_indep hIdent measurable_fst.aemeasurable
  have hconst : Tendsto
      (fun n ↦ (Pstar.map (affineRecursion Aseq Bseq Prod.fst n)).toProbabilityMeasure)
      atTop (𝓝 μX.toProbabilityMeasure) := by simp_rw [hstat]; exact tendsto_const_nhds
  have heq : μX = perpetuityLaw (Pstar.map (fun ω ↦ (Aseq 0 ω, Bseq 0 ω))) :=
    congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hconst hlim)
  rwa [hAB_map 0] at heq

/-- Any perpetuity random variable `X` associated with `(A, B)` under `HasNegLogDrift A P` and
`HasFinitePosLogMoment B P` is almost surely nonnegative. -/
theorem IsPerpetuityFun.ae_nonneg [IsProbabilityMeasure P] {A B X : Ω → ℝ}
    (hPerp : IsPerpetuityFun A B X P) (hDrift : HasNegLogDrift A P)
    (hMom : HasFinitePosLogMoment B P) :
    ∀ᵐ ω ∂P, 0 ≤ X ω := by
  obtain ⟨hA, hB, hX, _, hLaw⟩ := isPerpetuityFun_iff_isPerpetuityLaw.mp hPerp
  have hidAB : IdentDistrib (fun ω ↦ (A ω, B ω)) id P (P.map (fun ω ↦ (A ω, B ω))) :=
    ⟨hA.prodMk hB, measurable_id.aemeasurable, Measure.map_id.symm⟩
  have hDrift' := (IdentDistrib.hasNegLogDrift_iff (hidAB.comp measurable_fst)).mp hDrift
  have hMom' := (IdentDistrib.hasFinitePosLogMoment_iff (hidAB.comp measurable_snd)).mp hMom
  have hIio : (P.map X) (Iio 0) = 0 := by
    rw [hLaw.eq_perpetuityLaw hDrift' hMom']; exact perpetuityLaw_Iio_zero _ hDrift' hMom'
  rw [Measure.map_apply_of_aemeasurable hX measurableSet_Iio] at hIio
  rw [ae_iff]
  convert hIio using 2
  ext ω; simp

end ExistenceUniqueness

/-! ### 5. Stochastic Dominance Monotonicity -/

section StochasticDominance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Upper-tail probability characterization of `IsStochasticallyDominated (P.map Y) (P.map Z)`. -/
theorem isStochasticallyDominated_map_iff_measureReal_gt_le [IsProbabilityMeasure P]
    {Y Z : Ω → ℝ} (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    IsStochasticallyDominated (P.map Y) (P.map Z) ↔
      ∀ t : ℝ, P.real {ω | t < Y ω} ≤ P.real {ω | t < Z ω} := by
  rw [isStochasticallyDominated_iff_Ioi_le]
  refine forall_congr' fun t ↦ ?_
  change (P.map Y) (Ioi t) ≤ (P.map Z) (Ioi t) ↔ P.real (Y ⁻¹' Ioi t) ≤ P.real (Z ⁻¹' Ioi t)
  rw [Measure.map_apply_of_aemeasurable hY measurableSet_Ioi,
    Measure.map_apply_of_aemeasurable hZ measurableSet_Ioi, measureReal_def, measureReal_def,
    ENNReal.toReal_le_toReal (measure_ne_top P _) (measure_ne_top P _)]

/-- Reversed CDF characterization of `IsStochasticallyDominated (P.map Y) (P.map Z)`. -/
theorem isStochasticallyDominated_map_iff_measureReal_le_le [IsProbabilityMeasure P]
    {Y Z : Ω → ℝ} (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    IsStochasticallyDominated (P.map Y) (P.map Z) ↔
      ∀ t : ℝ, P.real {ω | Z ω ≤ t} ≤ P.real {ω | Y ω ≤ t} := by
  rw [isStochasticallyDominated_iff_cdf_le]
  refine forall_congr' fun t ↦ ?_
  rw [cdf_eq_real, cdf_eq_real]
  change ((P.map Z) (Iic t)).toReal ≤ ((P.map Y) (Iic t)).toReal ↔
    (P (Z ⁻¹' Iic t)).toReal ≤ (P (Y ⁻¹' Iic t)).toReal
  rw [Measure.map_apply_of_aemeasurable hZ measurableSet_Iic,
    Measure.map_apply_of_aemeasurable hY measurableSet_Iic]

/-- Weak-limit preservation on the right for `IsStochasticallyDominated`. -/
theorem isStochasticallyDominated_of_tendsto_right {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hlim : Tendsto μs atTop (𝓝 μ))
    (hdom : ∀ᶠ n in atTop, IsStochasticallyDominated ν (μs n : Measure ℝ)) :
    IsStochasticallyDominated ν (μ : Measure ℝ) := by
  rw [isStochasticallyDominated_iff_Ici_le]; intro x
  have hclosed :=
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim (isClosed_Ici (a := x))
  have hev := hdom.mono fun n hn ↦ (isStochasticallyDominated_iff_Ici_le _ _).mp hn x
  exact (le_limsup_of_frequently_le hev.frequently).trans hclosed

/-- Weak-limit preservation on the left for `IsStochasticallyDominated`. -/
theorem isStochasticallyDominated_of_tendsto_left {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hlim : Tendsto μs atTop (𝓝 μ))
    (hdom : ∀ᶠ n in atTop, IsStochasticallyDominated (μs n : Measure ℝ) ν) :
    IsStochasticallyDominated (μ : Measure ℝ) ν := by
  rw [isStochasticallyDominated_iff_Ioi_le]; intro x
  have hopen := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim (isOpen_Ioi (a := x))
  have hev := hdom.mono fun n hn ↦ (isStochasticallyDominated_iff_Ioi_le _ _).mp hn x
  exact hopen.trans (liminf_le_of_frequently_le hev.frequently)

/-- Measure-level one-step affine preservation of `IsStochasticallyDominated` when `0 ≤ A` a.e. -/
theorem IsStochasticallyDominated.affineStep_measure {μAB : Measure (ℝ × ℝ)} {μY μZ : Measure ℝ}
    [IsProbabilityMeasure μY] (hA : ∀ᵐ p ∂μAB, 0 ≤ p.1)
    (hYZ : IsStochasticallyDominated μY μZ) :
    IsStochasticallyDominated
      ((μAB.prod μY).map (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1 * p.2 + p.1.2))
      ((μAB.prod μZ).map (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1 * p.2 + p.1.2)) := by
  let _ : IsProbabilityMeasure μZ := hYZ.isProbabilityMeasure_right
  obtain ⟨π, hπ⟩ := (exists_isMonotoneCoupling_iff_isStochasticallyDominated_real μY μZ).mpr hYZ
  let _ : IsProbabilityMeasure π := hπ.isCoupling.isProbabilityMeasure
  let Q := μAB.prod π
  let φ₁ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun r ↦ r.1.1 * r.2.1 + r.1.2
  let φ₂ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun r ↦ r.1.1 * r.2.2 + r.1.2
  have hφ₁ : Measurable φ₁ := by fun_prop
  have hφ₂ : Measurable φ₂ := by fun_prop
  have hπ₁ : π.map Prod.fst = μY := hπ.isCoupling.1
  have hπ₂ : π.map Prod.snd = μZ := hπ.isCoupling.2
  have hLaw₁ : Q.map φ₁ = (μAB.prod μY).map (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1 * p.2 + p.1.2) := by
    change Q.map ((fun p : (ℝ × ℝ) × ℝ ↦ p.1.1 * p.2 + p.1.2) ∘ Prod.map id Prod.fst) = _
    rw [← Measure.map_map (by fun_prop) (measurable_id.prodMap measurable_fst),
      ← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id, hπ₁]
  have hLaw₂ : Q.map φ₂ = (μAB.prod μZ).map (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1 * p.2 + p.1.2) := by
    change Q.map ((fun p : (ℝ × ℝ) × ℝ ↦ p.1.1 * p.2 + p.1.2) ∘ Prod.map id Prod.snd) = _
    rw [← Measure.map_map (by fun_prop) (measurable_id.prodMap measurable_snd),
      ← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id, hπ₂]
  have hmono : IsMonotoneCoupling (Q.map fun r ↦ (φ₁ r, φ₂ r))
      ((μAB.prod μY).map (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1 * p.2 + p.1.2))
      ((μAB.prod μZ).map (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1 * p.2 + p.1.2)) := by
    rw [isMonotoneCoupling_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Measure.fst_map_prodMk hφ₁ hφ₂]; exact hLaw₁
    · rw [Measure.snd_map_prodMk hφ₁ hφ₂]; exact hLaw₂
    · rw [ae_map_iff (hφ₁.prodMk hφ₂).aemeasurable (measurableSet_le measurable_fst measurable_snd),
        Measure.ae_prod_iff_ae_ae (measurableSet_le hφ₁ hφ₂)]
      filter_upwards [hA] with p hp
      filter_upwards [hπ.ae_le] with q hq
      exact add_le_add_left (mul_le_mul_of_nonneg_left hq hp) p.2
  exact hmono.isStochasticallyDominated

/-- Random-variable one-step affine preservation of `IsStochasticallyDominated` under `0 ≤ᵐ A₁`. -/
theorem IsStochasticallyDominated.affineStep_map [IsProbabilityMeasure P]
    {A₁ B₁ Y A₂ B₂ Z : Ω → ℝ}
    (hA₁ : AEMeasurable A₁ P) (hB₁ : AEMeasurable B₁ P) (hY : AEMeasurable Y P)
    (hA₂ : AEMeasurable A₂ P) (hB₂ : AEMeasurable B₂ P) (hZ : AEMeasurable Z P)
    (hA_nn : ∀ᵐ ω ∂P, 0 ≤ A₁ ω)
    (hIdentAB : IdentDistrib (fun ω ↦ (A₁ ω, B₁ ω)) (fun ω ↦ (A₂ ω, B₂ ω)) P P)
    (hIndep₁ : IndepFun (fun ω ↦ (A₁ ω, B₁ ω)) Y P)
    (hIndep₂ : IndepFun (fun ω ↦ (A₂ ω, B₂ ω)) Z P)
    (hYZ : IsStochasticallyDominated (P.map Y) (P.map Z)) :
    IsStochasticallyDominated (P.map (fun ω ↦ A₁ ω * Y ω + B₁ ω))
      (P.map (fun ω ↦ A₂ ω * Z ω + B₂ ω)) := by
  let φ : (ℝ × ℝ) × ℝ → ℝ := fun p ↦ p.1.1 * p.2 + p.1.2
  have hφ : Measurable φ := by fun_prop
  have hAB₁ := hA₁.prodMk hB₁
  have hAB₂ := hA₂.prodMk hB₂
  have h1 : P.map (fun ω ↦ A₁ ω * Y ω + B₁ ω) =
      ((P.map (fun ω ↦ (A₁ ω, B₁ ω))).prod (P.map Y)).map φ := by
    rw [← hIndep₁.map_prod_eq_prod_map_map hAB₁ hY,
      AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable (hAB₁.prodMk hY)]; rfl
  have h2 : P.map (fun ω ↦ A₂ ω * Z ω + B₂ ω) =
      ((P.map (fun ω ↦ (A₁ ω, B₁ ω))).prod (P.map Z)).map φ := by
    rw [hIdentAB.map_eq, ← hIndep₂.map_prod_eq_prod_map_map hAB₂ hZ,
      AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable (hAB₂.prodMk hZ)]; rfl
  have hA_map : ∀ᵐ p ∂P.map (fun ω ↦ (A₁ ω, B₁ ω)), 0 ≤ p.1 := by
    rw [ae_map_iff hAB₁ (measurableSet_le measurable_const measurable_fst)]; exact hA_nn
  rw [h1, h2]; exact IsStochasticallyDominated.affineStep_measure hA_map hYZ

/-- Upward step monotonicity along `affineRecursion`: if `X₀ ≤_st X₁`, then `X_{n-1} ≤_st X_n`
for every `n ≥ 1`. -/
theorem isStochasticallyDominated_affineRecursion_pred_le [IsProbabilityMeasure P]
    {Aseq Bseq : ℕ → Ω → ℝ} {X₀ : Ω → ℝ}
    (hIndep : iIndepFun (fun k ω ↦ (Aseq k ω, Bseq k ω)) P)
    (hIdent : ∀ k, IdentDistrib (fun ω ↦ (Aseq k ω, Bseq k ω)) (fun ω ↦ (Aseq 0 ω, Bseq 0 ω)) P P)
    (hA_nn : ∀ᵐ ω ∂P, 0 ≤ Aseq 0 ω)
    (hX₀ : AEMeasurable X₀ P) (hX₀_indep : IndepFun X₀ (fun ω k ↦ (Aseq k ω, Bseq k ω)) P)
    (h01 : IsStochasticallyDominated (P.map X₀) (P.map (affineRecursion Aseq Bseq X₀ 1)))
    {n : ℕ} (hn : 1 ≤ n) :
    IsStochasticallyDominated (P.map (affineRecursion Aseq Bseq X₀ (n - 1)))
      (P.map (affineRecursion Aseq Bseq X₀ n)) := by
  have hA : ∀ k, AEMeasurable (Aseq k) P :=
    fun k ↦ measurable_fst.comp_aemeasurable (hIdent k).aemeasurable_fst
  have hB : ∀ k, AEMeasurable (Bseq k) P :=
    fun k ↦ measurable_snd.comp_aemeasurable (hIdent k).aemeasurable_fst
  have hstep : ∀ k : ℕ, IsStochasticallyDominated (P.map (affineRecursion Aseq Bseq X₀ k))
      (P.map (affineRecursion Aseq Bseq X₀ (k + 1))) := fun k ↦ by
    induction k with
    | zero => exact h01
    | succ k ih =>
      exact IsStochasticallyDominated.affineStep_map (hA k) (hB k)
        (aemeasurable_affineRecursion hA hB hX₀ k)
        (hA (k + 1)) (hB (k + 1)) (aemeasurable_affineRecursion hA hB hX₀ (k + 1))
        (((hIdent k).comp measurable_fst).symm.ae_snd measurableSet_Ici hA_nn)
        ((hIdent k).trans (hIdent (k + 1)).symm)
        (indepFun_step_affineRecursion hA hB hX₀ hIndep hX₀_indep k)
        (indepFun_step_affineRecursion hA hB hX₀ hIndep hX₀_indep (k + 1)) ih
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; simpa using hstep k

/-- Downward step monotonicity along `affineRecursion`: if `X₁ ≤_st X₀`, then `X_n ≤_st X_{n-1}`
for every `n ≥ 1`. -/
theorem isStochasticallyDominated_affineRecursion_le_pred [IsProbabilityMeasure P]
    {Aseq Bseq : ℕ → Ω → ℝ} {X₀ : Ω → ℝ}
    (hIndep : iIndepFun (fun k ω ↦ (Aseq k ω, Bseq k ω)) P)
    (hIdent : ∀ k, IdentDistrib (fun ω ↦ (Aseq k ω, Bseq k ω)) (fun ω ↦ (Aseq 0 ω, Bseq 0 ω)) P P)
    (hA_nn : ∀ᵐ ω ∂P, 0 ≤ Aseq 0 ω)
    (hX₀ : AEMeasurable X₀ P) (hX₀_indep : IndepFun X₀ (fun ω k ↦ (Aseq k ω, Bseq k ω)) P)
    (h10 : IsStochasticallyDominated (P.map (affineRecursion Aseq Bseq X₀ 1)) (P.map X₀))
    {n : ℕ} (hn : 1 ≤ n) :
    IsStochasticallyDominated (P.map (affineRecursion Aseq Bseq X₀ n))
      (P.map (affineRecursion Aseq Bseq X₀ (n - 1))) := by
  have hA : ∀ k, AEMeasurable (Aseq k) P :=
    fun k ↦ measurable_fst.comp_aemeasurable (hIdent k).aemeasurable_fst
  have hB : ∀ k, AEMeasurable (Bseq k) P :=
    fun k ↦ measurable_snd.comp_aemeasurable (hIdent k).aemeasurable_fst
  have hstep : ∀ k : ℕ, IsStochasticallyDominated (P.map (affineRecursion Aseq Bseq X₀ (k + 1)))
      (P.map (affineRecursion Aseq Bseq X₀ k)) := fun k ↦ by
    induction k with
    | zero => exact h10
    | succ k ih =>
      exact IsStochasticallyDominated.affineStep_map (hA (k + 1)) (hB (k + 1))
        (aemeasurable_affineRecursion hA hB hX₀ (k + 1))
        (hA k) (hB k) (aemeasurable_affineRecursion hA hB hX₀ k)
        (((hIdent (k + 1)).comp measurable_fst).symm.ae_snd measurableSet_Ici hA_nn)
        ((hIdent (k + 1)).trans (hIdent k).symm)
        (indepFun_step_affineRecursion hA hB hX₀ hIndep hX₀_indep (k + 1))
        (indepFun_step_affineRecursion hA hB hX₀ hIndep hX₀_indep k) ih
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; simpa using hstep k

private lemma isStochasticallyDominated_nat_chain_le {μs : ℕ → Measure ℝ}
    (hstep : ∀ k, IsStochasticallyDominated (μs k) (μs (k + 1))) {m n : ℕ} (hmn : m ≤ n) :
    IsStochasticallyDominated (μs m) (μs n) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn
  induction d with
  | zero => exact IsStochasticallyDominated.refl _
  | succ d ih => exact ih.trans (hstep (m + d))

private lemma isStochasticallyDominated_nat_chain_ge {μs : ℕ → Measure ℝ}
    (hstep : ∀ k, IsStochasticallyDominated (μs (k + 1)) (μs k)) {m n : ℕ} (hmn : m ≤ n) :
    IsStochasticallyDominated (μs n) (μs m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn
  induction d with
  | zero => exact IsStochasticallyDominated.refl _
  | succ d ih => exact (hstep (m + d)).trans ih

/-- Pass-to-weak-limit upward bound: if `X₀ ≤_st X₁` and `IsPerpetuityFun A B X P` under
`HasNegLogDrift A P` and `HasFinitePosLogMoment B P`, then `X_n ≤_st X` for every `n : ℕ`. -/
theorem isStochasticallyDominated_affineRecursion_limit_right [IsProbabilityMeasure P]
    {A B X : Ω → ℝ} {Aseq Bseq : ℕ → Ω → ℝ} {X₀ : Ω → ℝ}
    (hPerp : IsPerpetuityFun A B X P) (hDrift : HasNegLogDrift A P)
    (hMom : HasFinitePosLogMoment B P)
    (hIndep : iIndepFun (fun k ω ↦ (Aseq k ω, Bseq k ω)) P)
    (hIdent : ∀ k, IdentDistrib (fun ω ↦ (Aseq k ω, Bseq k ω)) (fun ω ↦ (A ω, B ω)) P P)
    (hX₀ : AEMeasurable X₀ P) (hX₀_indep : IndepFun X₀ (fun ω k ↦ (Aseq k ω, Bseq k ω)) P)
    (h01 : IsStochasticallyDominated (P.map X₀) (P.map (affineRecursion Aseq Bseq X₀ 1)))
    (n : ℕ) :
    IsStochasticallyDominated (P.map (affineRecursion Aseq Bseq X₀ n)) (P.map X) := by
  obtain ⟨hA, hB, _, _, hLaw⟩ := isPerpetuityFun_iff_isPerpetuityLaw.mp hPerp
  have hidAB : IdentDistrib (fun ω ↦ (A ω, B ω)) id P (P.map (fun ω ↦ (A ω, B ω))) :=
    ⟨hA.prodMk hB, measurable_id.aemeasurable, Measure.map_id.symm⟩
  have hmapX : P.map X = perpetuityLaw (P.map (fun ω ↦ (A ω, B ω))) :=
    hLaw.eq_perpetuityLaw ((IdentDistrib.hasNegLogDrift_iff (hidAB.comp measurable_fst)).mp hDrift)
      ((IdentDistrib.hasFinitePosLogMoment_iff (hidAB.comp measurable_snd)).mp hMom)
  have hIdent0 : ∀ k, IdentDistrib (fun ω ↦ (Aseq k ω, Bseq k ω))
      (fun ω ↦ (Aseq 0 ω, Bseq 0 ω)) P P := fun k ↦ (hIdent k).trans (hIdent 0).symm
  have hA0_nn := ((hIdent 0).comp measurable_fst).symm.ae_snd measurableSet_Ici hDrift.1
  have hstep : ∀ k, IsStochasticallyDominated (P.map (affineRecursion Aseq Bseq X₀ k))
      (P.map (affineRecursion Aseq Bseq X₀ (k + 1))) := fun k ↦ by
    simpa using isStochasticallyDominated_affineRecursion_pred_le hIndep hIdent0 hA0_nn
      hX₀ hX₀_indep h01 (Nat.le_add_left 1 k)
  rw [hmapX]
  refine isStochasticallyDominated_of_tendsto_right
    (tendsto_probabilityMeasure_affineRecursion_perpetuityLaw hA hB hDrift hMom hIndep hIdent hX₀)
    ?_
  filter_upwards [Ici_mem_atTop n] with k hk using isStochasticallyDominated_nat_chain_le hstep hk

/-- Pass-to-weak-limit downward bound: if `X₁ ≤_st X₀` and `IsPerpetuityFun A B X P` under
`HasNegLogDrift A P` and `HasFinitePosLogMoment B P`, then `X ≤_st X_n` for every `n : ℕ`. -/
theorem isStochasticallyDominated_affineRecursion_limit_left [IsProbabilityMeasure P]
    {A B X : Ω → ℝ} {Aseq Bseq : ℕ → Ω → ℝ} {X₀ : Ω → ℝ}
    (hPerp : IsPerpetuityFun A B X P) (hDrift : HasNegLogDrift A P)
    (hMom : HasFinitePosLogMoment B P)
    (hIndep : iIndepFun (fun k ω ↦ (Aseq k ω, Bseq k ω)) P)
    (hIdent : ∀ k, IdentDistrib (fun ω ↦ (Aseq k ω, Bseq k ω)) (fun ω ↦ (A ω, B ω)) P P)
    (hX₀ : AEMeasurable X₀ P) (hX₀_indep : IndepFun X₀ (fun ω k ↦ (Aseq k ω, Bseq k ω)) P)
    (h10 : IsStochasticallyDominated (P.map (affineRecursion Aseq Bseq X₀ 1)) (P.map X₀))
    (n : ℕ) :
    IsStochasticallyDominated (P.map X) (P.map (affineRecursion Aseq Bseq X₀ n)) := by
  obtain ⟨hA, hB, _, _, hLaw⟩ := isPerpetuityFun_iff_isPerpetuityLaw.mp hPerp
  have hidAB : IdentDistrib (fun ω ↦ (A ω, B ω)) id P (P.map (fun ω ↦ (A ω, B ω))) :=
    ⟨hA.prodMk hB, measurable_id.aemeasurable, Measure.map_id.symm⟩
  have hmapX : P.map X = perpetuityLaw (P.map (fun ω ↦ (A ω, B ω))) :=
    hLaw.eq_perpetuityLaw ((IdentDistrib.hasNegLogDrift_iff (hidAB.comp measurable_fst)).mp hDrift)
      ((IdentDistrib.hasFinitePosLogMoment_iff (hidAB.comp measurable_snd)).mp hMom)
  have hIdent0 : ∀ k, IdentDistrib (fun ω ↦ (Aseq k ω, Bseq k ω))
      (fun ω ↦ (Aseq 0 ω, Bseq 0 ω)) P P := fun k ↦ (hIdent k).trans (hIdent 0).symm
  have hA0_nn := ((hIdent 0).comp measurable_fst).symm.ae_snd measurableSet_Ici hDrift.1
  have hstep : ∀ k, IsStochasticallyDominated (P.map (affineRecursion Aseq Bseq X₀ (k + 1)))
      (P.map (affineRecursion Aseq Bseq X₀ k)) := fun k ↦ by
    simpa using isStochasticallyDominated_affineRecursion_le_pred hIndep hIdent0 hA0_nn
      hX₀ hX₀_indep h10 (Nat.le_add_left 1 k)
  rw [hmapX]
  refine isStochasticallyDominated_of_tendsto_left
    (tendsto_probabilityMeasure_affineRecursion_perpetuityLaw hA hB hDrift hMom hIndep hIdent hX₀)
    ?_
  filter_upwards [Ici_mem_atTop n] with k hk
  exact isStochasticallyDominated_nat_chain_ge
    (μs := fun m ↦ P.map (affineRecursion Aseq Bseq X₀ m)) hstep hk

end StochasticDominance

end PaperLib.ProbabilityTheory
