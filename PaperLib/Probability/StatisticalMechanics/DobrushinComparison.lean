module

public import PaperLib.Probability.StatisticalMechanics.DobrushinPoincare
public import PaperLib.Probability.StatisticalMechanics.IsingGlauber
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Dobrushin Comparison, Föllmer Covariance Estimate, and Ising Dobrushin Bounds

Single-site oscillation seminorms on finite product spaces $\Omega = \prod_{i \in I} \Xi_i$, the
Neumann-series Dobrushin resolvent $D = \sum_{n=0}^\infty C^n = (I - C)^{-1}$, the
Föllmer--Dobrushin comparison theorem, Föllmer's Boolean covariance inequality, and explicit
single-site conditional laws and Dobrushin bounds for finite Ising Gibbs distributions.

## Main declarations

* `ProbabilityTheory.abs_sum_mul_sub_le_tvDistVec`, `ProbabilityTheory.finSiteOsc`,
  `ProbabilityTheory.finSiteOsc_bool_eq`, `ProbabilityTheory.finSiteOsc_heatBathSite_of_ne`,
  `ProbabilityTheory.dobrushinResolvent`, `ProbabilityTheory.dobrushinResolvent_mono`,
  `ProbabilityTheory.dobrushinResolvent_one_sub_mul`,
  `ProbabilityTheory.dobrushinResolvent_row_sum_le`, `ProbabilityTheory.follmer_comparison`,
  `ProbabilityTheory.follmer_covariance_estimate`, `ProbabilityTheory.isingLocalField`,
  `ProbabilityTheory.siteCondDist_isingGibbsVec_true`,
  `ProbabilityTheory.dobrushinMatrix_isingGibbsVec_le`,
  `ProbabilityTheory.dobrushinResolvent_ising_le`, `ProbabilityTheory.dobrushinResolvent_symm`
-/

@[expose] public section
open scoped BigOperators Matrix
open Finset
namespace ProbabilityTheory

/-! ### 1. Total-variation oscillation coupling and single-site oscillation seminorm -/
section FinSiteOsc
/-- Total-variation oscillation bound on a finite space:
$|\sum_u p(u) g(u) - \sum_u q(u) g(u)| \le d_{\mathrm{TV}}(p, q)\, D$ when $|g(u) - g(v)| \le D$. -/
theorem abs_sum_mul_sub_le_tvDistVec {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (g : α → ℝ) {D : ℝ} (hosc : ∀ u v, |g u - g v| ≤ D) :
    |∑ u, p u * g u - ∑ u, q u * g u| ≤ tvDistVec p q * D := by
  have hne : (univ : Finset α).Nonempty := ⟨Classical.choice hp.nonempty, mem_univ _⟩
  set M := univ.sup' hne g; set m := univ.inf' hne g; set mid := (M + m) / 2
  obtain ⟨u₁, _, hu₁⟩ := exists_mem_eq_sup' hne g; obtain ⟨u₂, _, hu₂⟩ := exists_mem_eq_inf' hne g
  have hMm : M - m ≤ D := by
    dsimp only [M, m]; rw [hu₁, hu₂]; exact (le_abs_self _).trans (hosc u₁ u₂)
  rw [show ∑ u, p u * g u - ∑ u, q u * g u = ∑ u, (p u - q u) * (g u - mid) by
    have h0 : ∑ u, (p u - q u) * mid = 0 := by
      rw [← sum_mul, sum_sub_distrib, hp.sum_eq_one, hq.sum_eq_one, sub_self, zero_mul]
    rw [← sub_zero (_ - _), ← h0]; simp only [← sum_sub_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring]
  calc _ ≤ ∑ u, |p u - q u| * (D / 2) := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ ↦ by
        rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have := inf'_le g (mem_univ u); have := le_sup' g (mem_univ u)
        rw [abs_le]; dsimp only [mid]; constructor <;> linarith)
    _ = tvDistVec p q * D := by rw [← sum_mul, tvDistVec_apply]; ring
variable {I : Type*} {Ξ : I → Type*} [DecidableEq I]
/-- Single-site oscillation $\delta_i(f) = \sup_{z, u} |f(z) - f(z^{i \leftarrow u})|$. -/
noncomputable def finSiteOsc (f : (∀ k, Ξ k) → ℝ) (i : I) : ℝ :=
  sSup {r : ℝ | ∃ (z : ∀ k, Ξ k) (u : Ξ i), r = |f z - f (Function.update z i u)|}

/-- Definitional unfolding of `finSiteOsc`. -/
lemma finSiteOsc_def (f : (∀ k, Ξ k) → ℝ) (i : I) : finSiteOsc f i =
    sSup {r : ℝ | ∃ (z : ∀ k, Ξ k) (u : Ξ i), r = |f z - f (Function.update z i u)|} := rfl

/-- Single-site oscillation is always nonnegative. -/
theorem finSiteOsc_nonneg (f : (∀ k, Ξ k) → ℝ) (i : I) : 0 ≤ finSiteOsc f i :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _

/-- Upper bound on `finSiteOsc f i` from a uniform pointwise single-site difference bound. -/
theorem finSiteOsc_le_of_forall {f : (∀ k, Ξ k) → ℝ} {i : I} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (z : ∀ k, Ξ k) (u : Ξ i), |f z - f (Function.update z i u)| ≤ c) :
    finSiteOsc f i ≤ c := Real.sSup_le (fun _ ⟨z, u, hr⟩ ↦ hr ▸ h z u) hc

/-- Constant observables have zero single-site oscillation. -/
@[simp] theorem finSiteOsc_const (c : ℝ) (i : I) : finSiteOsc (fun _ : ∀ k, Ξ k ↦ c) i = 0 :=
  le_antisymm (finSiteOsc_le_of_forall le_rfl fun _ _ ↦ by simp) (finSiteOsc_nonneg _ i)
section FiniteOsc
variable [Finite I] [∀ k, Finite (Ξ k)]
private lemma bddAbove_finSiteOsc_set (f : (∀ k, Ξ k) → ℝ) (i : I) :
    BddAbove {r : ℝ | ∃ (z : ∀ k, Ξ k) (u : Ξ i), r = |f z - f (Function.update z i u)|} := by
  convert (Set.finite_range fun p : (∀ k, Ξ k) × Ξ i ↦
    |f p.1 - f (Function.update p.1 i p.2)|).bddAbove using 1
  ext r; simp [Set.mem_range, Prod.exists, eq_comm]

/-- Pointwise single-site update difference is bounded by `finSiteOsc f i`. -/
theorem abs_sub_update_le_finSiteOsc (f : (∀ k, Ξ k) → ℝ) (i : I) (z : ∀ k, Ξ k) (u : Ξ i) :
    |f z - f (Function.update z i u)| ≤ finSiteOsc f i :=
  le_csSup (bddAbove_finSiteOsc_set f i) ⟨z, u, rfl⟩

/-- Subadditivity of `finSiteOsc` under pointwise addition. -/
theorem finSiteOsc_add_le (f g : (∀ k, Ξ k) → ℝ) (i : I) :
    finSiteOsc (f + g) i ≤ finSiteOsc f i + finSiteOsc g i :=
  finSiteOsc_le_of_forall (add_nonneg (finSiteOsc_nonneg f i) (finSiteOsc_nonneg g i)) fun z u ↦ by
    simpa only [Pi.add_apply, add_sub_add_comm] using (abs_add_le _ _).trans
      (add_le_add (abs_sub_update_le_finSiteOsc f i z u) (abs_sub_update_le_finSiteOsc g i z u))

/-- Positive homogeneity of `finSiteOsc`: $\delta_i(c f) = |c|\,\delta_i(f)$. -/
theorem finSiteOsc_smul (c : ℝ) (f : (∀ k, Ξ k) → ℝ) (i : I) :
    finSiteOsc (c • f) i = |c| * finSiteOsc f i := by
  by_cases hc : c = 0
  · subst hc; rw [zero_smul, abs_zero, zero_mul]; exact finSiteOsc_const (0 : ℝ) i
  · have hcpos : 0 < |c| := abs_pos.mpr hc
    refine le_antisymm (finSiteOsc_le_of_forall (mul_nonneg hcpos.le (finSiteOsc_nonneg f i))
      fun z u ↦ by simpa only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul] using
        mul_le_mul_of_nonneg_left (abs_sub_update_le_finSiteOsc f i z u) hcpos.le)
      ((le_div_iff₀' hcpos).mp <| finSiteOsc_le_of_forall (div_nonneg (finSiteOsc_nonneg _ i)
        hcpos.le) fun z u ↦ by
          rw [le_div_iff₀' hcpos, ← abs_mul, mul_sub]
          exact abs_sub_update_le_finSiteOsc (c • f) i z u)

/-- Finite-sum subadditivity of `finSiteOsc`. -/
theorem finSiteOsc_sum_le {α : Type*} (s : Finset α) (F : α → (∀ k, Ξ k) → ℝ) (i : I) :
    finSiteOsc (∑ a ∈ s, F a) i ≤ ∑ a ∈ s, finSiteOsc (F a) i :=
  finSiteOsc_le_of_forall (sum_nonneg fun a _ ↦ finSiteOsc_nonneg (F a) i) fun z u ↦ by
    simp only [Finset.sum_apply, ← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ ↦ abs_sub_update_le_finSiteOsc ..)
end FiniteOsc
/-- Telescoping bound: $|f(x) - f(y)| \le \sum_{i \in I} \delta_i(f)$ for all $x, y \in \Omega$. -/
theorem abs_sub_le_sum_finSiteOsc [Fintype I] [∀ k, Finite (Ξ k)]
    (f : (∀ k, Ξ k) → ℝ) (x y : ∀ k, Ξ k) : |f x - f y| ≤ ∑ i : I, finSiteOsc f i := by
  classical
  let patch : Finset I → (∀ k, Ξ k) := fun s k ↦ if k ∈ s then x k else y k
  suffices ∀ s : Finset I, |f (patch s) - f y| ≤ ∑ i ∈ s, finSiteOsc f i by
    simpa [show patch univ = x from funext fun k ↦ by simp [patch]] using this univ
  intro s; induction s using Finset.induction_on with
  | empty => simp [show patch ∅ = y from funext fun k ↦ by simp [patch]]
  | @insert j₀ s hj₀ ih =>
    rw [sum_insert hj₀, show patch (insert j₀ s) = Function.update (patch s) j₀ (x j₀) from
      funext fun k ↦ by by_cases hk : k = j₀ <;> [ (subst hk; simp [patch]); simp [patch, hk] ]]
    exact (abs_sub_le _ (f (patch s)) _).trans (add_le_add
      (by rw [abs_sub_comm]; exact abs_sub_update_le_finSiteOsc f j₀ (patch s) (x j₀)) ih)

/-- Boolean hypercube formula for `finSiteOsc`: maximum single-bit flip difference at site $i$. -/
theorem finSiteOsc_bool_eq [Fintype I] (f : (I → Bool) → ℝ) (i : I) :
    finSiteOsc f i = Finset.univ.sup' Finset.univ_nonempty
      (fun z : I → Bool ↦ |f (Function.update z i true) - f (Function.update z i false)|) := by
  set F : (I → Bool) → ℝ := fun z ↦ |f (Function.update z i true) - f (Function.update z i false)|
  refine le_antisymm (finSiteOsc_le_of_forall
    ((abs_nonneg _).trans (le_sup' F (mem_univ (fun _ ↦ false)))) fun z u ↦ ?_)
    (Finset.sup'_le _ _ fun z _ ↦ by
      dsimp only [F]; rw [show Function.update z i false =
        Function.update (Function.update z i true) i false by simp]
      exact abs_sub_update_le_finSiteOsc f i (Function.update z i true) false)
  cases hzi : z i <;> cases u
  · rw [← hzi, Function.update_eq_self, sub_self, abs_zero]
    exact (abs_nonneg _).trans (le_sup' F (mem_univ z))
  · rw [show z = Function.update z i false by rw [← hzi, Function.update_eq_self],
      Function.update_idem, abs_sub_comm]; exact le_sup' F (mem_univ z)
  · rw [show z = Function.update z i true by rw [← hzi, Function.update_eq_self],
      Function.update_idem]; exact le_sup' F (mem_univ z)
  · rw [← hzi, Function.update_eq_self, sub_self, abs_zero]
    exact (abs_nonneg _).trans (le_sup' F (mem_univ z))
section HeatBathOsc
variable [Fintype I] [∀ k, Fintype (Ξ k)] [∀ k, DecidableEq (Ξ k)]
/-- Applying the single-site heat-bath kernel $B_i^\mu$ kills oscillation at site $i$. -/
@[simp, grind =] theorem finSiteOsc_heatBathSite_self (μ f : (∀ k, Ξ k) → ℝ) (i : I) :
    finSiteOsc (heatBathSite μ i *ᵥ f) i = 0 :=
  le_antisymm (finSiteOsc_le_of_forall le_rfl fun _ _ ↦ by simp [heatBathSite_mulVec])
    (finSiteOsc_nonneg _ i)

/-- Single-site oscillation bound for the heat-bath kernel at $j \ne i$:
$\delta_j(B_i^\mu f) \le \delta_j(f) + C^\mu_{i, j}\,\delta_i(f)$. -/
theorem finSiteOsc_heatBathSite_of_ne {μ : (∀ k, Ξ k) → ℝ} (hμ : ∀ z, 0 < μ z)
    (f : (∀ k, Ξ k) → ℝ) {i j : I} (hji : j ≠ i) :
    finSiteOsc (heatBathSite μ i *ᵥ f) j ≤
      finSiteOsc f j + dobrushinMatrix μ i j * finSiteOsc f i := by
  refine finSiteOsc_le_of_forall (add_nonneg (finSiteOsc_nonneg f j)
    (mul_nonneg (dobrushinMatrix_nonneg μ i j) (finSiteOsc_nonneg f i))) fun z u ↦ ?_
  set z' := Function.update z j u; set p := siteCondDist μ i z; set p' := siteCondDist μ i z'
  have hp := isProbDist_siteCondDist hμ i z; have hp' := isProbDist_siteCondDist hμ i z'
  rw [show (heatBathSite μ i *ᵥ f) z - (heatBathSite μ i *ᵥ f) z' =
      (∑ s, p' s * (f (Function.update z i s) - f (Function.update z' i s))) +
      (∑ s, p s * f (Function.update z i s) - ∑ s, p' s * f (Function.update z i s)) by
    rw [heatBathSite_mulVec, heatBathSite_mulVec]; simp only [← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · calc _ ≤ ∑ s, p' s * finSiteOsc f j := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ ↦ by
          rw [abs_mul, abs_of_nonneg (hp'.nonneg s)]
          refine mul_le_mul_of_nonneg_left ?_ (hp'.nonneg s)
          dsimp only [z']; rw [Function.update_comm hji]
          exact abs_sub_update_le_finSiteOsc f j (Function.update z i s) u)
      _ = finSiteOsc f j := by rw [← sum_mul, hp'.sum_eq_one, one_mul]
  · exact (abs_sum_mul_sub_le_tvDistVec hp hp' (fun s ↦ f (Function.update z i s)) fun s₁ s₂ ↦ by
      rw [show Function.update z i s₂ = Function.update (Function.update z i s₁) i s₂ by simp]
      exact abs_sub_update_le_finSiteOsc f i (Function.update z i s₁) s₂).trans
      (mul_le_mul_of_nonneg_right (tvDistVec_siteCondDist_le_dobrushinMatrix μ hji.symm z u)
        (finSiteOsc_nonneg f i))
end HeatBathOsc
end FinSiteOsc

/-! ### 2. Dobrushin resolvent matrix -/
section DobrushinResolvent
variable {I : Type*} [Fintype I] [DecidableEq I]
/-- Dobrushin resolvent $D = \sum_{n=0}^\infty C^n$ of $C \in \mathbb{R}^{I \times I}$. -/
noncomputable def dobrushinResolvent (C : Matrix I I ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j ↦ ∑' n : ℕ, (C ^ n) i j

/-- Definitional unfolding of `dobrushinResolvent`. -/
lemma dobrushinResolvent_def (C : Matrix I I ℝ) :
    dobrushinResolvent C = Matrix.of fun i j ↦ ∑' n : ℕ, (C ^ n) i j := rfl

/-- Entrywise evaluation of `dobrushinResolvent`. -/
@[simp, grind =] lemma dobrushinResolvent_apply (C : Matrix I I ℝ) (i j : I) :
    dobrushinResolvent C i j = ∑' n : ℕ, (C ^ n) i j := rfl

private lemma pow_nonneg_of_nonneg {C : Matrix I I ℝ} (hC : ∀ i j, 0 ≤ C i j) :
    ∀ (n : ℕ) (i j : I), 0 ≤ (C ^ n) i j
  | 0, i, j => by by_cases hij : i = j <;> simp [hij]
  | n + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    exact sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg_of_nonneg hC n i k) (hC k j)

private lemma sum_pow_row_le {C : Matrix I I ℝ} (hC : ∀ i j, 0 ≤ C i j) {α : ℝ}
    (hrow : ∀ i, ∑ j, C i j ≤ α) : ∀ (n : ℕ) (i : I), ∑ j, (C ^ n) i j ≤ α ^ n
  | 0, i => by simp [Matrix.one_apply]
  | n + 1, i => by
    rw [pow_succ, pow_succ]
    calc ∑ j, (C ^ n * C) i j = ∑ k, (C ^ n) i k * ∑ j, C k j := by
          simp_rw [Matrix.mul_apply]; rw [sum_comm]; simp_rw [← mul_sum]
      _ ≤ (∑ k, (C ^ n) i k) * α := by
          rw [sum_mul]; exact sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (hrow k) (pow_nonneg_of_nonneg hC n i k)
      _ ≤ α ^ n * α := mul_le_mul_of_nonneg_right (sum_pow_row_le hC hrow n i)
          ((sum_nonneg fun j _ ↦ hC i j).trans (hrow i))

private lemma summable_pow_entry {C : Matrix I I ℝ} (hC : ∀ i j, 0 ≤ C i j) {α : ℝ}
    (hα : α < 1) (hrow : ∀ i, ∑ j, C i j ≤ α) (i j : I) : Summable (fun n : ℕ ↦ (C ^ n) i j) :=
  Summable.of_nonneg_of_le (fun n ↦ pow_nonneg_of_nonneg hC n i j)
    (fun n ↦ (single_le_sum (fun k _ ↦ pow_nonneg_of_nonneg hC n i k) (mem_univ j)).trans
      (sum_pow_row_le hC hrow n i))
    (summable_geometric_of_lt_one ((sum_nonneg fun k _ ↦ hC i k).trans (hrow i)) hα)

/-- Every entry of `dobrushinResolvent C` is nonnegative whenever $C \ge 0$ entrywise. -/
theorem dobrushinResolvent_nonneg {C : Matrix I I ℝ} (hC : ∀ i j, 0 ≤ C i j) (i j : I) :
    0 ≤ dobrushinResolvent C i j := tsum_nonneg fun n ↦ pow_nonneg_of_nonneg hC n i j

/-- `dobrushinResolvent` commutes with matrix transposition. -/
@[simp, grind =] theorem dobrushinResolvent_transpose (C : Matrix I I ℝ) :
    dobrushinResolvent Cᵀ = (dobrushinResolvent C)ᵀ := by
  ext i j; exact tsum_congr fun n ↦ by rw [← Matrix.transpose_pow]; rfl

/-- If $C$ is symmetric, then `dobrushinResolvent C` is symmetric. -/
theorem dobrushinResolvent_symm {C : Matrix I I ℝ} (hC : C.IsSymm) :
    (dobrushinResolvent C).IsSymm := by rw [Matrix.IsSymm, ← dobrushinResolvent_transpose, hC.eq]

/-- Every diagonal entry of `dobrushinResolvent C` is at least $1$ in the subcritical regime. -/
theorem dobrushinResolvent_diag_ge_one {C : Matrix I I ℝ} (hC : ∀ i j, 0 ≤ C i j) {α : ℝ}
    (hα : α < 1) (hrow : ∀ i, ∑ j, C i j ≤ α) (i : I) : 1 ≤ dobrushinResolvent C i i := by
  rw [dobrushinResolvent_apply, show (1 : ℝ) = (C ^ 0) i i by simp]
  exact (summable_pow_entry hC hα hrow i i).le_tsum 0 fun n _ ↦ pow_nonneg_of_nonneg hC n i i

/-- Entrywise monotonicity of `dobrushinResolvent` for nonnegative subcritical matrices. -/
theorem dobrushinResolvent_mono {C₁ C₂ : Matrix I I ℝ} (hC₁ : ∀ i j, 0 ≤ C₁ i j)
    (hle : ∀ i j, C₁ i j ≤ C₂ i j) {α : ℝ} (hα : α < 1) (hrow₂ : ∀ i, ∑ j, C₂ i j ≤ α) (i j : I) :
    dobrushinResolvent C₁ i j ≤ dobrushinResolvent C₂ i j := by
  have hC₂ : ∀ a b, 0 ≤ C₂ a b := fun a b ↦ (hC₁ a b).trans (hle a b)
  have hpow : ∀ (n : ℕ) (a b : I), (C₁ ^ n) a b ≤ (C₂ ^ n) a b := fun n ↦ by
    induction n with
    | zero => intro a b; simp
    | succ n ih =>
      intro a b; rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      exact sum_le_sum fun k _ ↦
        mul_le_mul (ih a k) (hle k b) (hC₁ k b) (pow_nonneg_of_nonneg hC₂ n a k)
  exact (summable_pow_entry hC₁ hα (fun a ↦ (sum_le_sum fun b _ ↦ hle a b).trans (hrow₂ a)) i j
    ).tsum_le_tsum (fun n ↦ hpow n i j) (summable_pow_entry hC₂ hα hrow₂ i j)

/-- Left resolvent identity $(I - C)\, D = I$ when $C \ge 0$ has row sums $\le \alpha < 1$. -/
theorem dobrushinResolvent_one_sub_mul {C : Matrix I I ℝ} (hC : ∀ i j, 0 ≤ C i j) {α : ℝ}
    (hα : α < 1) (hrow : ∀ i, ∑ j, C i j ≤ α) : (1 - C) * dobrushinResolvent C = 1 := by
  ext i j; rw [sub_mul, one_mul, Matrix.sub_apply, Matrix.mul_apply]
  have hsum : ∑ k, C i k * dobrushinResolvent C k j = ∑' n : ℕ, (C ^ (n + 1)) i j := by
    simp only [dobrushinResolvent_apply, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun k _ ↦ (summable_pow_entry hC hα hrow k j).mul_left (C i k)]
    exact tsum_congr fun n ↦ by rw [pow_succ', Matrix.mul_apply]
  rw [hsum, dobrushinResolvent_apply, (summable_pow_entry hC hα hrow i j).tsum_eq_zero_add,
    pow_zero]; ring

/-- Right resolvent identity $D\, (I - C) = I$ when $C \ge 0$ has row sums $\le \alpha < 1$. -/
theorem dobrushinResolvent_mul_one_sub {C : Matrix I I ℝ} (hC : ∀ i j, 0 ≤ C i j) {α : ℝ}
    (hα : α < 1) (hrow : ∀ i, ∑ j, C i j ≤ α) : dobrushinResolvent C * (1 - C) = 1 := by
  ext i j; rw [mul_sub, mul_one, Matrix.sub_apply, Matrix.mul_apply]
  have hsum : ∑ k, dobrushinResolvent C i k * C k j = ∑' n : ℕ, (C ^ (n + 1)) i j := by
    simp only [dobrushinResolvent_apply, ← tsum_mul_right]
    rw [← Summable.tsum_finsetSum fun k _ ↦ (summable_pow_entry hC hα hrow i k).mul_right (C k j)]
    exact tsum_congr fun n ↦ by rw [pow_succ, Matrix.mul_apply]
  rw [hsum, dobrushinResolvent_apply, (summable_pow_entry hC hα hrow i j).tsum_eq_zero_add,
    pow_zero]; ring

/-- Row-sum bound on the Dobrushin resolvent: $\sum_k D_{i, k} \le (1 - \alpha)^{-1}$. -/
theorem dobrushinResolvent_row_sum_le {C : Matrix I I ℝ} (hC : ∀ i j, 0 ≤ C i j) {α : ℝ}
    (hα : α < 1) (hrow : ∀ i, ∑ j, C i j ≤ α) (i : I) :
    ∑ k, dobrushinResolvent C i k ≤ (1 - α)⁻¹ := by
  have hα0 : 0 ≤ α := (sum_nonneg fun k _ ↦ hC i k).trans (hrow i)
  have hgeom := summable_geometric_of_lt_one hα0 hα
  rw [show ∑ k, dobrushinResolvent C i k = ∑' n, ∑ k, (C ^ n) i k from
      (Summable.tsum_finsetSum fun k _ ↦ summable_pow_entry hC hα hrow i k).symm,
    ← tsum_geometric_of_lt_one hα0 hα]
  exact (Summable.of_nonneg_of_le (fun n ↦ sum_nonneg fun k _ ↦ pow_nonneg_of_nonneg hC n i k)
    (fun n ↦ sum_pow_row_le hC hrow n i) hgeom).tsum_le_tsum (fun n ↦ sum_pow_row_le hC hrow n i)
    hgeom

/-- Column-sum bound on the Dobrushin resolvent when $C \ge 0$ has column sums $\le \alpha < 1$. -/
theorem dobrushinResolvent_col_sum_le {C : Matrix I I ℝ} (hC : ∀ i j, 0 ≤ C i j) {α : ℝ}
    (hα : α < 1) (hcol : ∀ j, ∑ i, C i j ≤ α) (k : I) :
    ∑ i, dobrushinResolvent C i k ≤ (1 - α)⁻¹ := by
  simpa only [dobrushinResolvent_transpose, Matrix.transpose_apply] using
    dobrushinResolvent_row_sum_le (C := Cᵀ) (fun i j ↦ hC j i) hα hcol k
end DobrushinResolvent

/-! ### 3. Föllmer–Dobrushin comparison theorem -/
section FollmerComparison
private lemma isProbDist_siteCondDist_of_pos {I : Type*} {Ξ : I → Type*} [DecidableEq I]
    [∀ i, Fintype (Ξ i)] {ν : (∀ i, Ξ i) → ℝ} (hν : ∀ w, 0 ≤ ν w)
    {z : ∀ i, Ξ i} (hz : 0 < ν z) (i : I) : IsProbDist (siteCondDist ν i z) :=
  isProbDist_iff.mpr ⟨siteCondDist_nonneg hν i z, by
    have hm : 0 < siteCondMass ν i z := lt_of_lt_of_le hz (by
      simpa only [siteCondMass_def, Function.update_eq_self] using
        single_le_sum (fun u _ ↦ hν (Function.update z i u)) (mem_univ (z i)))
    simp only [siteCondDist_def, ← sum_div]; exact div_self hm.ne'⟩

private lemma abs_sum_sub_heatBathSite_le {I : Type*} {Ξ : I → Type*} [Fintype I] [DecidableEq I]
    [∀ i, Fintype (Ξ i)] [∀ i, DecidableEq (Ξ i)] {μ ν : (∀ i, Ξ i) → ℝ}
    (hμ_pos : ∀ z, 0 < μ z) (hν_prob : IsProbDist ν) (i : I) (h : (∀ k, Ξ k) → ℝ) :
    |∑ z, ν z * h z - ∑ z, ν z * (heatBathSite μ i *ᵥ h) z| ≤
      (∑ z, ν z * tvDistVec (siteCondDist μ i z) (siteCondDist ν i z)) * finSiteOsc h i := by
  have hinv : ∑ z, ν z * (heatBathSite ν i *ᵥ h) z = ∑ z, ν z * h z := by
    rw [show ∑ z, ν z * (heatBathSite ν i *ᵥ h) z = ∑ w, ν w * h w * ∑ z, heatBathSite ν i w z by
      simp_rw [Matrix.mulVec, dotProduct, mul_sum]; rw [sum_comm]
      exact sum_congr rfl fun w _ ↦ sum_congr rfl fun z _ ↦ by
        rw [← mul_assoc, isReversibleMeasure_heatBathSite ν i z w]; ring]
    refine sum_congr rfl fun w _ ↦ ?_
    rcases eq_or_lt_of_le (hν_prob.nonneg w) with hw0 | hwpos
    · simp [← hw0]
    · have h1 := heatBathSite_mulVec ν i (fun _ ↦ 1) w
      simp only [Matrix.mulVec, dotProduct, mul_one] at h1
      rw [h1, (isProbDist_siteCondDist_of_pos hν_prob.nonneg hwpos i).sum_eq_one, mul_one]
  rw [← hinv, ← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ ↦ ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hν_prob.nonneg z), abs_sub_comm, mul_assoc]
  rcases eq_or_lt_of_le (hν_prob.nonneg z) with hz0 | hzpos
  · simp [← hz0]
  · refine mul_le_mul_of_nonneg_left ?_ hzpos.le; rw [heatBathSite_mulVec, heatBathSite_mulVec]
    exact abs_sum_mul_sub_le_tvDistVec (isProbDist_siteCondDist hμ_pos i z)
      (isProbDist_siteCondDist_of_pos hν_prob.nonneg hzpos i) (fun u ↦ h (Function.update z i u))
      fun u₁ u₂ ↦ by
        rw [show Function.update z i u₂ = Function.update (Function.update z i u₁) i u₂ by simp]
        exact abs_sub_update_le_finSiteOsc h i (Function.update z i u₁) u₂

/-- **Föllmer–Dobrushin comparison theorem**: if $\mu > 0$ has Dobrushin row sums $\le \alpha < 1$
and $\nu$ is any probability law on $\Omega$, then
$|\mathbb{E}_\mu[f] - \mathbb{E}_\nu[f]| \le \sum_i (D b)_i\,\delta_i(f)$ where $D = (I -
C^\mu)^{-1}$ and $b_k = \sum_z \nu(z)\,d_{\mathrm{TV}}(\mu_k(\cdot \mid z_{-k}), \nu_k(\cdot \mid
z_{-k}))$. -/
theorem follmer_comparison {I : Type*} {Ξ : I → Type*} [Fintype I] [DecidableEq I]
    [∀ i, Fintype (Ξ i)] {μ ν : (∀ i, Ξ i) → ℝ} (hμ_prob : IsProbDist μ)
    (hμ_pos : ∀ z, 0 < μ z) (hν_prob : IsProbDist ν) {α : ℝ} (hα : α < 1)
    (hrow : ∀ i, ∑ k, dobrushinMatrix μ i k ≤ α) (f : (∀ i, Ξ i) → ℝ) :
    |∑ z, μ z * f z - ∑ z, ν z * f z| ≤
      ∑ i, (dobrushinResolvent (dobrushinMatrix μ) *ᵥ
        fun k ↦ ∑ z, ν z * tvDistVec (siteCondDist μ k z) (siteCondDist ν k z)) i *
          finSiteOsc f i := by
  classical
  by_cases hI : Nonempty I
  · set C := dobrushinMatrix μ; set D := dobrushinResolvent C
    set b : I → ℝ := fun k ↦ ∑ z, ν z * tvDistVec (siteCondDist μ k z) (siteCondDist ν k z)
    set v : I → ℝ := D *ᵥ b; set Q := heatBathScan μ; set n : ℝ := (Fintype.card I : ℝ)
    have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    have hn_ge : 1 ≤ n := Nat.one_le_cast.mpr Fintype.card_pos
    have hC_nn := dobrushinMatrix_nonneg μ
    have hv_nn (i : I) : 0 ≤ v i := sum_nonneg fun k _ ↦ mul_nonneg
      (dobrushinResolvent_nonneg hC_nn i k)
      (sum_nonneg fun z _ ↦ mul_nonneg (hν_prob.nonneg z) (tvDistVec_nonneg _ _))
    have hres (i : I) : v i - ∑ j, C i j * v j = b i := by
      have h1 : (1 - C) *ᵥ v = b := by
        rw [Matrix.mulVec_mulVec, dobrushinResolvent_one_sub_mul hC_nn hα hrow, Matrix.one_mulVec]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h1; exact congrFun h1 i
    let Φ : ((∀ k, Ξ k) → ℝ) → ℝ := fun h ↦ ∑ j, v j * finSiteOsc h j
    let S : ((∀ k, Ξ k) → ℝ) → ℝ := fun h ↦ ∑ j, finSiteOsc h j
    have havg (a : ℝ) (g : I → ℝ) : n⁻¹ * ∑ i, (a - g i) = a - n⁻¹ * ∑ i, g i := by
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_sub, ← mul_assoc,
        inv_mul_cancel₀ hn_pos.ne', one_mul]
    have hwt (w : I → ℝ) (hw : ∀ j, 0 ≤ w j) (h : (∀ k, Ξ k) → ℝ) :
        ∑ j, w j * finSiteOsc (Q *ᵥ h) j ≤ (∑ j, w j * finSiteOsc h j) -
          n⁻¹ * ∑ i, (w i - ∑ j, C i j * w j) * finSiteOsc h i := by
      have hsite (i : I) : ∑ j, w j * finSiteOsc (heatBathSite μ i *ᵥ h) j ≤
          (∑ j, w j * finSiteOsc h j) - (w i - ∑ j, C i j * w j) * finSiteOsc h i := by
        have hsum := sum_le_sum fun j (_ : j ∈ univ) ↦ show w j *
            finSiteOsc (heatBathSite μ i *ᵥ h) j ≤ (if j = i then 0 else w j * finSiteOsc h j) +
              C i j * w j * finSiteOsc h i from by
          by_cases hji : j = i
          · subst hji; simp [C]
          · simp only [hji, ↓reduceIte]; exact (mul_le_mul_of_nonneg_left
              (finSiteOsc_heatBathSite_of_ne hμ_pos h hji) (hw j)).trans_eq (by ring)
        rw [sum_add_distrib, ← sum_mul, sum_ite, sum_const_zero, zero_add,
          show (univ.filter fun j ↦ ¬j = i) = univ.erase i by ext; simp,
          sum_erase_eq_sub (mem_univ i)] at hsum; linarith
      have hosc_Q (j : I) : finSiteOsc (Q *ᵥ h) j ≤
          n⁻¹ * ∑ i, finSiteOsc (heatBathSite μ i *ᵥ h) j := by
        rw [show Q *ᵥ h = n⁻¹ • ∑ i : I, (heatBathSite μ i *ᵥ h) by
              ext z; simp [Q, n, heatBathScan_mulVec],
          finSiteOsc_smul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
        exact mul_le_mul_of_nonneg_left (finSiteOsc_sum_le univ _ j) (inv_nonneg.mpr hn_pos.le)
      calc ∑ j, w j * finSiteOsc (Q *ᵥ h) j
          ≤ n⁻¹ * ∑ i, ∑ j, w j * finSiteOsc (heatBathSite μ i *ᵥ h) j := by
            rw [mul_sum]; simp only [mul_sum]; rw [sum_comm]
            exact sum_le_sum fun j _ ↦ (mul_le_mul_of_nonneg_left (hosc_Q j) (hw j)).trans_eq
              (by simp only [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring)
        _ ≤ _ := (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ hsite i)
            (inv_nonneg.mpr hn_pos.le)).trans_eq (havg _ _)
    have htele : ∀ m : ℕ, |∑ z, ν z * f z - ∑ z, ν z * ((Q ^ m) *ᵥ f) z| +
        Φ ((Q ^ m) *ᵥ f) ≤ Φ f := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        set hm := (Q ^ m) *ᵥ f; have hΦ := hwt v hv_nn hm; simp_rw [hres] at hΦ
        have hQ_exp : |∑ z, ν z * hm z - ∑ z, ν z * (Q *ᵥ hm) z| ≤
            n⁻¹ * ∑ i, b i * finSiteOsc hm i := by
          rw [show ∑ z, ν z * hm z - ∑ z, ν z * (Q *ᵥ hm) z =
              n⁻¹ * ∑ i, (∑ z, ν z * hm z - ∑ z, ν z * (heatBathSite μ i *ᵥ hm) z) by
            rw [havg]; congr 1; simp only [Q, heatBathScan_mulVec, mul_sum]; rw [sum_comm]
            exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring,
            abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
          exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun i _ ↦ abs_sum_sub_heatBathSite_le hμ_pos hν_prob i hm))
            (inv_nonneg.mpr hn_pos.le)
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        have := abs_sub_le (∑ z, ν z * f z) (∑ z, ν z * hm z) (∑ z, ν z * (Q *ᵥ hm) z); linarith
    have hα0 : 0 ≤ α := by
      obtain ⟨i₀⟩ := hI; exact (sum_nonneg fun k _ ↦ hC_nn i₀ k).trans (hrow i₀)
    set q : ℝ := 1 - (1 - α) / n
    have hq0 : 0 ≤ q := by linarith [(div_le_one hn_pos).mpr (by linarith : 1 - α ≤ n)]
    have hq1 : q < 1 := by linarith [div_pos (by linarith : 0 < 1 - α) hn_pos]
    have hS_pow : ∀ m : ℕ, S ((Q ^ m) *ᵥ f) ≤ q ^ m * S f := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        set hm := (Q ^ m) *ᵥ f; rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ', mul_assoc]
        have h1 := hwt (fun _ ↦ 1) (fun _ ↦ zero_le_one) hm; simp only [one_mul, mul_one] at h1
        have h2 : n⁻¹ * ((1 - α) * S hm) ≤ n⁻¹ * ∑ i, (1 - ∑ j, C i j) * finSiteOsc hm i := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
          rw [mul_sum]; exact sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (by linarith [hrow i]) (finSiteOsc_nonneg hm i)
        have : S hm - n⁻¹ * ((1 - α) * S hm) = q * S hm := by
          dsimp only [q]; field_simp [hn_pos.ne']
        exact (by linarith : S (Q *ᵥ hm) ≤ q * S hm).trans (mul_le_mul_of_nonneg_left ih hq0)
    have hstat : ∀ m : ℕ, μ ᵥ* Q ^ m = μ := fun m ↦ by
      induction m with | zero => simp | succ m ih =>
        rw [pow_succ, ← Matrix.vecMul_vecMul, ih,
          (isReversibleMeasure_heatBathScan μ).isStationaryMeasure
            (isStochasticMatrix_heatBathScan hμ_pos)]
    have hmain_m (m : ℕ) : |∑ z, μ z * f z - ∑ z, ν z * f z| ≤ Φ f + 2 * (q ^ m * S f) := by
      set hm := (Q ^ m) *ᵥ f; obtain ⟨z₀⟩ := hμ_prob.nonempty
      have hμ_inv : ∑ z, μ z * hm z = ∑ z, μ z * f z := by
        simpa only [dotProduct, hstat m] using Matrix.dotProduct_mulVec μ (Q ^ m) f
      have hdev {π} (hπ : IsProbDist π) : |∑ z, π z * hm z - hm z₀| ≤ S hm := by
        rw [show ∑ z, π z * hm z - hm z₀ = ∑ z, π z * (hm z - hm z₀) by
          simp only [mul_sub, sum_sub_distrib, ← sum_mul, hπ.sum_eq_one, one_mul]]
        calc _ ≤ ∑ z, π z * S hm := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ ↦ by
              rw [abs_mul, abs_of_nonneg (hπ.nonneg z)]
              exact mul_le_mul_of_nonneg_left (abs_sub_le_sum_finSiteOsc hm z z₀) (hπ.nonneg z))
          _ = S hm := by rw [← sum_mul, hπ.sum_eq_one, one_mul]
      have hΦ_nn : 0 ≤ Φ hm := sum_nonneg fun j _ ↦ mul_nonneg (hv_nn j) (finSiteOsc_nonneg hm j)
      have hdev_μ := hμ_inv ▸ hdev hμ_prob
      have h1 := abs_sub_le (∑ z, μ z * hm z) (hm z₀) (∑ z, ν z * hm z)
      have h2 := abs_sub_le (∑ z, μ z * f z) (∑ z, ν z * hm z) (∑ z, ν z * f z)
      rw [hμ_inv, abs_sub_comm (hm z₀)] at h1; rw [abs_sub_comm (∑ z, ν z * hm z)] at h2
      linarith [htele m, hS_pow m, hdev_μ, hdev hν_prob]
    simpa only [zero_mul, mul_zero, add_zero] using ge_of_tendsto (tendsto_const_nhds.add
      (tendsto_const_nhds.mul ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul
        tendsto_const_nhds))) (Filter.Eventually.of_forall hmain_m)
  · have : IsEmpty I := not_nonempty_iff.mp hI
    simp [show μ default = 1 by simpa [Fintype.sum_unique] using hμ_prob.sum_eq_one,
      show ν default = 1 by simpa [Fintype.sum_unique] using hν_prob.sum_eq_one]
end FollmerComparison

/-! ### 4. Föllmer covariance estimate on Boolean hypercubes -/
section FollmerCovariance
/-- **Föllmer's covariance estimate**: for any strictly positive probability law $\mu$ on
`I → Bool` with $\sum_k C^\mu_{i, k} \le \alpha < 1$, and all observables $f, g$,
$|\mathrm{Cov}_\mu(f, g)| \le \frac{1}{4}\sum_{i, k \in I} \delta_i(f)\,D_{i, k}\,\delta_k(g)$. -/
theorem follmer_covariance_estimate {I : Type*} [Fintype I] [DecidableEq I]
    {μ : (I → Bool) → ℝ} (hμ_prob : IsProbDist μ) (hμ_pos : ∀ z, 0 < μ z)
    {α : ℝ} (hα : α < 1) (hrow : ∀ i, ∑ k, dobrushinMatrix μ i k ≤ α)
    (f g : (I → Bool) → ℝ) :
    |∑ z, μ z * f z * g z - (∑ z, μ z * f z) * (∑ z, μ z * g z)| ≤
      (1 / 4 : ℝ) * ∑ i, ∑ k,
        finSiteOsc f i * dobrushinResolvent (dobrushinMatrix μ) i k * finSiteOsc g k := by
  set D := dobrushinResolvent (dobrushinMatrix μ)
  set cov := ∑ z, μ z * f z * g z - (∑ z, μ z * f z) * (∑ z, μ z * g z)
  set R := (1 / 4 : ℝ) * ∑ i, ∑ k, finSiteOsc f i * D i k * finSiteOsc g k
  set mg := ∑ w, μ w * g w; let gt : (I → Bool) → ℝ := fun z ↦ g z - mg
  have hgt_mean : ∑ z, μ z * gt z = 0 := by
    simp only [gt, mul_sub, sum_sub_distrib, ← sum_mul, hμ_prob.sum_eq_one, one_mul, mg, sub_self]
  set M : ℝ := 1 + ∑ z, |gt z|
  have hM_pos : 0 < M := by linarith [sum_nonneg fun z (_ : z ∈ univ) ↦ abs_nonneg (gt z)]
  have hgt_le (z : I → Bool) : |gt z| ≤ M := by
    linarith [single_le_sum (fun w _ ↦ abs_nonneg (gt w)) (mem_univ z)]
  have hR_nn : 0 ≤ R := mul_nonneg (by norm_num) (sum_nonneg fun i _ ↦ sum_nonneg fun k _ ↦
    mul_nonneg (mul_nonneg (finSiteOsc_nonneg f i)
      (dobrushinResolvent_nonneg (dobrushinMatrix_nonneg μ) i k)) (finSiteOsc_nonneg g k))
  have hbound (ε : ℝ) (hε : 0 < ε) (hεM : ε ≤ (2 * M)⁻¹) : (1 - ε * M) * |cov| ≤ R := by
    have hεM_half : ε * M ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right hεM hM_pos.le).trans_eq (by field_simp [hM_pos.ne'])
    have hden_pos : 0 < 1 - ε * M := by linarith
    let ν : (I → Bool) → ℝ := fun z ↦ (1 + ε * gt z) * μ z
    have hν_pos (z : I → Bool) : 0 < ν z :=
      mul_pos (by nlinarith [neg_le_of_abs_le (hgt_le z)]) (hμ_pos z)
    have hν_prob : IsProbDist ν := isProbDist_iff.mpr ⟨fun z ↦ (hν_pos z).le, by
      simp only [ν, add_mul, one_mul, sum_add_distrib, hμ_prob.sum_eq_one]
      rw [show ∑ z, ε * gt z * μ z = ε * ∑ z, μ z * gt z by
        rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring, hgt_mean, mul_zero, add_zero]⟩
    have hdiff_eq : ∑ z, μ z * f z - ∑ z, ν z * f z = -(ε * cov) := by
      rw [show ∑ z, ν z * f z = ∑ z, μ z * f z + ε * ∑ z, μ z * gt z * f z by
        rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by dsimp only [ν]; ring,
        show ∑ z, μ z * gt z * f z = cov by
          simp only [gt, cov, mg, mul_sub, sub_mul, sum_sub_distrib]; congr 1
          · exact sum_congr rfl fun _ _ ↦ by ring
          · rw [sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring]; ring
    have htv_bd (k : I) (z : I → Bool) : tvDistVec (siteCondDist μ k z) (siteCondDist ν k z) ≤
        ε * ((1 / 4 : ℝ) * finSiteOsc g k) / (1 - ε * M) := by
      rw [tvDistVec_bool_eq_abs_true (isProbDist_siteCondDist hμ_pos k z)
        (isProbDist_siteCondDist hν_pos k z)]
      set zT := Function.update z k true; set zF := Function.update z k false
      set p := siteCondDist μ k z true; set q := siteCondDist μ k z false
      set Zμ := siteCondMass μ k z; set Ek := p * gt zT + q * gt zF
      have hp_nn : 0 ≤ p := siteCondDist_nonneg (fun w ↦ (hμ_pos w).le) k z true
      have hq_nn : 0 ≤ q := siteCondDist_nonneg (fun w ↦ (hμ_pos w).le) k z false
      have hpq : p + q = 1 := by simpa [Fintype.sum_bool] using sum_siteCondDist hμ_pos k z
      have hZμ : 0 < Zμ := siteCondMass_pos hμ_pos k z
      have h1Ek : 1 - ε * M ≤ 1 + ε * Ek := by
        have := abs_add_le (p * gt zT) (q * gt zF)
        rw [abs_mul, abs_mul, abs_of_nonneg hp_nn, abs_of_nonneg hq_nn] at this
        have hEk : |Ek| ≤ M := by nlinarith [hgt_le zT, hgt_le zF]
        nlinarith [neg_le_of_abs_le hEk]
      have hμT : μ zT = p * Zμ := (div_mul_cancel₀ _ hZμ.ne').symm
      have hμF : μ zF = q * Zμ := (div_mul_cancel₀ _ hZμ.ne').symm
      rw [show siteCondDist μ k z true - siteCondDist ν k z true =
          -(ε * (p * q) * (g zT - g zF) / (1 + ε * Ek)) by
        rw [siteCondDist_def ν k z true, show siteCondMass ν k z = Zμ * (1 + ε * Ek) by
          rw [siteCondMass_def, Fintype.sum_bool]; dsimp only [ν, Ek]; rw [hμT, hμF]; nlinarith]
        change p - (1 + ε * gt zT) * μ zT / (Zμ * (1 + ε * Ek)) = _
        rw [hμT]; field_simp [hZμ.ne', (by linarith : 1 + ε * Ek ≠ 0)]
        dsimp only [Ek]; rw [show g zT - g zF = gt zT - gt zF by dsimp only [gt]; ring,
          show q = 1 - p by linarith]; ring,
        abs_neg, abs_div, abs_mul, abs_mul, abs_of_pos hε,
        abs_of_nonneg (mul_nonneg hp_nn hq_nn), abs_of_pos (by linarith : 0 < 1 + ε * Ek)]
      refine (div_le_div_of_nonneg_right ?_ (by linarith)).trans (div_le_div_of_nonneg_left
        (mul_nonneg hε.le (mul_nonneg (by norm_num) (finSiteOsc_nonneg g k))) hden_pos h1Ek)
      rw [mul_assoc]; refine mul_le_mul_of_nonneg_left (mul_le_mul
        (by nlinarith [sq_nonneg (p - q), hpq]) (by
          rw [show zF = Function.update zT k false by simp [zT, zF]]
          exact abs_sub_update_le_finSiteOsc g k zT false) (abs_nonneg _) (by norm_num)) hε.le
    have hcomp := follmer_comparison hμ_prob hμ_pos hν_prob hα hrow f
    rw [hdiff_eq, abs_neg, abs_mul, abs_of_pos hε] at hcomp
    have hcomp2 : ε * |cov| ≤ ε * (R / (1 - ε * M)) :=
      calc _ ≤ ∑ i, (∑ k, D i k * (ε * ((1 / 4 : ℝ) * finSiteOsc g k) / (1 - ε * M))) *
              finSiteOsc f i := hcomp.trans (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
            (sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ((sum_le_sum fun z _ ↦
              mul_le_mul_of_nonneg_left (htv_bd k z) (hν_prob.nonneg z)).trans_eq
              (by rw [← sum_mul, hν_prob.sum_eq_one, one_mul]))
              (dobrushinResolvent_nonneg (dobrushinMatrix_nonneg μ) i k)) (finSiteOsc_nonneg f i))
        _ = ε * (R / (1 - ε * M)) := by
            simp only [R, mul_sum, sum_mul, sum_div]
            exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
    have hdiv := le_of_mul_le_mul_left hcomp2 hε; rwa [le_div_iff₀ hden_pos, mul_comm] at hdiv
  by_contra hlt; push Not at hlt
  have hcov_pos : 0 < |cov| := lt_of_le_of_lt hR_nn hlt
  set ε : ℝ := min ((2 * M)⁻¹) ((|cov| - R) / (2 * M * |cov|))
  have h1 := hbound ε (lt_min (inv_pos.mpr (by positivity))
    (div_pos (sub_pos.mpr hlt) (by positivity))) (min_le_left _ _)
  have h2 : ε * (M * |cov|) ≤ (|cov| - R) / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (mul_pos hM_pos hcov_pos).le).trans_eq
      (by field_simp [hM_pos.ne', hcov_pos.ne'])
  linarith
end FollmerCovariance

/-! ### 5. Ising single-site conditionals, Dobrushin bounds, and interacting `Fin 2` witnesses -/
section IsingDobrushin
variable {V : Type*} [Fintype V]
/-- Local effective field $m_i(\sigma) = \sum_{j \in V} J_{i, j} s(\sigma_j) + h_i$ at site $i$. -/
noncomputable def isingLocalField (J : Matrix V V ℝ) (h : V → ℝ) (i : V) (σ : V → Bool) : ℝ :=
  ∑ j : V, J i j * isingSpin (σ j) + h i

/-- Definitional unfolding of `isingLocalField`. -/
lemma isingLocalField_def (J : Matrix V V ℝ) (h : V → ℝ) (i : V) (σ : V → Bool) :
    isingLocalField J h i σ = ∑ j : V, J i j * isingSpin (σ j) + h i := rfl
variable [DecidableEq V]
/-- When $J_{i, i} = 0$, updating spin $i$ leaves `isingLocalField J h i σ` unchanged. -/
@[simp, grind =] theorem isingLocalField_update_self {J : Matrix V V ℝ} {i : V} (hdiag : J i i = 0)
    (h : V → ℝ) (σ : V → Bool) (u : Bool) :
    isingLocalField J h i (Function.update σ i u) = isingLocalField J h i σ := by
  simp only [isingLocalField_def]; congr 1
  exact sum_congr rfl fun j _ ↦ by
    by_cases hji : j = i <;> [ (subst hji; simp [hdiag]); simp [hji] ]

private lemma isingHamiltonian_update_true_sub_false {J : Matrix V V ℝ} (hJ_symm : J.IsSymm)
    {i : V} (hdiag : J i i = 0) (h : V → ℝ) (σ : V → Bool) :
    -isingHamiltonian J h (Function.update σ i true) -
      (-isingHamiltonian J h (Function.update σ i false)) = 2 * isingLocalField J h i σ := by
  set σT := Function.update σ i true; set σF := Function.update σ i false
  have hd (a : V) : isingSpin (σT a) - isingSpin (σF a) = if a = i then 2 else 0 := by
    by_cases ha : a = i <;> [ (subst ha; simp [σT, σF]; norm_num); simp [σT, σF, ha] ]
  have h1 (τ : V → Bool) (hτ : ∀ j, j ≠ i → τ j = σ j) :
      ∑ a, ∑ b, J a b * (isingSpin (σT a) - isingSpin (σF a)) * isingSpin (τ b) =
        2 * ∑ j, J i j * isingSpin (σ j) := by
    rw [Fintype.sum_eq_single i (fun a ha ↦ by simp [hd a, ha]), hd i]
    simp only [↓reduceIte, mul_sum]; exact sum_congr rfl fun j _ ↦ by
      by_cases hj : j = i <;> [ (subst hj; simp [hdiag]); (rw [hτ j hj]; ring) ]
  have hquad : ∑ a, ∑ b, J a b * isingSpin (σT a) * isingSpin (σT b) -
      ∑ a, ∑ b, J a b * isingSpin (σF a) * isingSpin (σF b) = 4 * ∑ j, J i j * isingSpin (σ j) := by
    rw [show ∑ a, ∑ b, J a b * isingSpin (σT a) * isingSpin (σT b) -
        ∑ a, ∑ b, J a b * isingSpin (σF a) * isingSpin (σF b) =
        (∑ a, ∑ b, J a b * (isingSpin (σT a) - isingSpin (σF a)) * isingSpin (σT b)) +
          ∑ a, ∑ b, J a b * (isingSpin (σT a) - isingSpin (σF a)) * isingSpin (σF b) by
      rw [show (∑ a, ∑ b, J a b * (isingSpin (σT a) - isingSpin (σF a)) * isingSpin (σF b)) =
          ∑ a, ∑ b, J a b * isingSpin (σF a) * (isingSpin (σT b) - isingSpin (σF b)) by
        rw [sum_comm]; exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by
          rw [hJ_symm.apply b a]; ring]
      simp only [← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring,
      h1 σT fun _ hj ↦ by simp [σT, hj], h1 σF fun _ hj ↦ by simp [σF, hj]]; ring
  have hlin : ∑ a, h a * isingSpin (σT a) - ∑ a, h a * isingSpin (σF a) = 2 * h i := by
    rw [← sum_sub_distrib]; simp_rw [← mul_sub, hd]
    rw [Fintype.sum_eq_single i (fun a ha ↦ by simp [ha])]; simp [mul_comm]
  simp only [isingHamiltonian_def, isingLocalField_def]; linarith

/-- Single-site conditional probability of spin $+1$:
$\mu_i(\top \mid \sigma_{-i}) = \frac{1 + \tanh(m_i(\sigma))}{2}$. -/
theorem siteCondDist_isingGibbsVec_true {J : Matrix V V ℝ} (hJ_symm : J.IsSymm)
    {i : V} (hdiag : J i i = 0) (h : V → ℝ) (σ : V → Bool) :
    siteCondDist (isingGibbsVec 1 J h) i σ true =
      (1 + Real.tanh (isingLocalField J h i σ)) / 2 := by
  set m := isingLocalField J h i σ
  set wT := isingBoltzmannWeight 1 J h (Function.update σ i true)
  set wF := isingBoltzmannWeight 1 J h (Function.update σ i false)
  have hwF : 0 < wF := isingBoltzmannWeight_pos 1 J h _
  rw [show siteCondDist (isingGibbsVec 1 J h) i σ true = wT / (wT + wF) by
    rw [siteCondDist_def, siteCondMass_def, Fintype.sum_bool]
    simp only [isingGibbsVec_def, ← add_div]
    exact div_div_div_cancel_right₀ (isingPartition_pos 1 J h).ne' _ _,
    show wT = Real.exp (2 * m) * wF by
      dsimp only [wT, wF]; rw [isingBoltzmannWeight_def, isingBoltzmannWeight_def, ← Real.exp_add]
      congr 1; linarith [isingHamiltonian_update_true_sub_false hJ_symm hdiag h σ], Real.tanh_eq]
  have hden : Real.exp (2 * m) * wF + wF ≠ 0 := (add_pos (mul_pos (Real.exp_pos _) hwF) hwF).ne'
  field_simp [hden, (add_pos (Real.exp_pos m) (Real.exp_pos (-m))).ne']
  rw [show Real.exp (2 * m) = Real.exp m * Real.exp m by rw [← Real.exp_add]; congr 1; ring]
  have he : Real.exp (-m) * Real.exp m = 1 := by rw [← Real.exp_add]; simp
  linear_combination 2 * Real.exp m * he

/-- Single-site conditional probability of spin $-1$:
$\mu_i(\bot \mid \sigma_{-i}) = \frac{1 - \tanh(m_i(\sigma))}{2}$. -/
theorem siteCondDist_isingGibbsVec_false {J : Matrix V V ℝ} (hJ_symm : J.IsSymm)
    {i : V} (hdiag : J i i = 0) (h : V → ℝ) (σ : V → Bool) :
    siteCondDist (isingGibbsVec 1 J h) i σ false =
      (1 - Real.tanh (isingLocalField J h i σ)) / 2 := by
  have hsum := sum_siteCondDist (isingGibbsVec_pos 1 J h) i σ
  rw [Fintype.sum_bool, siteCondDist_isingGibbsVec_true hJ_symm hdiag h σ] at hsum; linarith

/-- Single-site conditional spin expectation equals $\tanh(m_i(\sigma))$. -/
theorem ising_cond_expect_spin_eq_tanh {J : Matrix V V ℝ} (hJ_symm : J.IsSymm)
    {i : V} (hdiag : J i i = 0) (h : V → ℝ) (σ : V → Bool) :
    ∑ u : Bool, siteCondDist (isingGibbsVec 1 J h) i σ u * isingSpin u =
      Real.tanh (isingLocalField J h i σ) := by
  rw [Fintype.sum_bool, siteCondDist_isingGibbsVec_true hJ_symm hdiag h σ,
    siteCondDist_isingGibbsVec_false hJ_symm hdiag h σ, isingSpin_true, isingSpin_false]; ring

/-- Single-site conditional spin variance equals $\cosh(m_i(\sigma))^{-2}$. -/
theorem ising_cond_var_spin_eq_sech_sq {J : Matrix V V ℝ} (hJ_symm : J.IsSymm)
    {i : V} (hdiag : J i i = 0) (h : V → ℝ) (σ : V → Bool) :
    ∑ u : Bool, siteCondDist (isingGibbsVec 1 J h) i σ u *
        (isingSpin u - Real.tanh (isingLocalField J h i σ)) ^ 2 =
      (Real.cosh (isingLocalField J h i σ))⁻¹ ^ 2 := by
  set m := isingLocalField J h i σ
  rw [Fintype.sum_bool, siteCondDist_isingGibbsVec_true hJ_symm hdiag h σ,
    siteCondDist_isingGibbsVec_false hJ_symm hdiag h σ, isingSpin_true, isingSpin_false,
    show (1 + Real.tanh m) / 2 * (1 - Real.tanh m) ^ 2 +
      (1 - Real.tanh m) / 2 * (-1 - Real.tanh m) ^ 2 = 1 - Real.tanh m ^ 2 by ring,
    Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos m).ne']; linarith [Real.cosh_sq_sub_sinh_sq m]

private lemma hasDerivAt_tanh (t : ℝ) : HasDerivAt Real.tanh ((Real.cosh t)⁻¹ ^ 2) t := by
  have hdiv := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'
  rw [show Real.sinh / Real.cosh = Real.tanh from
    funext fun x ↦ (Real.tanh_eq_sinh_div_cosh x).symm] at hdiv
  refine hdiv.congr_deriv ?_
  field_simp [(Real.cosh_pos t).ne']; linarith [Real.cosh_sq_sub_sinh_sq t]

private lemma abs_tanh_sub_le (x y : ℝ) : |Real.tanh x - Real.tanh y| ≤ |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]; exact this y x (le_of_not_ge hxy)
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.tanh (fun t ↦ (Real.cosh t)⁻¹ ^ 2) hlt
      (fun t _ ↦ (hasDerivAt_tanh t).continuousAt.continuousWithinAt) fun t _ ↦ hasDerivAt_tanh t
    rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hc
    rw [abs_sub_comm, abs_sub_comm x y, show Real.tanh y - Real.tanh x =
        (Real.cosh c)⁻¹ ^ 2 * (y - x) by linarith, abs_mul, abs_of_nonneg (sq_nonneg _),
      abs_of_pos (sub_pos.mpr hlt)]
    have := inv_le_one_of_one_le₀ (Real.one_le_cosh c)
    exact mul_le_of_le_one_left (sub_pos.mpr hlt).le
      (by nlinarith [inv_nonneg.mpr (Real.cosh_pos c).le])

/-- Dobrushin interdependence bound for the unit-temperature Ising model:
$C^{\mu_{1, J, h}}_{i, k} \le |J_{i, k}|$. -/
theorem dobrushinMatrix_isingGibbsVec_le {J : Matrix V V ℝ} (hJ_symm : J.IsSymm)
    {i : V} (hdiag : J i i = 0) (h : V → ℝ) (k : V) :
    dobrushinMatrix (isingGibbsVec 1 J h) i k ≤ |J i k| := by
  by_cases hik : i = k
  · subst hik; simp
  · rw [dobrushinMatrix_bool_eq_sup'_abs_flip (isingGibbsVec_pos 1 J h) hik]
    refine Finset.sup'_le _ _ fun σ _ ↦ ?_
    rw [siteCondDist_isingGibbsVec_true hJ_symm hdiag h σ,
      siteCondDist_isingGibbsVec_true hJ_symm hdiag h (Function.update σ k (!σ k))]
    set m₁ := isingLocalField J h i σ; set m₂ := isingLocalField J h i (Function.update σ k (!σ k))
    have hm : m₁ - m₂ = 2 * J i k * isingSpin (σ k) := by
      simp only [m₁, m₂, isingLocalField_def, add_sub_add_right_eq_sub, ← sum_sub_distrib]
      rw [Fintype.sum_eq_single k (fun j hjk ↦ by simp [hjk])]
      simp only [Function.update_self, isingSpin_not]; ring
    rw [show (1 + Real.tanh m₁) / 2 - (1 + Real.tanh m₂) / 2 =
        (1 / 2 : ℝ) * (Real.tanh m₁ - Real.tanh m₂) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact (mul_le_mul_of_nonneg_left (abs_tanh_sub_le m₁ m₂) (by norm_num)).trans_eq (by
      rw [hm, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_isingSpin]; ring)

/-- Entrywise Dobrushin resolvent domination for the unit-temperature Ising model. -/
theorem dobrushinResolvent_ising_le {J : Matrix V V ℝ} (hJ_symm : J.IsSymm)
    (hJ_diag : ∀ v, J v v = 0) (h : V → ℝ) {α : ℝ} (hα : α < 1)
    (hrow : ∀ i, ∑ j, |J i j| ≤ α) (i k : V) :
    dobrushinResolvent (dobrushinMatrix (isingGibbsVec 1 J h)) i k ≤
      dobrushinResolvent (Matrix.of fun a b ↦ |J a b|) i k :=
  dobrushinResolvent_mono (dobrushinMatrix_nonneg _)
    (fun a b ↦ dobrushinMatrix_isingGibbsVec_le hJ_symm (hJ_diag a) h b) hα hrow i k

/-- Row-sum Dobrushin resolvent bound for the unit-temperature Ising model. -/
theorem dobrushinResolvent_ising_row_sum_le {J : Matrix V V ℝ} (hJ_symm : J.IsSymm)
    (hJ_diag : ∀ v, J v v = 0) (h : V → ℝ) {α : ℝ} (hα : α < 1)
    (hrow : ∀ i, ∑ j, |J i j| ≤ α) (i : V) :
    ∑ k, dobrushinResolvent (dobrushinMatrix (isingGibbsVec 1 J h)) i k ≤ (1 - α)⁻¹ :=
  dobrushinResolvent_row_sum_le (dobrushinMatrix_nonneg _) hα
    (fun a ↦ (sum_le_sum fun b _ ↦ dobrushinMatrix_isingGibbsVec_le hJ_symm (hJ_diag a) h b).trans
      (hrow a)) i

/-- Column-sum Dobrushin resolvent bound for the unit-temperature Ising model. -/
theorem dobrushinResolvent_ising_col_sum_le {J : Matrix V V ℝ} (hJ_symm : J.IsSymm)
    (hJ_diag : ∀ v, J v v = 0) (h : V → ℝ) {α : ℝ} (hα : α < 1)
    (hrow : ∀ i, ∑ j, |J i j| ≤ α) (k : V) :
    ∑ i, dobrushinResolvent (dobrushinMatrix (isingGibbsVec 1 J h)) i k ≤ (1 - α)⁻¹ :=
  dobrushinResolvent_col_sum_le (dobrushinMatrix_nonneg _) hα (fun b ↦ (sum_le_sum fun a _ ↦
    (dobrushinMatrix_isingGibbsVec_le hJ_symm (hJ_diag a) h b).trans_eq
      (congrArg abs (hJ_symm.apply b a))).trans (hrow b)) k
end IsingDobrushin

/-! ### 6. Concrete interacting `Fin 2` non-vacuity and sharpness witnesses -/
section Witnesses
/-- Exact Dobrushin resolvent entries for `coupledBoolPairDist` ($C_{0, 1} = C_{1, 0} = 1 / 2$):
$D_{i, i} = 4 / 3$ and $D_{i, j} = 2 / 3$ for $i \ne j$. -/
theorem dobrushinResolvent_coupledBoolPairDist (i j : Fin 2) :
    dobrushinResolvent (dobrushinMatrix coupledBoolPairDist) i j =
      if i = j then 4 / 3 else 2 / 3 := by
  set C := dobrushinMatrix coupledBoolPairDist
  have h01 : C 0 1 = 1 / 2 := dobrushinMatrix_coupledBoolPairDist_offDiag (by decide)
  have h10 : C 1 0 = 1 / 2 := dobrushinMatrix_coupledBoolPairDist_offDiag (by decide)
  have hid := dobrushinResolvent_one_sub_mul (dobrushinMatrix_nonneg coupledBoolPairDist)
    (by norm_num : (1 / 2 : ℝ) < 1) fun a ↦ by fin_cases a <;> simp [Fin.sum_univ_two, C, h01, h10]
  have e00 := congrFun (congrFun hid 0) 0; have e10 := congrFun (congrFun hid 1) 0
  have e01 := congrFun (congrFun hid 0) 1; have e11 := congrFun (congrFun hid 1) 1
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Fin.sum_univ_two,
    dobrushinMatrix_diag, h01, h10, C] at e00 e10 e01 e11
  norm_num at e00 e10 e01 e11; fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- Concrete interacting `Fin 2` Ising Dobrushin witness with coupling $1 / 4$ and zero field:
$0 < C^\mu_{0, 1} \le 1 / 4$ and resolvent row and column sums are bounded by $4 / 3$. -/
theorem ising_dobrushin_fin_two_witness :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1 / 4
    let μ := isingGibbsVec 1 J (fun _ ↦ 0)
    0 < dobrushinMatrix μ 0 1 ∧ dobrushinMatrix μ 0 1 ≤ 1 / 4 ∧
      (∑ k : Fin 2, dobrushinResolvent (dobrushinMatrix μ) 0 k ≤ 4 / 3) ∧
      (∑ i : Fin 2, dobrushinResolvent (dobrushinMatrix μ) i 0 ≤ 4 / 3) := by
  intro J μ
  have hJ_symm : J.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [J]
  have hJ_diag : ∀ v : Fin 2, J v v = 0 := fun v ↦ by simp [J]
  have hrow : ∀ i : Fin 2, ∑ j : Fin 2, |J i j| ≤ (1 / 4 : ℝ) := fun i ↦ by
    fin_cases i <;> simp [Fin.sum_univ_two, J]
  have hpos : 0 < dobrushinMatrix μ 0 1 := by
    rw [dobrushinMatrix_bool_eq_sup'_abs_flip (isingGibbsVec_pos 1 J _) (by decide)]
    refine lt_of_lt_of_le ?_ (le_sup' _ (mem_univ (fun _ : Fin 2 ↦ true)))
    rw [siteCondDist_isingGibbsVec_true hJ_symm (hJ_diag 0),
      siteCondDist_isingGibbsVec_true hJ_symm (hJ_diag 0),
      show isingLocalField J (fun _ ↦ 0) 0 (fun _ ↦ true) = 1 / 4 by
        simp [isingLocalField_def, Fin.sum_univ_two, J],
      show isingLocalField J (fun _ ↦ 0) 0
          (Function.update (fun _ : Fin 2 ↦ true) 1 (!(fun _ : Fin 2 ↦ true) 1)) = -(1 / 4) by
        simp [isingLocalField_def, Fin.sum_univ_two, J], Real.tanh_neg]
    have ht : 0 < Real.tanh (1 / 4) := by
      rw [Real.tanh_eq]; exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num)))
        (add_pos (Real.exp_pos _) (Real.exp_pos _))
    rw [show (1 + Real.tanh (1 / 4)) / 2 - (1 + -Real.tanh (1 / 4)) / 2 = Real.tanh (1 / 4) by ring,
      abs_of_pos ht]; exact ht
  exact ⟨hpos,
    (dobrushinMatrix_isingGibbsVec_le hJ_symm (hJ_diag 0) (fun _ ↦ 0) 1).trans_eq (by simp [J]),
    (dobrushinResolvent_ising_row_sum_le hJ_symm hJ_diag (fun _ ↦ 0)
      (by norm_num : (1 / 4 : ℝ) < 1) hrow 0).trans_eq (by norm_num),
    (dobrushinResolvent_ising_col_sum_le hJ_symm hJ_diag (fun _ ↦ 0)
      (by norm_num : (1 / 4 : ℝ) < 1) hrow 0).trans_eq (by norm_num)⟩
end Witnesses
end ProbabilityTheory
