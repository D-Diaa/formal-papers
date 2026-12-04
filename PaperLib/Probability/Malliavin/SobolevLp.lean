module

public import PaperLib.Probability.Malliavin.DerivativeSkorokhod.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Higher-Order Malliavin–Sobolev Spaces $\mathbb{D}^{k,p}$, Minkowski Inequalities, and Chain Bounds

Abstract axiomatic framework `ProbabilityTheory.IsMalliavinCalculus`, higher-order Malliavin–Sobolev
membership `ProbabilityTheory.MemMalliavinSobolev` and norms
`ProbabilityTheory.malliavinSobolevNorm`
($\|Z\|_{k, p} = \|Z\|_{L^p(P)} + \sum_{r=1}^k \|D^r Z\|_{L^p(P; H)}$), higher-order chain-rule
defects `ProbabilityTheory.chainRuleDefect` ($\Gamma^k(g, X) = D^k(g \circ X) - g'(X) D^k X$),
Minkowski integral inequalities on $L^p$ and $\mathbb{D}^{k, p}$, nonlinear composition and
difference bounds, Leibniz product and power bounds, and a concrete bridge to
`PaperLib.Probability.Malliavin.DerivativeSkorokhod.Basic` instantiating the one-dimensional
Gaussian calculus on $(\mathbb{R}, \mathcal{N}(0, 1))$ with positive and negative witnesses.

## Main declarations

- `ProbabilityTheory.IsMalliavinCalculus`, `ProbabilityTheory.MemMalliavinSobolev`,
  `ProbabilityTheory.malliavinSobolevNorm`, `ProbabilityTheory.chainRuleDefect`: axiomatic
  Malliavin calculus triple $(D, D_{\mathrm{iter}}, \delta)$, guarded $\mathbb{D}^{k, p}(P)$
  membership and norm, and $k$-th order chain-rule defect.
- `ProbabilityTheory.memLp_integral`, `ProbabilityTheory.lpNorm_integral_le`,
  `ProbabilityTheory.memMalliavinSobolev_integral`,
  `ProbabilityTheory.malliavinSobolevNorm_integral_le`,
  `ProbabilityTheory.malliavinSobolevNorm_finsetSum_le`: Minkowski's integral inequality for Bochner
  integrals in $L^p(P)$ and $\mathbb{D}^{k, p}(P)$.
- `ProbabilityTheory.memMalliavinSobolev_comp_one`,
  `ProbabilityTheory.malliavinSobolevNorm_comp_one_le`,
  `ProbabilityTheory.malliavinSobolevNorm_comp_two_le`,
  `ProbabilityTheory.malliavinSobolevNorm_comp_two_le_sq`,
  `ProbabilityTheory.malliavinSobolevNorm_comp_sub_one_le`,
  `ProbabilityTheory.malliavinSobolevNorm_comp_sub_two_le`: $C^1$, $C^2$, and $C^3$ composition and
  composition-difference bounds in $\mathbb{D}^{1, p}$ and $\mathbb{D}^{2, p}$.
- `ProbabilityTheory.memMalliavinSobolev_mul`,
  `ProbabilityTheory.malliavinSobolevNorm_mul_le`,
  `ProbabilityTheory.malliavinSobolevNorm_mul_one_le`,
  `ProbabilityTheory.malliavinSobolevNorm_mul_two_le`,
  `ProbabilityTheory.malliavinSobolevNorm_mul_three_le`,
  `ProbabilityTheory.malliavinSobolevNorm_sub_pow_le`: Leibniz product and power bounds in
  $\mathbb{D}^{k, p}(P)$.
- `ProbabilityTheory.gaussianDeriv`, `ProbabilityTheory.gaussianIteratedDeriv`,
  `ProbabilityTheory.gaussianDiv`, `ProbabilityTheory.gaussianDeriv_eq_coordPartial`,
  `ProbabilityTheory.gaussianDiv_eq_classicalSkorokhodDiv`,
  `ProbabilityTheory.instIsMalliavinCalculusGaussian`,
  `ProbabilityTheory.integral_gaussianDeriv_mul_eq_integral_mul_gaussianDiv`,
  `ProbabilityTheory.memMalliavinSobolev_id_gaussian`,
  `ProbabilityTheory.malliavinSobolevNorm_id_gaussian_one_two`,
  `ProbabilityTheory.not_isMalliavinCalculus_id`,
  `ProbabilityTheory.not_memMalliavinSobolev_exp_half_sq`,
  `ProbabilityTheory.not_ibp_heaviside_gaussian`: concrete 1D Gaussian Malliavin calculus bridged to
  `coordPartial` and `classicalSkorokhodDiv`, with positive and negative witnesses.
-/

@[expose] public section

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal

namespace ProbabilityTheory

section AbstractSobolevNorms

/-- Axiomatic first- and higher-order Malliavin calculus triple `(D, D_iter, δ)` with tangent
space `H`. Smoothness-dependent additivity, Leibniz, chain, and duality laws are passed explicitly
where required. -/
class IsMalliavinCalculus {Ω H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (D : (Ω → ℝ) → Ω → H) (D_iter : ℕ → (Ω → ℝ) → Ω → H) (δ : (Ω → H) → Ω → ℝ) : Prop where
  iterated_one : D_iter 1 = D
  iterated_const : ∀ {k : ℕ}, 1 ≤ k → ∀ c : ℝ, D_iter k (fun _ ↦ c) = 0
  iterated_const_mul :
    ∀ (k : ℕ) (c : ℝ) (X : Ω → ℝ), D_iter k (fun ω ↦ c * X ω) = fun ω ↦ c • D_iter k X ω
  div_zero : δ 0 = 0
  div_const_smul : ∀ (c : ℝ) (u : Ω → H), δ (fun ω ↦ c • u ω) = fun ω ↦ c * δ u ω

section DerivedCalculusLaws
variable {Ω H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {D : (Ω → ℝ) → Ω → H} {D_iter : ℕ → (Ω → ℝ) → Ω → H} {δ : (Ω → H) → Ω → ℝ}

/-- First-order derivative of a constant vanishes under `IsMalliavinCalculus`. -/
lemma IsMalliavinCalculus.deriv_const [h : IsMalliavinCalculus D D_iter δ] (c : ℝ) :
    D (fun _ ↦ c) = 0 := by rw [← h.iterated_one]; exact h.iterated_const le_rfl c

/-- First-order derivative commutes with constant scalar multiplication under
`IsMalliavinCalculus`. -/
lemma IsMalliavinCalculus.deriv_const_mul [h : IsMalliavinCalculus D D_iter δ] (c : ℝ)
    (X : Ω → ℝ) : D (fun ω ↦ c * X ω) = fun ω ↦ c • D X ω := by
  rw [← h.iterated_one]; exact h.iterated_const_mul 1 c X

/-- Higher-order derivative commutes with negation under `IsMalliavinCalculus`. -/
lemma IsMalliavinCalculus.iterated_neg [h : IsMalliavinCalculus D D_iter δ] (k : ℕ) (X : Ω → ℝ) :
    D_iter k (fun ω ↦ -X ω) = fun ω ↦ -D_iter k X ω := by
  simpa only [neg_one_mul, neg_one_smul] using h.iterated_const_mul k (-1 : ℝ) X

/-- Divergence commutes with negation under `IsMalliavinCalculus`. -/
lemma IsMalliavinCalculus.div_neg [h : IsMalliavinCalculus D D_iter δ] (u : Ω → H) :
    δ (fun ω ↦ -u ω) = fun ω ↦ -δ u ω := by
  simpa only [neg_one_smul, neg_one_mul] using h.div_const_smul (-1 : ℝ) u

/-- Higher-order chain-rule defect $\Gamma^k(g, X) = D^k(g \circ X) - g'(X) D^k X$. -/
noncomputable def chainRuleDefect (D_iter : ℕ → (Ω → ℝ) → Ω → H) (k : ℕ) (g : ℝ → ℝ) (X : Ω → ℝ)
    (ω : Ω) : H := D_iter k (fun ω' ↦ g (X ω')) ω - deriv g (X ω) • D_iter k X ω

/-- Definitional expansion of `chainRuleDefect`. -/
lemma chainRuleDefect_def (D_iter : ℕ → (Ω → ℝ) → Ω → H) (k : ℕ) (g : ℝ → ℝ) (X : Ω → ℝ) :
    chainRuleDefect D_iter k g X =
      fun ω ↦ D_iter k (fun ω' ↦ g (X ω')) ω - deriv g (X ω) • D_iter k X ω := rfl

/-- Pointwise evaluation of `chainRuleDefect`. -/
@[simp, grind =] lemma chainRuleDefect_apply (D_iter : ℕ → (Ω → ℝ) → Ω → H) (k : ℕ) (g : ℝ → ℝ)
    (X : Ω → ℝ) (ω : Ω) :
    chainRuleDefect D_iter k g X ω =
      D_iter k (fun ω' ↦ g (X ω')) ω - deriv g (X ω) • D_iter k X ω := rfl

/-- At order $k = 1$, the chain rule eliminates `chainRuleDefect`. -/
theorem chainRuleDefect_one [h : IsMalliavinCalculus D D_iter δ] {g : ℝ → ℝ} {X : Ω → ℝ}
    (hchain : D (fun ω ↦ g (X ω)) = fun ω ↦ deriv g (X ω) • D X ω) (ω : Ω) :
    chainRuleDefect D_iter 1 g X ω = 0 := by
  rw [chainRuleDefect_apply, h.iterated_one, hchain, sub_self]

end DerivedCalculusLaws

section SobolevProperties
variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
variable {D_iter : ℕ → (Ω → ℝ) → Ω → H}

/-- Membership $X \in \mathbb{D}^{k, p}(P)$ in the $k$-th Malliavin–Sobolev space of order
$p \in [0, \infty]$ relative to the iterated derivative operator `D_iter`. -/
def MemMalliavinSobolev (D_iter : ℕ → (Ω → ℝ) → Ω → H) (X : Ω → ℝ) (k : ℕ) (p : ℝ≥0∞)
    (P : Measure Ω) : Prop := MemLp X p P ∧ ∀ r ∈ Finset.Icc 1 k, MemLp (D_iter r X) p P

/-- Characterization of `MemMalliavinSobolev`. -/
@[simp, grind =] lemma memMalliavinSobolev_iff (D_iter : ℕ → (Ω → ℝ) → Ω → H) (X : Ω → ℝ) (k : ℕ)
    (p : ℝ≥0∞) (P : Measure Ω) :
    MemMalliavinSobolev D_iter X k p P ↔
      MemLp X p P ∧ ∀ r ∈ Finset.Icc 1 k, MemLp (D_iter r X) p P := Iff.rfl

/-- Higher-order Malliavin–Sobolev norm
$\|X\|_{k, p} = \|X\|_{L^p(P)} + \sum_{r=1}^k \|D^r X\|_{L^p(P; H)}$. -/
noncomputable def malliavinSobolevNorm (D_iter : ℕ → (Ω → ℝ) → Ω → H) (X : Ω → ℝ) (k : ℕ)
    (p : ℝ≥0∞) (P : Measure Ω) : ℝ :=
  lpNorm X p P + ∑ r ∈ Finset.Icc 1 k, lpNorm (D_iter r X) p P

/-- Definitional equation for `malliavinSobolevNorm`. -/
lemma malliavinSobolevNorm_def (D_iter : ℕ → (Ω → ℝ) → Ω → H) (X : Ω → ℝ) (k : ℕ) (p : ℝ≥0∞)
    (P : Measure Ω) :
    malliavinSobolevNorm D_iter X k p P =
      lpNorm X p P + ∑ r ∈ Finset.Icc 1 k, lpNorm (D_iter r X) p P := rfl

/-- Nonnegativity of `malliavinSobolevNorm`. -/
@[simp] theorem malliavinSobolevNorm_nonneg (X : Ω → ℝ) (k : ℕ) (p : ℝ≥0∞) (P : Measure Ω) :
    0 ≤ malliavinSobolevNorm D_iter X k p P :=
  add_nonneg lpNorm_nonneg (Finset.sum_nonneg fun _ _ ↦ lpNorm_nonneg)

/-- At order $k = 0$, `malliavinSobolevNorm` reduces to the $L^p(P)$ norm. -/
@[simp] lemma malliavinSobolevNorm_zero_order (X : Ω → ℝ) (p : ℝ≥0∞) (P : Measure Ω) :
    malliavinSobolevNorm D_iter X 0 p P = lpNorm X p P := by simp [malliavinSobolevNorm_def]

/-- Inductive recurrence for `malliavinSobolevNorm` from order `k` to `k + 1`. -/
lemma malliavinSobolevNorm_succ (X : Ω → ℝ) (k : ℕ) (p : ℝ≥0∞) (P : Measure Ω) :
    malliavinSobolevNorm D_iter X (k + 1) p P =
      malliavinSobolevNorm D_iter X k p P + lpNorm (D_iter (k + 1) X) p P := by
  simp only [malliavinSobolevNorm_def, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]; ring

/-- Monotonicity of `MemMalliavinSobolev` in the Sobolev order `k`. -/
theorem MemMalliavinSobolev.of_le {X : Ω → ℝ} {k₁ k₂ : ℕ} {p : ℝ≥0∞} {P : Measure Ω}
    (hX : MemMalliavinSobolev D_iter X k₂ p P) (hk : k₁ ≤ k₂) :
    MemMalliavinSobolev D_iter X k₁ p P :=
  ⟨hX.1, fun r hr ↦ hX.2 r (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1,
    (Finset.mem_Icc.mp hr).2.trans hk⟩)⟩

/-- Monotonicity of `malliavinSobolevNorm` in the Sobolev order `k`. -/
theorem malliavinSobolevNorm_le_of_le (X : Ω → ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (p : ℝ≥0∞)
    (P : Measure Ω) : malliavinSobolevNorm D_iter X k₁ p P ≤ malliavinSobolevNorm D_iter X k₂ p P :=
  add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc_right hk) fun _ _ _ ↦ lpNorm_nonneg) _

/-- Component bound $\|X\|_{L^p(P)} \le \|X\|_{k, p}$. -/
theorem lpNorm_le_malliavinSobolevNorm (X : Ω → ℝ) (k : ℕ) (p : ℝ≥0∞) (P : Measure Ω) :
    lpNorm X p P ≤ malliavinSobolevNorm D_iter X k p P := by
  rw [malliavinSobolevNorm_def]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ lpNorm_nonneg)

/-- Component bound $\|D^r X\|_{L^p(P; H)} \le \|X\|_{k, p}$ for $1 \le r \le k$. -/
theorem lpNorm_iteratedDeriv_le_malliavinSobolevNorm (X : Ω → ℝ) {r k : ℕ} (hr1 : 1 ≤ r)
    (hrk : r ≤ k) (p : ℝ≥0∞) (P : Measure Ω) :
    lpNorm (D_iter r X) p P ≤ malliavinSobolevNorm D_iter X k p P := by
  rw [malliavinSobolevNorm_def]
  exact (Finset.single_le_sum (f := fun j ↦ lpNorm (D_iter j X) p P) (fun _ _ ↦ lpNorm_nonneg)
    (Finset.mem_Icc.mpr ⟨hr1, hrk⟩)).trans (le_add_of_nonneg_left lpNorm_nonneg)

/-- Addition closure of `MemMalliavinSobolev` when `D_iter` is additive on $(X, Y)$. -/
theorem MemMalliavinSobolev.add {X Y : Ω → ℝ} {k : ℕ} {p : ℝ≥0∞} {P : Measure Ω}
    (hX : MemMalliavinSobolev D_iter X k p P) (hY : MemMalliavinSobolev D_iter Y k p P)
    (hadd : ∀ r ∈ Finset.Icc 1 k, D_iter r (X + Y) =ᵐ[P] fun ω ↦ D_iter r X ω + D_iter r Y ω) :
    MemMalliavinSobolev D_iter (X + Y) k p P :=
  ⟨hX.1.add hY.1, fun r hr ↦ ((hX.2 r hr).add (hY.2 r hr)).ae_eq (hadd r hr).symm⟩

/-- Triangle inequality for `malliavinSobolevNorm` under addition (explicit `MemMalliavinSobolev`
guard prevents `toReal ⊤ = 0` collapse). -/
theorem malliavinSobolevNorm_add_le {X Y : Ω → ℝ} {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {P : Measure Ω}
    (hX : MemMalliavinSobolev D_iter X k p P)
    (hadd : ∀ r ∈ Finset.Icc 1 k, D_iter r (X + Y) =ᵐ[P] fun ω ↦ D_iter r X ω + D_iter r Y ω) :
    malliavinSobolevNorm D_iter (X + Y) k p P ≤
      malliavinSobolevNorm D_iter X k p P + malliavinSobolevNorm D_iter Y k p P := by
  rw [malliavinSobolevNorm_def, malliavinSobolevNorm_def, malliavinSobolevNorm_def]
  have hr : ∀ r ∈ Finset.Icc 1 k,
      lpNorm (D_iter r (X + Y)) p P ≤ lpNorm (D_iter r X) p P + lpNorm (D_iter r Y) p P :=
    fun r hr ↦ by
      have hcongr : lpNorm (D_iter r (X + Y)) p P = lpNorm (D_iter r X + D_iter r Y) p P := by
        simp only [lpNorm]; exact congrArg ENNReal.toReal (eLpNorm_congr_ae (hadd r hr))
      rw [hcongr]; exact lpNorm_add_le (hX.2 r hr) hp
  calc lpNorm (X + Y) p P + ∑ r ∈ Finset.Icc 1 k, lpNorm (D_iter r (X + Y)) p P
      ≤ (lpNorm X p P + lpNorm Y p P) +
          ∑ r ∈ Finset.Icc 1 k, (lpNorm (D_iter r X) p P + lpNorm (D_iter r Y) p P) :=
        add_le_add (lpNorm_add_le hX.1 hp) (Finset.sum_le_sum hr)
    _ = _ := by rw [Finset.sum_add_distrib]; ring

/-- Triangle inequality for `malliavinSobolevNorm` under subtraction. -/
theorem malliavinSobolevNorm_sub_le {X Y : Ω → ℝ} {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {P : Measure Ω}
    (hX : MemMalliavinSobolev D_iter X k p P)
    (hsub : ∀ r ∈ Finset.Icc 1 k, D_iter r (X - Y) =ᵐ[P] fun ω ↦ D_iter r X ω - D_iter r Y ω) :
    malliavinSobolevNorm D_iter (X - Y) k p P ≤
      malliavinSobolevNorm D_iter X k p P + malliavinSobolevNorm D_iter Y k p P := by
  rw [malliavinSobolevNorm_def, malliavinSobolevNorm_def, malliavinSobolevNorm_def]
  have hr : ∀ r ∈ Finset.Icc 1 k,
      lpNorm (D_iter r (X - Y)) p P ≤ lpNorm (D_iter r X) p P + lpNorm (D_iter r Y) p P :=
    fun r hr ↦ by
      have hcongr : lpNorm (D_iter r (X - Y)) p P = lpNorm (D_iter r X - D_iter r Y) p P := by
        simp only [lpNorm]; exact congrArg ENNReal.toReal (eLpNorm_congr_ae (hsub r hr))
      rw [hcongr]; exact lpNorm_sub_le (hX.2 r hr) hp
  calc lpNorm (X - Y) p P + ∑ r ∈ Finset.Icc 1 k, lpNorm (D_iter r (X - Y)) p P
      ≤ (lpNorm X p P + lpNorm Y p P) +
          ∑ r ∈ Finset.Icc 1 k, (lpNorm (D_iter r X) p P + lpNorm (D_iter r Y) p P) :=
        add_le_add (lpNorm_sub_le hX.1 hp) (Finset.sum_le_sum hr)
    _ = _ := by rw [Finset.sum_add_distrib]; ring

/-- Exponent monotonicity of `MemMalliavinSobolev` on finite measure spaces. -/
theorem MemMalliavinSobolev.mono_exponent {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} {k : ℕ}
    {p q : ℝ≥0∞} (hX : MemMalliavinSobolev D_iter X k q P) (hpq : p ≤ q) :
    MemMalliavinSobolev D_iter X k p P :=
  ⟨hX.1.mono_exponent hpq, fun r hr ↦ (hX.2 r hr).mono_exponent hpq⟩

private lemma lpNorm_mono_exponent_aux {E : Type*} [NormedAddCommGroup E] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → E} {p q : ℝ≥0∞} (hpq : p ≤ q) (hf : MemLp f q P) :
    lpNorm f p P ≤ lpNorm f q P := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hpq)

/-- Exponent monotonicity of `malliavinSobolevNorm` on probability spaces (`p ≤ q`). -/
theorem malliavinSobolevNorm_mono_exponent {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    {k : ℕ} {p q : ℝ≥0∞} (hpq : p ≤ q) (hX : MemMalliavinSobolev D_iter X k q P) :
    malliavinSobolevNorm D_iter X k p P ≤ malliavinSobolevNorm D_iter X k q P :=
  add_le_add (lpNorm_mono_exponent_aux hpq hX.1)
    (Finset.sum_le_sum fun r hr ↦ lpNorm_mono_exponent_aux hpq (hX.2 r hr))

section WithMalliavinCalculus
variable [NormedSpace ℝ H]
variable {D : (Ω → ℝ) → Ω → H} {δ : (Ω → H) → Ω → ℝ}

/-- At order $k = 1$ under `IsMalliavinCalculus`, `malliavinSobolevNorm` equals
`lpNorm X p P + lpNorm (D X) p P`. -/
lemma malliavinSobolevNorm_one [h : IsMalliavinCalculus D D_iter δ] (X : Ω → ℝ) (p : ℝ≥0∞)
    (P : Measure Ω) : malliavinSobolevNorm D_iter X 1 p P = lpNorm X p P + lpNorm (D X) p P := by
  rw [malliavinSobolevNorm_succ, malliavinSobolevNorm_zero_order, h.iterated_one]

/-- At order $k = 2$ under `IsMalliavinCalculus`, `malliavinSobolevNorm` expands as
`lpNorm X p P + lpNorm (D X) p P + lpNorm (D_iter 2 X) p P`. -/
lemma malliavinSobolevNorm_two [h : IsMalliavinCalculus D D_iter δ] (X : Ω → ℝ) (p : ℝ≥0∞)
    (P : Measure Ω) :
    malliavinSobolevNorm D_iter X 2 p P =
      lpNorm X p P + lpNorm (D X) p P + lpNorm (D_iter 2 X) p P := by
  rw [malliavinSobolevNorm_succ, malliavinSobolevNorm_one (D := D) (δ := δ)]

/-- Component bound $\|D X\|_{L^p(P; H)} \le \|X\|_{k, p}$ for $1 \le k$ under
`IsMalliavinCalculus`. -/
theorem lpNorm_deriv_le_malliavinSobolevNorm [h : IsMalliavinCalculus D D_iter δ] (X : Ω → ℝ)
    {k : ℕ} (hk : 1 ≤ k) (p : ℝ≥0∞) (P : Measure Ω) :
    lpNorm (D X) p P ≤ malliavinSobolevNorm D_iter X k p P := by
  rw [← h.iterated_one]; exact lpNorm_iteratedDeriv_le_malliavinSobolevNorm X le_rfl hk p P

/-- Zero function belongs to $\mathbb{D}^{k, p}(P)$ under `IsMalliavinCalculus`. -/
theorem memMalliavinSobolev_zero [h : IsMalliavinCalculus D D_iter δ] (k : ℕ) (p : ℝ≥0∞)
    (P : Measure Ω) : MemMalliavinSobolev D_iter (0 : Ω → ℝ) k p P :=
  ⟨MemLp.zero, fun r hr ↦ by
    rw [show (0 : Ω → ℝ) = fun _ ↦ (0 : ℝ) from rfl, h.iterated_const (Finset.mem_Icc.mp hr).1 0]
    exact MemLp.zero⟩

/-- Norm of $0$ vanishes under `IsMalliavinCalculus`. -/
theorem malliavinSobolevNorm_zero [h : IsMalliavinCalculus D D_iter δ] (k : ℕ) (p : ℝ≥0∞)
    (P : Measure Ω) : malliavinSobolevNorm D_iter (0 : Ω → ℝ) k p P = 0 := by
  rw [malliavinSobolevNorm_def, lpNorm_zero, Finset.sum_eq_zero]
  · simp
  · intro r hr
    rw [show (0 : Ω → ℝ) = fun _ ↦ (0 : ℝ) from rfl,
      h.iterated_const (Finset.mem_Icc.mp hr).1 0, lpNorm_zero]

/-- On a finite measure space, constants belong to $\mathbb{D}^{k, p}(P)$ under
`IsMalliavinCalculus`. -/
theorem memMalliavinSobolev_const [h : IsMalliavinCalculus D D_iter δ] {P : Measure Ω}
    [IsFiniteMeasure P] (c : ℝ) (k : ℕ) (p : ℝ≥0∞) :
    MemMalliavinSobolev D_iter (fun _ : Ω ↦ c) k p P :=
  ⟨memLp_const c, fun r hr ↦ by rw [h.iterated_const (Finset.mem_Icc.mp hr).1 c]; exact MemLp.zero⟩

/-- On a probability space, a constant function $c$ has Sobolev norm $|c|$ for $p \in (0, \infty]$
under `IsMalliavinCalculus`. -/
theorem malliavinSobolevNorm_const [h : IsMalliavinCalculus D D_iter δ] {P : Measure Ω}
    [IsProbabilityMeasure P] (c : ℝ) (k : ℕ) {p : ℝ≥0∞} (hp : p ≠ 0) :
    malliavinSobolevNorm D_iter (fun _ : Ω ↦ c) k p P = |c| := by
  rw [malliavinSobolevNorm_def, lpNorm_const hp (IsProbabilityMeasure.ne_zero P),
    Measure.real_def, measure_univ, ENNReal.toReal_one, Real.one_rpow, mul_one,
    Real.norm_eq_abs, Finset.sum_eq_zero]
  · simp
  · intro r hr; rw [h.iterated_const (Finset.mem_Icc.mp hr).1 c, lpNorm_zero]

/-- Constant scalar scaling of `malliavinSobolevNorm` under `IsMalliavinCalculus`. -/
theorem malliavinSobolevNorm_const_mul [h : IsMalliavinCalculus D D_iter δ] (c : ℝ) (X : Ω → ℝ)
    (k : ℕ) (p : ℝ≥0∞) (P : Measure Ω) :
    malliavinSobolevNorm D_iter (fun ω ↦ c * X ω) k p P =
      |c| * malliavinSobolevNorm D_iter X k p P := by
  rw [malliavinSobolevNorm_def, malliavinSobolevNorm_def, mul_add, Finset.mul_sum]
  congr 1
  · change lpNorm (c • X) p P = |c| * lpNorm X p P
    simpa only [coe_nnNorm, Real.norm_eq_abs] using (lpNorm_const_smul c X P (p := p))
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [h.iterated_const_mul r c X]
    change lpNorm (c • D_iter r X) p P = |c| * lpNorm (D_iter r X) p P
    simpa only [coe_nnNorm, Real.norm_eq_abs] using (lpNorm_const_smul c (D_iter r X) P (p := p))

/-- Scaling closure of `MemMalliavinSobolev` under `IsMalliavinCalculus`. -/
theorem MemMalliavinSobolev.const_mul [h : IsMalliavinCalculus D D_iter δ] {X : Ω → ℝ} {k : ℕ}
    {p : ℝ≥0∞} {P : Measure Ω} (hX : MemMalliavinSobolev D_iter X k p P) (c : ℝ) :
    MemMalliavinSobolev D_iter (fun ω ↦ c * X ω) k p P :=
  ⟨hX.1.const_mul c, fun r hr ↦ by rw [h.iterated_const_mul r c X]; exact (hX.2 r hr).const_smul c⟩

/-- Negation invariance of `MemMalliavinSobolev` under `IsMalliavinCalculus`. -/
theorem MemMalliavinSobolev.neg [h : IsMalliavinCalculus D D_iter δ] {X : Ω → ℝ} {k : ℕ}
    {p : ℝ≥0∞} {P : Measure Ω} (hX : MemMalliavinSobolev D_iter X k p P) :
    MemMalliavinSobolev D_iter (fun ω ↦ -X ω) k p P := by
  simpa only [neg_one_mul] using hX.const_mul (D := D) (δ := δ) (-1 : ℝ)

/-- Negation invariance of `malliavinSobolevNorm` under `IsMalliavinCalculus`. -/
theorem malliavinSobolevNorm_neg [h : IsMalliavinCalculus D D_iter δ] (X : Ω → ℝ) (k : ℕ)
    (p : ℝ≥0∞) (P : Measure Ω) :
    malliavinSobolevNorm D_iter (fun ω ↦ -X ω) k p P = malliavinSobolevNorm D_iter X k p P := by
  simpa only [neg_one_mul, abs_neg, abs_one, one_mul] using
    malliavinSobolevNorm_const_mul (D := D) (D_iter := D_iter) (δ := δ) (-1 : ℝ) X k p P

end WithMalliavinCalculus
end SobolevProperties
end AbstractSobolevNorms

section MinkowskiInequalities

private lemma eLpNorm_integral_le_lintegral_eLpNorm {Ω β E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure Ω} {ν : Measure β}
    [SFinite P] [SFinite ν] {F : Ω → β → E}
    (hF : AEStronglyMeasurable (Function.uncurry F) (P.prod ν))
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) :
    eLpNorm (fun ω ↦ ∫ y, F ω y ∂ν) p P ≤ ∫⁻ y, eLpNorm (fun ω ↦ F ω y) p P ∂ν := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp_real : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp1
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp_real
  have hF_int : AEStronglyMeasurable (fun ω ↦ ∫ y, F ω y ∂ν) P := hF.integral_prod_right'
  have hswap : ∀ᵐ y ∂ν, AEStronglyMeasurable (fun ω ↦ F ω y) P := by
    let g := Function.curry (hF.mk (Function.uncurry F))
    have hg_meas : ∀ y, AEStronglyMeasurable (fun ω ↦ g ω y) P := fun y ↦
      (hF.stronglyMeasurable_mk.comp_measurable measurable_prodMk_right).aestronglyMeasurable
    have hswap_ae : ∀ᵐ z ∂ν.prod P, Function.uncurry F z.swap = Function.uncurry g z.swap :=
      (Measure.measurePreserving_swap (μ := ν) (ν := P)).quasiMeasurePreserving.ae hF.ae_eq_mk
    filter_upwards [Measure.ae_ae_of_ae_prod hswap_ae] with y hy
    exact (hg_meas y).congr (hy.mono fun _ h ↦ h.symm)
  have h_le : eLpNorm (fun ω ↦ ∫ y, F ω y ∂ν) p P ≤
      (∫⁻ ω, (∫⁻ y, ‖F ω y‖ₑ ∂ν) ^ p.toReal ∂P) ^ (1 / p.toReal) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hF_int, one_div]
    exact ENNReal.rpow_le_rpow (lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow
      (eNorm_integral_le_lintegral_eNorm _) hp_pos.le) (inv_nonneg.mpr hp_pos.le)
  refine h_le.trans ((TauCeti.lintegral_Lp_lintegral_le (μ := P) (ν := ν)
    (f := fun ω y ↦ ‖F ω y‖ₑ) hF.eNorm hp_real).trans_eq ?_)
  refine lintegral_congr_ae (hswap.mono fun y hy ↦ ?_)
  dsimp only; rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hy, one_div]

private lemma aemeasurable_lpNorm_right {Ω β E : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [NormedAddCommGroup E] {P : Measure Ω} {ν : Measure β} [SFinite P] [SFinite ν]
    {F : Ω → β → E} (hF : AEStronglyMeasurable (Function.uncurry F) (P.prod ν))
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) :
    AEMeasurable (fun y ↦ lpNorm (fun ω ↦ F ω y) p P) ν := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  let g := Function.curry (hF.mk (Function.uncurry F))
  have hg_meas : Measurable (fun z : β × Ω ↦ ‖g z.2 z.1‖ₑ ^ p.toReal) :=
    ((hF.stronglyMeasurable_mk.comp_measurable measurable_swap).eNorm).pow_const p.toReal
  have hswap_ae : ∀ᵐ z ∂ν.prod P, Function.uncurry F z.swap = Function.uncurry g z.swap :=
    (Measure.measurePreserving_swap (μ := ν) (ν := P)).quasiMeasurePreserving.ae hF.ae_eq_mk
  have hg_sec : ∀ y, AEStronglyMeasurable (fun ω ↦ g ω y) P := fun y ↦
    (hF.stronglyMeasurable_mk.comp_measurable measurable_prodMk_right).aestronglyMeasurable
  have hae_eq : (fun y ↦ lpNorm (fun ω ↦ F ω y) p P) =ᵐ[ν]
      fun y ↦ ((∫⁻ ω, ‖g ω y‖ₑ ^ p.toReal ∂P) ^ (1 / p.toReal)).toReal := by
    filter_upwards [Measure.ae_ae_of_ae_prod hswap_ae] with y hy
    have hF_y : AEStronglyMeasurable (fun ω ↦ F ω y) P :=
      (hg_sec y).congr (hy.mono fun _ h ↦ h.symm)
    rw [← toReal_eLpNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hF_y, one_div]
    congr 2
    exact lintegral_congr_ae (hy.mono fun _ h ↦ congrArg (· ^ p.toReal) (congrArg eNorm h))
  exact ((hg_meas.lintegral_prod_right'.pow_const (1 / p.toReal)).ennreal_toReal.aemeasurable).congr
    hae_eq.symm

/-- **Minkowski's integral inequality (membership)**: for $1 \le p < \infty$ and jointly
a.e.-strongly measurable $F$, if $y \mapsto \|F(\cdot, y)\|_{L^p(P)}$ is $\nu$-integrable, then
$\omega \mapsto \int F(\omega, y)\,d\nu(y)$ belongs to $L^p(P)$. -/
theorem memLp_integral {Ω β E : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure Ω} {ν : Measure β}
    [SFinite P] [SFinite ν] {F : Ω → β → E}
    (hF : AEStronglyMeasurable (Function.uncurry F) (P.prod ν))
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    (hmem : ∀ᵐ y ∂ν, MemLp (fun ω ↦ F ω y) p P)
    (hint : Integrable (fun y ↦ lpNorm (fun ω ↦ F ω y) p P) ν) :
    MemLp (fun ω ↦ ∫ y, F ω y ∂ν) p P := by
  have hbound : eLpNorm (fun ω ↦ ∫ y, F ω y ∂ν) p P ≤
      ENNReal.ofReal (∫ y, lpNorm (fun ω ↦ F ω y) p P ∂ν) := by
    refine (eLpNorm_integral_le_lintegral_eLpNorm hF hp1 hp_top).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ lpNorm_nonneg)]
    exact lintegral_mono_ae (hmem.mono fun y hy ↦ (ofReal_lpNorm hy).ge)
  exact hbound.trans_lt ENNReal.ofReal_lt_top

/-- **Minkowski's integral inequality on `lpNorm`**: for $1 \le p < \infty$ and jointly
a.e.-strongly measurable $F$,
$\|\omega \mapsto \int F(\omega, y)\,d\nu(y)\|_{L^p(P)} \le \int \|F(\cdot, y)\|_{L^p(P)}\,d\nu(y)$.
-/
theorem lpNorm_integral_le {Ω β E : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure Ω} {ν : Measure β}
    [SFinite P] [SFinite ν] {F : Ω → β → E}
    (hF : AEStronglyMeasurable (Function.uncurry F) (P.prod ν))
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    (hmem : ∀ᵐ y ∂ν, MemLp (fun ω ↦ F ω y) p P)
    (hint : Integrable (fun y ↦ lpNorm (fun ω ↦ F ω y) p P) ν) :
    lpNorm (fun ω ↦ ∫ y, F ω y ∂ν) p P ≤ ∫ y, lpNorm (fun ω ↦ F ω y) p P ∂ν := by
  have hbound : eLpNorm (fun ω ↦ ∫ y, F ω y ∂ν) p P ≤
      ENNReal.ofReal (∫ y, lpNorm (fun ω ↦ F ω y) p P ∂ν) := by
    refine (eLpNorm_integral_le_lintegral_eLpNorm hF hp1 hp_top).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ lpNorm_nonneg)]
    exact lintegral_mono_ae (hmem.mono fun y hy ↦ (ofReal_lpNorm hy).ge)
  rw [← toReal_eLpNorm, ← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ lpNorm_nonneg)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound

private lemma integrable_lpNorm_components {Ω β H : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [NormedAddCommGroup H] {P : Measure Ω} {ν : Measure β}
    [SFinite P] [SFinite ν] (D_iter : ℕ → (Ω → ℝ) → Ω → H) {F : Ω → β → ℝ}
    {k : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    (hF : AEStronglyMeasurable (Function.uncurry F) (P.prod ν))
    (hDF : ∀ r ∈ Finset.Icc 1 k,
      AEStronglyMeasurable (Function.uncurry fun ω y ↦ D_iter r (fun ω' ↦ F ω' y) ω) (P.prod ν))
    (hint : Integrable (fun y ↦ malliavinSobolevNorm D_iter (fun ω ↦ F ω y) k p P) ν) :
    Integrable (fun y ↦ lpNorm (fun ω ↦ F ω y) p P) ν ∧
      ∀ r ∈ Finset.Icc 1 k,
        Integrable (fun y ↦ lpNorm (fun ω ↦ D_iter r (fun ω' ↦ F ω' y) ω) p P) ν := by
  refine ⟨hint.mono' (aemeasurable_lpNorm_right hF hp1 hp_top).aestronglyMeasurable
    (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg lpNorm_nonneg]; exact lpNorm_le_malliavinSobolevNorm ..),
    fun r hr ↦ hint.mono' (aemeasurable_lpNorm_right (hDF r hr) hp1 hp_top).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg lpNorm_nonneg]
        exact lpNorm_iteratedDeriv_le_malliavinSobolevNorm _ (Finset.mem_Icc.mp hr).1
          (Finset.mem_Icc.mp hr).2 p P)⟩

/-- **Minkowski's integral inequality in $\mathbb{D}^{k, p}(P)$ (membership)**: when $D^r$
commutes with Bochner integration against $\nu$, integrating an $L^1(\nu; \mathbb{D}^{k, p}(P))$
kernel stays in $\mathbb{D}^{k, p}(P)$. -/
theorem memMalliavinSobolev_integral {Ω β H : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {P : Measure Ω} {ν : Measure β}
    [SFinite P] [SFinite ν] (D_iter : ℕ → (Ω → ℝ) → Ω → H) {F : Ω → β → ℝ}
    {k : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    (hF : AEStronglyMeasurable (Function.uncurry F) (P.prod ν))
    (hDF : ∀ r ∈ Finset.Icc 1 k,
      AEStronglyMeasurable (Function.uncurry fun ω y ↦ D_iter r (fun ω' ↦ F ω' y) ω) (P.prod ν))
    (hcomm : ∀ r ∈ Finset.Icc 1 k,
      D_iter r (fun ω ↦ ∫ y, F ω y ∂ν) =ᵐ[P] fun ω ↦ ∫ y, D_iter r (fun ω' ↦ F ω' y) ω ∂ν)
    (hmem : ∀ᵐ y ∂ν, MemMalliavinSobolev D_iter (fun ω ↦ F ω y) k p P)
    (hint : Integrable (fun y ↦ malliavinSobolevNorm D_iter (fun ω ↦ F ω y) k p P) ν) :
    MemMalliavinSobolev D_iter (fun ω ↦ ∫ y, F ω y ∂ν) k p P := by
  have ⟨hint0, hint_r⟩ := integrable_lpNorm_components D_iter hp1 hp_top hF hDF hint
  exact ⟨memLp_integral hF hp1 hp_top (hmem.mono fun _ hy ↦ hy.1) hint0, fun r hr ↦
    (memLp_integral (hDF r hr) hp1 hp_top (hmem.mono fun _ hy ↦ hy.2 r hr) (hint_r r hr)).ae_eq
      (hcomm r hr).symm⟩

/-- **Minkowski's integral inequality in $\mathbb{D}^{k, p}(P)$**: for $1 \le p < \infty$,
$\|\int F(\cdot, y)\,d\nu(y)\|_{k, p} \le \int \|F(\cdot, y)\|_{k, p}\,d\nu(y)$. -/
theorem malliavinSobolevNorm_integral_le {Ω β H : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {P : Measure Ω} {ν : Measure β}
    [SFinite P] [SFinite ν] (D_iter : ℕ → (Ω → ℝ) → Ω → H) {F : Ω → β → ℝ}
    {k : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    (hF : AEStronglyMeasurable (Function.uncurry F) (P.prod ν))
    (hDF : ∀ r ∈ Finset.Icc 1 k,
      AEStronglyMeasurable (Function.uncurry fun ω y ↦ D_iter r (fun ω' ↦ F ω' y) ω) (P.prod ν))
    (hcomm : ∀ r ∈ Finset.Icc 1 k,
      D_iter r (fun ω ↦ ∫ y, F ω y ∂ν) =ᵐ[P] fun ω ↦ ∫ y, D_iter r (fun ω' ↦ F ω' y) ω ∂ν)
    (hmem : ∀ᵐ y ∂ν, MemMalliavinSobolev D_iter (fun ω ↦ F ω y) k p P)
    (hint : Integrable (fun y ↦ malliavinSobolevNorm D_iter (fun ω ↦ F ω y) k p P) ν) :
    malliavinSobolevNorm D_iter (fun ω ↦ ∫ y, F ω y ∂ν) k p P ≤
      ∫ y, malliavinSobolevNorm D_iter (fun ω ↦ F ω y) k p P ∂ν := by
  have ⟨hint0, hint_r⟩ := integrable_lpNorm_components D_iter hp1 hp_top hF hDF hint
  have hle0 := lpNorm_integral_le hF hp1 hp_top (hmem.mono fun _ hy ↦ hy.1) hint0
  have hler : ∀ r ∈ Finset.Icc 1 k,
      lpNorm (D_iter r (fun ω ↦ ∫ y, F ω y ∂ν)) p P ≤
        ∫ y, lpNorm (fun ω ↦ D_iter r (fun ω' ↦ F ω' y) ω) p P ∂ν := fun r hr ↦ by
    have hcongr : lpNorm (D_iter r (fun ω ↦ ∫ y, F ω y ∂ν)) p P =
        lpNorm (fun ω ↦ ∫ y, D_iter r (fun ω' ↦ F ω' y) ω ∂ν) p P := by
      simp only [lpNorm]; exact congrArg ENNReal.toReal (eLpNorm_congr_ae (hcomm r hr))
    rw [hcongr]
    exact lpNorm_integral_le (hDF r hr) hp1 hp_top (hmem.mono fun _ hy ↦ hy.2 r hr) (hint_r r hr)
  rw [malliavinSobolevNorm_def]
  calc lpNorm (fun ω ↦ ∫ y, F ω y ∂ν) p P +
        ∑ r ∈ Finset.Icc 1 k, lpNorm (D_iter r (fun ω ↦ ∫ y, F ω y ∂ν)) p P
      ≤ (∫ y, lpNorm (fun ω ↦ F ω y) p P ∂ν) +
          ∑ r ∈ Finset.Icc 1 k, ∫ y, lpNorm (fun ω ↦ D_iter r (fun ω' ↦ F ω' y) ω) p P ∂ν :=
        add_le_add hle0 (Finset.sum_le_sum hler)
    _ = ∫ y, malliavinSobolevNorm D_iter (fun ω ↦ F ω y) k p P ∂ν := by
        rw [← integral_finsetSum (Finset.Icc 1 k) hint_r,
          ← integral_add hint0 (integrable_finsetSum _ hint_r)]; rfl

/-- Finite-sum triangle inequality for `malliavinSobolevNorm`. -/
theorem malliavinSobolevNorm_finsetSum_le {Ω H κ : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] {P : Measure Ω}
    (D_iter : ℕ → (Ω → ℝ) → Ω → H) (s : Finset κ) (F : κ → Ω → ℝ)
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hF : ∀ j ∈ s, MemMalliavinSobolev D_iter (F j) k p P)
    (hcomm : ∀ r ∈ Finset.Icc 1 k,
      D_iter r (fun ω ↦ ∑ j ∈ s, F j ω) =ᵐ[P] fun ω ↦ ∑ j ∈ s, D_iter r (F j) ω) :
    malliavinSobolevNorm D_iter (fun ω ↦ ∑ j ∈ s, F j ω) k p P ≤
      ∑ j ∈ s, malliavinSobolevNorm D_iter (F j) k p P := by
  have h0 : lpNorm (fun ω ↦ ∑ j ∈ s, F j ω) p P ≤ ∑ j ∈ s, lpNorm (F j) p P := by
    simpa only [Finset.sum_fn] using lpNorm_sum_le (fun j hj ↦ (hF j hj).1) hp
  have hr : ∀ r ∈ Finset.Icc 1 k,
      lpNorm (D_iter r (fun ω ↦ ∑ j ∈ s, F j ω)) p P ≤ ∑ j ∈ s, lpNorm (D_iter r (F j)) p P :=
    fun r hr ↦ by
      have hcongr : lpNorm (D_iter r (fun ω ↦ ∑ j ∈ s, F j ω)) p P =
          lpNorm (∑ j ∈ s, D_iter r (F j)) p P := by
        simp only [lpNorm]
        exact congrArg ENNReal.toReal (eLpNorm_congr_ae ((hcomm r hr).trans
          (ae_of_all _ fun ω ↦ by simp only [Finset.sum_apply])))
      rw [hcongr]; exact lpNorm_sum_le (fun j hj ↦ (hF j hj).2 r hr) hp
  rw [malliavinSobolevNorm_def]
  calc lpNorm (fun ω ↦ ∑ j ∈ s, F j ω) p P +
        ∑ r ∈ Finset.Icc 1 k, lpNorm (D_iter r (fun ω ↦ ∑ j ∈ s, F j ω)) p P
      ≤ (∑ j ∈ s, lpNorm (F j) p P) +
          ∑ r ∈ Finset.Icc 1 k, ∑ j ∈ s, lpNorm (D_iter r (F j)) p P :=
        add_le_add h0 (Finset.sum_le_sum hr)
    _ = ∑ j ∈ s, malliavinSobolevNorm D_iter (F j) k p P := by
        rw [Finset.sum_comm, ← Finset.sum_add_distrib]; rfl

end MinkowskiInequalities

section CompositionAndLeibnizBounds

section LpProductHelpers
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {P : Measure Ω}

private lemma holderTriple_two_mul {p : ℝ≥0∞} : ENNReal.HolderTriple (2 * p) (2 * p) p := by
  refine ⟨?_⟩
  rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← two_mul,
    ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

private lemma memLp_smul_two_mul [NormedSpace ℝ E] {f : Ω → ℝ} {g : Ω → E}
    {p : ℝ≥0∞} (hf : MemLp f (2 * p) P) (hg : MemLp g (2 * p) P) :
    MemLp (fun ω ↦ f ω • g ω) p P := by have := holderTriple_two_mul (p := p); exact hf.smul hg

private lemma lpNorm_smul_le_two_mul [NormedSpace ℝ E] {f : Ω → ℝ} {g : Ω → E}
    {p : ℝ≥0∞} (hf : MemLp f (2 * p) P) (hg : MemLp g (2 * p) P) :
    lpNorm (fun ω ↦ f ω • g ω) p P ≤ lpNorm f (2 * p) P * lpNorm g (2 * p) P := by
  have := holderTriple_two_mul (p := p)
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top)
    (eLpNorm_smul_le_mul_eLpNorm hf.aestronglyMeasurable hg.aestronglyMeasurable)

private lemma lpNorm_norm_sq_eq {f : Ω → E} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    (hf : MemLp f (2 * p) P) : lpNorm (fun ω ↦ ‖f ω‖ ^ 2) p P = (lpNorm f (2 * p) P) ^ 2 := by
  have h2p0 : (2 * p) ≠ 0 := by positivity
  have h2p_top : (2 * p) ≠ ∞ := ENNReal.mul_ne_top (by simp) hp_top
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have h2p_real : (2 * p).toReal = 2 * p.toReal := by simp [ENNReal.toReal_mul]
  have hmeas : AEStronglyMeasurable (fun ω ↦ ‖f ω‖ ^ 2) P :=
    hf.aestronglyMeasurable.norm.pow 2
  rw [lpNorm_eq_integral_norm_rpow_toReal hp0 hp_top hmeas,
    lpNorm_eq_integral_norm_rpow_toReal h2p0 h2p_top hf.aestronglyMeasurable, h2p_real]
  have hrw : (fun ω ↦ ‖‖f ω‖ ^ 2‖ ^ p.toReal) = fun ω ↦ ‖f ω‖ ^ (2 * p.toReal) := by
    ext ω; rw [Real.norm_of_nonneg (sq_nonneg _), ← Real.rpow_natCast ‖f ω‖ 2,
      ← Real.rpow_mul (norm_nonneg _)]; norm_num
  rw [hrw, ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
  congr 1; push_cast; field_simp [hp_pos.ne']

private lemma memLp_norm_sq {f : Ω → E} {p : ℝ≥0∞} (hf : MemLp f (2 * p) P) :
    MemLp (fun ω ↦ ‖f ω‖ ^ 2) p P :=
  (memLp_smul_two_mul hf.norm hf.norm).ae_eq (ae_of_all _ fun ω ↦ by simp [smul_eq_mul, sq])

private lemma lpNorm_const_mul_norm {f : Ω → E} {p : ℝ≥0∞} {B : ℝ} (hB : 0 ≤ B)
    (hf : AEStronglyMeasurable f P) : lpNorm (fun ω ↦ B * ‖f ω‖) p P = B * lpNorm f p P := by
  change lpNorm (B • fun ω ↦ ‖f ω‖) p P = B * lpNorm f p P
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hB, lpNorm_norm hf]

private lemma lpNorm_norm_mul_norm_le {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] {f : Ω → E₁} {g : Ω → E₂} {p : ℝ≥0∞}
    (hf : MemLp f (2 * p) P) (hg : MemLp g (2 * p) P) :
    lpNorm (fun ω ↦ ‖f ω‖ * ‖g ω‖) p P ≤ lpNorm f (2 * p) P * lpNorm g (2 * p) P := by
  simpa only [smul_eq_mul, lpNorm_norm hf.aestronglyMeasurable,
    lpNorm_norm hg.aestronglyMeasurable] using lpNorm_smul_le_two_mul hf.norm hg.norm

private lemma abs_sub_le_mul_of_deriv_le {g : ℝ → ℝ} (hg : Differentiable ℝ g) {B : ℝ}
    (hB : ∀ y, |deriv g y| ≤ B) (a b : ℝ) : |g a - g b| ≤ B * |a - b| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ)
    (fun z _ ↦ hg z) (fun z _ ↦ by simpa only [Real.norm_eq_abs] using hB z)
    convex_univ (mem_univ b) (mem_univ a)
  simpa only [Real.norm_eq_abs] using h

end LpProductHelpers

section CompositionBounds
variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {D : (Ω → ℝ) → Ω → H} {D_iter : ℕ → (Ω → ℝ) → Ω → H} {δ : (Ω → H) → Ω → ℝ}
variable {P : Measure Ω}

/-- Membership of $g(X)$ in $\mathbb{D}^{1, p}(P)$ for $C^1$ functions $g$ with bounded
derivative. -/
theorem memMalliavinSobolev_comp_one [h : IsMalliavinCalculus D D_iter δ] [IsFiniteMeasure P]
    {X : Ω → ℝ} {p : ℝ≥0∞} (hX : MemMalliavinSobolev D_iter X 1 p P) {g : ℝ → ℝ}
    (hg : Differentiable ℝ g) {B₁ : ℝ} (hB₁ : ∀ y, |deriv g y| ≤ B₁)
    (hg'_cont : Continuous (deriv g))
    (hchain : D (fun ω ↦ g (X ω)) = fun ω ↦ deriv g (X ω) • D X ω) :
    MemMalliavinSobolev D_iter (fun ω ↦ g (X ω)) 1 p P := by
  have hmem_gX : MemLp (fun ω ↦ g (X ω)) p P :=
    ((memLp_const |g 0|).add (hX.1.norm.const_mul B₁)).mono'
      (hg.continuous.comp_aestronglyMeasurable hX.1.aestronglyMeasurable) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]
        have h0 := abs_sub_le_mul_of_deriv_le hg hB₁ (X ω) 0; rw [sub_zero] at h0
        have htri : |g (X ω)| ≤ |g (X ω) - g 0| + |g 0| := by
          simpa [sub_add_cancel] using abs_add_le (g (X ω) - g 0) (g 0)
        dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]; linarith)
  refine ⟨hmem_gX, fun r hr ↦ ?_⟩
  have hr1 : r = 1 := by have := Finset.mem_Icc.mp hr; omega
  subst hr1; rw [h.iterated_one, hchain]
  have hDX : MemLp (D X) p P := by rw [← h.iterated_one]; exact hX.2 1 (by simp)
  refine (hDX.norm.const_mul B₁).mono'
    ((hg'_cont.comp_aestronglyMeasurable hX.1.aestronglyMeasurable).smul
      hDX.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hB₁ (X ω)) (norm_nonneg _)

/-- $C^1$ composition bound in $\mathbb{D}^{1, p}(P)$:
$\|g(X)\|_{1, p} \le |g(0)| + B_1 \|X\|_{1, p}$. -/
theorem malliavinSobolevNorm_comp_one_le [h : IsMalliavinCalculus D D_iter δ]
    [IsProbabilityMeasure P] {X : Ω → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hX : MemMalliavinSobolev D_iter X 1 p P) {g : ℝ → ℝ} (hg : Differentiable ℝ g) {B₁ : ℝ}
    (hB₁ : ∀ y, |deriv g y| ≤ B₁) (hchain : D (fun ω ↦ g (X ω)) = fun ω ↦ deriv g (X ω) • D X ω) :
    malliavinSobolevNorm D_iter (fun ω ↦ g (X ω)) 1 p P ≤
      |g 0| + B₁ * malliavinSobolevNorm D_iter X 1 p P := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hB₁_nn : 0 ≤ B₁ := (abs_nonneg _).trans (hB₁ 0)
  have hDX : MemLp (D X) p P := by rw [← h.iterated_one]; exact hX.2 1 (by simp)
  have h0 : lpNorm (fun ω ↦ g (X ω)) p P ≤ |g 0| + B₁ * lpNorm X p P := by
    refine (lpNorm_mono_real ((memLp_const |g 0|).add (hX.1.norm.const_mul B₁)) fun ω ↦ ?_).trans ?_
    · rw [Real.norm_eq_abs]
      have hsub := abs_sub_le_mul_of_deriv_le hg hB₁ (X ω) 0; rw [sub_zero] at hsub
      have htri : |g (X ω)| ≤ |g (X ω) - g 0| + |g 0| := by
        simpa [sub_add_cancel] using abs_add_le (g (X ω) - g 0) (g 0)
      dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]; linarith
    · refine (lpNorm_add_le (memLp_const |g 0|) hp).trans_eq ?_
      rw [lpNorm_const hp0 (IsProbabilityMeasure.ne_zero P), Measure.real_def, measure_univ,
        ENNReal.toReal_one, Real.one_rpow, mul_one, Real.norm_eq_abs, abs_abs,
        lpNorm_const_mul_norm hB₁_nn hX.1.aestronglyMeasurable]
  have h1 : lpNorm (D (fun ω ↦ g (X ω))) p P ≤ B₁ * lpNorm (D X) p P := by
    rw [hchain]
    refine (lpNorm_mono_real (hDX.norm.const_mul B₁) fun ω ↦ ?_).trans_eq
      (lpNorm_const_mul_norm hB₁_nn hDX.aestronglyMeasurable)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hB₁ (X ω)) (norm_nonneg _)
  rw [malliavinSobolevNorm_one (D := D) (δ := δ), malliavinSobolevNorm_one (D := D) (δ := δ)]
  linarith

/-- $C^2$ composition bound in $\mathbb{D}^{2, p}(P)$:
$\|g(X)\|_{2, p} \le |g(0)| + B_1 \|X\|_{2, p} + B_2 \|D X\|_{L^{2p}(P; H)}^2$. -/
theorem malliavinSobolevNorm_comp_two_le [h : IsMalliavinCalculus D D_iter δ]
    [IsProbabilityMeasure P] {X : Ω → ℝ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    (hX : MemMalliavinSobolev D_iter X 2 p P) (hDX2p : MemLp (D X) (2 * p) P)
    {g : ℝ → ℝ} (hg : Differentiable ℝ g) {B₁ B₂ : ℝ} (hB₁ : ∀ y, |deriv g y| ≤ B₁)
    (hB₂ : 0 ≤ B₂) (hchain1 : D (fun ω ↦ g (X ω)) = fun ω ↦ deriv g (X ω) • D X ω)
    (hdefect : ∀ ω, ‖chainRuleDefect D_iter 2 g X ω‖ ≤ B₂ * ‖D X ω‖ ^ 2) :
    malliavinSobolevNorm D_iter (fun ω ↦ g (X ω)) 2 p P ≤
      |g 0| + B₁ * malliavinSobolevNorm D_iter X 2 p P + B₂ * (lpNorm (D X) (2 * p) P) ^ 2 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hB₁_nn : 0 ≤ B₁ := (abs_nonneg _).trans (hB₁ 0)
  have h1 := malliavinSobolevNorm_comp_one_le (D := D) (δ := δ) hp1 (hX.of_le (by omega)) hg hB₁
    hchain1
  have hD2X : MemLp (D_iter 2 X) p P := hX.2 2 (by simp)
  have hmaj2 : MemLp (fun ω ↦ B₁ * ‖D_iter 2 X ω‖ + B₂ * ‖D X ω‖ ^ 2) p P :=
    (hD2X.norm.const_mul B₁).add ((memLp_norm_sq hDX2p).const_mul B₂)
  have h2 : lpNorm (D_iter 2 (fun ω ↦ g (X ω))) p P ≤
      B₁ * lpNorm (D_iter 2 X) p P + B₂ * (lpNorm (D X) (2 * p) P) ^ 2 := by
    refine (lpNorm_mono_real hmaj2 fun ω ↦ ?_).trans ?_
    · have hsplit : D_iter 2 (fun ω' ↦ g (X ω')) ω =
          deriv g (X ω) • D_iter 2 X ω + chainRuleDefect D_iter 2 g X ω := by
        rw [chainRuleDefect_apply]; abel
      rw [hsplit]; refine (norm_add_le _ _).trans (add_le_add ?_ (hdefect ω))
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hB₁ (X ω)) (norm_nonneg _)
    · refine (lpNorm_add_le (hD2X.norm.const_mul B₁) hp1).trans_eq ?_
      rw [lpNorm_const_mul_norm hB₁_nn hD2X.aestronglyMeasurable]
      change _ + lpNorm (B₂ • fun ω ↦ ‖D X ω‖ ^ 2) p P = _
      rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hB₂,
        lpNorm_norm_sq_eq hp0 hp_top hDX2p]
  rw [malliavinSobolevNorm_succ (X := fun ω ↦ g (X ω)), malliavinSobolevNorm_succ (X := X)]
  linarith

/-- $C^2$ composition bound in $\mathbb{D}^{2, p}(P)$ expressed purely via Sobolev norms:
$\|g(X)\|_{2, p} \le |g(0)| + B_1 \|X\|_{2, p} + B_2 \|X\|_{2, 2p}^2$. -/
theorem malliavinSobolevNorm_comp_two_le_sq [h : IsMalliavinCalculus D D_iter δ]
    [IsProbabilityMeasure P] {X : Ω → ℝ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    (hX : MemMalliavinSobolev D_iter X 2 (2 * p) P)
    {g : ℝ → ℝ} (hg : Differentiable ℝ g) {B₁ B₂ : ℝ} (hB₁ : ∀ y, |deriv g y| ≤ B₁)
    (hB₂ : 0 ≤ B₂) (hchain1 : D (fun ω ↦ g (X ω)) = fun ω ↦ deriv g (X ω) • D X ω)
    (hdefect : ∀ ω, ‖chainRuleDefect D_iter 2 g X ω‖ ≤ B₂ * ‖D X ω‖ ^ 2) :
    malliavinSobolevNorm D_iter (fun ω ↦ g (X ω)) 2 p P ≤
      |g 0| + B₁ * malliavinSobolevNorm D_iter X 2 p P +
        B₂ * (malliavinSobolevNorm D_iter X 2 (2 * p) P) ^ 2 := by
  have hp2p : p ≤ 2 * p := le_mul_of_one_le_left' (by norm_num)
  have hDX2p : MemLp (D X) (2 * p) P := by rw [← h.iterated_one]; exact hX.2 1 (by simp)
  have hmain := malliavinSobolevNorm_comp_two_le (D := D) (δ := δ) hp1 hp_top
    (hX.mono_exponent hp2p) hDX2p hg hB₁ hB₂ hchain1 hdefect
  have hsq : (lpNorm (D X) (2 * p) P) ^ 2 ≤ (malliavinSobolevNorm D_iter X 2 (2 * p) P) ^ 2 :=
    pow_le_pow_left₀ lpNorm_nonneg
      (lpNorm_deriv_le_malliavinSobolevNorm (D := D) (δ := δ) X (by omega) (2 * p) P) 2
  nlinarith

private lemma lpNorm_comp_sub_zero_le [IsProbabilityMeasure P] {X Y : Ω → ℝ} {p : ℝ≥0∞}
    (hXY : MemLp (X - Y) (2 * p) P) {g : ℝ → ℝ} (hg : Differentiable ℝ g) {B : ℝ}
    (hB₁ : ∀ y, |deriv g y| ≤ B) :
    lpNorm (fun ω ↦ g (X ω) - g (Y ω)) p P ≤ B * lpNorm (X - Y) (2 * p) P := by
  have hB_nn : 0 ≤ B := (abs_nonneg _).trans (hB₁ 0)
  have hp2p : p ≤ 2 * p := le_mul_of_one_le_left' (by norm_num)
  have hXYp : MemLp (X - Y) p P := hXY.mono_exponent hp2p
  refine (lpNorm_mono_real (hXYp.norm.const_mul B) fun ω ↦ by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using abs_sub_le_mul_of_deriv_le hg hB₁ (X ω) (Y ω)
    ).trans ?_
  rw [lpNorm_const_mul_norm hB_nn hXYp.aestronglyMeasurable]
  exact mul_le_mul_of_nonneg_left (lpNorm_mono_exponent_aux hp2p hXY) hB_nn

private lemma lpNorm_deriv_comp_sub_le [IsProbabilityMeasure P] {X Y : Ω → ℝ} {U V W : Ω → H}
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hXY : MemLp (X - Y) (2 * p) P) (hW : MemLp W (2 * p) P)
    (hV : MemLp V (2 * p) P) {g : ℝ → ℝ} (hg' : Differentiable ℝ (deriv g)) {B : ℝ}
    (hB₁ : ∀ y, |deriv g y| ≤ B) (hB₂ : ∀ y, |iteratedDeriv 2 g y| ≤ B)
    (hU : U =ᵐ[P] fun ω ↦ deriv g (X ω) • W ω + (deriv g (X ω) - deriv g (Y ω)) • V ω) :
    lpNorm U p P ≤ B * lpNorm W (2 * p) P + B * lpNorm (X - Y) (2 * p) P * lpNorm V (2 * p) P := by
  have hB_nn : 0 ≤ B := (abs_nonneg _).trans (hB₁ 0)
  have hp2p : p ≤ 2 * p := le_mul_of_one_le_left' (by norm_num)
  have hB₂' : ∀ y, |deriv (deriv g) y| ≤ B := fun y ↦ by
    have h2 := hB₂ y; rw [iteratedDeriv_succ, iteratedDeriv_one] at h2; exact h2
  have hWp : MemLp W p P := hW.mono_exponent hp2p
  have hmaj : MemLp (fun ω ↦ B * ‖W ω‖ + B * (‖(X - Y) ω‖ * ‖V ω‖)) p P :=
    (hWp.norm.const_mul B).add ((memLp_smul_two_mul hXY.norm hV.norm).const_mul B)
  have hcongr : lpNorm U p P =
      lpNorm (fun ω ↦ deriv g (X ω) • W ω + (deriv g (X ω) - deriv g (Y ω)) • V ω) p P := by
    simp only [lpNorm]; exact congrArg ENNReal.toReal (eLpNorm_congr_ae hU)
  rw [hcongr]
  refine (lpNorm_mono_real hmaj fun ω ↦ ?_).trans ((lpNorm_add_le (hWp.norm.const_mul B) hp1).trans
    (add_le_add ?_ ?_))
  · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hB₁ (X ω)) (norm_nonneg _)
    · rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right
        (abs_sub_le_mul_of_deriv_le hg' hB₂' (X ω) (Y ω)) (norm_nonneg _)).trans_eq
        (mul_assoc _ _ _)
  · rw [lpNorm_const_mul_norm hB_nn hWp.aestronglyMeasurable]
    exact mul_le_mul_of_nonneg_left (lpNorm_mono_exponent_aux hp2p hW) hB_nn
  · change lpNorm (B • fun ω ↦ ‖(X - Y) ω‖ * ‖V ω‖) p P ≤ _
    rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hB_nn, mul_assoc]
    exact mul_le_mul_of_nonneg_left (lpNorm_norm_mul_norm_le hXY hV) hB_nn

/-- $C^2$ composition-difference bound in $\mathbb{D}^{1, p}(P)$:
$\|g(X) - g(Y)\|_{1, p} \le B \|X - Y\|_{1, 2p} (1 + \|Y\|_{1, 2p})$. -/
theorem malliavinSobolevNorm_comp_sub_one_le [h : IsMalliavinCalculus D D_iter δ]
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hX : MemMalliavinSobolev D_iter X 1 (2 * p) P)
    (hY : MemMalliavinSobolev D_iter Y 1 (2 * p) P)
    {g : ℝ → ℝ} (hg : Differentiable ℝ g) (hg' : Differentiable ℝ (deriv g)) {B : ℝ}
    (hB₁ : ∀ y, |deriv g y| ≤ B) (hB₂ : ∀ y, |iteratedDeriv 2 g y| ≤ B)
    (hsub_XY : D (X - Y) =ᵐ[P] fun ω ↦ D X ω - D Y ω)
    (hsub_g : D (fun ω ↦ g (X ω) - g (Y ω)) =ᵐ[P]
      fun ω ↦ D (fun ω' ↦ g (X ω')) ω - D (fun ω' ↦ g (Y ω')) ω)
    (hchainX : D (fun ω ↦ g (X ω)) = fun ω ↦ deriv g (X ω) • D X ω)
    (hchainY : D (fun ω ↦ g (Y ω)) = fun ω ↦ deriv g (Y ω) • D Y ω) :
    malliavinSobolevNorm D_iter (fun ω ↦ g (X ω) - g (Y ω)) 1 p P ≤
      B * malliavinSobolevNorm D_iter (X - Y) 1 (2 * p) P *
        (1 + malliavinSobolevNorm D_iter Y 1 (2 * p) P) := by
  have hB_nn : 0 ≤ B := (abs_nonneg _).trans (hB₁ 0)
  have hXY : MemLp (X - Y) (2 * p) P := hX.1.sub hY.1
  have hDX : MemLp (D X) (2 * p) P := by rw [← h.iterated_one]; exact hX.2 1 (by simp)
  have hDY : MemLp (D Y) (2 * p) P := by rw [← h.iterated_one]; exact hY.2 1 (by simp)
  have hDXY : MemLp (D (X - Y)) (2 * p) P := (hDX.sub hDY).ae_eq hsub_XY.symm
  have h0 := lpNorm_comp_sub_zero_le hXY hg hB₁
  have h1 := lpNorm_deriv_comp_sub_le (U := D (fun ω ↦ g (X ω) - g (Y ω))) hp1 hXY hDXY hDY hg'
    hB₁ hB₂ (by filter_upwards [hsub_g, hsub_XY] with ω hgω hxyω
                rw [hgω, hchainX, hchainY, hxyω, smul_sub, sub_smul]; abel)
  rw [malliavinSobolevNorm_one (D := D) (δ := δ), malliavinSobolevNorm_one (D := D) (δ := δ)]
  have hDY_le : lpNorm (D Y) (2 * p) P ≤ malliavinSobolevNorm D_iter Y 1 (2 * p) P :=
    lpNorm_deriv_le_malliavinSobolevNorm (D := D) (δ := δ) Y le_rfl (2 * p) P
  set a₀ := lpNorm (X - Y) (2 * p) P
  set a₁ := lpNorm (D (X - Y)) (2 * p) P
  set ny := malliavinSobolevNorm D_iter Y 1 (2 * p) P
  have ha₀ : 0 ≤ a₀ := lpNorm_nonneg
  have ha₁ : 0 ≤ a₁ := lpNorm_nonneg
  have hny : 0 ≤ ny := malliavinSobolevNorm_nonneg ..
  have hmul : B * a₀ * lpNorm (D Y) (2 * p) P ≤ B * a₀ * ny :=
    mul_le_mul_of_nonneg_left hDY_le (mul_nonneg hB_nn ha₀)
  calc lpNorm (fun ω ↦ g (X ω) - g (Y ω)) p P + lpNorm (D (fun ω ↦ g (X ω) - g (Y ω))) p P
      ≤ B * a₀ + (B * a₁ + B * a₀ * lpNorm (D Y) (2 * p) P) := add_le_add h0 h1
    _ ≤ B * a₀ + (B * a₁ + B * a₀ * ny) := add_le_add le_rfl (add_le_add le_rfl hmul)
    _ = B * (a₀ + a₁) * (1 + ny) - B * a₁ * ny := by ring
    _ ≤ B * (a₀ + a₁) * (1 + ny) :=
        sub_le_self _ (mul_nonneg (mul_nonneg hB_nn ha₁) hny)

/-- $C^3$ composition-difference bound in $\mathbb{D}^{2, p}(P)$:
$\|g(X) - g(Y)\|_{2, p} \le 3 B \|X - Y\|_{2, 2p} (1 + \|X\|_{2, 4p}^2 + \|Y\|_{2, 4p}^2)$. -/
theorem malliavinSobolevNorm_comp_sub_two_le [h : IsMalliavinCalculus D D_iter δ]
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    (hX : MemMalliavinSobolev D_iter X 2 (4 * p) P)
    (hY : MemMalliavinSobolev D_iter Y 2 (4 * p) P)
    {g : ℝ → ℝ} (hg : Differentiable ℝ g) (hg' : Differentiable ℝ (deriv g)) {B : ℝ}
    (hB₁ : ∀ y, |deriv g y| ≤ B) (hB₂ : ∀ y, |iteratedDeriv 2 g y| ≤ B)
    (hsub_XY : ∀ r ∈ Finset.Icc 1 2, D_iter r (X - Y) =ᵐ[P] fun ω ↦ D_iter r X ω - D_iter r Y ω)
    (hsub_g : ∀ r ∈ Finset.Icc 1 2, D_iter r (fun ω ↦ g (X ω) - g (Y ω)) =ᵐ[P]
      fun ω ↦ D_iter r (fun ω' ↦ g (X ω')) ω - D_iter r (fun ω' ↦ g (Y ω')) ω)
    (hchainX : D (fun ω ↦ g (X ω)) = fun ω ↦ deriv g (X ω) • D X ω)
    (hchainY : D (fun ω ↦ g (Y ω)) = fun ω ↦ deriv g (Y ω) • D Y ω)
    (hdefect_sub : ∀ ω, ‖chainRuleDefect D_iter 2 g X ω - chainRuleDefect D_iter 2 g Y ω‖ ≤
      B * (|X ω - Y ω| * ‖D X ω‖ ^ 2 + (‖D X ω‖ + ‖D Y ω‖) * ‖D X ω - D Y ω‖)) :
    malliavinSobolevNorm D_iter (fun ω ↦ g (X ω) - g (Y ω)) 2 p P ≤
      3 * B * malliavinSobolevNorm D_iter (X - Y) 2 (2 * p) P *
        (1 + (malliavinSobolevNorm D_iter X 2 (4 * p) P) ^ 2 +
          (malliavinSobolevNorm D_iter Y 2 (4 * p) P) ^ 2) := by
  have h2p0 : (2 * p) ≠ 0 := by positivity
  have h2p_top : (2 * p) ≠ ∞ := ENNReal.mul_ne_top (by simp) hp_top
  have hp2p : p ≤ 2 * p := le_mul_of_one_le_left' (by norm_num)
  have h4eq : 2 * (2 * p) = 4 * p := by rw [← mul_assoc]; norm_num
  have h2p4p : 2 * p ≤ 4 * p := h4eq ▸ le_mul_of_one_le_left' (by norm_num)
  have hB_nn : 0 ≤ B := (abs_nonneg _).trans (hB₁ 0)
  have hX2p := hX.mono_exponent h2p4p; have hY2p := hY.mono_exponent h2p4p
  have hXY : MemLp (X - Y) (2 * p) P := hX2p.1.sub hY2p.1
  have hDX4 : MemLp (D X) (4 * p) P := by rw [← h.iterated_one]; exact hX.2 1 (by simp)
  have hDX2 : MemLp (D X) (2 * p) P := hDX4.mono_exponent h2p4p
  have hDY2 : MemLp (D Y) (2 * p) P := by rw [← h.iterated_one]; exact hY2p.2 1 (by simp)
  have hsub1 : D (X - Y) =ᵐ[P] fun ω ↦ D X ω - D Y ω := by
    simpa only [h.iterated_one] using hsub_XY 1 (by simp)
  have hsub1_g : D (fun ω ↦ g (X ω) - g (Y ω)) =ᵐ[P]
      fun ω ↦ D (fun ω' ↦ g (X ω')) ω - D (fun ω' ↦ g (Y ω')) ω := by
    simpa only [h.iterated_one] using hsub_g 1 (by simp)
  have hDXY : MemLp (D (X - Y)) (2 * p) P := (hDX2.sub hDY2).ae_eq hsub1.symm
  have hD2XY : MemLp (D_iter 2 (X - Y)) (2 * p) P :=
    ((hX2p.2 2 (by simp)).sub (hY2p.2 2 (by simp))).ae_eq (hsub_XY 2 (by simp)).symm
  have h0 := lpNorm_comp_sub_zero_le hXY hg hB₁
  have h1 := lpNorm_deriv_comp_sub_le (U := D (fun ω ↦ g (X ω) - g (Y ω))) hp1 hXY hDXY hDY2 hg'
    hB₁ hB₂ (by filter_upwards [hsub1_g, hsub1] with ω hgω hxyω
                rw [hgω, hchainX, hchainY, hxyω, smul_sub, sub_smul]; abel)
  have hDX_sq_2p : MemLp (fun ω ↦ ‖D X ω‖ ^ 2) (2 * p) P := memLp_norm_sq (h4eq.symm ▸ hDX4)
  have hB₂' : ∀ y, |deriv (deriv g) y| ≤ B := fun y ↦ by
    have h2 := hB₂ y; rw [iteratedDeriv_succ, iteratedDeriv_one] at h2; exact h2
  have h2 : lpNorm (D_iter 2 (fun ω ↦ g (X ω) - g (Y ω))) p P ≤
      B * lpNorm (D_iter 2 (X - Y)) (2 * p) P +
        B * lpNorm (X - Y) (2 * p) P * lpNorm (D_iter 2 Y) (2 * p) P +
        B * lpNorm (X - Y) (2 * p) P * (lpNorm (D X) (4 * p) P) ^ 2 +
        B * (lpNorm (D X) (2 * p) P + lpNorm (D Y) (2 * p) P) * lpNorm (D (X - Y)) (2 * p) P := by
    let F2 : Ω → H := fun ω ↦ (deriv g (X ω) • D_iter 2 (X - Y) ω +
        (deriv g (X ω) - deriv g (Y ω)) • D_iter 2 Y ω) +
        (chainRuleDefect D_iter 2 g X ω - chainRuleDefect D_iter 2 g Y ω)
    have hcongr : lpNorm (D_iter 2 (fun ω ↦ g (X ω) - g (Y ω))) p P = lpNorm F2 p P := by
      simp only [lpNorm]; refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
      filter_upwards [hsub_g 2 (by simp), hsub_XY 2 (by simp)] with ω hgω hxyω
      simp only [F2, chainRuleDefect_apply, hgω, hxyω, smul_sub, sub_smul]; abel
    have hmajA : MemLp (fun ω ↦ B * ‖D_iter 2 (X - Y) ω‖ + B * (‖(X - Y) ω‖ * ‖D_iter 2 Y ω‖))
        p P := ((hD2XY.mono_exponent hp2p).norm.const_mul B).add
      ((memLp_smul_two_mul hXY.norm (hY2p.2 2 (by simp)).norm).const_mul B)
    have hmajB : MemLp (fun ω ↦ B * (‖(X - Y) ω‖ * ‖D X ω‖ ^ 2) +
        B * ((‖D X ω‖ + ‖D Y ω‖) * ‖(D X - D Y) ω‖)) p P :=
      ((memLp_smul_two_mul hXY.norm hDX_sq_2p).const_mul B).add
        ((memLp_smul_two_mul (hDX2.norm.add hDY2.norm) (hDX2.sub hDY2).norm).const_mul B)
    rw [hcongr]
    refine (lpNorm_mono_real (hmajA.add hmajB) fun ω ↦ ?_).trans
      ((lpNorm_add_le hmajA hp1).trans ?_)
    · refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hB₁ (X ω)) (norm_nonneg _)
      · rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_right
          (abs_sub_le_mul_of_deriv_le hg' hB₂' (X ω) (Y ω)) (norm_nonneg _)).trans_eq
          (mul_assoc _ _ _)
      · simpa only [mul_add, Real.norm_eq_abs, Pi.sub_apply] using hdefect_sub ω
    · have hA_le : lpNorm (fun ω ↦ B * ‖D_iter 2 (X - Y) ω‖ +
          B * (‖(X - Y) ω‖ * ‖D_iter 2 Y ω‖)) p P ≤ B * lpNorm (D_iter 2 (X - Y)) (2 * p) P +
            B * lpNorm (X - Y) (2 * p) P * lpNorm (D_iter 2 Y) (2 * p) P := by
        refine (lpNorm_add_le ((hD2XY.mono_exponent hp2p).norm.const_mul B) hp1).trans
          (add_le_add ?_ ?_)
        · rw [lpNorm_const_mul_norm hB_nn (hD2XY.mono_exponent hp2p).aestronglyMeasurable]
          exact mul_le_mul_of_nonneg_left (lpNorm_mono_exponent_aux hp2p hD2XY) hB_nn
        · change lpNorm (B • fun ω ↦ ‖(X - Y) ω‖ * ‖D_iter 2 Y ω‖) p P ≤ _
          rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hB_nn, mul_assoc]
          exact mul_le_mul_of_nonneg_left (lpNorm_norm_mul_norm_le hXY (hY2p.2 2 (by simp))) hB_nn
      have hB_le : lpNorm (fun ω ↦ B * (‖(X - Y) ω‖ * ‖D X ω‖ ^ 2) +
          B * ((‖D X ω‖ + ‖D Y ω‖) * ‖(D X - D Y) ω‖)) p P ≤
            B * lpNorm (X - Y) (2 * p) P * (lpNorm (D X) (4 * p) P) ^ 2 +
              B * (lpNorm (D X) (2 * p) P + lpNorm (D Y) (2 * p) P) *
                lpNorm (D (X - Y)) (2 * p) P := by
        refine (lpNorm_add_le ((memLp_smul_two_mul hXY.norm hDX_sq_2p).const_mul B) hp1).trans
          (add_le_add ?_ ?_)
        · change lpNorm (B • fun ω ↦ ‖(X - Y) ω‖ • ‖D X ω‖ ^ 2) p P ≤ _
          rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hB_nn, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hB_nn
          have hsq : lpNorm (fun ω ↦ ‖D X ω‖ ^ 2) (2 * p) P = (lpNorm (D X) (4 * p) P) ^ 2 := by
            simpa only [h4eq] using lpNorm_norm_sq_eq h2p0 h2p_top (h4eq.symm ▸ hDX4)
          simpa only [lpNorm_norm hXY.aestronglyMeasurable, hsq] using
            lpNorm_smul_le_two_mul hXY.norm hDX_sq_2p
        · change lpNorm (B • fun ω ↦ (‖D X ω‖ + ‖D Y ω‖) • ‖(D X - D Y) ω‖) p P ≤ _
          rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hB_nn, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hB_nn
          have hsum_le : lpNorm (fun ω ↦ ‖D X ω‖ + ‖D Y ω‖) (2 * p) P ≤
              lpNorm (D X) (2 * p) P + lpNorm (D Y) (2 * p) P := by
            change lpNorm ((fun ω ↦ ‖D X ω‖) + fun ω ↦ ‖D Y ω‖) (2 * p) P ≤ _
            simpa only [lpNorm_norm hDX2.aestronglyMeasurable,
              lpNorm_norm hDY2.aestronglyMeasurable] using
              lpNorm_add_le (f := fun ω ↦ ‖D X ω‖) (g := fun ω ↦ ‖D Y ω‖) hDX2.norm
                (hp1.trans hp2p)
          have hdiff_eq : lpNorm (fun ω ↦ ‖(D X - D Y) ω‖) (2 * p) P =
              lpNorm (D (X - Y)) (2 * p) P := by
            rw [lpNorm_norm (hDX2.sub hDY2).aestronglyMeasurable]
            simp only [lpNorm]; exact congrArg ENNReal.toReal (eLpNorm_congr_ae hsub1.symm)
          calc lpNorm (fun ω ↦ (‖D X ω‖ + ‖D Y ω‖) • ‖(D X - D Y) ω‖) p P
              ≤ lpNorm (fun ω ↦ ‖D X ω‖ + ‖D Y ω‖) (2 * p) P *
                  lpNorm (fun ω ↦ ‖(D X - D Y) ω‖) (2 * p) P :=
                lpNorm_smul_le_two_mul (hDX2.norm.add hDY2.norm) (hDX2.sub hDY2).norm
            _ ≤ (lpNorm (D X) (2 * p) P + lpNorm (D Y) (2 * p) P) *
                  lpNorm (D (X - Y)) (2 * p) P := by
                rw [hdiff_eq]; exact mul_le_mul_of_nonneg_right hsum_le lpNorm_nonneg
      linarith
  rw [malliavinSobolevNorm_two (D := D) (δ := δ), malliavinSobolevNorm_two (D := D) (δ := δ)]
  set d₀ := lpNorm (X - Y) (2 * p) P
  set d₁ := lpNorm (D (X - Y)) (2 * p) P
  set d₂ := lpNorm (D_iter 2 (X - Y)) (2 * p) P
  set x := malliavinSobolevNorm D_iter X 2 (4 * p) P
  set y := malliavinSobolevNorm D_iter Y 2 (4 * p) P
  have hd₀ : 0 ≤ d₀ := lpNorm_nonneg
  have hd₁ : 0 ≤ d₁ := lpNorm_nonneg
  have hd₂ : 0 ≤ d₂ := lpNorm_nonneg
  have hx_nn : 0 ≤ x := malliavinSobolevNorm_nonneg ..
  have hy_nn : 0 ≤ y := malliavinSobolevNorm_nonneg ..
  have hy_sum : lpNorm (D Y) (2 * p) P + lpNorm (D_iter 2 Y) (2 * p) P ≤ y := by
    have hYle := malliavinSobolevNorm_mono_exponent h2p4p hY
    rw [malliavinSobolevNorm_two (D := D) (δ := δ)] at hYle
    linarith [lpNorm_nonneg (f := Y) (p := 2 * p) (μ := P)]
  have hx1 : lpNorm (D X) (2 * p) P ≤ x :=
    (lpNorm_deriv_le_malliavinSobolevNorm (D := D) (δ := δ) X (by omega) (2 * p) P).trans
      (malliavinSobolevNorm_mono_exponent h2p4p hX)
  have hy1 : lpNorm (D Y) (2 * p) P ≤ y :=
    (lpNorm_deriv_le_malliavinSobolevNorm (D := D) (δ := δ) Y (by omega) (2 * p) P).trans
      (malliavinSobolevNorm_mono_exponent h2p4p hY)
  have hx_sq : (lpNorm (D X) (4 * p) P) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ lpNorm_nonneg
    (lpNorm_deriv_le_malliavinSobolevNorm (D := D) (δ := δ) X (by omega) (4 * p) P) 2
  have hsum_le : lpNorm (fun ω ↦ g (X ω) - g (Y ω)) p P +
      lpNorm (D (fun ω ↦ g (X ω) - g (Y ω))) p P +
      lpNorm (D_iter 2 (fun ω ↦ g (X ω) - g (Y ω))) p P ≤
        B * d₀ * (1 + y + x ^ 2) + B * d₁ * (1 + x + y) + B * d₂ := by
    have ha : B * d₀ * (lpNorm (D Y) (2 * p) P + lpNorm (D_iter 2 Y) (2 * p) P) ≤ B * d₀ * y :=
      mul_le_mul_of_nonneg_left hy_sum (mul_nonneg hB_nn hd₀)
    have hb : B * d₀ * (lpNorm (D X) (4 * p) P) ^ 2 ≤ B * d₀ * x ^ 2 :=
      mul_le_mul_of_nonneg_left hx_sq (mul_nonneg hB_nn hd₀)
    have hc : B * (lpNorm (D X) (2 * p) P + lpNorm (D Y) (2 * p) P) * d₁ ≤ B * (x + y) * d₁ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hx1 hy1) hB_nn) hd₁
    linarith
  have hsx : x ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (x - 1)]
  have hsy : y ≤ 1 + y ^ 2 := by nlinarith [sq_nonneg (y - 1)]
  have hxy0 : 1 + y + x ^ 2 ≤ 3 * (1 + x ^ 2 + y ^ 2) := by
    linarith [sq_nonneg x, sq_nonneg y]
  have hxy1 : 1 + x + y ≤ 3 * (1 + x ^ 2 + y ^ 2) := by
    linarith [sq_nonneg x, sq_nonneg y]
  have hxy2 : (1 : ℝ) ≤ 3 * (1 + x ^ 2 + y ^ 2) := by
    linarith [sq_nonneg x, sq_nonneg y]
  have hc0 : B * d₀ * (1 + y + x ^ 2) ≤ 3 * B * d₀ * (1 + x ^ 2 + y ^ 2) := by
    simpa only [mul_assoc, mul_left_comm] using
      mul_le_mul_of_nonneg_left hxy0 (mul_nonneg hB_nn hd₀)
  have hc1 : B * d₁ * (1 + x + y) ≤ 3 * B * d₁ * (1 + x ^ 2 + y ^ 2) := by
    simpa only [mul_assoc, mul_left_comm] using
      mul_le_mul_of_nonneg_left hxy1 (mul_nonneg hB_nn hd₁)
  have hc2 : B * d₂ ≤ 3 * B * d₂ * (1 + x ^ 2 + y ^ 2) := by
    simpa only [mul_one, mul_assoc, mul_left_comm] using
      mul_le_mul_of_nonneg_left hxy2 (mul_nonneg hB_nn hd₂)
  linarith

end CompositionBounds

section LeibnizBounds
variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
variable {D_iter : ℕ → (Ω → ℝ) → Ω → H} {P : Measure Ω}

private lemma one_add_sum_Icc_two_pow (k : ℕ) :
    (1 : ℝ) + ∑ r ∈ Finset.Icc 1 k, (2 : ℝ) ^ r = (2 : ℝ) ^ (k + 1) - 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]; ring_nf at ih ⊢; linarith

private lemma leibnizFactor_memLp_and_le {U : Ω → ℝ} {j k : ℕ} {p : ℝ≥0∞} (hjk : j ≤ k)
    (hU : MemMalliavinSobolev D_iter U k p P) :
    MemLp (fun ω ↦ if j = 0 then |U ω| else ‖D_iter j U ω‖) p P ∧
      lpNorm (fun ω ↦ if j = 0 then |U ω| else ‖D_iter j U ω‖) p P ≤
        malliavinSobolevNorm D_iter U k p P := by
  split_ifs with h0
  · exact ⟨by simpa only [Real.norm_eq_abs] using hU.1.norm,
      by rw [lpNorm_fun_abs hU.1.aestronglyMeasurable]; exact lpNorm_le_malliavinSobolevNorm ..⟩
  · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero h0
    have hm := hU.2 j (Finset.mem_Icc.mpr ⟨hj1, hjk⟩)
    exact ⟨hm.norm, by rw [lpNorm_norm hm.aestronglyMeasurable]
                       exact lpNorm_iteratedDeriv_le_malliavinSobolevNorm U hj1 hjk p P⟩

/-- Membership of a product $U V$ in $\mathbb{D}^{k, p}(P)$ from $U, V \in \mathbb{D}^{k, 2p}(P)$
and the pointwise Leibniz derivative inequality. -/
theorem memMalliavinSobolev_mul {U V : Ω → ℝ} {k : ℕ} {p : ℝ≥0∞}
    (hU : MemMalliavinSobolev D_iter U k (2 * p) P)
    (hV : MemMalliavinSobolev D_iter V k (2 * p) P)
    (hmeas : ∀ r ∈ Finset.Icc 1 k, AEStronglyMeasurable (D_iter r (fun ω ↦ U ω * V ω)) P)
    (hleibniz : ∀ r ∈ Finset.Icc 1 k, ∀ ω, ‖D_iter r (fun ω' ↦ U ω' * V ω') ω‖ ≤
      ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) *
        (if j = 0 then |U ω| else ‖D_iter j U ω‖) *
        (if r - j = 0 then |V ω| else ‖D_iter (r - j) V ω‖)) :
    MemMalliavinSobolev D_iter (fun ω ↦ U ω * V ω) k p P := by
  refine ⟨memLp_smul_two_mul hU.1 hV.1, fun r hr ↦ ?_⟩
  have hrk : r ≤ k := (Finset.mem_Icc.mp hr).2
  have hterm : ∀ j ∈ Finset.range (r + 1), MemLp (fun ω ↦ (r.choose j : ℝ) *
      (if j = 0 then |U ω| else ‖D_iter j U ω‖) *
      (if r - j = 0 then |V ω| else ‖D_iter (r - j) V ω‖)) p P := fun j hj ↦ by
    have hUj := (leibnizFactor_memLp_and_le ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans
      hrk) hU).1
    have hVj := (leibnizFactor_memLp_and_le ((Nat.sub_le r j).trans hrk) hV).1
    exact ((memLp_smul_two_mul hUj hVj).const_mul (r.choose j : ℝ)).ae_eq
      (ae_of_all _ fun ω ↦ by simp [smul_eq_mul, mul_assoc])
  exact (memLp_finsetSum _ hterm).mono' (hmeas r hr) (ae_of_all _ fun ω ↦ by
    simpa only [Finset.sum_apply] using hleibniz r hr ω)

/-- General Leibniz product bound in $\mathbb{D}^{k, p}(P)$:
$\|U V\|_{k, p} \le (2^{k + 1} - 1) \|U\|_{k, 2p} \|V\|_{k, 2p}$. -/
theorem malliavinSobolevNorm_mul_le {U V : Ω → ℝ} {k : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hU : MemMalliavinSobolev D_iter U k (2 * p) P)
    (hV : MemMalliavinSobolev D_iter V k (2 * p) P)
    (hleibniz : ∀ r ∈ Finset.Icc 1 k, ∀ ω, ‖D_iter r (fun ω' ↦ U ω' * V ω') ω‖ ≤
      ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) *
        (if j = 0 then |U ω| else ‖D_iter j U ω‖) *
        (if r - j = 0 then |V ω| else ‖D_iter (r - j) V ω‖)) :
    malliavinSobolevNorm D_iter (fun ω ↦ U ω * V ω) k p P ≤
      ((2 : ℝ) ^ (k + 1) - 1) * malliavinSobolevNorm D_iter U k (2 * p) P *
        malliavinSobolevNorm D_iter V k (2 * p) P := by
  have h0 : lpNorm (fun ω ↦ U ω * V ω) p P ≤
      malliavinSobolevNorm D_iter U k (2 * p) P * malliavinSobolevNorm D_iter V k (2 * p) P :=
    (lpNorm_smul_le_two_mul hU.1 hV.1).trans (mul_le_mul (lpNorm_le_malliavinSobolevNorm ..)
      (lpNorm_le_malliavinSobolevNorm ..) lpNorm_nonneg (malliavinSobolevNorm_nonneg ..))
  have hr : ∀ r ∈ Finset.Icc 1 k, lpNorm (D_iter r (fun ω ↦ U ω * V ω)) p P ≤
      (2 : ℝ) ^ r * (malliavinSobolevNorm D_iter U k (2 * p) P *
        malliavinSobolevNorm D_iter V k (2 * p) P) := fun r hr ↦ by
    have hrk : r ≤ k := (Finset.mem_Icc.mp hr).2
    let f : ℕ → Ω → ℝ := fun j ω ↦ (r.choose j : ℝ) *
      (if j = 0 then |U ω| else ‖D_iter j U ω‖) *
      (if r - j = 0 then |V ω| else ‖D_iter (r - j) V ω‖)
    have hterm : ∀ j ∈ Finset.range (r + 1), MemLp (f j) p P ∧ lpNorm (f j) p P ≤
        (r.choose j : ℝ) * (malliavinSobolevNorm D_iter U k (2 * p) P *
          malliavinSobolevNorm D_iter V k (2 * p) P) := fun j hj ↦ by
      have hUj := leibnizFactor_memLp_and_le ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans
        hrk) hU
      have hVj := leibnizFactor_memLp_and_le ((Nat.sub_le r j).trans hrk) hV
      refine ⟨((memLp_smul_two_mul hUj.1 hVj.1).const_mul (r.choose j : ℝ)).ae_eq
        (ae_of_all _ fun ω ↦ by simp [f, smul_eq_mul, mul_assoc]), ?_⟩
      have hfeq : f j = (r.choose j : ℝ) • fun ω ↦
          (if j = 0 then |U ω| else ‖D_iter j U ω‖) •
          (if r - j = 0 then |V ω| else ‖D_iter (r - j) V ω‖) := by
        ext ω; simp [f, smul_eq_mul, mul_assoc]
      rw [hfeq, lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left ((lpNorm_smul_le_two_mul hUj.1 hVj.1).trans
        (mul_le_mul hUj.2 hVj.2 lpNorm_nonneg (malliavinSobolevNorm_nonneg ..))) (Nat.cast_nonneg _)
    have hsum_le : lpNorm (fun ω ↦ ∑ j ∈ Finset.range (r + 1), f j ω) p P ≤
        ∑ j ∈ Finset.range (r + 1), lpNorm (f j) p P := by
      simpa only [Finset.sum_fn] using lpNorm_sum_le (fun j hj ↦ (hterm j hj).1) hp1
    refine (lpNorm_mono_real (memLp_finsetSum _ fun j hj ↦ (hterm j hj).1) fun ω ↦ by
      simpa only [Finset.sum_apply, f] using hleibniz r hr ω).trans (hsum_le.trans ?_)
    calc ∑ j ∈ Finset.range (r + 1), lpNorm (f j) p P
        ≤ ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) *
            (malliavinSobolevNorm D_iter U k (2 * p) P *
              malliavinSobolevNorm D_iter V k (2 * p) P) :=
          Finset.sum_le_sum fun j hj ↦ (hterm j hj).2
      _ = (∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ)) * _ := (Finset.sum_mul ..).symm
      _ = (2 : ℝ) ^ r * _ := by
          rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
  rw [malliavinSobolevNorm_def]
  calc lpNorm (fun ω ↦ U ω * V ω) p P +
        ∑ r ∈ Finset.Icc 1 k, lpNorm (D_iter r (fun ω ↦ U ω * V ω)) p P
      ≤ (malliavinSobolevNorm D_iter U k (2 * p) P *
          malliavinSobolevNorm D_iter V k (2 * p) P) +
          ∑ r ∈ Finset.Icc 1 k, (2 : ℝ) ^ r * (malliavinSobolevNorm D_iter U k (2 * p) P *
            malliavinSobolevNorm D_iter V k (2 * p) P) := add_le_add h0 (Finset.sum_le_sum hr)
    _ = ((1 : ℝ) + ∑ r ∈ Finset.Icc 1 k, (2 : ℝ) ^ r) *
          (malliavinSobolevNorm D_iter U k (2 * p) P *
            malliavinSobolevNorm D_iter V k (2 * p) P) := by
        rw [← Finset.sum_mul]; ring
    _ = ((2 : ℝ) ^ (k + 1) - 1) * malliavinSobolevNorm D_iter U k (2 * p) P *
          malliavinSobolevNorm D_iter V k (2 * p) P := by rw [one_add_sum_Icc_two_pow, mul_assoc]

/-- First-order Leibniz product bound $\|U V\|_{1, p} \le 3 \|U\|_{1, 2p} \|V\|_{1, 2p}$. -/
theorem malliavinSobolevNorm_mul_one_le {U V : Ω → ℝ} {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hU : MemMalliavinSobolev D_iter U 1 (2 * p) P)
    (hV : MemMalliavinSobolev D_iter V 1 (2 * p) P)
    (hleibniz : ∀ r ∈ Finset.Icc 1 1, ∀ ω, ‖D_iter r (fun ω' ↦ U ω' * V ω') ω‖ ≤
      ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * (if j = 0 then |U ω| else ‖D_iter j U ω‖) *
        (if r - j = 0 then |V ω| else ‖D_iter (r - j) V ω‖)) :
    malliavinSobolevNorm D_iter (fun ω ↦ U ω * V ω) 1 p P ≤
      3 * malliavinSobolevNorm D_iter U 1 (2 * p) P *
        malliavinSobolevNorm D_iter V 1 (2 * p) P := by
  have h := malliavinSobolevNorm_mul_le hp1 hU hV hleibniz; norm_num at h; exact h

/-- Second-order Leibniz product bound $\|U V\|_{2, p} \le 7 \|U\|_{2, 2p} \|V\|_{2, 2p}$. -/
theorem malliavinSobolevNorm_mul_two_le {U V : Ω → ℝ} {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hU : MemMalliavinSobolev D_iter U 2 (2 * p) P)
    (hV : MemMalliavinSobolev D_iter V 2 (2 * p) P)
    (hleibniz : ∀ r ∈ Finset.Icc 1 2, ∀ ω, ‖D_iter r (fun ω' ↦ U ω' * V ω') ω‖ ≤
      ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * (if j = 0 then |U ω| else ‖D_iter j U ω‖) *
        (if r - j = 0 then |V ω| else ‖D_iter (r - j) V ω‖)) :
    malliavinSobolevNorm D_iter (fun ω ↦ U ω * V ω) 2 p P ≤
      7 * malliavinSobolevNorm D_iter U 2 (2 * p) P *
        malliavinSobolevNorm D_iter V 2 (2 * p) P := by
  have h := malliavinSobolevNorm_mul_le hp1 hU hV hleibniz; norm_num at h; exact h

/-- Third-order Leibniz product bound $\|U V\|_{3, p} \le 15 \|U\|_{3, 2p} \|V\|_{3, 2p}$. -/
theorem malliavinSobolevNorm_mul_three_le {U V : Ω → ℝ} {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hU : MemMalliavinSobolev D_iter U 3 (2 * p) P)
    (hV : MemMalliavinSobolev D_iter V 3 (2 * p) P)
    (hleibniz : ∀ r ∈ Finset.Icc 1 3, ∀ ω, ‖D_iter r (fun ω' ↦ U ω' * V ω') ω‖ ≤
      ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * (if j = 0 then |U ω| else ‖D_iter j U ω‖) *
        (if r - j = 0 then |V ω| else ‖D_iter (r - j) V ω‖)) :
    malliavinSobolevNorm D_iter (fun ω ↦ U ω * V ω) 3 p P ≤
      15 * malliavinSobolevNorm D_iter U 3 (2 * p) P *
        malliavinSobolevNorm D_iter V 3 (2 * p) P := by
  have h := malliavinSobolevNorm_mul_le hp1 hU hV hleibniz; norm_num at h; exact h

/-- Inductive power bound in $\mathbb{D}^{k, p}(P)$ for differences $(X - Y)^{m + 1}$:
$\|(X - Y)^{m + 1}\|_{k, p} \le (2^{k + 1} - 1)^m \|X - Y\|_{k, 2^m p}^{m + 1}$. -/
theorem malliavinSobolevNorm_sub_pow_le [IsProbabilityMeasure P] {X Y : Ω → ℝ} {k : ℕ} :
    ∀ (m : ℕ) {p : ℝ≥0∞}, 1 ≤ p →
      MemMalliavinSobolev D_iter (X - Y) k ((2 : ℝ≥0∞) ^ m * p) P →
      (∀ n < m, ∀ r ∈ Finset.Icc 1 k,
        AEStronglyMeasurable (D_iter r (fun ω ↦ (X ω - Y ω) ^ (n + 2))) P) →
      (∀ n < m, ∀ r ∈ Finset.Icc 1 k, ∀ ω,
        ‖D_iter r (fun ω' ↦ (X ω' - Y ω') * (X ω' - Y ω') ^ (n + 1)) ω‖ ≤
          ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) *
            (if j = 0 then |X ω - Y ω| else ‖D_iter j (X - Y) ω‖) *
            (if r - j = 0 then |(X ω - Y ω) ^ (n + 1)|
              else ‖D_iter (r - j) (fun ω' ↦ (X ω' - Y ω') ^ (n + 1)) ω‖)) →
      MemMalliavinSobolev D_iter (fun ω ↦ (X ω - Y ω) ^ (m + 1)) k p P ∧
      malliavinSobolevNorm D_iter (fun ω ↦ (X ω - Y ω) ^ (m + 1)) k p P ≤
        ((2 : ℝ) ^ (k + 1) - 1) ^ m *
          (malliavinSobolevNorm D_iter (X - Y) k ((2 : ℝ≥0∞) ^ m * p) P) ^ (m + 1)
  | 0, p, _, hXY, _, _ => by
      have heq : (fun ω ↦ (X ω - Y ω) ^ (0 + 1)) = X - Y := funext fun ω ↦ pow_one _
      rw [heq]; simp only [pow_zero, one_mul] at hXY ⊢
      exact ⟨hXY, by rw [pow_one]⟩
  | m + 1, p, hp1, hXY, hmeas, hleibniz => by
      have hexp : (2 : ℝ≥0∞) ^ m * (2 * p) = (2 : ℝ≥0∞) ^ (m + 1) * p := by rw [pow_succ]; ring
      have h2p1 : 1 ≤ 2 * p := hp1.trans (le_mul_of_one_le_left' (by norm_num))
      have h2p_le : 2 * p ≤ (2 : ℝ≥0∞) ^ (m + 1) * p := by
        rw [← hexp]; exact le_mul_of_one_le_left' (one_le_pow₀ (by norm_num))
      have ih := malliavinSobolevNorm_sub_pow_le m h2p1 (hexp.symm ▸ hXY)
        (fun n hn ↦ hmeas n (Nat.lt_succ_of_lt hn)) (fun n hn ↦ hleibniz n (Nat.lt_succ_of_lt hn))
      have hpow_eq : (fun ω ↦ (X ω - Y ω) ^ (m + 2)) =
          fun ω ↦ (X - Y) ω * (X ω - Y ω) ^ (m + 1) := by
        ext ω; simp only [Pi.sub_apply, pow_succ']
      rw [hpow_eq]
      have hmem := memMalliavinSobolev_mul (hXY.mono_exponent h2p_le) ih.1
        (fun r hr ↦ by simpa only [← hpow_eq] using hmeas m (Nat.lt_succ_self m) r hr)
        (hleibniz m (Nat.lt_succ_self m))
      have hmul := malliavinSobolevNorm_mul_le hp1 (hXY.mono_exponent h2p_le) ih.1
        (hleibniz m (Nat.lt_succ_self m))
      refine ⟨hmem, hmul.trans ?_⟩
      have hc_nn : 0 ≤ (2 : ℝ) ^ (k + 1) - 1 := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num); linarith
      have hprod := mul_le_mul (malliavinSobolevNorm_mono_exponent h2p_le hXY) (hexp ▸ ih.2)
        (malliavinSobolevNorm_nonneg ..) (malliavinSobolevNorm_nonneg ..)
      calc ((2 : ℝ) ^ (k + 1) - 1) * malliavinSobolevNorm D_iter (X - Y) k (2 * p) P *
            malliavinSobolevNorm D_iter (fun ω ↦ (X ω - Y ω) ^ (m + 1)) k (2 * p) P
          = ((2 : ℝ) ^ (k + 1) - 1) * (malliavinSobolevNorm D_iter (X - Y) k (2 * p) P *
              malliavinSobolevNorm D_iter (fun ω ↦ (X ω - Y ω) ^ (m + 1)) k (2 * p) P) :=
            mul_assoc ..
        _ ≤ ((2 : ℝ) ^ (k + 1) - 1) * _ := mul_le_mul_of_nonneg_left hprod hc_nn
        _ = ((2 : ℝ) ^ (k + 1) - 1) ^ (m + 1) *
              (malliavinSobolevNorm D_iter (X - Y) k ((2 : ℝ≥0∞) ^ (m + 1) * p) P) ^ (m + 2) := by
            rw [pow_succ', pow_succ']; ring

end LeibnizBounds
end CompositionAndLeibnizBounds

section OneDimGaussianCalculus

/-- One-dimensional Gaussian Malliavin derivative $D f = f'$ on $(\mathbb{R}, \mathcal{N}(0, 1))$.
-/
noncomputable def gaussianDeriv (f : ℝ → ℝ) (x : ℝ) : ℝ := deriv f x

/-- Definitional expansion of `gaussianDeriv`. -/
lemma gaussianDeriv_def (f : ℝ → ℝ) : gaussianDeriv f = deriv f := rfl

/-- Pointwise evaluation of `gaussianDeriv`. -/
@[simp, grind =] lemma gaussianDeriv_apply (f : ℝ → ℝ) (x : ℝ) :
    gaussianDeriv f x = deriv f x := rfl

/-- One-dimensional iterated Gaussian Malliavin derivative $D^k f = f^{(k)}$. -/
noncomputable def gaussianIteratedDeriv (k : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ := iteratedDeriv k f x

/-- Definitional expansion of `gaussianIteratedDeriv`. -/
lemma gaussianIteratedDeriv_def (k : ℕ) (f : ℝ → ℝ) :
    gaussianIteratedDeriv k f = iteratedDeriv k f := rfl

/-- Pointwise evaluation of `gaussianIteratedDeriv`. -/
@[simp, grind =] lemma gaussianIteratedDeriv_apply (k : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    gaussianIteratedDeriv k f x = iteratedDeriv k f x := rfl

/-- One-dimensional Gaussian Skorokhod divergence $\delta(u)(x) = x u(x) - u'(x)$. -/
noncomputable def gaussianDiv (u : ℝ → ℝ) (x : ℝ) : ℝ := x * u x - deriv u x

/-- Definitional expansion of `gaussianDiv`. -/
lemma gaussianDiv_def (u : ℝ → ℝ) : gaussianDiv u = fun x ↦ x * u x - deriv u x := rfl

/-- Pointwise evaluation of `gaussianDiv`. -/
@[simp, grind =] lemma gaussianDiv_apply (u : ℝ → ℝ) (x : ℝ) :
    gaussianDiv u x = x * u x - deriv u x := rfl

/-- Bridge between `gaussianDeriv` and `coordPartial` on `Fin 1 → ℝ`. -/
theorem gaussianDeriv_eq_coordPartial (f : ℝ → ℝ) (x : ℝ) :
    gaussianDeriv f x = coordPartial (0 : Fin 1) (fun y : Fin 1 → ℝ ↦ f (y 0)) (fun _ ↦ x) := by
  rw [gaussianDeriv_apply, coordPartial_apply, lineDeriv]
  have hfun : (fun t : ℝ ↦ f (((fun _ : Fin 1 ↦ x) +
      t • (Pi.single (0 : Fin 1) (1 : ℝ) : Fin 1 → ℝ)) 0)) = fun t ↦ f (x + t) := by ext t; simp
  rw [hfun, deriv_comp_const_add, add_zero]

/-- Bridge between `gaussianDiv` and `classicalSkorokhodDiv` on `Fin 1 → ℝ`. -/
theorem gaussianDiv_eq_classicalSkorokhodDiv (u : ℝ → ℝ) (x : ℝ) :
    gaussianDiv u x = classicalSkorokhodDiv (fun y (_ : Fin 1) ↦ u (y 0)) (fun _ ↦ x) := by
  rw [gaussianDiv_apply, classicalSkorokhodDiv_apply, Fin.sum_univ_one,
    ← gaussianDeriv_eq_coordPartial u x, gaussianDeriv_apply]

/-- Canonical 1D Gaussian instance of `IsMalliavinCalculus`. -/
instance instIsMalliavinCalculusGaussian :
    IsMalliavinCalculus gaussianDeriv gaussianIteratedDeriv gaussianDiv where
  iterated_one := funext fun f ↦ by
    rw [gaussianIteratedDeriv_def, gaussianDeriv_def, iteratedDeriv_one]
  iterated_const {k} hk c := funext fun x ↦ by
    rw [gaussianIteratedDeriv_apply, iteratedDeriv_const,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), Pi.zero_apply]
  iterated_const_mul k c X := funext fun x ↦ by
    simp only [gaussianIteratedDeriv_apply, smul_eq_mul, iteratedDeriv_const_mul_field]
  div_zero := funext fun x ↦ by simp [gaussianDiv_apply]
  div_const_smul c u := funext fun x ↦ by
    simp only [gaussianDiv_apply, smul_eq_mul, deriv_const_mul_field]; ring

/-- Gaussian integration-by-parts duality on $(\mathbb{R}, \mathcal{N}(0, 1))$:
$\int f'(x) u(x)\,d\gamma(x) = \int f(x)\,\delta(u)(x)\,d\gamma(x)$. -/
theorem integral_gaussianDeriv_mul_eq_integral_mul_gaussianDiv {f u : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hu : Differentiable ℝ u)
    (hxfu : Integrable (fun x ↦ x * (f x * u x)) (gaussianReal 0 1))
    (hdfu : Integrable (fun x ↦ deriv f x * u x) (gaussianReal 0 1))
    (hfdu : Integrable (fun x ↦ f x * deriv u x) (gaussianReal 0 1)) :
    ∫ x, gaussianDeriv f x * u x ∂(gaussianReal 0 1) =
      ∫ x, f x * gaussianDiv u x ∂(gaussianReal 0 1) := by
  have hleib : deriv (fun x ↦ f x * u x) = fun x ↦ deriv f x * u x + f x * deriv u x :=
    funext fun x ↦ deriv_mul (hf x) (hu x)
  have hstein := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal
    (fun x ↦ f x * u x) (hf.mul hu) hxfu (hleib.symm ▸ hdfu.add hfdu)
  rw [hleib, integral_add hdfu hfdu] at hstein
  have hfxu : Integrable (fun x ↦ f x * (x * u x)) (gaussianReal 0 1) :=
    hxfu.congr (ae_of_all _ fun _ ↦ by ring)
  have hsplit : (fun x ↦ f x * gaussianDiv u x) = fun x ↦ f x * (x * u x) - f x * deriv u x :=
    funext fun _ ↦ by simp only [gaussianDiv_apply]; ring
  rw [hsplit, integral_sub hfxu hfdu, show ∫ x, f x * (x * u x) ∂(gaussianReal 0 1) =
    ∫ x, x * (f x * u x) ∂(gaussianReal 0 1) from integral_congr_ae (ae_of_all _ fun _ ↦ by ring)]
  simp only [gaussianDeriv_apply]; linarith

/-- Positive witness: $\mathrm{id} \in \mathbb{D}^{k, p}(\mathcal{N}(0, 1))$ for every
$k \in \mathbb{N}$ and every finite $p \in [0, \infty)$. -/
theorem memMalliavinSobolev_id_gaussian (k : ℕ) {p : ℝ≥0∞} (hp_top : p ≠ ∞) :
    MemMalliavinSobolev gaussianIteratedDeriv (id : ℝ → ℝ) k p (gaussianReal 0 1) := by
  refine ⟨memLp_id_gaussianReal' p hp_top, fun r hr ↦ ?_⟩
  rcases eq_or_lt_of_le (Finset.mem_Icc.mp hr).1 with rfl | hr2
  · have h1 : gaussianIteratedDeriv 1 (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) := funext fun x ↦ by
      rw [gaussianIteratedDeriv_apply, iteratedDeriv_one, deriv_id]
    rw [h1]; exact memLp_const (1 : ℝ)
  · have h0 : gaussianIteratedDeriv r (id : ℝ → ℝ) = 0 := funext fun x ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr2
      rw [gaussianIteratedDeriv_apply, show 2 + m = (m + 1) + 1 from by omega, iteratedDeriv_succ',
        show deriv (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) from funext fun y ↦ deriv_id y,
        iteratedDeriv_const, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), Pi.zero_apply]
    rw [h0]; exact MemLp.zero

/-- Exact Sobolev norm $\|\mathrm{id}\|_{1, 2} = 2$ on $(\mathbb{R}, \mathcal{N}(0, 1))$. -/
theorem malliavinSobolevNorm_id_gaussian_one_two :
    malliavinSobolevNorm gaussianIteratedDeriv (id : ℝ → ℝ) 1 2 (gaussianReal 0 1) = 2 := by
  rw [malliavinSobolevNorm_one (D := gaussianDeriv) (δ := gaussianDiv)]
  have hD : gaussianDeriv (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) := funext fun x ↦ deriv_id x
  have h1 : lpNorm (gaussianDeriv (id : ℝ → ℝ)) 2 (gaussianReal 0 1) = 1 := by
    rw [hD, lpNorm_const (by norm_num) (IsProbabilityMeasure.ne_zero _), Measure.real_def,
      measure_univ, ENNReal.toReal_one, Real.one_rpow, mul_one, norm_one]
  have h0 : lpNorm (id : ℝ → ℝ) 2 (gaussianReal 0 1) = 1 := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) aestronglyMeasurable_id]
    have hsq : (fun x : ℝ ↦ ‖id x‖ ^ (2 : ℝ≥0∞).toReal) = fun x ↦ x ^ 2 := funext fun x ↦ by
      simp [Real.norm_eq_abs, sq_abs]
    rw [hsq, TauCeti.Probability.integral_sq_gaussianReal 0 1]; norm_num
  linarith

/-- Negative witness: the identity triple `(id, const id, id)` fails `IsMalliavinCalculus` on the
nontrivial carrier `ℝ`. -/
theorem not_isMalliavinCalculus_id :
    ¬ IsMalliavinCalculus (fun X : ℝ → ℝ ↦ X) (fun _ X ↦ X) (fun u ↦ u) := by
  intro h; have h0 := congrFun (h.iterated_const le_rfl (1 : ℝ)) 0; simp at h0

/-- Negative witness: $x \mapsto e^{x^2 / 2}$ does not belong to
$\mathbb{D}^{1, 2}(\mathcal{N}(0, 1))$. -/
theorem not_memMalliavinSobolev_exp_half_sq :
    ¬ MemMalliavinSobolev gaussianIteratedDeriv (fun x : ℝ ↦ Real.exp (x ^ 2 / 2)) 1 2
      (gaussianReal 0 1) := by
  intro hmem
  have hint : Integrable (fun x : ℝ ↦ (Real.exp (x ^ 2 / 2)) ^ 2) (gaussianReal 0 1) :=
    (memLp_two_iff_integrable_sq hmem.1.aestronglyMeasurable).mp hmem.1
  have hvol : Integrable (fun x : ℝ ↦ gaussianPDFReal 0 1 x * (Real.exp (x ^ 2 / 2)) ^ 2) volume :=
    (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      one_ne_zero).mp hint
  have hconst : Integrable (fun _ : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹) volume := by
    refine hvol.mono' aestronglyMeasurable_const (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one, ← Real.exp_nat_mul]
    rw [mul_assoc, ← Real.exp_add]
    have hge : (1 : ℝ) ≤ Real.exp (-x ^ 2 / 2 + (2 : ℕ) * (x ^ 2 / 2)) :=
      Real.one_le_exp (by push_cast; nlinarith [sq_nonneg x])
    nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg (2 * Real.pi))]
  rcases integrable_const_iff.mp hconst with h0 | hfin
  · exact (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne' h0
  · exact hfin.measure_univ_lt_top.ne Real.volume_univ

/-- Negative witness: the discontinuous Heaviside indicator $\mathbf{1}_{[0, \infty)}$ violates
1D Gaussian integration by parts against $u \equiv 1$. -/
theorem not_ibp_heaviside_gaussian :
    ∫ x, gaussianDeriv ((Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ))) x * (1 : ℝ)
        ∂(gaussianReal 0 1) ≠
      ∫ x, (Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x * gaussianDiv (fun _ ↦ 1) x
        ∂(gaussianReal 0 1) := by
  have hlhs : ∫ x, gaussianDeriv ((Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ))) x * (1 : ℝ)
      ∂(gaussianReal 0 1) = 0 := by
    have hae : (fun x ↦ gaussianDeriv ((Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ))) x * (1 : ℝ))
        =ᵐ[gaussianReal 0 1] fun _ ↦ (0 : ℝ) := by
      have hne0 : ∀ᵐ x ∂(gaussianReal 0 1), x ≠ 0 := by
        rw [ae_iff]; simp [nullSingletonClass_gaussianReal one_ne_zero]
      filter_upwards [hne0] with x hx
      rw [mul_one, gaussianDeriv_apply]
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · have hev : (Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) =ᶠ[nhds x] fun _ ↦ 0 := by
          filter_upwards [isOpen_Iio.mem_nhds hlt] with y hy
          exact indicator_of_notMem (not_le.mpr hy) _
        rw [hev.deriv_eq, deriv_const]
      · have hev : (Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) =ᶠ[nhds x] fun _ ↦ 1 := by
          filter_upwards [isOpen_Ioi.mem_nhds hgt] with y hy
          exact indicator_of_mem (le_of_lt hy) _
        rw [hev.deriv_eq, deriv_const]
    rw [integral_congr_ae hae, integral_zero]
  have hrhs_pos : 0 < ∫ x, (Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x *
      gaussianDiv (fun _ ↦ 1) x ∂(gaussianReal 0 1) := by
    have hdiv : ∀ x, gaussianDiv (fun _ ↦ 1) x = x := fun x ↦ by simp [gaussianDiv_apply]
    simp_rw [hdiv]; rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    have hfun : (fun x : ℝ ↦ gaussianPDFReal 0 1 x •
        ((Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x * x)) =
        (Set.Ici (0 : ℝ)).indicator (fun x ↦ gaussianPDFReal 0 1 x * x) := by
      ext x; by_cases hx : 0 ≤ x <;> simp [hx]
    rw [hfun, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
    have hint_pos : IntegrableOn (fun x ↦ gaussianPDFReal 0 1 x * x) (Ioi 0) volume :=
      ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        one_ne_zero).mp ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl)).integrableOn
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
        mul_nonneg (gaussianPDFReal_nonneg 0 1 x) (le_of_lt hx)) hint_pos]
    have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun x ↦ gaussianPDFReal 0 1 x * x) ∩ Ioi 0 :=
      fun x hx ↦ ⟨mul_ne_zero (gaussianPDFReal_pos 0 1 x one_ne_zero).ne' (ne_of_gt hx), hx⟩
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  rw [hlhs]; exact hrhs_pos.ne

end OneDimGaussianCalculus
end ProbabilityTheory
