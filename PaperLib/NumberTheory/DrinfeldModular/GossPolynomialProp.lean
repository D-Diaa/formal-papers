module

public import PaperLib.NumberTheory.DrinfeldModular.GossPolynomial
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Topology.Algebra.InfiniteSum.Group
import TauCeti.RingTheory.PowerSeries.SubstInv
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Eisenstein Sums, Reciprocal Power Sums, and Formal Logarithms over $C_\infty$

Building on `PaperLib.NumberTheory.DrinfeldModular.GossPolynomial` (`IsDiscreteSubspace`,
`latticeExp`, `expSeries`, `expCoeff`), this module develops the analytic and formal-power-series
bridge needed for Goss polynomials (completed in
`PaperLib.NumberTheory.DrinfeldModular.GossPolynomials`):

1. **Eisenstein sums** `eisensteinSum Λ k` ($E_k(\Lambda) = \sum_{0 \ne \lambda \in \Lambda}
   \lambda^{-k}$ for $k \ge 1$, $E_0(\Lambda) = -1$): summability, scaling covariance, ball
   truncation convergence, and vanishing for $(q - 1) \nmid k$.
2. **Reciprocal power sums** `recipPowerSum Λ k z` ($s_k^\Lambda(z) = \sum_{\lambda \in \Lambda}
   (z - \lambda)^{-k}$): summability, ball truncation convergence, and the partial-fraction
   identity $s_1^\Lambda(z) = (e^\Lambda(z))^{-1}$.
3. **Formal logarithm series** `logCoeff Λ k` ($\beta_k = -E_{q^k - 1}$) and `logSeries Λ`:
   compositional inversion `expSeries Λ ∘ logSeries Λ = X` and `logSeries Λ ∘ expSeries Λ = X`,
   together with the triangular reciprocity identities
   $\sum_{i+j=k} \alpha_i \beta_j^{q^i} = \sum_{i+j=k} \beta_i \alpha_j^{q^i} = 0$.

## Main declarations

* `DrinfeldModular.eisensteinSum`, `DrinfeldModular.IsDiscreteSubspace.summable_eisensteinSum`,
  `DrinfeldModular.eisensteinSum_scale`,
  `DrinfeldModular.IsDiscreteSubspace.eisensteinSum_eq_zero_of_not_dvd`,
  `DrinfeldModular.IsDiscreteSubspace.tendsto_eisensteinSum_discreteBall`.
* `DrinfeldModular.recipPowerSum`, `DrinfeldModular.IsDiscreteSubspace.summable_recipPowerSum`,
  `DrinfeldModular.IsDiscreteSubspace.tendsto_recipPowerSum_discreteBall`,
  `DrinfeldModular.IsDiscreteSubspace.recipPowerSum_one_eq_inv_latticeExp`.
* `DrinfeldModular.logCoeff`, `DrinfeldModular.logSeries`,
  `DrinfeldModular.IsDiscreteSubspace.sum_expCoeff_mul_logCoeff_pow`,
  `DrinfeldModular.IsDiscreteSubspace.sum_logCoeff_mul_expCoeff_pow`,
  `DrinfeldModular.IsDiscreteSubspace.expSeries_subst_logSeries`,
  `DrinfeldModular.IsDiscreteSubspace.logSeries_subst_expSeries`.
-/

@[expose] public section

noncomputable section

open Filter Finset Polynomial
open scoped NNReal Pointwise PowerSeries Topology

namespace DrinfeldModular

/-! ### 1. Eisenstein Sums and Reciprocal Power Sums -/

section EisensteinAndRecip

variable {F : Type*} [Field F] [Finite F]

/-- The Eisenstein sum $E_k(\Lambda) = \sum_{0 \ne \lambda \in \Lambda} \lambda^{-k}$ for a
discrete $F$-subspace $\Lambda \subseteq C_\infty$ and $k \ge 1$, with $E_0(\Lambda) = -1$ by
convention. -/
def eisensteinSum (Λ : Submodule F (RatFunc.InftyComplex F)) (k : ℕ) : RatFunc.InftyComplex F :=
  if k = 0 then -1 else ∑' l : {x : Λ // x.1 ≠ 0}, (l.1.1 : RatFunc.InftyComplex F)⁻¹ ^ k

/-- Definitional unfolding of `DrinfeldModular.eisensteinSum`. -/
theorem eisensteinSum_def (Λ : Submodule F (RatFunc.InftyComplex F)) (k : ℕ) :
    eisensteinSum Λ k =
      if k = 0 then -1
      else ∑' l : {x : Λ // x.1 ≠ 0}, (l.1.1 : RatFunc.InftyComplex F)⁻¹ ^ k := rfl

@[simp, grind =]
theorem eisensteinSum_zero (Λ : Submodule F (RatFunc.InftyComplex F)) :
    eisensteinSum Λ 0 = -1 := by simp [eisensteinSum]

theorem eisensteinSum_of_pos (Λ : Submodule F (RatFunc.InftyComplex F)) {k : ℕ} (hk : 0 < k) :
    eisensteinSum Λ k = ∑' l : {x : Λ // x.1 ≠ 0}, (l.1.1 : RatFunc.InftyComplex F)⁻¹ ^ k := by
  simp [eisensteinSum, hk.ne']

/-- For a discrete $F$-subspace $\Lambda$ and $k \ge 1$, the Eisenstein terms $\lambda^{-k}$ are
summable over $\Lambda \setminus \{0\}$. -/
theorem IsDiscreteSubspace.summable_eisensteinSum {Λ : Submodule F (RatFunc.InftyComplex F)}
    (hΛ : IsDiscreteSubspace Λ) {k : ℕ} (hk : 0 < k) :
    Summable (fun l : {x : Λ // x.1 ≠ 0} ↦ (l.1.1 : RatFunc.InftyComplex F)⁻¹ ^ k) := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  let e : {x : Λ // x.1 ≠ 0} ≃ {x : RatFunc.InftyComplex F // x ∈ Λ ∧ x ≠ 0} :=
    { toFun := fun l ↦ ⟨l.1.1, l.1.2, l.2⟩
      invFun := fun l ↦ ⟨⟨l.1, l.2.1⟩, l.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have h1 : Tendsto (fun l : {x : Λ // x.1 ≠ 0} ↦ (l.1.1 : RatFunc.InftyComplex F)⁻¹)
      cofinite (𝓝 0) := by
    have h0 := hΛ.tendsto_div_cofinite_zero 1
    exact (h0.comp e.injective.tendsto_cofinite).congr fun l ↦
      one_div (l.1.1 : RatFunc.InftyComplex F)
  have hpow : Tendsto (fun x : RatFunc.InftyComplex F ↦ x ^ k) (𝓝 0) (𝓝 (0 ^ k)) :=
    (continuous_pow k).tendsto 0
  rw [zero_pow hk.ne'] at hpow
  exact hpow.comp h1

/-- Scaling law for Eisenstein sums: $E_k(c\Lambda) = c^{-k} E_k(\Lambda)$ for $k \ge 1$ and
$c \ne 0$. -/
theorem eisensteinSum_scale (Λ : Submodule F (RatFunc.InftyComplex F))
    {c : RatFunc.InftyComplex F} (hc : c ≠ 0) {k : ℕ} (hk : 0 < k) :
    eisensteinSum (c • Λ) k = c⁻¹ ^ k * eisensteinSum Λ k := by
  rw [eisensteinSum_of_pos _ hk, eisensteinSum_of_pos _ hk, ← tsum_mul_left]
  let e : {x : Λ // x.1 ≠ 0} ≃ {x : (c • Λ : Submodule F (RatFunc.InftyComplex F)) // x.1 ≠ 0} :=
    { toFun := fun x ↦ ⟨⟨c * x.1.1, Submodule.smul_mem_pointwise_smul x.1.1 c Λ x.1.2⟩,
        mul_ne_zero hc x.2⟩
      invFun := fun y ↦ ⟨⟨c⁻¹ * y.1.1, by
          have hy := y.1.2
          rw [Submodule.mem_smul_pointwise_iff_exists] at hy
          rcases hy with ⟨w, hw, hcw⟩
          have : c⁻¹ * y.1.1 = w := by rw [← hcw, smul_eq_mul, inv_mul_cancel_left₀ hc]
          rwa [this]⟩, mul_ne_zero (inv_ne_zero hc) y.2⟩
      left_inv := fun x ↦ Subtype.ext (Subtype.ext (inv_mul_cancel_left₀ hc x.1.1))
      right_inv := fun y ↦ Subtype.ext (Subtype.ext (mul_inv_cancel_left₀ hc y.1.1)) }
  rw [← e.tsum_eq]
  congr 1; ext x
  simp only [e, Equiv.coe_fn_mk, mul_inv, mul_pow]

/-- If $(q - 1) \nmid k$ (with $k \ge 1$), then $E_k(\Lambda) = 0$. -/
theorem eisensteinSum_eq_zero_of_not_dvd
    (Λ : Submodule F (RatFunc.InftyComplex F)) {k : ℕ}
    (hk : 0 < k) (hdvd : ¬ (Nat.card F - 1 ∣ k)) : eisensteinSum Λ k = 0 := by
  classical
  let _ := Fintype.ofFinite F
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf u = Nat.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card, Fintype.card_units,
      Nat.card_eq_fintype_card]
  have hu_pow : u ^ k ≠ 1 := fun h1 ↦ hdvd (hord ▸ orderOf_dvd_of_pow_eq_one h1)
  set c : RatFunc.InftyComplex F := algebraMap F (RatFunc.InftyComplex F) (u : F)
  have hc0 : c ≠ 0 := by
    intro h0; exact u.ne_zero ((map_eq_zero_iff _ (algebraMap F _).injective).mp h0)
  have hck : c⁻¹ ^ k ≠ 1 := by
    intro h1
    have h2 : c ^ k = 1 := by
      have := congrArg (· * c ^ k) h1
      rw [← mul_pow, inv_mul_cancel₀ hc0, one_pow, one_mul] at this
      exact this.symm
    have h3 : (u : F) ^ k = 1 := (algebraMap F (RatFunc.InftyComplex F)).injective (by
      simpa [c, map_pow, map_one] using h2)
    exact hu_pow (Units.ext (by simpa using h3))
  have hsmul : c • Λ = Λ := by
    ext x
    simp only [Submodule.mem_smul_pointwise_iff_exists, smul_eq_mul]
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (by
        simpa [c, Algebra.smul_def] using Λ.smul_mem (u : F) hy),
      fun hx ↦ ⟨((u⁻¹ : Fˣ) : F) • x, Λ.smul_mem ((u⁻¹ : Fˣ) : F) hx, ?_⟩⟩
    rw [Algebra.smul_def]
    simp only [c, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
  have heq := eisensteinSum_scale Λ hc0 hk
  rw [hsmul] at heq
  have hsub : (1 - c⁻¹ ^ k) * eisensteinSum Λ k = 0 := by linear_combination heq
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hck.symm)

/-- Ball truncation convergence for Eisenstein sums: $E_k(\Lambda_R) \to E_k(\Lambda)$ as
$R \to \infty$ for $k \ge 1$. -/
theorem IsDiscreteSubspace.tendsto_eisensteinSum_discreteBall
    {Λ : Submodule F (RatFunc.InftyComplex F)} (hΛ : IsDiscreteSubspace Λ) {k : ℕ} (hk : 0 < k) :
    Tendsto (fun R : ℝ ↦ eisensteinSum (discreteBallSubmodule Λ R) k)
      atTop (𝓝 (eisensteinSum Λ k)) := by
  classical
  have hs := hΛ.summable_eisensteinSum hk
  rw [eisensteinSum_of_pos _ hk, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨S, hS⟩ := Metric.tendsto_atTop.mp hs.hasSum ε hε
  let M : ℝ≥0 := S.sup fun x ↦ ‖(x.1.1 : RatFunc.InftyComplex F)‖₊
  refine ⟨max 0 (M : ℝ), fun R hR ↦ ?_⟩
  have hR0 : 0 ≤ R := (le_max_left _ _).trans hR
  have _ : Module.Finite F (discreteBallSubmodule Λ R) := finite_discreteBallSubmodule hΛ R
  have _ : Finite (discreteBallSubmodule Λ R) := Module.finite_of_finite F
  let _ : Fintype {x : discreteBallSubmodule Λ R // x.1 ≠ 0} := Fintype.ofFinite _
  let T : Finset {x : Λ // x.1 ≠ 0} := Finset.univ.image
    fun w : {x : discreteBallSubmodule Λ R // x.1 ≠ 0} ↦
      (⟨⟨w.1.1, discreteBallSubmodule_le Λ R w.1.2⟩, w.2⟩ : {x : Λ // x.1 ≠ 0})
  have hST : S ⊆ T := by
    intro x hx
    have hnorm : ‖(x.1.1 : RatFunc.InftyComplex F)‖ ≤ R := by
      have h1 : ‖(x.1.1 : RatFunc.InftyComplex F)‖₊ ≤ M :=
        Finset.le_sup (f := fun y : {x : Λ // x.1 ≠ 0} ↦ ‖(y.1.1 : RatFunc.InftyComplex F)‖₊) hx
      exact (NNReal.coe_le_coe.mpr h1).trans ((le_max_right (0 : ℝ) (M : ℝ)).trans hR)
    refine Finset.mem_image.mpr ⟨⟨⟨x.1.1, mem_discreteBallSubmodule.mpr
      ⟨x.1.2, by simpa [max_eq_left hR0] using hnorm⟩⟩, x.2⟩, Finset.mem_univ _, rfl⟩
  have hsum_eq : eisensteinSum (discreteBallSubmodule Λ R) k =
      ∑ x ∈ T, (x.1.1 : RatFunc.InftyComplex F)⁻¹ ^ k := by
    rw [eisensteinSum_of_pos _ hk, tsum_fintype]
    symm
    refine Finset.sum_image fun a _ b _ h ↦ ?_
    have hval : a.1.1 = b.1.1 := congrArg (fun z : {x : Λ // x.1 ≠ 0} ↦ z.1.1) h
    exact Subtype.ext (Subtype.ext hval)
  rw [hsum_eq]
  exact hS T hST

/-- The reciprocal power sum $s_k^\Lambda(z) = \sum_{\lambda \in \Lambda} (z - \lambda)^{-k}$. -/
def recipPowerSum (Λ : Submodule F (RatFunc.InftyComplex F)) (k : ℕ)
    (z : RatFunc.InftyComplex F) : RatFunc.InftyComplex F :=
  ∑' l : Λ, (z - l.1)⁻¹ ^ k

/-- Definitional unfolding of `DrinfeldModular.recipPowerSum`. -/
theorem recipPowerSum_def (Λ : Submodule F (RatFunc.InftyComplex F)) (k : ℕ)
    (z : RatFunc.InftyComplex F) :
    recipPowerSum Λ k z = ∑' l : Λ, (z - l.1)⁻¹ ^ k := rfl

/-- Summability of $s_k^\Lambda(z) = \sum_{\lambda \in \Lambda} (z - \lambda)^{-k}$
for $k \ge 1$. -/
theorem IsDiscreteSubspace.summable_recipPowerSum {Λ : Submodule F (RatFunc.InftyComplex F)}
    (hΛ : IsDiscreteSubspace Λ) {k : ℕ} (hk : 0 < k) (z : RatFunc.InftyComplex F) :
    Summable (fun l : Λ ↦ (z - l.1)⁻¹ ^ k) := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  have h1 := hΛ.tendsto_inv_sub_cofinite_zero z
  have hpow : Tendsto (fun x : RatFunc.InftyComplex F ↦ x ^ k) (𝓝 0) (𝓝 (0 ^ k)) :=
    (continuous_pow k).tendsto 0
  rw [zero_pow hk.ne'] at hpow
  exact hpow.comp h1

/-- For a finite $F$-subspace $W$, $s_k^W(z)$ is the finite sum $\sum_{w \in W} (z - w)^{-k}$. -/
theorem recipPowerSum_eq_sum_of_finite (W : Submodule F (RatFunc.InftyComplex F))
    [Module.Finite F W] (k : ℕ) (z : RatFunc.InftyComplex F) :
    let _ : Finite W := Module.finite_of_finite F
    let _ : Fintype W := Fintype.ofFinite W
    recipPowerSum W k z = ∑ w : W, (z - w.1)⁻¹ ^ k := by
  intro _ _
  rw [recipPowerSum_def]
  exact tsum_fintype _

/-- Ball truncation convergence for reciprocal power sums: $s_k^{\Lambda_R}(z) \to s_k^\Lambda(z)$
as $R \to \infty$ for $k \ge 1$. -/
theorem IsDiscreteSubspace.tendsto_recipPowerSum_discreteBall
    {Λ : Submodule F (RatFunc.InftyComplex F)} (hΛ : IsDiscreteSubspace Λ) {k : ℕ} (hk : 0 < k)
    (z : RatFunc.InftyComplex F) :
    Tendsto (fun R : ℝ ↦ recipPowerSum (discreteBallSubmodule Λ R) k z)
      atTop (𝓝 (recipPowerSum Λ k z)) := by
  classical
  have hs := hΛ.summable_recipPowerSum hk z
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨S, hS⟩ := Metric.tendsto_atTop.mp hs.hasSum ε hε
  let M : ℝ≥0 := S.sup fun x ↦ ‖(x.1 : RatFunc.InftyComplex F)‖₊
  refine ⟨max 0 (M : ℝ), fun R hR ↦ ?_⟩
  have hR0 : 0 ≤ R := (le_max_left _ _).trans hR
  have _ : Module.Finite F (discreteBallSubmodule Λ R) := finite_discreteBallSubmodule hΛ R
  have _ : Finite (discreteBallSubmodule Λ R) := Module.finite_of_finite F
  let _ : Fintype (discreteBallSubmodule Λ R) := Fintype.ofFinite _
  let T : Finset Λ := Finset.univ.image fun w : discreteBallSubmodule Λ R ↦
    (⟨w.1, discreteBallSubmodule_le Λ R w.2⟩ : Λ)
  have hST : S ⊆ T := by
    intro x hx
    have hnorm : ‖(x.1 : RatFunc.InftyComplex F)‖ ≤ R := by
      have h1 : ‖(x.1 : RatFunc.InftyComplex F)‖₊ ≤ M :=
        Finset.le_sup (f := fun y : Λ ↦ ‖(y.1 : RatFunc.InftyComplex F)‖₊) hx
      exact (NNReal.coe_le_coe.mpr h1).trans ((le_max_right (0 : ℝ) (M : ℝ)).trans hR)
    refine Finset.mem_image.mpr ⟨⟨x.1, mem_discreteBallSubmodule.mpr
      ⟨x.2, by simpa [max_eq_left hR0] using hnorm⟩⟩, Finset.mem_univ _, rfl⟩
  have hsum_eq : recipPowerSum (discreteBallSubmodule Λ R) k z =
      ∑ x ∈ T, (z - x.1)⁻¹ ^ k := by
    rw [recipPowerSum_def, tsum_fintype]
    symm
    refine Finset.sum_image fun a _ b _ h ↦ ?_
    exact Subtype.ext (congrArg (fun u : Λ ↦ u.1) h)
  rw [hsum_eq]
  exact hS T hST

/-- Partial-fraction identity for a finite $F$-subspace $W$:
$\sum_{w \in W} (z - w)^{-1} = (e^W(z))^{-1}$ for $z \notin W$. -/
theorem recipPowerSum_one_eq_inv_latticeExp_of_finite (W : Submodule F (RatFunc.InftyComplex F))
    [Module.Finite F W] {z : RatFunc.InftyComplex F} (hz : z ∉ W) :
    recipPowerSum W 1 z = (latticeExp W z)⁻¹ := by
  classical
  have _ : Finite W := Module.finite_of_finite F
  let _ : Fintype W := Fintype.ofFinite W
  rw [recipPowerSum_def, tsum_fintype, ← eval_finiteExpPoly W z]
  have hderiv : Polynomial.derivative (finiteExpPoly W) = 1 := derivative_finiteExpPoly W
  have hroots : finiteExpPoly W =
      C (finiteExpPoly W).leadingCoeff * ∏ w : W, (X - C w.1) := by
    have hlc : (finiteExpPoly W).leadingCoeff =
        (∏' w : {w : RatFunc.InftyComplex F // w ∈ W ∧ w ≠ 0}, (-w.1)⁻¹) := by
      rw [finiteExpPoly_def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        (Submodule.monic_subspacePolynomial W).leadingCoeff, mul_one]
    rw [hlc, finiteExpPoly_def, Submodule.subspacePolynomial_eq_prod]
  have hder_eval : (Polynomial.derivative (finiteExpPoly W)).eval z =
      (finiteExpPoly W).leadingCoeff *
        ∑ w : W, ∏ v ∈ Finset.univ.erase w, (z - v.1) := by
    conv_lhs => rw [hroots]
    rw [derivative_C_mul, derivative_prod_finset, eval_mul, eval_C]
    congr 1
    have heval_sum : ∀ (s : Finset W) (f : W → (RatFunc.InftyComplex F)[X]),
        (∑ w ∈ s, f w).eval z = ∑ w ∈ s, (f w).eval z := fun s f ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, eval_add, ih]
    rw [heval_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [eval_mul, derivative_sub, derivative_X, derivative_C,
      sub_zero, eval_one, mul_one, eval_prod]
    exact Finset.prod_congr rfl fun v _ ↦ by simp
  rw [hderiv, eval_one] at hder_eval
  have hzw : ∀ w : W, z - w.1 ≠ 0 := fun w h0 ↦ hz (sub_eq_zero.mp h0 ▸ w.2)
  have heval_prod : (finiteExpPoly W).eval z =
      (finiteExpPoly W).leadingCoeff * ∏ w : W, (z - w.1) := by
    conv_lhs => rw [hroots]
    rw [eval_mul, eval_C, eval_prod]
    congr 1; exact Finset.prod_congr rfl fun w _ ↦ by simp
  apply eq_inv_of_mul_eq_one_left
  calc (∑ w : W, (z - w.1)⁻¹ ^ 1) * (finiteExpPoly W).eval z
      = (finiteExpPoly W).leadingCoeff *
          ∑ w : W, (z - w.1)⁻¹ * ∏ v : W, (z - v.1) := by
        rw [heval_prod, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ by simp only [pow_one]; ring
    _ = (finiteExpPoly W).leadingCoeff *
          ∑ w : W, ∏ v ∈ Finset.univ.erase w, (z - v.1) := by
        congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w), inv_mul_cancel_left₀ (hzw w)]
    _ = 1 := hder_eval.symm

/-- Partial-fraction identity for the lattice exponential: for any discrete $F$-subspace
$\Lambda$ and $z \notin \Lambda$, $s_1^\Lambda(z) = (e^\Lambda(z))^{-1}$. -/
theorem IsDiscreteSubspace.recipPowerSum_one_eq_inv_latticeExp
    {Λ : Submodule F (RatFunc.InftyComplex F)} (hΛ : IsDiscreteSubspace Λ)
    {z : RatFunc.InftyComplex F} (hz : z ∉ Λ) :
    recipPowerSum Λ 1 z = (latticeExp Λ z)⁻¹ := by
  have hez_ne : latticeExp Λ z ≠ 0 := (hΛ.latticeExp_eq_zero_iff z).not.mpr hz
  have hlim_rhs : Tendsto (fun R : ℝ ↦ (latticeExp (discreteBallSubmodule Λ R) z)⁻¹)
      atTop (𝓝 (latticeExp Λ z)⁻¹) :=
    (continuousAt_inv₀ hez_ne).tendsto.comp (hΛ.tendsto_latticeExp_discreteBall z)
  have hlim_lhs := hΛ.tendsto_recipPowerSum_discreteBall Nat.one_pos z
  have heq : ∀ R : ℝ,
      recipPowerSum (discreteBallSubmodule Λ R) 1 z =
        (latticeExp (discreteBallSubmodule Λ R) z)⁻¹ := fun R ↦ by
    let _ := finite_discreteBallSubmodule hΛ R
    exact recipPowerSum_one_eq_inv_latticeExp_of_finite _ fun hmem ↦
      hz (discreteBallSubmodule_le Λ R hmem)
  exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun R ↦ (heq R).symm)

end EisensteinAndRecip

/-! ### 2. Formal Logarithm Series and Triangular Reciprocity -/

section LogSeries

variable {F : Type*} [Field F] [Finite F]

/-- The $k$-th logarithm coefficient $\beta_k(\Lambda) = -E_{q^k - 1}(\Lambda)$ ($\beta_0 = 1$). -/
def logCoeff (Λ : Submodule F (RatFunc.InftyComplex F)) (k : ℕ) : RatFunc.InftyComplex F :=
  -eisensteinSum Λ (Nat.card F ^ k - 1)

/-- Definitional unfolding of `DrinfeldModular.logCoeff`. -/
theorem logCoeff_def (Λ : Submodule F (RatFunc.InftyComplex F)) (k : ℕ) :
    logCoeff Λ k = -eisensteinSum Λ (Nat.card F ^ k - 1) := rfl

@[simp, grind =]
theorem logCoeff_zero (Λ : Submodule F (RatFunc.InftyComplex F)) : logCoeff Λ 0 = 1 := by
  simp [logCoeff]

/-- The formal logarithm power series
$\log^\Lambda(X) = \sum_{k \ge 0} \beta_k(\Lambda) X^{q^k}$. -/
def logSeries (Λ : Submodule F (RatFunc.InftyComplex F)) : (RatFunc.InftyComplex F)⟦X⟧ := by
  classical
  exact PowerSeries.mk fun n ↦
    if ∃ k, n = Nat.card F ^ k then logCoeff Λ (Nat.log (Nat.card F) n) else 0

/-- Coefficient formula for `logSeries Λ` at powers of $q$. -/
@[simp, grind =]
theorem coeff_logSeries_q_pow (Λ : Submodule F (RatFunc.InftyComplex F)) (k : ℕ) :
    PowerSeries.coeff (Nat.card F ^ k) (logSeries Λ) = logCoeff Λ k := by
  classical
  rw [logSeries, PowerSeries.coeff_mk]
  have h1 : 1 < Nat.card F := Finite.one_lt_card
  simp [Nat.log_pow h1]

/-- All non-$q$-power coefficients of `logSeries Λ` vanish. -/
theorem coeff_logSeries_eq_zero_of_forall_ne (Λ : Submodule F (RatFunc.InftyComplex F))
    {n : ℕ} (hn : ∀ k, n ≠ Nat.card F ^ k) :
    PowerSeries.coeff n (logSeries Λ) = 0 := by
  classical
  rw [logSeries, PowerSeries.coeff_mk]
  simp only [not_exists.mpr hn, ↓reduceIte]

@[simp, grind =]
theorem constantCoeff_logSeries (Λ : Submodule F (RatFunc.InftyComplex F)) :
    PowerSeries.constantCoeff (logSeries Λ) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  exact coeff_logSeries_eq_zero_of_forall_ne Λ fun k ↦
    (Nat.pow_pos (zero_lt_one.trans Finite.one_lt_card)).ne

@[simp, grind =]
theorem coeff_one_logSeries (Λ : Submodule F (RatFunc.InftyComplex F)) :
    PowerSeries.coeff 1 (logSeries Λ) = 1 := by
  simpa using coeff_logSeries_q_pow Λ 0

/-- Frobenius additivity on `InftyComplex F` for $q = |F|$-th powers. -/
private lemma add_pow_natCard (x y : RatFunc.InftyComplex F) :
    (x + y) ^ Nat.card F = x ^ Nat.card F + y ^ Nat.card F := by
  let _ : Fintype F := Fintype.ofFinite F
  let p := ringChar F
  have hp_prime : Nat.Prime p := CharP.char_is_prime F p
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have : CharP (RatFunc.InftyComplex F) p :=
    charP_of_injective_algebraMap (algebraMap F (RatFunc.InftyComplex F)).injective p
  obtain ⟨m, _, hm⟩ := FiniteField.card F p
  have hq : Nat.card F = p ^ (m : ℕ) := by rw [Nat.card_eq_fintype_card]; exact hm
  rw [hq]
  exact add_pow_char_pow (R := RatFunc.InftyComplex F) x y p (m : ℕ)

/-- Frobenius additivity on `InftyComplex F` for $q^i$-th powers. -/
private lemma add_pow_natCard_pow (i : ℕ) (x y : RatFunc.InftyComplex F) :
    (x + y) ^ (Nat.card F ^ i) = x ^ (Nat.card F ^ i) + y ^ (Nat.card F ^ i) := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, pow_mul, ih, add_pow_natCard, ← pow_mul, ← pow_mul]

/-- Frobenius additivity on `InftyComplex F` for finite sums. -/
private lemma sum_pow_natCard_pow {ι : Type*} (s : Finset ι) (f : ι → RatFunc.InftyComplex F)
    (i : ℕ) :
    (∑ a ∈ s, f a) ^ (Nat.card F ^ i) = ∑ a ∈ s, (f a) ^ (Nat.card F ^ i) := by
  classical
  have h0 : 0 < Nat.card F ^ i := Nat.pow_pos (zero_lt_one.trans Finite.one_lt_card)
  induction s using Finset.induction_on with
  | empty => simp [zero_pow h0.ne']
  | insert a s ha ih => rw [Finset.sum_insert ha, add_pow_natCard_pow, ih, Finset.sum_insert ha]

/-- Frobenius additivity on `InftyComplex F` for `PowerSeries` $q^i$-th powers. -/
private lemma powerSeries_pow_natCard_pow (f : (RatFunc.InftyComplex F)⟦X⟧) (i : ℕ) :
    ∀ n, PowerSeries.coeff n (f ^ (Nat.card F ^ i)) =
      if Nat.card F ^ i ∣ n then (PowerSeries.coeff (n / Nat.card F ^ i) f) ^ (Nat.card F ^ i)
      else 0 := by
  let _ : Fintype F := Fintype.ofFinite F
  let p := ringChar F
  have hp_prime : Nat.Prime p := CharP.char_is_prime F p
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have : CharP (RatFunc.InftyComplex F) p :=
    charP_of_injective_algebraMap (algebraMap F (RatFunc.InftyComplex F)).injective p
  have : CharP ((RatFunc.InftyComplex F)⟦X⟧) p :=
    charP_of_injective_algebraMap (PowerSeries.C (R := RatFunc.InftyComplex F)).injective p
  obtain ⟨m, _, hm⟩ := FiniteField.card F p
  have hq : Nat.card F = p ^ (m : ℕ) := by rw [Nat.card_eq_fintype_card]; exact hm
  have hqi : Nat.card F ^ i = p ^ ((m : ℕ) * i) := by rw [hq, ← pow_mul]
  suffices h : ∀ k n, PowerSeries.coeff n (f ^ (p ^ k)) =
      if p ^ k ∣ n then (PowerSeries.coeff (n / p ^ k) f) ^ (p ^ k) else 0 by
    intro n; rw [hqi]; exact h ((m : ℕ) * i) n
  intro k
  induction k with
  | zero => intro n; simp
  | succ k ih =>
    intro n
    have hp0 : 0 < p := hp_prime.pos
    have hstep : ∀ g : (RatFunc.InftyComplex F)⟦X⟧, ∀ r,
        PowerSeries.coeff r (g ^ p) = if p ∣ r then (PowerSeries.coeff (r / p) g) ^ p else 0 := by
      intro g r
      let P : (RatFunc.InftyComplex F)[X] := g.trunc (r + 1)
      have hagree : PowerSeries.coeff r (g ^ p) = (P ^ p).coeff r := by
        have hdiff : g - (P : (RatFunc.InftyComplex F)⟦X⟧) =
            PowerSeries.X ^ (r + 1) *
              (PowerSeries.mk fun j ↦ PowerSeries.coeff (j + (r + 1)) g) := by
          ext j
          rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, PowerSeries.coeff_X_pow_mul']
          by_cases hj : j < r + 1
          · simp [hj, show ¬ (r + 1 ≤ j) by omega]
          · simp only [hj, ↓reduceIte, sub_zero, show r + 1 ≤ j by omega, PowerSeries.coeff_mk]
            exact congrArg (fun n ↦ PowerSeries.coeff n g) (Nat.sub_add_cancel (not_lt.mp hj)).symm
        have hpow : g ^ p = (P : (RatFunc.InftyComplex F)⟦X⟧) ^ p +
            (g - (P : (RatFunc.InftyComplex F)⟦X⟧)) ^ p := by
          have := add_pow_char (R := (RatFunc.InftyComplex F)⟦X⟧)
            (P : (RatFunc.InftyComplex F)⟦X⟧) (g - (P : (RatFunc.InftyComplex F)⟦X⟧)) p
          simpa [add_sub_cancel] using this
        rw [hpow, map_add, hdiff, mul_pow, ← pow_mul, PowerSeries.coeff_X_pow_mul']
        have hlt : ¬ ((r + 1) * p ≤ r) := by nlinarith [hp_prime.two_le]
        simp [hlt, ← Polynomial.coe_pow]
      rw [hagree]
      have hpoly : ∀ Q : (RatFunc.InftyComplex F)[X], ∀ j,
          (Q ^ p).coeff j = if p ∣ j then (Q.coeff (j / p)) ^ p else 0 := by
        intro Q
        induction Q using Polynomial.induction_on' with
        | add a b ha hb =>
          intro j
          rw [add_pow_char, Polynomial.coeff_add, ha, hb]
          split_ifs <;> simp [add_pow_char]
        | monomial d c =>
          intro j
          rw [Polynomial.monomial_pow, Polynomial.coeff_monomial_apply]
          by_cases hdiv : p ∣ j
          · obtain ⟨s, rfl⟩ := hdiv
            simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left s hp0,
              Polynomial.coeff_monomial_apply]
            by_cases hds : d = s
            · subst hds; simp [mul_comm]
            · have hne : d * p ≠ p * s :=
                fun h ↦ hds (Nat.eq_of_mul_eq_mul_left hp0 (by linarith))
              simp [hds, hne, zero_pow hp0.ne']
          · simp only [hdiv, ↓reduceIte]
            split_ifs with hdp
            · exfalso; exact hdiv ⟨d, by linarith⟩
            · rfl
      rw [hpoly P r]
      split_ifs with hdiv
      · have hlt : r / p < r + 1 := Nat.lt_succ_of_le (Nat.div_le_self r p)
        simp [P, PowerSeries.coeff_trunc, hlt]
      · rfl
    rw [pow_succ, pow_mul, hstep (f ^ (p ^ k)) n]
    by_cases hdiv1 : p ∣ n
    · simp only [hdiv1, ↓reduceIte, ih (n / p)]
      by_cases hdivk : p ^ k ∣ n / p
      · have hdiv2 : p ^ k * p ∣ n := by
          obtain ⟨s, hs⟩ := hdivk
          obtain ⟨t, ht⟩ := hdiv1
          rw [ht, Nat.mul_div_cancel_left t hp0] at hs
          exact ⟨s, by rw [ht, hs]; ring⟩
        simp only [hdivk, hdiv2, ↓reduceIte, ← pow_mul, Nat.div_div_eq_div_mul,
          mul_comm p (p ^ k)]
      · have hndiv2 : ¬ (p ^ k * p ∣ n) := by
          intro ⟨s, hs⟩; apply hdivk
          exact ⟨s, by rw [hs, mul_assoc, mul_comm p s, ← mul_assoc,
            Nat.mul_div_cancel _ hp0]⟩
        simp [hdivk, hndiv2, zero_pow hp0.ne']
    · have hndiv2 : ¬ (p ^ k * p ∣ n) := fun ⟨s, hs⟩ ↦
        hdiv1 ⟨p ^ k * s, by rw [hs]; ring⟩
      simp [hdiv1, hndiv2]

/-- For a finite $F$-subspace $W$, expanding $\sum_{w \in W \setminus \{0\}} e^W(w) / w^{q^k} = 0$
gives $\sum_{i=0}^k \alpha_i(W) \beta_{k-i}(W)^{q^i} = 0$ for all $k \ge 1$. -/
private lemma sum_expCoeff_mul_logCoeff_pow_of_finite
    (W : Submodule F (RatFunc.InftyComplex F)) [Module.Finite F W] {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.range (k + 1), expCoeff W i * (logCoeff W (k - i)) ^ (Nat.card F ^ i) = 0 := by
  classical
  have _ : Finite W := Module.finite_of_finite F
  let _ : Fintype W := Fintype.ofFinite W
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype {x : W // x.1 ≠ 0} := Fintype.ofFinite _
  set q := Nat.card F
  have hq1 : 1 < q := Finite.one_lt_card
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hsum0 : ∑ w : {x : W // x.1 ≠ 0}, (finiteExpPoly W).eval w.1.1 * (w.1.1)⁻¹ ^ (q ^ k) = 0 :=
    Finset.sum_eq_zero fun w _ ↦ by
      rw [eval_finiteExpPoly,
        ((isDiscreteSubspace_of_finite W).latticeExp_eq_zero_iff w.1.1).mpr w.1.2, zero_mul]
  set m := Module.finrank F W
  have heval_exp : ∀ z : RatFunc.InftyComplex F,
      (finiteExpPoly W).eval z = ∑ i ∈ Finset.range (m + 1), expCoeff W i * z ^ (q ^ i) := by
    intro z
    rw [Polynomial.eval_eq_sum_range' (n := q ^ m + 1)
      (by rw [natDegree_finiteExpPoly]; exact Nat.lt_succ_self _)]
    have hcoeff : ∀ n, (finiteExpPoly W).coeff n = PowerSeries.coeff n (expSeries W) := fun n ↦ by
      rw [expSeries_eq_finiteExpPoly W, Polynomial.coeff_coe]
    calc ∑ n ∈ Finset.range (q ^ m + 1), (finiteExpPoly W).coeff n * z ^ n
        = ∑ n ∈ (Finset.range (m + 1)).image (fun i ↦ q ^ i),
            (finiteExpPoly W).coeff n * z ^ n := by
          symm
          refine Finset.sum_subset (fun n hn ↦ ?_) (fun n hn hnot ↦ ?_)
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.pow_le_pow_right hq0
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
          · rw [hcoeff, coeff_expSeries_eq_zero_of_forall_ne W, zero_mul]
            intro i hi
            apply hnot
            have hle : q ^ i ≤ q ^ m := by
              have hlt := Finset.mem_range.mp hn
              rw [show q = Nat.card F from rfl] at hlt ⊢
              omega
            have him : i ≤ m := (Nat.pow_le_pow_iff_right hq1).mp hle
            exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le him), hi.symm⟩
      _ = ∑ i ∈ Finset.range (m + 1), expCoeff W i * z ^ (q ^ i) := by
          rw [Finset.sum_image (fun a _ b _ h ↦ Nat.pow_right_injective hq1 h)]
          refine Finset.sum_congr rfl fun i _ ↦ by rw [hcoeff, expCoeff_def]
  by_cases hm0 : m = 0
  · have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp hm0
    have hβ : ∀ j, 1 ≤ j → logCoeff W j = 0 := fun j hj ↦ by
      have hpos : 0 < q ^ j - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ hq1 (by omega))
      rw [logCoeff_def, eisensteinSum_of_pos _ hpos]
      have : IsEmpty {x : W // x.1 ≠ 0} :=
        ⟨fun x ↦ x.2 (by have h : x.1.1 ∈ (⊥ : Submodule F _) := hWbot ▸ x.1.2; exact h)⟩
      simp
    rw [Finset.sum_range_succ']
    have hrest : ∑ i ∈ Finset.range k,
        expCoeff W (i + 1) * logCoeff W (k - (i + 1)) ^ q ^ (i + 1) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [expCoeff_eq_zero_of_finrank_lt W (by omega), zero_mul]
    rw [hrest, zero_add, Nat.sub_zero, hβ k hk, pow_zero, pow_one, mul_zero]
  · have hpow_vanish : ∀ r : ℕ, 1 ≤ r → r < m →
        ∑ w : {x : W // x.1 ≠ 0}, (w.1.1 : RatFunc.InftyComplex F) ^ (q ^ r - 1) = 0 := by
      intro r hr1 hrm
      have hpos : 0 < q ^ r - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ hq1 (by omega))
      have hall : ∑ w : {x : W // x.1 ≠ 0}, (w.1.1 : RatFunc.InftyComplex F) ^ (q ^ r - 1) =
          ∑ w : W, (w.1 : RatFunc.InftyComplex F) ^ (q ^ r - 1) := by
        symm
        calc ∑ w : W, (w.1 : RatFunc.InftyComplex F) ^ (q ^ r - 1)
            = ∑ w ∈ Finset.univ.filter (fun w : W ↦ w.1 ≠ 0),
                (w.1 : RatFunc.InftyComplex F) ^ (q ^ r - 1) := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) fun w _ hw ↦ ?_
              have hw0 : w.1 = 0 := by simpa using hw
              rw [hw0, zero_pow hpos.ne']
          _ = ∑ w : {x : W // x.1 ≠ 0}, (w.1.1 : RatFunc.InftyComplex F) ^ (q ^ r - 1) :=
              Finset.sum_subtype (Finset.univ.filter (fun w : W ↦ w.1 ≠ 0))
                (p := fun w : W ↦ w.1 ≠ 0) (fun _ ↦ by simp)
                (fun w : W ↦ (w.1 : RatFunc.InftyComplex F) ^ (q ^ r - 1))
      rw [hall]
      let b := Module.finBasis F W
      have heq_pi : ∑ w : W, (w.1 : RatFunc.InftyComplex F) ^ (q ^ r - 1) =
          ∑ c : Fin m → F, (∑ j : Fin m, algebraMap F (RatFunc.InftyComplex F) (c j) *
            (b j : RatFunc.InftyComplex F)) ^ (q ^ r - 1) := by
        rw [← b.equivFun.symm.sum_comp]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        congr 1
        have hrepr := b.equivFun_symm_apply c
        change ((b.equivFun.symm c : W) : RatFunc.InftyComplex F) = _
        rw [hrepr, Submodule.coe_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [Algebra.smul_def]
      rw [heq_pi]
      have hgeom : q ^ r - 1 = ∑ t ∈ Finset.range r, (q - 1) * q ^ t := by
        have h1 : (q - 1) * ∑ t ∈ Finset.range r, q ^ t = q ^ r - 1 := by
          zify [hq0, hq1.le, Nat.one_le_pow r q hq0]
          have := geom_sum_mul (q : ℤ) r
          linarith
        rw [← Finset.mul_sum, h1]
      have hprod_id : ∀ c : Fin m → F,
          (∑ j : Fin m, algebraMap F (RatFunc.InftyComplex F) (c j) *
              (b j : RatFunc.InftyComplex F)) ^ (q ^ r - 1) =
            ∏ t ∈ Finset.range r,
              (∑ j : Fin m, algebraMap F (RatFunc.InftyComplex F) (c j) *
                (b j : RatFunc.InftyComplex F) ^ (q ^ t)) ^ (q - 1) := by
        intro c
        rw [hgeom, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        rw [mul_comm (q - 1) (q ^ t), pow_mul, sum_pow_natCard_pow]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_pow, ← map_pow]
        have hcf : (c j) ^ (q ^ t) = c j := by
          clear * - hq0
          induction t with
          | zero => simp
          | succ t ih =>
            rw [pow_succ, pow_mul, ih]
            change (c j) ^ (Nat.card F) = c j
            rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card (c j)
        rw [hcf]
      simp_rw [hprod_id]
      have hfactor : ∀ c : Fin m → F,
          ∏ t ∈ Finset.range r,
              (∑ j : Fin m, algebraMap F (RatFunc.InftyComplex F) (c j) *
                (b j : RatFunc.InftyComplex F) ^ (q ^ t)) ^ (q - 1) =
            ∏ u : Fin r × Fin (q - 1),
              ∑ j : Fin m, algebraMap F (RatFunc.InftyComplex F) (c j) *
                (b j : RatFunc.InftyComplex F) ^ (q ^ u.1.1) := by
        intro c
        rw [Fintype.prod_prod_type, Finset.prod_range]
        refine Finset.prod_congr rfl fun t _ ↦ by simp [Finset.prod_const]
      simp_rw [hfactor, Fintype.prod_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun f _ ↦ ?_
      have hsep : ∀ c : Fin m → F,
          (∏ u : Fin r × Fin (q - 1),
              algebraMap F (RatFunc.InftyComplex F) (c (f u)) *
                (b (f u) : RatFunc.InftyComplex F) ^ (q ^ u.1.1)) =
            (∏ u : Fin r × Fin (q - 1), (b (f u) : RatFunc.InftyComplex F) ^ (q ^ u.1.1)) *
              algebraMap F (RatFunc.InftyComplex F) (∏ u : Fin r × Fin (q - 1), c (f u)) := by
        intro c
        rw [Finset.prod_mul_distrib, map_prod, mul_comm]
      simp_rw [hsep, ← Finset.mul_sum, ← map_sum]
      suffices hF0 : (∑ c : Fin m → F, ∏ u : Fin r × Fin (q - 1), c (f u)) = 0 by
        rw [hF0, map_zero, mul_zero]
      let deg : Fin m → ℕ :=
        fun j ↦ (Finset.univ.filter fun u : Fin r × Fin (q - 1) ↦ f u = j).card
      have hprod_deg : ∀ c : Fin m → F,
          ∏ u : Fin r × Fin (q - 1), c (f u) = ∏ j : Fin m, (c j) ^ (deg j) := by
        intro c
        rw [← Finset.prod_fiberwise_of_maps_to (g := f) (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [← Finset.prod_const]
        exact Finset.prod_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]
      simp_rw [hprod_deg]
      rw [← Fintype.prod_sum (fun j (x : F) ↦ x ^ deg j)]
      have hsum_deg : ∑ j : Fin m, deg j = r * (q - 1) := by
        have hcard := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ)
          (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
        simpa [deg, Fintype.card_prod, Fintype.card_fin] using hcard.symm
      have hex_lt : ∃ j₀ : Fin m, deg j₀ < q - 1 := by
        by_contra hall_ge; push Not at hall_ge
        have hge : m * (q - 1) ≤ ∑ j : Fin m, deg j := by
          calc m * (q - 1) = ∑ _j : Fin m, (q - 1) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            _ ≤ ∑ j : Fin m, deg j := Finset.sum_le_sum fun j _ ↦ hall_ge j
        rw [hsum_deg] at hge
        have hqsub : 0 < q - 1 := Nat.sub_pos_of_lt hq1
        nlinarith
      obtain ⟨j₀, hj₀⟩ := hex_lt
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      by_cases hd0 : deg j₀ = 0
      · simp only [hd0, pow_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        exact FiniteField.cast_card_eq_zero F
      · obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Fˣ)
        have hord : orderOf u = q - 1 := by
          rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card,
            Fintype.card_units, show q = Fintype.card F from Nat.card_eq_fintype_card]
        have hu_pow : (u : F) ^ (deg j₀) ≠ 1 := fun h1 ↦ by
          have hdvd : q - 1 ∣ deg j₀ :=
            hord ▸ orderOf_dvd_of_pow_eq_one (Units.ext (by simpa using h1))
          have := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hdvd
          omega
        have hmul_sum : (u : F) ^ (deg j₀) * ∑ x : F, x ^ (deg j₀) = ∑ x : F, x ^ (deg j₀) := by
          rw [Finset.mul_sum]
          have hbij : ∑ x : F, ((u : F) * x) ^ (deg j₀) = ∑ x : F, x ^ (deg j₀) :=
            Fintype.sum_equiv (Equiv.mulLeft₀ (u : F) u.ne_zero) _ _ fun _ ↦ rfl
          simpa [mul_pow] using hbij
        have hsub : ((u : F) ^ (deg j₀) - 1) * ∑ x : F, x ^ (deg j₀) = 0 := by
          linear_combination hmul_sum
        exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hu_pow)
    simp_rw [heval_exp, Finset.sum_mul] at hsum0
    rw [Finset.sum_comm] at hsum0
    have hneg_pow : ∀ i : ℕ, ((-1 : RatFunc.InftyComplex F) ^ (q ^ i)) = -1 := by
      intro i
      let p := ringChar F
      have hp_prime : Nat.Prime p := CharP.char_is_prime F p
      have : CharP (RatFunc.InftyComplex F) p :=
        charP_of_injective_algebraMap (algebraMap F (RatFunc.InftyComplex F)).injective p
      rcases eq_or_ne p 2 with hp2 | hpne2
      · have h2 : ((2 : ℕ) : RatFunc.InftyComplex F) = 0 := by
          rw [← hp2]; exact CharP.cast_eq_zero _ _
        have h11 : (1 : RatFunc.InftyComplex F) + 1 = 0 := by
          simpa only [Nat.cast_ofNat, one_add_one_eq_two] using h2
        have hm1 : (-1 : RatFunc.InftyComplex F) = 1 := by linear_combination -h11
        rw [hm1, one_pow]
      · obtain ⟨d, _, hd⟩ := FiniteField.card F p
        have hodd_p : Odd p := hp_prime.odd_of_ne_two hpne2
        have hodd_q : Odd q := by
          rw [show q = Fintype.card F from Nat.card_eq_fintype_card, hd]
          exact hodd_p.pow
        exact hodd_q.pow.neg_one_pow
    have hterm : ∀ i ∈ Finset.range (max m k + 1),
        (∑ w : {x : W // x.1 ≠ 0}, expCoeff W i * w.1.1 ^ (q ^ i) * (w.1.1)⁻¹ ^ (q ^ k)) =
          if i ≤ k then -(expCoeff W i * (logCoeff W (k - i)) ^ (q ^ i)) else 0 := by
      intro i _
      simp_rw [mul_assoc, ← Finset.mul_sum]
      by_cases hik : i ≤ k
      · simp only [hik, ↓reduceIte]
        rcases eq_or_lt_of_le hik with rfl | hlt
        · simp only [Nat.sub_self, logCoeff_zero, one_pow, mul_one]
          have h1 : ∀ w : {x : W // x.1 ≠ 0},
              (w.1.1 : RatFunc.InftyComplex F) ^ (q ^ i) * (w.1.1)⁻¹ ^ (q ^ i) = 1 := fun w ↦ by
            rw [← mul_pow, mul_inv_cancel₀ w.2, one_pow]
          simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
          have hcard : Fintype.card {x : W // x.1 ≠ 0} = q ^ m - 1 := by
            have hcW : Fintype.card W = q ^ m := by
              rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F)]
            have hfilt := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset W))
              (p := fun x : W ↦ x.1 = 0)
            have h1' : (Finset.univ.filter fun x : W ↦ x.1 = 0).card = 1 := by
              rw [Finset.card_eq_one]
              refine ⟨0, ?_⟩
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                Subtype.ext_iff, ZeroMemClass.coe_zero]
            have h2' : (Finset.univ.filter fun x : W ↦ ¬ x.1 = 0).card =
                Fintype.card {x : W // x.1 ≠ 0} := by
              rw [← Fintype.card_subtype]
            rw [h1', h2', Finset.card_univ] at hfilt
            omega
          rw [hcard, Nat.cast_sub (Nat.one_le_pow m q hq0), Nat.cast_pow, Nat.cast_one]
          have hqzero : (q : RatFunc.InftyComplex F) = 0 := by
            have hF : (q : F) = 0 := by
              rw [show q = Fintype.card F from Nat.card_eq_fintype_card]
              exact FiniteField.cast_card_eq_zero F
            simpa using congrArg (algebraMap F (RatFunc.InftyComplex F)) hF
          rw [hqzero, zero_pow hm0, zero_sub, mul_neg, mul_one]
        · have hsub_pos : 0 < q ^ (k - i) - 1 :=
            Nat.sub_pos_of_lt (one_lt_pow₀ hq1 (by omega))
          have hpow_eq : ∀ w : {x : W // x.1 ≠ 0},
              (w.1.1 : RatFunc.InftyComplex F) ^ (q ^ i) * (w.1.1)⁻¹ ^ (q ^ k) =
                ((w.1.1)⁻¹ ^ (q ^ (k - i) - 1)) ^ (q ^ i) := fun w ↦ by
            rw [← pow_mul]
            have hexp : (q ^ (k - i) - 1) * q ^ i + q ^ i = q ^ k := by
              have h1 : 1 ≤ q ^ (k - i) := Nat.one_le_pow _ _ hq0
              zify [h1]
              have hadd : q ^ (k - i) * q ^ i = q ^ k := by
                rw [← pow_add, Nat.sub_add_cancel hlt.le]
              linarith
            have hinv : (w.1.1 : RatFunc.InftyComplex F) ^ (q ^ i) * (w.1.1)⁻¹ ^ (q ^ i) = 1 := by
              rw [← mul_pow, mul_inv_cancel₀ w.2, one_pow]
            calc (w.1.1 : RatFunc.InftyComplex F) ^ (q ^ i) * (w.1.1)⁻¹ ^ (q ^ k)
                = (w.1.1 : RatFunc.InftyComplex F) ^ (q ^ i) *
                    ((w.1.1)⁻¹ ^ ((q ^ (k - i) - 1) * q ^ i) * (w.1.1)⁻¹ ^ (q ^ i)) := by
                  rw [← pow_add, hexp]
              _ = ((w.1.1 : RatFunc.InftyComplex F) ^ (q ^ i) * (w.1.1)⁻¹ ^ (q ^ i)) *
                    (w.1.1)⁻¹ ^ ((q ^ (k - i) - 1) * q ^ i) := by ring
              _ = (w.1.1)⁻¹ ^ ((q ^ (k - i) - 1) * q ^ i) := by rw [hinv, one_mul]
          simp_rw [hpow_eq]
          rw [← sum_pow_natCard_pow]
          have hE : ∑ w : {x : W // x.1 ≠ 0},
                (w.1.1 : RatFunc.InftyComplex F)⁻¹ ^ (q ^ (k - i) - 1) =
              -logCoeff W (k - i) := by
            rw [logCoeff_def, neg_neg, eisensteinSum_of_pos _ hsub_pos, tsum_fintype]
          rw [hE, show -logCoeff W (k - i) = (-1) * logCoeff W (k - i) by ring, mul_pow,
            hneg_pow i]
          ring
      · simp only [hik, ↓reduceIte]
        by_cases him : i ≤ m
        · have hpow_eq : ∀ w : {x : W // x.1 ≠ 0},
              (w.1.1 : RatFunc.InftyComplex F) ^ (q ^ i) * (w.1.1)⁻¹ ^ (q ^ k) =
                ((w.1.1 : RatFunc.InftyComplex F) ^ (q ^ (i - k) - 1)) ^ (q ^ k) := fun w ↦ by
            rw [← pow_mul]
            have hexp : (q ^ (i - k) - 1) * q ^ k + q ^ k = q ^ i := by
              have h1 : 1 ≤ q ^ (i - k) := Nat.one_le_pow _ _ hq0
              zify [h1]
              have hadd : q ^ (i - k) * q ^ k = q ^ i := by
                rw [← pow_add, Nat.sub_add_cancel (not_le.mp hik).le]
              linarith
            have hinv : (w.1.1 : RatFunc.InftyComplex F) ^ (q ^ k) * (w.1.1)⁻¹ ^ (q ^ k) = 1 := by
              rw [← mul_pow, mul_inv_cancel₀ w.2, one_pow]
            calc (w.1.1 : RatFunc.InftyComplex F) ^ (q ^ i) * (w.1.1)⁻¹ ^ (q ^ k)
                = ((w.1.1 : RatFunc.InftyComplex F) ^ ((q ^ (i - k) - 1) * q ^ k) *
                    (w.1.1) ^ (q ^ k)) * (w.1.1)⁻¹ ^ (q ^ k) := by rw [← pow_add, hexp]
              _ = (w.1.1) ^ ((q ^ (i - k) - 1) * q ^ k) *
                    ((w.1.1) ^ (q ^ k) * (w.1.1)⁻¹ ^ (q ^ k)) := by ring
              _ = (w.1.1) ^ ((q ^ (i - k) - 1) * q ^ k) := by rw [hinv, mul_one]
          simp_rw [hpow_eq]
          rw [← sum_pow_natCard_pow, hpow_vanish (i - k) (by omega) (by omega),
            zero_pow (Nat.pow_pos hq0).ne', mul_zero]
        · rw [expCoeff_eq_zero_of_finrank_lt W (not_le.mp him), zero_mul]
    have hsum_ext : ∑ i ∈ Finset.range (max m k + 1),
        ∑ w : {x : W // x.1 ≠ 0}, expCoeff W i * w.1.1 ^ (q ^ i) * (w.1.1)⁻¹ ^ (q ^ k) = 0 := by
      trans (∑ i ∈ Finset.range (m + 1),
        ∑ w : {x : W // x.1 ≠ 0}, expCoeff W i * w.1.1 ^ (q ^ i) * (w.1.1)⁻¹ ^ (q ^ k))
      · symm
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left m k)))
          fun i _ hnot ↦ ?_
        have hgt : m < i := by have := Finset.mem_range.not.mp hnot; omega
        exact Finset.sum_eq_zero fun w _ ↦ by
          rw [expCoeff_eq_zero_of_finrank_lt W hgt, zero_mul, zero_mul]
      · exact hsum0
    rw [Finset.sum_congr rfl hterm] at hsum_ext
    have hclean :
        -(∑ i ∈ Finset.range (k + 1), expCoeff W i * (logCoeff W (k - i)) ^ (q ^ i)) = 0 := by
      rw [← hsum_ext, ← Finset.sum_neg_distrib, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i; simp only [Finset.mem_range, Finset.mem_filter]; omega
    exact neg_eq_zero.mp hclean

/-- Ball truncation convergence for `logCoeff`: $\beta_k(\Lambda_R) \to \beta_k(\Lambda)$ as
$R \to \infty$. -/
theorem IsDiscreteSubspace.tendsto_logCoeff_discreteBall
    {Λ : Submodule F (RatFunc.InftyComplex F)} (hΛ : IsDiscreteSubspace Λ) (k : ℕ) :
    Tendsto (fun R : ℝ ↦ logCoeff (discreteBallSubmodule Λ R) k) atTop (𝓝 (logCoeff Λ k)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hpos : 0 < Nat.card F ^ k - 1 :=
      Nat.sub_pos_of_lt (one_lt_pow₀ Finite.one_lt_card hk)
    simpa [logCoeff_def] using (hΛ.tendsto_eisensteinSum_discreteBall hpos).neg

/-- First exponential–logarithm reciprocity identity: for every discrete $F$-subspace $\Lambda$
and $k \ge 1$, $\sum_{i=0}^k \alpha_i(\Lambda) \beta_{k-i}(\Lambda)^{q^i} = 0$. -/
theorem IsDiscreteSubspace.sum_expCoeff_mul_logCoeff_pow
    {Λ : Submodule F (RatFunc.InftyComplex F)} (hΛ : IsDiscreteSubspace Λ) {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.range (k + 1), expCoeff Λ i * (logCoeff Λ (k - i)) ^ (Nat.card F ^ i) = 0 := by
  have hlim : Tendsto
      (fun R : ℝ ↦ ∑ i ∈ Finset.range (k + 1),
        expCoeff (discreteBallSubmodule Λ R) i *
          (logCoeff (discreteBallSubmodule Λ R) (k - i)) ^ (Nat.card F ^ i))
      atTop (𝓝 (∑ i ∈ Finset.range (k + 1),
        expCoeff Λ i * (logCoeff Λ (k - i)) ^ (Nat.card F ^ i))) := by
    refine tendsto_finsetSum _ fun i _ ↦ ?_
    have ha : Tendsto (fun R : ℝ ↦ expCoeff (discreteBallSubmodule Λ R) i)
        atTop (𝓝 (expCoeff Λ i)) := by
      have h1 := hΛ.tendsto_coeff_expSeries (Nat.card F ^ i)
      refine h1.congr fun R ↦ ?_
      let _ := finite_discreteBallSubmodule hΛ R
      rw [expCoeff_def, expSeries_eq_finiteExpPoly, Polynomial.coeff_coe]; rfl
    exact ha.mul ((hΛ.tendsto_logCoeff_discreteBall (k - i)).pow _)
  have hzero : ∀ R : ℝ,
      ∑ i ∈ Finset.range (k + 1),
        expCoeff (discreteBallSubmodule Λ R) i *
          (logCoeff (discreteBallSubmodule Λ R) (k - i)) ^ (Nat.card F ^ i) = 0 := fun R ↦ by
    let _ := finite_discreteBallSubmodule hΛ R
    exact sum_expCoeff_mul_logCoeff_pow_of_finite (discreteBallSubmodule Λ R) hk
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun R ↦ (hzero R).symm)

/-- Support characterization for terms in `PowerSeries.coeff_subst'` of $q$-sparse series. -/
private lemma supp_coeff_subst_q_sparse {f g : (RatFunc.InftyComplex F)⟦X⟧}
    (hf : ∀ n, (∀ i, n ≠ Nat.card F ^ i) → PowerSeries.coeff n f = 0)
    (hg : ∀ n, (∀ j, n ≠ Nat.card F ^ j) → PowerSeries.coeff n g = 0) {n d : ℕ}
    (hd : PowerSeries.coeff d f • PowerSeries.coeff n (g ^ d) ≠ 0) :
    ∃ i, d = Nat.card F ^ i ∧ Nat.card F ^ i ≤ n ∧ ∃ k, n = Nat.card F ^ k := by
  have hq0 : 0 < Nat.card F := zero_lt_one.trans Finite.one_lt_card
  have hfd : PowerSeries.coeff d f ≠ 0 := fun h ↦ hd (by simp [h])
  have hi : ∃ i, d = Nat.card F ^ i := by
    by_contra hno; push Not at hno; exact hfd (hf d hno)
  obtain ⟨i, rfl⟩ := hi
  rw [smul_eq_mul, powerSeries_pow_natCard_pow] at hd
  split_ifs at hd with hdiv
  · have hgd : PowerSeries.coeff (n / Nat.card F ^ i) g ≠ 0 := fun h ↦ by
      rw [h, zero_pow (Nat.pow_pos hq0).ne', mul_zero] at hd; exact hd rfl
    have hj : ∃ j, n / Nat.card F ^ i = Nat.card F ^ j := by
      by_contra hno; push Not at hno; exact hgd (hg _ hno)
    obtain ⟨j, hj⟩ := hj
    have hn_eq : n = Nat.card F ^ (i + j) := by
      rw [pow_add, ← hj, Nat.mul_div_cancel' hdiv]
    exact ⟨i, rfl, by rw [hn_eq]; exact Nat.pow_le_pow_right hq0 (Nat.le_add_right i j),
      ⟨i + j, hn_eq⟩⟩
  · simp at hd

/-- Coefficient of $X^{q^k}$ in the substitution of two $q$-sparse power series. -/
private lemma coeff_subst_q_sparse_q_pow (f g : (RatFunc.InftyComplex F)⟦X⟧)
    (hf : ∀ n, (∀ i, n ≠ Nat.card F ^ i) → PowerSeries.coeff n f = 0)
    (hg : ∀ n, (∀ j, n ≠ Nat.card F ^ j) → PowerSeries.coeff n g = 0) (k : ℕ) :
    PowerSeries.coeff (Nat.card F ^ k) (PowerSeries.subst g f) =
      ∑ i ∈ Finset.range (k + 1),
        PowerSeries.coeff (Nat.card F ^ i) f *
          (PowerSeries.coeff (Nat.card F ^ (k - i)) g) ^ (Nat.card F ^ i) := by
  have hg0 : PowerSeries.constantCoeff g = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    exact hg 0 fun j ↦ (Nat.pow_pos (zero_lt_one.trans Finite.one_lt_card)).ne
  have hdom : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg0
  have hq1 : 1 < Nat.card F := Finite.one_lt_card
  have hq0 : 0 < Nat.card F := zero_lt_one.trans hq1
  rw [PowerSeries.coeff_subst' hdom]
  rw [finsum_eq_sum_of_support_subset _
    (s := (Finset.range (k + 1)).image (fun i ↦ Nat.card F ^ i))]
  · rw [Finset.sum_image (fun a _ b _ h ↦ Nat.pow_right_injective hq1 h)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [smul_eq_mul, powerSeries_pow_natCard_pow]
    have hdiv : Nat.card F ^ i ∣ Nat.card F ^ k := Nat.pow_dvd_pow _ hik
    simp only [hdiv, ↓reduceIte, Nat.pow_div hik hq0]
  · intro d hd
    obtain ⟨i, rfl, hle, _⟩ := supp_coeff_subst_q_sparse hf hg hd
    have hik : i ≤ k := (Nat.pow_le_pow_iff_right hq1).mp hle
    exact Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hik), rfl⟩)

/-- Vanishing of non-$q$-power coefficients in the substitution of two $q$-sparse power series. -/
private lemma coeff_subst_q_sparse_eq_zero (f g : (RatFunc.InftyComplex F)⟦X⟧)
    (hf : ∀ n, (∀ i, n ≠ Nat.card F ^ i) → PowerSeries.coeff n f = 0)
    (hg : ∀ n, (∀ j, n ≠ Nat.card F ^ j) → PowerSeries.coeff n g = 0)
    {n : ℕ} (hn : ∀ k, n ≠ Nat.card F ^ k) :
    PowerSeries.coeff n (PowerSeries.subst g f) = 0 := by
  have hg0 : PowerSeries.constantCoeff g = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    exact hg 0 fun j ↦ (Nat.pow_pos (zero_lt_one.trans Finite.one_lt_card)).ne
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hg0)]
  exact finsum_eq_zero_of_forall_eq_zero fun d ↦ by
    by_contra hd
    obtain ⟨_, _, _, k, hk⟩ := supp_coeff_subst_q_sparse hf hg hd
    exact hn k hk

/-- Formal compositional inverse identity: $e^\Lambda(\log^\Lambda(X)) = X$. -/
theorem IsDiscreteSubspace.expSeries_subst_logSeries
    {Λ : Submodule F (RatFunc.InftyComplex F)} (hΛ : IsDiscreteSubspace Λ) :
    PowerSeries.subst (logSeries Λ) (expSeries Λ) = PowerSeries.X := by
  ext n
  by_cases hpow : ∃ k, n = Nat.card F ^ k
  · obtain ⟨k, rfl⟩ := hpow
    rw [coeff_subst_q_sparse_q_pow (expSeries Λ) (logSeries Λ)
      (fun m hm ↦ coeff_expSeries_eq_zero_of_forall_ne Λ hm)
      (fun m hm ↦ coeff_logSeries_eq_zero_of_forall_ne Λ hm), PowerSeries.coeff_X]
    rcases eq_or_ne k 0 with rfl | hk
    · simp only [pow_zero, ↓reduceIte, zero_add, Finset.range_one, Finset.sum_singleton,
        Nat.sub_zero, pow_one, coeff_logSeries_q_pow, logCoeff_zero, mul_one]
      simpa [expCoeff_def] using expCoeff_zero Λ
    · have hne1 : Nat.card F ^ k ≠ 1 := (one_lt_pow₀ Finite.one_lt_card hk).ne'
      simp only [hne1, ↓reduceIte, coeff_logSeries_q_pow]
      simpa [expCoeff_def] using hΛ.sum_expCoeff_mul_logCoeff_pow (Nat.pos_of_ne_zero hk)
  · push Not at hpow
    rw [coeff_subst_q_sparse_eq_zero (expSeries Λ) (logSeries Λ)
      (fun m hm ↦ coeff_expSeries_eq_zero_of_forall_ne Λ hm)
      (fun m hm ↦ coeff_logSeries_eq_zero_of_forall_ne Λ hm) hpow, PowerSeries.coeff_X]
    have hne1 : n ≠ 1 := by simpa using hpow 0
    simp [hne1]

/-- Formal compositional inverse identity: $\log^\Lambda(e^\Lambda(X)) = X$. -/
theorem IsDiscreteSubspace.logSeries_subst_expSeries
    {Λ : Submodule F (RatFunc.InftyComplex F)} (hΛ : IsDiscreteSubspace Λ) :
    PowerSeries.subst (expSeries Λ) (logSeries Λ) = PowerSeries.X := by
  have h1 : PowerSeries.subst (logSeries Λ) (expSeries Λ) = PowerSeries.X :=
    hΛ.expSeries_subst_logSeries
  have hexp0 : PowerSeries.constantCoeff (expSeries Λ) = 0 := constantCoeff_expSeries Λ
  have hlog0 : PowerSeries.constantCoeff (logSeries Λ) = 0 := constantCoeff_logSeries Λ
  have hexp1 : IsUnit (PowerSeries.coeff 1 (expSeries Λ)) := by
    have : PowerSeries.coeff 1 (expSeries Λ) = 1 := by simpa [expCoeff_def] using expCoeff_zero Λ
    rw [this]; exact isUnit_one
  have hdom_exp : PowerSeries.HasSubst (expSeries Λ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hexp0
  have hdom_log : PowerSeries.HasSubst (logSeries Λ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hlog0
  let g := (expSeries Λ).substInvOfIsUnit hexp1
  have hgl : PowerSeries.subst (expSeries Λ) g = PowerSeries.X :=
    (expSeries Λ).subst_substInvOfIsUnit_left hexp0 hexp1
  have hg_eq : g = logSeries Λ := by
    calc g = PowerSeries.subst PowerSeries.X g := (PowerSeries.X_subst g).symm
      _ = PowerSeries.subst (PowerSeries.subst (logSeries Λ) (expSeries Λ)) g := by rw [h1]
      _ = PowerSeries.subst (logSeries Λ) (PowerSeries.subst (expSeries Λ) g) :=
          (PowerSeries.subst_comp_subst_apply hdom_exp hdom_log g).symm
      _ = PowerSeries.subst (logSeries Λ) PowerSeries.X := by rw [hgl]
      _ = logSeries Λ := PowerSeries.subst_X hdom_log
  rw [← hg_eq]; exact hgl

/-- Second exponential–logarithm reciprocity identity: for every discrete $F$-subspace $\Lambda$
and $k \ge 1$, $\sum_{i=0}^k \beta_i(\Lambda) \alpha_{k-i}(\Lambda)^{q^i} = 0$. -/
theorem IsDiscreteSubspace.sum_logCoeff_mul_expCoeff_pow
    {Λ : Submodule F (RatFunc.InftyComplex F)} (hΛ : IsDiscreteSubspace Λ) {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.range (k + 1), logCoeff Λ i * (expCoeff Λ (k - i)) ^ (Nat.card F ^ i) = 0 := by
  have hcomp := congrArg (PowerSeries.coeff (Nat.card F ^ k)) hΛ.logSeries_subst_expSeries
  rw [coeff_subst_q_sparse_q_pow (logSeries Λ) (expSeries Λ)
    (fun m hm ↦ coeff_logSeries_eq_zero_of_forall_ne Λ hm)
    (fun m hm ↦ coeff_expSeries_eq_zero_of_forall_ne Λ hm), PowerSeries.coeff_X] at hcomp
  have hne1 : Nat.card F ^ k ≠ 1 := (one_lt_pow₀ Finite.one_lt_card (by omega)).ne'
  simp only [hne1, ↓reduceIte, coeff_logSeries_q_pow] at hcomp
  simpa [expCoeff_def] using hcomp

end LogSeries

end DrinfeldModular
