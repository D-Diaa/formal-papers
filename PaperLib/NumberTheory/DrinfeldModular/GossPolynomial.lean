module

public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import PaperLib.FieldTheory.RatFunc.InftyComplex
public import PaperLib.RingTheory.PowerSeries.UltrametricProduct
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Data.Nat.Log

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Topology.Algebra.InfiniteSum.Group
import TauCeti.RingTheory.PowerSeries.SubstInv
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Discrete Subspaces and Lattice Exponential Functions over $C_\infty$

Let $F$ be a finite field of cardinality $q = |F| \ge 2$ and let
$C_\infty = \mathrm{InftyComplex}\,F$ be the complete algebraically closed ultrametric field over
$F((T^{-1}))$. For any discrete $F$-subspace $\Lambda \subseteq C_\infty$ (every closed ball
$\{x \in \Lambda : \|x\| \le R\}$ is finite), this module develops the analytic theory of the
lattice exponential function $e^\Lambda$, its power series expansion, and isogeny factorization
(see `PaperLib.NumberTheory.DrinfeldModular.GossPolynomialProp` for Eisenstein sums, formal
logarithms, reciprocal power sums, and Goss polynomials):

1. **Discrete $F$-subspaces**: `IsDiscreteSubspace Λ` with finite-ball characterization, submodule
   monotonicity, finite-subspace discreteness, nonzero scaling invariance, and cofinite divergence
   of norms.
2. **Lattice exponential function $e^\Lambda$**: `latticeExp Λ z`, unconditional ultrametric
   convergence, zero locus $\ker(e^\Lambda) = \Lambda$, $\Lambda$-periodicity, $F$-linearity,
   scaling $e^{c\Lambda}(cz) = c e^\Lambda(z)$, finite-subspace specialization via
   `Submodule.subspacePolynomial`, formal power series `expSeries Λ` and coefficients `expCoeff Λ k`
   with $q^k$-support sparsity, entire evaluation $\sum_{k \ge 0} \alpha_k z^{q^k} = e^\Lambda(z)$,
   and isogeny factorization $e^{\Lambda_2}(z) = e^{e^{\Lambda_1}(\Lambda_2)}(e^{\Lambda_1}(z))$.

## Main declarations

* `DrinfeldModular.IsDiscreteSubspace`, `DrinfeldModular.isDiscreteSubspace_of_finite`,
  `DrinfeldModular.IsDiscreteSubspace.smul`: discrete $F$-subspaces of `RatFunc.InftyComplex F`.
* `DrinfeldModular.latticeExp`, `DrinfeldModular.IsDiscreteSubspace.latticeExp_eq_zero_iff`,
  `DrinfeldModular.IsDiscreteSubspace.latticeExp_add`,
  `DrinfeldModular.IsDiscreteSubspace.latticeExp_smul`,
  `DrinfeldModular.IsDiscreteSubspace.latticeExp_add_mem`, `DrinfeldModular.latticeExp_scale`,
  `DrinfeldModular.latticeExp_eq_mul_eval_subspacePolynomial`,
  `DrinfeldModular.expSeries`, `DrinfeldModular.expCoeff`,
  `DrinfeldModular.coeff_expSeries_eq_zero_of_forall_ne`,
  `DrinfeldModular.IsDiscreteSubspace.expSeries_eval_eq_latticeExp`,
  `DrinfeldModular.IsDiscreteSubspace.expCoeff_scale`,
  `DrinfeldModular.latticeExp_comp_image`: lattice exponential, power series, and isogeny
  factorization.
-/

@[expose] public section

noncomputable section

open Filter Finset Polynomial
open scoped Pointwise PowerSeries Topology

namespace DrinfeldModular

/-! ### 1. Discrete $F$-Subspaces of $C_\infty$ -/

section DiscreteSubspace

variable {F : Type*} [Field F] [Finite F]

/-- An $F$-subspace $\Lambda \subseteq C_\infty$ is discrete if its intersection with every closed
ball $\{x \in C_\infty : \|x\| \le R\}$ is finite. -/
def IsDiscreteSubspace (Λ : Submodule F (RatFunc.InftyComplex F)) : Prop :=
  ∀ R : ℝ, {x : RatFunc.InftyComplex F | x ∈ Λ ∧ ‖x‖ ≤ R}.Finite

theorem isDiscreteSubspace_def (Λ : Submodule F (RatFunc.InftyComplex F)) :
    IsDiscreteSubspace Λ = ∀ R : ℝ, {x : RatFunc.InftyComplex F | x ∈ Λ ∧ ‖x‖ ≤ R}.Finite := rfl

@[simp, grind =]
theorem isDiscreteSubspace_iff (Λ : Submodule F (RatFunc.InftyComplex F)) :
    IsDiscreteSubspace Λ ↔ ∀ R : ℝ, {x : RatFunc.InftyComplex F | x ∈ Λ ∧ ‖x‖ ≤ R}.Finite :=
  Iff.rfl

/-- Every submodule of a discrete $F$-subspace is discrete. -/
theorem IsDiscreteSubspace.mono {Λ₁ Λ₂ : Submodule F (RatFunc.InftyComplex F)} (h : Λ₁ ≤ Λ₂)
    (h₂ : IsDiscreteSubspace Λ₂) : IsDiscreteSubspace Λ₁ :=
  fun R ↦ (h₂ R).subset fun _ hx ↦ ⟨h hx.1, hx.2⟩

/-- Every finite-dimensional $F$-subspace of $C_\infty$ is discrete. -/
theorem isDiscreteSubspace_of_finite (Λ : Submodule F (RatFunc.InftyComplex F))
    [Module.Finite F Λ] : IsDiscreteSubspace Λ := fun _ ↦ by
  have : Finite Λ := Module.finite_of_finite F
  exact (Set.finite_coe_iff.mp (inferInstance : Finite (Λ : Set (RatFunc.InftyComplex F)))).subset
    fun _ hx ↦ hx.1

/-- The zero subspace $\bot$ is discrete. -/
theorem isDiscreteSubspace_bot : IsDiscreteSubspace (⊥ : Submodule F (RatFunc.InftyComplex F)) :=
  isDiscreteSubspace_of_finite ⊥

/-- Scaling a discrete $F$-subspace by a nonzero scalar $c \in C_\infty$ preserves discreteness. -/
theorem IsDiscreteSubspace.smul {Λ : Submodule F (RatFunc.InftyComplex F)}
    (hΛ : IsDiscreteSubspace Λ) {c : RatFunc.InftyComplex F} (hc : c ≠ 0) :
    IsDiscreteSubspace (c • Λ : Submodule F (RatFunc.InftyComplex F)) := fun R ↦ by
  refine ((hΛ (R / ‖c‖)).image (fun y ↦ c * y)).subset fun x ⟨hx_mem, hx_norm⟩ ↦ ?_
  obtain ⟨y, hy_mem, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists x c Λ).mp hx_mem
  refine ⟨y, ⟨hy_mem, (le_div_iff₀ (norm_pos_iff.mpr hc)).mpr ?_⟩, rfl⟩
  simpa [smul_eq_mul, norm_mul, mul_comm] using hx_norm

/-- The closed ball $\Lambda \cap \overline{B}(0, \max(R, 0))$ of an $F$-subspace $\Lambda$ as an
$F$-submodule. -/
def discreteBallSubmodule (Λ : Submodule F (RatFunc.InftyComplex F)) (R : ℝ) :
    Submodule F (RatFunc.InftyComplex F) where
  carrier := {x : RatFunc.InftyComplex F | x ∈ Λ ∧ ‖x‖ ≤ max R 0}
  zero_mem' := ⟨Λ.zero_mem, by simp⟩
  add_mem' {x y} hx hy := ⟨Λ.add_mem hx.1 hy.1,
    (RatFunc.InftyComplex.isNonarchimedean F x y).trans (max_le hx.2 hy.2)⟩
  smul_mem' a {x} hx := by
    refine ⟨Λ.smul_mem a hx.1, ?_⟩
    rw [Algebra.smul_def, norm_mul]
    by_cases ha : a = 0
    · simp [ha]
    · have ha1 : ‖algebraMap F (RatFunc.InftyComplex F) a‖ = 1 := by
        rw [IsScalarTower.algebraMap_apply F (RatFunc.InftyField F) (RatFunc.InftyComplex F),
          RatFunc.InftyComplex.norm_algebraMap_inftyField,
          RatFunc.InftyField.norm_algebraMap_field F ha]
      rw [ha1, one_mul]; exact hx.2

theorem mem_discreteBallSubmodule {Λ : Submodule F (RatFunc.InftyComplex F)} {R : ℝ}
    {x : RatFunc.InftyComplex F} :
    x ∈ discreteBallSubmodule Λ R ↔ x ∈ Λ ∧ ‖x‖ ≤ max R 0 := Iff.rfl

theorem discreteBallSubmodule_le (Λ : Submodule F (RatFunc.InftyComplex F)) (R : ℝ) :
    discreteBallSubmodule Λ R ≤ Λ := fun _ hx ↦ hx.1

/-- For a discrete $F$-subspace $\Lambda$, every ball submodule `discreteBallSubmodule Λ R` is
finite-dimensional over $F$. -/
theorem finite_discreteBallSubmodule {Λ : Submodule F (RatFunc.InftyComplex F)}
    (hΛ : IsDiscreteSubspace Λ) (R : ℝ) : Module.Finite F (discreteBallSubmodule Λ R) := by
  have : Finite (discreteBallSubmodule Λ R) := Set.finite_coe_iff.mp (hΛ (max R 0))
  exact Module.Finite.of_finite

/-- For a discrete subspace $\Lambda$, the set of nonzero elements with norm $\le R$ is finite. -/
theorem IsDiscreteSubspace.finite_nonzero_norm_le {Λ : Submodule F (RatFunc.InftyComplex F)}
    (hΛ : IsDiscreteSubspace Λ) (R : ℝ) :
    {x : {x : RatFunc.InftyComplex F // x ∈ Λ ∧ x ≠ 0} | ‖x.1‖ ≤ R}.Finite :=
  ((hΛ R).preimage Subtype.val_injective.injOn).subset fun x hx ↦ ⟨x.2.1, hx⟩

/-- Along the cofinite filter on $\Lambda \setminus \{0\}$, the norms tend to $+\infty$. -/
theorem IsDiscreteSubspace.tendsto_norm_cofinite {Λ : Submodule F (RatFunc.InftyComplex F)}
    (hΛ : IsDiscreteSubspace Λ) :
    Tendsto (fun x : {x : RatFunc.InftyComplex F // x ∈ Λ ∧ x ≠ 0} ↦ ‖x.1‖) cofinite atTop := by
  rw [tendsto_atTop]; intro R
  filter_upwards [(hΛ.finite_nonzero_norm_le R).compl_mem_cofinite] with x hx
  exact le_of_not_ge hx

/-- Along the cofinite filter on $\Lambda \setminus \{0\}$, $z / \lambda \to 0$. -/
theorem IsDiscreteSubspace.tendsto_div_cofinite_zero {Λ : Submodule F (RatFunc.InftyComplex F)}
    (hΛ : IsDiscreteSubspace Λ) (z : RatFunc.InftyComplex F) :
    Tendsto (fun x : {x : RatFunc.InftyComplex F // x ∈ Λ ∧ x ≠ 0} ↦ z / x.1) cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [(hΛ.finite_nonzero_norm_le (‖z‖ / ε)).compl_mem_cofinite] with x hx
  rw [dist_zero_right, norm_div, div_lt_iff₀ (norm_pos_iff.mpr x.2.2)]
  calc ‖z‖ = (‖z‖ / ε) * ε := (div_mul_cancel₀ _ hε.ne').symm
    _ < ‖x.1‖ * ε := mul_lt_mul_of_pos_right (not_le.mp hx) hε
    _ = ε * ‖x.1‖ := mul_comm _ _

/-- Along the cofinite filter on $\Lambda$, $(z - \lambda)^{-1} \to 0$. -/
theorem IsDiscreteSubspace.tendsto_inv_sub_cofinite_zero
    {Λ : Submodule F (RatFunc.InftyComplex F)} (hΛ : IsDiscreteSubspace Λ)
    (z : RatFunc.InftyComplex F) :
    Tendsto (fun x : Λ ↦ (z - x.1)⁻¹) cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have hfin : {x : Λ | ‖x.1‖ ≤ max ‖z‖ ε⁻¹}.Finite :=
    ((hΛ (max ‖z‖ ε⁻¹)).preimage Subtype.val_injective.injOn).subset fun x hx ↦ ⟨x.2, hx⟩
  filter_upwards [hfin.compl_mem_cofinite] with x hx
  rw [dist_zero_right, norm_inv]
  have hx_gt : max ‖z‖ ε⁻¹ < ‖x.1‖ := not_le.mp hx
  have hz_lt : ‖z‖ < ‖x.1‖ := (le_max_left _ _).trans_lt hx_gt
  have hinv_lt : ε⁻¹ < ‖x.1‖ := (le_max_right _ _).trans_lt hx_gt
  have hnorm_sub : ‖z - x.1‖ = ‖x.1‖ := by
    rw [norm_sub_rev]
    have hle : ‖x.1 - z‖ ≤ max ‖x.1‖ ‖-z‖ := by
      simpa [sub_eq_add_neg] using RatFunc.InftyComplex.isNonarchimedean F x.1 (-z)
    have hge : ‖x.1‖ ≤ max ‖x.1 - z‖ ‖z‖ := by
      simpa [sub_add_cancel] using RatFunc.InftyComplex.isNonarchimedean F (x.1 - z) z
    rw [norm_neg] at hle
    exact le_antisymm (hle.trans (max_le le_rfl hz_lt.le))
      ((le_max_iff.mp hge).resolve_right (not_le.mpr hz_lt))
  rw [hnorm_sub, inv_lt_comm₀ (lt_trans (inv_pos.mpr hε) hinv_lt) hε]
  exact hinv_lt

/-- Every discrete $F$-subspace $\Lambda$ has a positive lower bound on the norms of its nonzero
elements. -/
theorem IsDiscreteSubspace.exists_min_norm_pos {Λ : Submodule F (RatFunc.InftyComplex F)}
    (hΛ : IsDiscreteSubspace Λ) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Λ, x ≠ 0 → r ≤ ‖x‖ := by
  classical
  by_cases hne : ∃ x ∈ Λ, x ≠ 0
  · obtain ⟨x₀, hx₀Λ, hx₀⟩ := hne
    let S : Finset (RatFunc.InftyComplex F) := (hΛ ‖x₀‖).toFinset.filter (· ≠ 0)
    have hS : S.Nonempty := ⟨x₀, Finset.mem_filter.mpr
      ⟨(hΛ ‖x₀‖).mem_toFinset.mpr ⟨hx₀Λ, le_rfl⟩, hx₀⟩⟩
    refine ⟨(S.image norm).min' (Finset.image_nonempty.mpr hS), ?_, ?_⟩
    · rw [Finset.lt_min'_iff]; rintro _ hy
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hy
      exact norm_pos_iff.mpr (Finset.mem_filter.mp hxS).2
    · intro x hxΛ hx0
      by_cases hle : ‖x‖ ≤ ‖x₀‖
      · exact Finset.min'_le _ _ (Finset.mem_image_of_mem norm (Finset.mem_filter.mpr
          ⟨(hΛ ‖x₀‖).mem_toFinset.mpr ⟨hxΛ, hle⟩, hx0⟩))
      · exact (Finset.min'_le _ _ (Finset.mem_image_of_mem norm (Finset.mem_filter.mpr
          ⟨(hΛ ‖x₀‖).mem_toFinset.mpr ⟨hx₀Λ, le_rfl⟩, hx₀⟩))).trans (le_of_not_ge hle)
  · push Not at hne
    exact ⟨1, zero_lt_one, fun x hxΛ hx0 ↦ absurd (hne x hxΛ) hx0⟩

end DiscreteSubspace

/-! ### 2. Lattice Exponential Function $e^\Lambda(z)$ and Isogeny Factorization -/

section LatticeExp

variable {F : Type*} [Field F] [Finite F]

/-- The lattice exponential function
$e^\Lambda(z) = z \prod'_{0 \ne \lambda \in \Lambda} (1 - z / \lambda)$
associated to an $F$-subspace $\Lambda \subseteq C_\infty$. -/
def latticeExp (Λ : Submodule F (RatFunc.InftyComplex F)) (z : RatFunc.InftyComplex F) :
    RatFunc.InftyComplex F :=
  z * ∏' (x : {x : RatFunc.InftyComplex F // x ∈ Λ ∧ x ≠ 0}), (1 - z / x.1)

theorem latticeExp_def (Λ : Submodule F (RatFunc.InftyComplex F)) (z : RatFunc.InftyComplex F) :
    latticeExp Λ z =
      z * ∏' (x : {x : RatFunc.InftyComplex F // x ∈ Λ ∧ x ≠ 0}), (1 - z / x.1) := rfl

/-- For a discrete $F$-subspace $\Lambda$, the infinite product defining $e^\Lambda(z)$ converges
unconditionally for every $z \in C_\infty$. -/
theorem IsDiscreteSubspace.multipliable_latticeExp {Λ : Submodule F (RatFunc.InftyComplex F)}
    (hΛ : IsDiscreteSubspace Λ) (z : RatFunc.InftyComplex F) :
    Multipliable (fun x : {x : RatFunc.InftyComplex F // x ∈ Λ ∧ x ≠ 0} ↦ 1 - z / x.1) := by
  have hneg : Tendsto (fun x : {x : RatFunc.InftyComplex F // x ∈ Λ ∧ x ≠ 0} ↦ -(z / x.1))
      cofinite (𝓝 0) := by simpa using (hΛ.tendsto_div_cofinite_zero z).neg
  simpa [sub_eq_add_neg] using PowerSeries.multipliable_one_add_of_tendsto_cofinite_zero hneg

@[simp, grind =]
theorem latticeExp_zero (Λ : Submodule F (RatFunc.InftyComplex F)) : latticeExp Λ 0 = 0 := by
  simp [latticeExp_def]

/-- Scaling covariance $e^{c\Lambda}(c z) = c \, e^\Lambda(z)$ for any $c \ne 0$. -/
theorem latticeExp_scale (Λ : Submodule F (RatFunc.InftyComplex F)) {c : RatFunc.InftyComplex F}
    (hc : c ≠ 0) (z : RatFunc.InftyComplex F) :
    latticeExp (c • Λ) (c * z) = c * latticeExp Λ z := by
  rw [latticeExp_def, latticeExp_def, mul_assoc]; congr 1; congr 1
  let e : {x : RatFunc.InftyComplex F // x ∈ Λ ∧ x ≠ 0} ≃
      {x : RatFunc.InftyComplex F //
        x ∈ (c • Λ : Submodule F (RatFunc.InftyComplex F)) ∧ x ≠ 0} :=
    { toFun := fun x ↦ ⟨c * x.1, Submodule.smul_mem_pointwise_smul x.1 c Λ x.2.1,
        mul_ne_zero hc x.2.2⟩
      invFun := fun y ↦ ⟨c⁻¹ * y.1, by
        obtain ⟨x, hx, hxy⟩ := (Submodule.mem_smul_pointwise_iff_exists y.1 c Λ).mp y.2.1
        rwa [show c⁻¹ * y.1 = x by rw [← hxy, smul_eq_mul, inv_mul_cancel_left₀ hc]],
        mul_ne_zero (inv_ne_zero hc) y.2.2⟩
      left_inv := fun x ↦ Subtype.ext (inv_mul_cancel_left₀ hc x.1)
      right_inv := fun y ↦ Subtype.ext (mul_inv_cancel_left₀ hc y.1) }
  exact (e.tprod_eq (fun y ↦ 1 - c * z / y.1)).symm.trans
    (tprod_congr fun x ↦ by simp [e, mul_div_mul_left z x.1 hc])

private lemma finite_nonzero_of_finite (W : Submodule F (RatFunc.InftyComplex F))
    [Module.Finite F W] : Finite {w : RatFunc.InftyComplex F // w ∈ W ∧ w ≠ 0} := by
  have : Finite W := Module.finite_of_finite F
  exact Finite.of_injective (fun w : {w : RatFunc.InftyComplex F // w ∈ W ∧ w ≠ 0} ↦
    (⟨w.1, w.2.1⟩ : W)) fun a b h ↦
      Subtype.ext (congrArg (fun x : W ↦ (x : RatFunc.InftyComplex F)) h)

/-- For a finite-dimensional $F$-subspace $W \subseteq C_\infty$,
$e^W(z) = \left(\prod'_{0 \ne w \in W} (-w)^{-1}\right) P_W(z)$. -/
theorem latticeExp_eq_mul_eval_subspacePolynomial (W : Submodule F (RatFunc.InftyComplex F))
    [Module.Finite F W] (z : RatFunc.InftyComplex F) :
    latticeExp W z =
      (∏' (w : {w : RatFunc.InftyComplex F // w ∈ W ∧ w ≠ 0}), (-w.1)⁻¹) *
        W.subspacePolynomial.eval z := by
  classical
  have : Finite W := Module.finite_of_finite F
  have : Finite {w : RatFunc.InftyComplex F // w ∈ W ∧ w ≠ 0} := finite_nonzero_of_finite W
  let _ : Fintype W := Fintype.ofFinite W
  let _ : Fintype {w : RatFunc.InftyComplex F // w ∈ W ∧ w ≠ 0} := Fintype.ofFinite _
  rw [latticeExp_def, tprod_eq_prod (s := Finset.univ) (fun _ h ↦ absurd (Finset.mem_univ _) h),
    tprod_eq_prod (s := Finset.univ) (fun _ h ↦ absurd (Finset.mem_univ _) h),
    Submodule.subspacePolynomial_eq_prod, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, W.zero_mem⟩ : W)), sub_zero]
  let e : {w : RatFunc.InftyComplex F // w ∈ W ∧ w ≠ 0} ≃
      {w : W // w ∈ Finset.univ.erase (⟨0, W.zero_mem⟩ : W)} :=
    { toFun := fun w ↦ ⟨⟨w.1, w.2.1⟩, Finset.mem_erase.mpr
        ⟨fun h ↦ w.2.2 (congrArg Subtype.val h), Finset.mem_univ _⟩⟩
      invFun := fun w ↦ ⟨w.1.1, w.1.2, fun h ↦ (Finset.mem_erase.mp w.2).1 (Subtype.ext h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hprod_erase :
      ∏ w ∈ Finset.univ.erase (⟨0, W.zero_mem⟩ : W), (z - w.1) =
        ∏ w : {w : RatFunc.InftyComplex F // w ∈ W ∧ w ≠ 0}, (z - w.1) := by
    rw [← Finset.prod_coe_sort (Finset.univ.erase (⟨0, W.zero_mem⟩ : W)) (fun w ↦ z - w.1)]
    exact (Fintype.prod_equiv e (fun w ↦ z - w.1) (fun w ↦ z - w.1.1) fun _ ↦ rfl).symm
  rw [hprod_erase, mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1; refine Finset.prod_congr rfl fun w _ ↦ ?_
  have hw : w.1 ≠ 0 := w.2.2; field_simp [hw]; ring

/-- The polynomial $e_W(X) \in C_\infty[X]$ representing $e^W$ for a finite-dimensional
$F$-subspace $W \subseteq C_\infty$. -/
def finiteExpPoly (W : Submodule F (RatFunc.InftyComplex F)) [Module.Finite F W] :
    (RatFunc.InftyComplex F)[X] :=
  C (∏' (w : {w : RatFunc.InftyComplex F // w ∈ W ∧ w ≠ 0}), (-w.1)⁻¹) * W.subspacePolynomial

theorem finiteExpPoly_def (W : Submodule F (RatFunc.InftyComplex F)) [Module.Finite F W] :
    finiteExpPoly W =
      C (∏' (w : {w : RatFunc.InftyComplex F // w ∈ W ∧ w ≠ 0}), (-w.1)⁻¹) *
        W.subspacePolynomial := rfl

@[simp, grind =]
theorem eval_finiteExpPoly (W : Submodule F (RatFunc.InftyComplex F)) [Module.Finite F W]
    (z : RatFunc.InftyComplex F) : (finiteExpPoly W).eval z = latticeExp W z := by
  rw [finiteExpPoly_def, eval_mul, eval_C, latticeExp_eq_mul_eval_subspacePolynomial]

theorem isQLinearized_finiteExpPoly (W : Submodule F (RatFunc.InftyComplex F))
    [Module.Finite F W] : (finiteExpPoly W).IsQLinearized (Nat.card F) := by
  rw [finiteExpPoly_def]; exact (Submodule.isQLinearized_subspacePolynomial W).C_mul _

/-- Product factorization of `finiteExpPoly W` as $X \prod_{0 \ne w \in W} (1 - X / w)$. -/
theorem finiteExpPoly_eq_X_mul_prod (W : Submodule F (RatFunc.InftyComplex F)) [Module.Finite F W]
    [Fintype {w : RatFunc.InftyComplex F // w ∈ W ∧ w ≠ 0}] :
    finiteExpPoly W =
      X * ∏ w : {w : RatFunc.InftyComplex F // w ∈ W ∧ w ≠ 0}, (1 - C w.1⁻¹ * X) := by
  apply Polynomial.funext; intro z
  rw [eval_finiteExpPoly, latticeExp_def, eval_mul, eval_X, eval_prod,
    tprod_eq_prod (s := Finset.univ) (fun _ h ↦ absurd (Finset.mem_univ _) h)]
  congr 1; refine Finset.prod_congr rfl fun w _ ↦ ?_
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, div_eq_mul_inv]; ring

theorem coeff_one_finiteExpPoly (W : Submodule F (RatFunc.InftyComplex F)) [Module.Finite F W] :
    (finiteExpPoly W).coeff 1 = 1 := by
  have : Finite {w : RatFunc.InftyComplex F // w ∈ W ∧ w ≠ 0} := finite_nonzero_of_finite W
  let _ : Fintype {w : RatFunc.InftyComplex F // w ∈ W ∧ w ≠ 0} := Fintype.ofFinite _
  rw [finiteExpPoly_eq_X_mul_prod, coeff_X_mul, coeff_zero_eq_eval_zero, eval_prod]
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, mul_zero, sub_zero, prod_const_one]

theorem leadingCoeff_finiteExpPoly_ne_zero (W : Submodule F (RatFunc.InftyComplex F))
    [Module.Finite F W] :
    (∏' (w : {w : RatFunc.InftyComplex F // w ∈ W ∧ w ≠ 0}), (-w.1)⁻¹) ≠ 0 := by
  have : Finite {w : RatFunc.InftyComplex F // w ∈ W ∧ w ≠ 0} := finite_nonzero_of_finite W
  let _ : Fintype {w : RatFunc.InftyComplex F // w ∈ W ∧ w ≠ 0} := Fintype.ofFinite _
  rw [tprod_eq_prod (s := Finset.univ) (fun _ h ↦ absurd (Finset.mem_univ _) h)]
  exact Finset.prod_ne_zero_iff.mpr fun w _ ↦ inv_ne_zero (neg_ne_zero.mpr w.2.2)

@[simp]
theorem natDegree_finiteExpPoly (W : Submodule F (RatFunc.InftyComplex F)) [Module.Finite F W] :
    (finiteExpPoly W).natDegree = Nat.card F ^ Module.finrank F W := by
  rw [finiteExpPoly_def, natDegree_C_mul (leadingCoeff_finiteExpPoly_ne_zero W),
    Submodule.natDegree_subspacePolynomial]

private lemma natCard_cast_eq_zero :
    (Nat.card F : RatFunc.InftyComplex F) = 0 := by
  have hF : (Nat.card F : F) = 0 := by
    let _ := Fintype.ofFinite F
    rw [Nat.card_eq_fintype_card]; exact FiniteField.cast_card_eq_zero F
  simpa using congrArg (algebraMap F (RatFunc.InftyComplex F)) hF

/-- The formal derivative of `finiteExpPoly W` is identically $1$. -/
theorem derivative_finiteExpPoly (W : Submodule F (RatFunc.InftyComplex F)) [Module.Finite F W] :
    Polynomial.derivative (finiteExpPoly W) = 1 := by
  have hp := natCard_cast_eq_zero (F := F)
  ext n; rw [coeff_derivative]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [coeff_one_finiteExpPoly]
  · rw [coeff_one, ite_eq_right hn]
    by_cases hpow : ∃ i : ℕ, n + 1 = Nat.card F ^ i
    · obtain ⟨i, hi⟩ := hpow
      cases i with
      | zero => rw [pow_zero] at hi; omega
      | succ j =>
        have hcast : ((n : RatFunc.InftyComplex F) + 1) = 0 := by
          have h1 : ((n + 1 : ℕ) : RatFunc.InftyComplex F) =
              ((Nat.card F ^ (j + 1) : ℕ) : RatFunc.InftyComplex F) := by rw [hi]
          push_cast at h1; rw [h1, pow_succ, hp, mul_zero]
        rw [hcast, mul_zero]
    · have hcoeff0 : (finiteExpPoly W).coeff (n + 1) = 0 :=
        by_contra fun hne ↦ hpow ((isQLinearized_finiteExpPoly W) (n + 1) hne)
      rw [hcoeff0, zero_mul]

/-- The finite-ball approximation $e^{\Lambda \cap \overline{B}(0, R)}(z)$ converges to
$e^\Lambda(z)$ as $R \to \infty$. -/
theorem IsDiscreteSubspace.tendsto_latticeExp_discreteBall
    {Λ : Submodule F (RatFunc.InftyComplex F)} (hΛ : IsDiscreteSubspace Λ)
    (z : RatFunc.InftyComplex F) :
    Tendsto (fun R : ℝ ↦ latticeExp (discreteBallSubmodule Λ R) z) atTop
      (𝓝 (latticeExp Λ z)) := by
  classical
  have hm := hΛ.multipliable_latticeExp z
  rw [Metric.tendsto_nhds]; intro ε hε
  by_cases hz : z = 0
  · subst hz; simp [hε]
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp
      (Metric.tendsto_nhds.mp hm.hasProd (ε / ‖z‖) (div_pos hε hz_pos))
    let M : ℝ := s.fold max 0 (fun x ↦ ‖x.1‖)
    filter_upwards [Filter.eventually_ge_atTop M] with R hR
    have hR0 : 0 ≤ R := ((Finset.le_fold_max (s := s) (b := (0 : ℝ))
      (f := fun x : {x : RatFunc.InftyComplex F // x ∈ Λ ∧ x ≠ 0} ↦ ‖x.1‖) (c := 0)).mpr
      (Or.inl le_rfl)).trans hR
    have hfinS := hΛ.finite_nonzero_norm_le R
    let t : Finset {x : RatFunc.InftyComplex F // x ∈ Λ ∧ x ≠ 0} := hfinS.toFinset
    have hst : s ⊆ t := fun x hx ↦ hfinS.mem_toFinset.mpr <|
      ((Finset.le_fold_max (s := s) (b := (0 : ℝ))
        (f := fun y : {y : RatFunc.InftyComplex F // y ∈ Λ ∧ y ≠ 0} ↦ ‖y.1‖) (c := ‖x.1‖)).mpr
        (Or.inr ⟨x, hx, le_rfl⟩)).trans hR
    have hball_eq : latticeExp (discreteBallSubmodule Λ R) z = z * ∏ x ∈ t, (1 - z / x.1) := by
      rw [latticeExp_def]; congr 1
      let e : {x : RatFunc.InftyComplex F // x ∈ discreteBallSubmodule Λ R ∧ x ≠ 0} ≃
          {x : {x : RatFunc.InftyComplex F // x ∈ Λ ∧ x ≠ 0} // x ∈ t} :=
        { toFun := fun x ↦ ⟨⟨x.1, x.2.1.1, x.2.2⟩,
            hfinS.mem_toFinset.mpr (by simpa [max_eq_left hR0] using x.2.1.2)⟩
          invFun := fun y ↦ ⟨y.1.1, ⟨y.1.2.1, by
            rw [max_eq_left hR0]; exact hfinS.mem_toFinset.mp y.2⟩, y.1.2.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      refine (e.tprod_eq (fun y ↦ 1 - z / y.1.1)).trans ?_
      rw [tprod_eq_prod (s := Finset.univ) (fun _ h ↦ absurd (Finset.mem_univ _) h)]
      exact Finset.prod_coe_sort t (fun x ↦ 1 - z / x.1)
    have hlt : ‖(∏ x ∈ t, (1 - z / x.1)) -
        ∏' x : {x : RatFunc.InftyComplex F // x ∈ Λ ∧ x ≠ 0}, (1 - z / x.1)‖ < ε / ‖z‖ := by
      simpa only [dist_eq_norm] using hs t hst
    rw [dist_eq_norm, hball_eq, latticeExp_def, ← mul_sub, norm_mul]
    calc ‖z‖ * ‖(∏ x ∈ t, (1 - z / x.1)) -
            ∏' x : {x : RatFunc.InftyComplex F // x ∈ Λ ∧ x ≠ 0}, (1 - z / x.1)‖
        < ‖z‖ * (ε / ‖z‖) := mul_lt_mul_of_pos_left hlt hz_pos
      _ = ε := mul_div_cancel₀ ε hz_pos.ne'

/-- Additivity of the lattice exponential:
$e^\Lambda(z_1 + z_2) = e^\Lambda(z_1) + e^\Lambda(z_2)$. -/
theorem IsDiscreteSubspace.latticeExp_add {Λ : Submodule F (RatFunc.InftyComplex F)}
    (hΛ : IsDiscreteSubspace Λ) (z₁ z₂ : RatFunc.InftyComplex F) :
    latticeExp Λ (z₁ + z₂) = latticeExp Λ z₁ + latticeExp Λ z₂ := by
  have h12 := hΛ.tendsto_latticeExp_discreteBall (z₁ + z₂)
  have heq : (fun R ↦ latticeExp (discreteBallSubmodule Λ R) (z₁ + z₂)) =
      fun R ↦ latticeExp (discreteBallSubmodule Λ R) z₁ +
        latticeExp (discreteBallSubmodule Λ R) z₂ := by
    ext R; have := finite_discreteBallSubmodule hΛ R
    rw [← eval_finiteExpPoly, ← eval_finiteExpPoly, ← eval_finiteExpPoly,
      (isQLinearized_finiteExpPoly _).eval_add]
  rw [heq] at h12
  exact tendsto_nhds_unique h12
    ((hΛ.tendsto_latticeExp_discreteBall z₁).add (hΛ.tendsto_latticeExp_discreteBall z₂))

/-- $F$-linearity of the lattice exponential: $e^\Lambda(c z) = c \, e^\Lambda(z)$ for $c \in F$. -/
theorem IsDiscreteSubspace.latticeExp_smul {Λ : Submodule F (RatFunc.InftyComplex F)}
    (hΛ : IsDiscreteSubspace Λ) (c : F) (z : RatFunc.InftyComplex F) :
    latticeExp Λ (c • z) = c • latticeExp Λ z := by
  have hc := hΛ.tendsto_latticeExp_discreteBall (c • z)
  have heq : (fun R ↦ latticeExp (discreteBallSubmodule Λ R) (c • z)) =
      fun R ↦ c • latticeExp (discreteBallSubmodule Λ R) z := by
    ext R; have := finite_discreteBallSubmodule hΛ R
    rw [← eval_finiteExpPoly, ← eval_finiteExpPoly, (isQLinearized_finiteExpPoly _).eval_smul]
  rw [heq] at hc
  have hcont : Continuous (fun w : RatFunc.InftyComplex F ↦ c • w) := by
    have : (fun w : RatFunc.InftyComplex F ↦ c • w) =
        fun w ↦ algebraMap F (RatFunc.InftyComplex F) c * w := by ext w; exact Algebra.smul_def c w
    rw [this]; exact continuous_const.mul continuous_id
  exact tendsto_nhds_unique hc (hcont.continuousAt.tendsto.comp
    (hΛ.tendsto_latticeExp_discreteBall z))

/-- Zero locus of $e^\Lambda$: $e^\Lambda(z) = 0 \iff z \in \Lambda$. -/
theorem IsDiscreteSubspace.latticeExp_eq_zero_iff {Λ : Submodule F (RatFunc.InftyComplex F)}
    (hΛ : IsDiscreteSubspace Λ) (z : RatFunc.InftyComplex F) :
    latticeExp Λ z = 0 ↔ z ∈ Λ := by
  classical
  constructor
  · intro hz0
    by_cases h0 : z = 0
    · exact h0 ▸ Λ.zero_mem
    · rw [latticeExp_def, mul_eq_zero] at hz0
      have hprod0 := hz0.resolve_left h0
      have hneg : Tendsto (fun x : {x : RatFunc.InftyComplex F // x ∈ Λ ∧ x ≠ 0} ↦ -(z / x.1))
          cofinite (𝓝 0) := by simpa using (hΛ.tendsto_div_cofinite_zero z).neg
      have hfin : {x : {x : RatFunc.InftyComplex F // x ∈ Λ ∧ x ≠ 0} |
          1 ≤ ‖-(z / x.1)‖}.Finite :=
        (hΛ.finite_nonzero_norm_le ‖z‖).subset fun x hx ↦ by
          rw [Set.mem_ofPred_eq, norm_neg, norm_div] at hx
          simpa using (le_div_iff₀ (norm_pos_iff.mpr x.2.2)).mp hx
      have hnorm := PowerSeries.norm_tprod_one_add_eq_prod hneg (s := hfin.toFinset)
        fun x hx ↦ hfin.mem_toFinset.mpr hx
      have hprod0' :
          ∏' x : {x : RatFunc.InftyComplex F // x ∈ Λ ∧ x ≠ 0}, (1 + -(z / x.1)) = 0 := by
        simpa [sub_eq_add_neg] using hprod0
      rw [hprod0', norm_zero] at hnorm
      obtain ⟨x, _, hx0⟩ := Finset.prod_eq_zero_iff.mp hnorm.symm
      have hx1 : 1 - z / x.1 = 0 := by simpa [sub_eq_add_neg] using norm_eq_zero.mp hx0
      have hzx : z = x.1 := by
        have := sub_eq_zero.mp hx1; rwa [eq_div_iff x.2.2, one_mul, eq_comm] at this
      exact hzx ▸ x.2.1
  · intro hzΛ
    have hev : ∀ᶠ R : ℝ in atTop, latticeExp (discreteBallSubmodule Λ R) z = 0 := by
      filter_upwards [Filter.eventually_ge_atTop ‖z‖] with R hR
      have := finite_discreteBallSubmodule hΛ R
      rw [latticeExp_eq_mul_eval_subspacePolynomial,
        (Submodule.eval_subspacePolynomial_eq_zero_iff _).mpr
          (mem_discreteBallSubmodule.mpr ⟨hzΛ, le_max_of_le_left hR⟩), mul_zero]
    exact tendsto_nhds_unique (hΛ.tendsto_latticeExp_discreteBall z)
      (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

/-- Periodicity of $e^\Lambda$ under translations by $\Lambda$. -/
theorem IsDiscreteSubspace.latticeExp_add_mem {Λ : Submodule F (RatFunc.InftyComplex F)}
    (hΛ : IsDiscreteSubspace Λ) (z : RatFunc.InftyComplex F) {x : RatFunc.InftyComplex F}
    (hx : x ∈ Λ) : latticeExp Λ (z + x) = latticeExp Λ z := by
  rw [hΛ.latticeExp_add, (hΛ.latticeExp_eq_zero_iff x).mpr hx, add_zero]

/-- Subtraction formula $e^\Lambda(z_1 - z_2) = e^\Lambda(z_1) - e^\Lambda(z_2)$. -/
theorem IsDiscreteSubspace.latticeExp_sub {Λ : Submodule F (RatFunc.InftyComplex F)}
    (hΛ : IsDiscreteSubspace Λ) (z₁ z₂ : RatFunc.InftyComplex F) :
    latticeExp Λ (z₁ - z₂) = latticeExp Λ z₁ - latticeExp Λ z₂ := by
  have hneg : latticeExp Λ (-z₂) = -latticeExp Λ z₂ := by
    simpa using hΛ.latticeExp_smul (-1 : F) z₂
  rw [sub_eq_add_neg, hΛ.latticeExp_add, hneg, sub_eq_add_neg]

/-- $e^\Lambda$ as an $F$-linear map $C_\infty \to_F C_\infty$. -/
def latticeExpLinearMap {Λ : Submodule F (RatFunc.InftyComplex F)} (hΛ : IsDiscreteSubspace Λ) :
    RatFunc.InftyComplex F →ₗ[F] RatFunc.InftyComplex F where
  toFun := latticeExp Λ
  map_add' := hΛ.latticeExp_add
  map_smul' := hΛ.latticeExp_smul

@[simp, grind =]
theorem latticeExpLinearMap_apply {Λ : Submodule F (RatFunc.InftyComplex F)}
    (hΛ : IsDiscreteSubspace Λ) (z : RatFunc.InftyComplex F) :
    latticeExpLinearMap hΛ z = latticeExp Λ z := rfl

/-- On any ball $\|z\| < r$ strictly inside the minimum nonzero norm of $\Lambda$,
$\|e^\Lambda(z)\| = \|z\|$. -/
theorem IsDiscreteSubspace.norm_latticeExp_eq {Λ : Submodule F (RatFunc.InftyComplex F)}
    (hΛ : IsDiscreteSubspace Λ) {z : RatFunc.InftyComplex F}
    (hz : ∀ x ∈ Λ, x ≠ 0 → ‖z‖ < ‖x‖) : ‖latticeExp Λ z‖ = ‖z‖ := by
  rw [latticeExp_def, norm_mul]
  have hneg : Tendsto (fun x : {x : RatFunc.InftyComplex F // x ∈ Λ ∧ x ≠ 0} ↦ -(z / x.1))
      cofinite (𝓝 0) := by simpa using (hΛ.tendsto_div_cofinite_zero z).neg
  have hprod := PowerSeries.norm_tprod_one_add_eq_one hneg fun x ↦ by
    rw [norm_neg, norm_div, div_lt_one (norm_pos_iff.mpr x.2.2)]
    exact hz x.1 x.2.1 x.2.2
  have heq : (∏' x : {x : RatFunc.InftyComplex F // x ∈ Λ ∧ x ≠ 0}, (1 - z / x.1)) =
      ∏' x : {x : RatFunc.InftyComplex F // x ∈ Λ ∧ x ≠ 0}, (1 + -(z / x.1)) :=
    tprod_congr fun _ ↦ sub_eq_add_neg _ _
  rw [heq, hprod, mul_one]

/-- Finite-subspace isogeny factorization: $e_{W_2}(X) = e_{e^{W_1}(W_2)}(e_{W_1}(X))$. -/
theorem finiteExpPoly_comp_image {W₁ W₂ : Submodule F (RatFunc.InftyComplex F)}
    [Module.Finite F W₁] [Module.Finite F W₂] (hle : W₁ ≤ W₂) :
    let hW₁ := isDiscreteSubspace_of_finite W₁
    let U : Submodule F (RatFunc.InftyComplex F) := W₂.map (latticeExpLinearMap hW₁)
    have : Module.Finite F U := Module.Finite.map W₂ _
    (finiteExpPoly U).comp (finiteExpPoly W₁) = finiteExpPoly W₂ := by
  intro hW₁ U hfinU
  have hker : LinearMap.ker ((latticeExpLinearMap hW₁).domRestrict W₂) = W₁.comap W₂.subtype := by
    ext ⟨x, hx⟩; simp [LinearMap.mem_ker, hW₁.latticeExp_eq_zero_iff]
  have hrange_eq : LinearMap.range ((latticeExpLinearMap hW₁).domRestrict W₂) = U := by
    ext y; simp [U]
  have hdim_ker : Module.finrank F (W₁.comap W₂.subtype) = Module.finrank F W₁ :=
    ({ toFun := fun x ↦ ⟨x.1.1, x.2⟩
       invFun := fun y ↦ ⟨⟨y.1, hle y.2⟩, y.2⟩
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl
       left_inv := fun _ ↦ rfl
       right_inv := fun _ ↦ rfl } : W₁.comap W₂.subtype ≃ₗ[F] W₁).finrank_eq
  have hrank : Module.finrank F U + Module.finrank F W₁ = Module.finrank F W₂ := by
    have h := LinearMap.finrank_range_add_finrank_ker ((latticeExpLinearMap hW₁).domRestrict W₂)
    rwa [hrange_eq, hker, hdim_ker] at h
  have hdvd : W₂.subspacePolynomial ∣ (finiteExpPoly U).comp (finiteExpPoly W₁) := by
    have : Finite W₂ := Module.finite_of_finite F
    let _ : Fintype W₂ := Fintype.ofFinite W₂
    rw [Submodule.subspacePolynomial_eq_prod]
    refine Finset.prod_dvd_of_coprime
      (fun a _ b _ hab ↦ pairwise_coprime_X_sub_C (fun x y h ↦ Subtype.ext h) hab)
      fun a _ ↦ dvd_iff_isRoot.mpr ?_
    rw [IsRoot.def, eval_comp, eval_finiteExpPoly, eval_finiteExpPoly,
      (isDiscreteSubspace_of_finite U).latticeExp_eq_zero_iff]
    exact ⟨a.1, a.2, rfl⟩
  obtain ⟨q, hq⟩ := hdvd
  have hder : Polynomial.derivative ((finiteExpPoly U).comp (finiteExpPoly W₁)) = 1 := by
    rw [derivative_comp, derivative_finiteExpPoly, derivative_finiteExpPoly, one_comp, mul_one]
  have hq0 : q ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hq; rw [hq, derivative_zero] at hder; exact zero_ne_one hder
  have hq_deg : q.natDegree = 0 := by
    have h1 := congrArg Polynomial.natDegree hq
    rw [natDegree_comp, natDegree_finiteExpPoly, natDegree_finiteExpPoly, ← pow_add, hrank,
      natDegree_mul (Submodule.monic_subspacePolynomial W₂).ne_zero hq0,
      Submodule.natDegree_subspacePolynomial] at h1
    omega
  obtain ⟨c, hc⟩ := natDegree_eq_zero.mp hq_deg; rw [← hc] at hq
  have hsub_ne : Polynomial.derivative W₂.subspacePolynomial ≠ 0 := fun h0 ↦ by
    have h1 := derivative_finiteExpPoly W₂
    rw [finiteExpPoly_def, derivative_C_mul, h0, mul_zero] at h1; exact zero_ne_one h1
  have hc_eq : c = ∏' (w : {w : RatFunc.InftyComplex F // w ∈ W₂ ∧ w ≠ 0}), (-w.1)⁻¹ :=
    C_injective <| mul_right_cancel₀ hsub_ne <| by
      rw [← derivative_C_mul, mul_comm (C c), ← hq, hder, ← derivative_finiteExpPoly W₂,
        finiteExpPoly_def, derivative_C_mul]
  rw [hq, mul_comm, hc_eq, ← finiteExpPoly_def]

private lemma tendsto_finset_prod_aux {α β : Type*} [CommMonoid β] [TopologicalSpace β]
    [ContinuousMul β] {l : Filter α} {ι : Type*} (s : Finset ι) (f : ι → α → β) (g : ι → β)
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∏ i ∈ s, f i a) l (𝓝 (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_complement_of_finite_image {Λ₁ Λ₂ : Submodule F (RatFunc.InftyComplex F)}
    (hΛ₁ : IsDiscreteSubspace Λ₁) (hle : Λ₁ ≤ Λ₂)
    [Module.Finite F (Λ₂.map (latticeExpLinearMap hΛ₁))] :
    ∃ V : Submodule F (RatFunc.InftyComplex F),
      Module.Finite F V ∧ Disjoint Λ₁ V ∧ Λ₁ ⊔ V = Λ₂ := by
  let U := Λ₂.map (latticeExpLinearMap hΛ₁)
  let b := Module.finBasis F U
  choose v hvΛ₂ hveq using fun i ↦ Submodule.mem_map.mp (b i).2
  let V : Submodule F (RatFunc.InftyComplex F) := Submodule.span F (Set.range v)
  have hV_le : V ≤ Λ₂ := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hvΛ₂ i)
  refine ⟨V, Module.Finite.span_of_finite F (Set.finite_range v), ?_, ?_⟩
  · rw [Submodule.disjoint_def]; intro x hx₁ hxV
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hxV
    have hsum0 : ∑ i, c i • (b i : RatFunc.InftyComplex F) = 0 := by
      have h1 : latticeExp Λ₁ (c.sum fun i a ↦ a • v i) = 0 :=
        (hΛ₁.latticeExp_eq_zero_iff _).mpr hx₁
      have h2 : latticeExpLinearMap hΛ₁ (c.sum fun i a ↦ a • v i) =
          ∑ i, c i • (b i : RatFunc.InftyComplex F) := by
        rw [Finsupp.sum_fintype c (fun i a ↦ a • v i) (fun _ ↦ zero_smul _ _), map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [map_smul, hveq i]
      exact h2.symm.trans h1
    have hsum0U : ∑ i, c i • b i = 0 := Subtype.ext (by
      rw [ZeroMemClass.coe_zero, ← hsum0]; exact map_sum U.subtype _ _)
    have hc0 := Fintype.linearIndependent_iff.mp b.linearIndependent c hsum0U
    rw [Finsupp.sum_fintype c (fun i a ↦ a • v i) (fun _ ↦ zero_smul _ _)]; simp [hc0]
  · refine le_antisymm (sup_le hle hV_le) fun x hx₂ ↦ ?_
    let u : U := ⟨latticeExp Λ₁ x, ⟨x, hx₂, rfl⟩⟩
    let w : RatFunc.InftyComplex F := ∑ i, b.repr u i • v i
    have hwV : w ∈ V := Submodule.sum_mem V fun i _ ↦
      V.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
    have hxw₁ : x - w ∈ Λ₁ := by
      rw [← hΛ₁.latticeExp_eq_zero_iff, hΛ₁.latticeExp_sub, sub_eq_zero]
      have hw_img : latticeExp Λ₁ w = (u : RatFunc.InftyComplex F) := by
        change latticeExpLinearMap hΛ₁ (∑ i, b.repr u i • v i) = _
        have hsum : (u : RatFunc.InftyComplex F) =
            ∑ i, b.repr u i • (b i : RatFunc.InftyComplex F) := by
          have h1 := congrArg U.subtype (b.sum_repr u).symm
          rw [map_sum] at h1
          exact h1
        rw [hsum, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [map_smul, hveq i]
      exact hw_img.symm
    rw [show x = (x - w) + w by ring]; exact Submodule.add_mem_sup hxw₁ hwV

private lemma latticeExp_image_eq_prod_complement
    {Λ₁ Λ₂ V : Submodule F (RatFunc.InftyComplex F)} (hΛ₁ : IsDiscreteSubspace Λ₁)
    [Module.Finite F V] [Fintype V] [DecidableEq V] (hdisj : Disjoint Λ₁ V) (hsup : Λ₁ ⊔ V = Λ₂)
    (y : RatFunc.InftyComplex F) :
    latticeExp (Λ₂.map (latticeExpLinearMap hΛ₁)) y =
      y * ∏ w ∈ (Finset.univ : Finset V).erase ⟨0, V.zero_mem⟩,
        (1 - y / latticeExp Λ₁ w.1) := by
  classical
  let U := Λ₂.map (latticeExpLinearMap hΛ₁)
  have hV_le : V ≤ Λ₂ := hsup ▸ le_sup_right
  have hfinU : Module.Finite F U := by
    have heq : U = V.map (latticeExpLinearMap hΛ₁) := by
      dsimp only [U]; rw [← hsup, Submodule.map_sup]
      have hbot : Λ₁.map (latticeExpLinearMap hΛ₁) = ⊥ := by
        rw [Submodule.eq_bot_iff]; rintro _ ⟨x, hx, rfl⟩
        exact (hΛ₁.latticeExp_eq_zero_iff x).mpr hx
      rw [hbot, bot_sup_eq]
    rw [heq]; exact Module.Finite.map V _
  have : Finite {u : RatFunc.InftyComplex F // u ∈ U ∧ u ≠ 0} := finite_nonzero_of_finite U
  let _ : Fintype {u : RatFunc.InftyComplex F // u ∈ U ∧ u ≠ 0} := Fintype.ofFinite _
  rw [latticeExp_def]; congr 1
  rw [tprod_eq_prod (s := Finset.univ) (fun _ h ↦ absurd (Finset.mem_univ _) h)]
  let e : {w : V // w ∈ (Finset.univ : Finset V).erase ⟨0, V.zero_mem⟩} ≃
      {u : RatFunc.InftyComplex F // u ∈ U ∧ u ≠ 0} :=
    Equiv.ofBijective
      (fun w ↦ ⟨latticeExp Λ₁ w.1.1, ⟨w.1.1, hV_le w.1.2, rfl⟩, fun h0 ↦
        (Finset.mem_erase.mp w.2).1 (Subtype.ext
          ((Submodule.disjoint_def.mp hdisj) w.1.1
            ((hΛ₁.latticeExp_eq_zero_iff w.1.1).mp h0) w.1.2))⟩)
      ⟨fun w₁ w₂ h ↦ Subtype.ext <| Subtype.ext <| sub_eq_zero.mp <|
          (Submodule.disjoint_def.mp hdisj) _
            ((hΛ₁.latticeExp_eq_zero_iff _).mp (by
              rw [hΛ₁.latticeExp_sub, sub_eq_zero]; exact congrArg Subtype.val h))
            (V.sub_mem w₁.1.2 w₂.1.2),
        fun ⟨u, ⟨x, hx₂, hux⟩, hu0⟩ ↦ by
          obtain ⟨x₁, hx₁, w, hwV, rfl⟩ := Submodule.mem_sup.mp (hsup.symm ▸ hx₂)
          have hw0 : (⟨w, hwV⟩ : V) ≠ ⟨0, V.zero_mem⟩ := fun h ↦ hu0 (by
            have hwz : w = 0 := congrArg Subtype.val h
            rw [← hux, hwz, add_zero, latticeExpLinearMap_apply,
              (hΛ₁.latticeExp_eq_zero_iff x₁).mpr hx₁])
          refine ⟨⟨⟨w, hwV⟩, Finset.mem_erase.mpr ⟨hw0, Finset.mem_univ _⟩⟩, Subtype.ext ?_⟩
          dsimp; rw [← hux, latticeExpLinearMap_apply, add_comm, hΛ₁.latticeExp_add_mem w hx₁]⟩
  rw [← Finset.prod_coe_sort ((Finset.univ : Finset V).erase ⟨0, V.zero_mem⟩)]
  exact (Fintype.prod_equiv e (fun w ↦ 1 - y / latticeExp Λ₁ w.1.1)
    (fun u ↦ 1 - y / u.1) fun _ ↦ rfl).symm

/-- **Isogeny factorization for discrete $F$-subspaces**: if $\Lambda_1 \le \Lambda_2$ are discrete
$F$-subspaces of $C_\infty$ and $U = e^{\Lambda_1}(\Lambda_2)$ is finite-dimensional over $F$, then
$e^{\Lambda_2}(z) = e^U(e^{\Lambda_1}(z))$ for every $z \in C_\infty$. -/
theorem latticeExp_comp_image {Λ₁ Λ₂ : Submodule F (RatFunc.InftyComplex F)}
    (hΛ₁ : IsDiscreteSubspace Λ₁) (hΛ₂ : IsDiscreteSubspace Λ₂) (hle : Λ₁ ≤ Λ₂)
    [Module.Finite F (Λ₂.map (latticeExpLinearMap hΛ₁))] (z : RatFunc.InftyComplex F) :
    latticeExp (Λ₂.map (latticeExpLinearMap hΛ₁)) (latticeExp Λ₁ z) = latticeExp Λ₂ z := by
  classical
  obtain ⟨V, hV_fin, hV_disj, hV_sup⟩ := exists_complement_of_finite_image hΛ₁ hle
  have hV_le : V ≤ Λ₂ := hV_sup ▸ le_sup_right
  have : Finite V := Module.finite_of_finite F
  let _ : Fintype V := Fintype.ofFinite V
  let M : ℝ := (Finset.univ : Finset V).fold max 0 (fun w ↦ ‖w.1‖)
  have hV_norm_le : ∀ w ∈ V, ‖w‖ ≤ M := fun w hw ↦
    (Finset.le_fold_max (s := (Finset.univ : Finset V)) (b := (0 : ℝ))
      (f := fun y : V ↦ ‖y.1‖) (c := ‖w‖)).mpr (Or.inr ⟨⟨w, hw⟩, Finset.mem_univ _, le_rfl⟩)
  have hM0 : 0 ≤ M := (Finset.le_fold_max (s := (Finset.univ : Finset V)) (b := (0 : ℝ))
    (f := fun y : V ↦ ‖y.1‖) (c := 0)).mpr (Or.inl le_rfl)
  have hball_eq : ∀ R ≥ M, discreteBallSubmodule Λ₂ R = discreteBallSubmodule Λ₁ R ⊔ V := by
    intro R hR; have hR0 : 0 ≤ R := hM0.trans hR
    refine le_antisymm (fun x hx ↦ ?_) (sup_le (fun x hx ↦ ⟨hle hx.1, hx.2⟩)
      fun w hwV ↦ ⟨hV_le hwV, by rw [max_eq_left hR0]; exact (hV_norm_le w hwV).trans hR⟩)
    obtain ⟨x₁, hx₁, w, hwV, rfl⟩ := Submodule.mem_sup.mp (hV_sup.symm ▸ hx.1)
    have hx₁_norm : ‖x₁‖ ≤ R := by
      rw [show x₁ = (x₁ + w) + (-w) by ring]
      refine (RatFunc.InftyComplex.isNonarchimedean F _ _).trans (max_le ?_ ?_)
      · simpa [max_eq_left hR0] using hx.2
      · rw [norm_neg]; exact (hV_norm_le w hwV).trans hR
    exact Submodule.add_mem_sup ⟨hx₁, by simpa [max_eq_left hR0] using hx₁_norm⟩ hwV
  have hlim_LHS : Tendsto (fun R : ℝ ↦
      latticeExp (discreteBallSubmodule Λ₁ R) z *
        ∏ w ∈ (Finset.univ : Finset V).erase ⟨0, V.zero_mem⟩,
          (1 - latticeExp (discreteBallSubmodule Λ₁ R) z /
            latticeExp (discreteBallSubmodule Λ₁ R) w.1))
      atTop (𝓝 (latticeExp (Λ₂.map (latticeExpLinearMap hΛ₁)) (latticeExp Λ₁ z))) := by
    rw [latticeExp_image_eq_prod_complement hΛ₁ hV_disj hV_sup]
    refine (hΛ₁.tendsto_latticeExp_discreteBall z).mul
      (tendsto_finset_prod_aux _ _ _ fun w hw ↦ tendsto_const_nhds.sub ?_)
    have hw_ne : latticeExp Λ₁ w.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hw).1
      (Subtype.ext ((Submodule.disjoint_def.mp hV_disj) w.1
        ((hΛ₁.latticeExp_eq_zero_iff w.1).mp h0) w.2))
    exact (hΛ₁.tendsto_latticeExp_discreteBall z).div
      (hΛ₁.tendsto_latticeExp_discreteBall w.1) hw_ne
  have hev_eq : ∀ᶠ R : ℝ in atTop,
      latticeExp (discreteBallSubmodule Λ₁ R) z *
        ∏ w ∈ (Finset.univ : Finset V).erase ⟨0, V.zero_mem⟩,
          (1 - latticeExp (discreteBallSubmodule Λ₁ R) z /
            latticeExp (discreteBallSubmodule Λ₁ R) w.1) =
        latticeExp (discreteBallSubmodule Λ₂ R) z := by
    filter_upwards [Filter.eventually_ge_atTop M] with R hR
    have _ := finite_discreteBallSubmodule hΛ₁ R
    have _ := finite_discreteBallSubmodule hΛ₂ R
    have hball_le : discreteBallSubmodule Λ₁ R ≤ discreteBallSubmodule Λ₂ R :=
      fun _ hx ↦ ⟨hle hx.1, hx.2⟩
    have hcomp := congrArg (Polynomial.eval z) (finiteExpPoly_comp_image hball_le)
    simp only [eval_comp, eval_finiteExpPoly] at hcomp
    rw [← hcomp]
    exact (latticeExp_image_eq_prod_complement
      (isDiscreteSubspace_of_finite (discreteBallSubmodule Λ₁ R))
      (hV_disj.mono_left (discreteBallSubmodule_le Λ₁ R)) (hball_eq R hR).symm _).symm
  exact tendsto_nhds_unique hlim_LHS
    ((hΛ₂.tendsto_latticeExp_discreteBall z).congr' (hev_eq.mono fun _ h ↦ h.symm))

end LatticeExp

/-! ### 3. Power Series Expansion $e^\Lambda(z) = \sum_{k \ge 0} \alpha_k(\Lambda) z^{q^k}$ -/

section ExpSeries

variable {F : Type*} [Field F] [Finite F]

/-- The finite exponential polynomial associated with the ball truncation `Λ ∩ B(0, R)` of a
discrete $F$-subspace `Λ`. -/
def ballExpPoly {Λ : Submodule F (RatFunc.InftyComplex F)} (hΛ : IsDiscreteSubspace Λ)
    (R : ℝ) : (RatFunc.InftyComplex F)[X] :=
  let _ := finite_discreteBallSubmodule hΛ R
  finiteExpPoly (discreteBallSubmodule Λ R)

private lemma eval_ballExpPoly {Λ : Submodule F (RatFunc.InftyComplex F)}
    (hΛ : IsDiscreteSubspace Λ) (R : ℝ) (z : RatFunc.InftyComplex F) :
    (ballExpPoly hΛ R).eval z = latticeExp (discreteBallSubmodule Λ R) z := by
  let _ := finite_discreteBallSubmodule hΛ R
  exact eval_finiteExpPoly (discreteBallSubmodule Λ R) z

private lemma isQLinearized_ballExpPoly {Λ : Submodule F (RatFunc.InftyComplex F)}
    (hΛ : IsDiscreteSubspace Λ) (R : ℝ) :
    (ballExpPoly hΛ R).IsQLinearized (Nat.card F) := by
  let _ := finite_discreteBallSubmodule hΛ R
  exact isQLinearized_finiteExpPoly (discreteBallSubmodule Λ R)

private lemma coeff_zero_ballExpPoly {Λ : Submodule F (RatFunc.InftyComplex F)}
    (hΛ : IsDiscreteSubspace Λ) (R : ℝ) : (ballExpPoly hΛ R).coeff 0 = 0 :=
  (isQLinearized_ballExpPoly hΛ R).coeff_zero Finite.one_lt_card

private lemma coeff_one_ballExpPoly {Λ : Submodule F (RatFunc.InftyComplex F)}
    (hΛ : IsDiscreteSubspace Λ) (R : ℝ) : (ballExpPoly hΛ R).coeff 1 = 1 := by
  let _ := finite_discreteBallSubmodule hΛ R
  exact coeff_one_finiteExpPoly (discreteBallSubmodule Λ R)

private lemma norm_coeff_prod_one_sub_le {ι : Type*} (s : Finset ι)
    (a : ι → RatFunc.InftyComplex F) {c : ℝ} (hc : 0 ≤ c) (ha : ∀ i ∈ s, ‖a i‖ ≤ c) (j : ℕ) :
    ‖(∏ i ∈ s, (1 - C (a i) * X)).coeff j‖ ≤ c ^ j := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty =>
    rw [Finset.prod_empty, Polynomial.coeff_one]
    rcases j with _ | j
    · simp
    · simp [pow_nonneg hc]
  | insert i s hi ih =>
    have hfac (m : ℕ) : ‖(1 - C (a i) * X).coeff m‖ ≤ c ^ m := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X]
      rcases m with _ | _ | m
      · simp
      · simpa using ha i (Finset.mem_insert_self i s)
      · simp [pow_nonneg hc]
    rw [Finset.prod_insert hi, Polynomial.coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hc j) fun p hp ↦ ?_
    rw [norm_mul]
    calc ‖(1 - C (a i) * X).coeff p.1‖ * ‖(∏ x ∈ s, (1 - C (a x) * X)).coeff p.2‖
        ≤ c ^ p.1 * c ^ p.2 := mul_le_mul (hfac p.1)
          (ih (fun x hx ↦ ha x (Finset.mem_insert_of_mem hx)) p.2) (norm_nonneg _)
          (pow_nonneg hc p.1)
      _ = c ^ j := by rw [← pow_add, Finset.mem_antidiagonal.mp hp]

private lemma ballExpPoly_eq_X_mul_prod_filter [DecidableEq (RatFunc.InftyComplex F)]
    {Λ : Submodule F (RatFunc.InftyComplex F)} (hΛ : IsDiscreteSubspace Λ) {R : ℝ} (hR0 : 0 ≤ R) :
    ballExpPoly hΛ R =
      X * ∏ x ∈ (hΛ R).toFinset.filter (· ≠ 0), (1 - C x⁻¹ * X) := by
  let _ := finite_discreteBallSubmodule hΛ R
  have : Finite {x : RatFunc.InftyComplex F // x ∈ discreteBallSubmodule Λ R ∧ x ≠ 0} :=
    finite_nonzero_of_finite (discreteBallSubmodule Λ R)
  let _ : Fintype {x : RatFunc.InftyComplex F // x ∈ discreteBallSubmodule Λ R ∧ x ≠ 0} :=
    Fintype.ofFinite _
  change finiteExpPoly (discreteBallSubmodule Λ R) = _
  rw [finiteExpPoly_eq_X_mul_prod]; congr 1
  let e : {x : RatFunc.InftyComplex F // x ∈ discreteBallSubmodule Λ R ∧ x ≠ 0} ≃
      {x : RatFunc.InftyComplex F // x ∈ (hΛ R).toFinset.filter (· ≠ 0)} :=
    { toFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr
        ⟨(hΛ R).mem_toFinset.mpr ⟨x.2.1.1, by simpa [max_eq_left hR0] using x.2.1.2⟩, x.2.2⟩⟩
      invFun := fun y ↦ ⟨y.1, ⟨((hΛ R).mem_toFinset.mp (Finset.mem_filter.mp y.2).1).1, by
        rw [max_eq_left hR0]; exact ((hΛ R).mem_toFinset.mp (Finset.mem_filter.mp y.2).1).2⟩,
        (Finset.mem_filter.mp y.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Finset.prod_coe_sort ((hΛ R).toFinset.filter (· ≠ 0)) (fun x ↦ 1 - C x⁻¹ * X)]
  exact Fintype.prod_equiv e (fun x ↦ 1 - C x.1⁻¹ * X) (fun y ↦ 1 - C y.1⁻¹ * X) fun _ ↦ rfl

private lemma ballExpPoly_factor_ball {Λ : Submodule F (RatFunc.InftyComplex F)}
    (hΛ : IsDiscreteSubspace Λ) {R₁ R₂ : ℝ} (h0 : 0 ≤ R₁) (h12 : R₁ ≤ R₂) :
    ∃ Q : (RatFunc.InftyComplex F)[X],
      Q.coeff 0 = 1 ∧
      (∀ r > 0, (∀ x ∈ Λ, x ≠ 0 → r ≤ ‖x‖) → ∀ j, ‖Q.coeff j‖ ≤ (max R₁ r)⁻¹ ^ j) ∧
      ballExpPoly hΛ R₂ = ballExpPoly hΛ R₁ * Q := by
  classical
  set S₁ : Finset (RatFunc.InftyComplex F) := (hΛ R₁).toFinset.filter (· ≠ 0)
  set S₂ : Finset (RatFunc.InftyComplex F) := (hΛ R₂).toFinset.filter (· ≠ 0)
  have hS12 : S₁ ⊆ S₂ := fun x hx ↦ by
    obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxΛ, hxle⟩ := (hΛ R₁).mem_toFinset.mp hmem
    exact Finset.mem_filter.mpr ⟨(hΛ R₂).mem_toFinset.mpr ⟨hxΛ, hxle.trans h12⟩, hne⟩
  set Q : (RatFunc.InftyComplex F)[X] := ∏ x ∈ S₂ \ S₁, (1 - C x⁻¹ * X)
  have hQ0 : Q.coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero, eval_prod]
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, mul_zero, sub_zero, prod_const_one]
  refine ⟨Q, hQ0, ?_, ?_⟩
  · intro r hr hmin j
    refine norm_coeff_prod_one_sub_le (S₂ \ S₁) (fun x ↦ x⁻¹)
      (inv_nonneg.mpr (le_max_of_le_right hr.le)) (fun x hx ↦ ?_) j
    obtain ⟨hx2, hx1⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hx2', hne⟩ := Finset.mem_filter.mp hx2
    obtain ⟨hxΛ, _⟩ := (hΛ R₂).mem_toFinset.mp hx2'
    have hgt : R₁ < ‖x‖ := lt_of_not_ge fun hle ↦ hx1 (Finset.mem_filter.mpr
      ⟨(hΛ R₁).mem_toFinset.mpr ⟨hxΛ, hle⟩, hne⟩)
    rw [norm_inv]
    exact (inv_le_inv₀ (norm_pos_iff.mpr hne) (lt_of_lt_of_le hr (le_max_right _ _))).mpr
      (max_le hgt.le (hmin x hxΛ hne))
  · rw [ballExpPoly_eq_X_mul_prod_filter hΛ (h0.trans h12),
      ballExpPoly_eq_X_mul_prod_filter hΛ h0, mul_assoc]
    congr 1; rw [← Finset.prod_sdiff hS12, mul_comm]

private lemma norm_coeff_ballExpPoly_le {Λ : Submodule F (RatFunc.InftyComplex F)}
    (hΛ : IsDiscreteSubspace Λ) {R₁ : ℝ} (hR₁ : 0 < R₁) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ R₂ ≥ R₁, ∀ n : ℕ,
      ‖(ballExpPoly hΛ R₂).coeff n‖ ≤ C₁ * R₁⁻¹ ^ n := by
  obtain ⟨r, hr, hmin⟩ := hΛ.exists_min_norm_pos
  set P₁ := ballExpPoly hΛ R₁
  set D := P₁.natDegree
  set M : ℝ := (Finset.range (D + 1)).fold max 0 (fun i ↦ ‖P₁.coeff i‖ * R₁ ^ i)
  have hM0 : 0 ≤ M := (Finset.le_fold_max (s := Finset.range (D + 1)) (b := (0 : ℝ))
    (f := fun i ↦ ‖P₁.coeff i‖ * R₁ ^ i) (c := 0)).mpr (Or.inl le_rfl)
  have hP1 : ∀ i, ‖P₁.coeff i‖ ≤ M * R₁⁻¹ ^ i := fun i ↦ by
    by_cases hi : i ≤ D
    · have hle : ‖P₁.coeff i‖ * R₁ ^ i ≤ M :=
        (Finset.le_fold_max (s := Finset.range (D + 1)) (b := (0 : ℝ))
          (f := fun j ↦ ‖P₁.coeff j‖ * R₁ ^ j) (c := ‖P₁.coeff i‖ * R₁ ^ i)).mpr
          (Or.inr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), le_rfl⟩)
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hR₁ i)]; exact hle
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hi), norm_zero]
      exact mul_nonneg hM0 (pow_nonneg (inv_nonneg.mpr hR₁.le) i)
  refine ⟨M, hM0, fun R₂ hR₂ n ↦ ?_⟩
  obtain ⟨Q, _, hQbound, hfac⟩ := ballExpPoly_factor_ball hΛ hR₁.le hR₂
  rw [hfac, Polynomial.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg hM0 (pow_nonneg (inv_nonneg.mpr hR₁.le) n)) fun p hp ↦ ?_
  rw [norm_mul]
  have hQp : ‖Q.coeff p.2‖ ≤ R₁⁻¹ ^ p.2 := (hQbound r hr hmin p.2).trans
    (pow_le_pow_left₀ (inv_nonneg.mpr (le_max_of_le_right hr.le))
      ((inv_le_inv₀ (lt_of_lt_of_le hR₁ (le_max_left _ _)) hR₁).mpr (le_max_left _ _)) _)
  calc ‖P₁.coeff p.1‖ * ‖Q.coeff p.2‖
      ≤ (M * R₁⁻¹ ^ p.1) * R₁⁻¹ ^ p.2 :=
        mul_le_mul (hP1 p.1) hQp (norm_nonneg _)
          (mul_nonneg hM0 (pow_nonneg (inv_nonneg.mpr hR₁.le) _))
    _ = M * R₁⁻¹ ^ n := by rw [mul_assoc, ← pow_add, Finset.mem_antidiagonal.mp hp]

private lemma norm_coeff_ballExpPoly_sub_le {Λ : Submodule F (RatFunc.InftyComplex F)}
    (hΛ : IsDiscreteSubspace Λ) {R₁ : ℝ} (hR₁ : 0 < R₁) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hbound : ∀ R ≥ R₁, ∀ n : ℕ, ‖(ballExpPoly hΛ R).coeff n‖ ≤ C₁ * R₁⁻¹ ^ n)
    {R₂ R₃ : ℝ} (h12 : R₁ ≤ R₂) (h23 : R₂ ≤ R₃) (n : ℕ) :
    ‖(ballExpPoly hΛ R₃).coeff n - (ballExpPoly hΛ R₂).coeff n‖ ≤
      C₁ * R₁⁻¹ ^ n * (R₁ / R₂) := by
  obtain ⟨r, hr, hmin⟩ := hΛ.exists_min_norm_pos
  have hR₂ : 0 < R₂ := lt_of_lt_of_le hR₁ h12
  obtain ⟨Q, hQ0, hQbound, hfac⟩ := ballExpPoly_factor_ball hΛ hR₂.le h23
  have hsub : (ballExpPoly hΛ R₃).coeff n - (ballExpPoly hΛ R₂).coeff n =
      ∑ p ∈ Finset.antidiagonal n, (ballExpPoly hΛ R₂).coeff p.1 * (Q - 1).coeff p.2 := by
    rw [hfac, ← Polynomial.coeff_sub, ← mul_sub_one, Polynomial.coeff_mul]
  rw [hsub]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (mul_nonneg hC₁ (pow_nonneg (inv_nonneg.mpr hR₁.le) n))
      (div_nonneg hR₁.le hR₂.le)) fun p hp ↦ ?_
  rcases eq_or_ne p.2 0 with hp2 | hp2
  · rw [hp2, coeff_sub, hQ0, AddMonoidAlgebra.coeff_one_zero, sub_self, mul_zero, norm_zero]
    positivity
  · have hQp : ‖(Q - 1).coeff p.2‖ ≤ R₂⁻¹ ^ p.2 := by
      rw [coeff_sub, coeff_one, ite_eq_right hp2, sub_zero]
      exact (hQbound r hr hmin p.2).trans
        (pow_le_pow_left₀ (inv_nonneg.mpr (le_max_of_le_right hr.le))
          ((inv_le_inv₀ (lt_of_lt_of_le hR₂ (le_max_left _ _)) hR₂).mpr (le_max_left _ _)) _)
    have hratio : R₂⁻¹ ^ p.2 ≤ R₁⁻¹ ^ p.2 * (R₁ / R₂) := by
      have h1 : R₂⁻¹ = R₁⁻¹ * (R₁ / R₂) := by field_simp [hR₁.ne', hR₂.ne']
      rw [h1, mul_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_of_le_one (div_nonneg hR₁.le hR₂.le) ((div_le_one hR₂).mpr h12) hp2)
        (pow_nonneg (inv_nonneg.mpr hR₁.le) _)
    rw [norm_mul]
    calc ‖(ballExpPoly hΛ R₂).coeff p.1‖ * ‖(Q - 1).coeff p.2‖
        ≤ (C₁ * R₁⁻¹ ^ p.1) * (R₁⁻¹ ^ p.2 * (R₁ / R₂)) :=
          mul_le_mul (hbound R₂ h12 p.1) (hQp.trans hratio) (norm_nonneg _)
            (mul_nonneg hC₁ (pow_nonneg (inv_nonneg.mpr hR₁.le) _))
      _ = C₁ * R₁⁻¹ ^ n * (R₁ / R₂) := by
          rw [← mul_assoc, mul_assoc C₁, ← pow_add, Finset.mem_antidiagonal.mp hp]

private lemma exists_tendsto_coeff_ballExpPoly {Λ : Submodule F (RatFunc.InftyComplex F)}
    (hΛ : IsDiscreteSubspace Λ) (n : ℕ) :
    ∃ a : RatFunc.InftyComplex F, Tendsto (fun R : ℝ ↦ (ballExpPoly hΛ R).coeff n) atTop (𝓝 a) := by
  obtain ⟨C₁, hC₁, hbound⟩ := norm_coeff_ballExpPoly_le hΛ zero_lt_one
  have hcauchy : Cauchy (Filter.map (fun R : ℝ ↦ (ballExpPoly hΛ R).coeff n) atTop) := by
    rw [Metric.cauchy_iff]; refine ⟨atTop_neBot.map _, fun ε hε ↦ ?_⟩
    let M : ℝ := max 1 (C₁ / ε + 1)
    refine ⟨(fun R : ℝ ↦ (ballExpPoly hΛ R).coeff n) '' Set.Ici M,
      Filter.image_mem_map (Filter.Ici_mem_atTop M), ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hM1 : 1 ≤ M := le_max_left _ _
    have hpair {u v : ℝ} (hu : M ≤ u) (huv : u ≤ v) :
        dist ((ballExpPoly hΛ u).coeff n) ((ballExpPoly hΛ v).coeff n) < ε := by
      rw [dist_comm, dist_eq_norm]
      have h1 := norm_coeff_ballExpPoly_sub_le hΛ zero_lt_one hC₁ hbound (hM1.trans hu) huv n
      simp only [inv_one, one_pow, mul_one, one_div] at h1
      have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one (hM1.trans hu)
      have hC_lt : C₁ / ε < u := (lt_add_one (C₁ / ε)).trans_le ((le_max_right _ _).trans hu)
      calc ‖(ballExpPoly hΛ v).coeff n - (ballExpPoly hΛ u).coeff n‖
          ≤ C₁ * u⁻¹ := h1
        _ = C₁ / u := by rw [div_eq_mul_inv]
        _ < ε := (div_lt_iff₀ hu_pos).mpr (by have := (div_lt_iff₀ hε).mp hC_lt; linarith)
    rcases le_total x y with hxy | hyx
    · exact hpair hx hxy
    · rw [dist_comm]; exact hpair hy hyx
  exact CompleteSpace.complete hcauchy

/-- The formal exponential power series $e^\Lambda(X) = \sum_{k \ge 0} \alpha_k(\Lambda) X^{q^k}
\in C_\infty[\![X]\!]$ of a discrete $F$-subspace $\Lambda \subseteq C_\infty$ (defaulting to $X$
when $\Lambda$ is not discrete). -/
def expSeries (Λ : Submodule F (RatFunc.InftyComplex F)) : (RatFunc.InftyComplex F)⟦X⟧ := by
  classical
  exact if hΛ : IsDiscreteSubspace Λ then
    PowerSeries.mk fun n ↦ limUnder atTop (fun R : ℝ ↦ (ballExpPoly hΛ R).coeff n)
  else PowerSeries.X

theorem expSeries_def {Λ : Submodule F (RatFunc.InftyComplex F)} (hΛ : IsDiscreteSubspace Λ) :
    expSeries Λ =
      PowerSeries.mk fun n ↦ limUnder atTop (fun R : ℝ ↦ (ballExpPoly hΛ R).coeff n) := by
  unfold expSeries; split_ifs; rfl

/-- Convergence of the $n$-th coefficient of the finite-ball exponential polynomial to the $n$-th
coefficient of `expSeries Λ`. -/
theorem IsDiscreteSubspace.tendsto_coeff_expSeries {Λ : Submodule F (RatFunc.InftyComplex F)}
    (hΛ : IsDiscreteSubspace Λ) (n : ℕ) :
    Tendsto (fun R : ℝ ↦ (ballExpPoly hΛ R).coeff n) atTop
      (𝓝 (PowerSeries.coeff n (expSeries Λ))) := by
  rw [expSeries_def hΛ, PowerSeries.coeff_mk]
  obtain ⟨a, ha⟩ := exists_tendsto_coeff_ballExpPoly hΛ n
  rwa [ha.limUnder_eq]

/-- The $k$-th exponential coefficient $\alpha_k(\Lambda) = [X^{q^k}] e^\Lambda(X)$. -/
def expCoeff (Λ : Submodule F (RatFunc.InftyComplex F)) (k : ℕ) : RatFunc.InftyComplex F :=
  PowerSeries.coeff (Nat.card F ^ k) (expSeries Λ)

theorem expCoeff_def (Λ : Submodule F (RatFunc.InftyComplex F)) (k : ℕ) :
    expCoeff Λ k = PowerSeries.coeff (Nat.card F ^ k) (expSeries Λ) := rfl

@[simp, grind =]
theorem constantCoeff_expSeries (Λ : Submodule F (RatFunc.InftyComplex F)) :
    PowerSeries.constantCoeff (expSeries Λ) = 0 := by
  by_cases hΛ : IsDiscreteSubspace Λ
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have h := hΛ.tendsto_coeff_expSeries 0
    simp_rw [coeff_zero_ballExpPoly] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  · unfold expSeries; split_ifs; exact PowerSeries.constantCoeff_X

@[simp, grind =]
theorem expCoeff_zero (Λ : Submodule F (RatFunc.InftyComplex F)) : expCoeff Λ 0 = 1 := by
  rw [expCoeff_def, pow_zero]
  by_cases hΛ : IsDiscreteSubspace Λ
  · have h := hΛ.tendsto_coeff_expSeries 1
    simp_rw [coeff_one_ballExpPoly] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  · unfold expSeries; split_ifs; exact PowerSeries.coeff_one_X

/-- Support sparsity of `expSeries Λ`: all coefficients outside the degrees $q^k$ vanish. -/
theorem coeff_expSeries_eq_zero_of_forall_ne (Λ : Submodule F (RatFunc.InftyComplex F)) {n : ℕ}
    (hn : ∀ k : ℕ, n ≠ Nat.card F ^ k) : PowerSeries.coeff n (expSeries Λ) = 0 := by
  by_cases hΛ : IsDiscreteSubspace Λ
  · have h := hΛ.tendsto_coeff_expSeries n
    have h0 : (fun R : ℝ ↦ (ballExpPoly hΛ R).coeff n) = fun _ ↦ 0 := by
      ext R; by_contra hne
      obtain ⟨k, hk⟩ := (isQLinearized_ballExpPoly hΛ R) n hne
      exact hn k hk
    rw [h0] at h; exact tendsto_nhds_unique h tendsto_const_nhds
  · unfold expSeries; split_ifs; rw [PowerSeries.coeff_X]; exact ite_eq_right (by simpa using hn 0)

/-- For a finite-dimensional $F$-subspace $W$, `expSeries W` coincides with `finiteExpPoly W`. -/
theorem expSeries_eq_finiteExpPoly (W : Submodule F (RatFunc.InftyComplex F))
    [Module.Finite F W] : expSeries W = (finiteExpPoly W : (RatFunc.InftyComplex F)⟦X⟧) := by
  classical
  have hW := isDiscreteSubspace_of_finite W
  have : Finite W := Module.finite_of_finite F
  let _ : Fintype W := Fintype.ofFinite W
  let M : ℝ := (Finset.univ : Finset W).fold max 0 (fun w ↦ ‖w.1‖)
  ext n; rw [Polynomial.coeff_coe]
  have hev : ∀ᶠ R : ℝ in atTop, (ballExpPoly hW R).coeff n = (finiteExpPoly W).coeff n := by
    filter_upwards [Filter.eventually_ge_atTop M] with R hR
    have hsub_eq : discreteBallSubmodule W R = W := by
      refine le_antisymm (discreteBallSubmodule_le W R) fun w hw ↦ ⟨hw, le_max_of_le_left ?_⟩
      exact ((Finset.le_fold_max (s := (Finset.univ : Finset W)) (b := (0 : ℝ))
        (f := fun y : W ↦ ‖y.1‖) (c := ‖w‖)).mpr
        (Or.inr ⟨⟨w, hw⟩, Finset.mem_univ _, le_rfl⟩)).trans hR
    have hpoly : ballExpPoly hW R = finiteExpPoly W := by
      apply Polynomial.funext; intro z; rw [eval_ballExpPoly, eval_finiteExpPoly, hsub_eq]
    rw [hpoly]
  exact tendsto_nhds_unique (hW.tendsto_coeff_expSeries n)
    (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

/-- For a finite-dimensional $F$-subspace $W$ of dimension $m$, $\alpha_k(W) = 0$ for all
$k > m$. -/
theorem expCoeff_eq_zero_of_finrank_lt (W : Submodule F (RatFunc.InftyComplex F))
    [Module.Finite F W] {k : ℕ} (hk : Module.finrank F W < k) : expCoeff W k = 0 := by
  rw [expCoeff_def, expSeries_eq_finiteExpPoly, Polynomial.coeff_coe]
  refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
  rw [natDegree_finiteExpPoly]; exact Nat.pow_lt_pow_right Finite.one_lt_card hk

/-- For every $z \in C_\infty$, $\sum_{n \ge 0} \mathrm{coeff}_n(e^\Lambda) z^n$ is summable. -/
theorem IsDiscreteSubspace.summable_coeff_expSeries_mul_pow
    {Λ : Submodule F (RatFunc.InftyComplex F)} (hΛ : IsDiscreteSubspace Λ)
    (z : RatFunc.InftyComplex F) :
    Summable (fun n : ℕ ↦ PowerSeries.coeff n (expSeries Λ) * z ^ n) := by
  let R₁ : ℝ := max (2 * ‖z‖) 1
  have hR₁ : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨C₁, hC₁, hbound⟩ := norm_coeff_ballExpPoly_le hΛ hR₁
  have hcb : ∀ n, ‖PowerSeries.coeff n (expSeries Λ)‖ ≤ C₁ * R₁⁻¹ ^ n := fun n ↦
    le_of_tendsto (hΛ.tendsto_coeff_expSeries n).norm
      ((Filter.eventually_ge_atTop R₁).mono fun R hR ↦ hbound R hR n)
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [Nat.cofinite_eq_atTop]
  have hlt1 : ‖z‖ / R₁ < 1 := (div_lt_one hR₁).mpr (by
    have h2 := le_max_left (2 * ‖z‖) 1; have h1 := le_max_right (2 * ‖z‖) 1
    linarith [norm_nonneg z])
  refine squeeze_zero_norm (fun n ↦ ?_)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg (norm_nonneg z) hR₁.le) hlt1).const_mul C₁)
  rw [norm_mul, norm_pow]
  calc ‖PowerSeries.coeff n (expSeries Λ)‖ * ‖z‖ ^ n
      ≤ (C₁ * R₁⁻¹ ^ n) * ‖z‖ ^ n :=
        mul_le_mul_of_nonneg_right (hcb n) (pow_nonneg (norm_nonneg z) n)
    _ = C₁ * (‖z‖ / R₁) ^ n := by rw [mul_assoc, ← mul_pow, div_eq_inv_mul]

/-- **Entire evaluation of the exponential series**: for every discrete $F$-subspace $\Lambda$ and
every $z \in C_\infty$, $\sum_{n \ge 0} \mathrm{coeff}_n(e^\Lambda) z^n = e^\Lambda(z)$. -/
theorem IsDiscreteSubspace.tsum_coeff_expSeries_mul_pow
    {Λ : Submodule F (RatFunc.InftyComplex F)} (hΛ : IsDiscreteSubspace Λ)
    (z : RatFunc.InftyComplex F) :
    ∑' n : ℕ, PowerSeries.coeff n (expSeries Λ) * z ^ n = latticeExp Λ z := by
  let R₁ : ℝ := max (2 * ‖z‖) 1
  have hR₁ : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hzR₁ : ‖z‖ / R₁ ≤ 1 := (div_le_one hR₁).mpr (by
    have := le_max_left (2 * ‖z‖) 1; linarith [norm_nonneg z])
  obtain ⟨C₁, hC₁, hbound⟩ := norm_coeff_ballExpPoly_le hΛ hR₁
  have hsum := hΛ.summable_coeff_expSeries_mul_pow z
  have hdiff_tendsto :
      Tendsto (fun R₂ : ℝ ↦ latticeExp (discreteBallSubmodule Λ R₂) z -
        ∑' n : ℕ, PowerSeries.coeff n (expSeries Λ) * z ^ n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R₂ ↦ C₁ * (R₁ / R₂)) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop R₁] with R₂ h12
      have hR₂ : 0 < R₂ := lt_of_lt_of_le hR₁ h12
      have hP_eval : latticeExp (discreteBallSubmodule Λ R₂) z =
          ∑' n : ℕ, (ballExpPoly hΛ R₂).coeff n * z ^ n := by
        rw [← eval_ballExpPoly hΛ R₂ z, Polynomial.eval_eq_sum_range,
          tsum_eq_sum (s := Finset.range ((ballExpPoly hΛ R₂).natDegree + 1))]
        intro n hn; rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hn), zero_mul]
      have hP_sum : Summable (fun n : ℕ ↦ (ballExpPoly hΛ R₂).coeff n * z ^ n) :=
        summable_of_ne_finset_zero (s := Finset.range ((ballExpPoly hΛ R₂).natDegree + 1))
          fun n hn ↦ by rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hn), zero_mul]
      rw [hP_eval, ← hP_sum.tsum_sub hsum]
      refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
        (mul_nonneg hC₁ (div_nonneg hR₁.le hR₂.le)) fun n ↦ ?_
      have hcoeff_diff :
          ‖(ballExpPoly hΛ R₂).coeff n - PowerSeries.coeff n (expSeries Λ)‖ ≤
            C₁ * R₁⁻¹ ^ n * (R₁ / R₂) := by
        rw [norm_sub_rev]
        exact le_of_tendsto
          ((hΛ.tendsto_coeff_expSeries n).sub_const ((ballExpPoly hΛ R₂).coeff n)).norm
          ((Filter.eventually_ge_atTop R₂).mono fun R₃ h23 ↦
            norm_coeff_ballExpPoly_sub_le hΛ hR₁ hC₁ hbound h12 h23 n)
      rw [← sub_mul, norm_mul, norm_pow]
      calc ‖(ballExpPoly hΛ R₂).coeff n - PowerSeries.coeff n (expSeries Λ)‖ * ‖z‖ ^ n
          ≤ (C₁ * R₁⁻¹ ^ n * (R₁ / R₂)) * ‖z‖ ^ n :=
            mul_le_mul_of_nonneg_right hcoeff_diff (pow_nonneg (norm_nonneg z) n)
        _ = C₁ * (R₁ / R₂) * (‖z‖ / R₁) ^ n := by
            rw [div_pow, div_eq_mul_inv (‖z‖ ^ n), inv_pow]; ring
        _ ≤ C₁ * (R₁ / R₂) * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (div_nonneg (norm_nonneg z) hR₁.le) hzR₁)
              (mul_nonneg hC₁ (div_nonneg hR₁.le hR₂.le))
        _ = C₁ * (R₁ / R₂) := mul_one _
    · have h1 : Tendsto (fun R₂ : ℝ ↦ C₁ * (R₁ * R₂⁻¹)) atTop (𝓝 (C₁ * (R₁ * 0))) :=
        (tendsto_inv_atTop_zero.const_mul R₁).const_mul C₁
      simpa [div_eq_mul_inv] using h1
  exact (sub_eq_zero.mp (tendsto_nhds_unique
    ((hΛ.tendsto_latticeExp_discreteBall z).sub_const _) hdiff_tendsto)).symm

/-- **Linearized evaluation of $e^\Lambda(z)$**: for every discrete $F$-subspace $\Lambda$ and
every $z \in C_\infty$, $\sum_{k \ge 0} \alpha_k(\Lambda) z^{q^k} = e^\Lambda(z)$. -/
theorem IsDiscreteSubspace.expSeries_eval_eq_latticeExp
    {Λ : Submodule F (RatFunc.InftyComplex F)} (hΛ : IsDiscreteSubspace Λ)
    (z : RatFunc.InftyComplex F) :
    ∑' k : ℕ, expCoeff Λ k * z ^ (Nat.card F ^ k) = latticeExp Λ z := by
  rw [← hΛ.tsum_coeff_expSeries_mul_pow z]
  have hinj : Function.Injective (fun k : ℕ ↦ Nat.card F ^ k) :=
    Nat.pow_right_injective Finite.one_lt_card
  exact (tsum_eq_tsum_of_ne_zero_bij (fun k ↦ Nat.card F ^ (k : ℕ))
    (fun a b h ↦ Subtype.ext (hinj h))
    (fun n hn ↦ by
      rw [Function.mem_support] at hn
      by_contra hnot
      have hforall : ∀ k : ℕ, n ≠ Nat.card F ^ k := fun k hk ↦ by
        apply hnot
        refine ⟨⟨k, ?_⟩, hk.symm⟩
        rw [Function.mem_support, expCoeff_def, ← hk]; exact hn
      exact hn (by rw [coeff_expSeries_eq_zero_of_forall_ne Λ hforall, zero_mul]))
    (fun _ ↦ rfl)).symm

private lemma coeff_comp_C_mul_X {R : Type*} [CommRing R] (P : R[X]) (a : R) (n : ℕ) :
    (P.comp (C a * X)).coeff n = P.coeff n * a ^ n := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp, hq, add_mul]
  | monomial k b =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow,
      ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with h <;> simp [h]

/-- Scaling law for exponential coefficients:
$c^{q^k - 1} \alpha_k(c\Lambda) = \alpha_k(\Lambda)$ for any discrete $\Lambda$ and $c \ne 0$. -/
theorem IsDiscreteSubspace.expCoeff_scale {Λ : Submodule F (RatFunc.InftyComplex F)}
    (hΛ : IsDiscreteSubspace Λ) {c : RatFunc.InftyComplex F} (hc : c ≠ 0) (k : ℕ) :
    c ^ (Nat.card F ^ k - 1) * expCoeff (c • Λ) k = expCoeff Λ k := by
  have hq : 1 ≤ Nat.card F ^ k := Nat.one_le_pow k _ (zero_lt_one.trans Finite.one_lt_card)
  have hball : ∀ R : ℝ, 0 ≤ R →
      ballExpPoly (hΛ.smul hc) (‖c‖ * R) = C c * (ballExpPoly hΛ R).comp (C c⁻¹ * X) := by
    intro R hR; apply Polynomial.funext; intro z
    rw [eval_ballExpPoly, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X, eval_ballExpPoly]
    have hsub : discreteBallSubmodule (c • Λ) (‖c‖ * R) = c • discreteBallSubmodule Λ R := by
      ext x
      simp only [mem_discreteBallSubmodule, Submodule.mem_smul_pointwise_iff_exists, smul_eq_mul,
        max_eq_left (mul_nonneg (norm_nonneg c) hR), max_eq_left hR]
      refine ⟨fun ⟨⟨y, hyΛ, hyx⟩, hn⟩ ↦ ⟨y, ⟨hyΛ, le_of_mul_le_mul_left
          (by simpa [← hyx, norm_mul] using hn) (norm_pos_iff.mpr hc)⟩, hyx⟩,
        fun ⟨y, ⟨hyΛ, hyle⟩, hyx⟩ ↦ ⟨⟨y, hyΛ, hyx⟩, by
          rw [← hyx, norm_mul]; exact mul_le_mul_of_nonneg_left hyle (norm_nonneg c)⟩⟩
    rw [hsub, ← latticeExp_scale (discreteBallSubmodule Λ R) hc (c⁻¹ * z),
      mul_inv_cancel_left₀ hc]
  have hcoeff : ∀ R : ℝ, 0 ≤ R →
      c ^ (Nat.card F ^ k - 1) * (ballExpPoly (hΛ.smul hc) (‖c‖ * R)).coeff (Nat.card F ^ k) =
        (ballExpPoly hΛ R).coeff (Nat.card F ^ k) := by
    intro R hR
    rw [hball R hR, coeff_C_mul, coeff_comp_C_mul_X]
    have h1 : c ^ (Nat.card F ^ k - 1) * c = c ^ (Nat.card F ^ k) := by
      rw [← pow_succ, Nat.sub_add_cancel hq]
    have h2 : c ^ (Nat.card F ^ k - 1) *
        (c * ((ballExpPoly hΛ R).coeff (Nat.card F ^ k) * c⁻¹ ^ (Nat.card F ^ k))) =
        (ballExpPoly hΛ R).coeff (Nat.card F ^ k) *
          (c ^ (Nat.card F ^ k) * (c ^ (Nat.card F ^ k))⁻¹) := by
      rw [inv_pow]
      linear_combination (ballExpPoly hΛ R).coeff (Nat.card F ^ k) * (c ^ (Nat.card F ^ k))⁻¹ * h1
    rw [h2, mul_inv_cancel₀ (pow_ne_zero _ hc), mul_one]
  have hlim1 : Tendsto (fun R : ℝ ↦
      c ^ (Nat.card F ^ k - 1) * (ballExpPoly (hΛ.smul hc) (‖c‖ * R)).coeff (Nat.card F ^ k))
      atTop (𝓝 (c ^ (Nat.card F ^ k - 1) * expCoeff (c • Λ) k)) := by
    rw [expCoeff_def]
    exact (((hΛ.smul hc).tendsto_coeff_expSeries (Nat.card F ^ k)).comp
      (Filter.Tendsto.const_mul_atTop (norm_pos_iff.mpr hc) tendsto_id)).const_mul _
  have hlim2 : Tendsto (fun R : ℝ ↦
      c ^ (Nat.card F ^ k - 1) * (ballExpPoly (hΛ.smul hc) (‖c‖ * R)).coeff (Nat.card F ^ k))
      atTop (𝓝 (expCoeff Λ k)) :=
    (hΛ.tendsto_coeff_expSeries (Nat.card F ^ k)).congr'
      ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun R hR ↦ (hcoeff R hR).symm)
  exact tendsto_nhds_unique hlim1 hlim2

end ExpSeries

end DrinfeldModular
