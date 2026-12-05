module

public import PaperLib.Probability.EmpiricalProcess.PseudoDimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Linear-Feature and Multivariate Polynomial Pseudo-Dimension and VC Bounds

Pseudo-dimension and Vapnik–Chervonenkis dimension bounds for real-valued function classes that
factor linearly through finite-dimensional feature spaces, finite-dimensional subspaces of
`α → ℝ` (Dudley, 1978; Pollard, 1984; Anthony–Bartlett, 1999), and bounded-degree multivariate
polynomial evaluation and positivity classes on `Fin d → ℝ` (Matoušek, 1999, *Geometric
Discrepancy*), together with Sauer–Shelah growth and empirical Rademacher corollaries and exact
degree-`0` and degree-`1` sharpness witnesses.

## Main declarations

- `ProbabilityTheory.not_pseudoShatters_of_finrank_lt`,
  `ProbabilityTheory.hasPseudoDimLe_of_finrank_le`, `ProbabilityTheory.hasPseudoDimLe_finrank`,
  `ProbabilityTheory.pseudoDim_le_of_finrank_le`, `ProbabilityTheory.pseudoDim_le_finrank`:
  linear-feature pseudo-shattering obstruction and pseudo-dimension bounds.
- `ProbabilityTheory.HasPseudoDimLe.hasVCDimLe_posSet`,
  `ProbabilityTheory.hasVCDimLe_posSet_of_finrank_le`, `ProbabilityTheory.hasPseudoDimLe_submodule`,
  `ProbabilityTheory.pseudoDim_submodule_le`, `ProbabilityTheory.hasVCDimLe_posSet_submodule`:
  VC transfer to strict positivity families and finite-dimensional subspaces of `α → ℝ`.
- `ProbabilityTheory.polynomialEvalClass`, `ProbabilityTheory.polynomialSublevelClass`,
  `ProbabilityTheory.hasPseudoDimLe_polynomialEvalClass`,
  `ProbabilityTheory.pseudoDim_polynomialEvalClass_le`,
  `ProbabilityTheory.hasVCDimLe_polynomialSublevelClass`,
  `ProbabilityTheory.card_tupleTrace_polynomialSublevelClass_le_sum_choose`,
  `ProbabilityTheory.growthFunction_polynomialSublevelClass_le_sum_choose`,
  `ProbabilityTheory.growthFunction_polynomialSublevelClass_le_add_one_pow`,
  `ProbabilityTheory.absEmpiricalRademacherComplexity_polynomialSublevelClass_le`: multivariate
  polynomial classes, Matoušek's `(d + D).choose d` bound, and growth and Rademacher bounds.
- `ProbabilityTheory.hasPseudoDimLe_polynomialEvalClass_zero`,
  `ProbabilityTheory.pseudoShatters_polynomialEvalClass_zero`,
  `ProbabilityTheory.pseudoDim_polynomialEvalClass_zero`,
  `ProbabilityTheory.hasPseudoDimLe_polynomialEvalClass_one`,
  `ProbabilityTheory.pseudoShatters_polynomialEvalClass_one`,
  `ProbabilityTheory.pseudoDim_polynomialEvalClass_one`,
  `ProbabilityTheory.pseudoShatters_polynomialEvalClass_one_one`,
  `ProbabilityTheory.pseudoDim_polynomialEvalClass_one_one`,
  `ProbabilityTheory.not_hasVCDimLe_polynomialSublevelClass_zero_zero`,
  `ProbabilityTheory.not_hasVCDimLe_polynomialSublevelClass_one_self`: degree-`0` and degree-`1`
  base cases and exact sharpness witnesses.
-/

public section
noncomputable section

open Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Linear-Feature Pseudo-Dimension and VC-Dimension Bounds -/

section LinearFeatureBounds
variable {α W : Type*} [AddCommGroup W] [Module ℝ W]

private lemma not_pseudoShatters_of_zero_feature_sum {ℱ : Set (α → ℝ)} {m : ℕ} (Φ : α → W)
    (hℱ : ∀ f ∈ ℱ, ∃ ℓ : W →ₗ[ℝ] ℝ, ∀ a, f a = ℓ (Φ a)) {x : Fin m → α} {y : Fin m → ℝ}
    {c : Fin m → ℝ} (hc_phi : ∑ i : Fin m, c i • Φ (x i) = 0)
    (hc_orient : 0 < ∑ i : Fin m, c i * y i ∨
      (0 ≤ ∑ i : Fin m, c i * y i ∧ ∃ j : Fin m, 0 < c j)) :
    ¬ PseudoShatters ℱ x y := by
  intro hshat; obtain ⟨f, hf, hiff⟩ := hshat (fun i ↦ decide (0 < c i))
  obtain ⟨ℓ, hℓ⟩ := hℱ f hf
  have hf_sum : ∑ i : Fin m, c i * f (x i) = 0 := by
    calc ∑ i : Fin m, c i * f (x i)
        = ∑ i : Fin m, c i * ℓ (Φ (x i)) := by simp_rw [hℓ]
      _ = ∑ i : Fin m, ℓ (c i • Φ (x i)) := by simp_rw [map_smul, smul_eq_mul]
      _ = ℓ (∑ i : Fin m, c i • Φ (x i)) := (map_sum ℓ _ _).symm
      _ = 0 := by rw [hc_phi, map_zero]
  have hdiff : ∑ i : Fin m, c i * (f (x i) - y i) = -∑ i : Fin m, c i * y i := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, hf_sum, zero_sub]
  have hnonneg : ∀ i : Fin m, 0 ≤ c i * (f (x i) - y i) := fun i ↦ by
    by_cases hci : 0 < c i
    · exact mul_nonneg hci.le (sub_nonneg.mpr ((hiff i).mpr (decide_eq_true hci)).le)
    · have hge : f (x i) ≤ y i := not_lt.mp fun hlt ↦ hci (of_decide_eq_true ((hiff i).mp hlt))
      exact mul_nonneg_of_nonpos_of_nonpos (not_lt.mp hci) (sub_nonpos.mpr hge)
  rcases hc_orient with hpos_y | ⟨hnn_y, j, hcj⟩
  · linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hnonneg i]
  · have hj_pos : 0 < c j * (f (x j) - y j) :=
      mul_pos hcj (sub_pos.mpr ((hiff j).mpr (decide_eq_true hcj)))
    linarith [Finset.sum_pos' (fun i _ ↦ hnonneg i) ⟨j, Finset.mem_univ j, hj_pos⟩]

variable [FiniteDimensional ℝ W]

private lemma exists_linear_relation_of_finrank_lt {m : ℕ} (hm : Module.finrank ℝ W < m)
    (Φ : α → W) (x : Fin m → α) :
    ∃ g : Fin m → ℝ, (∑ i : Fin m, g i • Φ (x i) = 0) ∧ ∃ j : Fin m, g j ≠ 0 := by
  have hnot_li : ¬ LinearIndependent ℝ (fun i : Fin m ↦ Φ (x i)) := fun hli ↦
    hm.not_ge (by simpa using hli.fintype_card_le_finrank)
  rw [Fintype.linearIndependent_iff] at hnot_li; push Not at hnot_li; exact hnot_li

/-- If every function in $\mathcal{F}$ factors as $a \mapsto \ell(\Phi(a))$ through a
finite-dimensional real vector space $W$ with $\dim_{\mathbb{R}} W < m$, then $\mathcal{F}$
cannot pseudo-shatter any $m$-tuple. -/
theorem not_pseudoShatters_of_finrank_lt {ℱ : Set (α → ℝ)} {m : ℕ} (Φ : α → W)
    (hℱ : ∀ f ∈ ℱ, ∃ ℓ : W →ₗ[ℝ] ℝ, ∀ a, f a = ℓ (Φ a)) (hm : Module.finrank ℝ W < m)
    (x : Fin m → α) (y : Fin m → ℝ) : ¬ PseudoShatters ℱ x y := by
  obtain ⟨g, hg_phi, j, hgj⟩ := exists_linear_relation_of_finrank_lt hm Φ x
  have hneg_phi : ∑ i : Fin m, (-g i) • Φ (x i) = 0 := by
    simp_rw [neg_smul, Finset.sum_neg_distrib, hg_phi, neg_zero]
  rcases lt_trichotomy (∑ i : Fin m, g i * y i) 0 with hlt | hzero | hgt
  · refine not_pseudoShatters_of_zero_feature_sum Φ hℱ hneg_phi (Or.inl ?_)
    simp_rw [neg_mul, Finset.sum_neg_distrib]; linarith
  · rcases lt_or_gt_of_ne hgj with hgj_neg | hgj_pos
    · refine not_pseudoShatters_of_zero_feature_sum Φ hℱ hneg_phi (Or.inr ⟨?_, j, by linarith⟩)
      simp_rw [neg_mul, Finset.sum_neg_distrib, hzero, neg_zero, le_rfl]
    · exact not_pseudoShatters_of_zero_feature_sum Φ hℱ hg_phi (Or.inr ⟨hzero.ge, j, hgj_pos⟩)
  · exact not_pseudoShatters_of_zero_feature_sum Φ hℱ hg_phi (Or.inl hgt)

/-- **Linear-feature pseudo-dimension bound**: if every $f \in \mathcal{F}$ factors as
$a \mapsto \ell(\Phi(a))$ through a finite-dimensional real vector space $W$ with
$\dim_{\mathbb{R}} W \le k$, then $\mathcal{F}$ has pseudo-dimension at most $k$. -/
theorem hasPseudoDimLe_of_finrank_le {ℱ : Set (α → ℝ)} {k : ℕ} (Φ : α → W)
    (hℱ : ∀ f ∈ ℱ, ∃ ℓ : W →ₗ[ℝ] ℝ, ∀ a, f a = ℓ (Φ a)) (hk : Module.finrank ℝ W ≤ k) :
    HasPseudoDimLe ℱ k :=
  hasPseudoDimLe_iff.mpr (not_pseudoShatters_of_finrank_lt Φ hℱ (Nat.lt_succ_of_le hk))

/-- Exact `Module.finrank ℝ W` specialization of `hasPseudoDimLe_of_finrank_le`. -/
theorem hasPseudoDimLe_finrank {ℱ : Set (α → ℝ)} (Φ : α → W)
    (hℱ : ∀ f ∈ ℱ, ∃ ℓ : W →ₗ[ℝ] ℝ, ∀ a, f a = ℓ (Φ a)) :
    HasPseudoDimLe ℱ (Module.finrank ℝ W) :=
  hasPseudoDimLe_of_finrank_le Φ hℱ le_rfl

/-- `ℕ∞`-valued pseudo-dimension bound $\mathrm{Pdim}(\mathcal{F}) \le k$ under linear-feature
factorization with $\dim_{\mathbb{R}} W \le k$. -/
theorem pseudoDim_le_of_finrank_le {ℱ : Set (α → ℝ)} {k : ℕ} (Φ : α → W)
    (hℱ : ∀ f ∈ ℱ, ∃ ℓ : W →ₗ[ℝ] ℝ, ∀ a, f a = ℓ (Φ a)) (hk : Module.finrank ℝ W ≤ k) :
    pseudoDim ℱ ≤ (k : ℕ∞) :=
  pseudoDim_le_iff_hasPseudoDimLe.mpr (hasPseudoDimLe_of_finrank_le Φ hℱ hk)

/-- Exact `ℕ∞`-valued pseudo-dimension bound $\mathrm{Pdim}(\mathcal{F}) \le \dim_{\mathbb{R}} W$
under linear-feature factorization. -/
theorem pseudoDim_le_finrank {ℱ : Set (α → ℝ)} (Φ : α → W)
    (hℱ : ∀ f ∈ ℱ, ∃ ℓ : W →ₗ[ℝ] ℝ, ∀ a, f a = ℓ (Φ a)) :
    pseudoDim ℱ ≤ (Module.finrank ℝ W : ℕ∞) :=
  pseudoDim_le_of_finrank_le Φ hℱ le_rfl
end LinearFeatureBounds

section PositivityAndSubspaces
variable {α : Type*}

/-- Bounded pseudo-dimension transfers to bounded VC dimension of the strict positivity family
$\{\{a \in \alpha \mid 0 < f(a)\} : f \in \mathcal{F}\}$ by testing zero threshold witnesses. -/
theorem HasPseudoDimLe.hasVCDimLe_posSet {ℱ : Set (α → ℝ)} {k : ℕ} (hpdim : HasPseudoDimLe ℱ k) :
    HasVCDimLe { {a : α | 0 < f a} | f ∈ ℱ } k := by
  intro S hcard hshat
  let e : Fin (k + 1) ≃ S := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  let x : Fin (k + 1) → α := fun i ↦ (e i).1
  have hx_inj : Function.Injective x := fun _ _ hij ↦ e.injective (Subtype.ext hij)
  refine hasPseudoDimLe_iff.mp hpdim x 0 fun γ ↦ ?_
  have hsub : x '' {i : Fin (k + 1) | γ i = true} ⊆ (S : Set α) := by
    rintro _ ⟨i, _, rfl⟩; exact (e i).2
  obtain ⟨_, ⟨f, hf, rfl⟩, hEq⟩ := hshat hsub
  refine ⟨f, hf, fun i ↦ ?_⟩
  have hmem : (0 < f (x i)) ↔ x i ∈ (S : Set α) ∩ {a : α | 0 < f a} :=
    ⟨fun hpos ↦ ⟨(e i).2, hpos⟩, fun h ↦ h.2⟩
  rw [Pi.zero_apply, hmem, hEq, hx_inj.mem_set_image]; rfl

/-- **Linear-feature VC-dimension bound**: if every $f \in \mathcal{F}$ factors as
$a \mapsto \ell(\Phi(a))$ through a finite-dimensional real vector space $W$ with
$\dim_{\mathbb{R}} W \le k$, then $\{\{a \in \alpha \mid 0 < f(a)\} : f \in \mathcal{F}\}$ has VC
dimension at most $k$. -/
theorem hasVCDimLe_posSet_of_finrank_le {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] {ℱ : Set (α → ℝ)} {k : ℕ} (Φ : α → W)
    (hℱ : ∀ f ∈ ℱ, ∃ ℓ : W →ₗ[ℝ] ℝ, ∀ a, f a = ℓ (Φ a)) (hk : Module.finrank ℝ W ≤ k) :
    HasVCDimLe { {a : α | 0 < f a} | f ∈ ℱ } k :=
  (hasPseudoDimLe_of_finrank_le Φ hℱ hk).hasVCDimLe_posSet

/-- **Dudley–Pollard vector-space pseudo-dimension bound**: every finite-dimensional real linear
subspace $V \subseteq (\alpha \to \mathbb{R})$ satisfies `HasPseudoDimLe (V : Set (α → ℝ))` at
`Module.finrank ℝ V`. -/
theorem hasPseudoDimLe_submodule (V : Submodule ℝ (α → ℝ)) [FiniteDimensional ℝ V] :
    HasPseudoDimLe (V : Set (α → ℝ)) (Module.finrank ℝ V) := by
  let Φ : α → Module.Dual ℝ V := fun a ↦ (LinearMap.proj a).comp V.subtype
  refine hasPseudoDimLe_of_finrank_le Φ
    (fun f hf ↦ ⟨LinearMap.applyₗ (⟨f, hf⟩ : V), fun _ ↦ rfl⟩) ?_
  rw [Subspace.dual_finrank_eq]

/-- `ℕ∞`-valued pseudo-dimension bound $\mathrm{Pdim}(V) \le \dim_{\mathbb{R}} V$ for any
finite-dimensional subspace $V \subseteq (\alpha \to \mathbb{R})$. -/
theorem pseudoDim_submodule_le (V : Submodule ℝ (α → ℝ)) [FiniteDimensional ℝ V] :
    pseudoDim (V : Set (α → ℝ)) ≤ (Module.finrank ℝ V : ℕ∞) :=
  pseudoDim_le_iff_hasPseudoDimLe.mpr (hasPseudoDimLe_submodule V)

/-- **Dudley–Pollard vector-space VC-dimension bound**: for any finite-dimensional subspace
$V \subseteq (\alpha \to \mathbb{R})$, $\{\{a \in \alpha \mid 0 < f(a)\} : f \in V\}$ has VC
dimension at most $\dim_{\mathbb{R}} V$. -/
theorem hasVCDimLe_posSet_submodule (V : Submodule ℝ (α → ℝ)) [FiniteDimensional ℝ V] :
    HasVCDimLe { {a : α | 0 < f a} | f ∈ (V : Set (α → ℝ)) } (Module.finrank ℝ V) :=
  (hasPseudoDimLe_submodule V).hasVCDimLe_posSet
end PositivityAndSubspaces

/-! ### 2. Multivariate Polynomial Classes and Matoušek's Theorem -/

section PolynomialClasses

/-- Evaluation function class on $\mathbb{R}^d$ (`Fin d → ℝ`) induced by real $d$-variate
polynomials of total degree at most $D$. -/
@[expose] def polynomialEvalClass (d D : ℕ) : Set ((Fin d → ℝ) → ℝ) :=
  {f | ∃ p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ D,
    ∀ x : Fin d → ℝ, f x = MvPolynomial.eval x p}

lemma polynomialEvalClass_def (d D : ℕ) :
    polynomialEvalClass d D =
      {f | ∃ p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ D,
        ∀ x : Fin d → ℝ, f x = MvPolynomial.eval x p} := rfl

theorem mem_polynomialEvalClass_iff {d D : ℕ} {f : (Fin d → ℝ) → ℝ} :
    f ∈ polynomialEvalClass d D ↔
      ∃ p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ D,
        ∀ x : Fin d → ℝ, f x = MvPolynomial.eval x p := Iff.rfl

/-- Evaluation of any $p \in \mathrm{restrictTotalDegree}(\mathrm{Fin}\,d, \mathbb{R}, D)$ belongs
to `polynomialEvalClass d D`. -/
theorem eval_mem_polynomialEvalClass {d D : ℕ} {p : MvPolynomial (Fin d) ℝ}
    (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ D) :
    (fun x : Fin d → ℝ ↦ MvPolynomial.eval x p) ∈ polynomialEvalClass d D :=
  ⟨p, hp, fun _ ↦ rfl⟩

/-- `polynomialEvalClass d D` is nonempty for all $d, D \in \mathbb{N}$ (containing $0$). -/
theorem polynomialEvalClass_nonempty (d D : ℕ) : (polynomialEvalClass d D).Nonempty :=
  ⟨0, 0, Submodule.zero_mem _, fun _ ↦ by simp⟩

/-- Degree monotonicity of `polynomialEvalClass` under $D_1 \le D_2$. -/
theorem polynomialEvalClass_mono {d D₁ D₂ : ℕ} (hD : D₁ ≤ D₂) :
    polynomialEvalClass d D₁ ⊆ polynomialEvalClass d D₂ := fun _ ⟨p, hp, hf⟩ ↦
  ⟨p, (MvPolynomial.mem_restrictTotalDegree (Fin d) D₂ p).mpr
    (((MvPolynomial.mem_restrictTotalDegree (Fin d) D₁ p).mp hp).trans hD), hf⟩

/-- Polynomial strict positivity / sublevel set family
$\{\{x \in \mathbb{R}^d \mid 0 < p(x)\} : \deg(p) \le D\}$ cut out by $d$-variate real polynomials
of total degree at most $D$. -/
@[expose] def polynomialSublevelClass (d D : ℕ) : Set (Set (Fin d → ℝ)) :=
  {C | ∃ p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ D,
    C = {x : Fin d → ℝ | 0 < MvPolynomial.eval x p}}

lemma polynomialSublevelClass_def (d D : ℕ) :
    polynomialSublevelClass d D =
      {C | ∃ p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ D,
        C = {x : Fin d → ℝ | 0 < MvPolynomial.eval x p}} := rfl

theorem mem_polynomialSublevelClass_iff {d D : ℕ} {C : Set (Fin d → ℝ)} :
    C ∈ polynomialSublevelClass d D ↔
      ∃ p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ D,
        C = {x : Fin d → ℝ | 0 < MvPolynomial.eval x p} := Iff.rfl

/-- Every $p \in \mathrm{restrictTotalDegree}(\mathrm{Fin}\,d, \mathbb{R}, D)$ defines a member
$\{x \mid 0 < p(x)\}$ of `polynomialSublevelClass d D`. -/
theorem posSet_eval_mem_polynomialSublevelClass {d D : ℕ} {p : MvPolynomial (Fin d) ℝ}
    (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ D) :
    {x : Fin d → ℝ | 0 < MvPolynomial.eval x p} ∈ polynomialSublevelClass d D :=
  ⟨p, hp, rfl⟩

/-- `polynomialSublevelClass d D` is nonempty for all $d, D \in \mathbb{N}$ (containing $\emptyset$
via the zero polynomial). -/
theorem polynomialSublevelClass_nonempty (d D : ℕ) : (polynomialSublevelClass d D).Nonempty :=
  ⟨∅, 0, Submodule.zero_mem _, by ext x; simp⟩

/-- Degree monotonicity of `polynomialSublevelClass` under $D_1 \le D_2$. -/
theorem polynomialSublevelClass_mono {d D₁ D₂ : ℕ} (hD : D₁ ≤ D₂) :
    polynomialSublevelClass d D₁ ⊆ polynomialSublevelClass d D₂ := fun _ ⟨p, hp, hC⟩ ↦
  ⟨p, (MvPolynomial.mem_restrictTotalDegree (Fin d) D₂ p).mpr
    (((MvPolynomial.mem_restrictTotalDegree (Fin d) D₁ p).mp hp).trans hD), hC⟩

/-- Because `restrictTotalDegree` is closed under negation, `polynomialSublevelClass d D` coincides
with the strict sublevel family $\{\{x \in \mathbb{R}^d \mid p(x) < 0\} : \deg(p) \le D\}$. -/
theorem polynomialSublevelClass_eq_neg_sublevel (d D : ℕ) :
    polynomialSublevelClass d D =
      {C | ∃ p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ D,
        C = {x : Fin d → ℝ | MvPolynomial.eval x p < 0}} := by
  ext C
  refine ⟨fun ⟨p, hp, hC⟩ ↦ ⟨-p, Submodule.neg_mem _ hp, ?_⟩,
    fun ⟨p, hp, hC⟩ ↦ ⟨-p, Submodule.neg_mem _ hp, ?_⟩⟩ <;>
  · rw [hC]; ext x; simp

/-- `polynomialSublevelClass d D` is the strict positivity family associated with
`polynomialEvalClass d D`. -/
theorem polynomialSublevelClass_eq_posSet_polynomialEvalClass (d D : ℕ) :
    polynomialSublevelClass d D =
      { {x : Fin d → ℝ | 0 < f x} | f ∈ polynomialEvalClass d D } := by
  ext C
  refine ⟨fun ⟨p, hp, hC⟩ ↦
    ⟨fun x ↦ MvPolynomial.eval x p, eval_mem_polynomialEvalClass hp, hC.symm⟩,
    fun ⟨f, ⟨p, hp, hf⟩, hC⟩ ↦ ⟨p, hp, ?_⟩⟩
  rw [← hC]; ext x; simp [hf x]

private def polyEvalDual (d D : ℕ) (x : Fin d → ℝ) :
    Module.Dual ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ D) where
  toFun q := MvPolynomial.eval x q.1
  map_add' q₁ q₂ := by simp
  map_smul' c q := by simp

private lemma finrank_restrictTotalDegree_fin (d D : ℕ) :
    Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ D) = (d + D).choose d := by
  rw [TauCeti.finrank_restrictTotalDegree, Fintype.card_fin, add_comm D d]

private lemma finiteDimensional_restrictTotalDegree_fin (d D : ℕ) :
    FiniteDimensional ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ D) := by
  refine Module.finite_of_finrank_pos ?_
  rw [finrank_restrictTotalDegree_fin]; exact Nat.choose_pos (Nat.le_add_right d D)

/-- **Matoušek's polynomial pseudo-dimension bound**: the class `polynomialEvalClass d D` of
$d$-variate real polynomials of total degree at most $D$ has pseudo-dimension at most
$\binom{d + D}{d}$. -/
theorem hasPseudoDimLe_polynomialEvalClass (d D : ℕ) :
    HasPseudoDimLe (polynomialEvalClass d D) ((d + D).choose d) := by
  have _ : FiniteDimensional ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ D) :=
    finiteDimensional_restrictTotalDegree_fin d D
  refine hasPseudoDimLe_of_finrank_le (polyEvalDual d D) (fun f ⟨p, hp, hf⟩ ↦
    ⟨LinearMap.applyₗ (⟨p, hp⟩ : MvPolynomial.restrictTotalDegree (Fin d) ℝ D), hf⟩) ?_
  rw [Subspace.dual_finrank_eq, finrank_restrictTotalDegree_fin]

/-- `ℕ∞`-valued **Matoušek polynomial pseudo-dimension bound**:
$\mathrm{Pdim}(\mathrm{polynomialEvalClass}\,d\,D) \le \binom{d + D}{d}$. -/
theorem pseudoDim_polynomialEvalClass_le (d D : ℕ) :
    pseudoDim (polynomialEvalClass d D) ≤ ((d + D).choose d : ℕ∞) :=
  pseudoDim_le_iff_hasPseudoDimLe.mpr (hasPseudoDimLe_polynomialEvalClass d D)

/-- **Matoušek's polynomial VC-dimension theorem** (Matoušek, 1999, *Geometric Discrepancy*): the
strict positivity / sublevel set family `polynomialSublevelClass d D` of $d$-variate real
polynomials of total degree at most $D$ has Vapnik–Chervonenkis dimension at most
$\binom{d + D}{d}$. -/
theorem hasVCDimLe_polynomialSublevelClass (d D : ℕ) :
    HasVCDimLe (polynomialSublevelClass d D) ((d + D).choose d) := by
  rw [polynomialSublevelClass_eq_posSet_polynomialEvalClass]
  exact (hasPseudoDimLe_polynomialEvalClass d D).hasVCDimLe_posSet

/-- Sauer–Shelah–Perles tuple-trace bound for `polynomialSublevelClass d D` over any finite sample
index type $\kappa$. -/
theorem card_tupleTrace_polynomialSublevelClass_le_sum_choose {κ : Type*} [Fintype κ] (d D : ℕ)
    (x : κ → (Fin d → ℝ)) :
    (tupleTrace (polynomialSublevelClass d D) x).card ≤
      ∑ k ∈ Finset.range ((d + D).choose d + 1), (Fintype.card κ).choose k :=
  (hasVCDimLe_polynomialSublevelClass d D).card_tupleTrace_le_sum_choose x

/-- Sauer–Shelah–Perles binomial growth bound for `polynomialSublevelClass d D`:
$\Pi_{\mathrm{polynomialSublevelClass}\,d\,D}(n) \le \sum_{k=0}^{\binom{d+D}{d}} \binom{n}{k}$. -/
theorem growthFunction_polynomialSublevelClass_le_sum_choose (d D n : ℕ) :
    growthFunction (polynomialSublevelClass d D) n ≤
      ∑ k ∈ Finset.range ((d + D).choose d + 1), n.choose k :=
  (hasVCDimLe_polynomialSublevelClass d D).growthFunction_le_sum_choose n

/-- Polynomial growth ceiling
$\Pi_{\mathrm{polynomialSublevelClass}\,d\,D}(n) \le (n + 1)^{\binom{d+D}{d}}$ for
`polynomialSublevelClass d D`. -/
theorem growthFunction_polynomialSublevelClass_le_add_one_pow (d D n : ℕ) :
    growthFunction (polynomialSublevelClass d D) n ≤ (n + 1) ^ (d + D).choose d :=
  (hasVCDimLe_polynomialSublevelClass d D).growthFunction_le_add_one_pow n

/-- Empirical Rademacher complexity bound for indicator functions of `polynomialSublevelClass d D`
over any nonempty finite sample index type $\kappa$. -/
theorem absEmpiricalRademacherComplexity_polynomialSublevelClass_le {κ : Type*} [Fintype κ]
    [Nonempty κ] (d D : ℕ) (x : κ → (Fin d → ℝ)) :
    absEmpiricalRademacherComplexity (indicatorClass (polynomialSublevelClass d D)) x ≤
      √(2 * ((((d + D).choose d : ℕ) : ℝ) * Real.log ((Fintype.card κ : ℝ) + 1) +
        Real.log 2) / Fintype.card κ) :=
  (hasVCDimLe_polynomialSublevelClass d D).absEmpiricalRademacherComplexity_indicatorClass_le
    (polynomialSublevelClass_nonempty d D) x
end PolynomialClasses

/-! ### 3. Base Cases and Tightness Witnesses -/

section BaseCasesAndTightness

private lemma const_mem_restrictTotalDegree (d D : ℕ) (c : ℝ) :
    MvPolynomial.C c ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ D := by
  rw [MvPolynomial.mem_restrictTotalDegree]; exact (MvPolynomial.totalDegree_C c).le.trans D.zero_le

private lemma X_mem_restrictTotalDegree_one (d : ℕ) (j : Fin d) :
    (MvPolynomial.X j : MvPolynomial (Fin d) ℝ) ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ 1 := by
  rw [MvPolynomial.mem_restrictTotalDegree]; exact (MvPolynomial.totalDegree_X j).le

/-- Degree-`0` base case: constant polynomials on $\mathbb{R}^d$ satisfy
`HasPseudoDimLe (polynomialEvalClass d 0) 1`. -/
theorem hasPseudoDimLe_polynomialEvalClass_zero (d : ℕ) :
    HasPseudoDimLe (polynomialEvalClass d 0) 1 := by
  simpa using hasPseudoDimLe_polynomialEvalClass d 0

/-- Constant polynomials on $\mathbb{R}^d$ pseudo-shatter $0 \in \mathbb{R}^d$ at threshold $0$. -/
theorem pseudoShatters_polynomialEvalClass_zero (d : ℕ) :
    PseudoShatters (polynomialEvalClass d 0) (![(0 : Fin d → ℝ)]) (![(0 : ℝ)]) := by
  intro γ; let c : ℝ := if γ 0 = true then 1 else 0
  refine ⟨fun x ↦ MvPolynomial.eval x (MvPolynomial.C c),
    eval_mem_polynomialEvalClass (const_mem_restrictTotalDegree d 0 c), fun i ↦ ?_⟩
  fin_cases i; cases h : γ 0 <;> simp [c, h]

/-- `polynomialEvalClass d 0` does not have pseudo-dimension at most $0$. -/
theorem not_hasPseudoDimLe_polynomialEvalClass_zero_zero (d : ℕ) :
    ¬ HasPseudoDimLe (polynomialEvalClass d 0) 0 :=
  fun h ↦ hasPseudoDimLe_iff.mp h ![0] ![0] (pseudoShatters_polynomialEvalClass_zero d)

/-- Exact pseudo-dimension $\mathrm{Pdim}(\mathrm{polynomialEvalClass}\,d\,0) = 1$. -/
@[simp] theorem pseudoDim_polynomialEvalClass_zero (d : ℕ) :
    pseudoDim (polynomialEvalClass d 0) = 1 :=
  le_antisymm (pseudoDim_le_iff_hasPseudoDimLe.mpr (hasPseudoDimLe_polynomialEvalClass_zero d))
    (le_pseudoDim_of_pseudoShatters (pseudoShatters_polynomialEvalClass_zero d))

/-- Degree-`0` VC base case: `HasVCDimLe (polynomialSublevelClass d 0) 1`. -/
theorem hasVCDimLe_polynomialSublevelClass_zero (d : ℕ) :
    HasVCDimLe (polynomialSublevelClass d 0) 1 := by
  simpa using hasVCDimLe_polynomialSublevelClass d 0

/-- `polynomialSublevelClass d 0` shatters the singleton $\{0\} \subseteq \mathbb{R}^d$. -/
theorem shattersSet_polynomialSublevelClass_zero (d : ℕ) :
    ShattersSet (polynomialSublevelClass d 0) {(0 : Fin d → ℝ)} := fun T hT ↦ by
  rcases subset_singleton_iff_eq.mp hT with rfl | rfl
  · exact ⟨∅, ⟨0, Submodule.zero_mem _, by ext x; simp⟩, inter_empty _⟩
  · exact ⟨Set.univ, ⟨MvPolynomial.C 1, const_mem_restrictTotalDegree d 0 1, by ext x; simp⟩,
      inter_univ _⟩

/-- `polynomialSublevelClass d 0` does not have VC dimension at most $0$. -/
theorem not_hasVCDimLe_polynomialSublevelClass_zero_zero (d : ℕ) :
    ¬ HasVCDimLe (polynomialSublevelClass d 0) 0 :=
  fun h ↦ h {0} (Finset.card_singleton 0)
    (by simpa using shattersSet_polynomialSublevelClass_zero d)

/-- Degree-`1` base case: affine multivariate polynomials on $\mathbb{R}^d$ satisfy
`HasPseudoDimLe (polynomialEvalClass d 1) (d + 1)`. -/
theorem hasPseudoDimLe_polynomialEvalClass_one (d : ℕ) :
    HasPseudoDimLe (polynomialEvalClass d 1) (d + 1) := by
  simpa [Nat.choose_succ_self_right] using hasPseudoDimLe_polynomialEvalClass d 1

private def affineSimplexTuple (d : ℕ) : Fin (d + 1) → (Fin d → ℝ) :=
  Fin.cons 0 (fun j : Fin d ↦ Pi.single j (1 : ℝ))

private def affineInterpolant (d : ℕ) (v : Fin (d + 1) → ℝ) : MvPolynomial (Fin d) ℝ :=
  MvPolynomial.C (v 0) + ∑ j : Fin d, (v j.succ - v 0) • MvPolynomial.X j

private lemma affineInterpolant_mem_restrictTotalDegree_one (d : ℕ) (v : Fin (d + 1) → ℝ) :
    affineInterpolant d v ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ 1 :=
  Submodule.add_mem _ (const_mem_restrictTotalDegree d 1 (v 0))
    (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (X_mem_restrictTotalDegree_one d j))

private lemma eval_affineInterpolant_simplex (d : ℕ) (v : Fin (d + 1) → ℝ) (i : Fin (d + 1)) :
    MvPolynomial.eval (affineSimplexTuple d i) (affineInterpolant d v) = v i :=
  Fin.cases (by simp [affineSimplexTuple, affineInterpolant])
    (fun j ↦ by simp [affineSimplexTuple, affineInterpolant, Pi.single_apply]) i

/-- Affine polynomials on $\mathbb{R}^d$ (`polynomialEvalClass d 1`) pseudo-shatter the $(d + 1)$
affinely independent vertices $(0, e_0, \dots, e_{d-1})$ at zero thresholds. -/
theorem pseudoShatters_polynomialEvalClass_one (d : ℕ) :
    PseudoShatters (polynomialEvalClass d 1)
      (Fin.cons 0 (fun j : Fin d ↦ Pi.single j (1 : ℝ))) 0 := by
  intro γ; let v : Fin (d + 1) → ℝ := fun i ↦ if γ i = true then 1 else -1
  refine ⟨fun x ↦ MvPolynomial.eval x (affineInterpolant d v),
    eval_mem_polynomialEvalClass (affineInterpolant_mem_restrictTotalDegree_one d v), fun i ↦ ?_⟩
  change 0 < MvPolynomial.eval (affineSimplexTuple d i) (affineInterpolant d v) ↔ γ i = true
  rw [eval_affineInterpolant_simplex]; cases h : γ i <;> simp [v, h]

private lemma affineSimplexTuple_injective (d : ℕ) : Function.Injective (affineSimplexTuple d) :=
  fun _ _ hEq ↦ (pseudoShatters_polynomialEvalClass_one d).injective_pair (Prod.ext hEq rfl)

/-- `polynomialEvalClass d 1` does not have pseudo-dimension at most $d$, proving tightness of
$\binom{d + 1}{d} = d + 1$ in every dimension $d \in \mathbb{N}$. -/
theorem not_hasPseudoDimLe_polynomialEvalClass_one_self (d : ℕ) :
    ¬ HasPseudoDimLe (polynomialEvalClass d 1) d :=
  fun h ↦ hasPseudoDimLe_iff.mp h _ 0 (pseudoShatters_polynomialEvalClass_one d)

/-- Exact pseudo-dimension $\mathrm{Pdim}(\mathrm{polynomialEvalClass}\,d\,1) = d + 1$. -/
@[simp] theorem pseudoDim_polynomialEvalClass_one (d : ℕ) :
    pseudoDim (polynomialEvalClass d 1) = (d : ℕ∞) + 1 := by
  refine le_antisymm ?_ ?_
  · exact_mod_cast pseudoDim_le_iff_hasPseudoDimLe.mpr (hasPseudoDimLe_polynomialEvalClass_one d)
  · simpa [Nat.cast_add, Nat.cast_one] using
      le_pseudoDim_of_pseudoShatters (pseudoShatters_polynomialEvalClass_one d)

/-- Explicit univariate degree-`1` tightness witness: `polynomialEvalClass 1 1` pseudo-shatters
the two points $x_0 \equiv 0$ and $x_1 \equiv 1$ on `Fin 1 → ℝ` with zero thresholds
$y = (0, 0)$, matching $\binom{1 + 1}{1} = 2$. -/
theorem pseudoShatters_polynomialEvalClass_one_one :
    PseudoShatters (polynomialEvalClass 1 1)
      (![fun _ : Fin 1 ↦ (0 : ℝ), fun _ : Fin 1 ↦ (1 : ℝ)]) (![(0 : ℝ), 0]) := by
  have hx : Fin.cons (0 : Fin 1 → ℝ) (fun j : Fin 1 ↦ Pi.single j (1 : ℝ)) =
      ![fun _ : Fin 1 ↦ (0 : ℝ), fun _ : Fin 1 ↦ (1 : ℝ)] := by
    ext i k; fin_cases i <;> fin_cases k <;> simp
  have hy : (0 : Fin 2 → ℝ) = ![(0 : ℝ), 0] := by ext i; fin_cases i <;> rfl
  simpa [hx, hy] using pseudoShatters_polynomialEvalClass_one 1

/-- Exact pseudo-dimension $\mathrm{Pdim}(\mathrm{polynomialEvalClass}\,1\,1) = 2$. -/
theorem pseudoDim_polynomialEvalClass_one_one :
    pseudoDim (polynomialEvalClass 1 1) = 2 := by
  rw [pseudoDim_polynomialEvalClass_one]; norm_num

/-- Degree-`1` VC base case: affine halfspaces `polynomialSublevelClass d 1` satisfy
`HasVCDimLe (polynomialSublevelClass d 1) (d + 1)`. -/
theorem hasVCDimLe_polynomialSublevelClass_one (d : ℕ) :
    HasVCDimLe (polynomialSublevelClass d 1) (d + 1) := by
  simpa [Nat.choose_succ_self_right] using hasVCDimLe_polynomialSublevelClass d 1

/-- Affine halfspaces `polynomialSublevelClass d 1` shatter the $(d + 1)$-point standard simplex
vertex set $\{0, e_0, \dots, e_{d-1}\} \subseteq \mathbb{R}^d$. -/
theorem shattersSet_polynomialSublevelClass_one (d : ℕ) :
    ShattersSet (polynomialSublevelClass d 1)
      (Set.range (Fin.cons (0 : Fin d → ℝ) (fun j : Fin d ↦ Pi.single j (1 : ℝ)))) := by
  classical
  intro T hT; let v : Fin (d + 1) → ℝ := fun i ↦ if affineSimplexTuple d i ∈ T then 1 else -1
  refine ⟨{x : Fin d → ℝ | 0 < MvPolynomial.eval x (affineInterpolant d v)},
    posSet_eval_mem_polynomialSublevelClass (affineInterpolant_mem_restrictTotalDegree_one d v),
    Subset.antisymm ?_ ?_⟩
  · rintro x ⟨⟨i, rfl⟩, hx⟩
    change 0 < MvPolynomial.eval (affineSimplexTuple d i) (affineInterpolant d v) at hx
    rw [eval_affineInterpolant_simplex] at hx
    by_contra hnot
    change affineSimplexTuple d i ∉ T at hnot
    simp only [v, hnot, ↓reduceIte] at hx; linarith
  · intro x hxT; obtain ⟨i, rfl⟩ := hT hxT
    refine ⟨mem_range_self i, ?_⟩
    change 0 < MvPolynomial.eval (affineSimplexTuple d i) (affineInterpolant d v)
    rw [eval_affineInterpolant_simplex]
    change affineSimplexTuple d i ∈ T at hxT
    simp [v, hxT]

/-- `polynomialSublevelClass d 1` does not have VC dimension at most $d$, establishing sharpness of
the halfspace VC bound $d + 1$ in every ambient dimension $d \in \mathbb{N}$. -/
theorem not_hasVCDimLe_polynomialSublevelClass_one_self (d : ℕ) :
    ¬ HasVCDimLe (polynomialSublevelClass d 1) d := by
  intro hvc
  let S : Finset (Fin d → ℝ) :=
    Finset.univ.map ⟨affineSimplexTuple d, affineSimplexTuple_injective d⟩
  have hcoe : (S : Set (Fin d → ℝ)) =
      Set.range (Fin.cons (0 : Fin d → ℝ) (fun j : Fin d ↦ Pi.single j (1 : ℝ))) := by
    ext x; simp [S, affineSimplexTuple]
  exact hvc S (by simp [S]) (hcoe.symm ▸ shattersSet_polynomialSublevelClass_one d)

end BaseCasesAndTightness

end ProbabilityTheory
