module

public import PaperLib.Probability.EmpiricalProcess.L2Bracketing
public import PaperLib.Probability.EmpiricalProcess.PseudoDimension

import PaperLib.Probability.EmpiricalProcess.PolynomialVC
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Linear-Subgraph VC Theory and Bracketing Calculus

Reusable extensions of `PaperLib.Probability.EmpiricalProcess`:

1. **Dudley–Pollard–Cover VC theory for finite-dimensional function spaces**:
   evaluation-surjectivity characterization of `PseudoShatters` on $V \le (\alpha \to \mathbb{R})$
   and $g + V$, Dudley's bounds $\mathrm{Pdim}(g + V) \le \dim_{\mathbb{R}} V$ and VC bounds for
   strict/nonstrict subgraphs and positivity/nonnegativity threshold sets, exact equality
   $\mathrm{Pdim}(g + V) = \dim_{\mathbb{R}} V$ (and $\infty$ if infinite-dimensional), finite
   spans, and covering/Rademacher/deviation corollaries.
2. **$L^1(P)$ and $L^2(P)$ bracketing-preserving calculus**:
   stability of `bracketingNumber` and `bracketingNumberL2` under negation, scaling, addition,
   subtraction, bounded products, `abs`/`max`/`min`, and Lipschitz compositions, with
   Glivenko–Cantelli closure.

## Main declarations

- `ProbabilityTheory.affineShiftClass`, `ProbabilityTheory.nonstrictSubgraphSet`,
  `ProbabilityTheory.nonstrictSubgraphClass`, `ProbabilityTheory.positivitySet`,
  `ProbabilityTheory.nonnegativitySet`, `ProbabilityTheory.positivityClass`,
  `ProbabilityTheory.nonnegativityClass`, `ProbabilityTheory.evalTupleLinearMap`.
- `ProbabilityTheory.pseudoShatters_affineShiftClass_iff_surjective`,
  `ProbabilityTheory.hasPseudoDimLe_affineShiftClass`,
  `ProbabilityTheory.hasVCDimLe_subgraphClass_affineShiftClass`,
  `ProbabilityTheory.hasVCDimLe_nonstrictSubgraphClass_affineShiftClass`,
  `ProbabilityTheory.hasVCDimLe_positivityClass_affineShiftClass`,
  `ProbabilityTheory.hasVCDimLe_nonnegativityClass_affineShiftClass`,
  `ProbabilityTheory.pseudoDim_submodule_eq_finrank`,
  `ProbabilityTheory.pseudoDim_affineShiftClass_eq_finrank`,
  `ProbabilityTheory.pseudoDim_submodule_eq_top_of_not_finiteDimensional`,
  `ProbabilityTheory.hasPseudoDimLe_span_range`, `ProbabilityTheory.hasPseudoDimLe_span_finset`.
- `ProbabilityTheory.bracketingNumber_neg`, `ProbabilityTheory.bracketingNumberL2_neg`,
  `ProbabilityTheory.bracketingNumber_smul_le`, `ProbabilityTheory.bracketingNumberL2_smul_le`,
  `ProbabilityTheory.bracketingNumber_add_le`, `ProbabilityTheory.bracketingNumberL2_add_le`,
  `ProbabilityTheory.bracketingNumber_sub_le`, `ProbabilityTheory.bracketingNumberL2_sub_le`,
  `ProbabilityTheory.bracketingNumber_mul_le`, `ProbabilityTheory.bracketingNumberL2_mul_le`,
  `ProbabilityTheory.bracketingNumber_comp_lipschitz_le`,
  `ProbabilityTheory.bracketingNumberL2_comp_lipschitz_le`,
  `ProbabilityTheory.isGlivenkoCantelli_add_of_bracketing`,
  `ProbabilityTheory.isGlivenkoCantelli_mul_of_bracketing`,
  `ProbabilityTheory.isGlivenkoCantelli_comp_lipschitz_of_bracketing`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Pointwise ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Dudley–Pollard–Cover VC Theory for Finite-Dimensional Function Spaces -/

section LinearSubgraphVC
variable {α : Type*}

/-- Affine translate $g + \mathcal{F} := \{a \mapsto g(a) + f(a) : f \in \mathcal{F}\}$. -/
def affineShiftClass (g : α → ℝ) (ℱ : Set (α → ℝ)) : Set (α → ℝ) :=
  (fun f a ↦ g a + f a) '' ℱ

lemma affineShiftClass_def (g : α → ℝ) (ℱ : Set (α → ℝ)) :
    affineShiftClass g ℱ = (fun f a ↦ g a + f a) '' ℱ := rfl

@[simp, grind =] theorem mem_affineShiftClass_iff {g : α → ℝ} {ℱ : Set (α → ℝ)} {h : α → ℝ} :
    h ∈ affineShiftClass g ℱ ↔ ∃ f ∈ ℱ, (fun a ↦ g a + f a) = h := Iff.rfl

@[simp, grind =] theorem affineShiftClass_empty (g : α → ℝ) :
    affineShiftClass g (∅ : Set (α → ℝ)) = ∅ := by simp [affineShiftClass_def]

@[simp, grind =] theorem affineShiftClass_zero (ℱ : Set (α → ℝ)) :
    affineShiftClass (0 : α → ℝ) ℱ = ℱ := by ext h; simp [affineShiftClass_def]

theorem affineShiftClass_mono (g : α → ℝ) {ℱ 𝒢 : Set (α → ℝ)} (hsub : ℱ ⊆ 𝒢) :
    affineShiftClass g ℱ ⊆ affineShiftClass g 𝒢 := image_mono hsub

/-- Nonstrict subgraph set $\{(a, t) \in \alpha \times \mathbb{R} \mid t \le f(a)\}$ of $f$. -/
def nonstrictSubgraphSet (f : α → ℝ) : Set (α × ℝ) := { p | p.2 ≤ f p.1 }

lemma nonstrictSubgraphSet_def (f : α → ℝ) :
    nonstrictSubgraphSet f = { p : α × ℝ | p.2 ≤ f p.1 } := rfl

@[simp, grind =] theorem mem_nonstrictSubgraphSet_iff {f : α → ℝ} {p : α × ℝ} :
    p ∈ nonstrictSubgraphSet f ↔ p.2 ≤ f p.1 := Iff.rfl

/-- Nonstrict subgraph set family $\{\mathrm{nonstrictSubgraphSet}(f) : f \in \mathcal{F}\}$. -/
def nonstrictSubgraphClass (ℱ : Set (α → ℝ)) : Set (Set (α × ℝ)) :=
  nonstrictSubgraphSet '' ℱ

lemma nonstrictSubgraphClass_def (ℱ : Set (α → ℝ)) :
    nonstrictSubgraphClass ℱ = nonstrictSubgraphSet '' ℱ := rfl

@[simp, grind =] theorem mem_nonstrictSubgraphClass_iff {ℱ : Set (α → ℝ)} {C : Set (α × ℝ)} :
    C ∈ nonstrictSubgraphClass ℱ ↔ ∃ f ∈ ℱ, nonstrictSubgraphSet f = C := Iff.rfl

theorem nonstrictSubgraphSet_mem_nonstrictSubgraphClass {ℱ : Set (α → ℝ)} {f : α → ℝ}
    (hf : f ∈ ℱ) : nonstrictSubgraphSet f ∈ nonstrictSubgraphClass ℱ := ⟨f, hf, rfl⟩

@[simp, grind =] theorem nonstrictSubgraphClass_empty :
    nonstrictSubgraphClass (∅ : Set (α → ℝ)) = ∅ := image_empty nonstrictSubgraphSet

@[simp, grind =] theorem nonstrictSubgraphClass_singleton (f : α → ℝ) :
    nonstrictSubgraphClass ({f} : Set (α → ℝ)) = {nonstrictSubgraphSet f} := by
  simp [nonstrictSubgraphClass_def]

theorem nonstrictSubgraphClass_mono {ℱ 𝒢 : Set (α → ℝ)} (hsub : ℱ ⊆ 𝒢) :
    nonstrictSubgraphClass ℱ ⊆ nonstrictSubgraphClass 𝒢 := image_mono hsub

/-- Positivity threshold set $\{a \in \alpha \mid 0 < f(a)\}$ of $f : \alpha \to \mathbb{R}$. -/
def positivitySet (f : α → ℝ) : Set α := { a | 0 < f a }

lemma positivitySet_def (f : α → ℝ) : positivitySet f = { a | 0 < f a } := rfl

@[simp, grind =] theorem mem_positivitySet_iff {f : α → ℝ} {a : α} :
    a ∈ positivitySet f ↔ 0 < f a := Iff.rfl

/-- Positivity threshold set family $\{\{a \mid 0 < f(a)\} : f \in \mathcal{F}\}$. -/
def positivityClass (ℱ : Set (α → ℝ)) : Set (Set α) := positivitySet '' ℱ

lemma positivityClass_def (ℱ : Set (α → ℝ)) : positivityClass ℱ = positivitySet '' ℱ := rfl

@[simp, grind =] theorem mem_positivityClass_iff {ℱ : Set (α → ℝ)} {C : Set α} :
    C ∈ positivityClass ℱ ↔ ∃ f ∈ ℱ, positivitySet f = C := Iff.rfl

/-- Nonnegativity threshold set $\{a \in \alpha \mid 0 \le f(a)\}$ of $f$. -/
def nonnegativitySet (f : α → ℝ) : Set α := { a | 0 ≤ f a }

lemma nonnegativitySet_def (f : α → ℝ) : nonnegativitySet f = { a | 0 ≤ f a } := rfl

@[simp, grind =] theorem mem_nonnegativitySet_iff {f : α → ℝ} {a : α} :
    a ∈ nonnegativitySet f ↔ 0 ≤ f a := Iff.rfl

/-- Nonnegativity threshold set family $\{\{a \mid 0 \le f(a)\} : f \in \mathcal{F}\}$. -/
def nonnegativityClass (ℱ : Set (α → ℝ)) : Set (Set α) := nonnegativitySet '' ℱ

lemma nonnegativityClass_def (ℱ : Set (α → ℝ)) :
    nonnegativityClass ℱ = nonnegativitySet '' ℱ := rfl

@[simp, grind =] theorem mem_nonnegativityClass_iff {ℱ : Set (α → ℝ)} {C : Set α} :
    C ∈ nonnegativityClass ℱ ↔ ∃ f ∈ ℱ, nonnegativitySet f = C := Iff.rfl

/-- Sample-tuple evaluation linear map $f \mapsto (f(x_i))_{i \in \mathrm{Fin}\,m}$ on a real
subspace $V \le (\alpha \to \mathbb{R})$. -/
def evalTupleLinearMap (V : Submodule ℝ (α → ℝ)) {m : ℕ} (x : Fin m → α) :
    V →ₗ[ℝ] (Fin m → ℝ) where
  toFun f i := f.1 (x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma evalTupleLinearMap_def (V : Submodule ℝ (α → ℝ)) {m : ℕ} (x : Fin m → α) :
    (evalTupleLinearMap V x : V → (Fin m → ℝ)) = fun f i ↦ f.1 (x i) := rfl

@[simp, grind =] theorem evalTupleLinearMap_apply (V : Submodule ℝ (α → ℝ)) {m : ℕ}
    (x : Fin m → α) (f : V) (i : Fin m) : evalTupleLinearMap V x f i = f.1 (x i) := rfl

/-- If `evalTupleLinearMap V x` is not surjective onto $\mathbb{R}^m$, there exists a nonzero
weight vector $c \in \mathbb{R}^m$ annihilating $(f(x_i))_i$ for every $f \in V$. -/
theorem exists_nonzero_annihilating_weights_of_not_surjective (V : Submodule ℝ (α → ℝ))
    {m : ℕ} {x : Fin m → α} (hns : ¬ Function.Surjective (evalTupleLinearMap V x)) :
    ∃ c : Fin m → ℝ, c ≠ 0 ∧ ∀ f ∈ V, ∑ i : Fin m, c i * f (x i) = 0 := by
  let e : (Fin m → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    (EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearEquiv
  let L : V →ₗ[ℝ] EuclideanSpace ℝ (Fin m) := e.toLinearMap.comp (evalTupleLinearMap V x)
  have hrange_ne : LinearMap.range L ≠ ⊤ := fun htop ↦ hns fun v ↦ by
    obtain ⟨f, hf⟩ := (LinearMap.range_eq_top.mp htop) (e v)
    exact ⟨f, e.injective (by simpa [L] using hf)⟩
  have horth_ne : (LinearMap.range L)ᗮ ≠ ⊥ := by
    rwa [ne_eq, Submodule.orthogonal_eq_bot_iff]
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  refine ⟨c.ofLp, fun h0 ↦ hc_ne (WithLp.equiv 2 (Fin m → ℝ) |>.injective h0), fun f hf ↦ ?_⟩
  have hinner := (Submodule.mem_orthogonal' _ _).mp hc_mem _ ⟨⟨f, hf⟩, rfl⟩
  simpa [L, e, PiLp.inner_apply, mul_comm] using hinner

/-- Whenever $V$ is finite-dimensional with $\dim_{\mathbb{R}} V < m$, `evalTupleLinearMap V x`
cannot be surjective onto $\mathbb{R}^m$. -/
theorem not_surjective_evalTupleLinearMap_of_finrank_lt (V : Submodule ℝ (α → ℝ))
    [FiniteDimensional ℝ V] {m : ℕ} (hm : Module.finrank ℝ V < m) (x : Fin m → α) :
    ¬ Function.Surjective (evalTupleLinearMap V x) := by
  intro hsurj
  have htop : LinearMap.range (evalTupleLinearMap V x) = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have h1 : Module.finrank ℝ (LinearMap.range (evalTupleLinearMap V x)) ≤ Module.finrank ℝ V :=
    LinearMap.finrank_range_le _
  have h2 : Module.finrank ℝ (LinearMap.range (evalTupleLinearMap V x)) = m := by
    rw [htop, finrank_top, Module.finrank_fin_fun]
  omega

private lemma sign_inconsistency_of_annihilating (V : Submodule ℝ (α → ℝ)) {m : ℕ}
    (g : α → ℝ) (x : Fin m → α) (y : Fin m → ℝ) {c : Fin m → ℝ} (hc0 : c ≠ 0)
    (hann : ∀ f ∈ V, ∑ i : Fin m, c i * f (x i) = 0) :
    (∃ γ : Fin m → Bool, ∀ f ∈ V, ¬ ∀ i : Fin m, (y i < g (x i) + f (x i)) ↔ γ i = true) ∧
      (∃ γ : Fin m → Bool, ∀ f ∈ V, ¬ ∀ i : Fin m, (y i ≤ g (x i) + f (x i)) ↔ γ i = true) := by
  have hstrict (w : Fin m → ℝ) (hws : ∑ i, w i * (g (x i) - y i) ≤ 0)
      (hw_ann : ∀ f ∈ V, ∑ i, w i * f (x i) = 0)
      (hex : ∑ i, w i * (g (x i) - y i) < 0 ∨ ∃ i₀, 0 < w i₀) :
      ∀ f ∈ V, ¬ ∀ i : Fin m, (y i < g (x i) + f (x i)) ↔ decide (0 < w i) = true := by
    intro f hf hiff
    have hnn : ∀ i : Fin m, 0 ≤ w i * ((g (x i) - y i) + f (x i)) := fun i ↦ by
      rcases lt_trichotomy (w i) 0 with hlt | heq | hgt
      · have hle : g (x i) + f (x i) ≤ y i :=
          not_lt.mp (by simpa [hlt.not_gt] using (hiff i).not)
        exact mul_nonneg_of_nonpos_of_nonpos hlt.le (by linarith)
      · simp [heq]
      · have hgt' : y i < g (x i) + f (x i) := (hiff i).mpr (decide_eq_true hgt)
        exact mul_nonneg hgt.le (by linarith)
    have hsum_eq : ∑ i, w i * ((g (x i) - y i) + f (x i)) = ∑ i, w i * (g (x i) - y i) := by
      simp_rw [mul_add, Finset.sum_add_distrib, hw_ann f hf, add_zero]
    rcases hex with hlt | ⟨i₀, hwi₀⟩
    · linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hnn i]
    · have hterm_pos : 0 < w i₀ * ((g (x i₀) - y i₀) + f (x i₀)) :=
        mul_pos hwi₀ (by linarith [(hiff i₀).mpr (decide_eq_true hwi₀)])
      linarith [Finset.sum_pos' (fun i _ ↦ hnn i) ⟨i₀, Finset.mem_univ _, hterm_pos⟩]
  have hnonstrict (w : Fin m → ℝ) (hws : ∑ i, w i * (g (x i) - y i) ≤ 0)
      (hw_ann : ∀ f ∈ V, ∑ i, w i * f (x i) = 0)
      (hex : ∑ i, w i * (g (x i) - y i) < 0 ∨ ∃ i₀, w i₀ < 0)
      (γ : Fin m → Bool) (hγ : ∀ i, γ i = true ↔ 0 < w i) :
      ∀ f ∈ V, ¬ ∀ i : Fin m, (y i ≤ g (x i) + f (x i)) ↔ γ i = true := by
    intro f hf hiff
    have hnn : ∀ i : Fin m, 0 ≤ w i * ((g (x i) - y i) + f (x i)) := fun i ↦ by
      rcases lt_trichotomy (w i) 0 with hlt | heq | hgt
      · have hlt' : g (x i) + f (x i) < y i :=
          not_le.mp (by simpa [(hγ i).not.mpr hlt.not_gt] using (hiff i).not)
        exact mul_nonneg_of_nonpos_of_nonpos hlt.le (by linarith)
      · simp [heq]
      · have hle : y i ≤ g (x i) + f (x i) := (hiff i).mpr ((hγ i).mpr hgt)
        exact mul_nonneg hgt.le (by linarith)
    have hsum_eq : ∑ i, w i * ((g (x i) - y i) + f (x i)) = ∑ i, w i * (g (x i) - y i) := by
      simp_rw [mul_add, Finset.sum_add_distrib, hw_ann f hf, add_zero]
    rcases hex with hlt | ⟨i₀, hwi₀⟩
    · linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hnn i]
    · have hlt' : g (x i₀) + f (x i₀) < y i₀ :=
        not_le.mp (by simpa [(hγ i₀).not.mpr hwi₀.not_gt] using (hiff i₀).not)
      have hterm_pos : 0 < w i₀ * ((g (x i₀) - y i₀) + f (x i₀)) :=
        mul_pos_of_neg_of_neg hwi₀ (by linarith)
      linarith [Finset.sum_pos' (fun i _ ↦ hnn i) ⟨i₀, Finset.mem_univ _, hterm_pos⟩]
  let s : ℝ := ∑ i : Fin m, c i * (g (x i) - y i)
  rcases eq_or_ne s 0 with hs | hs
  · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, c i₀ ≠ 0 := by by_contra! hall; exact hc0 (funext hall)
    rcases lt_or_gt_of_ne hi₀ with hi | hi
    · have hw_ann : ∀ f ∈ V, ∑ i, (-c) i * f (x i) = 0 := fun f hf ↦ by
        simp [Finset.sum_neg_distrib, hann f hf]
      have hws_eq : ∑ i, (-c) i * (g (x i) - y i) = 0 := by
        simpa [Finset.sum_neg_distrib, s] using neg_eq_zero.mpr hs
      have hnn_ann : ∀ f ∈ V, ∑ i, (- -c) i * f (x i) = 0 := by simpa using hann
      have hnn_eq : ∑ i, (- -c) i * (g (x i) - y i) = 0 := by simpa [s] using hs
      refine ⟨⟨fun i ↦ decide (0 < (-c) i),
          hstrict (-c) hws_eq.le hw_ann (Or.inr ⟨i₀, by simpa using hi⟩)⟩,
        ⟨fun i ↦ decide (0 < (- -c) i), hnonstrict (- -c) hnn_eq.le hnn_ann
          (Or.inr ⟨i₀, by simpa using hi⟩) _ (by simp)⟩⟩
    · have hneg_ann : ∀ f ∈ V, ∑ i, (-c) i * f (x i) = 0 := fun f hf ↦ by
        simp [Finset.sum_neg_distrib, hann f hf]
      have hneg_s : ∑ i, (-c) i * (g (x i) - y i) = 0 := by
        simpa [Finset.sum_neg_distrib, s] using neg_eq_zero.mpr hs
      refine ⟨⟨fun i ↦ decide (0 < c i), hstrict c hs.le hann (Or.inr ⟨i₀, hi⟩)⟩,
        ⟨fun i ↦ decide (0 < (-c) i), hnonstrict (-c) hneg_s.le hneg_ann
          (Or.inr ⟨i₀, by simpa using hi⟩) _ (by simp)⟩⟩
  · rcases lt_or_gt_of_ne hs with hlt | hgt
    · exact ⟨⟨fun i ↦ decide (0 < c i), hstrict c hlt.le hann (Or.inl hlt)⟩,
        ⟨fun i ↦ decide (0 < c i), hnonstrict c hlt.le hann (Or.inl hlt) _ (by simp)⟩⟩
    · have hw_ann : ∀ f ∈ V, ∑ i, (-c) i * f (x i) = 0 := fun f hf ↦ by
        simp [Finset.sum_neg_distrib, hann f hf]
      have hws_lt : ∑ i, (-c) i * (g (x i) - y i) < 0 := by
        simpa [Finset.sum_neg_distrib, s] using neg_lt_zero.mpr hgt
      exact ⟨⟨fun i ↦ decide (0 < (-c) i), hstrict (-c) hws_lt.le hw_ann (Or.inl hws_lt)⟩,
        ⟨fun i ↦ decide (0 < (-c) i), hnonstrict (-c) hws_lt.le hw_ann (Or.inl hws_lt) _ (by simp)⟩⟩

/-- Exact characterization of pseudo-shattering for affine translates $g + V$. -/
theorem pseudoShatters_affineShiftClass_iff_surjective (V : Submodule ℝ (α → ℝ)) (g : α → ℝ)
    {m : ℕ} (x : Fin m → α) (y : Fin m → ℝ) :
    PseudoShatters (affineShiftClass g (V : Set (α → ℝ))) x y ↔
      Function.Surjective (evalTupleLinearMap V x) := by
  refine ⟨fun hshat ↦ ?_, fun hsurj γ ↦ ?_⟩
  · by_contra hns
    obtain ⟨c, hc0, hann⟩ := exists_nonzero_annihilating_weights_of_not_surjective V hns
    obtain ⟨γ, hnot⟩ := (sign_inconsistency_of_annihilating V g x y hc0 hann).1
    obtain ⟨_, ⟨f, hf, rfl⟩, hiff⟩ := hshat γ
    exact hnot f hf hiff
  · obtain ⟨f, hf⟩ := hsurj fun i ↦ y i - g (x i) + if γ i = true then 1 else 0
    refine ⟨fun a ↦ g a + f.1 a, ⟨f.1, f.2, rfl⟩, fun i ↦ ?_⟩
    have hi : f.1 (x i) = y i - g (x i) + if γ i = true then 1 else 0 := congrFun hf i
    cases hγ : γ i <;> simp [hi, hγ]; linarith

/-- Exact characterization of pseudo-shattering for a real subspace $V \le (\alpha \to \mathbb{R})$.
-/
theorem pseudoShatters_submodule_iff_surjective (V : Submodule ℝ (α → ℝ)) {m : ℕ}
    (x : Fin m → α) (y : Fin m → ℝ) :
    PseudoShatters (V : Set (α → ℝ)) x y ↔ Function.Surjective (evalTupleLinearMap V x) := by
  simpa using pseudoShatters_affineShiftClass_iff_surjective V 0 x y

/-- **Dudley's VC subgraph theorem (dimension-bound form)** for affine translates $g + V$. -/
theorem hasPseudoDimLe_affineShiftClass_of_finrank_le (V : Submodule ℝ (α → ℝ))
    [FiniteDimensional ℝ V] (g : α → ℝ) {d : ℕ} (hd : Module.finrank ℝ V ≤ d) :
    HasPseudoDimLe (affineShiftClass g (V : Set (α → ℝ))) d :=
  hasPseudoDimLe_iff.mpr fun x y hshat ↦
    not_surjective_evalTupleLinearMap_of_finrank_lt V (Nat.lt_succ_of_le hd) x
      ((pseudoShatters_affineShiftClass_iff_surjective V g x y).mp hshat)

/-- **Dudley's VC subgraph theorem** for affine translates $g + V$. -/
theorem hasPseudoDimLe_affineShiftClass (V : Submodule ℝ (α → ℝ)) [FiniteDimensional ℝ V]
    (g : α → ℝ) : HasPseudoDimLe (affineShiftClass g (V : Set (α → ℝ))) (Module.finrank ℝ V) :=
  hasPseudoDimLe_affineShiftClass_of_finrank_le V g le_rfl

/-- VC dimension bound for `subgraphClass (affineShiftClass g V)`. -/
theorem hasVCDimLe_subgraphClass_affineShiftClass (V : Submodule ℝ (α → ℝ))
    [FiniteDimensional ℝ V] (g : α → ℝ) :
    HasVCDimLe (subgraphClass (affineShiftClass g (V : Set (α → ℝ)))) (Module.finrank ℝ V) :=
  hasPseudoDimLe_affineShiftClass V g

/-- VC dimension bound for `subgraphClass V`. -/
theorem hasVCDimLe_subgraphClass_submodule (V : Submodule ℝ (α → ℝ)) [FiniteDimensional ℝ V] :
    HasVCDimLe (subgraphClass (V : Set (α → ℝ))) (Module.finrank ℝ V) :=
  hasPseudoDimLe_submodule V

private lemma not_shatters_of_sign_inconsistency {β : Type*} {𝒞 : Set (Set β)} {d : ℕ}
    {S : Finset β} (hS : S.card = d + 1)
    (hfail : ∀ (e : Fin (d + 1) ≃ S), ∃ γ : Fin (d + 1) → Bool,
      ∀ C ∈ 𝒞, ¬ ∀ i : Fin (d + 1), (e i).1 ∈ C ↔ γ i = true) :
    ¬ ShattersSet 𝒞 (S : Set β) := fun hshat ↦ by
  let e : Fin (d + 1) ≃ S := (Fintype.equivFinOfCardEq (by simpa using hS)).symm
  obtain ⟨γ, hnot⟩ := hfail e
  let T : Set β := { b | b ∈ (S : Set β) ∧ ∃ i, (e i).1 = b ∧ γ i = true }
  obtain ⟨C, hC, hEq⟩ := hshat (show T ⊆ (S : Set β) from fun _ hb ↦ hb.1)
  refine hnot C hC fun i ↦ ⟨fun hmem ↦ ?_, fun htrue ↦ ?_⟩
  · have hm : (e i).1 ∈ (S : Set β) ∩ C := ⟨(e i).2, hmem⟩
    rw [hEq] at hm
    obtain ⟨j, hj, hγj⟩ := hm.2
    exact (e.injective (Subtype.ext hj)) ▸ hγj
  · have hm : (e i).1 ∈ T := ⟨(e i).2, i, rfl, htrue⟩
    rw [← hEq] at hm
    exact hm.2

/-- **Dudley's VC theorem for nonstrict subgraphs** $\{(a, t) \mid t \le g(a) + f(a)\}$ ($f \in V$).
-/
theorem hasVCDimLe_nonstrictSubgraphClass_affineShiftClass (V : Submodule ℝ (α → ℝ))
    [FiniteDimensional ℝ V] (g : α → ℝ) :
    HasVCDimLe (nonstrictSubgraphClass (affineShiftClass g (V : Set (α → ℝ))))
      (Module.finrank ℝ V) := fun S hS ↦
  not_shatters_of_sign_inconsistency hS fun e ↦ by
    let x : Fin (Module.finrank ℝ V + 1) → α := fun i ↦ (e i).1.1
    let y : Fin (Module.finrank ℝ V + 1) → ℝ := fun i ↦ (e i).1.2
    have hns := not_surjective_evalTupleLinearMap_of_finrank_lt V (Nat.lt_succ_self _) x
    obtain ⟨c, hc0, hann⟩ := exists_nonzero_annihilating_weights_of_not_surjective V hns
    obtain ⟨γ, hnot⟩ := (sign_inconsistency_of_annihilating V g x y hc0 hann).2
    refine ⟨γ, fun C hC ↦ ?_⟩
    obtain ⟨_, ⟨f, hf, rfl⟩, rfl⟩ := mem_nonstrictSubgraphClass_iff.mp hC
    exact hnot f hf

/-- VC dimension bound for `nonstrictSubgraphClass V`. -/
theorem hasVCDimLe_nonstrictSubgraphClass_submodule (V : Submodule ℝ (α → ℝ))
    [FiniteDimensional ℝ V] :
    HasVCDimLe (nonstrictSubgraphClass (V : Set (α → ℝ))) (Module.finrank ℝ V) := by
  simpa using hasVCDimLe_nonstrictSubgraphClass_affineShiftClass V 0

/-- **Cover's VC theorem for positivity sets** $\{\{a \mid 0 < g(a) + f(a)\} : f \in V\}$. -/
theorem hasVCDimLe_positivityClass_affineShiftClass (V : Submodule ℝ (α → ℝ))
    [FiniteDimensional ℝ V] (g : α → ℝ) :
    HasVCDimLe (positivityClass (affineShiftClass g (V : Set (α → ℝ))))
      (Module.finrank ℝ V) := fun S hS ↦
  not_shatters_of_sign_inconsistency hS fun e ↦ by
    let x : Fin (Module.finrank ℝ V + 1) → α := fun i ↦ (e i).1
    have hns := not_surjective_evalTupleLinearMap_of_finrank_lt V (Nat.lt_succ_self _) x
    obtain ⟨c, hc0, hann⟩ := exists_nonzero_annihilating_weights_of_not_surjective V hns
    obtain ⟨γ, hnot⟩ := (sign_inconsistency_of_annihilating V g x 0 hc0 hann).1
    refine ⟨γ, fun C hC ↦ ?_⟩
    obtain ⟨_, ⟨f, hf, rfl⟩, rfl⟩ := mem_positivityClass_iff.mp hC
    exact hnot f hf

/-- VC dimension bound for `positivityClass V`. -/
theorem hasVCDimLe_positivityClass_submodule (V : Submodule ℝ (α → ℝ)) [FiniteDimensional ℝ V] :
    HasVCDimLe (positivityClass (V : Set (α → ℝ))) (Module.finrank ℝ V) := by
  simpa using hasVCDimLe_positivityClass_affineShiftClass V 0

/-- **Cover's VC theorem for nonnegativity sets** $\{\{a \mid 0 \le g(a) + f(a)\} : f \in V\}$. -/
theorem hasVCDimLe_nonnegativityClass_affineShiftClass (V : Submodule ℝ (α → ℝ))
    [FiniteDimensional ℝ V] (g : α → ℝ) :
    HasVCDimLe (nonnegativityClass (affineShiftClass g (V : Set (α → ℝ))))
      (Module.finrank ℝ V) := fun S hS ↦
  not_shatters_of_sign_inconsistency hS fun e ↦ by
    let x : Fin (Module.finrank ℝ V + 1) → α := fun i ↦ (e i).1
    have hns := not_surjective_evalTupleLinearMap_of_finrank_lt V (Nat.lt_succ_self _) x
    obtain ⟨c, hc0, hann⟩ := exists_nonzero_annihilating_weights_of_not_surjective V hns
    obtain ⟨γ, hnot⟩ := (sign_inconsistency_of_annihilating V g x 0 hc0 hann).2
    refine ⟨γ, fun C hC ↦ ?_⟩
    obtain ⟨_, ⟨f, hf, rfl⟩, rfl⟩ := mem_nonnegativityClass_iff.mp hC
    exact hnot f hf

/-- VC dimension bound for `nonnegativityClass V`. -/
theorem hasVCDimLe_nonnegativityClass_submodule (V : Submodule ℝ (α → ℝ))
    [FiniteDimensional ℝ V] :
    HasVCDimLe (nonnegativityClass (V : Set (α → ℝ))) (Module.finrank ℝ V) := by
  simpa using hasVCDimLe_nonnegativityClass_affineShiftClass V 0

/-- Every finite-dimensional subspace $V \le (\alpha \to \mathbb{R})$ admits a $(\dim_{\mathbb{R}}
V)$-tuple $x$ on which `evalTupleLinearMap V x` is surjective. -/
theorem exists_surjective_evalTupleLinearMap :
    ∀ (d : ℕ) (V : Submodule ℝ (α → ℝ)) [FiniteDimensional ℝ V], Module.finrank ℝ V = d →
      ∃ x : Fin d → α, Function.Surjective (evalTupleLinearMap V x)
  | 0, V, _, _ => ⟨Fin.elim0, fun v ↦ ⟨0, funext fun i ↦ i.elim0⟩⟩
  | d + 1, V, hfin, hdim => by
    have hpos : 0 < Module.finrank ℝ V := by omega
    obtain ⟨⟨f₀, hf₀⟩, hf₀_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    have hf₀_fun : f₀ ≠ 0 := fun h ↦ hf₀_ne (Subtype.ext h)
    obtain ⟨a₀, ha₀⟩ : ∃ a₀ : α, f₀ a₀ ≠ 0 := by
      by_contra! hall; exact hf₀_fun (funext hall)
    let ev₀ : V →ₗ[ℝ] ℝ :=
      { toFun := fun f ↦ f.1 a₀, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let K : Submodule ℝ V := LinearMap.ker ev₀
    have hev₀_top : LinearMap.range ev₀ = ⊤ :=
      Submodule.eq_top_iff'.mpr fun r ↦ ⟨(r / f₀ a₀) • ⟨f₀, hf₀⟩, by simp [ev₀, ha₀]⟩
    have hK_dim : Module.finrank ℝ K = d := by
      have hrn := ev₀.finrank_range_add_finrank_ker
      rw [hev₀_top, finrank_top, Module.finrank_self, hdim] at hrn
      dsimp [K]; omega
    let K' : Submodule ℝ (α → ℝ) := K.map V.subtype
    have hK'_equiv : K ≃ₗ[ℝ] K' := Submodule.equivMapOfInjective V.subtype V.subtype_injective K
    have hK'_fin : FiniteDimensional ℝ K' := LinearEquiv.finiteDimensional hK'_equiv
    have hK'_dim : Module.finrank ℝ K' = d := hK'_equiv.finrank_eq.symm.trans hK_dim
    obtain ⟨x', hx'⟩ := exists_surjective_evalTupleLinearMap d K' hK'_dim
    refine ⟨Fin.cons a₀ x', fun v ↦ ?_⟩
    let h : V := (v 0 / f₀ a₀) • ⟨f₀, hf₀⟩
    have hh0 : h.1 a₀ = v 0 := by simp [h, ha₀]
    obtain ⟨⟨g, hg_mem⟩, hg_eq⟩ := hx' fun i : Fin d ↦ v i.succ - h.1 (x' i)
    obtain ⟨g', hg'K, hg'eq⟩ := (Submodule.mem_map).mp hg_mem
    have hg_a0 : g a₀ = 0 := by
      have hk := LinearMap.mem_ker.mp (show g' ∈ LinearMap.ker ev₀ from hg'K)
      simpa [ev₀, ← hg'eq] using hk
    refine ⟨h + ⟨g, V.map_subtype_le K hg_mem⟩, funext fun i ↦ ?_⟩
    cases i using Fin.cases with
    | zero => simp [hh0, hg_a0]
    | succ j =>
      have hj : g (x' j) = v j.succ - h.1 (x' j) := congrFun hg_eq j
      simp [hj]

/-- Any $m$-tuple on which `evalTupleLinearMap V x` is surjective witnesses $m \le
\mathrm{Pdim}(V)$. -/
theorem le_pseudoDim_of_surjective_evalTupleLinearMap (V : Submodule ℝ (α → ℝ)) (g : α → ℝ)
    {m : ℕ} {x : Fin m → α} (hsurj : Function.Surjective (evalTupleLinearMap V x)) :
    (m : ℕ∞) ≤ pseudoDim (affineShiftClass g (V : Set (α → ℝ))) :=
  le_pseudoDim_of_pseudoShatters
    ((pseudoShatters_affineShiftClass_iff_surjective V g x 0).mpr hsurj)

/-- **Exact pseudo-dimension equality** for finite-dimensional subspaces:
$\mathrm{Pdim}(V) = \dim_{\mathbb{R}} V$. -/
@[simp] theorem pseudoDim_submodule_eq_finrank (V : Submodule ℝ (α → ℝ)) [FiniteDimensional ℝ V] :
    pseudoDim (V : Set (α → ℝ)) = Module.finrank ℝ V := by
  obtain ⟨x, hx⟩ := exists_surjective_evalTupleLinearMap (Module.finrank ℝ V) V rfl
  refine le_antisymm (pseudoDim_le_iff_hasPseudoDimLe.mpr (hasPseudoDimLe_submodule V)) ?_
  simpa using le_pseudoDim_of_surjective_evalTupleLinearMap V 0 hx

/-- **Exact pseudo-dimension equality** for affine translates $g + V$:
$\mathrm{Pdim}(g + V) = \dim_{\mathbb{R}} V$. -/
@[simp] theorem pseudoDim_affineShiftClass_eq_finrank (V : Submodule ℝ (α → ℝ))
    [FiniteDimensional ℝ V] (g : α → ℝ) :
    pseudoDim (affineShiftClass g (V : Set (α → ℝ))) = Module.finrank ℝ V := by
  obtain ⟨x, hx⟩ := exists_surjective_evalTupleLinearMap (Module.finrank ℝ V) V rfl
  exact le_antisymm (pseudoDim_le_iff_hasPseudoDimLe.mpr (hasPseudoDimLe_affineShiftClass V g))
    (le_pseudoDim_of_surjective_evalTupleLinearMap V g hx)

/-- Exact pseudo-dimension equality whenever $\dim_{\mathbb{R}} V \le d$ and $V$ separates $d$
points surjectively. -/
theorem pseudoDim_submodule_eq_of_surjective (V : Submodule ℝ (α → ℝ)) [FiniteDimensional ℝ V]
    {d : ℕ} (hd : Module.finrank ℝ V ≤ d) {x : Fin d → α}
    (hx : Function.Surjective (evalTupleLinearMap V x)) :
    pseudoDim (V : Set (α → ℝ)) = d :=
  le_antisymm (pseudoDim_le_iff_hasPseudoDimLe.mpr ((hasPseudoDimLe_submodule V).mono_dim hd))
    (by simpa using le_pseudoDim_of_surjective_evalTupleLinearMap V 0 hx)

/-- **Dichotomy sharpness**: every infinite-dimensional subspace $V \le (\alpha \to \mathbb{R})$
has infinite pseudo-dimension $\mathrm{Pdim}(V) = \infty$. -/
theorem pseudoDim_submodule_eq_top_of_not_finiteDimensional (V : Submodule ℝ (α → ℝ))
    (hinf : ¬ FiniteDimensional ℝ V) : pseudoDim (V : Set (α → ℝ)) = ⊤ := by
  by_contra hne
  let n : ℕ := (pseudoDim (V : Set (α → ℝ))).toNat + 1
  have hrank : (n : Cardinal) ≤ Module.rank ℝ V := by
    by_contra! hlt
    exact hinf (Module.rank_lt_aleph0_iff.mp (hlt.trans Cardinal.natCast_lt_aleph0))
  obtain ⟨s, hs⟩ := exists_linearIndependent_of_le_rank (R := ℝ) (M := V) hrank
  let W : Submodule ℝ (α → ℝ) := Submodule.span ℝ (Set.range fun i : Fin n ↦ (s i : α → ℝ))
  have hWV : (W : Set (α → ℝ)) ⊆ V := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (s i).2)
  have hW_fin : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite _ (Set.finite_range _)
  have hs' : LinearIndependent ℝ (fun i : Fin n ↦ ((s i : α → ℝ))) := by
    simpa [Function.comp_def] using
      (LinearMap.linearIndependent_iff V.subtype (LinearMap.ker_eq_bot.mpr V.subtype_injective)).mpr
        hs
  have hW_dim : Module.finrank ℝ W = n := by simpa [W] using finrank_span_eq_card hs'
  have hle : (n : ℕ∞) ≤ pseudoDim (V : Set (α → ℝ)) :=
    (by rw [← hW_dim, ← pseudoDim_submodule_eq_finrank W] : (n : ℕ∞) = _).le.trans
      (pseudoDim_mono hWV)
  have hlt : pseudoDim (V : Set (α → ℝ)) < (n : ℕ∞) := by
    rw [← ENat.natCast_toNat hne]; exact_mod_cast Nat.lt_succ_self _
  exact hlt.not_ge hle

/-- Finite-indexed span specialization: $\mathrm{Pdim}(\mathrm{span}_{\mathbb{R}}\{b_i\}) \le
|\iota|$. -/
theorem hasPseudoDimLe_span_range {ι : Type*} [Fintype ι] (b : ι → α → ℝ) :
    HasPseudoDimLe (Submodule.span ℝ (Set.range b) : Set (α → ℝ)) (Fintype.card ι) := by
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range b)) :=
    FiniteDimensional.span_of_finite _ (Set.finite_range b)
  exact (hasPseudoDimLe_submodule _).mono_dim (finrank_range_le_card b)

/-- Affine-shift specialization for finite-indexed spans. -/
theorem hasPseudoDimLe_affineShiftClass_span_range {ι : Type*} [Fintype ι] (g : α → ℝ)
    (b : ι → α → ℝ) :
    HasPseudoDimLe (affineShiftClass g (Submodule.span ℝ (Set.range b) : Set (α → ℝ)))
      (Fintype.card ι) := by
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range b)) :=
    FiniteDimensional.span_of_finite _ (Set.finite_range b)
  exact (hasPseudoDimLe_affineShiftClass _ g).mono_dim (finrank_range_le_card b)

/-- `Finset`-span specialization: $\mathrm{Pdim}(\mathrm{span}_{\mathbb{R}} B) \le |B|$. -/
theorem hasPseudoDimLe_span_finset (B : Finset (α → ℝ)) :
    HasPseudoDimLe (Submodule.span ℝ (B : Set (α → ℝ)) : Set (α → ℝ)) B.card := by
  have : FiniteDimensional ℝ (Submodule.span ℝ (B : Set (α → ℝ))) :=
    FiniteDimensional.span_of_finite _ B.finite_toSet
  exact (hasPseudoDimLe_submodule _).mono_dim (finrank_span_finset_le_card B)

/-- Finite-set span specialization: $\mathrm{Pdim}(\mathrm{span}_{\mathbb{R}} S) \le
\mathrm{ncard}(S)$. -/
theorem hasPseudoDimLe_span_finite {S : Set (α → ℝ)} (hS : S.Finite) :
    HasPseudoDimLe (Submodule.span ℝ S : Set (α → ℝ)) S.ncard := by
  have : FiniteDimensional ℝ (Submodule.span ℝ S) := FiniteDimensional.span_of_finite _ hS
  exact (hasPseudoDimLe_submodule _).mono_dim (finrank_span_le_ncard S hS)

section Corollaries
variable {V : Submodule ℝ (α → ℝ)} [FiniteDimensional ℝ V] {g : α → ℝ}

/-- Uniform polynomial $L^\infty$ covering bound for any bounded subset $\mathcal{F} \subseteq
g + V$. -/
theorem uniformLinfCoveringNumber_le_add_one_pow_of_subset_affineShiftClass
    {ℱ : Set (α → ℝ)} (hsub : ℱ ⊆ affineShiftClass g (V : Set (α → ℝ))) {B : ℝ}
    (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B) {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) (n : ℕ) :
    uniformLinfCoveringNumber ε ℱ n ≤
      ((n * ⌊2 * B / (ε : ℝ)⌋₊ + 1) ^ Module.finrank ℝ V : ℕ) :=
  ((hasPseudoDimLe_affineShiftClass V g).mono_left hsub).uniformLinfCoveringNumber_le_add_one_pow
    hbdd hε n

/-- Uniform exponential-ratio $L^\infty$ covering bound for $\mathcal{F} \subseteq g + V$. -/
theorem uniformLinfCoveringNumber_le_exp_mul_div_pow_of_subset_affineShiftClass
    {ℱ : Set (α → ℝ)} (hsub : ℱ ⊆ affineShiftClass g (V : Set (α → ℝ))) {B : ℝ}
    (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B) (hd : 1 ≤ Module.finrank ℝ V)
    {n : ℕ} (hdn : Module.finrank ℝ V ≤ n) {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) (hεB : (ε : ℝ) ≤ 2 * B) :
    ((uniformLinfCoveringNumber ε ℱ n).toNat : ℝ) ≤
      (2 * Real.exp 1 * (n : ℝ) * B / ((ε : ℝ) * (Module.finrank ℝ V : ℝ))) ^
        Module.finrank ℝ V :=
  ((hasPseudoDimLe_affineShiftClass V g).mono_left
    hsub).uniformLinfCoveringNumber_le_exp_mul_div_pow hbdd hd hdn hε hεB

/-- Empirical Rademacher covering bound for bounded $\mathcal{F} \subseteq g + V$. -/
theorem absEmpiricalRademacherComplexity_le_of_subset_affineShiftClass {n : ℕ} [NeZero n]
    {ℱ : Set (α → ℝ)} (hsub : ℱ ⊆ affineShiftClass g (V : Set (α → ℝ))) {B : ℝ}
    (hB : 0 ≤ B) (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B) {ε : ℝ≥0} (hε : 0 < (ε : ℝ))
    (x : Fin n → α) :
    absEmpiricalRademacherComplexity ℱ x ≤
      (ε : ℝ) + B * √(2 * Real.log (2 * ((Metric.coveringNumber ε (evalSet ℱ x)).toNat : ℝ)) /
        (n : ℝ)) := by
  simpa using absEmpiricalRademacherComplexity_le_of_coveringNumber_evalSet x hB
    (fun f hf i ↦ hbdd f hf (x i))
    (((hasPseudoDimLe_affineShiftClass V g).mono_left hsub).coveringNumber_evalSet_ne_top
      hbdd hε x)

/-- Expected uniform deviation bound over bounded loss compositions on $\mathcal{F} \subseteq
g + V$. -/
theorem integral_empiricalSupDiscrepancy_lossClass_le_of_subset_affineShiftClass {β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (P : Measure (α × β)) [IsProbabilityMeasure P]
    {ℱ : Set (α → ℝ)} (hsub : ℱ ⊆ affineShiftClass g (V : Set (α → ℝ))) (hcount : ℱ.Countable)
    {B L M : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B) {loss : ℝ → β → ℝ}
    (hmeas : ∀ f ∈ ℱ, Measurable fun p : α × β ↦ loss (f p.1) p.2) (hL : 0 ≤ L)
    (hlip : ∀ b y₁ y₂, |loss y₁ b - loss y₂ b| ≤ L * |y₁ - y₂|) (hM : 0 ≤ M)
    (hloss_rng : ∀ f ∈ ℱ, ∀ p : α × β, 0 ≤ loss (f p.1) p.2 ∧ loss (f p.1) p.2 ≤ M)
    (hd : 1 ≤ Module.finrank ℝ V) {n : ℕ} (hdn : Module.finrank ℝ V ≤ n) {ε : ℝ≥0}
    (hε : 0 < (ε : ℝ)) (hεB : (ε : ℝ) ≤ 2 * B) :
    ∫ z : Fin n → α × β, empiricalSupDiscrepancy P (lossClass loss ℱ) z
        ∂Measure.pi (fun _ : Fin n ↦ P) ≤
      2 * (L * (ε : ℝ) + M * √((Module.finrank ℝ V : ℝ) *
        Real.log (2 * Real.exp 1 * (n : ℝ) * B / ((ε : ℝ) * (Module.finrank ℝ V : ℝ))) /
        (n : ℝ))) :=
  ((hasPseudoDimLe_affineShiftClass V g).mono_left
    hsub).integral_empiricalSupDiscrepancy_lossClass_le P hcount hbdd hmeas hL hlip hM hloss_rng hd
      hdn hε hεB

/-- High-probability uniform deviation bound over bounded loss compositions on
$\mathcal{F} \subseteq g + V$. -/
theorem measureReal_empiricalSupDiscrepancy_lossClass_ge_le_of_subset_affineShiftClass {β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (P : Measure (α × β)) [IsProbabilityMeasure P]
    {ℱ : Set (α → ℝ)} (hsub : ℱ ⊆ affineShiftClass g (V : Set (α → ℝ))) (hcount : ℱ.Countable)
    {B L M δ : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B) {loss : ℝ → β → ℝ}
    (hmeas : ∀ f ∈ ℱ, Measurable fun p : α × β ↦ loss (f p.1) p.2) (hL : 0 ≤ L)
    (hlip : ∀ b y₁ y₂, |loss y₁ b - loss y₂ b| ≤ L * |y₁ - y₂|) (hM : 0 < M)
    (hloss_rng : ∀ f ∈ ℱ, ∀ p : α × β, 0 ≤ loss (f p.1) p.2 ∧ loss (f p.1) p.2 ≤ M)
    (hd : 1 ≤ Module.finrank ℝ V) {n : ℕ} (hdn : Module.finrank ℝ V ≤ n) {ε : ℝ≥0}
    (hε : 0 < (ε : ℝ)) (hεB : (ε : ℝ) ≤ 2 * B) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (Measure.pi fun _ : Fin n ↦ P).real { z : Fin n → α × β |
      2 * (L * (ε : ℝ) + M * √((Module.finrank ℝ V : ℝ) *
        Real.log (2 * Real.exp 1 * (n : ℝ) * B / ((ε : ℝ) * (Module.finrank ℝ V : ℝ))) /
        (n : ℝ))) + M * √(Real.log (1 / δ) / (2 * (n : ℝ))) ≤
          empiricalSupDiscrepancy P (lossClass loss ℱ) z } ≤ δ :=
  ((hasPseudoDimLe_affineShiftClass V g).mono_left
    hsub).measureReal_empiricalSupDiscrepancy_lossClass_ge_le P hcount hbdd hmeas hL hlip hM
      hloss_rng hd hdn hε hεB hδ0 hδ1

end Corollaries

/-- Glivenko–Cantelli theorem for any countable measurable subfamily of positivity threshold sets
on $g + V$. -/
theorem isGlivenkoCantelli_indicatorClass_positivityClass_of_countable [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] (V : Submodule ℝ (α → ℝ)) [FiniteDimensional ℝ V]
    (g : α → ℝ) {𝒞 : Set (Set α)} (hsub : 𝒞 ⊆ positivityClass (affineShiftClass g (V : Set _)))
    (hcount : 𝒞.Countable) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) :
    IsGlivenkoCantelli P (indicatorClass 𝒞) :=
  ((hasVCDimLe_positivityClass_affineShiftClass V g).mono_left
    hsub).isGlivenkoCantelli_indicatorClass P hcount hmeas

end LinearSubgraphVC

/-! ### 2. $L^1(P)$ and $L^2(P)$ Bracketing-Preserving Operations -/

section BracketingCalculusOps
variable {α : Type*} [MeasurableSpace α]

private lemma l1_map_le {P : Measure α} {ε ε' : ℝ} {ℱ ℱ' : Set (α → ℝ)}
    (mapP : (α → ℝ) × (α → ℝ) → (α → ℝ) × (α → ℝ))
    (h1 : ∀ {B}, IsBracketingCover P ε ℱ B → ∀ p ∈ B, IsL1Bracket P ε' (mapP p).1 (mapP p).2)
    (h2 : ∀ {B}, IsBracketingCover P ε ℱ B → ∀ f' ∈ ℱ', ∃ p ∈ B,
      ∀ a, (mapP p).1 a ≤ f' a ∧ f' a ≤ (mapP p).2 a) :
    bracketingNumber P ε' ℱ' ≤ bracketingNumber P ε ℱ := by
  classical
  rcases eq_top_or_lt_top (bracketingNumber P ε ℱ) with htop | hlt; · simp [htop]
  obtain ⟨B, hB, hcard⟩ := exists_isBracketingCover_card_eq hlt
  let B' := B.image mapP
  refine (bracketingNumber_le_card (B := B') ⟨fun _ hq ↦ ?_, fun f' hf' ↦ ?_⟩).trans
    ((Nat.cast_le.mpr Finset.card_image_le).trans_eq hcard)
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq; exact h1 hB p hp
  · obtain ⟨p, hp, hpf⟩ := h2 hB f' hf'; exact ⟨mapP p, Finset.mem_image_of_mem _ hp, hpf⟩

private lemma l2_map_le {P : Measure α} {ε ε' : ℝ} {ℱ ℱ' : Set (α → ℝ)}
    (mapP : (α → ℝ) × (α → ℝ) → (α → ℝ) × (α → ℝ))
    (h1 : ∀ {B}, IsL2BracketingCover P ε ℱ B → ∀ p ∈ B, IsL2Bracket P ε' (mapP p).1 (mapP p).2)
    (h2 : ∀ {B}, IsL2BracketingCover P ε ℱ B → ∀ f' ∈ ℱ', ∃ p ∈ B,
      ∀ a, (mapP p).1 a ≤ f' a ∧ f' a ≤ (mapP p).2 a) :
    bracketingNumberL2 P ε' ℱ' ≤ bracketingNumberL2 P ε ℱ := by
  classical
  rcases eq_top_or_lt_top (bracketingNumberL2 P ε ℱ) with htop | hlt; · simp [htop]
  obtain ⟨B, hB, hcard⟩ := exists_isL2BracketingCover_card_eq hlt
  let B' := B.image mapP
  refine (bracketingNumberL2_le_card (B := B') ⟨fun _ hq ↦ ?_, fun f' hf' ↦ ?_⟩).trans
    ((Nat.cast_le.mpr Finset.card_image_le).trans_eq hcard)
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq; exact h1 hB p hp
  · obtain ⟨p, hp, hpf⟩ := h2 hB f' hf'; exact ⟨mapP p, Finset.mem_image_of_mem _ hp, hpf⟩

private lemma l1_prod_le {P : Measure α} {ε₁ ε₂ ε' : ℝ} {ℱ 𝒢 ℋ : Set (α → ℝ)}
    (hℱ0 : ℱ = ∅ → ℋ = ∅) (h𝒢0 : 𝒢 = ∅ → ℋ = ∅)
    (mapP : (α → ℝ) × (α → ℝ) → (α → ℝ) × (α → ℝ) → (α → ℝ) × (α → ℝ))
    (h1 : ∀ {B₁ B₂}, IsBracketingCover P ε₁ ℱ B₁ → IsBracketingCover P ε₂ 𝒢 B₂ →
      ∀ p₁ ∈ B₁, ∀ p₂ ∈ B₂, IsL1Bracket P ε' (mapP p₁ p₂).1 (mapP p₁ p₂).2)
    (h2 : ∀ {B₁ B₂}, IsBracketingCover P ε₁ ℱ B₁ → IsBracketingCover P ε₂ 𝒢 B₂ →
      ∀ h ∈ ℋ, ∃ p₁ ∈ B₁, ∃ p₂ ∈ B₂, ∀ a, (mapP p₁ p₂).1 a ≤ h a ∧ h a ≤ (mapP p₁ p₂).2 a) :
    bracketingNumber P ε' ℋ ≤ bracketingNumber P ε₁ ℱ * bracketingNumber P ε₂ 𝒢 := by
  classical
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ; · simp [hℱ0 rfl]
  rcases 𝒢.eq_empty_or_nonempty with rfl | h𝒢; · simp [h𝒢0 rfl]
  rcases eq_top_or_lt_top (bracketingNumber P ε₁ ℱ) with h₁ | h₁
  · simp [h₁, (bracketingNumber_pos_iff.mpr h𝒢).ne']
  rcases eq_top_or_lt_top (bracketingNumber P ε₂ 𝒢) with h₂ | h₂
  · simp [h₂, (bracketingNumber_pos_iff.mpr hℱ).ne']
  obtain ⟨B₁, hB₁, hcard₁⟩ := exists_isBracketingCover_card_eq h₁
  obtain ⟨B₂, hB₂, hcard₂⟩ := exists_isBracketingCover_card_eq h₂
  let B := (B₁ ×ˢ B₂).image fun pq ↦ mapP pq.1 pq.2
  refine (bracketingNumber_le_card (B := B) ⟨fun _ hq ↦ ?_, fun h hh ↦ ?_⟩).trans ?_
  · obtain ⟨⟨p₁, p₂⟩, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp; exact h1 hB₁ hB₂ p₁ hp1 p₂ hp2
  · obtain ⟨p₁, hp₁, p₂, hp₂, hph⟩ := h2 hB₁ hB₂ h hh
    exact ⟨mapP p₁ p₂, Finset.mem_image.mpr ⟨(p₁, p₂), Finset.mem_product.mpr ⟨hp₁, hp₂⟩, rfl⟩,
      hph⟩
  · calc (B.card : ℕ∞) ≤ ((B₁ ×ˢ B₂).card : ℕ∞) := Nat.cast_le.mpr Finset.card_image_le
      _ = bracketingNumber P ε₁ ℱ * bracketingNumber P ε₂ 𝒢 := by
        rw [Finset.card_product, Nat.cast_mul, hcard₁, hcard₂]

private lemma l2_prod_le {P : Measure α} {ε₁ ε₂ ε' : ℝ} {ℱ 𝒢 ℋ : Set (α → ℝ)}
    (hℱ0 : ℱ = ∅ → ℋ = ∅) (h𝒢0 : 𝒢 = ∅ → ℋ = ∅)
    (mapP : (α → ℝ) × (α → ℝ) → (α → ℝ) × (α → ℝ) → (α → ℝ) × (α → ℝ))
    (h1 : ∀ {B₁ B₂}, IsL2BracketingCover P ε₁ ℱ B₁ → IsL2BracketingCover P ε₂ 𝒢 B₂ →
      ∀ p₁ ∈ B₁, ∀ p₂ ∈ B₂, IsL2Bracket P ε' (mapP p₁ p₂).1 (mapP p₁ p₂).2)
    (h2 : ∀ {B₁ B₂}, IsL2BracketingCover P ε₁ ℱ B₁ → IsL2BracketingCover P ε₂ 𝒢 B₂ →
      ∀ h ∈ ℋ, ∃ p₁ ∈ B₁, ∃ p₂ ∈ B₂, ∀ a, (mapP p₁ p₂).1 a ≤ h a ∧ h a ≤ (mapP p₁ p₂).2 a) :
    bracketingNumberL2 P ε' ℋ ≤ bracketingNumberL2 P ε₁ ℱ * bracketingNumberL2 P ε₂ 𝒢 := by
  classical
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ; · simp [hℱ0 rfl]
  rcases 𝒢.eq_empty_or_nonempty with rfl | h𝒢; · simp [h𝒢0 rfl]
  rcases eq_top_or_lt_top (bracketingNumberL2 P ε₁ ℱ) with h₁ | h₁
  · simp [h₁, (bracketingNumberL2_pos_iff.mpr h𝒢).ne']
  rcases eq_top_or_lt_top (bracketingNumberL2 P ε₂ 𝒢) with h₂ | h₂
  · simp [h₂, (bracketingNumberL2_pos_iff.mpr hℱ).ne']
  obtain ⟨B₁, hB₁, hcard₁⟩ := exists_isL2BracketingCover_card_eq h₁
  obtain ⟨B₂, hB₂, hcard₂⟩ := exists_isL2BracketingCover_card_eq h₂
  let B := (B₁ ×ˢ B₂).image fun pq ↦ mapP pq.1 pq.2
  refine (bracketingNumberL2_le_card (B := B) ⟨fun _ hq ↦ ?_, fun h hh ↦ ?_⟩).trans ?_
  · obtain ⟨⟨p₁, p₂⟩, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp; exact h1 hB₁ hB₂ p₁ hp1 p₂ hp2
  · obtain ⟨p₁, hp₁, p₂, hp₂, hph⟩ := h2 hB₁ hB₂ h hh
    exact ⟨mapP p₁ p₂, Finset.mem_image.mpr ⟨(p₁, p₂), Finset.mem_product.mpr ⟨hp₁, hp₂⟩, rfl⟩,
      hph⟩
  · calc (B.card : ℕ∞) ≤ ((B₁ ×ˢ B₂).card : ℕ∞) := Nat.cast_le.mpr Finset.card_image_le
      _ = bracketingNumberL2 P ε₁ ℱ * bracketingNumberL2 P ε₂ 𝒢 := by
        rw [Finset.card_product, Nat.cast_mul, hcard₁, hcard₂]

private lemma bracketingNumber_neg_le_aux (P : Measure α) (ε : ℝ) (ℱ : Set (α → ℝ)) :
    bracketingNumber P ε (-ℱ) ≤ bracketingNumber P ε ℱ :=
  l1_map_le (fun p ↦ (-p.2, -p.1))
    (fun hB p hp ↦ let h := hB.1 p hp; ⟨h.2.1.neg, h.1.neg, fun a ↦ neg_le_neg (h.2.2.1 a),
      by simpa [sub_neg_eq_add, add_comm, sub_eq_add_neg] using h.2.2.2⟩)
    (fun hB f hf ↦ let ⟨p, hp, hpf⟩ := hB.2 (-f) (Set.mem_neg.mp hf)
      ⟨p, hp, fun a ↦ ⟨by simpa using neg_le_neg (hpf a).2, by simpa using neg_le_neg (hpf a).1⟩⟩)

private lemma bracketingNumberL2_neg_le_aux (P : Measure α) (ε : ℝ) (ℱ : Set (α → ℝ)) :
    bracketingNumberL2 P ε (-ℱ) ≤ bracketingNumberL2 P ε ℱ :=
  l2_map_le (fun p ↦ (-p.2, -p.1))
    (fun hB p hp ↦ let h := hB.1 p hp; ⟨h.2.1.neg, h.1.neg, fun a ↦ neg_le_neg (h.2.2.1 a),
      by simpa [sub_neg_eq_add, add_comm, sub_eq_add_neg] using h.2.2.2⟩)
    (fun hB f hf ↦ let ⟨p, hp, hpf⟩ := hB.2 (-f) (Set.mem_neg.mp hf)
      ⟨p, hp, fun a ↦ ⟨by simpa using neg_le_neg (hpf a).2, by simpa using neg_le_neg (hpf a).1⟩⟩)

/-- Negation invariance of `bracketingNumber`. -/
@[simp] theorem bracketingNumber_neg (P : Measure α) (ε : ℝ) (ℱ : Set (α → ℝ)) :
    bracketingNumber P ε (-ℱ) = bracketingNumber P ε ℱ :=
  le_antisymm (bracketingNumber_neg_le_aux P ε ℱ)
    (by simpa only [neg_neg] using bracketingNumber_neg_le_aux P ε (-ℱ))

/-- Negation invariance of `bracketingNumberL2`. -/
@[simp] theorem bracketingNumberL2_neg (P : Measure α) (ε : ℝ) (ℱ : Set (α → ℝ)) :
    bracketingNumberL2 P ε (-ℱ) = bracketingNumberL2 P ε ℱ :=
  le_antisymm (bracketingNumberL2_neg_le_aux P ε ℱ)
    (by simpa only [neg_neg] using bracketingNumberL2_neg_le_aux P ε (-ℱ))

/-- Scalar multiplication bound for `bracketingNumber`. -/
theorem bracketingNumber_smul_le (P : Measure α) (c : ℝ) {ε : ℝ} (_hε : 0 ≤ ε)
    (ℱ : Set (α → ℝ)) :
    bracketingNumber P (|c| * ε) ((c • ·) '' ℱ) ≤ bracketingNumber P ε ℱ := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · refine l1_map_le (fun p ↦ (c • p.2, c • p.1))
      (fun hB p hp ↦ let ⟨h1, h2, hle, hint⟩ := hB.1 p hp
        ⟨h2.smul c, h1.smul c, fun a ↦ mul_le_mul_of_nonpos_left (hle a) hc.le, by
          rw [show (fun a ↦ (c • p.1) a - (c • p.2) a) = fun a ↦ (-c) * (p.2 a - p.1 a) by
              ext a; simp only [Pi.smul_apply, smul_eq_mul]; ring,
            integral_const_mul, abs_of_neg hc]
          exact mul_le_mul_of_nonneg_left hint (neg_nonneg.mpr hc.le)⟩)
      (by rintro B hB _ ⟨f, hf, rfl⟩; obtain ⟨p, hp, hpf⟩ := hB.2 f hf
          exact ⟨p, hp, fun a ↦ ⟨mul_le_mul_of_nonpos_left (hpf a).2 hc.le,
            mul_le_mul_of_nonpos_left (hpf a).1 hc.le⟩⟩)
  · rcases ℱ.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩; · simp
    have himg : ((0 : ℝ) • ·) '' ℱ = {(0 : α → ℝ)} := by
      ext f; simp only [mem_image, mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ by simpa using h.symm, fun h ↦ ⟨f₀, hf₀, by simp [h]⟩⟩
    rw [abs_zero, zero_mul, himg, bracketingNumber_singleton (integrable_zero _ _ _) le_rfl]
    exact Order.one_le_iff_pos.mpr (bracketingNumber_pos_iff.mpr ⟨f₀, hf₀⟩)
  · refine l1_map_le (fun p ↦ (c • p.1, c • p.2))
      (fun hB p hp ↦ let ⟨h1, h2, hle, hint⟩ := hB.1 p hp
        ⟨h1.smul c, h2.smul c, fun a ↦ mul_le_mul_of_nonneg_left (hle a) hc.le, by
          rw [show (fun a ↦ (c • p.2) a - (c • p.1) a) = fun a ↦ c * (p.2 a - p.1 a) by
              ext a; simp [mul_sub], integral_const_mul, abs_of_pos hc]
          exact mul_le_mul_of_nonneg_left hint hc.le⟩)
      (by rintro B hB _ ⟨f, hf, rfl⟩; obtain ⟨p, hp, hpf⟩ := hB.2 f hf
          exact ⟨p, hp, fun a ↦ ⟨mul_le_mul_of_nonneg_left (hpf a).1 hc.le,
            mul_le_mul_of_nonneg_left (hpf a).2 hc.le⟩⟩)

/-- Scalar multiplication bound for `bracketingNumberL2`. -/
theorem bracketingNumberL2_smul_le (P : Measure α) (c : ℝ) {ε : ℝ} (_hε : 0 ≤ ε)
    (ℱ : Set (α → ℝ)) :
    bracketingNumberL2 P (|c| * ε) ((c • ·) '' ℱ) ≤ bracketingNumberL2 P ε ℱ := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · refine l2_map_le (fun p ↦ (c • p.2, c • p.1))
      (fun hB p hp ↦ let ⟨h1, h2, hle, hl2⟩ := hB.1 p hp
        ⟨h2.const_smul c, h1.const_smul c, fun a ↦ mul_le_mul_of_nonpos_left (hle a) hc.le, by
          rw [show (fun a ↦ (c • p.1) a - (c • p.2) a) = (-c) • (fun a ↦ p.2 a - p.1 a) by
              ext a; simp only [Pi.smul_apply, smul_eq_mul]; ring,
            l2Norm_smul, abs_neg, abs_of_neg hc]
          exact mul_le_mul_of_nonneg_left hl2 (neg_nonneg.mpr hc.le)⟩)
      (by rintro B hB _ ⟨f, hf, rfl⟩; obtain ⟨p, hp, hpf⟩ := hB.2 f hf
          exact ⟨p, hp, fun a ↦ ⟨mul_le_mul_of_nonpos_left (hpf a).2 hc.le,
            mul_le_mul_of_nonpos_left (hpf a).1 hc.le⟩⟩)
  · rcases ℱ.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩; · simp
    have himg : ((0 : ℝ) • ·) '' ℱ = {(0 : α → ℝ)} := by
      ext f; simp only [mem_image, mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ by simpa using h.symm, fun h ↦ ⟨f₀, hf₀, by simp [h]⟩⟩
    rw [abs_zero, zero_mul, himg, bracketingNumberL2_singleton MemLp.zero le_rfl]
    exact Order.one_le_iff_pos.mpr (bracketingNumberL2_pos_iff.mpr ⟨f₀, hf₀⟩)
  · refine l2_map_le (fun p ↦ (c • p.1, c • p.2))
      (fun hB p hp ↦ let ⟨h1, h2, hle, hl2⟩ := hB.1 p hp
        ⟨h1.const_smul c, h2.const_smul c, fun a ↦ mul_le_mul_of_nonneg_left (hle a) hc.le, by
          rw [show (fun a ↦ (c • p.2) a - (c • p.1) a) = c • (fun a ↦ p.2 a - p.1 a) by
            ext a; simp [mul_sub], l2Norm_smul]
          exact mul_le_mul_of_nonneg_left hl2 (abs_nonneg c)⟩)
      (by rintro B hB _ ⟨f, hf, rfl⟩; obtain ⟨p, hp, hpf⟩ := hB.2 f hf
          exact ⟨p, hp, fun a ↦ ⟨mul_le_mul_of_nonneg_left (hpf a).1 hc.le,
            mul_le_mul_of_nonneg_left (hpf a).2 hc.le⟩⟩)

/-- Pointwise sum bound for `bracketingNumber`. -/
theorem bracketingNumber_add_le (P : Measure α) (ε₁ ε₂ : ℝ) (ℱ 𝒢 : Set (α → ℝ)) :
    bracketingNumber P (ε₁ + ε₂) (ℱ + 𝒢) ≤
      bracketingNumber P ε₁ ℱ * bracketingNumber P ε₂ 𝒢 :=
  l1_prod_le (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
    (fun p₁ p₂ ↦ (p₁.1 + p₂.1, p₁.2 + p₂.2))
    (fun hB₁ hB₂ p₁ hp₁ p₂ hp₂ ↦
      let ⟨h1l, h1u, h1le, h1int⟩ := hB₁.1 p₁ hp₁; let ⟨h2l, h2u, h2le, h2int⟩ := hB₂.1 p₂ hp₂
      ⟨h1l.add h2l, h1u.add h2u, fun a ↦ add_le_add (h1le a) (h2le a), by
        rw [show (fun a ↦ (p₁.2 + p₂.2) a - (p₁.1 + p₂.1) a) =
            fun a ↦ (p₁.2 a - p₁.1 a) + (p₂.2 a - p₂.1 a) by ext a; dsimp; ring]
        simpa only [Pi.sub_apply, Pi.add_apply] using
          (integral_add (h1u.sub h1l) (h2u.sub h2l)).le.trans (add_le_add h1int h2int)⟩)
    (fun hB₁ hB₂ _ hh ↦ let ⟨f, hf, g, hg, heq⟩ := Set.mem_add.mp hh
      let ⟨p₁, hp₁, hpf⟩ := hB₁.2 f hf; let ⟨p₂, hp₂, hpg⟩ := hB₂.2 g hg
      ⟨p₁, hp₁, p₂, hp₂, fun a ↦ by
        have ha : f a + g a = _ := congrFun heq a
        rw [← ha]; exact ⟨add_le_add (hpf a).1 (hpg a).1, add_le_add (hpf a).2 (hpg a).2⟩⟩)

/-- Pointwise sum bound for `bracketingNumberL2`. -/
theorem bracketingNumberL2_add_le (P : Measure α) (ε₁ ε₂ : ℝ) (ℱ 𝒢 : Set (α → ℝ)) :
    bracketingNumberL2 P (ε₁ + ε₂) (ℱ + 𝒢) ≤
      bracketingNumberL2 P ε₁ ℱ * bracketingNumberL2 P ε₂ 𝒢 :=
  l2_prod_le (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
    (fun p₁ p₂ ↦ (p₁.1 + p₂.1, p₁.2 + p₂.2))
    (fun hB₁ hB₂ p₁ hp₁ p₂ hp₂ ↦
      let ⟨h1l, h1u, h1le, h1l2⟩ := hB₁.1 p₁ hp₁; let ⟨h2l, h2u, h2le, h2l2⟩ := hB₂.1 p₂ hp₂
      ⟨h1l.add h2l, h1u.add h2u, fun a ↦ add_le_add (h1le a) (h2le a), by
        rw [show (fun a ↦ (p₁.2 + p₂.2) a - (p₁.1 + p₂.1) a) =
            (fun a ↦ p₁.2 a - p₁.1 a) + (fun a ↦ p₂.2 a - p₂.1 a) by ext a; dsimp; ring]
        exact (l2Norm_add_le (h1u.sub h1l) (h2u.sub h2l)).trans (add_le_add h1l2 h2l2)⟩)
    (fun hB₁ hB₂ _ hh ↦ let ⟨f, hf, g, hg, heq⟩ := Set.mem_add.mp hh
      let ⟨p₁, hp₁, hpf⟩ := hB₁.2 f hf; let ⟨p₂, hp₂, hpg⟩ := hB₂.2 g hg
      ⟨p₁, hp₁, p₂, hp₂, fun a ↦ by
        have ha : f a + g a = _ := congrFun heq a
        rw [← ha]; exact ⟨add_le_add (hpf a).1 (hpg a).1, add_le_add (hpf a).2 (hpg a).2⟩⟩)

/-- Pointwise difference bound for `bracketingNumber`. -/
theorem bracketingNumber_sub_le (P : Measure α) (ε₁ ε₂ : ℝ) (ℱ 𝒢 : Set (α → ℝ)) :
    bracketingNumber P (ε₁ + ε₂) (ℱ - 𝒢) ≤
      bracketingNumber P ε₁ ℱ * bracketingNumber P ε₂ 𝒢 := by
  rw [sub_eq_add_neg, ← bracketingNumber_neg P ε₂ 𝒢]; exact bracketingNumber_add_le P ε₁ ε₂ ℱ (-𝒢)

/-- Pointwise difference bound for `bracketingNumberL2`. -/
theorem bracketingNumberL2_sub_le (P : Measure α) (ε₁ ε₂ : ℝ) (ℱ 𝒢 : Set (α → ℝ)) :
    bracketingNumberL2 P (ε₁ + ε₂) (ℱ - 𝒢) ≤
      bracketingNumberL2 P ε₁ ℱ * bracketingNumberL2 P ε₂ 𝒢 := by
  rw [sub_eq_add_neg, ← bracketingNumberL2_neg P ε₂ 𝒢]
  exact bracketingNumberL2_add_le P ε₁ ε₂ ℱ (-𝒢)

omit [MeasurableSpace α] in
private lemma mul_left_mem_pair {h : α → ℝ} {p : (α → ℝ) × (α → ℝ)} {f : α → ℝ}
    (hpf : ∀ a, p.1 a ≤ f a ∧ f a ≤ p.2 a) (a : α) :
    min (h a * p.1 a) (h a * p.2 a) ≤ h a * f a ∧
      h a * f a ≤ max (h a * p.1 a) (h a * p.2 a) := by
  rcases le_or_gt 0 (h a) with ha | ha
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left (hpf a).1 ha),
      le_max_of_le_right (mul_le_mul_of_nonneg_left (hpf a).2 ha)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left (hpf a).2 ha.le),
      le_max_of_le_left (mul_le_mul_of_nonpos_left (hpf a).1 ha.le)⟩

private lemma ae_min {P : Measure α} {f g : α → ℝ}
    (hf : AEStronglyMeasurable f P) (hg : AEStronglyMeasurable g P) :
    AEStronglyMeasurable (fun a ↦ min (f a) (g a)) P :=
  (continuous_fst.min continuous_snd).comp_aestronglyMeasurable (hf.prodMk hg)

private lemma ae_max {P : Measure α} {f g : α → ℝ}
    (hf : AEStronglyMeasurable f P) (hg : AEStronglyMeasurable g P) :
    AEStronglyMeasurable (fun a ↦ max (f a) (g a)) P :=
  (continuous_fst.max continuous_snd).comp_aestronglyMeasurable (hf.prodMk hg)

/-- Pointwise product with a bounded measurable function $h$ ($|h(a)| \le M$) preserves
finite `bracketingNumber`. -/
theorem bracketingNumber_mul_left_le (P : Measure α) {h : α → ℝ} (hh : AEStronglyMeasurable h P)
    {M ε : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ a, |h a| ≤ M) (ℱ : Set (α → ℝ)) :
    bracketingNumber P (M * ε) ((fun f a ↦ h a * f a) '' ℱ) ≤ bracketingNumber P ε ℱ :=
  l1_map_le (fun p ↦ (fun a ↦ min (h a * p.1 a) (h a * p.2 a),
      fun a ↦ max (h a * p.1 a) (h a * p.2 a)))
    (fun hB p hp ↦ by
      obtain ⟨h1, h2, hle, hint⟩ := hB.1 p hp
      have hm (g : α → ℝ) (hg : Integrable g P) : Integrable (fun a ↦ h a * g a) P :=
        (hg.norm.const_mul M).mono' (hh.mul hg.aestronglyMeasurable) (ae_of_all P fun a ↦ by
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hM a) (abs_nonneg _))
      have h1' := hm _ h1; have h2' := hm _ h2
      refine ⟨h1'.inf h2', h1'.sup h2', fun _ ↦ min_le_max,
        (integral_mono ((h1'.sup h2').sub (h1'.inf h2')) ((h2.sub h1).const_mul M) fun a ↦ by
          dsimp; rw [max_sub_min_eq_abs, ← mul_sub, abs_mul,
            abs_of_nonneg (sub_nonneg.mpr (hle a))]
          exact mul_le_mul_of_nonneg_right (hM a) (sub_nonneg.mpr (hle a))).trans
          (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hint hM_nn)⟩)
    (by rintro B hB _ ⟨f, hf, rfl⟩; obtain ⟨p, hp, hpf⟩ := hB.2 f hf
        exact ⟨p, hp, mul_left_mem_pair hpf⟩)

/-- Pointwise product with a bounded measurable function $h$ ($|h(a)| \le M$) preserves
finite `bracketingNumberL2`. -/
theorem bracketingNumberL2_mul_left_le (P : Measure α) {h : α → ℝ} (hh : AEStronglyMeasurable h P)
    {M ε : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ a, |h a| ≤ M) (ℱ : Set (α → ℝ)) :
    bracketingNumberL2 P (M * ε) ((fun f a ↦ h a * f a) '' ℱ) ≤ bracketingNumberL2 P ε ℱ :=
  l2_map_le (fun p ↦ (fun a ↦ min (h a * p.1 a) (h a * p.2 a),
      fun a ↦ max (h a * p.1 a) (h a * p.2 a)))
    (fun hB p hp ↦ by
      obtain ⟨h1, h2, hle, hl2⟩ := hB.1 p hp
      have hm (g : α → ℝ) (hg : MemLp g 2 P) : MemLp (fun a ↦ h a * g a) 2 P :=
        (hg.abs.const_mul M).mono' (hh.mul hg.aestronglyMeasurable) (ae_of_all P fun a ↦ by
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hM a) (abs_nonneg _))
      have h1' := hm _ h1; have h2' := hm _ h2
      have hmin : MemLp (fun a ↦ min (h a * p.1 a) (h a * p.2 a)) 2 P :=
        (h1'.abs.add h2'.abs).mono' (ae_min h1'.aestronglyMeasurable h2'.aestronglyMeasurable)
          (ae_of_all P fun a ↦ by
            rw [Real.norm_eq_abs, Pi.add_apply, Pi.abs_apply, Pi.abs_apply]
            rcases le_total (h a * p.1 a) (h a * p.2 a) with ht | ht
            · rw [min_eq_left ht]; linarith [abs_nonneg (h a * p.2 a)]
            · rw [min_eq_right ht]; linarith [abs_nonneg (h a * p.1 a)])
      have hmax : MemLp (fun a ↦ max (h a * p.1 a) (h a * p.2 a)) 2 P :=
        (h1'.abs.add h2'.abs).mono' (ae_max h1'.aestronglyMeasurable h2'.aestronglyMeasurable)
          (ae_of_all P fun a ↦ by
            rw [Real.norm_eq_abs, Pi.add_apply, Pi.abs_apply, Pi.abs_apply]
            rcases le_total (h a * p.1 a) (h a * p.2 a) with ht | ht
            · rw [max_eq_right ht]; linarith [abs_nonneg (h a * p.1 a)]
            · rw [max_eq_left ht]; linarith [abs_nonneg (h a * p.2 a)])
      refine ⟨hmin, hmax, fun _ ↦ min_le_max, ?_⟩
      have hsq : ∫ a, (max (h a * p.1 a) (h a * p.2 a) - min (h a * p.1 a) (h a * p.2 a)) ^ 2 ∂P ≤
          ∫ a, (M * (p.2 a - p.1 a)) ^ 2 ∂P :=
        integral_mono (hmax.sub hmin).integrable_sq ((h2.sub h1).const_mul M).integrable_sq
          fun a ↦ pow_le_pow_left₀ (sub_nonneg.mpr min_le_max) (by
            rw [max_sub_min_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hle a))]
            exact mul_le_mul_of_nonneg_right (hM a) (sub_nonneg.mpr (hle a))) 2
      have hn : l2Norm P (fun a ↦ (fun a ↦ max (h a * p.1 a) (h a * p.2 a)) a -
            (fun a ↦ min (h a * p.1 a) (h a * p.2 a)) a) ≤
          l2Norm P (M • (fun a ↦ p.2 a - p.1 a)) := Real.sqrt_le_sqrt hsq
      rw [l2Norm_smul, abs_of_nonneg hM_nn] at hn
      exact hn.trans (mul_le_mul_of_nonneg_left hl2 hM_nn))
    (by rintro B hB _ ⟨f, hf, rfl⟩; obtain ⟨p, hp, hpf⟩ := hB.2 f hf
        exact ⟨p, hp, mul_left_mem_pair hpf⟩)

omit [MeasurableSpace α] in
private lemma clamp_props {M l u : ℝ} (hM : 0 ≤ M) (hlu : l ≤ u) :
    let cl := max (-M) (min M l); let cu := max (-M) (min M u)
    cl ≤ cu ∧ |cl| ≤ M ∧ |cu| ≤ M ∧ cu - cl ≤ u - l := by
  have h1 : min M l ≤ min M u := min_le_min_left M hlu
  have h2 : min M u - min M l ≤ u - l := by
    rcases le_total M u with hMu | hMu <;> rcases le_total M l with hMl | hMl <;>
      simp [hMu, hMl] <;> linarith
  refine ⟨max_le_max_left (-M) h1,
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩,
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, ?_⟩
  rcases le_total (-M) (min M l) with hl | hl <;> rcases le_total (-M) (min M u) with hu | hu
  · simp [hl, hu, h2]
  · simp [max_eq_left hu, max_eq_right hl]; linarith
  · simp only [max_eq_left hl, max_eq_right hu]
    rcases min_le_iff.mp hl with hM' | hl'
    · have hM0 : M = 0 := by linarith
      subst hM0
      have hmin0 : min (0 : ℝ) u = 0 := le_antisymm (min_le_left _ _) (by simpa using hu)
      simp [hmin0, hlu]
    · linarith [min_le_right M u]
  · simp [hl, hu]; linarith

omit [MeasurableSpace α] in
private lemma corner_min_max_props {l₁ u₁ l₂ u₂ M₁ M₂ : ℝ} (h1 : l₁ ≤ u₁) (h2 : l₂ ≤ u₂)
    (hl₁ : |l₁| ≤ M₁) (hu₁ : |u₁| ≤ M₁) (hl₂ : |l₂| ≤ M₂) (hu₂ : |u₂| ≤ M₂) :
    let L := min (min (l₁ * l₂) (l₁ * u₂)) (min (u₁ * l₂) (u₁ * u₂))
    let U := max (max (l₁ * l₂) (l₁ * u₂)) (max (u₁ * l₂) (u₁ * u₂))
    L ≤ U ∧ |L| ≤ M₁ * M₂ ∧ |U| ≤ M₁ * M₂ ∧ U - L ≤ M₂ * (u₁ - l₁) + M₁ * (u₂ - l₂) ∧
      ∀ f₁ f₂, l₁ ≤ f₁ → f₁ ≤ u₁ → l₂ ≤ f₂ → f₂ ≤ u₂ → L ≤ f₁ * f₂ ∧ f₁ * f₂ ≤ U := by
  have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans hl₁
  have hM₂ : 0 ≤ M₂ := (abs_nonneg _).trans hl₂
  have hbnd (x y : ℝ) (hx : x = l₁ ∨ x = u₁) (hy : y = l₂ ∨ y = u₂) : |x * y| ≤ M₁ * M₂ := by
    rw [abs_mul]
    exact mul_le_mul (by rcases hx with rfl | rfl <;> assumption)
      (by rcases hy with rfl | rfl <;> assumption) (abs_nonneg _) hM₁
  have hpair (x₁ y₁ x₂ y₂ : ℝ) (hx₁ : x₁ = l₁ ∨ x₁ = u₁) (hy₁ : y₁ = l₂ ∨ y₁ = u₂)
      (hx₂ : x₂ = l₁ ∨ x₂ = u₁) (hy₂ : y₂ = l₂ ∨ y₂ = u₂) :
      x₁ * y₁ - x₂ * y₂ ≤ M₂ * (u₁ - l₁) + M₁ * (u₂ - l₂) := by
    have hdx : |x₁ - x₂| ≤ u₁ - l₁ := by
      rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl
      · simp; linarith
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]
      · rw [abs_of_nonneg (sub_nonneg.mpr h1)]
      · simp; linarith
    have hdy : |y₁ - y₂| ≤ u₂ - l₂ := by
      rcases hy₁ with rfl | rfl <;> rcases hy₂ with rfl | rfl
      · simp; linarith
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h2)]
      · rw [abs_of_nonneg (sub_nonneg.mpr h2)]
      · simp; linarith
    calc x₁ * y₁ - x₂ * y₂ = (x₁ - x₂) * y₁ + x₂ * (y₁ - y₂) := by ring
      _ ≤ |x₁ - x₂| * |y₁| + |x₂| * |y₁ - y₂| :=
        (le_abs_self _).trans ((abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul]))
      _ ≤ (u₁ - l₁) * M₂ + M₁ * (u₂ - l₂) := add_le_add
        (mul_le_mul hdx (by rcases hy₁ with rfl | rfl <;> assumption) (abs_nonneg _)
          (sub_nonneg.mpr h1))
        (mul_le_mul (by rcases hx₂ with rfl | rfl <;> assumption) hdy (abs_nonneg _) hM₁)
      _ = M₂ * (u₁ - l₁) + M₁ * (u₂ - l₂) := by ring
  refine ⟨((min_le_left _ _).trans (min_le_left _ _)).trans
      ((le_max_left _ _).trans (le_max_left _ _)),
    abs_le.mpr ⟨le_min (le_min (abs_le.mp (hbnd l₁ l₂ (Or.inl rfl) (Or.inl rfl))).1
        (abs_le.mp (hbnd l₁ u₂ (Or.inl rfl) (Or.inr rfl))).1)
      (le_min (abs_le.mp (hbnd u₁ l₂ (Or.inr rfl) (Or.inl rfl))).1
        (abs_le.mp (hbnd u₁ u₂ (Or.inr rfl) (Or.inr rfl))).1),
      (min_le_left _ _).trans ((min_le_left _ _).trans
        (abs_le.mp (hbnd l₁ l₂ (Or.inl rfl) (Or.inl rfl))).2)⟩,
    abs_le.mpr ⟨((abs_le.mp (hbnd l₁ l₂ (Or.inl rfl) (Or.inl rfl))).1).trans
        ((le_max_left _ _).trans (le_max_left _ _)),
      max_le (max_le (abs_le.mp (hbnd l₁ l₂ (Or.inl rfl) (Or.inl rfl))).2
        (abs_le.mp (hbnd l₁ u₂ (Or.inl rfl) (Or.inr rfl))).2)
      (max_le (abs_le.mp (hbnd u₁ l₂ (Or.inr rfl) (Or.inl rfl))).2
        (abs_le.mp (hbnd u₁ u₂ (Or.inr rfl) (Or.inr rfl))).2)⟩, ?_,
    fun f₁ f₂ hf1a hf1b hf2a hf2b ↦ ?_⟩
  · simp only [sub_le_iff_le_add, max_le_iff]
    have hs (x₁ y₁ : ℝ) (hx₁ : x₁ = l₁ ∨ x₁ = u₁) (hy₁ : y₁ = l₂ ∨ y₁ = u₂) :
        x₁ * y₁ ≤ M₂ * (u₁ - l₁) + M₁ * (u₂ - l₂) +
          min (min (l₁ * l₂) (l₁ * u₂)) (min (u₁ * l₂) (u₁ * u₂)) := by
      rw [add_min, add_min, add_min, le_min_iff, le_min_iff, le_min_iff]
      exact ⟨⟨sub_le_iff_le_add.mp (hpair x₁ y₁ l₁ l₂ hx₁ hy₁ (Or.inl rfl) (Or.inl rfl)),
          sub_le_iff_le_add.mp (hpair x₁ y₁ l₁ u₂ hx₁ hy₁ (Or.inl rfl) (Or.inr rfl))⟩,
        ⟨sub_le_iff_le_add.mp (hpair x₁ y₁ u₁ l₂ hx₁ hy₁ (Or.inr rfl) (Or.inl rfl)),
          sub_le_iff_le_add.mp (hpair x₁ y₁ u₁ u₂ hx₁ hy₁ (Or.inr rfl) (Or.inr rfl))⟩⟩
    exact ⟨⟨hs l₁ l₂ (Or.inl rfl) (Or.inl rfl), hs l₁ u₂ (Or.inl rfl) (Or.inr rfl)⟩,
      ⟨hs u₁ l₂ (Or.inr rfl) (Or.inl rfl), hs u₁ u₂ (Or.inr rfl) (Or.inr rfl)⟩⟩
  · have hfix (x : ℝ) : min (x * l₂) (x * u₂) ≤ x * f₂ ∧ x * f₂ ≤ max (x * l₂) (x * u₂) := by
      rcases le_or_gt 0 x with hx | hx
      · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left hf2a hx),
          le_max_of_le_right (mul_le_mul_of_nonneg_left hf2b hx)⟩
      · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left hf2b hx.le),
          le_max_of_le_left (mul_le_mul_of_nonpos_left hf2a hx.le)⟩
    rcases le_or_gt 0 f₂ with hf2 | hf2
    · exact ⟨(min_le_left _ _).trans ((hfix l₁).1.trans (mul_le_mul_of_nonneg_right hf1a hf2)),
        ((mul_le_mul_of_nonneg_right hf1b hf2).trans (hfix u₁).2).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans ((hfix u₁).1.trans (mul_le_mul_of_nonpos_right hf1b hf2.le)),
        ((mul_le_mul_of_nonpos_right hf1a hf2.le).trans (hfix l₁).2).trans (le_max_left _ _)⟩

private def mulBracketPair (M₁ M₂ : ℝ) (p₁ p₂ : (α → ℝ) × (α → ℝ)) : (α → ℝ) × (α → ℝ) :=
  let cl M g a := max (-M) (min M (g a))
  (fun a ↦ min (min (cl M₁ p₁.1 a * cl M₂ p₂.1 a) (cl M₁ p₁.1 a * cl M₂ p₂.2 a))
      (min (cl M₁ p₁.2 a * cl M₂ p₂.1 a) (cl M₁ p₁.2 a * cl M₂ p₂.2 a)),
   fun a ↦ max (max (cl M₁ p₁.1 a * cl M₂ p₂.1 a) (cl M₁ p₁.1 a * cl M₂ p₂.2 a))
      (max (cl M₁ p₁.2 a * cl M₂ p₂.1 a) (cl M₁ p₁.2 a * cl M₂ p₂.2 a)))

private lemma mulBracketPair_ae {P : Measure α} (M₁ M₂ : ℝ) {p₁ p₂ : (α → ℝ) × (α → ℝ)}
    (h1l : AEStronglyMeasurable p₁.1 P) (h1u : AEStronglyMeasurable p₁.2 P)
    (h2l : AEStronglyMeasurable p₂.1 P) (h2u : AEStronglyMeasurable p₂.2 P) :
    AEStronglyMeasurable (mulBracketPair M₁ M₂ p₁ p₂).1 P ∧
      AEStronglyMeasurable (mulBracketPair M₁ M₂ p₁ p₂).2 P := by
  have hcl (M : ℝ) (g : α → ℝ) (hg : AEStronglyMeasurable g P) :
      AEStronglyMeasurable (fun a ↦ max (-M) (min M (g a))) P :=
    (continuous_const.max (continuous_const.min continuous_id)).comp_aestronglyMeasurable hg
  exact ⟨ae_min (ae_min ((hcl M₁ _ h1l).mul (hcl M₂ _ h2l)) ((hcl M₁ _ h1l).mul (hcl M₂ _ h2u)))
      (ae_min ((hcl M₁ _ h1u).mul (hcl M₂ _ h2l)) ((hcl M₁ _ h1u).mul (hcl M₂ _ h2u))),
    ae_max (ae_max ((hcl M₁ _ h1l).mul (hcl M₂ _ h2l)) ((hcl M₁ _ h1l).mul (hcl M₂ _ h2u)))
      (ae_max ((hcl M₁ _ h1u).mul (hcl M₂ _ h2l)) ((hcl M₁ _ h1u).mul (hcl M₂ _ h2u)))⟩

omit [MeasurableSpace α] in
private lemma mulBracketPair_pointwise {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {p₁ p₂ : (α → ℝ) × (α → ℝ)} (h1 : ∀ a, p₁.1 a ≤ p₁.2 a) (h2 : ∀ a, p₂.1 a ≤ p₂.2 a)
    (a : α) :
    (mulBracketPair M₁ M₂ p₁ p₂).1 a ≤ (mulBracketPair M₁ M₂ p₁ p₂).2 a ∧
      |(mulBracketPair M₁ M₂ p₁ p₂).1 a| ≤ M₁ * M₂ ∧
      |(mulBracketPair M₁ M₂ p₁ p₂).2 a| ≤ M₁ * M₂ ∧
      (mulBracketPair M₁ M₂ p₁ p₂).2 a - (mulBracketPair M₁ M₂ p₁ p₂).1 a ≤
        M₂ * (p₁.2 a - p₁.1 a) + M₁ * (p₂.2 a - p₂.1 a) := by
  have c1 := clamp_props hM₁ (h1 a); have c2 := clamp_props hM₂ (h2 a)
  have hcm := corner_min_max_props c1.1 c2.1 c1.2.1 c1.2.2.1 c2.2.1 c2.2.2.1
  exact ⟨hcm.1, hcm.2.1, hcm.2.2.1, hcm.2.2.2.1.trans (add_le_add
    (mul_le_mul_of_nonneg_left c1.2.2.2 hM₂) (mul_le_mul_of_nonneg_left c2.2.2.2 hM₁))⟩

omit [MeasurableSpace α] in
private lemma mulBracketPair_mem {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {p₁ p₂ : (α → ℝ) × (α → ℝ)} {f g : α → ℝ} (hf : ∀ a, |f a| ≤ M₁) (hg : ∀ a, |g a| ≤ M₂)
    (hpf : ∀ a, p₁.1 a ≤ f a ∧ f a ≤ p₁.2 a) (hpg : ∀ a, p₂.1 a ≤ g a ∧ g a ≤ p₂.2 a) (a : α) :
    (mulBracketPair M₁ M₂ p₁ p₂).1 a ≤ (f * g) a ∧
      (f * g) a ≤ (mulBracketPair M₁ M₂ p₁ p₂).2 a := by
  have c1 := clamp_props hM₁ ((hpf a).1.trans (hpf a).2)
  have c2 := clamp_props hM₂ ((hpg a).1.trans (hpg a).2)
  have hf' := abs_le.mp (hf a); have hg' := abs_le.mp (hg a)
  exact (corner_min_max_props c1.1 c2.1 c1.2.1 c1.2.2.1 c2.2.1 c2.2.2.1).2.2.2.2 (f a) (g a)
    (max_le hf'.1 (min_le_of_right_le (hpf a).1)) (le_max_of_le_right (le_min hf'.2 (hpf a).2))
    (max_le hg'.1 (min_le_of_right_le (hpg a).1)) (le_max_of_le_right (le_min hg'.2 (hpg a).2))

/-- Pointwise product bound for `bracketingNumber` of uniformly bounded classes. -/
theorem bracketingNumber_mul_le (P : Measure α) [IsFiniteMeasure P] {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁)
    (hM₂ : 0 ≤ M₂) (ε₁ ε₂ : ℝ) {ℱ 𝒢 : Set (α → ℝ)} (hℱ_bdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ M₁)
    (h𝒢_bdd : ∀ g ∈ 𝒢, ∀ a, |g a| ≤ M₂) :
    bracketingNumber P (M₂ * ε₁ + M₁ * ε₂) (ℱ * 𝒢) ≤
      bracketingNumber P ε₁ ℱ * bracketingNumber P ε₂ 𝒢 :=
  l1_prod_le (fun h ↦ by simp [h]) (fun h ↦ by simp [h]) (mulBracketPair M₁ M₂)
    (fun hB₁ hB₂ p₁ hp₁ p₂ hp₂ ↦ by
      obtain ⟨h1l, h1u, h1le, h1int⟩ := hB₁.1 p₁ hp₁
      obtain ⟨h2l, h2u, h2le, h2int⟩ := hB₂.1 p₂ hp₂
      have hae := mulBracketPair_ae M₁ M₂ h1l.aestronglyMeasurable h1u.aestronglyMeasurable
        h2l.aestronglyMeasurable h2u.aestronglyMeasurable
      have hpw := mulBracketPair_pointwise hM₁ hM₂ h1le h2le
      have hLi : Integrable (mulBracketPair M₁ M₂ p₁ p₂).1 P :=
        Integrable.of_bound hae.1 (M₁ * M₂) (ae_of_all P fun a ↦
          (Real.norm_eq_abs _).trans_le (hpw a).2.1)
      have hUi : Integrable (mulBracketPair M₁ M₂ p₁ p₂).2 P :=
        Integrable.of_bound hae.2 (M₁ * M₂) (ae_of_all P fun a ↦
          (Real.norm_eq_abs _).trans_le (hpw a).2.2.1)
      refine ⟨hLi, hUi, fun a ↦ (hpw a).1, (integral_mono (hUi.sub hLi)
        (((h1u.sub h1l).const_mul M₂).add ((h2u.sub h2l).const_mul M₁))
        fun a ↦ (hpw a).2.2.2).trans ?_⟩
      have hI1 : Integrable (fun a ↦ M₂ * (p₁.2 a - p₁.1 a)) P := (h1u.sub h1l).const_mul M₂
      have hI2 : Integrable (fun a ↦ M₁ * (p₂.2 a - p₂.1 a)) P := (h2u.sub h2l).const_mul M₁
      have hadd := integral_add hI1 hI2
      dsimp only [Pi.add_apply, Pi.sub_apply] at hadd ⊢
      rw [hadd, integral_const_mul, integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left h1int hM₂) (mul_le_mul_of_nonneg_left h2int hM₁))
    (fun hB₁ hB₂ _ hh ↦ let ⟨f, hf, g, hg, heq⟩ := Set.mem_mul.mp hh
      let ⟨p₁, hp₁, hpf⟩ := hB₁.2 f hf; let ⟨p₂, hp₂, hpg⟩ := hB₂.2 g hg
      ⟨p₁, hp₁, p₂, hp₂, fun a ↦ heq ▸ mulBracketPair_mem hM₁ hM₂ (hℱ_bdd f hf) (h𝒢_bdd g hg)
        hpf hpg a⟩)

/-- Pointwise product bound for `bracketingNumberL2` of uniformly bounded classes. -/
theorem bracketingNumberL2_mul_le (P : Measure α) [IsFiniteMeasure P] {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁)
    (hM₂ : 0 ≤ M₂) (ε₁ ε₂ : ℝ) {ℱ 𝒢 : Set (α → ℝ)} (hℱ_bdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ M₁)
    (h𝒢_bdd : ∀ g ∈ 𝒢, ∀ a, |g a| ≤ M₂) :
    bracketingNumberL2 P (M₂ * ε₁ + M₁ * ε₂) (ℱ * 𝒢) ≤
      bracketingNumberL2 P ε₁ ℱ * bracketingNumberL2 P ε₂ 𝒢 :=
  l2_prod_le (fun h ↦ by simp [h]) (fun h ↦ by simp [h]) (mulBracketPair M₁ M₂)
    (fun hB₁ hB₂ p₁ hp₁ p₂ hp₂ ↦ by
      obtain ⟨h1l, h1u, h1le, h1l2⟩ := hB₁.1 p₁ hp₁
      obtain ⟨h2l, h2u, h2le, h2l2⟩ := hB₂.1 p₂ hp₂
      have hae := mulBracketPair_ae M₁ M₂ h1l.aestronglyMeasurable h1u.aestronglyMeasurable
        h2l.aestronglyMeasurable h2u.aestronglyMeasurable
      have hpw := mulBracketPair_pointwise hM₁ hM₂ h1le h2le
      have hLl : MemLp (mulBracketPair M₁ M₂ p₁ p₂).1 2 P :=
        MemLp.of_bound hae.1 (M₁ * M₂) (ae_of_all P fun a ↦
          (Real.norm_eq_abs _).trans_le (hpw a).2.1)
      have hUl : MemLp (mulBracketPair M₁ M₂ p₁ p₂).2 2 P :=
        MemLp.of_bound hae.2 (M₁ * M₂) (ae_of_all P fun a ↦
          (Real.norm_eq_abs _).trans_le (hpw a).2.2.1)
      refine ⟨hLl, hUl, fun a ↦ (hpw a).1, ?_⟩
      have hrhs : MemLp (M₂ • (fun a ↦ p₁.2 a - p₁.1 a) + M₁ • (fun a ↦ p₂.2 a - p₂.1 a)) 2 P :=
        ((h1u.sub h1l).const_mul M₂).add ((h2u.sub h2l).const_mul M₁)
      have hn : l2Norm P (fun a ↦ (mulBracketPair M₁ M₂ p₁ p₂).2 a -
            (mulBracketPair M₁ M₂ p₁ p₂).1 a) ≤
          l2Norm P (M₂ • (fun a ↦ p₁.2 a - p₁.1 a) + M₁ • (fun a ↦ p₂.2 a - p₂.1 a)) :=
        Real.sqrt_le_sqrt (integral_mono (hUl.sub hLl).integrable_sq hrhs.integrable_sq
          fun a ↦ pow_le_pow_left₀ (sub_nonneg.mpr (hpw a).1) (hpw a).2.2.2 2)
      refine hn.trans ((l2Norm_add_le ((h1u.sub h1l).const_mul M₂)
        ((h2u.sub h2l).const_mul M₁)).trans ?_)
      rw [show (fun x ↦ M₂ * (p₁.2 - p₁.1) x) = M₂ • (fun a ↦ p₁.2 a - p₁.1 a) from rfl,
        show (fun x ↦ M₁ * (p₂.2 - p₂.1) x) = M₁ • (fun a ↦ p₂.2 a - p₂.1 a) from rfl,
        l2Norm_smul, l2Norm_smul, abs_of_nonneg hM₂, abs_of_nonneg hM₁]
      exact add_le_add (mul_le_mul_of_nonneg_left h1l2 hM₂) (mul_le_mul_of_nonneg_left h2l2 hM₁))
    (fun hB₁ hB₂ _ hh ↦ let ⟨f, hf, g, hg, heq⟩ := Set.mem_mul.mp hh
      let ⟨p₁, hp₁, hpf⟩ := hB₁.2 f hf; let ⟨p₂, hp₂, hpg⟩ := hB₂.2 g hg
      ⟨p₁, hp₁, p₂, hp₂, fun a ↦ heq ▸ mulBracketPair_mem hM₁ hM₂ (hℱ_bdd f hf) (h𝒢_bdd g hg)
        hpf hpg a⟩)

private lemma continuous_of_lipschitz_real {φ : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hφ : ∀ y₁ y₂, |φ y₁ - φ y₂| ≤ L * |y₁ - y₂|) : Continuous φ :=
  Metric.continuous_iff.mpr fun x η hη ↦ by
    rcases eq_or_lt_of_le hL with rfl | hLp
    · exact ⟨1, zero_lt_one, fun y _ ↦ by
        rw [Real.dist_eq]; exact (hφ y x).trans_lt (by simpa using hη)⟩
    · exact ⟨η / L, div_pos hη hLp, fun y hy ↦ by
        rw [Real.dist_eq] at hy ⊢
        exact (hφ y x).trans_lt ((mul_lt_mul_of_pos_left hy hLp).trans_eq
          (mul_div_cancel₀ η hLp.ne'))⟩

private def lipBracketPair (φ : ℝ → ℝ) (L : ℝ) (p : (α → ℝ) × (α → ℝ)) :
    (α → ℝ) × (α → ℝ) :=
  (fun a ↦ φ ((p.1 a + p.2 a) / 2) - L * ((p.2 a - p.1 a) / 2),
   fun a ↦ φ ((p.1 a + p.2 a) / 2) + L * ((p.2 a - p.1 a) / 2))

omit [MeasurableSpace α] in
private lemma lipBracketPair_mem {φ : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hφ : ∀ y₁ y₂, |φ y₁ - φ y₂| ≤ L * |y₁ - y₂|) {p : (α → ℝ) × (α → ℝ)} {f : α → ℝ}
    (hpf : ∀ a, p.1 a ≤ f a ∧ f a ≤ p.2 a) (a : α) :
    (lipBracketPair φ L p).1 a ≤ (φ ∘ f) a ∧ (φ ∘ f) a ≤ (lipBracketPair φ L p).2 a := by
  have hm : |f a - (p.1 a + p.2 a) / 2| ≤ (p.2 a - p.1 a) / 2 :=
    abs_le.mpr ⟨by linarith [(hpf a).1], by linarith [(hpf a).2]⟩
  have hd := abs_sub_le_iff.mp ((hφ (f a) ((p.1 a + p.2 a) / 2)).trans
    (mul_le_mul_of_nonneg_left hm hL))
  exact ⟨by dsimp [lipBracketPair]; linarith [hd.2], by dsimp [lipBracketPair]; linarith [hd.1]⟩

omit [MeasurableSpace α] in
private lemma lip_const_img {φ : ℝ → ℝ} (hφ : ∀ y₁ y₂, |φ y₁ - φ y₂| ≤ 0 * |y₁ - y₂|)
    {ℱ : Set (α → ℝ)} (hℱ : ℱ.Nonempty) : (fun f ↦ φ ∘ f) '' ℱ = {fun _ ↦ φ 0} := by
  ext g; simp only [mem_image, mem_singleton_iff]
  refine ⟨fun ⟨f, _, heq⟩ ↦ heq ▸ funext fun a ↦ by
      have h := hφ (f a) 0; simp only [zero_mul, abs_nonpos_iff, sub_eq_zero] at h; exact h,
    fun h ↦ let ⟨f, hf⟩ := hℱ; ⟨f, hf, h ▸ funext fun a ↦ by
      have h0 := hφ (f a) 0; simp only [zero_mul, abs_nonpos_iff, sub_eq_zero] at h0; exact h0⟩⟩

/-- Post-composition by an $L$-Lipschitz map $\varphi : \mathbb{R} \to \mathbb{R}$ preserves
finite `bracketingNumber`. -/
theorem bracketingNumber_comp_lipschitz_le (P : Measure α) [IsFiniteMeasure P] (φ : ℝ → ℝ)
    {L ε : ℝ} (hL : 0 ≤ L) (hφ : ∀ y₁ y₂, |φ y₁ - φ y₂| ≤ L * |y₁ - y₂|) (_hε : 0 ≤ ε)
    (ℱ : Set (α → ℝ)) :
    bracketingNumber P (L * ε) ((fun f ↦ φ ∘ f) '' ℱ) ≤ bracketingNumber P ε ℱ := by
  rcases eq_or_ne L 0 with rfl | hL0
  · rcases ℱ.eq_empty_or_nonempty with rfl | hℱ; · simp
    rw [zero_mul, lip_const_img hφ hℱ, bracketingNumber_singleton (integrable_const _) le_rfl]
    exact Order.one_le_iff_pos.mpr (bracketingNumber_pos_iff.mpr hℱ)
  have hcont := continuous_of_lipschitz_real hL hφ
  refine l1_map_le (lipBracketPair φ L) (fun hB p hp ↦ ?_) (by
    rintro B hB _ ⟨f, hf, rfl⟩; obtain ⟨p, hp, hpf⟩ := hB.2 f hf
    exact ⟨p, hp, lipBracketPair_mem hL hφ hpf⟩)
  obtain ⟨h1, h2, hle, hint⟩ := hB.1 p hp
  have hm := (h1.add h2).div_const 2; have hr := (h2.sub h1).div_const 2
  have hφm : Integrable (fun a ↦ φ ((p.1 a + p.2 a) / 2)) P :=
    ((integrable_const |φ 0|).add (hm.abs.const_mul L)).mono'
      (hcont.comp_aestronglyMeasurable hm.aestronglyMeasurable) (ae_of_all P fun a ↦ by
        rw [Real.norm_eq_abs, Pi.add_apply, Pi.add_apply]
        have htri : |φ ((p.1 a + p.2 a) / 2)| ≤ |φ 0| + L * |(p.1 a + p.2 a) / 2| := by
          linarith [abs_sub_abs_le_abs_sub (φ ((p.1 a + p.2 a) / 2)) (φ 0),
            show |φ ((p.1 a + p.2 a) / 2) - φ 0| ≤ L * |(p.1 a + p.2 a) / 2| by simpa using hφ _ 0]
        simpa [Pi.abs_apply,
          abs_of_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg hL (abs_nonneg _)))] using htri)
  refine ⟨hφm.sub (hr.const_mul L), hφm.add (hr.const_mul L), fun a ↦ by
      dsimp [lipBracketPair]
      linarith [mul_nonneg hL (div_nonneg (sub_nonneg.mpr (hle a)) zero_le_two)],
    ?_⟩
  rw [show (fun a ↦ (lipBracketPair φ L p).2 a - (lipBracketPair φ L p).1 a) =
      fun a ↦ L * (p.2 a - p.1 a) by ext a; dsimp [lipBracketPair]; ring, integral_const_mul]
  exact mul_le_mul_of_nonneg_left hint hL

/-- Post-composition by an $L$-Lipschitz map $\varphi : \mathbb{R} \to \mathbb{R}$ preserves
finite `bracketingNumberL2`. -/
theorem bracketingNumberL2_comp_lipschitz_le (P : Measure α) [IsFiniteMeasure P] (φ : ℝ → ℝ)
    {L ε : ℝ} (hL : 0 ≤ L) (hφ : ∀ y₁ y₂, |φ y₁ - φ y₂| ≤ L * |y₁ - y₂|) (_hε : 0 ≤ ε)
    (ℱ : Set (α → ℝ)) :
    bracketingNumberL2 P (L * ε) ((fun f ↦ φ ∘ f) '' ℱ) ≤ bracketingNumberL2 P ε ℱ := by
  rcases eq_or_ne L 0 with rfl | hL0
  · rcases ℱ.eq_empty_or_nonempty with rfl | hℱ; · simp
    rw [zero_mul, lip_const_img hφ hℱ, bracketingNumberL2_singleton (memLp_const _) le_rfl]
    exact Order.one_le_iff_pos.mpr (bracketingNumberL2_pos_iff.mpr hℱ)
  have hcont := continuous_of_lipschitz_real hL hφ
  refine l2_map_le (lipBracketPair φ L) (fun hB p hp ↦ ?_) (by
    rintro B hB _ ⟨f, hf, rfl⟩; obtain ⟨p, hp, hpf⟩ := hB.2 f hf
    exact ⟨p, hp, lipBracketPair_mem hL hφ hpf⟩)
  obtain ⟨h1, h2, hle, hl2⟩ := hB.1 p hp
  have hm : MemLp (fun a ↦ (p.1 a + p.2 a) / 2) 2 P := by
    simpa only [div_eq_inv_mul, Pi.add_apply] using (h1.add h2).const_mul (2⁻¹ : ℝ)
  have hr : MemLp (fun a ↦ L * ((p.2 a - p.1 a) / 2)) 2 P := by
    simpa only [div_eq_inv_mul, Pi.sub_apply] using ((h2.sub h1).const_mul (2⁻¹ : ℝ)).const_mul L
  have hφm : MemLp (fun a ↦ φ ((p.1 a + p.2 a) / 2)) 2 P :=
    ((memLp_const |φ 0|).add (hm.abs.const_mul L)).mono'
      (hcont.comp_aestronglyMeasurable hm.aestronglyMeasurable) (ae_of_all P fun a ↦ by
        rw [Real.norm_eq_abs, Pi.add_apply, Pi.abs_apply]
        have htri : |φ ((p.1 a + p.2 a) / 2)| ≤ |φ 0| + L * |(p.1 a + p.2 a) / 2| := by
          linarith [abs_sub_abs_le_abs_sub (φ ((p.1 a + p.2 a) / 2)) (φ 0),
            show |φ ((p.1 a + p.2 a) / 2) - φ 0| ≤ L * |(p.1 a + p.2 a) / 2| by simpa using hφ _ 0]
        simpa [abs_of_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg hL (abs_nonneg _)))] using htri)
  refine ⟨hφm.sub hr, hφm.add hr, fun a ↦ by
      dsimp [lipBracketPair]
      linarith [mul_nonneg hL (div_nonneg (sub_nonneg.mpr (hle a)) zero_le_two)],
    ?_⟩
  rw [show (fun a ↦ (lipBracketPair φ L p).2 a - (lipBracketPair φ L p).1 a) =
      L • (fun a ↦ p.2 a - p.1 a) by ext a; dsimp [lipBracketPair]; ring, l2Norm_smul,
    abs_of_nonneg hL]
  exact mul_le_mul_of_nonneg_left hl2 hL

/-- Pointwise absolute-value bound for `bracketingNumber`. -/
theorem bracketingNumber_abs_le (P : Measure α) [IsFiniteMeasure P] {ε : ℝ} (hε : 0 ≤ ε)
    (ℱ : Set (α → ℝ)) :
    bracketingNumber P ε ((fun f a ↦ |f a|) '' ℱ) ≤ bracketingNumber P ε ℱ := by
  simpa only [one_mul, Function.comp_def] using bracketingNumber_comp_lipschitz_le P abs zero_le_one
    (fun y₁ y₂ ↦ by simpa using abs_abs_sub_abs_le_abs_sub y₁ y₂) hε ℱ

/-- Pointwise absolute-value bound for `bracketingNumberL2`. -/
theorem bracketingNumberL2_abs_le (P : Measure α) [IsFiniteMeasure P] {ε : ℝ} (hε : 0 ≤ ε)
    (ℱ : Set (α → ℝ)) :
    bracketingNumberL2 P ε ((fun f a ↦ |f a|) '' ℱ) ≤ bracketingNumberL2 P ε ℱ := by
  simpa only [one_mul, Function.comp_def] using bracketingNumberL2_comp_lipschitz_le P abs
    zero_le_one (fun y₁ y₂ ↦ by simpa using abs_abs_sub_abs_le_abs_sub y₁ y₂) hε ℱ

/-- Pointwise maximum bound for `bracketingNumber`. -/
theorem bracketingNumber_max_le (P : Measure α) (ε₁ ε₂ : ℝ) (ℱ 𝒢 : Set (α → ℝ)) :
    bracketingNumber P (ε₁ + ε₂) (Set.image2 (fun f g a ↦ max (f a) (g a)) ℱ 𝒢) ≤
      bracketingNumber P ε₁ ℱ * bracketingNumber P ε₂ 𝒢 :=
  l1_prod_le (fun h ↦ by simp [h, Set.image2]) (fun h ↦ by simp [h, Set.image2])
    (fun p₁ p₂ ↦ (p₁.1 ⊔ p₂.1, p₁.2 ⊔ p₂.2))
    (fun hB₁ hB₂ p₁ hp₁ p₂ hp₂ ↦ by
      obtain ⟨h1l, h1u, h1le, h1int⟩ := hB₁.1 p₁ hp₁; obtain ⟨h2l, h2u, h2le, h2int⟩ := hB₂.1 p₂ hp₂
      refine ⟨h1l.sup h2l, h1u.sup h2u, fun a ↦ sup_le_sup (h1le a) (h2le a), ?_⟩
      refine (integral_mono ((h1u.sup h2u).sub (h1l.sup h2l)) ((h1u.sub h1l).add (h2u.sub h2l))
        fun a ↦ ?_).trans ?_
      · simp only [Pi.sub_apply, Pi.sup_apply, Pi.add_apply]
        rcases le_total (p₁.2 a) (p₂.2 a) with h2 | h2 <;>
          rcases le_total (p₁.1 a) (p₂.1 a) with h1 | h1 <;>
          simp [h1, h2] <;> linarith [h1le a, h2le a]
      · simpa only [Pi.sub_apply, Pi.add_apply] using
          (integral_add (h1u.sub h1l) (h2u.sub h2l)).le.trans (add_le_add h1int h2int))
    (by rintro B₁ B₂ hB₁ hB₂ _ ⟨f, hf, g, hg, rfl⟩
        obtain ⟨p₁, hp₁, hpf⟩ := hB₁.2 f hf; obtain ⟨p₂, hp₂, hpg⟩ := hB₂.2 g hg
        exact ⟨p₁, hp₁, p₂, hp₂, fun a ↦ ⟨sup_le_sup (hpf a).1 (hpg a).1,
          sup_le_sup (hpf a).2 (hpg a).2⟩⟩)

/-- Pointwise minimum bound for `bracketingNumber`. -/
theorem bracketingNumber_min_le (P : Measure α) (ε₁ ε₂ : ℝ) (ℱ 𝒢 : Set (α → ℝ)) :
    bracketingNumber P (ε₁ + ε₂) (Set.image2 (fun f g a ↦ min (f a) (g a)) ℱ 𝒢) ≤
      bracketingNumber P ε₁ ℱ * bracketingNumber P ε₂ 𝒢 := by
  have heq : Set.image2 (fun f g a ↦ min (f a) (g a)) ℱ 𝒢 =
      -(Set.image2 (fun f g a ↦ max (f a) (g a)) (-ℱ) (-𝒢)) := by
    ext h; simp only [Set.mem_neg, Set.mem_image2]
    refine ⟨fun ⟨f, hf, g, hg, heq'⟩ ↦ ⟨-f, by simpa, -g, by simpa, funext fun a ↦ by
        have ha : min (f a) (g a) = h a := congrFun heq' a
        simp only [Pi.neg_apply]
        rcases le_total (f a) (g a) with hle | hle
        · rw [min_eq_left hle] at ha; rw [max_eq_left (neg_le_neg hle), ha]
        · rw [min_eq_right hle] at ha; rw [max_eq_right (neg_le_neg hle), ha]⟩,
      fun ⟨f, hf, g, hg, heq'⟩ ↦ ⟨-f, hf, -g, hg, funext fun a ↦ by
        have ha : max (f a) (g a) = -h a := congrFun heq' a
        simp only [Pi.neg_apply]
        rcases le_total (f a) (g a) with hle | hle
        · rw [max_eq_right hle] at ha; rw [min_eq_right (neg_le_neg hle), ha, neg_neg]
        · rw [max_eq_left hle] at ha; rw [min_eq_left (neg_le_neg hle), ha, neg_neg]⟩⟩
  rw [heq, bracketingNumber_neg]
  simpa only [bracketingNumber_neg] using bracketingNumber_max_le P ε₁ ε₂ (-ℱ) (-𝒢)

/-- Algebraic Glivenko–Cantelli closure under pointwise addition and subtraction. -/
theorem isGlivenkoCantelli_add_of_bracketing (P : Measure α) [IsProbabilityMeasure P]
    {ℱ 𝒢 : Set (α → ℝ)} (hℱm : ∀ f ∈ ℱ, AEMeasurable f P) (h𝒢m : ∀ g ∈ 𝒢, AEMeasurable g P)
    (hℱbr : ∀ ε > 0, bracketingNumber P ε ℱ < ⊤)
    (h𝒢br : ∀ ε > 0, bracketingNumber P ε 𝒢 < ⊤) :
    IsGlivenkoCantelli P (ℱ + 𝒢) ∧ IsGlivenkoCantelli P (ℱ - 𝒢) :=
  ⟨isGlivenkoCantelli_of_bracketingNumber_lt_top P
      (by rintro _ ⟨f, hf, g, hg, rfl⟩; exact (hℱm f hf).add (h𝒢m g hg))
      (fun ε hε ↦ by
        have hle := bracketingNumber_add_le P (ε / 2) (ε / 2) ℱ 𝒢
        rw [add_halves] at hle
        exact hle.trans_lt (WithTop.mul_lt_top (hℱbr _ (half_pos hε)) (h𝒢br _ (half_pos hε)))),
   isGlivenkoCantelli_of_bracketingNumber_lt_top P
      (by rintro _ ⟨f, hf, g, hg, rfl⟩; exact (hℱm f hf).sub (h𝒢m g hg))
      (fun ε hε ↦ by
        have hle := bracketingNumber_sub_le P (ε / 2) (ε / 2) ℱ 𝒢
        rw [add_halves] at hle
        exact hle.trans_lt (WithTop.mul_lt_top (hℱbr _ (half_pos hε)) (h𝒢br _ (half_pos hε))))⟩

/-- Algebraic Glivenko–Cantelli closure under pointwise multiplication of bounded classes. -/
theorem isGlivenkoCantelli_mul_of_bracketing (P : Measure α) [IsProbabilityMeasure P]
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) {ℱ 𝒢 : Set (α → ℝ)}
    (hℱm : ∀ f ∈ ℱ, AEMeasurable f P) (h𝒢m : ∀ g ∈ 𝒢, AEMeasurable g P)
    (hℱ_bdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ M₁) (h𝒢_bdd : ∀ g ∈ 𝒢, ∀ a, |g a| ≤ M₂)
    (hℱbr : ∀ ε > 0, bracketingNumber P ε ℱ < ⊤)
    (h𝒢br : ∀ ε > 0, bracketingNumber P ε 𝒢 < ⊤) :
    IsGlivenkoCantelli P (ℱ * 𝒢) := by
  refine isGlivenkoCantelli_of_bracketingNumber_lt_top P
    (by rintro _ ⟨f, hf, g, hg, rfl⟩; exact (hℱm f hf).mul (h𝒢m g hg)) fun ε hε ↦ ?_
  let ε₁ := ε / (2 * (M₂ + 1)); let ε₂ := ε / (2 * (M₁ + 1))
  have hle : M₂ * ε₁ + M₁ * ε₂ ≤ ε := by
    have h1 : M₂ * ε₁ ≤ ε / 2 := by
      dsimp [ε₁]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) zero_lt_two]; nlinarith
    have h2 : M₁ * ε₂ ≤ ε / 2 := by
      dsimp [ε₂]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) zero_lt_two]; nlinarith
    linarith
  exact ((bracketingNumber_anti_eps (ℱ * 𝒢) hle).trans
    (bracketingNumber_mul_le P hM₁ hM₂ ε₁ ε₂ hℱ_bdd h𝒢_bdd)).trans_lt
    (WithTop.mul_lt_top (hℱbr ε₁ (by positivity)) (h𝒢br ε₂ (by positivity)))

/-- Algebraic Glivenko–Cantelli closure under Lipschitz post-composition. -/
theorem isGlivenkoCantelli_comp_lipschitz_of_bracketing (P : Measure α) [IsProbabilityMeasure P]
    (φ : ℝ → ℝ) {L : ℝ} (hL : 0 ≤ L) (hφ : ∀ y₁ y₂, |φ y₁ - φ y₂| ≤ L * |y₁ - y₂|)
    {ℱ : Set (α → ℝ)} (hℱm : ∀ f ∈ ℱ, AEMeasurable f P)
    (hℱbr : ∀ ε > 0, bracketingNumber P ε ℱ < ⊤) :
    IsGlivenkoCantelli P ((fun f ↦ φ ∘ f) '' ℱ) := by
  have hcont := continuous_of_lipschitz_real hL hφ
  refine isGlivenkoCantelli_of_bracketingNumber_lt_top P
    (by rintro _ ⟨f, hf, rfl⟩; exact hcont.measurable.comp_aemeasurable (hℱm f hf))
    fun ε hε ↦ ?_
  have hle : L * (ε / (L + 1)) ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  exact ((bracketingNumber_anti_eps _ hle).trans
    (bracketingNumber_comp_lipschitz_le P φ hL hφ (by positivity) ℱ)).trans_lt
    (hℱbr (ε / (L + 1)) (by positivity))

end BracketingCalculusOps
end ProbabilityTheory
