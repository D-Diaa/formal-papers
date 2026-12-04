module

public import PaperLib.Analysis.Analytic.PartialDeriv
public import PaperLib.Analysis.Distribution.SmoothMap

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Euclidean Multi-Index Partial Derivatives and Weighted Colombeau Seminorms

This module develops coordinate multi-index partial derivatives
`PaperLib.Colombeau.euclidPartialDeriv` on `EuclideanSpace ℝ (Fin d)` and the weighted $C^\infty$
seminorms `PaperLib.Colombeau.colombeauSeminorm` ($\mu_{q, l}$) on `SmoothMap Ω F` for open sets
`Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))`.

## Main declarations

* `PaperLib.Colombeau.euclidPartialDeriv`: multi-index coordinate partial derivative
  $\partial^\alpha f(x) = D^{|\alpha|} f(x)(e_{\sigma(0)}, \dots, e_{\sigma(|\alpha|-1)})$ on
  `EuclideanSpace ℝ (Fin d)`.
* Basic calculus API: `PaperLib.Colombeau.euclidPartialDeriv_def`,
  `PaperLib.Colombeau.euclidPartialDeriv_zero`, `PaperLib.Colombeau.euclidPartialDeriv_zero_fun`,
  `PaperLib.Colombeau.euclidPartialDeriv_const`,
  `PaperLib.Colombeau.euclidPartialDeriv_eq_partialDerivVec`,
  `PaperLib.Colombeau.euclidPartialDeriv_congr_of_eventuallyEq`,
  `PaperLib.Colombeau.euclidPartialDeriv_add`, `PaperLib.Colombeau.euclidPartialDeriv_neg`,
  `PaperLib.Colombeau.euclidPartialDeriv_sub`, `PaperLib.Colombeau.euclidPartialDeriv_smul`,
  `PaperLib.Colombeau.euclidPartialDeriv_single_add`,
  `PaperLib.Colombeau.euclidPartialDeriv_add_index`,
  `PaperLib.Colombeau.contDiffAt_euclidPartialDeriv`,
  `PaperLib.Colombeau.contDiffOn_euclidPartialDeriv`, and the multi-index Leibniz rule
  `PaperLib.Colombeau.euclidPartialDeriv_mul` over `[NormedCommRing A] [NormedAlgebra ℝ A]`.
* Norm equivalence with `iteratedFDeriv`:
  `PaperLib.Colombeau.norm_euclidPartialDeriv_le_norm_iteratedFDeriv`,
  `PaperLib.Colombeau.norm_iteratedFDeriv_le_mul_sup_euclidPartialDeriv`, and
  `PaperLib.Colombeau.norm_iteratedFDeriv_le_sum_euclidPartialDeriv`.
* Weighted $C^\infty$ seminorms on `SmoothMap Ω F`: `PaperLib.Colombeau.colombeauSeminorm`,
  `PaperLib.Colombeau.colombeauSeminorm_def`, `PaperLib.Colombeau.colombeauSeminorm_zero`,
  `PaperLib.Colombeau.colombeauSeminorm_neg`, `PaperLib.Colombeau.colombeauSeminorm_empty`,
  `PaperLib.Colombeau.colombeauSeminorm_le_iff`, `PaperLib.Colombeau.colombeauSeminorm_lt_top_iff`,
  `PaperLib.Colombeau.colombeauSeminorm_apply_le`, `PaperLib.Colombeau.colombeauSeminorm_add_le`,
  `PaperLib.Colombeau.colombeauSeminorm_sub_le`, `PaperLib.Colombeau.colombeauSeminorm_smul`,
  `PaperLib.Colombeau.colombeauSeminorm_smul_le`, `PaperLib.Colombeau.colombeauSeminorm_mono_q`,
  `PaperLib.Colombeau.colombeauSeminorm_mono_l`, `PaperLib.Colombeau.colombeauSeminorm_mul_le`,
  and `PaperLib.Colombeau.colombeauSeminorm_iteratedFDeriv_apply_le`.
* Non-vacuity benchmarks: `PaperLib.Colombeau.colombeauSeminorm_const_top_zero` and
  `PaperLib.Colombeau.colombeauSeminorm_const_top_pos_eq_top`.
-/

public section

open Filter Finset Function Metric Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace PaperLib.Colombeau

/-! ### Section 1: Euclidean Multi-Index Partial Derivatives -/

section EuclidPartialDeriv

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Euclidean coordinate multi-index partial derivative $\partial^\alpha f(x)$ of a map
`f : EuclideanSpace ℝ (Fin d) → F`, defined by evaluating `iteratedFDeriv ℝ α.degree f x` on the
canonical tuple of standard basis vectors `EuclideanSpace.single (α.coordFun k) 1`. -/
@[expose] noncomputable def euclidPartialDeriv (α : MultiIndex d)
    (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) : F :=
  iteratedFDeriv ℝ α.degree f x fun k ↦ EuclideanSpace.single (α.coordFun k) 1

/-- Definitional unfolding of `euclidPartialDeriv`. -/
theorem euclidPartialDeriv_def (α : MultiIndex d)
    (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) :
    euclidPartialDeriv α f x =
      iteratedFDeriv ℝ α.degree f x fun k ↦ EuclideanSpace.single (α.coordFun k) 1 :=
  rfl

/-- The zeroth multi-index partial derivative is the function itself. -/
@[simp, grind =]
theorem euclidPartialDeriv_zero (f : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidPartialDeriv (0 : MultiIndex d) f x = f x := by
  have hcast : ∀ (m : ℕ), m = 0 → ∀ (v : Fin m → EuclideanSpace ℝ (Fin d)),
      iteratedFDeriv ℝ m f x v = f x := by
    rintro _ rfl v; exact iteratedFDeriv_zero_apply v
  rw [euclidPartialDeriv_def]
  exact hcast (0 : MultiIndex d).degree MultiIndex.degree_zero _

/-- Every multi-index partial derivative of the zero function vanishes. -/
@[simp]
theorem euclidPartialDeriv_zero_fun (α : MultiIndex d) (x : EuclideanSpace ℝ (Fin d)) :
    euclidPartialDeriv α (0 : EuclideanSpace ℝ (Fin d) → F) x = 0 := by
  simp [euclidPartialDeriv_def]

/-- Every positive-degree multi-index partial derivative of a constant function vanishes. -/
theorem euclidPartialDeriv_const (c : F) (α : MultiIndex d)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidPartialDeriv α (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) x =
      if α = 0 then c else 0 := by
  by_cases hα : α = 0
  · subst hα; simp
  · simp only [hα, ↓reduceIte, euclidPartialDeriv_def]
    rw [iteratedFDeriv_const_of_ne (by rwa [ne_eq, MultiIndex.degree_eq_zero_iff])]
    simp

private def euclidCoordEquiv (d : ℕ) : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm

private lemma euclidCoordEquiv_apply (y : Fin d → ℝ) :
    euclidCoordEquiv d y = WithLp.toLp 2 y := rfl

/-- `euclidPartialDeriv` on `EuclideanSpace ℝ (Fin d)` coincides with `partialDerivVec ℝ` composed
with the canonical coordinate equivalence `WithLp.toLp 2`. -/
theorem euclidPartialDeriv_eq_partialDerivVec (α : MultiIndex d)
    (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) :
    euclidPartialDeriv α f x =
      partialDerivVec ℝ α (f ∘ WithLp.toLp 2) (WithLp.ofLp x) := by
  let e := euclidCoordEquiv d
  have he : iteratedFDeriv ℝ α.degree (f ∘ e) (e.symm x) =
      (iteratedFDeriv ℝ α.degree f (e (e.symm x))).compContinuousLinearMap fun _ ↦ e := by
    simpa only [← iteratedFDerivWithin_univ, Set.preimage_univ] using
      e.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (Set.mem_univ (e (e.symm x))) α.degree
  rw [partialDerivVec_def]
  change euclidPartialDeriv α f x =
    iteratedFDeriv ℝ α.degree (f ∘ e) (e.symm x) fun k ↦ Pi.single (α.coordFun k) 1
  rw [he, e.apply_symm_apply x]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, euclidPartialDeriv_def]
  congr 1 with k

/-- `euclidPartialDeriv` depends only on the germ of `f` at `x`. -/
theorem euclidPartialDeriv_congr_of_eventuallyEq {f g : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} (h : f =ᶠ[𝓝 x] g) (α : MultiIndex d) :
    euclidPartialDeriv α f x = euclidPartialDeriv α g x := by
  rw [euclidPartialDeriv_def, euclidPartialDeriv_def,
    (Filter.EventuallyEq.iteratedFDeriv ℝ h α.degree).self_of_nhds]

/-- Additivity of `euclidPartialDeriv` at a point of `ContDiffAt ℝ α.degree`. -/
theorem euclidPartialDeriv_add {f g : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} {α : MultiIndex d}
    (hf : ContDiffAt ℝ α.degree f x) (hg : ContDiffAt ℝ α.degree g x) :
    euclidPartialDeriv α (f + g) x =
      euclidPartialDeriv α f x + euclidPartialDeriv α g x := by
  simp only [euclidPartialDeriv_def, iteratedFDeriv_add_apply hf hg, add_apply]

/-- Negation commutes with `euclidPartialDeriv`. -/
@[simp]
theorem euclidPartialDeriv_neg (α : MultiIndex d) (f : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidPartialDeriv α (-f) x = -euclidPartialDeriv α f x := by
  simp only [euclidPartialDeriv_def, iteratedFDeriv_neg_apply, neg_apply]

/-- Subtraction commutes with `euclidPartialDeriv` at a point of `ContDiffAt ℝ α.degree`. -/
theorem euclidPartialDeriv_sub {f g : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} {α : MultiIndex d}
    (hf : ContDiffAt ℝ α.degree f x) (hg : ContDiffAt ℝ α.degree g x) :
    euclidPartialDeriv α (f - g) x =
      euclidPartialDeriv α f x - euclidPartialDeriv α g x := by
  have hg_neg : ContDiffAt ℝ α.degree (-g) x := hg.neg
  have hsub : f - g = f + -g := sub_eq_add_neg f g
  rw [hsub, euclidPartialDeriv_add hf hg_neg, euclidPartialDeriv_neg, sub_eq_add_neg]

/-- Constant scalar multiplication commutes with `euclidPartialDeriv` at `ContDiffAt ℝ α.degree`.
-/
theorem euclidPartialDeriv_smul {R : Type*} [DistribSMul R F] [SMulCommClass ℝ R F]
    [ContinuousConstSMul R F] {f : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} {α : MultiIndex d}
    (c : R) (hf : ContDiffAt ℝ α.degree f x) :
    euclidPartialDeriv α (c • f) x = c • euclidPartialDeriv α f x := by
  simp only [euclidPartialDeriv_def, iteratedFDeriv_const_smul_apply hf, smul_apply]

/-- Smoothness at a point is preserved by `euclidPartialDeriv` with the expected order loss. -/
theorem contDiffAt_euclidPartialDeriv {m n : WithTop ℕ∞}
    {f : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (α : MultiIndex d) (hf : ContDiffAt ℝ n f x) (hmn : m + α.degree ≤ n) :
    ContDiffAt ℝ m (euclidPartialDeriv α f) x := by
  have hiter : ContDiffAt ℝ m (iteratedFDeriv ℝ α.degree f) x := hf.iteratedFDeriv_right hmn
  exact (ContinuousMultilinearMap.apply ℝ
    (fun _ : Fin α.degree ↦ EuclideanSpace ℝ (Fin d)) F
    (fun k ↦ EuclideanSpace.single (α.coordFun k) 1)).contDiff.contDiffAt.comp x hiter

/-- Smoothness on an open set `s` is preserved by `euclidPartialDeriv` with the expected order
loss. -/
theorem contDiffOn_euclidPartialDeriv {m n : WithTop ℕ∞}
    {s : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → F}
    (α : MultiIndex d) (hf : ContDiffOn ℝ n f s) (hs : IsOpen s) (hmn : m + α.degree ≤ n) :
    ContDiffOn ℝ m (euclidPartialDeriv α f) s :=
  fun _ hx ↦ (contDiffAt_euclidPartialDeriv α (hf.contDiffAt (hs.mem_nhds hx)) hmn).contDiffWithinAt

/-- Incrementing coordinate `i` of `α` differentiates `euclidPartialDeriv α f` in the `i`-th
Euclidean basis direction, at any point where `f` is `C^{|α| + 1}`. -/
theorem euclidPartialDeriv_single_add {f : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} (i : Fin d) (α : MultiIndex d)
    (hf : ContDiffAt ℝ (α.degree + 1 : ℕ) f x) :
    euclidPartialDeriv (Pi.single i 1 + α) f x =
      fderiv ℝ (euclidPartialDeriv α f) x (EuclideanSpace.single i 1) := by
  let e := euclidCoordEquiv d
  have hcomp : ContDiffAt ℝ (α.degree + 1 : ℕ) (f ∘ WithLp.toLp 2) (WithLp.ofLp x) :=
    hf.comp (WithLp.ofLp x) e.contDiff.contDiffAt
  have hfun : partialDerivVec ℝ α (f ∘ WithLp.toLp 2) = euclidPartialDeriv α f ∘ e :=
    funext fun y ↦ (euclidPartialDeriv_eq_partialDerivVec α f (e y)).symm
  rw [euclidPartialDeriv_eq_partialDerivVec, partialDerivVec_single_add i α hcomp, hfun,
    ContinuousLinearEquiv.comp_right_fderiv]
  simp [e, euclidCoordEquiv_apply]

/-- Composition of Euclidean multi-index partial derivatives:
`∂^{β + α} f(x) = ∂^β (∂^α f)(x)` when `f` is `C^{|β| + |α|}` at `x`. -/
theorem euclidPartialDeriv_add_index {f : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} (β α : MultiIndex d)
    (hf : ContDiffAt ℝ (β.degree + α.degree : ℕ) f x) :
    euclidPartialDeriv (β + α) f x = euclidPartialDeriv β (euclidPartialDeriv α f) x := by
  induction hn : β.degree generalizing β x with
  | zero =>
    have hβ : β = 0 := MultiIndex.eq_zero_of_degree_eq_zero hn
    subst hβ; simp
  | succ n ih =>
    have hβ_ne : β ≠ 0 := fun h ↦ by subst h; simp at hn
    have hex : ∃ i : Fin d, 0 < β i := by
      by_contra! h; exact hβ_ne (funext fun i ↦ Nat.eq_zero_of_le_zero (h i))
    rcases hex with ⟨i, hi⟩
    let β' : MultiIndex d := β - Pi.single i 1
    have hβ_eq : β = Pi.single i 1 + β' := by
      ext j
      by_cases hji : j = i
      · subst hji; simp only [β', Pi.add_apply, Pi.single_eq_same, Pi.sub_apply]; omega
      · simp [β', hji]
    have hβ'_deg : β'.degree = n := by
      have h := congr_arg MultiIndex.degree hβ_eq
      rw [MultiIndex.degree_add, MultiIndex.degree_single, hn] at h; omega
    have hcd_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (n + α.degree : ℕ) f y := by
      have hne_infty : ((β.degree + α.degree : ℕ) : WithTop ℕ∞) ≠ (∞ : WithTop ℕ∞) :=
        fun h ↦ ENat.natCast_ne_top _ (WithTop.coe_injective h)
      filter_upwards [hf.eventually hne_infty] with y hy; exact hy.of_le (by norm_cast; omega)
    have hcd_α : ContDiffAt ℝ (n + 1 : ℕ) (euclidPartialDeriv α f) x :=
      contDiffAt_euclidPartialDeriv α hf (by norm_cast; omega)
    rw [hβ_eq, add_assoc]
    have h1 := euclidPartialDeriv_single_add i (β' + α)
      (by simpa [MultiIndex.degree_add, hβ'_deg, hn, add_assoc, add_comm, add_left_comm] using hf)
    have h2 := euclidPartialDeriv_single_add i β' (by simpa [hβ'_deg] using hcd_α)
    rw [h1, h2]
    have hev : euclidPartialDeriv (β' + α) f =ᶠ[𝓝 x]
        euclidPartialDeriv β' (euclidPartialDeriv α f) := by
      filter_upwards [hcd_ev] with y hy; exact ih β' (by rwa [hβ'_deg]) hβ'_deg
    rw [hev.fderiv_eq]

private lemma choose_add_single_left (α' γ : MultiIndex d) (i : Fin d)
    (hγle : γ ≤ Pi.single i 1 + α') :
    ((if 1 ≤ γ i then α'.choose (γ - Pi.single i 1) else 0) +
      (if γ ≤ α' then α'.choose γ else 0) : ℕ) =
      MultiIndex.choose (Pi.single i 1 + α') γ := by
  classical
  set e : MultiIndex d := Pi.single i 1
  have hprod_erase : ∏ j ∈ Finset.univ.erase i, ((e + α') j).choose (γ j) =
      ∏ j ∈ Finset.univ.erase i, (α' j).choose (γ j) :=
    Finset.prod_congr rfl fun j hj ↦ by simp [e, Finset.ne_of_mem_erase hj]
  have hprod_sub : ∏ j ∈ Finset.univ.erase i, (α' j).choose ((γ - e) j) =
      ∏ j ∈ Finset.univ.erase i, (α' j).choose (γ j) :=
    Finset.prod_congr rfl fun j hj ↦ by simp [e, Finset.ne_of_mem_erase hj]
  have hle_iff : γ ≤ α' ↔ γ i ≤ α' i :=
    ⟨fun h ↦ h i, fun hi' j ↦ by
      by_cases hji : j = i
      · subst hji; exact hi'
      · simpa [e, hji] using hγle j⟩
  rw [MultiIndex.choose_eq_mul_prod_erase (e + α') γ i, hprod_erase]
  have h1 : (if γ ≤ α' then α'.choose γ else 0) =
      (α' i).choose (γ i) * ∏ j ∈ Finset.univ.erase i, (α' j).choose (γ j) := by
    by_cases hle : γ ≤ α'
    · simp [hle, MultiIndex.choose_eq_mul_prod_erase α' γ i]
    · have hgt : α' i < γ i := by rw [hle_iff] at hle; omega
      simp [hle, Nat.choose_eq_zero_of_lt hgt]
  rw [h1]
  by_cases hγi : 1 ≤ γ i
  · have hch : α'.choose (γ - e) =
        (α' i).choose ((γ - e) i) * ∏ j ∈ Finset.univ.erase i, (α' j).choose ((γ - e) j) :=
      MultiIndex.choose_eq_mul_prod_erase α' (γ - e) i
    simp only [hγi, ↓reduceIte]
    rw [hch, hprod_sub, ← add_mul]
    congr 1
    obtain ⟨m, hm⟩ : ∃ m, γ i = m + 1 := ⟨γ i - 1, by omega⟩
    have hsub_i : (γ - e) i = m := by simp [e, hm]
    rw [hsub_i, hm, Pi.add_apply, show e i = 1 from by simp [e], add_comm 1 (α' i),
      Nat.choose_succ_succ, add_comm]
  · have hγi0 : γ i = 0 := by omega
    simp [hγi0, e]

private lemma sum_iicFinset_add_single_left {A : Type*} [AddCommMonoid A] [Module ℝ A]
    (α' : MultiIndex d) (i : Fin d) (F_term : MultiIndex d → A)
    (G_term : MultiIndex d → A)
    (hG : ∀ γ, 1 ≤ γ i → γ ≤ Pi.single i 1 + α' → G_term (γ - Pi.single i 1) = F_term γ) :
    ∑ β ∈ MultiIndex.iicFinset α', (α'.choose β : ℝ) • G_term β =
      ∑ γ ∈ MultiIndex.iicFinset (Pi.single i 1 + α'),
        (if 1 ≤ γ i then (α'.choose (γ - Pi.single i 1) : ℝ) else 0) • F_term γ := by
  classical
  let e : MultiIndex d := Pi.single i 1
  symm
  have hite : ∀ γ ∈ MultiIndex.iicFinset (e + α'),
      (if 1 ≤ γ i then (α'.choose (γ - e) : ℝ) else 0) • F_term γ =
        if 1 ≤ γ i then (α'.choose (γ - e) : ℝ) • F_term γ else 0 := fun γ _ ↦ by
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hite, ← Finset.sum_filter]
  refine Finset.sum_bij (fun γ _ ↦ γ - e) ?_ ?_ ?_ ?_
  · intro γ hγ
    simp only [Finset.mem_filter, MultiIndex.mem_iicFinset_iff] at hγ ⊢
    intro j
    by_cases hji : j = i
    · subst hji; have h_j := hγ.1 j
      simp only [e, Pi.add_apply, Pi.single_eq_same] at h_j
      simp only [e, Pi.sub_apply, Pi.single_eq_same]; omega
    · simpa [e, hji] using hγ.1 j
  · intro γ₁ hγ₁ γ₂ hγ₂ heq
    simp only [Finset.mem_filter] at hγ₁ hγ₂; ext j; have hj := congr_fun heq j
    by_cases hji : j = i
    · subst hji; simp only [Pi.sub_apply, e, Pi.single_eq_same] at hj; omega
    · simpa [e, hji] using hj
  · intro β hβ
    refine ⟨e + β, ?_, by ext j; simp [e]⟩
    simp only [Finset.mem_filter, MultiIndex.mem_iicFinset_iff]
    refine ⟨fun j ↦ ?_, by simp [e]⟩
    have hle_j : β j ≤ α' j := MultiIndex.mem_iicFinset_iff.mp hβ j
    simp only [Pi.add_apply]; omega
  · intro γ hγ
    simp only [Finset.mem_filter, MultiIndex.mem_iicFinset_iff] at hγ
    rw [hG γ hγ.2 hγ.1]

/-- **Multi-index Leibniz rule** on `EuclideanSpace ℝ (Fin d)` with values in a normed
commutative `ℝ`-algebra `A` (covering both `ℝ` and `ℂ`): at any point `x` where `f` and `g` are
`C^{|α|}`,
`∂^α (f * g)(x) = ∑_{β ≤ α} C(α, β) • (∂^β f(x) * ∂^{α - β} g(x))`. -/
theorem euclidPartialDeriv_mul {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    {f g : EuclideanSpace ℝ (Fin d) → A} {x : EuclideanSpace ℝ (Fin d)}
    (α : MultiIndex d) (hf : ContDiffAt ℝ α.degree f x) (hg : ContDiffAt ℝ α.degree g x) :
    euclidPartialDeriv α (f * g) x =
      ∑ β ∈ MultiIndex.iicFinset α,
        (α.choose β : ℝ) •
          (euclidPartialDeriv β f x * euclidPartialDeriv (α - β) g x) := by
  induction hn : α.degree generalizing α x with
  | zero =>
    have hα : α = 0 := MultiIndex.eq_zero_of_degree_eq_zero hn
    subst hα
    have h0sub : (0 - 0 : MultiIndex d) = 0 := funext fun _ ↦ rfl
    rw [MultiIndex.iicFinset_zero, Finset.sum_singleton, h0sub]
    simp [MultiIndex.choose_self]
  | succ n ih =>
    have hα_ne : α ≠ 0 := fun h ↦ by subst h; simp at hn
    have hex : ∃ i : Fin d, 0 < α i := by
      by_contra! h; exact hα_ne (funext fun i ↦ Nat.eq_zero_of_le_zero (h i))
    rcases hex with ⟨i, hi⟩
    let e : MultiIndex d := Pi.single i 1
    let α' : MultiIndex d := α - e
    have hα_eq : α = e + α' := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [α', e]; omega
      · simp [α', e, hji]
    have hα'_deg : α'.degree = n := by
      have h := congr_arg MultiIndex.degree hα_eq
      rw [MultiIndex.degree_add, MultiIndex.degree_single, hn] at h; omega
    have hfg : ContDiffAt ℝ (α'.degree + 1 : ℕ) (f * g) x := by
      rw [hα'_deg, ← hn]; exact hf.mul hg
    rw [hα_eq, euclidPartialDeriv_single_add i α' hfg]
    have hne_infty : ((α.degree : ℕ) : WithTop ℕ∞) ≠ (∞ : WithTop ℕ∞) := by simp
    have hf_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ α'.degree f y := by
      filter_upwards [hf.eventually hne_infty] with y hy; exact hy.of_le (by norm_cast; omega)
    have hg_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ α'.degree g y := by
      filter_upwards [hg.eventually hne_infty] with y hy; exact hy.of_le (by norm_cast; omega)
    have hev : euclidPartialDeriv α' (f * g) =ᶠ[𝓝 x]
        fun y ↦ ∑ β ∈ MultiIndex.iicFinset α',
          (α'.choose β : ℝ) •
            (euclidPartialDeriv β f y * euclidPartialDeriv (α' - β) g y) := by
      filter_upwards [hf_ev, hg_ev] with y hyf hyg; exact ih α' hyf hyg hα'_deg
    rw [hev.fderiv_eq]
    have hdiff_pd : ∀ {h : EuclideanSpace ℝ (Fin d) → A} (γ : MultiIndex d),
        ContDiffAt ℝ (γ.degree + 1 : ℕ) h x →
        HasFDerivAt (euclidPartialDeriv γ h) (fderiv ℝ (euclidPartialDeriv γ h) x) x :=
      fun {h} γ hh ↦
        (contDiffAt_euclidPartialDeriv γ hh (by norm_cast; omega)).differentiableAt
          one_ne_zero |>.hasFDerivAt
    have hterm_diff : ∀ β ∈ MultiIndex.iicFinset α',
        HasFDerivAt
          (fun y ↦ (α'.choose β : ℝ) •
            (euclidPartialDeriv β f y * euclidPartialDeriv (α' - β) g y))
          ((α'.choose β : ℝ) •
            ((euclidPartialDeriv β f x) • fderiv ℝ (euclidPartialDeriv (α' - β) g) x +
             (euclidPartialDeriv (α' - β) g x) • fderiv ℝ (euclidPartialDeriv β f) x)) x := by
      intro β hβ
      have hβle : β ≤ α' := MultiIndex.mem_iicFinset_iff.mp hβ
      have hβdeg : β.degree ≤ α'.degree := Finset.sum_le_sum fun j _ ↦ hβle j
      have hsubdeg : (α' - β).degree ≤ α'.degree := by rw [MultiIndex.degree_sub hβle]; omega
      exact ((hdiff_pd β (hf.of_le (by norm_cast; omega))).fun_mul
        (hdiff_pd (α' - β) (hg.of_le (by norm_cast; omega)))).const_smul (α'.choose β : ℝ)
    rw [(HasFDerivAt.fun_sum (u := MultiIndex.iicFinset α') hterm_diff).fderiv, sum_apply]
    let F_term : MultiIndex d → A := fun γ ↦
      euclidPartialDeriv γ f x * euclidPartialDeriv (e + α' - γ) g x
    have hrhs_terms :
        ∑ β ∈ MultiIndex.iicFinset α',
          (((α'.choose β : ℝ) •
            ((euclidPartialDeriv β f x) • fderiv ℝ (euclidPartialDeriv (α' - β) g) x +
             (euclidPartialDeriv (α' - β) g x) • fderiv ℝ (euclidPartialDeriv β f) x))
            (EuclideanSpace.single i 1)) =
        ∑ β ∈ MultiIndex.iicFinset α',
          (α'.choose β : ℝ) •
            (euclidPartialDeriv (e + β) f x * euclidPartialDeriv (α' - β) g x) +
        ∑ β ∈ MultiIndex.iicFinset α',
          (α'.choose β : ℝ) •
            (euclidPartialDeriv β f x * euclidPartialDeriv (e + (α' - β)) g x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      have hβle : β ≤ α' := MultiIndex.mem_iicFinset_iff.mp hβ
      have hβdeg : β.degree ≤ α'.degree := Finset.sum_le_sum fun j _ ↦ hβle j
      have hsubdeg : (α' - β).degree ≤ α'.degree := by rw [MultiIndex.degree_sub hβle]; omega
      simp only [smul_apply, add_apply,
        ← euclidPartialDeriv_single_add i β (hf.of_le (by norm_cast; omega)),
        ← euclidPartialDeriv_single_add i (α' - β) (hg.of_le (by norm_cast; omega)),
        smul_eq_mul, e]
      rw [smul_add, mul_comm (euclidPartialDeriv (α' - β) g x), add_comm]
    rw [hrhs_terms]
    have hsum1 := sum_iicFinset_add_single_left α' i F_term
      (fun β ↦ euclidPartialDeriv (e + β) f x * euclidPartialDeriv (α' - β) g x)
      fun γ hγi _ ↦ by
        have hsub1 : (γ - Pi.single i 1 : MultiIndex d) = γ - e := rfl
        have hge : e + (γ - e) = γ := by
          ext j; by_cases hji : j = i
          · subst hji; simp [e]; omega
          · simp [e, hji]
        have hsub : α' - (γ - e) = e + α' - γ := by
          ext j; by_cases hji : j = i
          · subst hji; simp [e]; omega
          · simp [e, hji]
        rw [hsub1, hge, hsub]
    have hsum2 :
        ∑ β ∈ MultiIndex.iicFinset α', (α'.choose β : ℝ) •
            (euclidPartialDeriv β f x * euclidPartialDeriv (e + (α' - β)) g x) =
        ∑ γ ∈ MultiIndex.iicFinset (e + α'),
          (if γ ≤ α' then (α'.choose γ : ℝ) else 0) • F_term γ := by
      symm
      have hite : ∀ γ ∈ MultiIndex.iicFinset (e + α'),
          (if γ ≤ α' then (α'.choose γ : ℝ) else 0) • F_term γ =
            if γ ≤ α' then (α'.choose γ : ℝ) • F_term γ else 0 := fun γ _ ↦ by
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hite, ← Finset.sum_filter]
      have hfilt : (MultiIndex.iicFinset (e + α')).filter (fun γ ↦ γ ≤ α') =
          MultiIndex.iicFinset α' := by
        ext γ; simp only [Finset.mem_filter, MultiIndex.mem_iicFinset_iff, and_iff_right_iff_imp]
        exact fun hle j ↦ (hle j).trans (Nat.le_add_left _ _)
      rw [hfilt]
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      have hsub : e + (α' - β) = e + α' - β := by
        ext j; have hle_j : β j ≤ α' j := MultiIndex.mem_iicFinset_iff.mp hβ j
        simp only [Pi.add_apply, Pi.sub_apply]; omega
      rw [hsub]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    rw [← add_smul]
    have hcast : (((if 1 ≤ γ i then α'.choose (γ - e) else 0) +
        (if γ ≤ α' then α'.choose γ else 0) : ℕ) : ℝ) = ((e + α').choose γ : ℝ) := by
      exact_mod_cast choose_add_single_left α' γ i (MultiIndex.mem_iicFinset_iff.mp hγ)
    rw [show (if 1 ≤ γ i then (α'.choose (γ - e) : ℝ) else 0) +
        (if γ ≤ α' then (α'.choose γ : ℝ) else 0) = ((e + α').choose γ : ℝ) by
      simpa only [Nat.cast_add, apply_ite (Nat.cast (R := ℝ)), Nat.cast_zero] using hcast]

/-! ### Section 1b: Two-Sided Comparison with `iteratedFDeriv` -/

/-- A Euclidean coordinate multi-index partial derivative is bounded in norm by the corresponding
iterated Fréchet derivative norm. -/
theorem norm_euclidPartialDeriv_le_norm_iteratedFDeriv (α : MultiIndex d)
    (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) :
    ‖euclidPartialDeriv α f x‖ ≤ ‖iteratedFDeriv ℝ α.degree f x‖ := by
  rw [euclidPartialDeriv_def]
  refine ((iteratedFDeriv ℝ α.degree f x).le_opNorm _).trans_eq ?_
  have hprod : ∏ k : Fin α.degree, ‖EuclideanSpace.single (α.coordFun k) (1 : ℝ)‖ = 1 :=
    Finset.prod_eq_one fun k _ ↦ by
      simp [(EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 (α.coordFun k)]
  rw [hprod, mul_one]

private def liftTailPerm {n : ℕ} (τ : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin (n + 2)) where
  toFun k := Fin.cases 0 (fun m ↦ (τ m).succ) k
  invFun k := Fin.cases 0 (fun m ↦ (τ.symm m).succ) k
  left_inv k := Fin.cases rfl (fun m ↦ by simp) k
  right_inv k := Fin.cases rfl (fun m ↦ by simp) k

@[simp] private lemma liftTailPerm_zero {n : ℕ} (τ : Equiv.Perm (Fin (n + 1))) :
    liftTailPerm τ 0 = 0 := rfl

@[simp] private lemma liftTailPerm_succ {n : ℕ} (τ : Equiv.Perm (Fin (n + 1)))
    (m : Fin (n + 1)) : liftTailPerm τ m.succ = (τ m).succ := rfl

private theorem iteratedFDeriv_comp_perm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → F} {x : E} :
    ∀ {n : ℕ}, ContDiffAt ℝ n f x →
      ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → E),
        iteratedFDeriv ℝ n f x (v ∘ σ) = iteratedFDeriv ℝ n f x v
  | 0, _, σ, v => by rw [show v ∘ σ = v from funext fun k ↦ Fin.elim0 k]
  | 1, _, σ, v => by
    rw [show v ∘ σ = v from funext fun k ↦ by rw [Function.comp_apply, Subsingleton.elim (σ k) k]]
  | n + 2, hf, σ, v => by
    have hcd2 : ContDiffAt ℝ 2 (iteratedFDeriv ℝ n f) x :=
      hf.iteratedFDeriv_right (by norm_cast; omega)
    have hcurry (w : Fin (n + 2) → E) :
        iteratedFDeriv ℝ (n + 2) f x w =
          fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ n f)) x (w 0) (w 1) (Fin.tail (Fin.tail w)) := by
      let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ E) F).symm
      have hfd : fderiv ℝ (iteratedFDeriv ℝ (n + 1) f) x =
          L.toContinuousLinearEquiv.toContinuousLinearMap.comp
            (fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ n f)) x) := by
        rw [iteratedFDeriv_succ_eq_comp_left]
        exact (L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x
          ((hcd2.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt).fderiv
      rw [iteratedFDeriv_succ_apply_left, hfd]; rfl
    have hswap01 (w : Fin (n + 2) → E) :
        iteratedFDeriv ℝ (n + 2) f x (w ∘ Equiv.swap 0 1) = iteratedFDeriv ℝ (n + 2) f x w := by
      rw [hcurry, hcurry]
      have hsymm := (hcd2.isSymmSndFDerivAt (by simp)).eq (w 1) (w 0)
      have htail2 : Fin.tail (Fin.tail (w ∘ Equiv.swap 0 1)) = Fin.tail (Fin.tail w) := by
        ext k
        have h0 : k.succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
        have h1 : k.succ.succ ≠ (1 : Fin (n + 2)) :=
          fun h ↦ Fin.succ_ne_zero k (Fin.succ_injective _ h)
        simp [Fin.tail, Equiv.swap_apply_of_ne_of_ne h0 h1]
      simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, htail2, hsymm]
    have hlift (τ : Equiv.Perm (Fin (n + 1))) (u : Fin (n + 2) → E) :
        iteratedFDeriv ℝ (n + 2) f x (u ∘ liftTailPerm τ) = iteratedFDeriv ℝ (n + 2) f x u := by
      have hf1 : ContDiffAt ℝ (n + 1 : ℕ) f x := hf.of_le (by norm_cast; omega)
      have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ (n + 1) f) x :=
        (hf.iteratedFDeriv_right (m := 1) (by norm_cast; omega)).differentiableAt one_ne_zero
      have hcomp_tail : u ∘ liftTailPerm τ = Fin.cons (u 0) (Fin.tail u ∘ τ) := by
        ext k; refine Fin.cases rfl (fun m ↦ ?_) k
        change u (liftTailPerm τ m.succ) = Fin.tail u (τ m); rw [liftTailPerm_succ]; rfl
      rw [hcomp_tail, hdiff.iteratedFDeriv_succ_apply_left', hdiff.iteratedFDeriv_succ_apply_left']
      simp only [Fin.cons_zero, Fin.tail_cons]
      have heq : (fun y ↦ iteratedFDeriv ℝ (n + 1) f y (Fin.tail u ∘ τ)) =ᶠ[𝓝 x]
          (fun y ↦ iteratedFDeriv ℝ (n + 1) f y (Fin.tail u)) := by
        filter_upwards [hf1.eventually (by simp)] with y hy
        exact iteratedFDeriv_comp_perm hy τ (Fin.tail u)
      rw [Filter.EventuallyEq.fderiv_eq heq]
    have hswap_succ (a b : Fin (n + 1)) (u : Fin (n + 2) → E) :
        iteratedFDeriv ℝ (n + 2) f x (u ∘ Equiv.swap a.succ b.succ) =
          iteratedFDeriv ℝ (n + 2) f x u := by
      have hsw : Equiv.swap a.succ b.succ = liftTailPerm (Equiv.swap a b) := by
        ext k; refine Fin.cases ?_ (fun m ↦ ?_) k
        · simp [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero a).symm (Fin.succ_ne_zero b).symm]
        · simp only [liftTailPerm_succ, Equiv.swap_apply_def]
          split_ifs with h1 h2 <;> simp_all
      rw [hsw, hlift]
    have hswap0 (j : Fin (n + 2)) (u : Fin (n + 2) → E) :
        iteratedFDeriv ℝ (n + 2) f x (u ∘ Equiv.swap 0 j) = iteratedFDeriv ℝ (n + 2) f x u := by
      refine Fin.cases (by simp) (fun i ↦ ?_) j
      by_cases hi0 : i = 0
      · subst hi0; exact hswap01 u
      · have hconj : Equiv.swap (0 : Fin (n + 2)) i.succ =
            Equiv.swap (0 : Fin (n + 1)).succ i.succ * Equiv.swap 0 1 *
              Equiv.swap (0 : Fin (n + 1)).succ i.succ := by
          have h1s : (0 : Fin (n + 1)).succ = 1 := rfl
          have hi1 : i.succ ≠ 1 := fun h ↦ hi0 (Fin.succ_injective _ (h.trans h1s.symm))
          have hi0' : i.succ ≠ 0 := Fin.succ_ne_zero i
          ext k; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def, h1s]
          split_ifs <;> simp_all
        rw [hconj]
        change iteratedFDeriv ℝ (n + 2) f x
          (((u ∘ Equiv.swap (0 : Fin (n + 1)).succ i.succ) ∘ Equiv.swap 0 1) ∘
            Equiv.swap (0 : Fin (n + 1)).succ i.succ) = _
        rw [hswap_succ, hswap01, hswap_succ]
    have hswap (a b : Fin (n + 2)) (u : Fin (n + 2) → E) :
        iteratedFDeriv ℝ (n + 2) f x (u ∘ Equiv.swap a b) = iteratedFDeriv ℝ (n + 2) f x u := by
      refine Fin.cases (fun b ↦ hswap0 b u) (fun a' b ↦ ?_) a b
      refine Fin.cases ?_ (fun b' ↦ hswap_succ a' b' u) b
      rw [Equiv.swap_comm]; exact hswap0 a'.succ u
    induction σ using Equiv.Perm.swap_induction_on generalizing v with
    | one => simp
    | swap_mul τ a b _ ih =>
      have heq : v ∘ (Equiv.swap a b * τ) = (v ∘ Equiv.swap a b) ∘ τ := rfl
      rw [heq, ih, hswap]

private lemma exists_perm_comp_eq_of_card_eq {d m : ℕ} {a b : Fin m → Fin d}
    (h : ∀ j : Fin d, Fintype.card {k // a k = j} = Fintype.card {k // b k = j}) :
    ∃ σ : Equiv.Perm (Fin m), a ∘ σ = b := by
  let e : ∀ j : Fin d, {k // a k = j} ≃ {k // b k = j} :=
    fun j ↦ Classical.choice ⟨Fintype.equivOfCardEq (h j)⟩
  let σ : Equiv.Perm (Fin m) :=
    (Equiv.sigmaFiberEquiv b).symm.trans
      ((Equiv.sigmaCongrRight fun j ↦ (e j).symm).trans (Equiv.sigmaFiberEquiv a))
  refine ⟨σ, funext fun k ↦ ?_⟩
  have h1 : ∀ s : Σ j, {k // a k = j}, a (Equiv.sigmaFiberEquiv a s) = s.1 := fun s ↦ s.2.2
  have h2 := h1 ((Equiv.sigmaCongrRight fun j ↦ (e j).symm) ((Equiv.sigmaFiberEquiv b).symm k))
  change a (Equiv.sigmaFiberEquiv a
    ((Equiv.sigmaCongrRight fun j ↦ (e j).symm) ((Equiv.sigmaFiberEquiv b).symm k))) = b k
  rw [h2]; exact ((Equiv.sigmaFiberEquiv b).symm k).2.2

private def fiberMultiIndex {m : ℕ} (r : Fin m → Fin d) : MultiIndex d :=
  fun j ↦ Fintype.card {k : Fin m // r k = j}

private lemma fiberMultiIndex_degree {m : ℕ} (r : Fin m → Fin d) :
    (fiberMultiIndex r).degree = m := by
  classical
  have hsum : (∑ j : Fin d, Fintype.card {k : Fin m // r k = j}) = Fintype.card (Fin m) := by
    simp_rw [Fintype.card_subtype]
    exact (Finset.card_eq_sum_card_fiberwise (f := r) (fun _ _ ↦ Finset.mem_univ _)).symm
  simpa [fiberMultiIndex, MultiIndex.degree_def] using hsum

private lemma iteratedFDeriv_single_eq_euclidPartialDeriv {m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ m f x) (r : Fin m → Fin d) :
    iteratedFDeriv ℝ m f x (fun k ↦ EuclideanSpace.single (r k) 1) =
      euclidPartialDeriv (fiberMultiIndex r) f x := by
  classical
  let α := fiberMultiIndex r
  have hdeg : α.degree = m := fiberMultiIndex_degree r
  let e : Fin α.degree ≃ Fin m := finCongr hdeg
  let a : Fin m → Fin d := fun k ↦ α.coordFun (e.symm k)
  have hcard : ∀ j : Fin d, Fintype.card {k // a k = j} = Fintype.card {k // r k = j} := by
    intro j
    change Fintype.card {k // a k = j} = α j
    rw [← MultiIndex.card_coordFun_eq α j]
    exact Fintype.card_congr
      { toFun k := ⟨e.symm k.1, k.2⟩
        invFun k := ⟨e k.1, by simpa [a] using k.2⟩
        left_inv k := Subtype.ext (e.apply_symm_apply k.1)
        right_inv k := Subtype.ext (e.symm_apply_apply k.1) }
  obtain ⟨σ, hσ⟩ := exists_perm_comp_eq_of_card_eq hcard
  have hfun : (fun k ↦ EuclideanSpace.single (r k) (1 : ℝ)) =
      (fun k ↦ EuclideanSpace.single (a k) (1 : ℝ)) ∘ σ := by
    funext k; simp only [Function.comp_apply, ← congr_fun hσ k]
  rw [hfun, iteratedFDeriv_comp_perm hf σ, euclidPartialDeriv_def]
  have hcast : ∀ (n : ℕ) (hn : n = m) (c : Fin n → Fin d),
      iteratedFDeriv ℝ m f x (fun k ↦ EuclideanSpace.single (c ((finCongr hn).symm k)) 1) =
        iteratedFDeriv ℝ n f x (fun k ↦ EuclideanSpace.single (c k) 1) := by
    rintro _ rfl c; rfl
  exact hcast α.degree hdeg α.coordFun

private lemma norm_iteratedFDeriv_le_sum_words {m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ m f x) :
    ‖iteratedFDeriv ℝ m f x‖ ≤
      ∑ r : Fin m → Fin d, ‖euclidPartialDeriv (fiberMultiIndex r) f x‖ := by
  classical
  let M := iteratedFDeriv ℝ m f x
  refine M.opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
  have hv : v = fun k ↦ ∑ j : Fin d, (v k j) • EuclideanSpace.single j (1 : ℝ) := by
    funext k
    simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (v k)).symm
  rw [hv, M.map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  rw [M.map_smul_univ, norm_smul, Real.norm_eq_abs, abs_prod, mul_comm]
  refine mul_le_mul (le_of_eq (congrArg norm (iteratedFDeriv_single_eq_euclidPartialDeriv hf r)))
    ?_ (by positivity) (norm_nonneg _)
  rw [← hv]; gcongr with k; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v k) (r k)

/-- Converse bound to `norm_euclidPartialDeriv_le_norm_iteratedFDeriv`: at any `C^m` point `x`,
`‖iteratedFDeriv ℝ m f x‖` is bounded by `(d : ℝ) ^ m` times the supremum of
`‖euclidPartialDeriv α f x‖` over all multi-indices `α` of degree `m`. -/
theorem norm_iteratedFDeriv_le_mul_sup_euclidPartialDeriv {m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ m f x) :
    ‖iteratedFDeriv ℝ m f x‖ ≤
      (d : ℝ) ^ m *
        (((Finset.piAntidiag Finset.univ m).sup
          (fun α : MultiIndex d ↦ ‖euclidPartialDeriv α f x‖₊) : ℝ≥0) : ℝ) := by
  classical
  refine (norm_iteratedFDeriv_le_sum_words hf).trans ?_
  let S : ℝ≥0 :=
    (Finset.piAntidiag Finset.univ m).sup (fun α : MultiIndex d ↦ ‖euclidPartialDeriv α f x‖₊)
  have hterm : ∀ r ∈ (Finset.univ : Finset (Fin m → Fin d)),
      ‖euclidPartialDeriv (fiberMultiIndex r) f x‖ ≤ (S : ℝ) := fun r _ ↦ by
    have hmem : fiberMultiIndex r ∈ Finset.piAntidiag Finset.univ m := by
      simp [Finset.mem_piAntidiag, ← MultiIndex.degree_def, fiberMultiIndex_degree]
    exact_mod_cast Finset.le_sup (f := fun α : MultiIndex d ↦ ‖euclidPartialDeriv α f x‖₊) hmem
  calc ∑ r : Fin m → Fin d, ‖euclidPartialDeriv (fiberMultiIndex r) f x‖
      ≤ ∑ _r : Fin m → Fin d, (S : ℝ) := Finset.sum_le_sum hterm
    _ = (d : ℝ) ^ m * (S : ℝ) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Converse sum bound to `norm_euclidPartialDeriv_le_norm_iteratedFDeriv`: at any `C^m` point
`x`, `‖iteratedFDeriv ℝ m f x‖` is bounded by `(d : ℝ) ^ m * ∑_{|α| = m} ‖∂^α f(x)‖`. -/
theorem norm_iteratedFDeriv_le_sum_euclidPartialDeriv {m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ m f x) :
    ‖iteratedFDeriv ℝ m f x‖ ≤
      (d : ℝ) ^ m * ∑ α ∈ Finset.piAntidiag Finset.univ m, ‖euclidPartialDeriv α f x‖ := by
  refine (norm_iteratedFDeriv_le_mul_sup_euclidPartialDeriv hf).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hsup : (Finset.piAntidiag Finset.univ m).sup
      (fun α : MultiIndex d ↦ ‖euclidPartialDeriv α f x‖₊) ≤
      ∑ α ∈ Finset.piAntidiag Finset.univ m, ‖euclidPartialDeriv α f x‖₊ :=
    Finset.sup_le fun α hα ↦ Finset.single_le_sum
      (f := fun α : MultiIndex d ↦ ‖euclidPartialDeriv α f x‖₊) (fun _ _ ↦ zero_le) hα
  simpa using NNReal.coe_le_coe.mpr hsup

end EuclidPartialDeriv

/-! ### Section 2: Weighted `C^∞` Seminorms on `SmoothMap` -/

section ColombeauSeminorm

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- The weighted $C^\infty$ seminorm $\mu_{q, l}(f) \in [0, \infty]$ on `SmoothMap Ω F`,
defined as
$\sup_{x \in \Omega,\, |\alpha| \le l} (1 + \|x\|)^q \|\partial^\alpha f(x)\|$. -/
@[expose] noncomputable def colombeauSeminorm (q : ℤ) (l : ℕ) (f : SmoothMap Ω F) : ℝ≥0∞ :=
  ⨆ (x : Ω) (α : {α : MultiIndex d // α.degree ≤ l}),
    ENNReal.ofReal
      ((1 + ‖(x : EuclideanSpace ℝ (Fin d))‖) ^ q *
        ‖euclidPartialDeriv α.1 f.extend (x : EuclideanSpace ℝ (Fin d))‖)

/-- Definitional unfolding of `colombeauSeminorm`. -/
theorem colombeauSeminorm_def (q : ℤ) (l : ℕ) (f : SmoothMap Ω F) :
    colombeauSeminorm q l f =
      ⨆ (x : Ω) (α : {α : MultiIndex d // α.degree ≤ l}),
        ENNReal.ofReal
          ((1 + ‖(x : EuclideanSpace ℝ (Fin d))‖) ^ q *
            ‖euclidPartialDeriv α.1 f.extend (x : EuclideanSpace ℝ (Fin d))‖) :=
  rfl

/-- Every point `x : Ω` and multi-index `α` with `α.degree ≤ l` has its weighted partial
derivative bounded by `colombeauSeminorm q l f`. -/
theorem colombeauSeminorm_apply_le (q : ℤ) {l : ℕ} (f : SmoothMap Ω F) (x : Ω)
    {α : MultiIndex d} (hα : α.degree ≤ l) :
    ENNReal.ofReal
        ((1 + ‖(x : EuclideanSpace ℝ (Fin d))‖) ^ q *
          ‖euclidPartialDeriv α f.extend (x : EuclideanSpace ℝ (Fin d))‖) ≤
      colombeauSeminorm q l f :=
  le_iSup_of_le x (le_iSup (fun β : {β : MultiIndex d // β.degree ≤ l} ↦
    ENNReal.ofReal ((1 + ‖(x : EuclideanSpace ℝ (Fin d))‖) ^ q *
      ‖euclidPartialDeriv β.1 f.extend (x : EuclideanSpace ℝ (Fin d))‖)) ⟨α, hα⟩)

/-- Upper-bound characterization of `colombeauSeminorm q l f` against finite nonnegative reals. -/
theorem colombeauSeminorm_le_iff (q : ℤ) (l : ℕ) (f : SmoothMap Ω F) {C : ℝ} (hC : 0 ≤ C) :
    colombeauSeminorm q l f ≤ ENNReal.ofReal C ↔
      ∀ x : Ω, ∀ α : MultiIndex d, α.degree ≤ l →
        (1 + ‖(x : EuclideanSpace ℝ (Fin d))‖) ^ q *
          ‖euclidPartialDeriv α f.extend (x : EuclideanSpace ℝ (Fin d))‖ ≤ C := by
  simp only [colombeauSeminorm_def, iSup_le_iff, Subtype.forall, ENNReal.ofReal_le_ofReal_iff hC]

/-- Finiteness characterization of `colombeauSeminorm q l f`: it is finite if and only if the
weighted partial derivatives up to order `l` are uniformly bounded on `Ω`. -/
theorem colombeauSeminorm_lt_top_iff (q : ℤ) (l : ℕ) (f : SmoothMap Ω F) :
    colombeauSeminorm q l f < ⊤ ↔
      ∃ C ≥ (0 : ℝ), ∀ x : Ω, ∀ α : MultiIndex d, α.degree ≤ l →
        (1 + ‖(x : EuclideanSpace ℝ (Fin d))‖) ^ q *
          ‖euclidPartialDeriv α f.extend (x : EuclideanSpace ℝ (Fin d))‖ ≤ C := by
  constructor
  · intro hlt
    refine ⟨(colombeauSeminorm q l f).toReal, ENNReal.toReal_nonneg, ?_⟩
    exact (colombeauSeminorm_le_iff q l f ENNReal.toReal_nonneg).mp
      (le_of_eq (ENNReal.ofReal_toReal hlt.ne).symm)
  · rintro ⟨C, hC, hbd⟩
    exact lt_of_le_of_lt ((colombeauSeminorm_le_iff q l f hC).mpr hbd) ENNReal.ofReal_lt_top

/-- On an empty open set `Ω`, every `colombeauSeminorm` vanishes. -/
theorem colombeauSeminorm_empty [IsEmpty Ω] (q : ℤ) (l : ℕ) (f : SmoothMap Ω F) :
    colombeauSeminorm q l f = 0 := by
  simp [colombeauSeminorm_def]

/-- The seminorm of the zero smooth map vanishes. -/
@[simp, grind =]
theorem colombeauSeminorm_zero (q : ℤ) (l : ℕ) :
    colombeauSeminorm q l (0 : SmoothMap Ω F) = 0 := by
  simp [colombeauSeminorm_def, SmoothMap.extend_zero]

/-- Negation preserves `colombeauSeminorm`. -/
@[simp, grind =]
theorem colombeauSeminorm_neg (q : ℤ) (l : ℕ) (f : SmoothMap Ω F) :
    colombeauSeminorm q l (-f) = colombeauSeminorm q l f := by
  simp [colombeauSeminorm_def, SmoothMap.extend_neg]

/-- Subadditivity of `colombeauSeminorm` on `SmoothMap Ω F`. -/
theorem colombeauSeminorm_add_le (q : ℤ) (l : ℕ) (f g : SmoothMap Ω F) :
    colombeauSeminorm q l (f + g) ≤ colombeauSeminorm q l f + colombeauSeminorm q l g := by
  refine iSup₂_le fun x ⟨α, hα⟩ ↦ ?_
  have hf : ContDiffAt ℝ α.degree f.extend x.1 := (f.contDiffAt_extend x.2).of_le (by simp)
  have hg : ContDiffAt ℝ α.degree g.extend x.1 := (g.contDiffAt_extend x.2).of_le (by simp)
  have hw : 0 ≤ (1 + ‖x.1‖) ^ q := by positivity
  have hreal : (1 + ‖x.1‖) ^ q * ‖euclidPartialDeriv α (f + g).extend x.1‖ ≤
      (1 + ‖x.1‖) ^ q * ‖euclidPartialDeriv α f.extend x.1‖ +
        (1 + ‖x.1‖) ^ q * ‖euclidPartialDeriv α g.extend x.1‖ := by
    rw [SmoothMap.extend_add, euclidPartialDeriv_add hf hg, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hw
  calc ENNReal.ofReal ((1 + ‖x.1‖) ^ q * ‖euclidPartialDeriv α (f + g).extend x.1‖)
      ≤ ENNReal.ofReal ((1 + ‖x.1‖) ^ q * ‖euclidPartialDeriv α f.extend x.1‖ +
          (1 + ‖x.1‖) ^ q * ‖euclidPartialDeriv α g.extend x.1‖) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal ((1 + ‖x.1‖) ^ q * ‖euclidPartialDeriv α f.extend x.1‖) +
          ENNReal.ofReal ((1 + ‖x.1‖) ^ q * ‖euclidPartialDeriv α g.extend x.1‖) :=
        ENNReal.ofReal_add (mul_nonneg hw (norm_nonneg _)) (mul_nonneg hw (norm_nonneg _))
    _ ≤ colombeauSeminorm q l f + colombeauSeminorm q l g :=
        add_le_add (colombeauSeminorm_apply_le q f x hα) (colombeauSeminorm_apply_le q g x hα)

/-- Subadditivity for differences in `SmoothMap Ω F`. -/
theorem colombeauSeminorm_sub_le (q : ℤ) (l : ℕ) (f g : SmoothMap Ω F) :
    colombeauSeminorm q l (f - g) ≤ colombeauSeminorm q l f + colombeauSeminorm q l g := by
  rw [sub_eq_add_neg]
  exact (colombeauSeminorm_add_le q l f (-g)).trans_eq (by rw [colombeauSeminorm_neg])

/-- Absolute homogeneity of `colombeauSeminorm` under scalar multiplication. -/
theorem colombeauSeminorm_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (q : ℤ) (l : ℕ) (c : 𝕜) (f : SmoothMap Ω F) :
    colombeauSeminorm q l (c • f) = ENNReal.ofReal ‖c‖ * colombeauSeminorm q l f := by
  have heq : ∀ x : Ω, ∀ α : {α : MultiIndex d // α.degree ≤ l},
      ENNReal.ofReal ((1 + ‖x.1‖) ^ q * ‖euclidPartialDeriv α.1 (c • f).extend x.1‖) =
        ENNReal.ofReal ‖c‖ *
          ENNReal.ofReal ((1 + ‖x.1‖) ^ q * ‖euclidPartialDeriv α.1 f.extend x.1‖) := by
    intro x α
    have hf : ContDiffAt ℝ α.1.degree f.extend x.1 := (f.contDiffAt_extend x.2).of_le (by simp)
    rw [SmoothMap.extend_smul, euclidPartialDeriv_smul c hf, norm_smul,
      show (1 + ‖x.1‖) ^ q * (‖c‖ * ‖euclidPartialDeriv α.1 f.extend x.1‖) =
        ‖c‖ * ((1 + ‖x.1‖) ^ q * ‖euclidPartialDeriv α.1 f.extend x.1‖) by ring,
      ENNReal.ofReal_mul (norm_nonneg c)]
  simp only [colombeauSeminorm_def, heq, ENNReal.mul_iSup]

/-- Scalar-multiplication bound for `colombeauSeminorm`. -/
theorem colombeauSeminorm_smul_le {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (q : ℤ) (l : ℕ) (c : 𝕜) (f : SmoothMap Ω F) :
    colombeauSeminorm q l (c • f) ≤ ENNReal.ofReal ‖c‖ * colombeauSeminorm q l f :=
  (colombeauSeminorm_smul q l c f).le

/-- Monotonicity of `colombeauSeminorm` in the weight exponent `q`. -/
theorem colombeauSeminorm_mono_q {q₁ q₂ : ℤ} (hq : q₁ ≤ q₂) (l : ℕ) (f : SmoothMap Ω F) :
    colombeauSeminorm q₁ l f ≤ colombeauSeminorm q₂ l f := by
  refine iSup₂_le fun x ⟨_, hα⟩ ↦ ?_
  have hbase : 1 ≤ 1 + ‖x.1‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hzpow : (1 + ‖x.1‖) ^ q₁ ≤ (1 + ‖x.1‖) ^ q₂ := zpow_le_zpow_right₀ hbase hq
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hzpow (norm_nonneg _))).trans
    (colombeauSeminorm_apply_le q₂ f x hα)

/-- Monotonicity of `colombeauSeminorm` in the derivative order `l`. -/
theorem colombeauSeminorm_mono_l (q : ℤ) {l₁ l₂ : ℕ} (hl : l₁ ≤ l₂) (f : SmoothMap Ω F) :
    colombeauSeminorm q l₁ f ≤ colombeauSeminorm q l₂ f :=
  iSup₂_le fun x ⟨_, hα⟩ ↦ colombeauSeminorm_apply_le q f x (hα.trans hl)

/-- Weighted Leibniz product bound for `colombeauSeminorm` on `SmoothMap Ω A` over a normed
commutative `ℝ`-algebra `A` (covering both `ℝ` and `ℂ`). -/
theorem colombeauSeminorm_mul_le {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    (q₁ q₂ : ℤ) (l : ℕ) (f g : SmoothMap Ω A) :
    colombeauSeminorm (q₁ + q₂) l (f * g) ≤
      (2 : ℝ≥0∞) ^ l * colombeauSeminorm q₁ l f * colombeauSeminorm q₂ l g := by
  refine iSup₂_le fun x ⟨α, hα⟩ ↦ ?_
  have hf : ContDiffAt ℝ α.degree f.extend x.1 := (f.contDiffAt_extend x.2).of_le (by simp)
  have hg : ContDiffAt ℝ α.degree g.extend x.1 := (g.contDiffAt_extend x.2).of_le (by simp)
  have hev : (f * g).extend =ᶠ[𝓝 x.1] f.extend * g.extend := by
    filter_upwards [Ω.isOpen.mem_nhds x.2] with y hy
    change (f * g).extend y = f.extend y * g.extend y
    rw [(f * g).extend_apply_of_mem hy, f.extend_apply_of_mem hy, g.extend_apply_of_mem hy]; rfl
  rw [euclidPartialDeriv_congr_of_eventuallyEq hev α, euclidPartialDeriv_mul α hf hg]
  have hw_pos : (0 : ℝ) < 1 + ‖x.1‖ := by positivity
  have hw₁ : 0 ≤ (1 + ‖x.1‖) ^ q₁ := by positivity
  have hw_sum : (1 + ‖x.1‖) ^ (q₁ + q₂) = (1 + ‖x.1‖) ^ q₁ * (1 + ‖x.1‖) ^ q₂ :=
    zpow_add₀ hw_pos.ne' q₁ q₂
  have hreal : (1 + ‖x.1‖) ^ (q₁ + q₂) *
      ‖∑ β ∈ MultiIndex.iicFinset α, (α.choose β : ℝ) •
        (euclidPartialDeriv β f.extend x.1 * euclidPartialDeriv (α - β) g.extend x.1)‖ ≤
      ∑ β ∈ MultiIndex.iicFinset α, (α.choose β : ℝ) *
        (((1 + ‖x.1‖) ^ q₁ * ‖euclidPartialDeriv β f.extend x.1‖) *
         ((1 + ‖x.1‖) ^ q₂ * ‖euclidPartialDeriv (α - β) g.extend x.1‖)) := by
    calc (1 + ‖x.1‖) ^ (q₁ + q₂) *
          ‖∑ β ∈ MultiIndex.iicFinset α, (α.choose β : ℝ) •
            (euclidPartialDeriv β f.extend x.1 * euclidPartialDeriv (α - β) g.extend x.1)‖
        ≤ (1 + ‖x.1‖) ^ (q₁ + q₂) * ∑ β ∈ MultiIndex.iicFinset α,
            (α.choose β : ℝ) *
              (‖euclidPartialDeriv β f.extend x.1‖ *
               ‖euclidPartialDeriv (α - β) g.extend x.1‖) := by
          refine mul_le_mul_of_nonneg_left
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ ↦ ?_)) (by positivity)
          rw [norm_smul, Real.norm_natCast]
          exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (Nat.cast_nonneg _)
      _ = _ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_; rw [hw_sum]; ring
  refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun β _ ↦ by positivity]
  have hterm : ∀ β ∈ MultiIndex.iicFinset α,
      ENNReal.ofReal ((α.choose β : ℝ) *
        (((1 + ‖x.1‖) ^ q₁ * ‖euclidPartialDeriv β f.extend x.1‖) *
         ((1 + ‖x.1‖) ^ q₂ * ‖euclidPartialDeriv (α - β) g.extend x.1‖))) ≤
        (α.choose β : ℝ≥0∞) * (colombeauSeminorm q₁ l f * colombeauSeminorm q₂ l g) := by
    intro β hβ
    have hβle : β ≤ α := MultiIndex.mem_iicFinset_iff.mp hβ
    have hβdeg : β.degree ≤ l := (Finset.sum_le_sum fun j _ ↦ hβle j).trans hα
    have hsubdeg : (α - β).degree ≤ l := by rw [MultiIndex.degree_sub hβle]; omega
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_mul (mul_nonneg hw₁ (norm_nonneg _))]
    gcongr
    · exact colombeauSeminorm_apply_le q₁ f x hβdeg
    · exact colombeauSeminorm_apply_le q₂ g x hsubdeg
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, MultiIndex.sum_iicFinset_choose α,
    Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
  gcongr; exact one_le_two

/-- `colombeauSeminorm q l f` controls the weighted norm of every `iteratedFDeriv` of order
`m ≤ l` up to the dimensional factor `d ^ m`. -/
theorem colombeauSeminorm_iteratedFDeriv_apply_le (q : ℤ) {l m : ℕ} (hm : m ≤ l)
    (f : SmoothMap Ω F) (x : Ω) :
    ENNReal.ofReal ((1 + ‖(x : EuclideanSpace ℝ (Fin d))‖) ^ q *
        ‖iteratedFDeriv ℝ m f.extend (x : EuclideanSpace ℝ (Fin d))‖) ≤
      (d : ℝ≥0∞) ^ m * colombeauSeminorm q l f := by
  have hf : ContDiffAt ℝ m f.extend x.1 := (f.contDiffAt_extend x.2).of_le (by simp)
  have hw : 0 ≤ (1 + ‖x.1‖) ^ q := by positivity
  let S : ℝ≥0 :=
    (Finset.piAntidiag Finset.univ m).sup
      fun α : MultiIndex d ↦ ‖euclidPartialDeriv α f.extend x.1‖₊
  have hreal : (1 + ‖x.1‖) ^ q * ‖iteratedFDeriv ℝ m f.extend x.1‖ ≤
      (d : ℝ) ^ m * ((1 + ‖x.1‖) ^ q * (S : ℝ)) := by
    have hbd := mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_le_mul_sup_euclidPartialDeriv hf) hw
    linarith [show (1 + ‖x.1‖) ^ q * ((d : ℝ) ^ m * (S : ℝ)) =
      (d : ℝ) ^ m * ((1 + ‖x.1‖) ^ q * (S : ℝ)) by ring]
  refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg d),
    ENNReal.ofReal_natCast]
  gcongr
  rcases (Finset.piAntidiag (Finset.univ : Finset (Fin d)) m).eq_empty_or_nonempty with hem | hne
  · simp [S, hem]
  · obtain ⟨α, hα, hsup⟩ := Finset.exists_mem_eq_sup' hne
      (fun α : MultiIndex d ↦ ‖euclidPartialDeriv α f.extend x.1‖₊)
    have hS_eq : S = ‖euclidPartialDeriv α f.extend x.1‖₊ := by
      simpa only [S, Finset.sup'_eq_sup] using hsup
    have hdeg : MultiIndex.degree α = m := by
      simpa [MultiIndex.degree_def] using (Finset.mem_piAntidiag.mp hα).1
    rw [hS_eq, coe_nnNorm]
    exact colombeauSeminorm_apply_le q f x (hdeg.le.trans hm)

/-! ### Section 3: Non-Vacuity Benchmarks -/

private lemma extend_const_top (c : F) :
    (SmoothMap.const c : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) F).extend = fun _ ↦ c :=
  funext fun y ↦ SmoothMap.extend_apply_of_mem _ (Set.mem_univ y)

/-- On `Ω = ⊤`, the order-`0` weight-`0` Colombeau seminorm of a constant map `c` equals `‖c‖`. -/
theorem colombeauSeminorm_const_top_zero {c : F} :
    colombeauSeminorm (0 : ℤ) 0
        (SmoothMap.const c : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) F) =
      ENNReal.ofReal ‖c‖ := by
  have hterm : ∀ x : (⊤ : Opens (EuclideanSpace ℝ (Fin d))),
      ∀ α : {α : MultiIndex d // α.degree ≤ 0},
        ENNReal.ofReal ((1 + ‖x.1‖) ^ (0 : ℤ) * ‖euclidPartialDeriv α.1
          (SmoothMap.const c : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) F).extend x.1‖) =
          ENNReal.ofReal ‖c‖ := fun x α ↦ by
    have hα0 : α.1 = 0 := MultiIndex.eq_zero_of_degree_eq_zero (Nat.eq_zero_of_le_zero α.2)
    rw [extend_const_top c, hα0, euclidPartialDeriv_zero, zpow_zero, one_mul]
  have hne1 : Nonempty (⊤ : Opens (EuclideanSpace ℝ (Fin d))) := ⟨⟨0, Set.mem_univ 0⟩⟩
  have hne2 : Nonempty {α : MultiIndex d // α.degree ≤ 0} := ⟨⟨0, by simp⟩⟩
  rw [colombeauSeminorm_def]; simp_rw [hterm, iSup_const]

/-- On `Ω = ⊤` in dimension `d ≥ 1`, any nonzero constant map has infinite weight-`1` Colombeau
seminorm. -/
theorem colombeauSeminorm_const_top_pos_eq_top (hd : 1 ≤ d) {c : F} (hc : c ≠ 0) :
    colombeauSeminorm (1 : ℤ) 0
        (SmoothMap.const c : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) F) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun R ↦ ?_
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  let i₀ : Fin d := ⟨0, hd⟩
  let r : ℝ := (R : ℝ) / ‖c‖ + 1
  let x₀ : EuclideanSpace ℝ (Fin d) := r • EuclideanSpace.single i₀ 1
  have hx₀_norm : ‖x₀‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity),
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 i₀, mul_one]
  have hle_real : (R : ℝ) ≤ (1 + ‖x₀‖) ^ (1 : ℤ) * ‖euclidPartialDeriv (0 : MultiIndex d)
      (SmoothMap.const c : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) F).extend x₀‖ := by
    rw [extend_const_top c, euclidPartialDeriv_zero, zpow_one, hx₀_norm]
    have hdiv : (R : ℝ) = ((R : ℝ) / ‖c‖) * ‖c‖ := (div_mul_cancel₀ (R : ℝ) hc_pos.ne').symm
    exact hdiv.trans_le (mul_le_mul_of_nonneg_right (by dsimp [r]; linarith) hc_pos.le)
  calc (R : ℝ≥0∞) = ENNReal.ofReal (R : ℝ) := ENNReal.ofReal_coe_nnreal.symm
    _ ≤ ENNReal.ofReal ((1 + ‖x₀‖) ^ (1 : ℤ) * ‖euclidPartialDeriv (0 : MultiIndex d)
          (SmoothMap.const c : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) F).extend
          x₀‖) := ENNReal.ofReal_le_ofReal hle_real
    _ ≤ colombeauSeminorm 1 0
          (SmoothMap.const c : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) F) :=
        colombeauSeminorm_apply_le 1 (SmoothMap.const c) ⟨x₀, Set.mem_univ x₀⟩ (by simp)

end ColombeauSeminorm

end PaperLib.Colombeau
