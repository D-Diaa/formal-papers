module

public import PaperLib.Analysis.Analytic.PartialDeriv

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Multivariate Pascal Recurrence and Coordinate Partial-Derivative Leibniz Rules

This module establishes the coordinate multi-index Pascal recurrence and the multivariate Leibniz
rule for continuous bilinear pairings, scalar-vector products, and scalar products on
finite-dimensional coordinate spaces $\mathbb{K}^d$ over real or complex normed fields
(`[NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]`) under standard Lean axioms:

* `MultiIndex.choose_single_add`: coordinatewise Pascal recurrence splitting
  `MultiIndex.choose (Pi.single i 1 + α) β` into `α.choose β` plus (when `1 ≤ β i`)
  `α.choose (β - Pi.single i 1)`.
* `MultiIndex.partialDerivVec_clm2`: multivariate Leibniz rule for any continuous bilinear map
  `B : E₁ →L[𝕜] E₂ →L[𝕜] F` applied to $C^{|\alpha|}$ maps `f` and `g` at a point `x`.
* `MultiIndex.partialDerivVec_smul_fun` and `MultiIndex.partialDerivVec_mul`: specializations to
  pointwise scalar-vector multiplication `f y • g y` and scalar multiplication `f y * g y`,
  together with the bivariate mixed-partial witness
  `MultiIndex.exists_partialDerivVec_mul_witness`.

## Main declarations

* `MultiIndex.choose_single_add`.
* `MultiIndex.partialDerivVec_clm2`, `MultiIndex.partialDerivVec_smul_fun`,
  `MultiIndex.partialDerivVec_mul`.
* `MultiIndex.exists_partialDerivVec_mul_witness`.
-/

@[expose] public section

open Finset Function Topology
open scoped ContDiff

namespace MultiIndex

/-! ### Pascal Recurrence and Multivariate Leibniz Rule -/

section Leibniz

/-- Multivariate Pascal recurrence: incrementing coordinate `i` of `α` splits
`choose (Pi.single i 1 + α) β` into `α.choose β` plus (when `1 ≤ β i`)
`α.choose (β - Pi.single i 1)`. -/
theorem choose_single_add {d : ℕ} (i : Fin d) (α β : MultiIndex d) :
    choose (Pi.single i 1 + α) β =
      α.choose β + if 1 ≤ β i then α.choose (β - Pi.single i 1) else 0 := by
  rw [choose_eq_mul_prod_erase _ β i, choose_eq_mul_prod_erase α β i]
  have hprod : ∏ j ∈ univ.erase i, ((Pi.single i 1 + α : MultiIndex d) j).choose (β j) =
      ∏ j ∈ univ.erase i, (α j).choose (β j) :=
    prod_congr rfl fun j hj ↦ by simp [ne_of_mem_erase hj]
  rw [hprod]
  by_cases hβ : 1 ≤ β i
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hβ h, choose_eq_mul_prod_erase α (β - Pi.single i 1) i]
    have hprod' : ∏ j ∈ univ.erase i, (α j).choose ((β - Pi.single i 1 : MultiIndex d) j) =
        ∏ j ∈ univ.erase i, (α j).choose (β j) :=
      prod_congr rfl fun j hj ↦ by simp [ne_of_mem_erase hj]
    rw [hprod']
    obtain ⟨r, hr⟩ : ∃ r, β i = r + 1 := ⟨β i - 1, by omega⟩
    have h1 : (Pi.single i 1 + α : MultiIndex d) i = α i + 1 := by simp [add_comm]
    have h2 : (β - Pi.single i 1 : MultiIndex d) i = r := by simp [hr]
    rw [h1, h2, hr, Nat.choose_succ_succ, add_comm ((α i).choose r), add_mul]
  · simp only [hβ, ↓reduceIte, add_zero]
    have h0 : β i = 0 := by omega
    simp [h0]

private lemma hasFDerivAt_partialDerivVec {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {d : ℕ}
    {h : (Fin d → 𝕜) → F} {x : Fin d → 𝕜} (γ : MultiIndex d)
    (hh : ContDiffAt 𝕜 (γ.degree + 1 : ℕ) h x) :
    HasFDerivAt (partialDerivVec 𝕜 γ h) (fderiv 𝕜 (partialDerivVec 𝕜 γ h) x) x :=
  (((ContinuousMultilinearMap.apply 𝕜 (fun _ : Fin γ.degree ↦ Fin d → 𝕜) F
    (fun k ↦ Pi.single (γ.coordFun k) 1)).contDiff.contDiffAt.comp x
    (hh.iteratedFDeriv_right (m := (1 : ℕ)) (by norm_cast; omega))).differentiableAt
      one_ne_zero).hasFDerivAt

/-- **Multivariate Leibniz rule for continuous bilinear maps**: at any point `x` where `f` and `g`
are `C^{|α|}` over `[NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]`, the multi-index partial
derivative of `y ↦ B (f y) (g y)` expands over `β ∈ α.iicFinset` with binomial weights
`α.choose β`. -/
theorem partialDerivVec_clm2 {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
    {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {d : ℕ}
    (B : E₁ →L[𝕜] E₂ →L[𝕜] F) {f : (Fin d → 𝕜) → E₁} {g : (Fin d → 𝕜) → E₂}
    {x : Fin d → 𝕜} (α : MultiIndex d)
    (hf : ContDiffAt 𝕜 α.degree f x) (hg : ContDiffAt 𝕜 α.degree g x) :
    partialDerivVec 𝕜 α (fun y ↦ B (f y) (g y)) x =
      ∑ β ∈ α.iicFinset, α.choose β •
        B (partialDerivVec 𝕜 β f x) (partialDerivVec 𝕜 (α - β) g x) := by
  induction hn : α.degree generalizing α x with
  | zero =>
    have hα : α = 0 := eq_zero_of_degree_eq_zero hn
    subst hα
    have h0sub : (0 - 0 : MultiIndex d) = 0 := rfl
    rw [iicFinset_zero, sum_singleton, h0sub]
    simp
  | succ n ih =>
    have hα_ne : α ≠ 0 := by rintro rfl; simp at hn
    obtain ⟨i, hi⟩ : ∃ i : Fin d, 0 < α i := by
      by_contra! h
      exact hα_ne (funext fun j ↦ Nat.eq_zero_of_le_zero (h j))
    let e : MultiIndex d := Pi.single i 1
    let α' : MultiIndex d := α - e
    have hα_eq : α = e + α' := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [α', e]; omega
      · simp [α', e, hji]
    have hα'_deg : α'.degree = n := by
      have h := congrArg degree hα_eq
      rw [degree_add, degree_single, hn] at h
      omega
    have hBfg : ContDiffAt 𝕜 (α'.degree + 1 : ℕ) (fun y ↦ B (f y) (g y)) x := by
      rw [hα'_deg, ← hn]
      exact (B.contDiff.contDiffAt.comp x hf).clm_apply hg
    rw [hα_eq, partialDerivVec_single_add i α' hBfg]
    have hf_ev : ∀ᶠ y in 𝓝 x, ContDiffAt 𝕜 α'.degree f y := by
      filter_upwards [hf.eventually (by simp)] with y hy
      exact hy.of_le (by norm_cast; omega)
    have hg_ev : ∀ᶠ y in 𝓝 x, ContDiffAt 𝕜 α'.degree g y := by
      filter_upwards [hg.eventually (by simp)] with y hy
      exact hy.of_le (by norm_cast; omega)
    have hev : partialDerivVec 𝕜 α' (fun y ↦ B (f y) (g y)) =ᶠ[𝓝 x]
        fun y ↦ ∑ β ∈ α'.iicFinset, (α'.choose β : 𝕜) •
          B (partialDerivVec 𝕜 β f y) (partialDerivVec 𝕜 (α' - β) g y) := by
      filter_upwards [hf_ev, hg_ev] with y hyf hyg
      simpa only [Nat.cast_smul_eq_nsmul 𝕜] using ih α' hyf hyg hα'_deg
    rw [hev.fderiv_eq]
    have hterm : ∀ β ∈ α'.iicFinset,
        HasFDerivAt (fun y ↦ (α'.choose β : 𝕜) •
            B (partialDerivVec 𝕜 β f y) (partialDerivVec 𝕜 (α' - β) g y))
          ((α'.choose β : 𝕜) •
            ((B (partialDerivVec 𝕜 β f x)).comp (fderiv 𝕜 (partialDerivVec 𝕜 (α' - β) g) x) +
              (B.comp (fderiv 𝕜 (partialDerivVec 𝕜 β f) x)).flip
                (partialDerivVec 𝕜 (α' - β) g x))) x := by
      intro β hβ
      have hβle : β ≤ α' := mem_iicFinset_iff.mp hβ
      have hβdeg : β.degree ≤ α'.degree := sum_le_sum fun j _ ↦ hβle j
      have hsubdeg : (α' - β).degree ≤ α'.degree := by rw [degree_sub hβle]; omega
      have hu := hasFDerivAt_partialDerivVec β (hf.of_le (by norm_cast; omega))
      have hv := hasFDerivAt_partialDerivVec (α' - β) (hg.of_le (by norm_cast; omega))
      exact ((B.hasFDerivAt.comp x hu).clm_apply hv).const_smul (α'.choose β : 𝕜)
    rw [(HasFDerivAt.fun_sum hterm).fderiv, sum_apply]
    let T : MultiIndex d → F := fun γ ↦
      B (partialDerivVec 𝕜 γ f x) (partialDerivVec 𝕜 (e + α' - γ) g x)
    have hrhs_split :
        ∑ β ∈ α'.iicFinset,
          ((α'.choose β : 𝕜) •
            ((B (partialDerivVec 𝕜 β f x)).comp (fderiv 𝕜 (partialDerivVec 𝕜 (α' - β) g) x) +
              (B.comp (fderiv 𝕜 (partialDerivVec 𝕜 β f) x)).flip
                (partialDerivVec 𝕜 (α' - β) g x))) (Pi.single i 1) =
        ∑ β ∈ α'.iicFinset, α'.choose β • T β +
          ∑ β ∈ α'.iicFinset, α'.choose β • T (e + β) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun β hβ ↦ ?_
      have hβle : β ≤ α' := mem_iicFinset_iff.mp hβ
      have hβdeg : β.degree ≤ α'.degree := sum_le_sum fun j _ ↦ hβle j
      have hsubdeg : (α' - β).degree ≤ α'.degree := by rw [degree_sub hβle]; omega
      have hsub_eq : e + (α' - β) = e + α' - β := by
        ext j
        have hj : β j ≤ α' j := hβle j
        simp only [Pi.add_apply, Pi.sub_apply]
        omega
      have hsub_eq2 : e + α' - (e + β) = α' - β := by
        ext j; simp only [Pi.add_apply, Pi.sub_apply]; omega
      rw [smul_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.comp_apply,
        ← partialDerivVec_single_add i β (hf.of_le (by norm_cast; omega)),
        ← partialDerivVec_single_add i (α' - β) (hg.of_le (by norm_cast; omega)),
        Nat.cast_smul_eq_nsmul 𝕜, smul_add]
      dsimp only [T]
      rw [← hsub_eq, hsub_eq2]
    rw [hrhs_split]
    have hsum1 : ∑ β ∈ α'.iicFinset, α'.choose β • T β =
        ∑ γ ∈ (e + α').iicFinset, α'.choose γ • T γ := by
      refine sum_subset (fun β hβ ↦ mem_iicFinset_iff.mpr fun j ↦ ?_) fun γ _ hγnot ↦ ?_
      · exact (mem_iicFinset_iff.mp hβ j).trans (Nat.le_add_left _ _)
      · rw [choose_eq_zero_of_not_le (mt mem_iicFinset_iff.mpr hγnot), zero_smul]
    have hsum2 : ∑ β ∈ α'.iicFinset, α'.choose β • T (e + β) =
        ∑ γ ∈ (e + α').iicFinset,
          (if 1 ≤ γ i then α'.choose (γ - e) else 0) • T γ := by
      symm
      have hite : ∀ γ ∈ (e + α').iicFinset,
          (if 1 ≤ γ i then α'.choose (γ - e) else 0) • T γ =
            if 1 ≤ γ i then α'.choose (γ - e) • T γ else 0 := fun _ _ ↦ by
        split_ifs <;> simp
      rw [sum_congr rfl hite, ← sum_filter]
      refine sum_bij (fun γ _ ↦ γ - e) ?_ ?_ ?_ ?_
      · intro γ hγ
        simp only [mem_filter, mem_iicFinset_iff] at hγ ⊢
        intro j
        have hle := hγ.1 j
        by_cases hji : j = i
        · subst hji; simp only [Pi.sub_apply, Pi.add_apply, e, Pi.single_eq_same] at hle ⊢; omega
        · simpa [e, hji] using hle
      · intro γ₁ hγ₁ γ₂ hγ₂ heq
        simp only [mem_filter] at hγ₁ hγ₂
        ext j
        have hj := congrFun heq j
        by_cases hji : j = i
        · subst hji
          have _h1 := hγ₁.2; have _h2 := hγ₂.2
          simp only [Pi.sub_apply, e, Pi.single_eq_same] at hj
          omega
        · simpa [e, hji] using hj
      · intro β hβ
        have hβle := mem_iicFinset_iff.mp hβ
        refine ⟨e + β, mem_filter.mpr ⟨mem_iicFinset_iff.mpr fun j ↦ ?_, ?_⟩, ?_⟩
        · exact Nat.add_le_add_left (hβle j) _
        · simp [e]
        · ext j; simp [e]
      · intro γ hγ
        have h1 := (mem_filter.mp hγ).2
        have hγ_eq : e + (γ - e) = γ := by
          ext j
          by_cases hji : j = i
          · subst hji; simp [e]; omega
          · simp [e, hji]
        rw [hγ_eq]
    rw [hsum1, hsum2, ← sum_add_distrib]
    refine sum_congr rfl fun γ _ ↦ ?_
    rw [← add_smul, ← choose_single_add i α' γ]

/-- Scalar-function times vector-function specialization of the multivariate Leibniz rule. -/
theorem partialDerivVec_smul_fun {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {d : ℕ}
    {f : (Fin d → 𝕜) → 𝕜} {g : (Fin d → 𝕜) → F} {x : Fin d → 𝕜} (α : MultiIndex d)
    (hf : ContDiffAt 𝕜 α.degree f x) (hg : ContDiffAt 𝕜 α.degree g x) :
    partialDerivVec 𝕜 α (fun y ↦ f y • g y) x =
      ∑ β ∈ α.iicFinset, α.choose β •
        (partialDerivVec 𝕜 β f x • partialDerivVec 𝕜 (α - β) g x) :=
  partialDerivVec_clm2 (ContinuousLinearMap.lsmul 𝕜 𝕜) α hf hg

/-- Scalar product specialization of the multivariate Leibniz rule over `𝕜`. -/
theorem partialDerivVec_mul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
    {d : ℕ} {f g : (Fin d → 𝕜) → 𝕜} {x : Fin d → 𝕜} (α : MultiIndex d)
    (hf : ContDiffAt 𝕜 α.degree f x) (hg : ContDiffAt 𝕜 α.degree g x) :
    partialDerivVec 𝕜 α (fun y ↦ f y * g y) x =
      ∑ β ∈ α.iicFinset,
        (α.choose β : 𝕜) * partialDerivVec 𝕜 β f x * partialDerivVec 𝕜 (α - β) g x := by
  simpa [smul_eq_mul, nsmul_eq_mul, mul_assoc] using partialDerivVec_smul_fun α hf hg

private lemma partialDerivVec_single_clm {d : ℕ} (L : (Fin d → ℝ) →L[ℝ] ℝ)
    (i : Fin d) (x : Fin d → ℝ) :
    partialDerivVec ℝ (Pi.single i 1 : MultiIndex d) L x = L (Pi.single i 1) := by
  have h1 : (Pi.single i 1 : MultiIndex d) = Pi.single i 1 + 0 := (add_zero _).symm
  rw [h1, partialDerivVec_single_add i 0 L.contDiff.contDiffAt]
  have h0 : partialDerivVec ℝ (0 : MultiIndex d) L = L :=
    funext fun y ↦ partialDerivVec_zero L y
  rw [h0, L.fderiv]

private lemma partialDerivVec_two_clm {d : ℕ} (L : (Fin d → ℝ) →L[ℝ] ℝ)
    (i j : Fin d) (x : Fin d → ℝ) :
    partialDerivVec ℝ (Pi.single i 1 + Pi.single j 1 : MultiIndex d) L x = 0 := by
  rw [partialDerivVec_single_add i (Pi.single j 1) L.contDiff.contDiffAt]
  have hc : partialDerivVec ℝ (Pi.single j 1 : MultiIndex d) L =
      Function.const (Fin d → ℝ) (L (Pi.single j 1)) :=
    funext fun y ↦ partialDerivVec_single_clm L j y
  rw [hc, fderiv_const]
  rfl

/-- Concrete bivariate (`d = 2`) mixed-partial benchmark and non-vacuity witness for
`MultiIndex.partialDerivVec_mul` on `Fin 2 → ℝ`: at `x₀ = ![2, 3]` with `α = ![1, 1]`, the smooth
factors `f y = y 0 + 2 * y 1` and `g y = 3 * y 0 - y 1` satisfy the `ContDiffAt ℝ α.degree`
hypotheses of `partialDerivVec_mul` and have mixed partial derivative
`partialDerivVec ℝ (![1, 1]) (fun y ↦ f y * g y) (![2, 3]) = 5`. -/
theorem exists_partialDerivVec_mul_witness :
    ∃ (f g : (Fin 2 → ℝ) → ℝ) (x₀ : Fin 2 → ℝ),
      let α : MultiIndex 2 := ![1, 1]
      ContDiffAt ℝ α.degree f x₀ ∧
      ContDiffAt ℝ α.degree g x₀ ∧
      partialDerivVec ℝ α (fun y ↦ f y * g y) x₀ = 5 ∧
      partialDerivVec ℝ α (fun y ↦ f y * g y) x₀ =
        ∑ β ∈ α.iicFinset,
          (α.choose β : ℝ) * partialDerivVec ℝ β f x₀ * partialDerivVec ℝ (α - β) g x₀ := by
  let L₁ : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (0 : Fin 2) + (2 : ℝ) • ContinuousLinearMap.proj (1 : Fin 2)
  let L₂ : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    (3 : ℝ) • ContinuousLinearMap.proj (0 : Fin 2) - ContinuousLinearMap.proj (1 : Fin 2)
  let x₀ : Fin 2 → ℝ := ![2, 3]
  let α : MultiIndex 2 := ![1, 1]
  have hf : ContDiffAt ℝ α.degree L₁ x₀ := L₁.contDiff.contDiffAt
  have hg : ContDiffAt ℝ α.degree L₂ x₀ := L₂.contDiff.contDiffAt
  refine ⟨L₁, L₂, x₀, hf, hg, ?_, partialDerivVec_mul α hf hg⟩
  rw [partialDerivVec_mul α hf hg]
  have hiic : α.iicFinset =
      {(![0, 0] : MultiIndex 2), ![1, 0], ![0, 1], ![1, 1]} := by
    ext β
    simp only [mem_iicFinset_iff, le_iff, mem_insert, mem_singleton]
    constructor
    · intro h
      have h0 : β 0 ≤ 1 := by simpa [α] using h 0
      have h1 : β 1 ≤ 1 := by simpa [α] using h 1
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h0 with h0 | h0 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h1 | h1
      · exact Or.inl (funext fun i ↦ by fin_cases i <;> simp [h0, h1])
      · exact Or.inr (Or.inr (Or.inl (funext fun i ↦ by fin_cases i <;> simp [h0, h1])))
      · exact Or.inr (Or.inl (funext fun i ↦ by fin_cases i <;> simp [h0, h1]))
      · exact Or.inr (Or.inr (Or.inr (funext fun i ↦ by fin_cases i <;> simp [h0, h1])))
    · rintro (rfl | rfl | rfl | rfl) i <;> fin_cases i <;> simp [α]
  have h0_not : (![0, 0] : MultiIndex 2) ∉
      ({![1, 0], ![0, 1], ![1, 1]} : Finset (MultiIndex 2)) := by
    simp only [mem_insert, mem_singleton, not_or]
    refine ⟨fun h ↦ by simpa using congrFun h 0, fun h ↦ by simpa using congrFun h 1,
      fun h ↦ by simpa using congrFun h 0⟩
  have h10_not : (![1, 0] : MultiIndex 2) ∉
      ({![0, 1], ![1, 1]} : Finset (MultiIndex 2)) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun h ↦ by simpa using congrFun h 0, fun h ↦ by simpa using congrFun h 1⟩
  have h01_not : (![0, 1] : MultiIndex 2) ∉ ({![1, 1]} : Finset (MultiIndex 2)) := by
    simp only [mem_singleton]
    exact fun h ↦ by simpa using congrFun h 0
  rw [hiic, sum_insert h0_not, sum_insert h10_not, sum_insert h01_not, sum_singleton]
  have he0 : (![1, 0] : MultiIndex 2) = Pi.single 0 1 := by ext i; fin_cases i <;> simp
  have he1 : (![0, 1] : MultiIndex 2) = Pi.single 1 1 := by ext i; fin_cases i <;> simp
  have he11 : (![1, 1] : MultiIndex 2) = Pi.single 0 1 + Pi.single 1 1 := by
    ext i; fin_cases i <;> simp
  have h00 : (![0, 0] : MultiIndex 2) = 0 := by ext i; fin_cases i <;> simp
  have hsub0 : α - (![0, 0] : MultiIndex 2) = ![1, 1] := by ext i; fin_cases i <;> simp [α]
  have hsub10 : α - (![1, 0] : MultiIndex 2) = ![0, 1] := by ext i; fin_cases i <;> simp [α]
  have hsub01 : α - (![0, 1] : MultiIndex 2) = ![1, 0] := by ext i; fin_cases i <;> simp [α]
  have hsub11 : α - (![1, 1] : MultiIndex 2) = 0 := by ext i; fin_cases i <;> simp [α]
  have hc10 : α.choose (![1, 0] : MultiIndex 2) = 1 := by
    simp [choose_def, Fin.prod_univ_two, α]
  have hc01 : α.choose (![0, 1] : MultiIndex 2) = 1 := by
    simp [choose_def, Fin.prod_univ_two, α]
  rw [hsub0, hsub10, hsub01, hsub11, h00, hc10, hc01, choose_zero_right, choose_self]
  rw [he0, he1, he11, partialDerivVec_zero, partialDerivVec_zero,
    partialDerivVec_two_clm L₁ 0 1 x₀, partialDerivVec_two_clm L₂ 0 1 x₀,
    partialDerivVec_single_clm L₁ 0 x₀, partialDerivVec_single_clm L₁ 1 x₀,
    partialDerivVec_single_clm L₂ 0 x₀, partialDerivVec_single_clm L₂ 1 x₀]
  simp [L₁, L₂]
  norm_num

end Leibniz

end MultiIndex
