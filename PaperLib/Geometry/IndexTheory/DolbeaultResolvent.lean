/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.DolbeaultHodge

import Mathlib.LinearAlgebra.Trace
import TauCeti.Analysis.InnerProductSpace.Trace.Free

/-!
# Dolbeault Top-Degree Vanishing and McKean–Singer Eigenspace Cancellation

This module provides the algebraic and spectral backbone bridging Hodge theory (`DolbeaultHodge`)
to the global resolvent kernel trace formula (`DolbeaultKernel`):

1. **Conjugate-multilinearity and top-degree vanishing**: any `(0, q)`-form satisfies
   `α (update v i (J (v i))) = -I • α v`, hence vanishes identically for `q > finrank ℂ E`.
2. **McKean–Singer eigenspace cancellation**: for every positive eigenvalue `lam > 0` of `Δ_q`,
   the alternating trace of the projected holomorphic pullback `f^*` on the `lam`-eigenspaces
   vanishes, while the `lam = 0` eigenspace reproduces `holomorphicLefschetzNumber E f hf hJf`.
   Consequently, any absolutely summable weighted eigenbasis trace series collapses to
   `holomorphicLefschetzNumber E f hf hJf`.

## Main declarations

* `TauCeti.isOfType_zero_map_J`, `TauCeti.isOfType_zero_smul_complex`,
  `TauCeti.zeroQToConjAlternating`
* `TauCeti.isOfType_zero_eq_zero_of_finrank_lt`, `TauCeti.subsingleton_typeForms_zero_of_lt`
* `TauCeti.pullbackZeroQ`, `TauCeti.dolbeaultEigenspace`,
  `TauCeti.finiteDimensional_dolbeaultEigenspace`
* `TauCeti.holomorphicLefschetzNumber_eq_sum_tsum_of_summable`
-/

public section

noncomputable section

open Bundle Complex Filter MeasureTheory Metric Module Polynomial Set Topology
open scoped ComplexConjugate ContDiff InnerProductSpace Manifold TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

/-! ### Part 1: Conjugate-Multilinearity and Top-Degree Vanishing of `(0, q)`-Forms -/

section TopDegreeVanishing

private theorem interior_alternatingDerivation_local {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (J : V →L[ℝ] V) {k : ℕ} (v : V) (α : V [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
    ContinuousAlternatingMap.curryLeftTopologicalLinear ℂ v (J.alternatingDerivation α) =
      J.alternatingDerivation (ContinuousAlternatingMap.curryLeftTopologicalLinear ℂ v α) +
        ContinuousAlternatingMap.curryLeftTopologicalLinear ℂ (J v) α := by
  ext w
  simp only [ContinuousAlternatingMap.curryLeftTopologicalLinear_apply,
    ContinuousAlternatingMap.curryLeftTopological_apply_apply,
    ContinuousLinearMap.alternatingDerivation_apply, ContinuousAlternatingMap.add_apply,
    Fin.sum_univ_succ, Matrix.vecCons, Fin.update_cons_zero, Fin.cons_zero, Fin.cons_succ,
    ← Fin.cons_update]
  exact add_comm _ _

/-- For an almost complex structure `J² = -1` and a `(0, q)`-form `α`, inserting `J` in any slot
multiplies `α` by `-I`. -/
theorem isOfType_zero_map_J {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : V →L[ℝ] V} (hJ : ∀ v, J (J v) = -v) {q : ℕ} {α : V [⋀^Fin (0 + q)]→L[ℝ] ℂ}
    (hα : α.IsOfType J 0 q) (v : Fin (0 + q) → V) (i : Fin (0 + q)) :
    α (Function.update v i (J (v i))) = -Complex.I • α v := by
  rcases q with _ | q
  · exact Fin.elim0 i
  · have hder : J.alternatingDerivation α = (-(q + 1 : ℂ) * Complex.I) • α := by
      have h := ((ContinuousAlternatingMap.isOfType_iff (J := J) (p := 0) (q := q + 1)).1 hα).2
      simpa using h
    have hzero (u : V) :
        ContinuousAlternatingMap.curryLeftTopologicalLinear ℂ (J u) α =
          -Complex.I • ContinuousAlternatingMap.curryLeftTopologicalLinear ℂ u α := by
      let iv : V [⋀^Fin (0 + q)]→L[ℝ] ℂ :=
        ContinuousAlternatingMap.curryLeftTopologicalLinear ℂ u α
      let iJv : V [⋀^Fin (0 + q)]→L[ℝ] ℂ :=
        ContinuousAlternatingMap.curryLeftTopologicalLinear ℂ (J u) α
      have hiv : J.alternatingDerivation iv =
          (-(q + 1 : ℂ) * Complex.I) • iv - iJv := by
        have h1 := interior_alternatingDerivation_local (k := 0 + q) J u α
        rw [hder, map_smul] at h1
        exact eq_sub_of_add_eq h1.symm
      have hiJv : J.alternatingDerivation iJv =
          (-(q + 1 : ℂ) * Complex.I) • iJv + iv := by
        have h1 := interior_alternatingDerivation_local (k := 0 + q) J (J u) α
        rw [hder, map_smul, hJ u, ContinuousAlternatingMap.curryLeftTopologicalLinear_neg,
          LinearMap.neg_apply] at h1
        have h2 : J.alternatingDerivation iJv + (-iv) = (-(q + 1 : ℂ) * Complex.I) • iJv := h1.symm
        linear_combination (norm := module) h2
      let η : V [⋀^Fin (0 + q)]→L[ℝ] ℂ := iv - Complex.I • iJv
      have hη_eig : J.alternatingDerivation η = (-(q + 2 : ℂ) * Complex.I) • η := by
        have hstep : J.alternatingDerivation η =
            ((-(q + 1 : ℂ) * Complex.I) • iv - iJv) -
              Complex.I • ((-(q + 1 : ℂ) * Complex.I) • iJv + iv) := by
          dsimp only [η]
          rw [map_sub, map_smul, hiv, hiJv]
        rw [hstep]
        dsimp only [η]
        rw [smul_sub, smul_add, smul_smul, smul_smul]
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        have hc1 : -((q : ℂ) + 2) * Complex.I = -((q : ℂ) + 1) * Complex.I - Complex.I := by ring
        have hc2 : -(-((q : ℂ) + 2) * Complex.I * Complex.I) =
            -1 - Complex.I * (-((q : ℂ) + 1) * Complex.I) := by
          linear_combination hI2
        calc (-(q + 1 : ℂ) * Complex.I) • iv - iJv -
              ((Complex.I * (-(q + 1 : ℂ) * Complex.I)) • iJv + Complex.I • iv)
            = (-(q + 1 : ℂ) * Complex.I - Complex.I) • iv +
                (-1 - Complex.I * (-(q + 1 : ℂ) * Complex.I)) • iJv := by
              rw [sub_smul, sub_smul, neg_one_smul]; abel
          _ = (-(q + 2 : ℂ) * Complex.I) • iv +
                (-(-(q + 2 : ℂ) * Complex.I * Complex.I)) • iJv := by
              rw [← hc1, ← hc2]
          _ = (-(q + 2 : ℂ) * Complex.I) • iv -
                ((-(q + 2 : ℂ) * Complex.I) * Complex.I) • iJv := by
              rw [neg_smul, ← sub_eq_add_neg]
      have hη0 : η = 0 := by
        rw [← J.sum_typeProjection η]
        refine Finset.sum_eq_zero fun pq hpq ↦ ?_
        have hsum : pq.1 + pq.2 = q := by simpa using Finset.mem_antidiagonal.mp hpq
        have h1 : J.typeProjection pq.1 pq.2 (J.alternatingDerivation η) =
            (((pq.1 : ℂ) - pq.2) * Complex.I) • J.typeProjection pq.1 pq.2 η :=
          J.typeProjection_alternatingDerivation hJ η
        rw [hη_eig, map_smul] at h1
        have hdiff : ((-(q + 2 : ℂ) - ((pq.1 : ℂ) - pq.2)) * Complex.I) •
            J.typeProjection pq.1 pq.2 η = 0 := by
          rw [sub_mul, sub_smul, sub_eq_zero]
          exact h1
        have hne : (-(q + 2 : ℂ) - ((pq.1 : ℂ) - pq.2)) * Complex.I ≠ 0 := by
          intro heq
          have hreal : -(q + 2 : ℂ) - ((pq.1 : ℂ) - pq.2) = 0 :=
            (mul_eq_zero.mp heq).resolve_right Complex.I_ne_zero
          have hre := congrArg Complex.re hreal
          simp only [Complex.sub_re, Complex.neg_re, Complex.add_re, Complex.natCast_re,
            Complex.re_ofNat, Complex.zero_re] at hre
          have hle : (pq.2 : ℝ) ≤ (q : ℝ) := by
            exact_mod_cast (hsum ▸ Nat.le_add_left pq.2 pq.1)
          have hp_nn : (0 : ℝ) ≤ (pq.1 : ℝ) := Nat.cast_nonneg _
          linarith
        exact (smul_eq_zero.mp hdiff).resolve_left hne
      have hiv_eq : iv = Complex.I • iJv := sub_eq_zero.mp hη0
      calc iJv = (-Complex.I * Complex.I) • iJv := by simp
        _ = -Complex.I • (Complex.I • iJv) := by rw [smul_smul]
        _ = -Complex.I • iv := by rw [← hiv_eq]
    -- Reduce slot `i` to slot `0` via swapping `0` and `i`.
    let i0 : Fin (0 + (q + 1)) := ⟨0, by omega⟩
    let σ : Equiv.Perm (Fin (0 + (q + 1))) := Equiv.swap i0 i
    have hswap := α.map_perm (Function.update v i (J (v i))) σ
    have hswapv := α.map_perm v σ
    have hupd : (Function.update v i (J (v i))) ∘ σ =
        Function.update (v ∘ σ) i0 (J ((v ∘ σ) i0)) := by
      funext k
      by_cases hk : k = i0
      · subst hk
        simp [σ, Equiv.swap_apply_left]
      · have hσk : σ k ≠ i := by
          intro h
          apply hk
          have := Equiv.swap_apply_left i0 i
          exact σ.injective (h.trans this.symm)
        simp [Function.update_of_ne hk, Function.update_of_ne hσk]
    have hslot0 : α (Function.update (v ∘ σ) i0 (J ((v ∘ σ) i0))) =
        -Complex.I • α (v ∘ σ) := by
      let w : Fin ((0 + q) + 1) → V := v ∘ σ
      have heq1 : Function.update (v ∘ σ) i0 (J ((v ∘ σ) i0)) =
          Fin.cons (J (w 0)) (Fin.tail w) := by
        funext k
        refine Fin.cases rfl (fun k' ↦ ?_) k
        have hne : k'.succ ≠ i0 := Fin.succ_ne_zero k'
        rw [Function.update_of_ne hne, Fin.cons_succ]
        rfl
      have heq2 : v ∘ σ = Fin.cons (w 0) (Fin.tail w) := by
        funext k
        refine Fin.cases rfl (fun k' ↦ ?_) k
        rw [Fin.cons_succ]
        rfl
      have hcongr := congrArg (fun T : V [⋀^Fin (0 + q)]→L[ℝ] ℂ ↦ T (Fin.tail w)) (hzero (w 0))
      simp only [ContinuousAlternatingMap.curryLeftTopologicalLinear_apply,
        ContinuousAlternatingMap.curryLeftTopological_apply_apply,
        ContinuousAlternatingMap.smul_apply] at hcongr
      rw [heq1, heq2]
      exact hcongr
    have h1 : (Equiv.Perm.sign σ) • α (Function.update v i (J (v i))) =
        (Equiv.Perm.sign σ) • (-Complex.I • α v) := by
      calc (Equiv.Perm.sign σ) • α (Function.update v i (J (v i)))
          = α ((Function.update v i (J (v i))) ∘ σ) := hswap.symm
        _ = α (Function.update (v ∘ σ) i0 (J ((v ∘ σ) i0))) := by rw [hupd]
        _ = -Complex.I • α (v ∘ σ) := hslot0
        _ = -Complex.I • ((Equiv.Perm.sign σ) • α v) := congrArg (-Complex.I • ·) hswapv
        _ = (Equiv.Perm.sign σ) • (-Complex.I • α v) := by
              rw [smul_comm]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hpos | hneg
    · simpa [hpos] using h1
    · have h1' := congrArg Neg.neg h1
      simpa [hneg] using h1'

/-- On a complex normed space `V`, a `(0, q)`-form for `v ↦ I • v` is conjugate-multilinear over
`ℂ` in every slot. -/
theorem isOfType_zero_smul_complex {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {q : ℕ} {α : V [⋀^Fin (0 + q)]→L[ℝ] ℂ}
    (hα : α.IsOfType
      ((Complex.I • ContinuousLinearMap.id ℂ V).restrictScalars ℝ) 0 q)
    (v : Fin (0 + q) → V) (i : Fin (0 + q)) (c : ℂ) :
    α (Function.update v i (c • v i)) = conj c • α v := by
  let J : V →L[ℝ] V := (Complex.I • ContinuousLinearMap.id ℂ V).restrictScalars ℝ
  have hJ : ∀ u : V, J (J u) = -u := fun u ↦ by
    change Complex.I • (Complex.I • u) = -u
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have hsplit : c • v i = c.re • v i + c.im • J (v i) := by
    have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
    conv_lhs => rw [hc]
    rw [add_smul, mul_smul]
    change (c.re : ℝ) • v i + (c.im : ℝ) • (Complex.I • v i) =
      c.re • v i + c.im • (Complex.I • v i)
    rfl
  rw [hsplit, α.map_update_add, α.map_update_smul, α.map_update_smul,
    isOfType_zero_map_J hJ hα v i]
  have hupd_self : Function.update v i (v i) = v := Function.update_eq_self i v
  have hconj : conj c = (c.re : ℂ) - (c.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [hupd_self, Complex.real_smul, Complex.real_smul, smul_eq_mul, smul_eq_mul, hconj]
  ring

/-- Convert a `(0, q)`-form on a complex normed space `V` to a `ℂ`-multilinear alternating form
by taking pointwise complex conjugates. -/
def zeroQToConjAlternating {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {q : ℕ}
    (α : V [⋀^Fin (0 + q)]→L[ℝ] ℂ)
    (hα : α.IsOfType
      ((Complex.I • ContinuousLinearMap.id ℂ V).restrictScalars ℝ) 0 q) :
    V [⋀^Fin (0 + q)]→ₗ[ℂ] ℂ where
  toFun v := conj (α v)
  map_update_add' v i x y := by
    rw [α.map_update_add, map_add]
  map_update_smul' v i c x := by
    have h := isOfType_zero_smul_complex hα (Function.update v i x) i c
    have h2 : α (Function.update v i (c • x)) = conj c • α (Function.update v i x) := by
      rw [← h]
      congr 1
      funext j
      by_cases hj : j = i <;> simp [hj]
    rw [h2, smul_eq_mul, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, smul_eq_mul]
  map_eq_zero_of_eq' v i j hv hij := by
    rw [α.map_eq_zero_of_eq v hv hij, map_zero]

@[simp]
theorem zeroQToConjAlternating_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {q : ℕ}
    (α : V [⋀^Fin (0 + q)]→L[ℝ] ℂ)
    (hα : α.IsOfType
      ((Complex.I • ContinuousLinearMap.id ℂ V).restrictScalars ℝ) 0 q)
    (v : Fin (0 + q) → V) :
    zeroQToConjAlternating α hα v = conj (α v) := (rfl)

/-- Any `(0, q)`-form on a complex vector space of dimension `< q` vanishes identically. -/
theorem isOfType_zero_eq_zero_of_finrank_lt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {q : ℕ} (hq : Module.finrank ℂ V < q)
    {α : V [⋀^Fin (0 + q)]→L[ℝ] ℂ}
    (hα : α.IsOfType
      ((Complex.I • ContinuousLinearMap.id ℂ V).restrictScalars ℝ) 0 q) :
    α = 0 := by
  ext v
  let β : V [⋀^Fin (0 + q)]→ₗ[ℂ] ℂ := zeroQToConjAlternating α hα
  have hβ0 : β v = 0 := by
    let b := Module.finBasis ℂ V
    have hv : v = fun i ↦ ∑ j : Fin (Module.finrank ℂ V), b.repr (v i) j • b j := by
      funext i; exact (b.sum_repr (v i)).symm
    change β.toMultilinearMap v = 0
    rw [hv, MultilinearMap.map_sum_finset]
    refine Finset.sum_eq_zero fun f _ ↦ ?_
    rw [MultilinearMap.map_smul_univ]
    have hlt : Fintype.card (Fin (Module.finrank ℂ V)) < Fintype.card (Fin (0 + q)) := by
      simpa using hq
    obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
    have hz : β (fun k ↦ b (f k)) = 0 := β.map_eq_zero_of_eq (fun k ↦ b (f k))
      (congrArg b hfeq) hij
    change (∏ i : Fin (0 + q), b.repr (v i) (f i)) • β (fun k ↦ b (f k)) = 0
    rw [hz, smul_zero]
  have hconj : conj (α v) = 0 := hβ0
  simpa using congrArg (starRingEnd ℂ) hconj

/-- On a complex manifold modelled on `E`, the space of smooth `(0, q)`-forms is a subsingleton
whenever `finrank ℂ E < q`. -/
theorem subsingleton_typeForms_zero_of_lt {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {q : ℕ} (hq : Module.finrank ℂ E < q) :
    Subsingleton ((ofComplexManifold E M).typeForms (F := ℂ) 0 q) := by
  refine ⟨fun α β ↦ Subtype.ext <| Subtype.ext <| funext fun x ↦ ?_⟩
  have hsub : (α - β).1.1 x = 0 := by
    have htype : ((α - β).1.1 x).IsOfType
        ((Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ) 0 q := by
      have ht := (((ofComplexManifold E M).mem_typeForms 0 q _).1 (α - β).2).apply x
      rwa [SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold] at ht
    exact isOfType_zero_eq_zero_of_finrank_lt (V := E) hq htype
  exact sub_eq_zero.mp hsub

end TopDegreeVanishing

/-! ### Part 2: Dolbeault Eigenspaces, Holomorphic Pullback, and McKean–Singer Cancellation -/

/-- Pullback of smooth `(0, q)`-forms along a holomorphic self-map `f`. -/
def pullbackZeroQ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {f : M → M} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hJf : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) f) (q : ℕ) :
    (ofComplexManifold E M).typeForms (F := ℂ) 0 q →ₗ[ℂ]
      (ofComplexManifold E M).typeForms (F := ℂ) 0 q where
  toFun α := ⟨SmoothForm.mpullback f hf α.1,
    ((ofComplexManifold E M).mem_typeForms 0 q _).2
      ((((ofComplexManifold E M).mem_typeForms 0 q _).1 α.2).mpullback hf hJf)⟩
  map_add' α β := Subtype.ext (map_add _ α.1 β.1)
  map_smul' c α := Subtype.ext (SmoothForm.mpullback_smul f hf c α.1)

@[simp]
theorem coe_pullbackZeroQ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {f : M → M} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hJf : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) f) (q : ℕ)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    (pullbackZeroQ hf hJf q α).1 = SmoothForm.mpullback f hf α.1 := (rfl)

theorem delBarType_pullbackZeroQ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {f : M → M} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hJf : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) f) (q : ℕ)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    (ofComplexManifold E M).delBarType 0 q (pullbackZeroQ hf hJf q α) =
      pullbackZeroQ hf hJf (q + 1) ((ofComplexManifold E M).delBarType 0 q α) := by
  apply Subtype.ext
  rw [SmoothAlmostComplexStructure.coe_delBarType, coe_pullbackZeroQ, coe_pullbackZeroQ,
    SmoothAlmostComplexStructure.coe_delBarType]
  exact ((ofComplexManifold E M).mpullback_delBar hf hJf α.1).symm

/-- Smooth `lam`-eigenspace `ker (Δ_q - lam • id)` of the Dolbeault Laplacian on `(0, q)`-forms. -/
def dolbeaultEigenspace (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (q : ℕ) (lam : ℝ) : Submodule ℂ ((ofComplexManifold E M).typeForms (F := ℂ) 0 q) :=
  LinearMap.ker (dolbeaultLaplacian q - (lam : ℂ) • LinearMap.id)

@[simp]
theorem mem_dolbeaultEigenspace {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {q : ℕ} {lam : ℝ} (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    α ∈ dolbeaultEigenspace E M q lam ↔ dolbeaultLaplacian q α = (lam : ℂ) • α := by
  simp [dolbeaultEigenspace, sub_eq_zero]

section McKeanSinger

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [T2Space M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
theorem delBarType_mem_dolbeaultEigenspace
    {q : ℕ} {lam : ℝ} {α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q}
    (hα : α ∈ dolbeaultEigenspace E M q lam) :
    (ofComplexManifold E M).delBarType 0 q α ∈ dolbeaultEigenspace E M (q + 1) lam := by
  rw [mem_dolbeaultEigenspace] at hα ⊢
  rw [← delBarType_dolbeaultLaplacian, hα, map_smul]

theorem delBarAdj_mem_dolbeaultEigenspace
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {q : ℕ} {lam : ℝ} {α : (ofComplexManifold E M).typeForms (F := ℂ) 0 (q + 1)}
    (hα : α ∈ dolbeaultEigenspace E M (q + 1) lam) :
    delBarAdj q α ∈ dolbeaultEigenspace E M q lam := by
  rw [mem_dolbeaultEigenspace] at hα ⊢
  rw [← delBarAdj_dolbeaultLaplacian hJ, hα, map_smul]

/-- Every Dolbeault eigenspace is finite-dimensional, spanned by the eigenforms of eigenvalue
`lam` in any smooth orthonormal spectral basis. -/
private theorem exists_eigenspace_basis
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) (lam : ℝ)
    {s : Set (DolbeaultL2 E M q)} (b : HilbertBasis s ℂ (DolbeaultL2 E M q))
    (eigenform : s → (ofComplexManifold E M).typeForms (F := ℂ) 0 q) (ev : s → ℝ)
    (hemb : ∀ i : s, embedL2 q (eigenform i) = b i)
    (hlap : ∀ i : s, dolbeaultLaplacian q (eigenform i) = (ev i : ℂ) • eigenform i)
    (hfin : ∀ R : ℝ, Set.Finite {i : s | ev i ≤ R}) :
    let F : Finset s := by
      classical
      exact (hfin lam).toFinset.filter (fun i ↦ ev i = lam)
    (∀ α ∈ dolbeaultEigenspace E M q lam,
      α = ∑ i ∈ F, ⟪b i, embedL2 q α⟫_ℂ • eigenform i) ∧
    (∀ i ∈ F, eigenform i ∈ dolbeaultEigenspace E M q lam) ∧
    LinearIndependent ℂ (fun i : F ↦
      (⟨eigenform i.1, by
        rw [mem_dolbeaultEigenspace, hlap i.1]
        have hi : ev i.1 = lam := by
          classical
          exact (Finset.mem_filter.mp i.2).2
        rw [hi]⟩ : dolbeaultEigenspace E M q lam)) := by
  classical
  let F : Finset s := (hfin lam).toFinset.filter (fun i ↦ ev i = lam)
  have hmemF (i : s) : i ∈ F ↔ ev i = lam := by
    simp only [F, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      and_iff_right_iff_imp]
    intro h; exact le_of_eq h
  have hmemE (i : s) (hi : i ∈ F) : eigenform i ∈ dolbeaultEigenspace E M q lam := by
    rw [mem_dolbeaultEigenspace, hlap i, (hmemF i).mp hi]
  refine ⟨fun α hα ↦ ?_, hmemE, ?_⟩
  · have hα_lap : dolbeaultLaplacian q α = (lam : ℂ) • α := (mem_dolbeaultEigenspace α).mp hα
    have horth : ∀ i : s, i ∉ F → ⟪b i, embedL2 q α⟫_ℂ = 0 := by
      intro i hi
      have hne : ev i ≠ lam := fun h ↦ hi ((hmemF i).mpr h)
      have h1 : (lam : ℂ) * ⟪b i, embedL2 q α⟫_ℂ = (ev i : ℂ) * ⟪b i, embedL2 q α⟫_ℂ := by
        calc (lam : ℂ) * ⟪b i, embedL2 q α⟫_ℂ
            = ⟪b i, embedL2 q ((lam : ℂ) • α)⟫_ℂ := by
              rw [map_smul, inner_smul_right]
          _ = ⟪b i, embedL2 q (dolbeaultLaplacian q α)⟫_ℂ := by rw [hα_lap]
          _ = dolbeaultL2Inner (0 + q) (eigenform i).1 (dolbeaultLaplacian q α).1 := by
              rw [← hemb i, embedL2_inner]
          _ = dolbeaultL2Inner (0 + q) (dolbeaultLaplacian q (eigenform i)).1 α.1 := by
              exact (dolbeaultL2Inner_dolbeaultLaplacian_symm hJ (eigenform i) α).symm
          _ = dolbeaultL2Inner (0 + q) ((ev i : ℂ) • eigenform i).1 α.1 := by rw [hlap i]
          _ = ⟪embedL2 q ((ev i : ℂ) • eigenform i), embedL2 q α⟫_ℂ :=
              (embedL2_inner _ _).symm
          _ = (ev i : ℂ) * ⟪b i, embedL2 q α⟫_ℂ := by
              rw [map_smul, inner_smul_left, hemb i, Complex.conj_ofReal]
      have hsub : ((lam : ℂ) - (ev i : ℂ)) * ⟪b i, embedL2 q α⟫_ℂ = 0 := by
        linear_combination h1
      refine (mul_eq_zero.mp hsub).resolve_left ?_
      intro heq
      exact hne (Complex.ofReal_injective (sub_eq_zero.mp heq).symm)
    have hL2 : embedL2 q α = embedL2 q (∑ i ∈ F, ⟪b i, embedL2 q α⟫_ℂ • eigenform i) := by
      rw [map_sum]
      apply b.repr.injective
      ext j
      rw [map_sum, lp.coeFn_sum, Finset.sum_apply]
      have hterm (i : s) :
          b.repr (embedL2 q (⟪b i, embedL2 q α⟫_ℂ • eigenform i)) j =
            if j = i then ⟪b i, embedL2 q α⟫_ℂ else 0 := by
        rw [map_smul, hemb i, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          b.repr_self i]
        by_cases hji : j = i
        · subst hji; simp
        · rw [lp.coeFn_single, Pi.single_eq_of_ne hji, mul_zero]
          simp only [hji, ↓reduceIte]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq, b.repr_apply_apply]
      by_cases hj : j ∈ F
      · simp only [hj, ↓reduceIte]
      · simp only [hj, ↓reduceIte, horth j hj]
    exact embedL2_injective q hL2
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hval : ∑ j : F, c j • eigenform j.1 = 0 := by
      have h := congrArg Subtype.val hc
      simpa using h
    have hL2 : ∑ j : F, c j • b j.1 = 0 := by
      have h := congrArg (embedL2 q) hval
      rw [map_sum, map_zero] at h
      simpa only [map_smul, hemb] using h
    have hinner := congrArg (fun u ↦ ⟪b i.1, u⟫_ℂ) hL2
    rw [inner_sum, inner_zero_right] at hinner
    have hterm (j : F) : ⟪b i.1, c j • b j.1⟫_ℂ = if j = i then c j else 0 := by
      rw [inner_smul_right]
      by_cases hji : j = i
      · subst hji; simp [b.orthonormal.1]
      · have hne : i.1 ≠ j.1 := fun h ↦ hji (Subtype.ext h.symm)
        rw [b.orthonormal.2 hne, mul_zero]
        simp only [hji, ↓reduceIte]
    simp_rw [hterm] at hinner
    simpa using hinner

/-- Every Dolbeault eigenspace is finite-dimensional over `ℂ`. -/
theorem finiteDimensional_dolbeaultEigenspace
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) (lam : ℝ) :
    FiniteDimensional ℂ (dolbeaultEigenspace E M q lam) := by
  classical
  obtain ⟨s, b, eigenform, ev, hemb, _, hlap, _, hfin⟩ := exists_dolbeault_spectral_basis hJ q
  obtain ⟨hspan, hmem, _⟩ := exists_eigenspace_basis hJ q lam b eigenform ev hemb hlap hfin
  let F : Finset s := (hfin lam).toFinset.filter (fun i ↦ ev i = lam)
  refine Module.Finite.of_surjective
    (LinearMap.lsum ℂ (fun _ : F ↦ ℂ) ℂ fun i : F ↦
      LinearMap.toSpanSingleton ℂ (dolbeaultEigenspace E M q lam) ⟨eigenform i.1, hmem i.1 i.2⟩) ?_
  intro ⟨α, hα⟩
  refine ⟨fun i : F ↦ ⟪b i.1, embedL2 q α⟫_ℂ, Subtype.ext ?_⟩
  simp only [LinearMap.lsum_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, LinearMap.toSpanSingleton_apply, Submodule.coe_sum, SetLike.val_smul]
  rw [Finset.sum_coe_sort F (fun i ↦ ⟪b i, embedL2 q α⟫_ℂ • eigenform i)]
  exact (hspan α hα).symm

/-- Existence of the orthogonal projection onto `dolbeaultEigenspace E M q lam`. -/
private theorem exists_eigenspaceProj
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) (lam : ℝ) :
    ∃ P : (ofComplexManifold E M).typeForms (F := ℂ) 0 q →ₗ[ℂ] dolbeaultEigenspace E M q lam,
      ∀ (α : dolbeaultEigenspace E M q lam) (β : (ofComplexManifold E M).typeForms (F := ℂ) 0 q),
        dolbeaultL2Inner (0 + q) α.1.1 (P β).1.1 = dolbeaultL2Inner (0 + q) α.1.1 β.1 := by
  classical
  obtain ⟨s, b, eigenform, ev, hemb, _, hlap, _, hfin⟩ := exists_dolbeault_spectral_basis hJ q
  let F : Finset s := (hfin lam).toFinset.filter (fun i ↦ ev i = lam)
  have hbasis := exists_eigenspace_basis hJ q lam b eigenform ev hemb hlap hfin
  let P : (ofComplexManifold E M).typeForms (F := ℂ) 0 q →ₗ[ℂ] dolbeaultEigenspace E M q lam :=
    { toFun := fun β ↦ ⟨∑ i ∈ F, ⟪b i, embedL2 q β⟫_ℂ • eigenform i,
        Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (hbasis.2.1 i hi)⟩
      map_add' := fun β₁ β₂ ↦ Subtype.ext <| by
        simp only [Submodule.coe_add, map_add, inner_add_right, add_smul,
          Finset.sum_add_distrib]
      map_smul' := fun c β ↦ Subtype.ext <| by
        simp only [RingHom.id_apply, SetLike.val_smul, map_smul, inner_smul_right,
          Finset.smul_sum, smul_smul] }
  refine ⟨P, fun α β ↦ ?_⟩
  have hα : α.1 = ∑ j ∈ F, ⟪b j, embedL2 q α.1⟫_ℂ • eigenform j := hbasis.1 α.1 α.2
  have hP : (P β).1 = ∑ i ∈ F, ⟪b i, embedL2 q β⟫_ℂ • eigenform i := rfl
  rw [← embedL2_inner, ← embedL2_inner, hP, hα, map_sum, map_sum, sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [map_smul, inner_smul_left, inner_smul_left, hemb j]
  congr 1
  rw [inner_sum]
  have hterm (i : s) :
      ⟪b j, embedL2 q (⟪b i, embedL2 q β⟫_ℂ • eigenform i)⟫_ℂ =
        if i = j then ⟪b j, embedL2 q β⟫_ℂ else 0 := by
    rw [map_smul, inner_smul_right, hemb i]
    by_cases hij : i = j
    · subst hij; simp [b.orthonormal.1]
    · rw [b.orthonormal.2 (Ne.symm hij), mul_zero]
      simp only [hij, ↓reduceIte]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' F j]
  simp only [hj, ↓reduceIte]

/-- Orthogonal projection of smooth `(0, q)`-forms onto `dolbeaultEigenspace E M q lam`. -/
private def eigenspaceProj
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) (lam : ℝ) :
    (ofComplexManifold E M).typeForms (F := ℂ) 0 q →ₗ[ℂ] dolbeaultEigenspace E M q lam :=
  Classical.choose (exists_eigenspaceProj hJ q lam)

private theorem dolbeaultL2Inner_eigenspaceProj
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) (lam : ℝ)
    (α : dolbeaultEigenspace E M q lam)
    (β : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    dolbeaultL2Inner (0 + q) α.1.1 (eigenspaceProj hJ q lam β).1.1 =
      dolbeaultL2Inner (0 + q) α.1.1 β.1 :=
  Classical.choose_spec (exists_eigenspaceProj hJ q lam) α β

private theorem eigenspaceProj_eq_sum_eigenforms
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) (lam : ℝ)
    {s : Set (DolbeaultL2 E M q)} (b : HilbertBasis s ℂ (DolbeaultL2 E M q))
    (eigenform : s → (ofComplexManifold E M).typeForms (F := ℂ) 0 q) (ev : s → ℝ)
    (hemb : ∀ i : s, embedL2 q (eigenform i) = b i)
    (hlap : ∀ i : s, dolbeaultLaplacian q (eigenform i) = (ev i : ℂ) • eigenform i)
    (hfin : ∀ R : ℝ, Set.Finite {i : s | ev i ≤ R})
    (β : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    (eigenspaceProj hJ q lam β).1 =
      ∑ i ∈ (by classical exact (hfin lam).toFinset.filter (fun i ↦ ev i = lam)),
        ⟪b i, embedL2 q β⟫_ℂ • eigenform i := by
  classical
  let F : Finset s := (hfin lam).toFinset.filter (fun i ↦ ev i = lam)
  have hbasis := exists_eigenspace_basis hJ q lam b eigenform ev hemb hlap hfin
  have hP := hbasis.1 (eigenspaceProj hJ q lam β).1 (eigenspaceProj hJ q lam β).2
  rw [hP]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  congr 1
  rw [← hemb i, embedL2_inner,
    dolbeaultL2Inner_eigenspaceProj hJ q lam ⟨eigenform i, hbasis.2.1 i hi⟩ β,
    ← embedL2_inner, hemb i]

private theorem eigenspaceProj_eq_of_inner_eq
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) (lam : ℝ)
    {β : (ofComplexManifold E M).typeForms (F := ℂ) 0 q}
    {η : dolbeaultEigenspace E M q lam}
    (hη : ∀ α : dolbeaultEigenspace E M q lam,
      dolbeaultL2Inner (0 + q) α.1.1 η.1.1 = dolbeaultL2Inner (0 + q) α.1.1 β.1) :
    eigenspaceProj hJ q lam β = η := by
  let δ : dolbeaultEigenspace E M q lam := eigenspaceProj hJ q lam β - η
  have h0 : dolbeaultL2Inner (0 + q) δ.1.1 δ.1.1 = 0 := by
    have h1 : dolbeaultL2Inner (0 + q) δ.1.1 (eigenspaceProj hJ q lam β).1.1 =
        dolbeaultL2Inner (0 + q) δ.1.1 η.1.1 :=
      (dolbeaultL2Inner_eigenspaceProj hJ q lam δ β).trans (hη δ).symm
    change dolbeaultL2Inner (0 + q) δ.1.1 ((eigenspaceProj hJ q lam β).1.1 - η.1.1) = 0
    rw [dolbeaultL2Inner_sub_right, h1, sub_self]
  have hsq : dolbeaultL2NormSq (0 + q) δ.1.1 = 0 := by
    have hre := congrArg Complex.re h0
    rwa [dolbeaultL2Inner_self_eq_ofReal, Complex.ofReal_re, Complex.zero_re] at hre
  exact sub_eq_zero.mp (Subtype.ext (Subtype.ext (dolbeaultL2NormSq_eq_zero.mp hsq)))

private theorem delBarType_eigenspaceProj
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) (lam : ℝ) (β : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    (⟨(ofComplexManifold E M).delBarType 0 q (eigenspaceProj hJ q lam β).1,
        delBarType_mem_dolbeaultEigenspace (eigenspaceProj hJ q lam β).2⟩ :
        dolbeaultEigenspace E M (q + 1) lam) =
      eigenspaceProj hJ (q + 1) lam ((ofComplexManifold E M).delBarType 0 q β) := by
  symm
  refine eigenspaceProj_eq_of_inner_eq hJ (q + 1) lam fun α ↦ ?_
  calc dolbeaultL2Inner (0 + (q + 1)) α.1.1
        ((ofComplexManifold E M).delBarType 0 q (eigenspaceProj hJ q lam β).1).1
      = dolbeaultL2Inner (0 + q) (delBarAdj q α.1).1 (eigenspaceProj hJ q lam β).1.1 := by
        rw [← dolbeaultL2Inner_conj_symm, dolbeaultL2Inner_delBarType_eq_delBarAdj hJ,
          dolbeaultL2Inner_conj_symm]
    _ = dolbeaultL2Inner (0 + q) (delBarAdj q α.1).1 β.1 :=
        dolbeaultL2Inner_eigenspaceProj hJ q lam ⟨delBarAdj q α.1,
          delBarAdj_mem_dolbeaultEigenspace hJ α.2⟩ β
    _ = dolbeaultL2Inner (0 + (q + 1)) α.1.1 ((ofComplexManifold E M).delBarType 0 q β).1 := by
        rw [← dolbeaultL2Inner_conj_symm, ← dolbeaultL2Inner_delBarType_eq_delBarAdj hJ,
          dolbeaultL2Inner_conj_symm]

/-- Projected holomorphic pullback `F_{q, lam} : E_{q, lam} →ₗ[ℂ] E_{q, lam}`. -/
private def eigenspacePullback
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {f : M → M} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hJf : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) f)
    (q : ℕ) (lam : ℝ) :
    dolbeaultEigenspace E M q lam →ₗ[ℂ] dolbeaultEigenspace E M q lam :=
  (eigenspaceProj hJ q lam).comp ((pullbackZeroQ hf hJf q).comp (Submodule.subtype _))

private theorem trace_eigenspacePullback_eq_sum
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {f : M → M} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hJf : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) f)
    (q : ℕ) (lam : ℝ)
    {s : Set (DolbeaultL2 E M q)} (b : HilbertBasis s ℂ (DolbeaultL2 E M q))
    (eigenform : s → (ofComplexManifold E M).typeForms (F := ℂ) 0 q) (ev : s → ℝ)
    (hemb : ∀ i : s, embedL2 q (eigenform i) = b i)
    (hlap : ∀ i : s, dolbeaultLaplacian q (eigenform i) = (ev i : ℂ) • eigenform i)
    (hfin : ∀ R : ℝ, Set.Finite {i : s | ev i ≤ R}) :
    LinearMap.trace ℂ (dolbeaultEigenspace E M q lam) (eigenspacePullback hJ hf hJf q lam) =
      ∑ i ∈ (by classical exact (hfin lam).toFinset.filter (fun i ↦ ev i = lam)),
        ⟪b i, embedL2 q (pullbackZeroQ hf hJf q (eigenform i))⟫_ℂ := by
  classical
  let F : Finset s := (hfin lam).toFinset.filter (fun i ↦ ev i = lam)
  have hbasis := exists_eigenspace_basis hJ q lam b eigenform ev hemb hlap hfin
  let v : F → dolbeaultEigenspace E M q lam := fun i ↦ ⟨eigenform i.1, hbasis.2.1 i.1 i.2⟩
  have hv_span : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    intro ⟨α, hα⟩ _
    have hrep := hbasis.1 α hα
    have hEq : (⟨α, hα⟩ : dolbeaultEigenspace E M q lam) =
        ∑ i : F, ⟪b i.1, embedL2 q α⟫_ℂ • v i := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, SetLike.val_smul, v]
      rw [Finset.sum_coe_sort F (fun i ↦ ⟪b i, embedL2 q α⟫_ℂ • eigenform i)]
      exact hrep
    rw [hEq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let eB : Module.Basis F ℂ (dolbeaultEigenspace E M q lam) :=
    Module.Basis.mk hbasis.2.2 hv_span
  rw [LinearMap.trace_eq_matrix_trace ℂ eB, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  rw [← Finset.sum_coe_sort F]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heBi : eB i = v i := Module.Basis.mk_apply hbasis.2.2 hv_span i
  rw [heBi]
  have hact : eigenspacePullback hJ hf hJf q lam (v i) =
      ∑ j : F, ⟪b j.1, embedL2 q (pullbackZeroQ hf hJf q (eigenform i.1))⟫_ℂ • eB j := by
    apply Subtype.ext
    have hproj := eigenspaceProj_eq_sum_eigenforms hJ q lam b eigenform ev hemb hlap hfin
      (pullbackZeroQ hf hJf q (eigenform i.1))
    change (eigenspaceProj hJ q lam (pullbackZeroQ hf hJf q (eigenform i.1))).1 = _
    rw [hproj]
    simp only [Submodule.coe_sum, SetLike.val_smul, eB, Module.Basis.mk_apply, v]
    exact (Finset.sum_coe_sort F _).symm
  rw [hact]
  change (Finsupp.lapply (R := ℂ) i) (eB.repr.toLinearMap _) = _
  rw [map_sum, map_sum]
  have hterm (j : F) :
      (Finsupp.lapply (R := ℂ) i) (eB.repr.toLinearMap
          (⟪b j.1, embedL2 q (pullbackZeroQ hf hJf q (eigenform i.1))⟫_ℂ • eB j)) =
        if j = i then ⟪b i.1, embedL2 q (pullbackZeroQ hf hJf q (eigenform i.1))⟫_ℂ else 0 := by
    rw [LinearMap.map_smul, LinearMap.map_smul]
    change ⟪b j.1, embedL2 q (pullbackZeroQ hf hJf q (eigenform i.1))⟫_ℂ * (eB.repr (eB j) i) = _
    rw [eB.repr_self, Finsupp.single_apply]
    by_cases hji : j = i
    · subst hji; simp
    · simp only [hji, ↓reduceIte, mul_zero]
  simp_rw [hterm]
  simp

private theorem trace_alternating_zero_of_homotopy
    {V : ℕ → Type*} [∀ q, AddCommGroup (V q)] [∀ q, Module ℂ (V q)]
    [∀ q, FiniteDimensional ℂ (V q)]
    (F : ∀ q, V q →ₗ[ℂ] V q) (d : ∀ q, V q →ₗ[ℂ] V (q + 1))
    (h : ∀ q, V (q + 1) →ₗ[ℂ] V q) (N : ℕ)
    (hcomm : ∀ q, (d q).comp (F q) = (F (q + 1)).comp (d q))
    (hhom0 : (h 0).comp (d 0) = LinearMap.id)
    (hhomS : ∀ q, (d q).comp (h q) + (h (q + 1)).comp (d (q + 1)) = LinearMap.id)
    (hdN : d N = 0) :
    ∑ q ∈ Finset.range (N + 1), (-1 : ℂ) ^ q * LinearMap.trace ℂ (V q) (F q) = 0 := by
  let t : ℕ → ℂ := fun q ↦ LinearMap.trace ℂ (V q) ((F q).comp ((h q).comp (d q)))
  have ht_shift (q : ℕ) :
      LinearMap.trace ℂ (V (q + 1)) ((F (q + 1)).comp ((d q).comp (h q))) = t q := by
    calc LinearMap.trace ℂ (V (q + 1)) ((F (q + 1)).comp ((d q).comp (h q)))
        = LinearMap.trace ℂ (V (q + 1)) (((F (q + 1)).comp (d q)).comp (h q)) := by
          rw [LinearMap.comp_assoc]
      _ = LinearMap.trace ℂ (V (q + 1)) (((d q).comp (F q)).comp (h q)) := by
          rw [← hcomm q]
      _ = LinearMap.trace ℂ (V (q + 1)) ((d q).comp ((F q).comp (h q))) := by
          rw [LinearMap.comp_assoc]
      _ = LinearMap.trace ℂ (V q) (((F q).comp (h q)).comp (d q)) :=
          LinearMap.trace_comp_comm' _ _
      _ = t q := by
          dsimp only [t]
          rw [LinearMap.comp_assoc]
  have htr0 : LinearMap.trace ℂ (V 0) (F 0) = t 0 := by
    dsimp only [t]
    rw [hhom0, LinearMap.comp_id]
  have htrS (q : ℕ) : LinearMap.trace ℂ (V (q + 1)) (F (q + 1)) = t q + t (q + 1) := by
    calc LinearMap.trace ℂ (V (q + 1)) (F (q + 1))
        = LinearMap.trace ℂ (V (q + 1))
            ((F (q + 1)).comp ((d q).comp (h q) + (h (q + 1)).comp (d (q + 1)))) := by
          rw [hhomS q, LinearMap.comp_id]
      _ = LinearMap.trace ℂ (V (q + 1)) ((F (q + 1)).comp ((d q).comp (h q))) + t (q + 1) := by
          rw [LinearMap.comp_add, map_add]
      _ = t q + t (q + 1) := by rw [ht_shift q]
  have htelesc : ∀ k : ℕ,
      ∑ q ∈ Finset.range (k + 1), (-1 : ℂ) ^ q * LinearMap.trace ℂ (V q) (F q) =
        (-1 : ℂ) ^ k * t k := by
    intro k
    induction k with
    | zero => simp [htr0]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, htrS k, pow_succ]
      ring
  rw [htelesc N]
  have htN : t N = 0 := by
    dsimp only [t]
    rw [hdN, LinearMap.comp_zero, LinearMap.comp_zero, map_zero]
  rw [htN, mul_zero]

/-- **McKean–Singer eigenspace cancellation**: for every `lam > 0`, the alternating trace of
`eigenspacePullback` across degrees `0 ≤ q ≤ finrank ℂ E` vanishes. -/
private theorem mckeanSinger_pos
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {f : M → M} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hJf : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) f)
    {lam : ℝ} (hlam : 0 < lam) :
    ∑ q ∈ Finset.range (Module.finrank ℂ E + 1),
      (-1 : ℂ) ^ q *
        LinearMap.trace ℂ (dolbeaultEigenspace E M q lam) (eigenspacePullback hJ hf hJf q lam) =
      0 := by
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have _ (q : ℕ) : FiniteDimensional ℂ (dolbeaultEigenspace E M q lam) :=
    finiteDimensional_dolbeaultEigenspace hJ q lam
  let d : ∀ q : ℕ, dolbeaultEigenspace E M q lam →ₗ[ℂ] dolbeaultEigenspace E M (q + 1) lam :=
    fun q ↦
      { toFun := fun α ↦ ⟨(ofComplexManifold E M).delBarType 0 q α.1,
          delBarType_mem_dolbeaultEigenspace α.2⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  let h : ∀ q : ℕ, dolbeaultEigenspace E M (q + 1) lam →ₗ[ℂ] dolbeaultEigenspace E M q lam :=
    fun q ↦
      { toFun := fun α ↦ ⟨(lam : ℂ)⁻¹ • delBarAdj q α.1,
          Submodule.smul_mem _ _ (delBarAdj_mem_dolbeaultEigenspace hJ α.2)⟩
        map_add' := fun a b ↦ Subtype.ext (by
          change (lam : ℂ)⁻¹ • delBarAdj q (a.1 + b.1) =
            (lam : ℂ)⁻¹ • delBarAdj q a.1 + (lam : ℂ)⁻¹ • delBarAdj q b.1
          rw [map_add, smul_add])
        map_smul' := fun c α ↦ Subtype.ext (by
          change (lam : ℂ)⁻¹ • delBarAdj q (c • α.1) = c • ((lam : ℂ)⁻¹ • delBarAdj q α.1)
          rw [map_smul, smul_comm]) }
  refine trace_alternating_zero_of_homotopy
    (fun q ↦ eigenspacePullback hJ hf hJf q lam) d h (Module.finrank ℂ E) ?_ ?_ ?_ ?_
  · intro q
    refine LinearMap.ext fun α ↦ Subtype.ext ?_
    change ((ofComplexManifold E M).delBarType 0 q
        (eigenspaceProj hJ q lam (pullbackZeroQ hf hJf q α.1)).1) =
      (eigenspaceProj hJ (q + 1) lam
        (pullbackZeroQ hf hJf (q + 1) ((ofComplexManifold E M).delBarType 0 q α.1))).1
    rw [← delBarType_pullbackZeroQ hf hJf q α.1]
    exact congrArg Subtype.val (delBarType_eigenspaceProj hJ q lam (pullbackZeroQ hf hJf q α.1))
  · refine LinearMap.ext fun α ↦ Subtype.ext ?_
    have hα : dolbeaultLaplacian 0 α.1 = (lam : ℂ) • α.1 := (mem_dolbeaultEigenspace α.1).mp α.2
    change (lam : ℂ)⁻¹ • delBarAdj 0 ((ofComplexManifold E M).delBarType 0 0 α.1) = α.1
    rw [← dolbeaultLaplacian_zero, hα, smul_smul, inv_mul_cancel₀ hlamC, one_smul]
  · intro q
    refine LinearMap.ext fun α ↦ Subtype.ext ?_
    have hα : dolbeaultLaplacian (q + 1) α.1 = (lam : ℂ) • α.1 :=
      (mem_dolbeaultEigenspace α.1).mp α.2
    change (ofComplexManifold E M).delBarType 0 q ((lam : ℂ)⁻¹ • delBarAdj q α.1) +
        (lam : ℂ)⁻¹ • delBarAdj (q + 1) ((ofComplexManifold E M).delBarType 0 (q + 1) α.1) = α.1
    rw [map_smul, ← smul_add,
      add_comm ((ofComplexManifold E M).delBarType 0 q (delBarAdj q α.1)),
      ← dolbeaultLaplacian_succ, hα, smul_smul, inv_mul_cancel₀ hlamC, one_smul]
  · have hsub :
        Subsingleton ((ofComplexManifold E M).typeForms (F := ℂ) 0 (Module.finrank ℂ E + 1)) :=
      subsingleton_typeForms_zero_of_lt (Nat.lt_succ_self _)
    refine LinearMap.ext fun α ↦ Subtype.ext ?_
    exact Subsingleton.elim _ _

/-- At eigenvalue `lam = 0`, `eigenspacePullback` is conjugate to `dolbeaultCohomology.map` via
the Hodge isomorphism `harmonicEquivDolbeaultCohomology`. -/
private theorem trace_eigenspacePullback_zero
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {f : M → M} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hJf : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) f) (q : ℕ) :
    LinearMap.trace ℂ (dolbeaultEigenspace E M q 0) (eigenspacePullback hJ hf hJf q 0) =
      LinearMap.trace ℂ (dolbeaultCohomology E M ℂ 0 q) (dolbeaultCohomology.map hf hJf 0 q) := by
  have hzero_iff (u : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
      u ∈ dolbeaultEigenspace E M q 0 ↔ dolbeaultLaplacian q u = 0 := by
    rw [mem_dolbeaultEigenspace, Complex.ofReal_zero, zero_smul]
  let e0 : dolbeaultEigenspace E M q 0 ≃ₗ[ℂ] dolbeaultHarmonicForms E M q :=
    { toFun := fun α ↦ ⟨α.1, (mem_dolbeaultHarmonicForms α.1).mpr ((hzero_iff α.1).mp α.2)⟩
      invFun := fun α ↦ ⟨α.1, (hzero_iff α.1).mpr ((mem_dolbeaultHarmonicForms α.1).mp α.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let eqv : dolbeaultEigenspace E M q 0 ≃ₗ[ℂ] dolbeaultCohomology E M ℂ 0 q :=
    e0.trans (harmonicEquivDolbeaultCohomology hJ q)
  rw [← LinearMap.trace_conj' (eigenspacePullback hJ hf hJf q 0) eqv]
  congr 1
  refine LinearMap.ext fun c ↦ ?_
  obtain ⟨α, rfl⟩ := eqv.surjective c
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  let β := pullbackZeroQ hf hJf q α.1
  have hα_harm : dolbeaultLaplacian q α.1 = 0 := (hzero_iff α.1).mp α.2
  have hα_db : (ofComplexManifold E M).delBarType 0 q α.1 = 0 := by
    cases q with
    | zero => exact (dolbeaultLaplacian_zero_eq_zero_iff hJ α.1).mp hα_harm
    | succ q' => exact ((dolbeaultLaplacian_succ_eq_zero_iff hJ α.1).mp hα_harm).1
  have hβ_db : (ofComplexManifold E M).delBarType 0 q β = 0 := by
    rw [delBarType_pullbackZeroQ, hα_db, map_zero]
  obtain ⟨h, γ, hh_harm, hsplit⟩ := exists_hodge_decomposition hJ q β
  have hh_eig : h ∈ dolbeaultEigenspace E M q 0 := (hzero_iff h).mpr hh_harm
  have hproj_eq : eigenspacePullback hJ hf hJf q 0 α = ⟨h, hh_eig⟩ := by
    refine eigenspaceProj_eq_of_inner_eq hJ q 0 fun η ↦ ?_
    have hη_harm : dolbeaultLaplacian q η.1 = 0 := (hzero_iff η.1).mp η.2
    have horth : dolbeaultL2Inner (0 + q) η.1.1 (dolbeaultLaplacian q γ).1 = 0 := by
      rw [← dolbeaultL2Inner_dolbeaultLaplacian_symm hJ η.1 γ, hη_harm]
      simp
    change dolbeaultL2Inner (0 + q) η.1.1 h.1 = dolbeaultL2Inner (0 + q) η.1.1 β.1
    rw [hsplit]
    change dolbeaultL2Inner (0 + q) η.1.1 h.1 =
      dolbeaultL2Inner (0 + q) η.1.1 (h.1 + (dolbeaultLaplacian q γ).1)
    rw [dolbeaultL2Inner_add_right, horth, add_zero]
  rw [hproj_eq]
  have heqv_apply :
      ∀ (u : dolbeaultEigenspace E M q 0) (hu : u.1 ∈ Dolbeault.closedForms E M ℂ 0 q),
        eqv u = dolbeaultCohomology.mk 0 q ⟨u.1, hu⟩ := fun u hu ↦ by
    change harmonicEquivDolbeaultCohomology hJ q (e0 u) = _
    rw [harmonicEquivDolbeaultCohomology_apply]
    rfl
  have hα_cl : α.1 ∈ Dolbeault.closedForms E M ℂ 0 q := by
    rw [Dolbeault.mem_closedForms, ← SmoothAlmostComplexStructure.coe_delBarType, hα_db]; rfl
  have hh_db : (ofComplexManifold E M).delBarType 0 q h = 0 := by
    cases q with
    | zero => exact (dolbeaultLaplacian_zero_eq_zero_iff hJ h).mp hh_harm
    | succ q' => exact ((dolbeaultLaplacian_succ_eq_zero_iff hJ h).mp hh_harm).1
  have hh_cl : h ∈ Dolbeault.closedForms E M ℂ 0 q := by
    rw [Dolbeault.mem_closedForms, ← SmoothAlmostComplexStructure.coe_delBarType, hh_db]; rfl
  rw [heqv_apply ⟨h, hh_eig⟩ hh_cl, heqv_apply α hα_cl, dolbeaultCohomology.map_mk,
    dolbeaultCohomology.mk_eq_iff]
  have hdb_lap : (ofComplexManifold E M).delBarType 0 q (dolbeaultLaplacian q γ) = 0 := by
    have h1 : (ofComplexManifold E M).delBarType 0 q h +
        (ofComplexManifold E M).delBarType 0 q (dolbeaultLaplacian q γ) = 0 := by
      rw [← map_add, ← hsplit, hβ_db]
    rw [hh_db] at h1
    exact (zero_add _).symm.trans h1
  have hdb_adj0 : delBarAdj q ((ofComplexManifold E M).delBarType 0 q γ) = 0 := by
    have h1 : (ofComplexManifold E M).delBarType 0 q
        (delBarAdj q ((ofComplexManifold E M).delBarType 0 q γ)) = 0 := by
      have hlap_db := delBarType_dolbeaultLaplacian γ
      rw [hdb_lap] at hlap_db
      rw [dolbeaultLaplacian_succ, delBarType_delBarType_eq_zero, map_zero] at hlap_db
      exact (zero_add _).symm.trans hlap_db.symm
    have hsq0 : dolbeaultL2NormSq (0 + q)
        (delBarAdj q ((ofComplexManifold E M).delBarType 0 q γ)).1 = 0 := by
      have h2 : (dolbeaultL2NormSq (0 + q)
          (delBarAdj q ((ofComplexManifold E M).delBarType 0 q γ)).1 : ℂ) = 0 := by
        rw [← dolbeaultL2Inner_self_eq_ofReal,
          ← dolbeaultL2Inner_delBarType_eq_delBarAdj hJ, h1]
        simp
      exact Complex.ofReal_eq_zero.mp h2
    exact Subtype.ext (dolbeaultL2NormSq_eq_zero.mp hsq0)
  have hmp_eq : (Dolbeault.closedForms.mpullback hf hJf 0 q ⟨α.1, hα_cl⟩).1 = β :=
    Subtype.ext (Dolbeault.closedForms.coe_mpullback hf hJf 0 q ⟨α.1, hα_cl⟩)
  change h - (Dolbeault.closedForms.mpullback hf hJf 0 q ⟨α.1, hα_cl⟩).1 ∈
    Dolbeault.exactForms E M ℂ 0 q
  rw [hmp_eq]
  cases q with
  | zero =>
    rw [Dolbeault.exactForms_zero, Submodule.mem_bot]
    have hEq : h = β := by
      rw [hsplit, dolbeaultLaplacian_zero, hdb_adj0]
      exact (add_zero h).symm
    exact sub_eq_zero.mpr hEq
  | succ q' =>
    rw [Dolbeault.mem_exactForms_succ]
    refine ⟨-(delBarAdj q' γ), ?_⟩
    have hEq : h - β = -(ofComplexManifold E M).delBarType 0 q' (delBarAdj q' γ) := by
      rw [hsplit, dolbeaultLaplacian_succ, hdb_adj0]
      abel
    have hEq' : (ofComplexManifold E M).delBarType 0 q' (-(delBarAdj q' γ)) = h - β := by
      rw [map_neg, ← hEq]
    rw [← SmoothAlmostComplexStructure.coe_delBarType]
    exact congrArg Subtype.val hEq'

/-- Grouping an absolutely summable eigenbasis trace series by eigenvalues collapses to the
`lam = 0` harmonic trace (`holomorphicLefschetzNumber`) by McKean–Singer cancellation. -/
theorem holomorphicLefschetzNumber_eq_sum_tsum_of_summable
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {f : M → M} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hJf : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) f)
    (ε : ℝ) (m : ℕ)
    (s : ∀ q : ℕ, Set (DolbeaultL2 E M q))
    (b : ∀ q : ℕ, HilbertBasis (s q) ℂ (DolbeaultL2 E M q))
    (eigenform : ∀ q : ℕ, s q → (ofComplexManifold E M).typeForms (F := ℂ) 0 q)
    (ev : ∀ q : ℕ, s q → ℝ)
    (hemb : ∀ q (i : s q), embedL2 q (eigenform q i) = b q i)
    (hev_nn : ∀ q (i : s q), 0 ≤ ev q i)
    (hlap : ∀ q (i : s q), dolbeaultLaplacian q (eigenform q i) = (ev q i : ℂ) • eigenform q i)
    (hfin : ∀ q (R : ℝ), Set.Finite {i : s q | ev q i ≤ R})
    (hsum : ∀ q ∈ Finset.range (Module.finrank ℂ E + 1),
      Summable fun i : s q ↦
        (((1 + ε * ev q i)⁻¹ ^ m : ℝ) : ℂ) *
          ⟪b q i, embedL2 q (pullbackZeroQ hf hJf q (eigenform q i))⟫_ℂ) :
    holomorphicLefschetzNumber E f hf hJf =
      ∑ q ∈ Finset.range (Module.finrank ℂ E + 1),
        (-1 : ℂ) ^ q *
          ∑' i : s q, (((1 + ε * ev q i)⁻¹ ^ m : ℝ) : ℂ) *
            ⟪b q i, embedL2 q (pullbackZeroQ hf hJf q (eigenform q i))⟫_ℂ := by
  classical
  let term : ∀ q : ℕ, s q → ℂ := fun q i ↦
    (((1 + ε * ev q i)⁻¹ ^ m : ℝ) : ℂ) *
      ⟪b q i, embedL2 q (pullbackZeroQ hf hJf q (eigenform q i))⟫_ℂ
  let eigTerm : ℕ → ℝ → ℂ := fun q lam ↦
    (((1 + ε * lam)⁻¹ ^ m : ℝ) : ℂ) *
      LinearMap.trace ℂ (dolbeaultEigenspace E M q lam) (eigenspacePullback hJ hf hJf q lam)
  have hgroup (q : ℕ) (hq : q ∈ Finset.range (Module.finrank ℂ E + 1)) :
      HasSum (eigTerm q) (∑' i : s q, term q i) := by
    let hequiv : (Σ lam : ℝ, {i : s q // ev q i = lam}) ≃ s q :=
      Equiv.sigmaFiberEquiv (ev q)
    have hhas_sigma :
        HasSum (fun p : Σ lam : ℝ, {i : s q // ev q i = lam} ↦ term q p.2.1)
          (∑' i : s q, term q i) :=
      hequiv.hasSum_iff.mpr (hsum q hq).hasSum
    have hfiber (lam : ℝ) :
        HasSum (fun j : {i : s q // ev q i = lam} ↦ term q j.1) (eigTerm q lam) := by
      let F : Finset (s q) := (hfin q lam).toFinset.filter (fun i ↦ ev q i = lam)
      have hmemF (i : s q) : i ∈ F ↔ ev q i = lam := by
        simp only [F, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
          and_iff_right_iff_imp]
        intro h; exact le_of_eq h
      have hfin_sub : Finite {i : s q // ev q i = lam} := by
        have hsub : {i : s q | ev q i = lam} ⊆ {i : s q | ev q i ≤ lam} := fun _ h ↦ le_of_eq h
        exact ((hfin q lam).subset hsub).to_subtype
      let _ : Fintype {i : s q // ev q i = lam} := Fintype.ofFinite _
      have hhas := hasSum_fintype (fun j : {i : s q // ev q i = lam} ↦ term q j.1)
      have heq_sum : ∑ j : {i : s q // ev q i = lam}, term q j.1 = eigTerm q lam := by
        dsimp only [eigTerm]
        rw [trace_eigenspacePullback_eq_sum hJ hf hJf q lam (b q) (eigenform q) (ev q)
          (hemb q) (hlap q) (hfin q), Finset.mul_sum]
        refine Finset.sum_bij (fun (j : {i : s q // ev q i = lam}) _ ↦ j.1)
          (fun j _ ↦ (hmemF j.1).mpr j.2)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun i hi ↦ ⟨⟨i, (hmemF i).mp hi⟩, Finset.mem_univ _, rfl⟩)
          fun j _ ↦ ?_
        simp only [term, j.2]
      rwa [heq_sum] at hhas
    exact hhas_sigma.sigma hfiber
  have hcomb : HasSum
      (fun lam : ℝ ↦ ∑ q ∈ Finset.range (Module.finrank ℂ E + 1), (-1 : ℂ) ^ q * eigTerm q lam)
      (∑ q ∈ Finset.range (Module.finrank ℂ E + 1), (-1 : ℂ) ^ q * ∑' i : s q, term q i) :=
    hasSum_sum fun q hq ↦ (hgroup q hq).mul_left ((-1 : ℂ) ^ q)
  have hsingle : HasSum
      (fun lam : ℝ ↦ ∑ q ∈ Finset.range (Module.finrank ℂ E + 1), (-1 : ℂ) ^ q * eigTerm q lam)
      (holomorphicLefschetzNumber E f hf hJf) := by
    have hvan : ∀ lam : ℝ, lam ≠ 0 →
        ∑ q ∈ Finset.range (Module.finrank ℂ E + 1), (-1 : ℂ) ^ q * eigTerm q lam = 0 := by
      intro lam hlam
      rcases lt_or_gt_of_ne hlam with hneg | hpos
      · refine Finset.sum_eq_zero fun q _ ↦ ?_
        have htr0 : LinearMap.trace ℂ (dolbeaultEigenspace E M q lam)
            (eigenspacePullback hJ hf hJf q lam) = 0 := by
          rw [trace_eigenspacePullback_eq_sum hJ hf hJf q lam (b q) (eigenform q) (ev q)
            (hemb q) (hlap q) (hfin q)]
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have h1 : ev q i = lam := (Finset.mem_filter.mp hi).2
          linarith [hev_nn q i]
        simp [eigTerm, htr0]
      · have hmc := mckeanSinger_pos hJ hf hJf hpos
        have hfac :
            ∑ q ∈ Finset.range (Module.finrank ℂ E + 1), (-1 : ℂ) ^ q * eigTerm q lam =
              (((1 + ε * lam)⁻¹ ^ m : ℝ) : ℂ) *
                ∑ q ∈ Finset.range (Module.finrank ℂ E + 1),
                  (-1 : ℂ) ^ q *
                    LinearMap.trace ℂ (dolbeaultEigenspace E M q lam)
                      (eigenspacePullback hJ hf hJf q lam) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          dsimp only [eigTerm]; ring
        rw [hfac, hmc, mul_zero]
    have hzero_val :
        ∑ q ∈ Finset.range (Module.finrank ℂ E + 1), (-1 : ℂ) ^ q * eigTerm q 0 =
          holomorphicLefschetzNumber E f hf hJf := by
      rw [holomorphicLefschetzNumber_def, holomorphicLefschetzNumberCoeff_def]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [dolbeaultCohomology.mapCoeff_id, LinearMap.id_comp]
      simp only [eigTerm, mul_zero, add_zero, inv_one, one_pow, Complex.ofReal_one, one_mul,
        trace_eigenspacePullback_zero hJ hf hJf q]
    rw [← hzero_val]
    exact hasSum_ite_eq 0 _ |>.congr_fun fun lam ↦ by
      by_cases h0 : lam = 0
      · subst h0; simp
      · simp [h0, hvan lam h0]
  exact hsingle.unique hcomb

end McKeanSinger

end TauCeti
