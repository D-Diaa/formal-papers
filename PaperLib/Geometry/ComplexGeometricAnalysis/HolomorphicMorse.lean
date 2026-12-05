/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerDDbar

import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Holomorphic Morse Index Sets, Monge–Ampère Morse Integrals, and Bott–Chern Infimums

Under standard Lean axioms, analytic infrastructure for holomorphic Morse inequalities and real
Bott–Chern
`(1, 1)`-cohomology on complex manifolds without boundary:

1. Hermitian ordering `SmoothTwoForm.HermLE` and intrinsic Morse index sets `morseIndexSet`,
   `morseIndexLeSet`, `morseIndexGeSet`, eigenvalue characterization, openness, and monotonicity.
2. Monge–Ampère density `morseTopDensity`, weak/strong Morse integrals `morseIntegral` and
   `morseIntegralLe`, Stokes decomposition, and strong Morse duality.
3. Real Bott–Chern `(1, 1)`-cohomology `RealClosedOneOne`, `RealExactOneOne`,
   `RealBottChernOneOne`, `topIntegral`, `morseWeakInfimum`, `morseStrongInfimum`, and
   `[Nontrivial]` index-set witnesses on `ℂ`.

For Laplace trace-balancing, AM–GM Monge–Ampère bounds, mass domination, and pointwise algebraic
Morse inequalities, see `PaperLib.Geometry.ComplexGeometricAnalysis.HolomorphicMorseBounds`.

## Main declarations

* `TauCeti.SmoothTwoForm.HermLE`, `TauCeti.morseIndexSet`, `TauCeti.morseIndexLeSet`,
  `TauCeti.morseIndexGeSet`, `TauCeti.mem_morseIndexSet_iff_eigenvalues`,
  `TauCeti.isOpen_morseIndexSet`
* `TauCeti.morseTopDensity`, `TauCeti.morseTopDensity_def`,
  `TauCeti.morseTopDensity_eq_factorial_mul_prod`, `TauCeti.continuous_morseTopDensity`
* `TauCeti.morseIntegral`, `TauCeti.morseIntegral_def`, `TauCeti.morseIntegralLe`,
  `TauCeti.morseIntegralLe_def`, `TauCeti.morseIntegralLe_eq_sum`,
  `TauCeti.integralTopForm_wedgePow_eq_sum_morseIntegral`, `TauCeti.morseIntegralLe_add_neg`
* `TauCeti.RealClosedOneOne`, `TauCeti.RealExactOneOne`, `TauCeti.RealBottChernOneOne`,
  `TauCeti.RealBottChernOneOne.topIntegral`
* `TauCeti.morseWeakInfimum`, `TauCeti.morseWeakInfimum_def`,
  `TauCeti.morseStrongInfimum`, `TauCeti.morseStrongInfimum_def`,
  `TauCeti.morseWeakInfimum_nonneg`, `TauCeti.morseWeakInfimum_neg`,
  `TauCeti.morseStrongInfimum_eq_add_neg`
-/

@[expose] public section
noncomputable section

open Bundle FiberBundle Filter Finset MeasureTheory Module Set
open scoped ContDiff InnerProductSpace Manifold Topology TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure (ofComplexManifold)
open SmoothBundleForm (eval₂_apply eval₂_add eval₂_neg eval₂_swap
  eval₂_add_left eval₂_smul_left eval₂_add_right eval₂_smul_right)

/-! ### Part 1: Hermitian ordering and intrinsic Morse index sets -/

section HermitianOrder

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Pointwise Hermitian ordering on smooth real `2`-forms: `u₁(v, J_M v) ≤ u₂(v, J_M v)`. -/
def SmoothTwoForm.HermLE (u₁ u₂ : SmoothTwoForm 𝓘(ℝ, E) M) : Prop :=
  ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
    u₁.eval₂ x v (ofComplexManifold E M x v) ≤ u₂.eval₂ x v (ofComplexManifold E M x v)

/-- Definitional characterization of `SmoothTwoForm.HermLE`. -/
@[simp, grind =]
theorem SmoothTwoForm.hermLE_def (u₁ u₂ : SmoothTwoForm 𝓘(ℝ, E) M) :
    u₁.HermLE u₂ ↔ ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
      u₁.eval₂ x v (ofComplexManifold E M x v) ≤ u₂.eval₂ x v (ofComplexManifold E M x v) :=
  Iff.rfl

/-- Reflexivity of `SmoothTwoForm.HermLE`. -/
theorem SmoothTwoForm.hermLE_refl (u : SmoothTwoForm 𝓘(ℝ, E) M) : u.HermLE u := fun _ _ ↦ le_rfl

/-- Transitivity of `SmoothTwoForm.HermLE`. -/
theorem SmoothTwoForm.hermLE_trans {u₁ u₂ u₃ : SmoothTwoForm 𝓘(ℝ, E) M}
    (h₁₂ : u₁.HermLE u₂) (h₂₃ : u₂.HermLE u₃) : u₁.HermLE u₃ :=
  fun x v ↦ (h₁₂ x v).trans (h₂₃ x v)

/-- Adding a smooth real `2`-form on the right preserves `SmoothTwoForm.HermLE`. -/
theorem SmoothTwoForm.hermLE_add_right {u₁ u₂ : SmoothTwoForm 𝓘(ℝ, E) M}
    (h : u₁.HermLE u₂) (w : SmoothTwoForm 𝓘(ℝ, E) M) : (u₁ + w).HermLE (u₂ + w) := fun x v ↦ by
  rw [eval₂_add, eval₂_add]; exact add_le_add_left (h x v) _

/-- Scaling by a nonnegative real number preserves `SmoothTwoForm.HermLE`. -/
theorem SmoothTwoForm.hermLE_smul_of_nonneg {u₁ u₂ : SmoothTwoForm 𝓘(ℝ, E) M}
    (h : u₁.HermLE u₂) {c : ℝ} (hc : 0 ≤ c) : (c • u₁).HermLE (c • u₂) := fun x v ↦ by
  rw [SmoothForm.eval₂_smul, SmoothForm.eval₂_smul, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (h x v) hc

/-- If `u₂ - u₁` tames `ofComplexManifold E M`, then `u₁.HermLE u₂`. -/
theorem SmoothTwoForm.hermLE_of_sub_tames {u₁ u₂ : SmoothTwoForm 𝓘(ℝ, E) M}
    (h : (u₂ - u₁).Tames (ofComplexManifold E M)) : u₁.HermLE u₂ := by
  intro x v; by_cases hv : v = 0
  · subst hv; simp
  · have hpos := SmoothTwoForm.tames_iff.mp h x v hv
    rw [sub_eq_add_neg, eval₂_add, eval₂_neg] at hpos; linarith

variable (E) in
/-- Intrinsic `q`-index Morse set `X(u, q)`: points admitting `(n - q)`- and `q`-dimensional
`ℂ`-subspaces on which `v ↦ u_x(v, J_M v)` is strictly positive and strictly negative. -/
def morseIndexSet (u : SmoothTwoForm 𝓘(ℝ, E) M) (q : ℕ) : Set M :=
  {x : M | q ≤ finrank ℂ E ∧ ∃ Wpos Wneg : Submodule ℂ E,
    finrank ℂ Wpos = finrank ℂ E - q ∧ finrank ℂ Wneg = q ∧
    (∀ v : E, v ∈ Wpos → v ≠ 0 → 0 < u.eval₂ x v (ofComplexManifold E M x v)) ∧
    (∀ v : E, v ∈ Wneg → v ≠ 0 → u.eval₂ x v (ofComplexManifold E M x v) < 0)}

/-- Membership characterization for `TauCeti.morseIndexSet`. -/
theorem mem_morseIndexSet_iff {u : SmoothTwoForm 𝓘(ℝ, E) M} {q : ℕ} {x : M} :
    x ∈ morseIndexSet E u q ↔ q ≤ finrank ℂ E ∧ ∃ Wpos Wneg : Submodule ℂ E,
      finrank ℂ Wpos = finrank ℂ E - q ∧ finrank ℂ Wneg = q ∧
      (∀ v : E, v ∈ Wpos → v ≠ 0 → 0 < u.eval₂ x v (ofComplexManifold E M x v)) ∧
      (∀ v : E, v ∈ Wneg → v ≠ 0 → u.eval₂ x v (ofComplexManifold E M x v) < 0) := Iff.rfl

variable (E) in
/-- The cumulative `≤ q`-index Morse set `X(u, ≤ q) = ⋃_{j ≤ q} X(u, j)`. -/
def morseIndexLeSet (u : SmoothTwoForm 𝓘(ℝ, E) M) (q : ℕ) : Set M := ⋃ j ≤ q, morseIndexSet E u j

@[simp, grind =]
theorem mem_morseIndexLeSet_iff {u : SmoothTwoForm 𝓘(ℝ, E) M} {q : ℕ} {x : M} :
    x ∈ morseIndexLeSet E u q ↔ ∃ j ≤ q, x ∈ morseIndexSet E u j := by simp [morseIndexLeSet]

variable (E) in
/-- The upper `≥ q`-index Morse set `X(u, ≥ q) = ⋃_{j ≥ q} X(u, j)`. -/
def morseIndexGeSet (u : SmoothTwoForm 𝓘(ℝ, E) M) (q : ℕ) : Set M := ⋃ j ≥ q, morseIndexSet E u j

@[simp, grind =]
theorem mem_morseIndexGeSet_iff {u : SmoothTwoForm 𝓘(ℝ, E) M} {q : ℕ} {x : M} :
    x ∈ morseIndexGeSet E u q ↔ ∃ j ≥ q, x ∈ morseIndexSet E u j := by simp [morseIndexGeSet]

end HermitianOrder

section MorseIndexProperties

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

private def tangentToModel {x : M} (v : TangentSpace 𝓘(ℝ, E) x) : E := v

private def modelToTangent {x : M} (v : E) : TangentSpace 𝓘(ℝ, E) x := v

omit [FiniteDimensional ℂ E] in
private lemma real_add_im_smul (z : ℂ) (v : E) :
    z • v = z.re • v + z.im • (Complex.I • v) := by
  conv_lhs => rw [← Complex.re_add_im z]
  rw [add_smul, mul_smul, ← Complex.coe_algebraMap, algebraMap_smul, algebraMap_smul]

private noncomputable def complexBasisOfUnitary {n : ℕ} (hn : finrank ℂ E = n) {x : M}
    (b : Basis (Fin n × Fin 2) ℝ (TangentSpace 𝓘(ℝ, E) x))
    (hbJ : ∀ i, b (i, 1) = ofComplexManifold E M x (b (i, 0))) : Basis (Fin n) ℂ E := by
  let bE : Fin n × Fin 2 → E := fun p ↦ tangentToModel (b p)
  have hI (i : Fin n) : bE (i, 1) = Complex.I • bE (i, 0) :=
    (congrArg tangentToModel (hbJ i)).trans
      (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x (b (i, 0)))
  have hli : LinearIndependent ℂ (fun i : Fin n ↦ bE (i, 0)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    rw [show ∑ i : Fin n, c i • bE (i, 0) =
        ∑ p : Fin n × Fin 2, (if p.2 = 0 then (c p.1).re else (c p.1).im) • bE p by
      rw [Fintype.sum_prod_type]; refine sum_congr rfl fun i _ ↦ ?_
      rw [Fin.sum_univ_two, real_add_im_smul, ← hI i]; simp] at hc
    have hR := Fintype.linearIndependent_iff.mp b.linearIndependent _ hc
    intro i; apply Complex.ext <;> [simpa using hR (i, 0); simpa using hR (i, 1)]
  exact basisOfLinearIndependentOfCardEqFinrank' (fun i : Fin n ↦ bE (i, 0)) hli (by simp [hn])

omit [FiniteDimensional ℂ E] in
private lemma eval₂_J_eq_sum_normSq_of_isDiag {n : ℕ} {u : SmoothTwoForm 𝓘(ℝ, E) M} {x : M}
    {b : Basis (Fin n × Fin 2) ℝ (TangentSpace 𝓘(ℝ, E) x)} {lam : Fin n → ℝ}
    (hbJ : ∀ i, b (i, 1) = ofComplexManifold E M x (b (i, 0)))
    (hdiag : IsDiagTwoForm b (u.1 x) lam) (c : Fin n → ℂ) :
    let v : E := ∑ i : Fin n, c i • tangentToModel (b (i, 0))
    u.eval₂ x v (ofComplexManifold E M x v) = ∑ i : Fin n, Complex.normSq (c i) * lam i := by
  intro v
  have hI (i : Fin n) : tangentToModel (b (i, 1)) = Complex.I • tangentToModel (b (i, 0)) :=
    (congrArg tangentToModel (hbJ i)).trans
      (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x (b (i, 0)))
  let vT : TangentSpace 𝓘(ℝ, E) x := v
  have hv : vT = ∑ i : Fin n, ((c i).re • b (i, 0) + (c i).im • b (i, 1)) := by
    change ∑ i, c i • tangentToModel (b (i, 0)) =
      ∑ i, ((c i).re • tangentToModel (b (i, 0)) + (c i).im • tangentToModel (b (i, 1)))
    exact sum_congr rfl fun i _ ↦ by rw [real_add_im_smul, ← hI i]
  have hJv : ofComplexManifold E M x vT =
      ∑ j : Fin n, ((-(c j).im) • b (j, 0) + (c j).re • b (j, 1)) := by
    change tangentToModel (ofComplexManifold E M x vT) =
      ∑ j, ((-(c j).im) • tangentToModel (b (j, 0)) + (c j).re • tangentToModel (b (j, 1)))
    rw [SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x vT, smul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, real_add_im_smul, Complex.I_mul_re, Complex.I_mul_im, ← hI j]
  let B : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a w ↦ u.eval₂ x a w)
      (eval₂_add_left u x) (eval₂_smul_left u x) (eval₂_add_right u x) (eval₂_smul_right u x)
  have hterm (i j : Fin n) : B ((c i).re • b (i, 0) + (c i).im • b (i, 1))
      ((-(c j).im) • b (j, 0) + (c j).re • b (j, 1)) =
      if j = i then Complex.normSq (c i) * lam i else 0 := by
    have h00 : B (b (i, 0)) (b (j, 0)) = 0 := (eval₂_apply u x _ _).trans (hdiag.1 i j)
    have h11 : B (b (i, 1)) (b (j, 1)) = 0 := (eval₂_apply u x _ _).trans (hdiag.2.1 i j)
    have h01 : B (b (i, 0)) (b (j, 1)) = if i = j then lam i else 0 :=
      (eval₂_apply u x _ _).trans (hdiag.2.2 i j)
    have h10 : B (b (i, 1)) (b (j, 0)) = -(if j = i then lam j else 0) :=
      (eval₂_swap u x _ _).trans (congrArg Neg.neg ((eval₂_apply u x _ _).trans (hdiag.2.2 j i)))
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      h00, h11, h01, h10, mul_zero, zero_add, add_zero]
    by_cases hji : j = i
    · subst hji; simp [Complex.normSq_apply]; ring
    · simp [hji, Ne.symm hji]
  set w := ofComplexManifold E M x vT; change B vT w = _
  rw [hv, map_sum, LinearMap.sum_apply]; refine sum_congr rfl fun i _ ↦ ?_
  rw [show w = _ from hJv, map_sum]; simp only [hterm, sum_ite_eq', Finset.mem_univ, ↓reduceIte]

omit [FiniteDimensional ℂ E] in
private lemma finrank_span_basis_image {n : ℕ} (e : Basis (Fin n) ℂ E) (s : Finset (Fin n)) :
    finrank ℂ (Submodule.span ℂ (e '' (s : Set (Fin n)))) = s.card := by
  have hli := e.linearIndependent.comp (Subtype.val : s → Fin n) Subtype.val_injective
  rw [show e '' (s : Set (Fin n)) = range (e ∘ (Subtype.val : s → Fin n)) by ext; simp,
    finrank_span_eq_card hli, Fintype.card_coe]

omit [FiniteDimensional ℂ E] in
private lemma basis_repr_zero_of_mem_span {n : ℕ} (e : Basis (Fin n) ℂ E)
    {s : Finset (Fin n)} {v : E} (hv : v ∈ Submodule.span ℂ (e '' (s : Set (Fin n))))
    {i : Fin n} (hi : i ∉ s) : e.repr v i = 0 := by
  refine Submodule.span_induction (p := fun w _ ↦ e.repr w i = 0) ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha]) hv
  rintro _ ⟨j, hj, rfl⟩; simp [Basis.repr_self, show j ≠ i from fun h ↦ hi (h ▸ hj)]

/-- **Eigenvalue characterization of `morseIndexSet`**: in any real basis `b` with
`b (i, 1) = J_M (b (i, 0))` diagonalizing `u_x` with eigenvalues `lam`,
`x ∈ morseIndexSet E u q` iff every `lam i` is nonzero and exactly `q` of them are negative. -/
theorem mem_morseIndexSet_iff_eigenvalues {n : ℕ} (hn : finrank ℂ E = n)
    {u : SmoothTwoForm 𝓘(ℝ, E) M} {x : M} (b : Basis (Fin n × Fin 2) ℝ (TangentSpace 𝓘(ℝ, E) x))
    {lam : Fin n → ℝ} (hbJ : ∀ i, b (i, 1) = ofComplexManifold E M x (b (i, 0)))
    (hdiag : IsDiagTwoForm b (u.1 x) lam) (q : ℕ) :
    x ∈ morseIndexSet E u q ↔ (∀ i, lam i ≠ 0) ∧ (univ.filter (fun i ↦ lam i < 0)).card = q := by
  let e : Basis (Fin n) ℂ E := complexBasisOfUnitary hn b hbJ
  have he (i : Fin n) : e i = tangentToModel (b (i, 0)) := by
    unfold e complexBasisOfUnitary
    exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _) i
  have hval (v : E) : u.eval₂ x v (ofComplexManifold E M x v) =
      ∑ i : Fin n, Complex.normSq (e.repr v i) * lam i := by
    conv_lhs => rw [show v = ∑ i, (e.repr v i) • tangentToModel (b (i, 0)) by
      conv_lhs => rw [← e.sum_repr v]; exact sum_congr rfl fun i _ ↦ by rw [he i]]
    exact eval₂_J_eq_sum_normSq_of_isDiag hbJ hdiag (fun i ↦ e.repr v i)
  have hcard_disj (W : Submodule ℂ E) (s : Finset (Fin n))
      (hbot : W ⊓ Submodule.span ℂ (e '' (s : Set (Fin n))) = ⊥) : finrank ℂ W + s.card ≤ n := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span ℂ (e '' (s : Set (Fin n))))
    have hle := Submodule.finrank_le (W ⊔ Submodule.span ℂ (e '' (s : Set (Fin n))))
    rw [hbot, finrank_bot, add_zero, finrank_span_basis_image] at h; omega
  have hspan_sum {s : Finset (Fin n)} {v : E} (hv : v ∈ Submodule.span ℂ (e '' (s : Set (Fin n))))
      {c : ℝ} (hc : ∀ i ∈ s, 0 ≤ c * lam i) : 0 ≤ c * u.eval₂ x v (ofComplexManifold E M x v) := by
    rw [hval v, mul_sum]; refine sum_nonneg fun i _ ↦ ?_
    by_cases hi : i ∈ s
    · rw [mul_left_comm]; exact mul_nonneg (Complex.normSq_nonneg _) (hc i hi)
    · rw [basis_repr_zero_of_mem_span e hv hi, map_zero, zero_mul, mul_zero]
  have hspan_pos {s : Finset (Fin n)} {v : E} (hv : v ∈ Submodule.span ℂ (e '' (s : Set (Fin n))))
      (hne : v ≠ 0) {c : ℝ} (hc : ∀ i ∈ s, 0 < c * lam i) :
      0 < c * u.eval₂ x v (ofComplexManifold E M x v) := by
    obtain ⟨i₀, hi₀, hc₀⟩ : ∃ i ∈ s, e.repr v i ≠ 0 := by
      by_contra hall; push Not at hall; apply hne; rw [← e.sum_repr v]
      refine sum_eq_zero fun i _ ↦ ?_
      by_cases hi : i ∈ s
      · rw [hall i hi, zero_smul]
      · rw [basis_repr_zero_of_mem_span e hv hi, zero_smul]
    rw [hval v, mul_sum]
    refine sum_pos' (fun i _ ↦ ?_) ⟨i₀, mem_univ i₀,
      by rw [mul_left_comm]; exact mul_pos (Complex.normSq_pos.mpr hc₀) (hc i₀ hi₀)⟩
    by_cases hi : i ∈ s
    · rw [mul_left_comm]; exact mul_nonneg (Complex.normSq_nonneg _) (hc i hi).le
    · rw [basis_repr_zero_of_mem_span e hv hi, map_zero, zero_mul, mul_zero]
  constructor
  · rintro ⟨hqle, Wpos, Wneg, hWpos_dim, hWneg_dim, hWpos, hWneg⟩
    let Snonpos := univ.filter (fun i : Fin n ↦ lam i ≤ 0)
    let Snonneg := univ.filter (fun i : Fin n ↦ 0 ≤ lam i)
    have hcard1 : Snonpos.card ≤ q := by
      have h := hcard_disj Wpos Snonpos <| eq_bot_iff.mpr fun v ⟨hv1, hv2⟩ ↦ by
        by_contra hne
        have := hspan_sum (c := -1) hv2 fun i hi ↦ by linarith [(mem_filter.mp hi).2]
        linarith [hWpos v hv1 hne]
      rw [hWpos_dim, hn] at h; omega
    have hcard2 : Snonneg.card ≤ n - q := by
      have h := hcard_disj Wneg Snonneg <| eq_bot_iff.mpr fun v ⟨hv1, hv2⟩ ↦ by
        by_contra hne
        have := hspan_sum (c := 1) hv2 fun i hi ↦ by linarith [(mem_filter.mp hi).2]
        linarith [hWneg v hv1 hne]
      rw [hWneg_dim] at h; omega
    have hsum := card_union_add_card_inter Snonpos Snonneg
    rw [show Snonpos ∪ Snonneg = Finset.univ by ext i; simp [Snonpos, Snonneg, le_total],
      show Snonpos ∩ Snonneg = Finset.univ.filter (fun i ↦ lam i = 0) by
        ext i; simp only [Snonpos, Snonneg, Finset.mem_inter, mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩,
      card_univ, Fintype.card_fin] at hsum
    have hzero : (Finset.univ.filter (fun i ↦ lam i = 0)).card = 0 := by omega
    have hne : ∀ i, lam i ≠ 0 := fun i hi ↦ by
      have hm : i ∈ Finset.univ.filter (fun j ↦ lam j = 0) :=
        mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [card_eq_zero.mp hzero] at hm; exact notMem_empty i hm
    refine ⟨hne, ?_⟩
    rw [show Finset.univ.filter (fun i ↦ lam i < 0) = Snonpos by
      ext i; simp only [Snonpos, mem_filter, Finset.mem_univ, true_and]
      exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle (hne i)⟩]; omega
  · rintro ⟨hne, hq⟩
    let Sneg := Finset.univ.filter (fun i : Fin n ↦ lam i < 0)
    let Spos := Finset.univ.filter (fun i : Fin n ↦ 0 < lam i)
    have hpos_card : Spos.card = finrank ℂ E - q := by
      have h := card_union_of_disjoint
        (disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith : Disjoint Spos Sneg)
      rw [show Spos ∪ Sneg = Finset.univ by
        ext i; simp only [Spos, Sneg, Finset.mem_union, mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact (lt_or_gt_of_ne (hne i)).symm, Finset.card_univ, Fintype.card_fin] at h
      have h' : Spos.card + Sneg.card = n := h.symm
      have hq' : Sneg.card = q := hq; rw [hn]; omega
    refine ⟨by rw [hn, ← hq]; exact (card_filter_le _ _).trans (by simp),
      Submodule.span ℂ (e '' (Spos : Set (Fin n))), Submodule.span ℂ (e '' (Sneg : Set (Fin n))),
      by rw [finrank_span_basis_image, hpos_card], by rw [finrank_span_basis_image, hq],
      fun v hv hne0 ↦ by
        simpa using hspan_pos (c := 1) hv hne0 fun _ hi ↦ by simpa using (mem_filter.mp hi).2,
      fun v hv hne0 ↦ by
        have h := hspan_pos (c := -1) hv hne0 fun _ hi ↦ by linarith [(mem_filter.mp hi).2]
        linarith⟩

omit [FiniteDimensional ℂ E] in
private lemma symmL_trivializationAt_smul_complex {x y : M} (hy : y ∈ (chartAt E x).source)
    (c : ℂ) (v : E) :
    tangentToModel ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL ℝ y (c • v)) =
      c • tangentToModel ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL ℝ y v) := by
  have h (w : E) : tangentToModel ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL ℝ y w) =
      tangentCoordChange 𝓘(ℝ, E) x y y w :=
    congrFun (congrArg DFunLike.coe
      (TangentBundle.symmL_trivializationAt_eq_core (I := 𝓘(ℝ, E)) hy)) w
  rw [h, h]
  have : IsManifold 𝓘(ℂ, E) 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  exact tangentCoordChange_smul ℝ (𝕜' := ℂ) ⟨hy, mem_chart_source E y⟩ c v

private lemma continuousAt_triv_eval₂_J (u : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) (v : E) :
    ContinuousAt (fun p : M × E ↦ u.1 p.1
      ![(trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL ℝ p.1 p.2,
        (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL ℝ p.1 (Complex.I • p.2)]) (x, v) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  set e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x; let b := finBasis ℝ E
  have hcoef (i j : Fin (finrank ℝ E)) :
      ContinuousAt (fun p : M × E ↦ u.1 p.1 ![e.symmL ℝ p.1 (b i), e.symmL ℝ p.1 (Complex.I • b j)])
        (x, v) := by
    have hsm : ContinuousAt
        (fun y : M ↦ u.1 y ![e.symmL ℝ y (b i), e.symmL ℝ y (Complex.I • b j)]) x :=
      ((isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mp
        (u.isSmoothForm.of_le bot_le)) x ![b i, Complex.I • b j]).continuousAt.congr
        (.of_forall fun y ↦ by dsimp only; congr 1; funext a; fin_cases a <;> rfl)
    exact hsm.comp (f := Prod.fst) (x := (x, v)) continuousAt_fst
  have hexp (p : M × E) : u.1 p.1 ![e.symmL ℝ p.1 p.2, e.symmL ℝ p.1 (Complex.I • p.2)] =
      ∑ i, ∑ j, b.repr p.2 i * (b.repr p.2 j *
        u.1 p.1 ![e.symmL ℝ p.1 (b i), e.symmL ℝ p.1 (Complex.I • b j)]) := by
    let B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
      LinearMap.mk₂ ℝ (fun a w ↦ u.eval₂ p.1 (e.symmL ℝ p.1 a) (e.symmL ℝ p.1 (Complex.I • w)))
        (fun _ _ _ ↦ by rw [map_add, eval₂_add_left])
        (fun _ _ _ ↦ by rw [map_smul, eval₂_smul_left])
        (fun _ _ _ ↦ by rw [smul_add, map_add, eval₂_add_right])
        (fun _ _ _ ↦ by rw [smul_comm, map_smul, eval₂_smul_right])
    have hB (a w : E) : B a w = u.1 p.1 ![e.symmL ℝ p.1 a, e.symmL ℝ p.1 (Complex.I • w)] :=
      eval₂_apply u p.1 _ _
    rw [← hB]; conv_lhs => rw [← b.sum_repr p.2]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      mul_sum, hB]
    rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  have hsum (s : Finset (Fin (finrank ℝ E))) (g : Fin (finrank ℝ E) → M × E → ℝ)
      (hg : ∀ i ∈ s, ContinuousAt (g i) (x, v)) : ContinuousAt (fun p ↦ ∑ i ∈ s, g i p) (x, v) := by
    classical induction s using Finset.induction with
    | empty => simpa using continuousAt_const
    | insert a s ha ih =>
      simp only [sum_insert ha]
      exact (hg a (mem_insert_self a s)).add (ih fun i hi ↦ hg i (mem_insert_of_mem hi))
  rw [show (fun p : M × E ↦ u.1 p.1 ![e.symmL ℝ p.1 p.2, e.symmL ℝ p.1 (Complex.I • p.2)]) =
      fun p ↦ ∑ i, ∑ j, b.repr p.2 i * (b.repr p.2 j *
        u.1 p.1 ![e.symmL ℝ p.1 (b i), e.symmL ℝ p.1 (Complex.I • b j)]) from funext hexp]
  have hr (k : Fin (finrank ℝ E)) : ContinuousAt (fun p : M × E ↦ b.repr p.2 k) (x, v) :=
    ((b.coord k).continuous_of_finiteDimensional).continuousAt.comp continuousAt_snd
  exact hsum univ _ fun i _ ↦ hsum univ _ fun j _ ↦ (hr i).mul ((hr j).mul (hcoef i j))

/-- **Openness of `morseIndexSet`**: `morseIndexSet E u q` is open in `M`. -/
theorem isOpen_morseIndexSet (u : SmoothTwoForm 𝓘(ℝ, E) M) (q : ℕ) :
    IsOpen (morseIndexSet E u q) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  rw [isOpen_iff_mem_nhds]
  intro x ⟨hqle, Wpos, Wneg, hWpos_dim, hWneg_dim, hWpos, hWneg⟩
  set e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x
  let F : M × E → ℝ := fun p ↦ u.1 p.1 ![e.symmL ℝ p.1 p.2, e.symmL ℝ p.1 (Complex.I • p.2)]
  have hFx (v : E) : F (x, v) = u.eval₂ x (modelToTangent v)
      (ofComplexManifold E M x (modelToTangent v)) := by
    have hself (w : E) : e.symmL ℝ x w = w :=
      (Trivialization.symmL_apply (R := ℝ) _ (mem_baseSet_trivializationAt' x) w).trans
        (TangentBundle.trivializationAt_symm_apply_self x w)
    dsimp only [F]; rw [eval₂_apply]; congr 1; funext a; fin_cases a
    · exact hself v
    · change e.symmL ℝ x (Complex.I • v) = ofComplexManifold E M x (modelToTangent v)
      rw [hself]
      exact (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x
        (modelToTangent (M := M) (x := x) v)).symm
  have htube (W : Submodule ℂ E) {P : Set ℝ} (hP : IsOpen P)
      (hF : ∀ v ∈ (W : Set E) ∩ Metric.sphere (0 : E) 1, F (x, v) ∈ P) :
      ∀ᶠ y in 𝓝 x, ∀ v ∈ (W : Set E) ∩ Metric.sphere (0 : E) 1, F (y, v) ∈ P := by
    have hS : IsCompact ((W : Set E) ∩ Metric.sphere (0 : E) 1) :=
      (isCompact_sphere (0 : E) 1).inter_left (W.restrictScalars ℝ).isClosed_of_finiteDimensional
    have hmem : F ⁻¹' P ∈ 𝓝ˢ (({x} : Set M) ×ˢ ((W : Set E) ∩ Metric.sphere (0 : E) 1)) := by
      rw [mem_nhdsSet_iff_forall]
      rintro ⟨y, v⟩ ⟨hy, hv⟩; dsimp only at hy hv; rw [mem_singleton_iff.mp hy]
      exact (continuousAt_triv_eval₂_J u x v).preimage_mem_nhds (hP.mem_nhds (hF v hv))
    rw [isCompact_singleton.nhdsSet_prod_eq hS, nhdsSet_singleton, mem_prod_iff] at hmem
    obtain ⟨U, hU, V, hV, hUV⟩ := hmem
    exact mem_of_superset hU fun y hy v hv ↦ hUV ⟨hy, subset_of_mem_nhdsSet hV hv⟩
  have hev_pos := htube Wpos isOpen_Ioi fun v hv ↦ by
    change 0 < F (x, v); rw [hFx]; exact hWpos v hv.1 (fun h0 ↦ by have := hv.2; simp [h0] at this)
  have hev_neg := htube Wneg isOpen_Iio fun v hv ↦ by
    change F (x, v) < 0; rw [hFx]; exact hWneg v hv.1 (fun h0 ↦ by have := hv.2; simp [h0] at this)
  filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x),
    hev_pos, hev_neg] with y hy hpos_y hneg_y
  have hy_base : y ∈ e.baseSet := by simpa only [e, TangentBundle.trivializationAt_baseSet] using hy
  let Ly : E →ₗ[ℂ] E :=
    { toFun := fun v ↦ tangentToModel (e.symmL ℝ y v)
      map_add' := fun v₁ v₂ ↦ map_add (e.symmL ℝ y) v₁ v₂
      map_smul' := fun c v ↦ symmL_trivializationAt_smul_complex hy c v }
  have hLy_inj : Function.Injective Ly := fun v₁ v₂ h ↦ by
    have h1 : e.continuousLinearMapAt ℝ y (e.symmL ℝ y v₁) =
        e.continuousLinearMapAt ℝ y (e.symmL ℝ y v₂) :=
      congrArg (fun w : E ↦ e.continuousLinearMapAt ℝ y (modelToTangent w)) h
    rwa [e.continuousLinearMapAt_symmL hy_base, e.continuousLinearMapAt_symmL hy_base] at h1
  have hF_scale (r : ℝ) (w : E) : F (y, r • w) = r ^ 2 * F (y, w) := by
    dsimp only [F]; rw [← eval₂_apply, ← eval₂_apply, map_smul, smul_comm, map_smul,
      eval₂_smul_left, eval₂_smul_right]; ring
  have hLy_scale {v : E} (hv0 : v ≠ 0) :
      u.eval₂ y (Ly v) (ofComplexManifold E M y (Ly v)) = ‖v‖ ^ 2 * F (y, ‖v‖⁻¹ • v) := by
    have h1 : u.eval₂ y (Ly v) (ofComplexManifold E M y (Ly v)) = F (y, v) := by
      refine (eval₂_apply u y _ _).trans ?_; dsimp only [F]; congr 1; funext a; fin_cases a
      · rfl
      · exact (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) y _).trans
          (symmL_trivializationAt_smul_complex hy Complex.I v).symm
    rw [h1, ← hF_scale, smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hv0).ne', one_smul]
  have hunit (W : Submodule ℂ E) {v : E} (hv : v ∈ W) (hv0 : v ≠ 0) :
      ‖v‖⁻¹ • v ∈ (W : Set E) ∩ Metric.sphere (0 : E) 1 :=
    ⟨by have h := W.smul_mem ((‖v‖⁻¹ : ℝ) : ℂ) hv
        rwa [← Complex.coe_algebraMap, algebraMap_smul] at h,
      by simp [norm_smul, inv_mul_cancel₀ (norm_pos_iff.mpr hv0).ne']⟩
  refine ⟨hqle, Wpos.map Ly, Wneg.map Ly,
    by rw [(Submodule.equivMapOfInjective Ly hLy_inj Wpos).finrank_eq.symm, hWpos_dim],
    by rw [(Submodule.equivMapOfInjective Ly hLy_inj Wneg).finrank_eq.symm, hWneg_dim], ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩ hne; have hv0 : v ≠ 0 := fun h0 ↦ hne (by simp [h0])
    rw [hLy_scale hv0]
    exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hv0)) (hpos_y _ (hunit Wpos hv hv0))
  · rintro _ ⟨v, hv, rfl⟩ hne; have hv0 : v ≠ 0 := fun h0 ↦ hne (by simp [h0])
    rw [hLy_scale hv0]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos (norm_pos_iff.mpr hv0))
      (hneg_y _ (hunit Wneg hv hv0))

/-- Every `morseIndexSet E u q` is Borel measurable. -/
theorem measurableSet_morseIndexSet [MeasurableSpace M] [BorelSpace M]
    (u : SmoothTwoForm 𝓘(ℝ, E) M) (q : ℕ) : MeasurableSet (morseIndexSet E u q) :=
  (isOpen_morseIndexSet u q).measurableSet

/-- The cumulative Morse index set `morseIndexLeSet E u q` is open in `M`. -/
theorem isOpen_morseIndexLeSet (u : SmoothTwoForm 𝓘(ℝ, E) M) (q : ℕ) :
    IsOpen (morseIndexLeSet E u q) :=
  isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ isOpen_morseIndexSet u j

/-- The cumulative Morse index set `morseIndexLeSet E u q` is Borel measurable. -/
theorem measurableSet_morseIndexLeSet [MeasurableSpace M] [BorelSpace M]
    (u : SmoothTwoForm 𝓘(ℝ, E) M) (q : ℕ) : MeasurableSet (morseIndexLeSet E u q) :=
  (isOpen_morseIndexLeSet u q).measurableSet

/-- **Pairwise disjointness of `morseIndexSet`**: distinct indices `q₁ ≠ q₂` yield disjoint sets. -/
theorem pairwiseDisjoint_morseIndexSet (u : SmoothTwoForm 𝓘(ℝ, E) M) :
    Pairwise fun q₁ q₂ ↦ Disjoint (morseIndexSet E u q₁) (morseIndexSet E u q₂) := by
  intro q₁ q₂ hne; rw [Set.disjoint_left]
  rintro x ⟨_, Wpos₁, Wneg₁, hp₁_d, hn₁_d, hp₁, hn₁⟩ ⟨_, Wpos₂, Wneg₂, hp₂_d, hn₂_d, hp₂, hn₂⟩
  have hle_aux {Wp Wn : Submodule ℂ E} (hp : ∀ v ∈ Wp, v ≠ 0 →
      0 < u.eval₂ x v (ofComplexManifold E M x v))
      (hn : ∀ v ∈ Wn, v ≠ 0 → u.eval₂ x v (ofComplexManifold E M x v) < 0) :
      finrank ℂ Wp + finrank ℂ Wn ≤ finrank ℂ E := by
    have hbot : Wp ⊓ Wn = ⊥ := eq_bot_iff.mpr fun v ⟨h1, h2⟩ ↦ by
      by_contra hv0; linarith [hp v h1 hv0, hn v h2 hv0]
    have h := Submodule.finrank_sup_add_finrank_inf_eq Wp Wn
    rw [hbot, finrank_bot, add_zero] at h; exact h ▸ Submodule.finrank_le _
  have h1 := hle_aux hp₁ hn₂; rw [hp₁_d, hn₂_d] at h1
  have h2 := hle_aux hp₂ hn₁; rw [hp₂_d, hn₁_d] at h2; omega

omit [FiniteDimensional ℂ E] in
/-- Negating a smooth real `2`-form reflects its Morse index across `finrank ℂ E`. -/
theorem morseIndexSet_neg (u : SmoothTwoForm 𝓘(ℝ, E) M) {q : ℕ} (hq : q ≤ finrank ℂ E) :
    morseIndexSet E (-u) q = morseIndexSet E u (finrank ℂ E - q) := by
  ext x; simp only [mem_morseIndexSet_iff]
  have hneg (v : E) : (-u).eval₂ x v (ofComplexManifold E M x v) =
      -u.eval₂ x v (ofComplexManifold E M x v) := eval₂_neg u x _ _
  constructor
  · rintro ⟨_, Wpos, Wneg, hp, hn, h1, h2⟩
    exact ⟨Nat.sub_le _ _, Wneg, Wpos, by omega, hp,
      fun v hv hv0 ↦ by linarith [h2 v hv hv0, hneg v],
      fun v hv hv0 ↦ by linarith [h1 v hv hv0, hneg v]⟩
  · rintro ⟨_, Wpos, Wneg, hp, hn, h1, h2⟩
    exact ⟨hq, Wneg, Wpos, hn, by omega,
      fun v hv hv0 ↦ by rw [hneg]; linarith [h2 v hv hv0],
      fun v hv hv0 ↦ by rw [hneg]; linarith [h1 v hv hv0]⟩

omit [FiniteDimensional ℂ E] in
/-- Positive real scaling preserves every Morse index set `X(u, q)`. -/
theorem morseIndexSet_smul_of_pos (u : SmoothTwoForm 𝓘(ℝ, E) M) {c : ℝ} (hc : 0 < c) (q : ℕ) :
    morseIndexSet E (c • u) q = morseIndexSet E u q := by
  ext x
  have hsm (v : E) : (c • u).eval₂ x v (ofComplexManifold E M x v) =
      c * u.eval₂ x v (ofComplexManifold E M x v) := by
    let vT : TangentSpace 𝓘(ℝ, E) x := v
    exact (SmoothForm.eval₂_smul (c := c) (φ := u) (x := x) (v := vT)
      (w := ofComplexManifold E M x vT)).trans (smul_eq_mul _ _)
  simp only [mem_morseIndexSet_iff]
  constructor <;> rintro ⟨hq, Wpos, Wneg, hp, hn, h1, h2⟩ <;>
    refine ⟨hq, Wpos, Wneg, hp, hn, fun v hv hv0 ↦ ?_, fun v hv hv0 ↦ ?_⟩
  · exact (mul_pos_iff_of_pos_left hc).mp (hsm v ▸ h1 v hv hv0)
  · have := h2 v hv hv0; rw [hsm] at this; nlinarith
  · rw [hsm]; exact mul_pos hc (h1 v hv hv0)
  · rw [hsm]; exact mul_neg_of_pos_of_neg hc (h2 v hv hv0)

/-- A point `x` lies in `morseIndexSet E u 0` iff `u_x` strictly tames `J_M` at `x`. -/
theorem morseIndexSet_zero_iff_tamesAt (u : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) :
    x ∈ morseIndexSet E u 0 ↔
      ∀ v : TangentSpace 𝓘(ℝ, E) x, v ≠ 0 → 0 < u.eval₂ x v (ofComplexManifold E M x v) := by
  constructor
  · rintro ⟨_, Wpos, _, hdim, _, hpos, _⟩ v hv
    exact hpos v ((Submodule.eq_top_of_finrank_eq (by simpa using hdim)) ▸ Submodule.mem_top) hv
  · intro htame
    exact ⟨Nat.zero_le _, ⊤, ⊥, by simp, by simp, fun v _ hv ↦ htame v hv,
      fun v hv hne ↦ (hne (by simpa using hv)).elim⟩

/-- If `u` tames `ofComplexManifold E M`, then its `0`-index locus is all of `M`. -/
theorem morseIndexSet_zero_of_tames {u : SmoothTwoForm 𝓘(ℝ, E) M}
    (htame : u.Tames (ofComplexManifold E M)) : morseIndexSet E u 0 = Set.univ := by
  ext x; simp only [morseIndexSet_zero_iff_tamesAt, Set.mem_univ, iff_true]
  exact SmoothTwoForm.tames_iff.mp htame x

/-- If `u` tames `ofComplexManifold E M`, then `morseIndexSet E u q = ∅` for every `q ≥ 1`. -/
theorem morseIndexSet_eq_empty_of_tames {u : SmoothTwoForm 𝓘(ℝ, E) M}
    (htame : u.Tames (ofComplexManifold E M)) {q : ℕ} (hq : 1 ≤ q) : morseIndexSet E u q = ∅ := by
  ext x; simp only [Set.mem_empty_iff_false, iff_false]; intro hx
  exact Set.disjoint_left.mp (pairwiseDisjoint_morseIndexSet u (by omega : 0 ≠ q))
    (by rw [morseIndexSet_zero_of_tames htame]; trivial) hx

/-- Monotonicity of the `0`-index locus with respect to `SmoothTwoForm.HermLE`. -/
theorem morseIndexSet_zero_mono {u₁ u₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hle : u₁.HermLE u₂) :
    morseIndexSet E u₁ 0 ⊆ morseIndexSet E u₂ 0 := fun x hx ↦ by
  rw [morseIndexSet_zero_iff_tamesAt] at hx ⊢
  exact fun v hv ↦ lt_of_lt_of_le (hx v hv) (hle x v)

end MorseIndexProperties

/-! ### Part 2: Monge–Ampère Morse integrals, monotonicity, and Stokes decomposition -/

section MorseIntegrals

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- For nonzero real eigenvalues `lam`, multiplying `∏ i, lam i` by `(-1)^#{i | lam i < 0}`
yields a strictly positive real number. -/
theorem neg_one_pow_neg_card_mul_prod_pos {n : ℕ} {lam : Fin n → ℝ}
    (hne : ∀ i, lam i ≠ 0) :
    0 < (-1 : ℝ) ^ (Finset.univ.filter (fun i : Fin n ↦ lam i < 0)).card * ∏ i, lam i := by
  let Sneg := Finset.univ.filter (fun i : Fin n ↦ lam i < 0)
  let Spos := Finset.univ.filter (fun i : Fin n ↦ 0 < lam i)
  have hprod : (-1 : ℝ) ^ Sneg.card * ∏ i : Fin n, lam i =
      (∏ i ∈ Sneg, (-lam i)) * ∏ i ∈ Spos, lam i := by
    rw [show (Finset.univ : Finset (Fin n)) = Sneg ∪ Spos by
        ext i; simp only [Sneg, Spos, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, true_iff]; exact lt_or_gt_of_ne (hne i),
      Finset.prod_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith), ← mul_assoc]
    congr 1; rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by ring
  change 0 < (-1 : ℝ) ^ Sneg.card * ∏ i : Fin n, lam i; rw [hprod]
  exact mul_pos (Finset.prod_pos fun _ hi ↦ neg_pos.mpr (Finset.mem_filter.mp hi).2)
    (Finset.prod_pos fun _ hi ↦ (Finset.mem_filter.mp hi).2)

private lemma coe_reindex_interleave_aux {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n : ℕ} (b : OrthonormalBasis (Fin n × Fin 2) ℝ V) :
    ((b.reindex (finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))) : Fin (2 * n) → V)) =
      interleave b := by
  funext r
  simp only [OrthonormalBasis.coe_reindex, Function.comp_apply, Equiv.symm_trans_apply,
    finCongr_symm, finCongr_apply, interleave_apply]

/-- The Monge–Ampère top-form density `u^n / dVol_σ` relative to a Kähler reference form `σ`. -/
def morseTopDensity (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (u : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) : ℝ :=
  let _ := kahlerRiemannianBundle hσ
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  topFormRatio ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
    (u.wedgePow n).1 x

/-- Definitional unfolding of `TauCeti.morseTopDensity`. -/
theorem morseTopDensity_def (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (u : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) :
    let _ := kahlerRiemannianBundle hσ
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
    morseTopDensity hσ hn u x =
      topFormRatio ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (u.wedgePow n).1 x := rfl

/-- In any positively oriented unitary orthonormal frame diagonalizing `u_x` with eigenvalues `lam`,
`morseTopDensity hσ hn u x = n! * ∏ i, lam i`. -/
theorem morseTopDensity_eq_factorial_mul_prod (hσ : σ.IsKahler E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) {u : SmoothTwoForm 𝓘(ℝ, E) M} {x : M}
    (b : let _ := kahlerRiemannianBundle hσ
      OrthonormalBasis (Fin n × Fin 2) ℝ (TangentSpace 𝓘(ℝ, E) x))
    {lam : Fin n → ℝ} (hdiag : IsDiagTwoForm b (u.1 x) lam)
    (hor : let _ := kahlerRiemannianBundle hσ
      (b.reindex (finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2)))).toBasis.orientation =
        ((complexManifoldOrientation E M).reindex
          (finCongr (congrArg (2 * ·) hn))).orientationAt x) :
    morseTopDensity hσ hn u x = (n.factorial : ℝ) * ∏ i, lam i := by
  let _ := kahlerRiemannianBundle hσ; have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  rw [morseTopDensity, topFormRatio_eq_apply_of_orthonormal _ (u.wedgePow n).1 x _ hor,
    coe_reindex_interleave_aux b, SmoothForm.wedgePow_apply]
  exact wedgePow_apply_interleave_of_isDiag b hdiag

/-- The Monge–Ampère top-form density `morseTopDensity hσ hn u` is continuous on `M`. -/
theorem continuous_morseTopDensity (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (u : SmoothTwoForm 𝓘(ℝ, E) M) : Continuous (morseTopDensity hσ hn u) := by
  let _ := kahlerRiemannianBundle hσ
  let _ := Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 0 E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) bot_le
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  exact continuous_topFormRatio _ ((u.wedgePow n).isSmoothForm.of_le bot_le)

omit [FiniteDimensional ℂ E] in
private lemma wedgePow_smul_twoForm (c : ℝ) (u : SmoothTwoForm 𝓘(ℝ, E) M) (k : ℕ) :
    (c • u).wedgePow k = c ^ k • u.wedgePow k := by
  induction k with
  | zero => ext x v; simp [SmoothForm.wedgePow_apply]
  | succ m ih =>
    rw [SmoothForm.wedgePow_succ, SmoothForm.wedgePow_succ, ih, LinearMap.map_smul₂, map_smul,
      smul_smul, pow_succ]

/-- Scaling homogeneity of `morseTopDensity`: `(c • u)^n / dVol_σ = c^n * (u^n / dVol_σ)`. -/
@[simp]
theorem morseTopDensity_smul (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (c : ℝ) (u : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) :
    morseTopDensity hσ hn (c • u) x = c ^ n * morseTopDensity hσ hn u x := by
  let _ := kahlerRiemannianBundle hσ; have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  rw [morseTopDensity, morseTopDensity, wedgePow_smul_twoForm,
    SmoothForm.smul_toRoughForm, topFormRatio_smul]

/-- Sign of `morseTopDensity` under negation: `(-u)^n / dVol_σ = (-1)^n * (u^n / dVol_σ)`. -/
@[simp]
theorem morseTopDensity_neg (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (u : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) :
    morseTopDensity hσ hn (-u) x = (-1 : ℝ) ^ n * morseTopDensity hσ hn u x := by
  simpa only [neg_one_smul] using morseTopDensity_smul hσ hn (-1) u x

/-- **Sign positivity on the `q`-index locus**: for a `J_M`-invariant `2`-form `u` and
`x ∈ morseIndexSet E u q`, `0 < (-1)^q * morseTopDensity hσ hn u x`. -/
theorem morseTopDensity_pos_of_mem_morseIndexSet (hσ : σ.IsKahler E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) {u : SmoothTwoForm 𝓘(ℝ, E) M}
    (hu : u.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M)) {q : ℕ} {x : M}
    (hx : x ∈ morseIndexSet E u q) :
    0 < (-1 : ℝ) ^ q * morseTopDensity hσ hn u x := by
  let _ := kahlerRiemannianBundle hσ
  obtain ⟨b, lam, hbJ, _, hdiag, hor⟩ := exists_unitaryBasis_isDiag hσ hn hu x
  rw [morseTopDensity_eq_factorial_mul_prod hσ hn b (by simpa using hdiag) hor, mul_left_comm]
  have ⟨hne, hq⟩ := (mem_morseIndexSet_iff_eigenvalues hn b.toBasis hbJ hdiag q).mp hx
  rw [← hq]
  exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) (neg_one_pow_neg_card_mul_prod_pos hne)

/-- Outside `⋃ q ≤ n, morseIndexSet E u q`, the Monge–Ampère density vanishes identically. -/
theorem morseTopDensity_eq_zero_of_notMem_iUnion (hσ : σ.IsKahler E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) {u : SmoothTwoForm 𝓘(ℝ, E) M}
    (hu : u.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M)) {x : M}
    (hx : x ∉ ⋃ q ∈ Finset.range (n + 1), morseIndexSet E u q) :
    morseTopDensity hσ hn u x = 0 := by
  let _ := kahlerRiemannianBundle hσ
  obtain ⟨b, lam, hbJ, _, hdiag, hor⟩ := exists_unitaryBasis_isDiag hσ hn hu x
  rw [morseTopDensity_eq_factorial_mul_prod hσ hn b (by simpa using hdiag) hor]
  obtain ⟨i₀, hi₀⟩ : ∃ i, lam i = 0 := by
    by_contra hall; push Not at hall
    let q := (Finset.univ.filter (fun i : Fin n ↦ lam i < 0)).card
    have hq_mem : q ∈ Finset.range (n + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp)))
    exact hx (Set.mem_biUnion hq_mem
      ((mem_morseIndexSet_iff_eigenvalues hn b.toBasis hbJ hdiag q).mpr ⟨hall, rfl⟩))
  rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀, mul_zero]

private abbrev kahlerIsContinuousBundle (hσ : σ.IsKahler E) :
    let _ := kahlerRiemannianBundle hσ
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  let _ := kahlerRiemannianBundle hσ
  let _ := Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)

private abbrev kahlerMeasure [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
    (hσ : σ.IsKahler E) : Measure M :=
  let _ := kahlerRiemannianBundle hσ
  let _ := kahlerIsContinuousBundle hσ
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  riemannianVolume 𝓘(ℝ, E) M

private lemma integrable_of_continuous_kahlerMeasure [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M] (hσ : σ.IsKahler E) {f : M → ℝ} (hf : Continuous f) :
    Integrable f (kahlerMeasure hσ) :=
  let _ := kahlerRiemannianBundle hσ
  let _ := kahlerIsContinuousBundle hσ
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integralTopForm_eq_integral_topFormRatio_kahler [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M] (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (η : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)) :
    let _ := kahlerRiemannianBundle hσ
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
    integralTopForm ((complexManifoldOrientation E M).reindex
      (finCongr (congrArg (2 * ·) hn))) η.1 =
      ∫ x, topFormRatio ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        η.1 x ∂kahlerMeasure hσ := by
  let _ := kahlerRiemannianBundle hσ
  let _ := Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 0 E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) bot_le
  let _ := kahlerIsContinuousBundle hσ
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  exact integralTopForm_eq_integral_topFormRatio _ (η.isSmoothForm.of_le bot_le)

/-- Pointwise evaluation of `τ^n` on an interleaved `2n`-tuple equals `morseTopDensity` times the
Kähler Riemannian volume form. -/
theorem morseTopDensity_mul_vol (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (τ : SmoothTwoForm 𝓘(ℝ, E) M) {x : M} (bM : Fin n × Fin 2 → TangentSpace 𝓘(ℝ, E) x) :
    let _ := kahlerRiemannianBundle hσ
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
    (τ.wedgePow n).1 x (interleave bM) = morseTopDensity hσ hn τ x *
      riemannianVolumeForm ((complexManifoldOrientation E M).reindex
        (finCongr (congrArg (2 * ·) hn))) x (interleave bM) := by
  let _ := kahlerRiemannianBundle hσ; have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  simpa only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, morseTopDensity] using
    congrArg (fun η : TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * n)]→L[ℝ] ℝ ↦ η (interleave bM))
      (eq_topFormRatio_smul_riemannianVolumeForm
        ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (τ.wedgePow n).1 x)

/-- The **weak `q`-index Monge–Ampère Morse integral** `∫_{X(u, q)} (-1)^q u^n`. -/
def morseIntegral [LindelofSpace M] [MeasurableSpace M] [BorelSpace M] (hσ : σ.IsKahler E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (u : SmoothTwoForm 𝓘(ℝ, E) M) (q : ℕ) : ℝ :=
  let _ := kahlerRiemannianBundle hσ
  let _ := Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  ∫ x in morseIndexSet E u q, (-1 : ℝ) ^ q * morseTopDensity hσ hn u x ∂riemannianVolume 𝓘(ℝ, E) M

/-- Definitional unfolding of `TauCeti.morseIntegral`. -/
theorem morseIntegral_def [LindelofSpace M] [MeasurableSpace M] [BorelSpace M] (hσ : σ.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (u : SmoothTwoForm 𝓘(ℝ, E) M) (q : ℕ) :
    let _ := kahlerRiemannianBundle hσ
    let _ := Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
    morseIntegral hσ hn u q =
      ∫ x in morseIndexSet E u q,
        (-1 : ℝ) ^ q * morseTopDensity hσ hn u x ∂riemannianVolume 𝓘(ℝ, E) M := rfl

/-- The **strong `≤ q`-index Monge–Ampère Morse integral** `∫_{X(u, ≤ q)} (-1)^q u^n`. -/
def morseIntegralLe [LindelofSpace M] [MeasurableSpace M] [BorelSpace M] (hσ : σ.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (u : SmoothTwoForm 𝓘(ℝ, E) M) (q : ℕ) : ℝ :=
  let _ := kahlerRiemannianBundle hσ
  let _ := Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  ∫ x in morseIndexLeSet E u q,
    (-1 : ℝ) ^ q * morseTopDensity hσ hn u x ∂riemannianVolume 𝓘(ℝ, E) M

/-- Definitional unfolding of `TauCeti.morseIntegralLe`. -/
theorem morseIntegralLe_def [LindelofSpace M] [MeasurableSpace M] [BorelSpace M] (hσ : σ.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (u : SmoothTwoForm 𝓘(ℝ, E) M) (q : ℕ) :
    let _ := kahlerRiemannianBundle hσ
    let _ := Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
    morseIntegralLe hσ hn u q =
      ∫ x in morseIndexLeSet E u q,
        (-1 : ℝ) ^ q * morseTopDensity hσ hn u x ∂riemannianVolume 𝓘(ℝ, E) M := rfl

/-- Every weak Morse integral of a `J_M`-invariant `2`-form is nonnegative. -/
theorem morseIntegral_nonneg [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) {u : SmoothTwoForm 𝓘(ℝ, E) M}
    (hu : u.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M)) (q : ℕ) :
    0 ≤ morseIntegral hσ hn u q :=
  setIntegral_nonneg (measurableSet_morseIndexSet u q) fun _ hx ↦
    (morseTopDensity_pos_of_mem_morseIndexSet hσ hn hu hx).le

/-- Alternating decomposition of the strong Morse integral into weak Morse integrals. -/
theorem morseIntegralLe_eq_sum [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (u : SmoothTwoForm 𝓘(ℝ, E) M) (q : ℕ) :
    morseIntegralLe hσ hn u q =
      ∑ j ∈ Finset.range (q + 1), (-1 : ℝ) ^ (q - j) * morseIntegral hσ hn u j := by
  have hint : Integrable (fun x ↦ (-1 : ℝ) ^ q * morseTopDensity hσ hn u x) (kahlerMeasure hσ) :=
    integrable_of_continuous_kahlerMeasure hσ
      (continuous_const.mul (continuous_morseTopDensity hσ hn u))
  change ∫ x in morseIndexLeSet E u q,
      (-1 : ℝ) ^ q * morseTopDensity hσ hn u x ∂kahlerMeasure hσ = _
  rw [show morseIndexLeSet E u q = ⋃ j ∈ Finset.range (q + 1), morseIndexSet E u j by ext; simp,
    integral_biUnion_finset (Finset.range (q + 1)) (fun j _ ↦ measurableSet_morseIndexSet u j)
      (fun _ _ _ _ hne ↦ pairwiseDisjoint_morseIndexSet u hne) (fun _ _ ↦ hint.integrableOn)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hsign : (-1 : ℝ) ^ q = (-1 : ℝ) ^ (q - j) * (-1 : ℝ) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  change _ = (-1 : ℝ) ^ (q - j) *
    ∫ x in morseIndexSet E u j, (-1 : ℝ) ^ j * morseTopDensity hσ hn u x ∂kahlerMeasure hσ
  rw [← integral_const_mul]
  exact setIntegral_congr_fun (measurableSet_morseIndexSet u j) fun _ _ ↦ by rw [hsign, mul_assoc]

/-- Negation duality for weak Morse integrals: `I(-u, q) = I(u, n - q)` for `q ≤ n`. -/
theorem morseIntegral_neg [LindelofSpace M] [MeasurableSpace M] [BorelSpace M] (hσ : σ.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (u : SmoothTwoForm 𝓘(ℝ, E) M) {q : ℕ} (hq : q ≤ n) :
    morseIntegral hσ hn (-u) q = morseIntegral hσ hn u (n - q) := by
  change ∫ x in morseIndexSet E (-u) q,
      (-1 : ℝ) ^ q * morseTopDensity hσ hn (-u) x ∂kahlerMeasure hσ =
    ∫ x in morseIndexSet E u (n - q),
      (-1 : ℝ) ^ (n - q) * morseTopDensity hσ hn u x ∂kahlerMeasure hσ
  rw [morseIndexSet_neg u (hn.symm ▸ hq), hn]
  refine setIntegral_congr_fun (measurableSet_morseIndexSet u (n - q)) fun _ _ ↦ ?_
  rw [morseTopDensity_neg, ← mul_assoc]; congr 1
  rw [← pow_add, show q + n = (n - q) + 2 * q by omega, pow_add, pow_mul]; norm_num

/-- Positive scaling homogeneity for weak Morse integrals: `I(c • u, q) = c^n * I(u, q)`. -/
theorem morseIntegral_smul_of_pos [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (u : SmoothTwoForm 𝓘(ℝ, E) M)
    {c : ℝ} (hc : 0 < c) (q : ℕ) :
    morseIntegral hσ hn (c • u) q = c ^ n * morseIntegral hσ hn u q := by
  change ∫ x in morseIndexSet E (c • u) q,
      (-1 : ℝ) ^ q * morseTopDensity hσ hn (c • u) x ∂kahlerMeasure hσ =
    c ^ n * ∫ x in morseIndexSet E u q,
      (-1 : ℝ) ^ q * morseTopDensity hσ hn u x ∂kahlerMeasure hσ
  rw [morseIndexSet_smul_of_pos u hc q, ← integral_const_mul]
  exact setIntegral_congr_fun (measurableSet_morseIndexSet u q) fun _ _ ↦ by
    rw [morseTopDensity_smul]; ring

private lemma morseTopDensity_le_of_hermLE (hσ : σ.IsKahler E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) {u₁ u₂ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hu₁ : u₁.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (hu₂ : u₂.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (hle : u₁.HermLE u₂) {x : M} (hx : x ∈ morseIndexSet E u₁ 0) :
    morseTopDensity hσ hn u₁ x ≤ morseTopDensity hσ hn u₂ x := by
  have hex : ∃ (bM : Fin n × Fin 2 → TangentSpace 𝓘(ℝ, E) x) (μ : Fin n → ℝ),
      (∀ i, SmoothAlmostComplexStructure.ofComplexManifold E M x (bM (i, 0)) = bM (i, 1)) ∧
      IsDiagTwoForm bM (u₁.1 x) (fun _ ↦ 1) ∧ IsDiagTwoForm bM (u₂.1 x) μ := by
    let A₁ : E [⋀^Fin 2]→L[ℝ] ℝ := u₁.1 x; let A₂ : E [⋀^Fin 2]→L[ℝ] ℝ := u₂.1 x
    let τ₁ : SmoothTwoForm 𝓘(ℝ, E) E := SmoothForm.const A₁
    have hce (A : E [⋀^Fin 2]→L[ℝ] ℝ) (y : E) (v w : TangentSpace 𝓘(ℝ, E) y) :
        (SmoothForm.const A : SmoothTwoForm 𝓘(ℝ, E) E).eval₂ y v w =
          A ![tangentToModel (M := E) v, tangentToModel (M := E) w] := by
      rw [SmoothBundleForm.eval₂_apply, SmoothForm.const_apply]; congr 1
    have hJe (y : E) (v : TangentSpace 𝓘(ℝ, E) y) :
        tangentToModel (M := E) (SmoothAlmostComplexStructure.ofComplexManifold E E y v) =
          tangentToModel (M := M) (SmoothAlmostComplexStructure.ofComplexManifold E M x
            (modelToTangent (x := x) (tangentToModel (M := E) v))) :=
      (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) y v).trans
        (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x _).symm
    have hconst_inv (A : E [⋀^Fin 2]→L[ℝ] ℝ) {u : SmoothTwoForm 𝓘(ℝ, E) M} (hA : u.1 x = A)
        (hu : u.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M)) :
        SmoothTwoForm.Invariant (SmoothForm.const A : SmoothTwoForm 𝓘(ℝ, E) E)
          (SmoothAlmostComplexStructure.ofComplexManifold E E) :=
      SmoothTwoForm.invariant_iff.mpr fun y v w ↦ by
        rw [hce, hce, hJe, hJe]
        have h := SmoothTwoForm.invariant_iff.mp hu x
          (modelToTangent (tangentToModel (M := E) v)) (modelToTangent (tangentToModel (M := E) w))
        rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply, hA] at h; exact h
    have hτ₁_kahler : τ₁.IsKahler E := SmoothTwoForm.isKahler_iff.mpr
      ⟨SmoothForm.isClosed_const A₁,
        ⟨hconst_inv A₁ rfl hu₁, SmoothTwoForm.tames_iff.mpr fun y v hv ↦ by
        rw [hce, hJe]
        have h := (morseIndexSet_zero_iff_tamesAt u₁ x).mp hx
          (modelToTangent (tangentToModel (M := E) v)) hv
        rw [SmoothBundleForm.eval₂_apply] at h; exact h⟩⟩
    obtain ⟨b, μ, hbJ, hτ₁_diag, hτ₂_diag, _⟩ :=
      exists_unitaryBasis_isDiag hτ₁_kahler hn (hconst_inv A₂ rfl hu₂) (0 : E)
    let _ := kahlerRiemannianBundle hτ₁_kahler
    let bM : Fin n × Fin 2 → TangentSpace 𝓘(ℝ, E) x :=
      fun p ↦ modelToTangent (x := x) (tangentToModel (M := E) (b p))
    have hbd (A : E [⋀^Fin 2]→L[ℝ] ℝ) (ν : Fin n → ℝ)
        (hd : IsDiagTwoForm b.toBasis ((SmoothForm.const A : SmoothTwoForm 𝓘(ℝ, E) E).1 0) ν) :
        IsDiagTwoForm bM A ν := by
      have heq (p q : Fin n × Fin 2) :
          ((SmoothForm.const A : SmoothTwoForm 𝓘(ℝ, E) E).1 0) ![b.toBasis p, b.toBasis q] =
            A ![bM p, bM q] := by
        rw [← SmoothBundleForm.eval₂_apply, hce]; simp only [OrthonormalBasis.coe_toBasis]; rfl
      exact ⟨fun i j ↦ (heq _ _).symm.trans (hd.1 i j),
        fun i j ↦ (heq _ _).symm.trans (hd.2.1 i j), fun i j ↦ (heq _ _).symm.trans (hd.2.2 i j)⟩
    refine ⟨bM, μ, fun i ↦ ?_, hbd A₁ _ hτ₁_diag, hbd A₂ _ hτ₂_diag⟩
    exact (hJe 0 (b (i, 0))).symm.trans (congrArg (tangentToModel (M := E)) (hbJ i).symm)
  obtain ⟨bM, μ, hJi, hu₁_diag, hu₂_diag⟩ := hex
  have hμ_ge (i : Fin n) : 1 ≤ μ i := by
    have h := hle x (bM (i, 0))
    rw [hJi i, SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply] at h
    have h1 := hu₁_diag.2.2 i i; have h2 := hu₂_diag.2.2 i i
    simp only [↓reduceIte] at h1 h2; linarith
  let _ := kahlerRiemannianBundle hσ; have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  have h1_val : (u₁.wedgePow n).1 x (interleave bM) = (n.factorial : ℝ) := by
    rw [SmoothForm.wedgePow_apply, wedgePow_apply_interleave_of_isDiag bM hu₁_diag]; simp
  have hvol_pos : 0 < riemannianVolumeForm ((complexManifoldOrientation E M).reindex
      (finCongr (congrArg (2 * ·) hn))) x (interleave bM) :=
    (mul_pos_iff_of_pos_left
      (by simpa using morseTopDensity_pos_of_mem_morseIndexSet hσ hn hu₁ hx)).mp
      (by rw [← morseTopDensity_mul_vol hσ hn u₁ bM, h1_val]
          exact Nat.cast_pos.mpr (Nat.factorial_pos n))
  exact le_of_mul_le_mul_right (by
    rw [← morseTopDensity_mul_vol hσ hn u₁ bM, ← morseTopDensity_mul_vol hσ hn u₂ bM, h1_val,
      SmoothForm.wedgePow_apply, wedgePow_apply_interleave_of_isDiag bM hu₂_diag]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (Finset.one_le_prod₀ fun i _ ↦ hμ_ge i))
    hvol_pos

/-- **Monotonicity of the `0`-index Morse integral**: if `u₁ ≤ u₂` in the Hermitian ordering on a
compact Kähler manifold `(M, σ)` (both `J_M`-invariant), then `I(u₁, 0) ≤ I(u₂, 0)`. -/
theorem morseIntegral_zero_mono [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    {u₁ u₂ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hu₁ : u₁.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (hu₂ : u₂.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (hle : u₁.HermLE u₂) :
    morseIntegral hσ hn u₁ 0 ≤ morseIntegral hσ hn u₂ 0 := by
  change ∫ x in morseIndexSet E u₁ 0, (-1 : ℝ) ^ 0 * morseTopDensity hσ hn u₁ x ∂kahlerMeasure hσ ≤
    ∫ x in morseIndexSet E u₂ 0, (-1 : ℝ) ^ 0 * morseTopDensity hσ hn u₂ x ∂kahlerMeasure hσ
  simp only [pow_zero, one_mul]
  have hint (u : SmoothTwoForm 𝓘(ℝ, E) M) :
      IntegrableOn (morseTopDensity hσ hn u) (morseIndexSet E u 0) (kahlerMeasure hσ) :=
    (integrable_of_continuous_kahlerMeasure hσ (continuous_morseTopDensity hσ hn u)).integrableOn
  calc ∫ x in morseIndexSet E u₁ 0, morseTopDensity hσ hn u₁ x ∂kahlerMeasure hσ
      ≤ ∫ x in morseIndexSet E u₁ 0, morseTopDensity hσ hn u₂ x ∂kahlerMeasure hσ :=
        setIntegral_mono_on (hint u₁) ((hint u₂).mono_set (morseIndexSet_zero_mono hle))
          (measurableSet_morseIndexSet u₁ 0) fun _ hx ↦
            morseTopDensity_le_of_hermLE hσ hn hu₁ hu₂ hle hx
    _ ≤ ∫ x in morseIndexSet E u₂ 0, morseTopDensity hσ hn u₂ x ∂kahlerMeasure hσ :=
        setIntegral_mono_set (hint u₂) ((ae_restrict_iff' (measurableSet_morseIndexSet u₂ 0)).mpr <|
          Filter.Eventually.of_forall fun _ hx ↦ by
            simpa using (morseTopDensity_pos_of_mem_morseIndexSet hσ hn hu₂ hx).le)
          (Filter.Eventually.of_forall (morseIndexSet_zero_mono hle))

/-- **Stokes total-integral decomposition**: on a compact Kähler manifold `(M, σ)` of complex
dimension `n`, `∫_M u^n = ∑_{q=0}^n (-1)^q I(u, q)`. -/
theorem integralTopForm_wedgePow_eq_sum_morseIntegral [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (hσ : σ.IsKahler E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) {u : SmoothTwoForm 𝓘(ℝ, E) M}
    (hu : u.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M)) :
    integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (u.wedgePow n).1 =
      ∑ q ∈ Finset.range (n + 1), (-1 : ℝ) ^ q * morseIntegral hσ hn u q := by
  have htop : integralTopForm ((complexManifoldOrientation E M).reindex
      (finCongr (congrArg (2 * ·) hn))) (u.wedgePow n).1 =
      ∫ x, morseTopDensity hσ hn u x ∂kahlerMeasure hσ :=
    integralTopForm_eq_integral_topFormRatio_kahler hσ hn (u.wedgePow n)
  rw [htop, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := ⋃ q ∈ Finset.range (n + 1), morseIndexSet E u q)
    (fun _ hx ↦ morseTopDensity_eq_zero_of_notMem_iUnion hσ hn hu hx),
    integral_biUnion_finset (Finset.range (n + 1)) (fun q _ ↦ measurableSet_morseIndexSet u q)
      (fun _ _ _ _ hne ↦ pairwiseDisjoint_morseIndexSet u hne)
      (fun _ _ ↦ (integrable_of_continuous_kahlerMeasure hσ
        (continuous_morseTopDensity hσ hn u)).integrableOn)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  change _ = (-1 : ℝ) ^ q *
    ∫ x in morseIndexSet E u q, (-1 : ℝ) ^ q * morseTopDensity hσ hn u x ∂kahlerMeasure hσ
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_morseIndexSet u q) fun _ _ ↦ ?_
  rw [← mul_assoc, show (-1 : ℝ) ^ q * (-1 : ℝ) ^ q = 1 by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num, one_mul]

/-- **Strong Morse duality**: for `q < n` and `J_M`-invariant `u`,
`morseIntegralLe hσ hn u q = (-1)^q * ∫_M u^n + morseIntegralLe hσ hn (-u) (n - 1 - q)`. -/
theorem morseIntegralLe_add_neg [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    {u : SmoothTwoForm 𝓘(ℝ, E) M}
    (hu : u.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    {q : ℕ} (hq : q < n) :
    morseIntegralLe hσ hn u q =
      (-1 : ℝ) ^ q * integralTopForm
          ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
          (u.wedgePow n).1 +
        morseIntegralLe hσ hn (-u) (n - 1 - q) := by
  rw [morseIntegralLe_eq_sum, morseIntegralLe_eq_sum,
    integralTopForm_wedgePow_eq_sum_morseIntegral hσ hn hu, Finset.mul_sum,
    show Finset.range (n + 1) = Finset.range (q + 1) ∪ Finset.Ico (q + 1) (n + 1) by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega)]
  have hleft : ∑ j ∈ Finset.range (q + 1), (-1 : ℝ) ^ q * ((-1 : ℝ) ^ j * morseIntegral hσ hn u j) =
      ∑ j ∈ Finset.range (q + 1), (-1 : ℝ) ^ (q - j) * morseIntegral hσ hn u j :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hjle : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [← mul_assoc]; congr 1
      rw [← pow_add, show q + j = (q - j) + 2 * j by omega, pow_add, pow_mul]; norm_num
  have hright : ∑ j ∈ Finset.Ico (q + 1) (n + 1),
        (-1 : ℝ) ^ q * ((-1 : ℝ) ^ j * morseIntegral hσ hn u j) =
      -(∑ k ∈ Finset.range (n - 1 - q + 1),
        (-1 : ℝ) ^ (n - 1 - q - k) * morseIntegral hσ hn (-u) k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun j _ ↦ n - j)
      (fun _ hj ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega)
      (fun _ hj₁ _ hj₂ _ ↦ by simp only [Finset.mem_Ico] at hj₁ hj₂; omega)
      (fun k hk ↦ ⟨n - k, by simp only [Finset.mem_range, Finset.mem_Ico] at hk ⊢; omega,
        by simp only [Finset.mem_range] at hk; omega⟩)
      (fun j hj ↦ by
        simp only [Finset.mem_Ico] at hj
        rw [morseIntegral_neg hσ hn u (Nat.sub_le n j), show n - (n - j) = j by omega,
          ← mul_assoc, ← neg_mul]; congr 1
        rw [← pow_add, show q + j = (n - 1 - q - (n - j)) + 2 * q + 1 by omega, pow_add, pow_add,
          pow_mul]; norm_num)
  rw [hleft, hright]; ring

end MorseIntegrals

/-! ### Part 3: Real Bott–Chern `(1, 1)`-cohomology and Morse infimums -/

section RealBottChern

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

variable (E M) in
/-- The real vector space of `d`-closed `J_M`-invariant smooth real `2`-forms on `M`. -/
def RealClosedOneOne : Submodule ℝ (SmoothTwoForm 𝓘(ℝ, E) M) where
  carrier := {u | u.IsClosed ∧ u.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M)}
  zero_mem' := ⟨SmoothForm.isClosed_zero, SmoothTwoForm.invariant_iff.mpr fun _ _ _ ↦ by
    rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply]; rfl⟩
  add_mem' := fun h₁ h₂ ↦ ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩
  smul_mem' := fun c _ h ↦ ⟨h.1.smul c, h.2.smul c⟩

@[simp, grind =]
theorem mem_realClosedOneOne_iff {u : SmoothTwoForm 𝓘(ℝ, E) M} :
    u ∈ RealClosedOneOne E M ↔
      u.IsClosed ∧ u.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M) := Iff.rfl

variable (E M) in
/-- The subspace of `i∂∂̄`-exact real `(1, 1)`-forms inside `RealClosedOneOne E M`. -/
def RealExactOneOne : Submodule ℝ (RealClosedOneOne E M) :=
  LinearMap.range
    ({ toFun := fun φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ ↦
          ⟨realIDelDelBar E φ, isClosed_realIDelDelBar φ, invariant_realIDelDelBar φ⟩
       map_add' := fun φ ψ ↦ Subtype.ext (map_add (realIDelDelBar E) φ ψ)
       map_smul' := fun c φ ↦ Subtype.ext (map_smul (realIDelDelBar E) c φ) } :
      C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ →ₗ[ℝ] RealClosedOneOne E M)

@[simp, grind =]
theorem mem_realExactOneOne_iff {u : RealClosedOneOne E M} :
    u ∈ RealExactOneOne E M ↔ ∃ φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯, realIDelDelBar E φ = u.1 := by
  simp only [RealExactOneOne, LinearMap.mem_range, LinearMap.coe_mk, AddHom.coe_mk, Subtype.ext_iff]

variable (E M) in
/-- Real Bott–Chern `(1, 1)`-cohomology `H^{1,1}_{BC}(M, ℝ) = Z^{1,1}_ℝ / i∂∂̄ C^∞(M, ℝ)`. -/
abbrev RealBottChernOneOne : Type _ :=
  RealClosedOneOne E M ⧸ RealExactOneOne E M

namespace RealBottChernOneOne

/-- The canonical projection from closed real `(1, 1)`-forms to `RealBottChernOneOne E M`. -/
def mk : RealClosedOneOne E M →ₗ[ℝ] RealBottChernOneOne E M := (RealExactOneOne E M).mkQ

/-- Two closed real `(1, 1)`-forms define the same Bott–Chern class iff they differ by `i∂∂̄ φ`. -/
theorem eq_iff (u v : RealClosedOneOne E M) :
    mk u = mk v ↔ ∃ φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯, u.1 - v.1 = realIDelDelBar E φ := by
  change (RealExactOneOne E M).mkQ u = (RealExactOneOne E M).mkQ v ↔ _
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, mem_realExactOneOne_iff]
  exact ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ, hφ.symm⟩, fun ⟨φ, hφ⟩ ↦ ⟨φ, hφ.symm⟩⟩

/-- The set of smooth closed `J_M`-invariant real `2`-form representatives of a Bott–Chern class. -/
def repClass (α : RealBottChernOneOne E M) : Set (SmoothTwoForm 𝓘(ℝ, E) M) :=
  {u | ∃ hu : u ∈ RealClosedOneOne E M, mk ⟨u, hu⟩ = α}

@[simp, grind =]
theorem mem_repClass_iff {α : RealBottChernOneOne E M} {u : SmoothTwoForm 𝓘(ℝ, E) M} :
    u ∈ α.repClass ↔ ∃ hu : u ∈ RealClosedOneOne E M, mk ⟨u, hu⟩ = α := Iff.rfl

/-- Every real Bott–Chern `(1, 1)`-class admits at least one smooth representative. -/
theorem repClass_nonempty (α : RealBottChernOneOne E M) : α.repClass.Nonempty := by
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (RealExactOneOne E M) α; exact ⟨u.1, u.2, rfl⟩

/-- Negating representatives corresponds to negating the Bott–Chern class. -/
theorem mem_repClass_neg_iff {α : RealBottChernOneOne E M} {u : SmoothTwoForm 𝓘(ℝ, E) M} :
    u ∈ (-α).repClass ↔ -u ∈ α.repClass := by
  constructor
  · rintro ⟨hu, hmk⟩
    exact ⟨Submodule.neg_mem _ hu, by
      rw [show (⟨-u, Submodule.neg_mem _ hu⟩ : RealClosedOneOne E M) = -⟨u, hu⟩ from rfl,
        map_neg, hmk, neg_neg]⟩
  · rintro ⟨hu, hmk⟩
    have hu' : u ∈ RealClosedOneOne E M := by
      simpa using Submodule.neg_mem (RealClosedOneOne E M) hu
    refine ⟨hu', ?_⟩
    rw [show (⟨-u, hu⟩ : RealClosedOneOne E M) = -⟨u, hu'⟩ from rfl, map_neg] at hmk
    rw [← hmk, neg_neg]

/-- Nonzero scaling of representatives corresponds to scaling the Bott–Chern class. -/
theorem mem_repClass_smul_iff {α : RealBottChernOneOne E M} {c : ℝ} (hc : c ≠ 0)
    {u : SmoothTwoForm 𝓘(ℝ, E) M} :
    u ∈ (c • α).repClass ↔ c⁻¹ • u ∈ α.repClass := by
  constructor
  · rintro ⟨hu, hmk⟩
    exact ⟨Submodule.smul_mem _ c⁻¹ hu, by
      rw [show (⟨c⁻¹ • u, Submodule.smul_mem _ c⁻¹ hu⟩ : RealClosedOneOne E M) = c⁻¹ • ⟨u, hu⟩
        from rfl, map_smul, hmk, inv_smul_smul₀ hc]⟩
  · rintro ⟨hu, hmk⟩
    have hu' : u ∈ RealClosedOneOne E M := by
      simpa only [smul_inv_smul₀ hc] using Submodule.smul_mem (RealClosedOneOne E M) c hu
    exact ⟨hu', by
      rw [show (⟨u, hu'⟩ : RealClosedOneOne E M) = c • ⟨c⁻¹ • u, hu⟩ by
        ext x v; simp [smul_inv_smul₀ hc], map_smul, hmk]⟩

/-- Perturbing a representative by `realIDelDelBar E φ` stays in the same Bott–Chern class. -/
theorem perturbedForm_mem_repClass {α : RealBottChernOneOne E M} {u : SmoothTwoForm 𝓘(ℝ, E) M}
    (hu : u ∈ α.repClass) (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    u.perturbedForm φ ∈ α.repClass := by
  rcases hu with ⟨hu_cl, hmk⟩
  exact ⟨⟨hu_cl.1.perturbedForm φ, hu_cl.2.perturbedForm φ⟩, by
    rw [← hmk, eq_iff]; exact ⟨φ, u.perturbedForm_sub_self φ⟩⟩

/-- The **top self-intersection number** `∫_M α^n` of a real Bott–Chern `(1, 1)`-class. -/
def topIntegral [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] {n : ℕ}
    (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n) (α : RealBottChernOneOne E M) : ℝ :=
  Quotient.liftOn' α
    (fun u ↦ integralTopForm
      ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
      (u.1.wedgePow n).1)
    (fun u v hrel ↦ by
      obtain ⟨φ, hφ⟩ := (eq_iff u v).mp (Quotient.sound hrel)
      rw [show u.1 = v.1.perturbedForm φ by rw [SmoothTwoForm.perturbedForm_def, ← hφ]; abel]
      exact v.2.1.integralTopForm_perturbedForm_wedgePow_eq hn1 _ φ)

@[simp]
theorem topIntegral_mk [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] {n : ℕ}
    (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n) (u : RealClosedOneOne E M) :
    (mk u).topIntegral hn hn1 =
      integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (u.1.wedgePow n).1 := rfl

/-- Evaluating `topIntegral` on any smooth representative `u ∈ α.repClass`. -/
theorem topIntegral_eq_of_mem_repClass [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M]
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n) {α : RealBottChernOneOne E M}
    {u : SmoothTwoForm 𝓘(ℝ, E) M} (hu : u ∈ α.repClass) :
    α.topIntegral hn hn1 =
      integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (u.wedgePow n).1 := by
  rcases hu with ⟨_, rfl⟩; rfl

end RealBottChernOneOne

variable [FiniteDimensional ℂ E] {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- The **weak `q`-index Morse infimum** `inf_{u ∈ α} ∫_{X(u, q)} (-1)^q u^n`. -/
def morseWeakInfimum [LindelofSpace M] [MeasurableSpace M] [BorelSpace M] (hσ : σ.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (α : RealBottChernOneOne E M) (q : ℕ) : ℝ :=
  sInf ((fun u ↦ morseIntegral hσ hn u q) '' α.repClass)

/-- Definitional unfolding of `TauCeti.morseWeakInfimum`. -/
theorem morseWeakInfimum_def [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (α : RealBottChernOneOne E M)
    (q : ℕ) :
    morseWeakInfimum hσ hn α q = sInf ((fun u ↦ morseIntegral hσ hn u q) '' α.repClass) := rfl

/-- The **strong `≤ q`-index Morse infimum** `inf_{u ∈ α} ∫_{X(u, ≤ q)} (-1)^q u^n`. -/
def morseStrongInfimum [LindelofSpace M] [MeasurableSpace M] [BorelSpace M] (hσ : σ.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (α : RealBottChernOneOne E M) (q : ℕ) : ℝ :=
  sInf ((fun u ↦ morseIntegralLe hσ hn u q) '' α.repClass)

/-- Definitional unfolding of `TauCeti.morseStrongInfimum`. -/
theorem morseStrongInfimum_def [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (α : RealBottChernOneOne E M)
    (q : ℕ) :
    morseStrongInfimum hσ hn α q =
      sInf ((fun u ↦ morseIntegralLe hσ hn u q) '' α.repClass) := rfl

private lemma bddBelow_morseIntegral_image [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (α : RealBottChernOneOne E M)
    (q : ℕ) : BddBelow ((fun u ↦ morseIntegral hσ hn u q) '' α.repClass) :=
  ⟨0, by rintro _ ⟨u, ⟨hu, _⟩, rfl⟩; exact morseIntegral_nonneg hσ hn hu.2 q⟩

/-- Every weak Morse infimum is nonnegative. -/
theorem morseWeakInfimum_nonneg [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (α : RealBottChernOneOne E M)
    (q : ℕ) : 0 ≤ morseWeakInfimum hσ hn α q :=
  Real.sInf_nonneg fun _ ⟨_, ⟨hu, _⟩, hr⟩ ↦ hr ▸ morseIntegral_nonneg hσ hn hu.2 q

/-- The weak Morse infimum is bounded above by the weak Morse integral of any representative. -/
theorem morseWeakInfimum_le [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) {α : RealBottChernOneOne E M}
    {u : SmoothTwoForm 𝓘(ℝ, E) M} (hu : u ∈ α.repClass) (q : ℕ) :
    morseWeakInfimum hσ hn α q ≤ morseIntegral hσ hn u q :=
  csInf_le (bddBelow_morseIntegral_image hσ hn α q) ⟨u, hu, rfl⟩

/-- Negation symmetry of the weak Morse infimum: `inf(-α, q) = inf(α, n - q)` for `q ≤ n`. -/
theorem morseWeakInfimum_neg [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (α : RealBottChernOneOne E M)
    {q : ℕ} (hq : q ≤ n) :
    morseWeakInfimum hσ hn (-α) q = morseWeakInfimum hσ hn α (n - q) := by
  rw [morseWeakInfimum, morseWeakInfimum]; congr 1; ext r; constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨-u, α.mem_repClass_neg_iff.mp hu,
      by simpa only [neg_neg] using (morseIntegral_neg hσ hn (-u) hq).symm⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨-v, α.mem_repClass_neg_iff.mpr (by simpa only [neg_neg] using hv),
      morseIntegral_neg hσ hn v hq⟩

/-- Positive scaling homogeneity of the weak Morse infimum. -/
theorem morseWeakInfimum_smul_of_pos [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (α : RealBottChernOneOne E M)
    {c : ℝ} (hc : 0 < c) (q : ℕ) :
    morseWeakInfimum hσ hn (c • α) q = c ^ n * morseWeakInfimum hσ hn α q := by
  set S := (fun u ↦ morseIntegral hσ hn u q) '' α.repClass
  set T := (fun u ↦ morseIntegral hσ hn u q) '' (c • α).repClass
  have hT_eq : T = (fun r ↦ c ^ n * r) '' S := by
    ext y; constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨_, ⟨c⁻¹ • u, (α.mem_repClass_smul_iff hc.ne').mp hu, rfl⟩, ?_⟩
      dsimp only; rw [← morseIntegral_smul_of_pos hσ hn (c⁻¹ • u) hc q, smul_inv_smul₀ hc.ne']
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨c • v,
        (α.mem_repClass_smul_iff hc.ne').mpr (by simpa [inv_smul_smul₀ hc.ne'] using hv),
        morseIntegral_smul_of_pos hσ hn v hc q⟩
  change sInf T = c ^ n * sInf S
  have hc_pos : 0 < c ^ n := pow_pos hc n
  refine le_antisymm ((inv_mul_le_iff₀ hc_pos).mp <| le_csInf (α.repClass_nonempty.image _)
    fun r hr ↦ (inv_mul_le_iff₀ hc_pos).mpr <|
      csInf_le (bddBelow_morseIntegral_image hσ hn (c • α) q) (hT_eq ▸ ⟨r, hr, rfl⟩))
    (le_csInf (hT_eq ▸ (α.repClass_nonempty.image _).image _) <| by
      rw [hT_eq]; rintro _ ⟨r, hr, rfl⟩
      exact mul_le_mul_of_nonneg_left
        (csInf_le (bddBelow_morseIntegral_image hσ hn α q) hr) hc_pos.le)

/-- At `q = 0`, the strong Morse integrals over `α.repClass` are bounded below by `0`. -/
theorem bddBelow_morseIntegralLe_zero [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (α : RealBottChernOneOne E M) :
    BddBelow ((fun u ↦ morseIntegralLe hσ hn u 0) '' α.repClass) :=
  ⟨0, by
    rintro _ ⟨u, ⟨hu, _⟩, rfl⟩; dsimp only
    rw [morseIntegralLe_eq_sum]; simpa using morseIntegral_nonneg hσ hn hu.2 0⟩

private lemma morseIntegralLe_image_eq_add_neg [CompactSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (hn1 : 1 ≤ n) (α : RealBottChernOneOne E M) {q : ℕ} (hq : q < n) :
    (fun u ↦ morseIntegralLe hσ hn u q) '' α.repClass =
      (fun r ↦ (-1 : ℝ) ^ q * α.topIntegral hn hn1 + r) ''
        ((fun v ↦ morseIntegralLe hσ hn v (n - 1 - q)) '' (-α).repClass) := by
  ext y; constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨_, ⟨-u, α.mem_repClass_neg_iff.mpr (by simpa only [neg_neg] using hu), rfl⟩, ?_⟩
    dsimp only
    rw [morseIntegralLe_add_neg hσ hn hu.choose.2 hq, ← α.topIntegral_eq_of_mem_repClass hn hn1 hu]
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    have hv' : -v ∈ α.repClass := α.mem_repClass_neg_iff.mp hv
    refine ⟨-v, hv', ?_⟩; dsimp only
    rw [morseIntegralLe_add_neg hσ hn hv'.choose.2 hq, neg_neg,
      ← α.topIntegral_eq_of_mem_repClass hn hn1 hv']

/-- Boundedness below of strong Morse integrals for `(α, q)` iff for `(-α, n - 1 - q)`. -/
theorem bddBelow_morseIntegralLe_iff_neg [CompactSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (hn1 : 1 ≤ n) (α : RealBottChernOneOne E M) {q : ℕ} (hq : q < n) :
    BddBelow ((fun u ↦ morseIntegralLe hσ hn u q) '' α.repClass) ↔
      BddBelow ((fun v ↦ morseIntegralLe hσ hn v (n - 1 - q)) '' (-α).repClass) := by
  rw [morseIntegralLe_image_eq_add_neg hσ hn hn1 α hq]
  set c := (-1 : ℝ) ^ q * α.topIntegral hn hn1
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m - c, fun r hr ↦ by linarith [hm ⟨r, hr, rfl⟩]⟩,
    fun ⟨m, hm⟩ ↦ ⟨c + m, by rintro _ ⟨r, hr, rfl⟩; linarith [hm hr]⟩⟩

/-- The strong Morse infimum is bounded above by the strong Morse integral of any representative
whenever the class values are bounded below. -/
theorem morseStrongInfimum_le [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) {α : RealBottChernOneOne E M}
    {u : SmoothTwoForm 𝓘(ℝ, E) M} (hu : u ∈ α.repClass) (q : ℕ)
    (hbdd : BddBelow ((fun v ↦ morseIntegralLe hσ hn v q) '' α.repClass)) :
    morseStrongInfimum hσ hn α q ≤ morseIntegralLe hσ hn u q :=
  csInf_le hbdd ⟨u, hu, rfl⟩

/-- **Strong Morse infimum duality**: for `q < n` (`1 ≤ n`) with bounded-below strong Morse
integrals, `inf(α, ≤ q) = (-1)^q * α.topIntegral + inf(-α, ≤ n - 1 - q)`. -/
theorem morseStrongInfimum_eq_add_neg [CompactSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (hn1 : 1 ≤ n) (α : RealBottChernOneOne E M) {q : ℕ} (hq : q < n)
    (hbdd : BddBelow ((fun u ↦ morseIntegralLe hσ hn u q) '' α.repClass)) :
    morseStrongInfimum hσ hn α q =
      (-1 : ℝ) ^ q * α.topIntegral hn hn1 + morseStrongInfimum hσ hn (-α) (n - 1 - q) := by
  set c := (-1 : ℝ) ^ q * α.topIntegral hn hn1
  have hbdd₂ := (bddBelow_morseIntegralLe_iff_neg hσ hn hn1 α hq).mp hbdd
  have himg := morseIntegralLe_image_eq_add_neg hσ hn hn1 α hq
  change sInf _ = c + sInf _
  refine le_antisymm ((sub_le_iff_le_add').mp <| le_csInf ((-α).repClass_nonempty.image _)
    fun r hr ↦ (sub_le_iff_le_add').mpr <| csInf_le hbdd (himg ▸ ⟨r, hr, rfl⟩))
    (le_csInf (α.repClass_nonempty.image _) <| by
      rw [himg]; rintro _ ⟨r, hr, rfl⟩; dsimp only; linarith [csInf_le hbdd₂ hr])

/-- Unconditional strong-to-weak duality at `q = n - 1` (`1 ≤ n`). -/
theorem morseStrongInfimum_sub_one_eq_add_weak_neg [CompactSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (hn1 : 1 ≤ n) (α : RealBottChernOneOne E M) :
    morseStrongInfimum hσ hn α (n - 1) =
      (-1 : ℝ) ^ (n - 1) * α.topIntegral hn hn1 + morseWeakInfimum hσ hn (-α) 0 := by
  have hlt : n - 1 < n := by omega
  have hzero : n - 1 - (n - 1) = 0 := Nat.sub_self _
  have hbdd := (bddBelow_morseIntegralLe_iff_neg hσ hn hn1 α hlt).mpr
    (hzero ▸ bddBelow_morseIntegralLe_zero hσ hn (-α))
  rw [morseStrongInfimum_eq_add_neg hσ hn hn1 α hlt hbdd, hzero]; congr 1
  rw [morseStrongInfimum, morseWeakInfimum]; congr 1; ext r; simp only [Set.mem_image]
  exact exists_congr fun u ↦ and_congr_right fun _ ↦ by rw [morseIntegralLe_eq_sum]; simp

end RealBottChern

/-! ### `[Nontrivial]` index-set witnesses on `ℂ` -/

/-- **Positive `0`-index witness on `ℂ`**: `0 ∈ morseIndexSet ℂ complexPlaneKahlerForm 0`. -/
theorem zero_mem_morseIndexSet_complexPlaneKahlerForm :
    (0 : ℂ) ∈ morseIndexSet ℂ complexPlaneKahlerForm 0 := by
  rw [morseIndexSet_zero_of_tames isKahler_complexPlaneKahlerForm.tames]; trivial

/-- **Negative `1`-index witness on `ℂ`**: `0 ∉ morseIndexSet ℂ complexPlaneKahlerForm 1`. -/
theorem zero_notMem_morseIndexSet_one_complexPlaneKahlerForm :
    (0 : ℂ) ∉ morseIndexSet ℂ complexPlaneKahlerForm 1 := by
  rw [morseIndexSet_eq_empty_of_tames isKahler_complexPlaneKahlerForm.tames le_rfl]
  exact Set.notMem_empty _

/-- **Positive `1`-index witness on `ℂ`**: `0 ∈ morseIndexSet ℂ (-complexPlaneKahlerForm) 1`. -/
theorem zero_mem_morseIndexSet_neg_complexPlaneKahlerForm :
    (0 : ℂ) ∈ morseIndexSet ℂ (-complexPlaneKahlerForm) 1 := by
  rw [morseIndexSet_neg complexPlaneKahlerForm (by simp : 1 ≤ Module.finrank ℂ ℂ)]
  simpa using zero_mem_morseIndexSet_complexPlaneKahlerForm

/-- **Negative `0`-index witness on `ℂ`**: `0 ∉ morseIndexSet ℂ (-complexPlaneKahlerForm) 0`. -/
theorem zero_notMem_morseIndexSet_zero_neg_complexPlaneKahlerForm :
    (0 : ℂ) ∉ morseIndexSet ℂ (-complexPlaneKahlerForm) 0 :=
  fun h0 ↦ Set.disjoint_left.mp
    (pairwiseDisjoint_morseIndexSet (-complexPlaneKahlerForm) (by decide : 0 ≠ 1))
    h0 zero_mem_morseIndexSet_neg_complexPlaneKahlerForm

end TauCeti
end
