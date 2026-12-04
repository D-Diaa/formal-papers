module

public import PaperLib.Analysis.MicrolocalRadialPropagation.SemiclassicalHomSymbol

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Semiclassical Principal Symbols and Local Ellipticity Lower Bounds

This module constructs the global smooth semiclassical principal symbol `principalSymbol` on the
compactified $\mathrm{b}$-cotangent bundle `AdaptedAtlas.Phase`, proves its six algebraic laws,
and establishes the uniform chart-local full-symbol ellipticity lower bound on compact subsets of
`AdaptedAtlas.box`.

## Main declarations

- `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.principalSymbol`: smooth semiclassical principal
  symbol on `A.Phase`, with algebraic laws `principalSymbol_id`, `principalSymbol_mulOnVanishing`,
  `principalSymbol_add`, `principalSymbol_smul`, `principalSymbol_comp`, and
  `principalSymbol_formalAdjoint`.
- `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.localFullSymbol`: chart-local full polynomial
  symbol, order integrality (`elliptic_order_eq_floor_at`, `elliptic_order_eq_floor`), and uniform
  elliptic lower bounds (`exists_localFullSymbol_elliptic_bound_on`,
  `exists_localFullSymbol_elliptic_bound`) on compact subsets of `A.box i`.
-/

@[expose] public section

open Set Topology Filter Matrix
open scoped Manifold ContDiff RealInnerProductSpace

namespace Microlocal

namespace SemiclassicalAnalysis

universe u

local notation "𝓡c" => modelWithCornersEuclideanQuadrant

/-! ### Section 1: Global Semiclassical Principal Symbol and Algebraic Laws -/

namespace AdaptedAtlas

section PrincipalSymbol

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯} (A : AdaptedAtlas ρ)

/-- Global smooth semiclassical principal symbol $\sigma_{\mathrm{b}, h, m}(F) \in
C^\infty({}^{\mathrm{b}}\overline{T}^* X; \mathbb{C})$ of an operator family
$F \in \Psi_{\mathrm{b}, h}^m(X)$. -/
noncomputable def principalSymbol [T2Space X] (m : ℝ)
    (F : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)) :
    C^∞⟮𝓡c (2 * n + 2), A.Phase; 𝓘(ℝ, ℂ), ℂ⟯ :=
  if m < 0 then 0
  else ∑ k ∈ Finset.range (⌊m⌋₊ + 1),
    ContMDiffMap.ofReal (A.radialWeight (m - (k : ℝ))) *
      A.homSymbol k (psiBhCoeff ρ m F k)

/-- The semiclassical principal symbol `A.principalSymbol m F` vanishes identically whenever
`m < 0`. -/
@[simp] lemma principalSymbol_of_neg [T2Space X] {m : ℝ} (hm : m < 0)
    (F : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)) :
    A.principalSymbol m F = 0 := by
  unfold principalSymbol
  simp [hm]

/-- Explicit finite-sum expansion of `A.principalSymbol m F` in terms of `A.radialWeight` and
`A.homSymbol` for nonnegative order `0 ≤ m`. -/
lemma principalSymbol_of_nonneg [T2Space X] {m : ℝ} (hm : 0 ≤ m)
    (F : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)) :
    A.principalSymbol m F =
      ∑ k ∈ Finset.range (⌊m⌋₊ + 1),
        ContMDiffMap.ofReal (A.radialWeight (m - (k : ℝ))) *
          A.homSymbol k (psiBhCoeff ρ m F k) := by
  unfold principalSymbol
  simp [not_lt.mpr hm]

/-- Pointwise evaluation of `A.principalSymbol m F` at `q : A.Phase` for nonnegative order
`0 ≤ m`. -/
lemma principalSymbol_apply_of_nonneg [T2Space X] {m : ℝ} (hm : 0 ≤ m)
    (F : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ))
    (q : A.Phase) :
    A.principalSymbol m F q =
      ∑ k ∈ Finset.range (⌊m⌋₊ + 1),
        (A.radialWeight (m - (k : ℝ)) q : ℂ) *
          A.homSymbol k (psiBhCoeff ρ m F k) q := by
  rw [A.principalSymbol_of_nonneg hm]
  simp [ContMDiffMap.coe_sum, Finset.sum_apply, ContMDiffMap.coe_mul, ContMDiffMap.ofReal_apply]

/-- The order-$0$ semiclassical principal symbol of the identity operator family is identically
$1$ on `A.Phase`. -/
lemma principalSymbol_id [T2Space X] [CompactSpace X] [SecondCountableTopology X]
    (hρ : IsSmoothBoundaryDefFun ρ) (q : A.Phase) :
    A.principalSymbol 0 (fun _ : ℝ ↦ LinearMap.id) q = 1 := by
  rw [A.principalSymbol_apply_of_nonneg le_rfl]
  simp [psiBhCoeff_id, A.homSymbol_id hρ]

/-- The order-$0$ semiclassical principal symbol of multiplication by a smooth function
$f \in C^\infty(X; \mathbb{C})$ on $\dot{C}^\infty(X; \mathbb{C})$ equals the pullback
$f \circ \mathrm{baseProj}$ on `A.Phase`. -/
lemma principalSymbol_mulOnVanishing [T2Space X] [CompactSpace X] [SecondCountableTopology X]
    (hρ : IsSmoothBoundaryDefFun ρ)
    (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) (q : A.Phase) :
    A.principalSymbol 0 (fun _ : ℝ ↦ mulOnVanishing ρ f) q = f (A.baseProj q) := by
  rw [A.principalSymbol_apply_of_nonneg le_rfl]
  simp [psiBhCoeff_mulOnVanishing, A.homSymbol_mulOnVanishing hρ]

/-- Pointwise additivity of `A.principalSymbol m` on $\Psi_{\mathrm{b}, h}^m(X)$. -/
lemma principalSymbol_add [T2Space X] [CompactSpace X] [SecondCountableTopology X]
    (hρ : IsSmoothBoundaryDefFun ρ) {m : ℝ}
    {F G : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)}
    (hF : F ∈ psiBhOp ρ m) (hG : G ∈ psiBhOp ρ m) (q : A.Phase) :
    A.principalSymbol m (F + G) q =
      A.principalSymbol m F q + A.principalSymbol m G q := by
  by_cases hm : m < 0
  · simp [A.principalSymbol_of_neg hm]
  have hm0 : 0 ≤ m := not_lt.mp hm
  rw [A.principalSymbol_apply_of_nonneg hm0, A.principalSymbol_apply_of_nonneg hm0,
    A.principalSymbol_apply_of_nonneg hm0, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [psiBhCoeff_add ρ hF hG k,
    A.homSymbol_add hρ (psiBhCoeff_mem ρ F k) (psiBhCoeff_mem ρ G k),
    ContMDiffMap.coe_add, Pi.add_apply, mul_add]

/-- Pointwise $\mathbb{C}$-homogeneity of `A.principalSymbol m` on $\Psi_{\mathrm{b}, h}^m(X)$. -/
lemma principalSymbol_smul [T2Space X] [CompactSpace X] [SecondCountableTopology X]
    (hρ : IsSmoothBoundaryDefFun ρ) {m : ℝ} (c : ℂ)
    {F : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)}
    (hF : F ∈ psiBhOp ρ m) (q : A.Phase) :
    A.principalSymbol m (c • F) q = c * A.principalSymbol m F q := by
  by_cases hm : m < 0
  · simp [A.principalSymbol_of_neg hm]
  have hm0 : 0 ≤ m := not_lt.mp hm
  rw [A.principalSymbol_apply_of_nonneg hm0, A.principalSymbol_apply_of_nonneg hm0,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [psiBhCoeff_smul ρ c hF k, A.homSymbol_smul hρ c (psiBhCoeff_mem ρ F k),
    ContMDiffMap.complex_smul_apply]
  ring

omit [IsManifold (𝓡∂ (n + 1)) ∞ X] in
private lemma psiBhCoeff_eq_zero_of_eq_zero_on_Ioi {m : ℝ} (hm : 0 ≤ m)
    {H : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)}
    (hH : ∀ h ∈ Set.Ioo (0 : ℝ) 1, H h = 0) (k : ℕ) :
    psiBhCoeff ρ m H k = 0 := by
  by_cases hk : k ≤ ⌊m⌋₊
  · exact psiBhCoeff_eq_of_eq ρ hm (fun _ ↦ 0) (fun _ _ ↦ Submodule.zero_mem _)
      (fun h hh ↦ by simp [hH h hh]) k hk
  · exact psiBhCoeff_eq_zero_of_gt ρ H (Nat.lt_of_not_ge hk)

/-- Multiplicativity of `A.principalSymbol` under composition of semiclassical operator families
$F \in \Psi_{\mathrm{b}, h}^{m_1}(X)$ and $G \in \Psi_{\mathrm{b}, h}^{m_2}(X)$. -/
lemma principalSymbol_comp [T2Space X] [CompactSpace X] [SecondCountableTopology X]
    (hρ : IsSmoothBoundaryDefFun ρ) {m₁ m₂ : ℝ}
    {F G : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)}
    (hF : F ∈ psiBhOp ρ m₁) (hG : G ∈ psiBhOp ρ m₂) (q : A.Phase) :
    A.principalSymbol (m₁ + m₂) (fun h ↦ (F h).comp (G h)) q =
      A.principalSymbol m₁ F q * A.principalSymbol m₂ G q := by
  by_cases hm₁ : m₁ < 0
  · rw [A.principalSymbol_of_neg hm₁, ContMDiffMap.coe_zero, Pi.zero_apply, zero_mul]
    by_cases hsum : m₁ + m₂ < 0
    · simp [A.principalSymbol_of_neg hsum]
    · have hsum0 : 0 ≤ m₁ + m₂ := not_lt.mp hsum
      rw [A.principalSymbol_apply_of_nonneg hsum0]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hzero : psiBhCoeff ρ (m₁ + m₂) (fun h ↦ (F h).comp (G h)) k = 0 :=
        psiBhCoeff_eq_zero_of_eq_zero_on_Ioi hsum0 (fun h hh ↦ by
          rw [(mem_psiBhOp_of_neg ρ hm₁).mp hF h hh, LinearMap.zero_comp]) k
      rw [hzero, A.homSymbol_zero hρ, ContMDiffMap.coe_zero, Pi.zero_apply, mul_zero]
  by_cases hm₂ : m₂ < 0
  · rw [A.principalSymbol_of_neg hm₂, ContMDiffMap.coe_zero, Pi.zero_apply, mul_zero]
    by_cases hsum : m₁ + m₂ < 0
    · simp [A.principalSymbol_of_neg hsum]
    · have hsum0 : 0 ≤ m₁ + m₂ := not_lt.mp hsum
      rw [A.principalSymbol_apply_of_nonneg hsum0]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hzero : psiBhCoeff ρ (m₁ + m₂) (fun h ↦ (F h).comp (G h)) k = 0 :=
        psiBhCoeff_eq_zero_of_eq_zero_on_Ioi hsum0 (fun h hh ↦ by
          rw [(mem_psiBhOp_of_neg ρ hm₂).mp hG h hh, LinearMap.comp_zero]) k
      rw [hzero, A.homSymbol_zero hρ, ContMDiffMap.coe_zero, Pi.zero_apply, mul_zero]
  have hm₁0 : 0 ≤ m₁ := not_lt.mp hm₁
  have hm₂0 : 0 ≤ m₂ := not_lt.mp hm₂
  have hsum0 : 0 ≤ m₁ + m₂ := add_nonneg hm₁0 hm₂0
  rw [A.principalSymbol_apply_of_nonneg hsum0, A.principalSymbol_apply_of_nonneg hm₁0,
    A.principalSymbol_apply_of_nonneg hm₂0]
  let S₁ : Finset ℕ := Finset.range (⌊m₁⌋₊ + 1)
  let S₂ : Finset ℕ := Finset.range (⌊m₂⌋₊ + 1)
  let term : ℕ × ℕ → ℂ := fun p ↦
    ((A.radialWeight (m₁ - (p.1 : ℝ)) q : ℂ) * A.homSymbol p.1 (psiBhCoeff ρ m₁ F p.1) q) *
    ((A.radialWeight (m₂ - (p.2 : ℝ)) q : ℂ) * A.homSymbol p.2 (psiBhCoeff ρ m₂ G p.2) q)
  have hmaps : ∀ p ∈ S₁ ×ˢ S₂, p.1 + p.2 ∈ Finset.range (⌊m₁ + m₂⌋₊ + 1) := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have h1 : (p.1 : ℝ) ≤ m₁ :=
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp1))).trans (Nat.floor_le hm₁0)
    have h2 : (p.2 : ℝ) ≤ m₂ :=
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp2))).trans (Nat.floor_le hm₂0)
    exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor (by push_cast; linarith)))
  have hfiber : ∀ k ∈ Finset.range (⌊m₁ + m₂⌋₊ + 1),
      (A.radialWeight (m₁ + m₂ - (k : ℝ)) q : ℂ) *
        A.homSymbol k (psiBhCoeff ρ (m₁ + m₂) (fun h ↦ (F h).comp (G h)) k) q =
      ∑ p ∈ (S₁ ×ˢ S₂).filter (fun p ↦ p.1 + p.2 = k), term p := by
    intro k hk
    have hkle : k ≤ ⌊m₁ + m₂⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [psiBhCoeff_comp ρ hm₁0 hm₂0 hF hG hkle,
      A.homSymbol_sum hρ (Finset.antidiagonal k)
        (fun p ↦ (psiBhCoeff ρ m₁ F p.1).comp (psiBhCoeff ρ m₂ G p.2))
        (fun p hp ↦ by
          rw [← Finset.mem_antidiagonal.mp hp]
          exact comp_mem_bDiffOpSubmodule ρ
            (psiBhCoeff_mem ρ F p.1) (psiBhCoeff_mem ρ G p.2)),
      ContMDiffMap.coe_sum, Finset.sum_apply, Finset.mul_sum]
    have hsub : (S₁ ×ˢ S₂).filter (fun p ↦ p.1 + p.2 = k) ⊆ Finset.antidiagonal k := by
      intro p hp
      exact Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hp).2
    refine (Finset.sum_subset hsub ?_).symm.trans ?_
    · intro p hp hnot
      have hadd : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
      have hnotprod : p ∉ S₁ ×ˢ S₂ := fun hmem ↦
        hnot (Finset.mem_filter.mpr ⟨hmem, hadd⟩)
      have hzero : (psiBhCoeff ρ m₁ F p.1).comp (psiBhCoeff ρ m₂ G p.2) = 0 := by
        by_cases h1 : p.1 ∈ S₁
        · have h2 : p.2 ∉ S₂ := fun h2 ↦ hnotprod (Finset.mem_product.mpr ⟨h1, h2⟩)
          have hgt : ⌊m₂⌋₊ < p.2 := by
            have := Finset.mem_range.not.mp h2
            omega
          rw [psiBhCoeff_eq_zero_of_gt ρ G hgt, LinearMap.comp_zero]
        · have hgt : ⌊m₁⌋₊ < p.1 := by
            have := Finset.mem_range.not.mp h1
            omega
          rw [psiBhCoeff_eq_zero_of_gt ρ F hgt, LinearMap.zero_comp]
      rw [hzero, A.homSymbol_zero hρ, ContMDiffMap.coe_zero, Pi.zero_apply, mul_zero]
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      rcases Finset.mem_filter.mp hp with ⟨hprod, hadd⟩
      rcases Finset.mem_product.mp hprod with ⟨hp1, hp2⟩
      have hs₁ : 0 ≤ m₁ - (p.1 : ℝ) := by
        have := (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp1))).trans
          (Nat.floor_le hm₁0)
        linarith
      have hs₂ : 0 ≤ m₂ - (p.2 : ℝ) := by
        have := (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp2))).trans
          (Nat.floor_le hm₂0)
        linarith
      have hrad : A.radialWeight (m₁ + m₂ - (k : ℝ)) q =
          A.radialWeight (m₁ - (p.1 : ℝ)) q * A.radialWeight (m₂ - (p.2 : ℝ)) q := by
        have heq : m₁ + m₂ - (k : ℝ) = (m₁ - (p.1 : ℝ)) + (m₂ - (p.2 : ℝ)) := by
          rw [← hadd]; push_cast; ring
        rw [heq, A.radialWeight_add hs₁ hs₂]
      have hhom : A.homSymbol k ((psiBhCoeff ρ m₁ F p.1).comp (psiBhCoeff ρ m₂ G p.2)) q =
          A.homSymbol p.1 (psiBhCoeff ρ m₁ F p.1) q *
            A.homSymbol p.2 (psiBhCoeff ρ m₂ G p.2) q := by
        subst hadd
        rw [A.homSymbol_comp hρ (psiBhCoeff_mem ρ F p.1) (psiBhCoeff_mem ρ G p.2),
          ContMDiffMap.coe_mul, Pi.mul_apply]
      rw [hrad, hhom, Complex.ofReal_mul]
      dsimp only [term]
      ring
  calc ∑ k ∈ Finset.range (⌊m₁ + m₂⌋₊ + 1),
        (A.radialWeight (m₁ + m₂ - (k : ℝ)) q : ℂ) *
          A.homSymbol k (psiBhCoeff ρ (m₁ + m₂) (fun h ↦ (F h).comp (G h)) k) q
      = ∑ k ∈ Finset.range (⌊m₁ + m₂⌋₊ + 1),
          ∑ p ∈ (S₁ ×ˢ S₂).filter (fun p ↦ p.1 + p.2 = k), term p :=
        Finset.sum_congr rfl hfiber
    _ = ∑ p ∈ S₁ ×ˢ S₂, term p :=
        Finset.sum_fiberwise_of_maps_to hmaps term
    _ = (∑ k₁ ∈ S₁, (A.radialWeight (m₁ - (k₁ : ℝ)) q : ℂ) *
            A.homSymbol k₁ (psiBhCoeff ρ m₁ F k₁) q) *
        (∑ k₂ ∈ S₂, (A.radialWeight (m₂ - (k₂ : ℝ)) q : ℂ) *
            A.homSymbol k₂ (psiBhCoeff ρ m₂ G k₂) q) := by
        rw [Finset.sum_product, Finset.sum_mul_sum]

/-- Compatibility of `A.principalSymbol m` with the formal adjoint `A.formalAdjoint`: the
principal symbol of `A.formalAdjoint F` is the pointwise complex conjugate of the principal
symbol of `F`. -/
lemma principalSymbol_formalAdjoint [T2Space X] [CompactSpace X] [SecondCountableTopology X]
    (hρ : IsSmoothBoundaryDefFun ρ) {m : ℝ}
    {F : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)}
    (hF : F ∈ psiBhOp ρ m) (q : A.Phase) :
    A.principalSymbol m (A.formalAdjoint F) q =
      starRingEnd ℂ (A.principalSymbol m F q) := by
  by_cases hm : m < 0
  · simp [A.principalSymbol_of_neg hm]
  have hm0 : 0 ≤ m := not_lt.mp hm
  rw [A.principalSymbol_apply_of_nonneg hm0, A.principalSymbol_apply_of_nonneg hm0, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [A.psiBhCoeff_formalAdjoint hF k,
    A.homSymbol_opFormalAdjoint hρ (psiBhCoeff_mem ρ F k),
    A.conjPhase_apply, map_mul, Complex.conj_ofReal]

end PrincipalSymbol

/-! ### Section 2: Local Full Symbol and Ellipticity Lower Bound -/

section LocalFullSymbol

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯} (A : AdaptedAtlas ρ)

/-- Local full semiclassical polynomial symbol of $F \in \Psi_{\mathrm{b}, h}^m(X)$ on chart `i`:
$\sum_{k = 0}^{\lfloor m \rfloor} \sigma_k(F_k)(z, \eta)$. -/
noncomputable def localFullSymbol (i : Fin A.card) (m : ℝ)
    (F : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ))
    (z η : EuclideanSpace ℝ (Fin (n + 1))) : ℂ :=
  if m < 0 then 0
  else ∑ k ∈ Finset.range (⌊m⌋₊ + 1),
    A.localHomPoly k (psiBhCoeff ρ m F k) i z η

/-- Explicit finite-sum formula for `A.localFullSymbol i m F z η` when `0 ≤ m`. -/
lemma localFullSymbol_of_nonneg (i : Fin A.card) {m : ℝ} (hm : 0 ≤ m)
    (F : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ))
    (z η : EuclideanSpace ℝ (Fin (n + 1))) :
    A.localFullSymbol i m F z η =
      ∑ k ∈ Finset.range (⌊m⌋₊ + 1),
        A.localHomPoly k (psiBhCoeff ρ m F k) i z η := by
  unfold localFullSymbol
  simp [not_lt.mpr hm]

/-- Smoothness (`ContDiffOn ℝ ∞`) of `A.localFullSymbol i m F` on `A.box i ×ˢ Set.univ`. -/
lemma localFullSymbol_contDiffOn [CompactSpace X] [SecondCountableTopology X]
    (hρ : IsSmoothBoundaryDefFun ρ) (i : Fin A.card) (m : ℝ)
    (F : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)) :
    ContDiffOn ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
        A.localFullSymbol i m F p.1 p.2)
      (A.box i ×ˢ Set.univ) := by
  by_cases hm : m < 0
  · refine (contDiffOn_const (c := (0 : ℂ))).congr fun p _ ↦ ?_
    unfold localFullSymbol; simp [hm]
  · have hm0 : 0 ≤ m := not_lt.mp hm
    refine (ContDiffOn.sum (s := Finset.range (⌊m⌋₊ + 1)) fun k _ ↦
      A.localHomPoly_contDiffOn hρ (psiBhCoeff_mem ρ (m := m) F k) i).congr fun p _ ↦ ?_
    rw [A.localFullSymbol_of_nonneg i hm0]

/-- Relation between `principalSymbol m F q` and `localFullSymbol i m F` at any finite-momentum
point `‖q.fiber‖ < 1`: $\sigma_{\mathrm{b}, h, m}(F)(q) = \mu(q)^m \cdot
a_{i, m}(F)(z, \mu(q)^{-1} \eta_i(q))$ where $\mu(q) = \mathrm{radialWeight}\ 1\ q$. -/
lemma principalSymbol_eq_radialWeight_mul_localFullSymbol [CompactSpace X]
    [SecondCountableTopology X] (hρ : IsSmoothBoundaryDefFun ρ) {m : ℝ} (hm : 0 ≤ m)
    (F : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ))
    {i : Fin A.card} {q : A.Phase} (hq : q.base ∈ A.chartOpen i) (hnorm : ‖q.fiber‖ < 1) :
    A.principalSymbol m F q =
      (A.radialWeight m q : ℂ) *
        A.localFullSymbol i m F (A.extChart i q.base)
          ((A.radialWeight 1 q)⁻¹ • A.bCotCoord i q) := by
  have hμ_pos : 0 < A.radialWeight 1 q := A.radialWeight_pos_of_norm_lt_one 1 hnorm
  rw [A.principalSymbol_apply_of_nonneg hm, A.localFullSymbol_of_nonneg i hm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : (k : ℝ) ≤ m :=
    (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).trans (Nat.floor_le hm)
  rw [A.localHomPoly_apply_phase_scaled hρ (psiBhCoeff_mem ρ F k) hq hμ_pos, ← mul_assoc]
  congr 1
  have hpow : (A.radialWeight m q : ℂ) * (((A.radialWeight 1 q)⁻¹ : ℝ) : ℂ) ^ k =
      (A.radialWeight (m - (k : ℝ)) q : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 1
    have h1 : A.radialWeight 1 q = Real.exp (-(1 : ℝ) / (1 - ‖q.fiber‖ ^ 2)) :=
      A.radialWeight_eq_exp zero_lt_one hnorm
    have hpow_exp : ((A.radialWeight 1 q)⁻¹) ^ k =
        Real.exp ((k : ℝ) / (1 - ‖q.fiber‖ ^ 2)) := by
      rw [h1, ← Real.exp_neg, ← Real.exp_nat_mul]
      congr 1; ring
    have hrm : A.radialWeight m q = Real.exp (-m / (1 - ‖q.fiber‖ ^ 2)) := by
      by_cases hm_pos : 0 < m
      · exact A.radialWeight_eq_exp hm_pos hnorm
      · have hm0 : m = 0 := le_antisymm (not_lt.mp hm_pos) hm
        subst hm0; simp
    have hrmk : A.radialWeight (m - (k : ℝ)) q =
        Real.exp (-(m - (k : ℝ)) / (1 - ‖q.fiber‖ ^ 2)) := by
      by_cases hmk : 0 < m - (k : ℝ)
      · exact A.radialWeight_eq_exp hmk hnorm
      · have hmk0 : m - (k : ℝ) = 0 := le_antisymm (not_lt.mp hmk) (sub_nonneg.mpr hkle)
        rw [hmk0]; simp
    rw [hrm, hpow_exp, hrmk, ← Real.exp_add]
    congr 1; ring
  exact hpow.symm

omit [T2Space X] in
/-- For every `z ∈ A.box i` and every `η`, there exists a finite-momentum point `q : A.Phase`
over `(A.extChart i).symm z` whose rescaled $\mathrm{b}$-cotangent coordinates equal `η`. -/
private lemma exists_phase_of_local_coord {i : Fin A.card}
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ A.box i)
    (η : EuclideanSpace ℝ (Fin (n + 1))) :
    ∃ q : A.Phase, q.base = (A.extChart i).symm z ∧ ‖q.fiber‖ < 1 ∧
      (A.radialWeight 1 q)⁻¹ • A.bCotCoord i q = η := by
  let x : X := (A.extChart i).symm z
  have hx : x ∈ A.chartOpen i := A.mem_chartOpen_symm hz
  let v : EuclideanSpace ℝ (Fin (n + 1)) :=
    WithLp.toLp 2 (A.cotFrameMat i x *ᵥ (η : Fin (n + 1) → ℝ))
  by_cases hv : v = 0
  · let q : A.Phase := A.mkOrtho i x hx 0 (by simp)
    refine ⟨q, by simp [q, x], by simp [q], ?_⟩
    have hη0 : η = 0 := by
      have hdet : IsUnit (A.cotFrameMat i x).det :=
        isUnit_iff_ne_zero.mpr (A.cotFrameMat_det_ne_zero hx)
      have hv0 : A.cotFrameMat i x *ᵥ (η : Fin (n + 1) → ℝ) = 0 := by
        ext a
        have := congrArg (fun w : EuclideanSpace ℝ (Fin (n + 1)) ↦ w a) hv
        exact this
      ext a
      have hmul := congrArg (fun w ↦ ((A.cotFrameMat i x)⁻¹ *ᵥ w) a) hv0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hmul
      exact hmul
    simp [q, hη0]
  · let R : ℝ := ‖v‖
    have hR : 0 < R := norm_pos_iff.mpr hv
    let φ : ℝ → ℝ := fun r ↦ r * Real.exp ((1 - r ^ 2)⁻¹)
    let t₀ : ℝ := max (1 / 2) (1 - (4 * (1 + R))⁻¹)
    have ht₀_ge : (1 : ℝ) / 2 ≤ t₀ := le_max_left _ _
    have ht₀_lt : t₀ < 1 := by
      refine max_lt (by norm_num) ?_
      have hpos : 0 < (4 * (1 + R))⁻¹ := by positivity
      linarith
    have ht₀_nonneg : 0 ≤ t₀ := by linarith
    have hφ_cont : ContinuousOn φ (Set.Icc 0 t₀) := by
      refine continuousOn_id.mul (Real.continuous_exp.comp_continuousOn ?_)
      refine ContinuousOn.inv₀ (continuousOn_const.sub (continuousOn_id.pow 2)) ?_
      intro r hr
      have hr1 : r < 1 := lt_of_le_of_lt hr.2 ht₀_lt
      have hr0 : 0 ≤ r := hr.1
      nlinarith
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hφt₀ : R ≤ φ t₀ := by
      have h1mt : 1 - t₀ ≤ (4 * (1 + R))⁻¹ := by
        have := le_max_right ((1 : ℝ) / 2) (1 - (4 * (1 + R))⁻¹)
        linarith
      have h1pt : 1 + t₀ ≤ 2 := by linarith
      have h1mt_pos : 0 < 1 - t₀ := by linarith
      have hden_pos : 0 < 1 - t₀ ^ 2 := by nlinarith
      have hden_le : 1 - t₀ ^ 2 ≤ (2 * (1 + R))⁻¹ := by
        have hfac : 1 - t₀ ^ 2 = (1 - t₀) * (1 + t₀) := by ring
        rw [hfac]
        calc (1 - t₀) * (1 + t₀) ≤ (4 * (1 + R))⁻¹ * 2 :=
              mul_le_mul h1mt h1pt (by linarith) (by positivity)
          _ = (2 * (1 + R))⁻¹ := by field_simp; ring
      have hinv_ge : 2 * (1 + R) ≤ (1 - t₀ ^ 2)⁻¹ := by
        rw [← inv_inv (2 * (1 + R))]
        exact inv_anti₀ hden_pos hden_le
      have hexp_ge : 2 * R ≤ Real.exp ((1 - t₀ ^ 2)⁻¹) := by
        have := Real.add_one_le_exp ((1 - t₀ ^ 2)⁻¹)
        linarith
      dsimp only [φ]
      nlinarith
    have hmem : R ∈ Set.Icc (φ 0) (φ t₀) := ⟨by rw [hφ0]; exact hR.le, hφt₀⟩
    obtain ⟨r, hrIcc, hφr⟩ := intermediate_value_Icc ht₀_nonneg hφ_cont hmem
    have hr_lt : r < 1 := lt_of_le_of_lt hrIcc.2 ht₀_lt
    have hr_pos : 0 < r := by
      rcases eq_or_lt_of_le hrIcc.1 with h0 | hpos
      · rw [← h0, hφ0] at hφr
        linarith
      · exact hpos
    let ξ : EuclideanSpace ℝ (Fin (n + 1)) := (r / R) • v
    have hξ_norm : ‖ξ‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr_pos.le hR.le)]
      exact div_mul_cancel₀ r hR.ne'
    let q : A.Phase := A.mkOrtho i x hx ξ (by rw [hξ_norm]; exact hr_lt.le)
    have hq_norm : ‖q.fiber‖ = r := by
      simp only [q, mkOrtho_fiber, A.norm_orthoFrame hx, hξ_norm]
    refine ⟨q, by simp [q, x], by rw [hq_norm]; exact hr_lt, ?_⟩
    have hμ_inv : (A.radialWeight 1 q)⁻¹ = R / r := by
      rw [A.radialWeight_eq_exp zero_lt_one (by rw [hq_norm]; exact hr_lt), hq_norm,
        ← Real.exp_neg]
      have hneg : -(-(1 : ℝ) / (1 - r ^ 2)) = (1 - r ^ 2)⁻¹ := by ring
      rw [hneg, eq_div_iff hr_pos.ne', mul_comm]
      exact hφr
    rw [hμ_inv]
    simp only [q, bCotCoord_mkOrtho, ξ]
    have hdet : IsUnit (A.cotFrameMat i x).det :=
      isUnit_iff_ne_zero.mpr (A.cotFrameMat_det_ne_zero hx)
    ext a
    change (R / r) * ((A.cotFrameMat i x)⁻¹ *ᵥ ((r / R) • (A.cotFrameMat i x *ᵥ
      (η : Fin (n + 1) → ℝ)))) a = η a
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec, ← mul_assoc]
    have hcancel : (R / r) * (r / R) = 1 := by field_simp [hR.ne', hr_pos.ne']
    rw [hcancel, one_mul]

/-- Any operator of order `m` that is semiclassically elliptic along the fiber over a point
`x₀ : X` has nonnegative integer order `m = (⌊m⌋₊ : ℝ)`. -/
lemma elliptic_order_eq_floor_at (x₀ : X) {m : ℝ}
    {G : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)}
    (hEll : ∀ q : A.Phase, A.baseProj q = x₀ → A.principalSymbol m G q ≠ 0) :
    0 ≤ m ∧ m = (⌊m⌋₊ : ℝ) := by
  obtain ⟨i₀, hx₀⟩ := A.exists_mem_chartOpen x₀
  have hm0 : 0 ≤ m := by
    by_contra hm
    have hlt : m < 0 := lt_of_not_ge hm
    let q₀ : A.Phase := A.mkOrtho i₀ x₀ hx₀ 0 (by simp)
    have h0 := hEll q₀ (by rw [A.baseProj_apply]; exact A.mkOrtho_base i₀ x₀ hx₀ 0 _)
    rw [A.principalSymbol_of_neg hlt] at h0
    exact h0 rfl
  refine ⟨hm0, ?_⟩
  by_contra hne
  have hlt : (⌊m⌋₊ : ℝ) < m := lt_of_le_of_ne (Nat.floor_le hm0) (Ne.symm hne)
  let e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let q₁ : A.Phase := A.mkOrtho i₀ x₀ hx₀ e₀ (by rw [he₀])
  have hq₁_norm : ‖q₁.fiber‖ = 1 := by
    simp only [q₁, mkOrtho_fiber, A.norm_orthoFrame hx₀, he₀]
  have hzero : A.principalSymbol m G q₁ = 0 := by
    rw [A.principalSymbol_apply_of_nonneg hm0]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_lt : (k : ℝ) < m :=
      lt_of_le_of_lt (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) hlt
    rw [A.radialWeight_eq_zero_of_norm_eq_one (sub_pos.mpr hk_lt) hq₁_norm,
      Complex.ofReal_zero, zero_mul]
  exact hEll q₁ (by rw [A.baseProj_apply]; exact A.mkOrtho_base i₀ x₀ hx₀ e₀ _) hzero

/-- Any globally semiclassically elliptic operator of order `m` on a nonempty manifold has
nonnegative integer order `m = (⌊m⌋₊ : ℝ)`. -/
lemma elliptic_order_eq_floor [Nonempty X] {m : ℝ}
    {G : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)}
    (hEll : ∀ q : A.Phase, A.principalSymbol m G q ≠ 0) :
    0 ≤ m ∧ m = (⌊m⌋₊ : ℝ) :=
  A.elliptic_order_eq_floor_at (Classical.arbitrary X) fun q _ ↦ hEll q

private lemma localHomPoly_top_ne_zero_of_elliptic [CompactSpace X] [SecondCountableTopology X]
    (hρ : IsSmoothBoundaryDefFun ρ) {m : ℝ} (hm0 : 0 ≤ m) (hm_eq : m = (⌊m⌋₊ : ℝ))
    {G : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)}
    (i : Fin A.card) {z η : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ A.box i) (hη : η ≠ 0)
    (hEll : ∀ q : A.Phase, A.baseProj q = (A.extChart i).symm z →
      A.principalSymbol m G q ≠ 0) :
    A.localHomPoly ⌊m⌋₊ (psiBhCoeff ρ m G ⌊m⌋₊) i z η ≠ 0 := by
  set d : ℕ := ⌊m⌋₊
  let x : X := (A.extChart i).symm z
  have hx : x ∈ A.chartOpen i := A.mem_chartOpen_symm hz
  let v : EuclideanSpace ℝ (Fin (n + 1)) :=
    WithLp.toLp 2 (A.cotFrameMat i x *ᵥ (η : Fin (n + 1) → ℝ))
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hdet : IsUnit (A.cotFrameMat i x).det :=
      isUnit_iff_ne_zero.mpr (A.cotFrameMat_det_ne_zero hx)
    have hmv0 : A.cotFrameMat i x *ᵥ (η : Fin (n + 1) → ℝ) = 0 := by
      ext a; exact congrArg (fun w : EuclideanSpace ℝ (Fin (n + 1)) ↦ w a) hv0
    apply hη; ext a
    have := congrArg (fun w ↦ ((A.cotFrameMat i x)⁻¹ *ᵥ w) a) hmv0
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
    exact this
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hξ_norm : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  let q : A.Phase := A.mkOrtho i x hx (‖v‖⁻¹ • v) (by rw [hξ_norm])
  have hq_norm : ‖q.fiber‖ = 1 := by
    simp only [q, mkOrtho_fiber, A.norm_orthoFrame hx, hξ_norm]
  have hps : A.principalSymbol m G q = A.homSymbol d (psiBhCoeff ρ m G d) q := by
    rw [A.principalSymbol_apply_of_nonneg hm0, Finset.sum_eq_single d]
    · rw [hm_eq, sub_self, A.radialWeight_zero, Complex.ofReal_one, one_mul]
    · intro k hk hkd
      have hklt : k < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkd
      have hpos : 0 < m - (k : ℝ) := by
        rw [hm_eq]; exact sub_pos.mpr (Nat.cast_lt.mpr hklt)
      rw [A.radialWeight_eq_zero_of_norm_eq_one hpos hq_norm, Complex.ofReal_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h
  have hloc : A.localHomPoly d (psiBhCoeff ρ m G d) i z η =
      (‖v‖ : ℂ) ^ d * A.homSymbol d (psiBhCoeff ρ m G d) q :=
    A.localHomPoly_eq_of_scale hρ (psiBhCoeff_mem ρ G d) hz hv_pos (by rw [hξ_norm])
  rw [hloc, ← hps]
  exact mul_ne_zero (pow_ne_zero d (Complex.ofReal_ne_zero.mpr hv_pos.ne'))
    (hEll q (by rw [A.baseProj_apply]; exact A.mkOrtho_base i x hx _ _))

private lemma localFullSymbol_ne_zero_of_elliptic [CompactSpace X] [SecondCountableTopology X]
    (hρ : IsSmoothBoundaryDefFun ρ) {m : ℝ} (hm0 : 0 ≤ m)
    {G : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)}
    (i : Fin A.card) {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ A.box i)
    (η : EuclideanSpace ℝ (Fin (n + 1)))
    (hEll : ∀ q : A.Phase, A.baseProj q = (A.extChart i).symm z →
      A.principalSymbol m G q ≠ 0) :
    A.localFullSymbol i m G z η ≠ 0 := by
  obtain ⟨q, hqbase, hqnorm, hqcoord⟩ := A.exists_phase_of_local_coord hz η
  have hqi : q.base ∈ A.chartOpen i := by rw [hqbase]; exact A.mem_chartOpen_symm hz
  have hqz : A.extChart i q.base = z := by
    rw [hqbase]; exact (A.extChart i).right_inv (A.box_subset_target i hz)
  have hps := A.principalSymbol_eq_radialWeight_mul_localFullSymbol hρ hm0 G hqi hqnorm
  rw [hqz, hqcoord] at hps
  intro h0
  rw [h0, mul_zero] at hps
  exact hEll q (by rw [A.baseProj_apply, hqbase]) hps

private lemma localFullSymbol_elliptic_large_eta [CompactSpace X] [SecondCountableTopology X]
    (hρ : IsSmoothBoundaryDefFun ρ) {m : ℝ} (hm0 : 0 ≤ m)
    {G : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)}
    (i : Fin A.card) {K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {c₁ M R : ℝ} (hc₁ : 0 < c₁) (hR1 : 1 ≤ R) (hRM : 2 * M / c₁ ≤ R)
    (htop_lb : ∀ z ∈ K, ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      c₁ ≤ ‖A.localHomPoly ⌊m⌋₊ (psiBhCoeff ρ m G ⌊m⌋₊) i z u‖)
    (hlow_ub : ∀ z ∈ K, ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ∑ k ∈ Finset.range ⌊m⌋₊, ‖A.localHomPoly k (psiBhCoeff ρ m G k) i z u‖ ≤ M)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ K)
    {η : EuclideanSpace ℝ (Fin (n + 1))} (hηR : R ≤ ‖η‖) :
    (c₁ / (2 * (2 : ℝ) ^ ((⌊m⌋₊ : ℝ) / 2))) *
        (1 + ‖η‖ ^ 2) ^ ((⌊m⌋₊ : ℝ) / 2) ≤
      ‖A.localFullSymbol i m G z η‖ := by
  set d : ℕ := ⌊m⌋₊
  have hr1 : 1 ≤ ‖η‖ := hR1.trans hηR
  have hr0 : 0 < ‖η‖ := lt_of_lt_of_le zero_lt_one hr1
  let u : EuclideanSpace ℝ (Fin (n + 1)) := ‖η‖⁻¹ • η
  have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr0.le)]
    exact inv_mul_cancel₀ hr0.ne'
  have hη_eq : η = ‖η‖ • u := by
    simp [u, smul_smul, mul_inv_cancel₀ hr0.ne']
  have hscale : ∀ k : ℕ, ‖A.localHomPoly k (psiBhCoeff ρ m G k) i z η‖ =
      ‖A.localHomPoly k (psiBhCoeff ρ m G k) i z u‖ * ‖η‖ ^ k := by
    intro k
    have hpoly : A.localHomPoly k (psiBhCoeff ρ m G k) i z η =
        (‖η‖ : ℂ) ^ k * A.localHomPoly k (psiBhCoeff ρ m G k) i z u := by
      rw [← A.localHomPoly_smul hρ (psiBhCoeff_mem ρ G k), ← hη_eq]
    rw [hpoly, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr0.le, mul_comm]
  have htop_ge : c₁ * ‖η‖ ^ d ≤ ‖A.localHomPoly d (psiBhCoeff ρ m G d) i z η‖ := by
    rw [hscale d]
    exact mul_le_mul_of_nonneg_right (htop_lb z hz u hu_mem) (pow_nonneg hr0.le d)
  have hlow_le : ‖∑ k ∈ Finset.range d, A.localHomPoly k (psiBhCoeff ρ m G k) i z η‖ ≤
      M * ‖η‖ ^ d / ‖η‖ := by
    calc ‖∑ k ∈ Finset.range d, A.localHomPoly k (psiBhCoeff ρ m G k) i z η‖
        ≤ ∑ k ∈ Finset.range d, ‖A.localHomPoly k (psiBhCoeff ρ m G k) i z η‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range d,
            ‖A.localHomPoly k (psiBhCoeff ρ m G k) i z u‖ * (‖η‖ ^ d / ‖η‖) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [hscale k]
          have hklt : k < d := Finset.mem_range.mp hk
          have hrpow : ‖η‖ ^ k ≤ ‖η‖ ^ d / ‖η‖ := by
            rw [le_div_iff₀ hr0, ← pow_succ]
            exact pow_le_pow_right₀ hr1 (Nat.succ_le_of_lt hklt)
          exact mul_le_mul_of_nonneg_left hrpow (norm_nonneg _)
      _ = (∑ k ∈ Finset.range d, ‖A.localHomPoly k (psiBhCoeff ρ m G k) i z u‖) *
            (‖η‖ ^ d / ‖η‖) := (Finset.sum_mul _ _ _).symm
      _ ≤ M * (‖η‖ ^ d / ‖η‖) :=
          mul_le_mul_of_nonneg_right (hlow_ub z hz u hu_mem) (by positivity)
      _ = M * ‖η‖ ^ d / ‖η‖ := by ring
  have hM_half : M * ‖η‖ ^ d / ‖η‖ ≤ (c₁ / 2) * ‖η‖ ^ d := by
    have hMr : M / ‖η‖ ≤ c₁ / 2 := by
      rw [div_le_iff₀ hr0]
      have := (div_le_iff₀ hc₁).mp (hRM.trans hηR)
      linarith
    calc M * ‖η‖ ^ d / ‖η‖ = (M / ‖η‖) * ‖η‖ ^ d := by ring
      _ ≤ (c₁ / 2) * ‖η‖ ^ d := mul_le_mul_of_nonneg_right hMr (pow_nonneg hr0.le d)
  have hfull_ge : (c₁ / 2) * ‖η‖ ^ d ≤ ‖A.localFullSymbol i m G z η‖ := by
    rw [A.localFullSymbol_of_nonneg i hm0, Finset.sum_range_succ]
    have htri := norm_sub_norm_le
      (A.localHomPoly d (psiBhCoeff ρ m G d) i z η)
      (-(∑ k ∈ Finset.range d, A.localHomPoly k (psiBhCoeff ρ m G k) i z η))
    rw [sub_neg_eq_add, norm_neg, add_comm] at htri
    linarith
  have hpow_le : (1 + ‖η‖ ^ 2) ^ ((d : ℝ) / 2) ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * ‖η‖ ^ d := by
    have h12 : 1 + ‖η‖ ^ 2 ≤ 2 * ‖η‖ ^ 2 := by nlinarith
    calc (1 + ‖η‖ ^ 2) ^ ((d : ℝ) / 2)
        ≤ (2 * ‖η‖ ^ 2) ^ ((d : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) h12 (by positivity)
      _ = (2 : ℝ) ^ ((d : ℝ) / 2) * (‖η‖ ^ 2) ^ ((d : ℝ) / 2) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ = (2 : ℝ) ^ ((d : ℝ) / 2) * ‖η‖ ^ d := by
          congr 1
          rw [← Real.rpow_natCast ‖η‖ 2, ← Real.rpow_mul hr0.le]
          have hexp : ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = (d : ℝ) := by push_cast; ring
          rw [hexp, Real.rpow_natCast]
  have hcLarge_pos : 0 < c₁ / (2 * (2 : ℝ) ^ ((d : ℝ) / 2)) := by positivity
  calc (c₁ / (2 * (2 : ℝ) ^ ((d : ℝ) / 2))) * (1 + ‖η‖ ^ 2) ^ ((d : ℝ) / 2)
      ≤ (c₁ / (2 * (2 : ℝ) ^ ((d : ℝ) / 2))) *
          ((2 : ℝ) ^ ((d : ℝ) / 2) * ‖η‖ ^ d) :=
        mul_le_mul_of_nonneg_left hpow_le hcLarge_pos.le
    _ = (c₁ / 2) * ‖η‖ ^ d := by
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((d : ℝ) / 2) := by positivity
        field_simp [h2pos.ne']
    _ ≤ ‖A.localFullSymbol i m G z η‖ := hfull_ge

/-- Uniform chart-local elliptic lower bound on a compact subset `K ⊆ A.box i` over which `G` is
fiberwise semiclassically elliptic of nonnegative integer order `m = (⌊m⌋₊ : ℝ)`:
$|a_{i, m}(G)(z, \eta)| \ge c_0 (1 + \|\eta\|^2)^{⌊m⌋₊ / 2}$ on `K × ℝ^{n+1}`. -/
theorem exists_localFullSymbol_elliptic_bound_on [CompactSpace X]
    [SecondCountableTopology X] (hρ : IsSmoothBoundaryDefFun ρ) {m : ℝ}
    (hm0 : 0 ≤ m) (hm_eq : m = (⌊m⌋₊ : ℝ))
    {G : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)}
    (i : Fin A.card) {K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hK : IsCompact K) (hKsub : K ⊆ A.box i)
    (hEll : ∀ z ∈ K, ∀ q : A.Phase, A.baseProj q = (A.extChart i).symm z →
      A.principalSymbol m G q ≠ 0) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ z ∈ K, ∀ η : EuclideanSpace ℝ (Fin (n + 1)),
      c₀ * (1 + ‖η‖ ^ 2) ^ ((⌊m⌋₊ : ℝ) / 2) ≤
        ‖A.localFullSymbol i m G z η‖ := by
  set d : ℕ := ⌊m⌋₊
  by_cases hKne : K.Nonempty
  · have hS_comp : IsCompact (K ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
      hK.prod (isCompact_sphere 0 1)
    have hS_ne : (K ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).Nonempty := by
      obtain ⟨z₀, hz₀⟩ := hKne
      exact ⟨(z₀, EuclideanSpace.single 0 1), hz₀, by simp⟩
    have htop_cont : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
          ‖A.localHomPoly d (psiBhCoeff ρ m G d) i p.1 p.2‖)
        (K ×ˢ Metric.sphere 0 1) :=
      ((A.localHomPoly_contDiffOn hρ (psiBhCoeff_mem ρ G d) i).continuousOn.mono
        (Set.prod_mono hKsub (Set.subset_univ _))).norm
    obtain ⟨p₁, hp₁, hmin₁⟩ := hS_comp.exists_isMinOn hS_ne htop_cont
    have hc₁_ex : ∃ c₁ : ℝ, 0 < c₁ ∧
        ∀ z ∈ K, ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          c₁ ≤ ‖A.localHomPoly d (psiBhCoeff ρ m G d) i z u‖ := by
      refine ⟨‖A.localHomPoly d (psiBhCoeff ρ m G d) i p₁.1 p₁.2‖, ?_,
        fun z hz u hu ↦ isMinOn_iff.mp hmin₁ (z, u) ⟨hz, hu⟩⟩
      have hp₁_ne : p₁.2 ≠ 0 := by
        intro h0
        have : (0 : ℝ) = 1 := by simpa [h0] using hp₁.2
        norm_num at this
      exact norm_pos_iff.mpr
        (A.localHomPoly_top_ne_zero_of_elliptic hρ hm0 hm_eq i (hKsub hp₁.1) hp₁_ne
          (hEll p₁.1 hp₁.1))
    obtain ⟨c₁, hc₁, htop_lb⟩ := hc₁_ex
    have hlow_cont : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
          ∑ k ∈ Finset.range d, ‖A.localHomPoly k (psiBhCoeff ρ m G k) i p.1 p.2‖)
        (K ×ˢ Metric.sphere 0 1) :=
      continuousOn_finsetSum _ fun k _ ↦
        ((A.localHomPoly_contDiffOn hρ (psiBhCoeff_mem ρ G k) i).continuousOn.mono
          (Set.prod_mono hKsub (Set.subset_univ _))).norm
    obtain ⟨pM, _, hmaxM⟩ := hS_comp.exists_isMaxOn hS_ne hlow_cont
    have hM_ex : ∃ M : ℝ,
        ∀ z ∈ K, ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          ∑ k ∈ Finset.range d, ‖A.localHomPoly k (psiBhCoeff ρ m G k) i z u‖ ≤ M :=
      ⟨∑ k ∈ Finset.range d, ‖A.localHomPoly k (psiBhCoeff ρ m G k) i pM.1 pM.2‖,
        fun z hz u hu ↦ isMaxOn_iff.mp hmaxM (z, u) ⟨hz, hu⟩⟩
    obtain ⟨M, hlow_ub⟩ := hM_ex
    let R : ℝ := max 1 (2 * M / c₁ + 1)
    have hR1 : 1 ≤ R := le_max_left _ _
    have hRM : 2 * M / c₁ ≤ R := by
      have := le_max_right (1 : ℝ) (2 * M / c₁ + 1)
      linarith
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    have hB_comp : IsCompact (K ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R) :=
      hK.prod (isCompact_closedBall 0 R)
    have hB_ne : (K ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R).Nonempty := by
      obtain ⟨z₀, hz₀⟩ := hKne
      exact ⟨(z₀, 0), hz₀, Metric.mem_closedBall_self hR_pos.le⟩
    have hfull_cont : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
          ‖A.localFullSymbol i m G p.1 p.2‖)
        (K ×ˢ Metric.closedBall 0 R) :=
      ((A.localFullSymbol_contDiffOn hρ i m G).continuousOn.mono
        (Set.prod_mono hKsub (Set.subset_univ _))).norm
    obtain ⟨p₂, hp₂, hmin₂⟩ := hB_comp.exists_isMinOn hB_ne hfull_cont
    have hc₂_ex : ∃ c₂ : ℝ, 0 < c₂ ∧
        ∀ z ∈ K, ∀ η ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R,
          c₂ ≤ ‖A.localFullSymbol i m G z η‖ :=
      ⟨‖A.localFullSymbol i m G p₂.1 p₂.2‖,
        norm_pos_iff.mpr
          (A.localFullSymbol_ne_zero_of_elliptic hρ hm0 i (hKsub hp₂.1) p₂.2 (hEll p₂.1 hp₂.1)),
        fun z hz η hη ↦ isMinOn_iff.mp hmin₂ (z, η) ⟨hz, hη⟩⟩
    obtain ⟨c₂, hc₂, hfull_lb⟩ := hc₂_ex
    let cLarge : ℝ := c₁ / (2 * (2 : ℝ) ^ ((d : ℝ) / 2))
    let cSmall : ℝ := c₂ / (1 + R ^ 2) ^ ((d : ℝ) / 2)
    have hcLarge : 0 < cLarge := by positivity
    have hcSmall : 0 < cSmall := by positivity
    refine ⟨min cLarge cSmall, lt_min hcLarge hcSmall, fun z hz η ↦ ?_⟩
    by_cases hηR : R ≤ ‖η‖
    · calc min cLarge cSmall * (1 + ‖η‖ ^ 2) ^ ((d : ℝ) / 2)
          ≤ cLarge * (1 + ‖η‖ ^ 2) ^ ((d : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ ≤ ‖A.localFullSymbol i m G z η‖ :=
            A.localFullSymbol_elliptic_large_eta hρ hm0 i hc₁ hR1 hRM htop_lb hlow_ub hz hηR
    · have hη_le : ‖η‖ ≤ R := le_of_not_ge hηR
      have hη_mem : η ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hη_le
      have hpow_le : (1 + ‖η‖ ^ 2) ^ ((d : ℝ) / 2) ≤ (1 + R ^ 2) ^ ((d : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity)
          (by nlinarith [norm_nonneg η]) (by positivity)
      calc min cLarge cSmall * (1 + ‖η‖ ^ 2) ^ ((d : ℝ) / 2)
          ≤ cSmall * (1 + ‖η‖ ^ 2) ^ ((d : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ ≤ cSmall * (1 + R ^ 2) ^ ((d : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hpow_le hcSmall.le
        _ = c₂ := by
            dsimp only [cSmall]
            have hpos : (0 : ℝ) < (1 + R ^ 2) ^ ((d : ℝ) / 2) := by positivity
            exact div_mul_cancel₀ c₂ hpos.ne'
        _ ≤ ‖A.localFullSymbol i m G z η‖ := hfull_lb z hz η hη_mem
  · exact ⟨1, zero_lt_one, fun z hz _ ↦ absurd ⟨z, hz⟩ hKne⟩

/-- Uniform chart-local elliptic lower bound on any compact subset `K ⊆ A.box i`: if `G` is
globally semiclassically elliptic of order `m` on a nonempty manifold, then `m = (⌊m⌋₊ : ℝ)`
and $|a_{i, m}(G)(z, \eta)| \ge c_0 (1 + \|\eta\|^2)^{⌊m⌋₊ / 2}$ on `K × ℝ^{n+1}`. -/
theorem exists_localFullSymbol_elliptic_bound [Nonempty X] [CompactSpace X]
    [SecondCountableTopology X] (hρ : IsSmoothBoundaryDefFun ρ) {m : ℝ}
    {G : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)}
    (hEll : ∀ q : A.Phase, A.principalSymbol m G q ≠ 0)
    (i : Fin A.card) {K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hK : IsCompact K) (hKsub : K ⊆ A.box i) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ z ∈ K, ∀ η : EuclideanSpace ℝ (Fin (n + 1)),
      c₀ * (1 + ‖η‖ ^ 2) ^ ((⌊m⌋₊ : ℝ) / 2) ≤
        ‖A.localFullSymbol i m G z η‖ := by
  obtain ⟨hm0, hm_eq⟩ := A.elliptic_order_eq_floor hEll
  exact A.exists_localFullSymbol_elliptic_bound_on hρ hm0 hm_eq i hK hKsub fun _ _ q _ ↦ hEll q

end LocalFullSymbol

end AdaptedAtlas

end SemiclassicalAnalysis

end Microlocal
