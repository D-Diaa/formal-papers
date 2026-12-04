/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.BundleSobolev
public import PaperLib.Analysis.Pseudodifferential.SobolevCalculus.Elliptic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Normed.Operator.Compact.Estimate

/-!
# Global Elliptic Regularity, A Priori Estimates, Fredholmness, and Hodge Decomposition

This file lifts local differential operator symbols to classical symbols, constructs locally
blended globally elliptic classical symbols covering each chart ball `closedBall 0 2`, and applies
the localized elliptic parametrix estimates of
`PaperLib.Analysis.Pseudodifferential.SobolevCalculus.Elliptic` to establish global elliptic
regularity, Fredholmness, and smooth Hodge decomposition.

## Main declarations

* `TauCeti.elliptic_apriori_estimate`: global Sobolev a priori estimate on
  `BundleSobolev FrmV (k + d)`.
* `TauCeti.elliptic_weak_regularity`, `TauCeti.elliptic_smooth_regularity`: global weak and smooth
  elliptic regularity on closed smooth manifolds.
* `TauCeti.formalAdjoint_formalAdjoint`: involutivity `(D^*)^* = D` of the formal adjoint.
* `TauCeti.finiteDimensional_ker_diffOpSobolev_zero`, `TauCeti.isClosed_range_diffOpSobolev_zero`,
  `TauCeti.finiteDimensional_ker_complexify`, `TauCeti.finiteDimensional_coker_complexify`,
  `TauCeti.cokerEquivKerFormalAdjoint`, `TauCeti.index_complexify_eq_sub_finrank`:
  Fredholmness, smooth Hodge decomposition, and the analytical index formula
  `index D_ℂ = dim ker D_ℂ - dim ker D^*_ℂ` for elliptic operators of positive order `1 ≤ d`.
-/

public section

noncomputable section

open Bundle MeasureTheory Filter Topology Real Set
open PaperLib.Geometry.IndexTheory
open scoped Manifold ContDiff ENNReal InnerProductSpace SchwartzMap BesselPotentialSpace

namespace TauCeti

open PaperLib
open PaperLib.Geometry.IndexTheory

/-! ### Classical symbol lifts of polynomial differential symbols -/

section PolyClassicalSymbol

variable {n rV rW : ℕ}

private theorem bessel_inclusion_injective {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    Function.Injective
      (BesselPotentialSpace.inclusion (E := CoordinateSpace n) (G := V) (p := 2) h) :=
  BesselPotentialSpace.inclusion_injective h

private theorem norm_bessel_inclusion_eq {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {s₁ s₂ : ℝ} (h : s₁ = s₂) (u : H^{s₂}(CoordinateSpace n, V)) :
    ‖BesselPotentialSpace.inclusion (le_of_eq h) u‖ = ‖u‖ := by
  refine le_antisymm (BesselPotentialSpace.norm_inclusion_apply_le _ _) ?_
  have hback : BesselPotentialSpace.inclusion (le_of_eq h.symm)
      (BesselPotentialSpace.inclusion (le_of_eq h) u) = u := by
    apply BesselPotentialSpace.ext
    simp
  calc ‖u‖ = ‖BesselPotentialSpace.inclusion (le_of_eq h.symm)
          (BesselPotentialSpace.inclusion (le_of_eq h) u)‖ := by rw [hback]
    _ ≤ ‖BesselPotentialSpace.inclusion (le_of_eq h) u‖ :=
      BesselPotentialSpace.norm_inclusion_apply_le _ _

private theorem smulLeftCLM_sum {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {ι : Type*} (S : Finset ι) (s : ℝ) (χ : ι → 𝓢(CoordinateSpace n, ℂ))
    (u : H^{s}(CoordinateSpace n, V)) :
    BesselPotentialSpace.smulLeftCLM s (∑ j ∈ S, χ j) u =
      ∑ j ∈ S, BesselPotentialSpace.smulLeftCLM s (χ j) u := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    apply BesselPotentialSpace.ext
    ext1 φ
    rw [Finset.sum_empty, Finset.sum_empty, BesselPotentialSpace.toDistr_smulLeftCLM,
      TemperedDistribution.smulLeftCLM_apply_apply]
    have h0 : SchwartzMap.smulLeftCLM ℂ ((0 : 𝓢(CoordinateSpace n, ℂ)) :
        CoordinateSpace n → ℂ) φ = 0 := by
      ext1 y
      rw [SchwartzMap.smulLeftCLM_apply_apply (0 : 𝓢(CoordinateSpace n, ℂ)).hasTemperateGrowth]
      simp
    rw [h0, map_zero]
    rfl
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    apply BesselPotentialSpace.ext
    ext1 φ
    change (BesselPotentialSpace.smulLeftCLM s (χ a + ∑ x ∈ S, χ x) u).toDistr φ =
      (BesselPotentialSpace.smulLeftCLM s (χ a) u).toDistr φ +
        (BesselPotentialSpace.smulLeftCLM s (∑ x ∈ S, χ x) u).toDistr φ
    simp only [BesselPotentialSpace.toDistr_smulLeftCLM,
      TemperedDistribution.smulLeftCLM_apply_apply]
    have hφ : SchwartzMap.smulLeftCLM ℂ ((χ a + ∑ x ∈ S, χ x : 𝓢(CoordinateSpace n, ℂ)) :
          CoordinateSpace n → ℂ) φ =
        SchwartzMap.smulLeftCLM ℂ (χ a : CoordinateSpace n → ℂ) φ +
          SchwartzMap.smulLeftCLM ℂ ((∑ x ∈ S, χ x : 𝓢(CoordinateSpace n, ℂ)) :
            CoordinateSpace n → ℂ) φ := by
      ext1 y
      rw [add_apply,
        SchwartzMap.smulLeftCLM_apply_apply (χ a + ∑ x ∈ S, χ x).hasTemperateGrowth,
        SchwartzMap.smulLeftCLM_apply_apply (χ a).hasTemperateGrowth,
        SchwartzMap.smulLeftCLM_apply_apply (∑ x ∈ S, χ x).hasTemperateGrowth,
        add_apply, add_smul]
    rw [hφ, map_add]

private theorem quantizeSobolev_congr_eq {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    {m : ℝ} {a b : Symbol n V W m} (hab : a = b)
    (ha : a.HasCompactSpatialSupport) (hb : b.HasCompactSpatialSupport) (s : ℝ) :
    a.quantizeSobolev ha s = b.quantizeSobolev hb s := by
  subst hab
  rfl

/-- Homogeneous degree-`k` polynomial symbol `∑_{|α|=k} (iξ)^α c_α(y)` as a `Symbol` of order
`k`. -/
def polyDegSymbol (k : ℕ)
    (c : (Fin n → ℕ) → CoordinateSpace n →
      EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rW))
    (hc : ∀ α, ContDiff ℝ ∞ (c α)) :
    Symbol n (EuclideanSpace ℂ (Fin rV)) (EuclideanSpace ℂ (Fin rW)) (k : ℝ) :=
  ∑ α ∈ (Finset.piAntidiag Finset.univ k).attach,
    monomialDiffSymbol le_rfl α.1 (Finset.mem_piAntidiag.1 α.2).1 (c α.1) (hc α.1)

@[simp] theorem coefficient_polyDegSymbol (k : ℕ)
    (c : (Fin n → ℕ) → CoordinateSpace n →
      EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rW))
    (hc : ∀ α, ContDiff ℝ ∞ (c α)) (y ξ : CoordinateSpace n) :
    (polyDegSymbol k c hc).coefficient (y, ξ) =
      ∑ α ∈ Finset.piAntidiag Finset.univ k,
        (Complex.I ^ k * ∏ a : Fin n, (ξ a : ℂ) ^ (α a)) • c α y := by
  rw [polyDegSymbol, Symbol.coefficient_sum, Finset.sum_apply]
  simp only [coefficient_monomialDiffSymbol]
  exact Finset.sum_attach (Finset.piAntidiag Finset.univ k) (fun α ↦
    (Complex.I ^ k * ∏ a : Fin n, (ξ a : ℂ) ^ (α a)) • c α y)

/-- Homogeneous degree-`k` polynomial symbol as a `HomogeneousSymbol` of degree `k`. -/
def polyDegHomogeneous (k : ℕ)
    (c : (Fin n → ℕ) → CoordinateSpace n →
      EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rW))
    (hc : ∀ α, ContDiff ℝ ∞ (c α)) :
    HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n)
      (EuclideanSpace ℂ (Fin rV)) (EuclideanSpace ℂ (Fin rW)) (k : ℝ) :=
  HomogeneousSymbol.mk' (polyDegSymbol k c hc).coefficient
    (polyDegSymbol k c hc).contDiff_coefficient.contDiffOn fun y ξ _ t ht ↦ by
      rw [coefficient_polyDegSymbol, coefficient_polyDegSymbol, Finset.smul_sum]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hsum : ∑ a : Fin n, α a = k := (Finset.mem_piAntidiag.1 hα).1
      have hprod : ∏ a : Fin n, (((t • ξ) a : ℝ) : ℂ) ^ (α a) =
          (t : ℂ) ^ k * ∏ a : Fin n, (ξ a : ℂ) ^ (α a) := by
        calc ∏ a : Fin n, (((t • ξ) a : ℝ) : ℂ) ^ (α a)
            = ∏ a : Fin n, ((t : ℂ) ^ (α a) * (ξ a : ℂ) ^ (α a)) :=
              Finset.prod_congr rfl fun a _ ↦ by
                rw [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_pow]
          _ = (∏ a : Fin n, (t : ℂ) ^ (α a)) * ∏ a : Fin n, (ξ a : ℂ) ^ (α a) :=
              Finset.prod_mul_distrib
          _ = (t : ℂ) ^ k * ∏ a : Fin n, (ξ a : ℂ) ^ (α a) := by
              rw [Finset.prod_pow_eq_pow_sum, hsum]
      rw [hprod, Real.rpow_natCast, ← Complex.coe_smul, smul_smul]
      congr 1
      push_cast
      ring

@[simp] theorem coefficient_polyDegHomogeneous_of_ne_zero (k : ℕ)
    (c : (Fin n → ℕ) → CoordinateSpace n →
      EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rW))
    (hc : ∀ α, ContDiff ℝ ∞ (c α)) {y ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (polyDegHomogeneous k c hc).coefficient (y, ξ) =
      (polyDegSymbol k c hc).coefficient (y, ξ) :=
  HomogeneousSymbol.coefficient_mk'_of_ne_zero _ _ _ hξ

private theorem isSmoothing_polyDegSymbol_sub_cutoff (k : ℕ)
    (c : (Fin n → ℕ) → CoordinateSpace n →
      EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rW))
    (hc : ∀ α, ContDiff ℝ ∞ (c α)) :
    (polyDegSymbol k c hc - HomogeneousSymbol.cutoffSymbol default
      (polyDegHomogeneous k c hc)).IsSmoothing :=
  Symbol.isSmoothing_of_coefficient_eq_zero 2 fun y ξ hξ ↦ by
    have hne : ξ ≠ 0 := norm_pos_iff.1 (by linarith)
    rw [Symbol.coefficient_sub, Pi.sub_apply,
      HomogeneousSymbol.coefficient_cutoffSymbol_of_two_le_norm _ _ hξ,
      coefficient_polyDegHomogeneous_of_ne_zero k c hc hne, sub_self]

/-- Homogeneous degree-`k` polynomial symbol lifted to `ClassicalSymbol` of order `k`. -/
def polyDegClassical (k : ℕ)
    (c : (Fin n → ℕ) → CoordinateSpace n →
      EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rW))
    (hc : ∀ α, ContDiff ℝ ∞ (c α)) :
    ClassicalSymbol n (EuclideanSpace ℂ (Fin rV)) (EuclideanSpace ℂ (Fin rW)) (k : ℝ) :=
  ClassicalSymbol.ofHomogeneous default (polyDegHomogeneous k c hc) +
    ClassicalSymbol.ofIsSmoothing
      (polyDegSymbol k c hc - HomogeneousSymbol.cutoffSymbol default (polyDegHomogeneous k c hc))
      (isSmoothing_polyDegSymbol_sub_cutoff k c hc)

@[simp] theorem toSymbol_polyDegClassical (k : ℕ)
    (c : (Fin n → ℕ) → CoordinateSpace n →
      EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rW))
    (hc : ∀ α, ContDiff ℝ ∞ (c α)) :
    (polyDegClassical k c hc).toSymbol = polyDegSymbol k c hc := by
  simp [polyDegClassical]

@[simp] theorem principal_polyDegClassical (k : ℕ)
    (c : (Fin n → ℕ) → CoordinateSpace n →
      EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rW))
    (hc : ∀ α, ContDiff ℝ ∞ (c α)) :
    (polyDegClassical k c hc).principal = polyDegHomogeneous k c hc := by
  rw [polyDegClassical, ClassicalSymbol.principal_add, ClassicalSymbol.principal_ofHomogeneous]
  have h0 : (ClassicalSymbol.ofIsSmoothing
      (polyDegSymbol k c hc - HomogeneousSymbol.cutoffSymbol default (polyDegHomogeneous k c hc))
      (isSmoothing_polyDegSymbol_sub_cutoff k c hc)).principal = 0 := by
    rw [ClassicalSymbol.principal_def, ClassicalSymbol.term_ofIsSmoothing,
      HomogeneousSymbol.castDegree_zero]
  rw [h0, add_zero]

/-- Full degree-`d` polynomial differential symbol `∑_{k ≤ d} ∑_{|α|=k} (iξ)^α c_α(y)` as a
`ClassicalSymbol` of order `d`. -/
def diffClassicalSymbol (d : ℕ)
    (c : (Fin n → ℕ) → CoordinateSpace n →
      EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rW))
    (hc : ∀ α, ContDiff ℝ ∞ (c α)) :
    ClassicalSymbol n (EuclideanSpace ℂ (Fin rV)) (EuclideanSpace ℂ (Fin rW)) (d : ℝ) :=
  ∑ k ∈ (Finset.range (d + 1)).attach,
    ClassicalSymbol.inclusion (d - k.1)
      (by rw [Nat.cast_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 k.2))]; ring)
      (polyDegClassical k.1 c hc)

@[simp] theorem coefficient_toSymbol_diffClassicalSymbol (d : ℕ)
    (c : (Fin n → ℕ) → CoordinateSpace n →
      EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rW))
    (hc : ∀ α, ContDiff ℝ ∞ (c α)) (y ξ : CoordinateSpace n) :
    (diffClassicalSymbol d c hc).toSymbol.coefficient (y, ξ) =
      ∑ k ∈ Finset.range (d + 1), ∑ α ∈ Finset.piAntidiag Finset.univ k,
        (Complex.I ^ k * ∏ a : Fin n, (ξ a : ℂ) ^ (α a)) • c α y := by
  rw [diffClassicalSymbol, ClassicalSymbol.toSymbol_sum, Symbol.coefficient_sum, Finset.sum_apply]
  simp only [ClassicalSymbol.toSymbol_inclusion, Symbol.coefficient_inclusion,
    toSymbol_polyDegClassical, coefficient_polyDegSymbol]
  exact Finset.sum_attach (Finset.range (d + 1)) (fun k ↦
    ∑ α ∈ Finset.piAntidiag Finset.univ k,
      (Complex.I ^ k * ∏ a : Fin n, (ξ a : ℂ) ^ (α a)) • c α y)

/-- For nonzero frequency `ξ ≠ 0`, the principal symbol of `diffClassicalSymbol d c hc` equals the
degree-`d` homogeneous polynomial `∑_{|α| = d} i^d ξ^α c_α(y)`. -/
theorem coefficient_principal_diffClassicalSymbol_of_ne_zero (d : ℕ)
    (c : (Fin n → ℕ) → CoordinateSpace n →
      EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rW))
    (hc : ∀ α, ContDiff ℝ ∞ (c α)) {y ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (diffClassicalSymbol d c hc).principal.coefficient (y, ξ) =
      ∑ α ∈ Finset.piAntidiag Finset.univ d,
        (Complex.I ^ d * ∏ a : Fin n, (ξ a : ℂ) ^ (α a)) • c α y := by
  have hp : (diffClassicalSymbol d c hc).principal =
      ∑ k ∈ (Finset.range (d + 1)).attach,
        (ClassicalSymbol.inclusion (d - k.1)
          (by rw [Nat.cast_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 k.2))]; ring)
          (polyDegClassical k.1 c hc)).principal := by
    have hms := map_sum (ClassicalSymbol.principalLinearMap n (EuclideanSpace ℂ (Fin rV))
      (EuclideanSpace ℂ (Fin rW)) (d : ℝ))
      (fun k : {k // k ∈ Finset.range (d + 1)} ↦
        ClassicalSymbol.inclusion (d - k.1)
          (by rw [Nat.cast_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 k.2))]; ring)
          (polyDegClassical k.1 c hc))
      (Finset.range (d + 1)).attach
    simpa only [diffClassicalSymbol, ClassicalSymbol.principalLinearMap_apply] using hms
  rw [hp, HomogeneousSymbol.coefficient_sum, Finset.sum_apply]
  have hd_mem : d ∈ Finset.range (d + 1) := Finset.mem_range.2 (Nat.lt_succ_self d)
  rw [Finset.sum_eq_single (⟨d, hd_mem⟩ : {k // k ∈ Finset.range (d + 1)})]
  · rw [ClassicalSymbol.principal_def, HomogeneousSymbol.coefficient_castDegree,
      ClassicalSymbol.term_inclusion]
    have h0 : d - d = 0 := Nat.sub_self d
    simp only [h0, Nat.zero_le, ↓reduceDIte, HomogeneousSymbol.coefficient_castDegree]
    have hterm : ((polyDegClassical d c hc).term (0 - (d - d))).coefficient (y, ξ) =
        (polyDegClassical d c hc).principal.coefficient (y, ξ) := by
      rw [h0, Nat.sub_zero, ClassicalSymbol.principal_def, HomogeneousSymbol.coefficient_castDegree]
    rw [hterm, principal_polyDegClassical, coefficient_polyDegHomogeneous_of_ne_zero d c hc hξ,
      coefficient_polyDegSymbol]
  · intro k _ hk_ne
    have hlt : k.1 < d := lt_of_le_of_ne (Nat.lt_succ_iff.1 (Finset.mem_range.1 k.2))
      (fun h ↦ hk_ne (Subtype.ext h))
    have hpos : 0 < d - k.1 := Nat.sub_pos_of_lt hlt
    rw [ClassicalSymbol.principal_def, HomogeneousSymbol.coefficient_castDegree,
      ClassicalSymbol.term_inclusion_of_lt _ _ _ hpos, HomogeneousSymbol.coefficient_zero,
      Pi.zero_apply]
  · intro hnot
    exact absurd (Finset.mem_attach _ _) hnot

end PolyClassicalSymbol

/-! ### Local blending, global a priori estimates, and elliptic regularity -/

section EllipticRegularitySection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]
  {n rV rW : ℕ} {A : BallAtlas I M n}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
private theorem contDiff_bumpTwo_smul_localMatC
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (α : Fin n → ℕ) :
    ContDiff ℝ ∞ fun y ↦ (bumpTwo n y : ℂ) • localMatC FrmV FrmW D i α y :=
  (Complex.ofRealCLM.contDiff.comp (bumpTwo n).contDiff).smul
    (contDiff_localMatC FrmV FrmW D i α)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
/-- `bumpTwo`-localized differential symbol lifted to a `ClassicalSymbol` of order `d`. -/
def bumpTwoLocalDiffClassicalSymbol
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) :
    ClassicalSymbol n (EuclideanSpace ℂ (Fin rV)) (EuclideanSpace ℂ (Fin rW)) (d : ℝ) :=
  diffClassicalSymbol d
    (fun α y ↦ (bumpTwo n y : ℂ) • localMatC FrmV FrmW D i α y)
    (contDiff_bumpTwo_smul_localMatC FrmV FrmW D i)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
@[simp] theorem toSymbol_bumpTwoLocalDiffClassicalSymbol
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) :
    (bumpTwoLocalDiffClassicalSymbol FrmV FrmW D i).toSymbol =
      bumpTwoLocalDiffSymbolObj FrmV FrmW D i := by
  apply Symbol.ext
  funext ⟨y, ξ⟩
  dsimp only [bumpTwoLocalDiffClassicalSymbol]
  rw [coefficient_toSymbol_diffClassicalSymbol, coefficient_bumpTwoLocalDiffSymbolObj,
    localDiffSymbol_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [smul_smul, smul_smul, mul_comm]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
private theorem localPrincipalC_smul_freq
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (y ξ : CoordinateSpace n) (t : ℝ) :
    localPrincipalC FrmV FrmW D i y (t • ξ) =
      ((t : ℂ) ^ d) • localPrincipalC FrmV FrmW D i y ξ := by
  rw [localPrincipalC_eq_sum, localPrincipalC_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hsum : ∑ a : Fin n, α a = d := (Finset.mem_piAntidiag.1 hα).1
  have hprod : ∏ a : Fin n, (((t • ξ) a : ℝ) : ℂ) ^ (α a) =
      (t : ℂ) ^ d * ∏ a : Fin n, (ξ a : ℂ) ^ (α a) := by
    calc ∏ a : Fin n, (((t • ξ) a : ℝ) : ℂ) ^ (α a)
        = ∏ a : Fin n, ((t : ℂ) ^ (α a) * (ξ a : ℂ) ^ (α a)) :=
          Finset.prod_congr rfl fun a _ ↦ by
            rw [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_pow]
      _ = (∏ a : Fin n, (t : ℂ) ^ (α a)) * ∏ a : Fin n, (ξ a : ℂ) ^ (α a) :=
          Finset.prod_mul_distrib
      _ = (t : ℂ) ^ d * ∏ a : Fin n, (ξ a : ℂ) ^ (α a) := by
          rw [Finset.prod_pow_eq_pow_sum, hsum]
  rw [hprod, smul_smul]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
private theorem continuous_fourierPrincipalC
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) :
    Continuous (fun p : CoordinateSpace n × CoordinateSpace n ↦
      Complex.I ^ d • localPrincipalC FrmV FrmW D i p.1 p.2) := by
  have hEq : (fun p : CoordinateSpace n × CoordinateSpace n ↦
      Complex.I ^ d • localPrincipalC FrmV FrmW D i p.1 p.2) =
      (polyDegSymbol d (localMatC FrmV FrmW D i)
        (contDiff_localMatC FrmV FrmW D i)).coefficient := by
    funext ⟨y, ξ⟩
    rw [coefficient_polyDegSymbol, localPrincipalC_eq_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [smul_smul]
  rw [hEq]
  exact (polyDegSymbol d (localMatC FrmV FrmW D i)
    (contDiff_localMatC FrmV FrmW D i)).contDiff_coefficient.continuous

private theorem exists_blendingRadius_elliptic
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card)
    {x₀ : CoordinateSpace n} (hx₀ : x₀ ∈ Metric.closedBall (0 : CoordinateSpace n) 2) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 10 ∧
      ∀ y ∈ Metric.closedBall x₀ δ, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ ξ : CoordinateSpace n, ξ ≠ 0 →
        (((1 - t : ℝ) : ℂ) • (Complex.I ^ d • localPrincipalC FrmV FrmW D i x₀ ξ) +
          (t : ℂ) • (Complex.I ^ d • localPrincipalC FrmV FrmW D i y ξ)).IsInvertible := by
  classical
  set P : CoordinateSpace n × CoordinateSpace n →
      EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rW) :=
    fun p ↦ Complex.I ^ d • localPrincipalC FrmV FrmW D i p.1 p.2
  have hP_cont : Continuous P := continuous_fourierPrincipalC FrmV FrmW D i
  have hx₀42 : x₀ ∈ Metric.ball (0 : CoordinateSpace n) (42 / 10) :=
    Metric.closedBall_subset_ball (by norm_num) hx₀
  have hP_inv : ∀ ξ : CoordinateSpace n, ξ ≠ 0 → (P (x₀, ξ)).IsInvertible := fun ξ hξ ↦ by
    have hI : (Complex.I : ℂ) ^ d ≠ 0 := pow_ne_zero d Complex.I_ne_zero
    exact (ContinuousLinearMap.isInvertible_smul_iff hI).2
      (localPrincipalC_isInvertible FrmV FrmW hD i hx₀42 hξ)
  have hrad : ∀ (ξ : CoordinateSpace n), ξ ∈ Metric.sphere (0 : CoordinateSpace n) 1 →
      ∃ r : ℝ, 0 < r ∧
        ∀ p : CoordinateSpace n × CoordinateSpace n, dist p (x₀, ξ) < r →
          ‖P p - P (x₀, ξ)‖ < (2 * (‖(P (x₀, ξ)).inverse‖ + 1))⁻¹ := by
    intro ξ hξ
    have hε : 0 < (2 * (‖(P (x₀, ξ)).inverse‖ + 1))⁻¹ := by positivity
    obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.1 hP_cont.continuousAt _ hε
    exact ⟨r, hr, fun p hp ↦ by simpa only [dist_eq_norm] using hball hp⟩
  choose r0 hr0_pos' hr0_bd' using hrad
  let r : CoordinateSpace n → ℝ := fun ξ ↦
    if h : ξ ∈ Metric.sphere (0 : CoordinateSpace n) 1 then r0 ξ h else 1
  have hr0_pos : ∀ ξ ∈ Metric.sphere (0 : CoordinateSpace n) 1, 0 < r ξ := fun ξ hξ ↦ by
    simp only [r, hξ, ↓reduceDIte]
    exact hr0_pos' ξ hξ
  have hr0_bd : ∀ ξ ∈ Metric.sphere (0 : CoordinateSpace n) 1,
      ∀ p, dist p (x₀, ξ) < r ξ → ‖P p - P (x₀, ξ)‖ < (2 * (‖(P (x₀, ξ)).inverse‖ + 1))⁻¹ :=
    fun ξ hξ p hp ↦ by
      simp only [r, hξ, ↓reduceDIte] at hp
      exact hr0_bd' ξ hξ p hp
  have hcomp : IsCompact (Metric.sphere (0 : CoordinateSpace n) 1) := isCompact_sphere 0 1
  obtain ⟨S, hS_sub, hS_cov⟩ := hcomp.elim_nhds_subcover (fun ξ ↦ Metric.ball ξ (r ξ / 2))
    fun ξ hξ ↦ Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos (hr0_pos ξ hξ)))
  set δ : ℝ := if hne : S.Nonempty then min (1 / 10) (S.inf' hne fun ξ ↦ r ξ / 2) else 1 / 10
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with hne
    · exact lt_min (by norm_num) ((Finset.lt_inf'_iff hne).2 fun ξ hξ ↦
        half_pos (hr0_pos ξ (hS_sub ξ hξ)))
    · norm_num
  have hδ_le : δ ≤ 1 / 10 := by
    dsimp only [δ]
    split_ifs with hne
    · exact min_le_left _ _
    · exact le_rfl
  refine ⟨δ, hδ_pos, hδ_le, fun y hy t ht0 ht1 ξ hξ ↦ ?_⟩
  have hξnorm : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  set η : CoordinateSpace n := (‖ξ‖⁻¹ : ℝ) • ξ
  have hη_mem : η ∈ Metric.sphere (0 : CoordinateSpace n) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hξnorm.le),
      inv_mul_cancel₀ hξnorm.ne']
  have hξ_eq : ξ = ‖ξ‖ • η := by
    dsimp only [η]
    rw [smul_smul, mul_inv_cancel₀ hξnorm.ne', one_smul]
  have hscale :
      ((1 - t : ℝ) : ℂ) • P (x₀, ξ) + (t : ℂ) • P (y, ξ) =
        ((‖ξ‖ : ℂ) ^ d) • (((1 - t : ℝ) : ℂ) • P (x₀, η) + (t : ℂ) • P (y, η)) := by
    have h1 : P (x₀, ξ) = ((‖ξ‖ : ℂ) ^ d) • P (x₀, η) := by
      dsimp only [P]
      conv_lhs => rw [hξ_eq, localPrincipalC_smul_freq]
      rw [smul_comm]
    have h2 : P (y, ξ) = ((‖ξ‖ : ℂ) ^ d) • P (y, η) := by
      dsimp only [P]
      conv_lhs => rw [hξ_eq, localPrincipalC_smul_freq]
      rw [smul_comm]
    rw [h1, h2, smul_add, smul_comm ((1 - t : ℝ) : ℂ), smul_comm (t : ℂ)]
  rw [hscale, ContinuousLinearMap.isInvertible_smul_iff
    (pow_ne_zero d (Complex.ofReal_ne_zero.2 hξnorm.ne'))]
  have hη_cov := hS_cov hη_mem
  rw [mem_iUnion₂] at hη_cov
  obtain ⟨ξs, hξs_mem, hη_ball⟩ := hη_cov
  have hξs_sph : ξs ∈ Metric.sphere (0 : CoordinateSpace n) 1 := hS_sub ξs hξs_mem
  have hξs_ne : ξs ≠ 0 := by
    intro h0
    rw [Metric.mem_sphere, h0, dist_self] at hξs_sph
    norm_num at hξs_sph
  have hδ_le_s : δ ≤ r ξs / 2 := by
    have hne : S.Nonempty := ⟨ξs, hξs_mem⟩
    simp only [δ, hne, ↓reduceDIte]
    exact (min_le_right _ _).trans (Finset.inf'_le _ hξs_mem)
  have hr0_s : 0 < r ξs := hr0_pos ξs hξs_sph
  have hdist1 : dist (x₀, η) (x₀, ξs) < r ξs := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact (Metric.mem_ball.1 hη_ball).trans (half_lt_self hr0_s)
  have hdist2 : dist (y, η) (x₀, ξs) < r ξs := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨(Metric.mem_closedBall.1 hy).trans_lt (hδ_le_s.trans_lt (half_lt_self hr0_s)),
      (Metric.mem_ball.1 hη_ball).trans (half_lt_self hr0_s)⟩
  set ε : ℝ := (2 * (‖(P (x₀, ξs)).inverse‖ + 1))⁻¹
  have hbd1 : ‖P (x₀, η) - P (x₀, ξs)‖ < ε := hr0_bd ξs hξs_sph (x₀, η) hdist1
  have hbd2 : ‖P (y, η) - P (x₀, ξs)‖ < ε := hr0_bd ξs hξs_sph (y, η) hdist2
  set B := ((1 - t : ℝ) : ℂ) • P (x₀, η) + (t : ℂ) • P (y, η)
  have hsub : B - P (x₀, ξs) =
      ((1 - t : ℝ) : ℂ) • (P (x₀, η) - P (x₀, ξs)) + (t : ℂ) • (P (y, η) - P (x₀, ξs)) := by
    ext v
    simp only [B, sub_apply, add_apply, smul_apply, smul_sub]
    have h1 : ((1 - t : ℝ) : ℂ) • P (x₀, ξs) v + (t : ℂ) • P (x₀, ξs) v = P (x₀, ξs) v := by
      rw [← add_smul, ← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one, one_smul]
    conv_lhs => rw [← h1]
    abel_nf
  have hnorm_lt : ‖B - P (x₀, ξs)‖ < ε := by
    have hle : ‖B - P (x₀, ξs)‖ ≤
        (1 - t) * ‖P (x₀, η) - P (x₀, ξs)‖ + t * ‖P (y, η) - P (x₀, ξs)‖ := by
      rw [hsub]
      calc ‖((1 - t : ℝ) : ℂ) • (P (x₀, η) - P (x₀, ξs)) +
              (t : ℂ) • (P (y, η) - P (x₀, ξs))‖
          ≤ ‖((1 - t : ℝ) : ℂ) • (P (x₀, η) - P (x₀, ξs))‖ +
            ‖(t : ℂ) • (P (y, η) - P (x₀, ξs))‖ := norm_add_le _ _
        _ = (1 - t) * ‖P (x₀, η) - P (x₀, ξs)‖ + t * ‖P (y, η) - P (x₀, ξs)‖ := by
            rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (sub_nonneg.2 ht1), Real.norm_of_nonneg ht0]
    have hstrict : (1 - t) * ‖P (x₀, η) - P (x₀, ξs)‖ + t * ‖P (y, η) - P (x₀, ξs)‖ < ε := by
      by_cases ht : t = 0
      · subst ht; linarith
      · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
        nlinarith
    exact hle.trans_lt hstrict
  have hM : ‖(P (x₀, ξs)).inverse‖ ≤ ‖(P (x₀, ξs)).inverse‖ + 1 := by linarith
  have hMlt : (‖(P (x₀, ξs)).inverse‖ + 1) * ‖B - P (x₀, ξs)‖ < 1 := by
    have hMpos : 0 < ‖(P (x₀, ξs)).inverse‖ + 1 := by positivity
    calc (‖(P (x₀, ξs)).inverse‖ + 1) * ‖B - P (x₀, ξs)‖
        < (‖(P (x₀, ξs)).inverse‖ + 1) * ε := mul_lt_mul_of_pos_left hnorm_lt hMpos
      _ = 1 / 2 := by
          dsimp only [ε]
          field_simp [hMpos.ne']
      _ < 1 := by norm_num
  exact (hP_inv ξs hξs_ne).of_mul_norm_sub_lt hM hMlt

private def blendedLocalDiffClassicalSymbol
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (x₀ : CoordinateSpace n) {δ : ℝ} (hδ0 : 0 < δ) :
    ClassicalSymbol n (EuclideanSpace ℂ (Fin rV)) (EuclideanSpace ℂ (Fin rW)) (d : ℝ) :=
  let ρ : ContDiffBump x₀ := ⟨δ / 2, δ, half_pos hδ0, half_lt_self hδ0⟩
  diffClassicalSymbol d
    (fun α y ↦
      if ∑ a : Fin n, α a = d then
        ((1 - ρ y : ℝ) : ℂ) • localMatC FrmV FrmW D i α x₀ +
          (ρ y : ℂ) • localMatC FrmV FrmW D i α y
      else
        (ρ y : ℂ) • localMatC FrmV FrmW D i α y)
    (fun α ↦ by
      split_ifs
      · exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub ρ.contDiff)).smul
          contDiff_const).add
          ((Complex.ofRealCLM.contDiff.comp ρ.contDiff).smul (contDiff_localMatC FrmV FrmW D i α))
      · exact (Complex.ofRealCLM.contDiff.comp ρ.contDiff).smul
          (contDiff_localMatC FrmV FrmW D i α))

private theorem exists_localEllipticPartition
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) :
    ∃ (S : Finset (CoordinateSpace n)) (χ : CoordinateSpace n → 𝓢(CoordinateSpace n, ℂ))
      (a : CoordinateSpace n →
        ClassicalSymbol n (EuclideanSpace ℂ (Fin rV)) (EuclideanSpace ℂ (Fin rW)) (d : ℝ)),
      ∑ x₀ ∈ S, χ x₀ = thetaLocSchwartz A i ∧
      (∀ x₀ ∈ S, HasCompactSupport (χ x₀ : CoordinateSpace n → ℂ)) ∧
      (∀ x₀ ∈ S, (a x₀).IsElliptic) ∧
      (∀ x₀ ∈ S, ∀ y ∈ tsupport (χ x₀ : CoordinateSpace n → ℂ), ∀ᶠ z in 𝓝 y, ∀ ξ,
        (bumpTwoLocalDiffClassicalSymbol FrmV FrmW D i).toSymbol.coefficient (z, ξ) =
          (a x₀).toSymbol.coefficient (z, ξ)) := by
  classical
  choose δ0 hδ0_pos hδ0_le hδ0_inv using fun (x₀ : CoordinateSpace n)
      (hx₀ : x₀ ∈ Metric.closedBall (0 : CoordinateSpace n) 2) ↦
    exists_blendingRadius_elliptic FrmV FrmW hD i hx₀
  let δ : CoordinateSpace n → ℝ := fun x₀ ↦
    if h : x₀ ∈ Metric.closedBall (0 : CoordinateSpace n) 2 then δ0 x₀ h else 1 / 10
  have hδ_pos : ∀ x₀, 0 < δ x₀ := fun x₀ ↦ by
    dsimp only [δ]
    split_ifs with h
    · exact hδ0_pos x₀ h
    · norm_num
  have hδ_le : ∀ x₀, δ x₀ ≤ 1 / 10 := fun x₀ ↦ by
    dsimp only [δ]
    split_ifs with h
    · exact hδ0_le x₀ h
    · exact le_rfl
  obtain ⟨S, hS_sub, hS_cov⟩ :=
    (isCompact_closedBall (0 : CoordinateSpace n) 2).elim_nhds_subcover
      (fun x₀ ↦ Metric.ball x₀ (δ x₀ / 4))
      fun x₀ _ ↦ Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by linarith [hδ_pos x₀]))
  let bump : ∀ x₀ : CoordinateSpace n, ContDiffBump x₀ := fun x₀ ↦
    ⟨δ x₀ / 4, δ x₀ / 3, by linarith [hδ_pos x₀], by linarith [hδ_pos x₀]⟩
  let Ssum : CoordinateSpace n → ℝ := fun y ↦ ∑ x₀ ∈ S, bump x₀ y
  have hSsum_cd : ContDiff ℝ ∞ Ssum := ContDiff.sum fun x₀ _ ↦ (bump x₀).contDiff
  have hSsum_ge : ∀ y ∈ Metric.closedBall (0 : CoordinateSpace n) 2, 1 ≤ Ssum y := by
    intro y hy
    have hcov := hS_cov hy
    rw [mem_iUnion₂] at hcov
    obtain ⟨x₀, hx₀S, hyb⟩ := hcov
    have h1 : bump x₀ y = 1 :=
      (bump x₀).one_of_mem_closedBall (Metric.ball_subset_closedBall hyb)
    rw [← h1]
    exact Finset.single_le_sum (fun z _ ↦ (bump z).nonneg) hx₀S
  let w : CoordinateSpace n → CoordinateSpace n → ℝ := fun x₀ y ↦
    if Ssum y = 0 then 0 else (bump x₀ y / Ssum y) * A.thetaLoc i y
  have hw_cd : ∀ x₀, ContDiff ℝ ∞ (w x₀) := fun x₀ ↦ by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ Metric.closedBall (0 : CoordinateSpace n) 2
    · have hne : Ssum y ≠ 0 := by linarith [hSsum_ge y hy]
      have hEv : w x₀ =ᶠ[𝓝 y] fun z ↦ (bump x₀ z / Ssum z) * A.thetaLoc i z := by
        filter_upwards [hSsum_cd.continuous.continuousAt.eventually_ne hne] with z hz
        simp [w, hz]
      exact (((bump x₀).contDiff.contDiffAt.div hSsum_cd.contDiffAt hne).mul
        (A.contDiff_thetaLoc i).contDiffAt).congr_of_eventuallyEq hEv
    · have hEv : w x₀ =ᶠ[𝓝 y] fun _ ↦ 0 := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
        have hth0 : A.thetaLoc i z = 0 := image_eq_zero_of_notMem_tsupport fun ht ↦
          hz (A.tsupport_thetaLoc_subset i ht)
        simp [w, hth0]
      exact contDiffAt_const.congr_of_eventuallyEq hEv
  have hw_tsupp : ∀ x₀, tsupport (w x₀) ⊆ Metric.closedBall x₀ (δ x₀ / 3) := fun x₀ ↦
    closure_minimal (fun y hy ↦ by
      rw [Function.mem_support] at hy
      have hbne : bump x₀ y ≠ 0 := by
        intro h0
        apply hy
        simp [w, h0]
      have hmem : y ∈ tsupport (bump x₀ : CoordinateSpace n → ℝ) := subset_tsupport _ hbne
      rwa [(bump x₀).tsupport_eq] at hmem) Metric.isClosed_closedBall
  have hw_cs : ∀ x₀, HasCompactSupport (w x₀) := fun x₀ ↦
    (isCompact_closedBall x₀ (δ x₀ / 3)).of_isClosed_subset isClosed_closure (hw_tsupp x₀)
  let χ : CoordinateSpace n → 𝓢(CoordinateSpace n, ℂ) := fun x₀ ↦
    ofRealSchwartz (w x₀) (hw_cd x₀) (hw_cs x₀)
  let a : CoordinateSpace n →
      ClassicalSymbol n (EuclideanSpace ℂ (Fin rV)) (EuclideanSpace ℂ (Fin rW)) (d : ℝ) :=
    fun x₀ ↦ blendedLocalDiffClassicalSymbol FrmV FrmW D i x₀ (hδ_pos x₀)
  refine ⟨S, χ, a, ?_, ?_, ?_, ?_⟩
  · ext1 y
    rw [sum_apply, thetaLocSchwartz_apply]
    have hsum : ∑ x₀ ∈ S, χ x₀ y = ((∑ x₀ ∈ S, w x₀ y : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x₀ _ ↦ ofRealSchwartz_apply _ _ _ y
    rw [hsum]
    congr 1
    by_cases hy : y ∈ Metric.closedBall (0 : CoordinateSpace n) 2
    · have hne : Ssum y ≠ 0 := by linarith [hSsum_ge y hy]
      calc ∑ x₀ ∈ S, w x₀ y
          = ∑ x₀ ∈ S, (bump x₀ y / Ssum y) * A.thetaLoc i y :=
            Finset.sum_congr rfl fun x₀ _ ↦ by simp [w, hne]
        _ = (∑ x₀ ∈ S, bump x₀ y) / Ssum y * A.thetaLoc i y := by
            rw [← Finset.sum_mul, Finset.sum_div]
        _ = A.thetaLoc i y := by rw [div_self hne, one_mul]
    · have hth0 : A.thetaLoc i y = 0 := image_eq_zero_of_notMem_tsupport fun ht ↦
        hy (A.tsupport_thetaLoc_subset i ht)
      rw [hth0]
      exact Finset.sum_eq_zero fun x₀ _ ↦ by simp [w, hth0]
  · intro x₀ _
    have hfun : (χ x₀ : CoordinateSpace n → ℂ) = fun y ↦ (w x₀ y : ℂ) :=
      funext fun y ↦ ofRealSchwartz_apply _ _ _ y
    rw [hfun]
    exact (hw_cs x₀).comp_left Complex.ofReal_zero
  · intro x₀ hx₀S
    have hx₀_cb : x₀ ∈ Metric.closedBall (0 : CoordinateSpace n) 2 := hS_sub x₀ hx₀S
    have hx₀42 : x₀ ∈ Metric.ball (0 : CoordinateSpace n) (42 / 10) :=
      Metric.closedBall_subset_ball (by norm_num) hx₀_cb
    rw [ClassicalSymbol.isElliptic_iff]
    intro y ξ hξ
    let ρ : ContDiffBump x₀ := ⟨δ x₀ / 2, δ x₀, half_pos (hδ_pos x₀), half_lt_self (hδ_pos x₀)⟩
    have hprin : (a x₀).principal.coefficient (y, ξ) =
        ((1 - ρ y : ℝ) : ℂ) • (Complex.I ^ d • localPrincipalC FrmV FrmW D i x₀ ξ) +
          (ρ y : ℂ) • (Complex.I ^ d • localPrincipalC FrmV FrmW D i y ξ) := by
      dsimp only [a, blendedLocalDiffClassicalSymbol]
      rw [coefficient_principal_diffClassicalSymbol_of_ne_zero _ _ _ hξ,
        localPrincipalC_eq_sum, localPrincipalC_eq_sum, Finset.smul_sum, Finset.smul_sum,
        Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hsumα : ∑ b : Fin n, α b = d := (Finset.mem_piAntidiag.1 hα).1
      simp only [hsumα, ↓reduceIte, smul_add, smul_smul, ρ]
      congr 2 <;> ring
    rw [hprin]
    by_cases hy : y ∈ Metric.closedBall x₀ (δ x₀)
    · have hδeq : δ x₀ = δ0 x₀ hx₀_cb := by simp only [δ, hx₀_cb, ↓reduceDIte]
      rw [hδeq] at hy
      exact hδ0_inv x₀ hx₀_cb y hy (ρ y) ρ.nonneg ρ.le_one ξ hξ
    · have hρ0 : ρ y = 0 := ρ.zero_of_le_dist (not_le.1 (mt Metric.mem_closedBall.2 hy)).le
      rw [hρ0, sub_zero, Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, add_zero]
      exact (ContinuousLinearMap.isInvertible_smul_iff (pow_ne_zero d Complex.I_ne_zero)).2
        (localPrincipalC_isInvertible FrmV FrmW hD i hx₀42 hξ)
  · intro x₀ hx₀S y hy_tsupp
    have hx₀_cb : x₀ ∈ Metric.closedBall (0 : CoordinateSpace n) 2 := hS_sub x₀ hx₀S
    have hy_ball : y ∈ Metric.ball x₀ (δ x₀ / 2) := by
      have hsub : tsupport (χ x₀ : CoordinateSpace n → ℂ) ⊆ tsupport (w x₀) :=
        closure_mono fun z hz ↦ by
          rw [Function.mem_support, ofRealSchwartz_apply, ne_eq, Complex.ofReal_eq_zero] at hz
          exact hz
      exact Metric.mem_ball.2
        ((Metric.mem_closedBall.1 (hw_tsupp x₀ (hsub hy_tsupp))).trans_lt
          (by linarith [hδ_pos x₀]))
    filter_upwards [Metric.isOpen_ball.mem_nhds hy_ball] with z hz ξ
    let ρ : ContDiffBump x₀ := ⟨δ x₀ / 2, δ x₀, half_pos (hδ_pos x₀), half_lt_self (hδ_pos x₀)⟩
    have hρ1 : ρ z = 1 := ρ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
    have hz_b2 : bumpTwo n z = 1 := by
      apply (bumpTwo n).one_of_mem_closedBall
      rw [bumpTwo_rIn, Metric.mem_closedBall, dist_zero_right]
      have h1 : dist z x₀ < δ x₀ / 2 := Metric.mem_ball.1 hz
      have h2 : dist x₀ 0 ≤ 2 := Metric.mem_closedBall.1 hx₀_cb
      have h3 := dist_triangle z x₀ 0
      rw [dist_zero_right] at h3
      linarith [hδ_le x₀]
    dsimp only [bumpTwoLocalDiffClassicalSymbol, a, blendedLocalDiffClassicalSymbol]
    rw [coefficient_toSymbol_diffClassicalSymbol, coefficient_toSymbol_diffClassicalSymbol]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    rw [hz_b2, Complex.ofReal_one, one_smul]
    congr 1
    split_ifs <;> simp [ρ, hρ1]

/-- **Global Sobolev a priori elliptic estimate.** For any elliptic differential operator `D` of
order `d` and any Sobolev level `k`, there exists `C ≥ 0` such that
`‖u‖_{H^{k+d}} ≤ C (‖D u‖_{H^k} + ‖u‖_{L²})` for all `u ∈ H^{k+d}(M; V)`. -/
theorem elliptic_apriori_estimate
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : BundleSobolev FrmV (k + d),
      ‖u‖ ≤ C * (‖diffOpSobolev FrmV FrmW D k u‖ +
        ‖bundleInclusion FrmV (Nat.zero_le (k + d)) u‖) := by
  have hchart : ∀ i : Fin A.card, ∃ Cᵢ : ℝ, 0 ≤ Cᵢ ∧ ∀ u : BundleSobolev FrmV (k + d),
      ‖u.1.ofLp i‖ ≤ Cᵢ * (‖diffOpSobolev FrmV FrmW D k u‖ +
        ‖bundleInclusion FrmV (Nat.zero_le (k + d)) u‖) := fun i ↦ by
    obtain ⟨S, χ, a, hsum, hcs, hell, heq⟩ := exists_localEllipticPartition FrmV FrmW hD i
    have ha_supp :
        (bumpTwoLocalDiffClassicalSymbol FrmV FrmW D i).toSymbol.HasCompactSpatialSupport := by
      rw [toSymbol_bumpTwoLocalDiffClassicalSymbol]
      exact hasCompactSpatialSupport_bumpTwoLocalDiffSymbolObj FrmV FrmW D i
    have hpiece : ∀ x₀ : CoordinateSpace n, x₀ ∈ S → ∃ C0 : ℝ, 0 ≤ C0 ∧
        ∀ v : H^{((k + d : ℕ) : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin rV)),
          ‖BesselPotentialSpace.smulLeftCLM ((k + d : ℕ) : ℝ) (χ x₀) v‖ ≤
            C0 * (‖(bumpTwoLocalDiffClassicalSymbol FrmV FrmW D i).toSymbol.quantizeSobolev
                ha_supp ((k + d : ℕ) : ℝ) v‖ +
              ‖BesselPotentialSpace.inclusion (Nat.cast_le.2 (Nat.zero_le (k + d))) v‖) :=
      fun x₀ hx₀ ↦ ClassicalSymbol.exists_norm_smulLeftCLM_le_quantizeSobolev
        (hell x₀ hx₀) ha_supp (hcs x₀ hx₀) (heq x₀ hx₀) (Nat.cast_le.2 (Nat.zero_le (k + d)))
    choose C0 hC0_nonneg hC0_bd using fun x₀ : {x // x ∈ S} ↦ hpiece x₀.1 x₀.2
    set Csum : ℝ := ∑ x₀ ∈ S.attach, C0 x₀
    have hCsum : 0 ≤ Csum := Finset.sum_nonneg fun x₀ _ ↦ hC0_nonneg x₀
    set K1 : ℝ := ‖(BesselPotentialSpace.smulLeftCLM (k : ℝ) (bumpTwoSchwartz n)).comp
      (reconstructLocal FrmW k i)‖
    set K2 : ℝ := ‖reconstructLocal FrmV 0 i‖
    refine ⟨Csum * max K1 K2, mul_nonneg hCsum (le_trans (norm_nonneg _) (le_max_left _ _)),
      fun u ↦ ?_⟩
    have hui : u.1.ofLp i = ∑ x₀ ∈ S.attach,
        BesselPotentialSpace.smulLeftCLM ((k + d : ℕ) : ℝ) (χ x₀.1)
          (reconstructLocal FrmV (k + d) i u) := by
      rw [← smulLeftCLM_thetaLoc_reconstructLocal FrmV (k + d) i u, ← hsum, smulLeftCLM_sum]
      exact (Finset.sum_attach S fun x₀ ↦
        BesselPotentialSpace.smulLeftCLM ((k + d : ℕ) : ℝ) (χ x₀)
          (reconstructLocal FrmV (k + d) i u)).symm
    have hq_norm :
        ‖(bumpTwoLocalDiffClassicalSymbol FrmV FrmW D i).toSymbol.quantizeSobolev
            ha_supp ((k + d : ℕ) : ℝ) (reconstructLocal FrmV (k + d) i u)‖ ≤
          K1 * ‖diffOpSobolev FrmV FrmW D k u‖ := by
      have hsym_eq :
          (bumpTwoLocalDiffClassicalSymbol FrmV FrmW D i).toSymbol.quantizeSobolev
              ha_supp ((k + d : ℕ) : ℝ) (reconstructLocal FrmV (k + d) i u) =
            (bumpTwoLocalDiffSymbolObj FrmV FrmW D i).quantizeSobolev
              (hasCompactSpatialSupport_bumpTwoLocalDiffSymbolObj FrmV FrmW D i)
              ((k + d : ℕ) : ℝ) (reconstructLocal FrmV (k + d) i u) :=
        DFunLike.congr_fun
          (quantizeSobolev_congr_eq (toSymbol_bumpTwoLocalDiffClassicalSymbol FrmV FrmW D i)
            ha_supp (hasCompactSpatialSupport_bumpTwoLocalDiffSymbolObj FrmV FrmW D i)
            ((k + d : ℕ) : ℝ)) _
      rw [hsym_eq,
        ← norm_bessel_inclusion_eq (by push_cast; ring : (k : ℝ) = ((k + d : ℕ) : ℝ) - (d : ℝ)),
        quantizeSobolev_bumpTwoLocalDiffSymbolObj_eq FrmV FrmW D k i u]
      exact ContinuousLinearMap.le_opNorm
        ((BesselPotentialSpace.smulLeftCLM (k : ℝ) (bumpTwoSchwartz n)).comp
          (reconstructLocal FrmW k i)) (diffOpSobolev FrmV FrmW D k u)
    have hinc_norm :
        ‖BesselPotentialSpace.inclusion (Nat.cast_le.2 (Nat.zero_le (k + d)))
            (reconstructLocal FrmV (k + d) i u)‖ ≤
          K2 * ‖bundleInclusion FrmV (Nat.zero_le (k + d)) u‖ := by
      rw [inclusion_reconstructLocal FrmV (Nat.zero_le (k + d)) i u]
      exact (reconstructLocal FrmV 0 i).le_opNorm _
    calc ‖u.1.ofLp i‖
        ≤ ∑ x₀ ∈ S.attach, ‖BesselPotentialSpace.smulLeftCLM ((k + d : ℕ) : ℝ) (χ x₀.1)
            (reconstructLocal FrmV (k + d) i u)‖ := by rw [hui]; exact norm_sum_le _ _
      _ ≤ ∑ x₀ ∈ S.attach, C0 x₀ *
            (‖(bumpTwoLocalDiffClassicalSymbol FrmV FrmW D i).toSymbol.quantizeSobolev
                ha_supp ((k + d : ℕ) : ℝ) (reconstructLocal FrmV (k + d) i u)‖ +
              ‖BesselPotentialSpace.inclusion (Nat.cast_le.2 (Nat.zero_le (k + d)))
                (reconstructLocal FrmV (k + d) i u)‖) :=
          Finset.sum_le_sum fun x₀ _ ↦ hC0_bd x₀ _
      _ = Csum * (‖(bumpTwoLocalDiffClassicalSymbol FrmV FrmW D i).toSymbol.quantizeSobolev
              ha_supp ((k + d : ℕ) : ℝ) (reconstructLocal FrmV (k + d) i u)‖ +
            ‖BesselPotentialSpace.inclusion (Nat.cast_le.2 (Nat.zero_le (k + d)))
              (reconstructLocal FrmV (k + d) i u)‖) := by rw [← Finset.sum_mul]
      _ ≤ Csum * (K1 * ‖diffOpSobolev FrmV FrmW D k u‖ +
            K2 * ‖bundleInclusion FrmV (Nat.zero_le (k + d)) u‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hq_norm hinc_norm) hCsum
      _ ≤ Csum * (max K1 K2 * ‖diffOpSobolev FrmV FrmW D k u‖ +
            max K1 K2 * ‖bundleInclusion FrmV (Nat.zero_le (k + d)) u‖) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hCsum
          · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
          · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
      _ = Csum * max K1 K2 * (‖diffOpSobolev FrmV FrmW D k u‖ +
            ‖bundleInclusion FrmV (Nat.zero_le (k + d)) u‖) := by ring
  choose Cᵢ hCᵢ_nonneg hCᵢ_bd using hchart
  refine ⟨∑ i : Fin A.card, Cᵢ i, Finset.sum_nonneg fun i _ ↦ hCᵢ_nonneg i, fun u ↦ ?_⟩
  have hsum_le : ‖u‖ ≤ ∑ i : Fin A.card, ‖u.1.ofLp i‖ := by
    have hsq : ‖u‖ ^ 2 ≤ (∑ i : Fin A.card, ‖u.1.ofLp i‖) ^ 2 := by
      change ‖u.1‖ ^ 2 ≤ (∑ i : Fin A.card, ‖u.1.ofLp i‖) ^ 2
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg _
    have hsn : 0 ≤ ∑ i : Fin A.card, ‖u.1.ofLp i‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
    nlinarith [norm_nonneg u]
  calc ‖u‖ ≤ ∑ i : Fin A.card, ‖u.1.ofLp i‖ := hsum_le
    _ ≤ ∑ i : Fin A.card, Cᵢ i * (‖diffOpSobolev FrmV FrmW D k u‖ +
          ‖bundleInclusion FrmV (Nat.zero_le (k + d)) u‖) :=
        Finset.sum_le_sum fun i _ ↦ hCᵢ_bd i u
    _ = (∑ i : Fin A.card, Cᵢ i) * (‖diffOpSobolev FrmV FrmW D k u‖ +
          ‖bundleInclusion FrmV (Nat.zero_le (k + d)) u‖) := by rw [← Finset.sum_mul]

/-- **Global weak elliptic regularity.** If `u ∈ L²(M; V)` and `f ∈ H^k(M; W)` satisfy the weak
equation `⟨D^* t, u⟩ = ⟨t, f⟩` for every smooth section `t`, then `u` lifts to `v ∈ H^{k+d}(M; V)`
satisfying `diffOpSobolev D k v = f`. -/
theorem elliptic_weak_regularity
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) {k : ℕ}
    (u : BundleL2 FrmV) (f : BundleSobolev FrmW k)
    (hweak : ∀ t : ComplexSection I G W,
      inner ℂ (toBundleL2 FrmV (complexifyLinearMap (formalAdjoint FrmV FrmW D).1 t)) u =
        inner ℂ (toBundleL2 FrmW t) (bundleInclusion FrmW (Nat.zero_le k) f)) :
    ∃ v : BundleSobolev FrmV (k + d),
      bundleInclusion FrmV (Nat.zero_le (k + d)) v = u ∧
        diffOpSobolev FrmV FrmW D k v = f := by
  have hchart : ∀ i : Fin A.card,
      ∃ vi : H^{((k + d : ℕ) : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin rV)),
        BesselPotentialSpace.inclusion (Nat.cast_le.2 (Nat.zero_le (k + d))) vi = u.1.ofLp i := by
    intro i
    obtain ⟨S, χ, a, hsum, hcs, hell, heq⟩ := exists_localEllipticPartition FrmV FrmW hD i
    have ha_supp :
        (bumpTwoLocalDiffClassicalSymbol FrmV FrmW D i).toSymbol.HasCompactSpatialSupport := by
      rw [toSymbol_bumpTwoLocalDiffClassicalSymbol]
      exact hasCompactSpatialSupport_bumpTwoLocalDiffSymbolObj FrmV FrmW D i
    set rhs : H^{((k + d : ℕ) : ℝ) - (d : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin rW)) :=
      BesselPotentialSpace.inclusion
        (by push_cast; linarith : ((k + d : ℕ) : ℝ) - (d : ℝ) ≤ (k : ℝ))
        (BesselPotentialSpace.smulLeftCLM (k : ℝ) (bumpTwoSchwartz n) (reconstructLocal FrmW k i f))
    have hquant :
        (bumpTwoLocalDiffClassicalSymbol FrmV FrmW D i).toSymbol.quantizeSobolev
            ha_supp ((0 : ℕ) : ℝ) (reconstructLocal FrmV 0 i u) =
          BesselPotentialSpace.inclusion
            (by push_cast; linarith : ((0 : ℕ) : ℝ) - (d : ℝ) ≤ ((k + d : ℕ) : ℝ) - (d : ℝ))
            rhs := by
      have hsym_eq :
          (bumpTwoLocalDiffClassicalSymbol FrmV FrmW D i).toSymbol.quantizeSobolev
              ha_supp ((0 : ℕ) : ℝ) (reconstructLocal FrmV 0 i u) =
            (bumpTwoLocalDiffSymbolObj FrmV FrmW D i).quantizeSobolev
              (hasCompactSpatialSupport_bumpTwoLocalDiffSymbolObj FrmV FrmW D i)
              ((0 : ℕ) : ℝ) (reconstructLocal FrmV 0 i u) :=
        DFunLike.congr_fun
          (quantizeSobolev_congr_eq (toSymbol_bumpTwoLocalDiffClassicalSymbol FrmV FrmW D i)
            ha_supp (hasCompactSpatialSupport_bumpTwoLocalDiffSymbolObj FrmV FrmW D i)
            ((0 : ℕ) : ℝ)) _
      rw [hsym_eq, quantizeSobolev_bumpTwoLocalDiffSymbolObj_of_weakEq FrmV FrmW D u f hweak i]
      simp only [rhs, BesselPotentialSpace.inclusion_inclusion]
    have hpiece : ∀ x₀ : {x // x ∈ S},
        ∃ w0 : H^{((k + d : ℕ) : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin rV)),
          BesselPotentialSpace.inclusion (Nat.cast_le.2 (Nat.zero_le (k + d))) w0 =
            BesselPotentialSpace.smulLeftCLM ((0 : ℕ) : ℝ) (χ x₀.1)
              (reconstructLocal FrmV 0 i u) := fun x₀ ↦
      ClassicalSymbol.exists_inclusion_eq_smulLeftCLM_of_quantizeSobolev_eq
        (hell x₀.1 x₀.2) ha_supp (hcs x₀.1 x₀.2) (heq x₀.1 x₀.2)
        (Nat.cast_le.2 (Nat.zero_le (k + d))) hquant
    choose w0 hw0 using hpiece
    refine ⟨∑ x₀ ∈ S.attach, w0 x₀, ?_⟩
    rw [map_sum]
    calc ∑ x₀ ∈ S.attach,
            BesselPotentialSpace.inclusion (Nat.cast_le.2 (Nat.zero_le (k + d))) (w0 x₀)
        = ∑ x₀ ∈ S.attach, BesselPotentialSpace.smulLeftCLM ((0 : ℕ) : ℝ) (χ x₀.1)
            (reconstructLocal FrmV 0 i u) := Finset.sum_congr rfl fun x₀ _ ↦ hw0 x₀
      _ = ∑ x₀ ∈ S, BesselPotentialSpace.smulLeftCLM ((0 : ℕ) : ℝ) (χ x₀)
            (reconstructLocal FrmV 0 i u) :=
          Finset.sum_attach S fun x₀ ↦
            BesselPotentialSpace.smulLeftCLM ((0 : ℕ) : ℝ) (χ x₀) (reconstructLocal FrmV 0 i u)
      _ = BesselPotentialSpace.smulLeftCLM ((0 : ℕ) : ℝ) (thetaLocSchwartz A i)
            (reconstructLocal FrmV 0 i u) := by rw [← smulLeftCLM_sum, hsum]
      _ = u.1.ofLp i := smulLeftCLM_thetaLoc_reconstructLocal FrmV 0 i u
  choose vi hvi using hchart
  let v_tup : ChartSobolev A rV (k + d) := chartOfFun A rV (k + d) vi
  have hv_mem : v_tup ∈ bundleSobolevSubmodule FrmV (k + d) := by
    rw [mem_bundleSobolevSubmodule_iff]
    apply PiLp.ext
    intro i
    apply bessel_inclusion_injective (Nat.cast_le.2 (Nat.zero_le (k + d)))
    rw [gluingProj_apply_ofLp, map_sum]
    have hsum : ∑ j : Fin A.card,
        BesselPotentialSpace.inclusion (Nat.cast_le.2 (Nat.zero_le (k + d)))
          (glueMatrix FrmV (k + d) i j (v_tup.ofLp j)) =
        ∑ j : Fin A.card, glueMatrix FrmV 0 i j (u.1.ofLp j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inclusion_glueMatrix FrmV (Nat.zero_le (k + d)) i j, chartOfFun_apply_ofLp, hvi j]
    rw [hsum, ← gluingProj_apply_ofLp, gluingProj_eq_self_of_mem FrmV 0 u, chartOfFun_apply_ofLp,
      hvi i]
  let v : BundleSobolev FrmV (k + d) := ⟨v_tup, hv_mem⟩
  have hv_inc : bundleInclusion FrmV (Nat.zero_le (k + d)) v = u := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    simpa [v, v_tup] using hvi i
  refine ⟨v, hv_inc, ?_⟩
  apply bundleInclusion_injective FrmW (Nat.zero_le k)
  have hinner : ∀ t : ComplexSection I G W,
      inner ℂ (toBundleL2 FrmW t)
          (bundleInclusion FrmW (Nat.zero_le k) (diffOpSobolev FrmV FrmW D k v)) =
        inner ℂ (toBundleL2 FrmW t) (bundleInclusion FrmW (Nat.zero_le k) f) := fun t ↦ by
    rw [bundleInclusion_diffOpSobolev FrmV FrmW D (Nat.zero_le k) v,
      inner_diffOpSobolev_eq_formalAdjoint FrmV FrmW D t,
      bundleInclusion_comp, hv_inc, hweak t]
  have hL : innerSL ℂ (bundleInclusion FrmW (Nat.zero_le k) (diffOpSobolev FrmV FrmW D k v)) =
      innerSL ℂ (bundleInclusion FrmW (Nat.zero_le k) f) :=
    bundleSobolev_clm_ext FrmW 0 fun t ↦ by
      simp only [innerSL_apply_apply]
      rw [← inner_conj_symm (𝕜 := ℂ) _ (toBundleSobolev FrmW 0 t),
        ← inner_conj_symm (𝕜 := ℂ) _ (toBundleSobolev FrmW 0 t)]
      exact congrArg star (hinner t)
  have hdiff : bundleInclusion FrmW (Nat.zero_le k) (diffOpSobolev FrmV FrmW D k v) -
      bundleInclusion FrmW (Nat.zero_le k) f = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).1
    have h0 := DFunLike.congr_fun hL (bundleInclusion FrmW (Nat.zero_le k)
      (diffOpSobolev FrmV FrmW D k v) - bundleInclusion FrmW (Nat.zero_le k) f)
    simp only [innerSL_apply_apply] at h0
    rw [inner_sub_left, h0, sub_self]
  exact sub_eq_zero.1 hdiff

/-- **Global smooth elliptic regularity.** Any weak `L²` solution `D u = g` with smooth `g` is
represented by a smooth complexified section `s` satisfying `D_ℂ s = g`. -/
theorem elliptic_smooth_regularity
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D)
    (u : BundleL2 FrmV) (g : ComplexSection I G W)
    (hweak : ∀ t : ComplexSection I G W,
      inner ℂ (toBundleL2 FrmV (complexifyLinearMap (formalAdjoint FrmV FrmW D).1 t)) u =
        inner ℂ (toBundleL2 FrmW t) (toBundleL2 FrmW g)) :
    ∃ s : ComplexSection I F V, toBundleL2 FrmV s = u ∧ complexifyLinearMap D.1 s = g := by
  have hreg : ∀ k : ℕ, ∃ v : BundleSobolev FrmV k, bundleInclusion FrmV (Nat.zero_le k) v = u := by
    intro k
    have hw : ∀ t : ComplexSection I G W,
        inner ℂ (toBundleL2 FrmV (complexifyLinearMap (formalAdjoint FrmV FrmW D).1 t)) u =
          inner ℂ (toBundleL2 FrmW t)
            (bundleInclusion FrmW (Nat.zero_le k) (toBundleSobolev FrmW k g)) := fun t ↦ by
      simpa only [bundleInclusion_toBundleSobolev] using hweak t
    obtain ⟨v, hv_inc, _⟩ := elliptic_weak_regularity FrmV FrmW hD u (toBundleSobolev FrmW k g) hw
    exact ⟨bundleInclusion FrmV (Nat.le_add_right k d) v, by
      rw [bundleInclusion_comp, hv_inc]⟩
  obtain ⟨s, hs⟩ := exists_toBundleL2_eq_of_forall_lift FrmV u hreg
  refine ⟨s, hs, ?_⟩
  have hEq0 : diffOpSobolev FrmV FrmW D 0 (toBundleSobolev FrmV (0 + d) s) = toBundleL2 FrmW g := by
    obtain ⟨v, hv_inc, hv_op⟩ := elliptic_weak_regularity FrmV FrmW hD u (toBundleL2 FrmW g)
      (fun t ↦ by simpa only [bundleInclusion_toBundleSobolev] using hweak t)
    have hveq : v = toBundleSobolev FrmV (0 + d) s :=
      bundleInclusion_injective FrmV (Nat.zero_le (0 + d)) (by
        rw [hv_inc, bundleInclusion_toBundleSobolev, hs])
    rwa [← hveq]
  rw [diffOpSobolev_toBundleSobolev] at hEq0
  exact toBundleL2_injective FrmW hEq0

/-! ### Formal adjoint involutivity, Fredholmness, and Hodge decomposition -/

omit [BoundarylessManifold I M] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
/-- Involutivity `(D^*)^* = D` of the formal adjoint of a differential operator. -/
theorem formalAdjoint_formalAdjoint
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d) :
    (formalAdjoint FrmW FrmV (formalAdjoint FrmV FrmW D)).1 = D.1 := by
  ext s x
  have h0 : FrmW.realInner
      ((formalAdjoint FrmW FrmV (formalAdjoint FrmV FrmW D)).1 s - D.1 s)
      ((formalAdjoint FrmW FrmV (formalAdjoint FrmV FrmW D)).1 s - D.1 s) = 0 := by
    set diff := (formalAdjoint FrmW FrmV (formalAdjoint FrmV FrmW D)).1 s - D.1 s
    have hall : ∀ t : Cₛ^∞⟮I; G, W⟯, FrmW.realInner diff t = 0 := fun t ↦ by
      have hsub : diff = (formalAdjoint FrmW FrmV (formalAdjoint FrmV FrmW D)).1 s +
          (-1 : ℝ) • D.1 s := by
        simp [diff, sub_eq_add_neg]
      rw [hsub, FrmW.realInner_add_left, FrmW.realInner_smul_left, FrmW.realInner_comm,
        ← realInner_apply_eq_formalAdjoint FrmW FrmV (formalAdjoint FrmV FrmW D) t s,
        FrmV.realInner_comm, ← realInner_apply_eq_formalAdjoint FrmV FrmW D s t]
      ring
    exact hall diff
  have hdiff0 : (formalAdjoint FrmW FrmV (formalAdjoint FrmV FrmW D)).1 s - D.1 s = 0 :=
    (FrmW.realInner_self_eq_zero_iff _).1 h0
  exact congrArg (fun u : Cₛ^∞⟮I; G, W⟯ ↦ u x) (sub_eq_zero.1 hdiff0)

/-- Finite-dimensionality of `ker (diffOpSobolev D 0)` for positive-order elliptic `D`. -/
theorem finiteDimensional_ker_diffOpSobolev_zero
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ} (hd : 1 ≤ d)
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) :
    FiniteDimensional ℂ (LinearMap.ker (diffOpSobolev FrmV FrmW D 0).toLinearMap) := by
  obtain ⟨C, hC0, hC⟩ := elliptic_apriori_estimate FrmV FrmW hD 0
  set K : BundleSobolev FrmV (0 + d) →L[ℂ] BundleL2 FrmV :=
    ((C : ℂ) • ContinuousLinearMap.id ℂ (BundleL2 FrmV)).comp
      (bundleInclusion FrmV (Nat.zero_le (0 + d)))
  have hK : IsCompactOperator K :=
    (isCompactOperator_bundleInclusion FrmV (by omega : 0 < 0 + d)).clm_comp
      ((C : ℂ) • ContinuousLinearMap.id ℂ (BundleL2 FrmV))
  exact (diffOpSobolev FrmV FrmW D 0).finiteDimensional_ker_of_compact_estimate hK fun u ↦ by
    have hKnorm : ‖K u‖ = C * ‖bundleInclusion FrmV (Nat.zero_le (0 + d)) u‖ := by
      simp [K, norm_smul, Real.norm_of_nonneg hC0]
    rw [hKnorm, ← mul_add]
    exact hC u

/-- Closed range of `diffOpSobolev D 0 : H^d(M; V) →L[ℂ] L²(M; W)` for positive-order
elliptic `D`. -/
theorem isClosed_range_diffOpSobolev_zero
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ} (hd : 1 ≤ d)
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) :
    IsClosed (LinearMap.range (diffOpSobolev FrmV FrmW D 0).toLinearMap : Set (BundleL2 FrmW)) := by
  obtain ⟨C, hC0, hC⟩ := elliptic_apriori_estimate FrmV FrmW hD 0
  set K : BundleSobolev FrmV (0 + d) →L[ℂ] BundleL2 FrmV :=
    ((C : ℂ) • ContinuousLinearMap.id ℂ (BundleL2 FrmV)).comp
      (bundleInclusion FrmV (Nat.zero_le (0 + d)))
  have hK : IsCompactOperator K :=
    (isCompactOperator_bundleInclusion FrmV (by omega : 0 < 0 + d)).clm_comp
      ((C : ℂ) • ContinuousLinearMap.id ℂ (BundleL2 FrmV))
  exact (diffOpSobolev FrmV FrmW D 0).isClosed_range_of_compact_estimate hK fun u ↦ by
    have hKnorm : ‖K u‖ = C * ‖bundleInclusion FrmV (Nat.zero_le (0 + d)) u‖ := by
      simp [K, norm_smul, Real.norm_of_nonneg hC0]
    rw [hKnorm, ← mul_add]
    exact hC u

/-- Finite-dimensionality of the smooth complexified kernel `ker D_ℂ`. -/
theorem finiteDimensional_ker_complexify
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ} (hd : 1 ≤ d)
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) :
    FiniteDimensional ℂ (LinearMap.ker (complexifyLinearMap D.1)) := by
  let _ : FiniteDimensional ℂ (LinearMap.ker (diffOpSobolev FrmV FrmW D 0).toLinearMap) :=
    finiteDimensional_ker_diffOpSobolev_zero FrmV FrmW hd hD
  let emb : LinearMap.ker (complexifyLinearMap D.1) →ₗ[ℂ]
      LinearMap.ker (diffOpSobolev FrmV FrmW D 0).toLinearMap :=
    { toFun := fun s ↦ ⟨toBundleSobolev FrmV (0 + d) s.1, by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, diffOpSobolev_toBundleSobolev,
          LinearMap.mem_ker.1 s.2, map_zero]⟩
      map_add' := fun s t ↦ Subtype.ext (map_add _ s.1 t.1)
      map_smul' := fun c s ↦ Subtype.ext (map_smul _ c s.1) }
  exact FiniteDimensional.of_injective emb fun s t hst ↦
    Subtype.ext (toBundleSobolev_injective FrmV (0 + d) (congrArg Subtype.val hst))

/-- The `L²` orthogonal complement of `range (diffOpSobolev D 0)` consists precisely of smooth
elements of `ker (D^*_ℂ)`. -/
theorem mem_orthogonal_range_diffOpSobolev_iff
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (w : BundleL2 FrmW) :
    w ∈ (LinearMap.range (diffOpSobolev FrmV FrmW D 0).toLinearMap)ᗮ ↔
      ∃ t : ComplexSection I G W, toBundleL2 FrmW t = w ∧
        complexifyLinearMap (formalAdjoint FrmV FrmW D).1 t = 0 := by
  constructor
  · intro hw
    have hweak : ∀ s : ComplexSection I F V,
        inner ℂ (toBundleL2 FrmW (complexifyLinearMap
            (formalAdjoint FrmW FrmV (formalAdjoint FrmV FrmW D)).1 s)) w =
          inner ℂ (toBundleL2 FrmV s) (toBundleL2 FrmV 0) := fun s ↦ by
      rw [formalAdjoint_formalAdjoint FrmV FrmW D, map_zero, inner_zero_right]
      have hmem : toBundleL2 FrmW (complexifyLinearMap D.1 s) ∈
          LinearMap.range (diffOpSobolev FrmV FrmW D 0).toLinearMap :=
        ⟨toBundleSobolev FrmV (0 + d) s, by
          change diffOpSobolev FrmV FrmW D 0 (toBundleSobolev FrmV (0 + d) s) = _
          exact diffOpSobolev_toBundleSobolev FrmV FrmW D 0 s⟩
      exact (Submodule.mem_orthogonal _ w).1 hw _ hmem
    exact elliptic_smooth_regularity FrmW FrmV (isElliptic_formalAdjoint FrmV FrmW hD) w 0 hweak
  · rintro ⟨t, rfl, ht⟩
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨u, rfl⟩
    change inner ℂ (diffOpSobolev FrmV FrmW D 0 u) (toBundleL2 FrmW t) = 0
    rw [← inner_conj_symm (diffOpSobolev FrmV FrmW D 0 u),
      inner_diffOpSobolev_eq_formalAdjoint FrmV FrmW D t u, ht, map_zero, inner_zero_left, map_zero]

/-- **Smooth Hodge decomposition**: every `g ∈ Cₛ^∞(M; W_ℂ)` splits as `D_ℂ s + h` with
`D^*_ℂ h = 0`. -/
theorem exists_add_ker_formalAdjoint_eq
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ} (hd : 1 ≤ d)
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (g : ComplexSection I G W) :
    ∃ (s : ComplexSection I F V) (h : ComplexSection I G W),
      complexifyLinearMap (formalAdjoint FrmV FrmW D).1 h = 0 ∧
        complexifyLinearMap D.1 s + h = g := by
  set R : Submodule ℂ (BundleL2 FrmW) := LinearMap.range (diffOpSobolev FrmV FrmW D 0).toLinearMap
  have hR_closed : IsClosed (R : Set (BundleL2 FrmW)) :=
    isClosed_range_diffOpSobolev_zero FrmV FrmW hd hD
  let _ : CompleteSpace R := hR_closed.completeSpace_coe
  obtain ⟨r, hrR, hw_orth⟩ :=
    Submodule.HasOrthogonalProjection.exists_orthogonal (K := R) (toBundleL2 FrmW g)
  obtain ⟨h, hh_eq, hh_ker⟩ :=
    (mem_orthogonal_range_diffOpSobolev_iff FrmV FrmW hD _).1 hw_orth
  obtain ⟨u, hu⟩ := hrR
  have hu_eq : diffOpSobolev FrmV FrmW D 0 u = toBundleL2 FrmW (g - h) := by
    rw [map_sub, hh_eq, sub_sub_cancel]
    exact hu
  have hweak : ∀ t : ComplexSection I G W,
      inner ℂ (toBundleL2 FrmV (complexifyLinearMap (formalAdjoint FrmV FrmW D).1 t))
          (bundleInclusion FrmV (Nat.zero_le (0 + d)) u) =
        inner ℂ (toBundleL2 FrmW t) (toBundleL2 FrmW (g - h)) := fun t ↦ by
    rw [← inner_diffOpSobolev_eq_formalAdjoint FrmV FrmW D t u, hu_eq]
  obtain ⟨s, _, hs_op⟩ := elliptic_smooth_regularity FrmV FrmW hD _ (g - h) hweak
  exact ⟨s, h, hh_ker, by rw [hs_op, sub_add_cancel]⟩

/-- Canonical `ℂ`-linear isomorphism `coker(D_ℂ) ≃ₗ[ℂ] ker(D^*_ℂ)`. -/
def cokerEquivKerFormalAdjoint
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ} (hd : 1 ≤ d)
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) :
    (ComplexSection I G W ⧸ LinearMap.range (complexifyLinearMap D.1)) ≃ₗ[ℂ]
      LinearMap.ker (complexifyLinearMap (formalAdjoint FrmV FrmW D).1) :=
  (LinearEquiv.ofBijective
    ((Submodule.mkQ (LinearMap.range (complexifyLinearMap D.1))).comp
      (LinearMap.ker (complexifyLinearMap (formalAdjoint FrmV FrmW D).1)).subtype)
    ⟨fun h₁ h₂ heq ↦ by
      apply Subtype.ext
      have hmem : h₁.1 - h₂.1 ∈ LinearMap.range (complexifyLinearMap D.1) := by
        have hq : Submodule.Quotient.mk (h₁.1 - h₂.1) =
            (0 : ComplexSection I G W ⧸ LinearMap.range (complexifyLinearMap D.1)) := by
          rw [Submodule.Quotient.mk_sub, sub_eq_zero]
          exact heq
        exact (Submodule.Quotient.mk_eq_zero _).1 hq
      obtain ⟨s, hs⟩ := hmem
      have hker : complexifyLinearMap (formalAdjoint FrmV FrmW D).1 (h₁.1 - h₂.1) = 0 := by
        rw [map_sub, LinearMap.mem_ker.1 h₁.2, LinearMap.mem_ker.1 h₂.2, sub_self]
      have h0 : FrmW.complexInner (h₁.1 - h₂.1) (h₁.1 - h₂.1) = 0 := by
        have h1 : FrmW.complexInner (complexifyLinearMap D.1 s) (h₁.1 - h₂.1) = 0 := by
          rw [complexInner_apply_eq_formalAdjoint FrmV FrmW D s (h₁.1 - h₂.1), hker,
            ← inner_toBundleL2_eq_complexInner, map_zero, inner_zero_right]
        rwa [hs] at h1
      exact sub_eq_zero.1 ((FrmW.complexInner_self_eq_zero_iff _).1 h0),
     fun q ↦ by
      obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨s, h, hh_ker, hsplit⟩ := exists_add_ker_formalAdjoint_eq FrmV FrmW hd hD g
      refine ⟨⟨h, LinearMap.mem_ker.2 hh_ker⟩, ?_⟩
      change Submodule.Quotient.mk h = Submodule.Quotient.mk g
      have hzero : (Submodule.Quotient.mk (complexifyLinearMap D.1 s) :
          ComplexSection I G W ⧸ LinearMap.range (complexifyLinearMap D.1)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 ⟨s, rfl⟩
      rw [← hsplit, Submodule.Quotient.mk_add, hzero, zero_add]⟩).symm

/-- Finite-dimensionality of the smooth complexified cokernel `coker D_ℂ`. -/
theorem finiteDimensional_coker_complexify
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ} (hd : 1 ≤ d)
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) :
    FiniteDimensional ℂ (ComplexSection I G W ⧸ LinearMap.range (complexifyLinearMap D.1)) := by
  let _ := finiteDimensional_ker_complexify FrmW FrmV hd (isElliptic_formalAdjoint FrmV FrmW hD)
  exact (cokerEquivKerFormalAdjoint FrmV FrmW hd hD).symm.finiteDimensional

/-- Analytical index formula `index(D_ℂ) = dim ker(D_ℂ) - dim ker(D^*_ℂ)`. -/
theorem index_complexify_eq_sub_finrank
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ} (hd : 1 ≤ d)
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) :
    LinearMap.index (complexifyLinearMap D.1) =
      (Module.finrank ℂ (LinearMap.ker (complexifyLinearMap D.1)) : ℤ) -
        (Module.finrank ℂ
          (LinearMap.ker (complexifyLinearMap (formalAdjoint FrmV FrmW D).1)) : ℤ) := by
  rw [LinearMap.index_eq_finrank_sub,
    (cokerEquivKerFormalAdjoint FrmV FrmW hd hD).finrank_eq]

end EllipticRegularitySection

end TauCeti
