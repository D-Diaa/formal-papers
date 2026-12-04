/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.EllipticLef.EllipticFrame
public import PaperLib.Geometry.IndexTheory.EllipticOperator
public import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
public import TauCeti.Geometry.Manifold.DifferentialOperator.Coordinates

/-!
# Local Coordinate Expressions for Bundle Differential Operators

Constructs the local coordinate calculus of differential operators over a fixed-point-adapted atlas
`A : FixedPtAtlas` and orthonormal bundle frames `OV : OrthoFrame A F V`, `OW : OrthoFrame A G W`:

1. **Locality, positivity, and coordinate integration by parts**: Grothendieck locality of bundle
   differential operators, faithfulness of the `L²` pairing via `A.atlasIntegral`, and multi-index
   integration by parts on `CoordinateSpace n`.
2. **Chartwise coordinate extraction**: extracts compactly supported smooth coordinate coefficients
   `localCoeff OV OW D i b a α` (`|α| ≤ d`) via `Module.Basis.eq_coordinateOperator_coordinateCoeff`
   and identifies their top-order homogeneous polynomial with `bundlePrincipalSymbol D`.
-/

@[expose] public section

noncomputable section

open Bundle Finset Filter MeasureTheory Metric Module Set Topology
open scoped ContDiff InnerProductSpace Manifold Matrix

namespace TauCeti

open PaperLib.Geometry.IndexTheory

/-- Smooth real-valued functions on `CoordinateSpace n`. -/
abbrev CoordSmooth (n : ℕ) :=
  C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯

/-! ### 1. Locality, `L²` Faithfulness, and Coordinate Integration by Parts -/

section CoordAndLocality

/-- Standard orthonormal basis of `CoordinateSpace n` as a `Module.Basis`. -/
def lefBasis (n : ℕ) : Module.Basis (Fin n) ℝ (CoordinateSpace n) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

theorem coordBasis_def (n : ℕ) :
    lefBasis n = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis := rfl

@[simp]
theorem lefBasis_apply (n : ℕ) (j : Fin n) :
    lefBasis n j = EuclideanSpace.single j (1 : ℝ) := by
  simp [lefBasis]

/-- Coordinate partial derivative derivation `∂_j` on `C^∞(CoordinateSpace n)`. -/
def coordDeriv (n : ℕ) (j : Fin n) :
    Derivation ℝ (CoordSmooth n) (CoordSmooth n) :=
  lineDerivation ℝ (lefBasis n j)

theorem coordDeriv_def (n : ℕ) (j : Fin n) :
    coordDeriv n j = lineDerivation ℝ (lefBasis n j) := rfl

@[simp]
theorem coordDeriv_apply_apply (n : ℕ) (j : Fin n)
    (u : CoordSmooth n) (y : CoordinateSpace n) :
    coordDeriv n j u y = fderiv ℝ u y (EuclideanSpace.single j (1 : ℝ)) := by
  simp [coordDeriv]

theorem commute_coordDeriv (n : ℕ) (i j : Fin n) :
    Commute (coordDeriv n i : Module.End ℝ (CoordSmooth n))
      (coordDeriv n j : Module.End ℝ (CoordSmooth n)) :=
  commute_lineDerivation (lefBasis n i) (lefBasis n j)

/-- Multi-index partial derivative operator `∂^α` on `C^∞(CoordinateSpace n)`. -/
def coordMultiDeriv (n : ℕ) (α : Fin n → ℕ) :
    Module.End ℝ (CoordSmooth n) :=
  multiIndexDeriv (coordDeriv n) (commute_coordDeriv n) α

theorem coordMultiDeriv_def (n : ℕ) (α : Fin n → ℕ) :
    coordMultiDeriv n α =
      multiIndexDeriv (coordDeriv n) (commute_coordDeriv n) α := rfl

@[simp]
theorem coordMultiDeriv_zero (n : ℕ) : coordMultiDeriv n 0 = 1 :=
  multiIndexDeriv_zero _ _

theorem coordMultiDeriv_add_single (n : ℕ) (α : Fin n → ℕ) (j : Fin n) :
    coordMultiDeriv n (α + Pi.single j 1) =
      coordMultiDeriv n α * (coordDeriv n j : Module.End ℝ _) :=
  multiIndexDeriv_add_single _ _ α j

theorem coordMultiDeriv_single_add (n : ℕ) (j : Fin n) (α : Fin n → ℕ) :
    coordMultiDeriv n (Pi.single j 1 + α) =
      (coordDeriv n j : Module.End ℝ _) * coordMultiDeriv n α := by
  rw [coordMultiDeriv_def, multiIndexDeriv_add, multiIndexDeriv_single, pow_one]
  rfl

theorem tsupport_coordDeriv_subset {n : ℕ} (j : Fin n) (u : CoordSmooth n) :
    tsupport (coordDeriv n j u : CoordinateSpace n → ℝ) ⊆ tsupport (u : CoordinateSpace n → ℝ) := by
  intro y hy
  by_contra hnot
  have hzero : (u : CoordinateSpace n → ℝ) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
    notMem_tsupport_iff_eventuallyEq.mp hnot
  have hderiv : ∀ᶠ z in 𝓝 y, coordDeriv n j u z = 0 := by
    filter_upwards [hzero.eventuallyEq_nhds] with z hz
    rw [coordDeriv_apply_apply, hz.fderiv_eq]
    simp
  exact (notMem_tsupport_iff_eventuallyEq.mpr hderiv) hy

private lemma multiIndex_succ_decomp {n k : ℕ} {α : Fin n → ℕ}
    (hk : ∑ j : Fin n, α j = k + 1) :
    ∃ (j : Fin n) (α' : Fin n → ℕ),
      α = α' + Pi.single j 1 ∧ ∑ l : Fin n, α' l = k := by
  have hex : ∃ j : Fin n, 0 < α j := by
    by_contra hnone
    push Not at hnone
    have h0 : ∑ j : Fin n, α j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Nat.eq_zero_of_le_zero (hnone j)
    omega
  obtain ⟨j, hj⟩ := hex
  let α' : Fin n → ℕ := Function.update α j (α j - 1)
  have hαeq : α = α' + Pi.single j 1 := by
    funext l
    by_cases hlj : l = j
    · subst hlj; simp [α']; omega
    · simp [α', hlj]
  have hsum' : ∑ l : Fin n, α' l = k := by
    have h1 : ∑ l : Fin n, (α' + (Pi.single j 1 : Fin n → ℕ)) l =
        (∑ l : Fin n, α' l) + 1 := by
      simp [Finset.sum_add_distrib]
    rw [← hαeq, hk] at h1
    omega
  exact ⟨j, α', hαeq, hsum'⟩

theorem tsupport_coordMultiDeriv_subset {n : ℕ} (α : Fin n → ℕ) (u : CoordSmooth n) :
    tsupport (coordMultiDeriv n α u : CoordinateSpace n → ℝ) ⊆
      tsupport (u : CoordinateSpace n → ℝ) := by
  induction hk : ∑ j : Fin n, α j generalizing α u with
  | zero =>
    have hα0 : α = 0 := funext fun j ↦ (Finset.sum_eq_zero_iff.mp hk) j (Finset.mem_univ j)
    subst hα0
    simp [coordMultiDeriv_zero]
  | succ k ih =>
    obtain ⟨j, α', hαeq, hsum'⟩ := multiIndex_succ_decomp hk
    rw [hαeq, coordMultiDeriv_add_single]
    exact (ih α' (coordDeriv n j u) hsum').trans (tsupport_coordDeriv_subset j u)

theorem hasCompactSupport_coordMultiDeriv {n : ℕ} (α : Fin n → ℕ)
    {u : CoordSmooth n}
    (hu : HasCompactSupport (u : CoordinateSpace n → ℝ)) :
    HasCompactSupport (coordMultiDeriv n α u : CoordinateSpace n → ℝ) :=
  hu.of_isClosed_subset (isClosed_tsupport _) (tsupport_coordMultiDeriv_subset α u)

/-- Single-step integration by parts for `coordDeriv` when the left factor has compact support. -/
theorem integral_coordDeriv_mul_eq_neg {n : ℕ} (j : Fin n)
    (u v : CoordSmooth n)
    (hu : HasCompactSupport (u : CoordinateSpace n → ℝ)) :
    ∫ y, coordDeriv n j u y * v y = -∫ y, u y * coordDeriv n j v y := by
  have huC1 : ContDiff ℝ 1 (u : CoordinateSpace n → ℝ) :=
    (contMDiff_iff_contDiff.mp u.contMDiff).of_le (by simp)
  have hvC1 : ContDiffOn ℝ 1 (v : CoordinateSpace n → ℝ) Set.univ :=
    ((contMDiff_iff_contDiff.mp v.contMDiff).of_le (by simp)).contDiffOn
  obtain ⟨L, hL⟩ := huC1.lipschitzWith_of_hasCompactSupport hu one_ne_zero
  have hibp := integral_lineDeriv_mul_eq_neg_of_contDiffOn (μ := volume) isOpen_univ hvC1 hL hu
    (Set.subset_univ _) (EuclideanSpace.single j (1 : ℝ))
  have hL_eq : ∀ y, lineDeriv ℝ (u : CoordinateSpace n → ℝ) y (EuclideanSpace.single j 1) =
      coordDeriv n j u y := fun y ↦ by
    rw [coordDeriv_apply_apply]
    exact (huC1.differentiable one_ne_zero y).lineDeriv_eq_fderiv
  simpa only [hL_eq, coordDeriv_apply_apply] using hibp

/-- Multi-index integration by parts on `CoordinateSpace n` when the left factor has compact
support. -/
theorem integral_mul_coordMultiDeriv_eq {n : ℕ} (α : Fin n → ℕ)
    (u v : CoordSmooth n)
    (hu : HasCompactSupport (u : CoordinateSpace n → ℝ)) :
    ∫ y, u y * coordMultiDeriv n α v y =
      (-1 : ℝ) ^ (∑ j : Fin n, α j) * ∫ y, coordMultiDeriv n α u y * v y := by
  induction hk : ∑ j : Fin n, α j generalizing α u v with
  | zero =>
    have hα0 : α = 0 := funext fun j ↦ (Finset.sum_eq_zero_iff.mp hk) j (Finset.mem_univ j)
    subst hα0
    simp [coordMultiDeriv_zero]
  | succ k ih =>
    obtain ⟨j, α', hαeq, hsum'⟩ := multiIndex_succ_decomp hk
    rw [hαeq, coordMultiDeriv_add_single]
    have hu' : HasCompactSupport (coordMultiDeriv n α' u : CoordinateSpace n → ℝ) :=
      hasCompactSupport_coordMultiDeriv α' hu
    have hstep2 := integral_coordDeriv_mul_eq_neg j (coordMultiDeriv n α' u) v hu'
    have hcomm : (coordMultiDeriv n α' * (coordDeriv n j : Module.End ℝ (CoordSmooth n))) u =
        (coordDeriv n j) (coordMultiDeriv n α' u) := by
      have h1 : coordMultiDeriv n α' * (coordDeriv n j : Module.End ℝ (CoordSmooth n)) =
          (coordDeriv n j : Module.End ℝ (CoordSmooth n)) * coordMultiDeriv n α' := by
        rw [← coordMultiDeriv_add_single, ← hαeq]
        have h2 : α = Pi.single j 1 + α' := by rw [hαeq, add_comm]
        rw [h2, coordMultiDeriv_single_add]
      rw [h1]
      rfl
    have hstep1' : ∫ y, u y * (coordMultiDeriv n α' (coordDeriv n j v)) y =
        (-1 : ℝ) ^ k * ∫ y, (coordMultiDeriv n α' u) y * (coordDeriv n j v) y := by
      simpa [hsum'] using ih α' u (coordDeriv n j v) hu hsum'
    change ∫ y, u y * (coordMultiDeriv n α' (coordDeriv n j v)) y = _
    rw [hstep1', hcomm, hstep2, pow_succ]
    ring

/-- Action of `coordMultiDeriv n α` on `(y ↦ ⟪ξ, y - y₀⟫) ^ m`: exact formula via descending
factorials, giving `m! * ∏ j, ξ_j^{α_j}` at `y₀` when `|α| = m` and `0` when `|α| < m`. -/
theorem coordMultiDeriv_linear_pow {n : ℕ} (ξ y₀ : CoordinateSpace n) (m : ℕ) (α : Fin n → ℕ)
    (hα : ∑ j : Fin n, α j ≤ m) :
    let g : CoordSmooth n :=
      ⟨fun y ↦ inner ℝ ξ (y - y₀),
        ((innerSL ℝ ξ).contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff⟩
    ∀ y, coordMultiDeriv n α (g ^ m) y =
      ((Nat.descFactorial m (∑ j : Fin n, α j) : ℝ) * ∏ j : Fin n, (ξ.ofLp j) ^ (α j)) *
        (g y) ^ (m - ∑ j : Fin n, α j) := by
  intro g
  have hdg : ∀ (j : Fin n) (y : CoordinateSpace n), coordDeriv n j g y = ξ.ofLp j := by
    intro j y
    rw [coordDeriv_apply_apply]
    have hcomp := (innerSL ℝ ξ).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const y₀)
    change fderiv ℝ (fun z : CoordinateSpace n ↦ inner ℝ ξ (z - y₀)) y
      (EuclideanSpace.single j 1) = ξ.ofLp j
    have hfun : (fun z : CoordinateSpace n ↦ inner ℝ ξ (z - y₀)) =
        (innerSL ℝ ξ) ∘ (fun z : CoordinateSpace n ↦ id z - y₀) := rfl
    rw [hfun, hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, EuclideanSpace.inner_single_right]
    simp
  have hdg_pow : ∀ (j : Fin n) (r : ℕ) (y : CoordinateSpace n),
      coordDeriv n j (g ^ (r + 1)) y = ((r + 1 : ℕ) : ℝ) * ξ.ofLp j * (g y) ^ r := by
    intro j r y
    induction r with
    | zero =>
      simpa [pow_one] using hdg j y
    | succ r ih =>
      rw [pow_succ, (coordDeriv n j).leibniz]
      change (g ^ (r + 1)) y * coordDeriv n j g y + g y * coordDeriv n j (g ^ (r + 1)) y = _
      rw [hdg j y, ih]
      change (g y) ^ (r + 1) * ξ.ofLp j + g y * (((r + 1 : ℕ) : ℝ) * ξ.ofLp j * (g y) ^ r) = _
      push_cast
      ring
  induction hk : ∑ j : Fin n, α j generalizing α with
  | zero =>
    intro y
    have hα0 : α = 0 := funext fun j ↦ (Finset.sum_eq_zero_iff.mp hk) j (Finset.mem_univ j)
    subst hα0
    simp [coordMultiDeriv_zero]
  | succ k ih =>
    intro y
    obtain ⟨j, α', hαeq, hsum'⟩ := multiIndex_succ_decomp hk
    have hle' : ∑ l : Fin n, α' l ≤ m := by omega
    have hcomm : coordMultiDeriv n α (g ^ m) =
        coordDeriv n j (coordMultiDeriv n α' (g ^ m)) := by
      have h2 : α = Pi.single j 1 + α' := by rw [hαeq, add_comm]
      rw [h2, coordMultiDeriv_single_add]
      rfl
    have hfn : coordMultiDeriv n α' (g ^ m) =
        ((Nat.descFactorial m k : ℝ) * ∏ l : Fin n, (ξ.ofLp l) ^ (α' l)) •
          (g ^ (m - k)) := by
      ext z
      simpa [hsum'] using ih α' hle' hsum' z
    rw [hcomm, hfn, (coordDeriv n j).map_smul]
    change ((Nat.descFactorial m k : ℝ) * ∏ l : Fin n, (ξ.ofLp l) ^ (α' l)) *
      coordDeriv n j (g ^ (m - k)) y = _
    have hmk : m - k = (m - (k + 1)) + 1 := by omega
    rw [hmk, hdg_pow j (m - (k + 1)) y]
    have hdesc : (Nat.descFactorial m (k + 1) : ℝ) =
        (Nat.descFactorial m k : ℝ) * ((m - (k + 1) + 1 : ℕ) : ℝ) := by
      have hnat : Nat.descFactorial m (k + 1) = (m - k) * Nat.descFactorial m k :=
        Nat.descFactorial_succ m k
      rw [hnat, hmk, Nat.cast_mul, mul_comm]
    have hprod : (∏ l : Fin n, (ξ.ofLp l) ^ (α l)) =
        (∏ l : Fin n, (ξ.ofLp l) ^ (α' l)) * ξ.ofLp j := by
      rw [hαeq]
      calc ∏ l : Fin n, (ξ.ofLp l) ^ ((α' + (Pi.single j 1 : Fin n → ℕ)) l)
          = ∏ l : Fin n, ((ξ.ofLp l) ^ (α' l) *
              (ξ.ofLp l) ^ ((Pi.single j 1 : Fin n → ℕ) l)) := by
            refine Finset.prod_congr rfl fun l _ ↦ by rw [Pi.add_apply, pow_add]
        _ = (∏ l : Fin n, (ξ.ofLp l) ^ (α' l)) *
              ∏ l : Fin n, (ξ.ofLp l) ^ ((Pi.single j 1 : Fin n → ℕ) l) :=
            Finset.prod_mul_distrib
        _ = (∏ l : Fin n, (ξ.ofLp l) ^ (α' l)) * ξ.ofLp j := by
            congr 1
            rw [Finset.prod_eq_single j]
            · simp
            · intro l _ hlj; simp [hlj]
            · intro h; exact absurd (Finset.mem_univ j) h
    rw [hdesc, hprod]
    ring

/-- Evaluating an `m`-fold commutator with `g` at a point where `g` vanishes reduces to applying
`L` to `g ^ m • s`. -/
theorem smulCommutator_pow_apply_of_vanish {R A M N : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
    [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
    {I : Ideal A} {g : A} (hg : g ∈ I) (L : M →ₗ[R] N) (s : M) :
    ∀ k : ℕ, (smulCommutator R g ^ k) L s - L (g ^ k • s) ∈ I • (⊤ : Submodule A N) := by
  intro k
  induction k generalizing L with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, smulCommutator_apply_apply]
    have h1 := ih (smulCommutator R g L)
    have h2 : smulCommutator R g L (g ^ k • s) = L (g ^ (k + 1) • s) - g • L (g ^ k • s) := by
      rw [smulCommutator_apply_apply, pow_succ', mul_smul]
    have h3 : (smulCommutator R g ^ k) L (g • s) - g • (smulCommutator R g ^ k) L s -
        L (g ^ (k + 1) • s) =
        ((smulCommutator R g ^ k) (smulCommutator R g L) s - smulCommutator R g L (g ^ k • s)) -
          g • L (g ^ k • s) := by
      have hcomm : (smulCommutator R g ^ k) (smulCommutator R g L) s =
          (smulCommutator R g ^ k) L (g • s) - g • (smulCommutator R g ^ k) L s := by
        rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp,
          smulCommutator_apply_apply]
      rw [hcomm, h2]
      abel
    rw [h3]
    exact sub_mem h1 (Submodule.smul_mem_smul hg Submodule.mem_top)

section ManifoldLocality

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]
  [FiniteDimensional ℝ G] [ContMDiffVectorBundle ∞ G W I] in
/-- **Locality of bundle differential operators**: if a smooth section `s` vanishes on a
neighborhood of `x`, then `D s x = 0`. -/
theorem differentialOperator_apply_eq_zero_of_eventuallyEq_zero {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    {s : Cₛ^∞⟮I; F, V⟯} {x : M} (hs : ∀ᶠ z in 𝓝 x, s z = 0) :
    D.1 s x = 0 := by
  obtain ⟨O, hOs, hOopen, hxO⟩ := eventually_nhds_iff.mp hs
  obtain ⟨χ, hχ0, hχ1, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) I
    hOopen.isClosed_compl isClosed_singleton (disjoint_singleton_right.mpr fun h ↦ h hxO)
  have hχx : χ x = 1 := ((eventually_nhdsSet_iff_forall.mp hχ1) x rfl).self_of_nhds
  have h1mχ : (1 - χ : C^∞⟮I, M; ℝ⟯) ∈ smoothVanishingIdeal I x := by
    rw [mem_smoothVanishingIdeal_iff]
    change (1 : ℝ) - χ x = 0
    rw [hχx, sub_self]
  have hfac : ((1 - χ : C^∞⟮I, M; ℝ⟯) ^ (d + 1)) • s = s := by
    ext z
    rw [ContMDiffSection.smul_apply]
    by_cases hz : z ∈ O
    · rw [hOs z hz, smul_zero]
    · have hχz : χ z = 0 := ((eventually_nhdsSet_iff_forall.mp hχ0) z hz).self_of_nhds
      have hval : ((1 - χ : C^∞⟮I, M; ℝ⟯) ^ (d + 1)) z = (1 - χ z) ^ (d + 1) := by
        simp only [ContMDiffMap.coe_pow, Pi.pow_apply, ContMDiffMap.coe_sub, Pi.sub_apply,
          ContMDiffMap.coe_one, Pi.one_apply]
      rw [hval, hχz, sub_zero, one_pow, one_smul]
  have hmem : s ∈ (smoothVanishingIdeal I x) ^ (d + 1) •
      (⊤ : Submodule C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯) := by
    rw [← hfac]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow h1mχ (d + 1)) Submodule.mem_top
  exact apply_eq_zero_of_mem_smoothVanishingIdeal_smul_top
    (apply_mem_smul_top_of_mem_pow_smul_top D.2 (smoothVanishingIdeal I x) hmem)

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]
  [FiniteDimensional ℝ G] [ContMDiffVectorBundle ∞ G W I] in
/-- If two smooth sections agree on a neighborhood of `x`, then `D s₁ x = D s₂ x`. -/
theorem differentialOperator_apply_eq_of_eventuallyEq {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    {s₁ s₂ : Cₛ^∞⟮I; F, V⟯} {x : M} (hs : ∀ᶠ z in 𝓝 x, s₁ z = s₂ z) :
    D.1 s₁ x = D.1 s₂ x := by
  have hsub : ∀ᶠ z in 𝓝 x, (s₁ - s₂) z = 0 := by
    filter_upwards [hs] with z hz
    change s₁ z - s₂ z = 0
    rw [hz, sub_self]
  have h0 := differentialOperator_apply_eq_zero_of_eventuallyEq_zero D hsub
  rw [map_sub] at h0
  exact sub_eq_zero.mp h0

omit [CompactSpace M] [T2Space M] in
/-- Faithfulness of the global `L²` integral pairing on smooth sections: if `∫ ⟨s, s⟩ = 0`, then
`s = 0`. -/
theorem eq_zero_of_atlasIntegral_fiberInner_self_eq_zero {f : M → M} {U : M → Set M}
    (A : FixedPtAtlas I f U) (O : OrthoFrame A F V) {s : Cₛ^∞⟮I; F, V⟯}
    (hzero : A.atlasIntegral (fun x ↦ O.fiberInner x (s x) (s x)) = 0) :
    s = 0 := by
  ext x₀
  by_contra hne
  have hpos_val : 0 < O.fiberInner x₀ (s x₀) (s x₀) :=
    lt_of_le_of_ne (O.fiberInner_self_nonneg x₀ (s x₀))
      (Ne.symm fun h0 ↦ hne (O.fiberInner_self_eq_zero x₀ (s x₀) h0))
  have hex_i : ∃ i : Fin A.m, A.γ i x₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have h0 : ∑ i : Fin A.m, (A.γ i x₀) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hnone i, zero_pow two_ne_zero]
    rw [A.sum_γ_sq] at h0
    exact one_ne_zero h0
  obtain ⟨i₀, hi₀⟩ := hex_i
  have hx₀_dom : x₀ ∈ A.dom i₀ := A.dom_eq i₀ ▸ A.tsupport_γ_subset i₀ (subset_tsupport _ hi₀)
  let y₀ : CoordinateSpace (Module.finrank ℝ E) := A.cmap i₀ x₀
  have hy₀_ball : y₀ ∈ ball 0 (A.radius i₀) := A.cmap_mem_ball_of_mem_dom hx₀_dom
  have hcs_y₀ : A.csymm i₀ y₀ = x₀ :=
    A.csymm_cmap (A.bigDom_subset_closedBigDom i₀ (A.dom_subset_bigDom i₀ hx₀_dom))
  let F_i : Fin A.m → CoordinateSpace (Module.finrank ℝ E) → ℝ := fun i y ↦
    (A.γ i (A.csymm i y)) ^ 2 * A.density i y *
      O.fiberInner (A.csymm i y) (s (A.csymm i y)) (s (A.csymm i y))
  have hF_nn : ∀ i, ∀ y ∈ ball 0 (A.radius i), 0 ≤ F_i i y := fun i y hy ↦ by
    have hr := A.radius_pos i
    have hy2 : y ∈ ball 0 (2 * A.radius i) := ball_subset_ball (by linarith) hy
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (le_of_lt (A.density_pos hy2)))
      (O.fiberInner_self_nonneg _ _)
  have hF_cont : ∀ i, ContinuousOn (F_i i) (ball 0 (A.radius i)) := fun i ↦ by
    have hcs := (A.csymm_eq i ▸
      continuousOn_centeredChartSymm I fun _ hz ↦ A.target_subset_ball i hz).mono
      (ball_subset_ball (by have := A.radius_pos i; linarith))
    have hγ := ((A.γ i).contMDiff.continuous.continuousOn.comp hcs (Set.mapsTo_univ _ _)).pow 2
    have hρ : ContinuousOn (A.density i) (ball 0 (A.radius i)) := fun y hy ↦
      ((A.contDiffAt_density (ball_subset_ball (by have := A.radius_pos i; linarith) hy)
        ).continuousAt).continuousWithinAt
    have hss := ((O.contMDiff_fiberInner s s).continuous.continuousOn.comp hcs
      (Set.mapsTo_univ _ _))
    exact (hγ.mul hρ).mul hss
  have hterm_nn : ∀ i, 0 ≤ ∫ y in ball 0 (A.radius i), F_i i y := fun i ↦
    setIntegral_nonneg measurableSet_ball (hF_nn i)
  have hpos_y₀ : 0 < F_i i₀ y₀ := by
    have hy₀2 : y₀ ∈ ball 0 (2 * A.radius i₀) :=
      ball_subset_ball (by have := A.radius_pos i₀; linarith) hy₀_ball
    dsimp only [F_i]
    rw [hcs_y₀]
    exact mul_pos (mul_pos (sq_pos_of_ne_zero hi₀) (A.density_pos hy₀2)) hpos_val
  have hcont_at : ContinuousAt (F_i i₀) y₀ :=
    (hF_cont i₀).continuousAt (isOpen_ball.mem_nhds hy₀_ball)
  have hmem_nhds : {y | F_i i₀ y₀ / 2 < F_i i₀ y} ∩ ball 0 (A.radius i₀) ∈ 𝓝 y₀ :=
    Filter.inter_mem (hcont_at.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hpos_y₀)))
      (isOpen_ball.mem_nhds hy₀_ball)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hmem_nhds
  have hint_i₀ : IntegrableOn (F_i i₀) (ball 0 (A.radius i₀)) := by
    have hcomp : IsCompact (closedBall (0 : CoordinateSpace (Module.finrank ℝ E)) (A.radius i₀)) :=
      isCompact_closedBall _ _
    have hcont_cb : ContinuousOn (F_i i₀) (closedBall 0 (A.radius i₀)) := by
      have hsub2 : closedBall (0 : CoordinateSpace (Module.finrank ℝ E)) (A.radius i₀) ⊆
          ball 0 (2 * A.radius i₀) :=
        closedBall_subset_ball (by have := A.radius_pos i₀; linarith)
      have hcs := (A.csymm_eq i₀ ▸
        continuousOn_centeredChartSymm I fun _ hz ↦ A.target_subset_ball i₀ hz).mono hsub2
      have hγ := ((A.γ i₀).contMDiff.continuous.continuousOn.comp hcs (Set.mapsTo_univ _ _)).pow 2
      have hρ : ContinuousOn (A.density i₀) (closedBall 0 (A.radius i₀)) := fun y hy ↦
        ((A.contDiffAt_density (hsub2 hy)).continuousAt).continuousWithinAt
      have hss :=
        (O.contMDiff_fiberInner s s).continuous.continuousOn.comp hcs (Set.mapsTo_univ _ _)
      exact (hγ.mul hρ).mul hss
    exact (hcont_cb.integrableOn_compact hcomp).mono_set ball_subset_closedBall
  have hball_le : (F_i i₀ y₀ / 2) * (volume (ball y₀ r)).toReal ≤
      ∫ y in ball 0 (A.radius i₀), F_i i₀ y := by
    have hsub_ball : ball y₀ r ⊆ ball 0 (A.radius i₀) := fun y hy ↦ (hr_sub hy).2
    have h1 : ∫ y in ball y₀ r, (F_i i₀ y₀ / 2) ≤ ∫ y in ball y₀ r, F_i i₀ y := by
      refine setIntegral_mono_on (integrableOn_const (by simp [measure_ball_lt_top.ne]))
        (hint_i₀.mono_set hsub_ball) measurableSet_ball fun y hy ↦ le_of_lt (hr_sub hy).1
    have h2 : ∫ y in ball y₀ r, F_i i₀ y ≤ ∫ y in ball 0 (A.radius i₀), F_i i₀ y :=
      setIntegral_mono_set hint_i₀ (ae_restrict_of_forall_mem measurableSet_ball (hF_nn i₀))
        (Eventually.of_forall hsub_ball)
    have hconst : ∫ _y in ball y₀ r, (F_i i₀ y₀ / 2) =
        (volume (ball y₀ r)).toReal * (F_i i₀ y₀ / 2) := by
      rw [MeasureTheory.integral_const, smul_eq_mul, Measure.real_def, Measure.restrict_apply_univ]
    linarith [h1, h2, hconst]
  have hvol_pos : 0 < (volume (ball y₀ r)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume y₀ hr_pos).ne' measure_ball_lt_top.ne
  have hpos_i₀ : 0 < ∫ y in ball 0 (A.radius i₀), F_i i₀ y :=
    lt_of_lt_of_le (mul_pos (half_pos hpos_y₀) hvol_pos) hball_le
  have hsum_pos : 0 < A.atlasIntegral (fun x ↦ O.fiberInner x (s x) (s x)) := by
    rw [A.atlasIntegral_def]
    have hrew : ∀ i, ∫ y in ball 0 (A.radius i),
        ((A.γ i (A.csymm i y)) ^ 2 * A.density i y) •
          O.fiberInner (A.csymm i y) (s (A.csymm i y)) (s (A.csymm i y)) =
        ∫ y in ball 0 (A.radius i), F_i i y := fun i ↦ rfl
    simp_rw [hrew]
    exact lt_of_lt_of_le hpos_i₀
      (Finset.single_le_sum (fun i _ ↦ hterm_nn i) (Finset.mem_univ i₀))
  linarith

/-- If a smooth continuous function `g : M → ℝ` satisfies `atlasIntegral (h * g) = 0` for all
nonnegative smooth `h : C^∞(M)`, then `g = 0`. -/
theorem eq_zero_of_atlasIntegral_mul_eq_zero {f : M → M} {U : M → Set M}
    (A : FixedPtAtlas I f U) {g : M → ℝ} (hg : Continuous g)
    (hzero : ∀ h : C^∞⟮I, M; ℝ⟯, A.atlasIntegral (fun x ↦ h x * g x) = 0) :
    ∀ x : M, g x = 0 := by
  intro x₀
  by_contra hne
  have hpos : 0 < g x₀ * g x₀ := mul_self_pos.mpr hne
  have hopen : IsOpen {x : M | 0 < g x₀ * g x} :=
    isOpen_lt continuous_const (continuous_const.mul hg)
  have hx₀ : x₀ ∈ {x : M | 0 < g x₀ * g x} := hpos
  obtain ⟨χ, hχ0, hχ1, hχIcc⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) I
    hopen.isClosed_compl isClosed_singleton (disjoint_singleton_right.mpr fun h ↦ h hx₀)
  have hχx₀ : χ x₀ = 1 := ((eventually_nhdsSet_iff_forall.mp hχ1) x₀ rfl).self_of_nhds
  let h : C^∞⟮I, M; ℝ⟯ := ⟨fun x ↦ g x₀ * χ x, contMDiff_const.mul χ.contMDiff⟩
  have hnn : ∀ x : M, 0 ≤ h x * g x := fun x ↦ by
    change 0 ≤ (g x₀ * χ x) * g x
    by_cases hx : x ∈ {z : M | 0 < g x₀ * g z}
    · have h1 : 0 ≤ χ x := (hχIcc x).1
      have h2 : 0 ≤ g x₀ * g x := le_of_lt hx
      nlinarith
    · have hχz : χ x = 0 := ((eventually_nhdsSet_iff_forall.mp hχ0) x hx).self_of_nhds
      simp [hχz]
  have hpos_x₀ : 0 < h x₀ * g x₀ := by
    change 0 < (g x₀ * χ x₀) * g x₀
    rw [hχx₀, mul_one]
    exact hpos
  have hex_i : ∃ i : Fin A.m, A.γ i x₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have h0 : ∑ i : Fin A.m, (A.γ i x₀) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hnone i, zero_pow two_ne_zero]
    rw [A.sum_γ_sq] at h0
    exact one_ne_zero h0
  obtain ⟨i₀, hi₀⟩ := hex_i
  have hx₀_dom : x₀ ∈ A.dom i₀ := A.dom_eq i₀ ▸ A.tsupport_γ_subset i₀ (subset_tsupport _ hi₀)
  let y₀ := A.cmap i₀ x₀
  have hy₀_ball : y₀ ∈ ball 0 (A.radius i₀) := A.cmap_mem_ball_of_mem_dom hx₀_dom
  have hcs_y₀ : A.csymm i₀ y₀ = x₀ :=
    A.csymm_cmap (A.bigDom_subset_closedBigDom i₀ (A.dom_subset_bigDom i₀ hx₀_dom))
  let F_i : Fin A.m → CoordinateSpace (Module.finrank ℝ E) → ℝ := fun i y ↦
    (A.γ i (A.csymm i y)) ^ 2 * A.density i y * (h (A.csymm i y) * g (A.csymm i y))
  have hF_nn : ∀ i, ∀ y ∈ ball 0 (A.radius i), 0 ≤ F_i i y := fun i y hy ↦ by
    have hy2 : y ∈ ball 0 (2 * A.radius i) :=
      ball_subset_ball (by have := A.radius_pos i; linarith) hy
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (le_of_lt (A.density_pos hy2))) (hnn _)
  have hF_cont_cb : ContinuousOn (F_i i₀) (closedBall 0 (A.radius i₀)) := by
    have hsub2 : closedBall (0 : CoordinateSpace (Module.finrank ℝ E)) (A.radius i₀) ⊆
        ball 0 (2 * A.radius i₀) :=
      closedBall_subset_ball (by have := A.radius_pos i₀; linarith)
    have hcs := (A.csymm_eq i₀ ▸
      continuousOn_centeredChartSymm I fun _ hz ↦ A.target_subset_ball i₀ hz).mono hsub2
    have hγ := ((A.γ i₀).contMDiff.continuous.continuousOn.comp hcs (Set.mapsTo_univ _ _)).pow 2
    have hρ : ContinuousOn (A.density i₀) (closedBall 0 (A.radius i₀)) := fun y hy ↦
      ((A.contDiffAt_density (hsub2 hy)).continuousAt).continuousWithinAt
    have hhg := ((h.contMDiff.continuous.mul hg).continuousOn.comp hcs (Set.mapsTo_univ _ _))
    exact (hγ.mul hρ).mul hhg
  have hpos_y₀ : 0 < F_i i₀ y₀ := by
    have hy₀2 : y₀ ∈ ball 0 (2 * A.radius i₀) :=
      ball_subset_ball (by have := A.radius_pos i₀; linarith) hy₀_ball
    dsimp only [F_i]
    rw [hcs_y₀]
    exact mul_pos (mul_pos (sq_pos_of_ne_zero hi₀) (A.density_pos hy₀2)) hpos_x₀
  have hcont_at : ContinuousAt (F_i i₀) y₀ :=
    (hF_cont_cb.mono ball_subset_closedBall).continuousAt (isOpen_ball.mem_nhds hy₀_ball)
  have hmem_nhds : {y | F_i i₀ y₀ / 2 < F_i i₀ y} ∩ ball 0 (A.radius i₀) ∈ 𝓝 y₀ :=
    Filter.inter_mem (hcont_at.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hpos_y₀)))
      (isOpen_ball.mem_nhds hy₀_ball)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hmem_nhds
  have hint_i₀ : IntegrableOn (F_i i₀) (ball 0 (A.radius i₀)) :=
    (hF_cont_cb.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hball_le : (F_i i₀ y₀ / 2) * (volume (ball y₀ r)).toReal ≤
      ∫ y in ball 0 (A.radius i₀), F_i i₀ y := by
    have hsub_ball : ball y₀ r ⊆ ball 0 (A.radius i₀) := fun y hy ↦ (hr_sub hy).2
    have h1 : ∫ y in ball y₀ r, (F_i i₀ y₀ / 2) ≤ ∫ y in ball y₀ r, F_i i₀ y :=
      setIntegral_mono_on (integrableOn_const (by simp [measure_ball_lt_top.ne]))
        (hint_i₀.mono_set hsub_ball) measurableSet_ball fun y hy ↦ le_of_lt (hr_sub hy).1
    have h2 : ∫ y in ball y₀ r, F_i i₀ y ≤ ∫ y in ball 0 (A.radius i₀), F_i i₀ y :=
      setIntegral_mono_set hint_i₀ (ae_restrict_of_forall_mem measurableSet_ball (hF_nn i₀))
        (Eventually.of_forall hsub_ball)
    have hconst : ∫ _y in ball y₀ r, (F_i i₀ y₀ / 2) =
        (volume (ball y₀ r)).toReal * (F_i i₀ y₀ / 2) := by
      rw [MeasureTheory.integral_const, smul_eq_mul, Measure.real_def, Measure.restrict_apply_univ]
    linarith [h1, h2, hconst]
  have hvol_pos : 0 < (volume (ball y₀ r)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume y₀ hr_pos).ne' measure_ball_lt_top.ne
  have hpos_i₀ : 0 < ∫ y in ball 0 (A.radius i₀), F_i i₀ y :=
    lt_of_lt_of_le (mul_pos (half_pos hpos_y₀) hvol_pos) hball_le
  have hsum_pos : 0 < A.atlasIntegral (fun x ↦ h x * g x) := by
    rw [A.atlasIntegral_def]
    exact lt_of_lt_of_le hpos_i₀
      (Finset.single_le_sum (f := fun i ↦ ∫ y in ball 0 (A.radius i), F_i i y)
        (fun i _ ↦ setIntegral_nonneg measurableSet_ball (hF_nn i)) (Finset.mem_univ i₀))
  linarith [hzero h]

end ManifoldLocality

end CoordAndLocality

/-! ### 2. Chartwise Coordinate Extraction and Principal Symbol Matching -/

section LocalCoordinates

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M] [IsManifold I ∞ M]
  {f : M → M} {U : M → Set M} {A : FixedPtAtlas I f U}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]

/-- Helper: lift a smooth function on `CoordinateSpace n` multiplied by a manifold cutoff
supported in `A.dom i` to a smooth function on `M`. -/
def chartLiftScalar (A : FixedPtAtlas I f U) (i : Fin A.m) (χ : C^∞⟮I, M; ℝ⟯)
    (hχ : tsupport (χ : M → ℝ) ⊆ A.dom i) :
    CoordSmooth (Module.finrank ℝ E) →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ where
  toFun u :=
    ⟨fun x ↦ (A.bigDom i).indicator (fun z ↦ χ z * u (A.cmap i z)) x, by
      intro x
      by_cases hx : x ∈ A.bigDom i
      · have hev : (fun z ↦ (A.bigDom i).indicator (fun w ↦ χ w * u (A.cmap i w)) z) =ᶠ[𝓝 x]
            fun z ↦ χ z * u (A.cmap i z) := by
          filter_upwards [(A.isOpen_bigDom i).mem_nhds hx] with z hz
          exact Set.indicator_of_mem hz _
        have hcm : ContMDiffAt I 𝓘(ℝ, CoordinateSpace (Module.finrank ℝ E)) ∞ (A.cmap i) x :=
          A.cmap_eq i ▸ contMDiffAt_centeredChart I (A.bigDom_subset_source i hx)
        exact ((χ.contMDiff x).mul ((u.contMDiff _).comp x hcm)).congr_of_eventuallyEq hev
      · have hnot : x ∉ tsupport (χ : M → ℝ) := fun h ↦ hx (A.dom_subset_bigDom i (hχ h))
        have hev : (fun z ↦ (A.bigDom i).indicator (fun w ↦ χ w * u (A.cmap i w)) z) =ᶠ[𝓝 x]
            fun _ ↦ (0 : ℝ) := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with z hz
          by_cases hzb : z ∈ A.bigDom i
          · rw [Set.indicator_of_mem hzb, show χ z = 0 from hz, zero_mul]
          · rw [Set.indicator_of_notMem hzb]
        exact contMDiffAt_const.congr_of_eventuallyEq hev⟩
  map_add' u₁ u₂ := by
    ext x
    change (A.bigDom i).indicator (fun z ↦ χ z * (u₁ + u₂) (A.cmap i z)) x =
      (A.bigDom i).indicator (fun z ↦ χ z * u₁ (A.cmap i z)) x +
      (A.bigDom i).indicator (fun z ↦ χ z * u₂ (A.cmap i z)) x
    by_cases hx : x ∈ A.bigDom i
    · simp only [Set.indicator_of_mem hx, ContMDiffMap.coe_add, Pi.add_apply, mul_add]
    · simp [Set.indicator_of_notMem hx]
  map_smul' c u := by
    ext x
    change (A.bigDom i).indicator (fun z ↦ χ z * (c • u) (A.cmap i z)) x =
      c * (A.bigDom i).indicator (fun z ↦ χ z * u (A.cmap i z)) x
    by_cases hx : x ∈ A.bigDom i
    · simp only [Set.indicator_of_mem hx, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    · simp [Set.indicator_of_notMem hx]

omit [CompactSpace M] [T2Space M] in
theorem chartLiftScalar_apply (A : FixedPtAtlas I f U) (i : Fin A.m) (χ : C^∞⟮I, M; ℝ⟯)
    (hχ : tsupport (χ : M → ℝ) ⊆ A.dom i) (u : CoordSmooth (Module.finrank ℝ E)) (x : M) :
    chartLiftScalar A i χ hχ u x =
      (A.bigDom i).indicator (fun z ↦ χ z * u (A.cmap i z)) x := rfl

/-- Helper: pull a smooth function on `M` multiplied by a manifold cutoff supported in `A.dom i`
back to a compactly supported smooth function on `CoordinateSpace n`. -/
def chartPullScalar (A : FixedPtAtlas I f U) (i : Fin A.m) (χ : C^∞⟮I, M; ℝ⟯)
    (hχ : tsupport (χ : M → ℝ) ⊆ A.dom i) :
    C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] CoordSmooth (Module.finrank ℝ E) where
  toFun g :=
    ⟨fun y ↦ (ball 0 (A.radius i)).indicator (fun z ↦ χ (A.csymm i z) * g (A.csymm i z)) y, by
      intro y
      by_cases hy : y ∈ ball 0 (A.radius i)
      · have hev : (fun z ↦ (ball 0 (A.radius i)).indicator
            (fun w ↦ χ (A.csymm i w) * g (A.csymm i w)) z) =ᶠ[𝓝 y]
            fun z ↦ χ (A.csymm i z) * g (A.csymm i z) := by
          filter_upwards [isOpen_ball.mem_nhds hy] with z hz
          exact Set.indicator_of_mem hz _
        have hcs : ContMDiffAt 𝓘(ℝ, CoordinateSpace (Module.finrank ℝ E)) I ∞ (A.csymm i) y :=
          A.csymm_eq i ▸ contMDiffAt_centeredChartSymm I isOpen_ball
            (fun _ hz ↦ A.target_subset_domBall i hz) hy
        exact (((χ.contMDiff _).comp y hcs).mul ((g.contMDiff _).comp y hcs)).congr_of_eventuallyEq
          hev
      · by_cases hy2 : y ∈ ball 0 (2 * A.radius i)
        · have hnot_dom : A.csymm i y ∉ A.dom i := fun hdom ↦ by
            have hcmp := A.cmap_mem_ball_of_mem_dom hdom
            rw [A.cmap_csymm (ball_subset_closedBall hy2)] at hcmp
            exact hy hcmp
          have hnot_ts : A.csymm i y ∉ tsupport (χ : M → ℝ) := fun h ↦ hnot_dom (hχ h)
          have hcs_cont : ContinuousAt (A.csymm i) y :=
            (A.csymm_eq i ▸ continuousOn_centeredChartSymm I
              (fun _ hz ↦ A.target_subset_ball i hz)).continuousAt (isOpen_ball.mem_nhds hy2)
          have hev : (fun z ↦ (ball 0 (A.radius i)).indicator
              (fun w ↦ χ (A.csymm i w) * g (A.csymm i w)) z) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
            have hpre := hcs_cont.preimage_mem_nhds (notMem_tsupport_iff_eventuallyEq.mp hnot_ts)
            filter_upwards [hpre] with z hz
            by_cases hzb : z ∈ ball 0 (A.radius i)
            · rw [Set.indicator_of_mem hzb, show χ (A.csymm i z) = 0 from hz, zero_mul]
            · rw [Set.indicator_of_notMem hzb]
          exact contMDiffAt_const.congr_of_eventuallyEq hev
        · have hnot_cl :
              y ∉ closedBall (0 : CoordinateSpace (Module.finrank ℝ E)) (A.radius i) := by
            rw [mem_closedBall_zero_iff]; rw [mem_ball_zero_iff] at hy2
            have hr := A.radius_pos i; linarith
          have hev : (fun z ↦ (ball 0 (A.radius i)).indicator
              (fun w ↦ χ (A.csymm i w) * g (A.csymm i w)) z) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
            filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnot_cl] with z hz
            exact Set.indicator_of_notMem (fun h ↦ hz (ball_subset_closedBall h)) _
          exact contMDiffAt_const.congr_of_eventuallyEq hev⟩
  map_add' g₁ g₂ := by
    ext y
    change (ball 0 (A.radius i)).indicator
        (fun z ↦ χ (A.csymm i z) * (g₁ + g₂) (A.csymm i z)) y =
      (ball 0 (A.radius i)).indicator (fun z ↦ χ (A.csymm i z) * g₁ (A.csymm i z)) y +
      (ball 0 (A.radius i)).indicator (fun z ↦ χ (A.csymm i z) * g₂ (A.csymm i z)) y
    by_cases hy : y ∈ ball 0 (A.radius i)
    · simp only [Set.indicator_of_mem hy, ContMDiffMap.coe_add, Pi.add_apply, mul_add]
    · simp [Set.indicator_of_notMem hy]
  map_smul' c g := by
    ext y
    change (ball 0 (A.radius i)).indicator
        (fun z ↦ χ (A.csymm i z) * (c • g) (A.csymm i z)) y =
      c * (ball 0 (A.radius i)).indicator (fun z ↦ χ (A.csymm i z) * g (A.csymm i z)) y
    by_cases hy : y ∈ ball 0 (A.radius i)
    · simp only [Set.indicator_of_mem hy, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    · simp [Set.indicator_of_notMem hy]

omit [CompactSpace M] [T2Space M] in
theorem chartPullScalar_apply (A : FixedPtAtlas I f U) (i : Fin A.m) (χ : C^∞⟮I, M; ℝ⟯)
    (hχ : tsupport (χ : M → ℝ) ⊆ A.dom i) (g : C^∞⟮I, M; ℝ⟯)
    (y : CoordinateSpace (Module.finrank ℝ E)) :
    chartPullScalar A i χ hχ g y =
      (ball 0 (A.radius i)).indicator (fun z ↦ χ (A.csymm i z) * g (A.csymm i z)) y := rfl

omit [CompactSpace M] [T2Space M] [IsManifold I ∞ M] in
theorem tsupport_ζ_subset_dom (A : FixedPtAtlas I f U) (i : Fin A.m) :
    tsupport (A.ζ i : M → ℝ) ⊆ A.dom i :=
  A.dom_eq i ▸ A.tsupport_ζ_subset i

omit [CompactSpace M] [T2Space M] [IsManifold I ∞ M] in
theorem tsupport_η_subset_dom (A : FixedPtAtlas I f U) (i : Fin A.m) :
    tsupport (A.η i : M → ℝ) ⊆ A.dom i :=
  A.dom_eq i ▸ A.tsupport_η_subset i

/-- Lift a smooth coordinate function `u : C^∞(CoordinateSpace n)` into a global smooth section of
`V` supported in `A.dom i` via `A.ζ i` and `OV.frame i · a`. -/
def chartLiftSection (OV : OrthoFrame A F V) (i : Fin A.m) (a : Fin (Module.finrank ℝ F)) :
    CoordSmooth (Module.finrank ℝ E) →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯ where
  toFun u :=
    let c : Fin (Module.finrank ℝ F) → M → ℝ :=
      fun b x ↦ if b = a then chartLiftScalar A i (A.ζ i) (tsupport_ζ_subset_dom A i) u x else 0
    have hsm : ∀ b, ∀ x ∈ A.bigDom i, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (c b) x := fun b x _ ↦ by
      dsimp only [c]
      split_ifs
      · exact (chartLiftScalar A i (A.ζ i) (tsupport_ζ_subset_dom A i) u).contMDiff x
      · exact contMDiffAt_const
    have hsupp : ∀ b, tsupport (c b) ⊆ A.dom i := fun b ↦ by
      dsimp only [c]
      split_ifs
      · refine (closure_mono ?_).trans (tsupport_ζ_subset_dom A i)
        intro x hx
        simp only [Function.mem_support] at hx ⊢
        rw [chartLiftScalar_apply] at hx
        by_cases hxb : x ∈ A.bigDom i
        · rw [Set.indicator_of_mem hxb] at hx
          exact left_ne_zero_of_mul hx
        · rw [Set.indicator_of_notMem hxb] at hx
          exact absurd rfl hx
      · simp
    ⟨fun x ↦ ∑ b, c b x • OV.frame i x b, OV.contMDiff_section_of_frameCoords hsm hsupp⟩
  map_add' u₁ u₂ := by
    ext x
    change (∑ b, (if b = a then
        chartLiftScalar A i (A.ζ i) (tsupport_ζ_subset_dom A i) (u₁ + u₂) x else 0) •
          OV.frame i x b) =
      (∑ b, (if b = a then
        chartLiftScalar A i (A.ζ i) (tsupport_ζ_subset_dom A i) u₁ x else 0) •
          OV.frame i x b) +
      (∑ b, (if b = a then
        chartLiftScalar A i (A.ζ i) (tsupport_ζ_subset_dom A i) u₂ x else 0) •
          OV.frame i x b)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> simp [map_add, add_smul]
  map_smul' r u := by
    ext x
    change (∑ b, (if b = a then
        chartLiftScalar A i (A.ζ i) (tsupport_ζ_subset_dom A i) (r • u) x else 0) •
          OV.frame i x b) =
      r • (∑ b, (if b = a then
        chartLiftScalar A i (A.ζ i) (tsupport_ζ_subset_dom A i) u x else 0) •
          OV.frame i x b)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> simp [map_smul, smul_smul]

omit [CompactSpace M] [T2Space M] in
theorem chartLiftSection_apply (OV : OrthoFrame A F V) (i : Fin A.m)
    (a : Fin (Module.finrank ℝ F)) (u : CoordSmooth (Module.finrank ℝ E)) (x : M) :
    chartLiftSection OV i a u x =
      (chartLiftScalar A i (A.ζ i) (tsupport_ζ_subset_dom A i) u x) • OV.frame i x a := by
  change (∑ b, (if b = a then
      chartLiftScalar A i (A.ζ i) (tsupport_ζ_subset_dom A i) u x else 0) •
    OV.frame i x b) = _
  simp

/-- Pull a smooth section of `W` back to a compactly supported smooth coordinate function on
`CoordinateSpace n` via cutoff `χ` (`tsupport χ ⊆ A.dom i`) and `OW.frameCoord i · b`. -/
def chartPullSection (OW : OrthoFrame A G W) (i : Fin A.m) (χ : C^∞⟮I, M; ℝ⟯)
    (hχ : tsupport (χ : M → ℝ) ⊆ A.dom i) (b : Fin (Module.finrank ℝ G)) :
    Cₛ^∞⟮I; G, W⟯ →ₗ[ℝ] CoordSmooth (Module.finrank ℝ E) where
  toFun t :=
    ⟨fun y ↦ (ball 0 (A.radius i)).indicator
        (fun z ↦ χ (A.csymm i z) * OW.frameCoord i (A.csymm i z) b (t (A.csymm i z))) y, by
      intro y
      by_cases hy : y ∈ ball 0 (A.radius i)
      · have hev : (fun z ↦ (ball 0 (A.radius i)).indicator
            (fun w ↦ χ (A.csymm i w) * OW.frameCoord i (A.csymm i w) b (t (A.csymm i w))) z)
            =ᶠ[𝓝 y]
            fun z ↦ χ (A.csymm i z) * OW.frameCoord i (A.csymm i z) b (t (A.csymm i z)) := by
          filter_upwards [isOpen_ball.mem_nhds hy] with z hz
          exact Set.indicator_of_mem hz _
        have hcs : ContMDiffAt 𝓘(ℝ, CoordinateSpace (Module.finrank ℝ E)) I ∞ (A.csymm i) y :=
          A.csymm_eq i ▸ contMDiffAt_centeredChartSymm I isOpen_ball
            (fun _ hz ↦ A.target_subset_domBall i hz) hy
        have hxbig : A.csymm i y ∈ A.bigDom i :=
          A.dom_subset_bigDom i (by rw [A.dom_eq, A.csymm_eq]; exact ⟨y, hy, rfl⟩)
        have hfc := OW.contMDiffAt_frameCoord_section t hxbig b
        exact (((χ.contMDiff _).comp y hcs).mul (hfc.comp y hcs)).congr_of_eventuallyEq hev
      · by_cases hy2 : y ∈ ball 0 (2 * A.radius i)
        · have hnot_dom : A.csymm i y ∉ A.dom i := fun hdom ↦ by
            have hcmp := A.cmap_mem_ball_of_mem_dom hdom
            rw [A.cmap_csymm (ball_subset_closedBall hy2)] at hcmp
            exact hy hcmp
          have hnot_ts : A.csymm i y ∉ tsupport (χ : M → ℝ) := fun h ↦ hnot_dom (hχ h)
          have hcs_cont : ContinuousAt (A.csymm i) y :=
            (A.csymm_eq i ▸ continuousOn_centeredChartSymm I
              (fun _ hz ↦ A.target_subset_ball i hz)).continuousAt (isOpen_ball.mem_nhds hy2)
          have hev : (fun z ↦ (ball 0 (A.radius i)).indicator
              (fun w ↦ χ (A.csymm i w) * OW.frameCoord i (A.csymm i w) b (t (A.csymm i w))) z)
              =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
            have hpre := hcs_cont.preimage_mem_nhds (notMem_tsupport_iff_eventuallyEq.mp hnot_ts)
            filter_upwards [hpre] with z hz
            by_cases hzb : z ∈ ball 0 (A.radius i)
            · rw [Set.indicator_of_mem hzb, show χ (A.csymm i z) = 0 from hz, zero_mul]
            · rw [Set.indicator_of_notMem hzb]
          exact contMDiffAt_const.congr_of_eventuallyEq hev
        · have hnot_cl :
              y ∉ closedBall (0 : CoordinateSpace (Module.finrank ℝ E)) (A.radius i) := by
            rw [mem_closedBall_zero_iff]; rw [mem_ball_zero_iff] at hy2
            have hr := A.radius_pos i; linarith
          have hev : (fun z ↦ (ball 0 (A.radius i)).indicator
              (fun w ↦ χ (A.csymm i w) * OW.frameCoord i (A.csymm i w) b (t (A.csymm i w))) z)
              =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
            filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnot_cl] with z hz
            exact Set.indicator_of_notMem (fun h ↦ hz (ball_subset_closedBall h)) _
          exact contMDiffAt_const.congr_of_eventuallyEq hev⟩
  map_add' t₁ t₂ := by
    ext y
    change (ball 0 (A.radius i)).indicator
        (fun z ↦ χ (A.csymm i z) * OW.frameCoord i (A.csymm i z) b ((t₁ + t₂) (A.csymm i z))) y =
      (ball 0 (A.radius i)).indicator
        (fun z ↦ χ (A.csymm i z) * OW.frameCoord i (A.csymm i z) b (t₁ (A.csymm i z))) y +
      (ball 0 (A.radius i)).indicator
        (fun z ↦ χ (A.csymm i z) * OW.frameCoord i (A.csymm i z) b (t₂ (A.csymm i z))) y
    by_cases hy : y ∈ ball 0 (A.radius i)
    · simp only [Set.indicator_of_mem hy, ContMDiffSection.coe_add, Pi.add_apply, map_add, mul_add]
    · simp [Set.indicator_of_notMem hy]
  map_smul' c t := by
    ext y
    change (ball 0 (A.radius i)).indicator
        (fun z ↦ χ (A.csymm i z) * OW.frameCoord i (A.csymm i z) b ((c • t) (A.csymm i z))) y =
      c * (ball 0 (A.radius i)).indicator
        (fun z ↦ χ (A.csymm i z) * OW.frameCoord i (A.csymm i z) b (t (A.csymm i z))) y
    by_cases hy : y ∈ ball 0 (A.radius i)
    · simp only [Set.indicator_of_mem hy, ContMDiffSection.coe_smul, Pi.smul_apply, map_smul,
        smul_eq_mul]
      ring
    · simp [Set.indicator_of_notMem hy]

theorem chartPullSection_apply (OW : OrthoFrame A G W) (i : Fin A.m) (χ : C^∞⟮I, M; ℝ⟯)
    (hχ : tsupport (χ : M → ℝ) ⊆ A.dom i) (b : Fin (Module.finrank ℝ G))
    (t : Cₛ^∞⟮I; G, W⟯) (y : CoordinateSpace (Module.finrank ℝ E)) :
    chartPullSection OW i χ hχ b t y =
      (ball 0 (A.radius i)).indicator
        (fun z ↦ χ (A.csymm i z) * OW.frameCoord i (A.csymm i z) b (t (A.csymm i z))) y := rfl

/-- The localized coordinate operator `L_{i,b,a} : C^∞(ℝⁿ) → C^∞(ℝⁿ)` of `D` in chart `i`
with frame indices `(a, b)`, weighted on the output by `A.η i` and on the input by `A.ζ i`. -/
def localOp (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.m) (b : Fin (Module.finrank ℝ G)) (a : Fin (Module.finrank ℝ F)) :
    CoordSmooth (Module.finrank ℝ E) →ₗ[ℝ] CoordSmooth (Module.finrank ℝ E) :=
  (chartPullSection OW i (A.η i) (tsupport_η_subset_dom A i) b).comp
    (D.1.comp (chartLiftSection OV i a))

theorem localOp_apply (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.m) (b : Fin (Module.finrank ℝ G)) (a : Fin (Module.finrank ℝ F))
    (u : CoordSmooth (Module.finrank ℝ E)) :
    localOp OV OW D i b a u =
      chartPullSection OW i (A.η i) (tsupport_η_subset_dom A i) b
        (D.1 (chartLiftSection OV i a u)) := rfl

/-- Auxiliary cutoff `θ_i = 1` near `tsupport (A.ζ i)` supported in `A.dom i`, used to transport
scalar commutators between `C^∞(CoordinateSpace n)` and `C^∞(M)`. -/
private theorem exists_zeta_envelope (A : FixedPtAtlas I f U) (i : Fin A.m) :
    ∃ θ : C^∞⟮I, M; ℝ⟯,
      (∀ᶠ x in 𝓝ˢ (tsupport (A.ζ i : M → ℝ)), θ x = 1) ∧ tsupport (θ : M → ℝ) ⊆ A.dom i := by
  obtain ⟨θ, h0, h1, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) I
    (A.isOpen_dom i).isClosed_compl (isClosed_tsupport (A.ζ i : M → ℝ))
    (Set.disjoint_compl_left_iff_subset.mpr (tsupport_ζ_subset_dom A i))
  refine ⟨θ, h1, ?_⟩
  intro x hx
  by_contra hnot
  exact (notMem_tsupport_iff_eventuallyEq.mpr ((eventually_nhdsSet_iff_forall.mp h0) x hnot)) hx

/-- Commutator compatibility: conjugating a manifold linear map `P` by `chartLiftSection` and
`chartPullSection` intertwines `smulCommutator ℝ g` with
`smulCommutator ℝ (chartLiftScalar θ g)`. -/
private theorem smulCommutator_conj_local (OV : OrthoFrame A F V) (OW : OrthoFrame A G W)
    (i : Fin A.m) (b : Fin (Module.finrank ℝ G)) (a : Fin (Module.finrank ℝ F))
    (θ : C^∞⟮I, M; ℝ⟯) (hθ1 : ∀ᶠ x in 𝓝ˢ (tsupport (A.ζ i : M → ℝ)), θ x = 1)
    (hθsupp : tsupport (θ : M → ℝ) ⊆ A.dom i)
    (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯)
    (g : CoordSmooth (Module.finrank ℝ E)) :
    smulCommutator ℝ g ((chartPullSection OW i (A.η i) (tsupport_η_subset_dom A i) b).comp
      (P.comp (chartLiftSection OV i a))) =
    (chartPullSection OW i (A.η i) (tsupport_η_subset_dom A i) b).comp
      ((smulCommutator ℝ (chartLiftScalar A i θ hθsupp g) P).comp
        (chartLiftSection OV i a)) := by
  have hθ_on_ζ : ∀ x, A.ζ i x ≠ 0 → θ x = 1 := fun x hx ↦
    ((eventually_nhdsSet_iff_forall.mp hθ1) x (subset_tsupport _ hx)).self_of_nhds
  have hθ_on_η : ∀ x, A.η i x ≠ 0 → θ x = 1 := fun x hx ↦ by
    have hζ1 : A.ζ i x = 1 := ((eventually_nhdsSet_iff_forall.mp (A.ζ_eq_one_nhds i)) x
      (subset_tsupport _ hx)).self_of_nhds
    exact hθ_on_ζ x (by rw [hζ1]; exact one_ne_zero)
  have hlift : ∀ u, chartLiftSection OV i a (g • u) =
      (chartLiftScalar A i θ hθsupp g) • chartLiftSection OV i a u := fun u ↦ by
    ext x
    rw [ContMDiffSection.smul_apply, chartLiftSection_apply, chartLiftSection_apply, smul_smul]
    congr 1
    simp only [chartLiftScalar_apply]
    by_cases hxb : x ∈ A.bigDom i
    · rw [Set.indicator_of_mem hxb, Set.indicator_of_mem hxb, Set.indicator_of_mem hxb]
      by_cases hζ : A.ζ i x = 0
      · simp [hζ]
      · rw [hθ_on_ζ x hζ, one_mul]
        change A.ζ i x * (g (A.cmap i x) * u (A.cmap i x)) = _
        ring
    · simp [Set.indicator_of_notMem hxb]
  have hpull : ∀ t, chartPullSection OW i (A.η i) (tsupport_η_subset_dom A i) b
        ((chartLiftScalar A i θ hθsupp g) • t) =
      g • chartPullSection OW i (A.η i) (tsupport_η_subset_dom A i) b t := fun t ↦ by
    ext y
    change chartPullSection OW i (A.η i) (tsupport_η_subset_dom A i) b
        ((chartLiftScalar A i θ hθsupp g) • t) y =
      g y * chartPullSection OW i (A.η i) (tsupport_η_subset_dom A i) b t y
    rw [chartPullSection_apply, chartPullSection_apply]
    by_cases hy : y ∈ ball 0 (A.radius i)
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, ContMDiffSection.smul_apply,
        map_smul, smul_eq_mul]
      by_cases hη : A.η i (A.csymm i y) = 0
      · simp [hη]
      · have hxbig : A.csymm i y ∈ A.bigDom i :=
          A.dom_subset_bigDom i (by rw [A.dom_eq, A.csymm_eq]; exact ⟨y, hy, rfl⟩)
        have hy2 : y ∈ closedBall 0 (2 * A.radius i) :=
          ball_subset_closedBall (ball_subset_ball (by have := A.radius_pos i; linarith) hy)
        rw [chartLiftScalar_apply, Set.indicator_of_mem hxbig, hθ_on_η _ hη, one_mul,
          A.cmap_csymm hy2]
        ring
    · simp [Set.indicator_of_notMem hy]
  ext u y
  simp only [smulCommutator_apply_apply, LinearMap.comp_apply]
  rw [hlift u, map_sub, hpull (P (chartLiftSection OV i a u))]

/-- `localOp OV OW D i b a` is a differential operator of order at most `d` on
`C^∞(CoordinateSpace n)`. -/
theorem localOp_mem_differentialOperators (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.m) (b : Fin (Module.finrank ℝ G)) (a : Fin (Module.finrank ℝ F)) :
    localOp OV OW D i b a ∈
      differentialOperators ℝ (CoordSmooth (Module.finrank ℝ E))
        (CoordSmooth (Module.finrank ℝ E)) (CoordSmooth (Module.finrank ℝ E)) d := by
  obtain ⟨θ, hθ1, hθsupp⟩ := exists_zeta_envelope A i
  have hgen : ∀ (k : ℕ) (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯),
      P ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ k →
      (chartPullSection OW i (A.η i) (tsupport_η_subset_dom A i) b).comp
        (P.comp (chartLiftSection OV i a)) ∈
      differentialOperators ℝ (CoordSmooth (Module.finrank ℝ E))
        (CoordSmooth (Module.finrank ℝ E)) (CoordSmooth (Module.finrank ℝ E)) k := by
    intro k
    induction k with
    | zero =>
      intro P hP
      rw [mem_differentialOperators_zero_iff_smulCommutator] at hP ⊢
      intro g
      rw [smulCommutator_conj_local OV OW i b a θ hθ1 hθsupp P g, hP]
      ext u y; simp
    | succ k ih =>
      intro P hP
      rw [mem_differentialOperators_succ_iff] at hP ⊢
      intro g
      rw [smulCommutator_conj_local OV OW i b a θ hθ1 hθsupp P g]
      exact ih _ (hP _)
  exact hgen d D.1 D.2

/-- Smooth compactly supported coordinate coefficients of `D` in chart `i` with orthonormal frames
`(OV, OW)`. -/
def localCoeff (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.m) (b : Fin (Module.finrank ℝ G)) (a : Fin (Module.finrank ℝ F))
    (α : Fin (Module.finrank ℝ E) → ℕ) : CoordSmooth (Module.finrank ℝ E) :=
  coordinateCoeff (lefBasis (Module.finrank ℝ E)).smoothCoord (localOp OV OW D i b a) α

theorem localCoeff_def (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.m) (b : Fin (Module.finrank ℝ G)) (a : Fin (Module.finrank ℝ F))
    (α : Fin (Module.finrank ℝ E) → ℕ) :
    localCoeff OV OW D i b a α =
      coordinateCoeff (lefBasis (Module.finrank ℝ E)).smoothCoord (localOp OV OW D i b a) α :=
  rfl

/-- Exact coordinate formula for `localOp OV OW D i b a`. -/
theorem localOp_eq_sum_localCoeff (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.m) (b : Fin (Module.finrank ℝ G)) (a : Fin (Module.finrank ℝ F))
    (u : CoordSmooth (Module.finrank ℝ E))
    (y : CoordinateSpace (Module.finrank ℝ E)) :
    localOp OV OW D i b a u y =
      ∑ k ∈ Finset.range (d + 1), ∑ α ∈ Finset.piAntidiag Finset.univ k,
        localCoeff OV OW D i b a α y * coordMultiDeriv (Module.finrank ℝ E) α u y := by
  have heq := (lefBasis (Module.finrank ℝ E)).eq_coordinateOperator_coordinateCoeff
    (localOp_mem_differentialOperators OV OW D i b a)
  have h1 := congrArg (fun L ↦ L u y) heq
  rw [coordinateOperator_apply] at h1
  rw [h1]
  simp only [ContMDiffMap.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  change ((coordMultiDeriv (Module.finrank ℝ E) α) u) y * localCoeff OV OW D i b a α y = _
  exact mul_comm _ _

/-- Every `localCoeff` vanishes outside `ball 0 (A.radius i)` and whenever
`A.η i (A.csymm i y) = 0`, and therefore has compact support contained in `ball 0 (A.radius i)`. -/
theorem localCoeff_eq_zero_of_not_mem_ball (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.m) (b : Fin (Module.finrank ℝ G)) (a : Fin (Module.finrank ℝ F))
    (α : Fin (Module.finrank ℝ E) → ℕ) {y : CoordinateSpace (Module.finrank ℝ E)}
    (hy : y ∉ ball 0 (A.radius i)) :
    localCoeff OV OW D i b a α y = 0 := by
  rw [localCoeff_def, coordinateCoeff_def]
  have h0 : ∀ γ : Fin (Module.finrank ℝ E) → ℕ, localOp OV OW D i b a
      (∏ j, (lefBasis (Module.finrank ℝ E)).smoothCoord j ^ γ j) y = 0 := fun γ ↦ by
    rw [localOp_apply, chartPullSection_apply, Set.indicator_of_notMem hy]
  simp [ContMDiffMap.coe_smul, ContMDiffMap.coe_sum, ContMDiffMap.coe_mul, h0]

theorem localCoeff_eq_zero_of_η_eq_zero (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.m) (b : Fin (Module.finrank ℝ G)) (a : Fin (Module.finrank ℝ F))
    (α : Fin (Module.finrank ℝ E) → ℕ) {y : CoordinateSpace (Module.finrank ℝ E)}
    (hη : A.η i (A.csymm i y) = 0) :
    localCoeff OV OW D i b a α y = 0 := by
  rw [localCoeff_def, coordinateCoeff_def]
  have h0 : ∀ γ : Fin (Module.finrank ℝ E) → ℕ, localOp OV OW D i b a
      (∏ j, (lefBasis (Module.finrank ℝ E)).smoothCoord j ^ γ j) y = 0 := fun γ ↦ by
    rw [localOp_apply, chartPullSection_apply]
    by_cases hy : y ∈ ball 0 (A.radius i)
    · rw [Set.indicator_of_mem hy, hη, zero_mul]
    · rw [Set.indicator_of_notMem hy]
  simp [ContMDiffMap.coe_smul, ContMDiffMap.coe_sum, ContMDiffMap.coe_mul, h0]

theorem tsupport_localCoeff_subset_ball (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.m) (b : Fin (Module.finrank ℝ G)) (a : Fin (Module.finrank ℝ F))
    (α : Fin (Module.finrank ℝ E) → ℕ) :
    tsupport (localCoeff OV OW D i b a α : CoordinateSpace (Module.finrank ℝ E) → ℝ) ⊆
      ball 0 (A.radius i) := by
  intro y hy
  by_contra hnot
  by_cases hy2 : y ∈ ball 0 (2 * A.radius i)
  · have hnot_dom : A.csymm i y ∉ A.dom i := fun hdom ↦ by
      have hcmp := A.cmap_mem_ball_of_mem_dom hdom
      rw [A.cmap_csymm (ball_subset_closedBall hy2)] at hcmp
      exact hnot hcmp
    have hnot_ts : A.csymm i y ∉ tsupport (A.η i : M → ℝ) := fun h ↦
      hnot_dom (A.dom_eq i ▸ A.tsupport_η_subset i h)
    have hcs_cont : ContinuousAt (A.csymm i) y :=
      (A.csymm_eq i ▸ continuousOn_centeredChartSymm I
        (fun _ hz ↦ A.target_subset_ball i hz)).continuousAt (isOpen_ball.mem_nhds hy2)
    have hev : ∀ᶠ z in 𝓝 y, localCoeff OV OW D i b a α z = 0 := by
      filter_upwards [hcs_cont.preimage_mem_nhds (notMem_tsupport_iff_eventuallyEq.mp hnot_ts)]
        with z hz
      exact localCoeff_eq_zero_of_η_eq_zero OV OW D i b a α hz
    exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hy
  · have hnot_cl : y ∉ closedBall (0 : CoordinateSpace (Module.finrank ℝ E)) (A.radius i) := by
      rw [mem_closedBall_zero_iff]; rw [mem_ball_zero_iff] at hy2
      have hr := A.radius_pos i; linarith
    have hev : ∀ᶠ z in 𝓝 y, localCoeff OV OW D i b a α z = 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnot_cl] with z hz
      exact localCoeff_eq_zero_of_not_mem_ball OV OW D i b a α
        (fun h ↦ hz (ball_subset_closedBall h))
    exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hy

theorem hasCompactSupport_localCoeff (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.m) (b : Fin (Module.finrank ℝ G)) (a : Fin (Module.finrank ℝ F))
    (α : Fin (Module.finrank ℝ E) → ℕ) :
    HasCompactSupport
      (localCoeff OV OW D i b a α : CoordinateSpace (Module.finrank ℝ E) → ℝ) :=
  (isCompact_closedBall (0 : CoordinateSpace (Module.finrank ℝ E)) (A.radius i)).of_isClosed_subset
    (isClosed_tsupport _) ((tsupport_localCoeff_subset_ball OV OW D i b a α).trans
      ball_subset_closedBall)

/-- **Exact coordinate action of `D` on any global section `s`**: on chart `i`, the `A.η i`-weighted
local frame coordinates of `D s` equal `∑_a ∑_{|α| ≤ d} localCoeff * ∂^α (s_loc_ζ)`. -/
theorem chartPullSection_apply_D_eq_sum (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.m) (b : Fin (Module.finrank ℝ G)) (s : Cₛ^∞⟮I; F, V⟯)
    (y : CoordinateSpace (Module.finrank ℝ E)) :
    chartPullSection OW i (A.η i) (tsupport_η_subset_dom A i) b (D.1 s) y =
      ∑ a : Fin (Module.finrank ℝ F), ∑ k ∈ Finset.range (d + 1),
        ∑ α ∈ Finset.piAntidiag Finset.univ k,
          localCoeff OV OW D i b a α y *
            coordMultiDeriv (Module.finrank ℝ E) α
              (chartPullSection OV i (A.ζ i) (tsupport_ζ_subset_dom A i) a s) y := by
  have hsum_op :
      ∑ a : Fin (Module.finrank ℝ F), ∑ k ∈ Finset.range (d + 1),
        ∑ α ∈ Finset.piAntidiag Finset.univ k,
          localCoeff OV OW D i b a α y *
            coordMultiDeriv (Module.finrank ℝ E) α
              (chartPullSection OV i (A.ζ i) (tsupport_ζ_subset_dom A i) a s) y =
      chartPullSection OW i (A.η i) (tsupport_η_subset_dom A i) b
        (D.1 (∑ a : Fin (Module.finrank ℝ F),
          chartLiftSection OV i a
            (chartPullSection OV i (A.ζ i) (tsupport_ζ_subset_dom A i) a s))) y := by
    simp_rw [← localOp_eq_sum_localCoeff, localOp_apply]
    rw [map_sum, map_sum, ContMDiffMap.coe_sum, Finset.sum_apply]
  rw [hsum_op]
  by_cases hy : y ∈ ball 0 (A.radius i)
  · by_cases hη : A.η i (A.csymm i y) = 0
    · rw [chartPullSection_apply, chartPullSection_apply, Set.indicator_of_mem hy,
        Set.indicator_of_mem hy, hη, zero_mul, zero_mul]
    · rw [chartPullSection_apply, chartPullSection_apply, Set.indicator_of_mem hy,
        Set.indicator_of_mem hy]
      congr 2
      refine differentialOperator_apply_eq_of_eventuallyEq D ?_
      have hx_ts : A.csymm i y ∈ tsupport (A.η i : M → ℝ) := subset_tsupport _ hη
      have hζ1 : ∀ᶠ z in 𝓝 (A.csymm i y), A.ζ i z = 1 :=
        (eventually_nhdsSet_iff_forall.mp (A.ζ_eq_one_nhds i)) _ hx_ts
      have hx_dom : A.csymm i y ∈ A.dom i := by
        rw [A.dom_eq, A.csymm_eq]; exact ⟨y, hy, rfl⟩
      filter_upwards [hζ1, (A.isOpen_dom i).mem_nhds hx_dom] with z hzζ hzdom
      have hzbig : z ∈ A.bigDom i := A.dom_subset_bigDom i hzdom
      have hcmp_ball : A.cmap i z ∈ ball 0 (A.radius i) := A.cmap_mem_ball_of_mem_dom hzdom
      have hcs_cmp : A.csymm i (A.cmap i z) = z :=
        A.csymm_cmap (A.bigDom_subset_closedBigDom i hzbig)
      have hsum_eval : ∀ (S : Finset (Fin (Module.finrank ℝ F)))
          (g : Fin (Module.finrank ℝ F) → Cₛ^∞⟮I; F, V⟯),
          (∑ a ∈ S, g a) z = ∑ a ∈ S, g a z := fun S g ↦ by
        classical
        induction S using Finset.induction_on with
        | empty => rfl
        | insert a S ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          change (g a) z + (∑ b ∈ S, g b) z = _
          rw [ih]
      rw [hsum_eval]
      have hterm : ∀ a, chartLiftSection OV i a
            (chartPullSection OV i (A.ζ i) (tsupport_ζ_subset_dom A i) a s) z =
          OV.frameCoord i z a (s z) • OV.frame i z a := fun a ↦ by
        rw [chartLiftSection_apply, chartLiftScalar_apply, Set.indicator_of_mem hzbig,
          chartPullSection_apply, Set.indicator_of_mem hcmp_ball, hcs_cmp, hzζ, one_mul, one_mul]
      simp_rw [hterm]
      exact (OV.sum_frameCoord_smul_frame hzbig (s z)).symm
  · rw [chartPullSection_apply, chartPullSection_apply, Set.indicator_of_notMem hy,
      Set.indicator_of_notMem hy]

/-- **Top-order coordinate symbol equals `bundlePrincipalSymbol`**: at any point
`y ∈ ball 0 (radius i)` where `A.η i (A.csymm i y) = 1`, the degree-`d` polynomial in `ξ` built
from `localCoeff` agrees with `bundlePrincipalSymbol D` at `d(cmap_i)^* ξ`. -/
theorem sum_localCoeff_top_eq_bundlePrincipalSymbol [BoundarylessManifold I M]
    (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.m) (b : Fin (Module.finrank ℝ G)) (a : Fin (Module.finrank ℝ F))
    {y : CoordinateSpace (Module.finrank ℝ E)} (hy : y ∈ ball 0 (A.radius i))
    (hη : A.η i (A.csymm i y) = 1) (ξ : CoordinateSpace (Module.finrank ℝ E)) :
    ∑ α ∈ Finset.piAntidiag Finset.univ d,
      (∏ j : Fin (Module.finrank ℝ E), (ξ.ofLp j) ^ (α j)) *
        localCoeff OV OW D i b a α y =
      OW.frameCoord i (A.csymm i y) b
        (bundlePrincipalSymbol I F V G W D (A.csymm i y) BoundarylessManifold.isInteriorPoint
          ((innerSL ℝ ξ).comp (mfderiv I 𝓘(ℝ, CoordinateSpace (Module.finrank ℝ E))
            (A.cmap i) (A.csymm i y)))
          (OV.frame i (A.csymm i y) a)) := by
  let x := A.csymm i y
  have hx_dom : x ∈ A.dom i := by
    rw [A.dom_eq, ← A.csymm_eq]; exact ⟨y, hy, rfl⟩
  have hx_big : x ∈ A.bigDom i := A.dom_subset_bigDom i hx_dom
  have hy2 : y ∈ closedBall 0 (2 * A.radius i) :=
    ball_subset_closedBall (ball_subset_ball (by have := A.radius_pos i; linarith) hy)
  have hcmp_x : A.cmap i x = y := A.cmap_csymm hy2
  obtain ⟨θ, hθ1, hθsupp⟩ := exists_zeta_envelope A i
  let g_c : CoordSmooth (Module.finrank ℝ E) :=
    ⟨fun z ↦ inner ℝ ξ (z - y),
      ((innerSL ℝ ξ).contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff⟩
  have hg_c_y : g_c y = 0 := by change inner ℝ ξ (y - y) = 0; simp
  let g_M : C^∞⟮I, M; ℝ⟯ := chartLiftScalar A i θ hθsupp g_c
  have hηx : A.η i x = 1 := hη
  have hζ1 : A.ζ i x = 1 :=
    ((eventually_nhdsSet_iff_forall.mp (A.ζ_eq_one_nhds i)) x
      (subset_tsupport _ (show A.η i x ≠ 0 by rw [hηx]; exact one_ne_zero))).self_of_nhds
  have hθ_nhds : ∀ᶠ z in 𝓝 x, θ z = 1 :=
    (eventually_nhdsSet_iff_forall.mp hθ1) x
      (subset_tsupport _ (show A.ζ i x ≠ 0 by rw [hζ1]; exact one_ne_zero))
  have hg_M_x : g_M x = 0 := by
    rw [chartLiftScalar_apply, Set.indicator_of_mem hx_big, hcmp_x, hg_c_y, mul_zero]
  let g₀ : smoothVanishingIdeal I x := ⟨g_M, mem_smoothVanishingIdeal_iff.mpr hg_M_x⟩
  -- Step 1: Identify `mvfderiv I g_M x` with `(innerSL ℝ ξ).comp (mfderiv I _ (A.cmap i) x)`.
  have hdgM : mvfderiv I g_M x =
      (innerSL ℝ ξ).comp
        (mfderiv I 𝓘(ℝ, CoordinateSpace (Module.finrank ℝ E)) (A.cmap i) x) := by
    have hev : (g_M : M → ℝ) =ᶠ[𝓝 x] fun z ↦ inner ℝ ξ (A.cmap i z - y) := by
      filter_upwards [hθ_nhds, (A.isOpen_bigDom i).mem_nhds hx_big] with z hzθ hzbig
      rw [chartLiftScalar_apply, Set.indicator_of_mem hzbig, hzθ, one_mul]
      rfl
    have hfun : (fun z ↦ inner ℝ ξ (A.cmap i z - y)) =
        ((innerSL ℝ ξ) ∘ (fun w ↦ id w - y)) ∘ A.cmap i := rfl
    have hcm : MDifferentiableAt I 𝓘(ℝ, CoordinateSpace (Module.finrank ℝ E)) (A.cmap i) x :=
      (A.cmap_eq i ▸
        contMDiffAt_centeredChart I (A.bigDom_subset_source i hx_big)).mdifferentiableAt (by simp)
    have hlin := (innerSL ℝ ξ).hasFDerivAt.comp (A.cmap i x) ((hasFDerivAt_id _).sub_const y)
    ext v
    rw [hev.mvfderiv_eq, hfun,
      mvfderiv_comp_apply_of_differentiableAt hlin.differentiableAt hcm v,
      hlin.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      mvfderiv_apply_eq_mfderiv_apply]
    rfl
  -- Step 2: Evaluate `(smulCommutator ℝ g_c ^ d) (localOp OV OW D i b a) 1 y` in two ways.
  have hcomm_iter : ∀ (k : ℕ) (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯),
      (smulCommutator ℝ g_c ^ k)
        ((chartPullSection OW i (A.η i) (tsupport_η_subset_dom A i) b).comp
          (P.comp (chartLiftSection OV i a))) =
      (chartPullSection OW i (A.η i) (tsupport_η_subset_dom A i) b).comp
        (((smulCommutator ℝ g_M ^ k) P).comp (chartLiftSection OV i a)) := by
    intro k
    induction k with
    | zero => intro P; rfl
    | succ k ih =>
      intro P
      rw [pow_succ, mul_apply_eq_comp, pow_succ, mul_apply_eq_comp,
        smulCommutator_conj_local OV OW i b a θ hθ1 hθsupp, ih]
  have hLHS : (smulCommutator ℝ g_c ^ d) (localOp OV OW D i b a) 1 y =
      (d.factorial : ℝ) * ∑ α ∈ Finset.piAntidiag Finset.univ d,
        (∏ j : Fin (Module.finrank ℝ E), (ξ.ofLp j) ^ (α j)) *
          localCoeff OV OW D i b a α y := by
    have hvan : g_c ∈ smoothVanishingIdeal 𝓘(ℝ, CoordinateSpace (Module.finrank ℝ E)) y :=
      mem_smoothVanishingIdeal_iff.mpr hg_c_y
    have hsub := smulCommutator_pow_apply_of_vanish (I := smoothVanishingIdeal
      𝓘(ℝ, CoordinateSpace (Module.finrank ℝ E)) y) hvan (localOp OV OW D i b a) (1 : _) d
    have heq_y : ((smulCommutator ℝ g_c ^ d) (localOp OV OW D i b a) 1 -
        localOp OV OW D i b a (g_c ^ d • 1)) y = 0 := by
      refine Submodule.smul_induction_on
        (p := fun f : CoordSmooth (Module.finrank ℝ E) ↦ f y = 0) hsub ?_ ?_
      · intro h hh u _
        change h y * u y = 0
        rw [mem_smoothVanishingIdeal_iff.mp hh, zero_mul]
      · intro u v hu hv
        change u y + v y = 0
        rw [hu, hv, add_zero]
    have heq1 : (smulCommutator ℝ g_c ^ d) (localOp OV OW D i b a) 1 y =
        localOp OV OW D i b a (g_c ^ d) y := by
      have h2 : (smulCommutator ℝ g_c ^ d) (localOp OV OW D i b a) 1 y -
          localOp OV OW D i b a (g_c ^ d • 1) y = 0 := heq_y
      rw [smul_eq_mul, mul_one] at h2
      exact sub_eq_zero.mp h2
    rw [heq1, localOp_eq_sum_localCoeff, Finset.sum_range_succ]
    have hlt0 : ∑ k ∈ Finset.range d, ∑ α ∈ Finset.piAntidiag Finset.univ k,
        localCoeff OV OW D i b a α y *
          coordMultiDeriv (Module.finrank ℝ E) α (g_c ^ d) y = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun α hα ↦ ?_
      have hklt : k < d := Finset.mem_range.mp hk
      have hsumα : ∑ j, α j = k := (Finset.mem_piAntidiag.mp hα).1
      rw [coordMultiDeriv_linear_pow ξ y d α (by omega) y, hsumα]
      have hpos : 0 < d - k := by omega
      have hgy0 : (g_c y) ^ (d - k) = 0 := by rw [hg_c_y, zero_pow (Nat.ne_of_gt hpos)]
      change localCoeff OV OW D i b a α y * (_ * (g_c y) ^ (d - k)) = 0
      rw [hgy0, mul_zero, mul_zero]
    rw [hlt0, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hsumα : ∑ j, α j = d := (Finset.mem_piAntidiag.mp hα).1
    rw [coordMultiDeriv_linear_pow ξ y d α (le_of_eq hsumα) y, hsumα, Nat.sub_self, pow_zero,
      mul_one, Nat.descFactorial_self]
    ring
  have hRHS : (smulCommutator ℝ g_c ^ d) (localOp OV OW D i b a) 1 y =
      (d.factorial : ℝ) * OW.frameCoord i x b
        (bundlePrincipalSymbol I F V G W D x BoundarylessManifold.isInteriorPoint
          (mvfderiv I g_M x) (OV.frame i x a)) := by
    rw [localOp, hcomm_iter d D.1]
    simp only [LinearMap.comp_apply]
    rw [chartPullSection_apply, Set.indicator_of_mem hy, hη, one_mul]
    have hlist : (smulCommutator ℝ g_M ^ d) D.1 =
        (List.ofFn fun _ : Fin d ↦ smulCommutator ℝ g_M).prod D.1 := by
      rw [List.ofFn_const, List.prod_replicate]
    have hcs : ((smulCommutator ℝ g_M ^ d) D.1 (chartLiftSection OV i a 1)) x =
        commutatorSymbol ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d D (fun _ ↦ g_M)
          (chartLiftSection OV i a 1) x := by
      rw [hlist, commutatorSymbol_apply_apply]
    have hval : (chartLiftSection OV i a 1) x = OV.frame i x a := by
      rw [chartLiftSection_apply, chartLiftScalar_apply, Set.indicator_of_mem hx_big, hζ1, one_mul]
      change (1 : ℝ) • OV.frame i x a = OV.frame i x a
      rw [one_smul]
    rw [hcs, ← bundleCommutatorSymbol_mvfderiv I F V G W D x
        BoundarylessManifold.isInteriorPoint (fun _ ↦ g₀),
      hval, bundlePrincipalSymbol_def]
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
    have hfac_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    field_simp [hfac_ne]
    rfl
  rw [hdgM] at hRHS
  have hfac_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  exact mul_left_cancel₀ hfac_ne (hLHS.symm.trans hRHS)

end LocalCoordinates

end TauCeti
