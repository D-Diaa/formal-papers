/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.KasparovAssembly.BaumConnes
public import PaperLib.Analysis.OperatorAlgebraClassification.PimsnerVoiculescu
public import PaperLib.Topology.Coarse.BoundedGeometry
public import PaperLib.Topology.Coarse.Maps
public import Mathlib.Analysis.Normed.Lp.Finsupp
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.Algebra.NonUnitalStarAlgebra
public import Mathlib.Topology.MetricSpace.IsometricSMul

import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint

/-! # Strong Novikov Conjecture, Vietoris--Rips Complexes, Roe Algebras, and Coarse Baum--Connes
Foundations (under standard Lean axioms) for the Strong Novikov and Coarse Baum--Connes
Conjectures on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers in
`PaperLib.Analysis.CStarAlgebra.KasparovAssembly.StrongNovikov`.

## Main definitions
* `StrongNovikovWithCoefficientsConjecture`, `StrongNovikovConjecture`: Mishchenko--Kasparov
  injectivity predicates.
* `VietorisRipsComplex`: barycentric complex $P_R(X)$ with $\ell^1$ metric, scale inclusions, and
  isometric actions.
* `RoeHilbert`, `roeProj`, `algebraicRoeAlgebra`, `RoeAlgebra`, `IsCoarseRepresentation`,
  `DualRoeAlgebra`: concrete Roe and Paschke--Higson--Roe dual $C^*$-algebras.
* `LocallyFiniteKHomology`, `IsRipsKHomologyColimit`, `IsCoarseBaumConnesAssemblyMap`,
  `CoarseBaumConnesConjecture`, `StrongNovikovOfLpCoarseEmbedding`,
  `CoarseBaumConnesOfLpCoarseEmbedding`: coarse assembly and $\ell^p$-embedding predicates.

## Main results
* Implications from Baum--Connes to Strong Novikov, closed-ideal embedding $C^*(X) \trianglelefteq
  D^*(P_R(X), \rho)$, bounded-geometry criteria for proper discrete left-isometric groups, and
  rank-one, diagonal fiber, and non-unitality properties of Roe algebras under standard Lean axioms.

## References
* G. Kasparov, *Equivariant KK-theory and the Novikov conjecture*, Invent. Math. 91 (1988).
* G. Yu, *The coarse Baum--Connes conjecture for spaces which admit a uniform embedding into
  Hilbert space*, Invent. Math. 139 (2000).
* R. Willett and G. Yu, *Higher Index Theory*, Cambridge Univ. Press (2020). -/

public section

open Filter MeasureTheory Metric Set Topology TauCeti
open PaperLib.BaumConnes
open PaperLib
open PaperLib.ProperSMul (IsProperCutoff)
open PaperLib.CStarAction (ofZeroAtInfty ofZeroAtInfty_apply_apply)
open scoped ComplexOrder InnerProductSpace NNReal ZeroAtInfty

namespace PaperLib.Analysis.CStarAlgebra.KasparovAssembly.StrongNovikov

universe u

/-! ## Section 1: The Strong Novikov Conjecture -/

section StrongNovikov

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- **Strong Novikov Conjecture with Coefficients `(A, α)`** (open conjecture for arbitrary locally
compact topological groups `G`; canonical (under standard Lean axioms) `Prop`, never `megatheorem`):
the Mishchenko--Kasparov assembly map `asm : RK_i^G(E̲G; A) →+ K_i(A ⋊_r G)` is injective in both
degrees `i ∈ {0, 1}`. -/
@[expose] def StrongNovikovWithCoefficientsConjecture {A : Type u} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [TopologicalSpace.SeparableSpace A]
    (α : CStarAction G A) : Prop :=
  ∀ (_ : MeasurableSpace G) (_ : BorelSpace G) (μ : Measure G) [μ.IsHaarMeasure]
    [μ.InnerRegularCompactLTTop] {HA : Type u} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
    [CompleteSpace HA] (ρA : A →⋆ₙₐ[ℂ] (HA →L[ℂ] HA)) (hρA : Function.Injective ρA),
    ∃ (E : Type u) (_ : TopologicalSpace E) (_ : MulAction G E) (rk : Fin 2 → Type (u + 1))
      (_ : ∀ i, AddCommGroup (rk i)) (incl : RepresentableKKInclusion (E := E) α rk)
      (asm : ∀ i : Fin 2, rk i →+ @OperatorKTheory.{u} i (CStarAction.regularAlgebra α ρA μ) _
        (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _)),
      IsBaumConnesAssemblyMap μ α ρA hρA rk incl asm ∧ ∀ i : Fin 2, Function.Injective (asm i)

@[grind =]
theorem strongNovikovWithCoefficientsConjecture_iff {A : Type u} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [TopologicalSpace.SeparableSpace A]
    (α : CStarAction G A) :
    StrongNovikovWithCoefficientsConjecture G α ↔
      ∀ (_ : MeasurableSpace G) (_ : BorelSpace G) (μ : Measure G) [μ.IsHaarMeasure]
        [μ.InnerRegularCompactLTTop] {HA : Type u} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
        [CompleteSpace HA] (ρA : A →⋆ₙₐ[ℂ] (HA →L[ℂ] HA)) (hρA : Function.Injective ρA),
        ∃ (E : Type u) (_ : TopologicalSpace E) (_ : MulAction G E) (rk : Fin 2 → Type (u + 1))
          (_ : ∀ i, AddCommGroup (rk i)) (incl : RepresentableKKInclusion (E := E) α rk)
          (asm : ∀ i : Fin 2, rk i →+ @OperatorKTheory.{u} i (CStarAction.regularAlgebra α ρA μ) _
            (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _)),
          IsBaumConnesAssemblyMap μ α ρA hρA rk incl asm ∧
            ∀ i : Fin 2, Function.Injective (asm i) := Iff.rfl

/-- **Strong Novikov Conjecture (trivial coefficients $\mathbb{C}$)** (open conjecture for
arbitrary locally compact topological groups `G`; canonical (under standard Lean axioms) `Prop`,
never `megatheorem`). -/
@[expose] def StrongNovikovConjecture : Prop :=
  StrongNovikovWithCoefficientsConjecture G (CStarAction.trivial (G := G) (A := PUnitComplex.{u}))

@[simp, grind =]
theorem strongNovikovConjecture_iff :
    StrongNovikovConjecture G ↔
      StrongNovikovWithCoefficientsConjecture G
        (CStarAction.trivial (G := G) (A := PUnitComplex.{u})) := Iff.rfl

variable {G}

/-- Baum--Connes with coefficients implies Strong Novikov with coefficients. -/
theorem strongNovikovWithCoefficientsConjecture_of_baumConnesWithCoefficientsConjecture
    {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [TopologicalSpace.SeparableSpace A] {α : CStarAction G A}
    (hBC : BaumConnesWithCoefficientsConjecture G α) :
    StrongNovikovWithCoefficientsConjecture G α := by
  intro mG hBorel μ _ _ HA _ _ _ ρA hρA
  obtain ⟨E, tE, mE, rk, gRK, incl, asm, hAsm, hBij⟩ :=
    (baumConnesWithCoefficientsConjecture_iff G α).mp hBC mG hBorel μ ρA hρA
  exact ⟨E, tE, mE, rk, gRK, incl, asm, hAsm, fun i ↦ (hBij i).injective⟩

/-- Under standard Lean axioms, implication: Baum--Connes with trivial coefficients implies Strong
Novikov. -/
theorem strongNovikovConjecture_of_baumConnesConjecture (hBC : BaumConnesConjecture G) :
    StrongNovikovConjecture G :=
  strongNovikovWithCoefficientsConjecture_of_baumConnesWithCoefficientsConjecture
    ((baumConnesConjecture_iff G).mp hBC)

/-- Under standard Lean axioms, implication: Baum--Connes with all separable coefficients implies
Strong Novikov. -/
theorem strongNovikovConjecture_of_fullWithCoefficients
    (hFull : BaumConnesFullWithCoefficientsConjecture G) : StrongNovikovConjecture G :=
  strongNovikovConjecture_of_baumConnesConjecture
    (baumConnesConjecture_of_fullWithCoefficients hFull)

end StrongNovikov

/-! ## Section 2: Vietoris--Rips Complexes -/

section VietorisRips

/-- Geometric realization of the **Vietoris--Rips complex** $P_R(X)$ at scale `R : ℝ` on a
pseudometric space `X`: formal convex combinations of finitely many vertices in `X` whose pairwise
distances are at most `R`. -/
@[expose] def VietorisRipsComplex (X : Type u) [PseudoMetricSpace X] (R : ℝ) : Type u :=
  { f : X →₀ ℝ //
    (∀ x, 0 ≤ f x) ∧ f.sum (fun _ r ↦ r) = 1 ∧ ∀ x ∈ f.support, ∀ y ∈ f.support, dist x y ≤ R }

namespace VietorisRipsComplex

variable {X : Type u} [PseudoMetricSpace X]

/-- Underlying finitely supported barycentric-coordinate function of a point in $P_R(X)$. -/
@[expose] def toFinsupp {R : ℝ} (f : VietorisRipsComplex X R) : X →₀ ℝ := f.1

@[ext]
theorem ext {R : ℝ} {f g : VietorisRipsComplex X R} (h : ∀ x, f.1 x = g.1 x) : f = g :=
  Subtype.ext (Finsupp.ext h)

theorem val_apply_nonneg {R : ℝ} (f : VietorisRipsComplex X R) (x : X) : 0 ≤ f.1 x := f.2.1 x

theorem sum_eq_one {R : ℝ} (f : VietorisRipsComplex X R) : f.1.sum (fun _ r ↦ r) = 1 := f.2.2.1

theorem dist_le_of_mem_support {R : ℝ} (f : VietorisRipsComplex X R) {x y : X}
    (hx : x ∈ f.1.support) (hy : y ∈ f.1.support) : dist x y ≤ R := f.2.2.2 x hx y hy

/-- Every point of `VietorisRipsComplex X R` has nonempty finite support. -/
theorem support_nonempty {R : ℝ} (f : VietorisRipsComplex X R) : f.1.support.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  linarith [f.sum_eq_one, show f.1.sum (fun _ r ↦ r) = 0 by simp [Finsupp.sum, h]]

/-- The $\ell^1$ metric on `VietorisRipsComplex X R`, induced from `WithLp 1 (X →₀ ℝ)`. -/
noncomputable instance instMetricSpaceVietorisRipsComplex {R : ℝ} :
    MetricSpace (VietorisRipsComplex X R) := by
  have : Fact (1 ≤ (1 : ℝ≥0)) := ⟨le_rfl⟩
  exact MetricSpace.induced (fun f : VietorisRipsComplex X R ↦ WithLp.toLp (1 : ℝ≥0) f.1)
    (fun _ _ h ↦ Subtype.ext (congrArg WithLp.ofLp h)) inferInstance

/-- Explicit $\ell^1$ formula for the distance on `VietorisRipsComplex X R`. -/
theorem dist_eq {R : ℝ} (f g : VietorisRipsComplex X R) :
    dist f g = (f.1 - g.1).sum (fun _ r ↦ |r|) := by
  classical
  have : Fact (1 ≤ (1 : ℝ≥0)) := ⟨le_rfl⟩
  change dist (WithLp.toLp (1 : ℝ≥0) f.1) (WithLp.toLp (1 : ℝ≥0) g.1) = _
  rw [Finsupp.dist_def]
  simp only [NNReal.coe_one, Real.rpow_one, inv_one]
  rw [Finsupp.sum_of_support_subset _ (s := f.1.support ∪ g.1.support) _ _ (fun _ _ ↦ rfl),
    Finsupp.sum_of_support_subset _ (s := f.1.support ∪ g.1.support) _ _ (fun _ _ ↦ abs_zero)]
  · exact Finset.sum_congr rfl fun x _ ↦ by simp [Finsupp.zipWith_apply, Real.dist_eq]
  · exact Finsupp.support_sub
  · intro x hx
    rw [Finsupp.mem_support_iff, Finsupp.zipWith_apply] at hx
    rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
    by_contra hnot; push Not at hnot; exact hx (by simp [hnot.1, hnot.2])

/-- Coordinatewise difference is bounded above by the $\ell^1$ distance on $P_R(X)$. -/
theorem abs_sub_le_dist {R : ℝ} (f g : VietorisRipsComplex X R) (x : X) :
    |f.1 x - g.1 x| ≤ dist f g := by
  rw [dist_eq, Finsupp.sum]
  by_cases hx : x ∈ (f.1 - g.1).support
  · exact Finset.single_le_sum (f := fun y ↦ |(f.1 - g.1) y|) (fun _ _ ↦ abs_nonneg _) hx
  · rw [Finsupp.mem_support_iff, Finsupp.sub_apply, not_not] at hx
    rw [hx, abs_zero]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Canonical vertex inclusion $x \mapsto \delta_x \in P_R(X)$ for any scale $R \ge 0$. -/
@[expose] noncomputable def vertex {R : ℝ} (hR : 0 ≤ R) (x : X) : VietorisRipsComplex X R :=
  ⟨Finsupp.single x (1 : ℝ),
    fun y ↦ by by_cases hy : y = x <;> simp [hy],
    by simp,
    fun a ha b hb ↦ by
      have ha' := Finset.mem_singleton.mp (Finsupp.support_single_subset ha)
      have hb' := Finset.mem_singleton.mp (Finsupp.support_single_subset hb)
      subst ha'; subst hb'; simpa using hR⟩

@[simp, grind =]
theorem vertex_val_apply_self {R : ℝ} (hR : 0 ≤ R) (x : X) : (vertex hR x).1 x = 1 :=
  Finsupp.single_eq_same

@[simp]
theorem vertex_val_apply_of_ne {R : ℝ} (hR : 0 ≤ R) {x y : X} (h : y ≠ x) :
    (vertex hR x).1 y = 0 := Finsupp.single_eq_of_ne h

/-- Distinct vertices in `VietorisRipsComplex X R` lie at $\ell^1$-distance `2`. -/
theorem dist_vertex_of_ne {R : ℝ} (hR : 0 ≤ R) {x y : X} (hxy : x ≠ y) :
    dist (vertex hR x) (vertex hR y) = 2 := by
  classical
  rw [dist_eq, Finsupp.sum_of_support_subset _ (s := {x, y}) _ _ (fun _ _ ↦ abs_zero)]
  · rw [Finset.sum_pair hxy]
    simp [vertex_val_apply_of_ne hR hxy, vertex_val_apply_of_ne hR hxy.symm]; norm_num
  · refine Finsupp.support_sub.trans (Finset.union_subset ?_ ?_)
    · exact Finsupp.support_single_subset.trans (by simp)
    · exact Finsupp.support_single_subset.trans (by simp)

/-- Monotonicity inclusion $P_{R_1}(X) \hookrightarrow P_{R_2}(X)$ for $R_1 \le R_2$. -/
@[expose] def inclusion {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) (f : VietorisRipsComplex X R₁) :
    VietorisRipsComplex X R₂ :=
  ⟨f.1, f.2.1, f.2.2.1, fun x hx y hy ↦ (f.2.2.2 x hx y hy).trans hR⟩

@[simp, grind =]
theorem inclusion_val {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) (f : VietorisRipsComplex X R₁) :
    (inclusion hR f).1 = f.1 := rfl

@[simp]
theorem inclusion_id {R : ℝ} (f : VietorisRipsComplex X R) : inclusion (le_refl R) f = f := rfl

@[simp]
theorem inclusion_comp {R₁ R₂ R₃ : ℝ} (h₁₂ : R₁ ≤ R₂) (h₂₃ : R₂ ≤ R₃)
    (f : VietorisRipsComplex X R₁) :
    inclusion h₂₃ (inclusion h₁₂ f) = inclusion (h₁₂.trans h₂₃) f := rfl

/-- Scale-monotonicity inclusions of Vietoris--Rips complexes are isometries. -/
theorem isometry_inclusion {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) : Isometry (inclusion (X := X) hR) :=
  isometry_iff_dist_eq.mpr fun _ _ ↦ rfl

/-- The image of `VietorisRipsComplex.inclusion hR` is closed in `VietorisRipsComplex X R₂`. -/
theorem isClosed_range_inclusion {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    IsClosed (Set.range (inclusion (X := X) hR)) := by
  refine isClosed_iff_forall_filter.mpr fun f l hl hle hlim ↦ ?_
  have hdiam : ∀ x ∈ f.1.support, ∀ y ∈ f.1.support, dist x y ≤ R₁ := fun x hx y hy ↦ by
    have hxpos : 0 < f.1 x := lt_of_le_of_ne (f.val_apply_nonneg x)
      (Ne.symm (Finsupp.mem_support_iff.mp hx))
    have hypos : 0 < f.1 y := lt_of_le_of_ne (f.val_apply_nonneg y)
      (Ne.symm (Finsupp.mem_support_iff.mp hy))
    let ε : ℝ := min (f.1 x) (f.1 y)
    obtain ⟨_, hdist, ⟨g, rfl⟩⟩ := Filter.nonempty_of_mem
      (Filter.inter_mem (hlim (Metric.ball_mem_nhds f (lt_min hxpos hypos)))
        (Filter.le_principal_iff.mp hle))
    have hmem : ∀ z, 0 < f.1 z → ε ≤ f.1 z → z ∈ g.1.support := fun z hzpos hεz ↦ by
      rw [Finsupp.mem_support_iff]; intro h0
      have h1 : |g.1 z - f.1 z| < ε := (abs_sub_le_dist (inclusion hR g) f z).trans_lt hdist
      rw [h0, zero_sub, abs_neg, abs_of_pos hzpos] at h1; linarith
    exact g.dist_le_of_mem_support (hmem x hxpos (min_le_left _ _))
      (hmem y hypos (min_le_right _ _))
  exact ⟨⟨f.1, f.2.1, f.2.2.1, hdiam⟩, rfl⟩

/-- Every scale-monotonicity inclusion of Vietoris--Rips complexes is a closed embedding. -/
theorem isClosedEmbedding_inclusion {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    Topology.IsClosedEmbedding (inclusion (X := X) hR) :=
  ⟨(isometry_inclusion hR).isEmbedding, isClosed_range_inclusion hR⟩

/-- Scale-monotonicity inclusion bundled as a proper (`CocompactMap`) continuous map
$P_{R_1}(X) \hookrightarrow P_{R_2}(X)$. -/
@[expose] def inclusionCocompactMap {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    CocompactMap (VietorisRipsComplex X R₁) (VietorisRipsComplex X R₂) where
  toFun := inclusion hR
  continuous_toFun := (isometry_inclusion hR).continuous
  cocompact_tendsto' := (isClosedEmbedding_inclusion hR).tendsto_cocompact

@[simp, grind =]
theorem inclusionCocompactMap_apply {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) (f : VietorisRipsComplex X R₁) :
    inclusionCocompactMap hR f = inclusion hR f := rfl

section GroupAction

variable {Γ : Type u} [Group Γ] [PseudoMetricSpace Γ] [IsIsometricSMul Γ Γ]

/-- Left-translation action of a metric group `Γ` with left-invariant metric on
`VietorisRipsComplex Γ R`: $(\gamma \cdot f)(x) = f(\gamma^{-1} x)$. -/
noncomputable instance instMulActionVietorisRipsComplex {R : ℝ} :
    MulAction Γ (VietorisRipsComplex Γ R) where
  smul γ f :=
    ⟨f.1.equivMapDomain (Equiv.mulLeft γ),
      fun x ↦ by rw [Finsupp.equivMapDomain_apply]; exact f.val_apply_nonneg _,
      by rw [Finsupp.sum_equivMapDomain]; exact f.sum_eq_one,
      fun x hx y hy ↦ by
        have hx' : γ⁻¹ * x ∈ f.1.support := by
          simpa [Finsupp.mem_support_iff, Finsupp.equivMapDomain_apply] using hx
        have hy' : γ⁻¹ * y ∈ f.1.support := by
          simpa [Finsupp.mem_support_iff, Finsupp.equivMapDomain_apply] using hy
        rw [show dist x y = dist (γ⁻¹ * x) (γ⁻¹ * y) by simp [dist_mul_left]]
        exact f.dist_le_of_mem_support hx' hy'⟩
  one_smul f := by ext x; change f.1 ((1 : Γ)⁻¹ * x) = f.1 x; simp
  mul_smul γ₁ γ₂ f := by
    ext x; change f.1 ((γ₁ * γ₂)⁻¹ * x) = f.1 (γ₂⁻¹ * (γ₁⁻¹ * x)); simp [mul_assoc]

@[simp, grind =]
theorem smul_val_apply {R : ℝ} (γ : Γ) (f : VietorisRipsComplex Γ R) (x : Γ) :
    (γ • f).1 x = f.1 (γ⁻¹ * x) := rfl

@[simp]
theorem smul_vertex {R : ℝ} (hR : 0 ≤ R) (γ x : Γ) :
    γ • vertex hR x = vertex hR (γ * x) := by
  ext y; rw [smul_val_apply]
  by_cases hy : y = γ * x
  · subst hy; simp
  · have hne : γ⁻¹ * y ≠ x := fun h ↦ hy (by rw [← h, mul_inv_cancel_left])
    rw [vertex_val_apply_of_ne hR hne, vertex_val_apply_of_ne hR hy]

/-- Left translation by `γ : Γ` acts by isometries on `VietorisRipsComplex Γ R`. -/
instance instIsIsometricSMulVietorisRipsComplex {R : ℝ} :
    IsIsometricSMul Γ (VietorisRipsComplex Γ R) where
  isometry_smul γ := isometry_iff_dist_eq.mpr fun f g ↦ by
    rw [dist_eq, dist_eq]
    have hsub : (γ • f).1 - (γ • g).1 = (f.1 - g.1).equivMapDomain (Equiv.mulLeft γ) := by
      ext x; rfl
    rw [hsub, Finsupp.sum_equivMapDomain]

end GroupAction

end VietorisRipsComplex

/-- On `PUnit`, $P_R(\mathrm{PUnit})$ is a subsingleton for every `R : ℝ`. -/
theorem vietorisRipsComplex_punit_subsingleton {R : ℝ} :
    Subsingleton (VietorisRipsComplex PUnit.{u + 1} R) :=
  ⟨fun f g ↦ by
    ext x; cases x
    have hf := f.sum_eq_one; rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hf
    have hg := g.sum_eq_one; rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hg
    simpa using hf.trans hg.symm⟩

private noncomputable def intZeroOneMidpoint : VietorisRipsComplex ℤ 1 :=
  ⟨Finsupp.single (0 : ℤ) (1 / 2 : ℝ) + Finsupp.single (1 : ℤ) (1 / 2 : ℝ),
    fun x ↦ by simp only [Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> norm_num,
    by rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]; norm_num,
    fun x hx y hy ↦ by
      have hsub : (Finsupp.single (0 : ℤ) (1 / 2 : ℝ) +
          Finsupp.single (1 : ℤ) (1 / 2 : ℝ)).support ⊆ ({0, 1} : Finset ℤ) :=
        Finsupp.support_add.trans (Finset.union_subset
          (Finsupp.support_single_subset.trans (by simp))
          (Finsupp.support_single_subset.trans (by simp)))
      have hx' := hsub hx; have hy' := hsub hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;> simp [Int.dist_eq]⟩

private theorem not_mem_vietorisRips_int_one_zero_two :
    let f : ℤ →₀ ℝ := Finsupp.single (0 : ℤ) (1 / 2 : ℝ) + Finsupp.single (2 : ℤ) (1 / 2 : ℝ)
    ¬ (∀ x ∈ f.support, ∀ y ∈ f.support, dist x y ≤ (1 : ℝ)) := fun h ↦ by
  have hle : dist (0 : ℤ) 2 ≤ 1 :=
    h 0 (by rw [Finsupp.mem_support_iff]; simp) 2 (by rw [Finsupp.mem_support_iff]; simp)
  rw [Int.dist_eq] at hle; norm_num at hle

end VietorisRips

/-! ## Section 3: Concrete Roe Algebra and Paschke Dual Roe Algebra -/

section RoeAlgebra

/-- Ample Roe Hilbert space $H_X = \ell^2(X \times \mathbb{N}, \mathbb{C})$ attached to a type `X`.
-/
abbrev RoeHilbert (X : Type u) : Type u := lp (fun _ : X × ℕ ↦ ℂ) 2

/-- Bounded diagonal multiplication operator `f ↦ (p ↦ w p * f p)` on `RoeHilbert X` for any
uniformly bounded weight `∀ p, ‖w p‖ ≤ 1`. -/
@[expose] noncomputable def roeDiagCLM {X : Type u} (w : X × ℕ → ℂ) (hw : ∀ p, ‖w p‖ ≤ 1) :
    RoeHilbert X →L[ℂ] RoeHilbert X :=
  have hpt : ∀ (f : RoeHilbert X) (p : X × ℕ),
      ‖w p * f p‖ ^ (2 : ENNReal).toReal ≤ ‖f p‖ ^ (2 : ENNReal).toReal := fun f p ↦
    Real.rpow_le_rpow (by positivity)
      ((norm_mul_le _ _).trans
        ((mul_le_mul_of_nonneg_right (hw p) (norm_nonneg _)).trans (one_mul _).le)) (by norm_num)
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨fun p ↦ w p * f p, by
          change Memℓp _ 2; rw [memℓp_gen_iff (by norm_num)]
          exact ((lp.memℓp f).summable (by norm_num)).of_nonneg_of_le (fun _ ↦ by positivity)
            (hpt f)⟩
      map_add' := fun f g ↦ lp.ext (funext fun p ↦ by
        change w p * (f p + g p) = w p * f p + w p * g p; exact mul_add _ _ _)
      map_smul' := fun c f ↦ lp.ext (funext fun p ↦ by
        simp [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring) }
    1
    fun f ↦ by
      rw [one_mul, lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
      refine Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity)
        (Summable.tsum_le_tsum (hpt f)
          (((lp.memℓp f).summable (by norm_num)).of_nonneg_of_le (fun _ ↦ by positivity) (hpt f))
          ((lp.memℓp f).summable (by norm_num))) (by positivity)

@[simp]
theorem roeDiagCLM_apply {X : Type u} (w : X × ℕ → ℂ) (hw : ∀ p, ‖w p‖ ≤ 1)
    (f : RoeHilbert X) (p : X × ℕ) : roeDiagCLM w hw f p = w p * f p := rfl

/-- Coordinate orthogonal projection $P_B : H_X \to H_X$ onto $B \times \mathbb{N}$. -/
@[expose] noncomputable def roeProj {X : Type u} (B : Set X) : RoeHilbert X →L[ℂ] RoeHilbert X :=
  roeDiagCLM (fun p : X × ℕ ↦ @ite ℂ (p.1 ∈ B) (Classical.propDecidable _) 1 0)
    (fun p ↦ by split_ifs <;> simp)

lemma roeProj_apply_of_mem {X : Type u} {B : Set X} (f : RoeHilbert X) {p : X × ℕ}
    (hp : p.1 ∈ B) : roeProj B f p = f p := by
  dsimp only [roeProj]; rw [roeDiagCLM_apply]; split_ifs; exact one_mul _

lemma roeProj_apply_of_notMem {X : Type u} {B : Set X} (f : RoeHilbert X) {p : X × ℕ}
    (hp : p.1 ∉ B) : roeProj B f p = 0 := by
  dsimp only [roeProj]; rw [roeDiagCLM_apply]; split_ifs; exact zero_mul _

/-- Pointwise formula for `roeProj B` when membership in `B` is decidable. -/
theorem roeProj_apply {X : Type u} (B : Set X) (f : RoeHilbert X) (p : X × ℕ)
    [Decidable (p.1 ∈ B)] : roeProj B f p = if p.1 ∈ B then f p else 0 := by
  by_cases hp : p.1 ∈ B <;> simp [roeProj_apply_of_mem, roeProj_apply_of_notMem, hp]

/-- Every coordinate projection `roeProj B` is self-adjoint (`star (roeProj B) = roeProj B`). -/
@[simp]
theorem star_roeProj {X : Type u} (B : Set X) : star (roeProj B) = roeProj B := by
  have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun h ↦ ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun p ↦ ?_
  by_cases hp : p.1 ∈ B
  · rw [roeProj_apply_of_mem h hp, roeProj_apply_of_mem f hp]
  · rw [roeProj_apply_of_notMem h hp, roeProj_apply_of_notMem f hp, inner_zero_left,
      inner_zero_right]

@[simp]
theorem roeProj_comp_self {X : Type u} (B : Set X) : (roeProj B).comp (roeProj B) = roeProj B := by
  ext f p; by_cases hp : p.1 ∈ B <;> simp [roeProj_apply_of_mem, roeProj_apply_of_notMem, hp]

theorem isStarProjection_roeProj {X : Type u} (B : Set X) : IsStarProjection (roeProj B) :=
  ⟨roeProj_comp_self B, star_roeProj B⟩

lemma roeProj_ell2Basis_of_mem {X : Type u} {B : Set X} {x : X} (hx : x ∈ B) (n : ℕ) :
    roeProj B (ell2Basis (X × ℕ) (x, n)) = ell2Basis (X × ℕ) (x, n) := by
  ext p; by_cases hp : p = (x, n)
  · subst hp; rw [roeProj_apply_of_mem _ hx]
  · by_cases hB : p.1 ∈ B
    · rw [roeProj_apply_of_mem _ hB]
    · rw [roeProj_apply_of_notMem _ hB, ell2Basis_apply_of_ne hp]

lemma roeProj_ell2Basis_of_notMem {X : Type u} {B : Set X} {x : X} (hx : x ∉ B) (n : ℕ) :
    roeProj B (ell2Basis (X × ℕ) (x, n)) = 0 := by
  ext p; by_cases hp : p = (x, n)
  · subst hp; rw [roeProj_apply_of_notMem _ hx]; rfl
  · by_cases hB : p.1 ∈ B
    · rw [roeProj_apply_of_mem _ hB, ell2Basis_apply_of_ne hp]; rfl
    · rw [roeProj_apply_of_notMem _ hB]; rfl

section PropagationAndLocalCompactness

variable {X : Type u} [PseudoMetricSpace X]

/-- An operator `T : RoeHilbert X →L[ℂ] RoeHilbert X` has **propagation at most `R`** if `0 ≤ R`
and all matrix entries between vertices at distance strictly greater than `R` vanish. -/
@[expose] def HasPropagationLE (R : ℝ) (T : RoeHilbert X →L[ℂ] RoeHilbert X) : Prop :=
  0 ≤ R ∧ ∀ (x y : X), R < dist x y → ∀ (m n : ℕ),
    ⟪ell2Basis (X × ℕ) (y, n), T (ell2Basis (X × ℕ) (x, m))⟫_ℂ = 0

@[grind =]
theorem hasPropagationLE_iff (R : ℝ) (T : RoeHilbert X →L[ℂ] RoeHilbert X) :
    HasPropagationLE R T ↔
      0 ≤ R ∧ ∀ (x y : X), R < dist x y → ∀ (m n : ℕ),
        ⟪ell2Basis (X × ℕ) (y, n), T (ell2Basis (X × ℕ) (x, m))⟫_ℂ = 0 := Iff.rfl

theorem HasPropagationLE.mono {R₁ R₂ : ℝ} {T : RoeHilbert X →L[ℂ] RoeHilbert X}
    (hT : HasPropagationLE R₁ T) (hR : R₁ ≤ R₂) : HasPropagationLE R₂ T :=
  ⟨hT.1.trans hR, fun x y hxy m n ↦ hT.2 x y (lt_of_le_of_lt hR hxy) m n⟩

theorem hasPropagationLE_zero_zero :
    HasPropagationLE (0 : ℝ) (0 : RoeHilbert X →L[ℂ] RoeHilbert X) :=
  ⟨le_rfl, fun _ _ _ _ _ ↦ by simp⟩

theorem hasPropagationLE_zero_id :
    HasPropagationLE (0 : ℝ) (ContinuousLinearMap.id ℂ (RoeHilbert X)) :=
  ⟨le_rfl, fun x y hxy m n ↦ by
    have hne : (x, m) ≠ (y, n) := fun h ↦ by
      have : x = y := congrArg Prod.fst h; subst this; simp at hxy
    simp [inner_ell2Basis_of_ne hne]⟩

theorem HasPropagationLE.add {R₁ R₂ : ℝ} {T S : RoeHilbert X →L[ℂ] RoeHilbert X}
    (hT : HasPropagationLE R₁ T) (hS : HasPropagationLE R₂ S) :
    HasPropagationLE (max R₁ R₂) (T + S) :=
  ⟨le_max_of_le_left hT.1, fun x y hxy m n ↦ by
    rw [add_apply, inner_add_right,
      hT.2 x y (lt_of_le_of_lt (le_max_left R₁ R₂) hxy) m n,
      hS.2 x y (lt_of_le_of_lt (le_max_right R₁ R₂) hxy) m n, add_zero]⟩

theorem HasPropagationLE.smul {R : ℝ} {T : RoeHilbert X →L[ℂ] RoeHilbert X}
    (hT : HasPropagationLE R T) (c : ℂ) : HasPropagationLE R (c • T) :=
  ⟨hT.1, fun x y hxy m n ↦ by rw [smul_apply, inner_smul_right, hT.2 x y hxy m n, mul_zero]⟩

theorem HasPropagationLE.star_op {R : ℝ} {T : RoeHilbert X →L[ℂ] RoeHilbert X}
    (hT : HasPropagationLE R T) : HasPropagationLE R (star T) :=
  ⟨hT.1, fun x y hxy m n ↦ by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      ← inner_conj_symm, hT.2 y x (by rwa [dist_comm]) n m, map_zero]⟩

private lemma lp_single_eq_smul_ell2Basis {X : Type u} [DecidableEq (X × ℕ)]
    (p : X × ℕ) (c : ℂ) : lp.single 2 p c = c • ell2Basis (X × ℕ) p := by
  ext q; by_cases hq : q = p
  · subst hq; simp
  · simp [ell2Basis_apply_of_ne hq, lp.single_apply, Pi.single_eq_of_ne hq]

theorem HasPropagationLE.comp {R₁ R₂ : ℝ} {T S : RoeHilbert X →L[ℂ] RoeHilbert X}
    (hT : HasPropagationLE R₁ T) (hS : HasPropagationLE R₂ S) :
    HasPropagationLE (R₁ + R₂) (T.comp S) := by
  classical
  have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  refine ⟨add_nonneg hT.1 hS.1, fun x y hxy m n ↦ ?_⟩
  let v := S (ell2Basis (X × ℕ) (x, m))
  let φ : RoeHilbert X →L[ℂ] ℂ := (innerSL ℂ (ell2Basis (X × ℕ) (y, n))).comp T
  have hmap := (lp.hasSum_single (by norm_num) v).map φ φ.continuous
  have hzero : (φ ∘ fun p : X × ℕ ↦ lp.single 2 p (v p)) = 0 := by
    ext p; rw [Function.comp_apply, lp_single_eq_smul_ell2Basis, map_smul, Pi.zero_apply]
    change v p * ⟪ell2Basis (X × ℕ) (y, n), T (ell2Basis (X × ℕ) p)⟫_ℂ = 0
    have htri := dist_triangle x p.1 y
    by_cases h1 : R₂ < dist x p.1
    · rw [show v p = 0 by simpa [v, inner_ell2Basis_left] using hS.2 x p.1 h1 m p.2, zero_mul]
    · rw [hT.2 p.1 y (by linarith) p.2 n, mul_zero]
  rw [hzero] at hmap; exact hmap.unique hasSum_zero

lemma HasPropagationLE.roeProj_comp_eq {R : ℝ} {T : RoeHilbert X →L[ℂ] RoeHilbert X}
    (hT : HasPropagationLE R T) (B : Set X) :
    let B' : Set X := { y : X | ∃ b ∈ B, dist b y ≤ R }
    (roeProj B').comp (T.comp (roeProj B)) = T.comp (roeProj B) := by
  classical
  have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  intro B'
  have hbasis : ∀ p : X × ℕ,
      (roeProj B').comp (T.comp (roeProj B)) (ell2Basis (X × ℕ) p) =
        T.comp (roeProj B) (ell2Basis (X × ℕ) p) := fun ⟨x, m⟩ ↦ by
    by_cases hx : x ∈ B
    · simp only [ContinuousLinearMap.comp_apply, roeProj_ell2Basis_of_mem hx]
      ext ⟨y, n⟩; by_cases hy : y ∈ B'
      · rw [roeProj_apply_of_mem _ hy]
      · rw [roeProj_apply_of_notMem _ hy]
        have h0 := hT.2 x y (by by_contra hle; exact hy ⟨x, hx, not_lt.mp hle⟩) m n
        rw [inner_ell2Basis_left] at h0; exact h0.symm
    · simp only [ContinuousLinearMap.comp_apply, roeProj_ell2Basis_of_notMem hx, map_zero]
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have hL := (lp.hasSum_single (by norm_num) f).map ((roeProj B').comp (T.comp (roeProj B)))
    ((roeProj B').comp (T.comp (roeProj B))).continuous
  have hR := (lp.hasSum_single (by norm_num) f).map (T.comp (roeProj B))
    (T.comp (roeProj B)).continuous
  rw [show (((roeProj B').comp (T.comp (roeProj B))) ∘ fun p : X × ℕ ↦ lp.single 2 p (f p)) =
      ((T.comp (roeProj B)) ∘ fun p : X × ℕ ↦ lp.single 2 p (f p)) by
    ext p; simp only [Function.comp_apply, lp_single_eq_smul_ell2Basis, map_smul, hbasis p]] at hL
  exact hL.unique hR

/-- An operator `T : RoeHilbert X →L[ℂ] RoeHilbert X` has **finite propagation** if there exists
`R ≥ 0` such that all matrix entries of `T` between points of `X` at distance `> R` vanish. -/
@[expose] def HasFinitePropagation (T : RoeHilbert X →L[ℂ] RoeHilbert X) : Prop :=
  ∃ R : ℝ, HasPropagationLE R T

@[grind =]
theorem hasFinitePropagation_iff (T : RoeHilbert X →L[ℂ] RoeHilbert X) :
    HasFinitePropagation T ↔
      ∃ R ≥ 0, ∀ (x y : X), R < dist x y → ∀ (m n : ℕ),
        ⟪ell2Basis (X × ℕ) (y, n), T (ell2Basis (X × ℕ) (x, m))⟫_ℂ = 0 := Iff.rfl

/-- Characterization of `HasFinitePropagation` in terms of `lp.single 2 (·, ·) 1`. -/
theorem hasFinitePropagation_iff_lp_single [DecidableEq X]
    (T : RoeHilbert X →L[ℂ] RoeHilbert X) :
    HasFinitePropagation T ↔
      ∃ R ≥ 0, ∀ (x y : X), R < dist x y → ∀ (m n : ℕ),
        ⟪lp.single 2 (y, n) (1 : ℂ), T (lp.single 2 (x, m) (1 : ℂ))⟫_ℂ = 0 := by
  have hbasis : ∀ p : X × ℕ, ell2Basis (X × ℕ) p = lp.single 2 p (1 : ℂ) := fun p ↦ by
    ext q; by_cases hq : q = p
    · subst hq; simp
    · simp [ell2Basis_apply_of_ne hq, lp.single_apply, Pi.single_eq_of_ne hq]
  simp only [hasFinitePropagation_iff, hbasis]

theorem hasFinitePropagation_zero :
    HasFinitePropagation (0 : RoeHilbert X →L[ℂ] RoeHilbert X) := ⟨0, hasPropagationLE_zero_zero⟩

theorem hasFinitePropagation_id :
    HasFinitePropagation (ContinuousLinearMap.id ℂ (RoeHilbert X)) := ⟨0, hasPropagationLE_zero_id⟩

theorem HasFinitePropagation.add {T S : RoeHilbert X →L[ℂ] RoeHilbert X}
    (hT : HasFinitePropagation T) (hS : HasFinitePropagation S) : HasFinitePropagation (T + S) :=
  let ⟨R₁, hR₁⟩ := hT; let ⟨R₂, hR₂⟩ := hS; ⟨max R₁ R₂, hR₁.add hR₂⟩

theorem HasFinitePropagation.smul {T : RoeHilbert X →L[ℂ] RoeHilbert X}
    (hT : HasFinitePropagation T) (c : ℂ) : HasFinitePropagation (c • T) :=
  let ⟨R, hR⟩ := hT; ⟨R, hR.smul c⟩

theorem HasFinitePropagation.comp {T S : RoeHilbert X →L[ℂ] RoeHilbert X}
    (hT : HasFinitePropagation T) (hS : HasFinitePropagation S) :
    HasFinitePropagation (T.comp S) :=
  let ⟨R₁, hR₁⟩ := hT; let ⟨R₂, hR₂⟩ := hS; ⟨R₁ + R₂, hR₁.comp hR₂⟩

theorem HasFinitePropagation.star_op {T : RoeHilbert X →L[ℂ] RoeHilbert X}
    (hT : HasFinitePropagation T) : HasFinitePropagation (star T) :=
  let ⟨R, hR⟩ := hT; ⟨R, hR.star_op⟩

/-- An operator `T : RoeHilbert X →L[ℂ] RoeHilbert X` is **locally compact** if for every bounded
subset `B ⊆ X`, both `roeProj B ∘ T` and `T ∘ roeProj B` are compact operators. -/
@[expose] def IsLocallyCompactOp (T : RoeHilbert X →L[ℂ] RoeHilbert X) : Prop :=
  ∀ B : Set X, Bornology.IsBounded B →
    IsCompactOperator ((roeProj B).comp T) ∧ IsCompactOperator (T.comp (roeProj B))

@[grind =]
theorem isLocallyCompactOp_iff (T : RoeHilbert X →L[ℂ] RoeHilbert X) :
    IsLocallyCompactOp T ↔
      ∀ B : Set X, Bornology.IsBounded B →
        IsCompactOperator ((roeProj B).comp T) ∧ IsCompactOperator (T.comp (roeProj B)) := Iff.rfl

theorem isLocallyCompactOp_zero :
    IsLocallyCompactOp (0 : RoeHilbert X →L[ℂ] RoeHilbert X) := fun _ _ ↦ by
  simp [isCompactOperator_zero]

theorem isLocallyCompactOp_of_isCompactOperator {T : RoeHilbert X →L[ℂ] RoeHilbert X}
    (hT : IsCompactOperator T) : IsLocallyCompactOp T := fun B _ ↦
  ⟨hT.clm_comp (roeProj B), hT.comp_clm (roeProj B)⟩

theorem IsLocallyCompactOp.add {T S : RoeHilbert X →L[ℂ] RoeHilbert X}
    (hT : IsLocallyCompactOp T) (hS : IsLocallyCompactOp S) : IsLocallyCompactOp (T + S) :=
  fun B hB ↦
    ⟨by rw [ContinuousLinearMap.comp_add]; exact (hT B hB).1.add (hS B hB).1,
     by rw [ContinuousLinearMap.add_comp]; exact (hT B hB).2.add (hS B hB).2⟩

theorem IsLocallyCompactOp.smul {T : RoeHilbert X →L[ℂ] RoeHilbert X}
    (hT : IsLocallyCompactOp T) (c : ℂ) : IsLocallyCompactOp (c • T) := fun B hB ↦
  ⟨by rw [ContinuousLinearMap.comp_smul]; exact (hT B hB).1.smul c,
   by rw [ContinuousLinearMap.smul_comp]; exact (hT B hB).2.smul c⟩

theorem IsLocallyCompactOp.comp {T S : RoeHilbert X →L[ℂ] RoeHilbert X}
    (hT : IsLocallyCompactOp T) (hS : IsLocallyCompactOp S) : IsLocallyCompactOp (T.comp S) :=
  fun B hB ↦
    ⟨by rw [← ContinuousLinearMap.comp_assoc]; exact (hT B hB).1.comp_clm S,
     by rw [ContinuousLinearMap.comp_assoc]; exact (hS B hB).2.clm_comp T⟩

theorem IsLocallyCompactOp.star_op {T : RoeHilbert X →L[ℂ] RoeHilbert X}
    (hT : IsLocallyCompactOp T) : IsLocallyCompactOp (star T) := fun B hB ↦ by
  have h1 : (roeProj B).comp (star T) = star (T.comp (roeProj B)) := by
    change roeProj B * star T = star (T * roeProj B); rw [star_mul, star_roeProj]
  have h2 : (star T).comp (roeProj B) = star ((roeProj B).comp T) := by
    change star T * roeProj B = star (roeProj B * T); rw [star_mul, star_roeProj]
  exact ⟨h1 ▸ (hT B hB).2.star, h2 ▸ (hT B hB).1.star⟩

private lemma isBounded_thickening_set {B : Set X} (hB : Bornology.IsBounded B) (R : ℝ) :
    Bornology.IsBounded { y : X | ∃ b ∈ B, dist b y ≤ R } := by
  rcases B.eq_empty_or_nonempty with rfl | ⟨b₀, _⟩
  · rw [show { y : X | ∃ b ∈ (∅ : Set X), dist b y ≤ R } = ∅ by ext; simp]
    exact Bornology.isBounded_empty
  · obtain ⟨M, hM⟩ := hB.subset_closedBall b₀
    refine (Metric.isBounded_closedBall (x := b₀) (r := M + R)).subset fun y ⟨b, hb, hby⟩ ↦ ?_
    rw [Metric.mem_closedBall]
    have h1 : dist y b ≤ R := by rwa [dist_comm]
    have h2 : dist b b₀ ≤ M := Metric.mem_closedBall.mp (hM hb)
    exact (dist_triangle y b b₀).trans (by linarith)

/-- Right ideal absorption: locally compact composed with finite propagation is locally compact. -/
theorem IsLocallyCompactOp.comp_of_hasFinitePropagation {T S : RoeHilbert X →L[ℂ] RoeHilbert X}
    (hT : IsLocallyCompactOp T) (hS : HasFinitePropagation S) : IsLocallyCompactOp (T.comp S) := by
  obtain ⟨R, hR⟩ := hS
  intro B hB
  refine ⟨by rw [← ContinuousLinearMap.comp_assoc]; exact (hT B hB).1.comp_clm S, ?_⟩
  let B' : Set X := { y : X | ∃ b ∈ B, dist b y ≤ R }
  rw [show (T.comp S).comp (roeProj B) = (T.comp (roeProj B')).comp (S.comp (roeProj B)) by
    rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hR.roeProj_comp_eq B]]
  exact (hT B' (isBounded_thickening_set hB R)).2.comp_clm (S.comp (roeProj B))

/-- Left ideal absorption: finite propagation composed with locally compact is locally compact. -/
theorem HasFinitePropagation.comp_isLocallyCompactOp {T S : RoeHilbert X →L[ℂ] RoeHilbert X}
    (hT : HasFinitePropagation T) (hS : IsLocallyCompactOp S) : IsLocallyCompactOp (T.comp S) := by
  have h := (hS.star_op.comp_of_hasFinitePropagation hT.star_op).star_op
  have heq : star ((star S).comp (star T)) = T.comp S := by
    change star (star S * star T) = T * S; rw [star_mul, star_star, star_star]
  exact heq ▸ h

end PropagationAndLocalCompactness

/-- The **algebraic Roe $*$-algebra** $\mathbb{C}[X]$ of finite-propagation locally-compact
operators on `RoeHilbert X` (a `NonUnitalStarSubalgebra` since `1` is not locally compact for
nonempty `X`). -/
@[expose] noncomputable def algebraicRoeAlgebra (X : Type u) [PseudoMetricSpace X] :
    NonUnitalStarSubalgebra ℂ (RoeHilbert X →L[ℂ] RoeHilbert X) where
  carrier := { T | HasFinitePropagation T ∧ IsLocallyCompactOp T }
  zero_mem' := ⟨hasFinitePropagation_zero, isLocallyCompactOp_zero⟩
  add_mem' hT hS := ⟨hT.1.add hS.1, hT.2.add hS.2⟩
  mul_mem' hT hS := ⟨hT.1.comp hS.1, hT.2.comp hS.2⟩
  smul_mem' c _ hT := ⟨hT.1.smul c, hT.2.smul c⟩
  star_mem' hT := ⟨hT.1.star_op, hT.2.star_op⟩

@[grind =]
theorem mem_algebraicRoeAlgebra_iff {X : Type u} [PseudoMetricSpace X]
    (T : RoeHilbert X →L[ℂ] RoeHilbert X) :
    T ∈ algebraicRoeAlgebra X ↔ HasFinitePropagation T ∧ IsLocallyCompactOp T := Iff.rfl

/-- The **concrete Roe $C^*$-subalgebra** $C^*(X) \subseteq \mathcal{B}(H_X)$, the operator-norm
closure of `algebraicRoeAlgebra X`. -/
@[expose] noncomputable def roeAlgebraSubalgebra (X : Type u) [PseudoMetricSpace X] :
    NonUnitalStarSubalgebra ℂ (RoeHilbert X →L[ℂ] RoeHilbert X) :=
  (algebraicRoeAlgebra X).topologicalClosure

instance instIsClosedRoeAlgebraSubalgebra (X : Type u) [PseudoMetricSpace X] :
    IsClosed (roeAlgebraSubalgebra X : Set (RoeHilbert X →L[ℂ] RoeHilbert X)) :=
  (algebraicRoeAlgebra X).isClosed_topologicalClosure

/-- The **concrete Roe $C^*$-algebra** $C^*(X)$ of `X`, inheriting `NonUnitalCStarAlgebra`,
`PartialOrder`, and `StarOrderedRing`. -/
abbrev RoeAlgebra (X : Type u) [PseudoMetricSpace X] : Type u := ↥(roeAlgebraSubalgebra X)

instance instStarOrderedRingRoeAlgebra (X : Type u) [PseudoMetricSpace X] :
    StarOrderedRing (RoeAlgebra X) :=
  (fun {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) [IsClosed (S : Set (H →L[ℂ] H))] ↦
    Subtype.starOrderedRing (𝕜 := ℂ) S) (roeAlgebraSubalgebra X)

/-- Every operator in `roeAlgebraSubalgebra X` is locally compact. -/
theorem isLocallyCompactOp_of_mem_roeAlgebraSubalgebra {X : Type u} [PseudoMetricSpace X]
    {T : RoeHilbert X →L[ℂ] RoeHilbert X} (hT : T ∈ roeAlgebraSubalgebra X) :
    IsLocallyCompactOp T := fun B hB ↦ by
  let compL := ContinuousLinearMap.compL ℂ (RoeHilbert X) (RoeHilbert X) (RoeHilbert X)
  exact ⟨closure_minimal (fun _ hS ↦ (hS.2 B hB).1)
      (isClosed_setOfPred_isCompactOperator.preimage (compL (roeProj B)).continuous) hT,
    closure_minimal (fun _ hS ↦ (hS.2 B hB).2)
      (isClosed_setOfPred_isCompactOperator.preimage (compL.flip (roeProj B)).continuous) hT⟩

section DualRoeAlgebra

/-- A non-unital $*$-homomorphism $\rho : C_0(P_R(X), \mathbb{C}) \to \mathcal{B}(H_X)$ is a
**controlled ample coarse representation** at scale `R` if it is nondegenerate, ample, boundedly
approximable, and has finite support-propagation coupling between `P_R(X)` and `X`. -/
@[expose] def IsCoarseRepresentation (X : Type u) [PseudoMetricSpace X] (R : ℝ)
    (ρ : C₀(VietorisRipsComplex X R, ℂ) →⋆ₙₐ[ℂ] (RoeHilbert X →L[ℂ] RoeHilbert X)) : Prop :=
  Dense (Submodule.span ℂ { v : RoeHilbert X |
      ∃ (f : C₀(VietorisRipsComplex X R, ℂ)) (ξ : RoeHilbert X), v = ρ f ξ } :
      Set (RoeHilbert X)) ∧
    (∀ f : C₀(VietorisRipsComplex X R, ℂ), IsCompactOperator (ρ f) → f = 0) ∧
    (∀ (f : C₀(VietorisRipsComplex X R, ℂ)) (ε : ℝ), 0 < ε →
      ∃ (g : C₀(VietorisRipsComplex X R, ℂ)) (B : Set X),
        Bornology.IsBounded B ∧ ‖ρ f - ρ g‖ < ε ∧
          (roeProj B).comp (ρ g) = ρ g ∧ (ρ g).comp (roeProj B) = ρ g) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (f : C₀(VietorisRipsComplex X R, ℂ)) (B : Set X),
      (∀ z ∈ tsupport f, ∀ v ∈ z.1.support, ∀ x ∈ B, C < dist v x) →
        (roeProj B).comp (ρ f) = 0 ∧ (ρ f).comp (roeProj B) = 0)

/-- The unital **algebraic Paschke--Higson--Roe dual $*$-algebra**
$D^*_{\mathrm{alg}}(P_R(X), \rho)$ of finite-propagation pseudolocal operators on `RoeHilbert X`. -/
@[expose] noncomputable def algebraicDualRoeAlgebra (X : Type u) [PseudoMetricSpace X] (R : ℝ)
    (ρ : C₀(VietorisRipsComplex X R, ℂ) →⋆ₙₐ[ℂ] (RoeHilbert X →L[ℂ] RoeHilbert X)) :
    StarSubalgebra ℂ (RoeHilbert X →L[ℂ] RoeHilbert X) where
  carrier := { T | HasFinitePropagation T ∧
    ∀ f : C₀(VietorisRipsComplex X R, ℂ), IsCompactOperator (ρ f * T - T * ρ f) }
  one_mem' := ⟨hasFinitePropagation_id, fun f ↦ by simp [isCompactOperator_zero]⟩
  zero_mem' := ⟨hasFinitePropagation_zero, fun f ↦ by simp [isCompactOperator_zero]⟩
  add_mem' {T S} hT hS := ⟨hT.1.add hS.1, fun f ↦ by
    rw [show ρ f * (T + S) - (T + S) * ρ f = (ρ f * T - T * ρ f) + (ρ f * S - S * ρ f) by
      noncomm_ring]; exact (hT.2 f).add (hS.2 f)⟩
  mul_mem' {T S} hT hS := ⟨hT.1.comp hS.1, fun f ↦ by
    rw [show ρ f * (T * S) - (T * S) * ρ f = (ρ f * T - T * ρ f) * S + T * (ρ f * S - S * ρ f) by
      noncomm_ring]; exact ((hT.2 f).comp_clm S).add ((hS.2 f).clm_comp T)⟩
  algebraMap_mem' c := ⟨hasFinitePropagation_id.smul c, fun f ↦ by
    rw [show ρ f * algebraMap ℂ _ c - algebraMap ℂ _ c * ρ f = 0 by rw [Algebra.commutes, sub_self]]
    exact isCompactOperator_zero⟩
  star_mem' {T} hT := ⟨hT.1.star_op, fun f ↦ by
    rw [show ρ f * star T - star T * ρ f = -(star (ρ (star f) * T - T * ρ (star f))) by
      rw [star_sub, star_mul, star_mul, map_star, star_star]; abel]
    exact (hT.2 (star f)).star.neg⟩

/-- The **Paschke--Higson--Roe dual $C^*$-subalgebra** $D^*(P_R(X), \rho)$. -/
@[expose] noncomputable def dualRoeAlgebraSubalgebra (X : Type u) [PseudoMetricSpace X] (R : ℝ)
    (ρ : C₀(VietorisRipsComplex X R, ℂ) →⋆ₙₐ[ℂ] (RoeHilbert X →L[ℂ] RoeHilbert X)) :
    StarSubalgebra ℂ (RoeHilbert X →L[ℂ] RoeHilbert X) :=
  (algebraicDualRoeAlgebra X R ρ).topologicalClosure

instance instIsClosedDualRoeAlgebraSubalgebra (X : Type u) [PseudoMetricSpace X] (R : ℝ)
    (ρ : C₀(VietorisRipsComplex X R, ℂ) →⋆ₙₐ[ℂ] (RoeHilbert X →L[ℂ] RoeHilbert X)) :
    IsClosed (dualRoeAlgebraSubalgebra X R ρ : Set (RoeHilbert X →L[ℂ] RoeHilbert X)) :=
  (algebraicDualRoeAlgebra X R ρ).isClosed_topologicalClosure

/-- The unital **Paschke--Higson--Roe dual $C^*$-algebra** $D^*(P_R(X), \rho)$. -/
abbrev DualRoeAlgebra (X : Type u) [PseudoMetricSpace X] (R : ℝ)
    (ρ : C₀(VietorisRipsComplex X R, ℂ) →⋆ₙₐ[ℂ] (RoeHilbert X →L[ℂ] RoeHilbert X)) : Type u :=
  ↥(dualRoeAlgebraSubalgebra X R ρ)

instance instStarOrderedRingDualRoeAlgebra (X : Type u) [PseudoMetricSpace X] (R : ℝ)
    (ρ : C₀(VietorisRipsComplex X R, ℂ) →⋆ₙₐ[ℂ] (RoeHilbert X →L[ℂ] RoeHilbert X)) :
    StarOrderedRing (DualRoeAlgebra X R ρ) :=
  (fun {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) [IsClosed (S : Set (H →L[ℂ] H))] ↦
    Subtype.starOrderedRing (𝕜 := ℂ) S) (dualRoeAlgebraSubalgebra X R ρ)

variable {X : Type u} [PseudoMetricSpace X]

/-- For any controlled coarse representation `ρ`, every locally compact operator `T` satisfies
`IsCompactOperator (ρ f * T)` and `IsCompactOperator (T * ρ f)`. -/
theorem IsCoarseRepresentation.isCompactOperator_mul_of_isLocallyCompactOp {R : ℝ}
    {ρ : C₀(VietorisRipsComplex X R, ℂ) →⋆ₙₐ[ℂ] (RoeHilbert X →L[ℂ] RoeHilbert X)}
    (hρ : IsCoarseRepresentation X R ρ) {T : RoeHilbert X →L[ℂ] RoeHilbert X}
    (hT : IsLocallyCompactOp T) (f : C₀(VietorisRipsComplex X R, ℂ)) :
    IsCompactOperator (ρ f * T) ∧ IsCompactOperator (T * ρ f) := by
  have hleft : ∀ {S : RoeHilbert X →L[ℂ] RoeHilbert X} (_ : IsLocallyCompactOp S)
      (h : C₀(VietorisRipsComplex X R, ℂ)), IsCompactOperator (ρ h * S) := fun {S} hS h ↦ by
    have hcl : ρ h * S ∈ closure { U : RoeHilbert X →L[ℂ] RoeHilbert X | IsCompactOperator U } := by
      rw [Metric.mem_closure_iff]; intro ε hε
      obtain ⟨g, B, hB, hdist, -, hRg⟩ := hρ.2.2.1 h (ε / (‖S‖ + 1)) (by positivity)
      refine ⟨ρ g * S, ?_, ?_⟩
      · change IsCompactOperator ((ρ g).comp S)
        rw [← hRg, ContinuousLinearMap.comp_assoc]; exact (hS B hB).1.clm_comp (ρ g)
      · rw [dist_eq_norm, ← sub_mul]
        calc ‖(ρ h - ρ g) * S‖ ≤ ‖ρ h - ρ g‖ * ‖S‖ := norm_mul_le _ _
          _ ≤ (ε / (‖S‖ + 1)) * ‖S‖ := mul_le_mul_of_nonneg_right hdist.le (norm_nonneg S)
          _ < (ε / (‖S‖ + 1)) * (‖S‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one ‖S‖) (by positivity)
          _ = ε := div_mul_cancel₀ ε (by positivity)
    rwa [isClosed_setOfPred_isCompactOperator.closure_eq] at hcl
  exact ⟨hleft hT f, by simpa [star_mul, map_star] using (hleft hT.star_op (star f)).star⟩

/-- For any controlled coarse representation `ρ`, `C*(X) ≤ D*(P_R(X), ρ)`. -/
theorem roeAlgebraSubalgebra_le_dualRoeAlgebraSubalgebra {R : ℝ}
    {ρ : C₀(VietorisRipsComplex X R, ℂ) →⋆ₙₐ[ℂ] (RoeHilbert X →L[ℂ] RoeHilbert X)}
    (hρ : IsCoarseRepresentation X R ρ) :
    roeAlgebraSubalgebra X ≤ (dualRoeAlgebraSubalgebra X R ρ).toNonUnitalStarSubalgebra :=
  NonUnitalStarSubalgebra.topologicalClosure_minimal _ (fun _ hT ↦
    StarSubalgebra.le_topologicalClosure _ ⟨hT.1, fun f ↦
      let ⟨h1, h2⟩ := hρ.isCompactOperator_mul_of_isLocallyCompactOp hT.2 f; h1.sub h2⟩)
    (instIsClosedDualRoeAlgebraSubalgebra X R ρ)

/-- `roeAlgebraSubalgebra X` is a left ideal in `dualRoeAlgebraSubalgebra X R ρ`. -/
theorem mul_mem_roeAlgebraSubalgebra_of_mem_dualRoeAlgebraSubalgebra_left {R : ℝ}
    {ρ : C₀(VietorisRipsComplex X R, ℂ) →⋆ₙₐ[ℂ] (RoeHilbert X →L[ℂ] RoeHilbert X)}
    {S T : RoeHilbert X →L[ℂ] RoeHilbert X}
    (hS : S ∈ dualRoeAlgebraSubalgebra X R ρ) (hT : T ∈ roeAlgebraSubalgebra X) :
    S * T ∈ roeAlgebraSubalgebra X := by
  have h2 : ∀ A ∈ algebraicDualRoeAlgebra X R ρ, ∀ B ∈ roeAlgebraSubalgebra X,
      A * B ∈ roeAlgebraSubalgebra X := fun A hA B hB ↦
    closure_minimal (s := (algebraicRoeAlgebra X : Set (RoeHilbert X →L[ℂ] RoeHilbert X)))
      (t := { U | A * U ∈ roeAlgebraSubalgebra X })
      (fun _ hU ↦ NonUnitalStarSubalgebra.le_topologicalClosure (algebraicRoeAlgebra X)
        ⟨hA.1.comp hU.1, hA.1.comp_isLocallyCompactOp hU.2⟩)
      ((instIsClosedRoeAlgebraSubalgebra X).preimage (continuous_const.mul continuous_id)) hB
  exact closure_minimal
    (s := (algebraicDualRoeAlgebra X R ρ : Set (RoeHilbert X →L[ℂ] RoeHilbert X)))
    (t := { A | A * T ∈ roeAlgebraSubalgebra X }) (fun A hA ↦ h2 A hA T hT)
    ((instIsClosedRoeAlgebraSubalgebra X).preimage (continuous_id.mul continuous_const)) hS

/-- `roeAlgebraSubalgebra X` is a right ideal in `dualRoeAlgebraSubalgebra X R ρ`. -/
theorem mul_mem_roeAlgebraSubalgebra_of_mem_dualRoeAlgebraSubalgebra_right {R : ℝ}
    {ρ : C₀(VietorisRipsComplex X R, ℂ) →⋆ₙₐ[ℂ] (RoeHilbert X →L[ℂ] RoeHilbert X)}
    {T S : RoeHilbert X →L[ℂ] RoeHilbert X}
    (hT : T ∈ roeAlgebraSubalgebra X) (hS : S ∈ dualRoeAlgebraSubalgebra X R ρ) :
    T * S ∈ roeAlgebraSubalgebra X := by
  simpa [star_mul] using star_mem
    (mul_mem_roeAlgebraSubalgebra_of_mem_dualRoeAlgebraSubalgebra_left (star_mem hS) (star_mem hT))

/-- Canonical inclusion $*$-homomorphism $C^*(X) \hookrightarrow D^*(P_R(X), \rho)$. -/
@[expose] noncomputable def roeToDualRoeStarHom {R : ℝ}
    {ρ : C₀(VietorisRipsComplex X R, ℂ) →⋆ₙₐ[ℂ] (RoeHilbert X →L[ℂ] RoeHilbert X)}
    (hρ : IsCoarseRepresentation X R ρ) :
    RoeAlgebra X →⋆ₙₐ[ℂ] DualRoeAlgebra X R ρ where
  toFun T := ⟨T.1, roeAlgebraSubalgebra_le_dualRoeAlgebraSubalgebra hρ T.2⟩
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

@[simp, grind =]
theorem coe_roeToDualRoeStarHom {R : ℝ}
    {ρ : C₀(VietorisRipsComplex X R, ℂ) →⋆ₙₐ[ℂ] (RoeHilbert X →L[ℂ] RoeHilbert X)}
    (hρ : IsCoarseRepresentation X R ρ) (T : RoeAlgebra X) :
    ((roeToDualRoeStarHom hρ T : DualRoeAlgebra X R ρ) :
      RoeHilbert X →L[ℂ] RoeHilbert X) = T.1 := rfl

theorem roeToDualRoeStarHom_injective {R : ℝ}
    {ρ : C₀(VietorisRipsComplex X R, ℂ) →⋆ₙₐ[ℂ] (RoeHilbert X →L[ℂ] RoeHilbert X)}
    (hρ : IsCoarseRepresentation X R ρ) :
    Function.Injective (roeToDualRoeStarHom hρ) :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun d : DualRoeAlgebra X R ρ ↦ d.1) h)

end DualRoeAlgebra

end RoeAlgebra

/-! ## Section 4: Coarse Baum--Connes Conjecture and $\ell^p$-Coarse-Embedding Predicates -/

section CoarseBaumConnes

/-- **Locally finite $K$-homology**
$K_i^{\mathrm{lf}}(Y) \coloneqq \mathrm{KK}_i(C_0(Y, \mathbb{C}), \mathbb{C})$ in degree `i`. -/
abbrev LocallyFiniteKHomology (i : Fin 2) (Y : Type u) [TopologicalSpace Y] : Type (u + 1) :=
  UngradedKK i C₀(Y, ℂ) PUnitComplex.{u}

/-- Covariant pushforward on locally finite $K$-homology induced by `φ : CocompactMap Y₁ Y₂`. -/
@[expose] noncomputable def locallyFiniteKHomologyMap (i : Fin 2) {Y₁ Y₂ : Type u}
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] (φ : CocompactMap Y₁ Y₂) :
    LocallyFiniteKHomology i Y₁ →+ LocallyFiniteKHomology i Y₂ :=
  kasparovKKDegComapLeft i (f := c0PullbackStarHom φ)
    ⟨fun _ ↦ rfl, fun g f ↦
      (congrArg (c0PullbackStarHom φ) (CStarAction.trivial_apply g f)).trans
        (CStarAction.trivial_apply g _).symm⟩

/-- Transition homomorphism $K_i^{\mathrm{lf}}(P_{R_1}(X)) \to_+ K_i^{\mathrm{lf}}(P_{R_2}(X))$
for $R_1 \le R_2$. -/
@[expose] noncomputable def ripsKHomologyTransition (X : Type u) [PseudoMetricSpace X] (i : Fin 2)
    {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    LocallyFiniteKHomology i (VietorisRipsComplex X R₁) →+
      LocallyFiniteKHomology i (VietorisRipsComplex X R₂) :=
  locallyFiniteKHomologyMap i (VietorisRipsComplex.inclusionCocompactMap hR)

/-- Family of colimit inclusions $\iota_R : K_i^{\mathrm{lf}}(P_R(X)) \to_+ \mathrm{KX}_i(X)$ for
$R > 0$. -/
abbrev RipsKHomologyInclusion (X : Type u) [PseudoMetricSpace X]
    (kx : Fin 2 → Type (u + 1)) [∀ i, AddCommGroup (kx i)] :=
  ∀ (i : Fin 2) (R : ℝ), 0 < R → LocallyFiniteKHomology i (VietorisRipsComplex X R) →+ kx i

/-- Predicate asserting `(kx, incl)` realizes the direct limit
$\varinjlim_{R \to \infty} K_i^{\mathrm{lf}}(P_R(X))$. -/
@[expose] def IsRipsKHomologyColimit (X : Type u) [PseudoMetricSpace X]
    (kx : Fin 2 → Type (u + 1)) [∀ i, AddCommGroup (kx i)]
    (incl : RipsKHomologyInclusion X kx) : Prop :=
  (∀ (i : Fin 2) {R₁ R₂ : ℝ} (h₁ : 0 < R₁) (h₂ : 0 < R₂) (hR : R₁ ≤ R₂),
    (incl i R₂ h₂).comp (ripsKHomologyTransition X i hR) = incl i R₁ h₁) ∧
  (∀ (i : Fin 2) (z : kx i), ∃ (R : ℝ) (hR : 0 < R), z ∈ Set.range (incl i R hR)) ∧
  (∀ (i : Fin 2) (M : Type (u + 1)) [AddCommGroup M]
    (cocone : ∀ (R : ℝ), 0 < R → LocallyFiniteKHomology i (VietorisRipsComplex X R) →+ M),
    (∀ {R₁ R₂ : ℝ} (h₁ : 0 < R₁) (h₂ : 0 < R₂) (hR : R₁ ≤ R₂),
      (cocone R₂ h₂).comp (ripsKHomologyTransition X i hR) = cocone R₁ h₁) →
    ∃! Φ : kx i →+ M, ∀ (R : ℝ) (hR : 0 < R), Φ.comp (incl i R hR) = cocone R hR)

/-- Degree-`0` `KK`-class `[f] ∈ KK_0(A, B)` of `f : A →⋆ₙₐ[ℂ] B` into `σ`-unital `B`. -/
@[expose] noncomputable def ungradedKKOfStarHom {A B : Type u} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (hB : IsSigmaUnitalCStarAlgebra B) (f : A →⋆ₙₐ[ℂ] B) : UngradedKK 0 A B :=
  KasparovKK.ofStarHom hB (f := f)
    ⟨fun _ ↦ rfl, fun g a ↦
      (congrArg f (CStarAction.trivial_apply g a)).trans (CStarAction.trivial_apply g _).symm⟩

/-- Concrete operator $K$-theory group $K_i(A)$ ($K_0(A)$ for $i = 0$ and $K_1(A)$ for $i = 1$)
defined via projections and unitaries in matrix algebras over $\tilde{A}$, requiring neither
separability nor $\sigma$-unitality of $A$. -/
@[expose] def ConcreteOperatorKTheory (i : Fin 2) (A : Type u) [NonUnitalCStarAlgebra A] : Type u :=
  match i with
  | 0 => CStarAlgebra.NonUnitalK0 A
  | 1 => CStarAlgebra.NonUnitalK1 A

noncomputable instance instAddCommGroupConcreteOperatorKTheory (i : Fin 2) (A : Type u)
    [NonUnitalCStarAlgebra A] : AddCommGroup (ConcreteOperatorKTheory.{u} i A) :=
  match i with
  | 0 => inferInstanceAs (AddCommGroup (CStarAlgebra.NonUnitalK0 A))
  | 1 => inferInstanceAs (AddCommGroup (CStarAlgebra.NonUnitalK1 A))

/-- Canonical six-term exact sequence connecting homomorphism
$\partial_i : K_{i+1}(Q) \to_+ K_i(I)$ for a short exact sequence
$0 \to I \xrightarrow{j} E \xrightarrow{q} Q \to 0$ of $C^*$-algebras: the index map
`CStarAlgebra.NonUnitalK1.indexMap` in degree `i = 0` and the exponential map
`CStarAlgebra.NonUnitalK0.expMap` in degree `i = 1`. -/
@[expose] noncomputable def concreteKTheoryBoundaryMap (i : Fin 2)
    {I E Q : Type u} [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra Q]
    {j : I →⋆ₙₐ[ℂ] E} {q : E →⋆ₙₐ[ℂ] Q}
    (hj : Function.Injective j) (hq : Function.Surjective q)
    (hexact : ∀ e, q e = 0 ↔ e ∈ Set.range j) :
    ConcreteOperatorKTheory.{u} (i + 1) Q →+ ConcreteOperatorKTheory.{u} i I :=
  match i with
  | 0 => CStarAlgebra.NonUnitalK1.indexMap hj hq hexact
  | 1 => CStarAlgebra.NonUnitalK0.expMap hj hq hexact

/-- Predicate asserting `asm` is the **Coarse Baum--Connes assembly map**
$\mu_X : \varinjlim_{R \to \infty} K_i^{\mathrm{lf}}(P_R(X)) \to K_i(C^*(X))$, factoring at every
scale `R > 0`, controlled ample representation `ρ`, and quotient `0 → C*(X) → D*(P_R(X), ρ) → Q → 0`
through Paschke duality $K_i^{\mathrm{lf}}(P_R(X)) \simeq K_{i+1}(Q)$ and the canonical six-term
exact sequence boundary homomorphism $\partial_i : K_{i+1}(Q) \to K_i(C^*(X))$
(`NonUnitalK1.indexMap` in degree `0` and `NonUnitalK0.expMap` in degree `1`). -/
@[expose] def IsCoarseBaumConnesAssemblyMap (X : Type u) [PseudoMetricSpace X]
    (kx : Fin 2 → Type (u + 1)) [∀ i, AddCommGroup (kx i)]
    (incl : RipsKHomologyInclusion X kx)
    (asm : ∀ i : Fin 2, kx i →+ ConcreteOperatorKTheory.{u} i (RoeAlgebra X)) : Prop :=
  IsRipsKHomologyColimit X kx incl ∧
    ∀ (R : ℝ) (hR : 0 < R)
      (ρ : C₀(VietorisRipsComplex X R, ℂ) →⋆ₙₐ[ℂ] (RoeHilbert X →L[ℂ] RoeHilbert X))
      (hρ : IsCoarseRepresentation X R ρ)
      (Q : Type u) [NonUnitalCStarAlgebra Q]
      (q : DualRoeAlgebra X R ρ →⋆ₙₐ[ℂ] Q)
      (hq : Function.Surjective q)
      (hexact : ∀ d : DualRoeAlgebra X R ρ, q d = 0 ↔ d ∈ Set.range (roeToDualRoeStarHom hρ)),
      ∃ (θ : ∀ i : Fin 2,
        LocallyFiniteKHomology i (VietorisRipsComplex X R) ≃+
          ConcreteOperatorKTheory.{u} (i + 1) Q),
        ∀ (i : Fin 2) (w : LocallyFiniteKHomology i (VietorisRipsComplex X R)),
          asm i (incl i R hR w) =
            concreteKTheoryBoundaryMap i (roeToDualRoeStarHom_injective hρ) hq hexact (θ i w)

/-- **Coarse Baum--Connes Conjecture** for a metric space `X` (open conjecture for general
bounded-geometry metric spaces; canonical (under standard Lean axioms) `Prop`, never `megatheorem`):
the coarse assembly map $\mu_X$ is bijective in both degrees `i ∈ {0, 1}`. -/
@[expose] def CoarseBaumConnesConjecture (X : Type u) [MetricSpace X] : Prop :=
  ∃ (kx : Fin 2 → Type (u + 1)) (_ : ∀ i, AddCommGroup (kx i)) (incl : RipsKHomologyInclusion X kx)
    (asm : ∀ i : Fin 2, kx i →+ ConcreteOperatorKTheory.{u} i (RoeAlgebra X)),
    IsCoarseBaumConnesAssemblyMap X kx incl asm ∧ ∀ i : Fin 2, Function.Bijective (asm i)

@[grind =]
theorem coarseBaumConnesConjecture_iff (X : Type u) [MetricSpace X] :
    CoarseBaumConnesConjecture X ↔
      ∃ (kx : Fin 2 → Type (u + 1)) (_ : ∀ i, AddCommGroup (kx i))
        (incl : RipsKHomologyInclusion X kx)
        (asm : ∀ i : Fin 2, kx i →+ ConcreteOperatorKTheory.{u} i (RoeAlgebra X)),
        IsCoarseBaumConnesAssemblyMap X kx incl asm ∧ ∀ i : Fin 2, Function.Bijective (asm i) :=
  Iff.rfl

/-- Metric coarse structure on $\ell^p(\mathbb{N}, \mathbb{R})$ for any real exponent `p ≥ 1`. -/
noncomputable abbrev lpRealCoarseSpace (p : ℝ) (hp : 1 ≤ p) :
    CoarseSpace (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) :=
  @CoarseSpace.ofPseudoMetricSpace (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
    (@lp.normedAddCommGroup ℕ (fun _ ↦ ℝ) (ENNReal.ofReal p) (fun _ ↦ inferInstance)
      ⟨ENNReal.one_le_ofReal.mpr hp⟩).toPseudoMetricSpace

/-- **Kasparov--Yu $\ell^p$-Coarse-Embedding Strong Novikov Predicate** (`Prop` under standard Lean
axioms): every countable discrete group `Γ` with a proper left-invariant metric admitting a coarse
embedding into $\ell^p(\mathbb{N}, \mathbb{R})$ ($1 \le p < \infty$) satisfies
`StrongNovikovConjecture Γ`. -/
@[expose] def StrongNovikovOfLpCoarseEmbedding.{v} : Prop :=
  ∀ (Γ : Type v) [Group Γ] [MetricSpace Γ] [DiscreteTopology Γ] [Countable Γ] [ProperSpace Γ]
    [IsIsometricSMul Γ Γ] (p : ℝ) (hp : 1 ≤ p),
    (∃ f : Γ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p),
      @CoarseSpace.IsCoarseEmbedding Γ (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
        (CoarseSpace.ofPseudoMetricSpace Γ) (lpRealCoarseSpace p hp) f) →
    StrongNovikovConjecture Γ

@[grind =]
theorem strongNovikovOfLpCoarseEmbedding_iff :
    StrongNovikovOfLpCoarseEmbedding.{u} ↔
      ∀ (Γ : Type u) [Group Γ] [MetricSpace Γ] [DiscreteTopology Γ] [Countable Γ] [ProperSpace Γ]
        [IsIsometricSMul Γ Γ] (p : ℝ) (hp : 1 ≤ p),
        (∃ f : Γ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p),
          @CoarseSpace.IsCoarseEmbedding Γ (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
            (CoarseSpace.ofPseudoMetricSpace Γ) (lpRealCoarseSpace p hp) f) →
        StrongNovikovConjecture Γ := Iff.rfl

theorem StrongNovikovOfLpCoarseEmbedding.strongNovikovConjecture {Γ : Type u} [Group Γ]
    [MetricSpace Γ] [DiscreteTopology Γ] [Countable Γ] [ProperSpace Γ] [IsIsometricSMul Γ Γ]
    {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hKY : StrongNovikovOfLpCoarseEmbedding.{u})
    {f : Γ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)}
    (hf : @CoarseSpace.IsCoarseEmbedding Γ (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
      (CoarseSpace.ofPseudoMetricSpace Γ)
      (CoarseSpace.ofPseudoMetricSpace (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))) f) :
    StrongNovikovConjecture Γ := hKY Γ p hp ⟨f, hf⟩

/-- **$\ell^p$-Coarse-Embedding Coarse Baum--Connes Predicate** (`Prop` under standard Lean axioms):
every discrete metric space `X` with bounded geometry admitting a coarse embedding into
$\ell^p(\mathbb{N}, \mathbb{R})$ ($1 \le p < \infty$) satisfies `CoarseBaumConnesConjecture X`. -/
@[expose] def CoarseBaumConnesOfLpCoarseEmbedding.{v} : Prop :=
  ∀ (X : Type v) [MetricSpace X] [DiscreteTopology X],
    @CoarseSpace.IsUniformlyLocallyFinite X (CoarseSpace.ofPseudoMetricSpace X) →
    ∀ (p : ℝ) (hp : 1 ≤ p),
      (∃ f : X → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p),
        @CoarseSpace.IsCoarseEmbedding X (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
          (CoarseSpace.ofPseudoMetricSpace X) (lpRealCoarseSpace p hp) f) →
      CoarseBaumConnesConjecture X

@[grind =]
theorem coarseBaumConnesOfLpCoarseEmbedding_iff :
    CoarseBaumConnesOfLpCoarseEmbedding.{u} ↔
      ∀ (X : Type u) [MetricSpace X] [DiscreteTopology X],
        @CoarseSpace.IsUniformlyLocallyFinite X (CoarseSpace.ofPseudoMetricSpace X) →
        ∀ (p : ℝ) (hp : 1 ≤ p),
          (∃ f : X → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p),
            @CoarseSpace.IsCoarseEmbedding X (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
              (CoarseSpace.ofPseudoMetricSpace X) (lpRealCoarseSpace p hp) f) →
          CoarseBaumConnesConjecture X := Iff.rfl

theorem CoarseBaumConnesOfLpCoarseEmbedding.coarseBaumConnesConjecture {X : Type u}
    [MetricSpace X] [DiscreteTopology X]
    (hBG : @CoarseSpace.IsUniformlyLocallyFinite X (CoarseSpace.ofPseudoMetricSpace X))
    {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hCBC : CoarseBaumConnesOfLpCoarseEmbedding.{u})
    {f : X → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)}
    (hf : @CoarseSpace.IsCoarseEmbedding X (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
      (CoarseSpace.ofPseudoMetricSpace X)
      (CoarseSpace.ofPseudoMetricSpace (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))) f) :
    CoarseBaumConnesConjecture X := hCBC X hBG p hp ⟨f, hf⟩

/-- Every discrete group with a proper left-invariant metric has bounded geometry. -/
theorem isUniformlyLocallyFinite_of_properSpace_isIsometricSMul (Γ : Type u) [Group Γ]
    [MetricSpace Γ] [DiscreteTopology Γ] [ProperSpace Γ] [IsIsometricSMul Γ Γ] :
    @CoarseSpace.IsUniformlyLocallyFinite Γ (CoarseSpace.ofPseudoMetricSpace Γ) := by
  rw [@CoarseSpace.isUniformlyLocallyFinite_iff Γ (CoarseSpace.ofPseudoMetricSpace Γ)]
  intro E hE
  obtain ⟨R, _, hR⟩ := CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mp hE
  obtain ⟨m, hm⟩ := ((isCompact_closedBall (1 : Γ) R).finite_of_discrete).exists_encard_eq_coe
  refine ⟨m, fun x ↦ ?_⟩
  have hmaps : Set.MapsTo (fun y : Γ ↦ x⁻¹ * y) (Set.univ ∩ E.image {x})
      (Metric.closedBall (1 : Γ) R) := by
    rintro y ⟨-, z, hz, hzy⟩
    have hdist : dist x y ≤ R := (Set.mem_singleton_iff.mp hz) ▸ hR (z, y) hzy
    rw [Metric.mem_closedBall]
    simpa [dist_comm] using (dist_mul_left x⁻¹ y x).trans_le (by rwa [dist_comm])
  exact (Set.encard_le_encard_of_injOn hmaps (mul_right_injective x⁻¹).injOn).trans hm.le

theorem CoarseBaumConnesOfLpCoarseEmbedding.coarseBaumConnesConjecture_of_group {Γ : Type u}
    [Group Γ] [MetricSpace Γ] [DiscreteTopology Γ] [ProperSpace Γ] [IsIsometricSMul Γ Γ]
    {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hCBC : CoarseBaumConnesOfLpCoarseEmbedding.{u})
    {f : Γ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)}
    (hf : @CoarseSpace.IsCoarseEmbedding Γ (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
      (CoarseSpace.ofPseudoMetricSpace Γ)
      (CoarseSpace.ofPseudoMetricSpace (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))) f) :
    CoarseBaumConnesConjecture Γ :=
  hCBC.coarseBaumConnesConjecture (isUniformlyLocallyFinite_of_properSpace_isIsometricSMul Γ) hp hf

end CoarseBaumConnes

/-! ## Section 5: Rank-One, Diagonal Fiber, and Non-Unitality Properties of Roe Algebras -/

private noncomputable def intBilateralShift : RoeHilbert ℤ →L[ℂ] RoeHilbert ℤ :=
  lpPermCLM (Equiv.prodCongr (Equiv.subRight (1 : ℤ)) (Equiv.refl ℕ))

private theorem intBilateralShift_apply (f : RoeHilbert ℤ) (k : ℤ) (n : ℕ) :
    intBilateralShift f (k, n) = f (k - 1, n) := rfl

private theorem hasPropagationLE_one_intBilateralShift :
    HasPropagationLE (1 : ℝ) intBilateralShift := by
  refine ⟨zero_le_one, fun x y hxy m n ↦ ?_⟩
  rw [inner_ell2Basis_left, intBilateralShift_apply]
  refine ell2Basis_apply_of_ne fun h ↦ ?_
  have hyx : y - 1 = x := congrArg Prod.fst h
  rw [Int.dist_eq, show (x : ℝ) - (y : ℝ) = -1 by exact_mod_cast (by omega : x - y = -1)] at hxy
  norm_num at hxy

private theorem hasFinitePropagation_intBilateralShift :
    HasFinitePropagation intBilateralShift :=
  ⟨1, hasPropagationLE_one_intBilateralShift⟩

private theorem not_hasPropagationLE_zero_intBilateralShift :
    ¬ HasPropagationLE (0 : ℝ) intBilateralShift := fun h ↦ by
  have h0 := h.2 0 1 (by rw [Int.dist_eq]; norm_num) 0 0
  rw [inner_ell2Basis_left, intBilateralShift_apply] at h0; simp at h0

private noncomputable def intFlipOp : RoeHilbert ℤ →L[ℂ] RoeHilbert ℤ :=
  lpPermCLM (Equiv.prodCongr (Equiv.neg ℤ) (Equiv.refl ℕ))

private theorem intFlipOp_apply (f : RoeHilbert ℤ) (k : ℤ) (n : ℕ) :
    intFlipOp f (k, n) = f (-k, n) := rfl

private theorem not_hasFinitePropagation_intFlipOp : ¬ HasFinitePropagation intFlipOp := by
  rintro ⟨R, -, hR⟩
  let k : ℤ := (⌊R⌋₊ : ℤ) + 1
  have hdist : R < dist k (-k) := by
    rw [Int.dist_eq, Int.cast_neg, sub_neg_eq_add,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + (k : ℝ))]
    have hk : (k : ℝ) = (⌊R⌋₊ : ℝ) + 1 := by push_cast [k]; rfl
    linarith [Nat.lt_floor_add_one R]
  have h0 := hR k (-k) hdist 0 0
  rw [inner_ell2Basis_left, intFlipOp_apply, neg_neg] at h0; simp at h0

private theorem intFlipOp_not_mem_algebraicRoeAlgebra : intFlipOp ∉ algebraicRoeAlgebra ℤ :=
  fun h ↦ not_hasFinitePropagation_intFlipOp h.1

/-- Rank-one matrix unit
$E_{(y, n), (x, m)}(f) = \langle \delta_{(x, m)}, f \rangle \delta_{(y, n)}$ on `RoeHilbert X`. -/
@[expose] noncomputable def roeRankOne (X : Type u) (x y : X) (m n : ℕ) :
    RoeHilbert X →L[ℂ] RoeHilbert X :=
  (innerSL ℂ (ell2Basis (X × ℕ) (x, m))).smulRight (ell2Basis (X × ℕ) (y, n))

@[simp]
theorem roeRankOne_apply {X : Type u} (x y : X) (m n : ℕ) (f : RoeHilbert X) :
    roeRankOne X x y m n f = ⟪ell2Basis (X × ℕ) (x, m), f⟫_ℂ • ell2Basis (X × ℕ) (y, n) := rfl

theorem isCompactOperator_roeRankOne {X : Type u} (x y : X) (m n : ℕ) :
    IsCompactOperator (roeRankOne X x y m n) :=
  (isCompactOperator_id (E := ℂ).comp_clm (innerSL ℂ (ell2Basis (X × ℕ) (x, m)))).clm_comp
    ((ContinuousLinearMap.id ℂ ℂ).smulRight (ell2Basis (X × ℕ) (y, n)))

theorem hasPropagationLE_roeRankOne {X : Type u} [PseudoMetricSpace X] (x y : X) (m n : ℕ) :
    HasPropagationLE (dist x y) (roeRankOne X x y m n) := by
  refine ⟨dist_nonneg, fun a b hab k l ↦ ?_⟩
  rw [roeRankOne_apply, inner_smul_right]
  by_cases ha : (a, k) = (x, m)
  · by_cases hb : (b, l) = (y, n)
    · have hax : a = x := congrArg Prod.fst ha
      have hby : b = y := congrArg Prod.fst hb
      subst hax; subst hby; exact (lt_irrefl _ hab).elim
    · rw [inner_ell2Basis_of_ne (Ne.symm hb), mul_zero]
  · rw [inner_ell2Basis_of_ne ha, zero_mul]

/-- Every rank-one matrix unit `roeRankOne X x y m n` lies in `algebraicRoeAlgebra X`. -/
theorem roeRankOne_mem_algebraicRoeAlgebra {X : Type u} [PseudoMetricSpace X]
    (x y : X) (m n : ℕ) : roeRankOne X x y m n ∈ algebraicRoeAlgebra X :=
  ⟨⟨dist x y, hasPropagationLE_roeRankOne x y m n⟩,
    isLocallyCompactOp_of_isCompactOperator (isCompactOperator_roeRankOne x y m n)⟩

theorem roeRankOne_ne_zero {X : Type u} (x y : X) (m n : ℕ) : roeRankOne X x y m n ≠ 0 := fun h ↦ by
  have h2 := congrArg (fun v : RoeHilbert X ↦ v (y, n))
    (DFunLike.congr_fun h (ell2Basis (X × ℕ) (x, m)))
  simp [roeRankOne_apply] at h2

private lemma norm_nat_add_one_inv_le_one (n : ℕ) : ‖((n + 1 : ℂ)⁻¹)‖ ≤ 1 := by
  rw [norm_inv, show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- Infinite-rank diagonal compact operator supported on `{x₀} × ℕ`:
`f (x₀, n) ↦ ((n + 1 : ℂ)⁻¹) * f (x₀, n)`. -/
noncomputable def roeFiberDiagCompact {X : Type u} (x₀ : X) :
    RoeHilbert X →L[ℂ] RoeHilbert X :=
  roeDiagCLM (fun p : X × ℕ ↦ @ite ℂ (p.1 = x₀) (Classical.propDecidable _) ((p.2 + 1 : ℂ)⁻¹) 0)
    (fun p ↦ by
      split_ifs
      · exact norm_nat_add_one_inv_le_one _
      · simp)

private lemma roeFiberDiagCompact_apply_of_eq {X : Type u} {x₀ : X} (f : RoeHilbert X)
    {p : X × ℕ} (hp : p.1 = x₀) : roeFiberDiagCompact x₀ f p = ((p.2 + 1 : ℂ)⁻¹) * f p := by
  dsimp only [roeFiberDiagCompact]; rw [roeDiagCLM_apply]; split_ifs; rfl

private lemma roeFiberDiagCompact_apply_of_ne {X : Type u} {x₀ : X} (f : RoeHilbert X)
    {p : X × ℕ} (hp : p.1 ≠ x₀) : roeFiberDiagCompact x₀ f p = 0 := by
  dsimp only [roeFiberDiagCompact]; rw [roeDiagCLM_apply]; simp [hp]

theorem hasPropagationLE_zero_roeFiberDiagCompact {X : Type u} [PseudoMetricSpace X] (x₀ : X) :
    HasPropagationLE (0 : ℝ) (roeFiberDiagCompact x₀) := by
  refine ⟨le_rfl, fun x y hxy m n ↦ ?_⟩
  rw [inner_ell2Basis_left]
  have hne : (y, n) ≠ (x, m) := fun h ↦ by
    have : y = x := congrArg Prod.fst h; subst this; simp at hxy
  by_cases hy : y = x₀
  · rw [roeFiberDiagCompact_apply_of_eq (p := (y, n)) _ hy, ell2Basis_apply_of_ne hne, mul_zero]
  · exact roeFiberDiagCompact_apply_of_ne (p := (y, n)) _ hy

/-- `roeFiberDiagCompact x₀` is compact (operator-norm limit of finite-rank truncations). -/
theorem isCompactOperator_roeFiberDiagCompact {X : Type u} (x₀ : X) :
    IsCompactOperator (roeFiberDiagCompact x₀) := by
  classical
  let T : ℕ → RoeHilbert X →L[ℂ] RoeHilbert X := fun N ↦
    ∑ k ∈ Finset.range N, ((k + 1 : ℂ)⁻¹) • roeRankOne X x₀ x₀ k k
  have hTcomp : ∀ N, IsCompactOperator (T N) := fun N ↦ by
    induction N with
    | zero => simpa [T] using isCompactOperator_zero
    | succ N ih =>
      rw [show T (N + 1) = T N + ((N + 1 : ℂ)⁻¹) • roeRankOne X x₀ x₀ N N by
        simp [T, Finset.sum_range_succ]]
      exact ih.add ((isCompactOperator_roeRankOne x₀ x₀ N N).smul _)
  have hbound : ∀ N : ℕ, ‖roeFiberDiagCompact x₀ - T N‖ ≤ ((N + 1 : ℝ)⁻¹) := fun N ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
    have hsum : ∀ (s : Finset ℕ) (p : X × ℕ),
        ((∑ k ∈ s, ((k + 1 : ℂ)⁻¹) • roeRankOne X x₀ x₀ k k) f) p =
          ∑ k ∈ s, ((k + 1 : ℂ)⁻¹) * (f (x₀, k) * ell2Basis (X × ℕ) (x₀, k) p) := fun s p ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, add_apply, lp.coeFn_add, Pi.add_apply, ih, Finset.sum_insert ha,
          smul_apply, roeRankOne_apply, inner_ell2Basis_left, lp.coeFn_smul, lp.coeFn_smul,
          Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have hpt : ∀ p : X × ℕ,
        ‖(roeFiberDiagCompact x₀ - T N) f p‖ ≤ ((N + 1 : ℝ)⁻¹) * ‖f p‖ := fun p ↦ by
      have hTN : (T N f) p = if p.1 = x₀ ∧ p.2 < N then ((p.2 + 1 : ℂ)⁻¹) * f p else 0 := by
        rw [show T N = ∑ k ∈ Finset.range N, ((k + 1 : ℂ)⁻¹) • roeRankOne X x₀ x₀ k k from rfl,
          hsum]
        by_cases hp : p.1 = x₀ ∧ p.2 < N
        · simp only [hp, and_self, ↓reduceIte]
          rw [Finset.sum_eq_single p.2]
          · rw [show (x₀, p.2) = p from Prod.ext hp.1.symm rfl, ell2Basis_apply_self, mul_one]
          · intro k _ hkp
            rw [ell2Basis_apply_of_ne fun h ↦ hkp (congrArg Prod.snd h).symm, mul_zero, mul_zero]
          · intro hmem; exact (hmem (Finset.mem_range.mpr hp.2)).elim
        · simp only [hp, ↓reduceIte]; refine Finset.sum_eq_zero fun k hk ↦ ?_
          rw [ell2Basis_apply_of_ne fun h ↦ hp ⟨congrArg Prod.fst h, by
            rw [congrArg Prod.snd h]; exact Finset.mem_range.mp hk⟩, mul_zero, mul_zero]
      change ‖roeFiberDiagCompact x₀ f p - T N f p‖ ≤ _; rw [hTN]
      by_cases h1 : p.1 = x₀
      · rw [roeFiberDiagCompact_apply_of_eq f h1]
        by_cases h2 : p.2 < N
        · simp only [h1, h2, and_self, ↓reduceIte, sub_self, norm_zero]; positivity
        · simp only [h1, h2, and_false, ↓reduceIte, sub_zero, norm_mul, norm_inv]
          have hle : ((N + 1 : ℝ)) ≤ ‖(p.2 + 1 : ℂ)‖ := by
            rw [show (p.2 + 1 : ℂ) = ((p.2 + 1 : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_of_nonneg (by positivity)]
            exact_mod_cast Nat.add_le_add_right (not_lt.mp h2) 1
          exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hle) (norm_nonneg _)
      · rw [roeFiberDiagCompact_apply_of_ne f h1]
        simp only [h1, false_and, ↓reduceIte, sub_self, norm_zero]; positivity
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    have hpow : ∀ p : X × ℕ, ‖(roeFiberDiagCompact x₀ - T N) f p‖ ^ (2 : ENNReal).toReal ≤
        ((N + 1 : ℝ)⁻¹) ^ (2 : ENNReal).toReal * ‖f p‖ ^ (2 : ENNReal).toReal := fun p ↦ by
      rw [← Real.mul_rpow (by positivity) (norm_nonneg _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (hpt p) (by norm_num)
    calc (∑' p, ‖(roeFiberDiagCompact x₀ - T N) f p‖ ^ (2 : ENNReal).toReal) ^
            (1 / (2 : ENNReal).toReal)
        ≤ (∑' p, ((N + 1 : ℝ)⁻¹) ^ (2 : ENNReal).toReal *
            ‖f p‖ ^ (2 : ENNReal).toReal) ^ (1 / (2 : ENNReal).toReal) :=
          Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity)
            (Summable.tsum_le_tsum hpow
              ((lp.memℓp ((roeFiberDiagCompact x₀ - T N) f)).summable (by norm_num))
              (((lp.memℓp f).summable (by norm_num)).mul_left _)) (by positivity)
      _ = ((N + 1 : ℝ)⁻¹) * (∑' p, ‖f p‖ ^ (2 : ENNReal).toReal) ^
            (1 / (2 : ENNReal).toReal) := by
          rw [tsum_mul_left, Real.mul_rpow (by positivity) (tsum_nonneg fun _ ↦ by positivity),
            ← Real.rpow_mul (by positivity)]; norm_num
  refine isCompactOperator_of_tendsto (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)
    (Filter.Eventually.of_forall hTcomp)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_comm, dist_eq_norm]
  have hle : ((n + 1 : ℝ)⁻¹) ≤ ((N + 1 : ℝ)⁻¹) :=
    inv_anti₀ (by positivity) (show (N + 1 : ℝ) ≤ (n + 1 : ℝ) by
      exact_mod_cast Nat.add_le_add_right hn 1)
  exact (hbound n).trans_lt (hle.trans_lt (by simpa [one_div] using hN))

/-- Every diagonal fiber operator `roeFiberDiagCompact x₀` lies in `algebraicRoeAlgebra X`. -/
theorem roeFiberDiagCompact_mem_algebraicRoeAlgebra {X : Type u} [PseudoMetricSpace X] (x₀ : X) :
    roeFiberDiagCompact x₀ ∈ algebraicRoeAlgebra X :=
  ⟨⟨0, hasPropagationLE_zero_roeFiberDiagCompact x₀⟩,
    isLocallyCompactOp_of_isCompactOperator (isCompactOperator_roeFiberDiagCompact x₀)⟩

private lemma not_finiteDimensional_ell2_nat_complex :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := fun _ ↦ by
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → lp (fun _ : ℕ ↦ ℂ) 2) (i : ℕ),
      (∑ k ∈ s, f k) i = ∑ k ∈ s, f k i := fun s f i ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih, Finset.sum_insert ha]
  have hli : LinearIndependent ℂ (fun n : ℕ ↦ ell2Basis ℕ n) :=
    linearIndependent_iff'.mpr fun s c hc i hi ↦ by
      classical
      have h0 := congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ f i) hc
      rw [hsum, lp.coeFn_zero, Pi.zero_apply] at h0
      have hsingle : ∑ k ∈ s, c k * ell2Basis ℕ k i = c i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [ell2Basis_apply_of_ne (Ne.symm hki)]
        · intro hni; exact (hni hi).elim
      simpa [hsingle] using h0
  exact Infinite.not_finite hli.finite

private noncomputable def fiberEmbed {X : Type u} (x₀ : X) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] RoeHilbert X :=
  let emb : ℕ → X × ℕ := fun n ↦ (x₀, n)
  have hemb : Function.Injective emb := fun _ _ h ↦ congrArg Prod.snd h
  let extFn (f : lp (fun _ : ℕ ↦ ℂ) 2) (p : X × ℕ) : ℂ :=
    @ite ℂ (p.1 = x₀) (Classical.propDecidable _) (f p.2) 0
  have hzero : ∀ (f : lp (fun _ : ℕ ↦ ℂ) 2) (p : X × ℕ), p ∉ Set.range emb → extFn f p = 0 :=
    fun f p hp ↦ by simp [extFn, show p.1 ≠ x₀ from fun h ↦ hp ⟨p.2, Prod.ext h.symm rfl⟩]
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (⟨extFn f, by
          change Memℓp _ 2; rw [memℓp_gen_iff (by norm_num)]
          refine (hemb.summable_iff (f := fun p ↦ ‖extFn f p‖ ^ (2 : ENNReal).toReal)
            (fun p hp ↦ by simp [hzero f p hp])).mp ?_
          convert (lp.memℓp f).summable (by norm_num) using 1; ext n; simp [emb, extFn]⟩ :
          RoeHilbert X)
      map_add' := fun f g ↦ lp.ext (funext fun p ↦ by
        change extFn (f + g) p = extFn f p + extFn g p; dsimp only [extFn]; split_ifs <;> simp)
      map_smul' := fun c f ↦ lp.ext (funext fun p ↦ by
        change extFn (c • f) p = c * extFn f p; dsimp only [extFn]; split_ifs <;> simp) }
    1
    fun f ↦ by
      rw [one_mul, lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
      have h := Function.Injective.tsum_eq hemb
        (f := fun p ↦ ‖extFn f p‖ ^ (2 : ENNReal).toReal)
        (fun p hp ↦ by by_contra hnot; exact hp (by simp [hzero f p hnot]))
      have htsum : (∑' p, ‖extFn f p‖ ^ (2 : ENNReal).toReal) =
          ∑' n, ‖f n‖ ^ (2 : ENNReal).toReal := by
        convert h.symm using 1; congr 1; ext n; simp [emb, extFn]
      exact le_of_eq (congrArg (· ^ (1 / (2 : ENNReal).toReal)) htsum)

private lemma fiberEmbed_apply_self {X : Type u} (x₀ : X) (f : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    fiberEmbed x₀ f (x₀, n) = f n := by
  change @ite ℂ (x₀ = x₀) (Classical.propDecidable _) (f n) 0 = f n; simp

private lemma fiberEmbed_ell2Basis {X : Type u} (x₀ : X) (n : ℕ) :
    fiberEmbed x₀ (ell2Basis ℕ n) = ell2Basis (X × ℕ) (x₀, n) := by
  ext ⟨x, m⟩
  change @ite ℂ (x = x₀) (Classical.propDecidable _) (ell2Basis ℕ n m) 0 =
    ell2Basis (X × ℕ) (x₀, n) (x, m)
  split_ifs with hx
  · subst hx; by_cases hm : m = n
    · subst hm; simp
    · rw [ell2Basis_apply_of_ne hm, ell2Basis_apply_of_ne (fun h ↦ hm (congrArg Prod.snd h))]
  · rw [ell2Basis_apply_of_ne (fun h ↦ hx (congrArg Prod.fst h))]

private lemma not_isCompactOperator_of_fiber_section {X : Type u} (x₁ x₂ : X)
    {T : RoeHilbert X →L[ℂ] RoeHilbert X}
    (hsec : ∀ (f : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ), T (fiberEmbed x₁ f) (x₂, n) = f n) :
    ¬ IsCompactOperator T := fun hcomp ↦ by
  have hid : ((fiberEmbed x₂).adjoint.comp (T.comp (fiberEmbed x₁)) :
      lp (fun _ : ℕ ↦ ℂ) 2 → lp (fun _ : ℕ ↦ ℂ) 2) = id := funext fun f ↦ lp.ext (funext fun n ↦ by
    change ((fiberEmbed x₂).adjoint (T (fiberEmbed x₁ f))) n = f n
    rw [← inner_ell2Basis_left, ContinuousLinearMap.adjoint_inner_right, fiberEmbed_ell2Basis,
      inner_ell2Basis_left, hsec f n])
  exact not_finiteDimensional_ell2_nat_complex (FiniteDimensional.of_isCompactOperator_id
    (hid ▸ (hcomp.comp_clm (fiberEmbed x₁)).clm_comp (fiberEmbed x₂).adjoint))

/-- For any nonempty pseudometric space `X`, `id` on `RoeHilbert X` is not locally compact, so
`RoeAlgebra X` is genuinely non-unital. -/
theorem not_isLocallyCompactOp_id {X : Type u} [PseudoMetricSpace X] [Nonempty X] :
    ¬ IsLocallyCompactOp (ContinuousLinearMap.id ℂ (RoeHilbert X)) := fun h ↦ by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact not_isCompactOperator_of_fiber_section x₀ x₀
    (fun f n ↦ by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      rw [roeProj_apply_of_mem (p := (x₀, n)) _ (Set.mem_singleton x₀), fiberEmbed_apply_self])
    (h {x₀} Bornology.isBounded_singleton).1

theorem id_not_mem_algebraicRoeAlgebra {X : Type u} [PseudoMetricSpace X] [Nonempty X] :
    ContinuousLinearMap.id ℂ (RoeHilbert X) ∉ algebraicRoeAlgebra X :=
  fun h ↦ not_isLocallyCompactOp_id h.2

private theorem not_isLocallyCompactOp_intBilateralShift :
    ¬ IsLocallyCompactOp intBilateralShift :=
  fun h ↦ not_isCompactOperator_of_fiber_section (-1 : ℤ) (0 : ℤ)
    (fun f n ↦ by
      simp only [ContinuousLinearMap.comp_apply]
      rw [roeProj_apply_of_mem (p := (0, n)) _ (Set.mem_singleton (0 : ℤ)),
        intBilateralShift_apply, zero_sub, fiberEmbed_apply_self])
    (h {0} Bornology.isBounded_singleton).1

end PaperLib.Analysis.CStarAlgebra.KasparovAssembly.StrongNovikov
