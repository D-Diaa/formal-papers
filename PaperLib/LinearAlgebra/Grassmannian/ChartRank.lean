module

public import PaperLib.RingTheory.Projective.GrassChartProjModInterop.GrassmannianChartProjectiveQuotientBridge
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Sum
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Grassmannian Standard Charts, Invariant Basis Number, and Hom-Module Ranks

Let `R` be a commutative ring, let `M`, `M'`, and `M''` be `R`-modules, and let `A` be a
commutative `R`-algebra. Extending the projective-complement splitting and linear-transport
interface of `GrassmannianChartProjectiveQuotientBridge`, this module establishes the
invariant-basis-number (IBN) rank theory of Grassmannian standard charts under standard Lean
axioms:

1. **IBN rank invariance on standard charts**:
   for every chart point `N : Module.Grassmannian.chart R x`, both the quotient
   `M ⧸ N.1.toSubmodule` and the chart span `Submodule.span R (Set.range x)` are free of rank `k`
   whenever `InvariantBasisNumber R` holds (`moduleFree_chart_quotient`, `moduleFree_chart_span`,
   `finrank_chart_quotient`, `finrank_chart_span`). Any `R`-linear isomorphism between chart
   quotients forces equality of chart ranks (`chart_rank_eq_of_quotient_equiv`,
   `chart_rank_eq_of_submodule_eq`, `grassmannianChart_rank_ibn_invariant`), and when `M` is finite
   we obtain `k ≤ Module.finrank R M` (`le_finrank_of_mem_chart`) as well as the complementary
   rank identity `Module.finrank R N.1.toSubmodule + k = Module.finrank R M`
   (`finrank_chart_sub_add_eq`, `finrank_chart_sub_eq_sub`).
2. **Basis charts (`chartBasisEquiv`), graph-vector bases, and complementary free rank**:
   given a split basis `b : Module.Basis (ι ⊕ Fin k) R M` and a matrix `Φ : Matrix ι (Fin k) A`,
   the graph vectors `chartGraphVector b Φ` form an `A`-basis of `((chartBasisEquiv b A).symm Φ).1`
   (`linearIndependent_chartGraphVector`, `chartGraphBasis`). Every point `N` in the basis chart
   has a free complementary submodule (`moduleFree_chart_of_basis`), finite when `[Finite ι]`
   (`moduleFinite_chart_of_basis`), of rank `Fintype.card ι` (`finrank_chart_sub_of_basis`,
   `finrank_chart_sub_add_of_basis`).
3. **`mapLinearEquiv_trans` compatibility with chart-coordinate hom-module ranks and example**:
   for `e : M ≃ₗ[R] M'` and `e' : M' ≃ₗ[R] M''`, we construct the induced submodule, quotient, and
   hom-module equivalences `mapLinearEquivSubmoduleEquiv`, `mapLinearEquivQuotientEquiv`,
   `mapLinearEquivHomQuotientEquiv`, and `mapLinearEquivHomFinEquiv`, prove compatibility with
   `Module.Grassmannian.mapLinearEquiv_trans`, compute the basis-chart hom-module ranks
   `Fintype.card ι * k`, and exhibit a non-degenerate integral example in `Fin 4 → ℤ` with
   `k = 2`.
-/

public section

open Module.Grassmannian TensorProduct AlgebraicGeometry.TildePowerGrassChartInterop

namespace PaperLib.LinearAlgebra.Grassmannian

/-! ### 1. Invariant-Basis-Number rank invariance on Grassmannian charts -/

section ChartRankIBN

universe u v v'

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
  {M' : Type v'} [AddCommGroup M'] [Module R M'] {k k₁ k₂ : ℕ}

private theorem strongRankCondition_of_ibn [InvariantBasisNumber R] : StrongRankCondition R := by
  have : Nontrivial R := inferInstance
  exact commRing_strongRankCondition R

/-- For any point `N` in a standard chart `chart R x`, the quotient `M ⧸ N.1.toSubmodule` is a
free `R`-module. -/
theorem moduleFree_chart_quotient {x : Fin k → M} (N : chart R x) :
    Module.Free R (M ⧸ N.1.toSubmodule) :=
  Module.Free.of_equiv (chartQuotEquiv N)

/-- For any point `N` in a standard chart `chart R x`, the span `Submodule.span R (Set.range x)`
is a free `R`-module. -/
theorem moduleFree_chart_span {x : Fin k → M} (N : chart R x) :
    Module.Free R (Submodule.span R (Set.range x)) :=
  Module.Free.of_equiv (chartSpanEquiv N)

/-- Under `InvariantBasisNumber R`, the quotient `M ⧸ N.1.toSubmodule` of any point `N : chart R x`
has `Module.finrank` equal to `k`. -/
@[simp]
theorem finrank_chart_quotient [InvariantBasisNumber R] {x : Fin k → M} (N : chart R x) :
    Module.finrank R (M ⧸ N.1.toSubmodule) = k := by
  have : StrongRankCondition R := strongRankCondition_of_ibn
  rw [(chartQuotEquiv N).symm.finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- Under `InvariantBasisNumber R`, the chart span `Submodule.span R (Set.range x)` of any point
`N : chart R x` has `Module.finrank` equal to `k`. -/
theorem finrank_chart_span [InvariantBasisNumber R] {x : Fin k → M} (N : chart R x) :
    Module.finrank R (Submodule.span R (Set.range x)) = k := by
  have : StrongRankCondition R := strongRankCondition_of_ibn
  rw [(chartSpanEquiv N).symm.finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- Under `InvariantBasisNumber R`, an `R`-linear equivalence between two chart quotients forces
their Grassmannian chart ranks to agree. -/
theorem chart_rank_eq_of_quotient_equiv [InvariantBasisNumber R] {x₁ : Fin k₁ → M}
    {x₂ : Fin k₂ → M'} (N₁ : chart R x₁) (N₂ : chart R x₂)
    (e : (M ⧸ N₁.1.toSubmodule) ≃ₗ[R] (M' ⧸ N₂.1.toSubmodule)) :
    k₁ = k₂ :=
  eq_of_fin_equiv R ((chartQuotEquiv N₁).trans (e.trans (chartQuotEquiv N₂).symm))

/-- Under `InvariantBasisNumber R`, two chart points with the same underlying submodule have equal
Grassmannian chart ranks. -/
theorem chart_rank_eq_of_submodule_eq [InvariantBasisNumber R] {x₁ : Fin k₁ → M} {x₂ : Fin k₂ → M}
    (N₁ : chart R x₁) (N₂ : chart R x₂) (h : N₁.1.toSubmodule = N₂.1.toSubmodule) :
    k₁ = k₂ :=
  chart_rank_eq_of_quotient_equiv N₁ N₂ (Submodule.quotEquivOfEq _ _ h)

/-- Packaged IBN rank invariance for standard Grassmannian charts: an `R`-linear isomorphism
between two chart quotients forces equality of ranks together with exact `finrank` evaluations for
both quotients and both chart spans. -/
theorem grassmannianChart_rank_ibn_invariant [InvariantBasisNumber R] {x₁ : Fin k₁ → M}
    {x₂ : Fin k₂ → M'} (N₁ : chart R x₁) (N₂ : chart R x₂)
    (e : (M ⧸ N₁.1.toSubmodule) ≃ₗ[R] (M' ⧸ N₂.1.toSubmodule)) :
    k₁ = k₂ ∧
      Module.finrank R (M ⧸ N₁.1.toSubmodule) = k₁ ∧
      Module.finrank R (Submodule.span R (Set.range x₁)) = k₁ ∧
      Module.finrank R (M' ⧸ N₂.1.toSubmodule) = k₂ ∧
      Module.finrank R (Submodule.span R (Set.range x₂)) = k₂ :=
  ⟨chart_rank_eq_of_quotient_equiv N₁ N₂ e, finrank_chart_quotient N₁, finrank_chart_span N₁,
    finrank_chart_quotient N₂, finrank_chart_span N₂⟩

/-- If `M` is a finite `R`-module over a commutative ring with IBN and `chart R x` is inhabited,
then `k ≤ Module.finrank R M` without assuming freeness of `N.1.toSubmodule`. -/
theorem le_finrank_of_mem_chart [InvariantBasisNumber R] [Module.Finite R M]
    {x : Fin k → M} (N : chart R x) :
    k ≤ Module.finrank R M := by
  have : StrongRankCondition R := strongRankCondition_of_ibn
  have hli := linearIndependent_of_mem_chart N
  simpa only [Fintype.card_fin] using hli.fintype_card_le_finrank

/-- If `M` is finite over a commutative ring with IBN and `N.1.toSubmodule` is free, then the
chart direct-sum splitting gives `Module.finrank R N.1.toSubmodule + k = Module.finrank R M`. -/
theorem finrank_chart_sub_add_eq [InvariantBasisNumber R] [Module.Finite R M]
    {x : Fin k → M} (N : chart R x) [Module.Free R N.1.toSubmodule] :
    Module.finrank R N.1.toSubmodule + k = Module.finrank R M := by
  have : StrongRankCondition R := strongRankCondition_of_ibn
  have hfinProd : Module.Finite R (N.1.toSubmodule × (Fin k → R)) :=
    Module.Finite.equiv (chartSplittingEquiv N)
  have hfinSub : Module.Finite R N.1.toSubmodule :=
    Module.Finite.of_surjective (LinearMap.fst R N.1.toSubmodule (Fin k → R))
      Prod.fst_surjective
  rw [(chartSplittingEquiv N).finrank_eq, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]

/-- Under the hypotheses of `finrank_chart_sub_add_eq`, the rank of `N.1.toSubmodule` is
`Module.finrank R M - k`, independent of the ambient chart frame. -/
theorem finrank_chart_sub_eq_sub [InvariantBasisNumber R] [Module.Finite R M]
    {x : Fin k → M} (N : chart R x) [Module.Free R N.1.toSubmodule] :
    Module.finrank R N.1.toSubmodule = Module.finrank R M - k :=
  Nat.eq_sub_of_add_eq (finrank_chart_sub_add_eq N)

end ChartRankIBN

/-! ### 2. Basis charts, graph-vector bases, and complementary free rank -/

section BasisCharts

universe u v w

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
  {A : Type w} [CommRing A] [Algebra R A] {k : ℕ}

private theorem baseChange_repr_chartGraphVector_inl {ι : Type*} [DecidableEq ι]
    (b : Module.Basis (ι ⊕ Fin k) R M) (Φ : Matrix ι (Fin k) A) (l l₀ : ι) :
    (b.baseChange A).repr (chartGraphVector b Φ l) (Sum.inl l₀) = if l = l₀ then 1 else 0 := by
  rw [chartGraphVector_def, map_sub, map_sum, Finsupp.coe_sub, Pi.sub_apply,
    Finsupp.finsetSum_apply]
  have h1 : (b.baseChange A).repr ((1 : A) ⊗ₜ[R] b (Sum.inl l)) (Sum.inl l₀) =
      if l = l₀ then 1 else 0 := by
    have hb : (1 : A) ⊗ₜ[R] b (Sum.inl l) = b.baseChange A (Sum.inl l) := by
      rw [Module.Basis.baseChange_apply]
    rw [hb, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases h : l = l₀ <;> simp [h]
  have h2 : ∑ j : Fin k,
      (b.baseChange A).repr (Φ l j • (1 : A) ⊗ₜ[R] b (Sum.inr j)) (Sum.inl l₀) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hb : (1 : A) ⊗ₜ[R] b (Sum.inr j) = b.baseChange A (Sum.inr j) := by
      rw [Module.Basis.baseChange_apply]
    rw [map_smul, hb, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
    simp
  rw [h1, h2, sub_zero]

/-- For any split `R`-basis `b : Module.Basis (ι ⊕ Fin k) R M` and coordinate matrix
`Φ : Matrix ι (Fin k) A`, the family `chartGraphVector b Φ` is `A`-linearly independent. -/
theorem linearIndependent_chartGraphVector {ι : Type*} (b : Module.Basis (ι ⊕ Fin k) R M)
    (Φ : Matrix ι (Fin k) A) :
    LinearIndependent A (chartGraphVector b Φ) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc l₀ hl₀
  have h0 : (b.baseChange A).repr (∑ l ∈ s, c l • chartGraphVector b Φ l) (Sum.inl l₀) = 0 := by
    rw [hc, map_zero, Finsupp.zero_apply]
  rw [map_sum, Finsupp.finsetSum_apply] at h0
  have hsum : (∑ l ∈ s, (b.baseChange A).repr (c l • chartGraphVector b Φ l) (Sum.inl l₀)) =
      c l₀ := by
    have hterm : ∀ l ∈ s,
        (b.baseChange A).repr (c l • chartGraphVector b Φ l) (Sum.inl l₀) =
          if l = l₀ then c l else 0 := fun l _ ↦ by
      rw [map_smul, Finsupp.smul_apply, baseChange_repr_chartGraphVector_inl]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm]
    simp [hl₀]
  rwa [hsum] at h0

private theorem chartGraphVector_mem_chartBasisEquiv_symm {ι : Type*}
    (b : Module.Basis (ι ⊕ Fin k) R M) (Φ : Matrix ι (Fin k) A) (l : ι) :
    chartGraphVector b Φ l ∈ ((chartBasisEquiv b A).symm Φ).1.toSubmodule := by
  rw [toSubmodule_chartBasisEquiv_symm]
  exact Submodule.subset_span ⟨l, rfl⟩

/-- The canonical `A`-basis of `((chartBasisEquiv b A).symm Φ).1.toSubmodule` given by the graph
vectors `chartGraphVector b Φ`. -/
noncomputable def chartGraphBasis {ι : Type*} (b : Module.Basis (ι ⊕ Fin k) R M)
    (Φ : Matrix ι (Fin k) A) :
    Module.Basis ι A ((chartBasisEquiv b A).symm Φ).1.toSubmodule := by
  let v : ι → ((chartBasisEquiv b A).symm Φ).1.toSubmodule :=
    fun l ↦ ⟨chartGraphVector b Φ l, chartGraphVector_mem_chartBasisEquiv_symm b Φ l⟩
  have hli : LinearIndependent A v :=
    LinearIndependent.of_comp (((chartBasisEquiv b A).symm Φ).1.toSubmodule.subtype)
      (linearIndependent_chartGraphVector b Φ)
  have hspan : ⊤ ≤ Submodule.span A (Set.range v) := by
    intro x _
    have hx : x.1 ∈ Submodule.span A (Set.range (chartGraphVector b Φ)) := by
      rw [← toSubmodule_chartBasisEquiv_symm]
      exact x.2
    have hmap : Submodule.map (((chartBasisEquiv b A).symm Φ).1.toSubmodule.subtype)
        (Submodule.span A (Set.range v)) = Submodule.span A (Set.range (chartGraphVector b Φ)) := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [← hmap] at hx
    rcases hx with ⟨y, hy, hyx⟩
    have : y = x := Subtype.ext hyx
    rwa [← this]
  exact Module.Basis.mk hli hspan

/-- Coercing the `l`-th element of `chartGraphBasis b Φ` into `A ⊗[R] M` yields
`chartGraphVector b Φ l`. -/
@[simp]
theorem chartGraphBasis_apply {ι : Type*} (b : Module.Basis (ι ⊕ Fin k) R M)
    (Φ : Matrix ι (Fin k) A) (l : ι) :
    (chartGraphBasis b Φ l : A ⊗[R] M) = chartGraphVector b Φ l := by
  simp [chartGraphBasis]

/-- The underlying submodule of `(chartBasisEquiv b A).symm Φ` is free over `A`. -/
theorem moduleFree_chartBasisEquiv_symm {ι : Type*} (b : Module.Basis (ι ⊕ Fin k) R M)
    (Φ : Matrix ι (Fin k) A) :
    Module.Free A ((chartBasisEquiv b A).symm Φ).1.toSubmodule :=
  Module.Free.of_basis (chartGraphBasis b Φ)

private noncomputable def chartBasisSubmoduleEquiv {ι : Type*}
    (b : Module.Basis (ι ⊕ Fin k) R M) (N : chart A (fun j ↦ (1 : A) ⊗ₜ[R] b (Sum.inr j))) :
    ((chartBasisEquiv b A).symm (chartBasisEquiv b A N)).1.toSubmodule ≃ₗ[A] N.1.toSubmodule :=
  LinearEquiv.ofEq _ _
    (congrArg (fun P ↦ P.1.toSubmodule) ((chartBasisEquiv b A).symm_apply_apply N))

/-- Every point `N` in the basis chart determined by `b : Module.Basis (ι ⊕ Fin k) R M` has a free
complementary submodule `N.1.toSubmodule` over `A`. -/
theorem moduleFree_chart_of_basis {ι : Type*} (b : Module.Basis (ι ⊕ Fin k) R M)
    (N : chart A (fun j ↦ (1 : A) ⊗ₜ[R] b (Sum.inr j))) :
    Module.Free A N.1.toSubmodule :=
  Module.Free.of_basis ((chartGraphBasis b (chartBasisEquiv b A N)).map
    (chartBasisSubmoduleEquiv b N))

/-- When `ι` is finite, every point `N` in the basis chart determined by `b` has a finitely
generated complementary submodule `N.1.toSubmodule` over `A`. -/
theorem moduleFinite_chart_of_basis {ι : Type*} [Finite ι] (b : Module.Basis (ι ⊕ Fin k) R M)
    (N : chart A (fun j ↦ (1 : A) ⊗ₜ[R] b (Sum.inr j))) :
    Module.Finite A N.1.toSubmodule :=
  Module.Finite.of_basis ((chartGraphBasis b (chartBasisEquiv b A N)).map
    (chartBasisSubmoduleEquiv b N))

/-- Under `InvariantBasisNumber A` and `[Fintype ι]`, every point `N` in the basis chart has
complementary rank `Module.finrank A N.1.toSubmodule = Fintype.card ι`. -/
@[simp]
theorem finrank_chart_sub_of_basis {ι : Type*} [Fintype ι] [InvariantBasisNumber A]
    (b : Module.Basis (ι ⊕ Fin k) R M)
    (N : chart A (fun j ↦ (1 : A) ⊗ₜ[R] b (Sum.inr j))) :
    Module.finrank A N.1.toSubmodule = Fintype.card ι := by
  have : StrongRankCondition A := strongRankCondition_of_ibn
  exact Module.finrank_eq_card_basis
    ((chartGraphBasis b (chartBasisEquiv b A N)).map (chartBasisSubmoduleEquiv b N))

/-- Under `InvariantBasisNumber A` and `[Fintype ι]`, the base-changed ambient module `A ⊗[R] M`
has `Module.finrank` equal to `Fintype.card ι + k`. -/
theorem finrank_baseChange_of_basis {ι : Type*} [Fintype ι] [InvariantBasisNumber A]
    (b : Module.Basis (ι ⊕ Fin k) R M) :
    Module.finrank A (A ⊗[R] M) = Fintype.card ι + k := by
  have : StrongRankCondition A := strongRankCondition_of_ibn
  rw [Module.finrank_eq_card_basis (b.baseChange A), Fintype.card_sum, Fintype.card_fin]

/-- Under `InvariantBasisNumber A` and `[Finite ι]`, every basis-chart point `N` satisfies
`Module.finrank A N.1.toSubmodule + k = Module.finrank A (A ⊗[R] M)`. -/
theorem finrank_chart_sub_add_of_basis {ι : Type*} [Finite ι] [InvariantBasisNumber A]
    (b : Module.Basis (ι ⊕ Fin k) R M)
    (N : chart A (fun j ↦ (1 : A) ⊗ₜ[R] b (Sum.inr j))) :
    Module.finrank A N.1.toSubmodule + k = Module.finrank A (A ⊗[R] M) := by
  let : Fintype ι := Fintype.ofFinite ι
  rw [finrank_chart_sub_of_basis b N, finrank_baseChange_of_basis b]

end BasisCharts

/-! ### 3. `mapLinearEquiv_trans` compatibility with hom-module ranks and example -/

section MapLinearEquivHomRanks

universe u v v' v'' w

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
  {M' : Type v'} [AddCommGroup M'] [Module R M']
  {M'' : Type v''} [AddCommGroup M''] [Module R M'']
  {A : Type w} [CommRing A] [Algebra R A] {k : ℕ}

private theorem baseChange_refl_apply (z : A ⊗[R] M) :
    (LinearEquiv.refl R M).baseChange R A M M z = z := by
  induction z using TensorProduct.inductionOn with
  | tmul a m => simp
  | add x y hx hy => rw [map_add, hx, hy]

private theorem baseChange_trans_apply (e : M ≃ₗ[R] M') (e' : M' ≃ₗ[R] M'') (z : A ⊗[R] M) :
    (e.trans e').baseChange R A M M'' z =
      e'.baseChange R A M' M'' (e.baseChange R A M M' z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a m => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- The `A`-linear equivalence `N.toSubmodule ≃ₗ[A] (mapLinearEquiv e N).toSubmodule` induced by
`e : M ≃ₗ[R] M'`. -/
noncomputable def mapLinearEquivSubmoduleEquiv (e : M ≃ₗ[R] M') (N : G(k, A ⊗[R] M; A)) :
    N.toSubmodule ≃ₗ[A] (mapLinearEquiv e N).toSubmodule :=
  (Submodule.equivMapOfInjective (e.baseChange R A M M').toLinearMap
    (e.baseChange R A M M').injective N.toSubmodule).trans
    (LinearEquiv.ofEq _ _ (toSubmodule_mapLinearEquiv e N).symm)

/-- Pointwise evaluation of `mapLinearEquivSubmoduleEquiv e N` on underlying elements of
`A ⊗[R] M`. -/
@[simp]
theorem mapLinearEquivSubmoduleEquiv_apply (e : M ≃ₗ[R] M') (N : G(k, A ⊗[R] M; A))
    (x : N.toSubmodule) :
    ((mapLinearEquivSubmoduleEquiv e N x : A ⊗[R] M')) = e.baseChange R A M M' x.1 := by
  simp only [mapLinearEquivSubmoduleEquiv, LinearEquiv.trans_apply,
    LinearEquiv.coe_ofEq_apply, Submodule.coe_equivMapOfInjective_apply]
  rfl

/-- Pointwise evaluation of the inverse of `mapLinearEquivSubmoduleEquiv e N`. -/
@[simp]
theorem mapLinearEquivSubmoduleEquiv_symm_apply (e : M ≃ₗ[R] M') (N : G(k, A ⊗[R] M; A))
    (y : (mapLinearEquiv e N).toSubmodule) :
    (((mapLinearEquivSubmoduleEquiv e N).symm y : A ⊗[R] M)) =
      (e.baseChange R A M M').symm y.1 := by
  apply (e.baseChange R A M M').injective
  rw [LinearEquiv.apply_symm_apply, ← mapLinearEquivSubmoduleEquiv_apply,
    LinearEquiv.apply_symm_apply]

/-- Identity compatibility for `mapLinearEquivSubmoduleEquiv` matching `mapLinearEquiv_refl`. -/
theorem mapLinearEquivSubmoduleEquiv_refl (N : G(k, A ⊗[R] M; A)) :
    mapLinearEquivSubmoduleEquiv (LinearEquiv.refl R M) N =
      LinearEquiv.ofEq _ _ (congrArg toSubmodule (mapLinearEquiv_refl N)).symm := by
  ext x
  exact baseChange_refl_apply x.1

/-- Composition compatibility for `mapLinearEquivSubmoduleEquiv` matching
`Module.Grassmannian.mapLinearEquiv_trans`. -/
theorem mapLinearEquivSubmoduleEquiv_trans (e : M ≃ₗ[R] M') (e' : M' ≃ₗ[R] M'')
    (N : G(k, A ⊗[R] M; A)) :
    (mapLinearEquivSubmoduleEquiv e N).trans
        (mapLinearEquivSubmoduleEquiv e' (mapLinearEquiv e N)) =
      (mapLinearEquivSubmoduleEquiv (e.trans e') N).trans
        (LinearEquiv.ofEq _ _ (congrArg toSubmodule (mapLinearEquiv_trans e e' N))) := by
  ext x
  exact (baseChange_trans_apply e e' x.1).symm

/-- The `A`-linear quotient equivalence induced by `e : M ≃ₗ[R] M'` on Grassmannian `A`-points. -/
noncomputable def mapLinearEquivQuotientEquiv (e : M ≃ₗ[R] M') (N : G(k, A ⊗[R] M; A)) :
    (A ⊗[R] M ⧸ N.toSubmodule) ≃ₗ[A] (A ⊗[R] M' ⧸ (mapLinearEquiv e N).toSubmodule) :=
  Submodule.Quotient.equiv N.toSubmodule (mapLinearEquiv e N).toSubmodule
    (e.baseChange R A M M') (toSubmodule_mapLinearEquiv e N).symm

/-- Action of `mapLinearEquivQuotientEquiv e N` on quotient cosets. -/
@[simp]
theorem mapLinearEquivQuotientEquiv_mk (e : M ≃ₗ[R] M') (N : G(k, A ⊗[R] M; A))
    (z : A ⊗[R] M) :
    mapLinearEquivQuotientEquiv e N (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (e.baseChange R A M M' z) := by
  simp only [mapLinearEquivQuotientEquiv, Submodule.Quotient.equiv_apply, Submodule.mapQ_apply]
  rfl

/-- Identity compatibility for `mapLinearEquivQuotientEquiv` matching `mapLinearEquiv_refl`. -/
theorem mapLinearEquivQuotientEquiv_refl (N : G(k, A ⊗[R] M; A)) :
    mapLinearEquivQuotientEquiv (LinearEquiv.refl R M) N =
      Submodule.quotEquivOfEq _ _ (congrArg toSubmodule (mapLinearEquiv_refl N)).symm := by
  apply LinearEquiv.ext
  intro q
  rcases Submodule.Quotient.mk_surjective _ q with ⟨z, rfl⟩
  rw [mapLinearEquivQuotientEquiv_mk, Submodule.quotEquivOfEq_mk, baseChange_refl_apply]

/-- Composition compatibility for `mapLinearEquivQuotientEquiv` matching
`Module.Grassmannian.mapLinearEquiv_trans`. -/
theorem mapLinearEquivQuotientEquiv_trans (e : M ≃ₗ[R] M') (e' : M' ≃ₗ[R] M'')
    (N : G(k, A ⊗[R] M; A)) :
    (mapLinearEquivQuotientEquiv e N).trans
        (mapLinearEquivQuotientEquiv e' (mapLinearEquiv e N)) =
      (mapLinearEquivQuotientEquiv (e.trans e') N).trans
        (Submodule.quotEquivOfEq _ _ (congrArg toSubmodule (mapLinearEquiv_trans e e' N))) := by
  apply LinearEquiv.ext
  intro q
  rcases Submodule.Quotient.mk_surjective _ q with ⟨z, rfl⟩
  simp only [LinearEquiv.trans_apply, mapLinearEquivQuotientEquiv_mk,
    Submodule.quotEquivOfEq_mk, baseChange_trans_apply]

/-- The `A`-linear equivalence on tangent/coordinate hom-modules
`(N.toSubmodule →ₗ[A] (A ⊗[R] M ⧸ N.toSubmodule))` induced by `e : M ≃ₗ[R] M'`. -/
noncomputable def mapLinearEquivHomQuotientEquiv (e : M ≃ₗ[R] M') (N : G(k, A ⊗[R] M; A)) :
    (N.toSubmodule →ₗ[A] (A ⊗[R] M ⧸ N.toSubmodule)) ≃ₗ[A]
      ((mapLinearEquiv e N).toSubmodule →ₗ[A] (A ⊗[R] M' ⧸ (mapLinearEquiv e N).toSubmodule)) :=
  LinearEquiv.arrowCongr (mapLinearEquivSubmoduleEquiv e N) (mapLinearEquivQuotientEquiv e N)

/-- Pointwise evaluation of `mapLinearEquivHomQuotientEquiv e N`. -/
@[simp]
theorem mapLinearEquivHomQuotientEquiv_apply (e : M ≃ₗ[R] M') (N : G(k, A ⊗[R] M; A))
    (f : N.toSubmodule →ₗ[A] (A ⊗[R] M ⧸ N.toSubmodule))
    (y : (mapLinearEquiv e N).toSubmodule) :
    mapLinearEquivHomQuotientEquiv e N f y =
      mapLinearEquivQuotientEquiv e N (f ((mapLinearEquivSubmoduleEquiv e N).symm y)) := by
  simp [mapLinearEquivHomQuotientEquiv]

/-- The `A`-linear equivalence on chart-coordinate hom-modules `(N.toSubmodule →ₗ[A] (Fin k → A))`
induced by `e : M ≃ₗ[R] M'`. -/
noncomputable def mapLinearEquivHomFinEquiv (e : M ≃ₗ[R] M') (N : G(k, A ⊗[R] M; A)) :
    (N.toSubmodule →ₗ[A] (Fin k → A)) ≃ₗ[A]
      ((mapLinearEquiv e N).toSubmodule →ₗ[A] (Fin k → A)) :=
  LinearEquiv.arrowCongr (mapLinearEquivSubmoduleEquiv e N) (LinearEquiv.refl A (Fin k → A))

/-- Pointwise evaluation of `mapLinearEquivHomFinEquiv e N`. -/
@[simp]
theorem mapLinearEquivHomFinEquiv_apply (e : M ≃ₗ[R] M') (N : G(k, A ⊗[R] M; A))
    (f : N.toSubmodule →ₗ[A] (Fin k → A)) (y : (mapLinearEquiv e N).toSubmodule) :
    mapLinearEquivHomFinEquiv e N f y = f ((mapLinearEquivSubmoduleEquiv e N).symm y) := by
  simp [mapLinearEquivHomFinEquiv]

/-- Transport along `mapLinearEquiv e` preserves `Module.finrank` of the tangent hom-module
`N.toSubmodule →ₗ[A] (A ⊗[R] M ⧸ N.toSubmodule)`. -/
theorem finrank_chartHomQuotient_mapLinearEquiv (e : M ≃ₗ[R] M') (N : G(k, A ⊗[R] M; A)) :
    Module.finrank A
        ((mapLinearEquiv e N).toSubmodule →ₗ[A] (A ⊗[R] M' ⧸ (mapLinearEquiv e N).toSubmodule)) =
      Module.finrank A (N.toSubmodule →ₗ[A] (A ⊗[R] M ⧸ N.toSubmodule)) :=
  (mapLinearEquivHomQuotientEquiv e N).symm.finrank_eq

/-- Compatibility of tangent hom-module `finrank` with
`Module.Grassmannian.mapLinearEquiv_trans`. -/
theorem finrank_chartHomQuotient_mapLinearEquiv_trans (e : M ≃ₗ[R] M') (e' : M' ≃ₗ[R] M'')
    (N : G(k, A ⊗[R] M; A)) :
    Module.finrank A
        ((mapLinearEquiv (e.trans e') N).toSubmodule →ₗ[A]
          (A ⊗[R] M'' ⧸ (mapLinearEquiv (e.trans e') N).toSubmodule)) =
      Module.finrank A
        ((mapLinearEquiv e' (mapLinearEquiv e N)).toSubmodule →ₗ[A]
          (A ⊗[R] M'' ⧸ (mapLinearEquiv e' (mapLinearEquiv e N)).toSubmodule)) ∧
      Module.finrank A
        ((mapLinearEquiv (e.trans e') N).toSubmodule →ₗ[A]
          (A ⊗[R] M'' ⧸ (mapLinearEquiv (e.trans e') N).toSubmodule)) =
      Module.finrank A (N.toSubmodule →ₗ[A] (A ⊗[R] M ⧸ N.toSubmodule)) := by
  refine ⟨?_, finrank_chartHomQuotient_mapLinearEquiv (e.trans e') N⟩
  rw [mapLinearEquiv_trans e e' N]

/-- Compatibility of chart-coordinate hom-module `finrank` with
`Module.Grassmannian.mapLinearEquiv_trans`. -/
theorem finrank_chartHomFin_mapLinearEquiv_trans (e : M ≃ₗ[R] M') (e' : M' ≃ₗ[R] M'')
    (N : G(k, A ⊗[R] M; A)) :
    Module.finrank A ((mapLinearEquiv (e.trans e') N).toSubmodule →ₗ[A] (Fin k → A)) =
      Module.finrank A ((mapLinearEquiv e' (mapLinearEquiv e N)).toSubmodule →ₗ[A] (Fin k → A)) ∧
      Module.finrank A ((mapLinearEquiv (e.trans e') N).toSubmodule →ₗ[A] (Fin k → A)) =
      Module.finrank A (N.toSubmodule →ₗ[A] (Fin k → A)) := by
  refine ⟨?_, (mapLinearEquivHomFinEquiv (e.trans e') N).symm.finrank_eq⟩
  rw [mapLinearEquiv_trans e e' N]

private noncomputable def chartHomQuotientToFinEquiv {y : Fin k → A ⊗[R] M} (N : chart A y) :
    (N.1.toSubmodule →ₗ[A] (A ⊗[R] M ⧸ N.1.toSubmodule)) ≃ₗ[A]
      (N.1.toSubmodule →ₗ[A] (Fin k → A)) :=
  LinearEquiv.arrowCongr (LinearEquiv.refl A N.1.toSubmodule) (chartQuotEquiv N).symm

/-- For a finite split basis `b : Module.Basis (ι ⊕ Fin k) R M`, the tangent hom-module of every
basis-chart point `N` is free over `A`. -/
theorem moduleFree_chartHomQuotient_of_basis {ι : Type*} [Finite ι]
    (b : Module.Basis (ι ⊕ Fin k) R M)
    (N : chart A (fun j ↦ (1 : A) ⊗ₜ[R] b (Sum.inr j))) :
    Module.Free A (N.1.toSubmodule →ₗ[A] (A ⊗[R] M ⧸ N.1.toSubmodule)) :=
  let _ : Module.Free A N.1.toSubmodule := moduleFree_chart_of_basis b N
  let _ : Module.Finite A N.1.toSubmodule := moduleFinite_chart_of_basis b N
  let _ : Module.Free A (A ⊗[R] M ⧸ N.1.toSubmodule) := moduleFree_chart_quotient N
  Module.Free.linearMap A A N.1.toSubmodule (A ⊗[R] M ⧸ N.1.toSubmodule)

/-- Under `InvariantBasisNumber A` and `[Fintype ι]`, the chart-coordinate hom-module
`N.1.toSubmodule →ₗ[A] (Fin k → A)` has `finrank` equal to `Fintype.card ι * k`. -/
@[simp]
theorem finrank_chartHomFin_of_basis {ι : Type*} [Fintype ι] [InvariantBasisNumber A]
    (b : Module.Basis (ι ⊕ Fin k) R M)
    (N : chart A (fun j ↦ (1 : A) ⊗ₜ[R] b (Sum.inr j))) :
    Module.finrank A (N.1.toSubmodule →ₗ[A] (Fin k → A)) = Fintype.card ι * k := by
  let _ : StrongRankCondition A := strongRankCondition_of_ibn
  let _ : Module.Free A N.1.toSubmodule := moduleFree_chart_of_basis b N
  let _ : Module.Finite A N.1.toSubmodule := moduleFinite_chart_of_basis b N
  rw [Module.finrank_linearMap A A N.1.toSubmodule (Fin k → A),
    finrank_chart_sub_of_basis b N, Module.finrank_pi, Fintype.card_fin]

/-- Under `InvariantBasisNumber A` and `[Fintype ι]`, the tangent hom-module
`N.1.toSubmodule →ₗ[A] (A ⊗[R] M ⧸ N.1.toSubmodule)` has `finrank` equal to
`Fintype.card ι * k`. -/
@[simp]
theorem finrank_chartHomQuotient_of_basis {ι : Type*} [Fintype ι] [InvariantBasisNumber A]
    (b : Module.Basis (ι ⊕ Fin k) R M)
    (N : chart A (fun j ↦ (1 : A) ⊗ₜ[R] b (Sum.inr j))) :
    Module.finrank A (N.1.toSubmodule →ₗ[A] (A ⊗[R] M ⧸ N.1.toSubmodule)) =
      Fintype.card ι * k := by
  rw [(chartHomQuotientToFinEquiv N).finrank_eq, finrank_chartHomFin_of_basis b N]

/-- Combining `mapLinearEquiv_trans` with a finite split basis `b : Module.Basis (ι ⊕ Fin k) R M`,
both composite transports `mapLinearEquiv (e.trans e') N.1` and
`mapLinearEquiv e' (mapLinearEquiv e N.1)` have tangent hom-module rank `Fintype.card ι * k`. -/
theorem finrank_chartHomQuotient_mapLinearEquiv_trans_of_basis {ι : Type*} [Fintype ι]
    [InvariantBasisNumber A] (b : Module.Basis (ι ⊕ Fin k) R M)
    (e : M ≃ₗ[R] M') (e' : M' ≃ₗ[R] M'')
    (N : chart A (fun j ↦ (1 : A) ⊗ₜ[R] b (Sum.inr j))) :
    Module.finrank A
        ((mapLinearEquiv (e.trans e') N.1).toSubmodule →ₗ[A]
          (A ⊗[R] M'' ⧸ (mapLinearEquiv (e.trans e') N.1).toSubmodule)) =
      Fintype.card ι * k ∧
      Module.finrank A
        ((mapLinearEquiv e' (mapLinearEquiv e N.1)).toSubmodule →ₗ[A]
          (A ⊗[R] M'' ⧸ (mapLinearEquiv e' (mapLinearEquiv e N.1)).toSubmodule)) =
      Fintype.card ι * k := by
  have h := finrank_chartHomQuotient_mapLinearEquiv_trans e e' N.1
  rw [finrank_chartHomQuotient_of_basis b N] at h
  exact ⟨h.2, h.1.symm.trans h.2⟩

/- Explicit non-degenerate example over `ℤ` in `Fin 4 → ℤ` with `k = 2` via `chartBasisEquiv`,
exhibiting complementary free rank `2`, quotient rank `2`, tangent hom-module rank `4`,
non-triviality of `N.1.toSubmodule`, non-trivial transport under coordinate swaps, and exact
`mapLinearEquiv_trans` compatibility across `e.trans e'`. -/
example :
    let b : Module.Basis (Fin 2 ⊕ Fin 2) ℤ (Fin 4 → ℤ) :=
      (Pi.basisFun ℤ (Fin 4)).reindex (finSumFinEquiv (m := 2) (n := 2)).symm
    let e : (Fin 4 → ℤ) ≃ₗ[ℤ] (Fin 4 → ℤ) :=
      LinearEquiv.funCongrLeft ℤ ℤ (Equiv.swap (0 : Fin 4) 2)
    let e' : (Fin 4 → ℤ) ≃ₗ[ℤ] (Fin 4 → ℤ) :=
      LinearEquiv.funCongrLeft ℤ ℤ (Equiv.swap (1 : Fin 4) 3)
    ∃ N : chart ℤ (fun j ↦ (1 : ℤ) ⊗ₜ[ℤ] b (Sum.inr j)),
      N.1.toSubmodule ≠ ⊥ ∧
      N.1.toSubmodule ≠ ⊤ ∧
      Module.Free ℤ N.1.toSubmodule ∧
      Module.finrank ℤ N.1.toSubmodule = 2 ∧
      Module.finrank ℤ ((ℤ ⊗[ℤ] (Fin 4 → ℤ)) ⧸ N.1.toSubmodule) = 2 ∧
      Module.finrank ℤ (N.1.toSubmodule →ₗ[ℤ] ((ℤ ⊗[ℤ] (Fin 4 → ℤ)) ⧸ N.1.toSubmodule)) = 4 ∧
      mapLinearEquiv (e.trans e') N.1 = mapLinearEquiv e' (mapLinearEquiv e N.1) ∧
      mapLinearEquiv e N.1 ≠ N.1 ∧
      Module.finrank ℤ
        ((mapLinearEquiv (e.trans e') N.1).toSubmodule →ₗ[ℤ]
          ((ℤ ⊗[ℤ] (Fin 4 → ℤ)) ⧸ (mapLinearEquiv (e.trans e') N.1).toSubmodule)) = 4 := by
  intro b e e'
  let Φ : Matrix (Fin 2) (Fin 2) ℤ := !![1, 2; 0, 3]
  let N := (chartBasisEquiv b ℤ).symm Φ
  let N0 : chart ℤ (fun j ↦ (1 : ℤ) ⊗ₜ[ℤ] b (Sum.inr j)) := N
  refine ⟨N, ?_, ?_, moduleFree_chart_of_basis b N,
    (finrank_chart_sub_of_basis b N).trans (Fintype.card_fin 2), finrank_chart_quotient N,
    (finrank_chartHomQuotient_of_basis b N).trans (by simp [Fintype.card_fin]),
    mapLinearEquiv_trans e e' N.1, ?_, ?_⟩
  · intro hbot
    have hmem' : chartGraphVector b Φ 0 ∈ (⊥ : Submodule ℤ (ℤ ⊗[ℤ] (Fin 4 → ℤ))) := by
      rw [← hbot]
      exact chartGraphVector_mem_chartBasisEquiv_symm b Φ 0
    have hmem0 : chartGraphVector b Φ 0 = 0 := (Submodule.mem_bot ℤ).mp hmem'
    have h0 := congrArg (fun z ↦ (b.baseChange ℤ).repr z (Sum.inl 0)) hmem0
    rw [baseChange_repr_chartGraphVector_inl, map_zero, Finsupp.zero_apply] at h0
    simp at h0
  · intro htop
    have hmem : (1 : ℤ) ⊗ₜ[ℤ] b (Sum.inr 0) ∈ N0.1.toSubmodule := by
      rw [htop]
      trivial
    have hker : (chartEquiv ℤ (fun j ↦ (1 : ℤ) ⊗ₜ[ℤ] b (Sum.inr j)) N0).1
        ((1 : ℤ) ⊗ₜ[ℤ] b (Sum.inr 0)) = 0 := by
      rw [← LinearMap.mem_ker, ker_chartEquiv_apply]
      exact hmem
    have hself := chartEquiv_apply_apply_self (fun j ↦ (1 : ℤ) ⊗ₜ[ℤ] b (Sum.inr j)) N0 0
    rw [hself] at hker
    have h0 := congrFun hker 0
    simp at h0
  · intro heq
    have hmem : chartGraphVector b Φ 0 ∈ N.1.toSubmodule :=
      chartGraphVector_mem_chartBasisEquiv_symm b Φ 0
    have hmap0 : e.baseChange ℤ ℤ (Fin 4 → ℤ) (Fin 4 → ℤ) (chartGraphVector b Φ 0) ∈
        (mapLinearEquiv e N.1).toSubmodule := by
      rw [toSubmodule_mapLinearEquiv]
      exact Submodule.mem_map_of_mem hmem
    have hmap : e.baseChange ℤ ℤ (Fin 4 → ℤ) (Fin 4 → ℤ) (chartGraphVector b Φ 0) ∈
        N0.1.toSubmodule := by
      have hmap1 : e.baseChange ℤ ℤ (Fin 4 → ℤ) (Fin 4 → ℤ) (chartGraphVector b Φ 0) ∈
          N.1.toSubmodule := by
        rw [← heq]
        exact hmap0
      exact hmap1
    have hker : (chartEquiv ℤ (fun j ↦ (1 : ℤ) ⊗ₜ[ℤ] b (Sum.inr j)) N0).1
        (e.baseChange ℤ ℤ (Fin 4 → ℤ) (Fin 4 → ℤ) (chartGraphVector b Φ 0)) = 0 := by
      rw [← LinearMap.mem_ker, ker_chartEquiv_apply]
      exact hmap
    have hbasis_apply : ∀ l : Fin 2,
        (chartEquiv ℤ (fun j ↦ (1 : ℤ) ⊗ₜ[ℤ] b (Sum.inr j)) N0).1
          ((1 : ℤ) ⊗ₜ[ℤ] b (Sum.inl l)) = Φ l := fun l ↦
      (chartBasisEquiv_apply b N l).symm.trans
        (congrFun ((chartBasisEquiv b ℤ).apply_symm_apply Φ) l)
    have he_inl0 : e (b (Sum.inl 0)) = b (Sum.inr 0) := by
      ext i
      fin_cases i <;> simp [b, e, Pi.basisFun_apply, LinearEquiv.funCongrLeft_apply,
        finSumFinEquiv, Equiv.swap_apply_def]
    have he_inr0 : e (b (Sum.inr 0)) = b (Sum.inl 0) := by
      ext i
      fin_cases i <;> simp [b, e, Pi.basisFun_apply, LinearEquiv.funCongrLeft_apply,
        finSumFinEquiv, Equiv.swap_apply_def]
    have he_inr1 : e (b (Sum.inr 1)) = b (Sum.inr 1) := by
      ext i
      fin_cases i <;> simp [b, e, Pi.basisFun_apply, LinearEquiv.funCongrLeft_apply,
        finSumFinEquiv, Equiv.swap_apply_def]
    have hvec : e.baseChange ℤ ℤ (Fin 4 → ℤ) (Fin 4 → ℤ) (chartGraphVector b Φ 0) =
        (1 : ℤ) ⊗ₜ[ℤ] b (Sum.inr 0) -
          (1 : ℤ) • ((1 : ℤ) ⊗ₜ[ℤ] b (Sum.inl 0)) -
          (2 : ℤ) • ((1 : ℤ) ⊗ₜ[ℤ] b (Sum.inr 1)) := by
      rw [chartGraphVector_def, Fin.sum_univ_two, map_sub, map_add, map_smul, map_smul]
      simp only [Φ, he_inl0, he_inr0, he_inr1, LinearEquiv.baseChange_tmul,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_smul]
      abel
    rw [hvec, map_sub, map_sub, map_smul, map_smul,
      chartEquiv_apply_apply_self (fun j ↦ (1 : ℤ) ⊗ₜ[ℤ] b (Sum.inr j)) N0 0,
      chartEquiv_apply_apply_self (fun j ↦ (1 : ℤ) ⊗ₜ[ℤ] b (Sum.inr j)) N0 1,
      hbasis_apply 0] at hker
    have h1 := congrFun hker 1
    simp [Φ] at h1
  · exact (finrank_chartHomQuotient_mapLinearEquiv_trans_of_basis b e e' N).1.trans
      (by simp [Fintype.card_fin])

end MapLinearEquivHomRanks

end PaperLib.LinearAlgebra.Grassmannian
