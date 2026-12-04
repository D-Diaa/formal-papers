module

public import PaperLib.AlgebraicGeometry.Grassmannian.Functoriality
public import Mathlib.LinearAlgebra.Projection

import Mathlib.Algebra.Group.Idempotent
import Mathlib.Algebra.Module.Projective
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Order.Disjoint

/-!
# Grassmannian Standard Charts, Projective Complements, and Linear Transport

Let `R` be a commutative ring, let `M` and `M'` be `R`-modules (with no finiteness, freeness, or
projectivity assumptions), and let `k : ℕ`. Following Grothendieck's quotient convention, a point
`N : G(k, M; R)` in the standard affine chart `Module.Grassmannian.chart R x` determined by a
tuple `x : Fin k → M` admits both a linear trivialization `chartQuotEquiv N : (Fin k → R) ≃ₗ[R]
M ⧸ N.1.toSubmodule` and a canonical left inverse `(chartEquiv R x N).1 : M →ₗ[R] Fin k → R` to
`Fintype.linearCombination R x`.

This module develops the direct-sum splitting, projection, linear-equivalence transport, and
scheme-functoriality bridge under standard Lean axioms:

1. **Chart complement, idempotent projection, and projective direct-sum splitting**:
   every `N : chart R x` makes `x` linearly independent (`linearIndependent_of_mem_chart`),
   identifies `Fin k → R` with `Submodule.span R (Set.range x)` (`chartSpanEquiv`), characterizes
   chart membership by complementarity `IsCompl N.toSubmodule (Submodule.span R (Set.range x))`
   (`mem_chart_iff_isCompl`), establishes `Module.Projective R (Submodule.span R (Set.range x))`
   (`projective_chart_span`), constructs the idempotent projection `chartProj N : M →ₗ[R] M` with
   `LinearMap.IsProj (Submodule.span R (Set.range x)) (chartProj N)`, builds the direct-sum
   splittings `chartSplittingEquiv N` and `chartQuotSplittingEquiv N` compatible with
   `Submodule.prodEquivOfIsCompl`, proves `projective_toSubmodule_of_projective` for arbitrary
   `N : G(k, M; R)` when `M` is projective, and packages the complement splitting in
   `chartQuotEquiv_projectiveComplement_split`.
2. **Linear equivalence transport across charts**:
   unifies `LinearEquiv.grassmannianCongr` and `Module.Grassmannian.mapLinearEquiv` via
   `mapLinearEquiv_eq_grassmannianCongr`, constructs chart equivalences `grassmannianCongrChart`,
   `mapLinearEquivChart`, and `mapLinearEquivTmulChart`, establishes exact `chartEquiv`,
   `chartBaseChangeEquiv`, `chartHomEquiv`, `chartQuotEquiv`, `chartProj`, and
   `chartSplittingEquiv` transport identities.
3. **Scheme functoriality, chart-cover extensionality, and explicit witness**:
   characterizes scheme-morphism equality on `scheme R M k` by pullback to all standard chart
   points (`scheme_hom_ext_iff_chart`), proves chart-level uniqueness of `schemeCongrHom k e`
   (`schemeCongrHom_eq_of_chart`) and `toSchemeHom_mapLinearEquivTmulChart`, and constructs a
   non-degenerate `ℤ`-module witness in `Fin 3 → ℤ` (`chart_projectiveComplement_witness`).
-/

public section

open Module.Grassmannian CategoryTheory AlgebraicGeometry TensorProduct

namespace AlgebraicGeometry.TildePowerGrassChartInterop

/-! ### 1. Chart complement, projection, and projective direct-sum splitting -/

section ChartSplitting

universe u v

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] {k : ℕ}

private theorem linearCombination_mem_span (x : Fin k → M) (v : Fin k → R) :
    Fintype.linearCombination R x v ∈ Submodule.span R (Set.range x) := by
  rw [Fintype.linearCombination_apply]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private theorem chartEquiv_linearCombination {x : Fin k → M} (N : chart R x) (v : Fin k → R) :
    (chartEquiv R x N).1 (Fintype.linearCombination R x v) = v := by
  rw [Fintype.linearCombination_apply, map_sum]
  ext j
  simp [chartEquiv_apply_apply_self, Pi.single_apply]

private theorem linearCombination_chartEquiv_of_mem_span {x : Fin k → M} (N : chart R x)
    {m : M} (hm : m ∈ Submodule.span R (Set.range x)) :
    Fintype.linearCombination R x ((chartEquiv R x N).1 m) = m := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hm
  rcases hm with ⟨v, rfl⟩
  rw [← Fintype.linearCombination_apply, chartEquiv_linearCombination]

private theorem chartQuotEquiv_symm_mk {x : Fin k → M} (N : chart R x) (m : M) :
    (chartQuotEquiv N).symm (Submodule.Quotient.mk m) = (chartEquiv R x N).1 m := by
  apply (chartQuotEquiv N).injective
  rw [LinearEquiv.apply_symm_apply, chartQuotEquiv_chartEquiv_apply]

/-- For a point `N` in the standard chart `chart R x`, `Fintype.linearCombination R x` induces an
`R`-linear equivalence `(Fin k → R) ≃ₗ[R] Submodule.span R (Set.range x)` with inverse given by
restricting `(chartEquiv R x N).1`. -/
noncomputable def chartSpanEquiv {x : Fin k → M} (N : chart R x) :
    (Fin k → R) ≃ₗ[R] Submodule.span R (Set.range x) where
  toFun v := ⟨Fintype.linearCombination R x v, linearCombination_mem_span x v⟩
  map_add' u v := Subtype.ext (map_add (Fintype.linearCombination R x) u v)
  map_smul' r v := Subtype.ext (map_smul (Fintype.linearCombination R x) r v)
  invFun s := (chartEquiv R x N).1 s.1
  left_inv v := chartEquiv_linearCombination N v
  right_inv s := Subtype.ext (linearCombination_chartEquiv_of_mem_span N s.2)

/-- Evaluating `chartSpanEquiv N` at `v` yields `Fintype.linearCombination R x v` in `M`. -/
@[simp]
theorem chartSpanEquiv_apply {x : Fin k → M} (N : chart R x) (v : Fin k → R) :
    (chartSpanEquiv N v : M) = Fintype.linearCombination R x v := by
  rfl

/-- The inverse of `chartSpanEquiv N` evaluates `(chartEquiv R x N).1` on the span. -/
@[simp]
theorem chartSpanEquiv_symm_apply {x : Fin k → M} (N : chart R x)
    (s : Submodule.span R (Set.range x)) :
    (chartSpanEquiv N).symm s = (chartEquiv R x N).1 s.1 := by
  rfl

/-- If the standard chart `chart R x` is inhabited by `N`, then the generating tuple `x` is
`R`-linearly independent. -/
theorem linearIndependent_of_mem_chart {x : Fin k → M} (N : chart R x) :
    LinearIndependent R x := by
  rw [Fintype.linearIndependent_iff]
  intro v hv
  have h := congrArg (chartEquiv R x N).1 hv
  rw [← Fintype.linearCombination_apply, chartEquiv_linearCombination, map_zero] at h
  exact congrFun h

/-- Every point `N` in `chart R x` is complementary to `Submodule.span R (Set.range x)` in `M`. -/
theorem isCompl_chart_span {x : Fin k → M} (N : chart R x) :
    IsCompl N.1.toSubmodule (Submodule.span R (Set.range x)) := by
  refine ⟨Submodule.disjoint_def.mpr fun m hmN hmS ↦ ?_,
    codisjoint_iff.mpr ((mem_chart_iff_sup_eq_top).mp N.2)⟩
  have hzero : (chartEquiv R x N).1 m = 0 := by
    rw [← LinearMap.mem_ker, ker_chartEquiv_apply]
    exact hmN
  rw [← linearCombination_chartEquiv_of_mem_span N hmS, hzero, map_zero]

/-- Membership of `N : G(k, M; R)` in the standard chart `chart R x` is equivalent to
complementarity of `N.toSubmodule` and `Submodule.span R (Set.range x)`. -/
theorem mem_chart_iff_isCompl {x : Fin k → M} {N : G(k, M; R)} :
    N ∈ chart R x ↔ IsCompl N.toSubmodule (Submodule.span R (Set.range x)) :=
  ⟨fun hN ↦ isCompl_chart_span ⟨N, hN⟩,
    fun h ↦ (mem_chart_iff_sup_eq_top).mpr h.codisjoint.eq_top⟩

/-- Whenever `chart R x` is inhabited, the span of `x` is a projective `R`-module. -/
theorem projective_chart_span {x : Fin k → M} (N : chart R x) :
    Module.Projective R (Submodule.span R (Set.range x)) :=
  Module.Projective.of_equiv (chartSpanEquiv N)

/-- The canonical projection `M →ₗ[R] M` onto `Submodule.span R (Set.range x)` along
`N.1.toSubmodule` associated to a chart point `N : chart R x`. -/
noncomputable def chartProj {x : Fin k → M} (N : chart R x) : M →ₗ[R] M :=
  Fintype.linearCombination R x ∘ₗ (chartEquiv R x N).1

/-- Unapplied definitional characterization of `chartProj`. -/
theorem chartProj_def {x : Fin k → M} (N : chart R x) :
    chartProj N = Fintype.linearCombination R x ∘ₗ (chartEquiv R x N).1 := by
  rfl

/-- Pointwise evaluation of `chartProj N`. -/
@[simp]
theorem chartProj_apply {x : Fin k → M} (N : chart R x) (m : M) :
    chartProj N m = Fintype.linearCombination R x ((chartEquiv R x N).1 m) := by
  rfl

/-- `chartProj N` fixes every chart generator `x i`. -/
theorem chartProj_self {x : Fin k → M} (N : chart R x) (i : Fin k) :
    chartProj N (x i) = x i := by
  rw [chartProj_apply, chartEquiv_apply_apply_self, Fintype.linearCombination_apply]
  simp [Pi.single_apply]

/-- An element of `M` lies in the kernel of `chartProj N` if and only if it lies in
`N.1.toSubmodule`. -/
theorem chartProj_eq_zero_iff {x : Fin k → M} (N : chart R x) {m : M} :
    chartProj N m = 0 ↔ m ∈ N.1.toSubmodule := by
  rw [chartProj_apply]
  constructor
  · intro h
    rw [← ker_chartEquiv_apply x N, LinearMap.mem_ker]
    have h0 := congrArg (chartEquiv R x N).1 h
    rwa [chartEquiv_linearCombination, map_zero] at h0
  · intro hm
    rw [← ker_chartEquiv_apply x N, LinearMap.mem_ker] at hm
    rw [hm, map_zero]

/-- `chartProj N` is an idempotent endomorphism of `M`. -/
theorem chartProj_isIdempotentElem {x : Fin k → M} (N : chart R x) :
    IsIdempotentElem (chartProj N) := by
  ext m
  change chartProj N (chartProj N m) = chartProj N m
  rw [chartProj_apply, chartProj_apply, chartEquiv_linearCombination]

/-- `chartProj N` is a linear projection onto `Submodule.span R (Set.range x)`. -/
theorem isProj_chartProj {x : Fin k → M} (N : chart R x) :
    LinearMap.IsProj (Submodule.span R (Set.range x)) (chartProj N) where
  map_mem _ := linearCombination_mem_span x _
  map_id _ hm := linearCombination_chartEquiv_of_mem_span N hm

/-- The kernel of `chartProj N` is `N.1.toSubmodule`. -/
@[simp]
theorem ker_chartProj {x : Fin k → M} (N : chart R x) :
    LinearMap.ker (chartProj N) = N.1.toSubmodule := by
  ext m
  exact chartProj_eq_zero_iff N

/-- The range of `chartProj N` is `Submodule.span R (Set.range x)`. -/
@[simp]
theorem range_chartProj {x : Fin k → M} (N : chart R x) :
    LinearMap.range (chartProj N) = Submodule.span R (Set.range x) := by
  apply le_antisymm
  · rintro _ ⟨m, rfl⟩
    exact (isProj_chartProj N).map_mem m
  · intro m hm
    exact ⟨m, (isProj_chartProj N).map_id m hm⟩

private theorem sub_chartProj_mem {x : Fin k → M} (N : chart R x) (m : M) :
    m - chartProj N m ∈ N.1.toSubmodule := by
  rw [← chartProj_eq_zero_iff N, map_sub]
  have hid : chartProj N (chartProj N m) = chartProj N m :=
    LinearMap.congr_fun (chartProj_isIdempotentElem N) m
  rw [hid, sub_self]

/-- The direct-sum splitting `M ≃ₗ[R] N.1.toSubmodule × (Fin k → R)` induced by a chart point
`N : chart R x`. -/
noncomputable def chartSplittingEquiv {x : Fin k → M} (N : chart R x) :
    M ≃ₗ[R] N.1.toSubmodule × (Fin k → R) where
  toFun m := (⟨m - chartProj N m, sub_chartProj_mem N m⟩, (chartEquiv R x N).1 m)
  map_add' m₁ m₂ := by
    apply Prod.ext
    · apply Subtype.ext
      change (m₁ + m₂) - chartProj N (m₁ + m₂) = (m₁ - chartProj N m₁) + (m₂ - chartProj N m₂)
      rw [map_add]
      abel
    · exact map_add (chartEquiv R x N).1 m₁ m₂
  map_smul' r m := by
    apply Prod.ext
    · apply Subtype.ext
      change r • m - chartProj N (r • m) = r • (m - chartProj N m)
      rw [map_smul, smul_sub]
    · exact map_smul (chartEquiv R x N).1 r m
  invFun p := p.1.1 + Fintype.linearCombination R x p.2
  left_inv m := by
    change (m - chartProj N m) + chartProj N m = m
    exact sub_add_cancel m (chartProj N m)
  right_inv p := by
    rcases p with ⟨⟨n, hn⟩, v⟩
    apply Prod.ext
    · apply Subtype.ext
      change (n + Fintype.linearCombination R x v) -
          chartProj N (n + Fintype.linearCombination R x v) = n
      rw [map_add, (chartProj_eq_zero_iff N).mpr hn, zero_add, chartProj_apply,
        chartEquiv_linearCombination, add_sub_cancel_right]
    · change (chartEquiv R x N).1 (n + Fintype.linearCombination R x v) = v
      have hn0 : (chartEquiv R x N).1 n = 0 := by
        rw [← LinearMap.mem_ker, ker_chartEquiv_apply]
        exact hn
      rw [map_add, hn0, zero_add, chartEquiv_linearCombination]

/-- The first component of `chartSplittingEquiv N m` is `m - chartProj N m`. -/
@[simp]
theorem chartSplittingEquiv_apply_fst {x : Fin k → M} (N : chart R x) (m : M) :
    ((chartSplittingEquiv N m).1 : M) = m - chartProj N m := by
  rfl

/-- The second component of `chartSplittingEquiv N m` is `(chartEquiv R x N).1 m`. -/
@[simp]
theorem chartSplittingEquiv_apply_snd {x : Fin k → M} (N : chart R x) (m : M) :
    (chartSplittingEquiv N m).2 = (chartEquiv R x N).1 m := by
  rfl

/-- The inverse of `chartSplittingEquiv N` sends `(n, v)` to
`n.1 + Fintype.linearCombination R x v`. -/
@[simp]
theorem chartSplittingEquiv_symm_apply {x : Fin k → M} (N : chart R x)
    (p : N.1.toSubmodule × (Fin k → R)) :
    (chartSplittingEquiv N).symm p = p.1.1 + Fintype.linearCombination R x p.2 := by
  rfl

/-- `chartSplittingEquiv N` agrees with the canonical direct-sum splitting
`Submodule.prodEquivOfIsCompl` composed with `(chartSpanEquiv N).symm`. -/
theorem chartSplittingEquiv_eq_prodEquivOfIsCompl_symm {x : Fin k → M} (N : chart R x) :
    chartSplittingEquiv N =
      (Submodule.prodEquivOfIsCompl N.1.toSubmodule (Submodule.span R (Set.range x))
        (isCompl_chart_span N)).symm.trans
        (LinearEquiv.prodCongr (LinearEquiv.refl R N.1.toSubmodule) (chartSpanEquiv N).symm) := by
  apply LinearEquiv.symm_bijective.injective
  apply LinearEquiv.ext
  rintro ⟨n, v⟩
  rw [chartSplittingEquiv_symm_apply]
  change n.1 + Fintype.linearCombination R x v =
    (Submodule.prodEquivOfIsCompl N.1.toSubmodule (Submodule.span R (Set.range x))
      (isCompl_chart_span N) : _ →ₗ[R] M) (n, chartSpanEquiv N v)
  rw [Submodule.coe_prodEquivOfIsCompl]
  simp [chartSpanEquiv_apply]

/-- The quotient direct-sum splitting `M ≃ₗ[R] N.1.toSubmodule × (M ⧸ N.1.toSubmodule)` induced by
a chart point `N : chart R x`. -/
noncomputable def chartQuotSplittingEquiv {x : Fin k → M} (N : chart R x) :
    M ≃ₗ[R] N.1.toSubmodule × (M ⧸ N.1.toSubmodule) :=
  (chartSplittingEquiv N).trans
    (LinearEquiv.prodCongr (LinearEquiv.refl R N.1.toSubmodule) (chartQuotEquiv N))

/-- The first component of `chartQuotSplittingEquiv N m` is `m - chartProj N m`. -/
@[simp]
theorem chartQuotSplittingEquiv_apply_fst {x : Fin k → M} (N : chart R x) (m : M) :
    ((chartQuotSplittingEquiv N m).1 : M) = m - chartProj N m := by
  rfl

/-- The second component of `chartQuotSplittingEquiv N m` is the quotient class `mk m`. -/
@[simp]
theorem chartQuotSplittingEquiv_apply_snd {x : Fin k → M} (N : chart R x) (m : M) :
    (chartQuotSplittingEquiv N m).2 = Submodule.Quotient.mk m :=
  chartQuotEquiv_chartEquiv_apply x N m

/-- The inverse of `chartQuotSplittingEquiv N` adds the submodule component and the lifted quotient
component along `chartQuotEquiv N`. -/
@[simp]
theorem chartQuotSplittingEquiv_symm_apply {x : Fin k → M} (N : chart R x)
    (p : N.1.toSubmodule × (M ⧸ N.1.toSubmodule)) :
    (chartQuotSplittingEquiv N).symm p =
      p.1.1 + Fintype.linearCombination R x ((chartQuotEquiv N).symm p.2) := by
  rfl

/-- If `M` is a projective `R`-module, then the underlying submodule `N.toSubmodule` of any
Grassmannian point `N : G(k, M; R)` is projective. -/
theorem projective_toSubmodule_of_projective [Module.Projective R M] (N : G(k, M; R)) :
    Module.Projective R N.toSubmodule := by
  have : Module.Projective R (M ⧸ N.toSubmodule) := N.projective_quotient
  obtain ⟨s, hs⟩ := Module.projective_lifting_property N.toSubmodule.mkQ LinearMap.id
    (Submodule.mkQ_surjective N.toSubmodule)
  have hmem : ∀ m : M, m - s (N.toSubmodule.mkQ m) ∈ N.toSubmodule := fun m ↦ by
    rw [← Submodule.Quotient.mk_eq_zero]
    change N.toSubmodule.mkQ (m - s (N.toSubmodule.mkQ m)) = 0
    rw [map_sub]
    have hsm : N.toSubmodule.mkQ (s (N.toSubmodule.mkQ m)) = N.toSubmodule.mkQ m :=
      LinearMap.congr_fun hs (N.toSubmodule.mkQ m)
    rw [hsm, sub_self]
  refine Module.Projective.of_split N.toSubmodule.subtype
    ((LinearMap.id - s.comp N.toSubmodule.mkQ).codRestrict N.toSubmodule hmem) ?_
  ext ⟨n, hn⟩
  change n - s (N.toSubmodule.mkQ n) = n
  have hq : N.toSubmodule.mkQ n = 0 := (Submodule.Quotient.mk_eq_zero N.toSubmodule).mpr hn
  rw [hq, map_zero, sub_zero]

/-- Combined projective-complement and quotient-splitting characterization for a standard chart
point `N : chart R x`. -/
theorem chartQuotEquiv_projectiveComplement_split {x : Fin k → M} (N : chart R x) :
    IsCompl N.1.toSubmodule (Submodule.span R (Set.range x)) ∧
    Module.Projective R (Submodule.span R (Set.range x)) ∧
    (∀ m : M,
      m - Fintype.linearCombination R x ((chartQuotEquiv N).symm (Submodule.Quotient.mk m)) ∈
        N.1.toSubmodule) ∧
    (∀ (n : N.1.toSubmodule) (q : M ⧸ N.1.toSubmodule),
      chartQuotSplittingEquiv N
        (n.1 + Fintype.linearCombination R x ((chartQuotEquiv N).symm q)) = (n, q)) := by
  refine ⟨isCompl_chart_span N, projective_chart_span N, ?_, ?_⟩
  · intro m
    rw [chartQuotEquiv_symm_mk]
    exact sub_chartProj_mem N m
  · intro n q
    simpa [chartQuotSplittingEquiv_symm_apply] using
      (chartQuotSplittingEquiv N).apply_symm_apply (n, q)

end ChartSplitting

/-! ### 2. Linear equivalence transport (`grassmannianCongr` and `mapLinearEquiv`) -/

section LinearEquivTransport

universe u v v' w

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
  {M' : Type v'} [AddCommGroup M'] [Module R M'] {k : ℕ}

private theorem linearCombination_comp_linearEquiv (e : M ≃ₗ[R] M') (x : Fin k → M)
    (v : Fin k → R) :
    Fintype.linearCombination R (e ∘ x) v = e (Fintype.linearCombination R x v) := by
  simp [Fintype.linearCombination_apply, map_sum]

/-- Transporting a Grassmannian point along `e : M ≃ₗ[R] M'` preserves standard chart membership
from `x` to `e ∘ x`. -/
theorem grassmannianCongr_mem_chart_iff (e : M ≃ₗ[R] M') {x : Fin k → M} {N : G(k, M; R)} :
    e.grassmannianCongr N ∈ chart R (e ∘ x) ↔ N ∈ chart R x := by
  rw [mem_chart_iff_sup_eq_top, mem_chart_iff_sup_eq_top,
    LinearEquiv.toSubmodule_grassmannianCongr_apply]
  have hspan : Submodule.span R (Set.range (e ∘ x)) =
      (Submodule.span R (Set.range x)).map e.toLinearMap := by
    rw [Submodule.map_span, Set.range_comp]
    rfl
  have htop : (⊤ : Submodule R M).map e.toLinearMap = ⊤ := by
    rw [Submodule.map_top, LinearMap.range_eq_top]
    exact e.surjective
  rw [hspan, ← Submodule.map_sup, ← htop]
  exact (Submodule.map_injective_of_injective e.injective).eq_iff

/-- The bijection `chart R x ≃ chart R (e ∘ x)` induced by `e : M ≃ₗ[R] M'`. -/
noncomputable def grassmannianCongrChart (e : M ≃ₗ[R] M') (x : Fin k → M) :
    chart R x ≃ chart R (e ∘ x) where
  toFun N := ⟨e.grassmannianCongr N.1, (grassmannianCongr_mem_chart_iff e).mpr N.2⟩
  invFun N' := ⟨e.symm.grassmannianCongr N'.1, by
    have hcomp : e.symm ∘ (e ∘ x) = x := by
      funext i
      exact e.symm_apply_apply (x i)
    have hmem := (grassmannianCongr_mem_chart_iff e.symm).mpr N'.2
    rwa [hcomp] at hmem⟩
  left_inv N := Subtype.ext <| by
    change e.symm.grassmannianCongr (e.grassmannianCongr N.1) = N.1
    rw [← LinearEquiv.grassmannianCongr_symm]
    exact e.grassmannianCongr.symm_apply_apply N.1
  right_inv N' := Subtype.ext <| by
    change e.grassmannianCongr (e.symm.grassmannianCongr N'.1) = N'.1
    rw [← LinearEquiv.grassmannianCongr_symm]
    exact e.grassmannianCongr.apply_symm_apply N'.1

/-- The underlying Grassmannian point of `grassmannianCongrChart e x N` is
`e.grassmannianCongr N.1`. -/
@[simp]
theorem coe_grassmannianCongrChart_apply (e : M ≃ₗ[R] M') (x : Fin k → M) (N : chart R x) :
    (grassmannianCongrChart e x N).1 = e.grassmannianCongr N.1 := by
  rfl

/-- The underlying Grassmannian point of `(grassmannianCongrChart e x).symm N'` is
`e.symm.grassmannianCongr N'.1`. -/
@[simp]
theorem coe_grassmannianCongrChart_symm_apply (e : M ≃ₗ[R] M') (x : Fin k → M)
    (N' : chart R (e ∘ x)) :
    ((grassmannianCongrChart e x).symm N').1 = e.symm.grassmannianCongr N'.1 := by
  rfl

/-- Precomposing the chart coordinate map of `grassmannianCongrChart e x N` with `e` recovers the
chart coordinate map of `N`. -/
@[simp]
theorem chartEquiv_comp_grassmannianCongr_simp (e : M ≃ₗ[R] M') (x : Fin k → M) (N : chart R x) :
    (chartEquiv R (e ∘ x) (grassmannianCongrChart e x N)).1 ∘ₗ e.toLinearMap =
      (chartEquiv R x N).1 := by
  let φ : {φ : M →ₗ[R] Fin k → R // ∀ i, φ (x i) = Pi.single i 1} :=
    ⟨(chartEquiv R (e ∘ x) (grassmannianCongrChart e x N)).1 ∘ₗ e.toLinearMap, fun i ↦ by
      simpa only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply] using
        chartEquiv_apply_apply_self (e ∘ x) (grassmannianCongrChart e x N) i⟩
  have hsub : (chartEquiv R x).symm φ = N := by
    apply Subtype.ext
    apply Module.Grassmannian.ext
    rw [toSubmodule_chartEquiv_symm_apply]
    change LinearMap.ker ((chartEquiv R (e ∘ x) (grassmannianCongrChart e x N)).1 ∘ₗ
      e.toLinearMap) = N.1.toSubmodule
    rw [LinearMap.ker_comp, ker_chartEquiv_apply, coe_grassmannianCongrChart_apply,
      LinearEquiv.toSubmodule_grassmannianCongr_apply,
      Submodule.comap_map_eq_of_injective e.injective]
  have h := congrArg (chartEquiv R x) hsub
  rw [Equiv.apply_symm_apply] at h
  exact congrArg Subtype.val h

/-- Compatibility of `chartQuotEquiv` with the quotient isomorphism induced by `e : M ≃ₗ[R] M'`. -/
theorem chartQuotEquiv_grassmannianCongr_apply (e : M ≃ₗ[R] M') (x : Fin k → M) (N : chart R x)
    (v : Fin k → R) :
    chartQuotEquiv (grassmannianCongrChart e x N) v =
      Submodule.Quotient.equiv N.1.toSubmodule (grassmannianCongrChart e x N).1.toSubmodule e
        (by rw [coe_grassmannianCongrChart_apply, LinearEquiv.toSubmodule_grassmannianCongr_apply])
        (chartQuotEquiv N v) := by
  rw [chartQuotEquiv_apply, chartQuotEquiv_apply, Submodule.Quotient.equiv_apply,
    linearCombination_comp_linearEquiv, Submodule.mapQ_apply]
  rfl

section BaseChangeTransport

variable {A : Type w} [CommRing A] [Algebra R A]

/-- `mapLinearEquiv e` on `A`-points agrees with `LinearEquiv.grassmannianCongr` applied to the
base-changed isomorphism `e.baseChange R A M M'`. -/
theorem mapLinearEquiv_eq_grassmannianCongr (e : M ≃ₗ[R] M') (N : G(k, A ⊗[R] M; A)) :
    mapLinearEquiv e N = (e.baseChange R A M M').grassmannianCongr N := by
  apply Module.Grassmannian.ext
  rw [toSubmodule_mapLinearEquiv, LinearEquiv.toSubmodule_grassmannianCongr_apply]

/-- `mapLinearEquiv e` preserves membership in an arbitrary standard `A`-chart `chart A y` under
transport along `e.baseChange R A M M'`. -/
theorem mapLinearEquiv_mem_chart_iff (e : M ≃ₗ[R] M') {y : Fin k → A ⊗[R] M}
    {N : G(k, A ⊗[R] M; A)} :
    mapLinearEquiv e N ∈ chart A (e.baseChange R A M M' ∘ y) ↔ N ∈ chart A y := by
  rw [mapLinearEquiv_eq_grassmannianCongr]
  exact grassmannianCongr_mem_chart_iff (e.baseChange R A M M')

/-- `mapLinearEquiv e` preserves membership in the base-changed standard chart generated by
`1 ⊗ₜ x i`. -/
theorem mapLinearEquiv_mem_chart_tmul_iff (e : M ≃ₗ[R] M') {x : Fin k → M}
    {N : G(k, A ⊗[R] M; A)} :
    mapLinearEquiv e N ∈ chart A (fun i ↦ (1 : A) ⊗ₜ[R] e (x i)) ↔
      N ∈ chart A (fun i ↦ (1 : A) ⊗ₜ[R] x i) :=
  mem_chart_mapLinearEquiv_iff e N x

/-- The chart bijection `chart A y ≃ chart A (e.baseChange R A M M' ∘ y)` induced by
`mapLinearEquiv e`. -/
noncomputable def mapLinearEquivChart (e : M ≃ₗ[R] M') (y : Fin k → A ⊗[R] M) :
    chart A y ≃ chart A (e.baseChange R A M M' ∘ y) where
  toFun N := ⟨mapLinearEquiv e N.1, (mapLinearEquiv_mem_chart_iff e).mpr N.2⟩
  invFun N' := ⟨mapLinearEquiv e.symm N'.1, by
    have hcomp : e.symm.baseChange R A M' M ∘ (e.baseChange R A M M' ∘ y) = y := by
      funext i
      change e.symm.baseChange R A M' M (e.baseChange R A M M' (y i)) = y i
      exact (e.baseChange R A M M').symm_apply_apply (y i)
    have hmem := (mapLinearEquiv_mem_chart_iff e.symm).mpr N'.2
    rwa [hcomp] at hmem⟩
  left_inv N := Subtype.ext <| by
    change mapLinearEquiv e.symm (mapLinearEquiv e N.1) = N.1
    rw [← mapLinearEquiv_symm_apply]
    exact (mapLinearEquiv e).symm_apply_apply N.1
  right_inv N' := Subtype.ext <| by
    change mapLinearEquiv e (mapLinearEquiv e.symm N'.1) = N'.1
    rw [← mapLinearEquiv_symm_apply]
    exact (mapLinearEquiv e).apply_symm_apply N'.1

/-- The underlying point of `mapLinearEquivChart e y N` is `mapLinearEquiv e N.1`. -/
@[simp]
theorem coe_mapLinearEquivChart_apply (e : M ≃ₗ[R] M') (y : Fin k → A ⊗[R] M) (N : chart A y) :
    (mapLinearEquivChart e y N).1 = mapLinearEquiv e N.1 := by
  rfl

/-- The underlying point of `(mapLinearEquivChart e y).symm N'` is `mapLinearEquiv e.symm N'.1`. -/
@[simp]
theorem coe_mapLinearEquivChart_symm_apply (e : M ≃ₗ[R] M') (y : Fin k → A ⊗[R] M)
    (N' : chart A (e.baseChange R A M M' ∘ y)) :
    ((mapLinearEquivChart e y).symm N').1 = mapLinearEquiv e.symm N'.1 := by
  rfl

/-- The chart bijection on base-changed standard charts
`chart A (fun i ↦ 1 ⊗ₜ x i) ≃ chart A (fun i ↦ 1 ⊗ₜ e (x i))` induced by `mapLinearEquiv e`. -/
noncomputable def mapLinearEquivTmulChart (e : M ≃ₗ[R] M') (x : Fin k → M) :
    chart A (fun i ↦ (1 : A) ⊗ₜ[R] x i) ≃ chart A (fun i ↦ (1 : A) ⊗ₜ[R] e (x i)) where
  toFun N := ⟨mapLinearEquiv e N.1, (mapLinearEquiv_mem_chart_tmul_iff e).mpr N.2⟩
  invFun N' := ⟨mapLinearEquiv e.symm N'.1, by
    have hcomp : (fun i ↦ (1 : A) ⊗ₜ[R] e.symm (e (x i))) = fun i ↦ (1 : A) ⊗ₜ[R] x i := by
      funext i
      rw [e.symm_apply_apply]
    have hmem := (mapLinearEquiv_mem_chart_tmul_iff e.symm).mpr N'.2
    rwa [hcomp] at hmem⟩
  left_inv N := Subtype.ext <| by
    change mapLinearEquiv e.symm (mapLinearEquiv e N.1) = N.1
    rw [← mapLinearEquiv_symm_apply]
    exact (mapLinearEquiv e).symm_apply_apply N.1
  right_inv N' := Subtype.ext <| by
    change mapLinearEquiv e (mapLinearEquiv e.symm N'.1) = N'.1
    rw [← mapLinearEquiv_symm_apply]
    exact (mapLinearEquiv e).apply_symm_apply N'.1

/-- The underlying point of `mapLinearEquivTmulChart e x N` is `mapLinearEquiv e N.1`. -/
@[simp]
theorem coe_mapLinearEquivTmulChart_apply (e : M ≃ₗ[R] M') (x : Fin k → M)
    (N : chart A (fun i ↦ (1 : A) ⊗ₜ[R] x i)) :
    (mapLinearEquivTmulChart e x N).1 = mapLinearEquiv e N.1 := by
  rfl

/-- The underlying point of `(mapLinearEquivTmulChart e x).symm N'` is
`mapLinearEquiv e.symm N'.1`. -/
@[simp]
theorem coe_mapLinearEquivTmulChart_symm_apply (e : M ≃ₗ[R] M') (x : Fin k → M)
    (N' : chart A (fun i ↦ (1 : A) ⊗ₜ[R] e (x i))) :
    ((mapLinearEquivTmulChart e x).symm N').1 = mapLinearEquiv e.symm N'.1 := by
  rfl

/-- Precomposing the chart coordinate map of `mapLinearEquivChart e y N` with
`e.toLinearMap.baseChange A` recovers the chart coordinate map of `N`. -/
@[simp]
theorem chartEquiv_comp_mapLinearEquiv_simp (e : M ≃ₗ[R] M') (y : Fin k → A ⊗[R] M)
    (N : chart A y) :
    (chartEquiv A (e.baseChange R A M M' ∘ y) (mapLinearEquivChart e y N)).1 ∘ₗ
      e.toLinearMap.baseChange A = (chartEquiv A y N).1 := by
  have hEq : mapLinearEquivChart e y N = grassmannianCongrChart (e.baseChange R A M M') y N :=
    Subtype.ext (mapLinearEquiv_eq_grassmannianCongr e N.1)
  rw [hEq]
  exact chartEquiv_comp_grassmannianCongr_simp (e.baseChange R A M M') y N

/-- Pointwise evaluation form of `chartEquiv_comp_mapLinearEquiv_simp`. -/
@[simp]
theorem chartEquiv_comp_mapLinearEquiv_apply (e : M ≃ₗ[R] M') (y : Fin k → A ⊗[R] M)
    (N : chart A y) (z : A ⊗[R] M) :
    (chartEquiv A (e.baseChange R A M M' ∘ y) (mapLinearEquivChart e y N)).1
        (e.baseChange R A M M' z) = (chartEquiv A y N).1 z :=
  LinearMap.congr_fun (chartEquiv_comp_mapLinearEquiv_simp e y N) z

/-- Precomposing the chart coordinate map of `mapLinearEquivTmulChart e x N` with
`e.toLinearMap.baseChange A` recovers the chart coordinate map of `N`. -/
@[simp]
theorem chartEquiv_comp_mapLinearEquiv_tmul_simp (e : M ≃ₗ[R] M') (x : Fin k → M)
    (N : chart A (fun i ↦ (1 : A) ⊗ₜ[R] x i)) :
    (chartEquiv A (fun i ↦ (1 : A) ⊗ₜ[R] e (x i)) (mapLinearEquivTmulChart e x N)).1 ∘ₗ
      e.toLinearMap.baseChange A =
      (chartEquiv A (fun i ↦ (1 : A) ⊗ₜ[R] x i) N).1 := by
  let φ : {φ : A ⊗[R] M →ₗ[A] Fin k → A // ∀ i, φ ((1 : A) ⊗ₜ[R] x i) = Pi.single i 1} :=
    ⟨(chartEquiv A (fun i ↦ (1 : A) ⊗ₜ[R] e (x i)) (mapLinearEquivTmulChart e x N)).1 ∘ₗ
      e.toLinearMap.baseChange A, fun i ↦ by
        simpa only [LinearMap.coe_comp, Function.comp_apply, LinearMap.baseChange_tmul,
          LinearEquiv.coe_coe] using
          chartEquiv_apply_apply_self (fun j ↦ (1 : A) ⊗ₜ[R] e (x j))
            (mapLinearEquivTmulChart e x N) i⟩
  have hsub : (chartEquiv A (fun i ↦ (1 : A) ⊗ₜ[R] x i)).symm φ = N := by
    apply Subtype.ext
    apply Module.Grassmannian.ext
    rw [toSubmodule_chartEquiv_symm_apply]
    change LinearMap.ker ((chartEquiv A (fun i ↦ (1 : A) ⊗ₜ[R] e (x i))
      (mapLinearEquivTmulChart e x N)).1 ∘ₗ (e.baseChange R A M M').toLinearMap) =
      N.1.toSubmodule
    rw [LinearMap.ker_comp, ker_chartEquiv_apply, coe_mapLinearEquivTmulChart_apply,
      toSubmodule_mapLinearEquiv,
      Submodule.comap_map_eq_of_injective (e.baseChange R A M M').injective]
  have h := congrArg (chartEquiv A (fun i ↦ (1 : A) ⊗ₜ[R] x i)) hsub
  rw [Equiv.apply_symm_apply] at h
  exact congrArg Subtype.val h

/-- Precomposing the base-change chart coordinate map of `mapLinearEquivTmulChart e x N` with `e`
recovers the base-change chart coordinate map of `N`. -/
@[simp]
theorem chartBaseChangeEquiv_comp_mapLinearEquiv_simp (e : M ≃ₗ[R] M') (x : Fin k → M)
    (N : chart A (fun i ↦ (1 : A) ⊗ₜ[R] x i)) :
    (chartBaseChangeEquiv R A (e ∘ x) (mapLinearEquivTmulChart e x N)).1 ∘ₗ e.toLinearMap =
      (chartBaseChangeEquiv R A x N).1 := by
  ext m j
  change (chartBaseChangeEquiv R A (e ∘ x) (mapLinearEquivTmulChart e x N)).1 (e m) j =
    (chartBaseChangeEquiv R A x N).1 m j
  rw [chartBaseChangeEquiv_apply_apply, chartBaseChangeEquiv_apply_apply]
  have h := LinearMap.congr_fun (chartEquiv_comp_mapLinearEquiv_tmul_simp e x N) ((1 : A) ⊗ₜ[R] m)
  simpa only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.baseChange_tmul] using congrFun h j

/-- The classifying `R`-algebra homomorphism of `mapLinearEquivTmulChart e x N` is obtained by
precomposing the classifying homomorphism of `N` with `(ChartAlgebra.congrAlgEquiv e x).symm`. -/
theorem chartHomEquiv_symm_mapLinearEquivTmulChart (e : M ≃ₗ[R] M') (x : Fin k → M)
    (N : chart A (fun i ↦ (1 : A) ⊗ₜ[R] x i)) :
    (chartHomEquiv R (e ∘ x) A).symm (mapLinearEquivTmulChart e x N) =
      ((chartHomEquiv R x A).symm N).comp (ChartAlgebra.congrAlgEquiv e x).symm.toAlgHom := by
  apply (chartHomEquiv R (e ∘ x) A).injective
  apply Subtype.ext
  rw [Equiv.apply_symm_apply, coe_mapLinearEquivTmulChart_apply,
    chartHomEquiv_comp_congrAlgEquiv_symm, Equiv.apply_symm_apply]

/-- Compatibility of `chartQuotEquiv` with `mapLinearEquivChart e y`. -/
theorem chartQuotEquiv_mapLinearEquivChart_apply (e : M ≃ₗ[R] M') (y : Fin k → A ⊗[R] M)
    (N : chart A y) (v : Fin k → A) :
    chartQuotEquiv (mapLinearEquivChart e y N) v =
      Submodule.Quotient.equiv N.1.toSubmodule (mapLinearEquivChart e y N).1.toSubmodule
        (e.baseChange R A M M')
        (by rw [coe_mapLinearEquivChart_apply, toSubmodule_mapLinearEquiv])
        (chartQuotEquiv N v) := by
  rw [chartQuotEquiv_apply, chartQuotEquiv_apply, Submodule.Quotient.equiv_apply,
    linearCombination_comp_linearEquiv, Submodule.mapQ_apply]
  rfl

/-- `chartProj` commutes with `e.baseChange R A M M'` under `mapLinearEquivChart`. -/
theorem chartProj_mapLinearEquivChart_apply (e : M ≃ₗ[R] M') (y : Fin k → A ⊗[R] M)
    (N : chart A y) (z : A ⊗[R] M) :
    chartProj (mapLinearEquivChart e y N) (e.baseChange R A M M' z) =
      e.baseChange R A M M' (chartProj N z) := by
  rw [chartProj_apply, chartEquiv_comp_mapLinearEquiv_apply,
    linearCombination_comp_linearEquiv, chartProj_apply]

/-- Direct-sum splitting transport across `mapLinearEquivChart e y`. -/
theorem chartSplittingEquiv_mapLinearEquivChart (e : M ≃ₗ[R] M') (y : Fin k → A ⊗[R] M)
    (N : chart A y) (z : A ⊗[R] M) :
    chartSplittingEquiv (mapLinearEquivChart e y N) (e.baseChange R A M M' z) =
      (⟨e.baseChange R A M M' (chartSplittingEquiv N z).1.1, by
        rw [coe_mapLinearEquivChart_apply, toSubmodule_mapLinearEquiv]
        exact Submodule.mem_map_of_mem (chartSplittingEquiv N z).1.2⟩,
        (chartSplittingEquiv N z).2) := by
  apply Prod.ext
  · apply Subtype.ext
    dsimp only
    rw [chartSplittingEquiv_apply_fst, chartSplittingEquiv_apply_fst,
      chartProj_mapLinearEquivChart_apply, map_sub]
  · rw [chartSplittingEquiv_apply_snd, chartSplittingEquiv_apply_snd,
      chartEquiv_comp_mapLinearEquiv_apply]

end BaseChangeTransport

end LinearEquivTransport

/-! ### 3. Scheme functoriality, chart-cover extensionality, and explicit witness -/

section SchemeAndWitness

universe u

variable {R M M' : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] {k : ℕ}

/-- Two scheme morphisms out of `scheme R M k` coincide if and only if their pullbacks along
`toSchemeHom N.1` agree for every standard chart point `N` over every `R`-algebra `A`. -/
theorem scheme_hom_ext_iff_chart {X : Scheme.{u}} {f g : scheme R M k ⟶ X} :
    f = g ↔
      ∀ (x : Fin k → M) (A : Type u) [CommRing A] [Algebra R A]
        (N : chart A (fun i ↦ (1 : A) ⊗ₜ[R] x i)),
        toSchemeHom N.1 ≫ f = toSchemeHom N.1 ≫ g := by
  constructor
  · rintro rfl _ _ _ _ _
    rfl
  · intro h
    apply scheme_hom_ext
    intro x
    rw [← toSchemeHom_chartHomEquiv_id x]
    exact h x (ChartAlgebra R x)
      (chartHomEquiv R x (ChartAlgebra R x) (AlgHom.id R (ChartAlgebra R x)))

/-- The classifying scheme morphism of `mapLinearEquivTmulChart e x N` factors through
`schemeCongrHom k e`. -/
theorem toSchemeHom_mapLinearEquivTmulChart (e : M ≃ₗ[R] M') (x : Fin k → M)
    {A : Type u} [CommRing A] [Algebra R A] (N : chart A (fun i ↦ (1 : A) ⊗ₜ[R] x i)) :
    toSchemeHom (mapLinearEquivTmulChart e x N).1 = toSchemeHom N.1 ≫ schemeCongrHom k e := by
  rw [coe_mapLinearEquivTmulChart_apply, toSchemeHom_schemeCongrHom]

/-- `schemeCongrHom k e` is uniquely characterized among scheme morphisms
`scheme R M k ⟶ scheme R M' k` by its action on all standard chart points. -/
theorem schemeCongrHom_eq_of_chart (e : M ≃ₗ[R] M') {f : scheme R M k ⟶ scheme R M' k}
    (hf : ∀ (x : Fin k → M) (A : Type u) [CommRing A] [Algebra R A]
      (N : chart A (fun i ↦ (1 : A) ⊗ₜ[R] x i)),
      toSchemeHom N.1 ≫ f = toSchemeHom (mapLinearEquivTmulChart e x N).1) :
    f = schemeCongrHom k e := by
  rw [scheme_hom_ext_iff_chart]
  intro x A _ _ N
  rw [hf x A N, toSchemeHom_mapLinearEquivTmulChart]

/-- Explicit non-degenerate witness over `ℤ` in `Fin 3 → ℤ`: exhibits a chart tuple
`x : Fin 1 → (Fin 3 → ℤ)`, a non-trivial chart point `N : chart ℤ x` with `N.1.toSubmodule ≠ ⊥`
and `N.1.toSubmodule ≠ ⊤`, complementarity and projectivity of both summands, explicit direct-sum
splitting of `![5, 1, 3]`, and non-trivial transport under the coordinate swap `0 ↔ 1`. -/
theorem chart_projectiveComplement_witness :
    let e : (Fin 3 → ℤ) ≃ₗ[ℤ] (Fin 3 → ℤ) :=
      LinearEquiv.funCongrLeft ℤ ℤ (Equiv.swap (0 : Fin 3) 1)
    let x : Fin 1 → (Fin 3 → ℤ) := fun _ ↦ Pi.single (0 : Fin 3) (1 : ℤ)
    ∃ N : chart ℤ x,
      N.1.toSubmodule ≠ ⊥ ∧
      N.1.toSubmodule ≠ ⊤ ∧
      IsCompl N.1.toSubmodule (Submodule.span ℤ (Set.range x)) ∧
      Module.Projective ℤ N.1.toSubmodule ∧
      Module.Projective ℤ (Submodule.span ℤ (Set.range x)) ∧
      ((chartSplittingEquiv N (![5, 1, 3] : Fin 3 → ℤ)).1 : Fin 3 → ℤ) = ![-2, 1, 3] ∧
      (chartSplittingEquiv N (![5, 1, 3] : Fin 3 → ℤ)).2 = (fun _ ↦ (7 : ℤ)) ∧
      (grassmannianCongrChart e x N).1 ≠ N.1 ∧
      (chartEquiv ℤ (e ∘ x) (grassmannianCongrChart e x N)).1 ∘ₗ e.toLinearMap =
        (chartEquiv ℤ x N).1 := by
  intro e x
  let φ : (Fin 3 → ℤ) →ₗ[ℤ] (Fin 1 → ℤ) :=
    { toFun := fun v _ ↦ v 0 + 2 * v 1
      map_add' := fun u v ↦ by ext _; simp; ring
      map_smul' := fun r v ↦ by ext _; simp; ring }
  have hφ : ∀ i : Fin 1, φ (x i) = Pi.single i 1 := fun i ↦ by
    fin_cases i
    ext j
    fin_cases j
    simp [φ, x]
  let N : chart ℤ x := (chartEquiv ℤ x).symm ⟨φ, hφ⟩
  have hNker : N.1.toSubmodule = LinearMap.ker φ := toSubmodule_chartEquiv_symm_apply x ⟨φ, hφ⟩
  have hNmap : (chartEquiv ℤ x N).1 = φ := by
    have h := (chartEquiv ℤ x).apply_symm_apply ⟨φ, hφ⟩
    exact congrArg Subtype.val h
  refine ⟨N, ?_, ?_, isCompl_chart_span N, projective_toSubmodule_of_projective N.1,
    projective_chart_span N, ?_, ?_, ?_, chartEquiv_comp_grassmannianCongr_simp e x N⟩
  · intro hbot
    have hmem : (![-2, 1, 0] : Fin 3 → ℤ) ∈ N.1.toSubmodule := by
      rw [hNker, LinearMap.mem_ker]
      ext j
      simp [φ]
    rw [hbot, Submodule.mem_bot] at hmem
    have h1 : (![-2, 1, 0] : Fin 3 → ℤ) 1 = 0 := congrFun hmem 1
    norm_num at h1
  · intro htop
    have hmem : (Pi.single (0 : Fin 3) (1 : ℤ) : Fin 3 → ℤ) ∈ N.1.toSubmodule := by
      rw [htop]
      trivial
    rw [hNker, LinearMap.mem_ker] at hmem
    have h0 : φ (Pi.single (0 : Fin 3) (1 : ℤ)) 0 = 0 := congrFun hmem 0
    simp [φ] at h0
  · rw [chartSplittingEquiv_apply_fst, chartProj_apply, hNmap, Fintype.linearCombination_apply]
    ext i
    fin_cases i <;> simp [φ, x]
  · rw [chartSplittingEquiv_apply_snd, hNmap]
    ext j
    simp [φ]
  · intro heq
    have hmem : (![-2, 1, 0] : Fin 3 → ℤ) ∈ N.1.toSubmodule := by
      rw [hNker, LinearMap.mem_ker]
      ext j
      simp [φ]
    have hmem' : e (![-2, 1, 0] : Fin 3 → ℤ) ∈ N.1.toSubmodule := by
      rw [← heq, coe_grassmannianCongrChart_apply,
        LinearEquiv.toSubmodule_grassmannianCongr_apply]
      exact Submodule.mem_map_of_mem hmem
    rw [hNker, LinearMap.mem_ker] at hmem'
    have h0 : φ (e (![-2, 1, 0] : Fin 3 → ℤ)) 0 = 0 := congrFun hmem' 0
    have he0 : e (![-2, 1, 0] : Fin 3 → ℤ) 0 = 1 := by
      simp [e, LinearEquiv.funCongrLeft_apply]
    have he1 : e (![-2, 1, 0] : Fin 3 → ℤ) 1 = -2 := by
      simp [e, LinearEquiv.funCongrLeft_apply]
    have hcalc : φ (e (![-2, 1, 0] : Fin 3 → ℤ)) 0 = -3 := by
      change e (![-2, 1, 0] : Fin 3 → ℤ) 0 + 2 * e (![-2, 1, 0] : Fin 3 → ℤ) 1 = -3
      rw [he0, he1]
      norm_num
    rw [hcalc] at h0
    norm_num at h0

end SchemeAndWitness

end AlgebraicGeometry.TildePowerGrassChartInterop
