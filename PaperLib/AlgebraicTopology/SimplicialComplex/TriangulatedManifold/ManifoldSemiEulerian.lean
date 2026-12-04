module

public import PaperLib.AlgebraicTopology.SimplicialComplex.TriangulatedManifold.CombinatorialBoundary
public import PaperLib.AlgebraicTopology.SimplicialComplex.TriangulatedManifold.LinkHomology
public import PaperLib.AlgebraicTopology.SimplicialComplex.TriangulatedManifold.SemiEulerian

import Mathlib.Geometry.Manifold.Instances.Sphere
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Pure
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.BoundarySphere

/-!
# Semi-Eulerian Structure and Boundary Reciprocity for Triangulated and Combinatorial Manifolds

Bridge uniting the enumerative Dehn--Sommerville theory of semi-Eulerian complexes, the face-link
and pseudomanifold boundary theory of combinatorial manifolds, and the Galewski--Stern link
homology of triangulated manifolds under standard Lean axioms:
- every finite triangulation of a closed topological $d$-manifold (or division-ring local homology
  $d$-manifold) is semi-Eulerian of dimension $d$, forcing $\chi(K) = \chi(M) = 0$ in odd
  dimension $d$;
- every finite closed combinatorial $d$-manifold ($\partial_d K = \bot$) is semi-Eulerian of
  dimension $d$, and for $d \ge 1$ the boundary $\partial_d K$ of any finite combinatorial
  $d$-manifold is semi-Eulerian of dimension $d - 1$, forcing $\chi(\partial_d K) = 0$ for all
  even $d \in \mathbb{N}$;
- every finite combinatorial $d$-manifold ($d \in \mathbb{N}$) satisfies Grünbaum--Macdonald
  boundary polynomial reciprocity relative to $\partial_d K$.

## Main results

Inside `PaperLib.AbstractSimplicialComplex`:

- `isSemiEulerian_of_isLocalHomologyManifoldAt`, `isSemiEulerian_of_homeomorph_chartedSpace`,
  `toPreAbstractSimplicialComplex_isSemiEulerian_of_homeomorph_chartedSpace`,
  `eulerChar_eq_zero_of_homeomorph_chartedSpace_of_odd`:
  semi-Eulerian structure and odd-dimensional Euler vanishing for triangulated manifolds.

Inside `PaperLib.TopologicalSpace`:

- `eulerChar_eq_zero_of_homeomorph_chartedSpace_of_odd`:
  topological odd-dimensional Euler vanishing for finite-triangulated manifolds.

Inside `PaperLib.PreAbstractSimplicialComplex`:

- `IsCombinatorialManifold.isSemiEulerian_of_pseudomanifoldBoundary_eq_bot`,
  `IsCombinatorialManifold.isSemiEulerian_pseudomanifoldBoundary`,
  `IsCombinatorialManifold.eulerChar_pseudomanifoldBoundary_eq_zero_of_even`:
  semi-Eulerian structure of closed combinatorial manifolds and manifold boundaries, with
  even-dimensional boundary Euler vanishing.
- `IsCombinatorialManifold.sum_faceCount_neg_one_sub_X_pow`:
  Grünbaum--Macdonald boundary polynomial reciprocity for finite combinatorial $d$-manifolds.

## References

* V. Klee, *A Combinatorial Analogue of Poincaré's Duality Theorem*, Canadian Journal of
  Mathematics (1964), DOI: `10.4153/cjm-1964-053-0`.
* D. E. Galewski and R. J. Stern, *Classification of Simplicial Triangulations of Topological
  Manifolds*, Annals of Mathematics 111 (1980), no. 1, 1--34, DOI: `10.2307/1971215`.
* I. Novik and E. Swartz, *Applications of Klee's Dehn--Sommerville Relations*, Discrete &
  Computational Geometry (2009), DOI: `10.1007/s00454-009-9187-x`.

## Tags

simplicial complex, triangulated manifold, combinatorial manifold, semi-Eulerian complex,
pseudomanifold boundary, Dehn-Sommerville relations, Euler characteristic
-/

public section

noncomputable section

open CategoryTheory Limits Module

universe w

/-! ### 1. Triangulated manifolds are semi-Eulerian and vanish in odd dimension -/

section TriangulatedManifoldsSection

open AbstractSimplicialComplex
open PaperLib.TopologicalSpace

namespace PaperLib.AbstractSimplicialComplex

section TriangulatedManifolds

/-- Every finite simplicial complex whose realization satisfies `IsLocalHomologyManifoldAt` of
dimension `d` over a division ring `𝔽` is semi-Eulerian of dimension `d`. -/
theorem isSemiEulerian_of_isLocalHomologyManifoldAt {𝔽 : Type w} [DivisionRing 𝔽] {d : ℕ}
    {ι : Type w} [DecidableEq ι] {K : AbstractSimplicialComplex ι} (hfin : K.faces.Finite)
    (hK : ∀ x : Realization K,
      IsLocalHomologyManifoldAt (ModuleCat.of 𝔽 𝔽) d (Realization K) x) :
    IsSemiEulerian K d := by
  let M𝔽 := ModuleCat.of 𝔽 𝔽
  have hnotZero : ¬ IsZero M𝔽 :=
    fun hz ↦ zero_ne_one ((ModuleCat.subsingleton_of_isZero hz).elim (0 : 𝔽) 1)
  have hpure := isPure_of_isLocalHomologyManifoldAt hnotZero hfin hK
  refine isSemiEulerian_iff.mpr ⟨hfin, hpure, fun n σ hσ hcard ↦ ?_⟩
  have hle : n ≤ d := by have := hpure.card_le hσ; omega
  rcases lt_or_eq_of_le hle with hn | rfl
  · let L := PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex σ
    let A := PaperLib.PreAbstractSimplicialComplex.activeComplex L
    have : Finite (TauCeti.SetLike.Face A) :=
      PaperLib.PreAbstractSimplicialComplex.finite_faces_activeComplex
        (hfin.subset PreAbstractSimplicialComplex.link_le)
    have hfinSupp (a : ℕ) (b : ℤ) :
        (Function.support fun q : ℕ ↦ if q = a then b else 0).Finite :=
      (Set.finite_singleton a).subset fun q hq ↦ by_contra fun hqa ↦ hq (ite_eq_right hqa)
    rw [← PaperLib.PreAbstractSimplicialComplex.eulerChar_activeComplex L,
      ← eulerChar_realization_eq_eulerChar A,
      TauCeti.eulerChar_eq_finsum_finrank_singularHomology (Realization A) 𝔽]
    have hterm (q : ℕ) : (-1 : ℤ) ^ q * ↑(finrank 𝔽
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} 𝔽) q).obj M𝔽).obj
          (TopCat.of (Realization A)))) =
        (if q = d - n - 1 then (-1 : ℤ) ^ (d - n - 1) else 0) + (if q = 0 then 1 else 0) := by
      rw [(singularHomologyLinkIsoSphere hnotZero hfin hK hσ hcard hn q).toLinearEquiv.finrank_eq,
        ModuleCat.finrank_singularHomology_sphere M𝔽 (d - n - 1) q,
        show finrank 𝔽 M𝔽 = 1 from Module.finrank_self 𝔽]
      by_cases h1 : q = d - n - 1 <;> by_cases h2 : q = 0
      · subst h2; rw [← h1]; norm_num
      · subst h1; simp [h2]
      · subst h2; simp [h1]
      · simp [h1, h2]
    rw [finsum_congr hterm, finsum_add_distrib (hfinSupp (d - n - 1) _) (hfinSupp 0 1),
      finsum_eq_single _ (d - n - 1) fun q hq ↦ ite_eq_right hq,
      finsum_eq_single _ 0 fun q hq ↦ ite_eq_right hq]
    simp only [↓reduceIte]
    rw [show d + n = (d - n - 1) + 2 * n + 1 by omega, pow_add, pow_add, pow_mul]
    norm_num
    ring
  · rw [(hpure.link_eq_bot_iff hσ).mpr hcard, PreAbstractSimplicialComplex.eulerChar_bot,
      show n + n = 2 * n by omega, pow_mul]
    norm_num

/-- Every finite simplicial complex whose realization is homeomorphic to a topological `d`-manifold
without boundary is semi-Eulerian of dimension `d`. -/
theorem isSemiEulerian_of_homeomorph_chartedSpace {d : ℕ} {ι : Type w} [DecidableEq ι]
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    {K : AbstractSimplicialComplex ι} (hfin : K.faces.Finite) (e : Realization K ≃ₜ M) :
    IsSemiEulerian K d :=
  isSemiEulerian_iff.mpr ⟨hfin, isPure_of_homeomorph_chartedSpace hfin e,
    fun _ _ hσ hc ↦ eulerChar_link_of_homeomorph_chartedSpace hfin e hσ hc⟩

/-- Precomplex form of `isSemiEulerian_of_homeomorph_chartedSpace`: the underlying precomplex of a
finite triangulation of a topological `d`-manifold without boundary is semi-Eulerian of dimension
`d`. -/
theorem toPreAbstractSimplicialComplex_isSemiEulerian_of_homeomorph_chartedSpace {d : ℕ}
    {ι : Type w} [DecidableEq ι] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] {K : AbstractSimplicialComplex ι}
    (hfin : K.faces.Finite) (e : Realization K ≃ₜ M) :
    PaperLib.PreAbstractSimplicialComplex.IsSemiEulerian K.toPreAbstractSimplicialComplex d :=
  (toPreAbstractSimplicialComplex_isSemiEulerian K d).mpr
    (isSemiEulerian_of_homeomorph_chartedSpace hfin e)

/-- Combinatorial Poincaré Euler vanishing for triangulated odd-dimensional manifolds: if `K` has
finitely many faces, `Realization K ≃ₜ M` for a topological `d`-manifold `M` without boundary, and
`d` is odd, then `K.eulerChar = 0`. -/
theorem eulerChar_eq_zero_of_homeomorph_chartedSpace_of_odd {d : ℕ} {ι : Type w}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    {K : AbstractSimplicialComplex ι} (hfin : K.faces.Finite) (e : Realization K ≃ₜ M)
    (hd : Odd d) : K.eulerChar = 0 := by
  classical
  rw [← toPreAbstractSimplicialComplex_eulerChar]
  exact PaperLib.PreAbstractSimplicialComplex.IsSemiEulerian.eulerChar_eq_zero_of_odd
    (toPreAbstractSimplicialComplex_isSemiEulerian_of_homeomorph_chartedSpace hfin e) hd

end TriangulatedManifolds

end PaperLib.AbstractSimplicialComplex

end TriangulatedManifoldsSection

namespace PaperLib.TopologicalSpace

/-- Odd-dimensional topological manifolds without boundary admitting a finite simplicial
triangulation have topological Euler characteristic `0`. -/
theorem eulerChar_eq_zero_of_homeomorph_chartedSpace_of_odd {d : ℕ} {ι M : Type w}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [TauCeti.FiniteCWType M]
    {K : AbstractSimplicialComplex ι} (hfin : K.faces.Finite)
    (e : AbstractSimplicialComplex.Realization K ≃ₜ M) (hd : Odd d) :
    TauCeti.eulerChar M = 0 := by
  have : Finite (TauCeti.SetLike.Face K) := hfin
  rw [← e.eulerChar_eq, AbstractSimplicialComplex.eulerChar_realization_eq_eulerChar K]
  exact PaperLib.AbstractSimplicialComplex.eulerChar_eq_zero_of_homeomorph_chartedSpace_of_odd
    hfin e hd

end PaperLib.TopologicalSpace

/-! ### 2. Semi-Eulerian structure and boundary reciprocity for combinatorial manifolds -/

section CombinatorialManifoldsSection

open PreAbstractSimplicialComplex

namespace PaperLib.PreAbstractSimplicialComplex

section CombinatorialManifolds

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- Every finite combinatorial `d`-manifold with empty pseudomanifold boundary (`∂_d K = ⊥`) is
semi-Eulerian of dimension `d`. -/
theorem IsCombinatorialManifold.isSemiEulerian_of_pseudomanifoldBoundary_eq_bot
    (hM : K.IsCombinatorialManifold d) (hfin : K.faces.Finite)
    (hbdry : K.pseudomanifoldBoundary d = ⊥) : IsSemiEulerian K d := by
  refine isSemiEulerian_iff.mpr ⟨hfin, hM.isPure, fun n σ hσ hcard ↦ ?_⟩
  have hle : n ≤ d := by have := hM.isPure.card_le hσ; omega
  rcases eq_or_lt_of_le hle with rfl | hn
  · rw [(hM.isPure.link_eq_bot_iff hσ).mpr hcard, eulerChar_bot,
      show n + n = 2 * n by omega, pow_mul]
    norm_num
  · have hnot : σ ∉ K.pseudomanifoldBoundary d := fun h ↦ (hbdry ▸ h : σ ∈ (⊥ : _))
    have hs : IsCombinatorialSphere (link K σ) (d - σ.card) :=
      (IsCombinatorialManifold.notMem_pseudomanifoldBoundary_iff_isCombinatorialSphere_link
        hM (by omega) hσ (by omega)).mp hnot
    rw [IsCombinatorialSphere.eulerChar_eq hs,
      show d + n = (d - σ.card) + 2 * n + 1 by omega, pow_add, pow_add, pow_mul]
    norm_num

/-- For `1 ≤ d`, the pseudomanifold boundary `∂_d K` of any finite combinatorial `d`-manifold `K`
is semi-Eulerian of dimension `d - 1`. -/
theorem IsCombinatorialManifold.isSemiEulerian_pseudomanifoldBoundary
    (hM : K.IsCombinatorialManifold d) (hfin : K.faces.Finite) (hd : 1 ≤ d) :
    IsSemiEulerian (K.pseudomanifoldBoundary d) (d - 1) :=
  IsCombinatorialManifold.isSemiEulerian_of_pseudomanifoldBoundary_eq_bot
    (IsCombinatorialManifold.isCombinatorialManifold_pseudomanifoldBoundary hM hd)
    (hfin.subset (pseudomanifoldBoundary_le K d))
    (IsCombinatorialManifold.pseudomanifoldBoundary_pseudomanifoldBoundary hM hd)

/-- For any finite combinatorial `d`-manifold `K` of even dimension `d` (including `d = 0`), its
pseudomanifold boundary `∂_d K` has Euler characteristic `0`. -/
theorem IsCombinatorialManifold.eulerChar_pseudomanifoldBoundary_eq_zero_of_even
    (hM : K.IsCombinatorialManifold d) (hfin : K.faces.Finite) (hd : Even d) :
    (K.pseudomanifoldBoundary d).eulerChar = 0 := by
  rcases eq_or_ne d 0 with rfl | hd0
  · have hbot : K.pseudomanifoldBoundary 0 = ⊥ :=
      pseudomanifoldBoundary_eq_bot_iff.mpr fun ρ hρ ↦
        not_isRidge_zero K ρ (isBoundaryRidge_iff.mp hρ).1
    rw [hbot, eulerChar_bot]
  · obtain ⟨k, rfl⟩ := hd
    have hd1 : 1 ≤ k + k := Nat.pos_of_ne_zero hd0
    have hodd : Odd (k + k - 1) := ⟨k - 1, by omega⟩
    exact IsSemiEulerian.eulerChar_eq_zero_of_odd
      (IsCombinatorialManifold.isSemiEulerian_pseudomanifoldBoundary hM hfin hd1) hodd

/-- Grünbaum--Macdonald boundary polynomial reciprocity for any finite combinatorial `d`-manifold
`K` (`d ∈ ℕ`):
`∑_{n = 0}^d f_n(K) (-1 - X)^{n + 1} = -χ(K) - (-1)^d ∑_{n = 0}^d (f_n(K) - f_n(∂_d K)) X^{n + 1}`.
-/
theorem IsCombinatorialManifold.sum_faceCount_neg_one_sub_X_pow
    (hM : K.IsCombinatorialManifold d) (hfin : K.faces.Finite) :
    ∑ n ∈ Finset.range (d + 1),
        Polynomial.C (K.faceCount n : ℤ) * (-1 - Polynomial.X) ^ (n + 1) =
      Polynomial.C (-K.eulerChar) -
        Polynomial.C ((-1 : ℤ) ^ d) *
          ∑ n ∈ Finset.range (d + 1),
            Polynomial.C
              ((K.faceCount n : ℤ) - ((K.pseudomanifoldBoundary d).faceCount n : ℤ)) *
              Polynomial.X ^ (n + 1) := by
  refine sum_faceCount_neg_one_sub_X_pow_of_boundary_links hfin
    (fun _ hσ ↦ hM.isPure.card_le hσ) (pseudomanifoldBoundary_le K d)
    (fun σ hσB ↦ ?_) (fun σ hσK hnot ↦ ?_)
  · rcases eq_or_ne d 0 with rfl | hd0
    · exact False.elim ((pseudomanifoldBoundary_eq_bot_iff.mpr fun ρ hρ ↦
        not_isRidge_zero K ρ (isBoundaryRidge_iff.mp hρ).1) ▸ hσB : σ ∈ (⊥ : _))
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      have hcard : σ.card ≤ d := by
        have := (isPure_pseudomanifoldBoundary K hd1).card_le hσB; omega
      exact IsCombinatorialBall.eulerChar_eq_one
        ((IsCombinatorialManifold.mem_pseudomanifoldBoundary_iff_isCombinatorialBall_link
          hM hd1 (pseudomanifoldBoundary_le K d hσB) hcard).mp hσB)
  · have hle : σ.card ≤ d + 1 := hM.isPure.card_le hσK
    rcases eq_or_lt_of_le hle with htop | hlt
    · rw [(hM.isPure.link_eq_bot_iff hσK).mpr htop, eulerChar_bot, htop, Nat.sub_self, pow_zero,
        sub_zero]
    · have hpos : 1 ≤ σ.card := Finset.card_pos.mpr (K.isRelLowerSet_faces hσK).1
      have hs : IsCombinatorialSphere (link K σ) (d - σ.card) :=
        (IsCombinatorialManifold.notMem_pseudomanifoldBoundary_iff_isCombinatorialSphere_link
          hM (by omega) hσK (by omega)).mp hnot
      rw [IsCombinatorialSphere.eulerChar_eq hs,
        show d + 1 - σ.card = (d - σ.card) + 1 by omega, pow_succ]
      ring

end CombinatorialManifolds

end PaperLib.PreAbstractSimplicialComplex

end CombinatorialManifoldsSection

/-! ### 3. Concrete `[Nontrivial]` witnesses -/

section WitnessesSection

open AbstractSimplicialComplex

namespace PaperLib.AbstractSimplicialComplex

/-- Non-vacuity `[Nontrivial]` witness for triangulated manifolds: `standardSuccSimplexBoundary 2`
triangulates the charted `2`-sphere as a semi-Eulerian complex of dimension `2`, while
`standardSuccSimplexBoundary 1` triangulates the charted `1`-sphere with odd-dimensional vanishing
`eulerChar = 0`. -/
private theorem exists_nontrivial_semiEulerian_chartedSpace_witness :
    ∃ (K₂ : AbstractSimplicialComplex (Fin 4)) (M₂ : Type) (_ : TopologicalSpace M₂)
      (_ : Nontrivial M₂) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) M₂)
      (_ : Realization K₂ ≃ₜ M₂) (K₁ : AbstractSimplicialComplex (Fin 3)) (M₁ : Type)
      (_ : TopologicalSpace M₁) (_ : Nontrivial M₁)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) M₁) (_ : TauCeti.FiniteCWType M₁)
      (_ : Realization K₁ ≃ₜ M₁),
      IsSemiEulerian K₂ 2 ∧ IsSemiEulerian K₁ 1 ∧ K₁.eulerChar = 0 ∧
        TauCeti.eulerChar M₁ = 0 := by
  let _ : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let _ : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let e₂ := realizationStandardSuccSimplexBoundaryHomeomorphSphere 2
  let e₁ := realizationStandardSuccSimplexBoundaryHomeomorphSphere 1
  have : Nontrivial (Realization (standardSuccSimplexBoundary 2)) :=
    ⟨⟨vertex _ 0, vertex _ 1, fun h ↦ by simpa using vertex_injective _ h⟩⟩
  have : Nontrivial (Realization (standardSuccSimplexBoundary 1)) :=
    ⟨⟨vertex _ 0, vertex _ 1, fun h ↦ by simpa using vertex_injective _ h⟩⟩
  have : Nontrivial (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := e₂.symm.nontrivial
  have : Nontrivial (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := e₁.symm.nontrivial
  have : Finite (TauCeti.SetLike.Face (standardSuccSimplexBoundary 1)) := Set.toFinite _
  let _ : TauCeti.FiniteCWType (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    e₁.symm.finiteCWType
  exact ⟨standardSuccSimplexBoundary 2, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    inferInstance, inferInstance, inferInstance, e₂,
    standardSuccSimplexBoundary 1, Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
    inferInstance, inferInstance, inferInstance, inferInstance, e₁,
    isSemiEulerian_of_homeomorph_chartedSpace (Set.toFinite _) e₂,
    isSemiEulerian_of_homeomorph_chartedSpace (Set.toFinite _) e₁,
    eulerChar_eq_zero_of_homeomorph_chartedSpace_of_odd (Set.toFinite _) e₁ odd_one,
    PaperLib.TopologicalSpace.eulerChar_eq_zero_of_homeomorph_chartedSpace_of_odd
      (Set.toFinite _) e₁ odd_one⟩

end PaperLib.AbstractSimplicialComplex

end WitnessesSection

section CombinatorialWitnessesSection

open PreAbstractSimplicialComplex

namespace PaperLib.PreAbstractSimplicialComplex

/-- Concrete `[Nontrivial]` witness on `Fin 3`: `simplex univ` is a finite combinatorial
`2`-manifold whose nonempty boundary `simplexBoundary univ` is semi-Eulerian of dimension `1` with
Euler characteristic `0`, while `simplexBoundary univ` on `Fin 4` is a closed semi-Eulerian
combinatorial `2`-manifold. -/
private theorem combinatorialManifold_semiEulerian_fin_three_witness :
    let K := simplex (Finset.univ : Finset (Fin 3))
    let S := simplexBoundary (Finset.univ : Finset (Fin 4))
    K.IsCombinatorialManifold 2 ∧
      IsSemiEulerian (K.pseudomanifoldBoundary 2) 1 ∧
      (K.pseudomanifoldBoundary 2).eulerChar = 0 ∧
      S.IsCombinatorialManifold 2 ∧
      IsSemiEulerian S 2 ∧
      ∑ n ∈ Finset.range 3, Polynomial.C (K.faceCount n : ℤ) * (-1 - Polynomial.X) ^ (n + 1) =
        Polynomial.C (-K.eulerChar) -
          Polynomial.C ((-1 : ℤ) ^ 2) *
            ∑ n ∈ Finset.range 3,
              Polynomial.C
                ((K.faceCount n : ℤ) - ((K.pseudomanifoldBoundary 2).faceCount n : ℤ)) *
                Polynomial.X ^ (n + 1) := by
  intro K S
  have hM : K.IsCombinatorialManifold 2 :=
    IsCombinatorialBall.isCombinatorialManifold
      (isCombinatorialBall_simplex (V := Finset.univ) (n := 2) (by decide))
  have hS : IsCombinatorialSphere S 2 := isCombinatorialSphere_simplexBoundary (by decide)
  exact ⟨hM,
    IsCombinatorialManifold.isSemiEulerian_pseudomanifoldBoundary hM (Set.toFinite _) (by decide),
    IsCombinatorialManifold.eulerChar_pseudomanifoldBoundary_eq_zero_of_even hM (Set.toFinite _)
      ⟨1, rfl⟩,
    hS.isCombinatorialManifold,
    IsCombinatorialManifold.isSemiEulerian_of_pseudomanifoldBoundary_eq_bot
      hS.isCombinatorialManifold (Set.toFinite _)
      (isClosedWeakPseudomanifold_iff.mp hS.isClosedWeakPseudomanifold).2,
    IsCombinatorialManifold.sum_faceCount_neg_one_sub_X_pow hM (Set.toFinite _)⟩

end PaperLib.PreAbstractSimplicialComplex

end CombinatorialWitnessesSection
