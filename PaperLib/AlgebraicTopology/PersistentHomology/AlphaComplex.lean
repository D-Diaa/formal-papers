module

public import PaperLib.AlgebraicTopology.PersistentHomology.SimplicialFiltration
public import PaperLib.AlgebraicTopology.SimplicialComplex.ClosedConvexNerve.Homology
public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex
public import PaperLib.AlgebraicTopology.SimplicialComplex.NerveTheorem
public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import Mathlib.Analysis.Convex.Contractible
public import TauCeti.AlgebraicTopology.Singular.Contractible

import Mathlib.Algebra.Field.ULift

/-!
# Voronoi-Clipped Ball Covers, Alpha Complexes, and Acyclicity Above Diameter

This module develops Voronoi-clipped closed balls, Alpha complexes on arbitrary pseudometric
point sets, canonical simplicial inclusions into Čech and Vietoris–Rips complexes, and homological
acyclicity above diameter in unoriented $\mathbb{Z}_2$ simplicial homology.

## Main declarations

- `AbstractSimplicialComplex.alphaCell`, `AbstractSimplicialComplex.alphaComplex`,
  `AbstractSimplicialComplex.iUnion_alphaCell_of_finite`,
  `AbstractSimplicialComplex.alphaComplex_mono`,
  `AbstractSimplicialComplex.alphaComplex_le_cechComplex_of_lt`,
  `AbstractSimplicialComplex.alphaComplex_le_vietorisRipsComplex_of_two_mul_lt`,
  `AbstractSimplicialComplex.alphaComplexInclusion`, `AbstractSimplicialComplex.alphaToCechOfLt`,
  `AbstractSimplicialComplex.alphaToVietorisRipsOfTwoMulLt`: Voronoi-clipped closed ball covers,
  Alpha complexes, and canonical simplicial inclusions into Čech and Vietoris–Rips complexes.
- `PreAbstractSimplicialComplex.zmodTwoChainComplex_d_apply`,
  `PreAbstractSimplicialComplex.subsingleton_zmodTwoHomology_top_succ`,
  `PreAbstractSimplicialComplex.finrank_zmodTwoHomology_top_succ`,
  `AbstractSimplicialComplex.vietorisRipsComplex_eq_top_of_diam_lt`,
  `AbstractSimplicialComplex.finrank_zmodTwoHomology_vietorisRipsComplex_of_diam_lt`,
  `AbstractSimplicialComplex.starConvex_iUnion_closedBall_of_diam_le`,
  `AbstractSimplicialComplex.zmodTwoChainComplexIsoOrdered`,
  `AbstractSimplicialComplex.finrank_zmodTwoHomology_alphaComplex_of_diam_le`: homological
  acyclicity of full complexes, Vietoris–Rips complexes above diameter, and Alpha complexes at
  or above diameter.
-/

@[expose] public section

open CategoryTheory
open scoped Pointwise

universe u

/-! ### 1. Voronoi-Clipped Ball Covers and Alpha Complexes -/

namespace AbstractSimplicialComplex

section AlphaCover

variable {V : Type*} [PseudoMetricSpace V]

/-- The Voronoi-clipped closed ball `closedBall x r ∩ voronoiCell P x` of radius `r` around a site
`x : P` relative to `P : Set V`. -/
def alphaCell (P : Set V) (r : ℝ) (x : P) : Set V :=
  Metric.closedBall (x : V) r ∩ Metric.voronoiCell P x

/-- Definitional unfolding of `AbstractSimplicialComplex.alphaCell`. -/
theorem alphaCell_def (P : Set V) (r : ℝ) (x : P) :
    alphaCell P r x = Metric.closedBall (x : V) r ∩ Metric.voronoiCell P x := rfl

/-- Membership characterization for `AbstractSimplicialComplex.alphaCell`. -/
@[simp, grind =]
theorem mem_alphaCell_iff {P : Set V} {r : ℝ} {x : P} {y : V} :
    y ∈ alphaCell P r x ↔ dist y (x : V) ≤ r ∧ ∀ z ∈ P, dist y (x : V) ≤ dist y z := by
  rw [alphaCell_def, Set.mem_inter_iff, Metric.mem_closedBall, Metric.mem_voronoiCell_iff]

/-- Every site `x : P` belongs to its own Voronoi-clipped closed ball `alphaCell P r x` when
`0 ≤ r`. -/
theorem self_mem_alphaCell (P : Set V) {r : ℝ} (hr : 0 ≤ r) (x : P) :
    (x : V) ∈ alphaCell P r x :=
  ⟨Metric.mem_closedBall_self hr, Metric.self_mem_voronoiCell P x⟩

/-- Every Voronoi-clipped closed ball `alphaCell P r x` is nonempty when `0 ≤ r`. -/
theorem nonempty_alphaCell (P : Set V) {r : ℝ} (hr : 0 ≤ r) (x : P) :
    (alphaCell P r x).Nonempty :=
  ⟨x, self_mem_alphaCell P hr x⟩

/-- Monotonicity of `AbstractSimplicialComplex.alphaCell` in the radius parameter `r`. -/
theorem alphaCell_mono (P : Set V) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) (x : P) :
    alphaCell P r₁ x ⊆ alphaCell P r₂ x :=
  Set.inter_subset_inter_left _ (Metric.closedBall_subset_closedBall h)

/-- Every Voronoi-clipped closed ball `alphaCell P r x` is topologically closed. -/
theorem isClosed_alphaCell (P : Set V) (r : ℝ) (x : P) : IsClosed (alphaCell P r x) :=
  Metric.isClosed_closedBall.inter (Metric.isClosed_voronoiCell P x)

/-- In a real inner product space, every Voronoi-clipped closed ball `alphaCell P r x` is
convex. -/
theorem convex_alphaCell {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Set E) (r : ℝ) (x : P) : Convex ℝ (alphaCell P r x) :=
  (convex_closedBall (x : E) r).inter (Metric.convex_voronoiCell P x)

/-- For a finite point set `P : Set V`, the union of the Voronoi-clipped closed balls
`alphaCell P r x` coincides with the union of the ambient closed balls `Metric.closedBall x r`. -/
theorem iUnion_alphaCell_of_finite (P : Set V) (hfin : P.Finite) (r : ℝ) :
    (⋃ x : P, alphaCell P r x) = ⋃ x : P, Metric.closedBall (x : V) r := by
  refine Set.Subset.antisymm (Set.iUnion_mono fun _ ↦ Set.inter_subset_left) fun y hy ↦ ?_
  obtain ⟨x₀, hx₀⟩ := Set.mem_iUnion.mp hy
  have hcov := Metric.iUnion_voronoiCell_of_finite hfin ⟨x₀.1, x₀.2⟩
  have hy_univ : y ∈ ⋃ z ∈ P, Metric.voronoiCell P z := hcov.symm ▸ Set.mem_univ y
  obtain ⟨z, hzP, hzy⟩ := Set.mem_iUnion₂.mp hy_univ
  refine Set.mem_iUnion.mpr ⟨⟨z, hzP⟩, ?_, hzy⟩
  exact Metric.mem_closedBall.mpr
    ((Metric.mem_voronoiCell_iff.mp hzy x₀.1 x₀.2).trans (Metric.mem_closedBall.mp hx₀))

/-- The Alpha complex `Alpha(P; r)` of `P : Set V` at scale `r > 0`, defined as the nerve of the
Voronoi-clipped closed ball cover `{alphaCell P r x}_{x : P}`. -/
def alphaComplex (P : Set V) (r : ℝ) (hr : 0 < r) : AbstractSimplicialComplex P :=
  AbstractSimplicialComplex.nerve (alphaCell P r) (fun x ↦ nonempty_alphaCell P hr.le x)

/-- Definitional unfolding of `AbstractSimplicialComplex.alphaComplex`. -/
theorem alphaComplex_def (P : Set V) (r : ℝ) (hr : 0 < r) :
    alphaComplex P r hr =
      AbstractSimplicialComplex.nerve (alphaCell P r) (fun x ↦ nonempty_alphaCell P hr.le x) :=
  rfl

/-- Face membership characterization for `AbstractSimplicialComplex.alphaComplex`. -/
@[simp, grind =]
theorem mem_alphaComplex_iff {P : Set V} {r : ℝ} {hr : 0 < r} {σ : Finset P} :
    σ ∈ alphaComplex P r hr ↔ σ.Nonempty ∧ (⋂ x ∈ σ, alphaCell P r x).Nonempty :=
  Iff.rfl

/-- Monotonicity of `AbstractSimplicialComplex.alphaComplex` in the radius parameter `r`. -/
theorem alphaComplex_mono (P : Set V) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (h : r₁ ≤ r₂) :
    alphaComplex P r₁ hr₁ ≤ alphaComplex P r₂ hr₂ :=
  nerve_mono _ _ fun x ↦ alphaCell_mono P h x

/-- Subcomplex inclusion `Alpha(P; r) ≤ Čech(P; r')` whenever `r < r'`. -/
theorem alphaComplex_le_cechComplex_of_lt (P : Set V) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : r < r') : alphaComplex P r hr ≤ cechComplex P r' hr' := by
  rintro σ ⟨hσ, z, hz⟩
  exact ⟨hσ, z, fun x hx ↦ lt_of_le_of_lt (Set.mem_iInter₂.mp hz x hx).1 h⟩

/-- Subcomplex inclusion `Alpha(P; r) ≤ VR(P; r')` whenever `2 * r < r'`. -/
theorem alphaComplex_le_vietorisRipsComplex_of_two_mul_lt (P : Set V) {r r' : ℝ} (hr : 0 < r)
    (hr' : 0 < r') (h : 2 * r < r') :
    alphaComplex P r hr ≤ vietorisRipsComplex P r' hr' := by
  rintro σ ⟨hσ, z, hz⟩
  refine ⟨hσ, fun x hx y hy ↦ ?_⟩
  rw [Subtype.dist_eq]
  have hxz : dist (x : V) z ≤ r := by
    rw [dist_comm]; exact (Set.mem_iInter₂.mp hz x hx).1
  have hzy : dist z (y : V) ≤ r := (Set.mem_iInter₂.mp hz y hy).1
  linarith [dist_triangle (x : V) z (y : V)]

/-- Canonical simplicial inclusion `Alpha(P; r₁) → Alpha(P; r₂)` for `r₁ ≤ r₂`. -/
def alphaComplexInclusion (P : Set V) [DecidableEq P] {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h : r₁ ≤ r₂) :
    PreAbstractSimplicialComplex.SimplicialMap
      (alphaComplex P r₁ hr₁).toPreAbstractSimplicialComplex
      (alphaComplex P r₂ hr₂).toPreAbstractSimplicialComplex :=
  PreAbstractSimplicialComplex.SimplicialMap.inclusion (alphaComplex_mono P hr₁ hr₂ h)

/-- Definitional unfolding of `AbstractSimplicialComplex.alphaComplexInclusion`. -/
theorem alphaComplexInclusion_def (P : Set V) [DecidableEq P] {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (h : r₁ ≤ r₂) :
    alphaComplexInclusion P hr₁ hr₂ h =
      PreAbstractSimplicialComplex.SimplicialMap.inclusion (alphaComplex_mono P hr₁ hr₂ h) :=
  rfl

/-- Vertex action of `AbstractSimplicialComplex.alphaComplexInclusion`. -/
@[simp, grind =]
theorem alphaComplexInclusion_apply (P : Set V) [DecidableEq P] {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (h : r₁ ≤ r₂) (x : P) : alphaComplexInclusion P hr₁ hr₂ h x = x :=
  PreAbstractSimplicialComplex.SimplicialMap.inclusion_apply _ x

/-- Canonical simplicial inclusion `Alpha(P; r) → Čech(P; r')` for `r < r'`. -/
def alphaToCechOfLt (P : Set V) [DecidableEq P] {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : r < r') :
    PreAbstractSimplicialComplex.SimplicialMap
      (alphaComplex P r hr).toPreAbstractSimplicialComplex
      (cechComplex P r' hr').toPreAbstractSimplicialComplex :=
  PreAbstractSimplicialComplex.SimplicialMap.inclusion
    (alphaComplex_le_cechComplex_of_lt P hr hr' h)

/-- Definitional unfolding of `AbstractSimplicialComplex.alphaToCechOfLt`. -/
theorem alphaToCechOfLt_def (P : Set V) [DecidableEq P] {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : r < r') :
    alphaToCechOfLt P hr hr' h =
      PreAbstractSimplicialComplex.SimplicialMap.inclusion
        (alphaComplex_le_cechComplex_of_lt P hr hr' h) :=
  rfl

/-- Vertex action of `AbstractSimplicialComplex.alphaToCechOfLt`. -/
@[simp, grind =]
theorem alphaToCechOfLt_apply (P : Set V) [DecidableEq P] {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : r < r') (x : P) : alphaToCechOfLt P hr hr' h x = x :=
  PreAbstractSimplicialComplex.SimplicialMap.inclusion_apply _ x

/-- Canonical simplicial inclusion `Alpha(P; r) → VR(P; r')` for `2 * r < r'`. -/
def alphaToVietorisRipsOfTwoMulLt (P : Set V) [DecidableEq P] {r r' : ℝ} (hr : 0 < r)
    (hr' : 0 < r') (h : 2 * r < r') :
    PreAbstractSimplicialComplex.SimplicialMap
      (alphaComplex P r hr).toPreAbstractSimplicialComplex
      (vietorisRipsComplex P r' hr').toPreAbstractSimplicialComplex :=
  PreAbstractSimplicialComplex.SimplicialMap.inclusion
    (alphaComplex_le_vietorisRipsComplex_of_two_mul_lt P hr hr' h)

/-- Definitional unfolding of `AbstractSimplicialComplex.alphaToVietorisRipsOfTwoMulLt`. -/
theorem alphaToVietorisRipsOfTwoMulLt_def (P : Set V) [DecidableEq P] {r r' : ℝ} (hr : 0 < r)
    (hr' : 0 < r') (h : 2 * r < r') :
    alphaToVietorisRipsOfTwoMulLt P hr hr' h =
      PreAbstractSimplicialComplex.SimplicialMap.inclusion
        (alphaComplex_le_vietorisRipsComplex_of_two_mul_lt P hr hr' h) :=
  rfl

/-- Vertex action of `AbstractSimplicialComplex.alphaToVietorisRipsOfTwoMulLt`. -/
@[simp, grind =]
theorem alphaToVietorisRipsOfTwoMulLt_apply (P : Set V) [DecidableEq P] {r r' : ℝ} (hr : 0 < r)
    (hr' : 0 < r') (h : 2 * r < r') (x : P) : alphaToVietorisRipsOfTwoMulLt P hr hr' h x = x :=
  PreAbstractSimplicialComplex.SimplicialMap.inclusion_apply _ x

end AlphaCover

end AbstractSimplicialComplex

/-! ### 2. Homological Acyclicity Above Diameter in `ZMod 2` Homology -/

namespace PreAbstractSimplicialComplex

section TopConeHomotopy

/-- Boundary compatibility of `zmodTwoChainComplex` with `zmodTwoBoundary`. -/
theorem zmodTwoChainComplex_d_apply {V : Type*} (K : PreAbstractSimplicialComplex V) (n : ℕ)
    (w : K.zmodTwoChainComplex.X (n + 1)) :
    (eqToIso (K.zmodTwoChainComplex_X n)).toLinearEquiv
        ((K.zmodTwoChainComplex.d (n + 1) n).hom w) =
      K.zmodTwoBoundary n ((eqToIso (K.zmodTwoChainComplex_X (n + 1))).toLinearEquiv w) := by
  have hd : K.zmodTwoChainComplex.d (n + 1) n ≫ eqToHom (K.zmodTwoChainComplex_X n) =
      eqToHom (K.zmodTwoChainComplex_X (n + 1)) ≫ ModuleCat.ofHom (K.zmodTwoBoundary n) := by
    rw [zmodTwoChainComplex_d, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id]
  exact congr(($hd).hom w)

private def coneSimplexTop {V : Type*} [DecidableEq V] {k : ℕ} (x₀ : V)
    (σ : (⊤ : PreAbstractSimplicialComplex V).Simplex k) (hx₀ : x₀ ∉ σ.1) :
    (⊤ : PreAbstractSimplicialComplex V).Simplex (k + 1) :=
  ⟨insert x₀ σ.1, Finset.insert_nonempty x₀ σ.1, by
    rw [Finset.card_insert_of_notMem hx₀, σ.2.2]⟩

private noncomputable def coneHomotopyTopCell {V : Type*} [DecidableEq V] (x₀ : V) (k : ℕ)
    (σ : (⊤ : PreAbstractSimplicialComplex V).Simplex k) :
    (⊤ : PreAbstractSimplicialComplex V).ZModTwoChain (k + 1) :=
  if hx₀ : x₀ ∈ σ.1 then 0 else Finsupp.single (coneSimplexTop x₀ σ hx₀) 1

private noncomputable def coneHomotopyTop {V : Type*} [DecidableEq V] (x₀ : V) (k : ℕ) :
    (⊤ : PreAbstractSimplicialComplex V).ZModTwoChain k →ₗ[ZMod 2]
      (⊤ : PreAbstractSimplicialComplex V).ZModTwoChain (k + 1) :=
  Finsupp.linearCombination (ZMod 2) (coneHomotopyTopCell x₀ k)

private lemma coneHomotopyTop_single {V : Type*} [DecidableEq V] (x₀ : V) (k : ℕ)
    (σ : (⊤ : PreAbstractSimplicialComplex V).Simplex k) :
    coneHomotopyTop x₀ k (Finsupp.single σ 1) = coneHomotopyTopCell x₀ k σ := by
  rw [coneHomotopyTop, Finsupp.linearCombination_single, one_smul]

private lemma notMem_eraseVertex_of_notMem {V : Type*} [DecidableEq V] {k : ℕ} {x₀ : V}
    {τ : (⊤ : PreAbstractSimplicialComplex V).Simplex (k + 1)} (hx₀ : x₀ ∉ τ.1) (v : τ.1) :
    x₀ ∉ (Simplex.eraseVertex τ v.2).1 :=
  fun h ↦ hx₀ (Finset.erase_subset v.1 τ.1 h)

private lemma zmodTwoBoundary_coneHomotopyTop_add_single {V : Type*} [DecidableEq V] (x₀ : V)
    (k : ℕ) (τ : (⊤ : PreAbstractSimplicialComplex V).Simplex (k + 1)) :
    (⊤ : PreAbstractSimplicialComplex V).zmodTwoBoundary (k + 1)
        (coneHomotopyTop x₀ (k + 1) (Finsupp.single τ 1)) +
      coneHomotopyTop x₀ k
        ((⊤ : PreAbstractSimplicialComplex V).zmodTwoBoundary k (Finsupp.single τ 1)) =
      Finsupp.single τ 1 := by
  let K := (⊤ : PreAbstractSimplicialComplex V)
  by_cases hx₀ : x₀ ∈ τ.1
  · have h1 : coneHomotopyTop x₀ (k + 1) (Finsupp.single τ 1) = 0 := by
      rw [coneHomotopyTop_single, coneHomotopyTopCell, dite_eq_left hx₀]
    rw [h1, map_zero, zero_add, zmodTwoBoundary_single, one_smul, zmodTwoBoundaryCell_def,
      map_sum]
    have hx₀_att : ⟨x₀, hx₀⟩ ∈ τ.1.attach := Finset.mem_attach _ _
    rw [Finset.sum_eq_single ⟨x₀, hx₀⟩]
    · have hnot : x₀ ∉ (Simplex.eraseVertex τ hx₀).1 := Finset.notMem_erase x₀ τ.1
      rw [coneHomotopyTop_single, coneHomotopyTopCell, dite_eq_right hnot]
      congr 1; apply Subtype.ext; exact Finset.insert_erase hx₀
    · rintro ⟨v, hv⟩ _ hne
      have hvx : v ≠ x₀ := fun h ↦ hne (Subtype.ext h)
      have hx_in : x₀ ∈ (Simplex.eraseVertex τ hv).1 := Finset.mem_erase.mpr ⟨hvx.symm, hx₀⟩
      rw [coneHomotopyTop_single, coneHomotopyTopCell, dite_eq_left hx_in]
    · intro habs; exact (habs hx₀_att).elim
  · let c := coneSimplexTop x₀ τ hx₀
    have h1 : coneHomotopyTop x₀ (k + 1) (Finsupp.single τ 1) = Finsupp.single c 1 := by
      rw [coneHomotopyTop_single, coneHomotopyTopCell, dite_eq_right hx₀]
    have hx₀_c : x₀ ∈ c.1 := Finset.mem_insert_self x₀ τ.1
    set S : K.ZModTwoChain (k + 1) :=
      ∑ v ∈ τ.1.attach,
        Finsupp.single (coneSimplexTop x₀ (Simplex.eraseVertex τ v.2)
          (notMem_eraseVertex_of_notMem hx₀ v)) 1
    have hbd_c : K.zmodTwoBoundary (k + 1) (Finsupp.single c 1) = Finsupp.single τ 1 + S := by
      rw [zmodTwoBoundary_single, one_smul, zmodTwoBoundaryCell_def,
        ← Finset.add_sum_erase c.1.attach _ (Finset.mem_attach c.1 ⟨x₀, hx₀_c⟩)]
      congr 1
      · congr 1; apply Subtype.ext; exact Finset.erase_insert hx₀
      · refine Finset.sum_bij'
          (fun w hw ↦ ⟨w.1, (Finset.mem_insert.mp w.2).resolve_left fun h ↦
            (Finset.mem_erase.mp hw).1 (Subtype.ext h)⟩)
          (fun v _ ↦ ⟨v.1, Finset.mem_insert_of_mem v.2⟩)
          (fun _ _ ↦ Finset.mem_attach _ _)
          (fun v _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ hx₀ (by
            have hvx : v.1 = x₀ := congrArg Subtype.val h
            rw [← hvx]; exact v.2), Finset.mem_attach _ _⟩)
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun w hw ↦ ?_)
        congr 1; apply Subtype.ext
        have hw_τ : w.1 ∈ τ.1 :=
          (Finset.mem_insert.mp w.2).resolve_left fun h ↦ (Finset.mem_erase.mp hw).1 (Subtype.ext h)
        change (insert x₀ τ.1).erase w.1 = insert x₀ (τ.1.erase w.1)
        exact Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hw_τ hx₀).symm
    have hbd_τ : coneHomotopyTop x₀ k (K.zmodTwoBoundary k (Finsupp.single τ 1)) = S := by
      rw [zmodTwoBoundary_single, one_smul, zmodTwoBoundaryCell_def, map_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [coneHomotopyTop_single, coneHomotopyTopCell,
        dite_eq_right (notMem_eraseVertex_of_notMem hx₀ v)]
    rw [h1, hbd_c, hbd_τ, add_assoc]
    have htwo : S + S = 0 := by
      rw [← one_smul (ZMod 2) S, ← add_smul]
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11, zero_smul]
    rw [htwo, add_zero]

private lemma zmodTwoBoundary_coneHomotopyTop_add {V : Type*} [DecidableEq V] (x₀ : V) (k : ℕ)
    (z : (⊤ : PreAbstractSimplicialComplex V).ZModTwoChain (k + 1)) :
    (⊤ : PreAbstractSimplicialComplex V).zmodTwoBoundary (k + 1)
        (coneHomotopyTop x₀ (k + 1) z) +
      coneHomotopyTop x₀ k ((⊤ : PreAbstractSimplicialComplex V).zmodTwoBoundary k z) = z := by
  let K := (⊤ : PreAbstractSimplicialComplex V)
  let lhs : K.ZModTwoChain (k + 1) →ₗ[ZMod 2] K.ZModTwoChain (k + 1) :=
    ((K.zmodTwoBoundary (k + 1)).comp (coneHomotopyTop x₀ (k + 1))) +
      ((coneHomotopyTop x₀ k).comp (K.zmodTwoBoundary k))
  change lhs z = (LinearMap.id : K.ZModTwoChain (k + 1) →ₗ[ZMod 2] _) z
  have hlin : lhs = (LinearMap.id : K.ZModTwoChain (k + 1) →ₗ[ZMod 2] _) := by
    refine Finsupp.lhom_ext' fun τ ↦ LinearMap.ext_ring ?_
    exact zmodTwoBoundary_coneHomotopyTop_add_single x₀ k τ
  exact congrFun (congrArg DFunLike.coe hlin) z

/-- In every positive degree `k + 1`, the unoriented `ZMod 2` simplicial homology of the full
abstract simplicial precomplex `(⊤ : PreAbstractSimplicialComplex V)` on a nonempty vertex type
`V` is a subsingleton. -/
theorem subsingleton_zmodTwoHomology_top_succ (V : Type*) [Nonempty V] (k : ℕ) :
    Subsingleton ((zmodTwoHomologyFunctor V (k + 1)).obj (⊤ : PreAbstractSimplicialComplex V)) := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty V›
  let K := (⊤ : PreAbstractSimplicialComplex V)
  let eX := fun m ↦ (eqToIso (K.zmodTwoChainComplex_X m)).toLinearEquiv
  have hexact : K.zmodTwoChainComplex.ExactAt (k + 1) := by
    rw [HomologicalComplex.exactAt_iff' _ (k + 2) (k + 1) k (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    intro z hz
    refine ⟨(eX (k + 2)).symm (coneHomotopyTop x₀ (k + 1) (eX (k + 1) z)), ?_⟩
    apply (eX (k + 1)).injective
    change eX (k + 1) ((K.zmodTwoChainComplex.d (k + 2) (k + 1)).hom _) = eX (k + 1) z
    rw [zmodTwoChainComplex_d_apply, LinearEquiv.apply_symm_apply]
    have hz' : K.zmodTwoBoundary k (eX (k + 1) z) = 0 := by
      have h0 := congrArg (eX k) hz
      change eX k ((K.zmodTwoChainComplex.d (k + 1) k).hom z) = eX k 0 at h0
      rwa [zmodTwoChainComplex_d_apply, map_zero] at h0
    have h := zmodTwoBoundary_coneHomotopyTop_add x₀ k (eX (k + 1) z)
    rwa [hz', map_zero, add_zero] at h
  exact ModuleCat.isZero_iff_subsingleton.mp hexact.isZero_homology

/-- In every positive degree `k + 1`, the `ZMod 2`-dimension of `H_{k + 1}(⊤; ZMod 2)` vanishes
for every nonempty vertex type `V`. -/
theorem finrank_zmodTwoHomology_top_succ (V : Type*) [Nonempty V] (k : ℕ) :
    Module.finrank (ZMod 2)
      ((zmodTwoHomologyFunctor V (k + 1)).obj (⊤ : PreAbstractSimplicialComplex V)) = 0 := by
  have := subsingleton_zmodTwoHomology_top_succ V k
  exact Module.finrank_zero_of_subsingleton

end TopConeHomotopy

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

section AcyclicityAboveDiameter

/-- When `P : Set V` is finite and `Metric.diam P < r`, the Vietoris–Rips complex
`vietorisRipsComplex P r hr` equals the full simplex `⊤` on `P`. -/
theorem vietorisRipsComplex_eq_top_of_diam_lt {V : Type*} [PseudoMetricSpace V] (P : Set V)
    (hfin : P.Finite) {r : ℝ} (hr : 0 < r) (hdiam : Metric.diam P < r) :
    vietorisRipsComplex P r hr = ⊤ := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_vietorisRipsComplex_iff, TauCeti.AbstractSimplicialComplex.mem_top_iff]
  refine ⟨fun h ↦ h.1, fun hσ ↦ ⟨hσ, fun x _ y _ ↦ ?_⟩⟩
  rw [Subtype.dist_eq]
  exact lt_of_le_of_lt (Metric.dist_le_diam_of_mem hfin.isBounded x.2 y.2) hdiam

/-- When `P : Set V` is finite and nonempty and `Metric.diam P < r`, the positive-degree
`ZMod 2` simplicial homology of `vietorisRipsComplex P r hr` vanishes in every degree `k + 1`. -/
theorem finrank_zmodTwoHomology_vietorisRipsComplex_of_diam_lt {V : Type*} [PseudoMetricSpace V]
    (P : Set V) (hfin : P.Finite) (hne : P.Nonempty) {r : ℝ} (hr : 0 < r)
    (hdiam : Metric.diam P < r) (k : ℕ) :
    Module.finrank (ZMod 2)
      ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor P (k + 1)).obj
        (vietorisRipsComplex P r hr).toPreAbstractSimplicialComplex) = 0 := by
  have : Nonempty P := hne.to_subtype
  rw [vietorisRipsComplex_eq_top_of_diam_lt P hfin hr hdiam, top_toPreAbstractSimplicialComplex]
  exact PreAbstractSimplicialComplex.finrank_zmodTwoHomology_top_succ P k

/-- In a real normed space, if `P : Set V` is bounded, `x₀ : P`, and `Metric.diam P ≤ r`, then
the union `⋃ x : P, Metric.closedBall (x : V) r` is star-convex at `(x₀ : V)`. -/
theorem starConvex_iUnion_closedBall_of_diam_le {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (P : Set V) (hP : Bornology.IsBounded P) (x₀ : P) {r : ℝ}
    (hdiam : Metric.diam P ≤ r) :
    StarConvex ℝ (x₀ : V) (⋃ x : P, Metric.closedBall (x : V) r) := by
  intro y hy a b ha hb hab
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hy
  refine Set.mem_iUnion.mpr ⟨x, Metric.mem_closedBall.mpr ?_⟩
  rw [dist_eq_norm]
  have hsub : (a • (x₀ : V) + b • y) - (x : V) =
      a • ((x₀ : V) - (x : V)) + b • (y - (x : V)) := by
    calc (a • (x₀ : V) + b • y) - (x : V)
        = (a • (x₀ : V) + b • y) - (a + b) • (x : V) := by rw [hab, one_smul]
      _ = a • ((x₀ : V) - (x : V)) + b • (y - (x : V)) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hd1 : dist (x₀ : V) (x : V) ≤ r := (Metric.dist_le_diam_of_mem hP x₀.2 x.2).trans hdiam
  have hd2 : dist y (x : V) ≤ r := Metric.mem_closedBall.mp hx
  rw [hsub]
  calc ‖a • ((x₀ : V) - (x : V)) + b • (y - (x : V))‖
      ≤ ‖a • ((x₀ : V) - (x : V))‖ + ‖b • (y - (x : V))‖ := norm_add_le _ _
    _ = a * dist (x₀ : V) (x : V) + b * dist y (x : V) := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
          ← dist_eq_norm, ← dist_eq_norm]
    _ ≤ a * r + b * r := add_le_add (mul_le_mul_of_nonneg_left hd1 ha)
        (mul_le_mul_of_nonneg_left hd2 hb)
    _ = r := by rw [← add_mul, hab, one_mul]

/-- Canonical bijection between bundled `n`-simplices of `K.toPreAbstractSimplicialComplex` and
`n`-dimensional `RealizationCell`s of `K`. -/
def simplexEquivRealizationCell {ι : Type*} (K : AbstractSimplicialComplex ι) (n : ℕ) :
    K.toPreAbstractSimplicialComplex.Simplex n ≃ K.RealizationCell n where
  toFun σ := ⟨⟨σ.1, σ.2.1⟩, σ.2.2⟩
  invFun c := ⟨c.1.1, c.1.2, c.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical chain-complex isomorphism identifying the unoriented `ZMod 2` simplicial chain
complex of `K` with `TauCeti.orderedSimplicialChainComplex K (ZMod 2)` for any linearly ordered
vertex set. -/
noncomputable def zmodTwoChainComplexIsoOrdered {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) :
    K.toPreAbstractSimplicialComplex.zmodTwoChainComplex ≅
      TauCeti.orderedSimplicialChainComplex K (ZMod 2) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ eqToIso (K.toPreAbstractSimplicialComplex.zmodTwoChainComplex_X n) ≪≫
      (Finsupp.domLCongr (simplexEquivRealizationCell K n)).toModuleIso ≪≫
        eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := K) (ZMod 2) n).symm)
    (by
      rintro _ n rfl
      simp only [PreAbstractSimplicialComplex.zmodTwoChainComplex_d,
        TauCeti.orderedSimplicialChainComplex_d, Iso.trans_hom, eqToIso.hom, Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [cancel_epi, ← Category.assoc, ← Category.assoc, cancel_mono]
      refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring ?_)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
        Finsupp.lsingle_apply]
      rw [PreAbstractSimplicialComplex.zmodTwoBoundary_single, one_smul,
        PreAbstractSimplicialComplex.zmodTwoBoundaryCell_def, map_sum,
        LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom, LinearEquiv.coe_coe,
        Finsupp.domLCongr_single, TauCeti.OrderedSimplicialChain.boundary_single]
      let c := simplexEquivRealizationCell K (n + 1) σ
      have hmem_im : ∀ v : σ.1, v.1 ∈ Finset.univ.image c.vertexEmbedding :=
        fun v ↦ by rw [c.image_vertexEmbedding]; exact v.2
      refine Finset.sum_bij' (fun j _ ↦ ⟨c.vertexEmbedding j, c.vertexEmbedding_mem j⟩)
        (fun v _ ↦ (Finset.mem_image.mp (hmem_im v)).choose)
        (fun _ _ ↦ Finset.mem_attach _ _) (fun _ _ ↦ Finset.mem_univ _)
        (fun j _ ↦ c.vertexEmbedding.injective
          (Finset.mem_image.mp
            (hmem_im ⟨c.vertexEmbedding j, c.vertexEmbedding_mem j⟩)).choose_spec.2)
        (fun v _ ↦ Subtype.ext (Finset.mem_image.mp (hmem_im v)).choose_spec.2)
        (fun j _ ↦ ?_)
      have hneg : (-1 : ZMod 2) = 1 := by decide
      rw [hneg, one_pow, one_smul, LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom,
        LinearEquiv.coe_coe, Finsupp.domLCongr_single]
      congr 1; apply RealizationCell.ext; rw [RealizationCell.face_val]; rfl)

/-- Degree-`n` forward component of `AbstractSimplicialComplex.zmodTwoChainComplexIsoOrdered`. -/
theorem zmodTwoChainComplexIsoOrdered_hom_f {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (n : ℕ) :
    (zmodTwoChainComplexIsoOrdered K).hom.f n =
      eqToHom (K.toPreAbstractSimplicialComplex.zmodTwoChainComplex_X n) ≫
        (Finsupp.domLCongr (simplexEquivRealizationCell K n)).toModuleIso.hom ≫
          eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := K) (ZMod 2) n).symm := by
  rfl

/-- Evaluation of `zmodTwoChainComplexIsoOrdered` on a basis simplex `Finsupp.single σ a`. -/
theorem zmodTwoChainComplexIsoOrdered_hom_f_single {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (n : ℕ)
    (σ : K.toPreAbstractSimplicialComplex.Simplex n) (a : ZMod 2) :
    (eqToHom (K.toPreAbstractSimplicialComplex.zmodTwoChainComplex_X n).symm ≫
        (zmodTwoChainComplexIsoOrdered K).hom.f n ≫
        eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := K) (ZMod 2) n)).hom
      (Finsupp.single σ a) =
      Finsupp.single (simplexEquivRealizationCell K n σ) a := by
  simp only [zmodTwoChainComplexIsoOrdered_hom_f, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp, eqToHom_trans, Category.comp_id, LinearEquiv.toModuleIso_hom,
    ModuleCat.hom_ofHom, LinearEquiv.coe_coe, Finsupp.domLCongr_single]

private noncomputable def mapOrderedChain {ι : Type u}
    (K : AbstractSimplicialComplex ι) {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (m : ℕ) :
    TauCeti.OrderedSimplicialChain K R m →+ TauCeti.OrderedSimplicialChain K S m :=
  Finsupp.mapRange.addMonoidHom φ.toAddMonoidHom

private lemma mapOrderedChain_boundary {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (m : ℕ)
    (z : TauCeti.OrderedSimplicialChain K R (m + 1)) :
    mapOrderedChain K φ m (TauCeti.OrderedSimplicialChain.boundary R m z) =
      TauCeti.OrderedSimplicialChain.boundary S m (mapOrderedChain K φ (m + 1) z) := by
  classical
  conv_lhs => rw [← z.sum_single]
  conv_rhs => rw [← z.sum_single]
  simp only [Finsupp.sum, map_sum, TauCeti.OrderedSimplicialChain.boundary_single]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hsingle : mapOrderedChain K φ (m + 1) (Finsupp.single c (z c)) =
      Finsupp.single c (φ (z c)) := by
    ext d; simp [mapOrderedChain, Finsupp.single_apply]
  rw [hsingle, TauCeti.OrderedSimplicialChain.boundary_single]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ext d
  change φ (((-1 : R) ^ j.1 • Finsupp.single (c.face j) (z c)) d) =
    ((-1 : S) ^ j.1 • Finsupp.single (c.face j) (φ (z c))) d
  simp [Finsupp.single_apply, apply_ite φ]

private lemma exactAt_orderedSimplicialChainComplex_of_uLift {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (k : ℕ)
    (h : (TauCeti.orderedSimplicialChainComplex K (ULift.{u} (ZMod 2))).ExactAt (k + 1)) :
    (TauCeti.orderedSimplicialChainComplex K (ZMod 2)).ExactAt (k + 1) := by
  let φ : ZMod 2 →+* ULift.{u} (ZMod 2) := (ULift.ringEquiv (R := ZMod 2)).symm.toRingHom
  let ψ : ULift.{u} (ZMod 2) →+* ZMod 2 := (ULift.ringEquiv (R := ZMod 2)).toRingHom
  rw [HomologicalComplex.exactAt_iff' _ (k + 2) (k + 1) k (by simp) (by simp)] at h ⊢
  refine (TauCeti.exact_orderedSimplicialChainComplex_d_iff (K := K) (ZMod 2) _
    (eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := K) (ZMod 2) k))
    (g' := TauCeti.OrderedSimplicialChain.boundary (ZMod 2) k) (by simp)).mpr fun z hz ↦ ?_
  have hup : TauCeti.OrderedSimplicialChain.boundary (ULift.{u} (ZMod 2)) k
      (mapOrderedChain K φ (k + 1) z) = 0 := by
    rw [← mapOrderedChain_boundary, hz, map_zero]
  obtain ⟨y', hy'⟩ :=
    ((TauCeti.exact_orderedSimplicialChainComplex_d_iff (K := K) (ULift.{u} (ZMod 2)) _
      (eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := K) (ULift.{u} (ZMod 2)) k))
      (g' := TauCeti.OrderedSimplicialChain.boundary (ULift.{u} (ZMod 2)) k) (by simp)).mp h)
      (mapOrderedChain K φ (k + 1) z) hup
  refine ⟨mapOrderedChain K ψ (k + 2) y', ?_⟩
  rw [← mapOrderedChain_boundary, hy']; ext c; rfl

/-- When `P : Set V` in a real inner product space is finite and nonempty, `0 < r`, and
`Metric.diam P ≤ r`, the positive-degree `ZMod 2` simplicial homology of `alphaComplex P r hr`
vanishes in every degree `k + 1`. -/
theorem finrank_zmodTwoHomology_alphaComplex_of_diam_le {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (P : Set V) (hfin : P.Finite) (hne : P.Nonempty) {r : ℝ}
    (hr : 0 < r) (hdiam : Metric.diam P ≤ r) (k : ℕ) :
    Module.finrank (ZMod 2)
      ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor P (k + 1)).obj
        (alphaComplex P r hr).toPreAbstractSimplicialComplex) = 0 := by
  classical
  let : LinearOrder P := linearOrderOfSTO WellOrderingRel
  have : Finite P := hfin.to_subtype
  obtain ⟨x₀, hx₀⟩ := hne
  have hstar : StarConvex ℝ x₀ (⋃ x : P, Metric.closedBall (x : V) r) :=
    starConvex_iUnion_closedBall_of_diam_le P hfin.isBounded ⟨x₀, hx₀⟩ hdiam
  have hne_union : (⋃ x : P, Metric.closedBall (x : V) r).Nonempty :=
    ⟨x₀, Set.mem_iUnion.mpr ⟨⟨x₀, hx₀⟩, Metric.mem_closedBall_self hr.le⟩⟩
  have hcontr : ContractibleSpace ↥(⋃ x : P, alphaCell P r x) :=
    (Homeomorph.setCongr (iUnion_alphaCell_of_finite P hfin r)).contractibleSpace_iff.mpr
      (hstar.contractibleSpace hne_union)
  let R := ULift.{u} (ZMod 2)
  have hzero_union : Limits.IsZero
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) (k + 1)).obj
        (ModuleCat.of R R)).obj (TopCat.of ↥(⋃ x : P, alphaCell P r x))) :=
    TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace
      (ModuleCat.of R R) (TopCat.of ↥(⋃ x : P, alphaCell P r x)) (Nat.succ_ne_zero k)
  let K := alphaComplex P r hr
  have hnerve := nerveClosedConvexHomologyIso (alphaCell P r)
    (fun x ↦ nonempty_alphaCell P hr.le x) (fun x ↦ isClosed_alphaCell P r x)
    (fun x ↦ convex_alphaCell P r x) (ModuleCat.{u} R) (ModuleCat.of R R) (k + 1)
  have hreal := TauCeti.orderedSimplicialHomologyIsoSingularHomology K R (k + 1)
  have hzero_ord : Limits.IsZero ((TauCeti.orderedSimplicialChainComplex K R).homology (k + 1)) :=
    hzero_union.of_iso (hreal ≪≫ hnerve.symm)
  have hexact_R : (TauCeti.orderedSimplicialChainComplex K R).ExactAt (k + 1) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr hzero_ord
  have hexact_Z2 : (TauCeti.orderedSimplicialChainComplex K (ZMod 2)).ExactAt (k + 1) :=
    exactAt_orderedSimplicialChainComplex_of_uLift K k hexact_R
  have hzero_Z2 : Limits.IsZero
      (K.toPreAbstractSimplicialComplex.zmodTwoChainComplex.homology (k + 1)) :=
    hexact_Z2.isZero_homology.of_iso
      ((HomologicalComplex.homologyFunctor (ModuleCat.{u} (ZMod 2))
        (ComplexShape.down ℕ) (k + 1)).mapIso (zmodTwoChainComplexIsoOrdered K))
  have : Subsingleton ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor P (k + 1)).obj
      K.toPreAbstractSimplicialComplex) :=
    ModuleCat.isZero_iff_subsingleton.mp hzero_Z2
  exact Module.finrank_zero_of_subsingleton

end AcyclicityAboveDiameter

end AbstractSimplicialComplex

