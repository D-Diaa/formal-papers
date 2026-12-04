module

public import PaperLib.Analysis.CoronaCauchyBeltrami.RiemannUniformization
public import TauCeti.AlgebraicTopology.Singular.SurfaceGenus
public import TauCeti.Geometry.Diffeomorphism.Group

import PaperLib.Analysis.Complex.Fuchsian.FiniteTypeEmbedding.Uniformization
import PaperLib.Analysis.CoronaCauchyBeltrami.TransitiveAut
import PaperLib.Topology.SurfaceMappingClass.DnbSurfaceClassification
import PaperLib.Topology.SurfaceMappingClass.HyperbolicCuffs
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
import TauCeti.AlgebraicTopology.UniversalCover.Deck.FundamentalGroup.UniversalCover
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FixedPoints

/-!
# Schwarz--Klein Automorphism Finiteness for Compact Riemann Surfaces of Genus at Least Two

This module proves the **Schwarz--Klein Automorphism Finiteness Theorem** under standard Lean
axioms: every
compact connected Hausdorff Riemann surface `S` (`[ChartedSpace ℂ S]`, `[IsManifold 𝓘(ℂ) 1 S]`) of
homological genus `TauCeti.surfaceGenus S ≥ 2` has a finite group of conformal automorphisms
`S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S` (and more generally `S ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ S` for every nonzero regularity order
`n : ℕ∞ω`).

## Proof architecture

1. **Automatic complex analyticity**
   (`PaperLib.Analysis.Complex.RiemannSurface.diffeomorphOrderMulEquiv`): on any `1`-dimensional
   complex manifold, Cauchy's integral formula identifies `C^m` and `C^n` self-diffeomorphisms for
   all `m, n ≠ 0` as groups.
2. **Normalizer discreteness and finite-index rigidity**: for any discrete, cocompact, freely
   acting Fuchsian subgroup `Γ ≤ PSL(2, ℝ)` containing a non-commuting pair `(γ, δ)`, any element
   of `PSL(2, ℝ)` commuting with both `γ` and `δ` fixes all four of their pairwise distinct ideal
   fixed points on `OnePoint ℝ` and is therefore `1`. Preimaging an isolating open neighborhood of
   `1` in `Γ` along the two commutator maps `x ↦ x * γ * x⁻¹ * γ⁻¹` and `x ↦ x * δ * x⁻¹ * δ⁻¹`
   proves `DiscreteTopology N` for `N := Subgroup.normalizer (Γ : Set PSL(2, ℝ))`, and hyperbolic
   covolume multiplicativity (`Subgroup.isCofinite_iff_isCofinite_and_finiteIndex`) yields
   `Finite (N ⧸ Γ.subgroupOf N)`.
3. **Hyperbolic uniformization and normalizer lifting**: topological classification of closed
   oriented surfaces of genus `g ≥ 2` (`exists_torus_or_hyperbolicSurface_homeomorph`) identifies
   `S` homeomorphically with a closed hyperbolic surface `Γ_{g'} \ ℍ` (`g' ≥ 2`), supplying
   second-countability and a non-abelian torsion-free deck group on `UniversalCover x₀`. Ruling out
   `OnePoint ℂ` and `ℂ` in `Complex.poincareKoebe_uniformization` gives a biholomorphism
   `UniversalCover x₀ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ`, along which every automorphism of `S` lifts uniquely up
   to `Γ` into `N`, injecting `S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S` into the finite quotient `N ⧸ Γ.subgroupOf N`.
4. **Genus-`0` and genus-`1` sharpness counterexamples**: explicit infinite families of Möbius
   translations on `OnePoint ℂ` (`surfaceGenus = 0`) and complex Lie group translations on
   `Complex.MarkedComplexTorus τ` (`surfaceGenus = 1`) show that the bound `2 ≤ surfaceGenus S` is
   sharp.

## Main declarations

Under `namespace PaperLib.Analysis.Complex.RiemannSurface`:

- `diffeomorphOrderMulEquiv`, `diffeomorphOrderMulEquiv_def`, `diffeomorphOrderMulEquiv_apply`,
  `diffeomorphOrderMulEquiv_symm_apply`
- `finite_biholomorph_of_two_le_surfaceGenus`
- `finite_diffeomorph_of_ne_zero_of_two_le_surfaceGenus`
- `finite_diffeomorph_of_two_le_surfaceGenus`
- `isOfFinOrder_diffeomorph_of_two_le_surfaceGenus`
- `not_hasTransitiveBiholomorphAut_of_two_le_surfaceGenus`
- `infinite_diffeomorph_onePoint_complex`
- `genus_zero_sharpness_onePoint_complex`
- `surfaceGenus_markedComplexTorus`
- `infinite_diffeomorph_markedComplexTorus`
- `genus_one_sharpness_markedComplexTorus`
-/

public section

noncomputable section

namespace PaperLib.Analysis.Complex.RiemannSurface

open Filter Function MeasureTheory Metric MulAction Set TauCeti Topology UpperHalfPlane
open scoped ContDiff Manifold MatrixGroups Pointwise

/-! ### 1. Automatic Complex Analyticity of Conformal Automorphism Groups -/

section OrderEquivalence

/-- Group isomorphism `(M ≃ₘ^m⟮𝓘(ℂ), 𝓘(ℂ)⟯ M) ≃* (M ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ M)` between complex
self-diffeomorphism groups of any two nonzero regularity orders `m, n : ℕ∞ω` on a `1`-dimensional
complex manifold `M`. -/
def diffeomorphOrderMulEquiv (M : Type*) [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] {m n : ℕ∞ω} (hm : m ≠ 0) (hn : n ≠ 0) :
    (M ≃ₘ^m⟮𝓘(ℂ), 𝓘(ℂ)⟯ M) ≃* (M ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ M) where
  toFun f :=
    { toEquiv := f.toEquiv
      contMDiff_toFun := (f.contMDiff.mdifferentiable hm).contMDiff
      contMDiff_invFun := (f.symm.contMDiff.mdifferentiable hm).contMDiff }
  invFun g :=
    { toEquiv := g.toEquiv
      contMDiff_toFun := (g.contMDiff.mdifferentiable hn).contMDiff
      contMDiff_invFun := (g.symm.contMDiff.mdifferentiable hn).contMDiff }
  left_inv f := by ext x; rfl
  right_inv g := by ext x; rfl
  map_mul' f g := by ext x; rfl

/-- Underlying equivalence identity for `diffeomorphOrderMulEquiv`. -/
theorem diffeomorphOrderMulEquiv_def (M : Type*) [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] {m n : ℕ∞ω} (hm : m ≠ 0) (hn : n ≠ 0)
    (f : M ≃ₘ^m⟮𝓘(ℂ), 𝓘(ℂ)⟯ M) :
    (diffeomorphOrderMulEquiv M hm hn f).toEquiv = f.toEquiv := by rfl

@[simp, grind =]
theorem diffeomorphOrderMulEquiv_apply (M : Type*) [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] {m n : ℕ∞ω} (hm : m ≠ 0) (hn : n ≠ 0)
    (f : M ≃ₘ^m⟮𝓘(ℂ), 𝓘(ℂ)⟯ M) (x : M) :
    diffeomorphOrderMulEquiv M hm hn f x = f x := by rfl

@[simp, grind =]
theorem diffeomorphOrderMulEquiv_symm_apply (M : Type*) [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] {m n : ℕ∞ω} (hm : m ≠ 0) (hn : n ≠ 0)
    (g : M ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ M) (x : M) :
    (diffeomorphOrderMulEquiv M hm hn).symm g x = g x := by rfl

end OrderEquivalence

/-! ### 2. Normalizer Discreteness and Finite-Index Rigidity for Fuchsian Surface Groups -/

section NormalizerFiniteness

private lemma smul_fixedPoints_of_commute_isHyperbolic {g γ : PSL(2, ℝ)}
    (hγ : TauCeti.UpperHalfPlane.IsHyperbolic γ) (hcomm : g * γ = γ * g) :
    g • TauCeti.UpperHalfPlane.repellingFixedPoint hγ =
        TauCeti.UpperHalfPlane.repellingFixedPoint hγ ∧
      g • TauCeti.UpperHalfPlane.attractingFixedPoint hγ =
        TauCeti.UpperHalfPlane.attractingFixedPoint hγ := by
  have hconj : g * γ * g⁻¹ = γ := by
    rw [hcomm, mul_inv_cancel_right]
  have hr : TauCeti.UpperHalfPlane.repellingFixedPoint
      (TauCeti.UpperHalfPlane.isHyperbolic_conj g hγ) =
      TauCeti.UpperHalfPlane.repellingFixedPoint hγ := by
    congr 1
  have ha : TauCeti.UpperHalfPlane.attractingFixedPoint
      (TauCeti.UpperHalfPlane.isHyperbolic_conj g hγ) =
      TauCeti.UpperHalfPlane.attractingFixedPoint hγ := by
    congr 1
  exact ⟨(TauCeti.UpperHalfPlane.repellingFixedPoint_conj g hγ).symm.trans hr,
    (TauCeti.UpperHalfPlane.attractingFixedPoint_conj g hγ).symm.trans ha⟩

private lemma eq_one_of_commute_noncommuting_pair (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [CompactSpace (orbitRel.Quotient Γ ℍ)]
    {γ δ : Γ} (hnc : γ * δ ≠ δ * γ) {g : PSL(2, ℝ)}
    (hcγ : g * (γ : PSL(2, ℝ)) = (γ : PSL(2, ℝ)) * g)
    (hcδ : g * (δ : PSL(2, ℝ)) = (δ : PSL(2, ℝ)) * g) :
    g = 1 := by
  have hγ1 : γ ≠ 1 := fun h ↦ hnc (by simp [h])
  have hδ1 : δ ≠ 1 := fun h ↦ hnc (by simp [h])
  have hγhyp := TauCeti.UpperHalfPlane.isHyperbolic_of_cocompact_free Γ hγ1
  have hδhyp := TauCeti.UpperHalfPlane.isHyperbolic_of_cocompact_free Γ hδ1
  have hdisj := TauCeti.UpperHalfPlane.disjoint_fixedPoints_of_not_commute Γ hγ1 hδ1 hnc
  obtain ⟨hg_r, hg_a⟩ := smul_fixedPoints_of_commute_isHyperbolic hγhyp hcγ
  obtain ⟨_, hg_δa⟩ := smul_fixedPoints_of_commute_isHyperbolic hδhyp hcδ
  set ξ₁ := TauCeti.UpperHalfPlane.repellingFixedPoint hγhyp
  set ξ₂ := TauCeti.UpperHalfPlane.attractingFixedPoint hγhyp
  set ξ₃ := TauCeti.UpperHalfPlane.attractingFixedPoint hδhyp
  have h12 : ξ₁ ≠ ξ₂ :=
    (TauCeti.UpperHalfPlane.attractingFixedPoint_ne_repellingFixedPoint hγhyp).symm
  have h3_notMem : ξ₃ ∉ ({ξ₁, ξ₂} : Set (OnePoint ℝ)) := fun hm ↦
    Set.disjoint_left.mp hdisj hm (mem_insert_of_mem _ rfl)
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  by_contra hA1
  have hG_ne : Matrix.SpecialLinearGroup.mapGL ℝ A ∉
      Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℝ) := fun hmem ↦ hA1 <| by
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_center_iff]
    exact fun B ↦ Matrix.SpecialLinearGroup.mapGL_injective (by
      simpa [map_mul] using Subgroup.mem_center_iff.mp hmem (Matrix.SpecialLinearGroup.mapGL ℝ B))
  have hsub : ({ξ₃, ξ₁, ξ₂} : Set (OnePoint ℝ)) ⊆
      MulAction.fixedBy (OnePoint ℝ) (Matrix.SpecialLinearGroup.mapGL ℝ A) := by
    rintro p (rfl | rfl | rfl) <;> simpa [MulAction.mem_fixedBy, OnePoint.pslMk_smul]
  have hle := (Set.encard_le_encard hsub).trans
    (Matrix.GeneralLinearGroup.encard_fixedBy_le_two hG_ne)
  rw [Set.encard_insert_of_notMem h3_notMem,
    Set.encard_insert_of_notMem (by simp [h12]), Set.encard_singleton] at hle
  norm_num at hle

private lemma discreteTopology_normalizer_of_not_commute (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [CompactSpace (orbitRel.Quotient Γ ℍ)]
    {γ δ : Γ} (hnc : γ * δ ≠ δ * γ) :
    DiscreteTopology (Subgroup.normalizer (Γ : Set PSL(2, ℝ))) := by
  let N : Subgroup PSL(2, ℝ) := Subgroup.normalizer (Γ : Set PSL(2, ℝ))
  have hopen1 : IsOpen ({(1 : Γ)} : Set Γ) := isOpen_discrete {(1 : Γ)}
  obtain ⟨W, hWo, hW_eq⟩ := isOpen_induced_iff.mp hopen1
  have h1W : (1 : PSL(2, ℝ)) ∈ W := by
    have : (1 : Γ) ∈ Subtype.val ⁻¹' W := by rw [hW_eq]; exact mem_singleton 1
    exact this
  let cγ : PSL(2, ℝ) → PSL(2, ℝ) := fun x ↦ x * (γ : PSL(2, ℝ)) * x⁻¹ * (γ : PSL(2, ℝ))⁻¹
  let cδ : PSL(2, ℝ) → PSL(2, ℝ) := fun x ↦ x * (δ : PSL(2, ℝ)) * x⁻¹ * (δ : PSL(2, ℝ))⁻¹
  have hcγ_cont : Continuous cγ := by fun_prop
  have hcδ_cont : Continuous cδ := by fun_prop
  let V : Set PSL(2, ℝ) := cγ ⁻¹' W ∩ cδ ⁻¹' W
  have hVo : IsOpen V := (hWo.preimage hcγ_cont).inter (hWo.preimage hcδ_cont)
  refine discreteTopology_iff_isOpen_singleton_one.mpr ?_
  have hpre : (Subtype.val ⁻¹' V : Set N) = {(1 : N)} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, V, mem_inter_iff]
    constructor
    · rintro ⟨hxγW, hxδW⟩
      have hxγΓ : cγ (x : PSL(2, ℝ)) ∈ Γ :=
        Γ.mul_mem ((Subgroup.mem_normalizer_iff.mp x.2 (γ : PSL(2, ℝ))).mp γ.2) (Γ.inv_mem γ.2)
      have hxδΓ : cδ (x : PSL(2, ℝ)) ∈ Γ :=
        Γ.mul_mem ((Subgroup.mem_normalizer_iff.mp x.2 (δ : PSL(2, ℝ))).mp δ.2) (Γ.inv_mem δ.2)
      have h1γ : (⟨cγ (x : PSL(2, ℝ)), hxγΓ⟩ : Γ) = 1 := by
        have hm : (⟨cγ (x : PSL(2, ℝ)), hxγΓ⟩ : Γ) ∈ Subtype.val ⁻¹' W := hxγW
        rw [hW_eq] at hm
        exact hm
      have h1δ : (⟨cδ (x : PSL(2, ℝ)), hxδΓ⟩ : Γ) = 1 := by
        have hm : (⟨cδ (x : PSL(2, ℝ)), hxδΓ⟩ : Γ) ∈ Subtype.val ⁻¹' W := hxδW
        rw [hW_eq] at hm
        exact hm
      have hcγ_eq : (x : PSL(2, ℝ)) * (γ : PSL(2, ℝ)) = (γ : PSL(2, ℝ)) * (x : PSL(2, ℝ)) := by
        have h0 : cγ (x : PSL(2, ℝ)) = 1 := congrArg Subtype.val h1γ
        dsimp only [cγ] at h0
        calc
          (x : PSL(2, ℝ)) * (γ : PSL(2, ℝ)) =
              ((x : PSL(2, ℝ)) * (γ : PSL(2, ℝ)) * (x : PSL(2, ℝ))⁻¹ * (γ : PSL(2, ℝ))⁻¹) *
                ((γ : PSL(2, ℝ)) * (x : PSL(2, ℝ))) := by group
          _ = (γ : PSL(2, ℝ)) * (x : PSL(2, ℝ)) := by rw [h0, one_mul]
      have hcδ_eq : (x : PSL(2, ℝ)) * (δ : PSL(2, ℝ)) = (δ : PSL(2, ℝ)) * (x : PSL(2, ℝ)) := by
        have h0 : cδ (x : PSL(2, ℝ)) = 1 := congrArg Subtype.val h1δ
        dsimp only [cδ] at h0
        calc
          (x : PSL(2, ℝ)) * (δ : PSL(2, ℝ)) =
              ((x : PSL(2, ℝ)) * (δ : PSL(2, ℝ)) * (x : PSL(2, ℝ))⁻¹ * (δ : PSL(2, ℝ))⁻¹) *
                ((δ : PSL(2, ℝ)) * (x : PSL(2, ℝ))) := by group
          _ = (δ : PSL(2, ℝ)) * (x : PSL(2, ℝ)) := by rw [h0, one_mul]
      exact Subtype.ext (eq_one_of_commute_noncommuting_pair Γ hnc hcγ_eq hcδ_eq)
    · rintro rfl
      simp [cγ, cδ, h1W]
  rw [← hpre]
  exact hVo.preimage continuous_subtype_val

private lemma isCofinite_of_compact_quotient (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] [CompactSpace (orbitRel.Quotient Γ ℍ)] :
    Γ.IsCofinite := by
  let q : ℍ → orbitRel.Quotient Γ ℍ := Quotient.mk (orbitRel Γ ℍ)
  let U : ℕ → Set (orbitRel.Quotient Γ ℍ) := fun n ↦ q '' Metric.ball UpperHalfPlane.I (n : ℝ)
  have hU_open : ∀ n : ℕ, IsOpen (U n) := fun n ↦
    (MulAction.isOpenQuotientMap_quotientMk (Γ := Γ)).isOpenMap _
      (isOpen_ball (x := UpperHalfPlane.I) (ε := (n : ℝ)))
  have hU_cov : (Set.univ : Set (orbitRel.Quotient Γ ℍ)) ⊆ ⋃ n : ℕ, U n := by
    intro p _
    obtain ⟨z, rfl⟩ := Quotient.exists_rep p
    refine mem_iUnion.2 ⟨⌈dist z UpperHalfPlane.I⌉₊ + 1, z, ?_, rfl⟩
    rw [Metric.mem_ball]
    calc
      dist z UpperHalfPlane.I ≤ (⌈dist z UpperHalfPlane.I⌉₊ : ℝ) := Nat.le_ceil _
      _ < ((⌈dist z UpperHalfPlane.I⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cov
  let R : ℝ := ((t.sup id : ℕ) : ℝ) + 1
  have hvol : volume (Metric.closedBall UpperHalfPlane.I R) < ⊤ :=
    (isCompact_closedBall UpperHalfPlane.I R).measure_lt_top
  refine Fuchsian.isCofinite_of_exists_finite_volume_cover Γ hvol fun w ↦ ?_
  have hmem : q w ∈ ⋃ n ∈ t, U n := ht (mem_univ _)
  simp only [mem_iUnion, mem_image, U] at hmem
  obtain ⟨n, hnt, z, hz, heq⟩ := hmem
  obtain ⟨γ, hγ⟩ := Quotient.exact heq
  refine ⟨γ, ?_⟩
  have hγw : (γ : PSL(2, ℝ)) • w = z := hγ
  have hle : (n : ℝ) ≤ (t.sup id : ℕ) := by exact_mod_cast Finset.le_sup (f := id) hnt
  rw [Subgroup.smul_def, hγw, Metric.mem_closedBall]
  linarith [Metric.mem_ball.1 hz]

private lemma finite_normalizer_quotient_of_not_commute (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [CompactSpace (orbitRel.Quotient Γ ℍ)]
    {γ δ : Γ} (hnc : γ * δ ≠ δ * γ) :
    let N : Subgroup PSL(2, ℝ) := Subgroup.normalizer (Γ : Set PSL(2, ℝ))
    Finite (N ⧸ Γ.subgroupOf N) := by
  intro N
  have : DiscreteTopology N := discreteTopology_normalizer_of_not_commute Γ hnc
  have hΓ_cof : Γ.IsCofinite := isCofinite_of_compact_quotient Γ
  have hfin : (Γ.subgroupOf N).FiniteIndex :=
    ((Subgroup.isCofinite_iff_isCofinite_and_finiteIndex (Γ := N) Subgroup.le_normalizer).1
      hΓ_cof).2
  exact Subgroup.finite_quotient_of_finiteIndex

end NormalizerFiniteness

/-! ### 3. Hyperbolic Uniformization and Schwarz--Klein Automorphism Finiteness -/

section GenusAtLeastTwo

private lemma contMDiff_universalCover_deck {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [LocallyPathConnectedSpace S]
    [TauCeti.SemilocallySimplyConnectedSpace S] (x₀ : S)
    (φ : deck (TauCeti.UniversalCover.proj (x₀ := x₀))) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω φ.1 := by
  rw [TauCeti.UniversalCover.contMDiff_iff]
  refine ⟨φ.1.continuous, ?_⟩
  have hcomp : TauCeti.UniversalCover.proj (x₀ := x₀) ∘ φ.1 =
      TauCeti.UniversalCover.proj (x₀ := x₀) := deck.mem_iff.mp φ.2
  rw [hcomp]
  exact TauCeti.UniversalCover.contMDiff_proj x₀

private lemma exists_biholomorph_universalCover_upperHalfPlane_of_two_le_surfaceGenus
    (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] (hg : 2 ≤ TauCeti.surfaceGenus S) :
    let : LocallyPathConnectedSpace S :=
      ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace 𝓘(ℂ) S
    let : TauCeti.SemilocallySimplyConnectedSpace S :=
      ModelWithCorners.semilocallySimplyConnectedSpace 𝓘(ℂ) S
    ∃ x₀ : S,
      SecondCountableTopology S ∧
      (∃ φ₁ φ₂ : deck (TauCeti.UniversalCover.proj (x₀ := x₀)), φ₁ * φ₂ ≠ φ₂ * φ₁) ∧
      Nonempty (TauCeti.UniversalCover x₀ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ) := by
  have : LocallyPathConnectedSpace S :=
    ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace 𝓘(ℂ) S
  have : PathConnectedSpace S := ModelWithCorners.pathConnectedSpace 𝓘(ℂ) S
  have : TauCeti.SemilocallySimplyConnectedSpace S :=
    ModelWithCorners.semilocallySimplyConnectedSpace 𝓘(ℂ) S
  have : IsManifold 𝓘(ℂ) 1 S := IsManifold.of_ne_zero 1 (by simp : (ω : ℕ∞ω) ≠ 0) inferInstance
  have : IsManifold 𝓘(ℝ, ℂ) 1 S := IsManifold.restrictScalars_of_ne_zero 1 one_ne_zero inferInstance
  let oS : TauCeti.HomologicalOrientation S ℂ 2 :=
    ((TauCeti.complexManifoldOrientation ℂ S).reindex
      (finCongr (by rw [Module.finrank_self]))).toHomologicalOrientation
      Complex.finrank_real_complex
  rcases Homeomorph.MappingClassGroup.exists_torus_or_hyperbolicSurface_homeomorph
      Complex.finrank_real_complex ⟨oS⟩ (by omega : 1 ≤ TauCeti.surfaceGenus S) with
    hTorus | ⟨g, hg2, ⟨eHyp⟩⟩
  · exfalso
    obtain ⟨eTorus⟩ := hTorus
    have h1 : TauCeti.surfaceGenus S = 1 :=
      eTorus.surfaceGenus_eq.trans TauCeti.surfaceGenus_circle_prod_circle
    omega
  · have : SecondCountableTopology S := eHyp.isInducing.secondCountableTopology
    let Δ := TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup hg2
    let p₀ : TauCeti.UpperHalfPlane.HyperbolicSurface hg2 :=
      Quotient.mk (orbitRel Δ ℍ) UpperHalfPlane.I
    let x₀ : S := eHyp.symm p₀
    have : SimplyConnectedSpace ℍ := Fuchsian.simplyConnectedSpace_upperHalfPlane
    have hqcov : IsQuotientCoveringMap (Quotient.mk (orbitRel Δ ℍ)) Δ :=
      isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
    have hΔ_pi1 : Δ ≃* (FundamentalGroup (TauCeti.UpperHalfPlane.HyperbolicSurface hg2) p₀)ᵐᵒᵖ :=
      hqcov.deckMulEquiv.trans
        (hqcov.isRegular.deckFundamentalGroupEquiv hqcov.isCoveringMap ⟨UpperHalfPlane.I, rfl⟩)
    have hpi1_eq : FundamentalGroup (TauCeti.UpperHalfPlane.HyperbolicSurface hg2) p₀ ≃*
        FundamentalGroup S x₀ :=
      eHyp.symm.toHomotopyEquiv.fundamentalGroupMulEquiv p₀
    have hdeck_pi1 : deck (TauCeti.UniversalCover.proj (x₀ := x₀)) ≃*
        (FundamentalGroup S x₀)ᵐᵒᵖ :=
      TauCeti.UniversalCover.deckFundamentalGroupEquiv x₀
    have hΔ_deck : Δ ≃* deck (TauCeti.UniversalCover.proj (x₀ := x₀)) :=
      (hΔ_pi1.trans (MulEquiv.op hpi1_eq)).trans hdeck_pi1.symm
    let δ₁ : Δ := TauCeti.UpperHalfPlane.handleCuff hg2 ⟨0, by omega⟩
    let δ₂ : Δ := TauCeti.UpperHalfPlane.handleDual hg2 ⟨0, by omega⟩
    have hncΔ : δ₁ * δ₂ ≠ δ₂ * δ₁ :=
      TauCeti.UpperHalfPlane.not_commute_handleCuff_handleDual hg2 ⟨0, by omega⟩
    let φ₁ := hΔ_deck δ₁
    let φ₂ := hΔ_deck δ₂
    have hnc_deck : φ₁ * φ₂ ≠ φ₂ * φ₁ := fun heq ↦
      hncΔ (hΔ_deck.injective (by rw [map_mul, map_mul, heq]))
    let U := TauCeti.UniversalCover x₀
    have : T2Space U := (TauCeti.UniversalCover.isCoveringMap x₀).t2Space
    have : SecondCountableTopology U :=
      (TauCeti.UniversalCover.isCoveringMap x₀).secondCountableTopology
    have hscU : TopologicalSpace.IsSimplyConnectedSpace U :=
      TopologicalSpace.isSimplyConnectedSpace_of_simplyConnectedSpace U
    refine ⟨x₀, inferInstance, ⟨φ₁, φ₂, hnc_deck⟩, ?_⟩
    rcases Complex.poincareKoebe_uniformization U hscU with hS2 | hC | hH
    · -- Rule out `OnePoint ℂ`: `U` is compact yet has an infinite closed discrete fiber.
      exfalso
      obtain ⟨eS2⟩ := hS2
      have : CompactSpace U := eS2.symm.toHomeomorph.compactSpace
      have hδ₁_ne : δ₁ ≠ 1 := TauCeti.UpperHalfPlane.handleCuff_ne_one hg2 ⟨0, by omega⟩
      have hδ₁_hyp := TauCeti.UpperHalfPlane.isHyperbolic_hyperbolicSurfaceGroup hg2 hδ₁_ne
      have hnot_fin : ¬ IsOfFinOrder (δ₁ : PSL(2, ℝ)) :=
        TauCeti.UpperHalfPlane.not_isOfFinOrder_of_isHyperbolic hδ₁_hyp
      have hlt_false : ∀ {m n : ℕ}, m < n → φ₁ ^ m = φ₁ ^ n → False := by
        intro m n hlt hmn
        have hpow_eq : δ₁ ^ n = δ₁ ^ m :=
          hΔ_deck.injective (by rw [map_pow, map_pow]; exact hmn.symm)
        have hsub : δ₁ ^ (n - m) = 1 := by
          have h1 : δ₁ ^ (n - m) * δ₁ ^ m = 1 * δ₁ ^ m := by
            rw [← pow_add, Nat.sub_add_cancel hlt.le, one_mul, hpow_eq]
          exact mul_right_cancel h1
        exact hnot_fin (isOfFinOrder_iff_pow_eq_one.mpr
          ⟨n - m, Nat.sub_pos_of_lt hlt,
            by simpa [Subgroup.coe_pow] using congrArg Subtype.val hsub⟩)
      have hpow_inj : Function.Injective (fun n : ℕ ↦ φ₁ ^ n) := by
        intro m n hmn
        rcases lt_trichotomy m n with hlt | rfl | hgt
        · exact (hlt_false hlt hmn).elim
        · rfl
        · exact (hlt_false hgt hmn.symm).elim
      let e₀ : U := TauCeti.UniversalCover.basepointLift x₀
      have hinj_fib : Function.Injective (fun n : ℕ ↦ (φ₁ ^ n).1 e₀) := fun m n h ↦
        hpow_inj (TauCeti.Deck.eq_of_apply_eq (TauCeti.UniversalCover.isCoveringMap x₀) _ _ h)
      have hfib_inf : (TauCeti.UniversalCover.proj (x₀ := x₀) ⁻¹' {x₀}).Infinite := by
        refine Set.infinite_of_injective_forall_mem hinj_fib fun n ↦ ?_
        change TauCeti.UniversalCover.proj ((φ₁ ^ n) • e₀) = x₀
        exact (deck.proj_smul (φ₁ ^ n) e₀).trans (TauCeti.UniversalCover.proj_basepointLift x₀)
      have hfib_disc : IsDiscrete (TauCeti.UniversalCover.proj (x₀ := x₀) ⁻¹' {x₀}) :=
        (TauCeti.UniversalCover.isCoveringMap x₀).isLocalHomeomorph.isLocallyInjective
          |>.isDiscrete_preimage_singleton x₀
      have hfib_closed : IsClosed (TauCeti.UniversalCover.proj (x₀ := x₀) ⁻¹' {x₀}) :=
        isClosed_singleton.preimage (TauCeti.UniversalCover.isCoveringMap x₀).continuous
      exact hfib_inf (hfib_closed.isCompact.finite hfib_disc)
    · -- Rule out `ℂ`: free biholomorphisms of `ℂ` commute, contradicting `φ₁ * φ₂ ≠ φ₂ * φ₁`.
      exfalso
      obtain ⟨eC⟩ := hC
      have htrans : ∀ φ : deck (TauCeti.UniversalCover.proj (x₀ := x₀)),
          let ψ : ℂ ≃ₜ ℂ := eC.toHomeomorph.symm.trans (φ.1.trans eC.toHomeomorph)
          MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ψ ∧ ((∀ z, ψ z = z) ∨ (∀ z, ψ z ≠ z)) := by
        intro φ
        let ψ : ℂ ≃ₜ ℂ := eC.toHomeomorph.symm.trans (φ.1.trans eC.toHomeomorph)
        have hψ_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ψ := by
          have h1 : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (eC ∘ φ.1 ∘ eC.symm) :=
            eC.contMDiff.comp ((contMDiff_universalCover_deck x₀ φ).comp eC.symm.contMDiff)
          exact (h1.of_le (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable one_ne_zero
        refine ⟨hψ_md, ?_⟩
        by_cases h1 : φ = 1
        · left
          subst h1
          intro z
          change eC (eC.symm z) = z
          exact eC.apply_symm_apply z
        · right; intro z hz
          have hfix : φ.1 (eC.symm z) = eC.symm z :=
            eC.injective (hz.trans (eC.apply_symm_apply z).symm)
          exact h1 (TauCeti.Deck.eq_of_apply_eq
            (TauCeti.UniversalCover.isCoveringMap x₀) φ 1 hfix)
      obtain ⟨hψ₁_md, hψ₁_free⟩ := htrans φ₁
      obtain ⟨hψ₂_md, hψ₂_free⟩ := htrans φ₂
      have hcomm_C := Fuchsian.commute_of_free_biholomorph_complex hψ₁_md hψ₂_md hψ₁_free hψ₂_free
      refine hnc_deck (Subtype.ext (Homeomorph.ext fun u ↦ ?_))
      have h := hcomm_C (eC u)
      change eC (φ₁.1 (eC.symm (eC (φ₂.1 (eC.symm (eC u)))))) =
        eC (φ₂.1 (eC.symm (eC (φ₁.1 (eC.symm (eC u)))))) at h
      simp only [Diffeomorph.symm_apply_apply] at h
      exact eC.injective h
    · exact hH

private lemma exists_psl_lift_of_biholomorph
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [PathConnectedSpace S] [LocallyPathConnectedSpace S]
    [TauCeti.SemilocallySimplyConnectedSpace S] {x₀ : S}
    (Ψ : TauCeti.UniversalCover x₀ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ)
    (f : S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S) :
    ∃ g : PSL(2, ℝ),
      ∀ z : ℍ, TauCeti.UniversalCover.proj (Ψ.symm (g • z)) =
        f (TauCeti.UniversalCover.proj (Ψ.symm z)) := by
  let U := TauCeti.UniversalCover x₀
  let p : U → S := TauCeti.UniversalCover.proj (x₀ := x₀)
  let u₀ : U := (TauCeti.UniversalCover.basepointLift x₀).1
  have hp_u₀ : TauCeti.UniversalCover.proj u₀ = x₀ :=
    TauCeti.UniversalCover.proj_basepointLift x₀
  obtain ⟨u₁, hu₁⟩ : ∃ u₁ : U, TauCeti.UniversalCover.proj u₁ = f x₀ :=
    TauCeti.UniversalCover.proj_surjective (f x₀)
  have : LocallyPathConnectedSpace U :=
    ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace 𝓘(ℂ) U
  obtain ⟨F, ⟨hF_u₀, hF_proj⟩, -⟩ :=
    TauCeti.UniversalCover.existsUnique_continuousMap_lifts x₀
      ⟨f ∘ p, f.continuous.comp (TauCeti.UniversalCover.continuous_proj x₀)⟩ u₀ u₁
      (hu₁.trans (congrArg f hp_u₀.symm))
  obtain ⟨G, ⟨hG_u₁, hG_proj⟩, -⟩ :=
    TauCeti.UniversalCover.existsUnique_continuousMap_lifts x₀
      ⟨f.symm ∘ p, f.symm.continuous.comp (TauCeti.UniversalCover.continuous_proj x₀)⟩ u₁ u₀
      (hp_u₀.trans ((f.symm_apply_apply x₀).symm.trans (congrArg f.symm hu₁.symm)))
  have hF_eq : ∀ u : U, p (F u) = f (p u) := fun u ↦ congrFun hF_proj u
  have hG_eq : ∀ u : U, p (G u) = f.symm (p u) := fun u ↦ congrFun hG_proj u
  have hGF : ∀ u : U, G (F u) = u := by
    refine congrFun ((TauCeti.UniversalCover.isCoveringMap x₀).eq_of_comp_eq
      (G.continuous.comp F.continuous) continuous_id (funext fun u ↦ ?_) u₀ ?_)
    · change p (G (F u)) = p u
      rw [hG_eq, hF_eq, f.symm_apply_apply]
    · simp [hF_u₀, hG_u₁]
  have hFG : ∀ u : U, F (G u) = u := by
    refine congrFun ((TauCeti.UniversalCover.isCoveringMap x₀).eq_of_comp_eq
      (F.continuous.comp G.continuous) continuous_id (funext fun u ↦ ?_) u₁ ?_)
    · change p (F (G u)) = p u
      rw [hF_eq, hG_eq, f.apply_symm_apply]
    · simp [hG_u₁, hF_u₀]
  have hF_cmd : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F := by
    rw [TauCeti.UniversalCover.contMDiff_iff]
    refine ⟨F.continuous, ?_⟩
    rw [hF_proj]
    exact f.contMDiff.comp (TauCeti.UniversalCover.contMDiff_proj x₀)
  have hG_cmd : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω G := by
    rw [TauCeti.UniversalCover.contMDiff_iff]
    refine ⟨G.continuous, ?_⟩
    rw [hG_proj]
    exact f.symm.contMDiff.comp (TauCeti.UniversalCover.contMDiff_proj x₀)
  let F_bihol : U ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ U :=
    { toEquiv := { toFun := F, invFun := G, left_inv := hGF, right_inv := hFG }
      contMDiff_toFun := hF_cmd
      contMDiff_invFun := hG_cmd }
  let H : ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ := (Ψ.symm.trans F_bihol).trans Ψ
  have hH_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H.toHomeomorph :=
    (H.contMDiff.of_le (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable one_ne_zero
  have hH_symm_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H.toHomeomorph.symm :=
    (H.symm.contMDiff.of_le (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable one_ne_zero
  obtain ⟨g, hg, -⟩ :=
    Fuchsian.existsUnique_psl_smul_eq_of_biholomorph_upperHalfPlane H.toHomeomorph hH_md hH_symm_md
  refine ⟨g, fun z ↦ ?_⟩
  have hgz : g • z = Ψ (F (Ψ.symm z)) := hg z
  rw [hgz, Ψ.symm_apply_apply]
  exact hF_eq (Ψ.symm z)

private def deckPSLSubgroup {S : Type*} (q : ℍ → S) : Subgroup PSL(2, ℝ) where
  carrier := { γ : PSL(2, ℝ) | ∀ z : ℍ, q (γ • z) = q z }
  one_mem' z := by simp
  mul_mem' {a b} ha hb z := by rw [mul_smul, ha, hb]
  inv_mem' {a} ha z := by rw [← ha (a⁻¹ • z), smul_inv_smul]

private lemma finite_biholomorph_of_finite_normalizer_quotient
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {q : ℍ → S} (hq_surj : Function.Surjective q)
    (hfin : let Γ := deckPSLSubgroup q
      let N : Subgroup PSL(2, ℝ) := Subgroup.normalizer (Γ : Set PSL(2, ℝ))
      Finite (N ⧸ Γ.subgroupOf N))
    (hlift : ∀ f : S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S, ∃ g : PSL(2, ℝ), ∀ z : ℍ, q (g • z) = f (q z)) :
    Finite (S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S) := by
  let Γ := deckPSLSubgroup q
  let N : Subgroup PSL(2, ℝ) := Subgroup.normalizer (Γ : Set PSL(2, ℝ))
  have : Finite (N ⧸ Γ.subgroupOf N) := hfin
  choose liftPSL hliftPSL using hlift
  have hlift_mem_N : ∀ f : S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S, liftPSL f ∈ N := by
    intro f
    rw [Subgroup.mem_normalizer_iff]
    intro γ
    constructor
    · intro hγ z
      have h1 : q (liftPSL f • (γ • ((liftPSL f)⁻¹ • z))) =
          f (q (γ • ((liftPSL f)⁻¹ • z))) := hliftPSL f _
      have h2 : q (γ • ((liftPSL f)⁻¹ • z)) = q ((liftPSL f)⁻¹ • z) := hγ _
      have h3 : f (q ((liftPSL f)⁻¹ • z)) = q (liftPSL f • ((liftPSL f)⁻¹ • z)) :=
        (hliftPSL f _).symm
      change q ((liftPSL f * γ * (liftPSL f)⁻¹) • z) = q z
      rw [mul_smul, mul_smul, h1, h2, h3, smul_inv_smul]
    · intro hconj z
      have h1 : q ((liftPSL f * γ * (liftPSL f)⁻¹) • (liftPSL f • z)) = q (liftPSL f • z) :=
        hconj (liftPSL f • z)
      rw [mul_smul, mul_smul, inv_smul_smul] at h1
      have hL : q (liftPSL f • (γ • z)) = f (q (γ • z)) := hliftPSL f (γ • z)
      have hR : q (liftPSL f • z) = f (q z) := hliftPSL f z
      exact f.injective (hL.symm.trans (h1.trans hR))
  let toCoset : (S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S) → N ⧸ Γ.subgroupOf N :=
    fun f ↦ QuotientGroup.mk ⟨liftPSL f, hlift_mem_N f⟩
  refine Finite.of_injective toCoset fun f₁ f₂ heq ↦ ?_
  have hmem : (⟨liftPSL f₁, hlift_mem_N f₁⟩ : N)⁻¹ * ⟨liftPSL f₂, hlift_mem_N f₂⟩ ∈
      Γ.subgroupOf N := QuotientGroup.eq.mp heq
  have hmemΓ : (liftPSL f₁)⁻¹ * liftPSL f₂ ∈ Γ := hmem
  ext x
  obtain ⟨z, rfl⟩ := hq_surj x
  calc
    f₁ (q z) = f₁ (q (((liftPSL f₁)⁻¹ * liftPSL f₂) • z)) := congrArg f₁ (hmemΓ z).symm
    _ = q (liftPSL f₁ • (((liftPSL f₁)⁻¹ * liftPSL f₂) • z)) := (hliftPSL f₁ _).symm
    _ = q (liftPSL f₂ • z) := by rw [← mul_smul, mul_inv_cancel_left]
    _ = f₂ (q z) := hliftPSL f₂ z

/-- **Schwarz--Klein Automorphism Finiteness (`C^ω` biholomorphisms)**: every compact connected
Hausdorff `1`-dimensional complex-analytic manifold `S` of genus `surfaceGenus S ≥ 2` has only
finitely many biholomorphic automorphisms `S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S`. -/
theorem finite_biholomorph_of_two_le_surfaceGenus (S : Type)
    [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S] (hg : 2 ≤ TauCeti.surfaceGenus S) :
    Finite (S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S) := by
  have : IsManifold 𝓘(ℂ) ω S := IsManifold.of_ne_zero ω one_ne_zero inferInstance
  have : LocallyPathConnectedSpace S :=
    ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace 𝓘(ℂ) S
  have : PathConnectedSpace S := ModelWithCorners.pathConnectedSpace 𝓘(ℂ) S
  have : TauCeti.SemilocallySimplyConnectedSpace S :=
    ModelWithCorners.semilocallySimplyConnectedSpace 𝓘(ℂ) S
  obtain ⟨x₀, _, ⟨φ₁, φ₂, hnc_deck⟩, ⟨Ψ⟩⟩ :=
    exists_biholomorph_universalCover_upperHalfPlane_of_two_le_surfaceGenus S hg
  let U := TauCeti.UniversalCover x₀
  let p : U → S := TauCeti.UniversalCover.proj (x₀ := x₀)
  let q : ℍ → S := fun z ↦ p (Ψ.symm z)
  have hq_cont : Continuous q := (TauCeti.UniversalCover.continuous_proj x₀).comp Ψ.symm.continuous
  have hq_open : IsOpenMap q :=
    (TauCeti.UniversalCover.isCoveringMap x₀).isOpenMap.comp Ψ.symm.toHomeomorph.isOpenMap
  have hq_surj : Function.Surjective q :=
    TauCeti.UniversalCover.proj_surjective.comp Ψ.symm.surjective
  let Γ : Subgroup PSL(2, ℝ) := deckPSLSubgroup q
  -- Helper converting each `φ ∈ deck p` into an element of `Γ`.
  have hdeck_to_Γ : ∀ φ : deck p,
      ∃ γ : Γ, ∀ z : ℍ, (γ : PSL(2, ℝ)) • z = Ψ (φ.1 (Ψ.symm z)) := by
    intro φ
    let φ_bihol : U ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ U :=
      { toEquiv := φ.1.toEquiv
        contMDiff_toFun := contMDiff_universalCover_deck x₀ φ
        contMDiff_invFun := contMDiff_universalCover_deck x₀ φ⁻¹ }
    let H : ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ := (Ψ.symm.trans φ_bihol).trans Ψ
    have hH_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H.toHomeomorph :=
      (H.contMDiff.of_le (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable one_ne_zero
    have hH_symm_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H.toHomeomorph.symm :=
      (H.symm.contMDiff.of_le (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable one_ne_zero
    obtain ⟨γ, hγ, -⟩ :=
      Fuchsian.existsUnique_psl_smul_eq_of_biholomorph_upperHalfPlane
        H.toHomeomorph hH_md hH_symm_md
    have hγ_mem : γ ∈ Γ := fun z ↦ by
      have hgz : γ • z = Ψ (φ.1 (Ψ.symm z)) := hγ z
      change p (Ψ.symm (γ • z)) = p (Ψ.symm z)
      rw [hgz, Ψ.symm_apply_apply]
      exact congrFun (deck.comp_eq φ) (Ψ.symm z)
    exact ⟨⟨γ, hγ_mem⟩, fun z ↦ hγ z⟩
  -- Every `γ ∈ Γ` arises from a unique `φ ∈ deck p`, so `Γ` acts freely on `ℍ`.
  have hΓ_to_deck : ∀ γ : Γ, ∃ φ : deck p, ∀ u : U, φ.1 u = Ψ.symm ((γ : PSL(2, ℝ)) • Ψ u) := by
    intro γ
    let h : U ≃ₜ U := Ψ.toHomeomorph.trans
      ((Homeomorph.smul (γ : PSL(2, ℝ))).trans Ψ.toHomeomorph.symm)
    refine ⟨⟨h, deck.mem_iff.mpr (funext fun u ↦ ?_)⟩, fun _ ↦ rfl⟩
    change p (Ψ.symm ((γ : PSL(2, ℝ)) • Ψ u)) = p u
    exact (γ.2 (Ψ u)).trans (congrArg p (Ψ.symm_apply_apply u))
  have : IsCancelSMul Γ ℍ := by
    refine isCancelSMul_iff_eq_one_of_smul_eq.mpr fun γ z hz ↦ ?_
    obtain ⟨φ, hφ⟩ := hΓ_to_deck γ
    have hfix : φ.1 (Ψ.symm z) = Ψ.symm z := by
      rw [hφ, Ψ.apply_symm_apply]; exact congrArg Ψ.symm hz
    have hφ1 : φ = 1 :=
      TauCeti.Deck.eq_of_apply_eq (TauCeti.UniversalCover.isCoveringMap x₀) φ 1 hfix
    apply Subtype.ext
    refine eq_of_smul_eq_smul fun w : ℍ ↦ ?_
    have hw := hφ (Ψ.symm w)
    rw [hφ1, Subgroup.coe_one, Homeomorph.one_apply, Ψ.apply_symm_apply] at hw
    simpa [one_smul] using (congrArg Ψ hw).symm
  -- `Γ` is discrete in `PSL(2, ℝ)` because `q : ℍ → S` is locally injective at `I`.
  have : DiscreteTopology Γ := by
    obtain ⟨O, hOo, hIO, hinjO⟩ :=
      ((TauCeti.UniversalCover.isCoveringMap x₀).isLocalHomeomorph.comp
        Ψ.symm.toHomeomorph.isLocalHomeomorph).isLocallyInjective UpperHalfPlane.I
    refine discreteTopology_iff_isOpen_singleton_one.mpr ?_
    let V : Set PSL(2, ℝ) := (fun g : PSL(2, ℝ) ↦ g • UpperHalfPlane.I) ⁻¹' O
    have hVo : IsOpen V := hOo.preimage (continuous_id.smul continuous_const)
    have hpre : (Subtype.val ⁻¹' V : Set Γ) = {(1 : Γ)} := by
      ext γ
      simp only [mem_preimage, mem_singleton_iff, V]
      refine ⟨fun hγO ↦ ?_, fun h1 ↦ by subst h1; simpa using hIO⟩
      have hq_eq : q ((γ : PSL(2, ℝ)) • UpperHalfPlane.I) = q UpperHalfPlane.I :=
        γ.2 UpperHalfPlane.I
      have hsmul_eq : (γ : PSL(2, ℝ)) • UpperHalfPlane.I = UpperHalfPlane.I :=
        hinjO hγO hIO hq_eq
      exact IsCancelSMul.right_cancel γ 1 UpperHalfPlane.I
        (by simpa [Subgroup.smul_def] using hsmul_eq)
    rw [← hpre]
    exact hVo.preimage continuous_subtype_val
  -- `orbitRel.Quotient Γ ℍ ≃ₜ S`, hence `CompactSpace (orbitRel.Quotient Γ ℍ)`.
  have horb_iff : ∀ z w : ℍ, orbitRel Γ ℍ z w ↔ q z = q w := by
    intro z w
    rw [orbitRel_apply, mem_orbit_iff]
    constructor
    · rintro ⟨γ, rfl⟩; exact γ.2 w
    · intro hq_zw
      obtain ⟨φ, hφ⟩ := (TauCeti.Deck.isRegular_iff_exists_apply_eq.mp
        (TauCeti.UniversalCover.isRegular_proj x₀)).2 hq_zw.symm
      obtain ⟨γ, hγ⟩ := hdeck_to_Γ φ
      refine ⟨γ, ?_⟩
      change (γ : PSL(2, ℝ)) • w = z
      rw [hγ w, hφ, Ψ.apply_symm_apply]
  let eQuot : orbitRel.Quotient Γ ℍ ≃ₜ S :=
    (Homeomorph.Quotient.congrRight (r' := Setoid.ker (⟨q, hq_cont⟩ : C(ℍ, S))) horb_iff).trans
      (Topology.IsQuotientMap.homeomorph (f := ⟨q, hq_cont⟩)
        (hq_open.isQuotientMap hq_cont hq_surj))
  have : CompactSpace (orbitRel.Quotient Γ ℍ) := eQuot.symm.compactSpace
  -- Non-commutativity of `Γ` from `φ₁ * φ₂ ≠ φ₂ * φ₁`.
  obtain ⟨γ₁, hγ₁⟩ := hdeck_to_Γ φ₁
  obtain ⟨γ₂, hγ₂⟩ := hdeck_to_Γ φ₂
  have hnc_Γ : γ₁ * γ₂ ≠ γ₂ * γ₁ := by
    intro hcomm
    apply hnc_deck
    apply Subtype.ext; apply Homeomorph.ext; intro u
    have h := congrArg (fun g : Γ ↦ (g : PSL(2, ℝ)) • Ψ u) hcomm
    simp only [Subgroup.coe_mul, mul_smul, hγ₁, hγ₂, Ψ.symm_apply_apply] at h
    exact Ψ.injective h
  exact finite_biholomorph_of_finite_normalizer_quotient hq_surj
    (finite_normalizer_quotient_of_not_commute Γ hnc_Γ)
    (fun f ↦ exists_psl_lift_of_biholomorph Ψ f)

/-- **Schwarz--Klein Automorphism Finiteness (arbitrary regularity `n ≠ 0`)**: for every nonzero
regularity order `n : ℕ∞ω`, every compact connected Hausdorff `1`-dimensional complex manifold `S`
of genus `surfaceGenus S ≥ 2` has only finitely many `C^n` complex automorphisms
`S ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ S`. -/
theorem finite_diffeomorph_of_ne_zero_of_two_le_surfaceGenus (S : Type)
    [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S] {n : ℕ∞ω} (hn : n ≠ 0)
    (hg : 2 ≤ TauCeti.surfaceGenus S) :
    Finite (S ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ S) := by
  have : Finite (S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S) := finite_biholomorph_of_two_le_surfaceGenus S hg
  exact Finite.of_equiv _ (diffeomorphOrderMulEquiv S (by simp : (ω : ℕ∞ω) ≠ 0) hn).toEquiv

/-- **Schwarz--Klein Automorphism Finiteness Theorem**: every compact connected Hausdorff Riemann
surface `S` (`[ChartedSpace ℂ S]`, `[IsManifold 𝓘(ℂ) 1 S]`) of homological genus
`TauCeti.surfaceGenus S ≥ 2` has a finite conformal automorphism group `S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S`. -/
theorem finite_diffeomorph_of_two_le_surfaceGenus (S : Type)
    [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S] (hg : 2 ≤ TauCeti.surfaceGenus S) :
    Finite (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S) :=
  finite_diffeomorph_of_ne_zero_of_two_le_surfaceGenus S (by simp : (∞ : ℕ∞ω) ≠ 0) hg

/-- Every conformal automorphism `f : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S` of a compact connected Hausdorff Riemann
surface `S` of genus `surfaceGenus S ≥ 2` has finite order. -/
theorem isOfFinOrder_diffeomorph_of_two_le_surfaceGenus {S : Type}
    [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S] (hg : 2 ≤ TauCeti.surfaceGenus S)
    (f : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S) :
    IsOfFinOrder f := by
  have : Finite (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S) := finite_diffeomorph_of_two_le_surfaceGenus S hg
  exact isOfFinOrder_of_finite f

/-- No compact connected Hausdorff Riemann surface `S` of genus `surfaceGenus S ≥ 2` admits a
transitive biholomorphic automorphism group (`Complex.HasTransitiveBiholomorphAut S`). -/
theorem not_hasTransitiveBiholomorphAut_of_two_le_surfaceGenus (S : Type)
    [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S] (hg : 2 ≤ TauCeti.surfaceGenus S) :
    ¬ Complex.HasTransitiveBiholomorphAut S := by
  intro htr
  have : Finite (S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S) := finite_biholomorph_of_two_le_surfaceGenus S hg
  obtain ⟨x₀⟩ := (inferInstance : Nonempty S)
  let c := chartAt ℂ x₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp c.open_target (c x₀)
    (c.map_source (mem_chart_source ℂ x₀))
  have hinj : Function.Injective
      (fun n : ℕ ↦ c.symm (c x₀ + ((r / ((n : ℝ) + 2) : ℝ) : ℂ))) := by
    intro m n hmn
    have hm_mem : c x₀ + ((r / ((m : ℝ) + 2) : ℝ) : ℂ) ∈ c.target := hball (by
      rw [Metric.mem_ball, dist_self_add_left, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      exact div_lt_self hr (by linarith))
    have hn_mem : c x₀ + ((r / ((n : ℝ) + 2) : ℝ) : ℂ) ∈ c.target := hball (by
      rw [Metric.mem_ball, dist_self_add_left, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      exact div_lt_self hr (by linarith))
    have heq := add_left_cancel (c.symm.injOn hm_mem hn_mem hmn)
    have hre : r / ((m : ℝ) + 2) = r / ((n : ℝ) + 2) := Complex.ofReal_injective heq
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hmul : r * ((n : ℝ) + 2) = r * ((m : ℝ) + 2) := (div_eq_div_iff hm2.ne' hn2.ne').mp hre
    have hnat : (m : ℝ) = (n : ℝ) := by nlinarith [hr]
    exact Nat.cast_injective hnat
  have hinf : Infinite S := Infinite.of_injective _ hinj
  have hsurj : Function.Surjective (fun Φ : S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S ↦ Φ x₀) :=
    fun y ↦ (Complex.hasTransitiveBiholomorphAut_iff S).mp htr x₀ y
  exact not_finite_iff_infinite.mpr hinf (Finite.of_surjective _ hsurj)

end GenusAtLeastTwo

/-! ### 4. Hypothesis-Sharpness Counterexamples (under standard Lean axioms) at Genus `0` and Genus
  `1` -/

section LowGenusSharpness

/-- Genus-`0` sharpness: the Riemann sphere `OnePoint ℂ` has infinitely many conformal
automorphisms `(OnePoint ℂ) ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ (OnePoint ℂ)`. -/
theorem infinite_diffeomorph_onePoint_complex :
    Infinite ((OnePoint ℂ) ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ (OnePoint ℂ)) := by
  let φ : ℕ → (OnePoint ℂ) ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ (OnePoint ℂ) := fun n ↦
    diffeomorphOrderMulEquiv (OnePoint ℂ) (by simp : (ω : ℕ∞ω) ≠ 0) (by simp : (∞ : ℕ∞ω) ≠ 0)
      (Complex.riemannSphereMobiusBiholomorph (a := 1) (b := (n : ℂ)) (c := 0) (d := 1)
        (by norm_num))
  refine Infinite.of_injective φ fun m n hmn ↦ ?_
  have heval := DFunLike.congr_fun hmn ((0 : ℂ) : OnePoint ℂ)
  simp only [φ, diffeomorphOrderMulEquiv_apply, Complex.riemannSphereMobiusBiholomorph_apply,
    Complex.mobiusMap_coe, zero_add, one_ne_zero, ↓reduceIte, mul_zero, div_one] at heval
  exact Nat.cast_injective (OnePoint.coe_injective heval)

/-- Combined genus-`0` sharpness witness on `OnePoint ℂ`: `surfaceGenus (OnePoint ℂ) = 0` and
`(OnePoint ℂ) ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ (OnePoint ℂ)` is infinite. -/
theorem genus_zero_sharpness_onePoint_complex :
    TauCeti.surfaceGenus (OnePoint ℂ) = 0 ∧
      Infinite ((OnePoint ℂ) ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ (OnePoint ℂ)) :=
  ⟨TauCeti.surfaceGenus_onePoint_complex, infinite_diffeomorph_onePoint_complex⟩

/-- Every marked complex one-torus `Complex.MarkedComplexTorus τ` (`τ : UpperHalfPlane`) has
homological surface genus `1`. -/
theorem surfaceGenus_markedComplexTorus (τ : UpperHalfPlane) :
    TauCeti.surfaceGenus (Complex.MarkedComplexTorus τ) = 1 := by
  let L : Submodule ℤ ℂ := Complex.periodLattice τ
  have : Module.Free ℤ L := inferInstance
  have : Module.Finite ℤ L := inferInstance
  let ι := Module.Free.ChooseBasisIndex ℤ L
  let b : Module.Basis ι ℤ L := Module.Free.chooseBasis ℤ L
  let eTorus : Complex.MarkedComplexTorus τ ≃ₜ (ι → Circle) :=
    b.orbitRelQuotientLatticeEquiv.toHomeomorph.trans
      (Homeomorph.piCongrRight fun _ : ι ↦ AddCircle.homeomorphCircle one_ne_zero)
  have hcard : Nat.card ι = 2 := by
    rw [Nat.card_eq_fintype_card, ← Module.finrank_eq_card_chooseBasisIndex ℤ L,
      ZLattice.rank ℝ L, Complex.finrank_real_complex]
  rw [eTorus.surfaceGenus_eq, TauCeti.surfaceGenus_pi_circle, hcard]

/-- Genus-`1` sharpness: every marked complex one-torus `Complex.MarkedComplexTorus τ`
(`τ : UpperHalfPlane`) has infinitely many conformal automorphisms
`(Complex.MarkedComplexTorus τ) ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ (Complex.MarkedComplexTorus τ)`. -/
theorem infinite_diffeomorph_markedComplexTorus (τ : UpperHalfPlane) :
    Infinite ((Complex.MarkedComplexTorus τ) ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ (Complex.MarkedComplexTorus τ)) := by
  let φ : ℕ → (Complex.MarkedComplexTorus τ) ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ (Complex.MarkedComplexTorus τ) :=
    fun n ↦
      diffeomorphOrderMulEquiv (Complex.MarkedComplexTorus τ)
        (by simp : (ω : ℕ∞ω) ≠ 0) (by simp : (∞ : ℕ∞ω) ≠ 0)
        (Complex.markedComplexTorusTranslate τ
          (Complex.markedComplexTorusMk τ (1 / ((n : ℂ) + 2))))
  refine Infinite.of_injective φ fun m n hmn ↦ ?_
  have heval := DFunLike.congr_fun hmn (Complex.markedComplexTorusMk τ 0)
  simp only [φ, diffeomorphOrderMulEquiv_apply, Complex.markedComplexTorusTranslate_apply,
    map_zero, zero_add] at heval
  obtain ⟨a, b, hab⟩ := Complex.mem_periodLattice_iff.mp
    (Complex.markedComplexTorusMk_eq_iff.mp heval)
  have hmc : 1 / ((m : ℂ) + 2) = ((1 / ((m : ℝ) + 2) : ℝ) : ℂ) := by push_cast; rfl
  have hnc : 1 / ((n : ℂ) + 2) = ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) := by push_cast; rfl
  rw [hmc, hnc] at hab
  have him := congrArg Complex.im hab
  simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re,
    UpperHalfPlane.coe_im, zero_mul, add_zero, zero_add, Complex.sub_im, Complex.ofReal_im,
    sub_self] at him
  have hb0 : (b : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right τ.im_pos.ne'
  have hre := congrArg Complex.re hab
  simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.intCast_im,
    UpperHalfPlane.coe_re, zero_mul, sub_zero, hb0, add_zero, Complex.sub_re,
    Complex.ofReal_re] at hre
  have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
  have hm_le : 1 / ((m : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  have hn_le : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have ha_lt : -1 < (a : ℝ) ∧ (a : ℝ) < 1 := ⟨by linarith, by linarith⟩
  have ha_int : -1 < a ∧ a < 1 := ⟨by exact_mod_cast ha_lt.1, by exact_mod_cast ha_lt.2⟩
  have ha0 : a = 0 := by omega
  subst ha0
  simp only [Int.cast_zero] at hre
  have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have heq_div : 1 / ((m : ℝ) + 2) = 1 / ((n : ℝ) + 2) := by linarith
  have hmul := (div_eq_div_iff hm2.ne' hn2.ne').mp heq_div
  have hnat : (m : ℝ) = (n : ℝ) := by linarith
  exact Nat.cast_injective hnat

/-- Combined genus-`1` sharpness witness on `Complex.MarkedComplexTorus τ`:
`surfaceGenus (Complex.MarkedComplexTorus τ) = 1` and
`(Complex.MarkedComplexTorus τ) ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ (Complex.MarkedComplexTorus τ)` is infinite. -/
theorem genus_one_sharpness_markedComplexTorus (τ : UpperHalfPlane) :
    TauCeti.surfaceGenus (Complex.MarkedComplexTorus τ) = 1 ∧
      Infinite ((Complex.MarkedComplexTorus τ) ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ (Complex.MarkedComplexTorus τ)) :=
  ⟨surfaceGenus_markedComplexTorus τ, infinite_diffeomorph_markedComplexTorus τ⟩

end LowGenusSharpness

end PaperLib.Analysis.Complex.RiemannSurface
