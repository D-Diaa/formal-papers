module

public import PaperLib.LinearAlgebra.Projectivization.SegreVeronese
public import Mathlib.Geometry.Convex.Cone.Dual
public import Mathlib.Geometry.Convex.Cone.Face.Lattice
public import Mathlib.Geometry.Convex.Cone.Simplicial
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import TauCeti.LinearAlgebra.RootSystem.FundamentalDomain
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Luna--Vust Colored Fans, Wonderful Orbit Stratifications, and Matrix Compactifications

This module develops boundary-divisor wonderful `2^r` orbit stratifications, Luna--Vust valuation
cones and colored fans for spherical embeddings, the simplicial wonderful colored fan of the
adjoint valuation cone together with the antidominant Weyl-chamber fundamental domain, and the
general-`n` projective matrix compactification `ℙ(Mₙ(k))` of `PGLₙ(k)` specializing at `n = 2` to
the rank-one De Concini--Procesi compactification `ℙ(M₂(k)) = PGL₂(k) ⊔ (ℙ¹(k) × ℙ¹(k))` over
arbitrary fields under standard Lean axioms.

## Main declarations

* `MulAction.openStratum`, `MulAction.closedStratum`, `MulAction.IsWonderfulStratification`,
  `MulAction.wonderfulOrbitEquiv`, `MulAction.natCard_wonderfulOrbits`,
  `MulAction.closedStratumOrderEmbedding`, `MulAction.closedStratum_univ_subset_and_nonempty`.
* `SphericalVariety.lunaVustValuationCone`, `SphericalVariety.ColoredCone`,
  `SphericalVariety.ColoredCone.IsColoredFace`, `SphericalVariety.ColoredFan`,
  `SphericalVariety.ColoredFan.IsComplete`, `SphericalVariety.ColoredFan.IsToroidal`,
  `SphericalVariety.ColoredFan.IsWonderful`.
* `SphericalVariety.adjointSimpleRootBasis`, `SphericalVariety.adjointSimpleRootSet`,
  `SphericalVariety.adjointNegCoweightBasis`,
  `SphericalVariety.adjointValuationCone_eq_hull_neg_dualBasis`,
  `SphericalVariety.salient_adjointValuationCone`,
  `SphericalVariety.isSimplicial_adjointValuationCone`,
  `SphericalVariety.adjointColoredFace`, `SphericalVariety.adjointWonderfulColoredFan`,
  `SphericalVariety.isWonderful_adjointWonderfulColoredFan`,
  `SphericalVariety.existsUnique_mem_orbit_weylGroup_antidominantChamber`.
* `SphericalVariety.DeConciniProcesi.matrixBimulLinearEquivN`,
  `SphericalVariety.DeConciniProcesi.instMulActionPGLCompactification`,
  `SphericalVariety.DeConciniProcesi.pglOpenOrbit`,
  `SphericalVariety.DeConciniProcesi.pglOpenOrbitEquiv`,
  `SphericalVariety.DeConciniProcesi.projMatrixRank`,
  `SphericalVariety.DeConciniProcesi.rankStratum`,
  `SphericalVariety.DeConciniProcesi.closedRankStratum`,
  `SphericalVariety.DeConciniProcesi.rankStratum_top_eq_pglOpenOrbit`,
  `SphericalVariety.DeConciniProcesi.rankStratum_one_eq_range_matrixSegre`,
  `SphericalVariety.DeConciniProcesi.rankStratum_transitive`,
  `SphericalVariety.DeConciniProcesi.pglCompactificationOrbitEquiv`,
  `SphericalVariety.DeConciniProcesi.natCard_pglCompactification_orbits`,
  `SphericalVariety.DeConciniProcesi.matrixBimulLinearEquiv`,
  `SphericalVariety.DeConciniProcesi.instMulActionPGL2Compactification`,
  `SphericalVariety.DeConciniProcesi.pgl2BoundaryDivisor`,
  `SphericalVariety.DeConciniProcesi.range_matrixSegre_eq_pgl2BoundaryDivisor`,
  `SphericalVariety.DeConciniProcesi.pgl2BoundarySegreEquiv`,
  `SphericalVariety.DeConciniProcesi.instIsWonderfulStratificationPGL2`,
  `SphericalVariety.DeConciniProcesi.pgl2OpenOrbitEquiv`,
  `SphericalVariety.DeConciniProcesi.natCard_pgl2Compactification_orbits`.
-/

public section

open scoped TensorProduct LinearAlgebra.Projectivization Matrix

/-! ### 1. Wonderful Boundary-Divisor Orbit Stratifications -/

namespace MulAction

section WonderfulStratification

variable {X R_idx : Type*}

/-- The open boundary stratum `X_I^∘ = (⋂ i ∈ I, D_i) \ (⋃ j ∉ I, D_j)` indexed by
`I : Set R_idx`. -/
def openStratum (D : R_idx → Set X) (I : Set R_idx) : Set X :=
  (⋂ i ∈ I, D i) \ (⋃ j ∉ I, D j)

/-- The closed boundary stratum `X_I = ⋂ i ∈ I, D_i` indexed by `I : Set R_idx`. -/
def closedStratum (D : R_idx → Set X) (I : Set R_idx) : Set X := ⋂ i ∈ I, D i

/-- Unfolds `MulAction.openStratum`. -/
theorem openStratum_def (D : R_idx → Set X) (I : Set R_idx) :
    openStratum D I = (⋂ i ∈ I, D i) \ (⋃ j ∉ I, D j) := by rfl

/-- Unfolds `MulAction.closedStratum`. -/
theorem closedStratum_def (D : R_idx → Set X) (I : Set R_idx) :
    closedStratum D I = ⋂ i ∈ I, D i := by rfl

/-- Pointwise characterization `x ∈ openStratum D I ↔ ∀ i, x ∈ D i ↔ i ∈ I`. -/
@[simp, grind =]
theorem mem_openStratum_iff {D : R_idx → Set X} {I : Set R_idx} {x : X} :
    x ∈ openStratum D I ↔ ∀ i, x ∈ D i ↔ i ∈ I := by
  simp only [openStratum, Set.mem_sdiff, Set.mem_iInter, Set.mem_iUnion, not_exists]
  exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨fun hx ↦ by_contra fun hi ↦ h2 i hi hx, h1 i⟩,
    fun h ↦ ⟨fun i hi ↦ (h i).mpr hi, fun j hj hxj ↦ hj ((h j).mp hxj)⟩⟩

/-- Pointwise characterization `x ∈ closedStratum D I ↔ ∀ i ∈ I, x ∈ D i`. -/
@[simp, grind =]
theorem mem_closedStratum_iff {D : R_idx → Set X} {I : Set R_idx} {x : X} :
    x ∈ closedStratum D I ↔ ∀ i ∈ I, x ∈ D i := Set.mem_iInter₂

/-- The open stratum `openStratum D ∅` is `(⋃ i, D i)ᶜ`. -/
@[simp]
theorem openStratum_empty (D : R_idx → Set X) : openStratum D ∅ = (⋃ i, D i)ᶜ := by ext x; simp

/-- The closed stratum `closedStratum D Set.univ` coincides with `openStratum D Set.univ`. -/
@[simp]
theorem closedStratum_univ_eq_openStratum_univ (D : R_idx → Set X) :
    closedStratum D Set.univ = openStratum D Set.univ := by ext x; simp

/-- The open strata `openStratum D I` cover `X`. -/
theorem iUnion_openStratum (D : R_idx → Set X) :
    (⋃ I : Set R_idx, openStratum D I) = Set.univ := by
  ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨{i | x ∈ D i}, mem_openStratum_iff.mpr fun _ ↦ Iff.rfl⟩

/-- Distinct subsets index disjoint open strata. -/
theorem pairwise_disjoint_openStratum (D : R_idx → Set X) :
    Pairwise (Function.onFun Disjoint (openStratum D)) := by
  intro I J hIJ; rw [Function.onFun, Set.disjoint_left]; intro x hxI hxJ
  exact hIJ (Set.ext fun i ↦ (mem_openStratum_iff.mp hxI i).symm.trans
    (mem_openStratum_iff.mp hxJ i))

/-- Every closed stratum decomposes as `⋃ J ⊇ I, openStratum D J`. -/
theorem closedStratum_eq_biUnion_openStratum (D : R_idx → Set X) (I : Set R_idx) :
    closedStratum D I = ⋃ (J : Set R_idx) (_ : I ⊆ J), openStratum D J := by
  ext x; simp only [mem_closedStratum_iff, Set.mem_iUnion, mem_openStratum_iff]
  exact ⟨fun hx ↦ ⟨{i | x ∈ D i}, fun i hi ↦ hx i hi, fun _ ↦ Iff.rfl⟩,
    fun ⟨J, hIJ, hxJ⟩ i hi ↦ (hxJ i).mpr (hIJ hi)⟩

/-- **Wonderful orbit-stratification axiom** for a `G`-action on `X` with boundary divisor family
`D : R_idx → Set X`: each `D i` is `G`-stable and every open stratum `openStratum D I` (`I ⊆ R_idx`,
including `I = ∅`) is a nonempty single `G`-orbit. -/
class IsWonderfulStratification (G : Type*) [Group G] {X R_idx : Type*} [MulAction G X]
    (D : R_idx → Set X) : Prop where
  /-- Each boundary divisor `D i` is invariant under the `G`-action. -/
  smul_mem_divisor (g : G) (i : R_idx) ⦃x : X⦄ : x ∈ D i → g • x ∈ D i
  /-- Every open stratum `X_I^∘` is nonempty. -/
  openStratum_nonempty (I : Set R_idx) : (openStratum D I).Nonempty
  /-- `G` acts transitively on every open stratum `X_I^∘`. -/
  openStratum_transitive (I : Set R_idx) ⦃x y : X⦄ :
    x ∈ openStratum D I → y ∈ openStratum D I → ∃ g : G, g • x = y

section Group

variable (G : Type*) [Group G] [MulAction G X] (D : R_idx → Set X)
  [hW : IsWonderfulStratification G D]

/-- `G`-invariance equivalence `g • x ∈ D i ↔ x ∈ D i` under `IsWonderfulStratification`. -/
theorem smul_mem_divisor_iff (g : G) (i : R_idx) (x : X) :
    g • x ∈ D i ↔ x ∈ D i :=
  ⟨fun h ↦ by simpa using IsWonderfulStratification.smul_mem_divisor g⁻¹ i h,
    fun h ↦ IsWonderfulStratification.smul_mem_divisor g i h⟩

/-- Every open stratum `openStratum D I` is the `G`-orbit of any `x ∈ openStratum D I`. -/
theorem orbit_eq_openStratum {I : Set R_idx} {x : X} (hx : x ∈ openStratum D I) :
    orbit G x = openStratum D I := by
  ext y; simp only [mem_orbit_iff, mem_openStratum_iff] at hx ⊢
  refine ⟨fun ⟨g, hg⟩ i ↦ ?_, fun hy ↦ ?_⟩
  · rw [← hg, smul_mem_divisor_iff G D]; exact hx i
  · exact IsWonderfulStratification.openStratum_transitive (G := G) I
      (mem_openStratum_iff.mpr hx) (mem_openStratum_iff.mpr hy)

/-- **Bijection `𝒫(R) ≃ G \ X`** from subsets `I : Set R_idx` onto the quotient of `G`-orbits. -/
noncomputable def wonderfulOrbitEquiv :
    Set R_idx ≃ orbitRel.Quotient G X where
  toFun I := Quotient.mk'' (IsWonderfulStratification.openStratum_nonempty (G := G) (D := D) I).some
  invFun := Quotient.lift (fun x : X ↦ {i : R_idx | x ∈ D i}) fun x y ⟨g, hg⟩ ↦ by
    ext i; change x ∈ D i ↔ y ∈ D i; rw [← hg, smul_mem_divisor_iff G D]
  left_inv I := by
    ext i
    exact mem_openStratum_iff.mp
      (IsWonderfulStratification.openStratum_nonempty (G := G) (D := D) I).some_mem i
  right_inv q := by
    induction q using Quotient.inductionOn' with | h x =>
    apply Quotient.sound'
    have hx : x ∈ openStratum D {i | x ∈ D i} := mem_openStratum_iff.mpr fun _ ↦ Iff.rfl
    have hx0 := (IsWonderfulStratification.openStratum_nonempty (G := G) (D := D)
      {i | x ∈ D i}).some_mem
    exact IsWonderfulStratification.openStratum_transitive (G := G) _ hx hx0

/-- Evaluating `(wonderfulOrbitEquiv G D).symm` on the orbit of `x` recovers `{i | x ∈ D i}`. -/
@[simp, grind =]
theorem wonderfulOrbitEquiv_symm_mk (x : X) :
    (wonderfulOrbitEquiv G D).symm (Quotient.mk'' x) = {i : R_idx | x ∈ D i} := by rfl

include hW in
/-- **The `2^r` orbit-counting formula**: `Nat.card (G \ X) = 2 ^ Fintype.card R_idx`. -/
theorem natCard_wonderfulOrbits [Fintype R_idx] :
    Nat.card (orbitRel.Quotient G X) = 2 ^ Fintype.card R_idx := by
  rw [← Nat.card_congr (wonderfulOrbitEquiv G D), Nat.card_eq_fintype_card, Fintype.card_set]

/-- **Order-reversing lattice embedding `I ↦ ⋂ i ∈ I, D_i`** of `(Set R_idx)ᵒᵈ` into `Set X`. -/
def closedStratumOrderEmbedding : (Set R_idx)ᵒᵈ ↪o Set X :=
  OrderEmbedding.ofMapLEIff (fun I : (Set R_idx)ᵒᵈ ↦ closedStratum D (OrderDual.ofDual I))
    fun I J ↦ by
      change closedStratum D (OrderDual.ofDual I) ⊆ closedStratum D (OrderDual.ofDual J) ↔
        OrderDual.ofDual J ⊆ OrderDual.ofDual I
      refine ⟨fun h i hiJ ↦ ?_,
        fun h x hx ↦ mem_closedStratum_iff.mpr fun i hiJ ↦ mem_closedStratum_iff.mp hx i (h hiJ)⟩
      obtain ⟨x, hx⟩ :=
        IsWonderfulStratification.openStratum_nonempty (G := G) (D := D) (OrderDual.ofDual I)
      have hxI : x ∈ closedStratum D (OrderDual.ofDual I) :=
        mem_closedStratum_iff.mpr fun j hj ↦ (mem_openStratum_iff.mp hx j).mpr hj
      exact (mem_openStratum_iff.mp hx i).mp (mem_closedStratum_iff.mp (h hxI) i hiJ)

/-- Evaluates `closedStratumOrderEmbedding G D` on `I : (Set R_idx)ᵒᵈ`. -/
@[simp, grind =]
theorem closedStratumOrderEmbedding_apply (I : (Set R_idx)ᵒᵈ) :
    closedStratumOrderEmbedding G D I = closedStratum D (OrderDual.ofDual I) := by rfl

include hW in
/-- Unique minimal closed stratum: `closedStratum D Set.univ` is nonempty and contained in every
`closedStratum D I`. -/
theorem closedStratum_univ_subset_and_nonempty (I : Set R_idx) :
    closedStratum D Set.univ ⊆ closedStratum D I ∧ (closedStratum D Set.univ).Nonempty :=
  ⟨fun _ hx ↦ mem_closedStratum_iff.mpr fun i _ ↦ mem_closedStratum_iff.mp hx i trivial,
    (closedStratum_univ_eq_openStratum_univ D).symm ▸
      IsWonderfulStratification.openStratum_nonempty (G := G) (D := D) Set.univ⟩

end Group

end WonderfulStratification

end MulAction

/-! ### 2. Luna--Vust Valuation Cones, Colored Fans, and Adjoint Weyl Chambers -/

namespace SphericalVariety

section ValuationConeAndColoredFans

/-- **Luna--Vust valuation cone `𝒱(Σ)`** in `Hom_ℚ(ℚ ⊗[ℤ] Λ, ℚ)` cut out by spherical roots
`SphRoots : Set (ℚ ⊗[ℤ] Λ)`: `{v | ∀ γ ∈ SphRoots, v γ ≤ 0}`. -/
noncomputable def lunaVustValuationCone (Λ : Type*) [AddCommGroup Λ]
    (SphRoots : Set (ℚ ⊗[ℤ] Λ)) : PointedCone ℚ (Module.Dual ℚ (ℚ ⊗[ℤ] Λ)) :=
  PointedCone.dual (-Module.Dual.eval ℚ (ℚ ⊗[ℤ] Λ)) SphRoots

/-- Unfolds `SphericalVariety.lunaVustValuationCone`. -/
theorem lunaVustValuationCone_def (Λ : Type*) [AddCommGroup Λ] (SphRoots : Set (ℚ ⊗[ℤ] Λ)) :
    lunaVustValuationCone Λ SphRoots =
      PointedCone.dual (-Module.Dual.eval ℚ (ℚ ⊗[ℤ] Λ)) SphRoots := by rfl

/-- Membership in `lunaVustValuationCone Λ SphRoots` means `v γ ≤ 0` for every `γ ∈ SphRoots`. -/
@[simp, grind =] theorem mem_lunaVustValuationCone_iff {Λ : Type*} [AddCommGroup Λ]
    {SphRoots : Set (ℚ ⊗[ℤ] Λ)} {v : Module.Dual ℚ (ℚ ⊗[ℤ] Λ)} :
    v ∈ lunaVustValuationCone Λ SphRoots ↔ ∀ γ ∈ SphRoots, v γ ≤ 0 := by
  simp [lunaVustValuationCone]

/-- A **Luna--Vust colored cone** `(𝒞, ℱ)` relative to `(Λ, SphRoots)` and color valuation map
`ϱ : Color → Module.Dual ℚ (ℚ ⊗[ℤ] Λ)`. -/
@[ext] structure ColoredCone (Λ : Type*) [AddCommGroup Λ] (SphRoots : Set (ℚ ⊗[ℤ] Λ))
    {Color : Type*} (ϱ : Color → Module.Dual ℚ (ℚ ⊗[ℤ] Λ)) where
  /-- Underlying convex rational cone `𝒞 ⊆ N_ℚ`. -/
  cone : PointedCone ℚ (Module.Dual ℚ (ℚ ⊗[ℤ] Λ))
  /-- Finite subset `ℱ ⊆ 𝒟` of colors. -/
  colors : Finset Color
  /-- `0 ∉ ϱ(ℱ)`. -/
  zero_notMem_image : (0 : Module.Dual ℚ (ℚ ⊗[ℤ] Λ)) ∉ ϱ '' (colors : Set Color)
  /-- Strict convexity (`𝒞 ∩ -𝒞 = {0}`). -/
  salient : (PointedCone.toConvexCone cone).Salient
  /-- Finite generation by `ϱ(ℱ)` together with finitely many vectors in `𝒱(SphRoots)`. -/
  fg_generators : ∃ B : Finset (Module.Dual ℚ (ℚ ⊗[ℤ] Λ)),
    (B : Set (Module.Dual ℚ (ℚ ⊗[ℤ] Λ))) ⊆
      (lunaVustValuationCone Λ SphRoots : Set (Module.Dual ℚ (ℚ ⊗[ℤ] Λ))) ∧
    cone = PointedCone.hull ℚ (ϱ '' (colors : Set Color) ∪ (B : Set (Module.Dual ℚ (ℚ ⊗[ℤ] Λ))))
  /-- Algebraic relative interior of `𝒞` (points outside every proper face) meets `𝒱(SphRoots)`. -/
  relint_meets_valuationCone : ∃ v ∈ cone,
    v ∈ lunaVustValuationCone Λ SphRoots ∧ ∀ F : PointedCone.Face cone, v ∈ F → F = ⊤

/-- Colored face relation `(𝒞', ℱ') ≼ (𝒞, ℱ)`: `𝒞'` is a face of `𝒞` and
`ℱ' = {d ∈ ℱ | ϱ d ∈ 𝒞'}`. -/
def ColoredCone.IsColoredFace {Λ : Type*} [AddCommGroup Λ] {SphRoots : Set (ℚ ⊗[ℤ] Λ)}
    {Color : Type*} {ϱ : Color → Module.Dual ℚ (ℚ ⊗[ℤ] Λ)}
    (c' c : ColoredCone Λ SphRoots ϱ) : Prop :=
  c'.cone.IsFaceOf c.cone ∧ (c'.colors : Set Color) = {d ∈ (c.colors : Set Color) | ϱ d ∈ c'.cone}

/-- Unfolds `SphericalVariety.ColoredCone.IsColoredFace`. -/
theorem ColoredCone.isColoredFace_iff {Λ : Type*} [AddCommGroup Λ]
    {SphRoots : Set (ℚ ⊗[ℤ] Λ)} {Color : Type*} {ϱ : Color → Module.Dual ℚ (ℚ ⊗[ℤ] Λ)}
    (c' c : ColoredCone Λ SphRoots ϱ) :
    c'.IsColoredFace c ↔
      c'.cone.IsFaceOf c.cone ∧
        (c'.colors : Set Color) = {d ∈ (c.colors : Set Color) | ϱ d ∈ c'.cone} := by rfl

/-- A **Luna--Vust colored fan** `𝔉` of colored cones classifying a spherical embedding. -/
@[ext] structure ColoredFan (Λ : Type*) [AddCommGroup Λ] (SphRoots : Set (ℚ ⊗[ℤ] Λ))
    {Color : Type*} (ϱ : Color → Module.Dual ℚ (ℚ ⊗[ℤ] Λ)) where
  /-- Underlying set of colored cones in the fan. -/
  cones : Set (ColoredCone Λ SphRoots ϱ)
  /-- Nonemptiness of `𝔉`. -/
  nonempty : cones.Nonempty
  /-- Finiteness of `𝔉`. -/
  finite : cones.Finite
  /-- Closure under colored faces. -/
  face_closed : ∀ ⦃c⦄, c ∈ cones → ∀ c' : ColoredCone Λ SphRoots ϱ,
    c'.IsColoredFace c → c' ∈ cones
  /-- Intersection along common colored faces on `𝒱(SphRoots)`. -/
  inter_on_valuationCone : ∀ ⦃c₁⦄, c₁ ∈ cones → ∀ ⦃c₂⦄, c₂ ∈ cones →
    ∃ c₀ ∈ cones, c₀.IsColoredFace c₁ ∧ c₀.IsColoredFace c₂ ∧
      ((c₁.cone : Set (Module.Dual ℚ (ℚ ⊗[ℤ] Λ))) ∩
        (c₂.cone : Set (Module.Dual ℚ (ℚ ⊗[ℤ] Λ)))) ∩
        (lunaVustValuationCone Λ SphRoots : Set (Module.Dual ℚ (ℚ ⊗[ℤ] Λ))) =
      (c₀.cone : Set (Module.Dual ℚ (ℚ ⊗[ℤ] Λ))) ∩
        (lunaVustValuationCone Λ SphRoots : Set (Module.Dual ℚ (ℚ ⊗[ℤ] Λ)))

namespace ColoredFan

variable {Λ : Type*} [AddCommGroup Λ] {SphRoots : Set (ℚ ⊗[ℤ] Λ)}
variable {Color : Type*} {ϱ : Color → Module.Dual ℚ (ℚ ⊗[ℤ] Λ)}

/-- A colored fan `𝔉` is **complete** if `𝒱(SphRoots) ⊆ ⋃ (𝒞, ℱ) ∈ 𝔉, 𝒞`. -/
def IsComplete (F : ColoredFan Λ SphRoots ϱ) : Prop :=
  (lunaVustValuationCone Λ SphRoots : Set (Module.Dual ℚ (ℚ ⊗[ℤ] Λ))) ⊆
    ⋃ c ∈ F.cones, (c.cone : Set (Module.Dual ℚ (ℚ ⊗[ℤ] Λ)))

/-- Unfolds `SphericalVariety.ColoredFan.IsComplete`. -/
theorem isComplete_iff (F : ColoredFan Λ SphRoots ϱ) :
    F.IsComplete ↔
      (lunaVustValuationCone Λ SphRoots : Set (Module.Dual ℚ (ℚ ⊗[ℤ] Λ))) ⊆
        ⋃ c ∈ F.cones, (c.cone : Set (Module.Dual ℚ (ℚ ⊗[ℤ] Λ))) := by rfl

/-- A colored fan `𝔉` is **toroidal** if `ℱ = ∅` for every `(𝒞, ℱ) ∈ 𝔉`. -/
def IsToroidal (F : ColoredFan Λ SphRoots ϱ) : Prop := ∀ c ∈ F.cones, c.colors = ∅

/-- Unfolds `SphericalVariety.ColoredFan.IsToroidal`. -/
theorem isToroidal_iff (F : ColoredFan Λ SphRoots ϱ) :
    F.IsToroidal ↔ ∀ c ∈ F.cones, c.colors = ∅ := by rfl

/-- A colored fan `𝔉` is **(rationally) wonderful** if it is toroidal and complete, `SphRoots` is
a finite `ℚ`-basis of `ℚ ⊗[ℤ] Λ`, and the cones of `𝔉` are precisely all faces of `𝒱(SphRoots)`.
Note that requiring `SphRoots` to be a `ℚ`-basis of `ℚ ⊗[ℤ] Λ` captures rational (simplicial)
wonderfulness rather than integral smoothness, which additionally requires `SphRoots` to form a
`ℤ`-basis of `Λ`. -/
def IsWonderful (F : ColoredFan Λ SphRoots ϱ) : Prop :=
  F.IsToroidal ∧ F.IsComplete ∧
    SphRoots.Finite ∧ LinearIndepOn ℚ id SphRoots ∧ Submodule.span ℚ SphRoots = ⊤ ∧
    ∀ C : PointedCone ℚ (Module.Dual ℚ (ℚ ⊗[ℤ] Λ)),
      C.IsFaceOf (lunaVustValuationCone Λ SphRoots) ↔ ∃ c ∈ F.cones, c.cone = C

/-- Unfolds `SphericalVariety.ColoredFan.IsWonderful`. -/
theorem isWonderful_def (F : ColoredFan Λ SphRoots ϱ) :
    F.IsWonderful ↔
      F.IsToroidal ∧ F.IsComplete ∧
        SphRoots.Finite ∧ LinearIndepOn ℚ id SphRoots ∧ Submodule.span ℚ SphRoots = ⊤ ∧
        ∀ C : PointedCone ℚ (Module.Dual ℚ (ℚ ⊗[ℤ] Λ)),
          C.IsFaceOf (lunaVustValuationCone Λ SphRoots) ↔ ∃ c ∈ F.cones, c.cone = C := by rfl

end ColoredFan

end ValuationConeAndColoredFans

section AdjointRootValuationCone

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
variable {P : RootPairing ι ℤ M N} (b : P.Base)

/-- Simple-root `ℚ`-basis of the rationalized root lattice `ℚ ⊗[ℤ] P.rootSpan ℤ`. -/
noncomputable def adjointSimpleRootBasis :
    Module.Basis b.support ℚ (ℚ ⊗[ℤ] P.rootSpan ℤ) :=
  b.toWeightBasisInt.baseChange ℚ

/-- Unfolds `SphericalVariety.adjointSimpleRootBasis`. -/
theorem adjointSimpleRootBasis_def :
    adjointSimpleRootBasis b = b.toWeightBasisInt.baseChange ℚ := by rfl

/-- Set `Δ` of simple roots inside `ℚ ⊗[ℤ] P.rootSpan ℤ`. -/
noncomputable def adjointSimpleRootSet : Set (ℚ ⊗[ℤ] P.rootSpan ℤ) :=
  Set.range (adjointSimpleRootBasis b)

/-- Unfolds `SphericalVariety.adjointSimpleRootSet`. -/
theorem adjointSimpleRootSet_def :
    adjointSimpleRootSet b = Set.range (adjointSimpleRootBasis b) := by rfl

/-- **Strict convexity (`Salient`) of the adjoint valuation cone `𝒱(Δ)`**. -/
theorem salient_adjointValuationCone :
    (PointedCone.toConvexCone
      (lunaVustValuationCone (P.rootSpan ℤ) (adjointSimpleRootSet b))).Salient := by
  rw [PointedCone.salient_iff_inter_neg_eq_singleton]
  ext v
  simp only [Set.mem_inter_iff, Set.mem_neg, SetLike.mem_coe, mem_lunaVustValuationCone_iff,
    LinearMap.neg_apply, Set.mem_singleton_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ (adjointSimpleRootBasis b).ext fun i ↦ ?_, fun h ↦ h ▸ by simp⟩
  have hpos := h1 _ ⟨i, rfl⟩
  have hneg := h2 _ ⟨i, rfl⟩
  simp only [LinearMap.zero_apply]
  linarith

section FiniteIndex

variable [Finite ι]

/-- Negative fundamental coweight `ℚ`-basis `(-ϖ_i^∨)_{i ∈ Δ}` of
`Hom_ℚ(ℚ ⊗[ℤ] P.rootSpan ℤ, ℚ)`. -/
noncomputable def adjointNegCoweightBasis :
    Module.Basis b.support ℚ (Module.Dual ℚ (ℚ ⊗[ℤ] P.rootSpan ℤ)) :=
  let _ : DecidableEq b.support := Classical.decEq b.support
  let _ : Fintype b.support := Fintype.ofFinite b.support
  (adjointSimpleRootBasis b).dualBasis.map (LinearEquiv.neg ℚ)

private theorem adjointNegCoweightBasis_apply_self (i : b.support) :
    adjointNegCoweightBasis b i (adjointSimpleRootBasis b i) = -1 := by
  let _ : DecidableEq b.support := Classical.decEq b.support
  let _ : Fintype b.support := Fintype.ofFinite b.support
  rw [adjointNegCoweightBasis, Module.Basis.map_apply, LinearEquiv.neg_apply,
    LinearMap.neg_apply, Module.Basis.dualBasis_apply_self]
  simp

private theorem adjointNegCoweightBasis_apply_of_ne {i j : b.support} (hij : i ≠ j) :
    adjointNegCoweightBasis b i (adjointSimpleRootBasis b j) = 0 := by
  let _ : DecidableEq b.support := Classical.decEq b.support
  let _ : Fintype b.support := Fintype.ofFinite b.support
  rw [adjointNegCoweightBasis, Module.Basis.map_apply, LinearEquiv.neg_apply,
    LinearMap.neg_apply, Module.Basis.dualBasis_apply_self]
  simp [hij.symm]

private theorem adjointNegCoweightBasis_repr (v : Module.Dual ℚ (ℚ ⊗[ℤ] P.rootSpan ℤ))
    (i : b.support) :
    (adjointNegCoweightBasis b).repr v i = -v (adjointSimpleRootBasis b i) := by
  classical
  let _ : Fintype b.support := Fintype.ofFinite b.support
  have hv : v = ∑ j : b.support, (-v (adjointSimpleRootBasis b j)) •
      adjointNegCoweightBasis b j := by
    refine (adjointSimpleRootBasis b).ext fun k ↦ ?_
    rw [LinearMap.sum_apply, Finset.sum_eq_single k]
    · simp [adjointNegCoweightBasis_apply_self]
    · intro j _ hjk; simp [adjointNegCoweightBasis_apply_of_ne b hjk]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  conv_lhs => rw [hv]
  rw [Module.Basis.repr_sum_self]

/-- **Adjoint valuation cone equals conic hull of negative fundamental coweights**: for any
integral root pairing `P` with base `b`, `𝒱(Δ) = Cone(-ϖ_i^∨ : i ∈ Δ)`. -/
theorem adjointValuationCone_eq_hull_neg_dualBasis :
    lunaVustValuationCone (P.rootSpan ℤ) (adjointSimpleRootSet b) =
      PointedCone.hull ℚ (Set.range (adjointNegCoweightBasis b)) := by
  classical
  let _ : Fintype b.support := Fintype.ofFinite b.support
  apply le_antisymm
  · intro v hv
    rw [← (adjointNegCoweightBasis b).sum_repr v]
    refine Submodule.sum_mem (PointedCone.hull ℚ (Set.range (adjointNegCoweightBasis b)))
      fun i _ ↦ ?_
    have hnonneg : 0 ≤ (adjointNegCoweightBasis b).repr v i := by
      rw [adjointNegCoweightBasis_repr, neg_nonneg]
      exact mem_lunaVustValuationCone_iff.mp hv _ ⟨i, rfl⟩
    exact PointedCone.smul_mem _ hnonneg (PointedCone.subset_hull ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine mem_lunaVustValuationCone_iff.mpr ?_
    rintro _ ⟨j, rfl⟩
    rcases eq_or_ne i j with rfl | hij
    · rw [adjointNegCoweightBasis_apply_self]; norm_num
    · rw [adjointNegCoweightBasis_apply_of_ne b hij]

/-- **Simpliciality of the adjoint valuation cone `𝒱(Δ)`**. -/
theorem isSimplicial_adjointValuationCone :
    (lunaVustValuationCone (P.rootSpan ℤ) (adjointSimpleRootSet b)).IsSimplicial := by
  rw [adjointValuationCone_eq_hull_neg_dualBasis]
  refine PointedCone.IsSimplicial.hull (Set.finite_range _) ?_
  rw [linearIndepOn_id_range_iff (adjointNegCoweightBasis b).injective]
  exact (adjointNegCoweightBasis b).linearIndependent

private noncomputable def adjointFaceCone (J : Finset b.support) :
    PointedCone ℚ (Module.Dual ℚ (ℚ ⊗[ℤ] P.rootSpan ℤ)) :=
  PointedCone.hull ℚ (adjointNegCoweightBasis b '' (J : Set b.support))

private theorem mem_adjointFaceCone_iff (J : Finset b.support)
    (v : Module.Dual ℚ (ℚ ⊗[ℤ] P.rootSpan ℤ)) :
    v ∈ adjointFaceCone b J ↔
      (∀ i : b.support, 0 ≤ (adjointNegCoweightBasis b).repr v i) ∧
      (∀ i : b.support, i ∉ J → (adjointNegCoweightBasis b).repr v i = 0) := by
  classical
  let _ : Fintype b.support := Fintype.ofFinite b.support
  let C : PointedCone ℚ (Module.Dual ℚ (ℚ ⊗[ℤ] P.rootSpan ℤ)) :=
    { carrier := {w | (∀ i, 0 ≤ (adjointNegCoweightBasis b).repr w i) ∧
        (∀ i, i ∉ J → (adjointNegCoweightBasis b).repr w i = 0)}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy ↦ ⟨fun i ↦ by
          rw [map_add, Finsupp.coe_add, Pi.add_apply]; exact add_nonneg (hx.1 i) (hy.1 i),
        fun i hi ↦ by rw [map_add, Finsupp.coe_add, Pi.add_apply, hx.2 i hi, hy.2 i hi, add_zero]⟩
      smul_mem' := fun c x hx ↦ ⟨fun i ↦ by
          rw [← Nonneg.coe_smul, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
          exact mul_nonneg c.2 (hx.1 i),
        fun i hi ↦ by
          rw [← Nonneg.coe_smul, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
            hx.2 i hi, mul_zero]⟩ }
  have hC : adjointFaceCone b J = C := by
    apply le_antisymm
    · rw [adjointFaceCone, Submodule.span_le]
      rintro _ ⟨i, hiJ, rfl⟩
      refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
      · simp only [Module.Basis.repr_self, Finsupp.single_apply]; split_ifs <;> norm_num
      · have hij : i ≠ j := fun h ↦ hj (h ▸ hiJ)
        simp [Module.Basis.repr_self, hij]
    · intro w hw
      have hw_sum : w = ∑ i ∈ J, ((adjointNegCoweightBasis b).repr w i) •
          adjointNegCoweightBasis b i := by
        conv_lhs => rw [← (adjointNegCoweightBasis b).sum_repr w]
        symm
        refine Finset.sum_subset (Finset.subset_univ J) fun i _ hi ↦ by rw [hw.2 i hi, zero_smul]
      rw [hw_sum]
      exact Submodule.sum_mem _ fun i hi ↦
        PointedCone.smul_mem _ (hw.1 i) (PointedCone.subset_hull ⟨i, hi, rfl⟩)
  rw [hC]; rfl

private theorem isFaceOf_adjointFaceCone_iff {J₁ J₂ : Finset b.support} (hJ : J₁ ⊆ J₂) :
    (adjointFaceCone b J₁).IsFaceOf (adjointFaceCone b J₂) where
  le v hv := by
    rw [mem_adjointFaceCone_iff] at hv ⊢
    exact ⟨hv.1, fun i hi ↦ hv.2 i fun hi₁ ↦ hi (hJ hi₁)⟩
  mem_of_smul_add_mem {x y a} hx hy ha hxy := by
    rw [mem_adjointFaceCone_iff] at hx hy hxy ⊢
    refine ⟨hx.1, fun i hi ↦ ?_⟩
    have hsum := hxy.2 i hi
    simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at hsum
    have hmul0 : a * (adjointNegCoweightBasis b).repr x i = 0 := by
      linarith [mul_nonneg ha.le (hx.1 i), hy.1 i]
    exact (mul_eq_zero.mp hmul0).resolve_left ha.ne'

private theorem adjointValuationCone_eq_topFace [Fintype b.support] :
    lunaVustValuationCone (P.rootSpan ℤ) (adjointSimpleRootSet b) =
      adjointFaceCone b Finset.univ := by
  rw [adjointValuationCone_eq_hull_neg_dualBasis, adjointFaceCone]; simp

private theorem eq_adjointFaceCone_of_isFaceOf
    {C : PointedCone ℚ (Module.Dual ℚ (ℚ ⊗[ℤ] P.rootSpan ℤ))}
    (hC : C.IsFaceOf (lunaVustValuationCone (P.rootSpan ℤ) (adjointSimpleRootSet b))) :
    ∃ J : Finset b.support, C = adjointFaceCone b J := by
  classical
  let _ : Fintype b.support := Fintype.ofFinite b.support
  let J : Finset b.support := Finset.univ.filter fun i ↦ adjointNegCoweightBasis b i ∈ C
  refine ⟨J, le_antisymm ?_ ?_⟩
  · intro v hv
    have hvV := hC.le hv
    rw [adjointValuationCone_eq_topFace, mem_adjointFaceCone_iff] at hvV
    rw [mem_adjointFaceCone_iff]
    refine ⟨hvV.1, fun i hi ↦ by_contra fun hne ↦ ?_⟩
    have hpos : 0 < (adjointNegCoweightBasis b).repr v i :=
      lt_of_le_of_ne (hvV.1 i) (Ne.symm hne)
    have hsum : ∑ j : b.support, ((adjointNegCoweightBasis b).repr v j) •
        adjointNegCoweightBasis b j ∈ C := by rwa [(adjointNegCoweightBasis b).sum_repr v]
    have hgen : ∀ j : b.support, adjointNegCoweightBasis b j ∈
        lunaVustValuationCone (P.rootSpan ℤ) (adjointSimpleRootSet b) := fun j ↦ by
      rw [adjointValuationCone_eq_hull_neg_dualBasis]; exact PointedCone.subset_hull ⟨j, rfl⟩
    exact hi (Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, hC.mem_of_sum_smul_mem hgen hvV.1 hsum i hpos⟩)
  · rw [adjointFaceCone, Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2

/-- Toroidal colored cone `(adjointFaceCone b J, ∅)` indexed by `J : Finset b.support`. -/
noncomputable def adjointColoredFace (J : Finset b.support) :
    ColoredCone (P.rootSpan ℤ) (adjointSimpleRootSet b)
      (Empty.elim : Empty → Module.Dual ℚ (ℚ ⊗[ℤ] P.rootSpan ℤ)) where
  cone := adjointFaceCone b J
  colors := ∅
  zero_notMem_image := by simp
  salient := by
    classical
    let _ : Fintype b.support := Fintype.ofFinite b.support
    have hle : adjointFaceCone b J ≤
        lunaVustValuationCone (P.rootSpan ℤ) (adjointSimpleRootSet b) := by
      rw [adjointValuationCone_eq_topFace]
      exact (isFaceOf_adjointFaceCone_iff b (Finset.subset_univ J)).le
    intro x hx hx0 hnegx
    exact salient_adjointValuationCone b x (hle hx) hx0 (hle hnegx)
  fg_generators := by
    classical
    let _ : Fintype b.support := Fintype.ofFinite b.support
    refine ⟨J.image (adjointNegCoweightBasis b), ?_, by simp [adjointFaceCone]⟩
    rw [Finset.coe_image, adjointValuationCone_eq_topFace]
    exact PointedCone.subset_hull.trans (isFaceOf_adjointFaceCone_iff b (Finset.subset_univ J)).le
  relint_meets_valuationCone := by
    classical
    let _ : Fintype b.support := Fintype.ofFinite b.support
    have hv_mem : ∑ i ∈ J, adjointNegCoweightBasis b i ∈ adjointFaceCone b J :=
      Submodule.sum_mem _ fun i hi ↦ PointedCone.subset_hull ⟨i, hi, rfl⟩
    have hv_val : ∑ i ∈ J, adjointNegCoweightBasis b i ∈
        lunaVustValuationCone (P.rootSpan ℤ) (adjointSimpleRootSet b) := by
      rw [adjointValuationCone_eq_topFace]
      exact (isFaceOf_adjointFaceCone_iff b (Finset.subset_univ J)).le hv_mem
    refine ⟨∑ i ∈ J, adjointNegCoweightBasis b i, hv_mem, hv_val, fun F hF ↦ top_unique ?_⟩
    let F_cone : PointedCone ℚ (Module.Dual ℚ (ℚ ⊗[ℤ] P.rootSpan ℤ)) := F.toPointedCone
    change adjointFaceCone b J ≤ F_cone
    rw [adjointFaceCone, Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    have hsub : ∑ j : {x // x ∈ J}, adjointNegCoweightBasis b j.1 ∈ F_cone := by
      simpa [F_cone, Finset.univ_eq_attach, Finset.sum_attach] using hF
    exact F.isFaceOf.mem_of_sum_mem
      (fun j : {x // x ∈ J} ↦ PointedCone.subset_hull ⟨j.1, j.2, rfl⟩) hsub ⟨i, hi⟩

/-- The color set of `adjointColoredFace b J` is empty. -/
@[simp, grind =]
theorem adjointColoredFace_colors (J : Finset b.support) :
    (adjointColoredFace b J).colors = ∅ := by rfl

/-- **Wonderful colored fan of the adjoint valuation cone `𝒱(Δ)`**, consisting of the `2^r`
colorless faces `adjointColoredFace b J` (`J ⊆ Δ`). -/
noncomputable def adjointWonderfulColoredFan :
    ColoredFan (P.rootSpan ℤ) (adjointSimpleRootSet b)
      (Empty.elim : Empty → Module.Dual ℚ (ℚ ⊗[ℤ] P.rootSpan ℤ)) where
  cones := Set.range (adjointColoredFace b)
  nonempty := ⟨adjointColoredFace b ∅, ⟨∅, rfl⟩⟩
  finite := Set.finite_range (adjointColoredFace b)
  face_closed := by
    classical
    let _ : Fintype b.support := Fintype.ofFinite b.support
    rintro _ ⟨J, rfl⟩ c' ⟨hc'face, _⟩
    have hV : c'.cone.IsFaceOf
        (lunaVustValuationCone (P.rootSpan ℤ) (adjointSimpleRootSet b)) := by
      rw [adjointValuationCone_eq_topFace]
      exact hc'face.trans (isFaceOf_adjointFaceCone_iff b (Finset.subset_univ J))
    obtain ⟨J', hJ'⟩ := eq_adjointFaceCone_of_isFaceOf b hV
    refine ⟨J', ?_⟩
    ext1
    · exact hJ'.symm
    · exact Subsingleton.elim _ _
  inter_on_valuationCone := by
    classical
    let _ : Fintype b.support := Fintype.ofFinite b.support
    rintro _ ⟨J₁, rfl⟩ _ ⟨J₂, rfl⟩
    refine ⟨adjointColoredFace b (J₁ ∩ J₂), ⟨J₁ ∩ J₂, rfl⟩,
      ⟨isFaceOf_adjointFaceCone_iff b Finset.inter_subset_left, by simp [adjointColoredFace]⟩,
      ⟨isFaceOf_adjointFaceCone_iff b Finset.inter_subset_right, by simp [adjointColoredFace]⟩,
      ?_⟩
    ext v
    simp only [adjointColoredFace, Set.mem_inter_iff, SetLike.mem_coe,
      adjointValuationCone_eq_topFace, mem_adjointFaceCone_iff, Finset.mem_univ, not_true_eq_false,
      IsEmpty.forall_iff, Finset.mem_inter, not_and_or]
    exact ⟨fun ⟨⟨⟨hpos, h₁⟩, ⟨_, h₂⟩⟩, hv⟩ ↦
        ⟨⟨hpos, fun i hi ↦ hi.elim (h₁ i) (h₂ i)⟩, hv⟩,
      fun ⟨⟨hpos, h₁₂⟩, hv⟩ ↦
        ⟨⟨⟨hpos, fun i hi ↦ h₁₂ i (Or.inl hi)⟩, ⟨hpos, fun i hi ↦ h₁₂ i (Or.inr hi)⟩⟩, hv⟩⟩

/-- Underlying cone set of `adjointWonderfulColoredFan b`. -/
@[simp, grind =]
theorem cones_adjointWonderfulColoredFan :
    (adjointWonderfulColoredFan b).cones = Set.range (adjointColoredFace b) := by rfl

/-- **The face fan `adjointWonderfulColoredFan b` of `(𝒱(Δ), ∅)` is wonderful**. -/
theorem isWonderful_adjointWonderfulColoredFan :
    (adjointWonderfulColoredFan b).IsWonderful := by
  classical
  let _ : Fintype b.support := Fintype.ofFinite b.support
  refine ⟨by rintro _ ⟨J, rfl⟩; rfl, ?_, Set.finite_range _, ?_, ?_, fun C ↦ ?_⟩
  · intro v hv
    simp only [adjointWonderfulColoredFan, Set.mem_iUnion, SetLike.mem_coe]
    refine ⟨adjointColoredFace b Finset.univ, ⟨Finset.univ, rfl⟩, ?_⟩
    change v ∈ adjointFaceCone b Finset.univ
    rwa [← adjointValuationCone_eq_topFace]
  · rw [adjointSimpleRootSet, linearIndepOn_id_range_iff (adjointSimpleRootBasis b).injective]
    exact (adjointSimpleRootBasis b).linearIndependent
  · rw [adjointSimpleRootSet, (adjointSimpleRootBasis b).span_eq]
  · refine ⟨fun hC ↦ ?_, ?_⟩
    · obtain ⟨J, rfl⟩ := eq_adjointFaceCone_of_isFaceOf b hC
      exact ⟨adjointColoredFace b J, ⟨J, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨J, rfl⟩, rfl⟩
      rw [adjointValuationCone_eq_topFace]
      exact isFaceOf_adjointFaceCone_iff b (Finset.subset_univ J)

/-- **Weyl-group fundamental domain property of the antidominant coweight chamber**: for a reduced
crystallographic rational root system `P'` with base `b'`, every coweight `y` has a unique
`P'.flip.weylGroup`-orbit representative in `{z | ∀ i ∈ b'.support, P'.root' i z ≤ 0}`. -/
theorem existsUnique_mem_orbit_weylGroup_antidominantChamber
    {M_ℚ N_ℚ : Type*} [AddCommGroup M_ℚ] [Module ℚ M_ℚ] [AddCommGroup N_ℚ] [Module ℚ N_ℚ]
    (P' : RootPairing ι ℚ M_ℚ N_ℚ) [P'.IsRootSystem] [P'.IsCrystallographic] [P'.IsReduced]
    (b' : P'.Base) (y : N_ℚ) :
    ∃! z : N_ℚ, z ∈ MulAction.orbit P'.flip.weylGroup y ∧
      ∀ i ∈ b'.support, P'.root' i z ≤ 0 := by
  have hdom := TauCeti.existsUnique_mem_orbit_inter_dominantChamber P'.flip b'.flip (-y)
  have hiff : ∀ z : N_ℚ,
      (z ∈ MulAction.orbit P'.flip.weylGroup y ∧ ∀ i ∈ b'.support, P'.root' i z ≤ 0) ↔
        -z ∈ MulAction.orbit P'.flip.weylGroup (-y) ∩
          RootPairing.dominantChamber P'.flip b'.flip := fun z ↦ by
    rw [Set.mem_inter_iff, RootPairing.mem_dominantChamber]
    refine and_congr ?_ (forall₂_congr fun i _ ↦ ?_)
    · simp only [MulAction.mem_orbit_iff]
      exact ⟨fun ⟨g, hg⟩ ↦ ⟨g, by rw [← hg, smul_neg]⟩,
        fun ⟨g, hg⟩ ↦ ⟨g, neg_injective (by rw [← hg, smul_neg])⟩⟩
    · change P'.toLinearMap (P'.root i) z ≤ 0 ↔ 0 ≤ P'.flip.coroot' i (-z)
      simp [RootPairing.coroot']
  obtain ⟨w, hw, huniq⟩ := hdom
  refine ⟨-w, (hiff (-w)).mpr (by simpa using hw), fun z hz ↦ ?_⟩
  exact neg_injective (by simpa using huniq (-z) ((hiff z).mp hz))

end FiniteIndex

end AdjointRootValuationCone

/-! ### 3. General-`n` `PGLₙ` Matrix Compactification and Determinantal Rank Stratification -/

namespace DeConciniProcesi
open Projectivization _root_.Matrix
section GeneralN
variable {k : Type*} [Field k]

/-- Left-right `(g₁, g₂)`-bimultiplication `M ↦ g₁ M g₂⁻¹` on `Matrix (Fin n) (Fin n) k` as a
`k`-linear equivalence. -/
@[expose] def matrixBimulLinearEquivN {n : ℕ}
    (g : GeneralLinearGroup (Fin n) k × GeneralLinearGroup (Fin n) k) :
    _root_.Matrix (Fin n) (Fin n) k ≃ₗ[k] _root_.Matrix (Fin n) (Fin n) k where
  toFun M := (g.1 : _root_.Matrix (Fin n) (Fin n) k) * M *
    ((g.2⁻¹ : _) : _root_.Matrix (Fin n) (Fin n) k)
  map_add' M N := by rw [_root_.Matrix.mul_add, _root_.Matrix.add_mul]
  map_smul' r M := by simp
  invFun M := ((g.1⁻¹ : _) : _root_.Matrix (Fin n) (Fin n) k) * M *
    (g.2 : _root_.Matrix (Fin n) (Fin n) k)
  left_inv M := by simp [_root_.Matrix.mul_assoc]
  right_inv M := by simp [_root_.Matrix.mul_assoc]

/-- Evaluates `matrixBimulLinearEquivN g M` as `g₁ * M * g₂⁻¹`. -/
@[simp, grind =] theorem matrixBimulLinearEquivN_apply {n : ℕ}
    (g : GeneralLinearGroup (Fin n) k × GeneralLinearGroup (Fin n) k)
    (M : _root_.Matrix (Fin n) (Fin n) k) :
    matrixBimulLinearEquivN g M =
      (g.1 : _root_.Matrix (Fin n) (Fin n) k) * M *
        ((g.2⁻¹ : _) : _root_.Matrix (Fin n) (Fin n) k) := rfl

/-- Scoped `GLₙ(k) × GLₙ(k)`-action `(g₁, g₂) • [M] = [g₁ M g₂⁻¹]` on
`ℙ k (Matrix (Fin n) (Fin n) k)`. -/
scoped instance instMulActionPGLCompactification {n : ℕ} :
    MulAction (GeneralLinearGroup (Fin n) k × GeneralLinearGroup (Fin n) k)
      (ℙ k (_root_.Matrix (Fin n) (Fin n) k)) where
  smul g x := Projectivization.map (matrixBimulLinearEquivN g).toLinearMap
    (matrixBimulLinearEquivN g).injective x
  one_smul x := by
    induction x using Projectivization.ind with | h M hM =>
    change Projectivization.map _ _ (Projectivization.mk k M hM) = Projectivization.mk k M hM
    rw [Projectivization.map_mk, Projectivization.mk_eq_mk_iff']
    exact ⟨1, by simp [matrixBimulLinearEquivN]⟩
  mul_smul g h x := by
    induction x using Projectivization.ind with | h M hM =>
    change Projectivization.map _ _ (Projectivization.mk k M hM) =
      Projectivization.map _ _ (Projectivization.map _ _ (Projectivization.mk k M hM))
    rw [Projectivization.map_mk, Projectivization.map_mk, Projectivization.map_mk,
      Projectivization.mk_eq_mk_iff']
    exact ⟨1, by simp [matrixBimulLinearEquivN, _root_.mul_inv_rev, _root_.Matrix.mul_assoc]⟩

/-- Explicit formula `(g₁, g₂) • [M] = [g₁ M g₂⁻¹]` on `ℙ k (Matrix (Fin n) (Fin n) k)`. -/
@[simp, grind =] theorem pgl_smul_mk {n : ℕ}
    (g : GeneralLinearGroup (Fin n) k × GeneralLinearGroup (Fin n) k)
    {M : _root_.Matrix (Fin n) (Fin n) k} (hM : M ≠ 0) :
    g • Projectivization.mk k M hM =
      Projectivization.mk k (matrixBimulLinearEquivN g M)
        ((map_zero (matrixBimulLinearEquivN g)) ▸ (matrixBimulLinearEquivN g).injective.ne hM) :=
  rfl

variable (k) in
/-- Open `PGLₙ(k)` orbit `{[M] ∈ ℙ(Mₙ(k)) | det M ≠ 0}` in `ℙ(Mₙ(k))`. -/
@[expose] def pglOpenOrbit (n : ℕ) : Set (ℙ k (_root_.Matrix (Fin n) (Fin n) k)) :=
  {x | x.rep.det ≠ 0}

variable (k) in
/-- Unfolds `SphericalVariety.DeConciniProcesi.pglOpenOrbit`. -/
theorem pglOpenOrbit_def (n : ℕ) : pglOpenOrbit k n = {x | x.rep.det ≠ 0} := rfl

/-- Representative-independent determinantal criterion `[M] ∈ pglOpenOrbit k n ↔ M.det ≠ 0`. -/
@[simp, grind =] theorem mk_mem_pglOpenOrbit_iff {n : ℕ} {M : _root_.Matrix (Fin n) (Fin n) k}
    (hM : M ≠ 0) : Projectivization.mk k M hM ∈ pglOpenOrbit k n ↔ M.det ≠ 0 := by
  change (Projectivization.mk k M hM).rep.det ≠ 0 ↔ M.det ≠ 0
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff k _ _ _ _).mp
    (Projectivization.mk_rep (Projectivization.mk k M hM)).symm
  have hdet : M.det = (c : k) ^ n * (Projectivization.mk k M hM).rep.det := by
    calc M.det = (c • (Projectivization.mk k M hM).rep).det := congrArg _root_.Matrix.det hc.symm
      _ = (c : k) ^ n * (Projectivization.mk k M hM).rep.det := by
        rw [Units.smul_def, _root_.Matrix.det_smul, Fintype.card_fin]
  rw [hdet]
  exact ⟨fun h hm ↦ h ((mul_eq_zero.mp hm).resolve_left (pow_ne_zero n c.ne_zero)),
    fun h hm ↦ h (by rw [hm, mul_zero])⟩

/-- Any element of `GLₙ(k)` (`n ≠ 0`) has nonzero underlying matrix. -/
theorem gl_coe_ne_zero {n : ℕ} [NeZero n] (g : GeneralLinearGroup (Fin n) k) :
    (g : _root_.Matrix (Fin n) (Fin n) k) ≠ 0 := fun h ↦
  g.det_ne_zero (by rw [h, _root_.Matrix.det_zero])

variable (k) in
/-- **General-`n` open-orbit bijection `PGLₙ(k) ≃ pglOpenOrbit k n`** identifying
`{[M] ∈ ℙ(Mₙ(k)) | det M ≠ 0}` with `Matrix.ProjGenLinGroup (Fin n) k` for `n ≠ 0`. -/
@[expose] noncomputable def pglOpenOrbitEquiv (n : ℕ) [NeZero n] :
    ProjGenLinGroup (Fin n) k ≃ pglOpenOrbit k n :=
  Equiv.ofBijective
    (Quotient.lift
      (fun g : GeneralLinearGroup (Fin n) k ↦
        (⟨Projectivization.mk k (g : _root_.Matrix (Fin n) (Fin n) k) (gl_coe_ne_zero g),
          (mk_mem_pglOpenOrbit_iff _).mpr g.det_ne_zero⟩ : pglOpenOrbit k n))
      fun g₁ g₂ hrel ↦ by
        apply Subtype.ext
        obtain ⟨c, hc⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp (Quotient.sound hrel)
        rw [Projectivization.mk_eq_mk_iff']; refine ⟨(c⁻¹ : kˣ), ?_⟩
        have hval := congrArg (fun x : GeneralLinearGroup (Fin n) k ↦
          (x : _root_.Matrix (Fin n) (Fin n) k)) hc
        simp only [Units.val_mul, GeneralLinearGroup.coe_scalar] at hval; rw [← hval]; ext i j
        simp only [_root_.Matrix.smul_apply, smul_eq_mul, _root_.Matrix.scalar_apply,
          _root_.Matrix.mul_diagonal, Units.val_inv_eq_inv_val]
        rw [mul_left_comm, inv_mul_cancel₀ c.ne_zero, mul_one])
    ⟨fun q₁ q₂ hq ↦ by
      induction q₁ using ProjGenLinGroup.induction_on with | mk g₁ =>
      induction q₂ using ProjGenLinGroup.induction_on with | mk g₂ =>
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff k _ _ _ _).mp (congrArg Subtype.val hq)
      rw [ProjGenLinGroup.mk_eq_mk_iff]; refine ⟨c⁻¹, Units.ext ?_⟩
      simp only [Units.val_mul, GeneralLinearGroup.coe_scalar]; rw [← hc, Units.smul_def]; ext i j
      simp only [_root_.Matrix.smul_apply, smul_eq_mul, _root_.Matrix.scalar_apply,
        _root_.Matrix.mul_diagonal, Units.val_inv_eq_inv_val]
      rw [mul_right_comm, mul_inv_cancel₀ c.ne_zero, one_mul],
     fun ⟨x, hx⟩ ↦ by
      induction x using Projectivization.ind with | h M hM =>
      exact ⟨ProjGenLinGroup.mk
        (GeneralLinearGroup.mk'' M ((mk_mem_pglOpenOrbit_iff hM).mp hx).isUnit), Subtype.ext rfl⟩⟩

/-- Evaluates `pglOpenOrbitEquiv k n (ProjGenLinGroup.mk g)` as `[g] ∈ ℙ(Mₙ(k))`. -/
@[simp, grind =] theorem coe_pglOpenOrbitEquiv_mk {n : ℕ} [NeZero n]
    (g : GeneralLinearGroup (Fin n) k) :
    (pglOpenOrbitEquiv k n (ProjGenLinGroup.mk g) : ℙ k (_root_.Matrix (Fin n) (Fin n) k)) =
      Projectivization.mk k (g : _root_.Matrix (Fin n) (Fin n) k) (gl_coe_ne_zero g) := rfl

/-- Well-defined matrix rank `projMatrixRank x = x.rep.rank` on `ℙ(Mₙ(k))`. -/
@[expose] noncomputable def projMatrixRank {n : ℕ}
    (x : ℙ k (_root_.Matrix (Fin n) (Fin n) k)) : ℕ := x.rep.rank

/-- Unfolds `SphericalVariety.DeConciniProcesi.projMatrixRank`. -/
theorem projMatrixRank_def {n : ℕ} (x : ℙ k (_root_.Matrix (Fin n) (Fin n) k)) :
    projMatrixRank x = x.rep.rank := rfl

/-- Representative independence `projMatrixRank [M] = M.rank`. -/
@[simp, grind =] theorem projMatrixRank_mk {n : ℕ} {M : _root_.Matrix (Fin n) (Fin n) k}
    (hM : M ≠ 0) : projMatrixRank (Projectivization.mk k M hM) = M.rank := by
  change (Projectivization.mk k M hM).rep.rank = M.rank
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff k _ _ _ _).mp
    (Projectivization.mk_rep (Projectivization.mk k M hM)).symm
  have hrank : M.rank = ((c : k) • (Projectivization.mk k M hM).rep).rank := by
    rw [← Units.smul_def, hc]
  rw [hrank, _root_.Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero c.ne_zero)]

/-- Every point `x ∈ ℙ(Mₙ(k))` has `1 ≤ projMatrixRank x`. -/
theorem one_le_projMatrixRank {n : ℕ} (x : ℙ k (_root_.Matrix (Fin n) (Fin n) k)) :
    1 ≤ projMatrixRank x := by
  induction x using Projectivization.ind with | h M hM =>
  rw [projMatrixRank_mk]; by_contra! hlt
  have hcol : Submodule.span k (Set.range M.col) = ⊥ := by
    rw [_root_.Matrix.rank_eq_finrank_span_cols] at hlt
    exact Submodule.finrank_eq_zero.mp (Nat.lt_one_iff.mp hlt)
  apply hM; ext i j
  have hmem : M.col j ∈ (⊥ : Submodule k (Fin n → k)) := hcol ▸ Submodule.subset_span ⟨j, rfl⟩
  rw [Submodule.mem_bot] at hmem; exact congrFun hmem i

/-- Every point `x ∈ ℙ(Mₙ(k))` satisfies `projMatrixRank x ≤ n`. -/
theorem projMatrixRank_le {n : ℕ} (x : ℙ k (_root_.Matrix (Fin n) (Fin n) k)) :
    projMatrixRank x ≤ n := by
  induction x using Projectivization.ind with | h M hM =>
  rw [projMatrixRank_mk]; exact _root_.Matrix.rank_le_height M

/-- `GLₙ(k) × GLₙ(k)`-invariance of `projMatrixRank`. -/
@[simp, grind =] theorem projMatrixRank_smul {n : ℕ}
    (g : GeneralLinearGroup (Fin n) k × GeneralLinearGroup (Fin n) k)
    (x : ℙ k (_root_.Matrix (Fin n) (Fin n) k)) :
    projMatrixRank (g • x) = projMatrixRank x := by
  induction x using Projectivization.ind with | h M hM =>
  rw [pgl_smul_mk, projMatrixRank_mk, projMatrixRank_mk, matrixBimulLinearEquivN_apply,
    _root_.Matrix.rank_mul_eq_left_of_isUnit_det _ _ g.2⁻¹.det.isUnit,
    _root_.Matrix.rank_mul_eq_right_of_isUnit_det _ _ g.1.det.isUnit]

variable (k) in
/-- Open determinantal rank stratum `{x ∈ ℙ(Mₙ(k)) | rank(x) = r}` (`1 ≤ r ≤ n`). -/
@[expose] def rankStratum (n r : ℕ) : Set (ℙ k (_root_.Matrix (Fin n) (Fin n) k)) :=
  {x | projMatrixRank x = r}

variable (k) in
/-- Closed determinantal rank stratum `{x ∈ ℙ(Mₙ(k)) | rank(x) ≤ r}` (`1 ≤ r ≤ n`). -/
@[expose] def closedRankStratum (n r : ℕ) : Set (ℙ k (_root_.Matrix (Fin n) (Fin n) k)) :=
  {x | projMatrixRank x ≤ r}

/-- Unfolds `SphericalVariety.DeConciniProcesi.rankStratum`. -/
theorem rankStratum_def (n r : ℕ) :
    rankStratum k n r = {x : ℙ k (_root_.Matrix (Fin n) (Fin n) k) | projMatrixRank x = r} := rfl

/-- Unfolds `SphericalVariety.DeConciniProcesi.closedRankStratum`. -/
theorem closedRankStratum_def (n r : ℕ) :
    closedRankStratum k n r =
      {x : ℙ k (_root_.Matrix (Fin n) (Fin n) k) | projMatrixRank x ≤ r} := rfl

/-- Pointwise characterization `x ∈ rankStratum k n r ↔ projMatrixRank x = r`. -/
@[simp, grind =] theorem mem_rankStratum_iff {n r : ℕ}
    {x : ℙ k (_root_.Matrix (Fin n) (Fin n) k)} :
    x ∈ rankStratum k n r ↔ projMatrixRank x = r := Iff.rfl

/-- Pointwise characterization `x ∈ closedRankStratum k n r ↔ projMatrixRank x ≤ r`. -/
@[simp, grind =] theorem mem_closedRankStratum_iff {n r : ℕ}
    {x : ℙ k (_root_.Matrix (Fin n) (Fin n) k)} :
    x ∈ closedRankStratum k n r ↔ projMatrixRank x ≤ r := Iff.rfl

/-- Top rank stratum `rankStratum k n n` equals `pglOpenOrbit k n`. -/
theorem rankStratum_top_eq_pglOpenOrbit (n : ℕ) :
    rankStratum k n n = pglOpenOrbit k n := by
  ext x; induction x using Projectivization.ind with | h M hM =>
  simp only [mem_rankStratum_iff, projMatrixRank_mk, mk_mem_pglOpenOrbit_iff]
  refine ⟨fun hrank ↦ by_contra fun hdet ↦ ?_, fun hdet ↦ by
    simpa using _root_.Matrix.rank_of_det_ne_zero hdet⟩
  obtain ⟨V, U, e, _, _, hVMU⟩ := _root_.Matrix.exists_rank_normal_form M
  have hdet_mul := congrArg _root_.Matrix.det hVMU
  rw [_root_.Matrix.det_mul, _root_.Matrix.det_mul, _root_.Matrix.det_submatrix_equiv_self,
    _root_.Matrix.det_fromBlocks_zero₁₂, _root_.Matrix.det_one] at hdet_mul
  have hempty : IsEmpty (Fin (Fintype.card (Fin n) - M.rank)) :=
    ⟨fun b ↦ absurd (Nat.lt_of_lt_of_eq b.2 (by rw [hrank, Fintype.card_fin, Nat.sub_self]))
      (Nat.not_lt_zero _)⟩
  have hdet0 : (0 : _root_.Matrix (Fin (Fintype.card (Fin n) - M.rank))
      (Fin (Fintype.card (Fin n) - M.rank)) k).det = 1 :=
    _root_.Matrix.det_eq_one_of_card_eq_zero (Fintype.card_eq_zero_iff.mpr hempty)
  have hM0 : M.det = 0 := not_ne_iff.mp hdet; rw [hdet0, hM0] at hdet_mul; simp at hdet_mul

/-- Minimal rank stratum `rankStratum k n 1` equals the image of `Projectivization.matrixSegre`. -/
theorem rankStratum_one_eq_range_matrixSegre (n : ℕ) :
    rankStratum k n 1 =
      Set.range (Projectivization.matrixSegre k (M₁ := Fin n) (M₂ := Fin n)) := by
  ext x; induction x using Projectivization.ind with | h M hM =>
  simp only [mem_rankStratum_iff, projMatrixRank_mk, Projectivization.mk_mem_range_matrixSegre_iff]
  refine ⟨fun hrank ↦ ?_, fun hminor ↦ ?_⟩
  · have hcol : Module.finrank k (Submodule.span k (Set.range M.col)) = 1 := by
      rwa [← _root_.Matrix.rank_eq_finrank_span_cols]
    obtain ⟨v₀, _, hvspan⟩ := (finrank_eq_one_iff').mp hcol
    choose c hc using fun j ↦ hvspan ⟨M.col j, Submodule.subset_span ⟨j, rfl⟩⟩
    have hc' : ∀ j i : Fin n, M i j = c j * v₀.1 i := fun j i ↦ by
      simpa [mul_comm] using (congrFun (congrArg Subtype.val (hc j)) i).symm
    intro i₁ i₂ j₁ j₂; rw [hc' j₁ i₁, hc' j₂ i₂, hc' j₂ i₁, hc' j₁ i₂]; ring
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hM; obtain ⟨j₀, hp⟩ := Function.ne_iff.mp hi₀
    have hM_eq : M =
        _root_.Matrix.vecMulVec (fun i : Fin n ↦ M i j₀)
          (fun j : Fin n ↦ (M i₀ j₀)⁻¹ * M i₀ j) := by
      ext i j; simp only [_root_.Matrix.vecMulVec_apply]
      calc M i j = M i₀ j₀ * (M i₀ j₀)⁻¹ * M i j := by rw [mul_inv_cancel₀ hp, one_mul]
        _ = (M i₀ j₀)⁻¹ * (M i₀ j₀ * M i j) := by ring
        _ = (M i₀ j₀)⁻¹ * (M i₀ j * M i j₀) := by rw [hminor i₀ i j₀ j]
        _ = M i j₀ * ((M i₀ j₀)⁻¹ * M i₀ j) := by ring
    have hle : M.rank ≤ 1 := hM_eq ▸ _root_.Matrix.rank_vecMulVec_le _ _
    have hge : 1 ≤ M.rank := by
      simpa [projMatrixRank_mk hM] using one_le_projMatrixRank (Projectivization.mk k M hM)
    omega

/-- Decomposition of closed rank strata into open rank strata. -/
theorem closedRankStratum_eq_biUnion_rankStratum (n r : ℕ) :
    closedRankStratum k n r = ⋃ (j : ℕ) (_ : 1 ≤ j ∧ j ≤ r), rankStratum k n j := by
  ext x; simp only [mem_closedRankStratum_iff, Set.mem_iUnion, mem_rankStratum_iff]
  exact ⟨fun hx ↦ ⟨projMatrixRank x, ⟨one_le_projMatrixRank x, hx⟩, rfl⟩,
    fun ⟨_, ⟨_, hjr⟩, hxj⟩ ↦ hxj ▸ hjr⟩

private noncomputable def partialIdMatrix (n r : ℕ) : _root_.Matrix (Fin n) (Fin n) k :=
  _root_.Matrix.diagonal fun i : Fin n ↦ if i.1 < r then 1 else 0

private theorem rank_partialIdMatrix {n r : ℕ} (hrn : r ≤ n) :
    (partialIdMatrix (k := k) n r).rank = r := by
  classical
  rw [partialIdMatrix, _root_.Matrix.rank_diagonal]
  have heq : Fintype.card {i : Fin n // (if i.1 < r then (1 : k) else 0) ≠ 0} =
      Fintype.card {i : Fin n // i.1 < r} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ by split_ifs with hi <;> simp [hi])
  rw [heq]
  exact (Fintype.card_congr
    { toFun := fun i ↦ ⟨i.1.1, i.2⟩, invFun := fun j ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hrn⟩, j.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }).trans (Fintype.card_fin r)

private theorem partialIdMatrix_ne_zero {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    partialIdMatrix (k := k) n r ≠ 0 := fun h ↦ by
  have hrk := rank_partialIdMatrix (k := k) hrn; rw [h, _root_.Matrix.rank_zero] at hrk; omega

/-- Nonemptiness of every rank stratum `rankStratum k n r` for `1 ≤ r ≤ n`. -/
theorem rankStratum_nonempty {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    (rankStratum k n r).Nonempty :=
  ⟨Projectivization.mk k (partialIdMatrix n r) (partialIdMatrix_ne_zero hr1 hrn),
    by rw [mem_rankStratum_iff, projMatrixRank_mk]; exact rank_partialIdMatrix hrn⟩

private theorem exists_gl_mul_partialId {n : ℕ} (M : _root_.Matrix (Fin n) (Fin n) k) :
    ∃ g : GeneralLinearGroup (Fin n) k × GeneralLinearGroup (Fin n) k,
      (g.1 : _root_.Matrix (Fin n) (Fin n) k) * partialIdMatrix n M.rank *
        ((g.2⁻¹ : _) : _root_.Matrix (Fin n) (Fin n) k) = M := by
  obtain ⟨V, U, e, hV, hU, hVMU⟩ := _root_.Matrix.exists_rank_normal_form M
  have hrle : M.rank ≤ n := _root_.Matrix.rank_le_height M
  let eSum : Fin M.rank ⊕ Fin (n - M.rank) ≃ Fin n :=
    { toFun := Sum.elim (fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 hrle⟩) (fun j ↦ ⟨M.rank + j.1, by omega⟩)
      invFun := fun i ↦ if hi : i.1 < M.rank then Sum.inl ⟨i.1, hi⟩
        else Sum.inr ⟨i.1 - M.rank, by omega⟩
      left_inv := fun x ↦ by
        rcases x with i | j
        · simp [i.2]
        · have hnot : ¬ (M.rank + j.1 < M.rank) := by omega
          exact (dite_eq_right hnot).trans (congrArg Sum.inr (Fin.ext (by simp)))
      right_inv := fun i ↦ by
        by_cases hi : i.1 < M.rank
        · simp [hi]
        · exact Fin.ext (by simp [hi]; omega) }
  let eCard : Fin M.rank ⊕ Fin (Fintype.card (Fin n) - M.rank) ≃ Fin M.rank ⊕ Fin (n - M.rank) :=
    Equiv.sumCongr (Equiv.refl _) (Fin.castOrderIso (by simp)).toEquiv
  let σ : Equiv.Perm (Fin n) := (e.trans eCard).trans eSum
  have hperm : ∀ (τ : Equiv.Perm (Fin n)) (r₀ c₀ : Fin n),
      τ.permMatrix k r₀ c₀ = if τ r₀ = c₀ then 1 else 0 := fun τ r₀ c₀ ↦ by
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  have hσ_sub : ((_root_.Matrix.fromBlocks (1 : _root_.Matrix (Fin M.rank) (Fin M.rank) k)
      0 0 0).submatrix e e) =
      (σ.permMatrix k) * partialIdMatrix n M.rank * (σ⁻¹.permMatrix k) := by
    ext i j; rw [_root_.Matrix.mul_assoc, _root_.Matrix.mul_apply]
    simp only [hperm, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      _root_.Matrix.mul_apply, mul_ite, mul_one, mul_zero, _root_.Matrix.submatrix_apply]
    have hsum : (∑ x : Fin n, if (Equiv.symm σ) x = j then
        partialIdMatrix (k := k) n M.rank (σ i) x else 0) =
        partialIdMatrix (k := k) n M.rank (σ i) (σ j) := by
      have hiff : ∀ x : Fin n, ((Equiv.symm σ) x = j) ↔ (x = σ j) := fun x ↦ Equiv.symm_apply_eq σ
      simp [hiff]
    rw [Equiv.Perm.inv_def, hsum]
    change (_root_.Matrix.fromBlocks (1 : _root_.Matrix (Fin M.rank) (Fin M.rank) k) 0 0 0)
        (e i) (e j) = partialIdMatrix (k := k) n M.rank (eSum (eCard (e i))) (eSum (eCard (e j)))
    cases h1 : e i <;> cases h2 : e j
    · simp [_root_.Matrix.fromBlocks_apply₁₁, _root_.Matrix.one_apply, partialIdMatrix,
        _root_.Matrix.diagonal_apply, eSum, eCard, Fin.ext_iff]
    · rename_i a b
      have hb : b.1 < n - M.rank := Nat.lt_of_lt_of_eq b.2 (by simp)
      have hne : (⟨a.1, lt_of_lt_of_le a.2 hrle⟩ : Fin n) ≠ ⟨M.rank + b.1, by omega⟩ := by
        simp [Fin.ext_iff]; omega
      simp [partialIdMatrix, eSum, eCard, hne]
    · rename_i a b
      have ha : a.1 < n - M.rank := Nat.lt_of_lt_of_eq a.2 (by simp)
      have hne : (⟨M.rank + a.1, by omega⟩ : Fin n) ≠ ⟨b.1, lt_of_lt_of_le b.2 hrle⟩ := by
        simp [Fin.ext_iff]; omega
      simp [partialIdMatrix, eSum, eCard, hne]
    · rename_i a b
      have hnot : ¬ (M.rank + a.1 < M.rank) := by omega
      simp [partialIdMatrix, _root_.Matrix.diagonal_apply, eSum, eCard, hnot]
  have hP1 : (σ.permMatrix k) * (σ⁻¹.permMatrix k) = 1 := by
    rw [← _root_.Matrix.permMatrix_mul, inv_mul_cancel, _root_.Matrix.permMatrix_one]
  have hP2 : (σ⁻¹.permMatrix k) * (σ.permMatrix k) = 1 := by
    rw [← _root_.Matrix.permMatrix_mul, mul_inv_cancel, _root_.Matrix.permMatrix_one]
  let gV := GeneralLinearGroup.mk'' V ((_root_.Matrix.isUnit_iff_isUnit_det V).mp hV)
  let gU := GeneralLinearGroup.mk'' U ((_root_.Matrix.isUnit_iff_isUnit_det U).mp hU)
  let gP := GeneralLinearGroup.mk'' (σ.permMatrix k)
    ((_root_.Matrix.isUnit_iff_isUnit_det _).mp ⟨⟨σ.permMatrix k, σ⁻¹.permMatrix k, hP1, hP2⟩, rfl⟩)
  refine ⟨(gV⁻¹ * gP, gU * gP), ?_⟩
  have hVinv : ((gV⁻¹ : _) : _root_.Matrix (Fin n) (Fin n) k) * V = 1 :=
    congrArg (fun x : GeneralLinearGroup (Fin n) k ↦ (x : _root_.Matrix (Fin n) (Fin n) k))
      (inv_mul_cancel gV)
  have hUinv : U * ((gU⁻¹ : _) : _root_.Matrix (Fin n) (Fin n) k) = 1 :=
    congrArg (fun x : GeneralLinearGroup (Fin n) k ↦ (x : _root_.Matrix (Fin n) (Fin n) k))
      (mul_inv_cancel gU)
  have hPinv : ((gP⁻¹ : _) : _root_.Matrix (Fin n) (Fin n) k) = σ⁻¹.permMatrix k :=
    _root_.Matrix.inv_eq_right_inv hP1
  calc (((gV⁻¹ * gP : GeneralLinearGroup (Fin n) k) : _root_.Matrix (Fin n) (Fin n) k) *
        partialIdMatrix n M.rank *
        (((gU * gP)⁻¹ : GeneralLinearGroup (Fin n) k) : _root_.Matrix (Fin n) (Fin n) k))
      = ((gV⁻¹ : _) : _root_.Matrix (Fin n) (Fin n) k) *
          ((σ.permMatrix k) * partialIdMatrix n M.rank * (σ⁻¹.permMatrix k)) *
          ((gU⁻¹ : _) : _root_.Matrix (Fin n) (Fin n) k) := by
        simp only [Units.val_mul, _root_.mul_inv_rev, hPinv, _root_.Matrix.mul_assoc]; rfl
    _ = ((gV⁻¹ : _) : _root_.Matrix (Fin n) (Fin n) k) * (V * M * U) *
          ((gU⁻¹ : _) : _root_.Matrix (Fin n) (Fin n) k) := by rw [← hσ_sub, ← hVMU]
    _ = (((gV⁻¹ : _) : _root_.Matrix (Fin n) (Fin n) k) * V) * M *
          (U * ((gU⁻¹ : _) : _root_.Matrix (Fin n) (Fin n) k)) := by
        simp only [_root_.Matrix.mul_assoc]
    _ = M := by rw [hVinv, hUinv, _root_.Matrix.one_mul, _root_.Matrix.mul_one]

/-- Transitivity of `GLₙ(k) × GLₙ(k)` on every rank stratum `rankStratum k n r`. -/
theorem rankStratum_transitive (n r : ℕ) ⦃x y : ℙ k (_root_.Matrix (Fin n) (Fin n) k)⦄
    (hx : x ∈ rankStratum k n r) (hy : y ∈ rankStratum k n r) :
    ∃ g : GeneralLinearGroup (Fin n) k × GeneralLinearGroup (Fin n) k, g • x = y := by
  induction x using Projectivization.ind with | h M₁ hM₁ =>
  induction y using Projectivization.ind with | h M₂ hM₂ =>
  have h1_le : 1 ≤ r := hx ▸ one_le_projMatrixRank (Projectivization.mk k M₁ hM₁)
  have hr_le : r ≤ n := hx ▸ projMatrixRank_le (Projectivization.mk k M₁ hM₁)
  rw [mem_rankStratum_iff, projMatrixRank_mk] at hx hy
  obtain ⟨g₁, hg₁⟩ := exists_gl_mul_partialId M₁; obtain ⟨g₂, hg₂⟩ := exists_gl_mul_partialId M₂
  rw [hx] at hg₁; rw [hy] at hg₂
  let e₀ :=
    Projectivization.mk k (partialIdMatrix n r) (partialIdMatrix_ne_zero (k := k) h1_le hr_le)
  have h1 : g₁ • e₀ = Projectivization.mk k M₁ hM₁ := by
    rw [pgl_smul_mk, Projectivization.mk_eq_mk_iff']
    exact ⟨1, by simpa [matrixBimulLinearEquivN] using hg₁.symm⟩
  have h2 : g₂ • e₀ = Projectivization.mk k M₂ hM₂ := by
    rw [pgl_smul_mk, Projectivization.mk_eq_mk_iff']
    exact ⟨1, by simpa [matrixBimulLinearEquivN] using hg₂.symm⟩
  exact ⟨g₂ * g₁⁻¹, by rw [← h1, mul_smul, inv_smul_smul, h2]⟩

/-- Every open rank stratum `rankStratum k n r` equals the `GLₙ(k) × GLₙ(k)`-orbit of any
`x ∈ rankStratum k n r`. -/
theorem orbit_eq_rankStratum {n r : ℕ} {x : ℙ k (_root_.Matrix (Fin n) (Fin n) k)}
    (hx : x ∈ rankStratum k n r) :
    MulAction.orbit (GeneralLinearGroup (Fin n) k × GeneralLinearGroup (Fin n) k) x =
      rankStratum k n r := by
  ext y; rw [MulAction.mem_orbit_iff, mem_rankStratum_iff]
  exact ⟨fun ⟨g, hg⟩ ↦ by rw [← hg, projMatrixRank_smul]; exact mem_rankStratum_iff.mp hx,
    fun hy ↦ rankStratum_transitive n r hx hy⟩

variable (k) in
/-- **Orbit-rank bijection `Fin n ≃ (GLₙ(k) × GLₙ(k)) \ ℙ(Mₙ(k))`** sending `i : Fin n` to the
orbit of rank-`(i + 1)` matrices. -/
noncomputable def pglCompactificationOrbitEquiv (n : ℕ) :
    Fin n ≃ MulAction.orbitRel.Quotient
      (GeneralLinearGroup (Fin n) k × GeneralLinearGroup (Fin n) k)
      (ℙ k (_root_.Matrix (Fin n) (Fin n) k)) where
  toFun i := Quotient.mk'' (rankStratum_nonempty (k := k) (n := n) (r := i.1 + 1)
    (Nat.succ_pos i.1) i.2).some
  invFun := Quotient.lift
    (fun x : ℙ k (_root_.Matrix (Fin n) (Fin n) k) ↦
      ⟨projMatrixRank x - 1, by
        have h1 := one_le_projMatrixRank x; have hn := projMatrixRank_le x; omega⟩)
    fun x y ⟨g, hg⟩ ↦ by
      ext1; change projMatrixRank x - 1 = projMatrixRank y - 1; rw [← hg, projMatrixRank_smul]
  left_inv i := by
    ext1
    have hmem := (rankStratum_nonempty (k := k) (n := n) (r := i.1 + 1)
      (Nat.succ_pos i.1) i.2).some_mem
    rw [mem_rankStratum_iff] at hmem; simp [hmem]
  right_inv q := by
    induction q using Quotient.inductionOn' with | h x =>
    apply Quotient.sound'
    have h1 := one_le_projMatrixRank x; have hn := projMatrixRank_le x
    set r := projMatrixRank x - 1
    have hr : r + 1 = projMatrixRank x := Nat.sub_add_cancel h1
    have hlt : r < n := by omega
    have hx : x ∈ rankStratum k n (r + 1) := by rw [mem_rankStratum_iff, hr]
    exact rankStratum_transitive n (r + 1) hx
      (rankStratum_nonempty (k := k) (n := n) (r := r + 1) (Nat.succ_pos r) hlt).some_mem

variable (k) in
/-- **Exact `n` orbit-counting formula** for `ℙ(Mₙ(k))` under `GLₙ(k) × GLₙ(k)` over `k`. -/
theorem natCard_pglCompactification_orbits (n : ℕ) :
    Nat.card (MulAction.orbitRel.Quotient
      (GeneralLinearGroup (Fin n) k × GeneralLinearGroup (Fin n) k)
      (ℙ k (_root_.Matrix (Fin n) (Fin n) k))) = n := by
  rw [← Nat.card_congr (pglCompactificationOrbitEquiv k n), Nat.card_eq_fintype_card,
    Fintype.card_fin]

end GeneralN

/-! ### 4. Concrete Rank-One De Concini--Procesi Compactification `ℙ(M₂(k))` -/

section ActionAndDivisor
variable {k : Type*} [Field k]

/-- Left-right `(g₁, g₂)`-bimultiplication `M ↦ g₁ M g₂⁻¹` on `Matrix (Fin 2) (Fin 2) k` as a
`k`-linear equivalence. -/
@[expose] def matrixBimulLinearEquiv
    (g : GeneralLinearGroup (Fin 2) k × GeneralLinearGroup (Fin 2) k) :
    _root_.Matrix (Fin 2) (Fin 2) k ≃ₗ[k] _root_.Matrix (Fin 2) (Fin 2) k :=
  matrixBimulLinearEquivN (n := 2) g

/-- Evaluates `matrixBimulLinearEquiv g M` as `g₁ * M * g₂⁻¹`. -/
@[simp, grind =] theorem matrixBimulLinearEquiv_apply
    (g : GeneralLinearGroup (Fin 2) k × GeneralLinearGroup (Fin 2) k)
    (M : _root_.Matrix (Fin 2) (Fin 2) k) :
    matrixBimulLinearEquiv g M =
      (g.1 : _root_.Matrix (Fin 2) (Fin 2) k) * M *
        ((g.2⁻¹ : _) : _root_.Matrix (Fin 2) (Fin 2) k) := rfl

/-- Scoped `GL₂(k) × GL₂(k)`-action `(g₁, g₂) • [M] = [g₁ M g₂⁻¹]` on
`ℙ k (Matrix (Fin 2) (Fin 2) k)` (specializing `instMulActionPGLCompactification` at `n = 2`). -/
scoped instance instMulActionPGL2Compactification :
    MulAction (GeneralLinearGroup (Fin 2) k × GeneralLinearGroup (Fin 2) k)
      (ℙ k (_root_.Matrix (Fin 2) (Fin 2) k)) :=
  instMulActionPGLCompactification (n := 2)

/-- Explicit formula `(g₁, g₂) • [M] = [g₁ M g₂⁻¹]` on `ℙ k (Matrix (Fin 2) (Fin 2) k)`. -/
@[simp, grind =] theorem pgl2_smul_mk
    (g : GeneralLinearGroup (Fin 2) k × GeneralLinearGroup (Fin 2) k)
    {M : _root_.Matrix (Fin 2) (Fin 2) k} (hM : M ≠ 0) :
    g • Projectivization.mk k M hM =
      Projectivization.mk k (matrixBimulLinearEquiv g M)
        ((map_zero (matrixBimulLinearEquiv g)) ▸ (matrixBimulLinearEquiv g).injective.ne hM) :=
  rfl

end ActionAndDivisor

section ExplicitField
variable (k : Type*) [Field k]

/-- Single determinantal quadric boundary divisor `D = {[M] ∈ ℙ(M₂(k)) | det M = 0}` indexed by
`Unit` (rank `1`). -/
@[expose] def pgl2BoundaryDivisor : Unit → Set (ℙ k (_root_.Matrix (Fin 2) (Fin 2) k)) :=
  fun _ ↦ {x | x.rep.det = 0}

/-- Unfolds `SphericalVariety.DeConciniProcesi.pgl2BoundaryDivisor`. -/
theorem pgl2BoundaryDivisor_def : pgl2BoundaryDivisor k = fun _ ↦ {x | x.rep.det = 0} := rfl

variable {k} in
/-- Representative-independent determinantal criterion
`[M] ∈ pgl2BoundaryDivisor k () ↔ M.det = 0`. -/
@[simp, grind =] theorem mk_mem_pgl2BoundaryDivisor_iff
    {M : _root_.Matrix (Fin 2) (Fin 2) k} (hM : M ≠ 0) :
    Projectivization.mk k M hM ∈ pgl2BoundaryDivisor k () ↔ M.det = 0 :=
  not_iff_not.mp (mk_mem_pglOpenOrbit_iff hM)

/-- The Segre embedding `ℙ¹(k) × ℙ¹(k) → ℙ(M₂(k))` has image `pgl2BoundaryDivisor k ()`. -/
theorem range_matrixSegre_eq_pgl2BoundaryDivisor :
    Set.range (Projectivization.matrixSegre k (M₁ := Fin 2) (M₂ := Fin 2)) =
      pgl2BoundaryDivisor k () := by
  ext x; induction x using Projectivization.ind with | h A hA =>
  rw [Projectivization.mk_mem_range_matrixSegre_iff hA, mk_mem_pgl2BoundaryDivisor_iff hA,
    _root_.Matrix.det_fin_two, sub_eq_zero]
  refine ⟨fun h ↦ h 0 1 0 1, fun hdet i₁ i₂ j₁ j₂ ↦ ?_⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp only [Fin.zero_eta, Fin.mk_one] <;> grind

/-- **Closed boundary stratum Segre bijection `ℙ¹(k) × ℙ¹(k) ≃ D`**. -/
@[expose] noncomputable def pgl2BoundarySegreEquiv :
    (ℙ k (Fin 2 → k) × ℙ k (Fin 2 → k)) ≃ pgl2BoundaryDivisor k () :=
  (Equiv.ofInjective (Projectivization.matrixSegre k (M₁ := Fin 2) (M₂ := Fin 2))
    (Projectivization.matrixSegre_injective (K := k))).trans
    (Equiv.subtypeEquivRight fun _ ↦ by rw [range_matrixSegre_eq_pgl2BoundaryDivisor])

/-- Evaluates `pgl2BoundarySegreEquiv k p` as `Projectivization.matrixSegre k p`. -/
@[simp, grind =] theorem coe_pgl2BoundarySegreEquiv_apply (p : ℙ k (Fin 2 → k) × ℙ k (Fin 2 → k)) :
    (pgl2BoundarySegreEquiv k p : ℙ k (_root_.Matrix (Fin 2) (Fin 2) k)) =
      Projectivization.matrixSegre k p := rfl

variable {k} in
/-- **Rank-one wonderful orbit-stratification instance on `(ℙ(M₂(k)), D)`** under
`GL₂(k) × GL₂(k)`. -/
scoped instance instIsWonderfulStratificationPGL2 :
    MulAction.IsWonderfulStratification
      (GeneralLinearGroup (Fin 2) k × GeneralLinearGroup (Fin 2) k)
      (pgl2BoundaryDivisor k) where
  smul_mem_divisor g u x hx := by
    cases u; induction x using Projectivization.ind with | h M hM =>
    rw [mk_mem_pgl2BoundaryDivisor_iff] at hx
    rw [pgl2_smul_mk, mk_mem_pgl2BoundaryDivisor_iff]; simp [matrixBimulLinearEquiv, hx]
  openStratum_nonempty I := by
    rcases Set.eq_empty_or_nonempty I with rfl | ⟨⟨⟩, hv⟩
    · exact ⟨Projectivization.mk k (1 : _root_.Matrix (Fin 2) (Fin 2) k) one_ne_zero,
        MulAction.mem_openStratum_iff.mpr fun ⟨⟩ ↦ by simp [mk_mem_pgl2BoundaryDivisor_iff]⟩
    · have hI : I = Set.univ := Set.eq_univ_of_forall fun ⟨⟩ ↦ hv
      subst hI
      obtain ⟨x, hx⟩ := rankStratum_nonempty (k := k) (n := 2) (r := 1) le_rfl (by omega)
      refine ⟨x, MulAction.mem_openStratum_iff.mpr fun ⟨⟩ ↦ ?_⟩
      simpa [← range_matrixSegre_eq_pgl2BoundaryDivisor, ← rankStratum_one_eq_range_matrixSegre]
        using hx
  openStratum_transitive I x y hx hy := by
    rcases Set.eq_empty_or_nonempty I with rfl | ⟨⟨⟩, hv⟩
    · have h2 : ∀ z ∈ MulAction.openStratum (pgl2BoundaryDivisor k) ∅, z ∈ rankStratum k 2 2 := by
        intro z hz; induction z using Projectivization.ind with | h M hM =>
        have hdet : M.det ≠ 0 := by
          simpa [mk_mem_pgl2BoundaryDivisor_iff hM] using
            (MulAction.mem_openStratum_iff.mp hz ()).not
        change Projectivization.mk k M hM ∈ rankStratum k 2 2
        rw [rankStratum_top_eq_pglOpenOrbit, mk_mem_pglOpenOrbit_iff]; exact hdet
      exact rankStratum_transitive 2 2 (h2 x hx) (h2 y hy)
    · have hI : I = Set.univ := Set.eq_univ_of_forall fun ⟨⟩ ↦ hv
      subst hI
      have h1 : ∀ z ∈ MulAction.openStratum (pgl2BoundaryDivisor k) Set.univ,
          z ∈ rankStratum k 2 1 := fun z hz ↦ by
        rw [rankStratum_one_eq_range_matrixSegre, range_matrixSegre_eq_pgl2BoundaryDivisor]
        exact (MulAction.mem_openStratum_iff.mp hz ()).mpr trivial
      exact rankStratum_transitive 2 1 (h1 x hx) (h1 y hy)

/-- **Open-orbit bijection `PGL₂(k) ≃ X_∅^∘`** identifying `{[M] ∈ ℙ(M₂(k)) | det M ≠ 0}` with
`Matrix.ProjGenLinGroup (Fin 2) k`. -/
@[expose] noncomputable def pgl2OpenOrbitEquiv :
    ProjGenLinGroup (Fin 2) k ≃ MulAction.openStratum (pgl2BoundaryDivisor k) ∅ :=
  (pglOpenOrbitEquiv k 2).trans
    (Equiv.subtypeEquivRight fun x ↦ by
      induction x using Projectivization.ind with | h M hM =>
      rw [mk_mem_pglOpenOrbit_iff, MulAction.mem_openStratum_iff]
      exact ⟨fun h ⟨⟩ ↦ by simp [mk_mem_pgl2BoundaryDivisor_iff, h],
        fun h ↦ by simpa [mk_mem_pgl2BoundaryDivisor_iff] using (h ()).not⟩)

/-- Evaluates `pgl2OpenOrbitEquiv k (ProjGenLinGroup.mk g)` as `[g] ∈ ℙ(M₂(k))`. -/
@[simp, grind =] theorem coe_pgl2OpenOrbitEquiv_mk (g : GeneralLinearGroup (Fin 2) k) :
    (pgl2OpenOrbitEquiv k (ProjGenLinGroup.mk g) : ℙ k (_root_.Matrix (Fin 2) (Fin 2) k)) =
      Projectivization.mk k (g : _root_.Matrix (Fin 2) (Fin 2) k) (gl_coe_ne_zero g) := rfl

/-- `(ℙ(M₂(k)), D)` has **exact orbit count `2^1 = 2`** under `GL₂(k) × GL₂(k)`. -/
theorem natCard_pgl2Compactification_orbits :
    Nat.card (MulAction.orbitRel.Quotient
      (GeneralLinearGroup (Fin 2) k × GeneralLinearGroup (Fin 2) k)
      (ℙ k (_root_.Matrix (Fin 2) (Fin 2) k))) = 2 :=
  natCard_pglCompactification_orbits k 2

end ExplicitField
end DeConciniProcesi
end SphericalVariety
