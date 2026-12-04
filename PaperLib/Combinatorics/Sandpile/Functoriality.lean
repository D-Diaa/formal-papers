/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Sandpile.Basic
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# Functoriality of Discrete Laplacians, Harmonic Presheaves, and Lattice Open-Set Domains

This module develops the category of locally finite loopless discrete Laplacian domains
(possibly infinite, with or without sink) with principal-submatrix embeddings, proves preservation
of interior vertices and exterior vanishing along embeddings, constructs the contravariant functors
of configuration spaces, interior configuration spaces, interior Laplacians, and discrete harmonic
functions to `AddCommGrpCat`, bridges finite loopless multigraphs with a sink to Laplacian domains,
and constructs the covariant Euclidean open-set lattice functor `Ω ⊆ ℝ^d ↦ Ω ∩ ℤ^d` together with
its composite contravariant harmonic presheaf.

## Main declarations

- `Sandpile.LaplacianDomain`, `Sandpile.IsDomainInterior`, `Sandpile.IsDomainBoundary`,
  `Sandpile.DomainInterior`, `Sandpile.DomainBoundary`: locally finite loopless Laplacian domains
  and their row-sum interior/boundary partition.
- `Sandpile.LaplacianEmbedding`, `Sandpile.instCategoryLaplacianDomain`,
  `Sandpile.isDomainInterior_map`, `Sandpile.laplacian_eq_zero_of_notMem_range`,
  `Sandpile.mapDomainInterior`: principal-submatrix embeddings, category structure, interior
  preservation, and exterior vanishing.
- `Sandpile.domainLaplacianHom`, `Sandpile.domainInteriorLaplacianHom`, `Sandpile.DomainHarmonic`,
  `Sandpile.domainLaplacianHom_comp_of_isDomainInterior`,
  `Sandpile.domainInteriorLaplacianHom_comp`, `Sandpile.domainHarmonicPullback`,
  `Sandpile.domainFunFunctor`, `Sandpile.domainInteriorFunFunctor`,
  `Sandpile.domainInteriorLaplacianNatTrans`, `Sandpile.domainHarmonicFunctor`,
  `Sandpile.domainHarmonicInclNatTrans`: operators, harmonic submodules, pullback compatibility,
  and contravariant functors to `AddCommGrpCat`.
- `Sandpile.laplacianDomainOfGraph`, `Sandpile.isDomainInterior_laplacianDomainOfGraph_iff`,
  `Sandpile.domainLaplacianHom_laplacianDomainOfGraph`, `Sandpile.domainHarmonicEquivHarmonic`:
  canonical bridge from finite loopless multigraphs with a sink.
- `Sandpile.latticeLaplacian`, `Sandpile.laplacianDomainOfLatticeSet`,
  `Sandpile.isDomainInterior_laplacianDomainOfLatticeSet_iff`,
  `Sandpile.laplacianEmbeddingOfLatticeSubset`, `Sandpile.latticeSetToLaplacianDomain`,
  `Sandpile.latticePointsInOpen`, `Sandpile.opensToLaplacianDomain`,
  `Sandpile.opensHarmonicPresheaf`: nearest-neighbor lattice domains, covariant open-set functor,
  and contravariant harmonic presheaf.
- `Sandpile.linearHarmonicZ1`, `Sandpile.instNontrivialDomainHarmonicLatticeZ1`,
  `Sandpile.quad_notMem_domainHarmonic_latticeZ1`, `Sandpile.intervalThreeSet`,
  `Sandpile.exists_isDomainInterior_and_isDomainBoundary_intervalThree`: nontrivial witnesses.
-/

@[expose] public section

open CategoryTheory Opposite Set
open scoped Graph

universe u v w

namespace Sandpile

/-! ### 1. Locally Finite Loopless Laplacian Domains and Vertex Partition -/

section LaplacianDomain

/-- A locally finite loopless discrete Laplacian domain `(Γ, Δ)` (possibly infinite, with or
without sink): a vertex carrier equipped with a symmetric integer kernel whose off-diagonal entries
are nonnegative, each row has finitely many nonzero off-diagonal entries, and each off-diagonal row
sum is bounded above by the negated diagonal entry. -/
structure LaplacianDomain : Type (u + 1) where
  /-- The underlying vertex carrier `Γ`. -/
  Carrier : Type u
  /-- The integer discrete Laplacian kernel `Δ : Γ → Γ → ℤ`. -/
  laplacian : Carrier → Carrier → ℤ
  /-- Symmetry of the Laplacian kernel: `Δ(u, v) = Δ(v, u)`. -/
  symm : ∀ u v, laplacian u v = laplacian v u
  /-- Nonnegativity of off-diagonal entries: `0 ≤ Δ(u, v)` whenever `u ≠ v`. -/
  off_diag_nonneg : ∀ {u v}, u ≠ v → 0 ≤ laplacian u v
  /-- Local finiteness: each vertex `u` has finitely many `v ≠ u` with `Δ(u, v) ≠ 0`. -/
  locally_finite : ∀ u, {v : Carrier | v ≠ u ∧ laplacian u v ≠ 0}.Finite
  /-- Sub-Markovian row-sum bound: `∑_{v ≠ u} Δ(u, v) ≤ -Δ(u, u)` for every vertex `u`. -/
  sum_off_diag_le_neg_diag :
    ∀ u, (∑ᶠ v ∈ {v : Carrier | v ≠ u}, laplacian u v) ≤ -laplacian u u

/-- Every off-diagonal row sum of a `LaplacianDomain` is nonnegative. -/
theorem sum_off_diag_nonneg (D : LaplacianDomain.{u}) (u : D.Carrier) :
    0 ≤ ∑ᶠ v ∈ {v : D.Carrier | v ≠ u}, D.laplacian u v :=
  finsum_nonneg fun _ ↦ finsum_nonneg fun hv ↦ D.off_diag_nonneg hv.symm

/-- Every diagonal entry of a `LaplacianDomain` is nonpositive. -/
theorem diag_nonpos (D : LaplacianDomain.{u}) (u : D.Carrier) : D.laplacian u u ≤ 0 := by
  have h := (sum_off_diag_nonneg D u).trans (D.sum_off_diag_le_neg_diag u)
  omega

/-- A vertex `u` of `D` is an interior vertex when its off-diagonal Laplacian row sum equals
`-D.laplacian u u` (zero coupling to any external sink). -/
def IsDomainInterior (D : LaplacianDomain.{u}) (u : D.Carrier) : Prop :=
  (∑ᶠ v ∈ {v : D.Carrier | v ≠ u}, D.laplacian u v) = -D.laplacian u u

theorem isDomainInterior_def (D : LaplacianDomain.{u}) (u : D.Carrier) :
    IsDomainInterior D u =
      ((∑ᶠ v ∈ {v : D.Carrier | v ≠ u}, D.laplacian u v) = -D.laplacian u u) := rfl

@[simp, grind =]
theorem isDomainInterior_iff {D : LaplacianDomain.{u}} {u : D.Carrier} :
    IsDomainInterior D u ↔
      (∑ᶠ v ∈ {v : D.Carrier | v ≠ u}, D.laplacian u v) = -D.laplacian u u := Iff.rfl

/-- A vertex `u` of `D` is a boundary vertex when it is not an interior vertex. -/
def IsDomainBoundary (D : LaplacianDomain.{u}) (u : D.Carrier) : Prop := ¬ IsDomainInterior D u

theorem isDomainBoundary_def (D : LaplacianDomain.{u}) (u : D.Carrier) :
    IsDomainBoundary D u = ¬ IsDomainInterior D u := rfl

@[simp, grind =]
theorem isDomainBoundary_iff {D : LaplacianDomain.{u}} {u : D.Carrier} :
    IsDomainBoundary D u ↔ ¬ IsDomainInterior D u := Iff.rfl

/-- A vertex is a boundary vertex iff its off-diagonal row sum is strictly less than `-Δ(u, u)`. -/
theorem isDomainBoundary_iff_lt {D : LaplacianDomain.{u}} {u : D.Carrier} :
    IsDomainBoundary D u ↔
      (∑ᶠ v ∈ {v : D.Carrier | v ≠ u}, D.laplacian u v) < -D.laplacian u u := by
  rw [isDomainBoundary_iff, isDomainInterior_iff]
  exact (D.sum_off_diag_le_neg_diag u).lt_iff_ne.symm

/-- Every vertex of a `LaplacianDomain` is either an interior vertex or a boundary vertex. -/
theorem isDomainInterior_or_isDomainBoundary (D : LaplacianDomain.{u}) (u : D.Carrier) :
    IsDomainInterior D u ∨ IsDomainBoundary D u := em (IsDomainInterior D u)

/-- The subtype `Γ°` of interior vertices of a `LaplacianDomain`. -/
abbrev DomainInterior (D : LaplacianDomain.{u}) : Type u := {u : D.Carrier // IsDomainInterior D u}

/-- The subtype `∂Γ` of boundary vertices of a `LaplacianDomain`. -/
abbrev DomainBoundary (D : LaplacianDomain.{u}) : Type u := {u : D.Carrier // IsDomainBoundary D u}

end LaplacianDomain

/-! ### 2. Principal-Submatrix Embeddings and the Category of Laplacian Domains -/

section LaplacianCategory

/-- A principal-submatrix embedding `D₁ ⟶ D₂` between Laplacian domains: an injective map on
carriers realizing `D₁.laplacian` by deleting rows and columns outside `Set.range toFun`. -/
@[ext]
structure LaplacianEmbedding (D₁ D₂ : LaplacianDomain.{u}) : Type u where
  /-- The underlying carrier map `Γ₁ → Γ₂`. -/
  toFun : D₁.Carrier → D₂.Carrier
  /-- Injectivity of the underlying carrier map. -/
  injective' : Function.Injective toFun
  /-- Principal-submatrix preservation of the Laplacian kernel on `Γ₁`. -/
  map_laplacian' : ∀ u v : D₁.Carrier, D₁.laplacian u v = D₂.laplacian (toFun u) (toFun v)

variable {D₁ D₂ D₃ : LaplacianDomain.{u}}

/-- The underlying function of a `LaplacianEmbedding` is injective. -/
theorem LaplacianEmbedding.injective (f : LaplacianEmbedding D₁ D₂) : Function.Injective f.toFun :=
  f.injective'

@[simp, grind =]
theorem LaplacianEmbedding.map_laplacian (f : LaplacianEmbedding D₁ D₂) (u v : D₁.Carrier) :
    D₂.laplacian (f.toFun u) (f.toFun v) = D₁.laplacian u v := (f.map_laplacian' u v).symm

/-- The identity principal-submatrix embedding on a `LaplacianDomain`. -/
def LaplacianEmbedding.id (D : LaplacianDomain.{u}) : LaplacianEmbedding D D where
  toFun := _root_.id
  injective' := Function.injective_id
  map_laplacian' _ _ := rfl

@[simp, grind =]
theorem LaplacianEmbedding.id_toFun (D : LaplacianDomain.{u}) :
    (LaplacianEmbedding.id D).toFun = _root_.id := rfl

/-- Composition of principal-submatrix embeddings. -/
def LaplacianEmbedding.comp (g : LaplacianEmbedding D₂ D₃) (f : LaplacianEmbedding D₁ D₂) :
    LaplacianEmbedding D₁ D₃ where
  toFun := g.toFun ∘ f.toFun
  injective' := g.injective'.comp f.injective'
  map_laplacian' u v := (f.map_laplacian' u v).trans (g.map_laplacian' (f.toFun u) (f.toFun v))

@[simp, grind =]
theorem LaplacianEmbedding.comp_toFun (g : LaplacianEmbedding D₂ D₃)
    (f : LaplacianEmbedding D₁ D₂) : (g.comp f).toFun = g.toFun ∘ f.toFun := rfl

/-- Category structure on `LaplacianDomain` whose morphisms are principal-submatrix embeddings. -/
instance instCategoryLaplacianDomain : Category LaplacianDomain.{u} where
  Hom := LaplacianEmbedding
  id := LaplacianEmbedding.id
  comp f g := g.comp f

@[simp, grind =]
theorem hom_id_toFun (D : LaplacianDomain.{u}) : (𝟙 D : D ⟶ D).toFun = _root_.id := rfl

@[simp, grind =]
theorem hom_comp_toFun (f : D₁ ⟶ D₂) (g : D₂ ⟶ D₃) : (f ≫ g).toFun = g.toFun ∘ f.toFun := rfl

private lemma offDiag_inter_range_eq_image (f : D₁ ⟶ D₂) (u : D₁.Carrier) :
    {w : D₂.Carrier | w ≠ f.toFun u} ∩ range f.toFun = f.toFun '' {v : D₁.Carrier | v ≠ u} := by
  ext w; simp only [mem_inter_iff, mem_ofPred_eq, mem_range, mem_image]
  refine ⟨fun ⟨hne, v, hv⟩ ↦ ⟨v, fun hvu ↦ hne (hv ▸ congrArg f.toFun hvu), hv⟩, ?_⟩
  rintro ⟨v, hvu, rfl⟩; exact ⟨fun h ↦ hvu (f.injective h), v, rfl⟩

private lemma sum_offDiag_sdiff_range_eq_zero (f : D₁ ⟶ D₂) {u : D₁.Carrier}
    (hu : IsDomainInterior D₁ u) :
    (∑ᶠ w ∈ {w : D₂.Carrier | w ≠ f.toFun u} \ range f.toFun,
      D₂.laplacian (f.toFun u) w) = 0 := by
  let S₂ : Set D₂.Carrier := {w : D₂.Carrier | w ≠ f.toFun u}
  have hfin : (S₂ ∩ Function.support (D₂.laplacian (f.toFun u))).Finite :=
    D₂.locally_finite (f.toFun u)
  have hsplit := finsum_mem_inter_add_sdiff' (f := D₂.laplacian (f.toFun u)) (range f.toFun) hfin
  have himg : (∑ᶠ w ∈ S₂ ∩ range f.toFun, D₂.laplacian (f.toFun u) w) =
      -D₂.laplacian (f.toFun u) (f.toFun u) := by
    rw [offDiag_inter_range_eq_image f u, finsum_mem_image f.injective.injOn,
      finsum_mem_congr rfl fun v _ ↦ f.map_laplacian u v, isDomainInterior_iff.mp hu,
      f.map_laplacian u u]
  have hbound : ∑ᶠ w ∈ S₂, D₂.laplacian (f.toFun u) w ≤ -D₂.laplacian (f.toFun u) (f.toFun u) :=
    D₂.sum_off_diag_le_neg_diag (f.toFun u)
  have hge : 0 ≤ ∑ᶠ w ∈ S₂ \ range f.toFun, D₂.laplacian (f.toFun u) w :=
    finsum_nonneg fun _ ↦ finsum_nonneg fun hw ↦ D₂.off_diag_nonneg hw.1.symm
  linarith

/-- Principal-submatrix embeddings preserve interior vertices. -/
theorem isDomainInterior_map (f : D₁ ⟶ D₂) {u : D₁.Carrier} (hu : IsDomainInterior D₁ u) :
    IsDomainInterior D₂ (f.toFun u) := by
  rw [isDomainInterior_iff]
  have hfin : ({w : D₂.Carrier | w ≠ f.toFun u} ∩
      Function.support (D₂.laplacian (f.toFun u))).Finite := D₂.locally_finite (f.toFun u)
  rw [← finsum_mem_inter_add_sdiff' (range f.toFun) hfin,
    sum_offDiag_sdiff_range_eq_zero f hu, add_zero, offDiag_inter_range_eq_image f u,
    finsum_mem_image f.injective.injOn, finsum_mem_congr rfl fun v _ ↦ f.map_laplacian u v,
    isDomainInterior_iff.mp hu, f.map_laplacian u u]

/-- Exterior vanishing at mapped interior vertices: if `f : D₁ ⟶ D₂`, `u` is an interior vertex of
`D₁`, and `w ∉ Set.range f.toFun`, then `D₂.laplacian (f.toFun u) w = 0`. -/
theorem laplacian_eq_zero_of_notMem_range (f : D₁ ⟶ D₂) {u : D₁.Carrier}
    (hu : IsDomainInterior D₁ u) {w : D₂.Carrier} (hw : w ∉ range f.toFun) :
    D₂.laplacian (f.toFun u) w = 0 := by
  let T : Set D₂.Carrier := {z : D₂.Carrier | z ≠ f.toFun u} \ range f.toFun
  have hw_ne : w ≠ f.toFun u := fun h ↦ hw ⟨u, h.symm⟩
  have hwT : w ∈ T := ⟨hw_ne, hw⟩
  have hT_eq : T = insert w (T \ {w}) := (insert_sdiff_self_of_mem hwT).symm
  have hfin : ((T \ {w}) ∩ Function.support (D₂.laplacian (f.toFun u))).Finite :=
    (D₂.locally_finite (f.toFun u)).subset fun _ ⟨⟨⟨hz1, _⟩, _⟩, hz2⟩ ↦ ⟨hz1, hz2⟩
  have hsum0 : ∑ᶠ z ∈ T, D₂.laplacian (f.toFun u) z = 0 := sum_offDiag_sdiff_range_eq_zero f hu
  have hw_notMem : w ∉ T \ {w} := fun h ↦ h.2 rfl
  rw [hT_eq, finsum_mem_insert' _ hw_notMem hfin] at hsum0
  have hrest : 0 ≤ ∑ᶠ z ∈ T \ {w}, D₂.laplacian (f.toFun u) z :=
    finsum_nonneg fun _ ↦ finsum_nonneg fun hz ↦ D₂.off_diag_nonneg hz.1.1.symm
  linarith [D₂.off_diag_nonneg hw_ne.symm]

/-- Symmetric form of exterior vanishing at mapped interior vertices. -/
theorem laplacian_eq_zero_of_notMem_range_left (f : D₁ ⟶ D₂) {u : D₁.Carrier}
    (hu : IsDomainInterior D₁ u) {w : D₂.Carrier} (hw : w ∉ range f.toFun) :
    D₂.laplacian w (f.toFun u) = 0 := by
  rw [D₂.symm w (f.toFun u)]; exact laplacian_eq_zero_of_notMem_range f hu hw

/-- Induced map `DomainInterior D₁ → DomainInterior D₂` associated to `f : D₁ ⟶ D₂`. -/
def mapDomainInterior (f : D₁ ⟶ D₂) (u : DomainInterior D₁) : DomainInterior D₂ :=
  ⟨f.toFun u.1, isDomainInterior_map f u.2⟩

theorem mapDomainInterior_def (f : D₁ ⟶ D₂) (u : DomainInterior D₁) :
    mapDomainInterior f u = ⟨f.toFun u.1, isDomainInterior_map f u.2⟩ := rfl

@[simp, grind =]
theorem mapDomainInterior_coe (f : D₁ ⟶ D₂) (u : DomainInterior D₁) :
    (mapDomainInterior f u).1 = f.toFun u.1 := rfl

end LaplacianCategory

/-! ### 3. Domain Laplacian Operators and Contravariant Functors to `AddCommGrpCat` -/

section DomainOperators

private lemma finite_offDiag_smul_support (D : LaplacianDomain.{u}) {A : Type v} [AddCommGroup A]
    (g : D.Carrier → A) (u : D.Carrier) :
    ({v : D.Carrier | v ≠ u} ∩ Function.support (fun v ↦ D.laplacian u v • g v)).Finite :=
  (D.locally_finite u).subset fun _ ⟨hv, hne⟩ ↦ ⟨hv, fun h0 ↦ hne (by simp [h0])⟩

section SingleDomain

variable (D : LaplacianDomain.{u}) (A : Type v) [AddCommGroup A]

/-- The discrete Laplacian `ℤ`-linear operator `Δ ⊗ A : (D.Carrier → A) →ₗ[ℤ] (D.Carrier → A)` on
a locally finite Laplacian domain `D` with values in an additive abelian group `A`. -/
noncomputable def domainLaplacianHom : (D.Carrier → A) →ₗ[ℤ] (D.Carrier → A) where
  toFun g u := D.laplacian u u • g u + ∑ᶠ v ∈ {v : D.Carrier | v ≠ u}, D.laplacian u v • g v
  map_add' g₁ g₂ := funext fun u ↦ by
    simp only [Pi.add_apply, smul_add]
    rw [finsum_mem_add_distrib' (finite_offDiag_smul_support D g₁ u)
      (finite_offDiag_smul_support D g₂ u)]
    abel
  map_smul' c g := funext fun u ↦ by
    simp only [Pi.smul_apply, RingHom.id_apply]
    rw [smul_add, smul_comm (D.laplacian u u) c (g u)]; congr 1
    let φ : A →+ A := zsmulAddGroupHom c
    have hmap := φ.map_finsum_mem' (finite_offDiag_smul_support D g u)
    change c • ∑ᶠ v ∈ {v : D.Carrier | v ≠ u}, D.laplacian u v • g v =
      ∑ᶠ v ∈ {v : D.Carrier | v ≠ u}, c • (D.laplacian u v • g v) at hmap
    rw [hmap]; exact finsum_mem_congr rfl fun v _ ↦ (smul_comm c (D.laplacian u v) (g v)).symm

theorem domainLaplacianHom_def (g : D.Carrier → A) (u : D.Carrier) :
    domainLaplacianHom D A g u =
      D.laplacian u u • g u + ∑ᶠ v ∈ {v : D.Carrier | v ≠ u}, D.laplacian u v • g v := rfl

@[simp, grind =]
theorem domainLaplacianHom_apply (g : D.Carrier → A) (u : D.Carrier) :
    domainLaplacianHom D A g u =
      D.laplacian u u • g u + ∑ᶠ v ∈ {v : D.Carrier | v ≠ u}, D.laplacian u v • g v := rfl

/-- The interior discrete Laplacian `ℤ`-linear operator
`Δ° ⊗ A : (D.Carrier → A) →ₗ[ℤ] (DomainInterior D → A)`. -/
noncomputable def domainInteriorLaplacianHom : (D.Carrier → A) →ₗ[ℤ] (DomainInterior D → A) where
  toFun g u := domainLaplacianHom D A g u.1
  map_add' g₁ g₂ := funext fun u ↦ congrFun (map_add (domainLaplacianHom D A) g₁ g₂) u.1
  map_smul' c g := funext fun u ↦ congrFun (map_smul (domainLaplacianHom D A) c g) u.1

theorem domainInteriorLaplacianHom_def (g : D.Carrier → A) (u : DomainInterior D) :
    domainInteriorLaplacianHom D A g u = domainLaplacianHom D A g u.1 := rfl

@[simp, grind =]
theorem domainInteriorLaplacianHom_apply (g : D.Carrier → A) (u : DomainInterior D) :
    domainInteriorLaplacianHom D A g u = domainLaplacianHom D A g u.1 := rfl

/-- The `ℤ`-submodule `ℋ_A(D) = ker(Δ° ⊗ A)` of `A`-valued discrete harmonic functions on `D`. -/
noncomputable def DomainHarmonic : Submodule ℤ (D.Carrier → A) :=
  LinearMap.ker (domainInteriorLaplacianHom D A)

theorem domainHarmonic_def : DomainHarmonic D A = LinearMap.ker (domainInteriorLaplacianHom D A) :=
  rfl

end SingleDomain

/-- Naturality of `domainLaplacianHom` with respect to additive group homomorphisms `A →+ B`. -/
theorem map_domainLaplacianHom (D : LaplacianDomain.{u}) {A : Type v} {B : Type w}
    [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) (g : D.Carrier → A) (u : D.Carrier) :
    φ (domainLaplacianHom D A g u) = domainLaplacianHom D B (φ ∘ g) u := by
  simp only [domainLaplacianHom_apply, map_add, map_zsmul, Function.comp_apply]; congr 1
  rw [φ.map_finsum_mem' (finite_offDiag_smul_support D g u)]
  exact finsum_mem_congr rfl fun _ _ ↦ map_zsmul φ _ _

/-- Naturality of `domainInteriorLaplacianHom` with respect to additive group homomorphisms. -/
theorem map_domainInteriorLaplacianHom (D : LaplacianDomain.{u}) {A : Type v} {B : Type w}
    [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) (g : D.Carrier → A) (u : DomainInterior D) :
    φ (domainInteriorLaplacianHom D A g u) = domainInteriorLaplacianHom D B (φ ∘ g) u :=
  map_domainLaplacianHom D φ g u.1

@[simp, grind =]
theorem mem_domainHarmonic_iff {D : LaplacianDomain.{u}} {A : Type v} [AddCommGroup A]
    {g : D.Carrier → A} :
    g ∈ DomainHarmonic D A ↔ ∀ u : DomainInterior D, domainLaplacianHom D A g u.1 = 0 := by
  simp [DomainHarmonic, funext_iff]

/-- Every constant function on a `LaplacianDomain` is discrete harmonic. -/
theorem const_mem_domainHarmonic (D : LaplacianDomain.{u}) {A : Type v} [AddCommGroup A] (a : A) :
    (fun _ ↦ a) ∈ DomainHarmonic D A := by
  rw [mem_domainHarmonic_iff]; intro ⟨u, hu⟩; simp only [domainLaplacianHom_apply]
  have hfin : ({v : D.Carrier | v ≠ u} ∩ Function.support (D.laplacian u)).Finite :=
    D.locally_finite u
  have hmap := ((smulAddHom ℤ A).flip a).map_finsum_mem' hfin
  change (∑ᶠ v ∈ {v : D.Carrier | v ≠ u}, D.laplacian u v) • a =
    ∑ᶠ v ∈ {v : D.Carrier | v ≠ u}, D.laplacian u v • a at hmap
  rw [← hmap, isDomainInterior_iff.mp hu, neg_smul, add_neg_cancel]

section Pullback

variable {D₁ D₂ D₃ : LaplacianDomain.{u}} (f : D₁ ⟶ D₂) (A : Type v) [AddCommGroup A]

/-- Pullback compatibility of `domainLaplacianHom` at interior vertices along `f : D₁ ⟶ D₂`. -/
theorem domainLaplacianHom_comp_of_isDomainInterior (g : D₂.Carrier → A) {u : D₁.Carrier}
    (hu : IsDomainInterior D₁ u) :
    domainLaplacianHom D₁ A (g ∘ f.toFun) u = domainLaplacianHom D₂ A g (f.toFun u) := by
  simp only [domainLaplacianHom_apply, Function.comp_apply, ← f.map_laplacian u u]; congr 1
  rw [← finsum_mem_inter_add_sdiff' (range f.toFun) (finite_offDiag_smul_support D₂ g (f.toFun u))]
  have hsdiff : (∑ᶠ w ∈ {w : D₂.Carrier | w ≠ f.toFun u} \ range f.toFun,
      D₂.laplacian (f.toFun u) w • g w) = 0 :=
    finsum_mem_of_eqOn_zero fun w hw ↦ by
      change D₂.laplacian (f.toFun u) w • g w = 0
      rw [laplacian_eq_zero_of_notMem_range f hu hw.2, zero_smul]
  rw [hsdiff, add_zero, offDiag_inter_range_eq_image f u, finsum_mem_image f.injective.injOn]
  exact finsum_mem_congr rfl fun v _ ↦ by rw [f.map_laplacian u v]

/-- Pullback compatibility of `domainInteriorLaplacianHom` along any morphism `f : D₁ ⟶ D₂`. -/
theorem domainInteriorLaplacianHom_comp (g : D₂.Carrier → A) (u : DomainInterior D₁) :
    domainInteriorLaplacianHom D₁ A (g ∘ f.toFun) u =
      domainInteriorLaplacianHom D₂ A g ⟨f.toFun u.1, isDomainInterior_map f u.2⟩ :=
  domainLaplacianHom_comp_of_isDomainInterior f A g u.2

end Pullback

/-- Restriction along `f : D₁ ⟶ D₂` maps `DomainHarmonic D₂ A` into `DomainHarmonic D₁ A`. -/
theorem comp_mem_domainHarmonic {D₁ D₂ : LaplacianDomain.{u}} (f : D₁ ⟶ D₂)
    {A : Type v} [AddCommGroup A] {g : D₂.Carrier → A} (hg : g ∈ DomainHarmonic D₂ A) :
    g ∘ f.toFun ∈ DomainHarmonic D₁ A :=
  mem_domainHarmonic_iff.mpr fun u ↦ (domainLaplacianHom_comp_of_isDomainInterior f A g u.2).trans
    (mem_domainHarmonic_iff.mp hg ⟨f.toFun u.1, isDomainInterior_map f u.2⟩)

section HarmonicPullback

variable {D₁ D₂ D₃ : LaplacianDomain.{u}} (f : D₁ ⟶ D₂) (A : Type v) [AddCommGroup A]

/-- Contravariant restriction `ℤ`-linear map `ℋ_A(D₂) →ₗ[ℤ] ℋ_A(D₁)` induced by `f : D₁ ⟶ D₂`. -/
noncomputable def domainHarmonicPullback : DomainHarmonic D₂ A →ₗ[ℤ] DomainHarmonic D₁ A where
  toFun h := ⟨h.1 ∘ f.toFun, comp_mem_domainHarmonic f h.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem domainHarmonicPullback_def (h : DomainHarmonic D₂ A) :
    domainHarmonicPullback f A h = ⟨h.1 ∘ f.toFun, comp_mem_domainHarmonic f h.2⟩ := rfl

@[simp, grind =]
theorem domainHarmonicPullback_apply_coe (h : DomainHarmonic D₂ A) (u : D₁.Carrier) :
    (domainHarmonicPullback f A h).1 u = h.1 (f.toFun u) := rfl

@[simp]
theorem domainHarmonicPullback_id (D : LaplacianDomain.{u}) :
    domainHarmonicPullback (𝟙 D) A = LinearMap.id := by ext; rfl

theorem domainHarmonicPullback_comp (g : D₂ ⟶ D₃) :
    domainHarmonicPullback (f ≫ g) A =
      (domainHarmonicPullback f A).comp (domainHarmonicPullback g A) := by ext; rfl

end HarmonicPullback

end DomainOperators

section ContravariantFunctors

variable (A : Type v) [AddCommGroup A]

/-- Contravariant functor `D ↦ A^Γ` from `LaplacianDomain` to `AddCommGrpCat` acting on morphisms
by precomposition. -/
def domainFunFunctor : LaplacianDomain.{u}ᵒᵖ ⥤ AddCommGrpCat.{max u v} where
  obj D := AddCommGrpCat.of ((unop D).Carrier → A)
  map f := AddCommGrpCat.ofHom
    { toFun := fun g ↦ g ∘ f.unop.toFun, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }

@[simp]
theorem domainFunFunctor_obj (D : LaplacianDomain.{u}ᵒᵖ) :
    (domainFunFunctor A).obj D = AddCommGrpCat.of ((unop D).Carrier → A) := rfl

@[grind =]
theorem domainFunFunctor_map_apply {D₂ D₁ : LaplacianDomain.{u}ᵒᵖ} (f : D₂ ⟶ D₁)
    (g : (unop D₂).Carrier → A) (u : (unop D₁).Carrier) :
    (domainFunFunctor A).map f g u = g (f.unop.toFun u) := rfl

/-- Contravariant functor `D ↦ A^{Γ°}` from `LaplacianDomain` to `AddCommGrpCat` acting on
morphisms by precomposition with `mapDomainInterior`. -/
def domainInteriorFunFunctor : LaplacianDomain.{u}ᵒᵖ ⥤ AddCommGrpCat.{max u v} where
  obj D := AddCommGrpCat.of (DomainInterior (unop D) → A)
  map f := AddCommGrpCat.ofHom
    { toFun := fun g u ↦ g (mapDomainInterior f.unop u)
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }

@[simp]
theorem domainInteriorFunFunctor_obj (D : LaplacianDomain.{u}ᵒᵖ) :
    (domainInteriorFunFunctor A).obj D = AddCommGrpCat.of (DomainInterior (unop D) → A) := rfl

@[grind =]
theorem domainInteriorFunFunctor_map_apply {D₂ D₁ : LaplacianDomain.{u}ᵒᵖ} (f : D₂ ⟶ D₁)
    (g : DomainInterior (unop D₂) → A) (u : DomainInterior (unop D₁)) :
    (domainInteriorFunFunctor A).map f g u = g (mapDomainInterior f.unop u) := rfl

/-- The interior Laplacian `Δ° ⊗ A` assembled as a natural transformation from `domainFunFunctor A`
to `domainInteriorFunFunctor A`. -/
noncomputable def domainInteriorLaplacianNatTrans :
    domainFunFunctor.{u, v} A ⟶ domainInteriorFunFunctor.{u, v} A where
  app D := AddCommGrpCat.ofHom (domainInteriorLaplacianHom (unop D) A).toAddMonoidHom
  naturality _ _ f := AddCommGrpCat.ext fun g ↦ funext fun u ↦
    domainInteriorLaplacianHom_comp f.unop A g u

@[grind =]
theorem domainInteriorLaplacianNatTrans_app_apply (D : LaplacianDomain.{u}ᵒᵖ)
    (g : (unop D).Carrier → A) (u : DomainInterior (unop D)) :
    (domainInteriorLaplacianNatTrans A).app D g u = domainInteriorLaplacianHom (unop D) A g u :=
  rfl

/-- Contravariant discrete harmonic functor `D ↦ ℋ_A(D)` from `LaplacianDomain` to `AddCommGrpCat`
whose induced morphisms are simple restrictions. -/
noncomputable def domainHarmonicFunctor : LaplacianDomain.{u}ᵒᵖ ⥤ AddCommGrpCat.{max u v} where
  obj D := AddCommGrpCat.of (DomainHarmonic (unop D) A)
  map f := AddCommGrpCat.ofHom (domainHarmonicPullback f.unop A).toAddMonoidHom

@[simp]
theorem domainHarmonicFunctor_obj (D : LaplacianDomain.{u}ᵒᵖ) :
    (domainHarmonicFunctor A).obj D = AddCommGrpCat.of (DomainHarmonic (unop D) A) := rfl

@[grind =]
theorem domainHarmonicFunctor_map_apply {D₂ D₁ : LaplacianDomain.{u}ᵒᵖ} (f : D₂ ⟶ D₁)
    (h : DomainHarmonic (unop D₂) A) (u : (unop D₁).Carrier) :
    ((domainHarmonicFunctor A).map f h).1 u = h.1 (f.unop.toFun u) := rfl

/-- Natural transformation embedding `domainHarmonicFunctor A` as the kernel subfunctor of
`domainFunFunctor A`. -/
noncomputable def domainHarmonicInclNatTrans :
    domainHarmonicFunctor.{u, v} A ⟶ domainFunFunctor.{u, v} A where
  app D := AddCommGrpCat.ofHom (DomainHarmonic (unop D) A).subtype.toAddMonoidHom
  naturality _ _ _ := rfl

@[grind =]
theorem domainHarmonicInclNatTrans_app_apply (D : LaplacianDomain.{u}ᵒᵖ)
    (h : DomainHarmonic (unop D) A) : (domainHarmonicInclNatTrans A).app D h = h.1 := rfl

/-- The composite `domainHarmonicInclNatTrans A ≫ domainInteriorLaplacianNatTrans A` vanishes at
every domain. -/
theorem domainHarmonicInclNatTrans_comp_laplacian (D : LaplacianDomain.{u}ᵒᵖ)
    (h : DomainHarmonic (unop D) A) :
    ((domainHarmonicInclNatTrans A ≫ domainInteriorLaplacianNatTrans A).app D) h = 0 :=
  funext fun u ↦ mem_domainHarmonic_iff.mp h.2 u

end ContravariantFunctors

/-! ### 4. Multigraph Bridge, Lattice Subset Domains, and Euclidean Open-Set Functor -/

section MultigraphDomain

private lemma finsum_mem_ite_eq_zero {α : Type*} {s : Set α} {p : α → Prop}
    (hp : ∀ x ∈ s, ¬ p x) :
    (∑ᶠ x ∈ s, @ite ℤ (p x) (Classical.propDecidable _) 1 0) = 0 :=
  finsum_mem_of_eqOn_zero fun x hx ↦ by
    change (@ite ℤ (p x) (Classical.propDecidable _) 1 0) = 0
    split_ifs with h <;> [exact (hp x hx h).elim; rfl]

private lemma graph_inc_split {α : Type u} {β : Type v} (G : Graph α β) [G.Loopless]
    (s : V(G)) (v : NonSink G s) (e : β) :
    @ite ℤ (G.Inc e v.1.1) (Classical.propDecidable _) 1 0 =
      (∑ᶠ w ∈ {w : NonSink G s | w ≠ v},
        @ite ℤ (G.IsLink e v.1.1 w.1.1) (Classical.propDecidable _) 1 0) +
      @ite ℤ (G.IsLink e v.1.1 s.1) (Classical.propDecidable _) 1 0 := by
  classical
  by_cases hinc : G.Inc e v.1.1
  · obtain ⟨y, hy_ne, hy⟩ := hinc.isNonloopAt
    let yV : V(G) := ⟨y, hy.right_mem⟩
    by_cases hys : yV = s
    · have hy_eq : y = s.1 := congrArg Subtype.val hys
      have hlink_s : G.IsLink e v.1.1 s.1 := hy_eq ▸ hy
      rw [finsum_mem_ite_eq_zero fun w _ hlw ↦
        w.2 (Subtype.ext ((hy.right_unique hlw).symm.trans hy_eq)), zero_add]
      split_ifs; rfl
    · let w₀ : NonSink G s := ⟨yV, hys⟩
      have hw₀_ne : w₀ ≠ v := fun h ↦ hy_ne (congrArg (fun z : NonSink G s ↦ z.1.1) h)
      have hnot_s : ¬ G.IsLink e v.1.1 s.1 := fun hls ↦ hys (Subtype.ext (hy.right_unique hls))
      let S : Set (NonSink G s) := {w : NonSink G s | w ≠ v}
      have hS_eq : S = insert w₀ (S \ {w₀}) := (insert_sdiff_self_of_mem hw₀_ne).symm
      have hfin : ((S \ {w₀}) ∩ Function.support
          (fun w : NonSink G s ↦ if G.IsLink e v.1.1 w.1.1 then (1 : ℤ) else 0)).Finite := by
        rw [show (S \ {w₀}) ∩ Function.support
            (fun w : NonSink G s ↦ if G.IsLink e v.1.1 w.1.1 then (1 : ℤ) else 0) = ∅ from
          eq_empty_iff_forall_notMem.mpr fun w ⟨⟨_, hw_ne⟩, hsupp⟩ ↦ hw_ne <| Subtype.ext <|
            Subtype.ext <| (hy.right_unique (by
              by_contra hnl; apply hsupp
              change (if G.IsLink e v.1.1 w.1.1 then (1 : ℤ) else 0) = 0
              split_ifs; rfl)).symm]
        exact finite_empty
      have hrest0 := finsum_mem_ite_eq_zero (s := S \ {w₀})
        (p := fun w : NonSink G s ↦ G.IsLink e v.1.1 w.1.1) fun w ⟨_, hw_ne⟩ hlw ↦
          hw_ne (Subtype.ext (Subtype.ext (hy.right_unique hlw).symm))
      have hw₀_notMem : w₀ ∉ S \ {w₀} := fun h ↦ h.2 rfl
      change (if G.Inc e v.1.1 then (1 : ℤ) else 0) =
        (∑ᶠ w ∈ S, if G.IsLink e v.1.1 w.1.1 then (1 : ℤ) else 0) + _
      rw [hS_eq, finsum_mem_insert' _ hw₀_notMem hfin, hrest0, add_zero]
      have hw₀_link : G.IsLink e v.1.1 w₀.1.1 := hy
      split_ifs; norm_num
  · have hnot_s : ¬ G.IsLink e v.1.1 s.1 := fun hls ↦ hinc hls.inc_left
    rw [finsum_mem_ite_eq_zero fun _ _ hlw ↦ hinc hlw.inc_left, zero_add]
    split_ifs; rfl

variable {α : Type u} {β : Type v} (G : Graph α β) [Finite V(G)] [Finite E(G)] [G.Loopless]
  (s : V(G))

private lemma neg_reducedLaplacianMatrix_self_eq_sum_add_sink (v : NonSink G s) :
    -reducedLaplacianMatrix G s v v =
      (∑ᶠ w ∈ {w : NonSink G s | w ≠ v}, reducedLaplacianMatrix G s v w) +
        ∑ᶠ e ∈ E(G), @ite ℤ (G.IsLink e v.1.1 s.1) (Classical.propDecidable _) 1 0 := by
  classical
  have hEfin : E(G).Finite := toFinite E(G)
  have hSfin : {w : NonSink G s | w ≠ v}.Finite := toFinite _
  rw [reducedLaplacianMatrix_apply_self_of_loopless G s v, neg_neg,
    finsum_mem_congr rfl fun e _ ↦ graph_inc_split G s v e, finsum_mem_add_distrib hEfin]
  congr 1
  rw [finsum_mem_eq_finite_toFinset_sum _ hEfin, finsum_mem_eq_finite_toFinset_sum _ hSfin,
    Finset.sum_congr rfl fun e _ ↦ finsum_mem_eq_finite_toFinset_sum _ hSfin, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [reducedLaplacianMatrix_apply_of_ne G s (Ne.symm (hSfin.mem_toFinset.mp hw)),
    finsum_mem_eq_finite_toFinset_sum _ hEfin]

/-- Canonical `LaplacianDomain` associated to a finite loopless multigraph `G` with distinguished
sink `s : V(G)`, having carrier `NonSink G s` and kernel `reducedLaplacianMatrix G s`. -/
noncomputable def laplacianDomainOfGraph : LaplacianDomain.{u} where
  Carrier := NonSink G s
  laplacian := reducedLaplacianMatrix G s
  symm u w := congrFun (congrFun (reducedLaplacianMatrix_isSymm G s) w) u
  off_diag_nonneg {u w} huw := by
    rw [reducedLaplacianMatrix_apply_of_ne G s huw]
    exact finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ by split_ifs <;> norm_num
  locally_finite _ := toFinite _
  sum_off_diag_le_neg_diag u := by
    rw [neg_reducedLaplacianMatrix_self_eq_sum_add_sink G s u]
    linarith [finsum_nonneg fun e ↦ finsum_nonneg fun (_ : e ∈ E(G)) ↦
      show 0 ≤ @ite ℤ (G.IsLink e u.1.1 s.1) (Classical.propDecidable _) 1 0 by
        split_ifs <;> norm_num]

@[simp]
theorem laplacianDomainOfGraph_carrier : (laplacianDomainOfGraph G s).Carrier = NonSink G s := rfl

@[simp, grind =]
theorem laplacianDomainOfGraph_laplacian (v w : NonSink G s) :
    (laplacianDomainOfGraph G s).laplacian v w = reducedLaplacianMatrix G s v w := rfl

/-- On `laplacianDomainOfGraph G s`, the row-sum interior predicate `IsDomainInterior` coincides
with graph non-adjacency to the sink `Sandpile.IsInterior G s`. -/
@[simp, grind =]
theorem isDomainInterior_laplacianDomainOfGraph_iff (v : NonSink G s) :
    IsDomainInterior (laplacianDomainOfGraph G s) v ↔ IsInterior G s v := by
  change ((∑ᶠ w ∈ {w : NonSink G s | w ≠ v}, reducedLaplacianMatrix G s v w) =
    -reducedLaplacianMatrix G s v v) ↔ IsInterior G s v
  rw [isInterior_iff]
  have hident := neg_reducedLaplacianMatrix_self_eq_sum_add_sink G s v
  refine ⟨fun hEq ⟨e, he⟩ ↦ ?_, fun hnotAdj ↦ ?_⟩
  · have hsum0 : (∑ᶠ e' ∈ E(G),
        @ite ℤ (G.IsLink e' v.1.1 s.1) (Classical.propDecidable _) 1 0) = 0 := by
      linarith [hident, hEq]
    have hEfin : E(G).Finite := toFinite E(G)
    have hE_eq : E(G) = insert e (E(G) \ {e}) := (insert_sdiff_self_of_mem he.edge_mem).symm
    have he_notMem : e ∉ E(G) \ {e} := fun h ↦ h.2 rfl
    rw [hE_eq, finsum_mem_insert _ he_notMem hEfin.sdiff] at hsum0
    have hrest : 0 ≤ ∑ᶠ e' ∈ E(G) \ {e},
        @ite ℤ (G.IsLink e' v.1.1 s.1) (Classical.propDecidable _) 1 0 :=
      finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ by split_ifs <;> norm_num
    have he1 : (@ite ℤ (G.IsLink e v.1.1 s.1) (Classical.propDecidable _) 1 0) = 1 := by
      split_ifs; rfl
    linarith
  · linarith [finsum_mem_ite_eq_zero (s := E(G))
      (p := fun e ↦ G.IsLink e v.1.1 s.1) fun e _ he ↦ hnotAdj ⟨e, he⟩]

/-- On `laplacianDomainOfGraph G s`, `IsDomainBoundary` coincides with `Sandpile.IsBoundary G s`. -/
@[simp, grind =]
theorem isDomainBoundary_laplacianDomainOfGraph_iff (v : NonSink G s) :
    IsDomainBoundary (laplacianDomainOfGraph G s) v ↔ IsBoundary G s v := by
  change ¬ IsDomainInterior (laplacianDomainOfGraph G s) v ↔ IsBoundary G s v
  rw [isDomainInterior_laplacianDomainOfGraph_iff, isInterior_iff, isBoundary_iff, not_not]

end MultigraphDomain

section MultigraphHarmonic

variable {α : Type u} {β : Type v} [DecidableEq α] (G : Graph α β) [Fintype V(G)] [Finite E(G)]
  [G.Loopless] (s : V(G))

/-- On a finite loopless multigraph, `domainLaplacianHom (laplacianDomainOfGraph G s) A` coincides
with `reducedLaplacianHom G s A`. -/
theorem domainLaplacianHom_laplacianDomainOfGraph (A : Type w) [AddCommGroup A] :
    domainLaplacianHom (laplacianDomainOfGraph G s) A = reducedLaplacianHom G s A := by
  refine LinearMap.ext fun (g : NonSink G s → A) ↦ funext fun (v : NonSink G s) ↦ ?_
  change reducedLaplacianMatrix G s v v • g v +
      (∑ᶠ w ∈ {w : NonSink G s | w ≠ v}, reducedLaplacianMatrix G s v w • g w) =
    reducedLaplacianHom G s A g v
  rw [reducedLaplacianHom_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  congr 1
  rw [show {w : NonSink G s | w ≠ v} =
      ((Finset.univ.erase v : Finset (NonSink G s)) : Set (NonSink G s)) by ext; simp,
    finsum_mem_coe_finset]

/-- Membership in `DomainHarmonic (laplacianDomainOfGraph G s) A` coincides with membership in
`Sandpile.Harmonic G s A`. -/
theorem mem_domainHarmonic_laplacianDomainOfGraph_iff {A : Type w} [AddCommGroup A]
    {g : NonSink G s → A} :
    g ∈ DomainHarmonic (laplacianDomainOfGraph G s) A ↔ g ∈ Harmonic G s A := by
  have heval : ∀ v : NonSink G s,
      domainLaplacianHom (laplacianDomainOfGraph G s) A g v = reducedLaplacianHom G s A g v :=
    fun v ↦ congrFun (LinearMap.congr_fun (domainLaplacianHom_laplacianDomainOfGraph G s A) g) v
  let g' : (laplacianDomainOfGraph G s).Carrier → A := g
  change g' ∈ DomainHarmonic (laplacianDomainOfGraph G s) A ↔ g ∈ Harmonic G s A
  rw [mem_domainHarmonic_iff, mem_harmonic_iff]
  exact ⟨fun h v ↦ by
      rw [← heval v.1]
      exact h ⟨v.1, (isDomainInterior_laplacianDomainOfGraph_iff G s v.1).mpr v.2⟩,
    fun h v ↦ by
      rw [show g' = g from rfl, heval v.1]
      exact h ⟨v.1, (isDomainInterior_laplacianDomainOfGraph_iff G s v.1).mp v.2⟩⟩

/-- Canonical `ℤ`-linear equivalence between `DomainHarmonic (laplacianDomainOfGraph G s) A` and
`Sandpile.Harmonic G s A`. -/
noncomputable def domainHarmonicEquivHarmonic (A : Type w) [AddCommGroup A] :
    DomainHarmonic (laplacianDomainOfGraph G s) A ≃ₗ[ℤ] Harmonic G s A where
  toFun h := ⟨h.1, (mem_domainHarmonic_laplacianDomainOfGraph_iff G s).mp h.2⟩
  invFun h := ⟨h.1, (mem_domainHarmonic_laplacianDomainOfGraph_iff G s).mpr h.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[grind =]
theorem domainHarmonicEquivHarmonic_apply_coe (A : Type w) [AddCommGroup A]
    (h : DomainHarmonic (laplacianDomainOfGraph G s) A) :
    (domainHarmonicEquivHarmonic G s A h).1 = h.1 := rfl

@[grind =]
theorem domainHarmonicEquivHarmonic_symm_apply_coe (A : Type w) [AddCommGroup A]
    (h : Harmonic G s A) : ((domainHarmonicEquivHarmonic G s A).symm h).1 = h.1 := rfl

end MultigraphHarmonic

section LatticeAndOpens

variable (d : ℕ)

/-- The standard nearest-neighbor discrete Laplacian kernel on `ℤ^d`: `-(2 * d)` on the diagonal,
`1` when `∑ i, (u i - v i).natAbs = 1`, and `0` otherwise. -/
def latticeLaplacian (u v : Fin d → ℤ) : ℤ :=
  if u = v then -(2 * (d : ℤ)) else if (∑ i : Fin d, (u i - v i).natAbs) = 1 then 1 else 0

theorem latticeLaplacian_def (u v : Fin d → ℤ) :
    latticeLaplacian d u v =
      if u = v then -(2 * (d : ℤ)) else if (∑ i : Fin d, (u i - v i).natAbs) = 1 then 1 else 0 :=
  rfl

@[simp, grind =]
theorem latticeLaplacian_self (u : Fin d → ℤ) : latticeLaplacian d u u = -(2 * (d : ℤ)) := by
  simp [latticeLaplacian]

theorem latticeLaplacian_of_ne {u v : Fin d → ℤ} (huv : u ≠ v) :
    latticeLaplacian d u v = if (∑ i : Fin d, (u i - v i).natAbs) = 1 then 1 else 0 := by
  simp [latticeLaplacian, huv]

/-- Symmetry of the standard nearest-neighbor Laplacian kernel on `ℤ^d`. -/
theorem latticeLaplacian_symm (u v : Fin d → ℤ) :
    latticeLaplacian d u v = latticeLaplacian d v u := by
  by_cases huv : u = v
  · subst huv; rfl
  · rw [latticeLaplacian_of_ne d huv, latticeLaplacian_of_ne d (Ne.symm huv),
      Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦
        show (u i - v i).natAbs = (v i - u i).natAbs by omega]

private def latticeNeighbor (z : Fin d → ℤ) (p : Fin d × Bool) : Fin d → ℤ :=
  fun j ↦ z j + if j = p.1 then (if p.2 then 1 else -1) else 0

private lemma latticeNeighbor_injective (z : Fin d → ℤ) :
    Function.Injective (latticeNeighbor d z) := by
  rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
  by_cases hi : i₁ = i₂
  · subst hi; have h1 := congrFun h i₁; simp only [latticeNeighbor, ↓reduceIte] at h1
    have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp at h1 <;> rfl
    subst hb; rfl
  · have h1 := congrFun h i₁; simp only [latticeNeighbor, ↓reduceIte, hi] at h1
    cases b₁ <;> simp at h1

private lemma latticeNeighbor_ne (z : Fin d → ℤ) (p : Fin d × Bool) :
    latticeNeighbor d z p ≠ z := by
  rcases p with ⟨i, b⟩
  intro h; have hp := congrFun h i; simp only [latticeNeighbor, ↓reduceIte] at hp
  cases b <;> simp at hp

private lemma sum_natAbs_sub_eq_one_iff (z w : Fin d → ℤ) :
    (∑ i : Fin d, (z i - w i).natAbs) = 1 ↔ ∃ p : Fin d × Bool, w = latticeNeighbor d z p := by
  refine ⟨fun hsum ↦ ?_, ?_⟩
  · have hex : ∃ i₀ ∈ (Finset.univ : Finset (Fin d)), (z i₀ - w i₀).natAbs ≠ 0 := by
      by_contra! hall; rw [Finset.sum_eq_zero hall] at hsum; exact Nat.zero_ne_one hsum
    obtain ⟨i₀, hi₀, hne0⟩ := hex
    rw [← Finset.add_sum_erase _ _ hi₀] at hsum
    have hi₀_eq : (z i₀ - w i₀).natAbs = 1 := by omega
    have hrest_eq : ∑ j ∈ Finset.univ.erase i₀, (z j - w j).natAbs = 0 := by omega
    rw [Finset.sum_eq_zero_iff] at hrest_eq
    have hw_other : ∀ j : Fin d, j ≠ i₀ → w j = z j := fun j hj ↦ by
      have h0 := hrest_eq j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩); omega
    rcases (by omega : w i₀ = z i₀ + 1 ∨ w i₀ = z i₀ - 1) with hpos | hneg
    · exact ⟨(i₀, true), funext fun j ↦ by
        by_cases hj : j = i₀ <;> [subst hj; skip] <;> simp [latticeNeighbor, *]⟩
    · refine ⟨(i₀, false), funext fun j ↦ ?_⟩
      by_cases hj : j = i₀
      · subst hj; simp [latticeNeighbor, hneg]; ring
      · simp [latticeNeighbor, hj, hw_other j hj]
  · rintro ⟨⟨i₀, b⟩, rfl⟩
    rw [Finset.sum_eq_single i₀]
    · simp only [latticeNeighbor, ↓reduceIte]; cases b <;> simp
    · intro j _ hj; simp [latticeNeighbor, hj]
    · intro hi₀; exact (hi₀ (Finset.mem_univ i₀)).elim

private def latticeNeighborFinset (S : Set (Fin d → ℤ)) (z : Fin d → ℤ)
    [DecidablePred (· ∈ S)] : Finset (Fin d × Bool) :=
  Finset.univ.filter fun p ↦ latticeNeighbor d z p ∈ S

private lemma mem_latticeNeighborFinset_iff (S : Set (Fin d → ℤ)) (z : Fin d → ℤ)
    [DecidablePred (· ∈ S)] (p : Fin d × Bool) :
    p ∈ latticeNeighborFinset d S z ↔ latticeNeighbor d z p ∈ S := by simp [latticeNeighborFinset]

private lemma latticeSet_offDiag_support_eq_image (S : Set (Fin d → ℤ)) (u : S)
    [DecidablePred (· ∈ S)] :
    {v : S | v ≠ u ∧ latticeLaplacian d u.1 v.1 ≠ 0} =
      ((latticeNeighborFinset d S u.1).attach.image fun q ↦
        (⟨latticeNeighbor d u.1 q.1, (mem_latticeNeighborFinset_iff d S u.1 q.1).mp q.2⟩ : S)) := by
  ext v; simp only [mem_ofPred_eq, Finset.coe_image, Finset.coe_attach, image_univ, mem_range]
  refine ⟨fun ⟨hvu, hlap⟩ ↦ ?_, ?_⟩
  · rw [latticeLaplacian_of_ne d (fun h ↦ hvu (Subtype.ext h.symm))] at hlap
    have hsum1 : (∑ i : Fin d, (u.1 i - v.1 i).natAbs) = 1 := by
      split_ifs at hlap with hs; exacts [hs, (hlap rfl).elim]
    obtain ⟨p, hp⟩ := (sum_natAbs_sub_eq_one_iff d u.1 v.1).mp hsum1
    exact ⟨⟨p, (mem_latticeNeighborFinset_iff d S u.1 p).mpr (hp ▸ v.2)⟩, Subtype.ext hp.symm⟩
  · rintro ⟨⟨p, hpP⟩, rfl⟩
    refine ⟨fun h ↦ latticeNeighbor_ne d u.1 p (congrArg Subtype.val h), ?_⟩
    have hsum1 : (∑ i : Fin d, (u.1 i - latticeNeighbor d u.1 p i).natAbs) = 1 :=
      (sum_natAbs_sub_eq_one_iff d u.1 _).mpr ⟨p, rfl⟩
    rw [latticeLaplacian_of_ne d (Ne.symm (latticeNeighbor_ne d u.1 p))]
    split_ifs; exact one_ne_zero

private lemma latticeSet_sum_offDiag_eq_card (S : Set (Fin d → ℤ)) (u : S)
    [DecidablePred (· ∈ S)] :
    (∑ᶠ v ∈ {v : S | v ≠ u}, latticeLaplacian d u.1 v.1) =
      ((latticeNeighborFinset d S u.1).card : ℤ) := by
  let emb : {p // p ∈ latticeNeighborFinset d S u.1} → S := fun q ↦
    ⟨latticeNeighbor d u.1 q.1, (mem_latticeNeighborFinset_iff d S u.1 q.1).mp q.2⟩
  have hemb_inj : Function.Injective emb := fun _ _ hq ↦
    Subtype.ext (latticeNeighbor_injective d u.1 (congrArg Subtype.val hq))
  let F : Finset S := (latticeNeighborFinset d S u.1).attach.image emb
  have hsupp : {v : S | v ≠ u} ∩ Function.support (fun v : S ↦ latticeLaplacian d u.1 v.1) =
      (F : Set S) := latticeSet_offDiag_support_eq_image d S u
  have hFfin : ({v : S | v ≠ u} ∩
      Function.support (fun v : S ↦ latticeLaplacian d u.1 v.1)).Finite := by
    rw [hsupp]; exact F.finite_toSet
  have hsdiff0 : (∑ᶠ v ∈ {v : S | v ≠ u} \ (F : Set S), latticeLaplacian d u.1 v.1) = 0 :=
    finsum_mem_of_eqOn_zero fun v hv ↦ by by_contra hne0; exact hv.2 (hsupp ▸ ⟨hv.1, hne0⟩)
  rw [← finsum_mem_inter_add_sdiff' (F : Set S) hFfin,
    show {v : S | v ≠ u} ∩ (F : Set S) = (F : Set S) by
      rw [← hsupp]; exact inter_eq_self_of_subset_right inter_subset_left,
    hsdiff0, add_zero, finsum_mem_coe_finset]
  have hones : ∀ v ∈ F, latticeLaplacian d u.1 v.1 = 1 := fun v hv ↦ by
    have hv_supp : v ∈ {v : S | v ≠ u ∧ latticeLaplacian d u.1 v.1 ≠ 0} := by
      rw [latticeSet_offDiag_support_eq_image d S u]; exact hv
    have hlap := hv_supp.2
    rw [latticeLaplacian_of_ne d (fun h ↦ hv_supp.1 (Subtype.ext h.symm))] at hlap ⊢
    split_ifs at hlap ⊢; exacts [rfl, (hlap rfl).elim]
  classical
  rw [Finset.sum_congr rfl hones, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_image_of_injective _ hemb_inj, Finset.card_attach]

/-- The `LaplacianDomain` associated to any subset `S ⊆ ℤ^d` with the standard nearest-neighbor
discrete Laplacian (`-(2 * d)` on the diagonal, `1` at `ℓ¹`-distance `1`, and `0` otherwise). -/
def laplacianDomainOfLatticeSet (S : Set (Fin d → ℤ)) : LaplacianDomain.{0} where
  Carrier := S
  laplacian u v := latticeLaplacian d u.1 v.1
  symm u v := latticeLaplacian_symm d u.1 v.1
  off_diag_nonneg {u v} huv := by
    rw [latticeLaplacian_of_ne d (fun h ↦ huv (Subtype.ext h))]; split_ifs <;> norm_num
  locally_finite u := by
    classical rw [latticeSet_offDiag_support_eq_image d S u]; exact Finset.finite_toSet _
  sum_off_diag_le_neg_diag u := by
    classical
    rw [latticeSet_sum_offDiag_eq_card d S u, latticeLaplacian_self, neg_neg]
    have hcard : (latticeNeighborFinset d S u.1).card ≤ Fintype.card (Fin d × Bool) :=
      Finset.card_le_univ _
    have huniv : Fintype.card (Fin d × Bool) = 2 * d := by simp [mul_comm]
    omega

@[simp]
theorem laplacianDomainOfLatticeSet_carrier (S : Set (Fin d → ℤ)) :
    (laplacianDomainOfLatticeSet d S).Carrier = S := rfl

@[simp, grind =]
theorem laplacianDomainOfLatticeSet_laplacian (S : Set (Fin d → ℤ)) (u v : S) :
    (laplacianDomainOfLatticeSet d S).laplacian u v = latticeLaplacian d u.1 v.1 := rfl

/-- A point `u ∈ S ⊆ ℤ^d` is an interior vertex of `laplacianDomainOfLatticeSet d S` iff every
nearest neighbor `w ∈ ℤ^d` with `∑ i, (u i - w i).natAbs = 1` also belongs to `S`. -/
theorem isDomainInterior_laplacianDomainOfLatticeSet_iff (S : Set (Fin d → ℤ)) (u : S) :
    IsDomainInterior (laplacianDomainOfLatticeSet d S) u ↔
      ∀ w : Fin d → ℤ, (∑ i : Fin d, (u.1 i - w i).natAbs) = 1 → w ∈ S := by
  classical
  change ((∑ᶠ v ∈ {v : S | v ≠ u}, latticeLaplacian d u.1 v.1) = -latticeLaplacian d u.1 u.1) ↔ _
  rw [latticeLaplacian_self, neg_neg, latticeSet_sum_offDiag_eq_card d S u]
  have huniv : Fintype.card (Fin d × Bool) = 2 * d := by simp [mul_comm]
  have hcast : (((latticeNeighborFinset d S u.1).card : ℕ) : ℤ) = 2 * (d : ℤ) ↔
      (latticeNeighborFinset d S u.1).card = Fintype.card (Fin d × Bool) := by rw [huniv]; omega
  rw [hcast, Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
  simp only [mem_latticeNeighborFinset_iff]
  refine ⟨fun hall w hw ↦ ?_,
    fun hall p ↦ hall _ ((sum_natAbs_sub_eq_one_iff d u.1 _).mpr ⟨p, rfl⟩)⟩
  obtain ⟨p, rfl⟩ := (sum_natAbs_sub_eq_one_iff d u.1 w).mp hw; exact hall p

/-- Every vertex of the full integer lattice `Set.univ ⊆ ℤ^d` is an interior vertex. -/
theorem isDomainInterior_laplacianDomainOfLatticeSet_univ (u : ↥(univ : Set (Fin d → ℤ))) :
    IsDomainInterior (laplacianDomainOfLatticeSet d univ) u :=
  (isDomainInterior_laplacianDomainOfLatticeSet_iff d univ u).mpr fun _ _ ↦ mem_univ _

/-- Principal-submatrix embedding induced by `S₁ ⊆ S₂` on `ℤ^d`. -/
def laplacianEmbeddingOfLatticeSubset {S₁ S₂ : Set (Fin d → ℤ)} (h : S₁ ⊆ S₂) :
    laplacianDomainOfLatticeSet d S₁ ⟶ laplacianDomainOfLatticeSet d S₂ where
  toFun u := ⟨u.1, h u.2⟩
  injective' _ _ huv := Subtype.ext (congrArg (Subtype.val : ↥S₂ → Fin d → ℤ) huv)
  map_laplacian' _ _ := rfl

theorem laplacianEmbeddingOfLatticeSubset_def {S₁ S₂ : Set (Fin d → ℤ)} (h : S₁ ⊆ S₂) (u : S₁) :
    (laplacianEmbeddingOfLatticeSubset d h).toFun u = ⟨u.1, h u.2⟩ := rfl

@[simp, grind =]
theorem laplacianEmbeddingOfLatticeSubset_toFun_coe {S₁ S₂ : Set (Fin d → ℤ)}
    (h : S₁ ⊆ S₂) (u : S₁) : ((laplacianEmbeddingOfLatticeSubset d h).toFun u).1 = u.1 := rfl

@[simp]
theorem laplacianEmbeddingOfLatticeSubset_refl (S : Set (Fin d → ℤ)) :
    laplacianEmbeddingOfLatticeSubset d (Subset.refl S) = 𝟙 (laplacianDomainOfLatticeSet d S) := rfl

theorem laplacianEmbeddingOfLatticeSubset_trans {S₁ S₂ S₃ : Set (Fin d → ℤ)}
    (h₁₂ : S₁ ⊆ S₂) (h₂₃ : S₂ ⊆ S₃) :
    laplacianEmbeddingOfLatticeSubset d (h₁₂.trans h₂₃) =
      laplacianEmbeddingOfLatticeSubset d h₁₂ ≫ laplacianEmbeddingOfLatticeSubset d h₂₃ := rfl

/-- Covariant functor from the inclusion poset `Set (Fin d → ℤ)` to `LaplacianDomain.{0}`. -/
def latticeSetToLaplacianDomain : Set (Fin d → ℤ) ⥤ LaplacianDomain.{0} where
  obj S := laplacianDomainOfLatticeSet d S
  map f := laplacianEmbeddingOfLatticeSubset d f.le

@[simp]
theorem latticeSetToLaplacianDomain_obj (S : Set (Fin d → ℤ)) :
    (latticeSetToLaplacianDomain d).obj S = laplacianDomainOfLatticeSet d S := rfl

@[simp]
theorem latticeSetToLaplacianDomain_map {S₁ S₂ : Set (Fin d → ℤ)} (f : S₁ ⟶ S₂) :
    (latticeSetToLaplacianDomain d).map f = laplacianEmbeddingOfLatticeSubset d f.le := rfl

/-- The set `Ω ∩ ℤ^d` of integer lattice points lying in an open subset `Ω` of
`EuclideanSpace ℝ (Fin d)`. -/
def latticePointsInOpen (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    Set (Fin d → ℤ) :=
  {z : Fin d → ℤ | (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ (z i : ℝ)) ∈ Ω}

theorem latticePointsInOpen_def (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    latticePointsInOpen d Ω =
      {z : Fin d → ℤ | (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ (z i : ℝ)) ∈ Ω} := rfl

@[simp, grind =]
theorem mem_latticePointsInOpen_iff (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (z : Fin d → ℤ) :
    z ∈ latticePointsInOpen d Ω ↔
      (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ (z i : ℝ)) ∈ Ω := Iff.rfl

/-- Inclusion of open sets in `EuclideanSpace ℝ (Fin d)` induces inclusion of lattice points. -/
theorem latticePointsInOpen_mono {Ω₁ Ω₂ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (h : Ω₁ ≤ Ω₂) : latticePointsInOpen d Ω₁ ⊆ latticePointsInOpen d Ω₂ := fun _ hz ↦ h hz

/-- Covariant functor `Ω ↦ Ω ∩ ℤ^d` from `TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))` to
`LaplacianDomain.{0}` sending open-set inclusions to principal-submatrix embeddings. -/
def opensToLaplacianDomain :
    TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) ⥤ LaplacianDomain.{0} where
  obj Ω := laplacianDomainOfLatticeSet d (latticePointsInOpen d Ω)
  map f := laplacianEmbeddingOfLatticeSubset d (latticePointsInOpen_mono d f.le)

@[simp]
theorem opensToLaplacianDomain_obj (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    (opensToLaplacianDomain d).obj Ω = laplacianDomainOfLatticeSet d (latticePointsInOpen d Ω) :=
  rfl

@[simp]
theorem opensToLaplacianDomain_map {Ω₁ Ω₂ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : Ω₁ ⟶ Ω₂) :
    (opensToLaplacianDomain d).map f =
      laplacianEmbeddingOfLatticeSubset d (latticePointsInOpen_mono d f.le) := rfl

/-- Composite contravariant discrete harmonic presheaf `Ω ↦ ℋ_A(Ω ∩ ℤ^d)` on
`TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))`. -/
noncomputable def opensHarmonicPresheaf (A : Type v) [AddCommGroup A] :
    (TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))ᵒᵖ ⥤ AddCommGrpCat.{v} :=
  (opensToLaplacianDomain d).op ⋙ domainHarmonicFunctor.{0, v} A

theorem opensHarmonicPresheaf_def (A : Type v) [AddCommGroup A] :
    opensHarmonicPresheaf d A = (opensToLaplacianDomain d).op ⋙ domainHarmonicFunctor.{0, v} A :=
  rfl

@[simp]
theorem opensHarmonicPresheaf_obj (A : Type v) [AddCommGroup A]
    (Ω : (TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))ᵒᵖ) :
    (opensHarmonicPresheaf d A).obj Ω =
      AddCommGrpCat.of (DomainHarmonic ((opensToLaplacianDomain d).obj (unop Ω)) A) := rfl

@[grind =]
theorem opensHarmonicPresheaf_map_apply (A : Type v) [AddCommGroup A]
    {Ω₂ Ω₁ : (TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))ᵒᵖ} (f : Ω₂ ⟶ Ω₁)
    (h : DomainHarmonic ((opensToLaplacianDomain d).obj (unop Ω₂)) A)
    (u : ((opensToLaplacianDomain d).obj (unop Ω₁)).Carrier) :
    ((opensHarmonicPresheaf d A).map f h).1 u =
      h.1 ((opensToLaplacianDomain d).map f.unop |>.toFun u) := rfl

end LatticeAndOpens

/-! ### 5. Concrete Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Carrier subtype `↥(Set.univ : Set (Fin 1 → ℤ))` of the 1D integer lattice. -/
abbrev LatticeZ1Univ : Type := ↥(univ : Set (Fin 1 → ℤ))

private lemma domainLaplacianHom_latticeZ1_univ_eval {A : Type v} [AddCommGroup A]
    (g : (laplacianDomainOfLatticeSet 1 univ).Carrier → A) (u : LatticeZ1Univ) :
    domainLaplacianHom (laplacianDomainOfLatticeSet 1 univ) A g u =
      (-2 : ℤ) • g u +
        (g (⟨fun _ ↦ u.1 0 + 1, mem_univ _⟩ : LatticeZ1Univ) +
          g (⟨fun _ ↦ u.1 0 - 1, mem_univ _⟩ : LatticeZ1Univ)) := by
  let g' : LatticeZ1Univ → A := g
  have hfin : ({v : LatticeZ1Univ | v ≠ u} ∩
      Function.support (fun v : LatticeZ1Univ ↦ latticeLaplacian 1 u.1 v.1 • g' v)).Finite :=
    finite_offDiag_smul_support (laplacianDomainOfLatticeSet 1 univ) g u
  change latticeLaplacian 1 u.1 u.1 • g' u +
      (∑ᶠ v ∈ {v : LatticeZ1Univ | v ≠ u}, latticeLaplacian 1 u.1 v.1 • g' v) =
    (-2 : ℤ) • g' u + (g' ⟨fun _ ↦ u.1 0 + 1, mem_univ _⟩ + g' ⟨fun _ ↦ u.1 0 - 1, mem_univ _⟩)
  rw [latticeLaplacian_self]; simp only [Nat.cast_one, mul_one]; congr 1
  let vPos : LatticeZ1Univ := ⟨fun _ ↦ u.1 0 + 1, mem_univ _⟩
  let vNeg : LatticeZ1Univ := ⟨fun _ ↦ u.1 0 - 1, mem_univ _⟩
  have hPos_ne : vPos ≠ u := fun h ↦ by
    have h0 := congrFun (congrArg Subtype.val h) 0; dsimp [vPos] at h0; omega
  have hNeg_ne : vNeg ≠ u := fun h ↦ by
    have h0 := congrFun (congrArg Subtype.val h) 0; dsimp [vNeg] at h0; omega
  have hPosNeg_ne : vPos ≠ vNeg := fun h ↦ by
    have h0 := congrFun (congrArg Subtype.val h) 0; dsimp [vPos, vNeg] at h0; omega
  let S : Set LatticeZ1Univ := {v | v ≠ u}
  let pair : Set LatticeZ1Univ := {vPos, vNeg}
  have hsub : pair ⊆ S := fun _ hv ↦ by rcases hv with rfl | rfl <;> assumption
  have hsdiff0 : (∑ᶠ v ∈ S \ pair, latticeLaplacian 1 u.1 v.1 • g' v) = 0 :=
    finsum_mem_of_eqOn_zero fun v ⟨hvu, hv_not⟩ ↦ by
      change latticeLaplacian 1 u.1 v.1 • g' v = 0
      rw [latticeLaplacian_of_ne 1 (fun h ↦ hvu (Subtype.ext h.symm))]
      have hnot1 : (∑ i : Fin 1, (u.1 i - v.1 i).natAbs) ≠ 1 := by
        rw [Fin.sum_univ_one]; intro h1
        rcases (by omega : v.1 0 = u.1 0 + 1 ∨ v.1 0 = u.1 0 - 1) with hp | hn
        · exact hv_not (Or.inl (Subtype.ext (funext fun i ↦ by fin_cases i; exact hp)))
        · exact hv_not (Or.inr (Subtype.ext (funext fun i ↦ by fin_cases i; exact hn)))
      split_ifs <;> [contradiction; exact zero_smul ℤ (g' v)]
  rw [← finsum_mem_add_sdiff' hsub hfin, hsdiff0, add_zero, finsum_mem_pair hPosNeg_ne]
  have hlapPos : latticeLaplacian 1 u.1 vPos.1 = 1 := by
    rw [latticeLaplacian_of_ne 1 (fun h ↦ hPos_ne (Subtype.ext h.symm)), Fin.sum_univ_one]
    have h1 : (u.1 0 - vPos.1 0).natAbs = 1 := by dsimp [vPos]; omega
    split_ifs; rfl
  have hlapNeg : latticeLaplacian 1 u.1 vNeg.1 = 1 := by
    rw [latticeLaplacian_of_ne 1 (fun h ↦ hNeg_ne (Subtype.ext h.symm)), Fin.sum_univ_one]
    have h1 : (u.1 0 - vNeg.1 0).natAbs = 1 := by dsimp [vNeg]; omega
    split_ifs; rfl
  rw [hlapPos, hlapNeg, one_smul, one_smul]

/-- The linear coordinate function `z ↦ z 0` is discrete harmonic on the infinite lattice `ℤ^1`. -/
theorem linear_mem_domainHarmonic_latticeZ1 :
    (fun u : (laplacianDomainOfLatticeSet 1 univ).Carrier ↦ (u : LatticeZ1Univ).1 0) ∈
      DomainHarmonic (laplacianDomainOfLatticeSet 1 univ) ℤ := by
  rw [mem_domainHarmonic_iff]; intro u
  rw [domainLaplacianHom_latticeZ1_univ_eval _ u.1]; simp only [smul_eq_mul]; ring

/-- The bundled linear discrete harmonic function `z ↦ z 0` on `ℤ^1`. -/
noncomputable def linearHarmonicZ1 : DomainHarmonic (laplacianDomainOfLatticeSet 1 univ) ℤ :=
  ⟨fun u ↦ (u : LatticeZ1Univ).1 0, linear_mem_domainHarmonic_latticeZ1⟩

@[simp, grind =]
theorem linearHarmonicZ1_apply (u : (laplacianDomainOfLatticeSet 1 univ).Carrier) :
    linearHarmonicZ1.1 u = (u : LatticeZ1Univ).1 0 := rfl

/-- `DomainHarmonic (laplacianDomainOfLatticeSet 1 Set.univ) ℤ` is nontrivial via `z ↦ z 0`. -/
instance instNontrivialDomainHarmonicLatticeZ1 :
    Nontrivial (DomainHarmonic (laplacianDomainOfLatticeSet 1 univ) ℤ) :=
  ⟨⟨linearHarmonicZ1, 0, fun h ↦ by
    let u1 : (laplacianDomainOfLatticeSet 1 univ).Carrier :=
      (⟨fun _ ↦ 1, mem_univ _⟩ : LatticeZ1Univ)
    have h1 : linearHarmonicZ1.1 u1 = (0 : DomainHarmonic (laplacianDomainOfLatticeSet 1 univ) ℤ).1
        u1 := congrFun (congrArg Subtype.val h) u1
    exact one_ne_zero h1⟩⟩

/-- Negative witness for `DomainHarmonic`: `z ↦ (z 0) ^ 2` is not discrete harmonic on `ℤ^1`. -/
theorem quad_notMem_domainHarmonic_latticeZ1 :
    (fun u : (laplacianDomainOfLatticeSet 1 univ).Carrier ↦ ((u : LatticeZ1Univ).1 0) ^ 2) ∉
      DomainHarmonic (laplacianDomainOfLatticeSet 1 univ) ℤ := by
  intro hmem
  let u0 : LatticeZ1Univ := ⟨fun _ ↦ 0, mem_univ _⟩
  have hval := mem_domainHarmonic_iff.mp hmem
    ⟨u0, isDomainInterior_laplacianDomainOfLatticeSet_univ 1 u0⟩
  rw [domainLaplacianHom_latticeZ1_univ_eval _ u0] at hval
  norm_num [u0] at hval

/-- Nontriviality of the harmonic presheaf sections `(opensHarmonicPresheaf 1 ℤ).obj (op ⊤)`. -/
instance instNontrivialOpensHarmonicPresheafTopZ1 :
    Nontrivial ((opensHarmonicPresheaf 1 ℤ).obj (op ⊤)) := by
  have heq : latticePointsInOpen 1 ⊤ = univ := eq_univ_of_forall fun _ ↦ trivial
  change Nontrivial (DomainHarmonic (laplacianDomainOfLatticeSet 1 (latticePointsInOpen 1 ⊤)) ℤ)
  rw [heq]; infer_instance

/-- The three-point discrete interval `{1, 2, 3} = {z : Fin 1 → ℤ | 0 < z 0 ∧ z 0 < 4}`. -/
def intervalThreeSet : Set (Fin 1 → ℤ) := {z : Fin 1 → ℤ | 0 < z 0 ∧ z 0 < 4}

/-- Element `z = 1` of `intervalThreeSet`. -/
def intervalThreeOne : intervalThreeSet := ⟨fun _ ↦ 1, by change 0 < (1 : ℤ) ∧ (1 : ℤ) < 4; omega⟩

/-- Element `z = 2` of `intervalThreeSet`. -/
def intervalThreeTwo : intervalThreeSet := ⟨fun _ ↦ 2, by change 0 < (2 : ℤ) ∧ (2 : ℤ) < 4; omega⟩

/-- The carrier of `laplacianDomainOfLatticeSet 1 intervalThreeSet` is nontrivial. -/
instance instNontrivialIntervalThreeCarrier :
    Nontrivial (laplacianDomainOfLatticeSet 1 intervalThreeSet).Carrier :=
  ⟨⟨intervalThreeOne, intervalThreeTwo, fun h ↦ by
    have h0 : (1 : ℤ) = 2 := congrFun (congrArg Subtype.val h) 0; omega⟩⟩

/-- Interior witness on `intervalThreeSet`: `z = 2` is an interior vertex of `{1, 2, 3}`. -/
theorem isDomainInterior_intervalThree_two :
    IsDomainInterior (laplacianDomainOfLatticeSet 1 intervalThreeSet) intervalThreeTwo := by
  rw [isDomainInterior_laplacianDomainOfLatticeSet_iff]
  intro w hw; rw [Fin.sum_univ_one] at hw
  have hw2 : ((2 : ℤ) - w 0).natAbs = 1 := hw
  change 0 < w 0 ∧ w 0 < 4; omega

/-- Boundary witness on `intervalThreeSet`: `z = 1` is a boundary vertex of `{1, 2, 3}`. -/
theorem isDomainBoundary_intervalThree_one :
    IsDomainBoundary (laplacianDomainOfLatticeSet 1 intervalThreeSet) intervalThreeOne := by
  change ¬ IsDomainInterior (laplacianDomainOfLatticeSet 1 intervalThreeSet) intervalThreeOne
  rw [isDomainInterior_laplacianDomainOfLatticeSet_iff]
  intro hall
  have h0 : (fun _ : Fin 1 ↦ (0 : ℤ)) ∈ intervalThreeSet :=
    hall (fun _ ↦ 0) (by rw [Fin.sum_univ_one]; rfl)
  exact absurd h0.1 (by norm_num)

/-- Combined positive and negative separation witness for `IsDomainInterior` and `IsDomainBoundary`
on `{z : Fin 1 → ℤ | 0 < z 0 ∧ z 0 < 4}`. -/
theorem exists_isDomainInterior_and_isDomainBoundary_intervalThree :
    (∃ u : (laplacianDomainOfLatticeSet 1 intervalThreeSet).Carrier,
      IsDomainInterior (laplacianDomainOfLatticeSet 1 intervalThreeSet) u ∧
        ¬ IsDomainBoundary (laplacianDomainOfLatticeSet 1 intervalThreeSet) u) ∧
    (∃ v : (laplacianDomainOfLatticeSet 1 intervalThreeSet).Carrier,
      IsDomainBoundary (laplacianDomainOfLatticeSet 1 intervalThreeSet) v ∧
        ¬ IsDomainInterior (laplacianDomainOfLatticeSet 1 intervalThreeSet) v) :=
  ⟨⟨intervalThreeTwo, isDomainInterior_intervalThree_two,
      fun h ↦ h isDomainInterior_intervalThree_two⟩,
   ⟨intervalThreeOne, isDomainBoundary_intervalThree_one, isDomainBoundary_intervalThree_one⟩⟩

end Witnesses

end Sandpile
