/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import PaperLib.AlgebraicTopology.SingularHomology.ChainUniversalCoefficient
public import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import TauCeti.Algebra.Homology.EulerCharacteristic.ChainComplex
import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Basic
import TauCeti.Algebra.Homology.Semisimple

/-!
# Cellular Euler--Poincaré, Mayer--Vietoris, Künneth, and Universal Coefficient Theorems

Homological algebra of finite cellular (skeletal) chain complexes over commutative rings, fields,
and principal ideal domains, built on Mathlib's `ChainComplex (ModuleCat R) ℕ` under standard
Lean axioms.

## Main declarations

* `PaperLib.AlgebraicTopology.CellularHomology.FiniteCellularComplex`, `CellularChainMap`,
  `CellularHomotopy`, `mappingCone`, `CellularSubcomplex`, `CellularTriad`, and
  `FiniteCellularComplex.tensor`.
* `PaperLib.AlgebraicTopology.CellularHomology.eulerPoincare_alternatingBetti_eq`:
  Euler--Poincaré formula.
* `PaperLib.AlgebraicTopology.CellularHomology.mayerVietoris_longExact_and_eulerAdditivity`:
  cellular Mayer--Vietoris long exact sequence and Euler characteristic additivity.
* `PaperLib.AlgebraicTopology.CellularHomology.algebraicKunneth_field_iso`: field-linear Künneth
  isomorphism and multiplicativity of Poincaré polynomials and Euler characteristics.
* `PaperLib.AlgebraicTopology.CellularHomology.universalCoefficient_pid_splitExact`: split universal
  coefficient theorem over PIDs.
-/

public section

universe u

open CategoryTheory Limits
open scoped DirectSum TensorProduct

namespace PaperLib.AlgebraicTopology.CellularHomology
private lemma moduleCat_shortExact_mk {R : Type u} [CommRing R]
    (S : ShortComplex (ModuleCat.{u} R))
    (hinj : Function.Injective S.f) (hsurj : Function.Surjective S.g)
    (hex : ∀ x₂ : S.X₂, S.g x₂ = 0 → ∃ x₁ : S.X₁, S.f x₁ = x₂) : S.ShortExact where
  exact := S.moduleCat_exact_iff.mpr hex
  mono_f := (ModuleCat.mono_iff_injective S.f).mpr hinj
  epi_g := (ModuleCat.epi_iff_surjective S.g).mpr hsurj
private lemma lift_biprodIsoProd_hom {R : Type u} [Ring R] {M N P : ModuleCat.{u} R}
    (f₁ : P ⟶ M) (f₂ : P ⟶ N) :
    biprod.lift f₁ f₂ ≫ (M.biprodIsoProd N).hom = ModuleCat.ofHom (f₁.hom.prod f₂.hom) := by
  rw [← Iso.eq_comp_inv]; apply biprod.hom_ext
  · rw [Category.assoc, ModuleCat.biprodIsoProd_inv_comp_fst, biprod.lift_fst]
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  · rw [Category.assoc, ModuleCat.biprodIsoProd_inv_comp_snd, biprod.lift_snd]
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
private lemma biprodIsoProd_inv_desc {R : Type u} [Ring R] {M N P : ModuleCat.{u} R}
    (g₁ : M ⟶ P) (g₂ : N ⟶ P) :
    (M.biprodIsoProd N).inv ≫ biprod.desc g₁ g₂ = ModuleCat.ofHom (g₁.hom.coprod g₂.hom) := by
  rw [← Category.id_comp (biprod.desc g₁ g₂), ← biprod.total, Preadditive.add_comp,
    Category.assoc, biprod.inl_desc, Category.assoc, biprod.inr_desc, Preadditive.comp_add,
    ← Category.assoc, ModuleCat.biprodIsoProd_inv_comp_fst,
    ← Category.assoc, ModuleCat.biprodIsoProd_inv_comp_snd]
  exact ModuleCat.hom_ext (LinearMap.ext fun ⟨_, _⟩ => rfl)
private lemma monomialSum_coeff {S : Type*} [Semiring S] (N : ℕ) (a : ℕ → S)
    (hvan : ∀ k, N < k → a k = 0) (k : ℕ) :
    (∑ j ∈ Finset.range (N + 1), Polynomial.monomial j (a j)).coeff k = a k := by
  change (Polynomial.lcoeff S k) _ = _; rw [map_sum]
  by_cases hk : k < N + 1
  · rw [Finset.sum_eq_single k (fun _ _ hbk => by simp [Polynomial.coeff_monomial, hbk])
      (fun hm => (hm (Finset.mem_range.mpr hk)).elim)]; simp
  · rw [hvan k (by omega)]
    exact Finset.sum_eq_zero fun b hb => by
      have : b ≠ k := by have := Finset.mem_range.mp hb; omega
      simp [Polynomial.coeff_monomial, this]

/-! ### Section 1: Finite cellular / skeletal chain complexes -/

/-- A finite skeletal cellular chain complex over a commutative ring `R`, given by finitely many
`k`-cells vanishing above `dim` and boundary maps satisfying `∂_k ∘ ∂_{k+1} = 0`. -/
structure FiniteCellularComplex (R : Type u) [CommRing R] where
  /-- Upper bound on cell dimension. -/
  dim : ℕ
  /-- The type of `k`-cells. -/
  Cell : ℕ → Type u
  /-- Finiteness of `k`-cells. -/
  fintypeCell : ∀ k, Fintype (Cell k)
  /-- Decidable equality on `k`-cells. -/
  decEqCell : ∀ k, DecidableEq (Cell k)
  /-- Cells vanish strictly above `dim`. -/
  vanish : ∀ k, dim < k → IsEmpty (Cell k)
  /-- Cellular boundary map `(k + 1)`-chains `→` `k`-chains. -/
  boundary : ∀ k, (Cell (k + 1) →₀ R) →ₗ[R] (Cell k →₀ R)
  /-- Consecutive boundary maps compose to zero. -/
  d_comp_d : ∀ k, (boundary k).comp (boundary (k + 1)) = 0

namespace FiniteCellularComplex
section CommRing
variable {R : Type u} [CommRing R] (C : FiniteCellularComplex R)

/-- Number of `k`-cells of `C`. -/
def cellCount (k : ℕ) : ℕ := @Fintype.card (C.Cell k) (C.fintypeCell k)
theorem cellCount_def (k : ℕ) :
    C.cellCount k = @Fintype.card (C.Cell k) (C.fintypeCell k) := by rw [cellCount]

/-- Incidence coefficient `[j : i]` of a `(k + 1)`-cell `j` on a `k`-cell `i`. -/
noncomputable def incidence (k : ℕ) (i : C.Cell k) (j : C.Cell (k + 1)) : R :=
  C.boundary k (Finsupp.single j 1) i
@[simp] theorem incidence_apply (k : ℕ) (i : C.Cell k) (j : C.Cell (k + 1)) :
    C.incidence k i j = C.boundary k (Finsupp.single j 1) i := by rw [incidence]

/-- Euler characteristic `χ(C) = ∑_{k=0}^{dim} (-1)^k #Cell_k`. -/
def eulerChar : ℤ := ∑ k ∈ Finset.range (C.dim + 1), (-1 : ℤ) ^ k * (C.cellCount k : ℤ)
theorem eulerChar_def :
    C.eulerChar = ∑ k ∈ Finset.range (C.dim + 1), (-1 : ℤ) ^ k * (C.cellCount k : ℤ) := by
  rw [eulerChar]
@[simp] theorem cellCount_eq_zero_of_gt {k : ℕ} (hk : C.dim < k) : C.cellCount k = 0 := by
  rw [cellCount_def]; let _ := C.fintypeCell k; have : IsEmpty (C.Cell k) := C.vanish k hk
  exact Fintype.card_eq_zero
theorem eulerChar_eq_sum_of_le {N : ℕ} (hN : C.dim ≤ N) :
    C.eulerChar = ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (C.cellCount k : ℤ) := by
  rw [eulerChar_def]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) fun k _ hk => ?_
  have hgt : C.dim < k := by simp only [Finset.mem_range] at hk; omega
  simp [C.cellCount_eq_zero_of_gt hgt]
@[simp] theorem boundary_eq_zero_of_ge {k : ℕ} (hk : C.dim ≤ k) : C.boundary k = 0 := by
  ext j; exact (C.vanish (k + 1) (by omega)).elim j

/-- The `ChainComplex (ModuleCat.{u} R) ℕ` associated to a finite cellular complex. -/
@[expose] noncomputable def toChainComplex : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (fun k => ModuleCat.of R (C.Cell k →₀ R))
    (fun k => ModuleCat.ofHom (C.boundary k)) (fun k => ModuleCat.hom_ext (C.d_comp_d k))
@[simp] theorem toChainComplex_X (k : ℕ) :
    C.toChainComplex.X k = ModuleCat.of R (C.Cell k →₀ R) := rfl
@[simp] theorem toChainComplex_d (k : ℕ) :
    C.toChainComplex.d (k + 1) k = ModuleCat.ofHom (C.boundary k) :=
  ChainComplex.of_d (fun k => ModuleCat.of R (C.Cell k →₀ R))
    (fun k => ModuleCat.ofHom (C.boundary k)) k
theorem toChainComplex_d_eq_zero_of_ge {k : ℕ} (hk : C.dim ≤ k) :
    C.toChainComplex.d (k + 1) k = 0 := by
  rw [C.toChainComplex_d k, C.boundary_eq_zero_of_ge hk]; rfl

/-- The `k`-th cellular homology module of `C`. -/
@[expose] noncomputable def homology (k : ℕ) : ModuleCat.{u} R := C.toChainComplex.homology k
theorem homology_def (k : ℕ) : C.homology k = C.toChainComplex.homology k := rfl
theorem moduleFree_toChainComplex_X (k : ℕ) : Module.Free R (C.toChainComplex.X k) := by
  change Module.Free R (C.Cell k →₀ R); infer_instance
theorem moduleFinite_toChainComplex_X (k : ℕ) : Module.Finite R (C.toChainComplex.X k) := by
  let _ := C.fintypeCell k; change Module.Finite R (C.Cell k →₀ R); infer_instance
theorem projective_toChainComplex_X (k : ℕ) : Projective (C.toChainComplex.X k) :=
  ModuleCat.projective_of_free (Finsupp.basisSingleOne : Module.Basis (C.Cell k) R (C.Cell k →₀ R))
theorem isZero_toChainComplex_X_of_gt {k : ℕ} (hk : C.dim < k) : IsZero (C.toChainComplex.X k) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  have : IsEmpty (C.Cell k) := C.vanish k hk; change Subsingleton (C.Cell k →₀ R); infer_instance
theorem isZero_homology_of_gt {k : ℕ} (hk : C.dim < k) : IsZero (C.homology k) :=
  ((C.toChainComplex.exactAt_iff k).2
    (ShortComplex.exact_of_isZero_X₂ _ (C.isZero_toChainComplex_X_of_gt hk))).isZero_homology
end CommRing
section Field
variable {𝔽 : Type u} [Field 𝔽] (C : FiniteCellularComplex 𝔽)

/-- The `k`-th Betti number `b_k(C) = dim_𝔽 H_k(C)` over a field `𝔽`. -/
noncomputable def bettiNumber (k : ℕ) : ℕ := Module.finrank 𝔽 (C.toChainComplex.homology k)
theorem bettiNumber_def (k : ℕ) :
    C.bettiNumber k = Module.finrank 𝔽 (C.toChainComplex.homology k) := by rw [bettiNumber]
@[simp] theorem bettiNumber_eq_zero_of_gt {k : ℕ} (hk : C.dim < k) : C.bettiNumber k = 0 := by
  rw [bettiNumber_def]; exact ModuleCat.finrank_eq_zero_of_isZero (C.isZero_homology_of_gt hk)

/-- The Poincaré polynomial `P_C(t) = ∑_{k=0}^{dim} b_k(C) t^k`. -/
noncomputable def poincarePoly : Polynomial ℕ :=
  ∑ k ∈ Finset.range (C.dim + 1), Polynomial.monomial k (C.bettiNumber k)
theorem poincarePoly_def :
    C.poincarePoly = ∑ k ∈ Finset.range (C.dim + 1), Polynomial.monomial k (C.bettiNumber k) := by
  rw [poincarePoly]
@[simp] theorem poincarePoly_coeff (k : ℕ) : C.poincarePoly.coeff k = C.bettiNumber k :=
  poincarePoly_def C ▸
    monomialSum_coeff C.dim C.bettiNumber (fun _ hk => C.bettiNumber_eq_zero_of_gt hk) k
end Field
end FiniteCellularComplex

/-! ### Section 2: Cellular chain maps, chain homotopies, and mapping cones -/

/-- A morphism of finite cellular chain complexes over `R`. -/
structure CellularChainMap {R : Type u} [CommRing R] (C D : FiniteCellularComplex R) where
  /-- Degreewise `R`-linear maps on cellular chain modules. -/
  f : ∀ k, (C.Cell k →₀ R) →ₗ[R] (D.Cell k →₀ R)
  /-- Commutation with the cellular boundary maps. -/
  comm : ∀ k, (D.boundary k).comp (f (k + 1)) = (f k).comp (C.boundary k)

namespace CellularChainMap
variable {R : Type u} [CommRing R]
@[ext] theorem ext {C D : FiniteCellularComplex R} {φ ψ : CellularChainMap C D}
    (h : ∀ k, φ.f k = ψ.f k) : φ = ψ := by cases φ; cases ψ; congr; funext k; exact h k

/-- Identity cellular chain map. -/
noncomputable def id (C : FiniteCellularComplex R) : CellularChainMap C C where
  f _ := LinearMap.id; comm _ := by simp

/-- Composition of cellular chain maps. -/
noncomputable def comp {C D E : FiniteCellularComplex R}
    (ψ : CellularChainMap D E) (φ : CellularChainMap C D) : CellularChainMap C E where
  f k := (ψ.f k).comp (φ.f k)
  comm k := by
    rw [← LinearMap.comp_assoc, ψ.comm k, LinearMap.comp_assoc, φ.comm k, ← LinearMap.comp_assoc]
@[simp] theorem id_f (C : FiniteCellularComplex R) (k : ℕ) : (id C).f k = LinearMap.id := by rw [id]
@[simp] theorem comp_f {C D E : FiniteCellularComplex R}
    (ψ : CellularChainMap D E) (φ : CellularChainMap C D) (k : ℕ) :
    (ψ.comp φ).f k = (ψ.f k).comp (φ.f k) := by rw [comp]

/-- The morphism of `ChainComplex (ModuleCat.{u} R) ℕ` induced by a cellular chain map. -/
noncomputable def toHom {C D : FiniteCellularComplex R} (φ : CellularChainMap C D) :
    C.toChainComplex ⟶ D.toChainComplex where
  f k := ModuleCat.ofHom (φ.f k)
  comm' i j hij := by
    change j + 1 = i at hij; subst hij
    simp only [FiniteCellularComplex.toChainComplex_d]; exact ModuleCat.hom_ext (φ.comm j)
@[simp] theorem toHom_f {C D : FiniteCellularComplex R} (φ : CellularChainMap C D) (k : ℕ) :
    φ.toHom.f k = ModuleCat.ofHom (φ.f k) := by rw [toHom]
@[simp] theorem toHom_id (C : FiniteCellularComplex R) : (id C).toHom = 𝟙 C.toChainComplex := by
  ext k; simp
@[simp] theorem toHom_comp {C D E : FiniteCellularComplex R}
    (ψ : CellularChainMap D E) (φ : CellularChainMap C D) :
    (ψ.comp φ).toHom = φ.toHom ≫ ψ.toHom := by ext k; simp

/-- The morphism on `k`-th cellular homology induced by a cellular chain map. -/
noncomputable def homologyMap {C D : FiniteCellularComplex R} (φ : CellularChainMap C D)
    (k : ℕ) : C.homology k ⟶ D.homology k := HomologicalComplex.homologyMap φ.toHom k
theorem homologyMap_def {C D : FiniteCellularComplex R} (φ : CellularChainMap C D) (k : ℕ) :
    φ.homologyMap k = HomologicalComplex.homologyMap φ.toHom k := by rw [homologyMap]
@[simp] theorem homologyMap_id (C : FiniteCellularComplex R) (k : ℕ) :
    (id C).homologyMap k = 𝟙 (C.homology k) := by
  rw [homologyMap_def, toHom_id, HomologicalComplex.homologyMap_id]; rfl
@[simp] theorem homologyMap_comp {C D E : FiniteCellularComplex R}
    (ψ : CellularChainMap D E) (φ : CellularChainMap C D) (k : ℕ) :
    (ψ.comp φ).homologyMap k = φ.homologyMap k ≫ ψ.homologyMap k := by
  rw [homologyMap_def, toHom_comp, HomologicalComplex.homologyMap_comp]; rfl
end CellularChainMap

/-- A cellular chain homotopy between two cellular chain maps `φ, ψ : C → D`. -/
structure CellularHomotopy {R : Type u} [CommRing R] {C D : FiniteCellularComplex R}
    (φ ψ : CellularChainMap C D) where
  /-- Degree-raising homotopy operators `s_k : C_k → D_{k+1}`. -/
  s : ∀ k, (C.Cell k →₀ R) →ₗ[R] (D.Cell (k + 1) →₀ R)
  /-- Homotopy relation in degree `0`: `φ_0 - ψ_0 = ∂_0 ∘ s_0`. -/
  comm_zero : φ.f 0 - ψ.f 0 = (D.boundary 0).comp (s 0)
  /-- Homotopy relation in degree `k + 1`: `φ_{k+1} - ψ_{k+1} = ∂_{k+1} ∘ s_{k+1} + s_k ∘ ∂_k`. -/
  comm_succ : ∀ k,
    φ.f (k + 1) - ψ.f (k + 1) = (D.boundary (k + 1)).comp (s (k + 1)) + (s k).comp (C.boundary k)

namespace CellularHomotopy

variable {R : Type u} [CommRing R] {C D : FiniteCellularComplex R} {φ ψ : CellularChainMap C D}

/-- Convert a cellular chain homotopy into a Mathlib `Homotopy` on `toChainComplex`. -/
noncomputable def toHomotopy (h : CellularHomotopy φ ψ) : Homotopy φ.toHom ψ.toHom where
  hom i j :=
    if hij : i + 1 = j then
      ModuleCat.ofHom (h.s i) ≫ eqToHom (congrArg D.toChainComplex.X hij)
    else 0
  zero i j hij := dite_eq_right (fun h => absurd h hij)
  comm
    | 0 => by
      rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex]
      simp only [↓reduceDIte, zero_add, FiniteCellularComplex.toChainComplex_d,
        CellularChainMap.toHom_f]
      refine ModuleCat.hom_ext <| LinearMap.ext fun x => ?_
      change (φ.f 0) x = (D.boundary 0) (h.s 0 x) + (ψ.f 0) x
      rw [← sub_eq_iff_eq_add]; exact LinearMap.congr_fun h.comm_zero x
    | k + 1 => by
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex]
      simp only [↓reduceDIte, FiniteCellularComplex.toChainComplex_d, CellularChainMap.toHom_f]
      refine ModuleCat.hom_ext <| LinearMap.ext fun x => ?_
      change (φ.f (k + 1)) x =
        (h.s k) (C.boundary k x) + (D.boundary (k + 1)) (h.s (k + 1) x) + (ψ.f (k + 1)) x
      rw [← sub_eq_iff_eq_add, add_comm (h.s k (C.boundary k x))]
      exact LinearMap.congr_fun (h.comm_succ k) x

/-- Homotopic cellular chain maps induce equal morphisms on cellular homology. -/
theorem homologyMap_eq_of_homotopy (h : CellularHomotopy φ ψ) (k : ℕ) :
    φ.homologyMap k = ψ.homologyMap k := h.toHomotopy.homologyMap_eq k
end CellularHomotopy

section MappingCone
variable {R : Type u} [CommRing R]

/-- The cells of the mapping cone of a cellular chain map `φ : C → D`. -/
abbrev MappingConeCell (C D : FiniteCellularComplex R) : ℕ → Type u
  | 0 => D.Cell 0
  | k + 1 => D.Cell (k + 1) ⊕ C.Cell k
private noncomputable def coneEquiv {α β : Type u} : ((α ⊕ β) →₀ R) ≃ₗ[R] (α →₀ R) × (β →₀ R) :=
  Finsupp.sumFinsuppLEquivProdFinsupp (R := R)
private lemma coneEquiv_lmapDomain_inl {α β : Type u} (x : α →₀ R) :
    coneEquiv (R := R) (β := β) (Finsupp.lmapDomain R R Sum.inl x) = (x, 0) :=
  Prod.ext (Finsupp.ext fun i => Finsupp.mapDomain_apply_of_injective Sum.inl_injective x i)
    (Finsupp.ext fun _ => Finsupp.mapDomain_of_notMem_range _ _ fun ⟨_, h⟩ => Sum.inl_ne_inr h)
private lemma coneEquiv_lmapDomain_inr {α β : Type u} (y : β →₀ R) :
    coneEquiv (R := R) (α := α) (Finsupp.lmapDomain R R Sum.inr y) = (0, y) :=
  Prod.ext
    (Finsupp.ext fun _ => Finsupp.mapDomain_of_notMem_range _ _ fun ⟨_, h⟩ => Sum.inr_ne_inl h)
    (Finsupp.ext fun i => Finsupp.mapDomain_apply_of_injective Sum.inr_injective y i)
private noncomputable def coneBoundary {C D : FiniteCellularComplex R} (φ : CellularChainMap C D) :
    ∀ k, (MappingConeCell C D (k + 1) →₀ R) →ₗ[R] (MappingConeCell C D k →₀ R)
  | 0 => ((D.boundary 0).coprod (φ.f 0)).comp (coneEquiv (R := R)).toLinearMap
  | k + 1 =>
      (coneEquiv (R := R)).symm.toLinearMap.comp
        (((LinearMap.inl R _ _).comp ((D.boundary (k + 1)).coprod (φ.f (k + 1)))) +
          ((LinearMap.inr R _ _).comp ((-(C.boundary k)).comp (LinearMap.snd R _ _))))
        |>.comp (coneEquiv (R := R)).toLinearMap
private lemma coneBoundary_zero_apply {C D : FiniteCellularComplex R}
    (φ : CellularChainMap C D) (x : (D.Cell 1 ⊕ C.Cell 0) →₀ R) :
    coneBoundary φ 0 x =
      D.boundary 0 (coneEquiv (R := R) x).1 + φ.f 0 (coneEquiv (R := R) x).2 := rfl
private lemma coneBoundary_succ_apply {C D : FiniteCellularComplex R}
    (φ : CellularChainMap C D) (k : ℕ) (x : (D.Cell (k + 2) ⊕ C.Cell (k + 1)) →₀ R) :
    coneEquiv (R := R) (coneBoundary φ (k + 1) x) =
      (D.boundary (k + 1) (coneEquiv (R := R) x).1 + φ.f (k + 1) (coneEquiv (R := R) x).2,
        -(C.boundary k (coneEquiv (R := R) x).2)) := by
  change coneEquiv (R := R) ((coneEquiv (R := R)).symm _) = _; rw [LinearEquiv.apply_symm_apply]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
    LinearMap.coprod_apply, LinearMap.neg_apply, LinearMap.snd_apply, LinearEquiv.coe_coe,
    Prod.mk_add_mk, add_zero, zero_add]
private lemma cone_cancel {C D : FiniteCellularComplex R} (φ : CellularChainMap C D)
    (k : ℕ) (a : D.Cell (k + 2) →₀ R) (b : C.Cell (k + 1) →₀ R) :
    D.boundary k (D.boundary (k + 1) a + φ.f (k + 1) b) + φ.f k (-(C.boundary k b)) = 0 := by
  rw [map_add, map_neg, show D.boundary k (D.boundary (k + 1) a) = 0 from
    LinearMap.congr_fun (D.d_comp_d k) a,
    show D.boundary k (φ.f (k + 1) b) = φ.f k (C.boundary k b) from
      LinearMap.congr_fun (φ.comm k) b, zero_add, add_neg_cancel]

/-- The algebraic mapping cone `Cone(φ)` of a cellular chain map `φ : C → D`. -/
noncomputable def mappingCone {C D : FiniteCellularComplex R} (φ : CellularChainMap C D) :
    FiniteCellularComplex R where
  dim := max D.dim (C.dim + 1)
  Cell := MappingConeCell C D
  fintypeCell
    | 0 => D.fintypeCell 0
    | k + 1 => let _ := D.fintypeCell (k + 1); let _ := C.fintypeCell k; inferInstance
  decEqCell
    | 0 => D.decEqCell 0
    | k + 1 => let _ := D.decEqCell (k + 1); let _ := C.decEqCell k; inferInstance
  vanish
    | 0, hk => D.vanish 0 (lt_of_le_of_lt (le_max_left _ _) hk)
    | k + 1, hk =>
        have : IsEmpty (D.Cell (k + 1)) := D.vanish (k + 1) (lt_of_le_of_lt (le_max_left _ _) hk)
        have : IsEmpty (C.Cell k) :=
          C.vanish k (by have := lt_of_le_of_lt (le_max_right _ _) hk; omega)
        inferInstance
  boundary := coneBoundary φ
  d_comp_d
    | 0 => LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, LinearMap.zero_apply]
      rw [coneBoundary_zero_apply, coneBoundary_succ_apply]; exact cone_cancel φ 0 _ _
    | k + 1 => LinearMap.ext fun x => (coneEquiv (R := R)).injective <| by
      simp only [LinearMap.comp_apply, LinearMap.zero_apply]
      rw [map_zero, coneBoundary_succ_apply, coneBoundary_succ_apply]
      refine Prod.ext (cone_cancel φ (k + 1) _ _) ?_
      dsimp only; rw [map_neg, neg_neg]; exact LinearMap.congr_fun (C.d_comp_d k) _

/-- The degree-shifted finite cellular complex `C[-1]` with `(C[-1])_{k+1} = C_k`. -/
noncomputable def shiftComplex (C : FiniteCellularComplex R) : FiniteCellularComplex R where
  dim := C.dim + 1
  Cell | 0 => PEmpty | k + 1 => C.Cell k
  fintypeCell | 0 => inferInstance | k + 1 => C.fintypeCell k
  decEqCell | 0 => inferInstance | k + 1 => C.decEqCell k
  vanish | 0, _ => inferInstance | k + 1, hk => C.vanish k (by omega)
  boundary | 0 => 0 | k + 1 => -(C.boundary k)
  d_comp_d
    | 0 => LinearMap.zero_comp _
    | k + 1 => LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, LinearMap.neg_apply, map_neg, neg_neg, LinearMap.zero_apply]
      exact LinearMap.congr_fun (C.d_comp_d k) x

/-- Canonical inclusion `D → Cone(φ)`. -/
noncomputable def mappingConeInl {C D : FiniteCellularComplex R} (φ : CellularChainMap C D) :
    CellularChainMap D (mappingCone φ) where
  f | 0 => LinearMap.id | k + 1 => Finsupp.lmapDomain R R Sum.inl
  comm
    | 0 => LinearMap.ext fun x => by
      change coneBoundary φ 0 (Finsupp.lmapDomain R R Sum.inl x) = D.boundary 0 x
      rw [coneBoundary_zero_apply, coneEquiv_lmapDomain_inl]; simp
    | k + 1 => LinearMap.ext fun x => (coneEquiv (R := R)).injective <| by
      change coneEquiv (R := R) (coneBoundary φ (k + 1) (Finsupp.lmapDomain R R Sum.inl x)) =
        coneEquiv (R := R) (Finsupp.lmapDomain R R Sum.inl (D.boundary (k + 1) x))
      rw [coneBoundary_succ_apply, coneEquiv_lmapDomain_inl, coneEquiv_lmapDomain_inl]; simp

/-- Canonical projection `Cone(φ) → C[-1]`. -/
noncomputable def mappingConeProj {C D : FiniteCellularComplex R} (φ : CellularChainMap C D) :
    CellularChainMap (mappingCone φ) (shiftComplex C) where
  f | 0 => 0 | k + 1 => (LinearMap.snd R _ _).comp (coneEquiv (R := R)).toLinearMap
  comm
    | 0 => LinearMap.ext fun _ => rfl
    | k + 1 => LinearMap.ext fun x => by
      let x' : (D.Cell (k + 2) ⊕ C.Cell (k + 1)) →₀ R := x
      change -(C.boundary k (coneEquiv (R := R) x').2) =
        (coneEquiv (R := R) (coneBoundary φ (k + 1) x')).2
      rw [coneBoundary_succ_apply]

/-- The short complex `0 → D → Cone(φ) → C[-1] → 0`. -/
noncomputable def mappingConeShortComplex {C D : FiniteCellularComplex R}
    (φ : CellularChainMap C D) : ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ) :=
  ShortComplex.mk (mappingConeInl φ).toHom (mappingConeProj φ).toHom (by
    ext k x
    cases k with
    | zero => rfl
    | succ k =>
      let x' : D.Cell (k + 1) →₀ R := x
      change (coneEquiv (R := R) (Finsupp.lmapDomain R R Sum.inl x')).2 = 0
      rw [coneEquiv_lmapDomain_inl])

/-- The mapping cone sequence `0 → D → Cone(φ) → C[-1] → 0` is short exact. -/
theorem mappingConeShortComplex_shortExact {C D : FiniteCellularComplex R}
    (φ : CellularChainMap C D) : (mappingConeShortComplex φ).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  rintro (_ | k) <;> apply moduleCat_shortExact_mk
  · exact fun _ _ h => h
  · intro _; exact ⟨0, Finsupp.ext fun (e : PEmpty) => PEmpty.elim e⟩
  · exact fun x _ => ⟨x, rfl⟩
  · exact fun _ _ h => Finsupp.mapDomain_injective Sum.inl_injective h
  · intro y; let y' : C.Cell k →₀ R := y; refine ⟨Finsupp.lmapDomain R R Sum.inr y', ?_⟩
    change (coneEquiv (R := R) (Finsupp.lmapDomain R R Sum.inr y')).2 = y'
    rw [coneEquiv_lmapDomain_inr]
  · intro x hx; let x' : (D.Cell (k + 1) ⊕ C.Cell k) →₀ R := x
    change (coneEquiv (R := R) x').2 = 0 at hx
    refine ⟨(coneEquiv (R := R) x').1, (coneEquiv (R := R)).injective ?_⟩
    change coneEquiv (R := R) (Finsupp.lmapDomain R R Sum.inl (coneEquiv (R := R) x').1) = _
    rw [coneEquiv_lmapDomain_inl]; exact Prod.ext rfl hx.symm

/-- Euler characteristic of the mapping cone: `χ(Cone(φ)) = χ(D) - χ(C)`. -/
theorem eulerChar_mappingCone {C D : FiniteCellularComplex R} (φ : CellularChainMap C D) :
    (mappingCone φ).eulerChar = D.eulerChar - C.eulerChar := by
  let N := max D.dim (C.dim + 1)
  have hCone := (mappingCone φ).eulerChar_eq_sum_of_le (le_refl N)
  have hD : D.eulerChar = ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (D.cellCount k : ℤ) :=
    D.eulerChar_eq_sum_of_le (le_max_left _ _)
  have hC : C.eulerChar = ∑ k ∈ Finset.range N, (-1 : ℤ) ^ k * (C.cellCount k : ℤ) := by
    have h1 : C.dim + 1 ≤ N := le_max_right _ _
    rw [C.eulerChar_eq_sum_of_le (show C.dim ≤ N - 1 by omega), show N - 1 + 1 = N by omega]
  rw [hCone, hD, hC, Finset.sum_range_succ', Finset.sum_range_succ']
  have h0 : (mappingCone φ).cellCount 0 = D.cellCount 0 := rfl
  have hsucc : ∀ k, ((mappingCone φ).cellCount (k + 1) : ℤ) =
      (D.cellCount (k + 1) : ℤ) + (C.cellCount k : ℤ) := fun k => by
    rw [FiniteCellularComplex.cellCount_def, FiniteCellularComplex.cellCount_def,
      FiniteCellularComplex.cellCount_def]
    let _ := D.fintypeCell (k + 1); let _ := C.fintypeCell k
    exact_mod_cast (by
      convert Fintype.card_sum (α := D.Cell (k + 1)) (β := C.Cell k); rfl :
      @Fintype.card ((mappingCone φ).Cell (k + 1)) ((mappingCone φ).fintypeCell (k + 1)) =
        Fintype.card (D.Cell (k + 1)) + Fintype.card (C.Cell k))
  simp only [h0, hsucc, pow_succ, mul_neg, mul_one, mul_add, Finset.sum_add_distrib]
  have hneg : ∀ (f : ℕ → ℤ), ∑ k ∈ Finset.range N, -(f k) = -(∑ k ∈ Finset.range N, f k) :=
    fun f => Finset.sum_neg_distrib f
  simp only [mul_comm ((-1 : ℤ) ^ _) _, neg_mul, hneg]; ring
end MappingCone

/-! ### Section 3: Subcomplexes, excisive triads, and cellular Mayer--Vietoris -/

/-- A cellular subcomplex of `C`: a family of finite cell subsets closed under boundary. -/
structure CellularSubcomplex {R : Type u} [CommRing R] (C : FiniteCellularComplex R) where
  /-- The finite subset of `k`-cells belonging to the subcomplex. -/
  cells : ∀ k, Finset (C.Cell k)
  /-- Closure under boundary incidence. -/
  closed : ∀ k (j : C.Cell (k + 1)), j ∈ cells (k + 1) → ∀ (i : C.Cell k),
    C.incidence k i j ≠ 0 → i ∈ cells k

namespace CellularSubcomplex
variable {R : Type u} [CommRing R] {C : FiniteCellularComplex R}
@[ext] theorem ext {A B : CellularSubcomplex C} (h : ∀ k c, c ∈ A.cells k ↔ c ∈ B.cells k) :
    A = B := by
  cases A with | mk s₁ c₁ =>
  cases B with | mk s₂ c₂ =>
  have hs : s₁ = s₂ := funext fun k => Finset.ext (h k)
  subst hs; rfl

/-- Inclusion of `k`-chains of a subcomplex into `k`-chains of `C`. -/
noncomputable def inclMap (A : CellularSubcomplex C) (k : ℕ) :
    ({ c : C.Cell k // c ∈ A.cells k } →₀ R) →ₗ[R] (C.Cell k →₀ R) :=
  Finsupp.lmapDomain R R Subtype.val

/-- Restriction of `k`-chains of `C` onto the cells of `A`. -/
noncomputable def restrictMap (A : CellularSubcomplex C) (k : ℕ) :
    (C.Cell k →₀ R) →ₗ[R] ({ c : C.Cell k // c ∈ A.cells k } →₀ R) where
  toFun := Finsupp.subtypeDomain (· ∈ A.cells k)
  map_add' _ _ := by ext c; simp
  map_smul' _ _ := by ext c; simp
private lemma inclMap_apply_of_mem (A : CellularSubcomplex C) (k : ℕ)
    (x : { c : C.Cell k // c ∈ A.cells k } →₀ R) {c : C.Cell k} (hc : c ∈ A.cells k) :
    A.inclMap k x c = x ⟨c, hc⟩ :=
  Finsupp.mapDomain_apply_of_injective Subtype.val_injective x ⟨c, hc⟩
private lemma inclMap_apply_of_not_mem (A : CellularSubcomplex C) (k : ℕ)
    (x : { c : C.Cell k // c ∈ A.cells k } →₀ R) {c : C.Cell k} (hc : c ∉ A.cells k) :
    A.inclMap k x c = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ fun ⟨⟨_, hd⟩, hdc⟩ => hc (hdc ▸ hd)
private lemma boundary_mem_of_mem (A : CellularSubcomplex C) (k : ℕ)
    (x : { c : C.Cell (k + 1) // c ∈ A.cells (k + 1) } →₀ R) (i : C.Cell k)
    (hi : C.boundary k (A.inclMap (k + 1) x) i ≠ 0) : i ∈ A.cells k := by
  refine Finsupp.induction_linear x (fun h => by simp at h) (fun a b ha hb h => ?_) ?_ hi
  · rw [map_add, map_add, Finsupp.add_apply] at h
    by_cases ha0 : C.boundary k (A.inclMap (k + 1) a) i = 0
    · rw [ha0, zero_add] at h; exact hb h
    · exact ha ha0
  · intro ⟨j, hj⟩ r hr
    have hsmul : A.inclMap (k + 1) (Finsupp.single ⟨j, hj⟩ r) = r • Finsupp.single j 1 := by
      simp [inclMap, Finsupp.smul_single]
    rw [hsmul, map_smul, Finsupp.smul_apply] at hr
    refine A.closed k j hj i fun h0 => hr ?_
    rw [FiniteCellularComplex.incidence_apply] at h0; rw [h0, smul_zero]
private lemma inclMap_restrictMap_boundary (A : CellularSubcomplex C) (k : ℕ)
    (x : { c : C.Cell (k + 1) // c ∈ A.cells (k + 1) } →₀ R) :
    A.inclMap k (A.restrictMap k (C.boundary k (A.inclMap (k + 1) x))) =
      C.boundary k (A.inclMap (k + 1) x) := by
  ext i; by_cases hi : i ∈ A.cells k
  · rw [A.inclMap_apply_of_mem k _ hi]; rfl
  · rw [A.inclMap_apply_of_not_mem k _ hi]
    symm; by_contra hne; exact hi (A.boundary_mem_of_mem k x i hne)

/-- The finite cellular chain complex associated to a cellular subcomplex `A`. -/
@[expose] noncomputable def toComplex (A : CellularSubcomplex C) : FiniteCellularComplex R where
  dim := C.dim
  Cell k := { c : C.Cell k // c ∈ A.cells k }
  fintypeCell k := Finset.fintypeCoeSort (A.cells k)
  decEqCell k := by let _ := C.decEqCell k; exact inferInstance
  vanish k hk := by have : IsEmpty (C.Cell k) := C.vanish k hk; exact ⟨fun c => IsEmpty.false c.1⟩
  boundary k := (A.restrictMap k).comp ((C.boundary k).comp (A.inclMap (k + 1)))
  d_comp_d k := LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    rw [A.inclMap_restrictMap_boundary (k + 1) x,
      show C.boundary k (C.boundary (k + 1) (A.inclMap (k + 2) x)) = 0 from
        LinearMap.congr_fun (C.d_comp_d k) _, map_zero]

/-- The inclusion cellular chain map `A → C`. -/
noncomputable def incl (A : CellularSubcomplex C) : CellularChainMap A.toComplex C where
  f := A.inclMap; comm k := LinearMap.ext fun x => (A.inclMap_restrictMap_boundary k x).symm

/-- Intersection of two cellular subcomplexes. -/
@[expose] def inf (A B : CellularSubcomplex C) : CellularSubcomplex C where
  cells k := by let _ := C.decEqCell k; exact A.cells k ∩ B.cells k
  closed k j hj i hi := by
    let _ := C.decEqCell k
    let _ := C.decEqCell (k + 1)
    rw [Finset.mem_inter] at hj ⊢
    exact ⟨A.closed k j hj.1 i hi, B.closed k j hj.2 i hi⟩

/-- Union of two cellular subcomplexes. -/
@[expose] def sup (A B : CellularSubcomplex C) : CellularSubcomplex C where
  cells k := by let _ := C.decEqCell k; exact A.cells k ∪ B.cells k
  closed k j hj i hi := by
    let _ := C.decEqCell k
    let _ := C.decEqCell (k + 1)
    rw [Finset.mem_union] at hj ⊢
    exact hj.elim (fun h => Or.inl (A.closed k j h i hi))
      (fun h => Or.inr (B.closed k j h i hi))
instance : Min (CellularSubcomplex C) := ⟨inf⟩
instance : Max (CellularSubcomplex C) := ⟨sup⟩

/-- Membership characterization for the intersection of cellular subcomplexes. -/
theorem mem_inf_cells (A B : CellularSubcomplex C) (k : ℕ) (c : C.Cell k) :
    c ∈ (A ⊓ B).cells k ↔ c ∈ A.cells k ∧ c ∈ B.cells k := by
  let _ := C.decEqCell k; exact Finset.mem_inter

/-- Membership characterization for the union of cellular subcomplexes. -/
theorem mem_sup_cells (A B : CellularSubcomplex C) (k : ℕ) (c : C.Cell k) :
    c ∈ (A ⊔ B).cells k ↔ c ∈ A.cells k ∨ c ∈ B.cells k := by
  let _ := C.decEqCell k; exact Finset.mem_union

private lemma inclMap_lmapDomain_sub (A B : CellularSubcomplex C)
    (h : ∀ k c, c ∈ A.cells k → c ∈ B.cells k) (k : ℕ)
    (x : { c : C.Cell k // c ∈ A.cells k } →₀ R) :
    B.inclMap k (Finsupp.lmapDomain R R (fun y : { c : C.Cell k // c ∈ A.cells k } =>
      (⟨y.1, h k y.1 y.2⟩ : { c : C.Cell k // c ∈ B.cells k })) x) = A.inclMap k x := by
  change Finsupp.mapDomain Subtype.val (Finsupp.mapDomain _ x) = Finsupp.mapDomain Subtype.val x
  rw [← Finsupp.mapDomain_comp]; rfl
private noncomputable def inclSub (A B : CellularSubcomplex C)
    (h : ∀ k c, c ∈ A.cells k → c ∈ B.cells k) : CellularChainMap A.toComplex B.toComplex where
  f k := Finsupp.lmapDomain R R (fun x => ⟨x.1, h k x.1 x.2⟩)
  comm k := LinearMap.ext fun x => Finsupp.mapDomain_injective Subtype.val_injective <| by
    let x' : { c : C.Cell (k + 1) // c ∈ A.cells (k + 1) } →₀ R := x
    change B.inclMap k (B.restrictMap k (C.boundary k (B.inclMap (k + 1)
        (Finsupp.lmapDomain R R (fun y => ⟨y.1, h (k + 1) y.1 y.2⟩) x')))) =
      B.inclMap k (Finsupp.lmapDomain R R (fun y => ⟨y.1, h k y.1 y.2⟩)
        (A.restrictMap k (C.boundary k (A.inclMap (k + 1) x'))))
    rw [B.inclMap_restrictMap_boundary k, inclMap_lmapDomain_sub A B h (k + 1) x',
      inclMap_lmapDomain_sub A B h k, A.inclMap_restrictMap_boundary k]

/-- Inclusion of `A ⊓ B` into `A`. -/
noncomputable def inclInfLeft (A B : CellularSubcomplex C) :
    CellularChainMap (A ⊓ B).toComplex A.toComplex :=
  inclSub (A ⊓ B) A fun k c h => ((mem_inf_cells A B k c).mp h).1

/-- Inclusion of `A ⊓ B` into `B`. -/
noncomputable def inclInfRight (A B : CellularSubcomplex C) :
    CellularChainMap (A ⊓ B).toComplex B.toComplex :=
  inclSub (A ⊓ B) B fun k c h => ((mem_inf_cells A B k c).mp h).2
end CellularSubcomplex

/-- An excisive cellular triad `(C; A, B)`: two subcomplexes covering all cells of `C`. -/
structure CellularTriad {R : Type u} [CommRing R] (C : FiniteCellularComplex R) where
  /-- First covering subcomplex. -/
  A : CellularSubcomplex C
  /-- Second covering subcomplex. -/
  B : CellularSubcomplex C
  /-- Covering property in every degree. -/
  cover : ∀ k (c : C.Cell k), c ∈ A.cells k ∨ c ∈ B.cells k

section MayerVietoris
variable {R : Type u} [CommRing R] {C : FiniteCellularComplex R}
private lemma inclInfLeft_comp_incl (A B : CellularSubcomplex C) :
    (CellularSubcomplex.inclInfLeft A B).toHom ≫ A.incl.toHom = (A ⊓ B).incl.toHom := by
  ext k x
  exact CellularSubcomplex.inclMap_lmapDomain_sub (A ⊓ B) A
    (fun k c h => ((CellularSubcomplex.mem_inf_cells A B k c).mp h).1) k x
private lemma inclInfRight_comp_incl (A B : CellularSubcomplex C) :
    (CellularSubcomplex.inclInfRight A B).toHom ≫ B.incl.toHom = (A ⊓ B).incl.toHom := by
  ext k x
  exact CellularSubcomplex.inclMap_lmapDomain_sub (A ⊓ B) B
    (fun k c h => ((CellularSubcomplex.mem_inf_cells A B k c).mp h).2) k x

/-- The Mayer--Vietoris short complex `0 → C_*(A ∩ B) → C_*(A) ⊞ C_*(B) → C_*(C) → 0`. -/
noncomputable def mayerVietorisShortComplex (T : CellularTriad C) :
    ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ) :=
  ShortComplex.mk
    (biprod.lift (CellularSubcomplex.inclInfLeft T.A T.B).toHom
      (-(CellularSubcomplex.inclInfRight T.A T.B).toHom))
    (biprod.desc T.A.incl.toHom T.B.incl.toHom)
    (by
      rw [biprod.lift_desc, Preadditive.neg_comp, inclInfLeft_comp_incl, inclInfRight_comp_incl,
        add_neg_cancel])

/-- The Mayer--Vietoris short complex of an excisive cellular triad is short exact. -/
theorem mayerVietorisShortComplex_shortExact (T : CellularTriad C) :
    (mayerVietorisShortComplex T).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]; intro k
  let ev := HomologicalComplex.eval (ModuleCat.{u} R) (.down ℕ) k
  let e := ev.mapBiprod T.A.toComplex.toChainComplex T.B.toComplex.toChainComplex
  let eProd := (T.A.toComplex.toChainComplex.X k).biprodIsoProd (T.B.toComplex.toChainComplex.X k)
  let hInfL : ∀ j c, c ∈ (T.A ⊓ T.B).cells j → c ∈ T.A.cells j :=
    fun j c h => ((CellularSubcomplex.mem_inf_cells T.A T.B j c).mp h).1
  let hInfR : ∀ j c, c ∈ (T.A ⊓ T.B).cells j → c ∈ T.B.cells j :=
    fun j c h => ((CellularSubcomplex.mem_inf_cells T.A T.B j c).mp h).2
  let f₀ : (T.A ⊓ T.B).toComplex.toChainComplex.X k ⟶
      ModuleCat.of R (↑(T.A.toComplex.toChainComplex.X k) × ↑(T.B.toComplex.toChainComplex.X k)) :=
    ModuleCat.ofHom (((CellularSubcomplex.inclInfLeft T.A T.B).f k).prod
      (-((CellularSubcomplex.inclInfRight T.A T.B).f k)))
  let g₀ : ModuleCat.of R
        (↑(T.A.toComplex.toChainComplex.X k) × ↑(T.B.toComplex.toChainComplex.X k)) ⟶
      C.toChainComplex.X k := ModuleCat.ofHom ((T.A.inclMap k).coprod (T.B.inclMap k))
  let S₀ : ShortComplex (ModuleCat.{u} R) := ShortComplex.mk f₀ g₀ (ModuleCat.hom_ext <|
    LinearMap.ext fun x => by
      let x' : { c : C.Cell k // c ∈ (T.A ⊓ T.B).cells k } →₀ R := x
      change T.A.inclMap k (Finsupp.lmapDomain R R (fun y => ⟨y.1, hInfL k y.1 y.2⟩) x') +
        T.B.inclMap k (-(Finsupp.lmapDomain R R (fun y => ⟨y.1, hInfR k y.1 y.2⟩) x')) = 0
      rw [map_neg, CellularSubcomplex.inclMap_lmapDomain_sub (T.A ⊓ T.B) T.A hInfL,
        CellularSubcomplex.inclMap_lmapDomain_sub (T.A ⊓ T.B) T.B hInfR,
        add_neg_cancel])
  have isoS : ((mayerVietorisShortComplex T).map ev) ≅ S₀ :=
    ShortComplex.isoMk (Iso.refl _) (e ≪≫ eProd) (Iso.refl _)
      (by
        symm
        dsimp only [mayerVietorisShortComplex, ShortComplex.map, ShortComplex.mk,
          Iso.refl_hom, Iso.trans_hom, S₀]
        rw [Category.id_comp, ← Category.assoc]
        have h1 : ev.map (biprod.lift (CellularSubcomplex.inclInfLeft T.A T.B).toHom
            (-(CellularSubcomplex.inclInfRight T.A T.B).toHom)) ≫ e.hom =
            biprod.lift (ev.map (CellularSubcomplex.inclInfLeft T.A T.B).toHom)
              (ev.map (-(CellularSubcomplex.inclInfRight T.A T.B).toHom)) := by
          apply biprod.hom_ext
          · rw [Category.assoc,
              show e.hom ≫ biprod.fst = ev.map biprod.fst from biprod.lift_fst _ _,
              ← Functor.map_comp, biprod.lift_fst, biprod.lift_fst]
          · rw [Category.assoc,
              show e.hom ≫ biprod.snd = ev.map biprod.snd from biprod.lift_snd _ _,
              ← Functor.map_comp, biprod.lift_snd, biprod.lift_snd]
        rw [h1]
        exact lift_biprodIsoProd_hom (ev.map (CellularSubcomplex.inclInfLeft T.A T.B).toHom)
          (ev.map (-(CellularSubcomplex.inclInfRight T.A T.B).toHom)))
      (by
        dsimp only [mayerVietorisShortComplex, ShortComplex.map, ShortComplex.mk,
          Iso.refl_hom, Iso.trans_hom, S₀]
        rw [Category.comp_id, Category.assoc, ← Iso.eq_inv_comp, ← Iso.eq_inv_comp]
        have h2 : e.inv ≫ ev.map (biprod.desc T.A.incl.toHom T.B.incl.toHom) =
            biprod.desc (ev.map T.A.incl.toHom) (ev.map T.B.incl.toHom) := by
          apply biprod.hom_ext'
          · rw [Functor.mapBiprod_inv, biprod.inl_desc_assoc, ← Functor.map_comp,
              biprod.inl_desc, biprod.inl_desc]
          · rw [Functor.mapBiprod_inv, biprod.inr_desc_assoc, ← Functor.map_comp,
              biprod.inr_desc, biprod.inr_desc]
        rw [h2]
        exact (biprodIsoProd_inv_desc (ev.map T.A.incl.toHom) (ev.map T.B.incl.toHom)).symm)
  rw [ShortComplex.shortExact_iff_of_iso isoS]; apply moduleCat_shortExact_mk
  · intro x y hxy
    let x' : { c : C.Cell k // c ∈ (T.A ⊓ T.B).cells k } →₀ R := x
    let y' : { c : C.Cell k // c ∈ (T.A ⊓ T.B).cells k } →₀ R := y
    exact Finsupp.mapDomain_injective
      (f := fun z : { c : C.Cell k // c ∈ (T.A ⊓ T.B).cells k } =>
        (⟨z.1, hInfL k z.1 z.2⟩ : { c : C.Cell k // c ∈ T.A.cells k }))
      (fun _ _ h => Subtype.ext
        (congrArg (Subtype.val : { c : C.Cell k // c ∈ T.A.cells k } → _) h))
      (congrArg Prod.fst hxy : Finsupp.mapDomain _ x' = Finsupp.mapDomain _ y')
  · intro z; let z' : C.Cell k →₀ R := z
    let a := T.A.restrictMap k z'; let b := T.B.restrictMap k (z' - T.A.inclMap k a)
    refine ⟨(a, b), Finsupp.ext fun c => ?_⟩
    change T.A.inclMap k a c + T.B.inclMap k b c = z' c
    by_cases hA : c ∈ T.A.cells k
    · rw [T.A.inclMap_apply_of_mem k a hA]; have ha : a ⟨c, hA⟩ = z' c := rfl
      by_cases hB : c ∈ T.B.cells k
      · rw [T.B.inclMap_apply_of_mem k b hB]
        change a ⟨c, hA⟩ + (z' c - T.A.inclMap k a c) = z' c
        rw [T.A.inclMap_apply_of_mem k a hA, ha, sub_self, add_zero]
      · rw [T.B.inclMap_apply_of_not_mem k b hB, add_zero, ha]
    · have hB : c ∈ T.B.cells k := (T.cover k c).resolve_left hA
      rw [T.A.inclMap_apply_of_not_mem k a hA, zero_add, T.B.inclMap_apply_of_mem k b hB]
      change z' c - T.A.inclMap k a c = z' c; rw [T.A.inclMap_apply_of_not_mem k a hA, sub_zero]
  · intro ⟨a, b⟩ hab
    let a' : { c : C.Cell k // c ∈ T.A.cells k } →₀ R := a
    let b' : { c : C.Cell k // c ∈ T.B.cells k } →₀ R := b
    change T.A.inclMap k a' + T.B.inclMap k b' = 0 at hab
    let w : { c : C.Cell k // c ∈ (T.A ⊓ T.B).cells k } →₀ R :=
      (T.A ⊓ T.B).restrictMap k (T.A.inclMap k a')
    refine ⟨w, Prod.ext ?_ ?_⟩
    · apply Finsupp.mapDomain_injective Subtype.val_injective
      change T.A.inclMap k (Finsupp.lmapDomain R R (fun y => ⟨y.1, hInfL k y.1 y.2⟩) w) =
        T.A.inclMap k a'
      rw [CellularSubcomplex.inclMap_lmapDomain_sub (T.A ⊓ T.B) T.A hInfL]
      ext c; have hc := Finsupp.ext_iff.mp hab c
      simp only [Finsupp.add_apply, Finsupp.zero_apply] at hc
      by_cases hA : c ∈ T.A.cells k
      · by_cases hB : c ∈ T.B.cells k
        · rw [(T.A ⊓ T.B).inclMap_apply_of_mem k w
            ((CellularSubcomplex.mem_inf_cells T.A T.B k c).mpr ⟨hA, hB⟩)]; rfl
        · rw [(T.A ⊓ T.B).inclMap_apply_of_not_mem k w (fun h => hB (hInfR k c h))]
          rw [T.B.inclMap_apply_of_not_mem k b' hB, add_zero] at hc; exact hc.symm
      · rw [(T.A ⊓ T.B).inclMap_apply_of_not_mem k w (fun h => hA (hInfL k c h)),
          T.A.inclMap_apply_of_not_mem k a' hA]
    · apply Finsupp.mapDomain_injective Subtype.val_injective
      change T.B.inclMap k (-(Finsupp.lmapDomain R R (fun y => ⟨y.1, hInfR k y.1 y.2⟩) w)) =
        T.B.inclMap k b'
      rw [map_neg, CellularSubcomplex.inclMap_lmapDomain_sub (T.A ⊓ T.B) T.B hInfR]
      ext c; have hc := Finsupp.ext_iff.mp hab c
      simp only [Finsupp.add_apply, Finsupp.zero_apply] at hc; rw [Finsupp.neg_apply]
      by_cases hA : c ∈ T.A.cells k
      · by_cases hB : c ∈ T.B.cells k
        · rw [(T.A ⊓ T.B).inclMap_apply_of_mem k w
            ((CellularSubcomplex.mem_inf_cells T.A T.B k c).mpr ⟨hA, hB⟩)]
          exact (eq_neg_of_add_eq_zero_right hc).symm
        · rw [(T.A ⊓ T.B).inclMap_apply_of_not_mem k w (fun h => hB (hInfR k c h)),
            T.B.inclMap_apply_of_not_mem k b' hB, neg_zero]
      · rw [(T.A ⊓ T.B).inclMap_apply_of_not_mem k w (fun h => hA (hInfL k c h)), neg_zero]
        rw [T.A.inclMap_apply_of_not_mem k a' hA, zero_add] at hc; exact hc.symm

/-- Degreewise cell-count inclusion--exclusion for an excisive cellular triad. -/
theorem cellCount_triad_additivity (T : CellularTriad C) (k : ℕ) :
    (C.cellCount k : ℤ) =
      (T.A.toComplex.cellCount k : ℤ) + (T.B.toComplex.cellCount k : ℤ) -
        ((T.A ⊓ T.B).toComplex.cellCount k : ℤ) := by
  let _ := C.fintypeCell k; let _ := C.decEqCell k
  have hcard := Finset.card_union_add_card_inter (T.A.cells k) (T.B.cells k)
  rw [show T.A.cells k ∪ T.B.cells k = Finset.univ from
      Finset.ext fun c => by simp [T.cover k c]] at hcard
  have hC : C.cellCount k = (Finset.univ : Finset (C.Cell k)).card :=
    Fintype.card_eq_sum_ones.trans (by simp)
  have hA : T.A.toComplex.cellCount k = (T.A.cells k).card := Fintype.card_coe _
  have hB : T.B.toComplex.cellCount k = (T.B.cells k).card := Fintype.card_coe _
  have hAB : (T.A ⊓ T.B).toComplex.cellCount k = (T.A.cells k ∩ T.B.cells k).card :=
    Fintype.card_coe _
  omega

/-- Euler characteristic additivity for an excisive cellular triad. -/
theorem eulerChar_triad_additivity (T : CellularTriad C) :
    C.eulerChar =
      T.A.toComplex.eulerChar + T.B.toComplex.eulerChar - (T.A ⊓ T.B).toComplex.eulerChar := by
  change ∑ k ∈ Finset.range (C.dim + 1), (-1 : ℤ) ^ k * (C.cellCount k : ℤ) =
    ∑ k ∈ Finset.range (C.dim + 1), (-1 : ℤ) ^ k * (T.A.toComplex.cellCount k : ℤ) +
    ∑ k ∈ Finset.range (C.dim + 1), (-1 : ℤ) ^ k * (T.B.toComplex.cellCount k : ℤ) -
    ∑ k ∈ Finset.range (C.dim + 1), (-1 : ℤ) ^ k * ((T.A ⊓ T.B).toComplex.cellCount k : ℤ)
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [cellCount_triad_additivity T k]; ring

/-- **Cellular Mayer--Vietoris theorem and Euler additivity**: for any excisive cellular triad
`(C; A, B)`, the Mayer--Vietoris short complex is short exact, yielding exactness of the long
exact sequence in every degree together with `χ(C) = χ(A) + χ(B) - χ(A ∩ B)`. -/
theorem mayerVietoris_longExact_and_eulerAdditivity (T : CellularTriad C) :
    ∃ hS : (mayerVietorisShortComplex T).ShortExact,
      (∀ k : ℕ,
        (ShortComplex.mk (hS.δ (k + 1) k rfl)
          (HomologicalComplex.homologyMap (mayerVietorisShortComplex T).f k)
          (hS.δ_comp (k + 1) k rfl)).Exact ∧
        (ShortComplex.mk
          (HomologicalComplex.homologyMap (mayerVietorisShortComplex T).f k)
          (HomologicalComplex.homologyMap (mayerVietorisShortComplex T).g k)
          (by rw [← HomologicalComplex.homologyMap_comp, (mayerVietorisShortComplex T).zero,
                HomologicalComplex.homologyMap_zero])).Exact ∧
        (ShortComplex.mk
          (HomologicalComplex.homologyMap (mayerVietorisShortComplex T).g (k + 1))
          (hS.δ (k + 1) k rfl) (hS.comp_δ (k + 1) k rfl)).Exact) ∧
      C.eulerChar =
        T.A.toComplex.eulerChar + T.B.toComplex.eulerChar - (T.A ⊓ T.B).toComplex.eulerChar :=
  let hS := mayerVietorisShortComplex_shortExact T
  ⟨hS, fun k => ⟨hS.homology_exact₁ (k + 1) k rfl, hS.homology_exact₂ k,
    hS.homology_exact₃ (k + 1) k rfl⟩, eulerChar_triad_additivity T⟩
end MayerVietoris

/-! ### Section 4: Euler--Poincaré identity -/

/-- **Euler--Poincaré theorem for finite cellular complexes**: over any field `𝔽`, the cellular
Euler characteristic equals the alternating sum of the Betti numbers. -/
theorem eulerPoincare_alternatingBetti_eq {𝔽 : Type u} [Field 𝔽]
    (C : FiniteCellularComplex 𝔽) :
    C.eulerChar =
      ∑ k ∈ Finset.range (C.dim + 1),
        (-1 : ℤ) ^ k * (Module.finrank 𝔽 (C.toChainComplex.homology k) : ℤ) := by
  rw [FiniteCellularComplex.eulerChar_def]
  have hrank : ∀ k, (C.cellCount k : ℤ) = (Module.finrank 𝔽 (C.toChainComplex.X k) : ℤ) :=
    fun k => by
      rw [FiniteCellularComplex.cellCount_def]; let _ := C.fintypeCell k
      change (Fintype.card (C.Cell k) : ℤ) = (Module.finrank 𝔽 (C.Cell k →₀ 𝔽) : ℤ)
      rw [Module.finrank_finsupp_self]
  simp_rw [hrank]
  exact ChainComplex.sum_range_finrank_X_eq_sum_range_finrank_homology (K := C.toChainComplex)
    (fun i _ => C.moduleFinite_toChainComplex_X i) (C.toChainComplex_d_eq_zero_of_ge le_rfl)

/-- Evaluating the Poincaré polynomial at `-1` (over `ℤ`) recovers the Euler characteristic. -/
theorem poincarePoly_eval_neg_one {𝔽 : Type u} [Field 𝔽] (C : FiniteCellularComplex 𝔽) :
    (C.poincarePoly.map (Nat.castRingHom ℤ)).eval (-1) = C.eulerChar := by
  rw [eulerPoincare_alternatingBetti_eq, FiniteCellularComplex.poincarePoly_def, Polynomial.map_sum]
  change (Polynomial.evalRingHom (-1 : ℤ)) _ = _; rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => by simp [FiniteCellularComplex.bettiNumber_def, mul_comm]

/-! ### Section 5: Tensor product and algebraic Künneth over fields -/

section TensorKunneth
variable {R : Type u} [CommRing R]

/-- The `n`-cells of `C ⊗ D`: pairs `(x, y)` of a `p`-cell of `C` and an `(n - p)`-cell of `D`. -/
abbrev TensorCell (C D : FiniteCellularComplex R) (n : ℕ) : Type u :=
  Σ p : Fin (n + 1), C.Cell p.1 × D.Cell (n - p.1)
private noncomputable def tensorCellToObj (C D : FiniteCellularComplex R) (n : ℕ) :
    (TensorCell C D n →₀ R) →ₗ[R]
      ((HomologicalComplex.tensorObj C.toChainComplex D.toChainComplex).X n : Type u) :=
  Finsupp.linearCombination R fun c : TensorCell C D n =>
    (HomologicalComplex.ιTensorObj C.toChainComplex D.toChainComplex c.1.1 (n - c.1.1) n
      (by omega)) (Finsupp.single c.2.1 1 ⊗ₜ[R] Finsupp.single c.2.2 1)
private noncomputable def tensorObjToCell (C D : FiniteCellularComplex R) (n : ℕ) :
    (HomologicalComplex.tensorObj C.toChainComplex D.toChainComplex).X n ⟶
      ModuleCat.of R (TensorCell C D n →₀ R) :=
  HomologicalComplex.mapBifunctorDesc fun p q hpq =>
    have hpq' : p + q = n := hpq
    ModuleCat.ofHom <|
      (Finsupp.lmapDomain R R fun xy : C.Cell p × D.Cell q =>
        (⟨⟨p, by omega⟩, (xy.1, cast (congrArg D.Cell (show q = n - p by omega)) xy.2)⟩ :
          TensorCell C D n)).comp (finsuppTensorFinsupp' R (C.Cell p) (D.Cell q)).toLinearMap
private lemma tensorObjToCell_ι (C D : FiniteCellularComplex R) (n p q : ℕ) (hpq : p + q = n)
    (x : C.Cell p) (y : D.Cell q) :
    tensorObjToCell C D n
        ((HomologicalComplex.ιTensorObj C.toChainComplex D.toChainComplex p q n hpq)
          (Finsupp.single x 1 ⊗ₜ[R] Finsupp.single y 1)) =
      Finsupp.single ⟨⟨p, by omega⟩,
        (x, cast (congrArg D.Cell (show q = n - p by omega)) y)⟩ 1 := by
  have h : HomologicalComplex.ιTensorObj C.toChainComplex D.toChainComplex p q n hpq ≫
      tensorObjToCell C D n = ModuleCat.ofHom
      ((Finsupp.lmapDomain R R fun xy : C.Cell p × D.Cell q =>
          (⟨⟨p, by omega⟩, (xy.1, cast (congrArg D.Cell (show q = n - p by omega)) xy.2)⟩ :
            TensorCell C D n)).comp (finsuppTensorFinsupp' R (C.Cell p) (D.Cell q)).toLinearMap) :=
    HomologicalComplex.ι_mapBifunctorDesc _ p q hpq
  change (HomologicalComplex.ιTensorObj C.toChainComplex D.toChainComplex p q n hpq ≫
    tensorObjToCell C D n) (Finsupp.single x 1 ⊗ₜ[R] Finsupp.single y 1) = _; rw [h]
  change Finsupp.lmapDomain R R _ ((finsuppTensorFinsupp' R (C.Cell p) (D.Cell q))
    (Finsupp.single x 1 ⊗ₜ[R] Finsupp.single y 1)) = _
  rw [finsuppTensorFinsupp'_single_tmul_single, mul_one, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]
private noncomputable def tensorCellIso (C D : FiniteCellularComplex R) (n : ℕ) :
    ModuleCat.of R (TensorCell C D n →₀ R) ≅
      (HomologicalComplex.tensorObj C.toChainComplex D.toChainComplex).X n where
  hom := ModuleCat.ofHom (tensorCellToObj C D n)
  inv := tensorObjToCell C D n
  hom_inv_id := ModuleCat.hom_ext <| Finsupp.lhom_ext' fun c => LinearMap.ext_ring <| by
    change tensorObjToCell C D n (tensorCellToObj C D n (Finsupp.single c 1)) = Finsupp.single c 1
    simp only [tensorCellToObj, Finsupp.linearCombination_single, one_smul]
    rw [tensorObjToCell_ι]; rcases c with ⟨⟨p, hp⟩, ⟨x, y⟩⟩; rfl
  inv_hom_id := HomologicalComplex.mapBifunctor.hom_ext fun p q hpq => by
    rw [Category.comp_id]; have hpq' : p + q = n := hpq
    refine ModuleCat.hom_ext <| TensorProduct.ext (Finsupp.lhom_ext' fun x => LinearMap.ext_ring <|
      Finsupp.lhom_ext' fun y => LinearMap.ext_ring ?_)
    change tensorCellToObj C D n (tensorObjToCell C D n
        ((HomologicalComplex.ιTensorObj C.toChainComplex D.toChainComplex p q n hpq')
          (Finsupp.single x 1 ⊗ₜ[R] Finsupp.single y 1))) = _
    rw [tensorObjToCell_ι]; simp only [tensorCellToObj, Finsupp.linearCombination_single, one_smul]
    have hq : n - p = q := by omega
    subst hq; rfl

/-- The tensor product `C ⊗ D` of two finite cellular chain complexes over `R`, with `n`-cells
`Σ p : Fin (n + 1), C.Cell p × D.Cell (n - p)` and the Koszul-signed differential transported
from `HomologicalComplex.tensorObj C.toChainComplex D.toChainComplex`. -/
noncomputable def FiniteCellularComplex.tensor (C D : FiniteCellularComplex R) :
    FiniteCellularComplex R where
  dim := C.dim + D.dim
  Cell := TensorCell C D
  fintypeCell n := by
    let : ∀ p : Fin (n + 1), Fintype (C.Cell p.1 × D.Cell (n - p.1)) := fun p => by
      let _ := C.fintypeCell p.1; let _ := D.fintypeCell (n - p.1); exact inferInstance
    infer_instance
  decEqCell n := by
    let : ∀ p : Fin (n + 1), DecidableEq (C.Cell p.1 × D.Cell (n - p.1)) := fun p => by
      let _ := C.decEqCell p.1; let _ := D.decEqCell (n - p.1); exact inferInstance
    infer_instance
  vanish n hn := ⟨fun ⟨p, x, y⟩ =>
    if hp : C.dim < p.1 then (C.vanish p.1 hp).elim x else (D.vanish (n - p.1) (by omega)).elim y⟩
  boundary n :=
    ((tensorCellIso C D (n + 1)).hom ≫
      (HomologicalComplex.tensorObj C.toChainComplex D.toChainComplex).d (n + 1) n ≫
      (tensorCellIso C D n).inv).hom
  d_comp_d n := congrArg ModuleCat.Hom.hom (by
    change (tensorCellIso C D (n + 2)).hom ≫
      (HomologicalComplex.tensorObj C.toChainComplex D.toChainComplex).d (n + 2) (n + 1) ≫
      (tensorCellIso C D (n + 1)).inv ≫ (tensorCellIso C D (n + 1)).hom ≫
      (HomologicalComplex.tensorObj C.toChainComplex D.toChainComplex).d (n + 1) n ≫
      (tensorCellIso C D n).inv = 0
    rw [Iso.inv_hom_id_assoc, HomologicalComplex.d_comp_d_assoc, zero_comp, comp_zero])

/-- Canonical chain complex isomorphism
`(C.tensor D).toChainComplex ≅ HomologicalComplex.tensorObj C.toChainComplex D.toChainComplex`. -/
noncomputable def tensorToChainComplexIso (C D : FiniteCellularComplex R) :
    (C.tensor D).toChainComplex ≅
      HomologicalComplex.tensorObj C.toChainComplex D.toChainComplex :=
  HomologicalComplex.Hom.isoOfComponents (tensorCellIso C D) fun i j hij => by
    change j + 1 = i at hij; subst hij; rw [FiniteCellularComplex.toChainComplex_d]; symm
    change ((tensorCellIso C D (j + 1)).hom ≫
        (HomologicalComplex.tensorObj C.toChainComplex D.toChainComplex).d (j + 1) j ≫
        (tensorCellIso C D j).inv) ≫ (tensorCellIso C D j).hom = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]; rfl

/-- Degreewise cell-count convolution formula for `C.tensor D`. -/
theorem cellCount_tensor (C D : FiniteCellularComplex R) (n : ℕ) :
    (C.tensor D).cellCount n =
      ∑ p : Fin (n + 1), C.cellCount p.1 * D.cellCount (n - p.1) := by
  rw [FiniteCellularComplex.cellCount_def]
  let : ∀ p : Fin (n + 1), Fintype (C.Cell p.1 × D.Cell (n - p.1)) := fun p => by
    let _ := C.fintypeCell p.1; let _ := D.fintypeCell (n - p.1); exact inferInstance
  have hc : @Fintype.card ((C.tensor D).Cell n) ((C.tensor D).fintypeCell n) =
      ∑ p : Fin (n + 1), Fintype.card (C.Cell p.1 × D.Cell (n - p.1)) := by
    convert Fintype.card_sigma (α := fun p : Fin (n + 1) => C.Cell p.1 × D.Cell (n - p.1)); rfl
  rw [hc]; refine Finset.sum_congr rfl fun p _ => ?_
  rw [FiniteCellularComplex.cellCount_def, FiniteCellularComplex.cellCount_def]
  let _ := C.fintypeCell p.1; let _ := D.fintypeCell (n - p.1)
  convert Fintype.card_prod (C.Cell p.1) (D.Cell (n - p.1))
private noncomputable def cellPoly (C : FiniteCellularComplex R) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (C.dim + 1), Polynomial.monomial k (C.cellCount k : ℤ)
private lemma cellPoly_coeff (C : FiniteCellularComplex R) (k : ℕ) :
    (cellPoly C).coeff k = (C.cellCount k : ℤ) :=
  monomialSum_coeff C.dim (fun j => (C.cellCount j : ℤ))
    (fun _ hk => by rw [C.cellCount_eq_zero_of_gt hk, Nat.cast_zero]) k
private lemma cellPoly_eval_neg_one (C : FiniteCellularComplex R) :
    (cellPoly C).eval (-1) = C.eulerChar := by
  rw [cellPoly, FiniteCellularComplex.eulerChar_def]
  change (Polynomial.evalRingHom (-1 : ℤ)) _ = _; rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]

/-- Multiplicativity of the Euler characteristic under tensor product:
`χ(C ⊗ D) = χ(C) * χ(D)`. -/
theorem eulerChar_tensor (C D : FiniteCellularComplex R) :
    (C.tensor D).eulerChar = C.eulerChar * D.eulerChar := by
  rw [← cellPoly_eval_neg_one, ← cellPoly_eval_neg_one, ← cellPoly_eval_neg_one,
    ← Polynomial.eval_mul]
  congr 1; ext n
  rw [cellPoly_coeff, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun p q =>
      (cellPoly C).coeff p * (cellPoly D).coeff q), cellCount_tensor, Nat.cast_sum,
    Fin.sum_univ_eq_sum_range (fun p => ((C.cellCount p * D.cellCount (n - p) : ℕ) : ℤ))]
  exact Finset.sum_congr rfl fun p _ => by rw [cellPoly_coeff, cellPoly_coeff, Nat.cast_mul]
private noncomputable def directSumIsoGradedTensor (X Y : GradedObject ℕ (ModuleCat.{u} R))
    (n : ℕ) :
    ModuleCat.of R (⨁ p : Fin (n + 1), (X p.1 : Type u) ⊗[R] (Y (n - p.1) : Type u)) ≅
      GradedObject.Monoidal.tensorObj X Y n :=
  let T : ModuleCat.{u} R := GradedObject.Monoidal.tensorObj X Y n
  let toSum : T ⟶
      ModuleCat.of R (⨁ p : Fin (n + 1), (X p.1 : Type u) ⊗[R] (Y (n - p.1) : Type u)) :=
    GradedObject.Monoidal.tensorObjDesc fun p q hpq => ModuleCat.ofHom <|
      (DirectSum.lof R (Fin (n + 1))
        (fun p : Fin (n + 1) => (X p.1 : Type u) ⊗[R] (Y (n - p.1) : Type u)) ⟨p, by omega⟩).comp
        (LinearMap.lTensor (X p : Type u)
          (eqToHom (congrArg Y (show q = n - p by omega) : Y q = Y (n - p))).hom)
  let fromSum :
      ModuleCat.of R (⨁ p : Fin (n + 1), (X p.1 : Type u) ⊗[R] (Y (n - p.1) : Type u)) ⟶ T :=
    ModuleCat.ofHom <| DirectSum.toModule R (Fin (n + 1)) (T : Type u) fun p =>
      (GradedObject.Monoidal.ιTensorObj X Y p.1 (n - p.1) n (by omega)).hom
  { hom := fromSum, inv := toSum
    hom_inv_id := ModuleCat.hom_ext <| DirectSum.linearMap_ext R fun p =>
      TensorProduct.ext (LinearMap.ext fun x => LinearMap.ext fun y => by
        have h : GradedObject.Monoidal.ιTensorObj X Y p.1 (n - p.1) n (by omega) ≫ toSum = _ :=
          GradedObject.Monoidal.ι_tensorObjDesc _ p.1 (n - p.1) (by omega)
        simp only [LinearMap.compr₂ₛₗ_apply, LinearMap.comp_apply, ModuleCat.hom_comp,
          ModuleCat.hom_id, LinearMap.id_apply]
        change toSum (fromSum (DirectSum.lof R (Fin (n + 1)) _ p (x ⊗ₜ[R] y))) = _
        rw [show fromSum (DirectSum.lof R (Fin (n + 1)) _ p (x ⊗ₜ[R] y)) =
            (GradedObject.Monoidal.ιTensorObj X Y p.1 (n - p.1) n (by omega)) (x ⊗ₜ[R] y) from
          DirectSum.toModule_lof (R := R) (N := (T : Type u)) p _]
        change (GradedObject.Monoidal.ιTensorObj X Y p.1 (n - p.1) n (by omega) ≫ toSum)
          (x ⊗ₜ[R] y) = _; rw [h]; simp)
    inv_hom_id := GradedObject.Monoidal.tensorObj_ext _ _ fun p q hpq => by
      have h : GradedObject.Monoidal.ιTensorObj X Y p q n hpq ≫ toSum = _ :=
        GradedObject.Monoidal.ι_tensorObjDesc _ p q hpq
      rw [Category.comp_id, ← Category.assoc, h]; have hq : n - p = q := by omega
      subst hq
      refine ModuleCat.hom_ext <| TensorProduct.ext
        (LinearMap.ext fun x => LinearMap.ext fun y => ?_)
      let idx : Fin (n + 1) := ⟨p, by omega⟩
      change fromSum (DirectSum.lof R (Fin (n + 1)) _ idx (x ⊗ₜ[R] y)) = _
      exact DirectSum.toModule_lof (R := R) (N := (T : Type u)) idx _ }

/-- **Algebraic Künneth isomorphism over a field**: for finite cellular complexes `C` and `D` over
a field `𝔽`, there is an explicit `𝔽`-linear isomorphism
`⨁_{p + q = n} H_p(C) ⊗_𝔽 H_q(D) ≃ₗ[𝔽] H_n(C ⊗ D)`. -/
noncomputable def algebraicKunnethFieldIso {𝔽 : Type u} [Field 𝔽]
    (C D : FiniteCellularComplex 𝔽) (n : ℕ) :
    (⨁ p : Fin (n + 1),
      (C.toChainComplex.homology p.1 : Type u) ⊗[𝔽]
        (D.toChainComplex.homology (n - p.1) : Type u)) ≃ₗ[𝔽]
      (C.tensor D).toChainComplex.homology n :=
  have : ∀ i, IsSemisimpleModule 𝔽 (C.toChainComplex.X i) := fun _ => inferInstance
  have : ∀ i, IsSemisimpleModule 𝔽 (D.toChainComplex.X i) := fun _ => inferInstance
  have : IsIso (HomologicalComplex.homologyKunneth C.toChainComplex D.toChainComplex n) :=
    HomologicalComplex.isIso_homologyKunneth_of_isSplitMono_of_isSplitEpi
      C.toChainComplex D.toChainComplex n
  ((directSumIsoGradedTensor (fun p => C.toChainComplex.homology p)
      (fun q => D.toChainComplex.homology q) n) ≪≫
    asIso (HomologicalComplex.homologyKunneth C.toChainComplex D.toChainComplex n) ≪≫
    HomologicalComplex.homologyMapIso (tensorToChainComplexIso C D).symm n).toLinearEquiv

/-- **Algebraic Künneth theorem over a field**: for finite cellular complexes `C` and `D` over a
field `𝔽`, the Künneth direct sum `⨁_{p + q = n} H_p(C) ⊗_𝔽 H_q(D)` is `𝔽`-linearly isomorphic to
`H_n(C ⊗ D)`. -/
theorem algebraicKunneth_field_iso {𝔽 : Type u} [Field 𝔽]
    (C D : FiniteCellularComplex 𝔽) (n : ℕ) :
    Nonempty
      ((⨁ p : Fin (n + 1),
        (C.toChainComplex.homology p.1 : Type u) ⊗[𝔽]
          (D.toChainComplex.homology (n - p.1) : Type u)) ≃ₗ[𝔽]
        (C.tensor D).toChainComplex.homology n) :=
  ⟨algebraicKunnethFieldIso C D n⟩

private lemma moduleFinite_homology {𝔽 : Type u} [Field 𝔽]
    (C : FiniteCellularComplex 𝔽) (k : ℕ) : Module.Finite 𝔽 (C.toChainComplex.homology k) :=
  have : Module.Finite 𝔽 (C.toChainComplex.X k) := C.moduleFinite_toChainComplex_X k
  have : Module.Finite 𝔽 (C.toChainComplex.cycles k) :=
    Module.Finite.of_injective (C.toChainComplex.iCycles k).hom
      ((ModuleCat.mono_iff_injective _).mp inferInstance)
  Module.Finite.of_surjective (C.toChainComplex.homologyπ k).hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)

/-- Convolution formula for Betti numbers of a tensor product over a field. -/
theorem bettiNumber_tensor {𝔽 : Type u} [Field 𝔽] (C D : FiniteCellularComplex 𝔽) (n : ℕ) :
    (C.tensor D).bettiNumber n =
      ∑ p : Fin (n + 1), C.bettiNumber p.1 * D.bettiNumber (n - p.1) := by
  have : ∀ p : Fin (n + 1), Module.Finite 𝔽 (C.toChainComplex.homology p.1) :=
    fun p => moduleFinite_homology C p.1
  have : ∀ p : Fin (n + 1), Module.Finite 𝔽 (D.toChainComplex.homology (n - p.1)) :=
    fun p => moduleFinite_homology D (n - p.1)
  rw [FiniteCellularComplex.bettiNumber_def, ← (algebraicKunnethFieldIso C D n).finrank_eq,
    Module.finrank_directSum]
  exact Finset.sum_congr rfl fun p _ => by
    rw [Module.finrank_tensorProduct, FiniteCellularComplex.bettiNumber_def,
      FiniteCellularComplex.bettiNumber_def]

/-- Multiplicativity of Poincaré polynomials under tensor product:
`P_{C ⊗ D}(t) = P_C(t) * P_D(t)`. -/
theorem poincarePoly_tensor {𝔽 : Type u} [Field 𝔽] (C D : FiniteCellularComplex 𝔽) :
    (C.tensor D).poincarePoly = C.poincarePoly * D.poincarePoly := by
  ext n
  rw [FiniteCellularComplex.poincarePoly_coeff, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun p q =>
      C.poincarePoly.coeff p * D.poincarePoly.coeff q), bettiNumber_tensor,
    Fin.sum_univ_eq_sum_range (fun p => C.bettiNumber p * D.bettiNumber (n - p))]
  exact Finset.sum_congr rfl fun p _ => by
    rw [FiniteCellularComplex.poincarePoly_coeff, FiniteCellularComplex.poincarePoly_coeff]
end TensorKunneth

/-! ### Section 6: Split Universal Coefficient Theorem over PIDs -/

section UniversalCoefficient

/-- Scoped projective instance on the degreewise chain modules of a finite cellular complex. -/
scoped instance instProjectiveToChainComplexX {R : Type u} [CommRing R]
    (C : FiniteCellularComplex R) (q : ℕ) : Projective (C.toChainComplex.X q) :=
  C.projective_toChainComplex_X q

/-- **Split Universal Coefficient Theorem over a PID**: for any finite cellular complex `C` over
a principal ideal domain `R` and any `R`-module `M`, the universal coefficient short complex
`0 → H_{n+1}(C) ⊗_R M → H_{n+1}(C ⊗_R M) → Tor_1^R(M, H_n(C)) → 0`
is short exact and splits. -/
theorem universalCoefficient_pid_splitExact
    {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (C : FiniteCellularComplex R) (M : ModuleCat.{u} R) (n : ℕ) :
    (HomologicalComplex.chainUniversalCoefficientShortComplex C.toChainComplex M n).ShortExact ∧
      Nonempty (HomologicalComplex.chainUniversalCoefficientShortComplex
        C.toChainComplex M n).Splitting :=
  ⟨HomologicalComplex.chainUniversalCoefficientShortComplex_shortExact_of_hereditary
      C.toChainComplex M n,
    ⟨HomologicalComplex.chainUniversalCoefficientSplittingOfHereditary C.toChainComplex M n⟩⟩

/-- The non-canonical biproduct splitting
`H_{n+1}(C ⊗_R M) ≅ (H_{n+1}(C) ⊗_R M) ⊞ Tor_1^R(M, H_n(C))`
for a finite cellular complex `C` over a PID. -/
noncomputable def universalCoefficientPidBiprodIso
    {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (C : FiniteCellularComplex R) (M : ModuleCat.{u} R) (n : ℕ) :
    (((MonoidalCategory.tensorRight M).mapHomologicalComplex (.down ℕ)).obj
      C.toChainComplex).homology (n + 1) ≅
      (MonoidalCategoryStruct.tensorObj (C.toChainComplex.homology (n + 1)) M) ⊞
        ((Tor (ModuleCat.{u} R) 1).obj M).obj (C.toChainComplex.homology n) :=
  (HomologicalComplex.chainUniversalCoefficientSplittingOfHereditary
    C.toChainComplex M n).isoBinaryBiproduct

/-- Degree-`0` universal coefficient isomorphism `H_0(C) ⊗_R M ≅ H_0(C ⊗_R M)` over any
commutative ring `R`. -/
noncomputable def universalCoefficientZeroIso
    {R : Type u} [CommRing R] (C : FiniteCellularComplex R) (M : ModuleCat.{u} R) :
    MonoidalCategoryStruct.tensorObj (C.toChainComplex.homology 0) M ≅
      (((MonoidalCategory.tensorRight M).mapHomologicalComplex (.down ℕ)).obj
        C.toChainComplex).homology 0 :=
  HomologicalComplex.chainUniversalCoefficientZeroIso C.toChainComplex M
end UniversalCoefficient

/-! ### Section 7: Canonical cellular models and non-vacuity witnesses -/

section Models
variable (R : Type u) [CommRing R]
private lemma card_ite_punit (P : Prop) [Decidable P]
    [Fintype (if P then PUnit.{u + 1} else PEmpty.{u + 1})] :
    Fintype.card (if P then PUnit.{u + 1} else PEmpty.{u + 1}) = if P then 1 else 0 := by
  by_cases h : P
  · simp only [h, ↓reduceIte]; exact Fintype.card_punit
  · simp only [h, ↓reduceIte]
    have : IsEmpty (if P then PUnit.{u + 1} else PEmpty.{u + 1}) := by
      rw [ite_eq_right_iff.mpr fun hc => absurd hc h]; infer_instance
    exact Fintype.card_eq_zero
private lemma sum_neg_one_pow (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k = if Even n then 1 else 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · simp [pow_add, ← two_mul, pow_mul]
    · have h1 : ¬ Even (2 * r + 1) := by intro ⟨s, hs⟩; omega
      have h2 : Even (2 * r + 1 + 1) := ⟨r + 1, by omega⟩
      simp [h1, h2, pow_add, pow_mul]
private lemma sum_even_ite (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n + 1), (if Even k then (1 : ℤ) else 0) = (n : ℤ) + 1 := by
  induction n with
  | zero =>
    rw [mul_zero, zero_add, Finset.sum_range_one, Nat.cast_zero, zero_add]
    exact ite_eq_left_iff.mpr fun h => absurd (⟨0, rfl⟩ : Even (0 : ℕ)) h
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h1 : ¬ Even (2 * m + 1) := by intro ⟨r, hr⟩; omega
    have h2 : Even (2 * m + 2) := ⟨m + 1, by omega⟩
    simp [h1, h2]
private lemma bettiNumber_of_boundary_eq_zero {𝔽 : Type u} [Field 𝔽]
    (C : FiniteCellularComplex 𝔽) (hzero : ∀ k, C.boundary k = 0) (k : ℕ) :
    C.bettiNumber k = C.cellCount k := by
  have hd : ∀ i j, C.toChainComplex.d i j = 0 := fun i j => by
    by_cases h : j + 1 = i
    · subst h; rw [C.toChainComplex_d, hzero j]; rfl
    · exact C.toChainComplex.shape i j h
  have e₁ := C.toChainComplex.iCyclesIso k ((ComplexShape.down ℕ).next k) rfl (hd _ _)
  have e₂ := C.toChainComplex.isoHomologyπ ((ComplexShape.down ℕ).prev k) k rfl (hd _ _)
  rw [FiniteCellularComplex.bettiNumber_def, (e₂.symm ≪≫ e₁).toLinearEquiv.finrank_eq,
    FiniteCellularComplex.cellCount_def]
  let _ := C.fintypeCell k; exact Module.finrank_finsupp_self 𝔽

/-- The cellular chain complex of a single point (`0`-cell in degree `0`). -/
noncomputable def pointComplex : FiniteCellularComplex R where
  dim := 0
  Cell | 0 => PUnit | _ + 1 => PEmpty
  fintypeCell | 0 => inferInstance | _ + 1 => inferInstance
  decEqCell | 0 => inferInstance | _ + 1 => inferInstance
  vanish | 0, hk => absurd hk (Nat.not_lt_zero 0) | _ + 1, _ => inferInstance
  boundary _ := 0
  d_comp_d _ := LinearMap.comp_zero _
theorem eulerChar_pointComplex : (pointComplex R).eulerChar = 1 := by
  change ∑ k ∈ Finset.range 1, (-1 : ℤ) ^ k * ((pointComplex R).cellCount k : ℤ) = 1
  rw [Finset.sum_range_one]; simp [pointComplex, FiniteCellularComplex.cellCount_def]
theorem poincarePoly_pointComplex {𝔽 : Type u} [Field 𝔽] : (pointComplex 𝔽).poincarePoly = 1 := by
  ext k
  rw [FiniteCellularComplex.poincarePoly_coeff,
    bettiNumber_of_boundary_eq_zero _ (fun _ => rfl), Polynomial.coeff_one]
  cases k with
  | zero => simp [pointComplex, FiniteCellularComplex.cellCount_def]
  | succ _ => simp [pointComplex]

/-- Minimal cellular chain complex of the `n`-sphere `S^n`. -/
noncomputable def sphereComplex (n : ℕ) : FiniteCellularComplex R where
  dim := n
  Cell k :=
    if n = 0 then (if k = 0 then ULift Bool else PEmpty)
    else (if k = 0 ∨ k = n then PUnit else PEmpty)
  fintypeCell k := by split_ifs <;> infer_instance
  decEqCell k := by split_ifs <;> infer_instance
  vanish k hk := by
    by_cases hn : n = 0
    · rw [ite_eq_left_iff.mpr (fun h => absurd hn h), ite_eq_right_iff.mpr (fun _ => by omega)]
      infer_instance
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hn), ite_eq_right_iff.mpr (fun _ => by omega)]
      infer_instance
  boundary _ := 0
  d_comp_d _ := LinearMap.comp_zero _
theorem cellCount_sphereComplex (n k : ℕ) :
    (sphereComplex R n).cellCount k =
      if n = 0 then (if k = 0 then 2 else 0) else (if k = 0 ∨ k = n then 1 else 0) := by
  rw [FiniteCellularComplex.cellCount_def]
  by_cases hn : n = 0
  · subst hn; by_cases hk : k = 0
    · subst hk; have h : (sphereComplex R 0).Cell 0 = ULift Bool := by simp [sphereComplex]
      let _ := (sphereComplex R 0).fintypeCell 0
      simpa using (Fintype.card_congr (Equiv.cast h)).trans (by simp)
    · have : IsEmpty ((sphereComplex R 0).Cell k) :=
        (sphereComplex R 0).vanish k (show (0 : ℕ) < k by omega)
      let _ := (sphereComplex R 0).fintypeCell k; simp [hk]
  · simp only [hn, ↓reduceIte]
    have h : (sphereComplex R n).Cell k = if k = 0 ∨ k = n then PUnit else PEmpty := by
      simp [sphereComplex, hn]
    let _ := (sphereComplex R n).fintypeCell k
    let _ : Fintype (if k = 0 ∨ k = n then PUnit.{u + 1} else PEmpty.{u + 1}) := by
      split_ifs <;> infer_instance
    exact (Fintype.card_congr (Equiv.cast h)).trans (card_ite_punit _)
theorem eulerChar_sphereComplex (n : ℕ) : (sphereComplex R n).eulerChar = 1 + (-1 : ℤ) ^ n := by
  change ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * ((sphereComplex R n).cellCount k : ℤ) = _
  cases n with
  | zero => rw [Finset.sum_range_one, cellCount_sphereComplex]; norm_num
  | succ m =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have hmid : ∑ k ∈ Finset.range m,
        (-1 : ℤ) ^ (k + 1) * ((sphereComplex R (m + 1)).cellCount (k + 1) : ℤ) = 0 :=
      Finset.sum_eq_zero fun k hk => by
        rw [cellCount_sphereComplex]; simp [Nat.ne_of_lt (Finset.mem_range.mp hk)]
    rw [hmid, zero_add, cellCount_sphereComplex, cellCount_sphereComplex]; simp
theorem poincarePoly_sphereComplex {𝔽 : Type u} [Field 𝔽] (n : ℕ) :
    (sphereComplex 𝔽 n).poincarePoly = 1 + Polynomial.X ^ n := by
  ext k
  rw [FiniteCellularComplex.poincarePoly_coeff,
    bettiNumber_of_boundary_eq_zero _ (fun _ => rfl), cellCount_sphereComplex,
    Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow]
  by_cases hn : n = 0
  · subst hn; by_cases hk : k = 0 <;> simp [hk]
  · by_cases hk0 : k = 0
    · subst hk0; simp [hn, Ne.symm hn]
    · by_cases hkn : k = n <;> simp [hn, hk0, hkn]

/-- Minimal cellular chain complex of real projective space `ℝP^n`. -/
noncomputable def realProjComplex (n : ℕ) : FiniteCellularComplex R where
  dim := n
  Cell k := if k ≤ n then PUnit else PEmpty
  fintypeCell k := by split_ifs <;> infer_instance
  decEqCell k := by split_ifs <;> infer_instance
  vanish k hk := by rw [ite_eq_right_iff.mpr (fun _ => by omega)]; infer_instance
  boundary k :=
    if hk : k + 1 ≤ n then
      (1 + (-1 : R) ^ (k + 1)) • Finsupp.lmapDomain R R
        (fun _ : (if k + 1 ≤ n then PUnit else PEmpty) =>
          (cast (by simp [show k ≤ n by omega]) PUnit.unit : if k ≤ n then PUnit else PEmpty))
    else 0
  d_comp_d k := LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    by_cases h2 : k + 2 ≤ n
    · have h1 : k + 1 ≤ n := by omega
      simp only [h1, h2, ↓reduceDIte, LinearMap.smul_apply, map_smul, smul_smul]
      rw [show (1 + (-1 : R) ^ (k + 1 + 1)) * (1 + (-1 : R) ^ (k + 1)) = 0 by
        rw [pow_succ]; ring_nf; simp, zero_smul]
    · simp [h2]
theorem eulerChar_realProjComplex (n : ℕ) :
    (realProjComplex R n).eulerChar = if Even n then 1 else 0 := by
  change ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * ((realProjComplex R n).cellCount k : ℤ) = _
  have hcell : ∀ k ∈ Finset.range (n + 1), ((realProjComplex R n).cellCount k : ℤ) = 1 :=
    fun k hk => by
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [FiniteCellularComplex.cellCount_def]; let _ := (realProjComplex R n).fintypeCell k
      have h : (realProjComplex R n).Cell k = PUnit := by simp [realProjComplex, hkn]
      exact_mod_cast (Fintype.card_congr (Equiv.cast h)).trans Fintype.card_punit
  rw [Finset.sum_congr rfl fun k hk => by rw [hcell k hk, mul_one]]; exact sum_neg_one_pow n

/-- Minimal cellular chain complex of complex projective space `ℂP^n`. -/
noncomputable def complexProjComplex (n : ℕ) : FiniteCellularComplex R where
  dim := 2 * n
  Cell k := if k ≤ 2 * n ∧ Even k then PUnit else PEmpty
  fintypeCell k := by split_ifs <;> infer_instance
  decEqCell k := by split_ifs <;> infer_instance
  vanish k hk := by rw [ite_eq_right_iff.mpr (fun _ => by omega)]; infer_instance
  boundary _ := 0
  d_comp_d _ := LinearMap.comp_zero _
theorem bettiNumber_complexProjComplex {𝔽 : Type u} [Field 𝔽] (n k : ℕ) :
    (complexProjComplex 𝔽 n).bettiNumber k = if k ≤ 2 * n ∧ Even k then 1 else 0 := by
  rw [bettiNumber_of_boundary_eq_zero _ (fun _ => rfl), FiniteCellularComplex.cellCount_def]
  let _ := (complexProjComplex 𝔽 n).fintypeCell k
  let _ : Fintype (if k ≤ 2 * n ∧ Even k then PUnit.{u + 1} else PEmpty.{u + 1}) := by
    split_ifs <;> infer_instance
  exact (Fintype.card_congr (Equiv.cast rfl)).trans (card_ite_punit _)
theorem eulerChar_complexProjComplex (n : ℕ) :
    (complexProjComplex R n).eulerChar = (n : ℤ) + 1 := by
  change ∑ k ∈ Finset.range (2 * n + 1),
    (-1 : ℤ) ^ k * ((complexProjComplex R n).cellCount k : ℤ) = _
  have hcell : ∀ k ∈ Finset.range (2 * n + 1),
      (-1 : ℤ) ^ k * ((complexProjComplex R n).cellCount k : ℤ) = if Even k then 1 else 0 :=
    fun k hk => by
      have hkn : k ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [FiniteCellularComplex.cellCount_def]; let _ := (complexProjComplex R n).fintypeCell k
      let _ : Fintype (if k ≤ 2 * n ∧ Even k then PUnit.{u + 1} else PEmpty.{u + 1}) := by
        split_ifs <;> infer_instance
      have hc : @Fintype.card ((complexProjComplex R n).Cell k)
          ((complexProjComplex R n).fintypeCell k) = if k ≤ 2 * n ∧ Even k then 1 else 0 :=
        (Fintype.card_congr (Equiv.cast rfl)).trans (card_ite_punit _)
      rw [hc]
      rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have hev : Even (r + r) := ⟨r, rfl⟩
        rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hkn, hev⟩ h),
          ite_eq_left_iff.mpr (fun h => absurd hev h), Nat.cast_one, mul_one, ← two_mul, pow_mul]
        norm_num
      · have hne : ¬ Even (2 * r + 1) := by intro ⟨s, hs⟩; omega
        simp [hne]
  rw [Finset.sum_congr rfl hcell]; exact sum_even_ite n

/-- Cellular chain complex of the `n`-torus `𝕋^n = (S^1)^{⊗ n}` via iterated tensor products. -/
noncomputable def torusComplex : ℕ → FiniteCellularComplex R
  | 0 => pointComplex R
  | n + 1 => (torusComplex n).tensor (sphereComplex R 1)
theorem eulerChar_torusComplex (n : ℕ) :
    (torusComplex R n).eulerChar = if n = 0 then 1 else 0 := by
  cases n with
  | zero => exact eulerChar_pointComplex R
  | succ _ => simp [torusComplex, eulerChar_tensor, eulerChar_sphereComplex]
theorem poincarePoly_torusComplex {𝔽 : Type u} [Field 𝔽] (n : ℕ) :
    (torusComplex 𝔽 n).poincarePoly = (1 + Polynomial.X) ^ n := by
  induction n with
  | zero => simpa [torusComplex] using poincarePoly_pointComplex (𝔽 := 𝔽)
  | succ _ ih =>
    simp [torusComplex, poincarePoly_tensor, ih, poincarePoly_sphereComplex, pow_succ]
private noncomputable def circleD0 : (ULift Bool →₀ R) →ₗ[R] (ULift Bool →₀ R) :=
  Finsupp.linearCombination R fun _ : ULift Bool =>
    Finsupp.single (ULift.up true) (1 : R) - Finsupp.single (ULift.up false) (1 : R)
private noncomputable def circleF0 : (ULift Bool →₀ R) →ₗ[R] (ULift Bool →₀ R) :=
  Finsupp.linearCombination R fun _ : ULift Bool => Finsupp.single (ULift.up false) (1 : R)
private noncomputable def circleF1 : (ULift Bool →₀ R) →ₗ[R] (ULift Bool →₀ R) :=
  Finsupp.linearCombination R fun e : ULift Bool =>
    if e.down then 0 else Finsupp.single (ULift.up false) (1 : R) - Finsupp.single (ULift.up true) 1
private noncomputable def circleS0 : (ULift Bool →₀ R) →ₗ[R] (ULift Bool →₀ R) :=
  Finsupp.linearCombination R fun v : ULift Bool =>
    if v.down then Finsupp.single (ULift.up true) (1 : R) else 0

/-- Subdivided circle `S^1` with two `0`-cells and two `1`-cells (`ULift Bool`), both running
from `false` to `true`: non-trivial witness for Mayer--Vietoris triads and chain homotopies. -/
noncomputable def circleSubdividedComplex : FiniteCellularComplex R where
  dim := 1
  Cell | 0 => ULift Bool | 1 => ULift Bool | _ + 2 => PEmpty
  fintypeCell | 0 => inferInstance | 1 => inferInstance | _ + 2 => inferInstance
  decEqCell | 0 => inferInstance | 1 => inferInstance | _ + 2 => inferInstance
  vanish | 0, hk => absurd hk (by omega) | 1, hk => absurd hk (by omega) | _ + 2, _ => inferInstance
  boundary | 0 => circleD0 R | _ + 1 => 0
  d_comp_d | 0 => LinearMap.comp_zero _ | _ + 1 => LinearMap.comp_zero _
private noncomputable def circleHalfSubcomplex (b₀ : Bool) :
    CellularSubcomplex (circleSubdividedComplex R) where
  cells
    | 0 => @Finset.univ (ULift Bool) inferInstance
    | 1 => {ULift.up b₀}
    | _ + 2 => ∅
  closed
    | 0, _, _, _, _ => @Finset.mem_univ (ULift Bool) inferInstance _
    | k + 1, j, _, _, _ => by cases k <;> exact PEmpty.elim j

/-- Upper semicircle subcomplex of `circleSubdividedComplex`. -/
noncomputable def circleUpperSubcomplex : CellularSubcomplex (circleSubdividedComplex R) :=
  circleHalfSubcomplex R true
/-- Lower semicircle subcomplex of `circleSubdividedComplex`. -/
noncomputable def circleLowerSubcomplex : CellularSubcomplex (circleSubdividedComplex R) :=
  circleHalfSubcomplex R false

/-- Non-trivial excisive cellular triad decomposing the subdivided circle into upper and lower
semicircles intersecting in `S^0`. -/
noncomputable def circleTriad : CellularTriad (circleSubdividedComplex R) where
  A := circleUpperSubcomplex R
  B := circleLowerSubcomplex R
  cover
    | 0, _ => Or.inl (@Finset.mem_univ (ULift Bool) inferInstance _)
    | 1, ⟨false⟩ => Or.inr (Finset.mem_singleton_self _)
    | 1, ⟨true⟩ => Or.inl (Finset.mem_singleton_self _)
    | _ + 2, c => PEmpty.elim c
private lemma eulerChar_circleHalfSubcomplex (b₀ : Bool) :
    (circleHalfSubcomplex R b₀).toComplex.eulerChar = 1 := by
  change ∑ k ∈ Finset.range 2,
    (-1 : ℤ) ^ k * ((circleHalfSubcomplex R b₀).toComplex.cellCount k : ℤ) = 1
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : (circleHalfSubcomplex R b₀).toComplex.cellCount 0 = 2 := by
    refine (Fintype.card_coe _).trans ?_
    change (@Finset.univ (ULift.{u} Bool) inferInstance).card = 2
    rw [Finset.card_univ, Fintype.card_ulift, Fintype.card_bool]
  have h1 : (circleHalfSubcomplex R b₀).toComplex.cellCount 1 = 1 :=
    (Fintype.card_coe _).trans (Finset.card_singleton _)
  rw [h0, h1]
  norm_num

/-- Non-vacuity witness for Mayer--Vietoris additivity on `S^1 = A ∪ B` (`0 = 1 + 1 - 2`). -/
private theorem circleTriad_eulerChar_witness :
    (circleSubdividedComplex R).eulerChar = 0 ∧
      (circleTriad R).A.toComplex.eulerChar = 1 ∧
      (circleTriad R).B.toComplex.eulerChar = 1 ∧
      ((circleTriad R).A ⊓ (circleTriad R).B).toComplex.eulerChar = 2 := by
  have hC : (circleSubdividedComplex R).eulerChar = 0 := by
    change ∑ k ∈ Finset.range 2, (-1 : ℤ) ^ k * ((circleSubdividedComplex R).cellCount k : ℤ) = 0
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [circleSubdividedComplex, FiniteCellularComplex.cellCount_def]
  have hA : (circleTriad R).A.toComplex.eulerChar = 1 := eulerChar_circleHalfSubcomplex R true
  have hB : (circleTriad R).B.toComplex.eulerChar = 1 := eulerChar_circleHalfSubcomplex R false
  have hadd := eulerChar_triad_additivity (circleTriad R)
  exact ⟨hC, hA, hB, by omega⟩

/-- Non-trivial cellular chain endomorphism of `circleSubdividedComplex` contracting the upper
edge to the vertex `false`, chain-homotopic to the identity. -/
noncomputable def circleEdgeCollapseMap :
    CellularChainMap (circleSubdividedComplex R) (circleSubdividedComplex R) where
  f | 0 => circleF0 R | 1 => circleF1 R | _ + 2 => 0
  comm
    | 0 => show (circleD0 R).comp (circleF1 R) = (circleF0 R).comp (circleD0 R) from
        Finsupp.lhom_ext' fun ⟨b⟩ => LinearMap.ext_ring <| by
          change circleD0 R (circleF1 R (Finsupp.single ⟨b⟩ 1)) =
            circleF0 R (circleD0 R (Finsupp.single ⟨b⟩ 1))
          cases b <;> simp [circleD0, circleF0, circleF1]
    | _ + 1 => Finsupp.lhom_ext' fun x => PEmpty.elim (x : PEmpty)

/-- Explicit cellular chain homotopy `id ≃ circleEdgeCollapseMap` on `circleSubdividedComplex`,
witnessing `homologyMap` invariance under non-trivial homotopy. -/
noncomputable def circleEdgeCollapseHomotopy :
    CellularHomotopy (CellularChainMap.id (circleSubdividedComplex R))
      (circleEdgeCollapseMap R) where
  s | 0 => circleS0 R | _ + 1 => 0
  comm_zero := by
    rw [CellularChainMap.id_f]
    exact show (LinearMap.id : (ULift Bool →₀ R) →ₗ[R] (ULift Bool →₀ R)) - circleF0 R =
        (circleD0 R).comp (circleS0 R) from
      Finsupp.lhom_ext' fun ⟨b⟩ => LinearMap.ext_ring <| by
        change Finsupp.single ⟨b⟩ 1 - circleF0 R (Finsupp.single ⟨b⟩ 1) =
          circleD0 R (circleS0 R (Finsupp.single ⟨b⟩ 1))
        cases b <;> simp [circleD0, circleF0, circleS0]
  comm_succ
    | 0 => by
        rw [CellularChainMap.id_f]
        exact show (LinearMap.id : (ULift Bool →₀ R) →ₗ[R] (ULift Bool →₀ R)) - circleF1 R =
            (0 : (PEmpty.{u + 1} →₀ R) →ₗ[R] (ULift Bool →₀ R)).comp
              (0 : (ULift Bool →₀ R) →ₗ[R] (PEmpty.{u + 1} →₀ R)) +
              (circleS0 R).comp (circleD0 R) from
          Finsupp.lhom_ext' fun ⟨b⟩ => LinearMap.ext_ring <| by
            change Finsupp.single ⟨b⟩ 1 - circleF1 R (Finsupp.single ⟨b⟩ 1) =
              0 + circleS0 R (circleD0 R (Finsupp.single ⟨b⟩ 1))
            cases b <;> simp [circleD0, circleF1, circleS0]
    | _ + 1 => Finsupp.lhom_ext' fun x => PEmpty.elim (x : PEmpty)
end Models
end PaperLib.AlgebraicTopology.CellularHomology
