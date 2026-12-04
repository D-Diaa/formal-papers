module

public import PaperLib.RingTheory.Coherent.Descent
public import TauCeti.RingTheory.FittingIdeal.Content
public import TauCeti.RingTheory.Grassmannian.Basic

import PaperLib.AlgebraicGeometry.Grassmannian.Duality
import Mathlib.RingTheory.Finiteness.FinitePresentationLocal
import TauCeti.RingTheory.Flat.Descent
import TauCeti.RingTheory.Grassmannian.ClosedCondition
import TauCeti.RingTheory.Grassmannian.Localization

/-!
# Faithfully Flat Descent, Product Base Decompositions, and Flag Incidence Loci

Let `R` be a commutative ring and `M` be an arbitrary `R`-module. Building on Mathlib's
Grassmannian functor `A ↦ G(k, A ⊗[R] M; A)`, `TauCeti.RingTheory.Grassmannian.Basic`,
`TauCeti.RingTheory.Grassmannian.Localization`, `TauCeti.RingTheory.Grassmannian.ClosedCondition`,
and `PaperLib.RingTheory.Coherent.Descent`, this module establishes Grothendieck's faithfully
flat (fpqc) descent for Grassmannian points, product base decompositions over binary and finite
indexed ring products, the determinantal incidence locus cutting out nested pairs `N₁ ≤ N₂`, the
iterated relative flag equivalence, and concrete separation witnesses over `ℤ`:

- **Faithfully flat (fpqc) descent**: module finite presentation descends and reflects along any
  faithfully flat extension `A → B` (`Module.FinitePresentation.of_tensorProduct_of_faithfullyFlat`
  and `Module.finitePresentation_tensorProduct_iff_of_faithfullyFlat`, re-exported from
  `PaperLib.RingTheory.Coherent.Descent`). On Grassmannian points, base change along a
  faithfully flat `R`-algebra extension `A → B` reflects submodule membership
  (`PaperLib.Module.Grassmannian.rTensor_mem_map_iff_of_faithfullyFlat`), is injective
  (`PaperLib.Module.Grassmannian.map_injective_of_faithfullyFlat`), and identifies
  `G(k, A ⊗[R] M; A)` with the equalizer of the two overlap base changes to `B ⊗[A] B`
  (`PaperLib.Module.Grassmannian.faithfullyFlatDescentEquiv`,
  `PaperLib.Module.Grassmannian.existsUnique_map_eq_of_faithfullyFlat`).
- **Binary and finite indexed product decompositions**: coordinate projections induce canonical
  equivalences `G(k, (A × B) ⊗[R] M; A × B) ≃ G(k, A ⊗[R] M; A) × G(k, B ⊗[R] M; B)`
  (`PaperLib.Module.Grassmannian.prodBaseEquiv`, natural via
  `PaperLib.Module.Grassmannian.prodBaseEquiv_naturality`) and
  `G(k, (∀ i, A i) ⊗[R] M; ∀ i, A i) ≃ ∀ i, G(k, A i ⊗[R] M; A i)` for any finite index type
  (`PaperLib.Module.Grassmannian.piBaseEquiv`, natural via
  `PaperLib.Module.Grassmannian.piBaseEquiv_naturality`).
- **Closed incidence locus and iterated relative flag equivalence**: for points
  `N₁ ∈ G(k₁, A ⊗[R] M; A)` and `N₂ ∈ G(k₂, A ⊗[R] M; A)`, the content ideal
  `PaperLib.Module.Grassmannian.incidenceLocus N₁ N₂` of the image of `N₁` in `(A ⊗[R] M) ⧸ N₂`
  represents the closed condition `(map f N₁).toSubmodule ≤ (map f N₂).toSubmodule`
  (`PaperLib.Module.Grassmannian.incidenceLocus_le_ker_iff`,
  `PaperLib.Module.Grassmannian.incidenceLocus_eq_bot_iff`), commutes with base change
  (`PaperLib.Module.Grassmannian.incidenceLocus_map`), and is finitely generated when `M` is
  finite over `R` (`PaperLib.Module.Grassmannian.fg_incidenceLocus`). Nested pairs `(N₁, N₂)` in
  `G(k₁, P; A) × G(k₂, P; A)` correspond canonically to dependent pairs `(N₁, K)` with
  `K ∈ G(k₂, P ⧸ N₁; A)` (`PaperLib.Module.Grassmannian.flagEquiv`), forcing `k₂ ≤ k₁` over
  nontrivial rings (`PaperLib.Module.Grassmannian.le_of_nested_toSubmodule`).
- **Concrete witnesses over `ℤ`**: explicit Grassmannian points on `ℤ ⊗[ℤ] (Fin 3 → ℤ)` witness
  injectivity and overlap compatibility along `ℤ → Polynomial ℤ`
  (`PaperLib.Module.Grassmannian.intDescentWitness_polynomial`), distinctness of opposite pairings
  over `ℤ × ℤ` (`PaperLib.Module.Grassmannian.intProdBaseWitness_distinct`), and the asymmetry
  between vanishing and unit incidence loci
  (`PaperLib.Module.Grassmannian.intIncidenceWitness_bot_and_top`).

## Main declarations

- `PaperLib.Module.Grassmannian.map_injective_of_faithfullyFlat`,
  `PaperLib.Module.Grassmannian.rTensor_mem_map_iff_of_faithfullyFlat`: separation and membership
  reflection along faithfully flat algebra extensions.
- `PaperLib.Module.Grassmannian.faithfullyFlatDescentEquiv`,
  `PaperLib.Module.Grassmannian.existsUnique_map_eq_of_faithfullyFlat`: effective fpqc descent
  equivalence and unique existence for Grassmannian points.
- `PaperLib.Module.Grassmannian.piBaseEquiv`,
  `PaperLib.Module.Grassmannian.piBaseEquiv_naturality`,
  `PaperLib.Module.Grassmannian.prodBaseEquiv`,
  `PaperLib.Module.Grassmannian.prodBaseEquiv_naturality`: finite indexed and binary product base
  decompositions.
- `PaperLib.Module.Grassmannian.incidenceLocus`,
  `PaperLib.Module.Grassmannian.incidenceLocus_le_ker_iff`,
  `PaperLib.Module.Grassmannian.incidenceLocus_eq_bot_iff`,
  `PaperLib.Module.Grassmannian.incidenceLocus_map`,
  `PaperLib.Module.Grassmannian.fg_incidenceLocus`: determinantal incidence ideal and its
  universal closed condition, base-change compatibility, and finite generation.
- `PaperLib.Module.Grassmannian.flagEquiv`,
  `PaperLib.Module.Grassmannian.le_of_nested_toSubmodule`: equivalence between two-step nested
  Grassmannian pairs and the iterated relative Grassmannian bundle, plus rank monotonicity over
  nontrivial rings.
- `PaperLib.Module.Grassmannian.intDescentWitness_polynomial`,
  `PaperLib.Module.Grassmannian.intProdBaseWitness_distinct`,
  `PaperLib.Module.Grassmannian.intIncidenceWitness_bot_and_top`: concrete `[Nontrivial]`
  witnesses over `ℤ`.
-/

public section

universe u v w

open TensorProduct hiding map map_comp
open Module Module.Grassmannian

namespace PaperLib.Module.Grassmannian

/-! ### Faithfully flat descent of Grassmannian points -/

section FaithfullyFlatDescent

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] {k : ℕ}

/-- Along a faithfully flat `A`-algebra `B` in a scalar tower `R → A → B`, the base-change map on
Grassmannian points `G(k, A ⊗[R] M; A) → G(k, B ⊗[R] M; B)` is injective. -/
theorem map_injective_of_faithfullyFlat {A B : Type w} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Module.FaithfullyFlat A B] :
    Function.Injective (map (k := k) (M := M) (IsScalarTower.toAlgHom R A B)) :=
  map_injective (FaithfulSMul.algebraMap_injective A B)

/-- Along a faithfully flat `A`-algebra `B` in a scalar tower `R → A → B`, an element
`x ∈ A ⊗[R] M` belongs to a Grassmannian point `N` if and only if its base-changed image belongs to
`map (IsScalarTower.toAlgHom R A B) N`. -/
@[simp]
theorem rTensor_mem_map_iff_of_faithfullyFlat {A B : Type w} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Module.FaithfullyFlat A B] {N : G(k, A ⊗[R] M; A)} {x : A ⊗[R] M} :
    (IsScalarTower.toAlgHom R A B).toLinearMap.rTensor M x ∈
      (map (IsScalarTower.toAlgHom R A B) N).toSubmodule ↔ x ∈ N.toSubmodule :=
  rTensor_mem_map_iff_of_injective (FaithfulSMul.algebraMap_injective A B)

/-- Cancellation `A`-linear isomorphism `((B ⊗[A] B) ⊗[B] Q) ≃ₗ[A] B ⊗[A] Q` sending
`(b₁ ⊗ₜ b₂) ⊗ₜ q` (with `B` acting on `B ⊗[A] B` on the left) to `b₂ ⊗ₜ (b₁ • q)`. -/
private noncomputable def cancelRightSwap {A B : Type w} [CommRing A] [CommRing B] [Algebra A B]
    (Q : Type*) [AddCommGroup Q] [Module A Q] [Module B Q] [IsScalarTower A B Q] :
    ((B ⊗[A] B) ⊗[B] Q) ≃ₗ[A] B ⊗[A] Q :=
  (TensorProduct.comm B (B ⊗[A] B) Q).restrictScalars A ≪≫ₗ
    (AlgebraTensorModule.assoc A B B Q B B).symm.restrictScalars A ≪≫ₗ
    ((TensorProduct.rid B Q).restrictScalars A).rTensor B ≪≫ₗ
    TensorProduct.comm A Q B

private theorem cancelRightSwap_tmul {A B : Type w} [CommRing A] [CommRing B] [Algebra A B]
    {Q : Type*} [AddCommGroup Q] [Module A Q] [Module B Q] [IsScalarTower A B Q]
    (b₁ b₂ : B) (q : Q) :
    cancelRightSwap (A := A) (B := B) Q ((b₁ ⊗ₜ[A] b₂) ⊗ₜ[B] q) = b₂ ⊗ₜ[A] (b₁ • q) := by
  simp [cancelRightSwap]

/-- Candidate `A`-submodule `(η ⊗ id_M)⁻¹(N_B)` of `A ⊗[R] M` descending `N_B`. -/
private def descentSubmodule (A : Type w) {B : Type w} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    (N_B : G(k, B ⊗[R] M; B)) : Submodule A (A ⊗[R] M) :=
  (N_B.toSubmodule.restrictScalars A).comap
    (AlgebraTensorModule.rTensor R M (Algebra.linearMap A B))

private theorem ker_baseChangeMkQ_descentSubmodule {A B : Type w} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B] [Module.FaithfullyFlat A B]
    (N_B : G(k, B ⊗[R] M; B))
    (hN : map (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[A] B) N_B =
      map ((Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars R) N_B) :
    LinearMap.ker (baseChangeMkQ B (descentSubmodule A N_B)) = N_B.toSubmodule := by
  let N₀ := descentSubmodule A N_B
  let Q₀ := (A ⊗[R] M) ⧸ N₀
  let Q_B := (B ⊗[R] M) ⧸ N_B.toSubmodule
  let α : A ⊗[R] M →ₗ[A] Q_B :=
    (N_B.toSubmodule.mkQ.restrictScalars A).comp
      (AlgebraTensorModule.rTensor R M (Algebra.linearMap A B))
  have hker_α : N₀ = LinearMap.ker α := by
    ext x
    exact (Submodule.Quotient.mk_eq_zero N_B.toSubmodule).symm
  let j : Q₀ →ₗ[A] Q_B := N₀.liftQ α (le_of_eq hker_α)
  have hj_inj : Function.Injective j := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := N₀.mkQ_surjective q
    rw [LinearMap.mem_ker] at hq
    change α x = 0 at hq
    rw [← LinearMap.mem_ker, ← hker_α] at hq
    exact (Submodule.mem_bot _).mpr ((Submodule.Quotient.mk_eq_zero N₀).mpr hq)
  have hbj_inj : Function.Injective (j.baseChange B) := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap j hj_inj
  let ι₁ : B →ₐ[R] B ⊗[A] B := Algebra.TensorProduct.includeLeft
  let ι₂ : B →ₐ[R] B ⊗[A] B :=
    (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars R
  have hcomp (z : B ⊗[R] M) :
      (j.baseChange B) (baseChangeMkQ B N₀ z) =
        cancelRightSwap (A := A) (B := B) Q_B
          (baseChangeMkQ (B ⊗[A] B) N_B.toSubmodule (ι₂.toLinearMap.rTensor M z)) := by
    induction z using TensorProduct.inductionOn with
    | tmul b m =>
      have hj_tmul : j (Submodule.Quotient.mk (1 ⊗ₜ[R] m)) =
          Submodule.Quotient.mk (1 ⊗ₜ[R] m) := by
        change α (1 ⊗ₜ[R] m) = Submodule.Quotient.mk (1 ⊗ₜ[R] m)
        simp [α]
      have hι₂ : ι₂.toLinearMap.rTensor M (b ⊗ₜ[R] m) = (1 ⊗ₜ[A] b) ⊗ₜ[R] m := rfl
      rw [baseChangeMkQ_tmul, LinearMap.baseChange_tmul, hj_tmul, hι₂, baseChangeMkQ_tmul,
        cancelRightSwap_tmul, one_smul]
    | add x y hx hy => simp [map_add, hx, hy]
  have hι₁_eq : ι₁ = IsScalarTower.toAlgHom R B (B ⊗[A] B) :=
    AlgHom.ext fun _ ↦ rfl
  have hι₂_inj : Function.Injective ι₂ :=
    Module.FaithfullyFlat.tensorProduct_mk_injective (A := A) (B := B) B
  ext z
  rw [LinearMap.mem_ker, ← map_eq_zero_iff (j.baseChange B) hbj_inj, hcomp,
    map_eq_zero_iff (cancelRightSwap (A := A) (B := B) Q_B) (LinearEquiv.injective _),
    ← LinearMap.mem_ker, ← map_toAlgHom_toSubmodule, ← hι₁_eq, hN,
    rTensor_mem_map_iff_of_injective hι₂_inj]

/-- Descended Grassmannian point over `A` constructed from a cocycle-compatible point over `B`. -/
private noncomputable def descentPoint {A B : Type w} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B] [Module.FaithfullyFlat A B]
    (N_B : G(k, B ⊗[R] M; B))
    (hN : map (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[A] B) N_B =
      map ((Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars R) N_B) :
    G(k, A ⊗[R] M; A) :=
  let N₀ := descentSubmodule A N_B
  let Q₀ := (A ⊗[R] M) ⧸ N₀
  let e : ((B ⊗[R] M) ⧸ N_B.toSubmodule) ≃ₗ[B] B ⊗[A] Q₀ :=
    Submodule.quotEquivOfEq _ _ (ker_baseChangeMkQ_descentSubmodule N_B hN).symm ≪≫ₗ
      baseChangeMkQEquiv N₀
  have hfinB : Module.Finite B (B ⊗[A] Q₀) := Module.Finite.equiv e
  have hprojB : Module.Projective B (B ⊗[A] Q₀) := Module.Projective.of_equiv e
  have hfpB : Module.FinitePresentation B (B ⊗[A] Q₀) := Module.finitePresentation_of_projective _ _
  have hfpA : Module.FinitePresentation A Q₀ := .of_tensorProduct_of_faithfullyFlat B
  have hflatA : Module.Flat A Q₀ := Module.Flat.of_flat_tensorProduct A Q₀ B
  { toSubmodule := N₀
    finite_quotient := inferInstance
    projective_quotient := Module.Flat.projective_of_finitePresentation
    rankAtStalk_eq := fun p ↦ by
      obtain ⟨q, rfl⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := A) (B := B) p
      rw [← rankAtStalk_baseChange, ← rankAtStalk_eq_of_equiv e]
      exact N_B.rankAtStalk_eq q }

private theorem map_includeLeft_eq_map_includeRight_map {A B : Type w} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    (N : G(k, A ⊗[R] M; A)) :
    map (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[A] B)
        (map (IsScalarTower.toAlgHom R A B) N) =
      map ((Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars R)
        (map (IsScalarTower.toAlgHom R A B) N) := by
  rw [← map_comp, ← map_comp]
  congr 1
  ext a
  simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

/-- **Effective fpqc descent equivalence for Grassmannians**: along a faithfully flat `A`-algebra
`B` in a scalar tower `R → A → B`, base change along `A → B` identifies `G(k, A ⊗[R] M; A)` with the
subtype of points `N_B ∈ G(k, B ⊗[R] M; B)` whose two base changes to `B ⊗[A] B` coincide. -/
noncomputable def faithfullyFlatDescentEquiv (A B : Type w) [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B] [Module.FaithfullyFlat A B] :
    G(k, A ⊗[R] M; A) ≃
      {N_B : G(k, B ⊗[R] M; B) //
        map (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[A] B) N_B =
          map ((Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars R) N_B} where
  toFun N := ⟨map (IsScalarTower.toAlgHom R A B) N, map_includeLeft_eq_map_includeRight_map N⟩
  invFun N_B := descentPoint N_B.1 N_B.2
  left_inv N := by
    ext x
    exact rTensor_mem_map_iff_of_faithfullyFlat
  right_inv N_B := by
    ext : 2
    rw [map_toAlgHom_toSubmodule]
    exact ker_baseChangeMkQ_descentSubmodule N_B.1 N_B.2

/-- The forward map of `faithfullyFlatDescentEquiv A B` acts on points by base change along
`IsScalarTower.toAlgHom R A B`. -/
@[simp]
theorem faithfullyFlatDescentEquiv_apply (A B : Type w) [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B] [Module.FaithfullyFlat A B]
    (N : G(k, A ⊗[R] M; A)) :
    (faithfullyFlatDescentEquiv A B N : G(k, B ⊗[R] M; B)) =
      map (IsScalarTower.toAlgHom R A B) N := by
  rfl

/-- Base-changing the descended point `(faithfullyFlatDescentEquiv A B).symm N_B` back to `B`
recovers `N_B.1`. -/
@[simp]
theorem map_faithfullyFlatDescentEquiv_symm (A B : Type w) [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B] [Module.FaithfullyFlat A B]
    (N_B :
      {N_B : G(k, B ⊗[R] M; B) //
        map (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[A] B) N_B =
          map ((Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars R) N_B}) :
    map (IsScalarTower.toAlgHom R A B) ((faithfullyFlatDescentEquiv A B).symm N_B) = N_B.1 :=
  (faithfullyFlatDescentEquiv_apply A B _).symm.trans
    (congrArg Subtype.val ((faithfullyFlatDescentEquiv A B).apply_symm_apply N_B))

/-- Membership in the descended submodule `((faithfullyFlatDescentEquiv A B).symm N_B).toSubmodule`
is detected by membership of its base-changed image in `N_B.1.toSubmodule`. -/
@[simp]
theorem mem_toSubmodule_faithfullyFlatDescentEquiv_symm (A B : Type w) [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B] [Module.FaithfullyFlat A B]
    (N_B :
      {N_B : G(k, B ⊗[R] M; B) //
        map (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[A] B) N_B =
          map ((Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars R) N_B})
    (x : A ⊗[R] M) :
    x ∈ ((faithfullyFlatDescentEquiv A B).symm N_B).toSubmodule ↔
      (IsScalarTower.toAlgHom R A B).toLinearMap.rTensor M x ∈ N_B.1.toSubmodule := by
  rfl

/-- **Effective fpqc descent for Grassmannian points**: every point `N_B ∈ G(k, B ⊗[R] M; B)` over
a faithfully flat `A`-algebra `B` satisfying the overlap equality on `B ⊗[A] B` is the base change
of a unique point `N_A ∈ G(k, A ⊗[R] M; A)`. -/
theorem existsUnique_map_eq_of_faithfullyFlat {A B : Type w} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B] [Module.FaithfullyFlat A B]
    {N_B : G(k, B ⊗[R] M; B)}
    (hN : map (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[A] B) N_B =
      map ((Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars R) N_B) :
    ∃! N_A : G(k, A ⊗[R] M; A), map (IsScalarTower.toAlgHom R A B) N_A = N_B :=
  ⟨(faithfullyFlatDescentEquiv A B).symm ⟨N_B, hN⟩,
    map_faithfullyFlatDescentEquiv_symm A B ⟨N_B, hN⟩,
    fun _ h ↦ map_injective_of_faithfullyFlat
      (h.trans (map_faithfullyFlatDescentEquiv_symm A B ⟨N_B, hN⟩).symm)⟩

end FaithfullyFlatDescent

/-! ### Binary and finite indexed product base decompositions -/

section ProductBase

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] {k : ℕ}

/-- **Finite indexed product decomposition of Grassmannians**: for any finite index type `ι` and
family `A` of commutative `R`-algebras, coordinate projections identify Grassmannian points over
`∀ i, A i` with tuples of Grassmannian points over each factor `A i`. -/
noncomputable def piBaseEquiv {ι : Type w} [Finite ι] (A : ι → Type w)
    [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] :
    G(k, (∀ i, A i) ⊗[R] M; ∀ i, A i) ≃ ∀ i, G(k, A i ⊗[R] M; A i) := by
  classical
  let e : ι → ∀ i, A i := fun i ↦ Pi.single i 1
  let s : Set (∀ i, A i) := Set.range e
  have hs : Ideal.span s = ⊤ := Ideal.span_single_eq_top A
  let idx : s → ι := fun r ↦ r.2.choose
  let B : s → Type w := fun r ↦ A (idx r)
  let instAlg (r : s) : Algebra (∀ i, A i) (B r) := (Pi.evalAlgHom R A (idx r)).toAlgebra
  have instTower (r : s) : IsScalarTower R (∀ i, A i) (B r) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have instLoc (r : s) : IsLocalization.Away r.1 (B r) := by
    have hr : e (idx r) = r.1 := r.2.choose_spec
    rw [← hr]
    refine IsLocalization.away_of_isIdempotentElem ?_
      (RingHom.ker_evalRingHom A (idx r)) ((Pi.evalRingHom A (idx r)).surjective)
    simp [e, IsIdempotentElem, ← Pi.single_mul_left]
  refine Equiv.ofBijective (fun N i ↦ map (Pi.evalAlgHom R A i) N) ⟨?_, ?_⟩
  · intro N N' h
    refine eq_of_isLocalized_span s hs (B := B) fun r ↦ ?_
    have htoAlg : IsScalarTower.toAlgHom R (∀ i, A i) (B r) = Pi.evalAlgHom R A (idx r) :=
      AlgHom.ext fun _ ↦ rfl
    rw [htoAlg]
    exact congrFun h (idx r)
  · intro N
    have hover (r r' : s) :
        map (Algebra.TensorProduct.includeLeft : B r →ₐ[R] B r ⊗[∀ i, A i] B r') (N (idx r)) =
          map ((Algebra.TensorProduct.includeRight :
              B r' →ₐ[∀ i, A i] B r ⊗[∀ i, A i] B r').restrictScalars R) (N (idx r')) := by
      by_cases hrr : r = r'
      · subst hrr
        congr 1
        ext b
        obtain ⟨c, rfl⟩ := (Pi.evalRingHom A (idx r)).surjective b
        change algebraMap (∀ i, A i) (B r) c ⊗ₜ[∀ i, A i] (1 : B r) =
          (1 : B r) ⊗ₜ[∀ i, A i] algebraMap (∀ i, A i) (B r) c
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
          ← Algebra.algebraMap_eq_smul_one]
      · have hidx_ne : idx r ≠ idx r' := by
          intro heq
          apply hrr
          apply Subtype.ext
          exact r.2.choose_spec.symm.trans ((congrArg e heq).trans r'.2.choose_spec)
        have hzero : (1 : B r ⊗[∀ i, A i] B r') = 0 := by
          have h1 : algebraMap (∀ i, A i) (B r) (e (idx r)) = 1 := by
            change Pi.single (idx r) (1 : A (idx r)) (idx r) = 1
            simp
          have h2 : algebraMap (∀ i, A i) (B r') (e (idx r)) = 0 := by
            change Pi.single (idx r) (1 : A (idx r)) (idx r') = 0
            exact Pi.single_eq_of_ne hidx_ne.symm 1
          calc
            (1 : B r ⊗[∀ i, A i] B r')
              = algebraMap (∀ i, A i) (B r) (e (idx r)) ⊗ₜ[∀ i, A i] 1 := by rw [h1]; rfl
            _ = (1 : B r) ⊗ₜ[∀ i, A i] algebraMap (∀ i, A i) (B r') (e (idx r)) := by
              rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
                ← Algebra.algebraMap_eq_smul_one]
            _ = 0 := by rw [h2, tmul_zero]
        have : Subsingleton (B r ⊗[∀ i, A i] B r') := subsingleton_of_zero_eq_one hzero.symm
        exact Subsingleton.elim _ _
    obtain ⟨N₀, hN₀⟩ := exists_map_eq_of_isLocalized_span s (fun r ↦ N (idx r)) hs hover
    refine ⟨N₀, funext fun i ↦ ?_⟩
    let r : s := ⟨e i, i, rfl⟩
    by_cases hri : idx r = i
    · have htoAlg : IsScalarTower.toAlgHom R (∀ j, A j) (B r) = Pi.evalAlgHom R A (idx r) :=
        AlgHom.ext fun _ ↦ rfl
      have hNr := hN₀ r
      rw [htoAlg] at hNr
      exact hri ▸ hNr
    · have h01 : (0 : A i) = 1 := by
        have heq : e (idx r) = e i := r.2.choose_spec
        simpa [e, hri] using congrFun heq i
      have : Subsingleton (A i) := subsingleton_of_zero_eq_one h01
      exact Subsingleton.elim _ _

/-- Definitional formula for `piBaseEquiv A` as componentwise base change along coordinate
projections `Pi.evalAlgHom R A i`. -/
theorem piBaseEquiv_def {ι : Type w} [Finite ι] (A : ι → Type w)
    [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    (N : G(k, (∀ i, A i) ⊗[R] M; ∀ i, A i)) :
    piBaseEquiv A N = fun i ↦ map (Pi.evalAlgHom R A i) N := by
  rfl

/-- Evaluating `piBaseEquiv A N` at index `i` gives the base change of `N` along
`Pi.evalAlgHom R A i`. -/
@[simp]
theorem piBaseEquiv_apply {ι : Type w} [Finite ι] (A : ι → Type w)
    [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    (N : G(k, (∀ i, A i) ⊗[R] M; ∀ i, A i)) (i : ι) :
    piBaseEquiv A N i = map (Pi.evalAlgHom R A i) N := by
  rfl

/-- Base-changing `(piBaseEquiv A).symm N` along `Pi.evalAlgHom R A i` recovers `N i`. -/
@[simp]
theorem map_evalAlgHom_piBaseEquiv_symm {ι : Type w} [Finite ι] (A : ι → Type w)
    [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    (N : ∀ i, G(k, A i ⊗[R] M; A i)) (i : ι) :
    map (Pi.evalAlgHom R A i) ((piBaseEquiv A).symm N) = N i := by
  simpa using congrFun ((piBaseEquiv A).apply_symm_apply N) i

/-- Naturality of `piBaseEquiv` with respect to componentwise `R`-algebra homomorphisms. -/
theorem piBaseEquiv_naturality {ι : Type w} [Finite ι] (A B : ι → Type w)
    [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
    (f : ∀ i, A i →ₐ[R] B i) (N : G(k, (∀ i, A i) ⊗[R] M; ∀ i, A i)) :
    piBaseEquiv B (map (AlgHom.pi fun i ↦ (f i).comp (Pi.evalAlgHom R A i)) N) =
      fun i ↦ map (f i) (piBaseEquiv A N i) := by
  ext i : 1
  simp only [piBaseEquiv_apply, ← map_comp]
  rfl

/-- **Binary product decomposition of Grassmannians**: for commutative `R`-algebras `A` and `B`,
coordinate projections identify Grassmannian points over `A × B` with pairs of Grassmannian points
over `A` and `B`. -/
noncomputable def prodBaseEquiv (A B : Type w) [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] :
    G(k, (A × B) ⊗[R] M; A × B) ≃ G(k, A ⊗[R] M; A) × G(k, B ⊗[R] M; B) := by
  let F : ULift.{w} Bool → Type w := fun b ↦ match b.down with | true => A | false => B
  let instCR : ∀ b, CommRing (F b) := fun b ↦
    match b with
    | ⟨true⟩ => ‹CommRing A›
    | ⟨false⟩ => ‹CommRing B›
  let instAlg : ∀ b, Algebra R (F b) := fun b ↦
    match b with
    | ⟨true⟩ => ‹Algebra R A›
    | ⟨false⟩ => ‹Algebra R B›
  let φ : A × B →ₐ[R] ∀ b, F b :=
    AlgHom.pi fun b ↦
      match b with
      | ⟨true⟩ => AlgHom.fst R A B
      | ⟨false⟩ => AlgHom.snd R A B
  let ψ : (∀ b, F b) →ₐ[R] A × B :=
    (Pi.evalAlgHom R F (.up true)).prod (Pi.evalAlgHom R F (.up false))
  have hψφ : ψ.comp φ = AlgHom.id R (A × B) := by ext <;> rfl
  have hφψ : φ.comp ψ = AlgHom.id R (∀ b, F b) := by
    ext x ⟨b⟩
    cases b <;> rfl
  let eRing : G(k, (A × B) ⊗[R] M; A × B) ≃ G(k, (∀ b, F b) ⊗[R] M; ∀ b, F b) :=
    { toFun := map φ
      invFun := map ψ
      left_inv := fun N ↦ by rw [← map_comp, hψφ, map_id k (.of R (A × B))]
      right_inv := fun N ↦ by rw [← map_comp, hφψ, map_id k (.of R (∀ b, F b))] }
  let eOut : (∀ b, G(k, F b ⊗[R] M; F b)) ≃ G(k, A ⊗[R] M; A) × G(k, B ⊗[R] M; B) :=
    { toFun := fun g ↦ (g (.up true), g (.up false))
      invFun := fun p b ↦ match b with | ⟨true⟩ => p.1 | ⟨false⟩ => p.2
      left_inv := fun g ↦ by ext ⟨b⟩; cases b <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  refine Equiv.ofBijective (fun N ↦ (map (AlgHom.fst R A B) N, map (AlgHom.snd R A B) N)) ?_
  have heq : (fun N : G(k, (A × B) ⊗[R] M; A × B) ↦
      (map (AlgHom.fst R A B) N, map (AlgHom.snd R A B) N)) =
        eOut ∘ piBaseEquiv F ∘ eRing := by
    ext N : 1
    refine Prod.ext ?_ ?_
    · change map (AlgHom.fst R A B) N = map (Pi.evalAlgHom R F (.up true)) (map φ N)
      rw [← map_comp]
      rfl
    · change map (AlgHom.snd R A B) N = map (Pi.evalAlgHom R F (.up false)) (map φ N)
      rw [← map_comp]
      rfl
  rw [heq]
  exact eOut.bijective.comp ((piBaseEquiv F).bijective.comp eRing.bijective)

/-- Evaluating `prodBaseEquiv A B` at `N` gives the pair of base changes along `AlgHom.fst R A B`
and `AlgHom.snd R A B`. -/
@[simp]
theorem prodBaseEquiv_apply (A B : Type w) [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    (N : G(k, (A × B) ⊗[R] M; A × B)) :
    prodBaseEquiv A B N = (map (AlgHom.fst R A B) N, map (AlgHom.snd R A B) N) := by
  rfl

/-- Base-changing `(prodBaseEquiv A B).symm p` along `AlgHom.fst R A B` recovers `p.1`. -/
@[simp]
theorem map_fst_prodBaseEquiv_symm (A B : Type w) [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (p : G(k, A ⊗[R] M; A) × G(k, B ⊗[R] M; B)) :
    map (AlgHom.fst R A B) ((prodBaseEquiv A B).symm p) = p.1 :=
  (congrArg Prod.fst (prodBaseEquiv_apply A B _)).symm.trans
    (congrArg Prod.fst ((prodBaseEquiv A B).apply_symm_apply p))

/-- Base-changing `(prodBaseEquiv A B).symm p` along `AlgHom.snd R A B` recovers `p.2`. -/
@[simp]
theorem map_snd_prodBaseEquiv_symm (A B : Type w) [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (p : G(k, A ⊗[R] M; A) × G(k, B ⊗[R] M; B)) :
    map (AlgHom.snd R A B) ((prodBaseEquiv A B).symm p) = p.2 :=
  (congrArg Prod.snd (prodBaseEquiv_apply A B _)).symm.trans
    (congrArg Prod.snd ((prodBaseEquiv A B).apply_symm_apply p))

/-- Naturality of `prodBaseEquiv` in both `R`-algebra factors `A` and `B`. -/
theorem prodBaseEquiv_naturality {A B A' B' : Type w} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] [CommRing A'] [Algebra R A'] [CommRing B'] [Algebra R B']
    (f : A →ₐ[R] A') (g : B →ₐ[R] B') (N : G(k, (A × B) ⊗[R] M; A × B)) :
    prodBaseEquiv A' B' (map (AlgHom.prodMap f g) N) =
      Prod.map (map f) (map g) (prodBaseEquiv A B N) := by
  simp only [prodBaseEquiv_apply, Prod.map_apply, ← map_comp]
  rfl

end ProductBase

/-! ### Nested incidence locus and iterated relative flag equivalence -/

section IncidenceLocus

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
  {A : Type w} [CommRing A] [Algebra R A] {k₁ k₂ : ℕ}

/-- The **incidence locus** of two Grassmannian points `N₁ ∈ G(k₁, A ⊗[R] M; A)` and
`N₂ ∈ G(k₂, A ⊗[R] M; A)`: the content ideal (`1 × 1` minors ideal) of the image of `N₁` inside
the projective quotient `(A ⊗[R] M) ⧸ N₂`. It cuts out the closed locus over which `N₁ ≤ N₂` holds
after base change (`PaperLib.Module.Grassmannian.incidenceLocus_le_ker_iff`). -/
noncomputable def incidenceLocus (N₁ : G(k₁, A ⊗[R] M; A)) (N₂ : G(k₂, A ⊗[R] M; A)) : Ideal A :=
  (N₁.toSubmodule.map N₂.toSubmodule.mkQ).minorsIdeal 1

/-- Definitional unfolding of `PaperLib.Module.Grassmannian.incidenceLocus` as the `1 × 1` minors
ideal of `N₁.toSubmodule.map N₂.toSubmodule.mkQ`. -/
theorem incidenceLocus_def (N₁ : G(k₁, A ⊗[R] M; A)) (N₂ : G(k₂, A ⊗[R] M; A)) :
    incidenceLocus N₁ N₂ = (N₁.toSubmodule.map N₂.toSubmodule.mkQ).minorsIdeal 1 := by
  rfl

/-- `incidenceLocus N₁ N₂` is contained in an ideal `J` if and only if every `A`-linear functional
on `(A ⊗[R] M) ⧸ N₂` maps the quotient image of every vector in `N₁` into `J`. -/
theorem incidenceLocus_le_iff (N₁ : G(k₁, A ⊗[R] M; A)) (N₂ : G(k₂, A ⊗[R] M; A)) (J : Ideal A) :
    incidenceLocus N₁ N₂ ≤ J ↔
      ∀ (φ : Module.Dual A ((A ⊗[R] M) ⧸ N₂.toSubmodule)),
        ∀ x ∈ N₁.toSubmodule, φ (N₂.toSubmodule.mkQ x) ∈ J := by
  simp [incidenceLocus_def, Submodule.minorsIdeal_one_le_iff]

/-- Every evaluation `φ (N₂.toSubmodule.mkQ x)` for `x ∈ N₁` and a linear functional `φ` on
`(A ⊗[R] M) ⧸ N₂` belongs to `incidenceLocus N₁ N₂`. -/
theorem apply_mkQ_mem_incidenceLocus {N₁ : G(k₁, A ⊗[R] M; A)} {N₂ : G(k₂, A ⊗[R] M; A)}
    (φ : Module.Dual A ((A ⊗[R] M) ⧸ N₂.toSubmodule)) {x : A ⊗[R] M} (hx : x ∈ N₁.toSubmodule) :
    φ (N₂.toSubmodule.mkQ x) ∈ incidenceLocus N₁ N₂ :=
  (incidenceLocus_le_iff N₁ N₂ _).mp le_rfl φ x hx

/-- **Universal closed-condition property of the incidence locus**: along an `R`-algebra
homomorphism `f : A →ₐ[R] B`, `f` kills `incidenceLocus N₁ N₂` if and only if the base-changed
points satisfy `(map f N₁).toSubmodule ≤ (map f N₂).toSubmodule`. -/
theorem incidenceLocus_le_ker_iff {B : Type w} [CommRing B] [Algebra R B] (f : A →ₐ[R] B)
    (N₁ : G(k₁, A ⊗[R] M; A))
    (N₂ : G(k₂, A ⊗[R] M; A)) :
    incidenceLocus N₁ N₂ ≤ RingHom.ker f ↔ (map f N₁).toSubmodule ≤ (map f N₂).toSubmodule := by
  algebraize [f.toRingHom]
  have hf : IsScalarTower.toAlgHom R A B = f := AlgHom.ext fun _ ↦ rfl
  have h₁ := map_toAlgHom_toSubmodule (B := B) N₁
  have h₂ := map_toAlgHom_toSubmodule (B := B) N₂
  rw [hf] at h₁ h₂
  rw [h₁, h₂, incidenceLocus_def]
  exact (ker_baseChangeMkQ_le_ker_iff_minorsIdeal_le (B := B) N₁.toSubmodule
    (baseChangeMkQ B N₂.toSubmodule) N₂.toSubmodule.mkQ (TensorProduct.isBaseChange A _ B)
    (fun x ↦ baseChangeMkQ_rTensor N₂.toSubmodule x)).symm

/-- `incidenceLocus N₁ N₂` vanishes if and only if `N₁.toSubmodule ≤ N₂.toSubmodule`. -/
@[simp]
theorem incidenceLocus_eq_bot_iff (N₁ : G(k₁, A ⊗[R] M; A)) (N₂ : G(k₂, A ⊗[R] M; A)) :
    incidenceLocus N₁ N₂ = ⊥ ↔ N₁.toSubmodule ≤ N₂.toSubmodule := by
  have h := incidenceLocus_le_ker_iff (AlgHom.id R A) N₁ N₂
  have hker : RingHom.ker (AlgHom.id R A) = ⊥ := by
    ext a
    simp
  rw [hker, le_bot_iff, map_id k₁ (.of R A), map_id k₂ (.of R A)] at h
  exact h

/-- **Formation of `incidenceLocus` commutes with base change** along any `R`-algebra map
`f : A →ₐ[R] B`. -/
@[simp]
theorem incidenceLocus_map {B : Type w} [CommRing B] [Algebra R B] (f : A →ₐ[R] B)
    (N₁ : G(k₁, A ⊗[R] M; A))
    (N₂ : G(k₂, A ⊗[R] M; A)) :
    incidenceLocus (map f N₁) (map f N₂) = (incidenceLocus N₁ N₂).map f := by
  have hle (J : Ideal B) :
      incidenceLocus (map f N₁) (map f N₂) ≤ J ↔ (incidenceLocus N₁ N₂).map f ≤ J := by
    let π : B →ₐ[R] B ⧸ J := Ideal.Quotient.mkₐ R J
    have hkerπ : RingHom.ker π = J := Ideal.mk_ker
    have hkerπf : RingHom.ker (π.comp f) = J.comap f := by
      ext a
      simp [π, Ideal.Quotient.eq_zero_iff_mem]
    rw [← hkerπ, incidenceLocus_le_ker_iff, ← map_comp, ← map_comp, ← incidenceLocus_le_ker_iff,
      hkerπf, hkerπ, Ideal.map_le_iff_le_comap]
  exact le_antisymm ((hle _).mpr le_rfl) ((hle _).mp le_rfl)

/-- When `M` is finitely generated over `R`, the incidence locus `incidenceLocus N₁ N₂` is a
finitely generated ideal of `A`. -/
theorem fg_incidenceLocus [Module.Finite R M] (N₁ : G(k₁, A ⊗[R] M; A))
    (N₂ : G(k₂, A ⊗[R] M; A)) :
    (incidenceLocus N₁ N₂).FG :=
  ((fg_toSubmodule N₁).map N₂.toSubmodule.mkQ).minorsIdeal_one

end IncidenceLocus

section FlagEquiv

/-- **Iterated relative flag equivalence**: over any commutative ring `A` and `A`-module `P`,
nested pairs `(N₁, N₂) ∈ G(k₁, P; A) × G(k₂, P; A)` with `N₁ ≤ N₂` correspond bijectively to
dependent pairs `(N₁, K)` with `N₁ ∈ G(k₁, P; A)` and `K ∈ G(k₂, P ⧸ N₁; A)` via
`(N₁, N₂) ↦ (N₁, N₂.map N₁.mkQ)` and `(N₁, K) ↦ (N₁, K.comap N₁.mkQ)`. -/
@[expose]
noncomputable def flagEquiv {A : Type*} [CommRing A] {P : Type*} [AddCommGroup P] [Module A P]
    (k₁ k₂ : ℕ) :
    {p : G(k₁, P; A) × G(k₂, P; A) // p.1.toSubmodule ≤ p.2.toSubmodule} ≃
      Σ N₁ : G(k₁, P; A), G(k₂, P ⧸ N₁.toSubmodule; A) where
  toFun p :=
    let e := Submodule.quotientQuotientEquivQuotient p.1.1.toSubmodule p.1.2.toSubmodule p.2
    ⟨p.1.1,
      { toSubmodule := p.1.2.toSubmodule.map p.1.1.toSubmodule.mkQ
        finite_quotient := Module.Finite.equiv e.symm
        projective_quotient := Module.Projective.of_equiv e.symm
        rankAtStalk_eq := fun q ↦ by
          rw [rankAtStalk_eq_of_equiv e]
          exact p.1.2.rankAtStalk_eq q }⟩
  invFun x :=
    let φ := x.2.toSubmodule.mkQ.comp x.1.toSubmodule.mkQ
    have hφ : Function.Surjective φ :=
      x.2.toSubmodule.mkQ_surjective.comp x.1.toSubmodule.mkQ_surjective
    have hker : LinearMap.ker φ = x.2.toSubmodule.comap x.1.toSubmodule.mkQ := by
      rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    let e := (Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hφ)
    ⟨(x.1,
      { toSubmodule := x.2.toSubmodule.comap x.1.toSubmodule.mkQ
        finite_quotient := Module.Finite.equiv e.symm
        projective_quotient := Module.Projective.of_equiv e.symm
        rankAtStalk_eq := fun q ↦ by
          rw [rankAtStalk_eq_of_equiv e]
          exact x.2.rankAtStalk_eq q }),
      fun y hy ↦ by
        rw [Submodule.mem_comap, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero _).mpr hy]
        exact zero_mem _⟩
  left_inv p := by
    ext : 2
    · rfl
    · ext y
      change y ∈ (p.1.2.toSubmodule.map p.1.1.toSubmodule.mkQ).comap p.1.1.toSubmodule.mkQ ↔
        y ∈ p.1.2.toSubmodule
      rw [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr p.2]
  right_inv x := by
    refine Sigma.ext rfl (heq_of_eq ?_)
    ext q
    change q ∈ (x.2.toSubmodule.comap x.1.toSubmodule.mkQ).map x.1.toSubmodule.mkQ ↔
      q ∈ x.2.toSubmodule
    rw [Submodule.map_comap_eq_of_surjective x.1.toSubmodule.mkQ_surjective]

/-- The first component of `flagEquiv k₁ k₂ p` is `p.1.1`. -/
@[simp]
theorem flagEquiv_apply_fst {A : Type*} [CommRing A] {P : Type*} [AddCommGroup P] [Module A P]
    {k₁ k₂ : ℕ} (p : {p : G(k₁, P; A) × G(k₂, P; A) // p.1.toSubmodule ≤ p.2.toSubmodule}) :
    (flagEquiv k₁ k₂ p).1 = p.1.1 :=
  rfl

/-- The underlying submodule of the second component of `flagEquiv k₁ k₂ p` is the image of
`p.1.2.toSubmodule` in `P ⧸ p.1.1.toSubmodule`. -/
@[simp]
theorem toSubmodule_flagEquiv_apply_snd {A : Type*} [CommRing A] {P : Type*} [AddCommGroup P]
    [Module A P] {k₁ k₂ : ℕ}
    (p : {p : G(k₁, P; A) × G(k₂, P; A) // p.1.toSubmodule ≤ p.2.toSubmodule}) :
    (flagEquiv k₁ k₂ p).2.toSubmodule = p.1.2.toSubmodule.map p.1.1.toSubmodule.mkQ :=
  rfl

/-- The first component of `(flagEquiv k₁ k₂).symm x` is `x.1`. -/
@[simp]
theorem flagEquiv_symm_fst {A : Type*} [CommRing A] {P : Type*} [AddCommGroup P] [Module A P]
    {k₁ k₂ : ℕ} (x : Σ N₁ : G(k₁, P; A), G(k₂, P ⧸ N₁.toSubmodule; A)) :
    ((flagEquiv k₁ k₂).symm x).1.1 = x.1 :=
  rfl

/-- The underlying submodule of the second component of `(flagEquiv k₁ k₂).symm x` is the preimage
of `x.2.toSubmodule` along `x.1.toSubmodule.mkQ`. -/
@[simp]
theorem toSubmodule_flagEquiv_symm_snd {A : Type*} [CommRing A] {P : Type*} [AddCommGroup P]
    [Module A P] {k₁ k₂ : ℕ} (x : Σ N₁ : G(k₁, P; A), G(k₂, P ⧸ N₁.toSubmodule; A)) :
    ((flagEquiv k₁ k₂).symm x).1.2.toSubmodule = x.2.toSubmodule.comap x.1.toSubmodule.mkQ :=
  rfl

/-- Over a nontrivial commutative ring `A`, if `N₁ ∈ G(k₁, P; A)` and `N₂ ∈ G(k₂, P; A)` satisfy
`N₁.toSubmodule ≤ N₂.toSubmodule`, then `k₂ ≤ k₁`. -/
theorem le_of_nested_toSubmodule {A : Type*} [CommRing A] [Nontrivial A] {P : Type*}
    [AddCommGroup P] [Module A P] {k₁ k₂ : ℕ} {N₁ : G(k₁, P; A)} {N₂ : G(k₂, P; A)}
    (h : N₁.toSubmodule ≤ N₂.toSubmodule) :
    k₂ ≤ k₁ := by
  let K : G(k₂, P ⧸ N₁.toSubmodule; A) := (flagEquiv k₁ k₂ ⟨(N₁, N₂), h⟩).2
  obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum A))
  let κ := p.asIdeal.ResidueField
  have hsurj : Function.Surjective (K.toSubmodule.mkQ.baseChange κ) :=
    LinearMap.baseChange_surjective κ K.toSubmodule.mkQ_surjective
  calc
    k₂ = rankAtStalk ((P ⧸ N₁.toSubmodule) ⧸ K.toSubmodule) p := (K.rankAtStalk_eq p).symm
    _ = Module.finrank κ (p.asIdeal.Fiber ((P ⧸ N₁.toSubmodule) ⧸ K.toSubmodule)) :=
      Module.rankAtStalk_eq p
    _ ≤ Module.finrank κ (p.asIdeal.Fiber (P ⧸ N₁.toSubmodule)) :=
      LinearMap.finrank_le_finrank_of_surjective hsurj
    _ = rankAtStalk (P ⧸ N₁.toSubmodule) p := (Module.rankAtStalk_eq p).symm
    _ = k₁ := N₁.rankAtStalk_eq p

end FlagEquiv

/-! ### Concrete descent, product, and incidence witnesses over `ℤ` -/

section IntWitnesses

private def intCoordMap (i : Fin 3) : ℤ ⊗[ℤ] (Fin 3 → ℤ) →ₗ[ℤ] ℤ :=
  (LinearMap.proj i).comp (TensorProduct.lid ℤ (Fin 3 → ℤ)).toLinearMap

private theorem intCoordMap_surjective (i : Fin 3) : Function.Surjective (intCoordMap i) :=
  fun n ↦ ⟨1 ⊗ₜ Pi.single i n, by
    change (TensorProduct.lid ℤ (Fin 3 → ℤ) (1 ⊗ₜ Pi.single i n)) i = n
    rw [TensorProduct.lid_tmul, one_smul, Pi.single_eq_same]⟩

private noncomputable def intCoordPoint (i : Fin 3) : G(1, ℤ ⊗[ℤ] (Fin 3 → ℤ); ℤ) :=
  ofSurjective (intCoordMap i) (intCoordMap_surjective i) fun _ ↦ by simp

private theorem intCoordPoint_zero_ne_one : intCoordPoint 0 ≠ intCoordPoint 1 := by
  intro h
  have hmem : ((1 : ℤ) ⊗ₜ (Pi.single 1 1 : Fin 3 → ℤ)) ∈ (intCoordPoint 0).toSubmodule := by
    rw [intCoordPoint, toSubmodule_ofSurjective, LinearMap.mem_ker]
    change (TensorProduct.lid ℤ (Fin 3 → ℤ) (1 ⊗ₜ Pi.single 1 1)) 0 = 0
    rw [TensorProduct.lid_tmul, one_smul]
    decide
  rw [h] at hmem
  rw [intCoordPoint, toSubmodule_ofSurjective, LinearMap.mem_ker] at hmem
  change (TensorProduct.lid ℤ (Fin 3 → ℤ) (1 ⊗ₜ Pi.single 1 1)) 1 = 0 at hmem
  rw [TensorProduct.lid_tmul, one_smul, Pi.single_eq_same] at hmem
  exact one_ne_zero hmem

private def intRankTwoMap : ℤ ⊗[ℤ] (Fin 3 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) :=
  (LinearMap.funLeft ℤ ℤ Fin.castSucc).comp (TensorProduct.lid ℤ (Fin 3 → ℤ)).toLinearMap

private theorem intRankTwoMap_surjective : Function.Surjective intRankTwoMap :=
  fun w ↦ ⟨1 ⊗ₜ Fin.snoc w 0, by
    ext j
    change (TensorProduct.lid ℤ (Fin 3 → ℤ) (1 ⊗ₜ Fin.snoc w 0)) j.castSucc = w j
    rw [TensorProduct.lid_tmul, one_smul, Fin.snoc_castSucc]⟩

private noncomputable def intRankTwoPoint : G(2, ℤ ⊗[ℤ] (Fin 3 → ℤ); ℤ) :=
  ofSurjective intRankTwoMap intRankTwoMap_surjective fun _ ↦ by simp

/-- **Polynomial faithfully flat descent witness over `ℤ`**: two distinct points of
`G(1, ℤ ⊗[ℤ] (Fin 3 → ℤ); ℤ)` remain distinct after base change along the faithfully flat inclusion
`ℤ → Polynomial ℤ` and satisfy the overlap cocycle on `Polynomial ℤ ⊗[ℤ] Polynomial ℤ`. -/
theorem intDescentWitness_polynomial :
    ∃ P₀ P₁ : G(1, ℤ ⊗[ℤ] (Fin 3 → ℤ); ℤ),
      P₀ ≠ P₁ ∧
        map (Algebra.ofId ℤ (Polynomial ℤ)) P₀ ≠ map (Algebra.ofId ℤ (Polynomial ℤ)) P₁ ∧
        (∀ N ∈ ({P₀, P₁} : Set G(1, ℤ ⊗[ℤ] (Fin 3 → ℤ); ℤ)),
          map (Algebra.TensorProduct.includeLeft :
              Polynomial ℤ →ₐ[ℤ] Polynomial ℤ ⊗[ℤ] Polynomial ℤ)
            (map (Algebra.ofId ℤ (Polynomial ℤ)) N) =
          map ((Algebra.TensorProduct.includeRight :
              Polynomial ℤ →ₐ[ℤ] Polynomial ℤ ⊗[ℤ] Polynomial ℤ).restrictScalars ℤ)
            (map (Algebra.ofId ℤ (Polynomial ℤ)) N)) := by
  refine ⟨intCoordPoint 0, intCoordPoint 1, intCoordPoint_zero_ne_one, ?_, fun N _ ↦ ?_⟩
  · exact (map_injective_of_faithfullyFlat (R := ℤ) (A := ℤ) (B := Polynomial ℤ)).ne
      intCoordPoint_zero_ne_one
  · exact (faithfullyFlatDescentEquiv ℤ (Polynomial ℤ) N).2

/-- **Product-ring witness over `ℤ × ℤ`**: pairing two distinct points of
`G(1, ℤ ⊗[ℤ] (Fin 3 → ℤ); ℤ)` in opposite orders via `(prodBaseEquiv ℤ ℤ).symm` produces distinct
Grassmannian points over `ℤ × ℤ` projecting back to their respective factors. -/
theorem intProdBaseWitness_distinct :
    ∃ P₀ P₁ : G(1, ℤ ⊗[ℤ] (Fin 3 → ℤ); ℤ),
      P₀ ≠ P₁ ∧
        (prodBaseEquiv ℤ ℤ).symm (P₀, P₁) ≠ (prodBaseEquiv ℤ ℤ).symm (P₁, P₀) ∧
        map (AlgHom.fst ℤ ℤ ℤ) ((prodBaseEquiv ℤ ℤ).symm (P₀, P₁)) = P₀ ∧
        map (AlgHom.snd ℤ ℤ ℤ) ((prodBaseEquiv ℤ ℤ).symm (P₀, P₁)) = P₁ := by
  refine ⟨intCoordPoint 0, intCoordPoint 1, intCoordPoint_zero_ne_one, ?_,
    map_fst_prodBaseEquiv_symm ℤ ℤ _, map_snd_prodBaseEquiv_symm ℤ ℤ _⟩
  exact (prodBaseEquiv ℤ ℤ).symm.injective.ne fun h ↦
    intCoordPoint_zero_ne_one (Prod.mk.inj h).1

/-- **Incidence-locus witness over `ℤ`**: explicit points `N₁ ∈ G(2, ℤ ⊗[ℤ] (Fin 3 → ℤ); ℤ)` and
`N₂ ∈ G(1, ℤ ⊗[ℤ] (Fin 3 → ℤ); ℤ)` satisfy `N₁ ≤ N₂` (`incidenceLocus N₁ N₂ = ⊥`) while
`¬ N₂ ≤ N₁` with unit incidence ideal `incidenceLocus N₂ N₁ = ⊤ ≠ ⊥`. -/
theorem intIncidenceWitness_bot_and_top :
    ∃ (N₁ : G(2, ℤ ⊗[ℤ] (Fin 3 → ℤ); ℤ)) (N₂ : G(1, ℤ ⊗[ℤ] (Fin 3 → ℤ); ℤ)),
      N₁.toSubmodule ≤ N₂.toSubmodule ∧
        ¬ N₂.toSubmodule ≤ N₁.toSubmodule ∧
        incidenceLocus N₁ N₂ = ⊥ ∧
        incidenceLocus N₂ N₁ = ⊤ ∧
        incidenceLocus N₂ N₁ ≠ ⊥ := by
  have hle : intRankTwoPoint.toSubmodule ≤ (intCoordPoint 0).toSubmodule := by
    intro z hz
    rw [intRankTwoPoint, toSubmodule_ofSurjective, LinearMap.mem_ker] at hz
    rw [intCoordPoint, toSubmodule_ofSurjective, LinearMap.mem_ker]
    exact congrFun hz 0
  have htop : incidenceLocus (intCoordPoint 0) intRankTwoPoint = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    let l : ℤ ⊗[ℤ] (Fin 3 → ℤ) →ₗ[ℤ] ℤ := (LinearMap.proj (1 : Fin 2)).comp intRankTwoMap
    have hker : intRankTwoPoint.toSubmodule ≤ LinearMap.ker l := by
      intro z hz
      rw [intRankTwoPoint, toSubmodule_ofSurjective, LinearMap.mem_ker] at hz
      rw [LinearMap.mem_ker]
      exact congrFun hz 1
    let φ : Module.Dual ℤ ((ℤ ⊗[ℤ] (Fin 3 → ℤ)) ⧸ intRankTwoPoint.toSubmodule) :=
      intRankTwoPoint.toSubmodule.liftQ l hker
    let z : ℤ ⊗[ℤ] (Fin 3 → ℤ) := 1 ⊗ₜ Pi.single 1 1
    have hz₂ : z ∈ (intCoordPoint 0).toSubmodule := by
      rw [intCoordPoint, toSubmodule_ofSurjective, LinearMap.mem_ker]
      change (TensorProduct.lid ℤ (Fin 3 → ℤ) (1 ⊗ₜ Pi.single 1 1)) 0 = 0
      rw [TensorProduct.lid_tmul, one_smul]
      decide
    have heval : φ (intRankTwoPoint.toSubmodule.mkQ z) = 1 := by
      change intRankTwoMap z 1 = 1
      change (TensorProduct.lid ℤ (Fin 3 → ℤ) (1 ⊗ₜ Pi.single 1 1)) 1 = 1
      rw [TensorProduct.lid_tmul, one_smul, Pi.single_eq_same]
    exact heval ▸ apply_mkQ_mem_incidenceLocus φ hz₂
  have hnotle : ¬ (intCoordPoint 0).toSubmodule ≤ intRankTwoPoint.toSubmodule := fun hle' ↦
    top_ne_bot (htop.symm.trans ((incidenceLocus_eq_bot_iff (R := ℤ) _ _).mpr hle'))
  exact ⟨intRankTwoPoint, intCoordPoint 0, hle, hnotle,
    (incidenceLocus_eq_bot_iff (R := ℤ) _ _).mpr hle, htop, htop ▸ top_ne_bot⟩

end IntWitnesses

end PaperLib.Module.Grassmannian
