module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPowerSeries.Basic

import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Non-Principal Ultrafilter Artinian Quotient Patching of Definite Unitary Automorphic Spaces

This module formalizes the filter-theoretic and commutative-algebraic core of non-principal
ultrafilter Artinian quotient patching for definite unitary $U(3)$ automorphic modules across
Taylor–Wiles diamond towers, following:
- P. Scholze, *On torsion in the cohomology of locally symmetric varieties*, Ann. of Math.
  (2) 182 (2015), no. 3, 945–1066, Section 9,
- J. Thorne, *On the automorphy of $l$-adic Galois representations with small residual image*,
  J. Inst. Math. Jussieu 11 (2012), no. 4, 855–920, Section 5,
- L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $l$-adic lifts of automorphic
  mod $l$ Galois representations*, Publ. Math. Inst. Hautes Études Sci. 108 (2008), 1–181,
  Section 2.3.

It covers non-principal ultrafilters and Pigeonhole stabilization on finite patching tables,
Taylor–Wiles diamond augmentation ideals and neat automorphic freeness, finite Artinian
diamond-Hecke tables, projective-limit patched free $S_\infty$-modules with commuting
$R_\infty$-actions and base descent, higher-rank non-diagonal ground towers over `ZMod 9`
and `ZMod 25`, and five hypothesis-sharpness theorems.
-/

@[expose] public section

open Filter Matrix

namespace NumberTheory.GaloisDeformation.UltrafilterPatch

/-! ### 1. Non-principal ultrafilters and finite-table Pigeonhole stabilization -/

section UltrafilterPigeonhole

/-- A non-principal (free) ultrafilter on `ℕ` is an ultrafilter refining `Filter.cofinite`. -/
def IsNonprincipal (𝒰 : Ultrafilter ℕ) : Prop := (↑𝒰 : Filter ℕ) ≤ Filter.cofinite

/-- Canonical non-principal ultrafilter on `ℕ` extracted from `Filter.cofinite` by choice. -/
noncomputable def cofiniteUltra : Ultrafilter ℕ := Ultrafilter.of Filter.cofinite

/-- The ultrafilter `cofiniteUltra` refines `Filter.cofinite` and is therefore non-principal. -/
theorem isNonprincipal_cofiniteUltra : IsNonprincipal cofiniteUltra :=
  Ultrafilter.of_le Filter.cofinite

/-- Existence of a non-principal ultrafilter on `ℕ`. -/
theorem exists_isNonprincipal : ∃ 𝒰 : Ultrafilter ℕ, IsNonprincipal 𝒰 :=
  ⟨cofiniteUltra, isNonprincipal_cofiniteUltra⟩

/-- On `ℕ`, refining `Filter.cofinite` is equivalent to refining `Filter.atTop`. -/
theorem isNonprincipal_iff_atTop (𝒰 : Ultrafilter ℕ) :
    IsNonprincipal 𝒰 ↔ (↑𝒰 : Filter ℕ) ≤ Filter.atTop := by
  unfold IsNonprincipal
  rw [Nat.cofinite_eq_atTop]

/-- Every upper ray `[M, ∞)` in `ℕ` belongs to any non-principal ultrafilter. -/
theorem mem_Ici_of_isNonprincipal {𝒰 : Ultrafilter ℕ} (h𝒰 : IsNonprincipal 𝒰) (M : ℕ) :
    Set.Ici M ∈ 𝒰 := ((isNonprincipal_iff_atTop 𝒰).mp h𝒰) (Filter.mem_atTop M)

/-- No finite subset of `ℕ` can belong to a non-principal ultrafilter. -/
theorem not_mem_of_finite {𝒰 : Ultrafilter ℕ} (h𝒰 : IsNonprincipal 𝒰)
    {S : Set ℕ} (hS : S.Finite) : S ∉ 𝒰 := by
  intro hmem
  have hc : Sᶜ ∈ (Filter.cofinite : Filter ℕ) := by rwa [Filter.mem_cofinite, compl_compl]
  have hinter : S ∩ Sᶜ ∈ 𝒰 := Filter.inter_mem hmem (h𝒰 hc)
  rw [Set.inter_compl_self] at hinter
  exact Ultrafilter.empty_notMem hinter

/-- Every singleton `{N₀}` is excluded from a non-principal ultrafilter on `ℕ`. -/
theorem not_mem_singleton_of_isNonprincipal {𝒰 : Ultrafilter ℕ}
    (h𝒰 : IsNonprincipal 𝒰) (N₀ : ℕ) : ({N₀} : Set ℕ) ∉ 𝒰 :=
  not_mem_of_finite h𝒰 (Set.finite_singleton N₀)

/-- Every member set of a non-principal ultrafilter on `ℕ` is infinite. -/
theorem infinite_of_mem_isNonprincipal {𝒰 : Ultrafilter ℕ} (h𝒰 : IsNonprincipal 𝒰)
    {A : Set ℕ} (hA : A ∈ 𝒰) : A.Infinite :=
  fun hfin ↦ not_mem_of_finite h𝒰 hfin hA

/-- Every member set of a non-principal ultrafilter on `ℕ` contains arbitrarily large indices. -/
theorem exists_ge_of_mem_isNonprincipal {𝒰 : Ultrafilter ℕ} (h𝒰 : IsNonprincipal 𝒰)
    {A : Set ℕ} (hA : A ∈ 𝒰) (M : ℕ) : ∃ N ∈ A, M ≤ N := by
  rcases Filter.nonempty_of_mem (Filter.inter_mem hA (mem_Ici_of_isNonprincipal h𝒰 M)) with
    ⟨N, hNA, hMN⟩
  exact ⟨N, hNA, hMN⟩

/-- The level fiber `{n | f n = a}` of an indexed sequence `f : ι → α` over `a : α`. -/
def fiberSet {ι α : Type*} (f : ι → α) (a : α) : Set ι := {n | f n = a}

/-- Membership in `fiberSet f a` holds iff `f n = a`. -/
@[scoped simp] theorem mem_fiberSet {ι α : Type*} (f : ι → α) (a : α) (n : ι) :
    n ∈ fiberSet f a ↔ f n = a := Iff.rfl

/-- Every index `n` belongs to the fiber over its own image `f n`. -/
theorem fiberSet_self {ι α : Type*} (f : ι → α) (n : ι) : n ∈ fiberSet f (f n) := rfl

/-- Distinct target values have disjoint level fibers. -/
theorem disjoint_fiberSet {ι α : Type*} (f : ι → α) {a₁ a₂ : α} (hne : a₁ ≠ a₂) :
    Disjoint (fiberSet f a₁) (fiberSet f a₂) := by
  rw [Set.disjoint_left]
  intro n h₁ h₂
  rw [mem_fiberSet] at h₁ h₂
  exact hne (h₁.symm.trans h₂)

/-- When `α` is a `Fintype`, the fibers `fiberSet f a` partition `Set.univ`. -/
theorem biUnion_fiberSet_univ {ι α : Type*} [Fintype α] (f : ι → α) :
    (⋃ a ∈ (Finset.univ : Finset α), fiberSet f a) = Set.univ := by
  ext n
  simp only [Set.mem_iUnion, Finset.mem_univ, mem_fiberSet, exists_true_left, Set.mem_univ,
    iff_true]
  exact ⟨f n, rfl⟩

/-- Finite union property for ultrafilters over an explicit `Finset`. -/
private theorem exists_mem_of_biUnion_mem {ι α : Type*}
    (𝒰 : Ultrafilter ι) (s : Finset α) (P : α → Set ι)
    (hs : (⋃ a ∈ s, P a) ∈ 𝒰) : ∃ a ∈ s, P a ∈ 𝒰 := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty] at hs
    exact False.elim (Ultrafilter.empty_notMem hs)
  | cons b t hbt ih =>
    rcases Ultrafilter.mem_or_compl_mem 𝒰 (P b) with hb | hbc
    · exact ⟨b, Finset.mem_cons_self b t, hb⟩
    · have ht : (⋃ a ∈ t, P a) ∈ 𝒰 := by
        refine Filter.mem_of_superset (Filter.inter_mem hs hbc) fun n ⟨hn, hnb⟩ ↦ ?_
        simp only [Finset.mem_cons, Set.mem_iUnion, exists_prop] at hn ⊢
        rcases hn with ⟨a, rfl | hat, han⟩
        · exact False.elim (hnb han)
        · exact ⟨a, hat, han⟩
      rcases ih ht with ⟨a, hat, ha⟩
      exact ⟨a, Finset.mem_cons.mpr (Or.inr hat), ha⟩

/-- **Ultrafilter Pigeonhole Stabilization Theorem**: for any ultrafilter `𝒰` on `ι` and map
`f : ι → α` into a finite type `α`, a unique `a : α` satisfies `fiberSet f a ∈ 𝒰`. -/
theorem existsUnique_fiberSet_mem {ι α : Type*} [Finite α]
    (𝒰 : Ultrafilter ι) (f : ι → α) : ∃! a : α, fiberSet f a ∈ 𝒰 := by
  cases nonempty_fintype α
  have huniv : (⋃ a ∈ (Finset.univ : Finset α), fiberSet f a) ∈ 𝒰 := by
    rw [biUnion_fiberSet_univ]
    exact Filter.univ_mem
  rcases exists_mem_of_biUnion_mem 𝒰 Finset.univ (fiberSet f) huniv with ⟨a, _, ha⟩
  refine ⟨a, ha, fun b hb ↦ ?_⟩
  rcases Filter.nonempty_of_mem (Filter.inter_mem hb ha) with ⟨n, hnb, hna⟩
  rw [mem_fiberSet] at hnb hna
  exact hnb.symm.trans hna

/-- The unique element of a finite patching table `α` selected along an ultrafilter `𝒰`. -/
noncomputable def ultraSelect {ι α : Type*} [Fintype α] (𝒰 : Ultrafilter ι) (f : ι → α) : α :=
  (existsUnique_fiberSet_mem 𝒰 f).choose

/-- The fiber of `f` over `ultraSelect 𝒰 f` belongs to the ultrafilter `𝒰`. -/
theorem fiberSet_ultraSelect_mem {ι α : Type*} [Fintype α]
    (𝒰 : Ultrafilter ι) (f : ι → α) : fiberSet f (ultraSelect 𝒰 f) ∈ 𝒰 :=
  (existsUnique_fiberSet_mem 𝒰 f).choose_spec.1

/-- Characterization of `ultraSelect 𝒰 f`: it equals `a` iff `fiberSet f a ∈ 𝒰`. -/
theorem ultraSelect_eq_iff {ι α : Type*} [Fintype α] (𝒰 : Ultrafilter ι) (f : ι → α) (a : α) :
    ultraSelect 𝒰 f = a ↔ fiberSet f a ∈ 𝒰 :=
  ⟨fun h ↦ h ▸ fiberSet_ultraSelect_mem 𝒰 f,
    fun ha ↦ ((existsUnique_fiberSet_mem 𝒰 f).choose_spec.2 a ha).symm⟩

/-- Ultrafilter selection on a constant finite-table sequence returns the constant value. -/
@[scoped simp] theorem ultraSelect_const {ι α : Type*} [Fintype α]
    (𝒰 : Ultrafilter ι) (a : α) : ultraSelect 𝒰 (fun _ ↦ a) = a := by
  rw [ultraSelect_eq_iff]
  have heq : fiberSet (fun _ : ι ↦ a) a = Set.univ := Set.ext fun _ ↦ iff_of_true rfl trivial
  rw [heq]
  exact Filter.univ_mem

/-- Along a principal ultrafilter `pure n₀`, `ultraSelect` evaluates `f` at `n₀`. -/
@[scoped simp] theorem ultraSelect_pure {ι α : Type*} [Fintype α] (n₀ : ι) (f : ι → α) :
    ultraSelect (pure n₀ : Ultrafilter ι) f = f n₀ :=
  (ultraSelect_eq_iff (pure n₀ : Ultrafilter ι) f (f n₀)).mpr rfl

/-- Two finite-table sequences agreeing on a `𝒰`-large index set select the same limit datum. -/
theorem ultraSelect_congr {ι α : Type*} [Fintype α] (𝒰 : Ultrafilter ι)
    {f g : ι → α} (hfg : {n | f n = g n} ∈ 𝒰) : ultraSelect 𝒰 f = ultraSelect 𝒰 g := by
  rw [ultraSelect_eq_iff]
  refine Filter.mem_of_superset (Filter.inter_mem hfg (fiberSet_ultraSelect_mem 𝒰 g)) ?_
  rintro n ⟨hn₁, hn₂⟩
  exact hn₁.trans hn₂

/-- **Asymptotic Invariance**: finite-prefix changes leave `ultraSelect 𝒰` invariant. -/
theorem ultraSelect_eq_of_eq_from {α : Type*} [Fintype α]
    {𝒰 : Ultrafilter ℕ} (h𝒰 : IsNonprincipal 𝒰) {f g : ℕ → α}
    (M : ℕ) (hfg : ∀ n, M ≤ n → f n = g n) : ultraSelect 𝒰 f = ultraSelect 𝒰 g :=
  ultraSelect_congr 𝒰 (Filter.mem_of_superset (mem_Ici_of_isNonprincipal h𝒰 M) hfg)

/-- Any property `P : α → Prop` holding on a `𝒰`-large set holds for `ultraSelect 𝒰 f`. -/
theorem ultraSelect_prop_of_mem {ι α : Type*} [Fintype α]
    (𝒰 : Ultrafilter ι) (f : ι → α) {P : α → Prop} (hP : {n | P (f n)} ∈ 𝒰) :
    P (ultraSelect 𝒰 f) := by
  rcases Filter.nonempty_of_mem (Filter.inter_mem hP (fiberSet_ultraSelect_mem 𝒰 f)) with
    ⟨n, hPn, hfn⟩
  exact (mem_fiberSet f _ n).mp hfn ▸ hPn

/-- **Functoriality of Ultrafilter Selection**: `ultraSelect 𝒰` commutes with `π : α → β`. -/
theorem ultraSelect_comp {ι α β : Type*} [Fintype α] [Fintype β]
    (𝒰 : Ultrafilter ι) (π : α → β) (f : ι → α) :
    ultraSelect 𝒰 (π ∘ f) = π (ultraSelect 𝒰 f) := by
  rw [ultraSelect_eq_iff]
  exact Filter.mem_of_superset (fiberSet_ultraSelect_mem 𝒰 f) fun _ hn ↦ congrArg π hn

/-- **Inverse-System Coherence**: compatible level sequences stabilize coherently under `𝒰`. -/
theorem ultraSelect_inverse_coherent {D : ℕ → Type*} [∀ k, Fintype (D k)]
    (π : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → D k₂ → D k₁) (𝒰 : Ultrafilter ℕ) (f : ∀ k : ℕ, ℕ → D k)
    (hcomp : ∀ {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (N : ℕ), π hk (f k₂ N) = f k₁ N)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : π hk (ultraSelect 𝒰 (f k₂)) = ultraSelect 𝒰 (f k₁) := by
  have hfun : (π hk ∘ f k₂) = f k₁ := funext (hcomp hk)
  rw [← hfun, ultraSelect_comp]

end UltrafilterPigeonhole

/-! ### 2. Taylor–Wiles diamond group-ring quotients and neat automorphic freeness -/

section DiamondAugmentation

/-- Taylor–Wiles augmentation algebra homomorphism `R[Δ] →ₐ[R] R` sending `δ ∈ Δ` to `1`. -/
noncomputable def diamondAug (R Δ : Type*) [CommRing R] [CommGroup Δ] :
    MonoidAlgebra R Δ →ₐ[R] R := MonoidAlgebra.lift R R Δ (1 : Δ →* R)

/-- Evaluating `diamondAug` on `MonoidAlgebra.single δ c` returns `c`. -/
@[scoped simp] theorem diamondAug_single (R Δ : Type*) [CommRing R] [CommGroup Δ]
    (δ : Δ) (c : R) : diamondAug R Δ (MonoidAlgebra.single δ c) = c := by
  unfold diamondAug
  simp only [MonoidAlgebra.lift_single, MonoidHom.one_apply, smul_eq_mul, mul_one]

/-- Surjectivity of `diamondAug R Δ : R[Δ] →ₐ[R] R`. -/
theorem diamondAug_surjective (R Δ : Type*) [CommRing R] [CommGroup Δ] :
    Function.Surjective (diamondAug R Δ) :=
  fun c ↦ ⟨MonoidAlgebra.single 1 c, diamondAug_single R Δ 1 c⟩

/-- Augmentation ideal `𝔞_Δ = ker(R[Δ] → R)` of the Taylor–Wiles diamond group algebra. -/
noncomputable def diamondIdeal (R Δ : Type*) [CommRing R] [CommGroup Δ] :
    Ideal (MonoidAlgebra R Δ) := RingHom.ker (diamondAug R Δ).toRingHom

/-- Membership in `diamondIdeal R Δ` holds iff `diamondAug R Δ x = 0`. -/
@[scoped simp] theorem mem_diamondIdeal_iff {R Δ : Type*} [CommRing R] [CommGroup Δ]
    (x : MonoidAlgebra R Δ) : x ∈ diamondIdeal R Δ ↔ diamondAug R Δ x = 0 := Iff.rfl

/-- Every augmentation generator `[δ] - 1` lies in `diamondIdeal R Δ`. -/
theorem single_sub_one_mem_diamondIdeal (R Δ : Type*) [CommRing R] [CommGroup Δ] (δ : Δ) :
    MonoidAlgebra.single δ (1 : R) - 1 ∈ diamondIdeal R Δ := by
  rw [mem_diamondIdeal_iff, map_sub, diamondAug_single, map_one, sub_self]

/-- **Augmentation Ideal Presentation**: `diamondIdeal R Δ` is generated by `{[δ] - 1 | δ ∈ Δ}`. -/
theorem diamondIdeal_eq_span (R Δ : Type*) [CommRing R] [CommGroup Δ] : diamondIdeal R Δ =
      Ideal.span (Set.range fun δ : Δ ↦ MonoidAlgebra.single δ (1 : R) - 1) := by
  have hmod : ∀ y : MonoidAlgebra R Δ,
      y - MonoidAlgebra.single 1 (diamondAug R Δ y) ∈
        Ideal.span (Set.range fun δ : Δ ↦ MonoidAlgebra.single δ (1 : R) - 1) := by
    intro y
    induction y using MonoidAlgebra.induction_on with
    | of δ =>
      rw [MonoidAlgebra.of_apply, diamondAug_single]
      exact Ideal.subset_span ⟨δ, rfl⟩
    | add a b ha hb =>
      rw [map_add, MonoidAlgebra.single_add, add_sub_add_comm]
      exact Ideal.add_mem _ ha hb
    | smul r a ha =>
      rw [AlgHom.map_smul_of_tower, ← MonoidAlgebra.smul_single r 1 (diamondAug R Δ a),
        ← smul_sub, Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ ha
  apply le_antisymm
  · intro x hx
    have hx' := hmod x
    rwa [(mem_diamondIdeal_iff x).mp hx, MonoidAlgebra.single_zero, sub_zero] at hx'
  · rw [Ideal.span_le]
    rintro y ⟨δ, rfl⟩
    exact single_sub_one_mem_diamondIdeal R Δ δ

/-- Ring isomorphism `R[Δ] ⧸ 𝔞_Δ ≃+* R` identifying the base diamond quotient with `R`. -/
noncomputable def diamondBaseEquiv (R Δ : Type*) [CommRing R] [CommGroup Δ] :
    (MonoidAlgebra R Δ ⧸ diamondIdeal R Δ) ≃+* R :=
  RingHom.quotientKerEquivOfSurjective (diamondAug_surjective R Δ)

/-- Evaluation of `diamondBaseEquiv` on a quotient class equals `diamondAug`. -/
@[scoped simp] theorem diamondBaseEquiv_mk (R Δ : Type*) [CommRing R] [CommGroup Δ]
    (x : MonoidAlgebra R Δ) :
    diamondBaseEquiv R Δ (Ideal.Quotient.mk (diamondIdeal R Δ) x) = diamondAug R Δ x := rfl

/-- Inverse of `diamondBaseEquiv` embeds `c : R` as the class of `MonoidAlgebra.single 1 c`. -/
theorem diamondBaseEquiv_symm (R Δ : Type*) [CommRing R] [CommGroup Δ] (c : R) :
    (diamondBaseEquiv R Δ).symm c =
      Ideal.Quotient.mk (diamondIdeal R Δ) (MonoidAlgebra.single 1 c) := by
  apply (diamondBaseEquiv R Δ).injective
  rw [RingEquiv.apply_symm_apply, diamondBaseEquiv_mk, diamondAug_single]

/-- Coordinatewise diamond coinvariant projection `(Fin r → R[Δ]) →ₗ[R] (Fin r → R)`. -/
noncomputable def neatCoinvProj (r : ℕ) (R Δ : Type*) [CommRing R] [CommGroup Δ] :
    (Fin r → MonoidAlgebra R Δ) →ₗ[R] (Fin r → R) where
  toFun m i := diamondAug R Δ (m i)
  map_add' x y := funext fun i ↦ map_add (diamondAug R Δ) (x i) (y i)
  map_smul' c x := funext fun i ↦ (diamondAug R Δ).toLinearMap.map_smul c (x i)

/-- Coordinatewise evaluation of `neatCoinvProj`. -/
@[scoped simp] theorem neatCoinvProj_apply (r : ℕ) (R Δ : Type*) [CommRing R] [CommGroup Δ]
    (m : Fin r → MonoidAlgebra R Δ) (i : Fin r) :
    neatCoinvProj r R Δ m i = diamondAug R Δ (m i) := rfl

/-- Canonical `R`-linear section `(Fin r → R) →ₗ[R] (Fin r → R[Δ])` supported at `1 ∈ Δ`. -/
noncomputable def neatCoinvLift (r : ℕ) (R Δ : Type*) [CommRing R] [CommGroup Δ] :
    (Fin r → R) →ₗ[R] (Fin r → MonoidAlgebra R Δ) where
  toFun v i := MonoidAlgebra.single 1 (v i)
  map_add' u v := funext fun i ↦ MonoidAlgebra.single_add 1 (u i) (v i)
  map_smul' c v := funext fun i ↦ (MonoidAlgebra.smul_single c 1 (v i)).symm

/-- Coordinatewise evaluation of `neatCoinvLift`. -/
@[scoped simp] theorem neatCoinvLift_apply (r : ℕ) (R Δ : Type*) [CommRing R] [CommGroup Δ]
    (v : Fin r → R) (i : Fin r) : neatCoinvLift r R Δ v i = MonoidAlgebra.single 1 (v i) := rfl

/-- `neatCoinvLift` is a right inverse to `neatCoinvProj`. -/
@[scoped simp] theorem neatCoinvProj_lift (r : ℕ) (R Δ : Type*) [CommRing R] [CommGroup Δ]
    (v : Fin r → R) : neatCoinvProj r R Δ (neatCoinvLift r R Δ v) = v := by
  funext i
  simp only [neatCoinvProj_apply, neatCoinvLift_apply, diamondAug_single]

/-- Surjectivity of `neatCoinvProj`. -/
theorem neatCoinvProj_surjective (r : ℕ) (R Δ : Type*) [CommRing R] [CommGroup Δ] :
    Function.Surjective (neatCoinvProj r R Δ) :=
  fun v ↦ ⟨neatCoinvLift r R Δ v, neatCoinvProj_lift r R Δ v⟩

/-- **Neat Coinvariant Kernel Identity**: `m ∈ ker(neatCoinvProj)` iff `m ∈ 𝔞_Δ • ⊤`. -/
theorem ker_neatCoinvProj_eq (r : ℕ) (R Δ : Type*) [CommRing R] [CommGroup Δ]
    (m : Fin r → MonoidAlgebra R Δ) : m ∈ LinearMap.ker (neatCoinvProj r R Δ) ↔
      m ∈ diamondIdeal R Δ • (⊤ : Submodule (MonoidAlgebra R Δ) (Fin r → MonoidAlgebra R Δ)) := by
  constructor
  · intro hm
    have hdecomp : m = ∑ i : Fin r, m i • Pi.single i (1 : MonoidAlgebra R Δ) := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hdecomp]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul ?_ Submodule.mem_top
    rw [mem_diamondIdeal_iff]
    exact congr_fun hm i
  · intro hm
    rw [LinearMap.mem_ker]
    refine Submodule.smul_induction_on hm ?_ fun x y hx hy ↦ by rw [map_add, hx, hy, add_zero]
    intro a ha v _
    funext i
    rw [Pi.zero_apply, neatCoinvProj_apply, Pi.smul_apply, smul_eq_mul, map_mul,
      (mem_diamondIdeal_iff a).mp ha, zero_mul]

/-- Base-level isomorphism `(H_N ⧸ ker neatCoinvProj) ≃ₗ[R] (Fin r → R)` at neat level. -/
noncomputable def neatCoinvEquiv (r : ℕ) (R Δ : Type*) [CommRing R] [CommGroup Δ] :
    ((Fin r → MonoidAlgebra R Δ) ⧸ LinearMap.ker (neatCoinvProj r R Δ)) ≃ₗ[R] (Fin r → R) :=
  LinearMap.quotKerEquivOfSurjective (neatCoinvProj r R Δ) (neatCoinvProj_surjective r R Δ)

/-- Evaluation of `neatCoinvEquiv` on a quotient class equals `neatCoinvProj`. -/
@[scoped simp] theorem neatCoinvEquiv_mk (r : ℕ) (R Δ : Type*) [CommRing R] [CommGroup Δ]
    (m : Fin r → MonoidAlgebra R Δ) :
    neatCoinvEquiv r R Δ (Submodule.Quotient.mk m) = neatCoinvProj r R Δ m := rfl

/-- Inverse of `neatCoinvEquiv` maps `v` to the quotient class of `neatCoinvLift r R Δ v`. -/
theorem neatCoinvEquiv_symm (r : ℕ) (R Δ : Type*) [CommRing R] [CommGroup Δ] (v : Fin r → R) :
    (neatCoinvEquiv r R Δ).symm v = Submodule.Quotient.mk (neatCoinvLift r R Δ v) := by
  apply (neatCoinvEquiv r R Δ).injective
  rw [LinearEquiv.apply_symm_apply, neatCoinvEquiv_mk, neatCoinvProj_lift]

/-- Artinian quotient projection `(Fin r → S) →ₗ[S] (Fin r → S ⧸ I)` modulo an open ideal `I`. -/
noncomputable def artinQuotProj (r : ℕ) {S : Type*} [CommRing S] (I : Ideal S) :
    (Fin r → S) →ₗ[S] (Fin r → S ⧸ I) where
  toFun m i := Ideal.Quotient.mk I (m i)
  map_add' x y := funext fun i ↦ map_add (Ideal.Quotient.mk I) (x i) (y i)
  map_smul' _ _ := rfl

/-- Coordinatewise evaluation of `artinQuotProj`. -/
@[scoped simp] theorem artinQuotProj_apply (r : ℕ) {S : Type*} [CommRing S] (I : Ideal S)
    (m : Fin r → S) (i : Fin r) : artinQuotProj r I m i = Ideal.Quotient.mk I (m i) := rfl

/-- Surjectivity of `artinQuotProj` onto `(Fin r → S ⧸ I)`. -/
theorem artinQuotProj_surjective (r : ℕ) {S : Type*} [CommRing S] (I : Ideal S) :
    Function.Surjective (artinQuotProj r I) :=
  fun q ↦ ⟨fun i ↦ Quot.out (q i), funext fun i ↦ Quot.out_eq (q i)⟩

/-- **Preservation of Free Basis across Artinian Quotients**: `artinQuotProj r I` maps the `i`-th
standard `S`-basis vector of `Fin r → S` to the `i`-th standard `(S ⧸ I)`-basis vector. -/
theorem artinQuotProj_stdBasis (r : ℕ) {S : Type*} [CommRing S] (I : Ideal S) (i : Fin r) :
    artinQuotProj r I (Pi.basisFun S (Fin r) i) = Pi.basisFun (S ⧸ I) (Fin r) i := by
  funext j
  rw [artinQuotProj_apply, Pi.basisFun_apply, Pi.basisFun_apply]
  by_cases hij : j = i
  · subst hij
    simp only [Pi.single_eq_same, map_one]
  · simp only [Pi.single_eq_of_ne hij, map_zero]

/-- **Neat Faithfulness**: when `1 ≤ r`, `Fin r → MonoidAlgebra R Δ` has trivial
`R[Δ]`-annihilator. -/
theorem annihilator_neatFree_eq_bot {r : ℕ} (hr : 1 ≤ r)
    (R Δ : Type*) [CommRing R] [CommGroup Δ] :
    Module.annihilator (MonoidAlgebra R Δ) (Fin r → MonoidAlgebra R Δ) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro s hs
  rw [Module.mem_annihilator] at hs
  let i₀ : Fin r := ⟨0, hr⟩
  have h0 := congr_fun (hs (Pi.single i₀ 1)) i₀
  simpa [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul] using h0

end DiamondAugmentation

/-! ### 3. Finite Artinian patching tables and functorial ultrafilter reduction -/

section ArtinianPatchTables

/-- Finite Artinian patching datum at `q` Taylor–Wiles primes, automorphic free rank `r`, and
residue modulus `m`, recording `q` diamond matrices, a Hecke matrix, and a base cyclic vector. -/
structure DiamondQuotient (q r m : ℕ) where
  /-- Matrix action of the `q` Taylor–Wiles diamond generators on `(ZMod m)^r`. -/
  diamondGen : Fin q → Matrix (Fin r) (Fin r) (ZMod m)
  /-- Commuting Hecke / Frobenius matrix operator on `(ZMod m)^r`. -/
  heckeOp : Matrix (Fin r) (Fin r) (ZMod m)
  /-- Distinguished base automorphic vector in `(ZMod m)^r`. -/
  baseCyclo : Fin r → ZMod m

/-- Extensionality for `DiamondQuotient`. -/
@[scoped ext] theorem DiamondQuotient.ext {q r m : ℕ} {D₁ D₂ : DiamondQuotient q r m}
    (hd : D₁.diamondGen = D₂.diamondGen) (hh : D₁.heckeOp = D₂.heckeOp)
    (hb : D₁.baseCyclo = D₂.baseCyclo) : D₁ = D₂ := by
  rcases D₁ with ⟨_, _, _⟩
  rcases D₂ with ⟨_, _, _⟩
  dsimp only at hd hh hb
  rw [hd, hh, hb]

/-- Tuple projection unpacking `DiamondQuotient q r m` into its underlying finite product type. -/
def diamondTuple {q r m : ℕ} (D : DiamondQuotient q r m) :
    (Fin q → Matrix (Fin r) (Fin r) (ZMod m)) ×
      Matrix (Fin r) (Fin r) (ZMod m) × (Fin r → ZMod m) := (D.diamondGen, D.heckeOp, D.baseCyclo)

/-- Injectivity of `diamondTuple`. -/
theorem diamondTuple_injective (q r m : ℕ) :
    Function.Injective (diamondTuple (q := q) (r := r) (m := m)) := by
  intro D₁ D₂ h
  simp only [diamondTuple, Prod.mk.injEq] at h
  exact DiamondQuotient.ext h.1 h.2.1 h.2.2

/-- Equivalence between `DiamondQuotient q r m` and its underlying Cartesian product. -/
def diamondTupleEquiv (q r m : ℕ) : DiamondQuotient q r m ≃
      (Fin q → Matrix (Fin r) (Fin r) (ZMod m)) ×
        Matrix (Fin r) (Fin r) (ZMod m) × (Fin r → ZMod m) where
  toFun := diamondTuple
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv := fun ⟨_, _, _⟩ ↦ rfl

/-- Evaluation of `diamondTupleEquiv` agrees with `diamondTuple`. -/
@[scoped simp] theorem diamondTupleEquiv_apply {q r m : ℕ} (D : DiamondQuotient q r m) :
    diamondTupleEquiv q r m D = diamondTuple D := rfl

/-- Inverse evaluation of `diamondTupleEquiv` reconstructs `heckeOp`. -/
theorem diamondTupleEquiv_symm {q r m : ℕ} (g : Fin q → Matrix (Fin r) (Fin r) (ZMod m))
    (h : Matrix (Fin r) (Fin r) (ZMod m)) (b : Fin r → ZMod m) :
    ((diamondTupleEquiv q r m).symm (g, h, b)).heckeOp = h := rfl

/-- For every nonzero modulus `m`, the patching table `DiamondQuotient q r m` is finite. -/
scoped instance instFintypeDiamondQuotient (q r m : ℕ) [NeZero m] :
    Fintype (DiamondQuotient q r m) := Fintype.ofEquiv _ (diamondTupleEquiv q r m).symm

/-- Artinian reduction functor `DiamondQuotient q r m₂ → DiamondQuotient q r m₁` along `m₁ ∣ m₂`. -/
def reduceDiamond {q r m₁ m₂ : ℕ} (hm : m₁ ∣ m₂)
    (D : DiamondQuotient q r m₂) : DiamondQuotient q r m₁ where
  diamondGen i := (D.diamondGen i).map (ZMod.castHom hm (ZMod m₁))
  heckeOp := D.heckeOp.map (ZMod.castHom hm (ZMod m₁))
  baseCyclo j := ZMod.castHom hm (ZMod m₁) (D.baseCyclo j)

/-- Diamond generator projection under `reduceDiamond`. -/
@[scoped simp] theorem reduceDiamond_diamondGen {q r m₁ m₂ : ℕ} (hm : m₁ ∣ m₂)
    (D : DiamondQuotient q r m₂) (i : Fin q) :
    (reduceDiamond hm D).diamondGen i = (D.diamondGen i).map (ZMod.castHom hm (ZMod m₁)) := rfl

/-- Hecke matrix projection under `reduceDiamond`. -/
@[scoped simp] theorem reduceDiamond_heckeOp {q r m₁ m₂ : ℕ} (hm : m₁ ∣ m₂)
    (D : DiamondQuotient q r m₂) :
    (reduceDiamond hm D).heckeOp = D.heckeOp.map (ZMod.castHom hm (ZMod m₁)) := rfl

/-- Base automorphic vector projection under `reduceDiamond`. -/
@[scoped simp] theorem reduceDiamond_baseCyclo {q r m₁ m₂ : ℕ} (hm : m₁ ∣ m₂)
    (D : DiamondQuotient q r m₂) (j : Fin r) :
    (reduceDiamond hm D).baseCyclo j = ZMod.castHom hm (ZMod m₁) (D.baseCyclo j) := rfl

/-- Identity functoriality of `reduceDiamond` at `dvd_refl m`. -/
@[scoped simp] theorem reduceDiamond_refl {q r m : ℕ} (D : DiamondQuotient q r m) :
    reduceDiamond (dvd_refl m) D = D := by
  refine DiamondQuotient.ext (funext fun i ↦ ?_) ?_ (funext fun j ↦ ?_)
  · ext a b
    simp only [reduceDiamond_diamondGen, Matrix.map_apply, ZMod.castHom_self, RingHom.id_apply]
  · ext a b
    simp only [reduceDiamond_heckeOp, Matrix.map_apply, ZMod.castHom_self, RingHom.id_apply]
  · simp only [reduceDiamond_baseCyclo, ZMod.castHom_self, RingHom.id_apply]

/-- Transitive composition law for `reduceDiamond` along `m₁ ∣ m₂` and `m₂ ∣ m₃`. -/
theorem reduceDiamond_trans {q r m₁ m₂ m₃ : ℕ} (h₁₂ : m₁ ∣ m₂) (h₂₃ : m₂ ∣ m₃)
    (D : DiamondQuotient q r m₃) :
    reduceDiamond h₁₂ (reduceDiamond h₂₃ D) = reduceDiamond (dvd_trans h₁₂ h₂₃) D := by
  have hcomp : (ZMod.castHom h₁₂ (ZMod m₁)).comp (ZMod.castHom h₂₃ (ZMod m₂)) =
      ZMod.castHom (dvd_trans h₁₂ h₂₃) (ZMod m₁) := Subsingleton.elim _ _
  refine DiamondQuotient.ext (funext fun i ↦ ?_) ?_ (funext fun j ↦ ?_)
  · ext a b
    exact RingHom.congr_fun hcomp (D.diamondGen i a b)
  · ext a b
    exact RingHom.congr_fun hcomp (D.heckeOp a b)
  · exact RingHom.congr_fun hcomp (D.baseCyclo j)

/-- Admissibility predicate on `DiamondQuotient`: commuting operators and Hecke nonvanishing. -/
def IsAdmissibleDiamond {q r m : ℕ} (D : DiamondQuotient q r m) : Prop :=
  (∀ i j : Fin q, D.diamondGen i * D.diamondGen j = D.diamondGen j * D.diamondGen i) ∧
    (∀ i : Fin q, D.diamondGen i * D.heckeOp = D.heckeOp * D.diamondGen i) ∧
    Matrix.mulVec D.heckeOp D.baseCyclo ≠ 0

/-- **Ultrafilter Reduction Coherence**: `ultraSelect 𝒰` commutes with `reduceDiamond hm`. -/
theorem ultraSelect_reduceDiamond {q r m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (hm : m₁ ∣ m₂) (𝒰 : Ultrafilter ℕ) (seq : ℕ → DiamondQuotient q r m₂) :
    ultraSelect 𝒰 (fun N ↦ reduceDiamond hm (seq N)) =
      reduceDiamond hm (ultraSelect 𝒰 seq) := ultraSelect_comp 𝒰 (reduceDiamond hm) seq

/-- Admissibility on a `𝒰`-large level set transfers to `ultraSelect 𝒰 seq`. -/
theorem isAdmissibleDiamond_ultraSelect {q r m : ℕ} [NeZero m]
    (𝒰 : Ultrafilter ℕ) (seq : ℕ → DiamondQuotient q r m)
    (hadm : {N | IsAdmissibleDiamond (seq N)} ∈ 𝒰) :
    IsAdmissibleDiamond (ultraSelect 𝒰 seq) := ultraSelect_prop_of_mem 𝒰 seq hadm

/-- Eventual admissibility for `N ≥ M` transfers to `ultraSelect 𝒰 seq` under `IsNonprincipal`. -/
theorem isAdmissibleDiamond_ultraSelect_of_atTop {q r m : ℕ} [NeZero m]
    {𝒰 : Ultrafilter ℕ} (h𝒰 : IsNonprincipal 𝒰) (seq : ℕ → DiamondQuotient q r m) (M : ℕ)
    (hadm : ∀ N, M ≤ N → IsAdmissibleDiamond (seq N)) : IsAdmissibleDiamond (ultraSelect 𝒰 seq) :=
  isAdmissibleDiamond_ultraSelect 𝒰 seq
    (Filter.mem_of_superset (mem_Ici_of_isNonprincipal h𝒰 M) hadm)

end ArtinianPatchTables

/-! ### 4. Projective-limit patched modules over multivariate power-series rings -/

section ProjectivePatchedModule

/-- Augmentation ideal `𝔞_∞ = ker(constantCoeff)` of `S_∞ = MvPowerSeries (Fin q) O`. -/
noncomputable def powerAugIdeal (q : ℕ) (O : Type*) [CommRing O] :
    Ideal (MvPowerSeries (Fin q) O) := RingHom.ker MvPowerSeries.constantCoeff

/-- Membership in `powerAugIdeal q O` holds iff the constant coefficient vanishes. -/
@[scoped simp] theorem mem_powerAugIdeal_iff {q : ℕ} {O : Type*} [CommRing O]
    (f : MvPowerSeries (Fin q) O) :
    f ∈ powerAugIdeal q O ↔ MvPowerSeries.constantCoeff f = 0 := Iff.rfl

/-- Every diamond variable `y_i = MvPowerSeries.X i` lies in `powerAugIdeal q O`. -/
@[scoped simp] theorem var_mem_powerAugIdeal (q : ℕ) (O : Type*) [CommRing O] (i : Fin q) :
    MvPowerSeries.X i ∈ powerAugIdeal q O :=
  (mem_powerAugIdeal_iff _).mpr (MvPowerSeries.constantCoeff_X i)

/-- Surjectivity of `MvPowerSeries.constantCoeff : MvPowerSeries (Fin q) O →+* O`. -/
theorem constantCoeff_surjective (q : ℕ) (O : Type*) [CommRing O] :
    Function.Surjective (MvPowerSeries.constantCoeff : MvPowerSeries (Fin q) O →+* O) :=
  fun c ↦ ⟨MvPowerSeries.C c, MvPowerSeries.constantCoeff_C c⟩

/-- Canonical quotient isomorphism `(S_∞ ⧸ 𝔞_∞) ≃+* O` modulo the diamond variables. -/
noncomputable def powerAugEquiv (q : ℕ) (O : Type*) [CommRing O] :
    (MvPowerSeries (Fin q) O ⧸ powerAugIdeal q O) ≃+* O :=
  RingHom.quotientKerEquivOfSurjective (constantCoeff_surjective q O)

/-- Evaluation of `powerAugEquiv` on a quotient class equals `MvPowerSeries.constantCoeff`. -/
@[scoped simp] theorem powerAugEquiv_mk (q : ℕ) (O : Type*) [CommRing O]
    (f : MvPowerSeries (Fin q) O) : powerAugEquiv q O (Ideal.Quotient.mk (powerAugIdeal q O) f) =
      MvPowerSeries.constantCoeff f := rfl

/-- Inverse of `powerAugEquiv` embeds `c : O` as the class of `MvPowerSeries.C c`. -/
theorem powerAugEquiv_symm (q : ℕ) (O : Type*) [CommRing O] (c : O) : (powerAugEquiv q O).symm c =
      Ideal.Quotient.mk (powerAugIdeal q O) (MvPowerSeries.C c) := by
  apply (powerAugEquiv q O).injective
  rw [RingEquiv.apply_symm_apply, powerAugEquiv_mk, MvPowerSeries.constantCoeff_C]

/-- Projective-limit patched automorphic datum of rank `r` over `S_∞ = MvPowerSeries (Fin q) O`
with `g` formal framing matrix generators, a local Hecke matrix, and an anchor vector in `O^r`. -/
structure PatchedModule (q g r : ℕ) (O : Type*) [CommRing O] where
  /-- Matrix operators on `M_∞ = S_∞^r` representing the `g` framing variables of `R_∞`. -/
  deformGen : Fin g → Matrix (Fin r) (Fin r) (MvPowerSeries (Fin q) O)
  /-- Matrix operator on `M_∞ = S_∞^r` representing the local / spherical Hecke operator. -/
  localHecke : Matrix (Fin r) (Fin r) (MvPowerSeries (Fin q) O)
  /-- Distinguished base-level automorphic vector in `M_0 = O^r`. -/
  anchorVec : Fin r → O

/-- Extensionality for `PatchedModule`. -/
@[scoped ext] theorem PatchedModule.ext {q g r : ℕ} {O : Type*} [CommRing O]
    {P₁ P₂ : PatchedModule q g r O}
    (hd : P₁.deformGen = P₂.deformGen) (hh : P₁.localHecke = P₂.localHecke)
    (ha : P₁.anchorVec = P₂.anchorVec) : P₁ = P₂ := by
  rcases P₁ with ⟨_, _, _⟩
  rcases P₂ with ⟨_, _, _⟩
  dsimp only at hd hh ha
  rw [hd, hh, ha]

/-- `S_∞`-linear endomorphism of `M_∞` induced by the `j`-th framing generator of `P`. -/
noncomputable def patchedDeformEndo {q g r : ℕ} {O : Type*} [CommRing O]
    (P : PatchedModule q g r O) (j : Fin g) :
    (Fin r → MvPowerSeries (Fin q) O) →ₗ[MvPowerSeries (Fin q) O]
      (Fin r → MvPowerSeries (Fin q) O) := Matrix.mulVecLin (P.deformGen j)

/-- Evaluation of `patchedDeformEndo` equals `Matrix.mulVec (P.deformGen j)`. -/
@[scoped simp] theorem patchedDeformEndo_apply {q g r : ℕ} {O : Type*} [CommRing O]
    (P : PatchedModule q g r O) (j : Fin g) (m : Fin r → MvPowerSeries (Fin q) O) :
    patchedDeformEndo P j m = Matrix.mulVec (P.deformGen j) m := rfl

/-- `S_∞`-linear endomorphism of `M_∞` induced by `P.localHecke`. -/
noncomputable def patchedHeckeEndo {q g r : ℕ} {O : Type*} [CommRing O]
    (P : PatchedModule q g r O) : (Fin r → MvPowerSeries (Fin q) O) →ₗ[MvPowerSeries (Fin q) O]
      (Fin r → MvPowerSeries (Fin q) O) := Matrix.mulVecLin P.localHecke

/-- Evaluation of `patchedHeckeEndo` equals `Matrix.mulVec P.localHecke`. -/
@[scoped simp] theorem patchedHeckeEndo_apply {q g r : ℕ} {O : Type*} [CommRing O]
    (P : PatchedModule q g r O) (m : Fin r → MvPowerSeries (Fin q) O) :
    patchedHeckeEndo P m = Matrix.mulVec P.localHecke m := rfl

/-- Base-level specialization of `P.deformGen j` modulo `𝔞_∞ = (y_1, …, y_q)`. -/
noncomputable def baseDeformMat {q g r : ℕ} {O : Type*} [CommRing O]
    (P : PatchedModule q g r O) (j : Fin g) : Matrix (Fin r) (Fin r) O :=
  (P.deformGen j).map MvPowerSeries.constantCoeff

/-- Entrywise formula for `baseDeformMat`. -/
@[scoped simp] theorem baseDeformMat_apply {q g r : ℕ} {O : Type*} [CommRing O]
    (P : PatchedModule q g r O) (j : Fin g) (a b : Fin r) :
    baseDeformMat P j a b = MvPowerSeries.constantCoeff (P.deformGen j a b) := rfl

/-- Base-level specialization of `P.localHecke` modulo `𝔞_∞ = (y_1, …, y_q)`. -/
noncomputable def baseHeckeMat {q g r : ℕ} {O : Type*} [CommRing O]
    (P : PatchedModule q g r O) : Matrix (Fin r) (Fin r) O :=
  P.localHecke.map MvPowerSeries.constantCoeff

/-- Entrywise formula for `baseHeckeMat`. -/
@[scoped simp] theorem baseHeckeMat_apply {q g r : ℕ} {O : Type*} [CommRing O]
    (P : PatchedModule q g r O) (a b : Fin r) :
    baseHeckeMat P a b = MvPowerSeries.constantCoeff (P.localHecke a b) := rfl

/-- Coinvariant specialization `M_∞ →ₗ[O] M_0` applying `MvPowerSeries.constantCoeff`. -/
noncomputable def coinvariantProj (q r : ℕ) (O : Type*) [CommRing O] :
    (Fin r → MvPowerSeries (Fin q) O) →ₗ[O] (Fin r → O) where
  toFun m i := MvPowerSeries.constantCoeff (m i)
  map_add' x y := funext fun i ↦ map_add MvPowerSeries.constantCoeff (x i) (y i)
  map_smul' c x := funext fun i ↦
    (congrFun MvPowerSeries.coeff_zero_eq_constantCoeff ((c • x) i)).symm.trans
      ((map_smul (MvPowerSeries.coeff 0) c (x i)).trans
        (congrArg (c • ·) (congrFun MvPowerSeries.coeff_zero_eq_constantCoeff (x i))))

/-- Coordinatewise formula for `coinvariantProj`. -/
@[scoped simp] theorem coinvariantProj_apply (q r : ℕ) (O : Type*) [CommRing O]
    (m : Fin r → MvPowerSeries (Fin q) O) (i : Fin r) :
    coinvariantProj q r O m i = MvPowerSeries.constantCoeff (m i) := rfl

/-- Constant-power-series section `M_0 →ₗ[O] M_∞` of `coinvariantProj`. -/
noncomputable def coinvariantLift (q r : ℕ) (O : Type*) [CommRing O] :
    (Fin r → O) →ₗ[O] (Fin r → MvPowerSeries (Fin q) O) where
  toFun v i := MvPowerSeries.C (v i)
  map_add' u v := funext fun i ↦ map_add MvPowerSeries.C (u i) (v i)
  map_smul' c v := funext fun i ↦ (map_mul MvPowerSeries.C c (v i)).trans
    ((congrArg (· * MvPowerSeries.C (v i)) MvPowerSeries.algebraMap_apply.symm).trans
      (Algebra.smul_def c (MvPowerSeries.C (v i))).symm)

/-- Coordinatewise formula for `coinvariantLift`. -/
@[scoped simp] theorem coinvariantLift_apply (q r : ℕ) (O : Type*) [CommRing O]
    (v : Fin r → O) (i : Fin r) : coinvariantLift q r O v i = MvPowerSeries.C (v i) := rfl

/-- `coinvariantLift` is a right inverse to `coinvariantProj`. -/
@[scoped simp] theorem coinvariantProj_lift (q r : ℕ) (O : Type*) [CommRing O] (v : Fin r → O) :
    coinvariantProj q r O (coinvariantLift q r O v) = v := by
  funext i
  simp only [coinvariantProj_apply, coinvariantLift_apply, MvPowerSeries.constantCoeff_C]

/-- Surjectivity of `coinvariantProj : M_∞ →ₗ[O] M_0`. -/
theorem coinvariantProj_surjective (q r : ℕ) (O : Type*) [CommRing O] :
    Function.Surjective (coinvariantProj q r O) :=
  fun v ↦ ⟨coinvariantLift q r O v, coinvariantProj_lift q r O v⟩

/-- **Patched Coinvariant Kernel Identity**: `m ∈ ker(coinvariantProj q r O)` iff `m ∈ 𝔞_∞ • ⊤`. -/
theorem ker_coinvariantProj_eq (q r : ℕ) (O : Type*) [CommRing O]
    (m : Fin r → MvPowerSeries (Fin q) O) : m ∈ LinearMap.ker (coinvariantProj q r O) ↔
      m ∈ powerAugIdeal q O •
        (⊤ : Submodule (MvPowerSeries (Fin q) O) (Fin r → MvPowerSeries (Fin q) O)) := by
  constructor
  · intro hm
    have hdecomp : m = ∑ i : Fin r, m i • Pi.single i (1 : MvPowerSeries (Fin q) O) := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hdecomp]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul ?_ Submodule.mem_top
    rw [mem_powerAugIdeal_iff]
    exact congr_fun hm i
  · intro hm
    rw [LinearMap.mem_ker]
    refine Submodule.smul_induction_on hm ?_ fun x y hx hy ↦ by rw [map_add, hx, hy, add_zero]
    intro f hf v _
    funext i
    rw [Pi.zero_apply, coinvariantProj_apply, Pi.smul_apply, smul_eq_mul, map_mul,
      (mem_powerAugIdeal_iff f).mp hf, zero_mul]

/-- **Base-Level Coinvariant Descent Isomorphism** $M_\infty / \ker(\pi_0) \simeq_O M_0$. -/
noncomputable def patchedCoinvEquiv (q r : ℕ) (O : Type*) [CommRing O] :
    ((Fin r → MvPowerSeries (Fin q) O) ⧸ LinearMap.ker (coinvariantProj q r O)) ≃ₗ[O]
      (Fin r → O) :=
  LinearMap.quotKerEquivOfSurjective (coinvariantProj q r O) (coinvariantProj_surjective q r O)

/-- Evaluation of `patchedCoinvEquiv` on a quotient class equals `coinvariantProj`. -/
@[scoped simp] theorem patchedCoinvEquiv_mk (q r : ℕ) (O : Type*) [CommRing O]
    (m : Fin r → MvPowerSeries (Fin q) O) :
    patchedCoinvEquiv q r O (Submodule.Quotient.mk m) = coinvariantProj q r O m := rfl

/-- Inverse of `patchedCoinvEquiv` lifts `v ∈ M_0` via `coinvariantLift`. -/
theorem patchedCoinvEquiv_symm (q r : ℕ) (O : Type*) [CommRing O] (v : Fin r → O) :
    (patchedCoinvEquiv q r O).symm v = Submodule.Quotient.mk (coinvariantLift q r O v) := by
  apply (patchedCoinvEquiv q r O).injective
  rw [LinearEquiv.apply_symm_apply, patchedCoinvEquiv_mk, coinvariantProj_lift]

/-- **Hecke Specialization Equivariance**: `patchedHeckeEndo P` intertwines `coinvariantProj` with
`baseHeckeMat P` on `M_0`. -/
theorem coinvariantProj_patchedHecke {q g r : ℕ} {O : Type*} [CommRing O]
    (P : PatchedModule q g r O) (m : Fin r → MvPowerSeries (Fin q) O) :
    coinvariantProj q r O (patchedHeckeEndo P m) =
      Matrix.mulVec (baseHeckeMat P) (coinvariantProj q r O m) := by
  funext i
  simp only [coinvariantProj_apply, patchedHeckeEndo_apply, Matrix.mulVec, dotProduct,
    map_sum, map_mul, baseHeckeMat_apply]

/-- **Deformation Specialization Equivariance**: `patchedDeformEndo P j` intertwines
`coinvariantProj` with `baseDeformMat P j` on `M_0`. -/
theorem coinvariantProj_patchedDeform {q g r : ℕ} {O : Type*} [CommRing O]
    (P : PatchedModule q g r O) (j : Fin g) (m : Fin r → MvPowerSeries (Fin q) O) :
    coinvariantProj q r O (patchedDeformEndo P j m) =
      Matrix.mulVec (baseDeformMat P j) (coinvariantProj q r O m) := by
  funext i
  simp only [coinvariantProj_apply, patchedDeformEndo_apply, Matrix.mulVec, dotProduct,
    map_sum, map_mul, baseDeformMat_apply]

/-- Commuting `R_∞`-action predicate on `PatchedModule`: pairwise commuting framing operators,
commutativity with `localHecke`, and nonvanishing base Hecke action on `anchorVec`. -/
def IsCommutingPatch {q g r : ℕ} {O : Type*} [CommRing O] (P : PatchedModule q g r O) : Prop :=
  (∀ i j : Fin g, P.deformGen i * P.deformGen j = P.deformGen j * P.deformGen i) ∧
    (∀ j : Fin g, P.deformGen j * P.localHecke = P.localHecke * P.deformGen j) ∧
    Matrix.mulVec (baseHeckeMat P) P.anchorVec ≠ 0

/-- Under `IsCommutingPatch P`, the `S_∞`-linear framing endomorphisms pairwise commute on `M_∞`. -/
theorem patchedDeformEndo_comm {q g r : ℕ} {O : Type*} [CommRing O]
    {P : PatchedModule q g r O} (hP : IsCommutingPatch P) (i j : Fin g) :
    patchedDeformEndo P i ∘ₗ patchedDeformEndo P j =
      patchedDeformEndo P j ∘ₗ patchedDeformEndo P i := by
  refine LinearMap.ext fun m ↦ ?_
  simp only [LinearMap.comp_apply, patchedDeformEndo_apply, Matrix.mulVec_mulVec, hP.1 i j]

/-- Under `IsCommutingPatch P`, each `patchedDeformEndo P j` commutes with `patchedHeckeEndo P`. -/
theorem patchedDeform_comm_hecke {q g r : ℕ} {O : Type*} [CommRing O]
    {P : PatchedModule q g r O} (hP : IsCommutingPatch P) (j : Fin g) :
    patchedDeformEndo P j ∘ₗ patchedHeckeEndo P =
      patchedHeckeEndo P ∘ₗ patchedDeformEndo P j := by
  refine LinearMap.ext fun m ↦ ?_
  simp only [LinearMap.comp_apply, patchedDeformEndo_apply, patchedHeckeEndo_apply,
    Matrix.mulVec_mulVec, hP.2.1 j]

/-- Under `IsCommutingPatch P`, `baseDeformMat P j` and `baseHeckeMat P` commute over `O`. -/
theorem baseDeform_comm_hecke {q g r : ℕ} {O : Type*} [CommRing O]
    {P : PatchedModule q g r O} (hP : IsCommutingPatch P) (j : Fin g) :
    baseDeformMat P j * baseHeckeMat P = baseHeckeMat P * baseDeformMat P j := by
  unfold baseDeformMat baseHeckeMat
  rw [← Matrix.map_mul, ← Matrix.map_mul, hP.2.1 j]

/-- **Faithfulness of $M_\infty$ over $S_\infty$**: whenever `1 ≤ r`, `Fin r → MvPowerSeries
(Fin q) O` is faithful over `S_∞ = MvPowerSeries (Fin q) O`. -/
theorem annihilator_patchedFree_eq_bot (q : ℕ) {r : ℕ} (hr : 1 ≤ r) (O : Type*) [CommRing O] :
    Module.annihilator (MvPowerSeries (Fin q) O) (Fin r → MvPowerSeries (Fin q) O) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  rw [Module.mem_annihilator] at hf
  let i₀ : Fin r := ⟨0, hr⟩
  have h0 := congr_fun (hf (Pi.single i₀ 1)) i₀
  simpa [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul] using h0

/-- **Factorization Kernel Vanishing**: if `1 ≤ r` and the `S_∞`-module structure on `M_∞` factors
through `ι : S_∞ →+* Rinf` followed by `ρ : Rinf →+* End_{S_∞}(M_∞)`, then `ker ι = ⊥`. -/
theorem ker_factor_eq_bot {q r : ℕ} (hr : 1 ≤ r) {O Rinf : Type*} [CommRing O] [CommRing Rinf]
    (ι : MvPowerSeries (Fin q) O →+* Rinf)
    (ρ : Rinf →+* Module.End (MvPowerSeries (Fin q) O) (Fin r → MvPowerSeries (Fin q) O))
    (hfac : ∀ (s : MvPowerSeries (Fin q) O) (m : Fin r → MvPowerSeries (Fin q) O),
      ρ (ι s) m = s • m) : RingHom.ker ι = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro s hs
  rw [RingHom.mem_ker] at hs
  have hann : s ∈ Module.annihilator (MvPowerSeries (Fin q) O)
      (Fin r → MvPowerSeries (Fin q) O) := by
    rw [Module.mem_annihilator]
    intro m
    rw [← hfac s m, hs, map_zero, LinearMap.zero_apply]
  rwa [annihilator_patchedFree_eq_bot q hr O, Submodule.mem_bot] at hann

/-- **Support Injection Bound**: under the factorization hypotheses of `ker_factor_eq_bot` with
`1 ≤ r`, the composite `S_∞ →+* Rinf ↠ Rinf ⧸ ker ρ` is injective. -/
theorem injective_quotient_factor {q r : ℕ} (hr : 1 ≤ r) {O Rinf : Type*}
    [CommRing O] [CommRing Rinf] (ι : MvPowerSeries (Fin q) O →+* Rinf)
    (ρ : Rinf →+* Module.End (MvPowerSeries (Fin q) O) (Fin r → MvPowerSeries (Fin q) O))
    (hfac : ∀ (s : MvPowerSeries (Fin q) O) (m : Fin r → MvPowerSeries (Fin q) O),
      ρ (ι s) m = s • m) : Function.Injective ((Ideal.Quotient.mk (RingHom.ker ρ)).comp ι) := by
  rw [RingHom.injective_iff_ker_eq_bot, Submodule.eq_bot_iff]
  intro s hs
  rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker] at hs
  have hann : s ∈ Module.annihilator (MvPowerSeries (Fin q) O)
      (Fin r → MvPowerSeries (Fin q) O) := by
    rw [Module.mem_annihilator]
    intro m
    rw [← hfac s m, hs, LinearMap.zero_apply]
  rwa [annihilator_patchedFree_eq_bot q hr O, Submodule.mem_bot] at hann

/-- Base-level modulo-`m` Artinian specialization of `PatchedModule q q r (ZMod m)`. -/
noncomputable def modDiamond {q r : ℕ} (m : ℕ)
    (P : PatchedModule q q r (ZMod m)) : DiamondQuotient q r m where
  diamondGen := baseDeformMat P
  heckeOp := baseHeckeMat P
  baseCyclo := P.anchorVec

/-- Hecke operator of `modDiamond m P` equals `baseHeckeMat P`. -/
@[scoped simp] theorem modDiamond_heckeOp {q r : ℕ} (m : ℕ) (P : PatchedModule q q r (ZMod m)) :
    (modDiamond m P).heckeOp = baseHeckeMat P := rfl

/-- Base specialization `modDiamond m P` inherits admissibility from `IsCommutingPatch P`. -/
theorem isAdmissibleDiamond_modDiamond {q r : ℕ} (m : ℕ)
    {P : PatchedModule q q r (ZMod m)} (hP : IsCommutingPatch P) :
    IsAdmissibleDiamond (modDiamond m P) := by
  refine ⟨?_, fun i ↦ baseDeform_comm_hecke hP i, hP.2.2⟩
  intro i j
  unfold modDiamond baseDeformMat
  rw [← Matrix.map_mul, ← Matrix.map_mul, hP.1 i j]

end ProjectivePatchedModule

/-! ### 5. Concrete non-diagonal higher-rank ($d = 2, 3$, $p = 3, 5$) ground patching towers -/

section ConcreteGroundSystems

/-- Commutativity of `c₁ • 1 + d₁ • A` and `c₂ • 1 + d₂ • A` over any commutative ring `S`. -/
private theorem matrix_lin_comm {r : ℕ} {S : Type*} [CommRing S]
    (A : Matrix (Fin r) (Fin r) S) (c₁ d₁ c₂ d₂ : S) :
    (c₁ • (1 : Matrix (Fin r) (Fin r) S) + d₁ • A) * (c₂ • 1 + d₂ • A) =
      (c₂ • 1 + d₂ • A) * (c₁ • 1 + d₁ • A) := by
  simp only [add_mul, mul_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    smul_add, mul_one, one_mul, smul_smul]
  rw [mul_comm c₂ c₁, mul_comm c₂ d₁, mul_comm d₂ c₁, mul_comm d₂ d₁]
  abel

/-- Commutativity of `c₁ • 1 + d₁ • A` and `c₂ • 1 + d₂ • (A * A)` over any commutative ring `S`. -/
private theorem matrix_lin_sq_comm {r : ℕ} {S : Type*} [CommRing S]
    (A : Matrix (Fin r) (Fin r) S) (c₁ d₁ c₂ d₂ : S) :
    (c₁ • (1 : Matrix (Fin r) (Fin r) S) + d₁ • A) * (c₂ • 1 + d₂ • (A * A)) =
      (c₂ • 1 + d₂ • (A * A)) * (c₁ • 1 + d₁ • A) := by
  simp only [add_mul, mul_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    smul_add, mul_one, one_mul, smul_smul, mul_assoc]
  rw [mul_comm c₂ c₁, mul_comm c₂ d₁, mul_comm d₂ c₁, mul_comm d₂ d₁]
  abel

/-- Applying `MvPowerSeries.constantCoeff` entrywise commutes with matrix linear combinations. -/
private theorem map_constantCoeff_lin {q r : ℕ} {O : Type*} [CommRing O]
    (c d : MvPowerSeries (Fin q) O) (M : Matrix (Fin r) (Fin r) (MvPowerSeries (Fin q) O)) :
    (c • (1 : Matrix (Fin r) (Fin r) (MvPowerSeries (Fin q) O)) + d • M).map
        MvPowerSeries.constantCoeff =
      MvPowerSeries.constantCoeff c • (1 : Matrix (Fin r) (Fin r) O) +
        MvPowerSeries.constantCoeff d • M.map MvPowerSeries.constantCoeff := by
  ext a b
  rw [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, Matrix.map_apply]
  by_cases hab : a = b
  · subst hab
    rw [Matrix.one_apply_eq, Matrix.one_apply_eq, map_one]
  · rw [Matrix.one_apply_ne hab, Matrix.one_apply_ne hab, map_zero]

/-- Non-diagonal unimodular $3 \times 3$ matrix over `ZMod 9` generating the $U(3)$ ground tower. -/
def shearMatMod9 : Matrix (Fin 3) (Fin 3) (ZMod 9) :=
  Matrix.of ![![1, 2, 0], ![0, 2, 1], ![1, 0, 4]]

/-- Unimodularity `Matrix.det shearMatMod9 = 1` over `ZMod 9`. -/
theorem shearMatMod9_det : Matrix.det shearMatMod9 = 1 := by
  rw [Matrix.det_fin_three]
  rfl

/-- Concrete rank-$3$, $2$-prime ($q = 2, r = 3, m = 9$) non-diagonal Artinian patching datum. -/
def diamondMod9 : DiamondQuotient 2 3 9 where
  diamondGen :=
    ![(1 : ZMod 9) • (1 : Matrix (Fin 3) (Fin 3) (ZMod 9)) + (3 : ZMod 9) • shearMatMod9,
      (1 : ZMod 9) • (1 : Matrix (Fin 3) (Fin 3) (ZMod 9)) +
        (3 : ZMod 9) • (shearMatMod9 * shearMatMod9)]
  heckeOp := (2 : ZMod 9) • (1 : Matrix (Fin 3) (Fin 3) (ZMod 9)) + (1 : ZMod 9) • shearMatMod9
  baseCyclo := ![2, 3, 1]

/-- Ground admissibility theorem for the rank-$3$ mod-$9$ datum `diamondMod9`. -/
theorem isAdmissibleDiamond_mod9 : IsAdmissibleDiamond diamondMod9 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i
    · fin_cases j
      · rfl
      · exact matrix_lin_sq_comm shearMatMod9 1 3 1 3
    · fin_cases j
      · exact (matrix_lin_sq_comm shearMatMod9 1 3 1 3).symm
      · rfl
  · intro i
    fin_cases i
    · exact matrix_lin_comm shearMatMod9 1 3 2 1
    · exact (matrix_lin_sq_comm shearMatMod9 2 1 1 3).symm
  · intro hzero
    have h0 : Matrix.mulVec diamondMod9.heckeOp diamondMod9.baseCyclo 0 = 0 := congr_fun hzero 0
    have hval : Matrix.mulVec diamondMod9.heckeOp diamondMod9.baseCyclo 0 = 3 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rfl
    rw [hval] at h0
    have hv : (3 : ZMod 9).val = (0 : ZMod 9).val := congrArg ZMod.val h0
    change 3 = 0 at hv
    omega

/-- Explicit off-diagonal entries and Hecke evaluation of `diamondMod9`. -/
theorem diamondMod9_fields : diamondMod9.diamondGen 0 0 1 = 6 ∧ diamondMod9.diamondGen 1 0 2 = 6 ∧
      Matrix.mulVec diamondMod9.heckeOp diamondMod9.baseCyclo = ![3, 4, 8] := by
  refine ⟨rfl, rfl, funext fun i ↦ ?_⟩
  fin_cases i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rfl
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rfl
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rfl

/-- Modulo-$3$ congruence of `diamondMod9`: unipotent diamond operators reduce to `1` mod `3`. -/
theorem reduceDiamond_mod9_to_mod3 :
    (reduceDiamond (⟨3, rfl⟩ : 3 ∣ 9) diamondMod9).diamondGen 0 = 1 ∧
      (reduceDiamond (⟨3, rfl⟩ : 3 ∣ 9) diamondMod9).baseCyclo = ![2, 0, 1] := by
  constructor
  · ext a b
    dsimp only [reduceDiamond, diamondMod9, cons_val_zero]
    rw [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul, one_mul, map_add, map_mul]
    have h3 : ZMod.castHom (⟨3, rfl⟩ : 3 ∣ 9) (ZMod 3) 3 = 0 := rfl
    rw [h3, zero_mul, add_zero]
    by_cases hab : a = b
    · subst hab
      rw [Matrix.one_apply_eq, Matrix.one_apply_eq, map_one]
    · rw [Matrix.one_apply_ne hab, Matrix.one_apply_ne hab, map_zero]
  · funext j
    fin_cases j
    · rfl
    · rfl
    · rfl

/-- Non-diagonal unimodular $2 \times 2$ matrix over `ZMod 25` for the $p = 5$ ground tower. -/
def shearMatMod25 : Matrix (Fin 2) (Fin 2) (ZMod 25) := Matrix.of ![![1, 2], ![3, 7]]

/-- Unimodularity `Matrix.det shearMatMod25 = 1` over `ZMod 25`. -/
theorem shearMatMod25_det : Matrix.det shearMatMod25 = 1 := by
  rw [Matrix.det_fin_two]
  rfl

/-- Concrete rank-$2$, $3$-prime ($q = 3, r = 2, m = 25$) non-diagonal Artinian patching datum. -/
def diamondMod25 : DiamondQuotient 3 2 25 where
  diamondGen :=
    ![(1 : ZMod 25) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 25)) + (5 : ZMod 25) • shearMatMod25,
      (1 : ZMod 25) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 25)) +
        (5 : ZMod 25) • (shearMatMod25 * shearMatMod25),
      (1 : ZMod 25) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 25)) + (10 : ZMod 25) • shearMatMod25]
  heckeOp := (3 : ZMod 25) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 25)) + (1 : ZMod 25) • shearMatMod25
  baseCyclo := ![2, 3]

/-- Ground admissibility theorem for the rank-$2$ mod-$25$ datum `diamondMod25`. -/
theorem isAdmissibleDiamond_mod25 : IsAdmissibleDiamond diamondMod25 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i
    · fin_cases j
      · rfl
      · exact matrix_lin_sq_comm shearMatMod25 1 5 1 5
      · exact matrix_lin_comm shearMatMod25 1 5 1 10
    · fin_cases j
      · exact (matrix_lin_sq_comm shearMatMod25 1 5 1 5).symm
      · rfl
      · exact (matrix_lin_sq_comm shearMatMod25 1 10 1 5).symm
    · fin_cases j
      · exact matrix_lin_comm shearMatMod25 1 10 1 5
      · exact matrix_lin_sq_comm shearMatMod25 1 10 1 5
      · rfl
  · intro i
    fin_cases i
    · exact matrix_lin_comm shearMatMod25 1 5 3 1
    · exact (matrix_lin_sq_comm shearMatMod25 3 1 1 5).symm
    · exact matrix_lin_comm shearMatMod25 1 10 3 1
  · intro hzero
    have h0 : Matrix.mulVec diamondMod25.heckeOp diamondMod25.baseCyclo 0 = 0 := congr_fun hzero 0
    have hval : Matrix.mulVec diamondMod25.heckeOp diamondMod25.baseCyclo 0 = 14 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rfl
    rw [hval] at h0
    have hv : (14 : ZMod 25).val = (0 : ZMod 25).val := congrArg ZMod.val h0
    change 14 = 0 at hv
    omega

/-- Explicit entries and Hecke action of `diamondMod25`. -/
theorem diamondMod25_fields : diamondMod25.diamondGen 0 0 1 = 10 ∧
      diamondMod25.diamondGen 1 0 0 = 11 ∧
      Matrix.mulVec diamondMod25.heckeOp diamondMod25.baseCyclo = ![14, 11] := by
  refine ⟨rfl, rfl, funext fun i ↦ ?_⟩
  fin_cases i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rfl
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rfl

/-- Constant-power-series lift of `shearMatMod9` over `MvPowerSeries (Fin 2) (ZMod 9)`. -/
noncomputable def liftMatMod9 : Matrix (Fin 3) (Fin 3) (MvPowerSeries (Fin 2) (ZMod 9)) :=
  Matrix.map shearMatMod9 MvPowerSeries.C

/-- Applying `constantCoeff` entrywise to `liftMatMod9` recovers `shearMatMod9`. -/
@[scoped simp] theorem constantCoeff_liftMatMod9 :
    Matrix.map liftMatMod9 MvPowerSeries.constantCoeff = shearMatMod9 := by
  ext a b
  simp only [liftMatMod9, Matrix.map_apply, MvPowerSeries.constantCoeff_C]

/-- Concrete rank-$3$ projective-limit `PatchedModule` over `MvPowerSeries (Fin 2) (ZMod 9)`. -/
noncomputable def patchedMod9 : PatchedModule 2 2 3 (ZMod 9) where
  deformGen :=
    ![(1 : MvPowerSeries (Fin 2) (ZMod 9)) • 1 +
        (MvPowerSeries.C 3 + (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod 9))) • liftMatMod9,
      (1 : MvPowerSeries (Fin 2) (ZMod 9)) • 1 +
        (MvPowerSeries.C 3 + (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod 9))) •
          (liftMatMod9 * liftMatMod9)]
  localHecke := (MvPowerSeries.C 2 : MvPowerSeries (Fin 2) (ZMod 9)) • 1 +
    ((1 : MvPowerSeries (Fin 2) (ZMod 9)) + MvPowerSeries.X 0 + MvPowerSeries.X 1) • liftMatMod9
  anchorVec := ![2, 3, 1]

/-- Base-level specialization of `patchedMod9` recovers `diamondMod9` identically. -/
theorem modDiamond_patchedMod9 : modDiamond 9 patchedMod9 = diamondMod9 := by
  refine DiamondQuotient.ext ?_ ?_ rfl
  · funext i
    fin_cases i
    · change (patchedMod9.deformGen 0).map MvPowerSeries.constantCoeff = diamondMod9.diamondGen 0
      dsimp only [patchedMod9, diamondMod9, cons_val_zero]
      rw [map_constantCoeff_lin, map_one, map_add, MvPowerSeries.constantCoeff_C,
        MvPowerSeries.constantCoeff_X, add_zero, constantCoeff_liftMatMod9]
    · change (patchedMod9.deformGen 1).map MvPowerSeries.constantCoeff = diamondMod9.diamondGen 1
      dsimp only [patchedMod9, diamondMod9, cons_val_one, cons_val_fin_one, cons_val_zero]
      rw [map_constantCoeff_lin, map_one, map_add, MvPowerSeries.constantCoeff_C,
        MvPowerSeries.constantCoeff_X, add_zero, Matrix.map_mul, constantCoeff_liftMatMod9]
  · change patchedMod9.localHecke.map MvPowerSeries.constantCoeff = diamondMod9.heckeOp
    dsimp only [patchedMod9, diamondMod9]
    rw [map_constantCoeff_lin, MvPowerSeries.constantCoeff_C, map_add, map_add, map_one,
      MvPowerSeries.constantCoeff_X, MvPowerSeries.constantCoeff_X, add_zero, add_zero,
      constantCoeff_liftMatMod9]

/-- Ground commutativity and base nonvanishing theorem for `patchedMod9`. -/
theorem isCommutingPatch_mod9 : IsCommutingPatch patchedMod9 := by
  let y₀ : MvPowerSeries (Fin 2) (ZMod 9) := MvPowerSeries.X 0
  let y₁ : MvPowerSeries (Fin 2) (ZMod 9) := MvPowerSeries.X 1
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i
    · fin_cases j
      · rfl
      · dsimp only [patchedMod9, cons_val_zero, cons_val_one, cons_val_fin_one]
        exact matrix_lin_sq_comm liftMatMod9 1 (MvPowerSeries.C 3 + y₀) 1 (MvPowerSeries.C 3 + y₁)
    · fin_cases j
      · dsimp only [patchedMod9, cons_val_zero, cons_val_one, cons_val_fin_one]
        exact (matrix_lin_sq_comm liftMatMod9 1 (MvPowerSeries.C 3 + y₀) 1
          (MvPowerSeries.C 3 + y₁)).symm
      · rfl
  · intro j
    fin_cases j
    · dsimp only [patchedMod9, cons_val_zero]
      exact matrix_lin_comm liftMatMod9 1 (MvPowerSeries.C 3 + y₀) (MvPowerSeries.C 2)
        (1 + y₀ + y₁)
    · dsimp only [patchedMod9, cons_val_one, cons_val_fin_one, cons_val_zero]
      exact (matrix_lin_sq_comm liftMatMod9 (MvPowerSeries.C 2) (1 + y₀ + y₁) 1
        (MvPowerSeries.C 3 + y₁)).symm
  · have hbase : baseHeckeMat patchedMod9 = diamondMod9.heckeOp :=
      congrArg DiamondQuotient.heckeOp modDiamond_patchedMod9
    rw [hbase]
    exact isAdmissibleDiamond_mod9.2.2

/-- Explicit linear power-series coefficient and base specialization of `patchedMod9`. -/
theorem patchedMod9_specialization : baseHeckeMat patchedMod9 = diamondMod9.heckeOp ∧
      patchedMod9.anchorVec = diamondMod9.baseCyclo ∧
      MvPowerSeries.coeff (Finsupp.single 0 1) (patchedMod9.deformGen 0 0 1) = 2 := by
  refine ⟨congrArg DiamondQuotient.heckeOp modDiamond_patchedMod9, rfl, ?_⟩
  have h01 : (0 : Fin 3) ≠ 1 := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  have hentry : patchedMod9.deformGen 0 0 1 =
      ((MvPowerSeries.C (3 : ZMod 9) : MvPowerSeries (Fin 2) (ZMod 9)) +
        MvPowerSeries.X (0 : Fin 2)) * MvPowerSeries.C (2 : ZMod 9) := by
    dsimp only [patchedMod9, cons_val_zero]
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_ne h01,
      smul_zero, zero_add, smul_eq_mul]
    rfl
  rw [hentry, add_mul, map_add, ← map_mul]
  simp only [MvPowerSeries.coeff_C, Finsupp.single_eq_zero, one_ne_zero, ↓reduceIte, zero_add]
  have hX : (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) (ZMod 9)) *
      MvPowerSeries.C (2 : ZMod 9) = (2 : ZMod 9) • MvPowerSeries.X (0 : Fin 2) := by
    rw [Algebra.smul_def, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, mul_comm]
  rw [hX, LinearMap.map_smul]
  simp only [MvPowerSeries.coeff_X, ↓reduceIte, smul_eq_mul, mul_one]

/-- Constant-power-series lift of `shearMatMod25` over `MvPowerSeries (Fin 3) (ZMod 25)`. -/
noncomputable def liftMatMod25 : Matrix (Fin 2) (Fin 2) (MvPowerSeries (Fin 3) (ZMod 25)) :=
  Matrix.map shearMatMod25 MvPowerSeries.C

/-- Applying `constantCoeff` entrywise to `liftMatMod25` recovers `shearMatMod25`. -/
@[scoped simp] theorem constantCoeff_liftMatMod25 :
    Matrix.map liftMatMod25 MvPowerSeries.constantCoeff = shearMatMod25 := by
  ext a b
  simp only [liftMatMod25, Matrix.map_apply, MvPowerSeries.constantCoeff_C]

/-- Concrete rank-$2$ projective-limit `PatchedModule` over `MvPowerSeries (Fin 3) (ZMod 25)`. -/
noncomputable def patchedMod25 : PatchedModule 3 2 2 (ZMod 25) where
  deformGen :=
    ![(1 : MvPowerSeries (Fin 3) (ZMod 25)) • 1 +
        (MvPowerSeries.C 5 + (MvPowerSeries.X 0 : MvPowerSeries (Fin 3) (ZMod 25)) +
          MvPowerSeries.X 2) • liftMatMod25,
      (1 : MvPowerSeries (Fin 3) (ZMod 25)) • 1 +
        (MvPowerSeries.C 5 + (MvPowerSeries.X 1 : MvPowerSeries (Fin 3) (ZMod 25))) •
          (liftMatMod25 * liftMatMod25)]
  localHecke := (MvPowerSeries.C 3 : MvPowerSeries (Fin 3) (ZMod 25)) • 1 +
    ((1 : MvPowerSeries (Fin 3) (ZMod 25)) + MvPowerSeries.X 2) • liftMatMod25
  anchorVec := ![2, 3]

/-- Base Hecke specialization of `patchedMod25` equals `diamondMod25.heckeOp`. -/
theorem baseHecke_patchedMod25 : baseHeckeMat patchedMod25 = diamondMod25.heckeOp := by
  change patchedMod25.localHecke.map MvPowerSeries.constantCoeff = diamondMod25.heckeOp
  dsimp only [patchedMod25, diamondMod25]
  rw [map_constantCoeff_lin, MvPowerSeries.constantCoeff_C, map_add, map_one,
    MvPowerSeries.constantCoeff_X, add_zero, constantCoeff_liftMatMod25]

/-- Ground commutativity and base nonvanishing theorem for `patchedMod25`. -/
theorem isCommutingPatch_mod25 : IsCommutingPatch patchedMod25 := by
  let y₀ : MvPowerSeries (Fin 3) (ZMod 25) := MvPowerSeries.X 0
  let y₁ : MvPowerSeries (Fin 3) (ZMod 25) := MvPowerSeries.X 1
  let y₂ : MvPowerSeries (Fin 3) (ZMod 25) := MvPowerSeries.X 2
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i
    · fin_cases j
      · rfl
      · dsimp only [patchedMod25, cons_val_zero, cons_val_one, cons_val_fin_one]
        exact matrix_lin_sq_comm liftMatMod25 1 (MvPowerSeries.C 5 + y₀ + y₂) 1
          (MvPowerSeries.C 5 + y₁)
    · fin_cases j
      · dsimp only [patchedMod25, cons_val_zero, cons_val_one, cons_val_fin_one]
        exact (matrix_lin_sq_comm liftMatMod25 1 (MvPowerSeries.C 5 + y₀ + y₂) 1
          (MvPowerSeries.C 5 + y₁)).symm
      · rfl
  · intro j
    fin_cases j
    · dsimp only [patchedMod25, cons_val_zero]
      exact matrix_lin_comm liftMatMod25 1 (MvPowerSeries.C 5 + y₀ + y₂) (MvPowerSeries.C 3)
        (1 + y₂)
    · dsimp only [patchedMod25, cons_val_one, cons_val_fin_one, cons_val_zero]
      exact (matrix_lin_sq_comm liftMatMod25 (MvPowerSeries.C 3) (1 + y₂) 1
        (MvPowerSeries.C 5 + y₁)).symm
  · rw [baseHecke_patchedMod25]
    exact isAdmissibleDiamond_mod25.2.2

/-- Explicit degree-$1$ variable coefficient and base specialization of `patchedMod25`. -/
theorem patchedMod25_specialization : baseHeckeMat patchedMod25 = diamondMod25.heckeOp ∧
      patchedMod25.anchorVec = diamondMod25.baseCyclo ∧
      MvPowerSeries.coeff (Finsupp.single 2 1) (patchedMod25.localHecke 1 0) = 3 := by
  refine ⟨baseHecke_patchedMod25, rfl, ?_⟩
  have h10 : (1 : Fin 2) ≠ 0 := fun h ↦ Nat.succ_ne_zero 0 (congrArg Fin.val h)
  have hentry : patchedMod25.localHecke 1 0 =
      ((1 : MvPowerSeries (Fin 3) (ZMod 25)) + MvPowerSeries.X (2 : Fin 3)) *
        MvPowerSeries.C (3 : ZMod 25) := by
    dsimp only [patchedMod25]
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_ne h10,
      smul_zero, zero_add, smul_eq_mul]
    rfl
  rw [hentry, add_mul, one_mul, map_add]
  simp only [MvPowerSeries.coeff_C, Finsupp.single_eq_zero, one_ne_zero, ↓reduceIte, zero_add]
  have hX : (MvPowerSeries.X (2 : Fin 3) : MvPowerSeries (Fin 3) (ZMod 25)) *
      MvPowerSeries.C (3 : ZMod 25) = (3 : ZMod 25) • MvPowerSeries.X (2 : Fin 3) := by
    rw [Algebra.smul_def, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, mul_comm]
  rw [hX, LinearMap.map_smul]
  simp only [MvPowerSeries.coeff_X, ↓reduceIte, smul_eq_mul, mul_one]

end ConcreteGroundSystems

/-! ### 6. Hypothesis-sharpness counterexamples -/

section SharpnessCounterexamples

/-- Alternating mod-$2$ table sequence `n ↦ (n : ZMod 2)` testing ultrafilter maximality. -/
def parityTable (n : ℕ) : ZMod 2 := (n : ZMod 2)

/-- Even indices map to `0` under `parityTable`. -/
@[scoped simp] theorem parityTable_two_mul (k : ℕ) : parityTable (2 * k) = 0 := by
  unfold parityTable
  rw [Nat.cast_mul]
  have h20 : ((2 : ℕ) : ZMod 2) = 0 := rfl
  rw [h20, zero_mul]

/-- Odd indices map to `1` under `parityTable`. -/
@[scoped simp] theorem parityTable_two_mul_add_one (k : ℕ) : parityTable (2 * k + 1) = 1 := by
  unfold parityTable
  rw [Nat.cast_add, Nat.cast_one]
  change parityTable (2 * k) + 1 = 1
  rw [parityTable_two_mul, zero_add]

/-- **Sharpness 1 (Ultrafilter Maximality)**: unlike `existsUnique_fiberSet_mem` for ultrafilters,
the bare cofinite filter `Filter.cofinite : Filter ℕ` has NO stabilizing value for `parityTable`. -/
theorem sharpness_cofinite_no_table_stabilization :
    (∀ a : ZMod 2, fiberSet parityTable a ∉ (Filter.cofinite : Filter ℕ)) ∧
      ¬ ∃ a : ZMod 2, fiberSet parityTable a ∈ (Filter.cofinite : Filter ℕ) := by
  have hno : ∀ a : ZMod 2, fiberSet parityTable a ∉ (Filter.cofinite : Filter ℕ) := by
    intro a hmem
    rw [Filter.mem_cofinite] at hmem
    have hlt : a.val < 2 := ZMod.val_lt a
    by_cases ha0 : a.val = 0
    · have ha : a = 0 := ZMod.val_injective 2 ha0
      subst ha
      refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k + 1) ?_ ?_ hmem
      · intro k₁ k₂ hk
        dsimp only at hk
        omega
      · intro k hk
        rw [mem_fiberSet, parityTable_two_mul_add_one] at hk
        have hv : (1 : ZMod 2).val = (0 : ZMod 2).val := congrArg ZMod.val hk
        change 1 = 0 at hv
        omega
    · have ha1 : a.val = 1 := by omega
      have ha : a = 1 := ZMod.val_injective 2 ha1
      subst ha
      refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k) ?_ ?_ hmem
      · intro k₁ k₂ hk
        dsimp only at hk
        omega
      · intro k hk
        rw [mem_fiberSet, parityTable_two_mul] at hk
        have hv : (0 : ZMod 2).val = (1 : ZMod 2).val := congrArg ZMod.val hk
        change 0 = 1 at hv
        omega
  exact ⟨hno, fun ⟨a, ha⟩ ↦ hno a ha⟩

/-- Patching sequence in `DiamondQuotient 2 3 9` equal to `diamondMod9` away from `N₀`. -/
def spikeDiamondSeq (N₀ N : ℕ) : DiamondQuotient 2 3 9 :=
  if N = N₀ then { diamondMod9 with baseCyclo := ![4, 1, 2] } else diamondMod9

/-- At the perturbed index `N₀`, `spikeDiamondSeq` evaluates to `![4, 1, 2]` on `baseCyclo`. -/
@[scoped simp] theorem spikeDiamondSeq_self (N₀ : ℕ) :
    (spikeDiamondSeq N₀ N₀).baseCyclo = ![4, 1, 2] := by
  simp only [spikeDiamondSeq, ↓reduceIte]

/-- Away from `N₀`, `spikeDiamondSeq N₀ N` equals `diamondMod9`. -/
theorem spikeDiamondSeq_of_ne {N₀ N : ℕ} (hne : N ≠ N₀) : spikeDiamondSeq N₀ N = diamondMod9 := by
  simp only [spikeDiamondSeq, hne, ↓reduceIte]

/-- **Sharpness 2 (Non-Principal vs Principal Ultrafilter)**: `pure N₀` is not non-principal and
selects the transient defect at `N₀`, strictly disagreeing with `ultraSelect 𝒰`. -/
theorem sharpness_principal_ultrafilter_transient (N₀ : ℕ)
    {𝒰 : Ultrafilter ℕ} (h𝒰 : IsNonprincipal 𝒰) :
    ultraSelect 𝒰 (spikeDiamondSeq N₀) = diamondMod9 ∧
      ¬ IsNonprincipal (pure N₀ : Ultrafilter ℕ) ∧
      ultraSelect (pure N₀ : Ultrafilter ℕ) (spikeDiamondSeq N₀) ≠
        ultraSelect 𝒰 (spikeDiamondSeq N₀) := by
  have hasymp : ultraSelect 𝒰 (spikeDiamondSeq N₀) = diamondMod9 := by
    rw [← ultraSelect_const 𝒰 diamondMod9]
    exact ultraSelect_eq_of_eq_from h𝒰 (N₀ + 1) fun n hn ↦ spikeDiamondSeq_of_ne (by omega)
  refine ⟨hasymp, ?_, ?_⟩
  · intro hnp
    have hmem : ({N₀} : Set ℕ) ∈ (pure N₀ : Ultrafilter ℕ) := Set.mem_singleton N₀
    exact not_mem_singleton_of_isNonprincipal hnp N₀ hmem
  · rw [ultraSelect_pure, hasymp]
    intro heq
    have h0 := congr_fun (congrArg DiamondQuotient.baseCyclo heq) 0
    rw [spikeDiamondSeq_self] at h0
    have hv : (4 : ZMod 9).val = (2 : ZMod 9).val := congrArg ZMod.val h0
    change 4 = 2 at hv
    omega

/-- **Sharpness 3 (Neatness Hypothesis for $S_N$-Freeness)**: when a nontrivial finite isotropy
group `Δ = Multiplicative (ZMod 3)` fixes `S_N ⧸ diamondIdeal`, no nonempty `S_N`-basis exists. -/
theorem sharpness_nonneat_stabilizer_not_free {ι : Type*} [Nonempty ι] : Module.annihilator
        (MonoidAlgebra (ZMod 9) (Multiplicative (ZMod 3)))
        (MonoidAlgebra (ZMod 9) (Multiplicative (ZMod 3)) ⧸
          diamondIdeal (ZMod 9) (Multiplicative (ZMod 3))) ≠ ⊥ ∧ IsEmpty (Module.Basis ι
        (MonoidAlgebra (ZMod 9) (Multiplicative (ZMod 3)))
        (MonoidAlgebra (ZMod 9) (Multiplicative (ZMod 3)) ⧸
          diamondIdeal (ZMod 9) (Multiplicative (ZMod 3)))) := by
  let S := MonoidAlgebra (ZMod 9) (Multiplicative (ZMod 3))
  let I := diamondIdeal (ZMod 9) (Multiplicative (ZMod 3))
  let δ : Multiplicative (ZMod 3) := Multiplicative.ofAdd (1 : ZMod 3)
  let g : S := MonoidAlgebra.single δ (1 : ZMod 9) - 1
  have hg_ne : g ≠ 0 := by
    intro h0
    have h1 : g.coeff δ = 0 := by
      rw [h0]
      rfl
    have hδ : δ ≠ (1 : Multiplicative (ZMod 3)) := by
      intro heq
      have hadd : (1 : ZMod 3).val = (0 : ZMod 3).val :=
        congrArg ZMod.val (congrArg Multiplicative.toAdd heq)
      change 1 = 0 at hadd
      omega
    dsimp only [g] at h1
    rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hδ, sub_zero] at h1
    have hv : (1 : ZMod 9).val = (0 : ZMod 9).val := congrArg ZMod.val h1
    change 1 = 0 at hv
    omega
  have hg_ann : g ∈ Module.annihilator S (S ⧸ I) := by
    rw [Module.mem_annihilator]
    intro q
    rcases Ideal.Quotient.mk_surjective q with ⟨x, rfl⟩
    change Ideal.Quotient.mk _ (g * x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right x _
      (single_sub_one_mem_diamondIdeal (ZMod 9) (Multiplicative (ZMod 3)) δ)
  have hann_ne : Module.annihilator S (S ⧸ I) ≠ ⊥ := by
    intro hbot
    rw [hbot, Submodule.mem_bot] at hg_ann
    exact hg_ne hg_ann
  refine ⟨hann_ne, ⟨fun b ↦ ?_⟩⟩
  rcases ‹Nonempty ι› with ⟨i₀⟩
  have hrepr : b.repr (g • b i₀) i₀ = 0 := by
    rw [Module.mem_annihilator.mp hg_ann (b i₀), map_zero, Finsupp.coe_zero, Pi.zero_apply]
  rw [map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_same] at hrepr
  exact hg_ne hrepr

/-- **Sharpness 4 (Positive Rank `1 ≤ r` for Faithfulness)**: on `(⊥ : Submodule S_∞ M_∞)` inside
`Fin 3 → MvPowerSeries (Fin 2) (ZMod 9)`, the `S_∞`-annihilator is `⊤ ≠ ⊥`. -/
theorem sharpness_zero_subspace_not_faithful : Module.annihilator (MvPowerSeries (Fin 2) (ZMod 9))
        (⊥ : Submodule (MvPowerSeries (Fin 2) (ZMod 9))
          (Fin 3 → MvPowerSeries (Fin 2) (ZMod 9))) = ⊤ ∧
      Module.annihilator (MvPowerSeries (Fin 2) (ZMod 9))
        (⊥ : Submodule (MvPowerSeries (Fin 2) (ZMod 9))
          (Fin 3 → MvPowerSeries (Fin 2) (ZMod 9))) ≠ ⊥ := by
  let S := MvPowerSeries (Fin 2) (ZMod 9)
  have htop : Module.annihilator S (⊥ : Submodule S (Fin 3 → S)) = ⊤ := by
    rw [Ideal.eq_top_iff_one, Module.mem_annihilator]
    exact fun _ ↦ Subsingleton.elim _ _
  refine ⟨htop, fun hbot ↦ ?_⟩
  rw [htop] at hbot
  have h1 : (1 : S) ∈ (⊥ : Ideal S) := hbot ▸ Submodule.mem_top
  rw [Submodule.mem_bot] at h1
  have hc : MvPowerSeries.constantCoeff (1 : S) = MvPowerSeries.constantCoeff (0 : S) :=
    congrArg _ h1
  rw [map_one, map_zero] at hc
  have hv : (1 : ZMod 9).val = (0 : ZMod 9).val := congrArg ZMod.val hc
  change 1 = 0 at hv
  omega

/-- **Sharpness 5 (Necessity of Multi-Level Patching)**: the unpatched single-level quotient
`S_∞ ⧸ powerAugIdeal 2 (ZMod 9)` is annihilated by `y_0 ≠ 0`, so its annihilator is nonzero. -/
theorem sharpness_unpatched_quotient_not_faithful : MvPowerSeries.X (0 : Fin 2) ∈
        Module.annihilator (MvPowerSeries (Fin 2) (ZMod 9))
          (MvPowerSeries (Fin 2) (ZMod 9) ⧸ powerAugIdeal 2 (ZMod 9)) ∧
      Module.annihilator (MvPowerSeries (Fin 2) (ZMod 9))
        (MvPowerSeries (Fin 2) (ZMod 9) ⧸ powerAugIdeal 2 (ZMod 9)) ≠ ⊥ := by
  let S := MvPowerSeries (Fin 2) (ZMod 9)
  have hmem : MvPowerSeries.X (0 : Fin 2) ∈
      Module.annihilator S (S ⧸ powerAugIdeal 2 (ZMod 9)) := by
    rw [Module.mem_annihilator]
    intro q
    rcases Ideal.Quotient.mk_surjective q with ⟨f, rfl⟩
    change Ideal.Quotient.mk _ (MvPowerSeries.X 0 * f) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right f _ (var_mem_powerAugIdeal 2 (ZMod 9) 0)
  refine ⟨hmem, fun hbot ↦ ?_⟩
  rw [hbot, Submodule.mem_bot] at hmem
  have hcoeff : MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1)
      (MvPowerSeries.X (0 : Fin 2) : S) = 0 := by
    rw [hmem, map_zero]
  simp only [MvPowerSeries.coeff_X, ↓reduceIte] at hcoeff
  have hv : (1 : ZMod 9).val = (0 : ZMod 9).val := congrArg ZMod.val hcoeff
  change 1 = 0 at hv
  omega

end SharpnessCounterexamples

end NumberTheory.GaloisDeformation.UltrafilterPatch

end
