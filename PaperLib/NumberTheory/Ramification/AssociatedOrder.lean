module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Galois.NormalBasis
public import Mathlib.RingTheory.Trace.Defs

import Mathlib.RingTheory.Trace.Basic

/-!
# Associated Orders and Integral Normal Basis Generators over Group Algebras

This module develops integral normal basis generators of $A$-submodules $M \subseteq L$, the
canonical $K$-algebra action $K[\mathrm{Gal}(L/K)] \to \mathrm{End}_K(L)$ and its finite Galois
trace evaluation on uniform group-algebra sums, $A$-linear evaluation maps, the associated order
$\mathfrak{A}_M \subseteq K[\mathrm{Gal}(L/K)]$ of an $A$-submodule $M \subseteq L$ (and
$\mathfrak{A}_{B/A}$ of an $A$-subalgebra $B \subseteq L$), associated order generators, the bridge
showing that every integral normal basis generator of a $\mathrm{Gal}(L/K)$-stable submodule
generates it over $\mathfrak{A}_M$, and finite Galois normal basis realizations including concrete
positive and negative non-vacuity witnesses on $\mathbb{F}_4 / \mathbb{F}_2$.

## Main declarations

- `Algebra.IsIntegralNormalBasisGenerator`, `Algebra.isIntegralNormalBasisGenerator_def`,
  `Algebra.isIntegralNormalBasisGenerator_iff`, `Algebra.not_isIntegralNormalBasisGenerator_zero`:
  integral normal basis generators of an $A$-submodule $M \subseteq L$ over
  $A[\mathrm{Gal}(L/K)]$.
- `Algebra.galoisGroupAlgebraToEnd`, `Algebra.galoisGroupAlgebraToEnd_def`,
  `Algebra.galoisGroupAlgebraToEnd_single_apply`,
  `Algebra.galoisGroupAlgebraToEnd_sum_single_apply`, `Algebra.galoisGroupAlgebraEval`,
  `Algebra.galoisGroupAlgebraEval_def`, `Algebra.galoisGroupAlgebraEval_apply`: the canonical
  $K$-algebra homomorphism $K[\mathrm{Gal}(L/K)] \to \mathrm{End}_K(L)$, its trace formula on
  uniform sums, and the $A$-linear evaluation map $\mu \mapsto \mu(x)$.
- `Algebra.associatedOrderSubalgebra`, `Algebra.associatedOrderSubalgebra_def`,
  `Algebra.mem_associatedOrderSubalgebra_iff`, `Algebra.associatedOrder`,
  `Algebra.associatedOrder_def`, `Algebra.mem_associatedOrder_iff`,
  `Algebra.single_algebraMap_mem_associatedOrder`: the associated order $\mathfrak{A}_M$ of
  $M \subseteq L$ and $\mathfrak{A}_{B/A}$ of $B \subseteq L$.
- `Algebra.IsAssociatedOrderGenerator`, `Algebra.isAssociatedOrderGenerator_def`,
  `Algebra.isAssociatedOrderGenerator_iff`, `Algebra.map_galoisGroupAlgebraEval_le`,
  `Algebra.not_isAssociatedOrderGenerator_top_zero`,
  `Algebra.IsIntegralNormalBasisGenerator.isAssociatedOrderGenerator`: associated order generators
  and the implication from integral normal basis generators of $\mathrm{Gal}(L/K)$-stable
  submodules.
- `Algebra.isIntegralNormalBasisGenerator_normalBasis`,
  `Algebra.isAssociatedOrderGenerator_normalBasis`, `Algebra.nontrivial_gal_galoisField_two_two`,
  `Algebra.exists_isIntegralNormalBasisGenerator`,
  `Algebra.exists_not_isIntegralNormalBasisGenerator`,
  `Algebra.exists_isAssociatedOrderGenerator`, `Algebra.exists_not_isAssociatedOrderGenerator`:
  normal basis realizations in finite Galois extensions and nontrivial positive and negative
  witnesses on $\mathbb{F}_4 / \mathbb{F}_2$.

## Source correspondence

- Section (`\label{sec:galois_module_structure}`): module overview
- Definition (`\label{def:associated_order_and_normal_basis}`):
  `Algebra.IsIntegralNormalBasisGenerator`, `Algebra.isIntegralNormalBasisGenerator_def`,
  `Algebra.isIntegralNormalBasisGenerator_iff`, `Algebra.galoisGroupAlgebraToEnd`,
  `Algebra.galoisGroupAlgebraToEnd_def`, `Algebra.galoisGroupAlgebraToEnd_single_apply`,
  `Algebra.galoisGroupAlgebraToEnd_sum_single_apply`, `Algebra.galoisGroupAlgebraEval`,
  `Algebra.galoisGroupAlgebraEval_def`, `Algebra.galoisGroupAlgebraEval_apply`,
  `Algebra.associatedOrderSubalgebra`, `Algebra.associatedOrderSubalgebra_def`,
  `Algebra.mem_associatedOrderSubalgebra_iff`, `Algebra.associatedOrder`,
  `Algebra.associatedOrder_def`, `Algebra.mem_associatedOrder_iff`,
  `Algebra.IsAssociatedOrderGenerator`, `Algebra.isAssociatedOrderGenerator_def`,
  `Algebra.isAssociatedOrderGenerator_iff`
- Lemma (`\label{lem:inb_implies_associated_order_generator}`):
  `Algebra.not_isIntegralNormalBasisGenerator_zero`,
  `Algebra.single_algebraMap_mem_associatedOrder`, `Algebra.map_galoisGroupAlgebraEval_le`,
  `Algebra.not_isAssociatedOrderGenerator_top_zero`,
  `Algebra.IsIntegralNormalBasisGenerator.isAssociatedOrderGenerator`,
  `Algebra.isIntegralNormalBasisGenerator_normalBasis`,
  `Algebra.isAssociatedOrderGenerator_normalBasis`, `Algebra.nontrivial_gal_galoisField_two_two`,
  `Algebra.exists_isIntegralNormalBasisGenerator`,
  `Algebra.exists_not_isIntegralNormalBasisGenerator`,
  `Algebra.exists_isAssociatedOrderGenerator`, `Algebra.exists_not_isAssociatedOrderGenerator`
-/

public section

namespace Algebra

/-- An element $\alpha \in L$ is an integral normal basis generator of $M \subseteq L$ over
$A[\mathrm{Gal}(L/K)]$ if $(g(\alpha))_{g \in \mathrm{Gal}(L/K)}$ spans $M$ over $A$ and is
$A$-linearly independent. -/
def IsIntegralNormalBasisGenerator (A K L : Type*) [CommRing A] [Field K] [Field L]
    [Algebra K L] [Algebra A L] (M : Submodule A L) (α : L) : Prop :=
  M = Submodule.span A (Set.range fun g : Gal(L/K) ↦ g α) ∧
    LinearIndependent A (fun g : Gal(L/K) ↦ g α)

/-- Definitional equality for `IsIntegralNormalBasisGenerator`. -/
theorem isIntegralNormalBasisGenerator_def (A K L : Type*) [CommRing A] [Field K] [Field L]
    [Algebra K L] [Algebra A L] (M : Submodule A L) (α : L) :
    IsIntegralNormalBasisGenerator A K L M α =
      (M = Submodule.span A (Set.range fun g : Gal(L/K) ↦ g α) ∧
        LinearIndependent A (fun g : Gal(L/K) ↦ g α)) := (rfl)

/-- Unfolding characterization of `IsIntegralNormalBasisGenerator`. -/
@[simp, grind =]
theorem isIntegralNormalBasisGenerator_iff {A K L : Type*} [CommRing A] [Field K] [Field L]
    [Algebra K L] [Algebra A L] {M : Submodule A L} {α : L} :
    IsIntegralNormalBasisGenerator A K L M α ↔
      M = Submodule.span A (Set.range fun g : Gal(L/K) ↦ g α) ∧
        LinearIndependent A (fun g : Gal(L/K) ↦ g α) := (Iff.rfl)

/-- Over a nontrivial commutative ring $A$, $0 \in L$ is never an integral normal basis generator
of $M$. -/
theorem not_isIntegralNormalBasisGenerator_zero (A K L : Type*) [CommRing A] [Nontrivial A]
    [Field K] [Field L] [Algebra K L] [Algebra A L] (M : Submodule A L) :
    ¬ IsIntegralNormalBasisGenerator A K L M 0 := fun h ↦ by
  rw [isIntegralNormalBasisGenerator_iff] at h
  simpa using h.2.ne_zero (1 : Gal(L/K))

/-- The canonical $K$-algebra homomorphism $K[\mathrm{Gal}(L/K)] \to \mathrm{End}_K(L)$ extending
the Galois action by $K$-linearity. -/
noncomputable def galoisGroupAlgebraToEnd (K L : Type*) [Field K] [Field L] [Algebra K L] :
    MonoidAlgebra K Gal(L/K) →ₐ[K] Module.End K L :=
  MonoidAlgebra.lift K (Module.End K L) Gal(L/K)
    { toFun := fun g ↦ g.toLinearMap, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }

/-- Definitional equality for `galoisGroupAlgebraToEnd`. -/
theorem galoisGroupAlgebraToEnd_def (K L : Type*) [Field K] [Field L] [Algebra K L] :
    galoisGroupAlgebraToEnd K L =
      MonoidAlgebra.lift K (Module.End K L) Gal(L/K)
        { toFun := fun g ↦ g.toLinearMap, map_one' := rfl, map_mul' := fun _ _ ↦ rfl } := (rfl)

/-- Evaluation of `galoisGroupAlgebraToEnd` on a basis element $c[g]$ applied to $x \in L$. -/
@[simp, grind =]
theorem galoisGroupAlgebraToEnd_single_apply {K L : Type*} [Field K] [Field L] [Algebra K L]
    (g : Gal(L/K)) (c : K) (x : L) :
    galoisGroupAlgebraToEnd K L (MonoidAlgebra.single g c) x = c • g x := by
  rw [galoisGroupAlgebraToEnd_def, MonoidAlgebra.lift_single]
  rfl

/-- In a finite Galois extension $L/K$, the uniform sum $\sum_{g \in \mathrm{Gal}(L/K)} c[g]$ acts
on $x \in L$ as $c \cdot \mathrm{Tr}_{L/K}(x)$. -/
theorem galoisGroupAlgebraToEnd_sum_single_apply (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (c : K) (x : L) :
    galoisGroupAlgebraToEnd K L (∑ g : Gal(L/K), MonoidAlgebra.single g c) x =
      c • algebraMap K L (Algebra.trace K L x) := by
  rw [map_sum, LinearMap.sum_apply]
  simp only [galoisGroupAlgebraToEnd_single_apply, ← Finset.smul_sum, trace_eq_sum_automorphisms]

/-- The $A$-linear evaluation map $K[\mathrm{Gal}(L/K)] \to_A L$ sending $\mu \mapsto \mu(x)$. -/
noncomputable def galoisGroupAlgebraEval (A K L : Type*) [CommRing A] [Field K] [Field L]
    [Algebra K L] [Algebra A L] [Algebra A K] [IsScalarTower A K L] (x : L) :
    MonoidAlgebra K Gal(L/K) →ₗ[A] L :=
  ((LinearMap.applyₗ x).comp (galoisGroupAlgebraToEnd K L).toLinearMap).restrictScalars A

/-- Definitional equality for `galoisGroupAlgebraEval`. -/
theorem galoisGroupAlgebraEval_def (A K L : Type*) [CommRing A] [Field K] [Field L]
    [Algebra K L] [Algebra A L] [Algebra A K] [IsScalarTower A K L] (x : L) :
    galoisGroupAlgebraEval A K L x =
      ((LinearMap.applyₗ x).comp (galoisGroupAlgebraToEnd K L).toLinearMap).restrictScalars A :=
  (rfl)

/-- Evaluation of `galoisGroupAlgebraEval A K L x` on $\mu \in K[\mathrm{Gal}(L/K)]$. -/
@[simp, grind =]
theorem galoisGroupAlgebraEval_apply {A K L : Type*} [CommRing A] [Field K] [Field L]
    [Algebra K L] [Algebra A L] [Algebra A K] [IsScalarTower A K L] (x : L)
    (μ : MonoidAlgebra K Gal(L/K)) :
    galoisGroupAlgebraEval A K L x μ = galoisGroupAlgebraToEnd K L μ x := (rfl)

/-- The associated order $\{\mu \in K[\mathrm{Gal}(L/K)] : \mu(M) \subseteq M\}$ of an $A$-submodule
$M \subseteq L$. -/
noncomputable def associatedOrderSubalgebra (A K L : Type*) [CommRing A] [Field K] [Field L]
    [Algebra K L] [Algebra A L] [Algebra A K] [IsScalarTower A K L] (M : Submodule A L) :
    Subalgebra A (MonoidAlgebra K Gal(L/K)) where
  carrier := {μ : MonoidAlgebra K Gal(L/K) | ∀ x ∈ M, galoisGroupAlgebraToEnd K L μ x ∈ M}
  mul_mem' h₁ h₂ x hx := by simpa using h₁ _ (h₂ x hx)
  one_mem' x hx := by simpa using hx
  add_mem' h₁ h₂ x hx := by simpa using M.add_mem (h₁ x hx) (h₂ x hx)
  zero_mem' _ _ := by simp
  algebraMap_mem' a x hx := by
    rw [IsScalarTower.algebraMap_apply A K (MonoidAlgebra K Gal(L/K)) a, AlgHom.commutes,
      Module.algebraMap_end_apply, IsScalarTower.algebraMap_smul]
    exact M.smul_mem a hx

/-- Definitional equality for `associatedOrderSubalgebra`. -/
theorem associatedOrderSubalgebra_def (A K L : Type*) [CommRing A] [Field K] [Field L]
    [Algebra K L] [Algebra A L] [Algebra A K] [IsScalarTower A K L] (M : Submodule A L) :
    associatedOrderSubalgebra A K L M =
      { carrier := {μ : MonoidAlgebra K Gal(L/K) | ∀ x ∈ M, galoisGroupAlgebraToEnd K L μ x ∈ M}
        mul_mem' := fun h₁ h₂ x hx ↦ by simpa using h₁ _ (h₂ x hx)
        one_mem' := fun x hx ↦ by simpa using hx
        add_mem' := fun h₁ h₂ x hx ↦ by simpa using M.add_mem (h₁ x hx) (h₂ x hx)
        zero_mem' := fun _ _ ↦ by simp
        algebraMap_mem' := fun a x hx ↦ by
          rw [IsScalarTower.algebraMap_apply A K (MonoidAlgebra K Gal(L/K)) a, AlgHom.commutes,
            Module.algebraMap_end_apply, IsScalarTower.algebraMap_smul]
          exact M.smul_mem a hx } := (rfl)

/-- Membership criterion for `associatedOrderSubalgebra A K L M`. -/
@[simp, grind =]
theorem mem_associatedOrderSubalgebra_iff {A K L : Type*} [CommRing A] [Field K] [Field L]
    [Algebra K L] [Algebra A L] [Algebra A K] [IsScalarTower A K L] {M : Submodule A L}
    {μ : MonoidAlgebra K Gal(L/K)} :
    μ ∈ associatedOrderSubalgebra A K L M ↔ ∀ x ∈ M, galoisGroupAlgebraToEnd K L μ x ∈ M :=
  (Iff.rfl)

/-- The associated order $\mathfrak{A}_{B/A}$ of an $A$-subalgebra $B \subseteq L$ inside
$K[\mathrm{Gal}(L/K)]$. -/
noncomputable def associatedOrder (A K L B : Type*) [CommRing A] [Field K] [Field L] [CommRing B]
    [Algebra K L] [Algebra A L] [Algebra A K] [IsScalarTower A K L] [Algebra A B] [Algebra B L]
    [IsScalarTower A B L] : Subalgebra A (MonoidAlgebra K Gal(L/K)) :=
  associatedOrderSubalgebra A K L ((1 : Submodule B L).restrictScalars A)

/-- Definitional equality for `associatedOrder`. -/
theorem associatedOrder_def (A K L B : Type*) [CommRing A] [Field K] [Field L] [CommRing B]
    [Algebra K L] [Algebra A L] [Algebra A K] [IsScalarTower A K L] [Algebra A B] [Algebra B L]
    [IsScalarTower A B L] :
    associatedOrder A K L B =
      associatedOrderSubalgebra A K L ((1 : Submodule B L).restrictScalars A) := (rfl)

/-- Membership criterion for `associatedOrder A K L B`. -/
@[simp, grind =]
theorem mem_associatedOrder_iff {A K L B : Type*} [CommRing A] [Field K] [Field L] [CommRing B]
    [Algebra K L] [Algebra A L] [Algebra A K] [IsScalarTower A K L] [Algebra A B] [Algebra B L]
    [IsScalarTower A B L] {μ : MonoidAlgebra K Gal(L/K)} :
    μ ∈ associatedOrder A K L B ↔
      ∀ b : B, galoisGroupAlgebraToEnd K L μ (algebraMap B L b) ∈ (algebraMap B L).range := by
  rw [associatedOrder_def, mem_associatedOrderSubalgebra_iff]
  refine ⟨fun h b ↦ Submodule.mem_one.mp (h (algebraMap B L b) (Submodule.mem_one.mpr ⟨b, rfl⟩)),
    fun h x hx ↦ ?_⟩
  obtain ⟨b, rfl⟩ := Submodule.mem_one.mp hx
  exact Submodule.mem_one.mpr (h b)

/-- When $B$ is the integral closure of $A$ in $L$, $a[g] \in \mathfrak{A}_{B/A}$ for every
$g \in \mathrm{Gal}(L/K)$ and $a \in A$. -/
theorem single_algebraMap_mem_associatedOrder {A K L B : Type*} [CommRing A] [Field K] [Field L]
    [CommRing B] [Algebra K L] [Algebra A L] [Algebra A K] [IsScalarTower A K L] [Algebra A B]
    [Algebra B L] [IsScalarTower A B L] [IsIntegralClosure B A L] (g : Gal(L/K)) (a : A) :
    MonoidAlgebra.single g (algebraMap A K a) ∈ associatedOrder A K L B := by
  rw [associatedOrder_def, mem_associatedOrderSubalgebra_iff]
  intro x hx
  rw [galoisGroupAlgebraToEnd_single_apply, IsScalarTower.algebraMap_smul]
  refine Submodule.smul_mem _ a ?_
  obtain ⟨b, rfl⟩ := Submodule.mem_one.mp hx
  have hb : IsIntegral A (algebraMap B L b) := IsIntegralClosure.isIntegral_iff.mpr ⟨b, rfl⟩
  exact Submodule.mem_one.mpr
    (IsIntegralClosure.isIntegral_iff.mp (IsIntegral.map (g.toAlgHom.restrictScalars A) hb))

/-- An element $x \in L$ generates $M \subseteq L$ over its associated order $\mathfrak{A}_M$ if
$M = \mathfrak{A}_M \cdot x$. -/
def IsAssociatedOrderGenerator (A K L : Type*) [CommRing A] [Field K] [Field L]
    [Algebra K L] [Algebra A L] [Algebra A K] [IsScalarTower A K L] (M : Submodule A L) (x : L) :
    Prop :=
  M = (associatedOrderSubalgebra A K L M).toSubmodule.map (galoisGroupAlgebraEval A K L x)

/-- Definitional equality for `IsAssociatedOrderGenerator`. -/
theorem isAssociatedOrderGenerator_def (A K L : Type*) [CommRing A] [Field K] [Field L]
    [Algebra K L] [Algebra A L] [Algebra A K] [IsScalarTower A K L] (M : Submodule A L) (x : L) :
    IsAssociatedOrderGenerator A K L M x =
      (M = (associatedOrderSubalgebra A K L M).toSubmodule.map
        (galoisGroupAlgebraEval A K L x)) := (rfl)

/-- Unfolding characterization of `IsAssociatedOrderGenerator`. -/
@[simp, grind =]
theorem isAssociatedOrderGenerator_iff {A K L : Type*} [CommRing A] [Field K] [Field L]
    [Algebra K L] [Algebra A L] [Algebra A K] [IsScalarTower A K L] {M : Submodule A L} {x : L} :
    IsAssociatedOrderGenerator A K L M x ↔
      M = (associatedOrderSubalgebra A K L M).toSubmodule.map
        (galoisGroupAlgebraEval A K L x) := (Iff.rfl)

/-- If $x \in M$, then $\mathfrak{A}_M \cdot x \le M$. -/
theorem map_galoisGroupAlgebraEval_le {A K L : Type*} [CommRing A] [Field K] [Field L]
    [Algebra K L] [Algebra A L] [Algebra A K] [IsScalarTower A K L] {M : Submodule A L} {x : L}
    (hx : x ∈ M) :
    (associatedOrderSubalgebra A K L M).toSubmodule.map (galoisGroupAlgebraEval A K L x) ≤ M := by
  rintro _ ⟨μ, hμ, rfl⟩
  exact mem_associatedOrderSubalgebra_iff.mp hμ x hx

/-- The element $0 \in L$ never generates $\top$ over its associated order. -/
theorem not_isAssociatedOrderGenerator_top_zero (A K L : Type*) [CommRing A] [Field K] [Field L]
    [Algebra K L] [Algebra A L] [Algebra A K] [IsScalarTower A K L] :
    ¬ IsAssociatedOrderGenerator A K L (⊤ : Submodule A L) (0 : L) := fun h ↦ by
  rw [isAssociatedOrderGenerator_iff] at h
  obtain ⟨μ, -, hμ⟩ : (1 : L) ∈ (associatedOrderSubalgebra A K L ⊤).toSubmodule.map
    (galoisGroupAlgebraEval A K L 0) := h ▸ Submodule.mem_top
  simp at hμ

/-- Every integral normal basis generator $\alpha \in L$ of a $\mathrm{Gal}(L/K)$-stable submodule
$M \subseteq L$ generates $M$ over its associated order $\mathfrak{A}_M$. -/
theorem IsIntegralNormalBasisGenerator.isAssociatedOrderGenerator {A K L : Type*} [CommRing A]
    [Field K] [Field L] [Algebra K L] [Algebra A L] [Algebra A K] [IsScalarTower A K L]
    {M : Submodule A L} (hM : ∀ (g : Gal(L/K)) {x : L}, x ∈ M → g x ∈ M) {α : L}
    (h : IsIntegralNormalBasisGenerator A K L M α) :
    IsAssociatedOrderGenerator A K L M α := by
  rw [isIntegralNormalBasisGenerator_iff] at h
  rw [isAssociatedOrderGenerator_iff]
  have hα : α ∈ M := h.1 ▸ Submodule.subset_span ⟨1, AlgEquiv.one_apply α⟩
  refine le_antisymm ?_ (map_galoisGroupAlgebraEval_le hα)
  conv_lhs => rw [h.1]
  rw [Submodule.span_le]
  rintro _ ⟨g, rfl⟩
  exact ⟨MonoidAlgebra.single g 1, mem_associatedOrderSubalgebra_iff.mpr fun x hx ↦ by
    simpa using hM g hx, by simp⟩

/-- In any finite Galois extension $L/K$, `IsGalois.normalBasis K L 1` is an integral normal basis
generator of $\top$ over $K[\mathrm{Gal}(L/K)]$. -/
theorem isIntegralNormalBasisGenerator_normalBasis (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    IsIntegralNormalBasisGenerator K K L ⊤ (IsGalois.normalBasis K L 1) := by
  have heq : (fun g : Gal(L/K) ↦ g (IsGalois.normalBasis K L 1)) = ⇑(IsGalois.normalBasis K L) :=
    funext fun g ↦ (IsGalois.normalBasis_apply g).symm
  exact isIntegralNormalBasisGenerator_iff.mpr ⟨heq ▸ (IsGalois.normalBasis K L).span_eq.symm,
    heq ▸ (IsGalois.normalBasis K L).linearIndependent⟩

/-- In any finite Galois extension $L/K$, `IsGalois.normalBasis K L 1` generates $\top$ over its
associated order $\mathfrak{A}_\top$. -/
theorem isAssociatedOrderGenerator_normalBasis (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    IsAssociatedOrderGenerator K K L ⊤ (IsGalois.normalBasis K L 1) :=
  (isIntegralNormalBasisGenerator_normalBasis K L).isAssociatedOrderGenerator
    (fun _ _ _ ↦ Submodule.mem_top)

/-- The quadratic extension $\mathbb{F}_4 / \mathbb{F}_2$ has a nontrivial Galois group. -/
theorem nontrivial_gal_galoisField_two_two : Nontrivial Gal(GaloisField 2 2/ZMod 2) := by
  apply Finite.one_lt_card_iff_nontrivial.mp
  rw [IsGalois.card_aut_eq_finrank (ZMod 2) (GaloisField 2 2), GaloisField.finrank 2 (by decide)]
  decide

/-- Concrete positive non-vacuity witness for `IsIntegralNormalBasisGenerator` on
$\mathbb{F}_4 / \mathbb{F}_2$ with nontrivial Galois group. -/
theorem exists_isIntegralNormalBasisGenerator :
    ∃ (A K L : Type) (instCA : CommRing A) (instFK : Field K) (instFL : Field L)
      (instAKL : Algebra K L) (instAAL : Algebra A L) (M : Submodule A L) (α : L),
      Nontrivial A ∧ Nontrivial Gal(L/K) ∧
        @IsIntegralNormalBasisGenerator A K L instCA instFK instFL instAKL instAAL M α :=
  ⟨ZMod 2, ZMod 2, GaloisField 2 2, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ⊤, _, inferInstance, nontrivial_gal_galoisField_two_two,
    isIntegralNormalBasisGenerator_normalBasis (ZMod 2) (GaloisField 2 2)⟩

/-- Concrete negative non-vacuity witness for `IsIntegralNormalBasisGenerator` on
$\mathbb{F}_4 / \mathbb{F}_2$ with nontrivial Galois group. -/
theorem exists_not_isIntegralNormalBasisGenerator :
    ∃ (A K L : Type) (instCA : CommRing A) (instFK : Field K) (instFL : Field L)
      (instAKL : Algebra K L) (instAAL : Algebra A L) (M : Submodule A L) (α : L),
      Nontrivial A ∧ Nontrivial Gal(L/K) ∧
        ¬ @IsIntegralNormalBasisGenerator A K L instCA instFK instFL instAKL instAAL M α :=
  ⟨ZMod 2, ZMod 2, GaloisField 2 2, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ⊤, 0, inferInstance, nontrivial_gal_galoisField_two_two,
    not_isIntegralNormalBasisGenerator_zero (ZMod 2) (ZMod 2) (GaloisField 2 2) ⊤⟩

/-- Concrete positive non-vacuity witness for `IsAssociatedOrderGenerator` on
$\mathbb{F}_4 / \mathbb{F}_2$ with nontrivial Galois group. -/
theorem exists_isAssociatedOrderGenerator :
    ∃ (A K L : Type) (instCA : CommRing A) (instFK : Field K) (instFL : Field L)
      (instAKL : Algebra K L) (instAAL : Algebra A L) (instAAK : Algebra A K)
      (instST : IsScalarTower A K L) (M : Submodule A L) (x : L),
      Nontrivial A ∧ Nontrivial Gal(L/K) ∧
        @IsAssociatedOrderGenerator A K L instCA instFK instFL instAKL instAAL instAAK instST M x :=
  ⟨ZMod 2, ZMod 2, GaloisField 2 2, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ⊤, _, inferInstance,
    nontrivial_gal_galoisField_two_two,
    isAssociatedOrderGenerator_normalBasis (ZMod 2) (GaloisField 2 2)⟩

/-- Concrete negative non-vacuity witness for `IsAssociatedOrderGenerator` on
$\mathbb{F}_4 / \mathbb{F}_2$ with nontrivial Galois group. -/
theorem exists_not_isAssociatedOrderGenerator :
    ∃ (A K L : Type) (instCA : CommRing A) (instFK : Field K) (instFL : Field L)
      (instAKL : Algebra K L) (instAAL : Algebra A L) (instAAK : Algebra A K)
      (instST : IsScalarTower A K L) (M : Submodule A L) (x : L),
      Nontrivial A ∧ Nontrivial Gal(L/K) ∧
        ¬ @IsAssociatedOrderGenerator A K L instCA instFK instFL instAKL instAAL instAAK instST
          M x :=
  ⟨ZMod 2, ZMod 2, GaloisField 2 2, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ⊤, 0, inferInstance,
    nontrivial_gal_galoisField_two_two,
    not_isAssociatedOrderGenerator_top_zero (ZMod 2) (ZMod 2) (GaloisField 2 2)⟩

end Algebra
