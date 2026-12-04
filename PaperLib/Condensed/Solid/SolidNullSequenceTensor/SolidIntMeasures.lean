/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Condensed.Solid.Stability.NullSequence
public import Mathlib.Algebra.BigOperators.Finprod

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.CategoryTheory.Abelian.Images
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.Condensed.Explicit
import Mathlib.Condensed.Light.Explicit
import Mathlib.Condensed.Light.Limits
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.DiscreteQuotient
import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Solid Integer Measure Spaces, Solidity Closure, and Nöbeling–Specker Duality

Develops the Clausen–Scholze theory of profinite integer measure spaces `ℤ[S]■ = lim_q ℤ[S_q]`,
light and condensed solidity with full abelian and internal-hom closure, Nöbeling–Specker duality
for `ℕ ∪ {∞}`, and universal null-sequence extension for solid and discrete abelian groups, all
proved under standard Lean axioms.

## Main results

* `Condensed.NuclearLiquidSolid.SolidIntMeasureSpace`, `.evalLCEquiv`: compatible integer measures
  over `DiscreteQuotient S` for compact `S`, canonically `≃+` to `LocallyConstant S ℤ →+ ℤ`.
* `Condensed.NuclearLiquidSolid.IsSolid`, `.isSolid_ihom`: light solidity in `LightCondAb`,
  closed under isomorphisms, limits, products, retracts, kernels, extensions, cokernels, and `ihom`.
* `Condensed.NuclearLiquidSolid.IsCondensedSolid`, `.natUnionInftySolidIsoPiNat`: condensed
  solidity in `CondensedAb`, explicit `speckerStepBasis`, and `ℤ[ℕ ∪ {∞}]■ ≅ ∏_ℕ ℤ`.
* `Condensed.NuclearLiquidSolid.discrete_nullSeq_extends_uniquely_to_prodNat`: universal extension
  of null sequences into discrete abelian groups to continuous homomorphisms `(ℕ → ℤ) →+ M`.
-/

public section

universe u v w

open CategoryTheory Limits Opposite Condensed
open PaperLib.Condensed.AbExactness Condensed.SolidStability
open scoped MonoidalCategory ZeroObject

namespace Condensed.NuclearLiquidSolid

noncomputable section

/-! ### Section 1: Profinite Integer Measure Spaces `ℤ[S]■ = lim_q ℤ[S_q]` -/

private lemma lc_sum_apply {X : Type*} [TopologicalSpace X] {ι : Type*} (t : Finset ι)
    (g : ι → LocallyConstant X ℤ) (x : X) : (∑ i ∈ t, g i) x = ∑ i ∈ t, g i x :=
  map_sum (⟨⟨fun f : LocallyConstant X ℤ ↦ f x, rfl⟩, fun _ _ ↦ rfl⟩ :
    LocallyConstant X ℤ →+ ℤ) g t

section SolidIntMeasureSpace

/-- The space of integer-valued solid measures `ℤ[S]■ = lim_q ℤ[S_q]` on a compact space `S`,
realized as compatible families of integer weights across `q : DiscreteQuotient S`. -/
@[ext] structure SolidIntMeasureSpace (S : Type u) [TopologicalSpace S] [CompactSpace S] where
  /-- The integer weight assigned to each fiber class of a finite discrete quotient `q`. -/
  coeff : ∀ (q : DiscreteQuotient S), q → ℤ
  /-- Compatibility under refinement: weights push forward by summing over fibers. -/
  pushforward : ∀ {q₁ q₂ : DiscreteQuotient S} (h : q₁ ≤ q₂) (y : q₂),
    coeff q₂ y = ∑ᶠ x : q₁, Set.indicator (DiscreteQuotient.ofLE h ⁻¹' {y}) (coeff q₁) x

namespace SolidIntMeasureSpace

section LocallyConstantHelpers

variable {S : Type u} [TopologicalSpace S]

private lemma pushforward_indicator_sum {q₁ q₂ : DiscreteQuotient S} (h : q₁ ≤ q₂) (y : q₂)
    (g : q₁ → ℤ) [Fintype q₁] [DecidableEq q₂] :
    ∑ᶠ x : q₁, Set.indicator (DiscreteQuotient.ofLE h ⁻¹' {y}) g x =
      ∑ x : q₁, if DiscreteQuotient.ofLE h x = y then g x else 0 :=
  (finsum_eq_sum_of_fintype _).trans <| Finset.sum_congr rfl fun x _ ↦ by
    by_cases hxy : DiscreteQuotient.ofLE h x = y <;> simp [Set.indicator, hxy]

/-- Locally constant indicator function of a fiber class `y : q` for `q : DiscreteQuotient S`. -/
def indicator (q : DiscreteQuotient S) (y : q) : LocallyConstant S ℤ :=
  ⟨fun s ↦ Set.indicator {y} (fun _ ↦ (1 : ℤ)) (q.proj s),
    q.proj_isLocallyConstant.comp (Set.indicator {y} (fun _ ↦ (1 : ℤ)))⟩

@[simp, grind =] lemma indicator_apply (q : DiscreteQuotient S) (y : q) (s : S) :
    indicator q y s = Set.indicator {y} (fun _ ↦ (1 : ℤ)) (q.proj s) := by rfl

/-- Decomposition of a locally constant function into fiber indicators over any refining quotient
`q ≤ f.discreteQuotient`. -/
lemma lc_eq_sum_indicator (f : LocallyConstant S ℤ) {q : DiscreteQuotient S}
    (hq : q ≤ f.discreteQuotient) [Fintype q] :
    f = ∑ y : q, f.lift (DiscreteQuotient.ofLE hq y) • indicator q y := by
  ext s; rw [lc_sum_apply, Finset.sum_eq_single_of_mem (q.proj s) (Finset.mem_univ _)]
  · rw [LocallyConstant.smul_apply, indicator_apply, Set.indicator_of_mem rfl, smul_eq_mul, mul_one,
      DiscreteQuotient.ofLE_proj]; exact (congr_fun f.lift_comp_proj s).symm
  · intro y _ hy; rw [LocallyConstant.smul_apply, indicator_apply,
      Set.indicator_of_notMem (fun h' ↦ hy (Set.mem_singleton_iff.mp h').symm), smul_zero]

end LocallyConstantHelpers

section Ops

variable {S : Type u} [TopologicalSpace S] [CompactSpace S]

private lemma pushforward_eq_sum (μ : SolidIntMeasureSpace S) {q₁ q₂ : DiscreteQuotient S}
    (h : q₁ ≤ q₂) (y : q₂) [Fintype q₁] [DecidableEq q₂] :
    μ.coeff q₂ y = ∑ x : q₁, if DiscreteQuotient.ofLE h x = y then μ.coeff q₁ x else 0 :=
  (μ.pushforward h y).trans (pushforward_indicator_sum h y _)

private def mkLinear (f : ∀ q : DiscreteQuotient S, q → ℤ)
    (hf : ∀ {q₁ q₂ : DiscreteQuotient S} (h : q₁ ≤ q₂) (y : q₂) [Fintype q₁] [DecidableEq q₂],
      f q₂ y = ∑ x : q₁, if DiscreteQuotient.ofLE h x = y then f q₁ x else 0) :
    SolidIntMeasureSpace S where
  coeff := f
  pushforward {q₁ _} h y := by
    classical
    let _ : Fintype q₁ := Fintype.ofFinite q₁
    rw [pushforward_indicator_sum h y]; exact hf h y

/-- Zero solid integer measure. -/
def zero : SolidIntMeasureSpace S := mkLinear (fun _ _ ↦ 0) fun _ _ _ _ ↦ by simp

/-- Pointwise sum of solid integer measures. -/
def add (μ ν : SolidIntMeasureSpace S) : SolidIntMeasureSpace S :=
  mkLinear (fun q y ↦ μ.coeff q y + ν.coeff q y) fun h y _ _ ↦ by
    rw [μ.pushforward_eq_sum h y, ν.pushforward_eq_sum h y, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

/-- Pointwise negation of a solid integer measure. -/
def neg (μ : SolidIntMeasureSpace S) : SolidIntMeasureSpace S :=
  mkLinear (fun q y ↦ -μ.coeff q y) fun h y _ _ ↦ by
    rw [μ.pushforward_eq_sum h y, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

/-- Pointwise difference of solid integer measures. -/
def sub (μ ν : SolidIntMeasureSpace S) : SolidIntMeasureSpace S :=
  mkLinear (fun q y ↦ μ.coeff q y - ν.coeff q y) fun h y _ _ ↦ by
    rw [μ.pushforward_eq_sum h y, ν.pushforward_eq_sum h y, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

/-- Integer scalar multiplication on solid integer measures. -/
def zsmul (n : ℤ) (μ : SolidIntMeasureSpace S) : SolidIntMeasureSpace S :=
  mkLinear (fun q y ↦ n * μ.coeff q y) fun h y _ _ ↦ by
    rw [μ.pushforward_eq_sum h y, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

/-- Additive commutative group structure on `SolidIntMeasureSpace S`. -/
instance instAddCommGroup : AddCommGroup (SolidIntMeasureSpace S) where
  zero := zero; add := add; neg := neg; sub := sub; nsmul n μ := zsmul (n : ℤ) μ; zsmul := zsmul
  add_assoc _ _ _ := (by ext; exact add_assoc _ _ _)
  zero_add _ := (by ext; exact zero_add _)
  add_zero _ := (by ext; exact add_zero _)
  neg_add_cancel _ := (by ext; exact neg_add_cancel _)
  add_comm _ _ := (by ext; exact add_comm _ _)
  sub_eq_add_neg _ _ := (by ext; exact sub_eq_add_neg _ _)
  nsmul_zero a := (by ext q y; exact zero_mul _)
  zsmul_zero' a := (by ext q y; exact zero_mul _)
  nsmul_succ n a := (by
    ext q y; change ((n + 1 : ℕ) : ℤ) * a.coeff q y = (n : ℤ) * a.coeff q y + a.coeff q y
    push_cast; ring)
  zsmul_succ' n a := (by
    ext q y; change ((n.succ : ℕ) : ℤ) * a.coeff q y = (n : ℤ) * a.coeff q y + a.coeff q y
    push_cast; ring)
  zsmul_neg' n a := (by
    ext q y; change Int.negSucc n * a.coeff q y = -(((n + 1 : ℕ) : ℤ) * a.coeff q y)
    rw [Int.negSucc_eq]; push_cast; ring)

@[simp, grind =] lemma zero_coeff (q : DiscreteQuotient S) (y : q) :
    (0 : SolidIntMeasureSpace S).coeff q y = 0 := by rfl

@[simp, grind =] lemma add_coeff (μ ν : SolidIntMeasureSpace S) (q : DiscreteQuotient S) (y : q) :
    (μ + ν).coeff q y = μ.coeff q y + ν.coeff q y := by rfl

@[simp, grind =] lemma neg_coeff (μ : SolidIntMeasureSpace S) (q : DiscreteQuotient S) (y : q) :
    (-μ).coeff q y = -μ.coeff q y := by rfl

@[simp, grind =] lemma sub_coeff (μ ν : SolidIntMeasureSpace S) (q : DiscreteQuotient S) (y : q) :
    (μ - ν).coeff q y = μ.coeff q y - ν.coeff q y := by rfl

@[simp, grind =] lemma zsmul_coeff (n : ℤ) (μ : SolidIntMeasureSpace S)
    (q : DiscreteQuotient S) (y : q) : (n • μ).coeff q y = n * μ.coeff q y := by rfl

/-- The Dirac solid integer measure concentrated at a point `x : S`. -/
def dirac (x : S) : SolidIntMeasureSpace S :=
  mkLinear (fun q y ↦ Set.indicator {q.proj x} (fun _ ↦ (1 : ℤ)) y) fun {q₁ q₂} h y _ _ ↦ by
    rw [Finset.sum_eq_single_of_mem (q₁.proj x) (Finset.mem_univ _)]
    · have hle := DiscreteQuotient.ofLE_proj h x
      by_cases hy : q₂.proj x = y <;> simp [Set.indicator, hle, hy, Ne.symm]
    · intro b _ hb; by_cases hby : DiscreteQuotient.ofLE h b = y <;> simp [Set.indicator, hby, hb]

@[simp, grind =] lemma dirac_coeff (x : S) (q : DiscreteQuotient S) (y : q) :
    (dirac x).coeff q y = Set.indicator {q.proj x} (fun _ ↦ (1 : ℤ)) y := by rfl

/-- Integrate a locally constant integer-valued function against a solid integer measure. -/
def integrate (μ : SolidIntMeasureSpace S) (f : LocallyConstant S ℤ) : ℤ :=
  ∑ᶠ y : f.discreteQuotient, μ.coeff f.discreteQuotient y * f.lift y

lemma integrate_eq_sum_of_le (μ : SolidIntMeasureSpace S) (f : LocallyConstant S ℤ)
    {q : DiscreteQuotient S} (hq : q ≤ f.discreteQuotient) [Fintype q] :
    μ.integrate f = ∑ x : q, μ.coeff q x * f.lift (DiscreteQuotient.ofLE hq x) := by
  classical
  let _ : Fintype f.discreteQuotient := Fintype.ofFinite _; dsimp [integrate]
  rw [finsum_eq_sum_of_fintype, show ∑ y : f.discreteQuotient,
      μ.coeff f.discreteQuotient y * f.lift y = ∑ y : f.discreteQuotient, ∑ x : q,
        if DiscreteQuotient.ofLE hq x = y then μ.coeff q x * f.lift y else 0 from
    Finset.sum_congr rfl fun y _ ↦ by
      rw [μ.pushforward_eq_sum hq y, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp, Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [Finset.sum_ite_eq Finset.univ (DiscreteQuotient.ofLE hq x)]; simp

lemma integrate_indicator (μ : SolidIntMeasureSpace S) (q : DiscreteQuotient S) (y : q) :
    μ.integrate (indicator q y) = μ.coeff q y := by
  classical
  have hle : q ≤ (indicator q y).discreteQuotient := fun _ _ hab ↦ by
    change indicator q y _ = indicator q y _
    simp only [indicator_apply, show q.proj _ = q.proj _ from Quotient.sound hab]
  let _ : Fintype q := Fintype.ofFinite q; rw [μ.integrate_eq_sum_of_le (indicator q y) hle]
  have hval (x : q) : (indicator q y).lift (DiscreteQuotient.ofLE hle x) = if x = y then 1 else 0 :=
    by obtain ⟨s, rfl⟩ := q.proj_surjective x; rw [DiscreteQuotient.ofLE_proj hle s]
       simpa [indicator_apply, Set.indicator_apply] using congr_fun (indicator q y).lift_comp_proj s
  simp_rw [hval]; simp

@[simp, grind =] lemma integrate_dirac (x : S) (f : LocallyConstant S ℤ) :
    (dirac x).integrate f = f x := by
  classical
  let _ : Fintype f.discreteQuotient := Fintype.ofFinite _
  rw [(dirac x).integrate_eq_sum_of_le f le_rfl,
    Finset.sum_eq_single_of_mem (f.discreteQuotient.proj x) (Finset.mem_univ _)]
  · rw [dirac_coeff, Set.indicator_of_mem rfl, one_mul, DiscreteQuotient.ofLE_refl_apply]
    exact congr_fun f.lift_comp_proj x
  · intro _ _ hy
    rw [dirac_coeff, Set.indicator_of_notMem (fun h' ↦ hy (Set.mem_singleton_iff.mp h')), zero_mul]

@[simp] lemma integrate_zero_left (f : LocallyConstant S ℤ) :
    (0 : SolidIntMeasureSpace S).integrate f = 0 := by simp [integrate]

@[simp] lemma integrate_add_left (μ ν : SolidIntMeasureSpace S) (f : LocallyConstant S ℤ) :
    (μ + ν).integrate f = μ.integrate f + ν.integrate f := by
  classical
  let _ : Fintype f.discreteQuotient := Fintype.ofFinite _
  simp [integrate, finsum_eq_sum_of_fintype, add_mul, Finset.sum_add_distrib]

@[simp] lemma integrate_zero_right (μ : SolidIntMeasureSpace S) : μ.integrate 0 = 0 := by
  classical
  let _ : Fintype (0 : LocallyConstant S ℤ).discreteQuotient := Fintype.ofFinite _
  rw [μ.integrate_eq_sum_of_le 0 le_rfl]; refine Finset.sum_eq_zero fun x _ ↦ ?_
  obtain ⟨s, rfl⟩ := (0 : LocallyConstant S ℤ).discreteQuotient.proj_surjective x
  rw [DiscreteQuotient.ofLE_refl_apply, show (0 : LocallyConstant S ℤ).lift _ = 0 from
    congr_fun (0 : LocallyConstant S ℤ).lift_comp_proj s, mul_zero]

lemma integrate_add_right (μ : SolidIntMeasureSpace S) (f g : LocallyConstant S ℤ) :
    μ.integrate (f + g) = μ.integrate f + μ.integrate g := by
  classical
  let q := f.discreteQuotient ⊓ g.discreteQuotient
  have hql : q ≤ f.discreteQuotient := inf_le_left
  have hqr : q ≤ g.discreteQuotient := inf_le_right
  have hqfg : q ≤ (f + g).discreteQuotient := fun _ _ hab ↦ congr_arg₂ (· + ·) (hql hab) (hqr hab)
  let _ : Fintype q := Fintype.ofFinite q
  rw [μ.integrate_eq_sum_of_le (f + g) hqfg, μ.integrate_eq_sum_of_le f hql,
    μ.integrate_eq_sum_of_le g hqr, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; obtain ⟨s, rfl⟩ := q.proj_surjective x
  rw [DiscreteQuotient.ofLE_proj hqfg s, DiscreteQuotient.ofLE_proj hql s,
    DiscreteQuotient.ofLE_proj hqr s, show (f + g).lift _ = f s + g s from
      congr_fun (f + g).lift_comp_proj s, show f.lift _ = f s from congr_fun f.lift_comp_proj s,
    show g.lift _ = g s from congr_fun g.lift_comp_proj s, mul_add]

end Ops

/-- Integration as a bilinear additive homomorphism
`SolidIntMeasureSpace S →+ (LocallyConstant S ℤ →+ ℤ)`. -/
def evalLC (S : Type u) [TopologicalSpace S] [CompactSpace S] :
    SolidIntMeasureSpace S →+ (LocallyConstant S ℤ →+ ℤ) where
  toFun μ := ⟨⟨μ.integrate, μ.integrate_zero_right⟩, μ.integrate_add_right⟩
  map_zero' := by ext f; exact integrate_zero_left f
  map_add' μ ν := by ext f; exact integrate_add_left μ ν f

@[simp, grind =] lemma evalLC_apply {S : Type u} [TopologicalSpace S] [CompactSpace S]
    (μ : SolidIntMeasureSpace S) (f : LocallyConstant S ℤ) : evalLC S μ f = μ.integrate f := by
  rfl

/-- Canonical duality isomorphism `ℤ[S]■ ≃+ Hom_ℤ(LocallyConstant S ℤ, ℤ)` for compact `S`. -/
def evalLCEquiv (S : Type u) [TopologicalSpace S] [CompactSpace S] :
    SolidIntMeasureSpace S ≃+ (LocallyConstant S ℤ →+ ℤ) :=
  AddEquiv.ofBijective (evalLC S) <| by
    classical
    refine ⟨fun μ ν h ↦ by
      ext q y; simpa [evalLC, integrate_indicator] using DFunLike.congr_fun h (indicator q y),
      fun φ ↦ ⟨⟨fun q y ↦ φ (indicator q y), fun {q₁ q₂} h y ↦ ?_⟩, ?_⟩⟩
    · let _ : Fintype q₁ := Fintype.ofFinite q₁; have hind : indicator q₂ y =
          ∑ x : q₁, if DiscreteQuotient.ofLE h x = y then indicator q₁ x else 0 := by
        ext s; rw [lc_sum_apply, indicator_apply,
          Finset.sum_eq_single_of_mem (q₁.proj s) (Finset.mem_univ _)]
        · rw [DiscreteQuotient.ofLE_proj h s]
          by_cases hs : q₂.proj s = y <;> simp [hs, indicator_apply]
        · intro x _ hx
          by_cases hxy : DiscreteQuotient.ofLE h x = y <;> simp [hxy, indicator_apply, hx.symm]
      rw [pushforward_indicator_sum h y, hind, map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    · ext f; let q := f.discreteQuotient; let _ : Fintype q := Fintype.ofFinite q
      change ∑ᶠ y : q, φ (indicator q y) * f.lift y = φ f; rw [finsum_eq_sum_of_fintype]
      conv_rhs => rw [lc_eq_sum_indicator f le_rfl, map_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by
        rw [DiscreteQuotient.ofLE_refl_apply, map_zsmul, smul_eq_mul, mul_comm]

section Maps

variable {S : Type u} {T : Type v} {U : Type w} [TopologicalSpace S] [CompactSpace S]
  [TopologicalSpace T] [CompactSpace T] [TopologicalSpace U] [CompactSpace U]

@[simp, grind =] lemma evalLCEquiv_apply (μ : SolidIntMeasureSpace S) (f : LocallyConstant S ℤ) :
    evalLCEquiv S μ f = μ.integrate f := by rfl

@[simp, grind =] lemma evalLCEquiv_symm_coeff (φ : LocallyConstant S ℤ →+ ℤ)
    (q : DiscreteQuotient S) (y : q) : ((evalLCEquiv S).symm φ).coeff q y = φ (indicator q y) := by
  have h := DFunLike.congr_fun ((evalLCEquiv S).apply_symm_apply φ) (indicator q y)
  rwa [evalLCEquiv_apply, integrate_indicator] at h

private def lcComapAddHom (f : C(S, T)) : LocallyConstant T ℤ →+ LocallyConstant S ℤ :=
  ⟨⟨fun g ↦ g.comap f, rfl⟩, fun _ _ ↦ rfl⟩

/-- Pushforward of solid integer measures along a continuous map `f : C(S, T)`. -/
def map (f : C(S, T)) : SolidIntMeasureSpace S →+ SolidIntMeasureSpace T where
  toFun μ := (evalLCEquiv T).symm ((evalLCEquiv S μ).comp (lcComapAddHom f))
  map_zero' := (evalLCEquiv T).injective <| by ext g; simp [lcComapAddHom]
  map_add' _ _ := (evalLCEquiv T).injective <| by ext g; simp [lcComapAddHom]

@[simp] lemma integrate_map (f : C(S, T)) (μ : SolidIntMeasureSpace S) (g : LocallyConstant T ℤ) :
    (map f μ).integrate g = μ.integrate (g.comap f) := by
  change evalLCEquiv T (map f μ) g = μ.integrate (g.comap f); simp [map]; rfl

@[simp] lemma map_dirac (f : C(S, T)) (x : S) : map f (dirac x) = dirac (f x) :=
  (evalLCEquiv T).injective <| by ext g; simp [integrate_map, integrate_dirac]

@[simp] lemma map_id : map (ContinuousMap.id S) = AddMonoidHom.id (SolidIntMeasureSpace S) :=
  AddMonoidHom.ext fun _ ↦ (evalLCEquiv S).injective <| by ext g; simp [integrate_map]

lemma map_comp (g : C(T, U)) (f : C(S, T)) : map (g.comp f) = (map g).comp (map f) :=
  AddMonoidHom.ext fun _ ↦ (evalLCEquiv U).injective <| by
    ext h; simp [integrate_map, LocallyConstant.comap_comp]

end Maps

end SolidIntMeasureSpace

end SolidIntMeasureSpace

/-! ### Section 2: Solidity Characterization and Full Categorical Closure -/

section SolidityAndClosure

open LightProfinite OnePoint

/-- Condensed solidity for condensed abelian groups (`CondensedAb.{u}`): `M` is solid when
precomposition with `ℤ[S] ⟶ ℤ[S]■` is bijective for every profinite space `S`. -/
abbrev IsCondensedSolid (M : CondensedAb.{u}) : Prop := CondensedMod.IsSolid (ULift.{u + 1} ℤ) M

lemma isCondensedSolid_def (M : CondensedAb.{u}) :
    IsCondensedSolid M = CondensedMod.IsSolid (ULift.{u + 1} ℤ) M := by rfl

/-- Characterization of condensed solidity via unique lift along `ℤ[S] ⟶ ℤ[S]■`. -/
theorem isCondensedSolid_iff_existsUnique (M : CondensedAb.{u}) : IsCondensedSolid M ↔
    ∀ (S : Profinite.{u}) (g : (profiniteFree (ULift.{u + 1} ℤ)).obj S ⟶ M),
      ∃! f : (profiniteSolid (ULift.{u + 1} ℤ)).obj S ⟶ M,
        (profiniteSolidification (ULift.{u + 1} ℤ)).app S ≫ f = g := isSolid_iff_existsUnique M

/-- Condensed solid abelian groups are closed under arbitrary small limits. -/
theorem isCondensedSolid_limit {J : Type w} [Category.{v} J]
    (F : J ⥤ CondensedAb.{u}) [HasLimit F] (hF : ∀ j, IsCondensedSolid (F.obj j)) :
    IsCondensedSolid (limit F) := isSolid_limit F hF

/-- Condensed solid abelian groups are closed under arbitrary products. -/
theorem isCondensedSolid_prod {ι : Type w} (f : ι → CondensedAb.{u}) [HasProduct f]
    (hf : ∀ i, IsCondensedSolid (f i)) : IsCondensedSolid (∏ᶜ f) := isSolid_prod f hf

/-- Condensed solid abelian groups are closed under retracts. -/
theorem isCondensedSolid_retract {A B : CondensedAb.{u}} (r : Retract B A)
    (hA : IsCondensedSolid A) : IsCondensedSolid B :=
  let _ : CondensedMod.IsSolid (ULift.{u + 1} ℤ) A := hA; isSolid_retract r

/-- Condensed solid abelian groups are closed under kernels. -/
theorem isCondensedSolid_kernel {A B : CondensedAb.{u}} (f : A ⟶ B)
    (hA : IsCondensedSolid A) (hB : IsCondensedSolid B) : IsCondensedSolid (kernel f) :=
  let _ : CondensedMod.IsSolid (ULift.{u + 1} ℤ) A := hA
  let _ : CondensedMod.IsSolid (ULift.{u + 1} ℤ) B := hB; isSolid_kernel f

private lemma continuous_onePointMap_succ :
    Continuous (OnePoint.map Nat.succ : OnePoint ℕ → OnePoint ℕ) :=
  (OnePoint.continuous_iff_from_nat _).mpr <|
    (OnePoint.continuous_iff_from_nat id).mp continuous_id |>.comp (Filter.tendsto_add_atTop_nat 1)

/-- The continuous shift endomorphism `n ↦ n + 1`, `∞ ↦ ∞` on `ℕ ∪ {∞}` in `LightProfinite`. -/
def natUnionInftyShift : (ℕ∪{∞}) ⟶ (ℕ∪{∞}) :=
  ConcreteCategory.ofHom ⟨OnePoint.map Nat.succ, continuous_onePointMap_succ⟩

@[simp] lemma natUnionInftyShift_apply (x : OnePoint ℕ) :
    natUnionInftyShift x = OnePoint.map Nat.succ x := by rfl

/-- The canonical augmentation `ℤ[ℕ ∪ {∞}] ⟶ ℤ[*]` in `LightCondAb` induced by collapsing
`ℕ ∪ {∞}` to the singleton space `*`. -/
def lightNullSeqAugmentation : (LightCondensed.free ℤ).obj (ℕ∪{∞}).toCondensed ⟶
    (LightCondensed.free ℤ).obj (LightProfinite.of PUnit).toCondensed :=
  (LightCondensed.free ℤ).map <| lightProfiniteToLightCondSet.map <|
    ConcreteCategory.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩

lemma lightNullSeqAugmentation_def :
    lightNullSeqAugmentation = (LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map
      (ConcreteCategory.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩)) := by rfl

/-- The canonical section `ℤ[*] ⟶ ℤ[ℕ ∪ {∞}]` picking out `∞ ∈ ℕ ∪ {∞}` in `LightCondAb`. -/
def lightNullSeqInftySection : (LightCondensed.free ℤ).obj (LightProfinite.of PUnit).toCondensed ⟶
    (LightCondensed.free ℤ).obj (ℕ∪{∞}).toCondensed :=
  (LightCondensed.free ℤ).map <| lightProfiniteToLightCondSet.map <|
    ConcreteCategory.ofHom ⟨fun _ ↦ (∞ : ℕ∪{∞}), continuous_const⟩

lemma lightNullSeqInftySection_def :
    lightNullSeqInftySection = (LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map
      (ConcreteCategory.ofHom ⟨fun _ ↦ (∞ : ℕ∪{∞}), continuous_const⟩)) := by rfl

@[simp] lemma lightNullSeqInftySection_comp_shift :
    lightNullSeqInftySection ≫
      (LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map natUnionInftyShift) =
      lightNullSeqInftySection := by
  dsimp only [lightNullSeqInftySection, natUnionInftyShift]
  rw [← (LightCondensed.free ℤ).map_comp, ← lightProfiniteToLightCondSet.map_comp]; rfl

@[simp] lemma shift_comp_lightNullSeqAugmentation :
    (LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map natUnionInftyShift) ≫
      lightNullSeqAugmentation = lightNullSeqAugmentation := by
  dsimp only [lightNullSeqAugmentation, natUnionInftyShift]
  rw [← (LightCondensed.free ℤ).map_comp, ← lightProfiniteToLightCondSet.map_comp]; rfl

@[simp] lemma lightNullSeqInftySection_comp_augmentation :
    lightNullSeqInftySection ≫ lightNullSeqAugmentation = 𝟙 _ := by
  dsimp [lightNullSeqInftySection, lightNullSeqAugmentation]
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  have hid : (ConcreteCategory.ofHom ⟨fun (_ : LightProfinite.of PUnit) ↦ (∞ : ℕ∪{∞}),
      continuous_const⟩ ≫ ConcreteCategory.ofHom ⟨fun (_ : ℕ∪{∞}) ↦ PUnit.unit, continuous_const⟩)
      = 𝟙 (LightProfinite.of PUnit) := rfl
  rw [hid, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]

/-- The null-sequence generator `P = ker(ℤ[ℕ ∪ {∞}] → ℤ[*])` in `LightCondAb`. -/
abbrev lightNullSeqGenerator : LightCondAb := kernel lightNullSeqAugmentation

/-- `lightNullSeqGenerator` is a retract of `ℤ[ℕ ∪ {∞}]`. -/
def lightNullSeqGeneratorRetract :
    Retract lightNullSeqGenerator ((LightCondensed.free ℤ).obj (ℕ∪{∞}).toCondensed) where
  i := kernel.ι lightNullSeqAugmentation
  r := kernel.lift lightNullSeqAugmentation
    (𝟙 _ - lightNullSeqAugmentation ≫ lightNullSeqInftySection) (by
      rw [Preadditive.sub_comp, Category.id_comp, Category.assoc,
        lightNullSeqInftySection_comp_augmentation, Category.comp_id, sub_self])
  retract := (cancel_mono (kernel.ι lightNullSeqAugmentation)).mp <| by
    rw [Category.assoc, kernel.lift_ι, Preadditive.comp_sub, Category.comp_id,
      Category.id_comp, kernel.condition_assoc, zero_comp, sub_zero]

@[simp] lemma lightNullSeqGeneratorRetract_i :
    lightNullSeqGeneratorRetract.i = kernel.ι lightNullSeqAugmentation := by rfl

@[simp] lemma lightNullSeqGeneratorRetract_r :
    lightNullSeqGeneratorRetract.r = kernel.lift lightNullSeqAugmentation
      (𝟙 _ - lightNullSeqAugmentation ≫ lightNullSeqInftySection) (by
        rw [Preadditive.sub_comp, Category.id_comp, Category.assoc,
          lightNullSeqInftySection_comp_augmentation, Category.comp_id, sub_self]) := by rfl

/-- `lightNullSeqGenerator` is internally projective in `LightCondAb`. -/
theorem internallyProjective_lightNullSeqGenerator : InternallyProjective lightNullSeqGenerator :=
  have : InternallyProjective ((LightCondensed.free ℤ).obj (ℕ∪{∞}).toCondensed) :=
    LightCondensed.internallyProjective_free_natUnionInfty ℤ
  InternallyProjective.ofRetract lightNullSeqGeneratorRetract

/-- The induced shift endomorphism `T : P ⟶ P` on `lightNullSeqGenerator` in `LightCondAb`. -/
def nullSeqShift : lightNullSeqGenerator ⟶ lightNullSeqGenerator :=
  kernel.lift lightNullSeqAugmentation (kernel.ι lightNullSeqAugmentation ≫
      (LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map natUnionInftyShift)) <| by
    rw [Category.assoc, show (LightCondensed.free ℤ).map
      (lightProfiniteToLightCondSet.map natUnionInftyShift) ≫ lightNullSeqAugmentation =
      lightNullSeqAugmentation by
        dsimp [lightNullSeqAugmentation, natUnionInftyShift]
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]; rfl,
      kernel.condition]

@[simp] lemma nullSeqShift_comp_ι : nullSeqShift ≫ kernel.ι lightNullSeqAugmentation =
    kernel.ι lightNullSeqAugmentation ≫
      (LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map natUnionInftyShift) :=
  kernel.lift_ι _ _ _

/-- The Clausen–Scholze solidity test operator `1 - T : P ⟶ P` on `lightNullSeqGenerator`. -/
def oneSubNullSeqShift : lightNullSeqGenerator ⟶ lightNullSeqGenerator :=
  𝟙 lightNullSeqGenerator - nullSeqShift

lemma oneSubNullSeqShift_def : oneSubNullSeqShift = 𝟙 lightNullSeqGenerator - nullSeqShift := by rfl

/-- Clausen–Scholze solidity in `LightCondAb`: `M` is solid iff precomposition with
`1 - T : P ⟶ P` induces an isomorphism on `ihom(P, M)`. -/
def IsSolid (M : LightCondAb) : Prop := IsIso ((MonoidalClosed.pre oneSubNullSeqShift).app M)

lemma isSolid_def (M : LightCondAb) :
    IsSolid M = IsIso ((MonoidalClosed.pre oneSubNullSeqShift).app M) := by rfl

private lemma ihomPoints_pre_app (A B M : LightCondAb) (g : B ⟶ A) (S : LightProfinite)
    (x : (A ⟶[LightCondAb] M).obj.obj ⟨S⟩) :
    LightCondensed.ihomPoints ℤ B M S (((MonoidalClosed.pre g).app M).hom.app ⟨S⟩ x) =
      g ▷ (LightCondensed.free ℤ).obj S.toCondensed ≫ LightCondensed.ihomPoints ℤ A M S x := by
  let Y := (coherentTopology LightProfinite).yoneda.obj S
  let f : A ⊗ (LightCondensed.free ℤ).obj Y ⟶ M := LightCondensed.ihomPoints ℤ A M S x
  have hsymm : (LightCondensed.ihomPoints ℤ B M S).symm (g ▷ (LightCondensed.free ℤ).obj Y ≫ f) =
      ((MonoidalClosed.pre g).app M).hom.app ⟨S⟩ x := by
    rw [LightCondensed.ihomPoints_symm_apply]
    have hmap : (LightCondensed.freeForgetAdjunction ℤ).homEquiv Y ((ihom B).obj M)
        (MonoidalClosed.curry (g ▷ (LightCondensed.free ℤ).obj Y ≫ f)) =
        (LightCondensed.freeForgetAdjunction ℤ).homEquiv Y ((ihom A).obj M)
          (MonoidalClosed.curry f) ≫ (LightCondensed.forget ℤ).map ((MonoidalClosed.pre g).app M)
            := by rw [← MonoidalClosed.curry_pre_app, Adjunction.homEquiv_unit,
              Adjunction.homEquiv_unit, CategoryTheory.Functor.map_comp, Category.assoc]
    exact (congrArg (coherentTopology LightProfinite).yonedaEquiv hmap).trans <| by
      rw [GrothendieckTopology.yonedaEquiv_comp]; exact congrArg
        (((MonoidalClosed.pre g).app M).hom.app ⟨S⟩) <| (LightCondensed.ihomPoints_symm_apply
          ℤ A M S f).symm.trans ((LightCondensed.ihomPoints ℤ A M S).symm_apply_apply x)
  exact (congrArg (LightCondensed.ihomPoints ℤ B M S) hsymm).symm.trans (Equiv.apply_symm_apply _ _)

private lemma isIso_sheaf_iff_bijective_sections {X Y : LightCondAb} (φ : X ⟶ Y) :
    IsIso φ ↔ ∀ S : LightProfinite, Function.Bijective (φ.hom.app ⟨S⟩) :=
  ⟨fun h S ↦ have : IsIso φ := h; have : IsIso (φ.hom.app ⟨S⟩) := inferInstance
    (ConcreteCategory.isIso_iff_bijective (φ.hom.app ⟨S⟩)).mp inferInstance, fun h ↦
    have : ∀ S : LightProfiniteᵒᵖ, IsIso (φ.hom.app S) :=
      fun S ↦ (ConcreteCategory.isIso_iff_bijective (φ.hom.app S)).mpr (h S.unop)
    have : IsIso ((sheafToPresheaf (coherentTopology LightProfinite) (ModuleCat ℤ)).map φ) :=
      NatIso.isIso_of_isIso_app φ.hom
    isIso_of_fully_faithful (sheafToPresheaf (coherentTopology LightProfinite) _) φ⟩

/-- Characterization of light solidity via unique lifting along `(1 - T) ▷ ℤ[S]`. -/
theorem isSolid_iff_existsUnique_shiftLift (M : LightCondAb) : IsSolid M ↔
    ∀ (S : LightProfinite)
      (g : lightNullSeqGenerator ⊗ (LightCondensed.free ℤ).obj S.toCondensed ⟶ M),
      ∃! f : lightNullSeqGenerator ⊗ (LightCondensed.free ℤ).obj S.toCondensed ⟶ M,
        oneSubNullSeqShift ▷ (LightCondensed.free ℤ).obj S.toCondensed ≫ f = g := by
  rw [isSolid_def, isIso_sheaf_iff_bijective_sections]; refine forall_congr' fun S ↦ ?_
  let e := LightCondensed.ihomPoints ℤ lightNullSeqGenerator M S
  have hcomm := ihomPoints_pre_app _ _ M oneSubNullSeqShift S
  refine ⟨fun hbij g ↦ ?_, fun hex ↦ ⟨fun x₁ x₂ h ↦ e.injective ?_, fun y ↦ ?_⟩⟩
  · obtain ⟨x, hx⟩ := hbij.2 (e.symm g)
    refine ⟨e x, by dsimp only; rw [← hcomm x, hx, e.apply_symm_apply], fun f hf ↦ ?_⟩
    have hx' : ((MonoidalClosed.pre oneSubNullSeqShift).app M).hom.app ⟨S⟩ (e.symm f) =
        e.symm g := e.injective <| by rw [hcomm, e.apply_symm_apply, e.apply_symm_apply, hf]
    rw [← e.apply_symm_apply f, hbij.1 (hx'.trans hx.symm)]
  · obtain ⟨_, _, hu⟩ := hex (e (((MonoidalClosed.pre oneSubNullSeqShift).app M).hom.app ⟨S⟩ x₁))
    exact (hu (e x₁) (hcomm x₁).symm).trans (hu (e x₂) (by dsimp only; rw [← hcomm x₂, h])).symm
  · obtain ⟨f, hf, _⟩ := hex (e y)
    exact ⟨e.symm f, e.injective <| by rw [hcomm, e.apply_symm_apply, hf]⟩

/-- Retracts of light solid abelian groups are solid. -/
theorem isSolid_retract {A B : LightCondAb} (r : Retract B A) (hA : IsSolid A) : IsSolid B := by
  have : IsIso ((MonoidalClosed.pre oneSubNullSeqShift).app A) := hA
  refine ⟨⟨(ihom lightNullSeqGenerator).map r.i ≫
    inv ((MonoidalClosed.pre oneSubNullSeqShift).app A) ≫ (ihom _).map r.r, ?_, ?_⟩⟩
  · rw [← Category.assoc, ← Category.assoc, MonoidalClosed.pre_comm_ihom_map, Category.assoc,
      Category.assoc, IsIso.hom_inv_id_assoc, ← Functor.map_comp, r.retract,
      CategoryTheory.Functor.map_id]
  · rw [Category.assoc, Category.assoc, ← MonoidalClosed.pre_comm_ihom_map, ← Category.assoc,
      Category.assoc ((ihom _).map r.i), IsIso.inv_hom_id_assoc, ← Functor.map_comp, r.retract,
      CategoryTheory.Functor.map_id]

/-- Light solidity is invariant under isomorphism in `LightCondAb`. -/
theorem isSolid_of_iso {A B : LightCondAb} (e : A ≅ B) (hA : IsSolid A) : IsSolid B :=
  isSolid_retract ⟨e.inv, e.hom, e.inv_hom_id⟩ hA

/-- Light solidity is preserved and reflected by isomorphisms in `LightCondAb`. -/
theorem isSolid_iff_of_iso {A B : LightCondAb} (e : A ≅ B) : IsSolid A ↔ IsSolid B :=
  ⟨isSolid_of_iso e, isSolid_of_iso e.symm⟩

/-- Every zero object in `LightCondAb` is solid. -/
theorem isSolid_of_isZero {A : LightCondAb} (hA : IsZero A) : IsSolid A :=
  have hZ : IsZero ((ihom lightNullSeqGenerator).obj A) := (IsZero.iff_id_eq_zero _).mpr <| by
    rw [← CategoryTheory.Functor.map_id, hA.eq_of_src (𝟙 A) 0, Functor.map_zero]
  ⟨⟨0, hZ.eq_of_src _ _, hZ.eq_of_src _ _⟩⟩

/-- The zero object `0 : LightCondAb` is solid. -/
theorem isSolid_zero : IsSolid (0 : LightCondAb) := isSolid_of_isZero (Limits.isZero_zero _)

private lemma ihom_map_comp_pre_inv {A B : LightCondAb} (f : A ⟶ B)
    [IsIso ((MonoidalClosed.pre oneSubNullSeqShift).app A)]
    [IsIso ((MonoidalClosed.pre oneSubNullSeqShift).app B)] :
    (ihom lightNullSeqGenerator).map f ≫ inv ((MonoidalClosed.pre oneSubNullSeqShift).app B) =
    inv ((MonoidalClosed.pre oneSubNullSeqShift).app A) ≫ (ihom lightNullSeqGenerator).map f := by
  rw [IsIso.comp_inv_eq, Category.assoc, ← MonoidalClosed.pre_comm_ihom_map, IsIso.inv_hom_id_assoc]

/-- Any limit of light solid abelian groups is solid. -/
theorem isSolid_of_isLimit {J : Type w} [Category.{v} J]
    {F : J ⥤ LightCondAb} {c : Cone F} (hc : IsLimit c) (hF : ∀ j, IsSolid (F.obj j)) :
    IsSolid c.pt := by
  have : ∀ j, IsIso ((MonoidalClosed.pre oneSubNullSeqShift).app (F.obj j)) := hF
  let hlim := isLimitOfPreserves (ihom lightNullSeqGenerator) hc
  let invCone : Cone (F ⋙ ihom lightNullSeqGenerator) := ⟨(ihom lightNullSeqGenerator).obj c.pt,
    ⟨fun j ↦ (ihom _).map (c.π.app j) ≫ inv ((MonoidalClosed.pre oneSubNullSeqShift).app _),
      fun {j k} f ↦ by
        dsimp only [Functor.const_obj_obj, Functor.const_obj_map, Functor.comp_obj,
          Functor.comp_map]
        rw [Category.id_comp, Category.assoc, ← ihom_map_comp_pre_inv (F.map f), ← Category.assoc,
          ← Functor.map_comp, c.w f]⟩⟩
  refine ⟨⟨hlim.lift invCone, hlim.hom_ext fun j ↦ ?_, hlim.hom_ext fun j ↦ ?_⟩⟩ <;>
    have hfac := hlim.fac invCone j <;>
    dsimp only [Functor.mapCone_pt, Functor.mapCone_π_app, invCone] at hfac ⊢
  · rw [Category.assoc, hfac, Category.id_comp, ← Category.assoc,
      MonoidalClosed.pre_comm_ihom_map, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  · rw [Category.assoc, Category.id_comp, MonoidalClosed.pre_comm_ihom_map, ← Category.assoc,
      hfac, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- Small limits of light solid abelian groups are solid. -/
theorem isSolid_limit {J : Type w} [Category.{v} J] (F : J ⥤ LightCondAb) [HasLimit F]
    (hF : ∀ j, IsSolid (F.obj j)) : IsSolid (limit F) := isSolid_of_isLimit (limit.isLimit F) hF

/-- Products (in particular all countable products) of light solid abelian groups are solid. -/
theorem isSolid_prod {ι : Type w} (f : ι → LightCondAb) [HasProduct f]
    (hf : ∀ i, IsSolid (f i)) : IsSolid (∏ᶜ f) :=
  isSolid_of_isLimit (limit.isLimit (Discrete.functor f)) fun j ↦ hf j.as

/-- Binary products of light solid abelian groups are solid. -/
theorem isSolid_binProd (A B : LightCondAb) (hA : IsSolid A) (hB : IsSolid B) : IsSolid (A ⨯ B) :=
  isSolid_of_isLimit (limit.isLimit (pair A B)) fun ⟨p⟩ ↦ by cases p <;> assumption

/-- Binary biproducts of light solid abelian groups are solid. -/
theorem isSolid_biprod (A B : LightCondAb) (hA : IsSolid A) (hB : IsSolid B) : IsSolid (A ⊞ B) :=
  isSolid_of_iso (biprod.isoProd A B).symm (isSolid_binProd A B hA hB)

/-- Kernels of morphisms between light solid abelian groups are solid. -/
theorem isSolid_kernel {A B : LightCondAb} (f : A ⟶ B) (hA : IsSolid A) (hB : IsSolid B) :
    IsSolid (kernel f) :=
  isSolid_of_isLimit (limit.isLimit (parallelPair f 0)) fun j ↦ by cases j <;> assumption

private lemma ihom_lightNullSeqGenerator_preservesShortExact
    {S : ShortComplex LightCondAb} (hS : S.ShortExact) :
    (S.map (ihom lightNullSeqGenerator)).ShortExact := by
  have := internallyProjective_lightNullSeqGenerator
  have := InternallyProjective.preserves_epi lightNullSeqGenerator
  have := hS.mono_f
  have := hS.epi_g
  have hmono : Mono (S.map (ihom lightNullSeqGenerator)).f :=
    (ihom lightNullSeqGenerator).map_mono S.f
  have hepi : Epi (S.map (ihom lightNullSeqGenerator)).g :=
    (ihom lightNullSeqGenerator).map_epi S.g
  exact ShortComplex.ShortExact.mk'
    (hS.exact.map_of_mono_of_preservesKernel _ hS.mono_f inferInstance) hmono hepi

/-- Extensions of light solid abelian groups are solid. -/
theorem isSolid_extension {S : ShortComplex LightCondAb} (hS : S.ShortExact)
    (h₁ : IsSolid S.X₁) (h₃ : IsSolid S.X₃) : IsSolid S.X₂ := by
  have hmap := ihom_lightNullSeqGenerator_preservesShortExact hS
  have : IsIso ((MonoidalClosed.pre oneSubNullSeqShift).app S.X₁) := h₁
  have : IsIso ((MonoidalClosed.pre oneSubNullSeqShift).app S.X₃) := h₃
  exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ ⟨_, _, _, MonoidalClosed.pre_comm_ihom_map
    oneSubNullSeqShift S.f, MonoidalClosed.pre_comm_ihom_map oneSubNullSeqShift S.g⟩ hmap hmap

/-- Cokernels of morphisms between light solid abelian groups are solid. -/
theorem isSolid_cokernel {A B : LightCondAb} (f : A ⟶ B) (hA : IsSolid A) (hB : IsSolid B) :
    IsSolid (cokernel f) := by
  have := internallyProjective_lightNullSeqGenerator
  have := InternallyProjective.preserves_epi lightNullSeqGenerator
  have : IsIso ((MonoidalClosed.pre oneSubNullSeqShift).app A) := hA
  have : IsIso ((MonoidalClosed.pre oneSubNullSeqShift).app B) := hB
  let H := ihom lightNullSeqGenerator
  let S := ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) (kernel.condition _)
  have hS := ihom_lightNullSeqGenerator_preservesShortExact <| ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_f_is_kernel S (kernelIsKernel (cokernel.π f)))
    (show Mono (Abelian.image.ι f) from inferInstance) (show Epi (cokernel.π f) from inferInstance)
  let hcok := hS.gIsCokernel; let invB := inv ((MonoidalClosed.pre oneSubNullSeqShift).app B)
  have hpi : H.map (Abelian.image.ι f) ≫ invB ≫ H.map (cokernel.π f) = 0 := by
    have : Epi (H.map (Abelian.factorThruImage f)) := inferInstance
    apply (cancel_epi (H.map (Abelian.factorThruImage f))).mp
    rw [← Category.assoc, ← H.map_comp, Abelian.image.fac, ← Category.assoc,
      ihom_map_comp_pre_inv f, Category.assoc, ← H.map_comp, cokernel.condition, H.map_zero,
      comp_zero, comp_zero]
  let invDesc := hcok.desc (CokernelCofork.ofπ (invB ≫ H.map (cokernel.π f)) hpi)
  have hfac : H.map (cokernel.π f) ≫ invDesc = invB ≫ H.map (cokernel.π f) :=
    hcok.fac (CokernelCofork.ofπ (invB ≫ H.map (cokernel.π f)) hpi) WalkingParallelPair.one
  refine ⟨⟨invDesc, Cofork.IsColimit.hom_ext hcok ?_, Cofork.IsColimit.hom_ext hcok ?_⟩⟩
  · change H.map (cokernel.π f) ≫ (MonoidalClosed.pre oneSubNullSeqShift).app (cokernel f) ≫
      invDesc = H.map (cokernel.π f) ≫ 𝟙 _
    rw [← Category.assoc, ← MonoidalClosed.pre_comm_ihom_map, Category.assoc, hfac,
      ← Category.assoc, IsIso.hom_inv_id, Category.id_comp, Category.comp_id]
  · change H.map (cokernel.π f) ≫ invDesc ≫
      (MonoidalClosed.pre oneSubNullSeqShift).app (cokernel f) = H.map (cokernel.π f) ≫ 𝟙 _
    rw [← Category.assoc, hfac, Category.assoc, ← MonoidalClosed.pre_comm_ihom_map,
      ← Category.assoc, IsIso.inv_hom_id, Category.id_comp, Category.comp_id]

private def swapLeft (X Y Z : LightCondAb) : X ⊗ (Y ⊗ Z) ⟶ Y ⊗ (X ⊗ Z) :=
  (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom

private lemma swapLeft_comp (X Y Z : LightCondAb) : swapLeft X Y Z ≫ swapLeft Y X Z = 𝟙 _ := by
  simp only [swapLeft, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc ((β_ X Y).hom ▷ Z), ← MonoidalCategory.comp_whiskerRight,
    SymmetricCategory.symmetry, MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

private lemma swapLeft_natural_right (X Y : LightCondAb) {Z₁ Z₂ : LightCondAb} (h : Z₁ ⟶ Z₂) :
    swapLeft X Y Z₁ ≫ (Y ◁ (X ◁ h)) = (X ◁ (Y ◁ h)) ≫ swapLeft X Y Z₂ := by
  simp only [swapLeft, Category.assoc]
  rw [← MonoidalCategory.associator_naturality_right,
    ← Category.assoc ((β_ X Y).hom ▷ Z₁), ← MonoidalCategory.whisker_exchange, Category.assoc,
    ← MonoidalCategory.associator_inv_naturality_right_assoc]

private lemma swapLeft_natural_left {X' X : LightCondAb} (g : X' ⟶ X) (Y Z : LightCondAb) :
    (g ▷ (Y ⊗ Z)) ≫ swapLeft X Y Z = swapLeft X' Y Z ≫ (Y ◁ (g ▷ Z)) := by
  simp only [swapLeft, Category.assoc]
  rw [MonoidalCategory.associator_inv_naturality_left_assoc,
    ← Category.assoc ((g ▷ Y) ▷ Z), ← MonoidalCategory.comp_whiskerRight,
    BraidedCategory.braiding_naturality_left, MonoidalCategory.comp_whiskerRight,
    Category.assoc, MonoidalCategory.associator_naturality_middle]

private def twistHom (X Y A : LightCondAb) :
    (ihom X).obj ((ihom Y).obj A) ⟶ (ihom Y).obj ((ihom X).obj A) :=
  MonoidalClosed.curry <| MonoidalClosed.curry <| swapLeft X Y _ ≫
    MonoidalClosed.uncurry (MonoidalClosed.uncurry (𝟙 ((ihom X).obj ((ihom Y).obj A))))

private lemma twistHom_natural_left {X' X : LightCondAb} (g : X' ⟶ X) (Y A : LightCondAb) :
    (MonoidalClosed.pre g).app ((ihom Y).obj A) ≫ twistHom X' Y A =
      twistHom X Y A ≫ (ihom Y).map ((MonoidalClosed.pre g).app A) := by
  let Z := (ihom X).obj ((ihom Y).obj A); let φ : Z ⟶ _ := (MonoidalClosed.pre g).app _
  rw [twistHom, ← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left,
    ← Category.assoc, ← swapLeft_natural_right X' Y φ, Category.assoc,
    ← MonoidalClosed.uncurry_natural_left, ← MonoidalClosed.uncurry_natural_left, Category.comp_id,
    show φ = 𝟙 Z ≫ (MonoidalClosed.pre g).app _ from (Category.id_comp _).symm,
    ← MonoidalClosed.curry_uncurry (𝟙 Z), MonoidalClosed.curry_pre_app,
    MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left, ← Category.assoc,
    ← swapLeft_natural_left g Y Z, Category.assoc]
  simp only [twistHom, ← MonoidalClosed.curry_natural_right, MonoidalClosed.curry_pre_app]; rfl

private lemma twistHom_comp (X Y A : LightCondAb) : twistHom X Y A ≫ twistHom Y X A = 𝟙 _ := by
  let Z := (ihom X).obj ((ihom Y).obj A)
  conv_lhs => rhs; rw [twistHom]
  rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left,
    ← Category.assoc, ← swapLeft_natural_right Y X (twistHom X Y A), Category.assoc,
    ← MonoidalClosed.uncurry_natural_left, ← MonoidalClosed.uncurry_natural_left, Category.comp_id,
    twistHom, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry, ← Category.assoc,
    swapLeft_comp Y X Z, Category.id_comp, MonoidalClosed.curry_uncurry,
    MonoidalClosed.curry_uncurry]

/-- Internal hom into a light solid abelian group is light solid (`isSolid_ihom`). -/
theorem isSolid_ihom (N A : LightCondAb) (hA : IsSolid A) : IsSolid ((ihom N).obj A) := by
  have : IsIso ((MonoidalClosed.pre oneSubNullSeqShift).app A) := hA
  let e : (ihom lightNullSeqGenerator).obj ((ihom N).obj A) ≅
      (ihom N).obj ((ihom lightNullSeqGenerator).obj A) :=
    ⟨twistHom _ N A, twistHom N _ A, twistHom_comp _ N A, twistHom_comp N _ A⟩
  have he : IsIso e.hom := e.isIso_hom
  have hcomp : IsIso (e.hom ≫ (ihom N).map ((MonoidalClosed.pre oneSubNullSeqShift).app A)) :=
    IsIso.comp_isIso
  rw [show e.hom = twistHom lightNullSeqGenerator N A from rfl,
    ← twistHom_natural_left oneSubNullSeqShift N A] at hcomp
  exact IsIso.of_isIso_comp_right ((MonoidalClosed.pre _).app ((ihom N).obj A)) e.hom

end SolidityAndClosure

/-! ### Section 3: Nöbeling–Specker Duality for `ℕ ∪ {∞}` and Solid Null-Sequence Extension -/

section NobelingSpecker

open OnePoint

private def speckerReprFun (f : LocallyConstant (OnePoint ℕ) ℤ) : ℕ →₀ ℤ :=
  Finsupp.ofSupportFinite (fun k ↦ match k with | 0 => f ∞ | n + 1 => f ↑n - f ∞) <| by
    have hfin : ((↑) ⁻¹' (f ⁻¹' {f ∞}) : Set ℕ)ᶜ.Finite :=
      ((OnePoint.isOpen_iff_of_mem (show (∞ : OnePoint ℕ) ∈ f ⁻¹' {f ∞} from rfl)).mp
        (f.isLocallyConstant.isOpen_fiber (f ∞))).2.finite_of_discrete
    refine ((hfin.image Nat.succ).insert 0).subset fun k hk ↦ ?_; cases k with
    | zero => exact Set.mem_insert 0 _
    | succ n => exact Set.mem_insert_of_mem 0 ⟨n, fun h ↦ hk (sub_eq_zero.mpr h), rfl⟩

private def speckerInvFun (v : ℕ →₀ ℤ) : LocallyConstant (OnePoint ℕ) ℤ where
  toFun x := match x with | ∞ => v 0 | (n : ℕ) => v 0 + v (n + 1)
  isLocallyConstant := IsLocallyConstant.iff_isOpen_fiber.mpr fun z ↦ by
    by_cases hz : v 0 = z
    · rw [OnePoint.isOpen_iff_of_mem (show (∞ : OnePoint ℕ) ∈ _ from hz)]
      refine ⟨isClosed_discrete _,
        ((v.support.finite_toSet.preimage Nat.succ_injective.injOn).subset fun n hn ↦ ?_).isCompact⟩
      by_contra hv; exact hn (by simp [hz, Finsupp.notMem_support_iff.mp hv])
    · rw [OnePoint.isOpen_iff_of_notMem (show (∞ : OnePoint ℕ) ∉ _ from hz)]
      exact isOpen_discrete _

/-- Explicit `ℤ`-linear coordinate equivalence `LocallyConstant (OnePoint ℕ) ℤ ≃ₗ[ℤ] (ℕ →₀ ℤ)`
sending `f` to `(f ∞, f 0 - f ∞, f 1 - f ∞, …)`. -/
def speckerRepr : LocallyConstant (OnePoint ℕ) ℤ ≃ₗ[ℤ] (ℕ →₀ ℤ) where
  toFun := speckerReprFun; invFun := speckerInvFun
  map_add' _ _ := by
    ext k; cases k with | zero => simp [speckerReprFun] | succ _ => simp [speckerReprFun]; ring
  map_smul' c f := by
    ext k; cases k with
    | zero => change (c • f) ∞ = c * f ∞; rw [LocallyConstant.smul_apply, smul_eq_mul]
    | succ n =>
      change (c • f) ↑n - (c • f) ∞ = c * (f ↑n - f ∞)
      rw [LocallyConstant.smul_apply, LocallyConstant.smul_apply, smul_eq_mul, smul_eq_mul, mul_sub]
  left_inv f := by ext x; cases x <;> simp [speckerReprFun, speckerInvFun]
  right_inv v := by ext k; cases k <;> simp [speckerReprFun, speckerInvFun]

@[simp] lemma speckerRepr_apply_zero (f : LocallyConstant (OnePoint ℕ) ℤ) :
    speckerRepr f 0 = f ∞ := by rfl

@[simp] lemma speckerRepr_apply_succ (f : LocallyConstant (OnePoint ℕ) ℤ) (n : ℕ) :
    speckerRepr f (n + 1) = f (n : OnePoint ℕ) - f ∞ := by rfl

@[simp] lemma speckerRepr_symm_apply_infty (c : ℕ →₀ ℤ) :
    speckerRepr.symm c ∞ = c 0 := by rfl

@[simp] lemma speckerRepr_symm_apply_coe (c : ℕ →₀ ℤ) (n : ℕ) :
    speckerRepr.symm c (n : OnePoint ℕ) = c 0 + c (n + 1) := by rfl

/-- Explicit Nöbeling–Specker `ℤ`-basis of `LocallyConstant (OnePoint ℕ) ℤ`: `e 0 = 1` and
`e (n + 1) = 1_{↑n}`. -/
def speckerStepBasis : Module.Basis ℕ ℤ (LocallyConstant (OnePoint ℕ) ℤ) :=
  Module.Basis.ofRepr speckerRepr

@[simp] lemma speckerStepBasis_zero_apply (x : OnePoint ℕ) : speckerStepBasis 0 x = 1 := by
  cases x <;> simp [speckerStepBasis, speckerRepr, speckerInvFun]

@[simp] lemma speckerStepBasis_succ_apply_infty (n : ℕ) : speckerStepBasis (n + 1) ∞ = 0 := by
  simp [speckerStepBasis, speckerRepr, speckerInvFun]

@[simp] lemma speckerStepBasis_succ_apply_coe (n m : ℕ) :
    speckerStepBasis (n + 1) ↑m = if m = n then 1 else 0 := by
  classical
  simp [speckerStepBasis, speckerRepr, speckerInvFun, Finsupp.single_apply, eq_comm]

@[simp] lemma speckerStepBasis_repr_zero (f : LocallyConstant (OnePoint ℕ) ℤ) :
    speckerStepBasis.repr f 0 = f ∞ := by rfl

@[simp] lemma speckerStepBasis_repr_succ (f : LocallyConstant (OnePoint ℕ) ℤ) (n : ℕ) :
    speckerStepBasis.repr f (n + 1) = f ↑n - f ∞ := by rfl

/-- **Nöbeling–Specker duality for `ℕ ∪ {∞}`**: canonical additive isomorphism
`SolidIntMeasureSpace (OnePoint ℕ) ≃+ (ℕ → ℤ)` induced by `speckerStepBasis`. -/
def solidIntMeasureSpeckerEquiv : SolidIntMeasureSpace (OnePoint ℕ) ≃+ (ℕ → ℤ) where
  toFun μ k := μ.integrate (speckerStepBasis k)
  invFun a := (SolidIntMeasureSpace.evalLCEquiv (OnePoint ℕ)).symm
    (speckerStepBasis.constr ℤ a).toAddMonoidHom
  map_add' μ ν := by ext k; exact SolidIntMeasureSpace.integrate_add_left μ ν _
  left_inv μ := (SolidIntMeasureSpace.evalLCEquiv (OnePoint ℕ)).injective <|
    AddMonoidHom.toIntLinearMap_injective <| speckerStepBasis.ext fun k ↦ by
      let e := SolidIntMeasureSpace.evalLCEquiv (OnePoint ℕ)
      change e (e.symm _) _ = _; rw [e.apply_symm_apply]; simp
  right_inv a := by
    let e := SolidIntMeasureSpace.evalLCEquiv (OnePoint ℕ)
    ext k; change e (e.symm _) _ = _; rw [e.apply_symm_apply]; simp

@[simp, grind =] lemma solidIntMeasureSpeckerEquiv_apply
    (μ : SolidIntMeasureSpace (OnePoint ℕ)) (k : ℕ) :
    solidIntMeasureSpeckerEquiv μ k = μ.integrate (speckerStepBasis k) := by rfl

@[simp] lemma solidIntMeasureSpeckerEquiv_symm_integrate (a : ℕ → ℤ) (k : ℕ) :
    (solidIntMeasureSpeckerEquiv.symm a).integrate (speckerStepBasis k) = a k :=
  congr_fun (solidIntMeasureSpeckerEquiv.apply_symm_apply a) k

/-- **Nöbeling–Specker duality theorem**: `SolidIntMeasureSpace (OnePoint ℕ)` is canonically
isomorphic as an abelian group to `ℕ → ℤ` via evaluation on `speckerStepBasis`. -/
theorem solidIntMeasure_eq_freeIntProd_specker :
    ∃ e : SolidIntMeasureSpace (OnePoint ℕ) ≃+ (ℕ → ℤ),
      ∀ (μ : SolidIntMeasureSpace (OnePoint ℕ)) (k : ℕ),
        e μ k = μ.integrate (speckerStepBasis k) :=
  ⟨solidIntMeasureSpeckerEquiv, solidIntMeasureSpeckerEquiv_apply⟩

/-- The condensed product `∏_I ℤ` in `CondensedAb.{u}` built from `discreteRingMod`. -/
abbrev piDiscreteInt (I : Type u) : CondensedAb.{u} :=
  ∏ᶜ (fun _ : ULift.{u + 1} I ↦ discreteRingMod (ULift.{u + 1} ℤ))

/-- Every product `∏_I ℤ` in `CondensedAb.{u}` is condensed solid. -/
theorem isCondensedSolid_piDiscreteInt (I : Type u) : IsCondensedSolid (piDiscreteInt.{u} I) :=
  Condensed.SolidStability.isSolid_prod _ fun _ ↦ isSolid_discrete_bridge (ULift.{u + 1} ℤ) _

/-- Canonical bijection between the chosen Nöbeling basis index of
`LocallyConstant natUnionInftyProfinite ℤ` and `ℕ` via `speckerStepBasis`. -/
def natUnionInftyBasisIndexEquiv :
    Module.Free.ChooseBasisIndex ℤ (LocallyConstant natUnionInftyProfinite ℤ) ≃ ℕ :=
  (Module.Free.chooseBasis ℤ (LocallyConstant natUnionInftyProfinite ℤ)).indexEquiv
    speckerStepBasis

/-- **Nöbeling–Specker isomorphism in `CondensedAb`**: `ℤ[ℕ ∪ {∞}]■ ≅ ∏_ℕ ℤ`. -/
def natUnionInftySolidIsoPiNat :
    (profiniteSolid (ULift.{1} ℤ)).obj natUnionInftyProfinite ≅ piDiscreteInt.{0} ℕ :=
  (profiniteSolidIsoPiDiscrete (ULift.{1} ℤ) natUnionInftyProfinite).trans
    (Pi.reindex (Equiv.ulift.{1}.trans (natUnionInftyBasisIndexEquiv.trans Equiv.ulift.{1}.symm))
      fun _ : ULift.{1} ℕ ↦ discreteRingMod (ULift.{1} ℤ))

@[simp] lemma natUnionInftySolidIsoPiNat_hom_comp_pi (k : ℕ) :
    natUnionInftySolidIsoPiNat.hom ≫
        Pi.π (fun _ : ULift.{1} ℕ ↦ discreteRingMod (ULift.{1} ℤ)) ⟨k⟩ =
      solidEvalLocallyConstant (ULift.{1} ℤ) natUnionInftyProfinite
        (Module.Free.chooseBasis ℤ (LocallyConstant natUnionInftyProfinite ℤ)
          (natUnionInftyBasisIndexEquiv.symm k)) := by
  let f : ULift.{1} ℕ → CondensedAb.{0} := fun _ ↦ discreteRingMod (ULift.{1} ℤ)
  let ε := Equiv.ulift.{1}.trans (natUnionInftyBasisIndexEquiv.trans Equiv.ulift.{1}.symm)
  have hreindex := Pi.reindex_hom_π ε f ⟨natUnionInftyBasisIndexEquiv.symm k⟩
  have hε : ε ⟨natUnionInftyBasisIndexEquiv.symm k⟩ = ⟨k⟩ := by simp [ε]
  rw [hε] at hreindex
  change ((profiniteSolidIsoPiDiscrete (ULift.{1} ℤ) natUnionInftyProfinite).hom ≫
    (Pi.reindex ε f).hom) ≫ _ = _
  rw [Category.assoc, hreindex]
  exact profiniteSolidIsoPiDiscrete_pi (ULift.{1} ℤ) natUnionInftyProfinite
    (natUnionInftyBasisIndexEquiv.symm k)

/-- Universal extension of null sequences in `CondensedAb` across `ℤ[ℕ ∪ {∞}] ⟶ ℤ[ℕ ∪ {∞}]■`. -/
theorem condensedSolid_nullSeq_extends_uniquely (A : CondensedAb.{0}) (hA : IsCondensedSolid A)
    (g : (profiniteFree (ULift.{1} ℤ)).obj natUnionInftyProfinite ⟶ A) :
    ∃! f : (profiniteSolid (ULift.{1} ℤ)).obj natUnionInftyProfinite ⟶ A,
      nullSeqSolidification (ULift.{1} ℤ) ≫ f = g :=
  let _ : CondensedMod.IsSolid (ULift.{1} ℤ) A := hA; nullSeqMap_extends_uniquely_to_solid A g

/-- Universal factorization of null sequences into solid `A` through `piDiscreteInt.{0} ℕ`. -/
theorem condensedSolid_prodNat_nullSeq_extends_uniquely (A : CondensedAb.{0})
    (hA : IsCondensedSolid A) (g : (profiniteFree (ULift.{1} ℤ)).obj natUnionInftyProfinite ⟶ A) :
    ∃! f : piDiscreteInt.{0} ℕ ⟶ A,
      nullSeqSolidification (ULift.{1} ℤ) ≫ natUnionInftySolidIsoPiNat.hom ≫ f = g := by
  obtain ⟨f₀, hf₀, hu⟩ := condensedSolid_nullSeq_extends_uniquely A hA g
  refine ⟨natUnionInftySolidIsoPiNat.inv ≫ f₀, by dsimp only; rw [Iso.hom_inv_id_assoc, hf₀],
    fun f hf ↦ ?_⟩
  rw [← hu (natUnionInftySolidIsoPiNat.hom ≫ f) (by simpa [Category.assoc] using hf),
    Iso.inv_hom_id_assoc]

/-- Every continuous `φ : (ℕ → ℤ) →+ M` into discrete `M` sends `Pi.single n 1` to `c_0(ℕ, M)`. -/
theorem continuous_hom_prodNat_tendsto_zero {M : Type*} [AddCommGroup M]
    [TopologicalSpace M] [DiscreteTopology M] (φ : (ℕ → ℤ) →+ M) (hφ : Continuous φ) :
    Filter.Tendsto (fun n : ℕ ↦ φ (Pi.single n 1)) Filter.atTop (nhds 0) := by
  classical
  obtain ⟨s, u, hu, hsub⟩ := (isOpen_pi_iff.mp (hφ.isOpen_preimage {0} (isOpen_discrete _))) 0
    (by simp)
  rw [nhds_discrete, Filter.tendsto_pure]
  refine Filter.eventually_atTop.mpr ⟨s.sup id + 1, fun n hn ↦ hsub fun i hi ↦ ?_⟩
  have hin : i ≠ n := fun h ↦ by have : n ≤ s.sup id := Finset.le_sup (f := id) (h ▸ hi); omega
  simpa [Pi.single_eq_of_ne hin] using (hu i hi).2

/-- **Discrete-model solid null-sequence extension**: any null sequence `u : ℕ → M` in discrete
`M` extends uniquely to a continuous `φ : (ℕ → ℤ) →+ M` with `φ (Pi.single n 1) = u n`. -/
theorem discrete_nullSeq_extends_uniquely_to_prodNat {M : Type*} [AddCommGroup M]
    [TopologicalSpace M] [DiscreteTopology M] (u : ℕ → M)
    (hu : Filter.Tendsto u Filter.atTop (nhds 0)) :
    ∃! φ : (ℕ → ℤ) →+ M, Continuous φ ∧ ∀ n : ℕ, φ (Pi.single n 1) = u n := by
  classical
  rw [nhds_discrete, Filter.tendsto_pure, Filter.eventually_atTop] at hu; obtain ⟨N, hN⟩ := hu
  let φ₀ : (ℕ → ℤ) →+ M := ⟨⟨fun a ↦ ∑ n ∈ Finset.range N, a n • u n, by simp⟩,
    fun _ _ ↦ by simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib]⟩
  have hcont : Continuous φ₀ := continuous_discrete_rng.mpr fun m ↦ isOpen_pi_iff.mpr fun a ha ↦
    ⟨Finset.range N, fun i ↦ {a i}, fun _ _ ↦ ⟨isOpen_discrete _, rfl⟩, fun b hb ↦ by
      change ∑ n ∈ Finset.range N, b n • u n = m
      rw [Finset.sum_congr rfl fun n hn ↦ by rw [show b n = a n from hb n hn]]; exact ha⟩
  have hval : ∀ n : ℕ, φ₀ (Pi.single n 1) = u n := fun n ↦ by
    by_cases hn : n < N
    · change ∑ k ∈ Finset.range N, (Pi.single n (1 : ℤ) : ℕ → ℤ) k • u k = u n
      rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr hn)
        (fun _ _ hkn ↦ by simp [Pi.single_eq_of_ne hkn])]; simp
    · rw [hN n (Nat.le_of_not_lt hn)]
      change ∑ k ∈ Finset.range N, (Pi.single n (1 : ℤ) : ℕ → ℤ) k • u k = 0
      exact Finset.sum_eq_zero fun k hk ↦ by
        simp [Pi.single_eq_of_ne (fun h : k = n ↦ hn (h ▸ Finset.mem_range.mp hk))]
  refine ⟨φ₀, ⟨hcont, hval⟩, fun φ ⟨hφc, hφv⟩ ↦ ?_⟩
  obtain ⟨s, v, hv, hsub⟩ :=
    (isOpen_pi_iff.mp (hφc.isOpen_preimage {0} (isOpen_discrete _))) 0 (by simp)
  let S := s ∪ Finset.range N; ext a; let aS : ℕ → ℤ := ∑ n ∈ S, a n • Pi.single n 1
  have hφtail : φ (a - aS) = 0 := hsub fun i hi ↦ by
    have haS : aS i = a i := by
      simp only [aS, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_union_left _ hi)
        (fun _ _ hki ↦ by simp [Pi.single_eq_of_ne (Ne.symm hki)])]; simp
    simpa [haS] using (hv i hi).2
  rw [show φ a = φ aS from sub_eq_zero.mp (by rw [← map_sub, hφtail])]
  simp only [aS, map_sum, map_zsmul, hφv]; symm
  change ∑ n ∈ Finset.range N, a n • u n = ∑ x ∈ S, a x • u x
  exact Finset.sum_subset Finset.subset_union_right fun n _ hnr ↦ by
    simp [hN n (Nat.le_of_not_lt (by simpa [Finset.mem_range] using hnr))]

end NobelingSpecker

end

end Condensed.NuclearLiquidSolid
