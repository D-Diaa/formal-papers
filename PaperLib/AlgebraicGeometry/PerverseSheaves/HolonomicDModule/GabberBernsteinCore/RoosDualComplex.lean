module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.HolonomicDModule.GabberBernsteinCore.RegularGradeBounds
public import PaperLib.AlgebraicGeometry.PerverseSheaves.HolonomicDModule.GabberBernsteinCore.WeylGlobalDimension
public import PaperLib.AlgebraicGeometry.HolonomicDModule.HolonomicSixFunctors
public import Mathlib.RingTheory.KrullDimension.Module
public import Mathlib.RingTheory.Regular.Category

import PaperLib.RingTheory.CohenMacaulay.PerfectModule
import PaperLib.RingTheory.CohenMacaulay.Permanence.Constructions
import PaperLib.RingTheory.Depth.Grade
import PaperLib.RingTheory.KrullDimension.Product
import Mathlib.Algebra.Category.ModuleCat.Ext.DimensionShifting
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import TauCeti.Algebra.Category.ModuleCat.Ext.Basic
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Algebra.Homology.Ext.Presentation
import TauCeti.RingTheory.CohenMacaulay.Height
import TauCeti.RingTheory.Depth.Basic
import TauCeti.RingTheory.Depth.WeaklyRegular
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Module
import TauCeti.RingTheory.Localization.Module
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree
import TauCeti.RingTheory.Regular.RegularSequence
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Transpose-Twisted Filtered Dual Complexes and Cohomology Comparison

Constructs the transpose-twisted filtered dual complex of a strict filtered free resolution over
$W_\sigma(K)$ in characteristic zero and proves the graded Ext comparison under standard Lean
axioms.

## Main definitions
- `PaperLib.WeylAlgebra.transposeOp`, `PaperLib.WeylAlgebra.transposeGradedEquiv`,
  `PaperLib.WeylAlgebra.FilteredFreeResolution`, `PaperLib.WeylAlgebra.DualHom`,
  `PaperLib.WeylAlgebra.FilteredFreeResolution.dualFilt`,
  `PaperLib.WeylAlgebra.FilteredFreeResolution.grDualEquiv`, `PaperLib.WeylAlgebra.DualCohom`,
  `PaperLib.WeylAlgebra.dualCohomFilt`.
## Main results
- `PaperLib.WeylAlgebra.transposeOp_mem_bernsteinFiltration`,
  `PaperLib.WeylAlgebra.transposeGradedEquiv_symbol`,
  `PaperLib.WeylAlgebra.FilteredFreeResolution.isGoodModuleFiltration_dualFilt`,
  `PaperLib.WeylAlgebra.FilteredFreeResolution.grDualEquiv_comm`,
  `PaperLib.WeylAlgebra.dualCohomEquivWeylExt`,
  `PaperLib.WeylAlgebra.isGoodModuleFiltration_dualCohomFilt`,
  `PaperLib.WeylAlgebra.moduleFinite_weylExt_of_finite`,
  `PaperLib.WeylAlgebra.subsingleton_dualCohom_of_subsingleton_ext_graded`,
  `PaperLib.WeylAlgebra.supportDim_gr_dualCohom_le_ext`.
## References
* J.-E. Björk, *Rings of Differential Operators*, North-Holland, 1979.
* J.-E. Roos, *Détermination de la dimension homologique globale des algèbres de Weyl*, 1972.
* M. Kashiwara, *D-Modules and Microlocal Calculus*, Amer. Math. Soc., 2003.
* A. Borel et al., *Algebraic D-Modules*, Academic Press, 1987.
-/

public section

open WeylAlgebra CategoryTheory
open scoped DirectSum Pointwise Polynomial

namespace PaperLib.WeylAlgebra

/-! ### 1. Transpose Anti-Involution and Graded Algebra Involution -/

section TransposeFiltrationAndGraded

open Algebra.Filtration

section

variable (K : Type*) {σ : Type*} [Field K]

/-- Transpose anti-involution `w ↦ (transposeAlgEquiv K σ w).unop` on `WeylAlgebra K σ`. -/
@[expose]
noncomputable def transposeOp (w : WeylAlgebra K σ) : WeylAlgebra K σ :=
  (transposeAlgEquiv K σ w).unop

/-- Definitional expansion of `WeylAlgebra.transposeOp`. -/
theorem transposeOp_def (w : WeylAlgebra K σ) :
    transposeOp K w = (transposeAlgEquiv K σ w).unop := by rfl

@[simp] theorem transposeOp_zero : transposeOp K (0 : WeylAlgebra K σ) = 0 := by
  simp [transposeOp]

@[simp] theorem transposeOp_one : transposeOp K (1 : WeylAlgebra K σ) = 1 := by
  simp [transposeOp]

@[simp] theorem transposeOp_add (a b : WeylAlgebra K σ) :
    transposeOp K (a + b) = transposeOp K a + transposeOp K b := by
  simp [transposeOp]

@[simp] theorem transposeOp_neg (a : WeylAlgebra K σ) :
    transposeOp K (-a) = -transposeOp K a := by
  simp [transposeOp]

@[simp] theorem transposeOp_mul (a b : WeylAlgebra K σ) :
    transposeOp K (a * b) = transposeOp K b * transposeOp K a := by
  simp [transposeOp]

@[simp] theorem transposeOp_smul (c : K) (a : WeylAlgebra K σ) :
    transposeOp K (c • a) = c • transposeOp K a := by
  simp [transposeOp]

@[simp] theorem transposeOp_algebraMap (c : K) :
    transposeOp K (algebraMap K (WeylAlgebra K σ) c) = algebraMap K (WeylAlgebra K σ) c := by
  simp [transposeOp, Algebra.algebraMap_eq_smul_one]

@[simp] theorem transposeOp_X (i : σ) :
    transposeOp K (X K i) = X K i := by
  simp [transposeOp]

@[simp] theorem transposeOp_D (i : σ) :
    transposeOp K (D K i) = -D K i := by
  simp [transposeOp]

@[simp] theorem transposeOp_invol (w : WeylAlgebra K σ) :
    transposeOp K (transposeOp K w) = w := by
  induction w using WeylAlgebra.induction_on with
  | halg _ | hX _ | hD _ => simp
  | hadd _ _ h₁ h₂ => rw [transposeOp_add, transposeOp_add, h₁, h₂]
  | hmul _ _ h₁ h₂ => rw [transposeOp_mul, transposeOp_mul, h₁, h₂]

private theorem transposeOp_mem_one {w : WeylAlgebra K σ}
    (hw : w ∈ bernsteinFiltration K σ 1) : transposeOp K w ∈ bernsteinFiltration K σ 1 := by
  rw [bernsteinFiltration_one, Submodule.one_eq_span, ← Submodule.span_union] at hw ⊢
  induction hw using Submodule.span_induction with
  | mem y hy =>
    rcases hy with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [transposeOp_one]; exact Submodule.subset_span (Or.inl rfl)
    · rw [transposeOp_X]; exact Submodule.subset_span (Or.inr (Or.inl ⟨i, rfl⟩))
    · rw [transposeOp_D]; exact neg_mem (Submodule.subset_span (Or.inr (Or.inr ⟨i, rfl⟩)))
  | zero => rw [transposeOp_zero]; exact zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [transposeOp_add]; exact add_mem h₁ h₂
  | smul c _ _ h => rw [transposeOp_smul]; exact Submodule.smul_mem _ c h

/-- `transposeOp` preserves every degree of `bernsteinFiltration K σ`. -/
theorem transposeOp_mem_bernsteinFiltration {m : ℕ} {w : WeylAlgebra K σ}
    (hw : w ∈ bernsteinFiltration K σ m) : transposeOp K w ∈ bernsteinFiltration K σ m := by
  induction m generalizing w with
  | zero =>
    rcases Submodule.mem_one.mp (bernsteinFiltration_zero (k := K) (σ := σ) ▸ hw) with ⟨r, rfl⟩
    rw [bernsteinFiltration_zero, Submodule.mem_one]
    exact ⟨r, by simp⟩
  | succ m ih =>
    rw [bernsteinFiltration_eq_pow_generators, pow_succ'] at hw
    refine Submodule.mul_induction_on hw (fun a ha b hb ↦ ?_) fun _ _ hx hy ↦
      (transposeOp_add K _ _).symm ▸ add_mem hx hy
    exact (transposeOp_mul K a b).symm ▸ bernsteinFiltration_mul_le m 1 (Submodule.mul_mem_mul
      (ih (by rwa [bernsteinFiltration_eq_pow_generators]))
      (transposeOp_mem_one K (by rwa [bernsteinFiltration_eq_pow_generators, pow_one])))

private noncomputable def transposeFiltLin (p : ℕ) :
    bernsteinFiltration K σ p →ₗ[K] bernsteinFiltration K σ p :=
  ⟨⟨fun a ↦ ⟨transposeOp K a.1, transposeOp_mem_bernsteinFiltration K a.2⟩,
    fun _ _ ↦ Subtype.ext (transposeOp_add K _ _)⟩,
    fun _ _ ↦ Subtype.ext (transposeOp_smul K _ _)⟩

end

private noncomputable def transposeGradedAlgHom (K σ : Type*) [Field K] [CharZero K] :
    AssociatedGraded (bernsteinFiltration K σ) →ₐ[K]
      AssociatedGraded (bernsteinFiltration K σ) :=
  (associatedGradedBernsteinEquiv K σ).toAlgHom.comp ((MvPolynomial.aeval (Sum.elim
    (fun i ↦ MvPolynomial.X (Sum.inl i)) (fun i ↦ -MvPolynomial.X (Sum.inr i)))).comp
      (associatedGradedBernsteinEquiv K σ).symm.toAlgHom)

/-- Graded `K`-algebra involution on `AssociatedGraded (bernsteinFiltration K σ)` sending
`x_i ↦ x_i` and `ξ_i ↦ -ξ_i`. -/
noncomputable def transposeGradedEquiv (K σ : Type*) [Field K] [CharZero K] :
    AssociatedGraded (bernsteinFiltration K σ) ≃ₐ[K]
      AssociatedGraded (bernsteinFiltration K σ) :=
  have hinvol : ∀ z, transposeGradedAlgHom K σ (transposeGradedAlgHom K σ z) = z := fun z ↦ by
    obtain ⟨p, rfl⟩ := (associatedGradedBernsteinEquiv K σ).surjective z
    exact AlgHom.congr_fun (MvPolynomial.algHom_ext (by
      rintro (i | i) <;> simp [transposeGradedAlgHom]) : (transposeGradedAlgHom K σ).comp
        ((transposeGradedAlgHom K σ).comp (associatedGradedBernsteinEquiv K σ).toAlgHom) =
          (associatedGradedBernsteinEquiv K σ).toAlgHom) p
  AlgEquiv.ofAlgHom (transposeGradedAlgHom K σ) (transposeGradedAlgHom K σ)
    (AlgHom.ext hinvol) (AlgHom.ext hinvol)

/-- The graded involution `transposeGradedEquiv K σ` is self-inverse (`symm = self`). -/
theorem transposeGradedEquiv_symm_eq (K σ : Type*) [Field K] [CharZero K] :
    (transposeGradedEquiv K σ).symm = transposeGradedEquiv K σ := by
  ext z; rfl

/-- `transposeGradedEquiv` is an involution on `AssociatedGraded (bernsteinFiltration K σ)`. -/
@[simp] theorem transposeGradedEquiv_invol (K σ : Type*) [Field K] [CharZero K]
    (r : AssociatedGraded (bernsteinFiltration K σ)) :
    transposeGradedEquiv K σ (transposeGradedEquiv K σ r) = r :=
  (transposeGradedEquiv K σ).apply_symm_apply r

private theorem symbol_congr_deg {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {F : ℕ → Submodule R A} {m n : ℕ} (h : m = n) {a b : A} (ha : a ∈ F m) (hb : b ∈ F n)
    (hab : a = b) : symbol F m ⟨a, ha⟩ = symbol F n ⟨b, hb⟩ := by subst h; subst hab; rfl

private theorem transposeGradedEquiv_symbol_one (K σ : Type*) [Field K] [CharZero K]
    (a : bernsteinFiltration K σ 1) : transposeGradedEquiv K σ (symbol (bernsteinFiltration K σ) 1
      a) = symbol (bernsteinFiltration K σ) 1 (transposeFiltLin K 1 a) := by
  have h1 : (Submodule.span K ({1} ∪ generators K σ) : Submodule K (WeylAlgebra K σ)) =
      bernsteinFiltration K σ 1 := by
    rw [bernsteinFiltration_one, Submodule.one_eq_span, Submodule.span_union]
  rcases a with ⟨w, hw⟩; have hw' : w ∈ Submodule.span K ({1} ∪ generators K σ) := h1 ▸ hw
  induction hw' using Submodule.span_induction with
  | mem y hy =>
    rcases hy with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [(symbol_eq_zero_iff _ ⟨1, h1 ▸ Submodule.subset_span (Or.inl rfl)⟩).mpr
        (by simp [prev_succ]), map_zero]; symm; rw [symbol_eq_zero_iff]
      simp [transposeFiltLin, prev_succ]
    · rw [← associatedGradedBernsteinEquiv_X_inl K σ i]
      change transposeGradedAlgHom K σ (associatedGradedBernsteinEquiv K σ _) = _
      simp only [transposeGradedAlgHom, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom,
        Function.comp_apply, AlgEquiv.symm_apply_apply, MvPolynomial.aeval_X, Sum.elim_inl]
      rw [associatedGradedBernsteinEquiv_X_inl]
      exact symbol_congr_deg rfl _ _ (by dsimp only [transposeFiltLin]; simp)
    · have hs : symbol (bernsteinFiltration K σ) 1 (transposeFiltLin K 1
          ⟨D K i, D_mem_bernsteinFiltration_one i⟩) =
          -symbol (bernsteinFiltration K σ) 1 ⟨D K i, D_mem_bernsteinFiltration_one i⟩ :=
        (symbol (bernsteinFiltration K σ) 1).map_neg _ ▸
          symbol_congr_deg rfl _ _ (by simp)
      rw [hs, ← associatedGradedBernsteinEquiv_X_inr K σ i]
      change transposeGradedAlgHom K σ (associatedGradedBernsteinEquiv K σ _) = _
      simp [transposeGradedAlgHom]
  | zero => simp [show (⟨0, h1 ▸ zero_mem _⟩ : bernsteinFiltration K σ 1) = 0 from rfl]
  | add x y hx hy ih₁ ih₂ =>
    simpa only [show (⟨x + y, h1 ▸ add_mem hx hy⟩ : bernsteinFiltration K σ 1) =
      ⟨x, h1 ▸ hx⟩ + ⟨y, h1 ▸ hy⟩ from rfl, map_add]
      using congrArg₂ (· + ·) (ih₁ (h1 ▸ hx)) (ih₂ (h1 ▸ hy))
  | smul c z hz ihz =>
    simpa only [show (⟨c • z, h1 ▸ Submodule.smul_mem _ c hz⟩ : bernsteinFiltration K σ 1) =
      c • ⟨z, h1 ▸ hz⟩ from rfl, LinearMap.map_smul, map_smul]
      using congrArg (c • ·) (ihz (h1 ▸ hz))

/-- Action of `transposeGradedEquiv` on the principal symbol of a degree-`p` element. -/
theorem transposeGradedEquiv_symbol (K σ : Type*) [Field K] [CharZero K] {p : ℕ}
    (a : bernsteinFiltration K σ p) : transposeGradedEquiv K σ (symbol (bernsteinFiltration K σ) p
      a) = symbol (bernsteinFiltration K σ) p ⟨transposeOp K a.1,
        transposeOp_mem_bernsteinFiltration K a.2⟩ := by
  induction p with
  | zero =>
    rcases a with ⟨w, hw⟩
    rcases Submodule.mem_one.mp (bernsteinFiltration_zero (k := K) (σ := σ) ▸ hw) with ⟨r, rfl⟩
    rw [show (⟨algebraMap K (WeylAlgebra K σ) r, hw⟩ : bernsteinFiltration K σ 0) =
      r • ⟨1, SetLike.one_mem_graded _⟩ from Subtype.ext (Algebra.algebraMap_eq_smul_one r),
      (symbol _ 0).map_smul, map_smul, symbol_one, map_one, ← symbol_one (bernsteinFiltration K σ),
      ← (symbol _ 0).map_smul]; exact symbol_congr_deg rfl _ _ (by simp)
  | succ p ih =>
    rcases a with ⟨w, hw⟩
    have hpow : w ∈ (1 ⊔ Submodule.span K (generators K σ)) *
        (1 ⊔ Submodule.span K (generators K σ)) ^ p := by
      rw [← pow_succ', ← bernsteinFiltration_eq_pow_generators]; exact hw
    exact (Submodule.mul_induction_on hpow (C := fun z ↦ ∃ hz : z ∈ bernsteinFiltration K σ (p + 1),
        transposeGradedEquiv K σ (symbol (bernsteinFiltration K σ) (p + 1) ⟨z, hz⟩) = symbol
          (bernsteinFiltration K σ) (p + 1) ⟨transposeOp K z,
            transposeOp_mem_bernsteinFiltration K hz⟩)
      (fun u hu v hv ↦ by
        have hu' : u ∈ bernsteinFiltration K σ 1 := by
          rw [bernsteinFiltration_eq_pow_generators, pow_one]; exact hu
        have hv' : v ∈ bernsteinFiltration K σ p := by
          rw [bernsteinFiltration_eq_pow_generators]; exact hv
        have huv := bernsteinFiltration_mul_le 1 p (Submodule.mul_mem_mul hu' hv')
        refine ⟨by rwa [Nat.add_comm] at huv, ?_⟩
        rw [symbol_congr_deg (Nat.add_comm p 1) _ huv rfl, ← symbol_mul_symbol _ ⟨u, hu'⟩ ⟨v, hv'⟩,
          map_mul, transposeGradedEquiv_symbol_one, ih ⟨v, hv'⟩, mul_comm,
          symbol_mul_symbol _ ⟨transposeOp K v, _⟩ (transposeFiltLin K 1 ⟨u, hu'⟩)]
        exact symbol_congr_deg rfl _ _ (by simp [transposeFiltLin]))
      fun x y ⟨hx, ihx⟩ ⟨hy, ihy⟩ ↦ ⟨add_mem hx hy, by
        rw [show (⟨x + y, add_mem hx hy⟩ : bernsteinFiltration K σ (p + 1)) =
          ⟨x, hx⟩ + ⟨y, hy⟩ from rfl, map_add, map_add, ihx, ihy, ← map_add]
        exact symbol_congr_deg rfl _ _ (transposeOp_add K x y).symm⟩).2

end TransposeFiltrationAndGraded

/-! ### 2. Strict Filtered Free Resolutions and Transpose-Twisted Dual Complexes -/

section DualComplexSetup

open Algebra.Filtration
universe u

private noncomputable abbrev bF (K σ : Type u) [Field K] := bernsteinFiltration K σ
private noncomputable abbrev grB (K σ : Type u) [Field K] := AssociatedGraded (bF K σ)
private noncomputable abbrev symB (K σ : Type u) [Field K] (p : ℕ) := symbol (bF K σ) p
private noncomputable abbrev freeF (K σ : Type u) [Field K] {r : ℕ} (deg : Fin r → ℕ) :=
  bernsteinFreeFiltration K σ deg

private theorem comapMem {K σ : Type u} [Field K] {r : ℕ} {deg : Fin r → ℕ} {m : ℕ}
    {v : Fin r → WeylAlgebra K σ} (hv : v ∈ freeF K σ deg m) (i : Fin r) (hi : deg i ≤ m) :
    v i ∈ bF K σ (m - deg i) := by
  have h := (mem_bernsteinFreeFiltration_iff K σ deg m v).mp hv i
  rwa [bernsteinShiftFiltration_ge K σ hi] at h

private theorem comapZero {K σ : Type u} [Field K] {r : ℕ} {deg : Fin r → ℕ} {m : ℕ}
    {v : Fin r → WeylAlgebra K σ} (hv : v ∈ freeF K σ deg m) (i : Fin r) (hi : m < deg i) :
    v i = 0 := by
  have h := (mem_bernsteinFreeFiltration_iff K σ deg m v).mp hv i
  rwa [bernsteinShiftFiltration_lt K σ hi, Submodule.mem_bot] at h

/-- Filtered `WeylAlgebra K σ`-module state equipped with a good Bernstein filtration `Γ`,
iterated via strict filtered free presentations. -/
structure FilteredFreeResolution (K σ : Type u) [Field K] [CharZero K] [Fintype σ] where
  /-- Underlying `WeylAlgebra K σ`-module. -/
  N : Type u
  /-- Additive commutative group structure on `N`. -/
  [addN : AddCommGroup N]
  /-- `K`-module structure on `N`. -/
  [modK : Module K N]
  /-- `WeylAlgebra K σ`-module structure on `N`. -/
  [modD : Module (WeylAlgebra K σ) N]
  /-- Scalar tower compatibility `K → WeylAlgebra K σ → N`. -/
  [scalN : IsScalarTower K (WeylAlgebra K σ) N]
  /-- Good `bernsteinFiltration K σ`-module filtration on `N`. -/
  Γ : ℕ → Submodule K N
  /-- Filtered module compatibility for `Γ`. -/
  [filtN : IsModuleFiltration (bernsteinFiltration K σ) (prev (bernsteinFiltration K σ))
    Γ (modulePrev Γ)]
  /-- Goodness (`IsGoodModuleFiltration`) of `Γ`. -/
  goodN : IsGoodModuleFiltration (bernsteinFiltration K σ) Γ

attribute [instance] FilteredFreeResolution.addN FilteredFreeResolution.modK
  FilteredFreeResolution.modD FilteredFreeResolution.scalN FilteredFreeResolution.filtN

/-- One strict filtered free presentation step for a `FilteredFreeResolution` state `S`. -/
structure FilteredFreeResolutionStep (K σ : Type u) [Field K] [CharZero K] [Fintype σ]
    (S : FilteredFreeResolution K σ) where
  /-- Free rank of the presentation. -/
  r : ℕ
  /-- Generator filtration degrees. -/
  deg : Fin r → ℕ
  /-- Surjective `WeylAlgebra K σ`-linear presentation map onto `S.N`. -/
  pi : (Fin r → WeylAlgebra K σ) →ₗ[WeylAlgebra K σ] S.N
  /-- Surjectivity of `pi`. -/
  surj : Function.Surjective pi
  /-- Filtered compatibility between `bernsteinFreeFiltration K σ deg` and `S.Γ`. -/
  hfilt : IsFilteredLinearMap (bernsteinFreeFiltration K σ deg) S.Γ pi
  /-- Induced subspace filtration on `ker pi` is good. -/
  goodKer : IsGoodModuleFiltration (bernsteinFiltration K σ)
    (subspaceFiltration (bernsteinFreeFiltration K σ deg) (LinearMap.ker pi))
  /-- Associated graded map of `ker pi ↪ free` is injective. -/
  inj : Function.Injective (mapAssociatedGradedModule (bernsteinFiltration K σ)
    (isFilteredLinearMap_pullback (bernsteinFreeFiltration K σ deg) (LinearMap.ker pi).subtype))
  /-- Associated graded map of `pi` is surjective. -/
  surjGr : Function.Surjective (mapAssociatedGradedModule (bernsteinFiltration K σ) hfilt)
  /-- Exactness of the associated graded short sequence `0 → gr(ker pi) → gr(free) → gr(S.N)`. -/
  exactGr : Function.Exact (mapAssociatedGradedModule (bernsteinFiltration K σ)
    (isFilteredLinearMap_pullback (bernsteinFreeFiltration K σ deg) (LinearMap.ker pi).subtype))
    (mapAssociatedGradedModule (bernsteinFiltration K σ) hfilt)

section

variable {K σ : Type u} [Field K] [CharZero K] [Fintype σ]

/-- Chosen strict filtered free presentation step for `S`. -/
noncomputable def FilteredFreeResolution.step (S : FilteredFreeResolution K σ) :
    FilteredFreeResolutionStep K σ S :=
  Classical.choice <| let ⟨r, deg, pi, h1, _, h3, h4, h5, h6, h7⟩ :=
    exists_strict_filtered_free_presentation K σ S.N S.Γ S.goodN
    ⟨⟨r, deg, pi, h1, h3, h4, h5, h6, h7⟩⟩

/-- Iterated `k`-th syzygy state of a strict filtered free resolution starting from `init`. -/
@[expose] noncomputable def FilteredFreeResolution.iter (init : FilteredFreeResolution K σ) :
    ℕ → FilteredFreeResolution K σ
  | 0 => init
  | k + 1 => let S := init.iter k
    ⟨LinearMap.ker S.step.pi,
      subspaceFiltration (bernsteinFreeFiltration K σ S.step.deg) (LinearMap.ker S.step.pi),
      S.step.goodKer⟩

@[simp] theorem FilteredFreeResolution.iter_zero (init : FilteredFreeResolution K σ) :
    init.iter 0 = init := rfl

@[simp] theorem FilteredFreeResolution.iter_succ (init : FilteredFreeResolution K σ) (k : ℕ) :
    init.iter (k + 1) = ⟨LinearMap.ker (init.iter k).step.pi,
      subspaceFiltration (bernsteinFreeFiltration K σ (init.iter k).step.deg)
        (LinearMap.ker (init.iter k).step.pi),
      (init.iter k).step.goodKer⟩ := rfl

/-- Rank of the `k`-th free module in the strict filtered resolution. -/
noncomputable abbrev FilteredFreeResolution.itR (init : FilteredFreeResolution K σ) (k : ℕ) :
    ℕ :=
  (init.iter k).step.r

/-- Degree shifts of the `k`-th free module in the strict filtered resolution. -/
noncomputable abbrev FilteredFreeResolution.itD (init : FilteredFreeResolution K σ) (k : ℕ) :
    Fin (init.itR k) → ℕ :=
  (init.iter k).step.deg

/-- Inductive free resolution `resD` of `init.N` over `WeylAlgebra K σ`. -/
noncomputable abbrev FilteredFreeResolution.resD (init : FilteredFreeResolution K σ) :
    InductiveResolution (WeylAlgebra K σ) where
  N k := (init.iter k).N
  addN k := (init.iter k).addN
  modN k := (init.iter k).modD
  F k := Fin (init.itR k) → WeylAlgebra K σ
  π k := (init.iter k).step.pi
  surj k := (init.iter k).step.surj
  ι k := (LinearMap.ker (init.iter k).step.pi).subtype
  inj _ := Subtype.val_injective
  exact _ x := ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩

/-- Associated graded inductive free resolution `resP` of `gr(init.Γ)` over
`AssociatedGraded (bernsteinFiltration K σ)`. -/
noncomputable abbrev FilteredFreeResolution.resP (init : FilteredFreeResolution K σ) :
    @InductiveResolution (AssociatedGraded (bernsteinFiltration K σ))
      (inferInstance : CommRing (AssociatedGraded (bernsteinFiltration K σ))).toRing where
  N k := AssociatedGradedModule (init.iter k).Γ
  F k := AssociatedGradedModule (bernsteinFreeFiltration K σ (init.itD k))
  projF k := let _ := moduleFree_associatedGraded_bernsteinFreeFiltration K σ (init.itD k)
    Module.Projective.of_free
  π k := mapAssociatedGradedModule (bernsteinFiltration K σ) (init.iter k).step.hfilt
  surj k := (init.iter k).step.surjGr
  ι k := mapAssociatedGradedModule (bernsteinFiltration K σ) (isFilteredLinearMap_pullback
    (bernsteinFreeFiltration K σ (init.itD k)) (LinearMap.ker (init.iter k).step.pi).subtype)
  inj k := (init.iter k).step.inj
  exact k := (init.iter k).step.exactGr

/-- Differential `F (k + 1) →ₗ F k` of the strict filtered free resolution. -/
@[expose] noncomputable def FilteredFreeResolution.resDDiff (init : FilteredFreeResolution K σ)
    (k : ℕ) :
    (Fin (init.itR (k + 1)) → WeylAlgebra K σ) →ₗ[WeylAlgebra K σ]
      (Fin (init.itR k) → WeylAlgebra K σ) :=
  (LinearMap.ker (init.iter k).step.pi).subtype.comp (init.iter (k + 1)).step.pi

/-- Definitional expansion of `FilteredFreeResolution.resDDiff`. -/
theorem FilteredFreeResolution.resDDiff_def (init : FilteredFreeResolution K σ) (k : ℕ) :
    init.resDDiff k =
      (LinearMap.ker (init.iter k).step.pi).subtype.comp (init.iter (k + 1)).step.pi := by rfl

/-- `init.resDDiff k` is filtered with respect to the shifted Bernstein filtrations. -/
theorem FilteredFreeResolution.resDDiff_filtered (init : FilteredFreeResolution K σ) (k : ℕ) :
    IsFilteredLinearMap (bernsteinFreeFiltration K σ (init.itD (k + 1)))
      (bernsteinFreeFiltration K σ (init.itD k)) (init.resDDiff k) :=
  (isFilteredLinearMap_pullback (bernsteinFreeFiltration K σ (init.itD k))
    (LinearMap.ker (init.iter k).step.pi).subtype).comp (init.iter (k + 1)).step.hfilt

/-- The differential of `init.resP` is the associated graded map of `init.resDDiff k`. -/
theorem FilteredFreeResolution.resP_diff_eq (init : FilteredFreeResolution K σ) (k : ℕ) :
    init.resP.diff k =
      mapAssociatedGradedModule (bernsteinFiltration K σ) (init.resDDiff_filtered k) :=
  (mapAssociatedGradedModule_comp (bernsteinFiltration K σ)
    (isFilteredLinearMap_pullback (bernsteinFreeFiltration K σ (init.itD k))
      (LinearMap.ker (init.iter k).step.pi).subtype) (init.iter (k + 1)).step.hfilt).symm

end

/-- Left `WeylAlgebra K σ`-module wrapper on `F →ₗ[WeylAlgebra K σ] WeylAlgebra K σ` using the
right transpose action `(w • φ) x = φ x * transposeOp K w`. -/
@[ext] structure DualHom (K σ : Type u) [Field K] (F : Type u)
    [AddCommGroup F] [Module (WeylAlgebra K σ) F] where
  /-- Underlying `WeylAlgebra K σ`-linear map `F →ₗ W_σ(K)`. -/
  val : F →ₗ[WeylAlgebra K σ] WeylAlgebra K σ

section DualHomInst

variable (K σ : Type u) [Field K] (F : Type u) [AddCommGroup F] [Module (WeylAlgebra K σ) F]

/-- Additive commutative group structure on `DualHom K σ F`. -/
noncomputable instance instAddCommGroupDualHom : AddCommGroup (DualHom K σ F) :=
  (⟨DualHom.val, DualHom.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
    DualHom K σ F ≃ (F →ₗ[WeylAlgebra K σ] WeylAlgebra K σ)).addCommGroup

@[simp] theorem DualHom.val_zero : (0 : DualHom K σ F).val = 0 := rfl

@[simp] theorem DualHom.val_add (φ ψ : DualHom K σ F) : (φ + ψ).val = φ.val + ψ.val := rfl

@[simp] theorem DualHom.val_neg (φ : DualHom K σ F) : (-φ).val = -φ.val := rfl

@[simp] theorem DualHom.val_sub (φ ψ : DualHom K σ F) : (φ - ψ).val = φ.val - ψ.val := rfl

/-- Left scalar action of `WeylAlgebra K σ` on `DualHom K σ F` via `transposeOp`. -/
noncomputable instance instSMulWeylDualHom : SMul (WeylAlgebra K σ) (DualHom K σ F) :=
  ⟨fun w φ ↦ ⟨⟨⟨fun x ↦ φ.val x * transposeOp K w, fun _ _ ↦ by rw [map_add, add_mul]⟩,
    fun _ _ ↦ by simp [mul_assoc]⟩⟩⟩

@[simp] theorem DualHom.val_smul_apply (w : WeylAlgebra K σ) (φ : DualHom K σ F) (x : F) :
    (w • φ).val x = φ.val x * transposeOp K w := rfl

/-- Left `WeylAlgebra K σ`-module structure on `DualHom K σ F`. -/
noncomputable instance instModuleWeylDualHom :
    Module (WeylAlgebra K σ) (DualHom K σ F) where
  one_smul _ := DualHom.ext <| LinearMap.ext fun _ ↦ by
    change _ * transposeOp K 1 = _; simp
  mul_smul _ _ _ := DualHom.ext <| LinearMap.ext fun _ ↦ by
    change _ * transposeOp K (_ * _) = _ * transposeOp K _ * transposeOp K _
    rw [transposeOp_mul, mul_assoc]
  smul_zero _ := DualHom.ext <| LinearMap.ext fun _ ↦
    show (0 : F →ₗ[WeylAlgebra K σ] WeylAlgebra K σ) _ * _ =
      (0 : F →ₗ[WeylAlgebra K σ] WeylAlgebra K σ) _ by simp
  smul_add _ _ _ := DualHom.ext <| LinearMap.ext fun _ ↦ add_mul _ _ _
  add_smul _ _ _ := DualHom.ext <| LinearMap.ext fun _ ↦ by
    change _ * transposeOp K (_ + _) = _ * _ + _ * _; rw [transposeOp_add, mul_add]
  zero_smul _ := DualHom.ext <| LinearMap.ext fun _ ↦ by
    change _ * transposeOp K 0 = _; simp

/-- Restricted `K`-module structure on `DualHom K σ F`. -/
noncomputable instance instModuleKDualHom : Module K (DualHom K σ F) :=
  Module.compHom (DualHom K σ F) (algebraMap K (WeylAlgebra K σ))

/-- Scalar tower compatibility `K → WeylAlgebra K σ → DualHom K σ F`. -/
instance instIsScalarTowerKDualHom : IsScalarTower K (WeylAlgebra K σ) (DualHom K σ F) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

end DualHomInst

private noncomputable def dualCoordEquiv (K σ : Type u) [Field K] (r : ℕ) :
    DualHom K σ (Fin r → WeylAlgebra K σ) ≃ₗ[K] (Fin r → WeylAlgebra K σ) where
  toFun φ i := φ.val (Pi.single i 1)
  invFun v := ⟨∑ i : Fin r, (LinearMap.mulRight (WeylAlgebra K σ) (v i)).comp (LinearMap.proj i)⟩
  left_inv φ := DualHom.ext (LinearMap.ext fun x ↦ by
    conv_rhs => rw [show x = ∑ i : Fin r, x i • Pi.single i 1 by ext; simp [Pi.single_apply]]
    simp [LinearMap.sum_apply])
  right_inv v := by ext j; simp [LinearMap.sum_apply, Pi.single_apply, ite_mul]
  map_add' _ _ := rfl
  map_smul' c φ := by
    ext i; change φ.val (Pi.single i 1) * transposeOp K (algebraMap K (WeylAlgebra K σ) c) =
      c • φ.val (Pi.single i 1); simp [Algebra.algebraMap_eq_smul_one]

section DualFiltDefs

variable {K σ : Type u} [Field K] [CharZero K] [Fintype σ]

/-- Uniform degree bound `1 + sup_{k ≤ 2|σ| + 2} sup_i deg(k, i)` for dual degree shifts. -/
noncomputable def FilteredFreeResolution.boundB (init : FilteredFreeResolution K σ) : ℕ :=
  1 + (Finset.range (2 * Fintype.card σ + 3)).sup fun k ↦ Finset.univ.sup (init.itD k)

/-- Strict upper bound `init.itD k i < init.boundB` for `k ≤ 2 * Fintype.card σ + 2`. -/
theorem FilteredFreeResolution.deg_lt_boundB (init : FilteredFreeResolution K σ) {k : ℕ}
    (hk : k ≤ 2 * Fintype.card σ + 2) (i : Fin (init.itR k)) : init.itD k i < init.boundB :=
  have hle : init.itD k i ≤
      (Finset.range (2 * Fintype.card σ + 3)).sup fun k ↦ Finset.univ.sup (init.itD k) :=
    (Finset.le_sup (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun k ↦ Finset.univ.sup (init.itD k))
        (Finset.mem_range.mpr (by omega)))
  by rw [FilteredFreeResolution.boundB]; omega

/-- Shifted Bernstein filtration on `DualHom K σ (Fin (init.itR k) → WeylAlgebra K σ)` with
coordinate shifts `init.boundB - init.itD k i`. -/
noncomputable def FilteredFreeResolution.dualFilt (init : FilteredFreeResolution K σ)
    (k m : ℕ) : Submodule K (DualHom K σ (Fin (init.itR k) → WeylAlgebra K σ)) :=
  (bernsteinFreeFiltration K σ (fun i ↦ init.boundB - init.itD k i) m).comap
    (dualCoordEquiv K σ (init.itR k)).toLinearMap

/-- Membership characterization for `FilteredFreeResolution.dualFilt`. -/
theorem FilteredFreeResolution.mem_dualFilt_iff (init : FilteredFreeResolution K σ)
    (k m : ℕ) (φ : DualHom K σ (Fin (init.itR k) → WeylAlgebra K σ)) :
    φ ∈ init.dualFilt k m ↔ ∀ i : Fin (init.itR k),
      φ.val (Pi.single i 1) ∈ bernsteinShiftFiltration K σ (init.boundB - init.itD k i) m :=
  mem_bernsteinFreeFiltration_iff K σ (fun i ↦ init.boundB - init.itD k i) m
    (dualCoordEquiv K σ (init.itR k) φ)

/-- Monotonicity of `init.dualFilt k`. -/
theorem FilteredFreeResolution.dualFilt_mono (init : FilteredFreeResolution K σ) (k : ℕ) :
    Monotone (init.dualFilt k) :=
  fun _ _ hmn ↦ Submodule.comap_mono (bernsteinFreeFiltration_mono K σ _ hmn)

/-- Graded scalar multiplication compatibility for `init.dualFilt k`. -/
instance FilteredFreeResolution.instGrDualFilt {init : FilteredFreeResolution K σ} (k : ℕ) :
    SetLike.GradedSMul (bernsteinFiltration K σ) (init.dualFilt k) where
  smul_mem {p q} a φ ha hφ := by
    rw [FilteredFreeResolution.mem_dualFilt_iff] at hφ ⊢
    intro i; change φ.val (Pi.single i 1) * transposeOp K a ∈
      bernsteinShiftFiltration K σ (init.boundB - init.itD k i) (p + q)
    have hφi := hφ i; by_cases hq : q < init.boundB - init.itD k i
    · rw [bernsteinShiftFiltration_lt K σ hq, Submodule.mem_bot] at hφi
      change φ.val (Pi.single i 1) = 0 at hφi; rw [hφi, zero_mul]; exact zero_mem _
    · have hdq := not_lt.mp hq; rw [bernsteinShiftFiltration_ge K σ hdq] at hφi
      rw [bernsteinShiftFiltration_ge K σ (hdq.trans (Nat.le_add_left q p)),
        Nat.add_sub_assoc hdq, add_comm]
      exact bernsteinFiltration_mul_le _ p
        (Submodule.mul_mem_mul hφi (transposeOp_mem_bernsteinFiltration K ha))

/-- Filtered module structure on `DualHom` induced by `init.dualFilt k`. -/
instance FilteredFreeResolution.instModDualFilt {init : FilteredFreeResolution K σ} (k : ℕ) :
    IsModuleFiltration (bernsteinFiltration K σ) (prev (bernsteinFiltration K σ))
      (init.dualFilt k) (modulePrev (init.dualFilt k)) :=
  isModuleFiltration (init.dualFilt_mono k)

/-- Exhaustiveness of `init.dualFilt k`. -/
instance FilteredFreeResolution.instExhDualFilt {init : FilteredFreeResolution K σ} (k : ℕ) :
    IsExhaustiveModule (init.dualFilt k) :=
  (isExhaustiveModule_iff_forall_exists_mem (init.dualFilt_mono k)).mpr fun φ ↦
    exists_mem_module (freeF K σ (fun i ↦ init.boundB - init.itD k i))
      (dualCoordEquiv K σ (init.itR k) φ)

/-- Degree-zero piece `init.dualFilt k 0` vanishes whenever `k ≤ 2 * Fintype.card σ + 2`. -/
theorem FilteredFreeResolution.dualFilt_zero_eq_bot (init : FilteredFreeResolution K σ) {k : ℕ}
    (hk : k ≤ 2 * Fintype.card σ + 2) : init.dualFilt k 0 = ⊥ := by
  rw [eq_bot_iff]; intro φ hφ; rw [Submodule.mem_bot]
  apply (dualCoordEquiv K σ (init.itR k)).injective; rw [map_zero]; ext i
  rw [FilteredFreeResolution.mem_dualFilt_iff] at hφ
  have hφi := hφ i
  rw [bernsteinShiftFiltration_lt K σ (Nat.sub_pos_of_lt (init.deg_lt_boundB hk i)),
    Submodule.mem_bot] at hφi
  exact hφi

/-- Dual cochain differential `DualHom K σ F_k →ₗ[W_σ(K)] DualHom K σ F_{k+1}`. -/
@[expose] noncomputable def FilteredFreeResolution.dualDiffD (init : FilteredFreeResolution K σ)
    (k : ℕ) :
    DualHom K σ (Fin (init.itR k) → WeylAlgebra K σ) →ₗ[WeylAlgebra K σ]
      DualHom K σ (Fin (init.itR (k + 1)) → WeylAlgebra K σ) where
  toFun φ := ⟨φ.val.comp (init.resDDiff k)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem FilteredFreeResolution.dualDiffD_apply (init : FilteredFreeResolution K σ)
    (k : ℕ) (φ : DualHom K σ (Fin (init.itR k) → WeylAlgebra K σ)) :
    (init.dualDiffD k φ).val = φ.val.comp (init.resDDiff k) := rfl

end DualFiltDefs

private theorem bfSingle1 (K σ : Type u) [Field K] {r : ℕ} (deg : Fin r → ℕ) (i : Fin r) :
    (Pi.single i (1 : WeylAlgebra K σ) : Fin r → WeylAlgebra K σ) ∈ freeF K σ deg (deg i) :=
  (mem_bernsteinFreeFiltration_iff K σ deg (deg i) _).mpr fun j ↦ by
    rw [Pi.single_apply]; split_ifs with h
    · subst h; rw [bernsteinShiftFiltration_ge K σ le_rfl, Nat.sub_self]
      exact SetLike.one_mem_graded _
    · exact zero_mem _

private theorem dualDiff_term_mem {K σ : Type u} [Field K] [CharZero K] [Fintype σ]
    (init : FilteredFreeResolution K σ) {k m : ℕ} (hk : k ≤ 2 * Fintype.card σ + 1)
    {φ : DualHom K σ (Fin (init.itR k) → WeylAlgebra K σ)} (hφ : φ ∈ init.dualFilt k m)
    (a : Fin (init.itR (k + 1))) (i : Fin (init.itR k)) :
    init.resDDiff k (Pi.single a 1) i * φ.val (Pi.single i 1) ∈
      bernsteinShiftFiltration K σ (init.boundB - init.itD (k + 1) a) m := by
  have hv := ((isFilteredLinearMap_iff _ _ _).mp (init.resDDiff_filtered k)) _ (bfSingle1 K σ _ a)
  rw [FilteredFreeResolution.mem_dualFilt_iff] at hφ
  have hφ_free : dualCoordEquiv K σ (init.itR k) φ ∈
      freeF K σ (fun i ↦ init.boundB - init.itD k i) m :=
    (mem_bernsteinFreeFiltration_iff K σ _ m _).mpr hφ
  by_cases h1 : init.itD (k + 1) a < init.itD k i
  · rw [comapZero hv i h1, zero_mul]; exact zero_mem _
  · by_cases hm : m < init.boundB - init.itD k i
    · have h0 : φ.val (Pi.single i 1) = 0 := comapZero hφ_free i hm
      rw [h0, mul_zero]; exact zero_mem _
    · have hB := init.deg_lt_boundB (by omega : k + 1 ≤ 2 * Fintype.card σ + 2) a
      rw [bernsteinShiftFiltration_ge K σ (by omega), show m - (init.boundB - init.itD (k + 1) a) =
        (init.itD (k + 1) a - init.itD k i) + (m - (init.boundB - init.itD k i)) by omega]
      exact bernsteinFiltration_mul_le _ _
        (Submodule.mul_mem_mul (comapMem hv i (not_lt.mp h1)) (comapMem hφ_free i (not_lt.mp hm)))

/-- `init.dualDiffD k` is filtered with respect to `init.dualFilt k` and `init.dualFilt (k + 1)`. -/
theorem FilteredFreeResolution.dualDiffD_filtered {K σ : Type u} [Field K] [CharZero K] [Fintype σ]
    (init : FilteredFreeResolution K σ) {k : ℕ} (hk : k ≤ 2 * Fintype.card σ + 1) :
    IsFilteredLinearMap (init.dualFilt k) (init.dualFilt (k + 1)) (init.dualDiffD k) := by
  rw [isFilteredLinearMap_iff]; intro m φ hφ
  rw [FilteredFreeResolution.mem_dualFilt_iff]; intro a
  change φ.val (init.resDDiff k (Pi.single a 1)) ∈
    bernsteinShiftFiltration K σ (init.boundB - init.itD (k + 1) a) m
  rw [show init.resDDiff k (Pi.single a 1) = ∑ i : Fin (init.itR k),
    (init.resDDiff k (Pi.single a 1) i) • Pi.single i 1 by ext; simp [Pi.single_apply], map_sum]
  exact Submodule.sum_mem _ fun i _ ↦ by
    simpa only [map_smul, smul_eq_mul] using dualDiff_term_mem init hk hφ a i

section ComapFree

private structure TwistData (K σ M : Type u) [Field K] {r : ℕ} [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] (e : M ≃ₗ[K] (Fin r → WeylAlgebra K σ)) where
  τ : grB K σ ≃ₐ[K] grB K σ
  op : WeylAlgebra K σ → WeylAlgebra K σ
  mem : ∀ {p} {a : WeylAlgebra K σ}, a ∈ bF K σ p → op a ∈ bF K σ p
  zero : op 0 = 0
  invol : ∀ a, op (op a) = a
  sym : ∀ {p} (a : bF K σ p), τ (symB K σ p a) = symB K σ p ⟨op a.1, mem a.2⟩
  basis : ∀ (w : WeylAlgebra K σ) (i j : Fin r),
    e (w • e.symm (Pi.single i 1)) j = if j = i then op w else 0

variable {K σ M : Type u} [Field K] {r : ℕ} [AddCommGroup M] [Module K M]
  (e : M ≃ₗ[K] (Fin r → WeylAlgebra K σ)) (deg : Fin r → ℕ) (Γ : ℕ → Submodule K M)
  (hΓ : ∀ m x, x ∈ Γ m ↔ e x ∈ bernsteinFreeFiltration K σ deg m)

private noncomputable def comapFwd : AssociatedGradedModule Γ →ₗ[K] (Fin r → grB K σ) :=
  DirectSum.toModule K ℕ _ fun d ↦ Submodule.liftQ _ {
    toFun := fun v i ↦ if h : deg i ≤ d then
      symB K σ (d - deg i) ⟨e v.1 i, comapMem ((hΓ d v.1).mp v.2) i h⟩ else 0
    map_add' := fun _ _ ↦ funext fun i ↦ by
      simp only [Pi.add_apply]; split_ifs
      · rw [← map_add (symB K σ _)]; exact symbol_congr_deg rfl _ _ (by simp)
      · rw [add_zero]
    map_smul' := fun _ _ ↦ funext fun i ↦ by
      simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs
      · rw [← (symB K σ _).map_smul]; exact symbol_congr_deg rfl _ _ (by simp)
      · rw [smul_zero] } fun v hv ↦ by
      rw [Submodule.mem_comap, Submodule.subtype_apply] at hv; rw [LinearMap.mem_ker]; funext i
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]; split_ifs with h
      · cases d with
        | zero =>
          have hbot : v.1 = 0 := by rwa [modulePrev_zero, Submodule.mem_bot] at hv
          rw [← (symB K σ (0 - deg i)).map_zero]
          exact symbol_congr_deg rfl _ (zero_mem _) (by simp [hbot])
        | succ m =>
          rw [modulePrev_succ] at hv; by_cases hm : m < deg i
          · rw [← (symB K σ (m + 1 - deg i)).map_zero]
            exact symbol_congr_deg rfl _ (zero_mem _) (comapZero ((hΓ m v.1).mp hv) i hm)
          · exact (symbol_eq_zero_iff _ _).mpr (by
              change e v.1 i ∈ prev (bF K σ) (m + 1 - deg i)
              rw [Nat.sub_add_comm (not_lt.mp hm), prev_succ]
              exact comapMem ((hΓ m v.1).mp hv) i (not_lt.mp hm))
      · rfl

private theorem comapFwd_sym (d : ℕ) (v : Γ d) (i : Fin r) :
    comapFwd e deg Γ hΓ (moduleSymbol Γ d v) i = if h : deg i ≤ d then
      symB K σ (d - deg i) ⟨e v.1 i, comapMem ((hΓ d v.1).mp v.2) i h⟩ else 0 := by
  rw [← lof_modulePrincipalSymbol]; dsimp [comapFwd]; rw [DirectSum.toModule_lof]; rfl

section

variable [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M]
  [IsModuleFiltration (bernsteinFiltration K σ) (prev (bernsteinFiltration K σ)) Γ (modulePrev Γ)]

private noncomputable def comapBwd (td : TwistData K σ M e) :
    (Fin r → grB K σ) →ₛₗ[td.τ.toRingHom] AssociatedGradedModule Γ where
  toFun y := ∑ i : Fin r, (td.τ (y i)) • moduleSymbol Γ (deg i) ⟨e.symm (Pi.single i 1),
    (hΓ (deg i) _).mpr (by rw [LinearEquiv.apply_symm_apply]; exact bfSingle1 K σ deg i)⟩
  map_add' _ _ := by simp only [Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, AlgEquiv.coe_toRingEquiv, mul_smul, Finset.smul_sum]

private theorem comapFwd_bwd (td : TwistData K σ M e) (y : Fin r → grB K σ) :
    comapFwd e deg Γ hΓ (comapBwd e deg Γ hΓ td y) = y := by
  rw [show y = ∑ j : Fin r, Pi.single j (y j) by ext; simp, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; induction (y j) using DirectSum.induction_on with
  | zero => rw [Pi.single_zero, map_zero, map_zero]
  | of t u =>
    obtain ⟨a, rfl⟩ := principalSymbol_surjective (bF K σ) t u
    rw [← DirectSum.lof_eq_of K, lof_principalSymbol]
    have hb : comapBwd e deg Γ hΓ td (Pi.single j (symB K σ t a)) =
        moduleSymbol Γ (t + deg j) ⟨td.op a.1 • e.symm (Pi.single j 1),
          SetLike.GradedSMul.smul_mem (td.mem a.2) ((hΓ (deg j) _).mpr (by
            rw [LinearEquiv.apply_symm_apply]; exact bfSingle1 K σ deg j))⟩ := by
      simp only [comapBwd, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single j (fun _ _ hxj ↦ by rw [Pi.single_eq_of_ne hxj, map_zero, zero_smul])
        (fun hj ↦ absurd (Finset.mem_univ j) hj), Pi.single_eq_same, td.sym,
          symbol_smul_moduleSymbol]
    rw [hb]; funext i; rw [comapFwd_sym, Pi.single_apply]; split_ifs with h1 h2 h2
    · subst h2; exact symbol_congr_deg (Nat.add_sub_cancel t _) _ a.2
        (by rw [td.basis]; simp [td.invol])
    · rw [← (symB K σ (t + deg j - deg i)).map_zero]; exact symbol_congr_deg rfl _ (zero_mem _)
        (by rw [td.basis, ite_eq_right_iff.mpr fun h ↦ absurd h h2])
    · exact absurd (h2 ▸ Nat.le_add_left (deg j) t) h1
    · rfl
  | add _ _ hx hy => rw [Pi.single_add, map_add, map_add, hx, hy]

private theorem comapBwd_fwd (td : TwistData K σ M e) (x : AssociatedGradedModule Γ) :
    comapBwd e deg Γ hΓ td (comapFwd e deg Γ hΓ x) = x := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | of m u =>
    obtain ⟨φ, rfl⟩ := modulePrincipalSymbol_surjective Γ m u
    rw [← DirectSum.lof_eq_of K, lof_modulePrincipalSymbol]
    simp only [comapBwd, LinearMap.coe_mk, AddHom.coe_mk, comapFwd_sym]
    have hterm : ∀ i : Fin r, (td.τ (if h : deg i ≤ m then symB K σ (m - deg i) ⟨e φ.1 i,
          comapMem ((hΓ m φ.1).mp φ.2) i h⟩ else 0)) • moduleSymbol Γ (deg i)
          ⟨e.symm (Pi.single i 1), (hΓ (deg i) _).mpr (by
            rw [LinearEquiv.apply_symm_apply]; exact bfSingle1 K σ deg i)⟩ =
        moduleSymbol Γ m ⟨td.op (e φ.1 i) • e.symm (Pi.single i 1), (hΓ m _).mpr (by
          rw [mem_bernsteinFreeFiltration_iff]; intro j; rw [td.basis, td.invol]
          split_ifs with hj
          · rw [hj]; exact (mem_bernsteinFreeFiltration_iff K σ deg m _).mp ((hΓ m φ.1).mp φ.2) i
          · exact zero_mem _)⟩ := fun i ↦ by
      split_ifs with h
      · rw [td.sym, symbol_smul_moduleSymbol]
        exact moduleSymbol_congr_deg (Nat.sub_add_cancel h) _ _ rfl
      · rw [map_zero, zero_smul]; symm; rw [moduleSymbol_eq_zero_iff]
        change td.op (e φ.1 i) • e.symm (Pi.single i 1) ∈ modulePrev Γ m
        rw [comapZero ((hΓ m φ.1).mp φ.2) i (not_le.mp h), td.zero, zero_smul]; exact zero_mem _
    simp_rw [hterm]; rw [← map_sum]; exact congrArg (moduleSymbol Γ m) (Subtype.ext (e.injective (by
      ext j; rw [Submodule.coe_sum, map_sum, Finset.sum_apply, Finset.sum_eq_single j
        (fun _ _ hxj ↦ by rw [td.basis, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hxj])
        (fun hj ↦ absurd (Finset.mem_univ j) hj), td.basis]; simp [td.invol])))
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]

private noncomputable def comapEq (td : TwistData K σ M e)
    [RingHomInvPair td.τ.toRingHom td.τ.toRingHom] :
    AssociatedGradedModule Γ ≃ₛₗ[td.τ.toRingHom] (Fin r → grB K σ) :=
  (LinearEquiv.ofBijective (comapBwd e deg Γ hΓ td)
    ⟨Function.LeftInverse.injective (comapFwd_bwd e deg Γ hΓ td),
     Function.RightInverse.surjective (comapBwd_fwd e deg Γ hΓ td)⟩).symm

private theorem comapEq_apply (td : TwistData K σ M e)
    [RingHomInvPair td.τ.toRingHom td.τ.toRingHom] (x : AssociatedGradedModule Γ) :
    comapEq e deg Γ hΓ td x = comapFwd e deg Γ hΓ x :=
  Function.LeftInverse.injective (comapFwd_bwd e deg Γ hΓ td)
    (by rw [comapBwd_fwd e deg Γ hΓ td]; exact (comapEq e deg Γ hΓ td).symm_apply_apply x)

end

end ComapFree

private instance instRingHomInvPairAlgEquivRefl (R A : Type*) [CommSemiring R] [Semiring A]
    [Algebra R A] :
    RingHomInvPair (AlgEquiv.refl : A ≃ₐ[R] A).toRingHom (AlgEquiv.refl : A ≃ₐ[R] A).toRingHom :=
  ⟨RingHom.ext fun _ ↦ rfl, RingHom.ext fun _ ↦ rfl⟩

/-- Self-inverse `RingHomInvPair` instance for `transposeGradedEquiv K σ`. -/
noncomputable instance instRingHomInvPairTransposeGraded (K σ : Type*) [Field K] [CharZero K] :
    RingHomInvPair (transposeGradedEquiv K σ).toRingHom (transposeGradedEquiv K σ).toRingHom :=
  ⟨RingHom.ext fun x ↦ (transposeGradedEquiv K σ).apply_symm_apply x,
   RingHom.ext fun x ↦ (transposeGradedEquiv K σ).apply_symm_apply x⟩

private noncomputable abbrev freeTwistData (K σ : Type u) [Field K] (r : ℕ) :
    TwistData K σ (Fin r → WeylAlgebra K σ) (LinearEquiv.refl K _) :=
  ⟨AlgEquiv.refl, id, fun h ↦ h, rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    fun _ _ _ ↦ by simp [Pi.single_apply]⟩

private noncomputable def freeGradedIso (K σ : Type u) [Field K] {r : ℕ}
    (deg : Fin r → ℕ) : AssociatedGradedModule (freeF K σ deg) ≃ₗ[grB K σ] (Fin r → grB K σ) :=
  comapEq (LinearEquiv.refl K _) deg (freeF K σ deg) (fun _ _ ↦ Iff.rfl) (freeTwistData K σ r)

private theorem freeGradedIso_sym (K σ : Type u) [Field K] {r : ℕ} (deg : Fin r → ℕ)
    (d : ℕ) (v : freeF K σ deg d) (i : Fin r) :
    freeGradedIso K σ deg (moduleSymbol (freeF K σ deg) d v) i =
      if h : deg i ≤ d then symB K σ (d - deg i) ⟨v.1 i, comapMem v.2 i h⟩ else 0 :=
  (congrArg (· i) (comapEq_apply (LinearEquiv.refl K _) deg (freeF K σ deg)
    (fun _ _ ↦ Iff.rfl) (freeTwistData K σ r) _)).trans (comapFwd_sym _ _ _ _ d v i)

private theorem freeGradedIso_symm_single (K σ : Type u) [Field K] {r : ℕ}
    (deg : Fin r → ℕ) (i : Fin r) : (freeGradedIso K σ deg).symm (Pi.single i 1) =
      moduleSymbol (freeF K σ deg) (deg i) ⟨Pi.single i 1, bfSingle1 K σ deg i⟩ := by
  apply (freeGradedIso K σ deg).injective; rw [LinearEquiv.apply_symm_apply]
  funext j; symm; rw [freeGradedIso_sym, Pi.single_apply]; by_cases hji : j = i
  · subst hji; simp only [↓reduceIte, ↓reduceDIte, le_rfl]; rw [← symbol_one (bF K σ)]
    exact symbol_congr_deg (R := K) (F := bF K σ) (Nat.sub_self (deg j)) _ _
      (Pi.single_eq_same (M := fun _ : Fin r ↦ WeylAlgebra K σ) j 1)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji]; split_ifs with hd
    · rw [← (symB K σ (deg i - deg j)).map_zero]
      exact symbol_congr_deg (R := K) (F := bF K σ) rfl _ (zero_mem _)
        (Pi.single_eq_of_ne (M := fun _ : Fin r ↦ WeylAlgebra K σ) hji 1)
    · rfl

private noncomputable abbrev dualTwistData (K σ : Type u) [Field K] [CharZero K] (r : ℕ) :
    TwistData K σ (DualHom K σ (Fin r → WeylAlgebra K σ)) (dualCoordEquiv K σ r) :=
  ⟨transposeGradedEquiv K σ, transposeOp K, transposeOp_mem_bernsteinFiltration K,
   transposeOp_zero K, transposeOp_invol K, fun a ↦ transposeGradedEquiv_symbol K σ a,
   fun w i j ↦ by
     change ((dualCoordEquiv K σ r).symm (Pi.single i 1)).val (Pi.single j 1) * transposeOp K w = _
     rw [show ((dualCoordEquiv K σ r).symm (Pi.single i 1)).val (Pi.single j 1) =
       dualCoordEquiv K σ r ((dualCoordEquiv K σ r).symm (Pi.single i 1)) j from rfl,
       LinearEquiv.apply_symm_apply, Pi.single_apply]; split_ifs <;> simp⟩

private noncomputable def finDualEquiv (P : Type*) [CommRing P] (r : ℕ) :
    (Fin r → P) ≃ₗ[P] ((Fin r → P) →ₗ[P] P) where
  toFun v := ∑ i : Fin r, (LinearMap.mulLeft P (v i)).comp (LinearMap.proj i)
  invFun f i := f (Pi.single i 1)
  left_inv v := by ext i; simp [LinearMap.sum_apply, Pi.single_apply]
  right_inv f := LinearMap.ext fun w ↦ by
    conv_rhs => rw [show w = ∑ i : Fin r, w i • Pi.single i 1 by ext; simp [Pi.single_apply]]
    simp [LinearMap.sum_apply, mul_comm]
  map_add' _ _ :=
    LinearMap.ext fun _ ↦ by simp [LinearMap.sum_apply, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [LinearMap.sum_apply, Finset.mul_sum]

section DualEquivSection

variable {K σ : Type u} [Field K] [CharZero K] [Fintype σ]

private noncomputable def FilteredFreeResolution.dualGrFwd (init : FilteredFreeResolution K σ)
    (k : ℕ) : AssociatedGradedModule (init.dualFilt k) →ₗ[K] (Fin (init.itR k) → grB K σ) :=
  comapFwd (dualCoordEquiv K σ (init.itR k)) (fun i ↦ init.boundB - init.itD k i)
    (init.dualFilt k) (fun _ _ ↦ by
      rw [FilteredFreeResolution.mem_dualFilt_iff, mem_bernsteinFreeFiltration_iff]; rfl)

private noncomputable def FilteredFreeResolution.grDualFinEquiv
    (init : FilteredFreeResolution K σ) (k : ℕ) :
    AssociatedGradedModule (init.dualFilt k) ≃ₛₗ[(transposeGradedEquiv K σ).toRingHom]
      (Fin (init.itR k) → grB K σ) :=
  comapEq (dualCoordEquiv K σ (init.itR k)) (fun i ↦ init.boundB - init.itD k i)
    (init.dualFilt k) (fun _ _ ↦ by
      rw [FilteredFreeResolution.mem_dualFilt_iff, mem_bernsteinFreeFiltration_iff]; rfl)
    (dualTwistData K σ (init.itR k))

/-- `init.dualFilt k` is a good Bernstein filtration for every `k`. -/
theorem FilteredFreeResolution.isGoodModuleFiltration_dualFilt
    (init : FilteredFreeResolution K σ) (k : ℕ) :
    IsGoodModuleFiltration (bernsteinFiltration K σ) (init.dualFilt k) := by
  classical
  rw [isGoodModuleFiltration_iff]
  refine ⟨inferInstance, ⟨⟨Finset.univ.image (fun i : Fin (init.itR k) ↦
    (init.grDualFinEquiv k).symm (Pi.single i 1)), eq_top_iff.mpr fun x _ ↦ ?_⟩⟩⟩
  let y := init.grDualFinEquiv k x
  have hx : x = ∑ i : Fin (init.itR k), ((transposeGradedEquiv K σ).symm (y i)) •
      (init.grDualFinEquiv k).symm (Pi.single i 1) := by
    apply (init.grDualFinEquiv k).injective; rw [map_sum]
    refine (by ext; simp [Pi.single_apply] : y = ∑ i : Fin (init.itR k), (transposeGradedEquiv K σ
      ((transposeGradedEquiv K σ).symm (y i))) • (Pi.single i (1 : grB K σ))).trans
      (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [map_smulₛₗ (init.grDualFinEquiv k), (init.grDualFinEquiv k).apply_symm_apply]; rfl
  rw [hx]; exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))))

/-- Semilinear equivalence between `gr(DualHom F_k)` and `Hom_P(gr F_k, P)` twisted by
`transposeGradedEquiv K σ`. -/
noncomputable def FilteredFreeResolution.grDualEquiv (init : FilteredFreeResolution K σ)
    (k : ℕ) :
    AssociatedGradedModule (init.dualFilt k) ≃ₛₗ[(transposeGradedEquiv K σ).toRingHom]
      (AssociatedGradedModule (bernsteinFreeFiltration K σ (init.itD k)) →ₗ[
        AssociatedGraded (bernsteinFiltration K σ)]
        AssociatedGraded (bernsteinFiltration K σ)) :=
  (init.grDualFinEquiv k).trans ((finDualEquiv _ (init.itR k)).trans
    (LinearEquiv.congrLeft _ _ (freeGradedIso K σ (init.itD k)).symm))

private theorem FilteredFreeResolution.grDualEquiv_apply (init : FilteredFreeResolution K σ)
    (k : ℕ) (x : AssociatedGradedModule (init.dualFilt k))
    (v : AssociatedGradedModule (freeF K σ (init.itD k))) : (init.grDualEquiv k x) v =
      ∑ i : Fin (init.itR k), (init.dualGrFwd k x i) * (freeGradedIso K σ (init.itD k) v i) := by
  change (finDualEquiv _ (init.itR k) (init.grDualFinEquiv k x)) (freeGradedIso K σ _ v) = _
  rw [show init.grDualFinEquiv k x = init.dualGrFwd k x from
    comapEq_apply _ _ _ _ (dualTwistData K σ (init.itR k)) x]
  simp [finDualEquiv, LinearMap.sum_apply]

/-- Compatibility of `init.grDualEquiv` with the dual differential `init.dualDiffD_filtered` and
`init.resDDiff_filtered`. -/
theorem FilteredFreeResolution.grDualEquiv_comm (init : FilteredFreeResolution K σ) {k : ℕ}
    (hk : k ≤ 2 * Fintype.card σ + 1) (x : AssociatedGradedModule (init.dualFilt k))
    (v : AssociatedGradedModule (bernsteinFreeFiltration K σ (init.itD (k + 1)))) :
    (init.grDualEquiv (k + 1)
        (mapAssociatedGradedModule (bernsteinFiltration K σ) (init.dualDiffD_filtered hk) x)) v =
      (init.grDualEquiv k x)
        (mapAssociatedGradedModule (bernsteinFiltration K σ) (init.resDDiff_filtered k) v) := by
  have hv : v = ∑ a : Fin (init.itR (k + 1)), (freeGradedIso K σ (init.itD (k + 1)) v a) •
      (freeGradedIso K σ (init.itD (k + 1))).symm (Pi.single a 1) := by
    apply (freeGradedIso K σ _).injective; rw [map_sum]
    simp_rw [LinearEquiv.map_smul, LinearEquiv.apply_symm_apply]; ext; simp [Pi.single_apply]
  rw [hv, map_sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul]; congr 1
  rw [freeGradedIso_symm_single]
  let e_a := moduleSymbol (freeF K σ (init.itD (k + 1))) (init.itD (k + 1) a)
    ⟨Pi.single a 1, bfSingle1 K σ _ a⟩
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | of m u =>
    obtain ⟨φ, rfl⟩ := modulePrincipalSymbol_surjective (init.dualFilt k) m u
    rw [← DirectSum.lof_eq_of K, lof_modulePrincipalSymbol]
    have he_a : freeGradedIso K σ (init.itD (k + 1)) e_a = Pi.single a 1 := by
      dsimp [e_a]; rw [← freeGradedIso_symm_single, LinearEquiv.apply_symm_apply]
    let d := init.resDDiff k (Pi.single a 1)
    have hdm : d ∈ freeF K σ (init.itD k) (init.itD (k + 1) a) :=
      ((isFilteredLinearMap_iff _ _ _).mp (init.resDDiff_filtered k)) _ (bfSingle1 K σ _ a)
    have hB := init.deg_lt_boundB (by omega : k + 1 ≤ 2 * Fintype.card σ + 2) a
    have hterm : ∀ i, (init.dualGrFwd k (moduleSymbol (init.dualFilt k) m φ) i) * (freeGradedIso
        K σ (init.itD k) (moduleSymbol _ (init.itD (k + 1) a) ⟨d, hdm⟩) i) =
        if hm : init.boundB - init.itD (k + 1) a ≤ m then
          symB K σ (m - (init.boundB - init.itD (k + 1) a))
            ⟨d i * φ.1.val (Pi.single i 1), by
              have hmem := dualDiff_term_mem init hk φ.2 a i
              rwa [bernsteinShiftFiltration_ge K σ hm] at hmem⟩ else 0 := fun i ↦ by
      dsimp only [FilteredFreeResolution.dualGrFwd]; rw [comapFwd_sym, freeGradedIso_sym]
      by_cases h1 : init.boundB - init.itD k i ≤ m <;>
        by_cases h2 : init.itD k i ≤ init.itD (k + 1) a
      · have hBi := init.deg_lt_boundB (by omega : k ≤ 2 * Fintype.card σ + 2) i
        have hm : init.boundB - init.itD (k + 1) a ≤ m := by omega
        simp only [h1, h2, hm, ↓reduceDIte]; rw [mul_comm, symbol_mul_symbol]
        exact symbol_congr_deg (by omega) _ _ rfl
      all_goals
        simp only [h1, h2, ↓reduceDIte, zero_mul, mul_zero]; symm; split_ifs with hm
        · rw [← (symB K σ _).map_zero]; refine symbol_congr_deg rfl _ (zero_mem _) ?_
          first
          | exact mul_eq_zero_of_right _ (comapZero φ.2 i (not_le.mp h1))
          | exact mul_eq_zero_of_left (comapZero hdm i (not_le.mp h2)) _
        · rfl
    have hsum_val : φ.1.val d = ∑ i : Fin (init.itR k), d i * φ.1.val (Pi.single i 1) := by
      conv_lhs => rw [show d =
        ∑ i : Fin (init.itR k), d i • Pi.single i 1 by ext; simp [Pi.single_apply]]
      simp only [map_sum, map_smul, smul_eq_mul]
    rw [init.grDualEquiv_apply, init.grDualEquiv_apply, mapAssociatedGradedModule_moduleSymbol,
      mapAssociatedGradedModule_moduleSymbol, he_a]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i]; dsimp only [FilteredFreeResolution.dualGrFwd]
    rw [comapFwd_sym]; split_ifs with hm
    · rw [← map_sum]; exact congrArg (symB K σ (m - (init.boundB - init.itD (k + 1) a)))
        (Subtype.ext (by simp only [Submodule.coe_sum]; exact hsum_val))
    · simp only [Finset.sum_const_zero]

end DualEquivSection

end DualComplexSetup

/-! ### 3. Dual Cohomology Identification, Filtrations, and Ext Comparison -/

section DualCohomologyAndFiltration

open Algebra.Filtration
universe u

section GrBProps

variable (K σ : Type u) [Field K] [CharZero K]

/-- `AssociatedGraded (bernsteinFiltration K σ)` is Noetherian when `σ` is finite. -/
theorem isNoetherianRing_associatedGradedBernstein [Finite σ] :
    IsNoetherianRing (AssociatedGraded (bernsteinFiltration K σ)) :=
  isNoetherianRing_of_ringEquiv _ (associatedGradedBernsteinEquiv K σ).toRingEquiv

/-- `AssociatedGraded (bernsteinFiltration K σ)` is an integral domain. -/
theorem isDomain_associatedGradedBernstein :
    IsDomain (AssociatedGraded (bernsteinFiltration K σ)) :=
  Function.Injective.isDomain (associatedGradedBernsteinEquiv K σ).symm.toRingHom
    (associatedGradedBernsteinEquiv K σ).symm.injective

/-- `AssociatedGraded (bernsteinFiltration K σ)` is of finite type over `K` when `σ` is finite. -/
theorem finiteType_associatedGradedBernstein [Finite σ] :
    Algebra.FiniteType K (AssociatedGraded (bernsteinFiltration K σ)) :=
  Algebra.FiniteType.of_surjective (associatedGradedBernsteinEquiv K σ).toAlgHom
    (associatedGradedBernsteinEquiv K σ).surjective

/-- `AssociatedGraded (bernsteinFiltration K σ)` is a regular ring when `σ` is finite. -/
theorem isRegularRing_associatedGradedBernstein [Finite σ] :
    IsRegularRing (AssociatedGraded (bernsteinFiltration K σ)) :=
  let _ : IsRegularRing (MvPolynomial (σ ⊕ σ) K) := isRegularRing_mvPolynomial K (σ ⊕ σ)
  IsRegularRing.of_ringEquiv (associatedGradedBernsteinEquiv K σ).toRingEquiv

end GrBProps

/-- `AssociatedGraded (bernsteinFiltration K σ)`-module instance on `init.resP.Cohomology`. -/
noncomputable instance FilteredFreeResolution.instModuleResPCohomology
    {K σ : Type u} [Field K] [CharZero K] [Fintype σ]
    (init : FilteredFreeResolution K σ) (j : ℕ) :
    Module (AssociatedGraded (bernsteinFiltration K σ))
      (init.resP.Cohomology (AssociatedGraded (bernsteinFiltration K σ)) j) :=
  InductiveResolution.instModuleCohomology init.resP
    (AssociatedGraded (bernsteinFiltration K σ)) j

section CohomDefs
variable {K σ : Type u} [Field K] [CharZero K] [Fintype σ]
/-- Kernel of the `j`-th dual differential `init.dualDiffD j`. -/
noncomputable abbrev dualKer (init : FilteredFreeResolution K σ) (j : ℕ) :=
  LinearMap.ker (init.dualDiffD j)
/-- Image of the `(j - 1)`-st dual differential inside `DualHom K σ (F_j)`. -/
@[expose] noncomputable def dualRangePrev (init : FilteredFreeResolution K σ) :
    (j : ℕ) → Submodule (WeylAlgebra K σ) (DualHom K σ (Fin (init.itR j) → WeylAlgebra K σ))
  | 0 => ⊥
  | j + 1 => LinearMap.range (init.dualDiffD j)
@[simp] theorem dualRangePrev_zero (init : FilteredFreeResolution K σ) :
    dualRangePrev init 0 = ⊥ := rfl
@[simp] theorem dualRangePrev_succ (init : FilteredFreeResolution K σ) (j : ℕ) :
    dualRangePrev init (j + 1) = LinearMap.range (init.dualDiffD j) := rfl

/-- Coboundary containment `dualRangePrev init j ≤ dualKer init j`. -/
theorem dualRangePrev_le_dualKer (init : FilteredFreeResolution K σ) (j : ℕ) :
    dualRangePrev init j ≤ dualKer init j := by
  cases j with
  | zero => exact bot_le
  | succ j =>
    rintro _ ⟨ψ, rfl⟩; rw [LinearMap.mem_ker]
    refine DualHom.ext (LinearMap.ext fun x ↦ ?_)
    change ψ.val (init.resDDiff j (init.resDDiff (j + 1) x)) = 0
    have hx : init.resDDiff j (init.resDDiff (j + 1) x) = 0 := by
      change (LinearMap.ker (init.iter j).step.pi).subtype
        ((init.iter (j + 1)).step.pi ((LinearMap.ker (init.iter (j + 1)).step.pi).subtype
          ((init.iter (j + 2)).step.pi x))) = 0
      rw [show (LinearMap.ker (init.iter (j + 1)).step.pi).subtype ((init.iter (j + 2)).step.pi x)
        = ((init.iter (j + 2)).step.pi x).1 from rfl,
        LinearMap.mem_ker.mp ((init.iter (j + 2)).step.pi x).2]
      exact map_zero _
    rw [hx, map_zero]

/-- Degree-`j` dual cohomology module `ker(d^j) / im(d^{j-1})` of `DualHom(F_•, W_σ(K))`. -/
noncomputable abbrev DualCohom (init : FilteredFreeResolution K σ) (j : ℕ) :=
  dualKer init j ⧸ (dualRangePrev init j).comap (dualKer init j).subtype

/-- `WeylAlgebra K σ`-linear isomorphism `DualCohom init j ≃ₗ[W_σ(K)] WeylExt K σ init.N j`. -/
noncomputable def dualCohomEquivWeylExt (init : FilteredFreeResolution K σ) (j : ℕ)
    [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))] :
    DualCohom init j ≃ₗ[WeylAlgebra K σ] WeylExt K σ init.N j := by
  let kEquiv : dualKer init j ≃+ (init.resD.dualDiff (WeylAlgebra K σ) j).ker :=
    ⟨⟨fun φ ↦ ⟨φ.1.val, AddMonoidHom.mem_ker.mpr (LinearMap.ext fun x ↦
        congrArg (fun f : DualHom K σ _ ↦ f.val x) (LinearMap.mem_ker.mp φ.2))⟩,
      fun ψ ↦ ⟨⟨ψ.1⟩, LinearMap.mem_ker.mpr (DualHom.ext (LinearMap.ext fun x ↦
        congrArg (fun f : _ →ₗ[WeylAlgebra K σ] _ ↦ f x) (AddMonoidHom.mem_ker.mp ψ.2)))⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let qMap : dualKer init j →+ init.resD.Cohomology (WeylAlgebra K σ) j :=
    (QuotientAddGroup.mk' _).comp kEquiv.toAddMonoidHom
  have hsurj : Function.Surjective qMap :=
    (QuotientAddGroup.mk'_surjective _).comp kEquiv.surjective
  have hker : qMap.ker = ((dualRangePrev init j).comap (dualKer init j).subtype).toAddSubgroup := by
    ext φ; rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, Submodule.mem_comap,
      Submodule.coe_subtype]
    have hq : qMap φ = 0 ↔
        (QuotientAddGroup.mk (kEquiv φ) :
          (init.resD.dualDiff (WeylAlgebra K σ) j).ker ⧸
            (init.resD.prevDualRange (WeylAlgebra K σ) j).comap
              (init.resD.dualDiff (WeylAlgebra K σ) j).ker.subtype) = 0 := Iff.rfl
    rw [hq, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_comap, AddSubgroup.coe_subtype]
    cases j with
    | zero =>
      simp only [InductiveResolution.prevDualRange_zero, AddSubgroup.mem_bot,
        dualRangePrev_zero, Submodule.mem_bot]
      constructor
      · intro h; refine DualHom.ext ?_; rw [DualHom.val_zero]; exact h
      · intro h; exact congrArg DualHom.val h
    | succ k =>
      simp only [InductiveResolution.prevDualRange_succ, AddMonoidHom.mem_range,
        dualRangePrev_succ, LinearMap.mem_range]
      constructor
      · rintro ⟨ψ, hψ⟩; refine ⟨⟨ψ⟩, DualHom.ext (LinearMap.ext fun x ↦ ?_)⟩
        exact congrArg (fun f : _ →ₗ[WeylAlgebra K σ] _ ↦ f x) hψ
      · rintro ⟨ψ, hψ⟩; refine ⟨ψ.val, LinearMap.ext fun x ↦ ?_⟩
        exact congrArg (fun f : DualHom K σ _ ↦ f.val x) hψ
  let qEquiv : DualCohom init j ≃+ init.resD.Cohomology (WeylAlgebra K σ) j :=
    quotientAddEquivOfKerEq qMap hsurj hker
  let hex := InductiveResolution.exists_cohomEquivExt j init.resD (WeylAlgebra K σ)
  let eqv := Classical.choose hex
  have hnat : ∀ (e : WeylAlgebra K σ →ₗ[WeylAlgebra K σ] WeylAlgebra K σ)
      (y : init.resD.Cohomology (WeylAlgebra K σ) j),
      eqv (init.resD.postCohom e j y) =
        (eqv y).comp (Abelian.Ext.mk₀ (ModuleCat.ofHom e)) (add_zero j) :=
    Classical.choose_spec hex
  let addEqv : DualCohom init j ≃+ WeylExt K σ init.N j :=
    (qEquiv.trans eqv).trans (WeylExt.toExtAddEquiv (R := K) (σ := σ) (M := init.N) j).symm
  refine { addEqv with map_smul' := fun w x ↦ ?_ }
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  apply WeylExt.ext
  change eqv (qEquiv (Submodule.Quotient.mk ⟨w • φ.1, _⟩)) =
    (w • (⟨eqv (qEquiv (Submodule.Quotient.mk φ))⟩ : WeylExt K σ init.N j)).val
  rw [WeylExt.val_weylSMul]
  change eqv (qEquiv (Submodule.Quotient.mk ⟨w • φ.1, _⟩)) =
    (eqv (qEquiv (Submodule.Quotient.mk φ))).comp
      (Abelian.Ext.mk₀ (ModuleCat.ofHom (rightTransposeEnd K σ w).hom)) (add_zero j)
  rw [← hnat (rightTransposeEnd K σ w).hom]
  dsimp only [qEquiv]
  change eqv (quotientAddEquivOfKerEq qMap hsurj hker
      (QuotientAddGroup.mk ⟨w • φ.1, _⟩)) =
    eqv (init.resD.postCohom (rightTransposeEnd K σ w).hom j
      (quotientAddEquivOfKerEq qMap hsurj hker (QuotientAddGroup.mk φ)))
  rw [quotientAddEquivOfKerEq_mk, quotientAddEquivOfKerEq_mk]
  congr 1

/-- Subspace Bernstein filtration induced on `dualKer init j`. -/
noncomputable abbrev kerFilt (init : FilteredFreeResolution K σ) (j : ℕ) :=
  subspaceFiltration (init.dualFilt j) (dualKer init j)

/-- Quotient Bernstein filtration induced on `DualCohom init j`. -/
noncomputable abbrev dualCohomFilt (init : FilteredFreeResolution K σ) (j : ℕ) :=
  quotientFiltration (kerFilt init j) ((dualRangePrev init j).comap (dualKer init j).subtype)

/-- Degree-zero piece `kerFilt init j 0` vanishes for `j ≤ 2 * Fintype.card σ + 2`. -/
theorem kerFilt_zero_eq_bot (init : FilteredFreeResolution K σ) {j : ℕ}
    (hj : j ≤ 2 * Fintype.card σ + 2) : kerFilt init j 0 = ⊥ := by
  dsimp only [kerFilt]; rw [subspaceFiltration_def, init.dualFilt_zero_eq_bot hj,
    Submodule.comap_bot, LinearMap.ker_restrictScalars, Submodule.ker_subtype]
  simp

/-- Degree-zero piece `dualCohomFilt init j 0` vanishes for `j ≤ 2 * Fintype.card σ + 2`. -/
theorem dualCohomFilt_zero_eq_bot (init : FilteredFreeResolution K σ) {j : ℕ}
    (hj : j ≤ 2 * Fintype.card σ + 2) : dualCohomFilt init j 0 = ⊥ := by
  dsimp only [dualCohomFilt]; rw [quotientFiltration_def, kerFilt_zero_eq_bot init hj,
    Submodule.map_bot]

/-- `dualCohomFilt init j` is a good Bernstein filtration on `DualCohom init j`. -/
theorem isGoodModuleFiltration_dualCohomFilt (init : FilteredFreeResolution K σ) (j : ℕ) :
    IsGoodModuleFiltration (bernsteinFiltration K σ) (dualCohomFilt init j) :=
  have _ : IsNoetherianRing (AssociatedGraded (bernsteinFiltration K σ)) :=
    isNoetherianRing_associatedGradedBernstein K σ
  isGoodModuleFiltration_quotient
    (isGoodModuleFiltration_subspace (init.isGoodModuleFiltration_dualFilt j) (dualKer init j)) _

omit [Fintype σ] in
/-- For any finitely generated `WeylAlgebra K σ`-module `M`, every dual module `WeylExt K σ M j` is
also finitely generated over `WeylAlgebra K σ`. -/
theorem moduleFinite_weylExt_of_finite [Finite σ] (M : Type u) [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M]
    [Module.Finite (WeylAlgebra K σ) M] [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))]
    (j : ℕ) : Module.Finite (WeylAlgebra K σ) (WeylExt K σ M j) := by
  let _ := Fintype.ofFinite σ
  by_cases hj : j ≤ 2 * Fintype.card σ
  · obtain ⟨Γ, _, hgood⟩ :=
      (exists_isGoodModuleFiltration_iff_moduleFinite (bernsteinFiltration K σ) (M := M)).mpr
        inferInstance
    let init : FilteredFreeResolution K σ := ⟨M, Γ, hgood⟩
    have _ : Module.Finite (WeylAlgebra K σ) (DualCohom init j) :=
      moduleFinite_of_isGoodModuleFiltration (isGoodModuleFiltration_dualCohomFilt init j)
    exact Module.Finite.equiv (dualCohomEquivWeylExt init j)
  · have _ := module_hasProjectiveDimensionLE_two_mul_card K σ (ModuleCat.of (WeylAlgebra K σ) M)
    have _ : HasProjectiveDimensionLT (ModuleCat.of (WeylAlgebra K σ) M)
        (2 * Fintype.card σ + 1) := inferInstance
    have hsub : Subsingleton (WeylExt K σ M j) := WeylExt.valEquiv.subsingleton_congr.mpr
      (subsingleton_iff_forall_eq 0 |>.mpr fun x ↦
        Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT x (2 * Fintype.card σ + 1) (by omega))
    exact ⟨⟨∅, eq_top_iff.mpr fun x _ ↦ (@Subsingleton.elim _ hsub x 0).symm ▸ zero_mem _⟩⟩

end CohomDefs

section CohomComparison

variable {K σ : Type u} [Field K] [CharZero K] [Fintype σ]

private theorem mapAssociatedGradedModule_eq_zero_of_eq_zero {R A M N : Type*}
    [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    {F : ℕ → Submodule R A} [IsRingFiltration F (prev F)]
    {ΓM : ℕ → Submodule R M} {ΓN : ℕ → Submodule R N}
    [IsModuleFiltration F (prev F) ΓM (modulePrev ΓM)]
    [IsModuleFiltration F (prev F) ΓN (modulePrev ΓN)] {f : M →ₗ[A] N}
    (hf : IsFilteredLinearMap ΓM ΓN f) (hf0 : f = 0) :
    mapAssociatedGradedModule F hf = 0 :=
  LinearMap.ext fun x ↦ by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of m u =>
      obtain ⟨v, rfl⟩ := modulePrincipalSymbol_surjective ΓM m u
      rw [← DirectSum.lof_eq_of R, lof_modulePrincipalSymbol,
        mapAssociatedGradedModule_moduleSymbol]
      simp [hf0]
    | add _ _ hx hy => simp [hx, hy]
private theorem mapAssociatedGradedModule_congr {R A M N : Type*}
    [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    {F : ℕ → Submodule R A} [IsRingFiltration F (prev F)]
    {ΓM : ℕ → Submodule R M} {ΓN : ℕ → Submodule R N}
    [IsModuleFiltration F (prev F) ΓM (modulePrev ΓM)]
    [IsModuleFiltration F (prev F) ΓN (modulePrev ΓN)] {f g : M →ₗ[A] N}
    (hf : IsFilteredLinearMap ΓM ΓN f) (hg : IsFilteredLinearMap ΓM ΓN g) (hfg : f = g) :
    mapAssociatedGradedModule F hf = mapAssociatedGradedModule F hg :=
  LinearMap.ext fun x ↦ by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of m u =>
      obtain ⟨v, rfl⟩ := modulePrincipalSymbol_surjective ΓM m u
      rw [← DirectSum.lof_eq_of R, lof_modulePrincipalSymbol,
        mapAssociatedGradedModule_moduleSymbol, mapAssociatedGradedModule_moduleSymbol]
      exact moduleSymbol_congr_deg rfl _ _ (congrArg (· v.1) hfg)
    | add _ _ hx hy => simp [hx, hy]
private theorem mapAssociatedGradedModule_pushforward_comp_eq_zero {R A M K_sub Q : Type*}
    [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] [AddCommGroup K_sub] [Module R K_sub] [Module A K_sub]
    [IsScalarTower R A K_sub] [AddCommGroup Q] [Module R Q] [Module A Q] [IsScalarTower R A Q]
    (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)]
    {ΓM : ℕ → Submodule R M} {ΓK : ℕ → Submodule R K_sub}
    [IsModuleFiltration F (prev F) ΓM (modulePrev ΓM)]
    [IsModuleFiltration F (prev F) ΓK (modulePrev ΓK)]
    {f : M →ₗ[A] K_sub} {π : K_sub →ₗ[A] Q}
    (hf : IsFilteredLinearMap ΓM ΓK f) (hcomp : π.comp f = 0)
    (x : AssociatedGradedModule ΓM) :
    mapAssociatedGradedModule F (isFilteredLinearMap_pushforward ΓK π)
      (mapAssociatedGradedModule F hf x) = 0 := by
  rw [← LinearMap.comp_apply, ← mapAssociatedGradedModule_comp]
  exact LinearMap.congr_fun (mapAssociatedGradedModule_eq_zero_of_eq_zero _ hcomp) x
private noncomputable def dualDiffToKer (init : FilteredFreeResolution K σ) (k : ℕ) :
    DualHom K σ (Fin (init.itR k) → WeylAlgebra K σ) →ₗ[WeylAlgebra K σ]
      dualKer init (k + 1) :=
  (init.dualDiffD k).codRestrict (dualKer init (k + 1)) fun ψ ↦
    dualRangePrev_le_dualKer init (k + 1) ⟨ψ, rfl⟩
private theorem dualDiffToKer_filtered (init : FilteredFreeResolution K σ) {k : ℕ}
    (hk : k ≤ 2 * Fintype.card σ + 1) :
    IsFilteredLinearMap (init.dualFilt k) (kerFilt init (k + 1)) (dualDiffToKer init k) := by
  rw [isFilteredLinearMap_iff]; intro m φ hφ
  dsimp only [kerFilt]; rw [subspaceFiltration_def, Submodule.mem_comap,
    LinearMap.coe_restrictScalars, Submodule.coe_subtype]
  exact ((isFilteredLinearMap_iff _ _ _).mp (init.dualDiffD_filtered hk)) m hφ
private noncomputable def dualFiltToKer (init : FilteredFreeResolution K σ) (j : ℕ) :
    AssociatedGradedModule (kerFilt init j) →ₗ[AssociatedGraded (bernsteinFiltration K σ)]
      AssociatedGradedModule (init.dualFilt j) :=
  mapAssociatedGradedModule (bernsteinFiltration K σ)
    (isFilteredLinearMap_pullback (init.dualFilt j) (dualKer init j).subtype)
private noncomputable def kerGrToCohomGr (init : FilteredFreeResolution K σ) (j : ℕ) :
    AssociatedGradedModule (kerFilt init j) →ₗ[AssociatedGraded (bernsteinFiltration K σ)]
      AssociatedGradedModule (dualCohomFilt init j) :=
  mapAssociatedGradedModule (bernsteinFiltration K σ)
    (isFilteredLinearMap_pushforward (kerFilt init j)
      ((dualRangePrev init j).comap (dualKer init j).subtype).mkQ)

private theorem kerToResPCohom_mem (init : FilteredFreeResolution K σ) {j : ℕ}
    (hj : j ≤ 2 * Fintype.card σ + 1) (z : AssociatedGradedModule (kerFilt init j)) :
    init.grDualEquiv j (dualFiltToKer init j z) ∈
      (init.resP.dualDiff (AssociatedGraded (bernsteinFiltration K σ)) j).ker := by
  rw [AddMonoidHom.mem_ker]
  change (init.grDualEquiv j (dualFiltToKer init j z)).comp (init.resP.diff j) = 0
  refine LinearMap.ext fun
      (v : AssociatedGradedModule (bernsteinFreeFiltration K σ (init.itD (j + 1)))) ↦ ?_
  rw [LinearMap.comp_apply, init.resP_diff_eq j,
    ← init.grDualEquiv_comm hj (dualFiltToKer init j z) v]
  have h0 : mapAssociatedGradedModule (bernsteinFiltration K σ)
      ((init.dualDiffD_filtered hj).comp
        (isFilteredLinearMap_pullback (init.dualFilt j) (dualKer init j).subtype)) = 0 :=
    mapAssociatedGradedModule_eq_zero_of_eq_zero _
      (LinearMap.ext fun φ ↦ LinearMap.mem_ker.mp φ.2)
  rw [dualFiltToKer, ← LinearMap.comp_apply, ← mapAssociatedGradedModule_comp, h0,
    LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

private noncomputable def kerToResPCohom (init : FilteredFreeResolution K σ) {j : ℕ}
    (hj : j ≤ 2 * Fintype.card σ + 1) :
    AssociatedGradedModule (kerFilt init j) →ₛₗ[(transposeGradedEquiv K σ).toRingHom]
      init.resP.Cohomology (AssociatedGraded (bernsteinFiltration K σ)) j where
  toFun z := QuotientAddGroup.mk ⟨init.grDualEquiv j (dualFiltToKer init j z),
    kerToResPCohom_mem init hj z⟩
  map_add' a b :=
    (congrArg QuotientAddGroup.mk (Subtype.ext (by
      change init.grDualEquiv j (dualFiltToKer init j (a + b)) =
        init.grDualEquiv j (dualFiltToKer init j a) +
          init.grDualEquiv j (dualFiltToKer init j b)
      rw [map_add, map_add]))).trans (QuotientAddGroup.mk_add _ _ _)
  map_smul' r z := by
    change QuotientAddGroup.mk ⟨init.grDualEquiv j (dualFiltToKer init j (r • z)),
        kerToResPCohom_mem init hj (r • z)⟩ =
      init.resP.postCohom (transposeGradedEquiv K σ r • LinearMap.id) j
        (QuotientAddGroup.mk ⟨init.grDualEquiv j (dualFiltToKer init j z),
          kerToResPCohom_mem init hj z⟩)
    rw [InductiveResolution.postCohom_mk]
    refine congrArg QuotientAddGroup.mk (Subtype.ext (LinearMap.ext fun v ↦ ?_))
    dsimp only
    rw [map_smul, map_smulₛₗ, LinearMap.comp_apply]
    rfl

private theorem ker_kerToResPCohom_le_ker_pi (init : FilteredFreeResolution K σ) {j : ℕ}
    (hj : j ≤ 2 * Fintype.card σ + 1) {z : AssociatedGradedModule (kerFilt init j)}
    (hz : kerToResPCohom init hj z = 0) : kerGrToCohomGr init j z = 0 := by
  have hz' : (QuotientAddGroup.mk ⟨init.grDualEquiv j (dualFiltToKer init j z),
      kerToResPCohom_mem init hj z⟩ :
      (init.resP.dualDiff (AssociatedGraded (bernsteinFiltration K σ)) j).ker ⧸
        (init.resP.prevDualRange (AssociatedGraded (bernsteinFiltration K σ)) j).comap
          (init.resP.dualDiff (AssociatedGraded (bernsteinFiltration K σ)) j).ker.subtype) = 0 :=
    hz
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_comap, AddSubgroup.coe_subtype] at hz'
  cases j with
  | zero =>
    rw [InductiveResolution.prevDualRange_zero, AddSubgroup.mem_bot] at hz'
    have h0 : dualFiltToKer init 0 z = 0 :=
      (init.grDualEquiv 0).injective (by rw [map_zero]; exact hz')
    have hz0 : z = 0 := (injective_mapAssociatedGradedModule_subspace (bernsteinFiltration K σ)
      (init.dualFilt 0) (dualKer init 0)) (by rwa [map_zero])
    rw [hz0, map_zero]
  | succ k =>
    rw [InductiveResolution.prevDualRange_succ, AddMonoidHom.mem_range] at hz'
    obtain ⟨w, hw⟩ := hz'
    let y := (init.grDualEquiv k).symm w
    have hk1 : k ≤ 2 * Fintype.card σ + 1 := by omega
    have hcomm : init.grDualEquiv (k + 1) (mapAssociatedGradedModule (bernsteinFiltration K σ)
        (init.dualDiffD_filtered hk1) y) = init.grDualEquiv (k + 1) (dualFiltToKer init (k + 1) z)
        := by
      refine LinearMap.ext fun v ↦ ?_
      rw [init.grDualEquiv_comm hk1 y v, ← LinearMap.comp_apply, ← init.resP_diff_eq k]
      dsimp only [y]; rw [(init.grDualEquiv k).apply_symm_apply]
      exact LinearMap.congr_fun hw v
    have heq1 := (init.grDualEquiv (k + 1)).injective hcomm
    have hcomp1 : dualFiltToKer init (k + 1) (mapAssociatedGradedModule (bernsteinFiltration K σ)
        (dualDiffToKer_filtered init hk1) y) = dualFiltToKer init (k + 1) z := by
      rw [dualFiltToKer, ← LinearMap.comp_apply, ← mapAssociatedGradedModule_comp]
      exact (LinearMap.congr_fun (mapAssociatedGradedModule_congr
        ((isFilteredLinearMap_pullback (init.dualFilt (k + 1))
          (dualKer init (k + 1)).subtype).comp (dualDiffToKer_filtered init hk1))
        (init.dualDiffD_filtered hk1) (LinearMap.ext fun _ ↦ rfl)) y).trans heq1
    have hz_eq : z = mapAssociatedGradedModule (bernsteinFiltration K σ)
        (dualDiffToKer_filtered init hk1) y :=
      (injective_mapAssociatedGradedModule_subspace (bernsteinFiltration K σ)
        (init.dualFilt (k + 1)) (dualKer init (k + 1))) hcomp1.symm
    rw [hz_eq, kerGrToCohomGr]
    exact mapAssociatedGradedModule_pushforward_comp_eq_zero (bernsteinFiltration K σ)
      (dualDiffToKer_filtered init hk1) (LinearMap.ext fun ψ ↦ by
        rw [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
          dualRangePrev_succ]
        exact ⟨ψ, rfl⟩) y

/-- Finite generation of the associated graded cohomology module `init.resP.Cohomology P j`. -/
theorem finite_resP_cohomology (init : FilteredFreeResolution K σ) (j : ℕ) :
    Module.Finite (AssociatedGraded (bernsteinFiltration K σ))
      (init.resP.Cohomology (AssociatedGraded (bernsteinFiltration K σ)) j) := by
  let P := AssociatedGraded (bernsteinFiltration K σ)
  have _ : IsNoetherianRing P := isNoetherianRing_associatedGradedBernstein K σ
  have _ : Module.Finite P (init.resP.F j) :=
    Module.Finite.equiv (associatedGradedBernsteinFreeEquiv K σ (init.itD j)).symm
  have _ : IsNoetherian P (init.resP.F j →ₗ[P] P) :=
    isNoetherian_of_isNoetherianRing_of_finite P _
  let S : Submodule P (init.resP.F j →ₗ[P] P) :=
    { (init.resP.dualDiff P j).ker with
      smul_mem' := fun r φ hφ ↦ by
        rw [AddSubgroup.mem_carrier, AddMonoidHom.mem_ker] at hφ ⊢
        refine LinearMap.ext fun x ↦ ?_; change r • (init.resP.dualDiff P j φ x) = 0
        rw [hφ]; simp }
  have _ : Module.Finite P S := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  let qS : S →ₗ[P] init.resP.Cohomology P j :=
    { toFun := fun φ ↦ QuotientAddGroup.mk ⟨φ.1, φ.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r φ ↦ by
        change QuotientAddGroup.mk ⟨r • φ.1, _⟩ =
          init.resP.postCohom (r • LinearMap.id) j (QuotientAddGroup.mk ⟨φ.1, φ.2⟩)
        rw [InductiveResolution.postCohom_mk]
        exact congrArg QuotientAddGroup.mk (Subtype.ext (LinearMap.ext fun _ ↦ rfl)) }
  exact Module.Finite.of_surjective qS fun x ↦ by
    obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective x; exact ⟨⟨φ.1, φ.2⟩, rfl⟩

/-- Vanishing of `Ext^j_P(gr(init.Γ), P)` implies vanishing of `DualCohom init j`
for `j ≤ 2 * Fintype.card σ + 1`. -/
theorem subsingleton_dualCohom_of_subsingleton_ext_graded (init : FilteredFreeResolution K σ)
    {j : ℕ} (hj : j ≤ 2 * Fintype.card σ + 1)
    (hsub : Subsingleton (Abelian.Ext.{u}
      (ModuleCat.of (AssociatedGraded (bernsteinFiltration K σ))
        (AssociatedGradedModule init.Γ))
      (ModuleCat.of (AssociatedGraded (bernsteinFiltration K σ))
        (AssociatedGraded (bernsteinFiltration K σ))) j)) :
    Subsingleton (DualCohom init j) := by
  obtain ⟨eE⟩ := init.resP.exists_cohomLinearEquivExt
    (AssociatedGraded (bernsteinFiltration K σ)) j
  have _ : Subsingleton
      (init.resP.Cohomology (AssociatedGraded (bernsteinFiltration K σ)) j) :=
    eE.toEquiv.subsingleton_congr.mpr hsub
  have hpi : ∀ z, kerGrToCohomGr init j z = 0 := fun z ↦
    ker_kerToResPCohom_le_ker_pi init hj (Subsingleton.elim (kerToResPCohom init hj z) 0)
  have hgr : Subsingleton (AssociatedGradedModule (dualCohomFilt init j)) :=
    subsingleton_iff_forall_eq 0 |>.mpr fun y ↦ by
      obtain ⟨z, rfl⟩ := surjective_mapAssociatedGradedModule_pushforward (bernsteinFiltration K σ)
        (kerFilt init j) _ y
      exact hpi z
  have hfilt : ∀ m, dualCohomFilt init j m = ⊥ := fun m ↦ by
    induction m with
    | zero => exact dualCohomFilt_zero_eq_bot init (by omega)
    | succ m ih =>
      rw [eq_bot_iff]; intro x hx
      have h0 : moduleSymbol (dualCohomFilt init j) (m + 1) ⟨x, hx⟩ = 0 :=
        @Subsingleton.elim (AssociatedGradedModule (dualCohomFilt init j)) hgr _ 0
      rw [moduleSymbol_eq_zero_iff, modulePrev_succ, ih] at h0; exact h0
  have _ : IsExhaustiveModule (dualCohomFilt init j) :=
    ((isGoodModuleFiltration_iff _ _).mp (isGoodModuleFiltration_dualCohomFilt init j)).1
  refine subsingleton_iff_forall_eq 0 |>.mpr fun x ↦ ?_
  obtain ⟨m, hm⟩ := exists_mem_module (dualCohomFilt init j) x
  rwa [hfilt m, Submodule.mem_bot] at hm

/-- Graded support dimension of `gr(DualCohom init j)` is bounded above by the support dimension
of `Ext^j_P(gr(init.Γ), P)` for `j ≤ 2 * Fintype.card σ + 1`. -/
theorem supportDim_gr_dualCohom_le_ext (init : FilteredFreeResolution K σ) {j : ℕ}
    (hj : j ≤ 2 * Fintype.card σ + 1) :
    Module.supportDim (AssociatedGraded (bernsteinFiltration K σ))
        (AssociatedGradedModule (dualCohomFilt init j)) ≤
      Module.supportDim (AssociatedGraded (bernsteinFiltration K σ))
        (Abelian.Ext.{u}
          (ModuleCat.of (AssociatedGraded (bernsteinFiltration K σ))
            (AssociatedGradedModule init.Γ))
          (ModuleCat.of (AssociatedGraded (bernsteinFiltration K σ))
            (AssociatedGraded (bernsteinFiltration K σ))) j) := by
  let P := AssociatedGraded (bernsteinFiltration K σ); let τ := transposeGradedEquiv K σ
  let E := Abelian.Ext.{u} (ModuleCat.of P (AssociatedGradedModule init.Γ)) (ModuleCat.of P P) j
  let G := AssociatedGradedModule (dualCohomFilt init j)
  by_cases hG : Subsingleton G
  · have hsup : Module.support P G = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
      have hloc : Subsingleton (LocalizedModule p.asIdeal.primeCompl G) :=
        ⟨fun x y ↦ by
          induction x using LocalizedModule.induction_on with | h a₁ s₁ => ?_
          induction y using LocalizedModule.induction_on with | h a₂ s₂ => ?_
          rw [@Subsingleton.elim _ hG a₁ 0, @Subsingleton.elim _ hG a₂ 0,
            LocalizedModule.zero_mk, LocalizedModule.zero_mk]⟩
      exact (not_nontrivial_iff_subsingleton.mpr hloc) (Module.mem_support_iff.mp hp)
    rw [Module.supportDim, hsup, Order.krullDim_eq_bot_iff.mpr inferInstance]; exact bot_le
  have _ : Nontrivial G := not_subsingleton_iff_nontrivial.mp hG
  have _ : IsNoetherianRing P := isNoetherianRing_associatedGradedBernstein K σ
  have _ : Module.Finite P G :=
    ((isGoodModuleFiltration_iff _ _).mp (isGoodModuleFiltration_dualCohomFilt init j)).2
  have _ : Module.Finite P (init.resP.Cohomology P j) := finite_resP_cohomology init j
  obtain ⟨eE⟩ := init.resP.exists_cohomLinearEquivExt P j
  have _ : Module.Finite P E := Module.Finite.equiv eE
  have hmap : (Module.annihilator P E).map τ.toRingHom ≤ Module.annihilator P G := by
    rw [Ideal.map_le_iff_le_comap]; intro r hr
    rw [Ideal.mem_comap, Module.mem_annihilator]; intro y
    obtain ⟨z, rfl⟩ := surjective_mapAssociatedGradedModule_pushforward (bernsteinFiltration K σ)
      (kerFilt init j) _ y
    have hker : kerToResPCohom init hj ((τ r) • z) = 0 := by
      rw [LinearMap.map_smulₛₗ]; change init.resP.postCohom ((τ (τ r)) • LinearMap.id) j _ = 0
      rw [transposeGradedEquiv_invol]
      apply eE.injective; change eE (init.resP.postCohom (r • LinearMap.id) j _) = _
      rw [show init.resP.postCohom (r • LinearMap.id) j (kerToResPCohom init hj z) =
        r • kerToResPCohom init hj z from rfl, map_smul, map_zero]
      exact Module.mem_annihilator.mp hr (eE (kerToResPCohom init hj z))
    rw [← LinearMap.map_smul]; exact ker_kerToResPCohom_le_ker_pi init hj hker
  rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator,
    Module.supportDim_eq_ringKrullDim_quotient_annihilator]
  have hle : ringKrullDim (P ⧸ Module.annihilator P G) ≤
      ringKrullDim (P ⧸ (Module.annihilator P E).map τ.toRingHom) := by
    rw [ringKrullDim_quotient, ringKrullDim_quotient]
    exact Order.krullDim_le_of_strictMono (fun p ↦ ⟨p.1, hmap.trans p.2⟩) (fun _ _ h ↦ h)
  have heq : ringKrullDim (P ⧸ (Module.annihilator P E).map τ.toRingHom) =
      ringKrullDim (P ⧸ Module.annihilator P E) :=
    (ringKrullDim_eq_of_ringEquiv
      (Ideal.quotientEquiv (Module.annihilator P E) ((Module.annihilator P E).map τ.toRingHom)
        τ.toRingEquiv rfl)).symm
  exact hle.trans_eq heq

end CohomComparison

end DualCohomologyAndFiltration

end PaperLib.WeylAlgebra
