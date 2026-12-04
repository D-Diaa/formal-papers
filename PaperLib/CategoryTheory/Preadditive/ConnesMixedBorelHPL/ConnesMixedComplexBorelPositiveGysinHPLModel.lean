module

public import PaperLib.Algebra.Homology.MixedComplex
public import Mathlib.Analysis.SpecificLimits.Basic
public import TauCeti.Algebra.Homology.Contraction.Perturbation
public import TauCeti.Algebra.Homology.SquareZero

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.Homology
import Mathlib.Algebra.Homology.ShortComplex.LeftHomology
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Neighborhoods
import TauCeti.Algebra.DirectSum.FiniteSupport
import TauCeti.Algebra.Homology.Contraction.Linear.Basic
import TauCeti.Algebra.Homology.HomologySequenceLemmas
import TauCeti.LinearAlgebra.End.LocallyNilpotent

/-!
# Connes Mixed Complexes, Positive Borel `S¹` Gysin Triangle, and Equivariant HPL Model

This module develops `ℤ`-graded Connes mixed complexes `(C_*, d, B)` (`deg d = -1`, `deg B = +1`,
`d² = 0`, `B² = 0`, `d B + B d = 0`), the positive Borel `S¹`-equivariant complex
`C^{S¹}_* = (C_* ⊗ R[u, u⁻¹] / u R[u], d + u B)` (`deg u = -2`), the functorial Gysin `I-S-B`
long exact triangle and quasi-isomorphism invariance for bounded-below mixed complexes, the
`S¹`-equivariant Homological Perturbation Lemma via `TauCeti.LinearSpecialContraction.perturb`,
and cofinal filtered exhaustions with asymptotic linear index-slope recovery on the Hopf
circle-bundle orbit model. All theorems are proved under standard Lean axioms.
-/

public section

namespace Geometry.LiouvilleMaslovMixedS1

open CategoryTheory DirectSum Filter
open scoped Topology

universe uR uM uN

/-! ### 1. `ℤ`-Graded Connes Mixed Complexes -/

section MixedComplexDef

/-- A `ℤ`-graded Connes mixed complex `(X_*, d, B)` over a commutative ring `R`, with
homological differential `d` of degree `-1` (`j + 1 = i`), Connes operator `B` of degree `+1`
(`i + 1 = j`), `d² = 0`, `B² = 0`, and anticommutation `d B + B d = 0`. -/
structure ConnesMixedComplex (R : Type uR) [CommRing R] : Type (max uR (uM + 1)) where
  /-- The underlying `ℤ`-graded family of `R`-modules. -/
  X : ℤ → Type uM
  [addCommGroup : ∀ k : ℤ, AddCommGroup (X k)]
  [module : ∀ k : ℤ, Module R (X k)]
  /-- The homological differential `d` of degree `-1` (`i ↦ i - 1`). -/
  d : ∀ i j : ℤ, X i →ₗ[R] X j
  /-- Shape condition for `d`: `d i j = 0` unless `j + 1 = i`. -/
  shape_d : ∀ i j : ℤ, j + 1 ≠ i → d i j = 0
  /-- `d` squares to zero. -/
  d_comp_d' : ∀ i j k : ℤ, d j k ∘ₗ d i j = 0
  /-- The Connes operator `B` of degree `+1` (`i ↦ i + 1`). -/
  B : ∀ i j : ℤ, X i →ₗ[R] X j
  /-- Shape condition for `B`: `B i j = 0` unless `i + 1 = j`. -/
  shape_B : ∀ i j : ℤ, i + 1 ≠ j → B i j = 0
  /-- `B` squares to zero. -/
  B_comp_B' : ∀ i j k : ℤ, B j k ∘ₗ B i j = 0
  /-- Anticommutation `d B + B d = 0` in every degree `k`. -/
  d_comp_B_add_B_comp_d' : ∀ k : ℤ, d (k + 1) k ∘ₗ B k (k + 1) + B (k - 1) k ∘ₗ d k (k - 1) = 0
attribute [instance] ConnesMixedComplex.addCommGroup ConnesMixedComplex.module

end MixedComplexDef

namespace ConnesMixedComplex

section BasicAPI

variable {R : Type uR} [CommRing R] (C : ConnesMixedComplex.{uR, uM} R)

/-- `d² = 0` for arbitrary indices `i, j, k : ℤ`. -/
@[simp] theorem d_comp_d (i j k : ℤ) : C.d j k ∘ₗ C.d i j = 0 := C.d_comp_d' i j k
/-- Elementwise `d(d x) = 0`. -/
@[simp] theorem d_d_apply (i j k : ℤ) (x : C.X i) : C.d j k (C.d i j x) = 0 :=
  DFunLike.congr_fun (C.d_comp_d i j k) x
/-- `B² = 0` for arbitrary indices `i, j, k : ℤ`. -/
@[simp] theorem B_comp_B (i j k : ℤ) : C.B j k ∘ₗ C.B i j = 0 := C.B_comp_B' i j k
/-- Elementwise `B(B x) = 0`. -/
@[simp] theorem B_B_apply (i j k : ℤ) (x : C.X i) : C.B j k (C.B i j x) = 0 :=
  DFunLike.congr_fun (C.B_comp_B i j k) x
/-- Anticommutation `d B + B d = 0` on degree `k`. -/
theorem d_comp_B_add_B_comp_d (k : ℤ) :
    C.d (k + 1) k ∘ₗ C.B k (k + 1) + C.B (k - 1) k ∘ₗ C.d k (k - 1) = 0 :=
  C.d_comp_B_add_B_comp_d' k
/-- Elementwise anticommutation `d(B x) + B(d x) = 0`. -/
theorem d_B_add_B_d_apply (k : ℤ) (x : C.X k) :
    C.d (k + 1) k (C.B k (k + 1) x) + C.B (k - 1) k (C.d k (k - 1) x) = 0 :=
  DFunLike.congr_fun (C.d_comp_B_add_B_comp_d k) x
/-- Degree-0 `R`-linear morphisms of `ConnesMixedComplex R` commuting with `d` and `B`. -/
@[ext]
structure Hom (C D : ConnesMixedComplex.{uR, uM} R) : Type (max uR uM) where
  /-- Degreewise `R`-linear maps `C_k →ₗ[R] D_k`. -/
  f : ∀ k : ℤ, C.X k →ₗ[R] D.X k
  /-- Compatibility with `d`. -/
  comm_d : ∀ i j : ℤ, D.d i j ∘ₗ f i = f j ∘ₗ C.d i j
  /-- Compatibility with `B`. -/
  comm_B : ∀ i j : ℤ, D.B i j ∘ₗ f i = f j ∘ₗ C.B i j
/-- Identity morphism on a `ConnesMixedComplex R`. -/
@[expose] def Hom.id (C : ConnesMixedComplex.{uR, uM} R) : Hom C C :=
  { f := fun _ ↦ LinearMap.id, comm_d := fun _ _ ↦ (by simp), comm_B := fun _ _ ↦ (by simp) }
/-- Composition of morphisms of `ConnesMixedComplex R`. -/
@[expose] def Hom.comp {C D E : ConnesMixedComplex.{uR, uM} R}
    (g : Hom D E) (f : Hom C D) : Hom C E where
  f k := g.f k ∘ₗ f.f k
  comm_d i j := by
    rw [← LinearMap.comp_assoc, g.comm_d, LinearMap.comp_assoc, f.comm_d, ← LinearMap.comp_assoc]
  comm_B i j := by
    rw [← LinearMap.comp_assoc, g.comm_B, LinearMap.comp_assoc, f.comm_B, ← LinearMap.comp_assoc]
/-- Category instance on `ConnesMixedComplex.{uR, uM} R` with degree-0 mixed-complex morphisms. -/
instance instCategory : Category (ConnesMixedComplex.{uR, uM} R) where
  Hom C D := Hom C D; id C := Hom.id C; comp f g := Hom.comp g f
  id_comp _ := by ext k x; rfl
  comp_id _ := by ext k x; rfl
  assoc _ _ _ := by ext k x; rfl
@[simp] theorem id_f (k : ℤ) : (𝟙 C : C ⟶ C).f k = LinearMap.id := rfl
@[simp] theorem comp_f {D E : ConnesMixedComplex.{uR, uM} R} (φ : C ⟶ D) (ψ : D ⟶ E) (k : ℤ) :
    (φ ≫ ψ).f k = ψ.f k ∘ₗ φ.f k := rfl
/-- Underlying `ℤ`-indexed chain complex `(C_*, d)` in `ModuleCat.{uM} R`. -/
@[expose] def toChainComplex : ChainComplex (ModuleCat.{uM} R) ℤ where
  X k := ModuleCat.of R (C.X k); d i j := ModuleCat.ofHom (C.d i j)
  shape i j hij := by
    simp only [ComplexShape.down_Rel] at hij; rw [C.shape_d i j hij, ModuleCat.ofHom_zero]
  d_comp_d' i j k _ _ := by rw [← ModuleCat.ofHom_comp, C.d_comp_d, ModuleCat.ofHom_zero]
@[simp] theorem toChainComplex_X (k : ℤ) : C.toChainComplex.X k = ModuleCat.of R (C.X k) := rfl
@[simp] theorem toChainComplex_d (i j : ℤ) :
    C.toChainComplex.d i j = ModuleCat.ofHom (C.d i j) := rfl
/-- Chain map on underlying complexes induced by a mixed-complex morphism `φ : C ⟶ D`. -/
@[expose] def toChainComplexMap {C D : ConnesMixedComplex.{uR, uM} R} (φ : C ⟶ D) :
    C.toChainComplex ⟶ D.toChainComplex where
  f k := ModuleCat.ofHom (φ.f k); comm' i j _ := ModuleCat.hom_ext (φ.comm_d i j)
@[simp] theorem toChainComplexMap_f {C D : ConnesMixedComplex.{uR, uM} R} (φ : C ⟶ D) (k : ℤ) :
    (toChainComplexMap φ).f k = ModuleCat.ofHom (φ.f k) := rfl
@[simp] theorem toChainComplexMap_id : toChainComplexMap (𝟙 C) = 𝟙 C.toChainComplex :=
  HomologicalComplex.hom_ext _ _ fun _ ↦ rfl
@[simp] theorem toChainComplexMap_comp {C D E : ConnesMixedComplex.{uR, uM} R}
    (φ : C ⟶ D) (ψ : D ⟶ E) :
    toChainComplexMap (φ ≫ ψ) = toChainComplexMap φ ≫ toChainComplexMap ψ := by ext k x; rfl
/-- Non-equivariant homology `H_k(C) = H_k(C_*, d)` in degree `k : ℤ`. -/
noncomputable abbrev homology (k : ℤ) : ModuleCat.{uM} R := C.toChainComplex.homology k
/-- Total graded direct sum `⨁ k : ℤ, C.X k`. -/
abbrev totalSpace : Type uM := DirectSum ℤ C.X
private lemma cast_zero {i j : ℤ} (h : i = j) : (h ▸ (0 : C.X i) : C.X j) = 0 := by subst h; rfl
private lemma cast_add {i j : ℤ} (h : i = j) (x y : C.X i) :
    (h ▸ (x + y) : C.X j) = (h ▸ x) + (h ▸ y) := by subst h; rfl
private lemma cast_smul {i j : ℤ} (h : i = j) (r : R) (x : C.X i) :
    (h ▸ (r • x) : C.X j) = r • (h ▸ x) := by subst h; rfl
private lemma cast_trans {i j k : ℤ} (hij : i = j) (hjk : j = k) (x : C.X i) :
    (hjk ▸ (hij ▸ x) : C.X k) = ((hij.trans hjk) ▸ x) := by subst hij hjk; rfl
private lemma cast_symm_apply {i j : ℤ} (h : i = j) (y : C.X j) :
    (h ▸ (h.symm ▸ y) : C.X j) = y := by subst h; rfl
private lemma cast_injective {i j : ℤ} (h : i = j) :
    Function.Injective (fun x : C.X i ↦ (h ▸ x : C.X j)) := by subst h; exact Function.injective_id
private lemma cast_d {i₁ i₂ j₁ j₂ : ℤ} (hi : i₁ = i₂) (hj : j₁ = j₂) (x : C.X i₁) :
    (hj ▸ C.d i₁ j₁ x : C.X j₂) = C.d i₂ j₂ (hi ▸ x) := by subst hi hj; rfl
private lemma cast_B {i₁ i₂ j₁ j₂ : ℤ} (hi : i₁ = i₂) (hj : j₁ = j₂) (x : C.X i₁) :
    (hj ▸ C.B i₁ j₁ x : C.X j₂) = C.B i₂ j₂ (hi ▸ x) := by subst hi hj; rfl
private def castHom {i j : ℤ} (h : i = j) : C.X i →ₗ[R] C.X j :=
  { toFun := fun x ↦ h ▸ x, map_add' := cast_add C h, map_smul' := cast_smul C h }
private lemma lof_d_B_eq {i j k k' : ℤ} (h : k = k') (x : C.X i) : DirectSum.lof R ℤ C.X k
    (C.d j k (C.B i j x)) = DirectSum.lof R ℤ C.X k' (C.d j k' (C.B i j x)) := by subst h; rfl
private lemma lof_B_d_eq {i j k k' : ℤ} (h : k = k') (x : C.X i) : DirectSum.lof R ℤ C.X k
    (C.B j k (C.d i j x)) = DirectSum.lof R ℤ C.X k' (C.B j k' (C.d i j x)) := by subst h; rfl
/-- Total differential `d` on `⨁ k, C.X k`. -/
def totalDiff : Module.End R C.totalSpace :=
  DirectSum.toModule R ℤ C.totalSpace fun i ↦ DirectSum.lof R ℤ C.X (i - 1) ∘ₗ C.d i (i - 1)
@[simp] theorem totalDiff_lof (i : ℤ) (x : C.X i) : C.totalDiff (DirectSum.lof R ℤ C.X i x) =
    DirectSum.lof R ℤ C.X (i - 1) (C.d i (i - 1) x) := DirectSum.toModule_lof R i x
/-- Total Connes operator `B` on `⨁ k, C.X k`. -/
def totalConnesB : Module.End R C.totalSpace :=
  DirectSum.toModule R ℤ C.totalSpace fun i ↦ DirectSum.lof R ℤ C.X (i + 1) ∘ₗ C.B i (i + 1)
@[simp] theorem totalConnesB_lof (i : ℤ) (x : C.X i) : C.totalConnesB (DirectSum.lof R ℤ C.X i x)
    = DirectSum.lof R ℤ C.X (i + 1) (C.B i (i + 1) x) := DirectSum.toModule_lof R i x
/-- Bridge to `LinearMap.IsMixedPair`: `(totalDiff, totalConnesB)` is a mixed pair. -/
theorem isMixedPair_total : LinearMap.IsMixedPair C.totalDiff C.totalConnesB :=
  ⟨by ext i x; simp, by ext i x; simp, by
    ext i x
    simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.comp_apply, totalConnesB_lof,
      totalDiff_lof, LinearMap.zero_apply]
    rw [C.lof_d_B_eq (by ring : i + 1 - 1 = i), C.lof_B_d_eq (by ring : i - 1 + 1 = i),
      ← map_add, C.d_B_add_B_d_apply, map_zero]⟩

end BasicAPI

/-! ### 2. Positive Borel `S¹`-Equivariant Complex & Gysin `I-S-B` Triangle -/

section BorelPositive

variable {R : Type uR} [CommRing R] (C : ConnesMixedComplex.{uR, uM} R)

/-- Degree-`k` component `⨁_{j : ℕ} C_{k - 2j}` of the positive Borel `S¹`-equivariant complex,
modeling `(C_* ⊗ R[u, u⁻¹] / u R[u])_k` with `deg u = -2` and `deg u^{-j} = +2j`. -/
abbrev borelPositivePiece (k : ℤ) : Type uM := DirectSum ℕ (fun j : ℕ ↦ C.X (k - 2 * (j : ℤ)))
/-- Positive Borel `S¹`-equivariant differential `d + u B : C^{S¹}_i →ₗ[R] C^{S¹}_j`, sending
`x ⊗ u^{-m}` to `d(x) ⊗ u^{-m}` plus `B(x) ⊗ u^{-(m - 1)}` when `m ≥ 1`. -/
def borelPositiveDiff (i j : ℤ) : C.borelPositivePiece i →ₗ[R] C.borelPositivePiece j :=
  DirectSum.toModule R ℕ (C.borelPositivePiece j) fun m ↦ match m with
    | 0 => DirectSum.lof R ℕ (fun n ↦ C.X (j - 2 * (n : ℤ))) 0 ∘ₗ C.d (i - 2 * (0 : ℤ))
        (j - 2 * (0 : ℤ))
    | m' + 1 => DirectSum.lof R ℕ (fun n ↦ C.X (j - 2 * (n : ℤ))) (m' + 1) ∘ₗ
        C.d (i - 2 * ((m' + 1 : ℕ) : ℤ)) (j - 2 * ((m' + 1 : ℕ) : ℤ)) +
      DirectSum.lof R ℕ (fun n ↦ C.X (j - 2 * (n : ℤ))) m' ∘ₗ
        C.B (i - 2 * ((m' + 1 : ℕ) : ℤ)) (j - 2 * (m' : ℤ))
theorem borelPositiveDiff_lof_zero (i j : ℤ) (x : C.X (i - 2 * (0 : ℤ))) :
    C.borelPositiveDiff i j (DirectSum.lof R ℕ _ 0 x) = DirectSum.lof R ℕ (fun n ↦ C.X (j - 2 *
      (n : ℤ))) 0 (C.d (i - 2 * (0 : ℤ)) (j - 2 * (0 : ℤ)) x) := by simp [borelPositiveDiff]
theorem borelPositiveDiff_lof_succ (i j : ℤ) (m : ℕ) (x : C.X (i - 2 * ((m + 1 : ℕ) : ℤ))) :
    C.borelPositiveDiff i j (DirectSum.lof R ℕ _ (m + 1) x) =
      DirectSum.lof R ℕ (fun n ↦ C.X (j - 2 * (n : ℤ))) (m + 1) (C.d (i - 2 * ((m + 1 : ℕ) : ℤ))
        (j - 2 * ((m + 1 : ℕ) : ℤ)) x) + DirectSum.lof R ℕ (fun n ↦ C.X (j - 2 * (n : ℤ))) m
        (C.B (i - 2 * ((m + 1 : ℕ) : ℤ)) (j - 2 * (m : ℤ)) x) := by simp [borelPositiveDiff]
/-- Shape vanishing: `borelPositiveDiff i j = 0` unless `j + 1 = i`. -/
theorem borelPositiveDiff_shape (i j : ℤ) (hij : j + 1 ≠ i) : C.borelPositiveDiff i j = 0 :=
  DirectSum.linearMap_ext R fun m ↦ LinearMap.ext fun x ↦ by cases m with
  | zero => simp only [LinearMap.comp_apply, borelPositiveDiff_lof_zero, LinearMap.zero_apply]
            rw [C.shape_d _ _ (by omega), LinearMap.zero_apply, map_zero]
  | succ _ => simp only [LinearMap.comp_apply, borelPositiveDiff_lof_succ, LinearMap.zero_apply]
              rw [C.shape_d _ _ (by push_cast; omega), C.shape_B _ _ (by push_cast; omega),
                LinearMap.zero_apply, LinearMap.zero_apply, map_zero, map_zero, add_zero]
private lemma B_d_add_d_B_cast {s t u v : ℤ} (ht : t = s - 1) (hu : u = s + 1) (hv : v = s)
    (x : C.X s) : C.B t v (C.d s t x) + C.d u v (C.B s u x) = 0 := by
  subst ht hu hv; rw [add_comm]; exact C.d_B_add_B_d_apply v x
/-- The positive Borel differential squares to zero: `(d + u B)² = 0`. -/
theorem borelPositiveDiff_sq_zero (i j k : ℤ) :
    C.borelPositiveDiff j k ∘ₗ C.borelPositiveDiff i j = 0 := by
  by_cases hij : j + 1 = i; swap; · rw [C.borelPositiveDiff_shape i j hij, LinearMap.comp_zero]
  by_cases hjk : k + 1 = j; swap; · rw [C.borelPositiveDiff_shape j k hjk, LinearMap.zero_comp]
  refine DirectSum.linearMap_ext R fun m ↦ LinearMap.ext fun x ↦ ?_; rcases m with _ | _ | m''
  · simp only [LinearMap.comp_apply, borelPositiveDiff_lof_zero, LinearMap.zero_apply]
    rw [C.d_d_apply, map_zero]
  · simp only [LinearMap.comp_apply, borelPositiveDiff_lof_succ, map_add,
      borelPositiveDiff_lof_zero, LinearMap.zero_apply]
    rw [C.d_d_apply, map_zero, zero_add, ← map_add, ← map_zero (DirectSum.lof R ℕ _ 0)]
    exact congrArg (DirectSum.lof R ℕ _ 0) (B_d_add_d_B_cast C (by push_cast; omega)
      (by push_cast; omega) (by push_cast; omega) x)
  · simp only [LinearMap.comp_apply, borelPositiveDiff_lof_succ, map_add, LinearMap.zero_apply]
    rw [C.d_d_apply, map_zero, zero_add, C.B_B_apply, map_zero, add_zero, ← map_add,
      ← map_zero (DirectSum.lof R ℕ _ (m'' + 1))]
    exact congrArg (DirectSum.lof R ℕ _ (m'' + 1)) (B_d_add_d_B_cast C (by push_cast; omega)
      (by push_cast; omega) (by push_cast; omega) x)
/-- The positive Borel `S¹`-equivariant chain complex `C^{S¹}_*` in `ModuleCat.{uM} R`. -/
@[expose] def borelPositiveS1Complex : ChainComplex (ModuleCat.{uM} R) ℤ where
  X k := ModuleCat.of R (C.borelPositivePiece k); d i j := ModuleCat.ofHom (C.borelPositiveDiff i j)
  shape i j hij := by simp only [ComplexShape.down_Rel] at hij; rw [C.borelPositiveDiff_shape i j
    hij, ModuleCat.ofHom_zero]
  d_comp_d' _ _ _ _ _ := by rw [← ModuleCat.ofHom_comp, C.borelPositiveDiff_sq_zero,
    ModuleCat.ofHom_zero]
@[simp] theorem borelPositiveS1Complex_X (k : ℤ) :
    C.borelPositiveS1Complex.X k = ModuleCat.of R (C.borelPositivePiece k) := rfl
@[simp] theorem borelPositiveS1Complex_d (i j : ℤ) :
    C.borelPositiveS1Complex.d i j = ModuleCat.ofHom (C.borelPositiveDiff i j) := rfl
/-- Positive Borel `S¹`-equivariant homology `H_k^{S¹}(C) := H_k(C^{S¹}_*)`. -/
noncomputable abbrev borelPositiveS1Homology (k : ℤ) : ModuleCat.{uM} R :=
  C.borelPositiveS1Complex.homology k
/-- Degreewise `R`-linear map on `borelPositivePiece` induced by `φ : C ⟶ D`. -/
def borelPositivePieceMap {C D : ConnesMixedComplex.{uR, uM} R} (φ : C ⟶ D) (k : ℤ) :
    C.borelPositivePiece k →ₗ[R] D.borelPositivePiece k :=
  DirectSum.lmap fun j ↦ φ.f (k - 2 * (j : ℤ))
@[simp] theorem borelPositivePieceMap_lof {C D : ConnesMixedComplex.{uR, uM} R} (φ : C ⟶ D)
    (k : ℤ) (j : ℕ) (x : C.X (k - 2 * (j : ℤ))) :
    borelPositivePieceMap φ k (DirectSum.lof R ℕ _ j x) = DirectSum.lof R ℕ (fun n ↦ D.X (k - 2 *
      (n : ℤ))) j (φ.f (k - 2 * (j : ℤ)) x) := by simp [borelPositivePieceMap]
theorem borelPositivePieceMap_comm_diff {C D : ConnesMixedComplex.{uR, uM} R}
    (φ : C ⟶ D) (i j : ℤ) : D.borelPositiveDiff i j ∘ₗ borelPositivePieceMap φ i =
      borelPositivePieceMap φ j ∘ₗ C.borelPositiveDiff i j := by
  refine DirectSum.linearMap_ext R fun m ↦ LinearMap.ext fun x ↦ ?_; cases m with
  | zero => simp only [LinearMap.comp_apply, borelPositivePieceMap_lof, borelPositiveDiff_lof_zero]
            exact congrArg (DirectSum.lof R ℕ _ 0) (DFunLike.congr_fun (φ.comm_d _ _) x)
  | succ m' =>
    simp only [LinearMap.comp_apply, borelPositivePieceMap_lof, borelPositiveDiff_lof_succ, map_add]
    exact congrArg₂ (· + ·)
      (congrArg (DirectSum.lof R ℕ _ (m' + 1)) (DFunLike.congr_fun (φ.comm_d _ _) x))
      (congrArg (DirectSum.lof R ℕ _ m') (DFunLike.congr_fun (φ.comm_B _ _) x))
/-- Functorial chain map `C^{S¹}_* ⟶ D^{S¹}_*` induced by `φ : C ⟶ D`. -/
@[expose] def borelPositiveS1ComplexMap {C D : ConnesMixedComplex.{uR, uM} R} (φ : C ⟶ D) :
    C.borelPositiveS1Complex ⟶ D.borelPositiveS1Complex where
  f k := ModuleCat.ofHom (borelPositivePieceMap φ k)
  comm' i j _ := ModuleCat.hom_ext (borelPositivePieceMap_comm_diff φ i j)
@[simp] theorem borelPositiveS1ComplexMap_f {C D : ConnesMixedComplex.{uR, uM} R}
    (φ : C ⟶ D) (k : ℤ) :
    (borelPositiveS1ComplexMap φ).f k = ModuleCat.ofHom (borelPositivePieceMap φ k) := rfl
@[simp] theorem borelPositiveS1ComplexMap_id :
    borelPositiveS1ComplexMap (𝟙 C) = 𝟙 C.borelPositiveS1Complex :=
  HomologicalComplex.hom_ext _ _ fun _ ↦ ModuleCat.hom_ext (by
    change borelPositivePieceMap (𝟙 C) _ = LinearMap.id; simp [borelPositivePieceMap])
@[simp] theorem borelPositiveS1ComplexMap_comp {C D E : ConnesMixedComplex.{uR, uM} R}
    (φ : C ⟶ D) (ψ : D ⟶ E) : borelPositiveS1ComplexMap (φ ≫ ψ) =
      borelPositiveS1ComplexMap φ ≫ borelPositiveS1ComplexMap ψ :=
  HomologicalComplex.hom_ext _ _ fun _ ↦ ModuleCat.hom_ext (DirectSum.lmap_comp _ _)
/-- Degree-`-2`-shifted positive Borel complex `k ↦ C^{S¹}_{k - 2}`. -/
@[expose] def borelPositiveShiftComplex : ChainComplex (ModuleCat.{uM} R) ℤ where
  X k := ModuleCat.of R (C.borelPositivePiece (k - 2))
  d i j := ModuleCat.ofHom (C.borelPositiveDiff (i - 2) (j - 2))
  shape i j hij := by simp only [ComplexShape.down_Rel] at hij; rw [C.borelPositiveDiff_shape
    (i - 2) (j - 2) (by omega), ModuleCat.ofHom_zero]
  d_comp_d' _ _ _ _ _ := by rw [← ModuleCat.ofHom_comp, C.borelPositiveDiff_sq_zero,
    ModuleCat.ofHom_zero]
@[simp] theorem borelPositiveShiftComplex_X (k : ℤ) :
    C.borelPositiveShiftComplex.X k = ModuleCat.of R (C.borelPositivePiece (k - 2)) := rfl
@[simp] theorem borelPositiveShiftComplex_d (i j : ℤ) : C.borelPositiveShiftComplex.d i j =
    ModuleCat.ofHom (C.borelPositiveDiff (i - 2) (j - 2)) := rfl
/-- Functorial map on `borelPositiveShiftComplex` induced by `φ : C ⟶ D`. -/
@[expose] def borelPositiveShiftComplexMap {C D : ConnesMixedComplex.{uR, uM} R} (φ : C ⟶ D) :
    C.borelPositiveShiftComplex ⟶ D.borelPositiveShiftComplex where
  f k := ModuleCat.ofHom (borelPositivePieceMap φ (k - 2))
  comm' i j _ := ModuleCat.hom_ext (borelPositivePieceMap_comm_diff φ (i - 2) (j - 2))
@[simp] theorem borelPositiveShiftComplexMap_f {C D : ConnesMixedComplex.{uR, uM} R} (φ : C ⟶ D)
    (k : ℤ) : (borelPositiveShiftComplexMap φ).f k =
      ModuleCat.ofHom (borelPositivePieceMap φ (k - 2)) := rfl
private lemma borelPositiveDiff_comp_eqToHom {i i' j : ℤ} (h : i = i') :
    eqToHom (congrArg (fun t ↦ ModuleCat.of R (C.borelPositivePiece t)) h) ≫
      ModuleCat.ofHom (C.borelPositiveDiff i' j) = ModuleCat.ofHom (C.borelPositiveDiff i j) := by
  subst h; simp
private lemma borelPositiveDiff_eqToHom_comp {i j j' : ℤ} (h : j = j') :
    ModuleCat.ofHom (C.borelPositiveDiff i j) ≫ eqToHom (congrArg (fun t ↦
      ModuleCat.of R (C.borelPositivePiece t)) h) = ModuleCat.ofHom (C.borelPositiveDiff i j') := by
  subst h; simp
private noncomputable def borelPositiveShiftScIso (k : ℤ) :
    C.borelPositiveShiftComplex.sc' (k + 1) k (k - 1) ≅
      C.borelPositiveS1Complex.sc' (k - 1) (k - 2) (k - 3) := ShortComplex.isoMk
  (eqToIso (congrArg (fun t ↦ ModuleCat.of R (C.borelPositivePiece t)) (by ring))) (Iso.refl _)
  (eqToIso (congrArg (fun t ↦ ModuleCat.of R (C.borelPositivePiece t)) (by ring)))
  (by dsimp; rw [Category.comp_id]; exact C.borelPositiveDiff_comp_eqToHom (by ring))
  (by dsimp; rw [Category.id_comp]; exact (C.borelPositiveDiff_eqToHom_comp (by ring)).symm)
/-- Canonical isomorphism `H_k(borelPositiveShiftComplex C) ≅ H_{k - 2}^{S¹}(C)`. -/
noncomputable def borelPositiveShiftComplexHomologyIso (k : ℤ) :
    C.borelPositiveShiftComplex.homology k ≅ C.borelPositiveS1Homology (k - 2) :=
  C.borelPositiveShiftComplex.homologyIsoSc' (k + 1) k (k - 1) (by simp) (by simp) ≪≫
    ShortComplex.homologyMapIso (C.borelPositiveShiftScIso k) ≪≫
    (C.borelPositiveS1Complex.homologyIsoSc' (k - 1) (k - 2) (k - 3) (by simp; ring)
      (by simp; ring)).symm
private lemma borelPositivePieceMap_comp_eqToHom {C D : ConnesMixedComplex.{uR, uM} R}
    (φ : C ⟶ D) {i i' : ℤ} (h : i = i') : ModuleCat.ofHom (borelPositivePieceMap φ i) ≫
    eqToHom (congrArg (fun t ↦ ModuleCat.of R (D.borelPositivePiece t)) h) = eqToHom (congrArg
      (fun t ↦ ModuleCat.of R (C.borelPositivePiece t)) h) ≫
    ModuleCat.ofHom (borelPositivePieceMap φ i') := by subst h; simp
/-- Naturality of `borelPositiveShiftComplexHomologyIso` under mixed-complex morphisms. -/
@[reassoc] theorem homologyMap_borelPositiveShiftComplexMap
    {C D : ConnesMixedComplex.{uR, uM} R} (φ : C ⟶ D) (k : ℤ) :
    HomologicalComplex.homologyMap (borelPositiveShiftComplexMap φ) k ≫
      (D.borelPositiveShiftComplexHomologyIso k).hom =
    (C.borelPositiveShiftComplexHomologyIso k).hom ≫
      HomologicalComplex.homologyMap (borelPositiveS1ComplexMap φ) (k - 2) := by
  dsimp only [borelPositiveShiftComplexHomologyIso, Iso.trans_hom, Iso.symm_hom]
  rw [HomologicalComplex.homologyMap_comp_homologyIsoSc'_hom_assoc]
  have hsc : (HomologicalComplex.shortComplexFunctor' (ModuleCat.{uM} R) (ComplexShape.down ℤ)
      (k + 1) k (k - 1)).map (borelPositiveShiftComplexMap φ) ≫
      (D.borelPositiveShiftScIso k).hom = (C.borelPositiveShiftScIso k).hom ≫
      (HomologicalComplex.shortComplexFunctor' (ModuleCat.{uM} R) (ComplexShape.down ℤ)
        (k - 1) (k - 2) (k - 3)).map (borelPositiveS1ComplexMap φ) :=
    ShortComplex.Hom.ext (borelPositivePieceMap_comp_eqToHom φ (by ring)) rfl
      (borelPositivePieceMap_comp_eqToHom φ (by ring))
  rw [Category.assoc, ← Category.assoc (ShortComplex.homologyMap _),
    ShortComplex.homologyMapIso_hom, ShortComplex.homologyMapIso_hom,
    ← ShortComplex.homologyMap_comp, hsc, ShortComplex.homologyMap_comp, Category.assoc,
    Category.assoc]; congr 2
  have hnat := HomologicalComplex.homologyMap_comp_homologyIsoSc'_hom (borelPositiveS1ComplexMap φ)
    (k - 1) (k - 2) (k - 3) (by simp; ring) (by simp; ring)
  rw [Iso.eq_inv_comp, ← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
/-- Linear inclusion `C_k →ₗ[R] C^{S¹}_k` into the `j = 0` (`u^0`) summand. -/
def gysinIMap (k : ℤ) : C.X k →ₗ[R] C.borelPositivePiece k :=
  DirectSum.lof R ℕ (fun j ↦ C.X (k - 2 * (j : ℤ))) 0 ∘ₗ castHom C (by simp)
@[simp] theorem gysinIMap_apply (k : ℤ) (x : C.X k) : C.gysinIMap k x = DirectSum.lof R ℕ (fun j ↦
    C.X (k - 2 * (j : ℤ))) 0 ((by simp : k = k - 2 * (0 : ℤ)) ▸ x) := by simp [gysinIMap, castHom]
theorem borelPositiveDiff_comp_gysinIMap (i j : ℤ) :
    C.borelPositiveDiff i j ∘ₗ C.gysinIMap i = C.gysinIMap j ∘ₗ C.d i j := LinearMap.ext fun x ↦ by
  simp only [LinearMap.comp_apply, gysinIMap_apply, borelPositiveDiff_lof_zero]
  exact congrArg (DirectSum.lof R ℕ _ 0) (cast_d C (by simp) (by simp) x).symm
/-- The Gysin inclusion `I : C_* ⟶ C^{S¹}_*` onto the `u^0`-summand. -/
def gysinI : C.toChainComplex ⟶ C.borelPositiveS1Complex where
  f k := ModuleCat.ofHom (C.gysinIMap k); comm' i j _ := ModuleCat.hom_ext
    (C.borelPositiveDiff_comp_gysinIMap i j)
@[simp] theorem gysinI_f (k : ℤ) : C.gysinI.f k = ModuleCat.ofHom (C.gysinIMap k) := by
  simp [gysinI]
/-- Linear `u`-shift projection `C^{S¹}_k →ₗ[R] C^{S¹}_{k - 2}` (`u^{-(m+1)} ↦ u^{-m}`, killing
`u^0`). -/
def gysinSMap (k : ℤ) : C.borelPositivePiece k →ₗ[R] C.borelPositivePiece (k - 2) :=
  DirectSum.toModule R ℕ (C.borelPositivePiece (k - 2)) fun m ↦ match m with
    | 0 => 0
    | m' + 1 => DirectSum.lof R ℕ (fun n ↦ C.X ((k - 2) - 2 * (n : ℤ))) m' ∘ₗ
        castHom C (by push_cast; ring)
theorem gysinSMap_lof_zero (k : ℤ) (x : C.X (k - 2 * (0 : ℤ))) :
    C.gysinSMap k (DirectSum.lof R ℕ _ 0 x) = 0 := by simp [gysinSMap]
theorem gysinSMap_lof_succ (k : ℤ) (m : ℕ) (x : C.X (k - 2 * ((m + 1 : ℕ) : ℤ))) :
    C.gysinSMap k (DirectSum.lof R ℕ _ (m + 1) x) = DirectSum.lof R ℕ (fun n ↦ C.X ((k - 2) - 2 *
      (n : ℤ))) m ((by push_cast; ring : k - 2 * ((m + 1 : ℕ) : ℤ) = (k - 2) - 2 * (m : ℤ)) ▸ x) :=
  by simp only [gysinSMap, DirectSum.toModule_lof, LinearMap.comp_apply]; rfl
theorem borelPositiveDiff_comp_gysinSMap (i j : ℤ) : C.borelPositiveDiff (i - 2) (j - 2) ∘ₗ
    C.gysinSMap i = C.gysinSMap j ∘ₗ C.borelPositiveDiff i j :=
  DirectSum.linearMap_ext R fun m ↦ LinearMap.ext fun x ↦ by
    rcases m with _ | _ | m''
    · simp only [LinearMap.comp_apply, gysinSMap_lof_zero, borelPositiveDiff_lof_zero, map_zero]
    · simp only [LinearMap.comp_apply, gysinSMap_lof_succ, borelPositiveDiff_lof_zero,
        borelPositiveDiff_lof_succ, map_add, gysinSMap_lof_zero, add_zero]
      exact congrArg (DirectSum.lof R ℕ _ 0) (cast_d C (by push_cast; ring)
        (by push_cast; ring) x).symm
    · simp only [LinearMap.comp_apply, gysinSMap_lof_succ, borelPositiveDiff_lof_succ, map_add]
      exact congrArg₂ (· + ·) (congrArg (DirectSum.lof R ℕ _ (m'' + 1)) (cast_d C
        (by push_cast; ring) (by push_cast; ring) x).symm) (congrArg (DirectSum.lof R ℕ _ m'')
        (cast_B C (by push_cast; ring) (by push_cast; ring) x).symm)
/-- The Gysin periodicity shift map `S : C^{S¹}_* ⟶ C^{S¹}_{*-2}`. -/
def gysinS : C.borelPositiveS1Complex ⟶ C.borelPositiveShiftComplex where
  f k := ModuleCat.ofHom (C.gysinSMap k); comm' i j _ := ModuleCat.hom_ext
    (C.borelPositiveDiff_comp_gysinSMap i j)
@[simp] theorem gysinS_f (k : ℤ) : C.gysinS.f k = ModuleCat.ofHom (C.gysinSMap k) := by
  simp [gysinS]
private def gysinSectionMap (k : ℤ) : C.borelPositivePiece (k - 2) →ₗ[R] C.borelPositivePiece k :=
  DirectSum.toModule R ℕ (C.borelPositivePiece k) fun m ↦
    DirectSum.lof R ℕ (fun n ↦ C.X (k - 2 * (n : ℤ))) (m + 1) ∘ₗ castHom C (by push_cast; ring)
@[simp] private theorem gysinSectionMap_lof (k : ℤ) (m : ℕ) (x : C.X ((k - 2) - 2 * (m : ℤ))) :
    gysinSectionMap C k (DirectSum.lof R ℕ _ m x) = DirectSum.lof R ℕ (fun n ↦ C.X (k - 2 *
      (n : ℤ))) (m + 1) ((by push_cast; ring : (k - 2) - 2 * (m : ℤ) = k - 2 *
      ((m + 1 : ℕ) : ℤ)) ▸ x) := by
  simp only [gysinSectionMap, DirectSum.toModule_lof, LinearMap.comp_apply]; rfl
private lemma gysinSMap_comp_gysinSectionMap (k : ℤ) :
    C.gysinSMap k ∘ₗ gysinSectionMap C k = LinearMap.id :=
  DirectSum.linearMap_ext R fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.comp_apply, gysinSectionMap_lof, gysinSMap_lof_succ, LinearMap.id_apply]
    rw [cast_trans C]
theorem gysinSMap_comp_gysinIMap (k : ℤ) : C.gysinSMap k ∘ₗ C.gysinIMap k = 0 :=
  LinearMap.ext fun _ ↦ by
    simp only [LinearMap.comp_apply, gysinIMap_apply, gysinSMap_lof_zero, LinearMap.zero_apply]
private lemma gysinIMap_injective (k : ℤ) : Function.Injective (C.gysinIMap k) := fun _ _ hxy ↦ by
  have h0 := congrArg (fun v : C.borelPositivePiece k ↦ v 0) hxy
  simp only [gysinIMap_apply, DirectSum.lof_apply] at h0; exact cast_injective C _ h0
private lemma gysinSMap_surjective (k : ℤ) : Function.Surjective (C.gysinSMap k) := fun y ↦
  ⟨gysinSectionMap C k y, DFunLike.congr_fun (C.gysinSMap_comp_gysinSectionMap k) y⟩
private lemma gysinSMap_apply_component (k : ℤ) (y : C.borelPositivePiece k) (m : ℕ) :
    C.gysinSMap k y m = ((by push_cast; ring : k - 2 * ((m + 1 : ℕ) : ℤ) = (k - 2) - 2 * (m : ℤ))
      ▸ y (m + 1)) := by induction y using DirectSum.induction_on with
  | zero => simp [cast_zero]
  | of j x => rw [← DirectSum.lof_eq_of R]; cases j with
    | zero => rw [gysinSMap_lof_zero, DirectSum.zero_apply, DirectSum.lof_eq_of (R := R),
        DirectSum.of_eq_of_ne _ _ _ (Nat.succ_ne_zero m), cast_zero]
    | succ j' =>
      rw [gysinSMap_lof_succ, DirectSum.lof_eq_of (R := R), DirectSum.lof_eq_of (R := R)]
      by_cases hj : j' = m
      · subst hj; simp
      · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hj),
          DirectSum.of_eq_of_ne _ _ _ (by omega : m + 1 ≠ j' + 1), cast_zero]
  | add a b ha hb => simp [ha, hb, cast_add]
private lemma gysinIMap_gysinSMap_exact (k : ℤ) : Function.Exact (C.gysinIMap k) (C.gysinSMap k) :=
  fun y ↦ ⟨fun hy ↦ by
    have hkill : ∀ m : ℕ, y (m + 1) = 0 := fun m ↦ by
      have hcomp : C.gysinSMap k y m = 0 := by rw [hy]; rfl
      rw [C.gysinSMap_apply_component k y m] at hcomp
      exact cast_injective C _ (hcomp.trans (cast_zero C _).symm)
    refine ⟨(by simp : k - 2 * (0 : ℤ) = k) ▸ y 0,
      DirectSum.ext_component R fun j ↦ ?_⟩; cases j with
    | zero => simp only [gysinIMap_apply, DirectSum.apply_eq_component]; exact cast_symm_apply C _ _
    | succ m =>
      rw [← DirectSum.apply_eq_component, ← DirectSum.apply_eq_component, gysinIMap_apply,
        DirectSum.lof_eq_of (R := R), DirectSum.of_eq_of_ne _ _ _ (Nat.succ_ne_zero m)]
      exact (hkill m).symm,
  fun ⟨x, hx⟩ ↦ hx ▸ DFunLike.congr_fun (C.gysinSMap_comp_gysinIMap k) x⟩
/-- The Gysin short complex `0 ⟶ C_* -I→ C^{S¹}_* -S→ C^{S¹}_{*-2} ⟶ 0`. -/
abbrev gysinShortComplex : ShortComplex (ChainComplex (ModuleCat.{uM} R) ℤ) :=
  ShortComplex.mk C.gysinI C.gysinS (by
    refine HomologicalComplex.hom_ext _ _ fun k ↦ ModuleCat.hom_ext ?_
    exact C.gysinSMap_comp_gysinIMap k)
/-- The Gysin short complex `C_* -I→ C^{S¹}_* -S→ C^{S¹}_{*-2}` is short exact. -/
theorem gysinShortComplex_shortExact : C.gysinShortComplex.ShortExact :=
  (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mpr fun k ↦
    ModuleCat.shortComplex_shortExact _ (C.gysinIMap_gysinSMap_exact k) (C.gysinIMap_injective k)
      (C.gysinSMap_surjective k)
private lemma cast_hom_f {C D : ConnesMixedComplex.{uR, uM} R} (φ : C ⟶ D)
    {i j : ℤ} (h : i = j) (x : C.X i) : φ.f j (h ▸ x) = h ▸ φ.f i x := by subst h; rfl
/-- Morphism of Gysin short complexes induced by a mixed-complex morphism `φ : C ⟶ D`. -/
def gysinShortComplexMap {C D : ConnesMixedComplex.{uR, uM} R} (φ : C ⟶ D) :
    C.gysinShortComplex ⟶ D.gysinShortComplex where
  τ₁ := toChainComplexMap φ; τ₂ := borelPositiveS1ComplexMap φ; τ₃ := borelPositiveShiftComplexMap φ
  comm₁₂ := HomologicalComplex.hom_ext _ _ fun k ↦ by
    simp only [HomologicalComplex.comp_f, toChainComplexMap_f, gysinI_f,
      borelPositiveS1ComplexMap_f]; dsimp only [toChainComplex, borelPositiveS1Complex]
    rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp]; refine ModuleCat.hom_ext (LinearMap.ext
      fun x ↦ ?_); simp only [ModuleCat.hom_ofHom, LinearMap.comp_apply, gysinIMap_apply,
      borelPositivePieceMap_lof]
    exact congrArg (DirectSum.lof R ℕ _ 0) (cast_hom_f φ (by simp) x).symm
  comm₂₃ := HomologicalComplex.hom_ext _ _ fun k ↦ by
    simp only [HomologicalComplex.comp_f, borelPositiveS1ComplexMap_f, gysinS_f,
      borelPositiveShiftComplexMap_f]
    dsimp only [borelPositiveS1Complex, borelPositiveShiftComplex]
    rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp]
    refine ModuleCat.hom_ext (DirectSum.linearMap_ext R fun j ↦ LinearMap.ext fun y ↦ ?_)
    change D.gysinSMap k (borelPositivePieceMap φ k (DirectSum.lof R ℕ _ j y)) =
      borelPositivePieceMap φ (k - 2) (C.gysinSMap k (DirectSum.lof R ℕ _ j y)); cases j with
    | zero => rw [borelPositivePieceMap_lof, gysinSMap_lof_zero, gysinSMap_lof_zero, map_zero]
    | succ _ => simp only [borelPositivePieceMap_lof, gysinSMap_lof_succ]; rw [cast_hom_f]
@[simp] theorem gysinShortComplexMap_τ₁ {C D : ConnesMixedComplex.{uR, uM} R} (φ : C ⟶ D) :
    (gysinShortComplexMap φ).τ₁ = toChainComplexMap φ := by simp [gysinShortComplexMap]
@[simp] theorem gysinShortComplexMap_τ₂ {C D : ConnesMixedComplex.{uR, uM} R} (φ : C ⟶ D) :
    (gysinShortComplexMap φ).τ₂ = borelPositiveS1ComplexMap φ := by simp [gysinShortComplexMap]
@[simp] theorem gysinShortComplexMap_τ₃ {C D : ConnesMixedComplex.{uR, uM} R} (φ : C ⟶ D) :
    (gysinShortComplexMap φ).τ₃ = borelPositiveShiftComplexMap φ := by simp [gysinShortComplexMap]
/-- Induced Gysin map `I_* : H_k(C) ⟶ H_k^{S¹}(C)`. -/
noncomputable def gysinIMapH (k : ℤ) : C.homology k ⟶ C.borelPositiveS1Homology k :=
  HomologicalComplex.homologyMap C.gysinI k
/-- Induced Gysin periodicity shift `S_* : H_k^{S¹}(C) ⟶ H_{k - 2}^{S¹}(C)`. -/
noncomputable def gysinSMapH (k : ℤ) :
    C.borelPositiveS1Homology k ⟶ C.borelPositiveS1Homology (k - 2) :=
  HomologicalComplex.homologyMap C.gysinS k ≫ (C.borelPositiveShiftComplexHomologyIso k).hom
/-- Gysin connecting homomorphism `B_* : H_{k - 2}^{S¹}(C) ⟶ H_{k - 1}(C)`. -/
noncomputable def gysinB (k : ℤ) : C.borelPositiveS1Homology (k - 2) ⟶ C.homology (k - 1) :=
  (C.borelPositiveShiftComplexHomologyIso k).inv ≫ C.gysinShortComplex_shortExact.δ k (k - 1)
    (by simp)
@[simp] theorem gysinIMapH_comp_gysinSMapH (k : ℤ) : C.gysinIMapH k ≫ C.gysinSMapH k = 0 := by
  rw [gysinIMapH, gysinSMapH, ← Category.assoc, ← HomologicalComplex.homologyMap_comp,
    C.gysinShortComplex.zero, HomologicalComplex.homologyMap_zero, Limits.zero_comp]
@[simp] theorem gysinSMapH_comp_gysinB (k : ℤ) : C.gysinSMapH k ≫ C.gysinB k = 0 := by
  rw [gysinSMapH, gysinB, Category.assoc, Iso.hom_inv_id_assoc]
  exact C.gysinShortComplex_shortExact.comp_δ k (k - 1) (by simp)
@[simp] theorem gysinB_comp_gysinIMapH (k : ℤ) : C.gysinB k ≫ C.gysinIMapH (k - 1) = 0 := by
  rw [gysinB, gysinIMapH, Category.assoc, C.gysinShortComplex_shortExact.δ_comp k (k - 1) (by simp),
    Limits.comp_zero]
/-- Naturality of `gysinIMapH` under mixed-complex morphisms `φ : C ⟶ D`. -/
@[reassoc] theorem gysinI_naturality {C D : ConnesMixedComplex.{uR, uM} R} (φ : C ⟶ D) (k : ℤ) :
    HomologicalComplex.homologyMap (toChainComplexMap φ) k ≫ D.gysinIMapH k =
      C.gysinIMapH k ≫ HomologicalComplex.homologyMap (borelPositiveS1ComplexMap φ) k := by
  rw [gysinIMapH, gysinIMapH, ← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp]
  exact congrArg (fun x ↦ HomologicalComplex.homologyMap x k) (gysinShortComplexMap φ).comm₁₂
/-- Naturality of `gysinSMapH` under mixed-complex morphisms `φ : C ⟶ D`. -/
@[reassoc] theorem gysinS_naturality {C D : ConnesMixedComplex.{uR, uM} R} (φ : C ⟶ D) (k : ℤ) :
    HomologicalComplex.homologyMap (borelPositiveS1ComplexMap φ) k ≫ D.gysinSMapH k =
      C.gysinSMapH k ≫ HomologicalComplex.homologyMap (borelPositiveS1ComplexMap φ) (k - 2) := by
  have h23 := (gysinShortComplexMap φ).comm₂₃
  simp only [gysinShortComplexMap_τ₂, gysinShortComplexMap_τ₃] at h23
  rw [gysinSMapH, gysinSMapH, ← Category.assoc, ← HomologicalComplex.homologyMap_comp, h23,
    HomologicalComplex.homologyMap_comp_assoc, homologyMap_borelPositiveShiftComplexMap]; rfl
/-- Naturality of the Gysin connecting map `gysinB` under mixed-complex morphisms `φ : C ⟶ D`. -/
@[reassoc] theorem gysinB_naturality {C D : ConnesMixedComplex.{uR, uM} R} (φ : C ⟶ D) (k : ℤ) :
    HomologicalComplex.homologyMap (borelPositiveS1ComplexMap φ) (k - 2) ≫ D.gysinB k =
      C.gysinB k ≫ HomologicalComplex.homologyMap (toChainComplexMap φ) (k - 1) := by
  rw [gysinB, gysinB]
  have hinv : HomologicalComplex.homologyMap (borelPositiveS1ComplexMap φ) (k - 2) ≫
      (D.borelPositiveShiftComplexHomologyIso k).inv =
      (C.borelPositiveShiftComplexHomologyIso k).inv ≫
        HomologicalComplex.homologyMap (borelPositiveShiftComplexMap φ) k := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← homologyMap_borelPositiveShiftComplexMap,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hδ := HomologicalComplex.HomologySequence.δ_naturality (gysinShortComplexMap φ)
    C.gysinShortComplex_shortExact D.gysinShortComplex_shortExact k (k - 1) (by simp)
  simp only [gysinShortComplexMap_τ₁, gysinShortComplexMap_τ₃] at hδ
  rw [← Category.assoc, hinv, Category.assoc, ← hδ, Category.assoc]
private lemma gysin_exact_iso {A B C' A' B' C'' : ModuleCat.{uM} R}
    {f : A ⟶ B} {g : B ⟶ C'} {hfg : f ≫ g = 0} {f' : A' ⟶ B'} {g' : B' ⟶ C''} {hf'g' : f' ≫ g' = 0}
    (e₁ : A ≅ A') (e₂ : B ≅ B') (e₃ : C' ≅ C'') (h₁ : e₁.hom ≫ f' = f ≫ e₂.hom)
    (h₂ : e₂.hom ≫ g' = g ≫ e₃.hom) (hex : (ShortComplex.mk f g hfg).Exact) :
    (ShortComplex.mk f' g' hf'g').Exact := ShortComplex.exact_of_iso (ShortComplex.isoMk e₁ e₂ e₃
      h₁ h₂) hex

/-- **Gysin `I-S-B` Long Exact Sequence**: exactness at all three positions of the triangle
`H_k(C) -I→ H_k^{S¹}(C) -S→ H_{k-2}^{S¹}(C) -B→ H_{k-1}(C) -I→ H_{k-1}^{S¹}(C)`. -/
theorem borelPositiveS1Complex_gysinSBI_longExact (k : ℤ) :
    (ShortComplex.mk (C.gysinIMapH k) (C.gysinSMapH k) (C.gysinIMapH_comp_gysinSMapH k)).Exact ∧
    (ShortComplex.mk (C.gysinSMapH k) (C.gysinB k) (C.gysinSMapH_comp_gysinB k)).Exact ∧
    (ShortComplex.mk (C.gysinB k) (C.gysinIMapH (k - 1)) (C.gysinB_comp_gysinIMapH k)).Exact :=
  ⟨gysin_exact_iso (Iso.refl _) (Iso.refl _) (C.borelPositiveShiftComplexHomologyIso k)
      (by simp [gysinIMapH]) (by simp [gysinSMapH]) (C.gysinShortComplex_shortExact.homology_exact₂
        k),
   gysin_exact_iso (Iso.refl _) (C.borelPositiveShiftComplexHomologyIso k) (Iso.refl _)
      (by simp [gysinSMapH]) (by simp [gysinB])
      (C.gysinShortComplex_shortExact.homology_exact₃ k (k - 1) (by simp)),
   gysin_exact_iso (C.borelPositiveShiftComplexHomologyIso k) (Iso.refl _) (Iso.refl _)
      (by simp [gysinB]) (by simp [gysinIMapH])
      (C.gysinShortComplex_shortExact.homology_exact₁ k (k - 1) (by simp))⟩
private lemma d_eq_cast_d_cast {i₀ i₁ j₀ j₁ : ℤ} (hi : i₀ = i₁) (hj : j₀ = j₁)
    (x : C.X i₀) : C.d i₀ j₀ x = hj ▸ C.d i₁ j₁ (hi ▸ x) := by subst hi hj; rfl
private lemma B_eq_cast_B_cast {i₀ i₁ j₀ j₁ : ℤ} (hi : i₀ = i₁) (hj : j₀ = j₁)
    (x : C.X i₀) : C.B i₀ j₀ x = hj ▸ C.B i₁ j₁ (hi ▸ x) := by subst hi hj; rfl
private lemma cast_d_cast {i₀ i₁ i₂ j₁ j₂ : ℤ} (h₁ : i₀ = i₁) (h₂ : i₀ = i₂) (hj : j₁ = j₂)
    (x : C.X i₀) : C.d i₂ j₂ (h₂ ▸ x) = hj ▸ C.d i₁ j₁ (h₁ ▸ x) := by subst h₁ h₂ hj; rfl
private lemma cast_B_cast {i₀ i₁ i₂ j₁ j₂ : ℤ} (h₁ : i₀ = i₁) (h₂ : i₀ = i₂) (hj : j₁ = j₂)
    (x : C.X i₀) : C.B i₂ j₂ (h₂ ▸ x) = hj ▸ C.B i₁ j₁ (h₁ ▸ x) := by subst h₁ h₂ hj; rfl
/-- Applying `B` to the `u^0`-component of a positive Borel `(k - 2)`-cycle gives a `(k - 1)`-cycle
in the underlying complex. -/
theorem borelPositiveDiff_B_ev0_eq_zero {k : ℤ} {z : C.borelPositivePiece (k - 2)}
    (hz : C.borelPositiveDiff (k - 2) (k - 3) z = 0) :
    C.d (k - 1) (k - 2)
      (C.B (k - 2) (k - 1) (((by simp : k - 2 - 2 * (0 : ℤ) = k - 2) ▸ z 0))) = 0 := by
  let ev0 : C.borelPositivePiece (k - 2) →ₗ[R] C.X (k - 2) :=
    castHom C (by simp) ∘ₗ DirectSum.component R ℕ _ 0
  let ev1 : C.borelPositivePiece (k - 2) →ₗ[R] C.X (k - 4) :=
    castHom C (by push_cast; ring) ∘ₗ DirectSum.component R ℕ _ 1
  have h0' := DFunLike.congr_fun (DirectSum.linearMap_ext R (ψ := DirectSum.component R ℕ
      (fun n ↦ C.X ((k - 3) - 2 * (n : ℤ))) 0 ∘ₗ C.borelPositiveDiff (k - 2) (k - 3))
      (ψ' := castHom C (by push_cast; ring) ∘ₗ C.d (k - 2) (k - 3) ∘ₗ ev0 +
        castHom C (by push_cast; ring) ∘ₗ C.B (k - 4) (k - 3) ∘ₗ ev1) fun j ↦
    LinearMap.ext fun x ↦ by
      rcases j with _ | _ | j'' <;> simp only [LinearMap.comp_apply, LinearMap.add_apply, ev0,
        ev1, castHom, LinearMap.coe_mk, AddHom.coe_mk, borelPositiveDiff_lof_zero,
        borelPositiveDiff_lof_succ, map_add, DirectSum.component.of] <;> split_ifs <;>
        first | omega | contradiction | simp only [cast_zero, map_zero, add_zero, zero_add]
      · exact d_eq_cast_d_cast C (by simp) (by push_cast; ring) x
      · exact B_eq_cast_B_cast C (by push_cast; ring) (by push_cast; ring) x) z
  rw [LinearMap.comp_apply, hz, map_zero] at h0'; simp only [LinearMap.add_apply,
    LinearMap.comp_apply, ev0, ev1, castHom, LinearMap.coe_mk, AddHom.coe_mk] at h0'
  rw [← cast_add C] at h0'
  have hd0 : C.d (k - 2) (k - 3) ((by simp : k - 2 - 2 * (0 : ℤ) = k - 2) ▸ z 0) =
      -C.B (k - 4) (k - 3) ((by push_cast; ring : k - 2 - 2 * (1 : ℤ) = k - 4) ▸ z 1) :=
    eq_neg_of_add_eq_zero_left (cast_injective C _ (h0'.symm.trans (cast_zero C _).symm))
  have hanti := C.d_B_add_B_d_apply (k - 2) ((by simp : k - 2 - 2 * (0 : ℤ) = k - 2) ▸ z 0)
  rw [show (k - 2) + 1 = k - 1 by ring, show (k - 2) - 1 = k - 3 by ring] at hanti
  rw [eq_neg_of_add_eq_zero_left hanti, hd0, map_neg, neg_neg, C.B_B_apply]
/-- Explicit characterization of the Gysin connecting map `gysinB` on cycles as `[B ∘ ev_0]`. -/
theorem gysinB_apply_cycle (k : ℤ) (z : C.borelPositivePiece (k - 2))
    (hz : C.borelPositiveDiff (k - 2) (k - 3) z = 0) :
    C.gysinB k (C.borelPositiveS1Complex.homologyπ (k - 2)
      (C.borelPositiveS1Complex.moduleCatCyclesMk z (k - 3) (by simp; ring) hz)) =
    C.toChainComplex.homologyπ (k - 1) (C.toChainComplex.moduleCatCyclesMk
      (C.B (k - 2) (k - 1) ((by simp : k - 2 - 2 * (0 : ℤ) = k - 2) ▸ z 0)) (k - 2)
      (by simp; ring) (borelPositiveDiff_B_ev0_eq_zero C hz)) := by
  let z0 := C.B (k - 2) (k - 1) ((by simp : k - 2 - 2 * (0 : ℤ) = k - 2) ▸ z 0)
  have hz_shift : C.borelPositiveShiftComplex.d k (k - 1) z = 0 := by
    change C.borelPositiveDiff (k - 2) ((k - 1) - 2) z = 0
    rw [show (k - 1 : ℤ) - 2 = k - 3 by ring]; exact hz
  let cShift := C.borelPositiveShiftComplex.moduleCatCyclesMk z (k - 1) (by simp) hz_shift
  let cB := C.toChainComplex.moduleCatCyclesMk z0 (k - 2) (by simp; ring)
    (borelPositiveDiff_B_ev0_eq_zero C hz)
  let cS1 := C.borelPositiveS1Complex.moduleCatCyclesMk z (k - 3) (by simp; ring) hz
  have hcShift : C.borelPositiveShiftComplex.iCycles k cShift = z :=
    HomologicalComplex.iCycles_moduleCatCyclesMk C.borelPositiveShiftComplex k z (k - 1) _ hz_shift
  have hcB : C.toChainComplex.iCycles (k - 1) cB = z0 :=
    HomologicalComplex.iCycles_moduleCatCyclesMk C.toChainComplex (k - 1) _ (k - 2) _ _
  have hisoHom : (C.borelPositiveShiftComplexHomologyIso k).hom
      (C.borelPositiveShiftComplex.homologyπ k cShift) =
      C.borelPositiveS1Complex.homologyπ (k - 2) cS1 := by
    dsimp only [borelPositiveShiftComplexHomologyIso, Iso.trans_hom, Iso.symm_hom]
    rw [← ModuleCat.comp_apply, ← Category.assoc, ← Category.assoc,
      HomologicalComplex.π_homologyIsoSc'_hom, Category.assoc, Category.assoc,
      ShortComplex.homologyMapIso_hom, ShortComplex.homologyπ_naturality_assoc,
      HomologicalComplex.π_homologyIsoSc'_inv, ModuleCat.comp_apply, ModuleCat.comp_apply,
      ModuleCat.comp_apply]; congr 1; apply C.borelPositiveS1Complex.moduleCat_iCycles_injective
    rw [← ModuleCat.comp_apply, HomologicalComplex.cyclesIsoSc'_inv_iCycles, ← ModuleCat.comp_apply,
      ShortComplex.cyclesMap_i, ← ModuleCat.comp_apply,
      HomologicalComplex.cyclesIsoSc'_hom_iCycles_assoc, ModuleCat.comp_apply]
    exact hcShift.trans (HomologicalComplex.iCycles_moduleCatCyclesMk C.borelPositiveS1Complex
      (k - 2) z (k - 3) _ hz).symm
  rw [gysinB, ModuleCat.comp_apply, show (C.borelPositiveShiftComplexHomologyIso k).inv
      (C.borelPositiveS1Complex.homologyπ (k - 2) cS1) = C.borelPositiveShiftComplex.homologyπ k
      cShift by rw [← hisoHom, ← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]]
  refine C.gysinShortComplex_shortExact.moduleCat_δ_homologyπ k (k - 1) (by simp) cShift
    (gysinSectionMap C k z) (hcShift ▸ DFunLike.congr_fun
      (C.gysinSMap_comp_gysinSectionMap k) z) cB ?_
  rw [hcB]; change C.gysinIMap (k - 1) z0 = C.borelPositiveDiff k (k - 1) (gysinSectionMap C k z)
  have hkill : C.borelPositiveDiff k (k - 1) ∘ₗ gysinSectionMap C k = C.gysinIMap (k - 1) ∘ₗ
      C.B (k - 2) (k - 1) ∘ₗ castHom C (by simp) ∘ₗ DirectSum.component R ℕ _ 0 +
      gysinSectionMap C (k - 1) ∘ₗ C.borelPositiveDiff (k - 2) ((k - 1) - 2) :=
    DirectSum.linearMap_ext R fun j ↦ LinearMap.ext fun x ↦ by cases j with
      | zero => simp only [LinearMap.comp_apply, LinearMap.add_apply, gysinSectionMap_lof,
          borelPositiveDiff_lof_succ, borelPositiveDiff_lof_zero, gysinIMap_apply, castHom,
          LinearMap.coe_mk, AddHom.coe_mk, ← DirectSum.apply_eq_component, DirectSum.lof_apply]
                rw [add_comm]; exact congrArg₂ (· + ·) (congrArg (DirectSum.lof R ℕ _ 0)
                  (cast_B_cast C (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
                    x)) (congrArg (DirectSum.lof R ℕ _ 1) (cast_d_cast C (by simp)
                  (by push_cast; ring) (by push_cast; ring) x))
      | succ j' =>
        simp only [LinearMap.comp_apply, LinearMap.add_apply, gysinSectionMap_lof,
          borelPositiveDiff_lof_succ, map_add, castHom, LinearMap.coe_mk, AddHom.coe_mk,
          ← DirectSum.apply_eq_component]
        rw [show (DirectSum.lof R ℕ (fun i ↦ C.X (k - 2 - 2 * (i : ℤ))) (j' + 1) x) 0 = 0 by
            rw [DirectSum.lof_eq_of (R := R), DirectSum.of_eq_of_ne _ _ _ (Nat.zero_ne_add_one j')],
          cast_zero C, map_zero, map_zero, zero_add]
        exact congrArg₂ (· + ·) (congrArg (DirectSum.lof R ℕ _ (j' + 2)) (cast_d C _ _ x).symm)
          (congrArg (DirectSum.lof R ℕ _ (j' + 1)) (cast_B C _ _ x).symm)
  have hkz := DFunLike.congr_fun hkill z; simp only [LinearMap.comp_apply, LinearMap.add_apply,
    castHom, LinearMap.coe_mk, AddHom.coe_mk] at hkz; rw [← DirectSum.apply_eq_component] at hkz
  rw [hkz, show C.borelPositiveDiff (k - 2) ((k - 1) - 2) z = 0 by
    rw [show (k - 1 : ℤ) - 2 = k - 3 by ring]; exact hz, map_zero, add_zero]
private lemma subsingleton_borelPositivePiece_of_boundedBelow {N k : ℤ}
    (hbb : ∀ m : ℤ, m < N → Subsingleton (C.X m)) (hk : k < N) :
    Subsingleton (C.borelPositivePiece k) := ⟨fun _ _ ↦ DirectSum.ext_component R fun _ ↦
  @Subsingleton.elim _ (hbb _ (by omega)) _ _⟩
private lemma isZero_of_subsingleton_moduleCat {M : ModuleCat.{uM} R} [Subsingleton M] :
    Limits.IsZero M := by rw [Limits.IsZero.iff_id_eq_zero]; ext x; exact Subsingleton.elim _ _
private lemma isIso_homologyMap_borelPositiveS1_of_lt {C D : ConnesMixedComplex.{uR, uM} R}
    (φ : C ⟶ D) {N k : ℤ} (hbb : ∀ m : ℤ, m < N → Subsingleton (C.X m) ∧ Subsingleton (D.X m))
    (hk : k < N) : IsIso (HomologicalComplex.homologyMap (borelPositiveS1ComplexMap φ) k) :=
  have : Subsingleton (C.borelPositiveS1Complex.X k) :=
    C.subsingleton_borelPositivePiece_of_boundedBelow (fun m hm ↦ (hbb m hm).1) hk
  have : Subsingleton (D.borelPositiveS1Complex.X k) :=
    D.subsingleton_borelPositivePiece_of_boundedBelow (fun m hm ↦ (hbb m hm).2) hk
  ⟨⟨0, (HomologicalComplex.ExactAt.of_isZero (isZero_of_subsingleton_moduleCat (R := R)
      (M := C.borelPositiveS1Complex.X k))).isZero_homology.eq_of_src _ _,
    (HomologicalComplex.ExactAt.of_isZero (isZero_of_subsingleton_moduleCat (R := R)
      (M := D.borelPositiveS1Complex.X k))).isZero_homology.eq_of_src _ _⟩⟩
/-- Quasi-isomorphism invariance up to a cutoff for bounded-below mixed complexes. -/
theorem isIso_homologyMap_borelPositiveS1Complex_le_of_boundedBelow
    {C D : ConnesMixedComplex.{uR, uM} R} (φ : C ⟶ D) {N cutoff : ℤ}
    (hbb : ∀ m : ℤ, m < N → Subsingleton (C.X m) ∧ Subsingleton (D.X m))
    (hq : ∀ m : ℤ, m ≤ cutoff → IsIso (HomologicalComplex.homologyMap (toChainComplexMap φ) m))
    {k : ℤ} (hk : k ≤ cutoff) :
    IsIso (HomologicalComplex.homologyMap (borelPositiveS1ComplexMap φ) k) := by
  have hrec : ∀ n : ℕ, (N + (n : ℤ)) ≤ cutoff →
      IsIso (HomologicalComplex.homologyMap (borelPositiveS1ComplexMap φ) (N + n)) := fun n ↦ by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hle
      have hisoShift (j : ℤ) (_ : j < N + n + 2) :
          IsIso (HomologicalComplex.homologyMap (borelPositiveShiftComplexMap φ) j) := by
        have : IsIso (HomologicalComplex.homologyMap (borelPositiveS1ComplexMap φ) (j - 2)) := by
          by_cases hmN : j - 2 < N
          · exact isIso_homologyMap_borelPositiveS1_of_lt φ hbb hmN
          · rw [show j - 2 = N + ((j - 2 - N).toNat : ℤ) by omega]
            exact ih _ (by omega) (by omega)
        rw [show HomologicalComplex.homologyMap (borelPositiveShiftComplexMap φ) j =
            (C.borelPositiveShiftComplexHomologyIso j).hom ≫ HomologicalComplex.homologyMap
              (borelPositiveS1ComplexMap φ) (j - 2) ≫
              (D.borelPositiveShiftComplexHomologyIso j).inv by
          rw [← Category.assoc, ← homologyMap_borelPositiveShiftComplexMap, Category.assoc,
            Iso.hom_inv_id, Category.comp_id]]; infer_instance
      refine HomologicalComplex.HomologySequence.isIso_homologyMap_τ₂ (gysinShortComplexMap φ)
        C.gysinShortComplex_shortExact D.gysinShortComplex_shortExact (N + n)
        (fun i hi ↦ by
          simp only [ComplexShape.down_Rel] at hi
          have := hisoShift i (by omega); rw [gysinShortComplexMap_τ₃]; infer_instance)
        (hq (N + n) hle) (hisoShift (N + n) (by omega))
        (fun m hm ↦ by simp only [ComplexShape.down_Rel] at hm
                       have := hq m (by omega); rw [gysinShortComplexMap_τ₁]; infer_instance)
  by_cases hkN : k < N
  · exact isIso_homologyMap_borelPositiveS1_of_lt φ hbb hkN
  · rw [show k = N + ((k - N).toNat : ℤ) by omega]; exact hrec (k - N).toNat (by omega)

/-- **Quasi-isomorphism invariance for bounded-below mixed complexes**: if `φ : C ⟶ D` induces a
quasi-isomorphism on underlying complexes and both `C` and `D` vanish below some degree `N`, then
`borelPositiveS1ComplexMap φ : C^{S¹}_* ⟶ D^{S¹}_*` is a quasi-isomorphism. -/
theorem quasiIso_borelPositiveS1Complex_of_boundedBelow
    {C D : ConnesMixedComplex.{uR, uM} R} (φ : C ⟶ D)
    (hbb : ∃ N : ℤ, ∀ m : ℤ, m < N → Subsingleton (C.X m) ∧ Subsingleton (D.X m))
    (hq : QuasiIso (toChainComplexMap φ)) : QuasiIso (borelPositiveS1ComplexMap φ) := by
  obtain ⟨N, hN⟩ := hbb; rw [quasiIso_iff]; intro k; rw [quasiIsoAt_iff_isIso_homologyMap]
  exact isIso_homologyMap_borelPositiveS1Complex_le_of_boundedBelow φ hN
    (fun m _ ↦ (quasiIsoAt_iff_isIso_homologyMap (toChainComplexMap φ) m).1 inferInstance) le_rfl

end BorelPositive

end ConnesMixedComplex

/-! ### 3. `S¹`-Equivariant Homological Perturbation Lemma -/

section EquivariantHPL

variable {R : Type uR} [CommRing R]

/-- Any linear contraction `c : TauCeti.LinearContraction dM dN` induces an `R`-linear
isomorphism on square-zero homology `dM.homology hdM ≃ₗ[R] dN.homology _`. -/
noncomputable def linearContractionHomologyEquiv {M : Type uM} {N : Type uN}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {dM : Module.End R M} {dN : Module.End R N}
    (c : TauCeti.LinearContraction dM dN) (hdM : dM ∘ₗ dM = 0) :
    dM.homology hdM ≃ₗ[R] dN.homology (c.dN_comp_dN_eq_zero hdM) :=
  { toFun := LinearMap.homologyMap c.proj hdM (c.dN_comp_dN_eq_zero hdM) c.proj_comp_dM,
    invFun := LinearMap.homologyMap c.incl (c.dN_comp_dN_eq_zero hdM) hdM c.dM_comp_incl.symm,
    left_inv := fun _ ↦ (by rw [LinearMap.homologyMap_homologyMap,
      LinearMap.homologyMap_eq_of_sub_eq (c.incl ∘ₗ c.proj) LinearMap.id (-c.homotopy) hdM hdM _
        (by simp) (by rw [c.incl_comp_proj]; ext x; simp [add_comm]),
      LinearMap.homologyMap_id, LinearMap.id_apply]),
    right_inv := fun _ ↦ (by rw [LinearMap.homologyMap_homologyMap,
      LinearMap.homologyMap_eq_of_sub_eq (c.proj ∘ₗ c.incl) LinearMap.id 0 _ _ _ (by simp)
        (by rw [c.proj_comp_incl]; simp), LinearMap.homologyMap_id, LinearMap.id_apply]),
    map_add' := map_add _, map_smul' := map_smul _ }
/-- Positive Borel `S¹`-equivariant module `M ⊗ R[u, u⁻¹] / u R[u] = ⨁_{j : ℕ} M`. -/
abbrev borelTotalSpace (M : Type uM) [AddCommGroup M] : Type uM := DirectSum ℕ (fun _ : ℕ ↦ M)
/-- Slotwise extension `f^{S¹} : borelTotalSpace M →ₗ[R] borelTotalSpace N` of `f : M →ₗ[R] N`. -/
@[expose] def borelTotalMap {M : Type uM} {N : Type uN} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) : borelTotalSpace M →ₗ[R] borelTotalSpace N :=
  DirectSum.lmap fun _ ↦ f
@[simp] theorem borelTotalMap_lof {M : Type uM} {N : Type uN} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (j : ℕ) (x : M) : borelTotalMap f
    (DirectSum.lof R ℕ (fun _ ↦ M) j x) = DirectSum.lof R ℕ (fun _ ↦ N) j (f x) := by
  simp [borelTotalMap]
@[simp] theorem borelTotalMap_comp {M : Type uM} {N : Type uN} {P : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    borelTotalMap (R := R) (g ∘ₗ f) = borelTotalMap g ∘ₗ borelTotalMap f := DirectSum.lmap_comp _ _
@[simp] theorem borelTotalMap_id {M : Type uM} [AddCommGroup M] [Module R M] :
    borelTotalMap (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by simp [borelTotalMap]
@[simp] theorem borelTotalMap_zero {M : Type uM} {N : Type uN} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] : borelTotalMap (0 : M →ₗ[R] N) = 0 :=
  DirectSum.linearMap_ext R fun _ ↦ LinearMap.ext fun _ ↦ by simp
/-- The `u`-shift operator `u B` on `borelTotalSpace M`, sending `x ⊗ u^{-(j + 1)}` to
`B x ⊗ u^{-j}` and annihilating `u^0`. -/
@[expose] def borelTotalU {M : Type uM} [AddCommGroup M] [Module R M] (B : Module.End R M) :
    Module.End R (borelTotalSpace M) :=
  DirectSum.toModule R ℕ (borelTotalSpace M) fun j ↦ match j with
    | 0 => 0
    | j' + 1 => DirectSum.lof R ℕ (fun _ ↦ M) j' ∘ₗ B
@[simp] theorem borelTotalU_lof_zero {M : Type uM} [AddCommGroup M] [Module R M]
    (B : Module.End R M) (x : M) :
    borelTotalU B (DirectSum.lof R ℕ (fun _ ↦ M) 0 x) = 0 := by simp [borelTotalU]
@[simp] theorem borelTotalU_lof_succ {M : Type uM} [AddCommGroup M] [Module R M]
    (B : Module.End R M) (j : ℕ) (x : M) : borelTotalU B
    (DirectSum.lof R ℕ (fun _ ↦ M) (j + 1) x) = DirectSum.lof R ℕ (fun _ ↦ M) j (B x) := by
  simp [borelTotalU]
/-- On a mixed pair `(dM, B)`, the Borel differential `dM^{S¹} + u B` squares to zero. -/
theorem borelTotalDiff_sq_zero_of_isMixedPair {M : Type uM} [AddCommGroup M] [Module R M]
    {dM B : Module.End R M} (hM : LinearMap.IsMixedPair dM B) :
    (borelTotalMap dM + borelTotalU B) ∘ₗ (borelTotalMap dM + borelTotalU B) = 0 :=
  DirectSum.linearMap_ext R fun j ↦ LinearMap.ext fun x ↦ by
    have hd : dM (dM x) = 0 := by
      have h0 := DFunLike.congr_fun hM.1 x; rwa [mul_apply_eq_comp, LinearMap.zero_apply] at h0
    cases j with
    | zero => simp [hd]
    | succ j' =>
      simp only [LinearMap.comp_apply, LinearMap.add_apply, borelTotalMap_lof,
        borelTotalU_lof_succ, map_add, LinearMap.zero_apply]
      have hanti : dM (B x) + B (dM x) = 0 := by
        simpa [mul_apply_eq_comp] using DFunLike.congr_fun hM.2.2 x
      have hB : borelTotalU B (DirectSum.lof R ℕ (fun _ ↦ M) j' (B x)) = 0 := by cases j' with
        | zero => exact borelTotalU_lof_zero B (B x)
        | succ _ => rw [borelTotalU_lof_succ, ← mul_apply_eq_comp, hM.2.1]; simp
      rw [hd, map_zero, hB, add_zero, zero_add, add_comm, ← map_add, hanti, map_zero]
/-- Slotwise extension of a `TauCeti.LinearSpecialContraction dM dN` to `borelTotalSpace`. -/
@[expose] def borelTotalSpecialContraction {M : Type uM} {N : Type uN}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {dM : Module.End R M} {dN : Module.End R N} (c : TauCeti.LinearSpecialContraction dM dN) :
    TauCeti.LinearSpecialContraction (borelTotalMap (R := R) dM) (borelTotalMap (R := R) dN) where
  incl := borelTotalMap c.incl; proj := borelTotalMap c.proj; homotopy := borelTotalMap c.homotopy
  dM_comp_incl := by rw [← borelTotalMap_comp, c.dM_comp_incl, borelTotalMap_comp]
  proj_comp_dM := by rw [← borelTotalMap_comp, c.proj_comp_dM, borelTotalMap_comp]
  proj_comp_incl := by rw [← borelTotalMap_comp, c.proj_comp_incl, borelTotalMap_id]
  dM_comp_homotopy_add_homotopy_comp_dM := DirectSum.linearMap_ext R fun _ ↦
    LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.id_apply, borelTotalMap_lof, ← map_add, ← map_sub]
      congr 1; simpa [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply] using
        DFunLike.congr_fun c.dM_comp_homotopy_add_homotopy_comp_dM x
  homotopy_comp_incl := by rw [← borelTotalMap_comp, c.homotopy_comp_incl, borelTotalMap_zero]
  proj_comp_homotopy := by rw [← borelTotalMap_comp, c.proj_comp_homotopy, borelTotalMap_zero]
  homotopy_comp_homotopy := by rw [← borelTotalMap_comp, c.homotopy_comp_homotopy,
    borelTotalMap_zero]
private lemma pow_mul_borelTotalU_lof {M : Type uM} [AddCommGroup M] [Module R M]
    (B h : Module.End R M) (m j : ℕ) (x : M) :
    ((borelTotalU B * borelTotalMap h) ^ m) (borelTotalU B (DirectSum.lof R ℕ (fun _ ↦ M) j x)) =
      if j < m + 1 then 0 else DirectSum.lof R ℕ (fun _ ↦ M) (j - (m + 1))
        (((B * h) ^ m * B) x) := by induction m generalizing j with
  | zero => cases j <;> simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]; split_ifs with h1 h2 h3
    · rw [map_zero]
    · omega
    · rw [show j - (m + 1) = 0 by omega, mul_apply_eq_comp, borelTotalMap_lof, borelTotalU_lof_zero]
    · rw [show j - (m + 1) = (j - (m + 2)) + 1 by omega, mul_apply_eq_comp, borelTotalMap_lof,
        borelTotalU_lof_succ]
      change DirectSum.lof R ℕ (fun _ ↦ M) (j - (m + 2)) (((B * h) * ((B * h) ^ m * B)) x) = _
      rw [← mul_assoc, ← pow_succ']
/-- Unconditional local nilpotence of `u B * h^{S¹}` on `borelTotalSpace M`:
`IsUnit (1 + borelTotalU B * borelTotalMap h)`. -/
theorem borelTotal_isUnit_one_add {M : Type uM} [AddCommGroup M] [Module R M]
    (B h : Module.End R M) : IsUnit (1 + borelTotalU (R := R) B * borelTotalMap h) := by
  refine Module.End.isUnit_one_add_of_forall_exists_pow_apply_eq_zero _ fun z ↦ ?_
  induction z using DirectSum.induction_on with
  | zero => exact ⟨1, map_zero _⟩
  | of j _ => exact ⟨j + 1, by rw [← DirectSum.lof_eq_of R, pow_succ, mul_apply_eq_comp,
      mul_apply_eq_comp, borelTotalMap_lof, pow_mul_borelTotalU_lof, ite_eq_left_iff.mpr fun h ↦
      absurd (Nat.lt_succ_self j) h]⟩
  | add a b ha hb => obtain ⟨m, hm⟩ := ha; obtain ⟨n, hn⟩ := hb; exact ⟨m + n, by
      rw [map_add, show ((borelTotalU B * borelTotalMap h) ^ (m + n)) a = 0 by
          rw [add_comm m n, pow_add, mul_apply_eq_comp, hm, map_zero],
        show ((borelTotalU B * borelTotalMap h) ^ (m + n)) b = 0 by
          rw [pow_add, mul_apply_eq_comp, hn, map_zero], add_zero]⟩
private lemma neg_pow_apply_end {M : Type uM} [AddCommGroup M] [Module R M]
    (f : Module.End R M) (m : ℕ) (x : M) : ((-f) ^ m) x = (-1 : R) ^ m • (f ^ m) x := by
  induction m with
  | zero => simp
  | succ _ ih => conv_rhs => rw [pow_succ' f, mul_apply_eq_comp]
                 rw [pow_succ', mul_apply_eq_comp, LinearMap.neg_apply, ih, map_smul, ← neg_smul,
                   pow_succ', neg_one_mul]
private lemma pow_mul_eq_mul_pow {α : Type*} [Monoid α] (a b : α) (m : ℕ) :
    (a * b) ^ m * a = a * (b * a) ^ m := by induction m with
  | zero => simp
  | succ m ih => rw [show (a * b) ^ (m + 1) * a = ((a * b) ^ m * a) * (b * a) by
      simp only [pow_succ, mul_assoc], ih, mul_assoc, ← pow_succ]
/-- The `S¹`-equivariant perturbed differential on `borelTotalSpace N` induced by `u B`. -/
@[expose] noncomputable def borelPerturbedDifferential {M : Type uM} {N : Type uN}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {dM : Module.End R M}
    {dN : Module.End R N} (c : TauCeti.LinearSpecialContraction dM dN) (B : Module.End R M) :
    Module.End R (borelTotalSpace N) :=
  (borelTotalSpecialContraction c).perturbedDifferential (borelTotalU B)
/-- Explicit series expansion of `borelPerturbedDifferential c B` on `y ⊗ u^{-j}`:
`dN y ⊗ u^{-j} + ∑_{m < j} (-1)^m (proj ∘ B ∘ (homotopy ∘ B)^m ∘ incl)(y) ⊗ u^{-(j - m - 1)}`. -/
theorem borelPerturbedDifferential_lof {M : Type uM} {N : Type uN}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {dM : Module.End R M}
    {dN : Module.End R N} (c : TauCeti.LinearSpecialContraction dM dN) (B : Module.End R M)
    (j : ℕ) (y : N) :
    borelPerturbedDifferential c B (DirectSum.lof R ℕ (fun _ ↦ N) j y) =
      DirectSum.lof R ℕ (fun _ ↦ N) j (dN y) + ∑ m ∈ Finset.range j, (-1 : R) ^ m • DirectSum.lof
        R ℕ (fun _ ↦ N) (j - (m + 1)) ((c.proj ∘ₗ B ∘ₗ ((c.homotopy ∘ₗ B) ^ m) ∘ₗ c.incl) y) := by
  rw [borelPerturbedDifferential, TauCeti.LinearSpecialContraction.perturbedDifferential_def,
    LinearMap.add_apply, borelTotalMap_lof, LinearMap.comp_apply, LinearMap.comp_apply]; congr 1
  have hpow : ((borelTotalU B * (borelTotalSpecialContraction c).homotopy) ^ j)
      (borelTotalU B (DirectSum.lof R ℕ (fun _ ↦ M) j (c.incl y))) = 0 := by
    change ((borelTotalU B * borelTotalMap c.homotopy) ^ j) _ = 0
    rw [pow_mul_borelTotalU_lof, ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_self j) h]
  change (borelTotalMap c.proj) (((borelTotalSpecialContraction c).perturbationSeries
    (borelTotalU B)) (borelTotalMap c.incl (DirectSum.lof R ℕ (fun _ ↦ N) j y))) = _
  rw [borelTotalMap_lof,
    TauCeti.LinearSpecialContraction.perturbationSeries_apply_eq_sum_of_pow_apply_eq_zero
      (c := borelTotalSpecialContraction c) (δ := borelTotalU B)
      (hU := borelTotal_isUnit_one_add B c.homotopy) (k := j) hpow, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_; have := Finset.mem_range.mp hm
  change (borelTotalMap c.proj) (((-(borelTotalU B * borelTotalMap c.homotopy)) ^ m)
    (borelTotalU B (DirectSum.lof R ℕ (fun _ ↦ M) j (c.incl y)))) = _
  rw [neg_pow_apply_end, map_smul, pow_mul_borelTotalU_lof, ite_eq_right_iff.mpr (by omega),
    borelTotalMap_lof]; congr 2; simp only [LinearMap.comp_apply]
  rw [← mul_apply_eq_comp B ((c.homotopy ∘ₗ B) ^ m), ← Module.End.mul_eq_comp c.homotopy B,
    ← pow_mul_eq_mul_pow]

/-- **`S¹`-Equivariant Homological Perturbation Lemma**: for any mixed pair `(dM, B)` on `M`
with special contraction `c` onto `(N, dN)`: (a) `TauCeti.LinearSpecialContraction.perturb` yields a
special contraction from `(dM^{S¹} + u B)` onto `borelPerturbedDifferential c B`; (b) their
positive Borel homologies are `R`-linearly isomorphic; (c) if `B ∘ₗ c.homotopy ∘ₗ B = 0`, then
`B' := c.proj ∘ₗ B ∘ₗ c.incl` forms a mixed pair with `dN` and
`borelPerturbedDifferential c B = borelTotalMap dN + borelTotalU B'`. -/
theorem mixedComplex_homologicalPerturbation_transfer {M : Type uM} {N : Type uN}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {dM B : Module.End R M} {dN : Module.End R N}
    (c : TauCeti.LinearSpecialContraction dM dN) (hM : LinearMap.IsMixedPair dM B) :
    let dMS1 := borelTotalMap (R := R) dM + borelTotalU B
    let dNS1 := borelPerturbedDifferential c B
    let hsqM : dMS1 ∘ₗ dMS1 = 0 := borelTotalDiff_sq_zero_of_isMixedPair hM
    let hδ : dMS1 ∘ₗ dMS1 = borelTotalMap dM ∘ₗ borelTotalMap dM := by
      rw [hsqM, ← borelTotalMap_comp, show dM ∘ₗ dM = 0 from hM.1, borelTotalMap_zero]
    let cPert := (borelTotalSpecialContraction c).perturb (borelTotalU B) hδ
      (borelTotal_isUnit_one_add B c.homotopy)
    (Nonempty (TauCeti.LinearSpecialContraction dMS1 dNS1) ∧
      (∀ (j : ℕ) (y : N), dNS1 (DirectSum.lof R ℕ (fun _ ↦ N) j y) =
        DirectSum.lof R ℕ (fun _ ↦ N) j (dN y) + ∑ m ∈ Finset.range j, (-1 : R) ^ m •
          DirectSum.lof R ℕ (fun _ ↦ N) (j - (m + 1))
            ((c.proj ∘ₗ B ∘ₗ ((c.homotopy ∘ₗ B) ^ m) ∘ₗ c.incl) y))) ∧
      Nonempty (dMS1.homology hsqM ≃ₗ[R]
        dNS1.homology (cPert.toLinearContraction.dN_comp_dN_eq_zero hsqM)) ∧
      (B ∘ₗ c.homotopy ∘ₗ B = 0 → let B' := c.proj ∘ₗ B ∘ₗ c.incl
        LinearMap.IsMixedPair dN B' ∧ dNS1 = borelTotalMap dN + borelTotalU B') := by
  intro dMS1 dNS1 hsqM hδ cPert
  refine ⟨⟨⟨cPert⟩, fun j y ↦ borelPerturbedDifferential_lof c B j y⟩,
    ⟨linearContractionHomologyEquiv cPert.toLinearContraction hsqM⟩, fun hBh ↦ ?_⟩
  have hBh' (x : M) : B (c.homotopy (B x)) = 0 := DFunLike.congr_fun hBh x
  have hanti (x : M) : dM (B x) + B (dM x) = 0 := by
    simpa [mul_apply_eq_comp] using DFunLike.congr_fun hM.2.2 x
  refine ⟨⟨c.dN_comp_dN_eq_zero hM.1, ?_, ?_⟩, DirectSum.linearMap_ext R fun j ↦ LinearMap.ext
    fun y ↦ ?_⟩
  · ext y; simp only [mul_apply_eq_comp, LinearMap.comp_apply, LinearMap.zero_apply,
      c.incl_proj_apply, map_sub]
    rw [show B (B (c.incl y)) = 0 by rw [← mul_apply_eq_comp, hM.2.1]; simp,
      show B (dM (c.homotopy (B (c.incl y)))) = 0 by rw [eq_neg_of_add_eq_zero_right (hanti _),
        hBh', map_zero, neg_zero], show B (c.homotopy (dM (B (c.incl y)))) = 0 by
        rw [eq_neg_of_add_eq_zero_left (hanti _), map_neg, map_neg, hBh', neg_zero],
      map_zero, sub_self, sub_zero]
  · ext y; simp only [LinearMap.add_apply, LinearMap.zero_apply, mul_apply_eq_comp,
      LinearMap.comp_apply, ← c.proj_dM_apply, ← c.dM_incl_apply, ← map_add, hanti, map_zero]
  · dsimp only [dNS1]; simp only [LinearMap.comp_apply, LinearMap.add_apply]
    rw [borelPerturbedDifferential_lof, borelTotalMap_lof]; cases j with
    | zero => simp
    | succ _ => rw [borelTotalU_lof_succ, Finset.sum_range_succ', Finset.sum_eq_zero (fun m _ ↦ by
        simp only [LinearMap.comp_apply, pow_succ', Module.End.mul_eq_comp, hBh', map_zero,
          smul_zero]), zero_add]; simp [LinearMap.comp_apply, pow_zero]

end EquivariantHPL

/-! ### 4. Cofinal Filtered Exhaustions, Slope Recovery & Hopf Circle-Bundle Model -/

section ExhaustionsAndHopf

/-- A cofinal filtered exhaustion of Connes mixed complexes `C ν` over `R`, uniformly bounded below
by `lowerBound`, with transition morphisms `C ν ⟶ C (ν + 1)` inducing homology isomorphisms up
to `cutoff ν`, and action/slope filtration `slope ν → +∞` controlling `cutoff ν` linearly from
below. -/
structure FilteredMixedExhaustion (R : Type uR) [CommRing R] : Type (max uR (uM + 1)) where
  /-- Sequence of mixed complexes along the exhaustion. -/
  C : ℕ → ConnesMixedComplex.{uR, uM} R
  /-- Mixed-complex transition morphisms `C ν ⟶ C (ν + 1)`. -/
  trans : ∀ ν : ℕ, C ν ⟶ C (ν + 1)
  /-- Uniform lower degree bound below which every `C ν` vanishes. -/
  lowerBound : ℤ
  /-- Uniform bounded-below condition across all stages `ν`. -/
  boundedBelow : ∀ ν : ℕ, ∀ m : ℤ, m < lowerBound → Subsingleton ((C ν).X m)
  /-- Non-equivariant homology stabilization degree cutoff at stage `ν`. -/
  cutoff : ℕ → ℤ
  /-- Stabilization: `trans ν` induces homology isomorphisms in all degrees `m ≤ cutoff ν`. -/
  trans_isIso_le : ∀ ν : ℕ, ∀ m : ℤ, m ≤ cutoff ν →
    IsIso (HomologicalComplex.homologyMap (ConnesMixedComplex.toChainComplexMap (trans ν)) m)
  /-- Filtration action/slope parameter `slope : ℕ → ℝ`. -/
  slope : ℕ → ℝ
  /-- Cofinality: `slope ν → +∞` as `ν → ∞`. -/
  tendsto_slope : Tendsto slope atTop atTop
  /-- Linear cofinal coupling between `slope` and `cutoff`: `c * slope ν + b ≤ cutoff ν` (`c > 0`).
  -/
  linear_cutoff_bound : ∃ c : ℝ, 0 < c ∧ ∃ b : ℝ, ∀ ν : ℕ, c * slope ν + b ≤ (cutoff ν : ℝ)

/-- **Equivariant stabilization below a cutoff**: for every stage `ν` of a
`FilteredMixedExhaustion`, `E.trans ν` induces an isomorphism on positive Borel `S¹`-homology
`H_k^{S¹}(E.C ν) ⟶ H_k^{S¹}(E.C (ν + 1))` for all `k ≤ E.cutoff ν`. -/
theorem filteredMixedExhaustion_stabilize_borelPositiveS1Homology
    {R : Type uR} [CommRing R] (E : FilteredMixedExhaustion.{uR, uM} R)
    (ν : ℕ) {k : ℤ} (hk : k ≤ E.cutoff ν) : IsIso (HomologicalComplex.homologyMap
      (ConnesMixedComplex.borelPositiveS1ComplexMap (E.trans ν)) k) :=
  ConnesMixedComplex.isIso_homologyMap_borelPositiveS1Complex_le_of_boundedBelow (E.trans ν)
    (fun m hm ↦ ⟨E.boundedBelow ν m hm, E.boundedBelow (ν + 1) m hm⟩) (E.trans_isIso_le ν) hk

/-- **Eventual equivariant stabilization in every fixed degree**: because `E.slope ν → +∞`
controls `E.cutoff ν` linearly from below, for every `k : ℤ` there exists `ν₀ : ℕ` beyond which
every transition map `E.trans ν` induces an isomorphism on `H_k^{S¹}`. -/
theorem filteredMixedExhaustion_eventually_stabilize_borelPositiveS1Homology
    {R : Type uR} [CommRing R] (E : FilteredMixedExhaustion.{uR, uM} R) (k : ℤ) :
    ∃ ν₀ : ℕ, ∀ ν : ℕ, ν₀ ≤ ν → k ≤ E.cutoff ν ∧ IsIso (HomologicalComplex.homologyMap
      (ConnesMixedComplex.borelPositiveS1ComplexMap (E.trans ν)) k) := by
  obtain ⟨c, hc, b, hlin⟩ := E.linear_cutoff_bound
  obtain ⟨ν₀, hν₀⟩ := eventually_atTop.1 (((E.tendsto_slope.const_mul_atTop hc).atTop_add
    tendsto_const_nhds).eventually_ge_atTop k)
  refine ⟨ν₀, fun ν hν ↦ ?_⟩; have hk : k ≤ E.cutoff ν := Int.cast_le.1 ((hν₀ ν hν).trans
    (hlin ν)); exact ⟨hk, filteredMixedExhaustion_stabilize_borelPositiveS1Homology E ν hk⟩

/-- **Asymptotic linear index-slope recovery**: if `|idx ν - 2 a k ν| ≤ C` and
`k ν / slope ν → T⁻¹` while `slope ν → +∞`, then `idx ν / slope ν → 2 a / T`. -/
theorem asymptoticLinearSlope_recovery {idx k slope : ℕ → ℝ} {a T C : ℝ}
    (hC : ∀ ν : ℕ, |idx ν - 2 * a * k ν| ≤ C) (hsl : Tendsto slope atTop atTop)
    (hk : Tendsto (fun ν ↦ k ν / slope ν) atTop (𝓝 T⁻¹)) :
    Tendsto (fun ν ↦ idx ν / slope ν) atTop (𝓝 (2 * a / T)) := by
  have hpos : ∀ᶠ ν in atTop, 0 < slope ν := hsl.eventually_gt_atTop 0
  have h0 : Tendsto (fun ν ↦ max C 0 / slope ν) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hsl
  have hbd : ∀ᶠ ν in atTop, -(max C 0 / slope ν) ≤ (idx ν - 2 * a * k ν) / slope ν ∧
      (idx ν - 2 * a * k ν) / slope ν ≤ max C 0 / slope ν := hpos.mono fun ν hν ↦
    have h := abs_le.mp ((hC ν).trans (le_max_left C 0))
    ⟨by rw [← neg_div]; exact div_le_div_of_nonneg_right h.1 hν.le,
      div_le_div_of_nonneg_right h.2 hν.le⟩
  have hsum := (tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h0.neg) h0
    (hbd.mono fun _ h ↦ h.1) (hbd.mono fun _ h ↦ h.2)).add
    (show Tendsto (fun ν ↦ 2 * a * (k ν / slope ν)) atTop (𝓝 (2 * a / T)) by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := 2 * a)).mul hk)
  rw [zero_add] at hsum; exact hsum.congr' (hpos.mono fun ν hν ↦ by field_simp [hν.ne']; ring)
private abbrev hopfOrbitX (R : Type uR) [CommRing R] (p k : ℤ) : Type uR :=
  ↥(if k = p ∨ k = p + 1 then (⊤ : Submodule R R) else ⊥)
private def iteSubEquiv (R : Type uR) [CommRing R] {P : Prop} [Decidable P] (hP : P) :
    ↥(if P then (⊤ : Submodule R R) else ⊥) ≃ₗ[R] R where
  toFun x := x.1; invFun r := ⟨r, by rw [ite_eq_left_iff.mpr fun h ↦ absurd hP h]; trivial⟩
  left_inv _ := Subtype.ext rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
private lemma iteSub_subsingleton (R : Type uR) [CommRing R] {P : Prop} [Decidable P] (hP : ¬P) :
    Subsingleton ↥(if P then (⊤ : Submodule R R) else ⊥) := ⟨fun x y ↦ Subtype.ext (by
  have hx := x.2; have hy := y.2
  simp only [hP, ↓reduceIte, Submodule.mem_bot] at hx hy; exact hx.trans hy.symm)⟩
private def hopfOrbitB (R : Type uR) [CommRing R] (p i j : ℤ) :
    hopfOrbitX R p i →ₗ[R] hopfOrbitX R p j :=
  if h : i = p ∧ j = p + 1 then
    { toFun := fun x ↦ ⟨x.1, by rw [ite_eq_left_iff.mpr fun hj ↦ absurd (Or.inr h.2) hj]; trivial⟩,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  else 0
/-- The Hopf circle-bundle orbit mixed complex `hopfOrbitMixedComplex R p` supported in
degrees `p` and `p + 1` (each copy isomorphic to `R`), with `d = 0` and `B_p = id : R → R`. -/
def hopfOrbitMixedComplex (R : Type uR) [CommRing R] (p : ℤ) : ConnesMixedComplex.{uR, uR} R :=
  { X := hopfOrbitX R p, d := fun _ _ ↦ 0, shape_d := fun _ _ _ ↦ rfl,
    d_comp_d' := fun _ _ _ ↦ (by simp), B := hopfOrbitB R p,
    shape_B := fun i j hij ↦ (by
      simp only [hopfOrbitB]; exact dite_eq_right_iff.mpr fun _ ↦ absurd (by omega) hij),
    B_comp_B' := fun i j k ↦ (by
      simp only [hopfOrbitB]; by_cases h1 : j = p ∧ k = p + 1
      · by_cases h2 : i = p ∧ j = p + 1; · exfalso; omega
        · rw [dite_eq_right_iff.mpr (fun h ↦ absurd h h2), LinearMap.comp_zero]
      · rw [dite_eq_right_iff.mpr (fun h ↦ absurd h h1), LinearMap.zero_comp]),
    d_comp_B_add_B_comp_d' := fun _ ↦ (by simp) }
private noncomputable def homologyIsoX_of_d_eq_zero {R : Type uR} [CommRing R]
    {K : ChainComplex (ModuleCat.{uM} R) ℤ} (k : ℤ) (hf : K.d (k + 1) k = 0)
    (hg : K.d k (k - 1) = 0) : K.homology k ≅ K.X k :=
  have : IsIso (K.sc' (k + 1) k (k - 1)).homologyπ := ShortComplex.isIso_homologyπ _ hf
  have : IsIso (K.sc' (k + 1) k (k - 1)).iCycles := ShortComplex.isIso_iCycles _ hg
  K.homologyIsoSc' (k + 1) k (k - 1) (by simp) (by simp) ≪≫ (asIso
    (K.sc' (k + 1) k (k - 1)).homologyπ).symm ≪≫ asIso (K.sc' (k + 1) k (k - 1)).iCycles
/-- Non-equivariant homology of `hopfOrbitMixedComplex R p` equals `R` in degrees `p, p + 1`
and vanishes in all other degrees. -/
noncomputable def hopfOrbitMixedComplexHomologyEquiv (R : Type uR) [CommRing R] {p k : ℤ}
    (hk : k = p ∨ k = p + 1) : (hopfOrbitMixedComplex R p).homology k ≃ₗ[R] R :=
  (homologyIsoX_of_d_eq_zero k rfl rfl).toLinearEquiv.trans (iteSubEquiv R hk)
/-- Vanishing of non-equivariant homology of `hopfOrbitMixedComplex R p` away from `{p, p + 1}`.
-/
theorem hopfOrbitMixedComplex_homology_eq_zero (R : Type uR) [CommRing R] {p k : ℤ}
    (hk : k ≠ p ∧ k ≠ p + 1) : Limits.IsZero ((hopfOrbitMixedComplex R p).homology k) :=
  have : Subsingleton ((hopfOrbitMixedComplex R p).toChainComplex.X k) :=
    iteSub_subsingleton R (not_or.mpr hk)
  (homologyIsoX_of_d_eq_zero k rfl rfl).isZero_iff.mpr
    (by rw [Limits.IsZero.iff_id_eq_zero]; ext _; exact Subsingleton.elim _ _)
private lemma borelPositiveS1Complex_d_eq_zero {R : Type uR} [CommRing R]
    (C : ConnesMixedComplex.{uR, uM} R) {a b : ℤ}
    (hd : ∀ j : ℕ, ∀ x, C.d (a - 2 * (j : ℤ)) (b - 2 * (j : ℤ)) x = 0)
    (hB : ∀ m : ℕ, ∀ x, C.B (a - 2 * ((m + 1 : ℕ) : ℤ)) (b - 2 * (m : ℤ)) x = 0) :
    C.borelPositiveS1Complex.d a b = 0 := ModuleCat.hom_ext (by
  change C.borelPositiveDiff a b = 0; refine DirectSum.linearMap_ext R fun m ↦ LinearMap.ext fun x
    ↦ ?_; cases m with
  | zero =>
    have h0 : C.d (a - 2 * (0 : ℤ)) (b - 2 * (0 : ℤ)) x = 0 := hd 0 x
    simp only [LinearMap.comp_apply, ConnesMixedComplex.borelPositiveDiff_lof_zero,
      LinearMap.zero_apply]; rw [h0, map_zero]
  | succ m' =>
    have h1 : C.d (a - 2 * ((m' + 1 : ℕ) : ℤ)) (b - 2 * ((m' + 1 : ℕ) : ℤ)) x = 0 := hd (m' + 1) x
    have h2 : C.B (a - 2 * ((m' + 1 : ℕ) : ℤ)) (b - 2 * (m' : ℤ)) x = 0 := hB m' x
    simp only [LinearMap.comp_apply, ConnesMixedComplex.borelPositiveDiff_lof_succ,
      LinearMap.zero_apply]; rw [h1, h2, map_zero, map_zero, add_zero])
private lemma hopf_borelPositiveDiff_apply_component (R : Type uR) [CommRing R] (p i j : ℤ)
    (z : (hopfOrbitMixedComplex R p).borelPositivePiece i) (n : ℕ) :
    (hopfOrbitMixedComplex R p).borelPositiveDiff i j z n =
      (hopfOrbitMixedComplex R p).B (i - 2 * ((n + 1 : ℕ) : ℤ)) (j - 2 * (n : ℤ)) (z (n + 1)) := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | of m x =>
    rw [← DirectSum.lof_eq_of R]; cases m with
    | zero =>
      rw [ConnesMixedComplex.borelPositiveDiff_lof_zero, show (hopfOrbitMixedComplex R p).d
        (i - 2 * (0 : ℤ)) (j - 2 * (0 : ℤ)) x = 0 from rfl, map_zero, DirectSum.zero_apply,
        DirectSum.lof_eq_of (R := R), DirectSum.of_eq_of_ne _ _ _ (Nat.succ_ne_zero n), map_zero]
    | succ m' =>
      rw [ConnesMixedComplex.borelPositiveDiff_lof_succ, show (hopfOrbitMixedComplex R p).d
        (i - 2 * ((m' + 1 : ℕ) : ℤ)) (j - 2 * ((m' + 1 : ℕ) : ℤ)) x = 0 from rfl, map_zero,
        zero_add, DirectSum.lof_eq_of (R := R), DirectSum.lof_eq_of (R := R)]
      by_cases hm : m' = n
      · subst hm; simp
      · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hm),
          DirectSum.of_eq_of_ne _ _ _ (by omega : n + 1 ≠ m' + 1), map_zero]
  | add a b ha hb => simp [ha, hb]
private lemma hopf_piece_subsingleton {R : Type uR} [CommRing R] {p k : ℤ} {j : ℕ}
    (h1 : k - 2 * (j : ℤ) ≠ p) (h2 : k - 2 * (j : ℤ) ≠ p + 1) :
    Subsingleton ((hopfOrbitMixedComplex R p).X (k - 2 * (j : ℤ))) :=
  iteSub_subsingleton R (not_or.mpr ⟨h1, h2⟩)
/-- Degree-`p` equivariant homology isomorphism `H_p^{S¹}(hopfOrbitMixedComplex R p) ≃ₗ[R] R`. -/
noncomputable def hopfOrbitMixedComplexBorelPositiveS1HomologyEquiv (R : Type uR) [CommRing R]
    (p : ℤ) : (hopfOrbitMixedComplex R p).borelPositiveS1Homology p ≃ₗ[R] R :=
  let C := hopfOrbitMixedComplex R p
  have hf : C.borelPositiveS1Complex.d (p + 1) p = 0 := borelPositiveS1Complex_d_eq_zero C
    (fun _ _ ↦ rfl) fun m' x ↦ DFunLike.congr_fun
      (show hopfOrbitB R p ((p + 1) - 2 * ((m' + 1 : ℕ) : ℤ)) (p - 2 * (m' : ℤ)) = 0 by
        simp only [hopfOrbitB]; exact dite_eq_right_iff.mpr fun h ↦ absurd h.1 (by omega)) x
  have hg : C.borelPositiveS1Complex.d p (p - 1) = 0 := borelPositiveS1Complex_d_eq_zero C
    (fun _ _ ↦ rfl) fun _ x ↦ by rw [@Subsingleton.elim _ (hopf_piece_subsingleton (by omega)
      (by omega)) x 0, map_zero]
  (homologyIsoX_of_d_eq_zero p hf hg).toLinearEquiv.trans ((TauCeti.DirectSum.componentLinearEquiv
    (R := R) (fun j : ℕ ↦ C.X (p - 2 * (j : ℤ))) 0 fun j _ ↦ hopf_piece_subsingleton (by omega)
      (by omega)).trans (iteSubEquiv R (Or.inl (by ring))))
/-- At degree `p`, `H_p^{S¹}(hopfOrbitMixedComplex R p)` is nontrivial whenever `[Nontrivial R]`. -/
theorem hopfOrbitMixedComplex_borelPositiveS1Homology_nontrivial
    (R : Type uR) [CommRing R] [Nontrivial R] (p : ℤ) :
    Nontrivial ((hopfOrbitMixedComplex R p).borelPositiveS1Homology p) :=
  (hopfOrbitMixedComplexBorelPositiveS1HomologyEquiv R p).symm.injective.nontrivial
private lemma hopfOrbitB_val (R : Type uR) [CommRing R] (p i j : ℤ) (hi : i = p) (hj : j = p + 1)
    (x : hopfOrbitX R p i) : (hopfOrbitB R p i j x).1 = x.1 := by subst hi hj; simp [hopfOrbitB]
private def hopfOrbitX_lift {R : Type uR} [CommRing R] (p : ℤ) {i j : ℤ}
    (hj : j = p ∨ j = p + 1) (x : hopfOrbitX R p i) : hopfOrbitX R p j :=
  ⟨x.1, (by rw [ite_eq_left_iff.mpr fun hn ↦ absurd hj hn]; trivial)⟩
/-- For every `k ≠ p`, positive Borel `S¹`-homology of `hopfOrbitMixedComplex R p` vanishes. -/
theorem hopfOrbitMixedComplex_borelPositiveS1Homology_eq_zero
    (R : Type uR) [CommRing R] {p k : ℤ} (hk : k ≠ p) :
    Limits.IsZero ((hopfOrbitMixedComplex R p).borelPositiveS1Homology k) ∧
      Subsingleton ((hopfOrbitMixedComplex R p).borelPositiveS1Homology k) := by
  let C := hopfOrbitMixedComplex R p
  have hex : C.borelPositiveS1Complex.ExactAt k := by
    rw [HomologicalComplex.exactAt_iff' C.borelPositiveS1Complex (k + 1) k (k - 1)
      (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
    intro z hz; let z' : C.borelPositivePiece k := z; by_cases hlt : k < p
    · exact ⟨0, by rw [map_zero]; exact (DirectSum.ext_component R fun _ ↦
        @Subsingleton.elim _ (hopf_piece_subsingleton (by omega) (by omega)) _ _).symm⟩
    · set n := (k - p).toNat; rcases Nat.even_or_odd' n with ⟨m, hm | hm⟩
      · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
        have hz0 : z' = 0 := DirectSum.ext_component R fun j ↦ by
          by_cases hj : j = m' + 1
          · subst hj; have hcmp : C.borelPositiveDiff k (k - 1) z' m' = 0 :=
              congrArg (fun v : C.borelPositivePiece (k - 1) ↦ v m') hz
            rw [hopf_borelPositiveDiff_apply_component] at hcmp
            have hval : (z' (m' + 1)).1 = 0 := (hopfOrbitB_val R p _ _ (by omega) (by omega)
              _).symm.trans (congrArg Subtype.val hcmp)
            rw [← DirectSum.apply_eq_component, ← DirectSum.apply_eq_component,
              DirectSum.zero_apply]; exact Subtype.ext hval
          · exact @Subsingleton.elim _ (hopf_piece_subsingleton (by omega) (by omega)) _ _
        exact ⟨0, by rw [map_zero]; exact hz0.symm⟩
      · obtain ⟨x0, hx0⟩ : ∃ x0 : C.X ((k + 1) - 2 * ((m + 1 : ℕ) : ℤ)),
            C.B ((k + 1) - 2 * ((m + 1 : ℕ) : ℤ)) (k - 2 * (m : ℤ)) x0 = z' m :=
          ⟨hopfOrbitX_lift p (Or.inl (by omega)) (z' m), Subtype.ext (hopfOrbitB_val R p _ _
            (by omega) (by omega) _)⟩
        refine ⟨DirectSum.lof R ℕ (fun j ↦ C.X ((k + 1) - 2 * (j : ℤ))) (m + 1) x0, ?_⟩
        change C.borelPositiveDiff (k + 1) k (DirectSum.lof R ℕ _ (m + 1) x0) = z'
        rw [ConnesMixedComplex.borelPositiveDiff_lof_succ, show C.d ((k + 1) - 2 *
          ((m + 1 : ℕ) : ℤ)) (k - 2 * ((m + 1 : ℕ) : ℤ)) x0 = 0 from rfl, map_zero, zero_add, hx0]
        refine DirectSum.ext_component R fun j ↦ ?_; rw [← DirectSum.apply_eq_component,
          ← DirectSum.apply_eq_component]
        by_cases hj : j = m
        · subst hj; rw [DirectSum.lof_eq_of (R := R), DirectSum.of_eq_same]
        · rw [DirectSum.lof_eq_of (R := R), DirectSum.of_eq_of_ne _ _ _ hj]
          exact @Subsingleton.elim _ (hopf_piece_subsingleton (by omega) (by omega)) _ _
  exact ⟨hex.isZero_homology, ⟨fun x y ↦ by
    have hid := hex.isZero_homology.eq_of_src (𝟙 (C.borelPositiveS1Homology k)) 0
    exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hid) x).trans
      (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hid) y).symm⟩⟩

/-- **Hopf Circle-Bundle Positive `S¹` Slope Witness**: for ambient complex dimension `n + 1`,
divisor degree `d ≥ 1`, discrepancy `a = (n + 2) / d - 1`, and period `T > 0`, the cofinal
sequence of Hopf orbit complexes at multiples `k m = (m + 1) * d` in Conley–Zehnder/Maslov
index `p m = 2 * (m + 1) * (n + 2 - d)` has: (1) non-equivariant homology isomorphic to `R` in
degrees `p m, p m + 1` (vanishing elsewhere); (2) positive Borel `S¹`-homology collapsing to `R`
in degree `p m` and vanishing elsewhere; (3) asymptotic linear slope
`(p m : ℝ) / (k m * T) → 2 a / T`. -/
theorem hopfCircleBundle_positiveS1Slope_witness (R : Type uR) [CommRing R] [Nontrivial R]
    (n d : ℕ) (hd : 1 ≤ d) {T : ℝ} (hT : 0 < T) :
    let a : ℝ := (n + 2 : ℝ) / d - 1; let k : ℕ → ℕ := fun m ↦ (m + 1) * d
    let p : ℕ → ℤ := fun m ↦ 2 * ((m + 1 : ℕ) : ℤ) * ((n + 2 : ℤ) - d)
    (∀ m : ℕ, Nonempty ((hopfOrbitMixedComplex R (p m)).homology (p m) ≃ₗ[R] R) ∧
      Nonempty ((hopfOrbitMixedComplex R (p m)).homology (p m + 1) ≃ₗ[R] R) ∧ (∀ k' : ℤ, k' ≠ p m →
        k' ≠ p m + 1 → Limits.IsZero ((hopfOrbitMixedComplex R (p m)).homology k'))) ∧
    (∀ m : ℕ, Nontrivial ((hopfOrbitMixedComplex R (p m)).borelPositiveS1Homology (p m)) ∧
      (∀ k' : ℤ, k' ≠ p m → Limits.IsZero ((hopfOrbitMixedComplex R (p m)).borelPositiveS1Homology
        k') ∧ Subsingleton ((hopfOrbitMixedComplex R (p m)).borelPositiveS1Homology k'))) ∧
    Tendsto (fun m : ℕ ↦ ((p m : ℝ) / (((k m : ℕ) : ℝ) * T))) atTop (𝓝 (2 * a / T)) := by
  intro a k p
  refine ⟨fun _ ↦ ⟨⟨hopfOrbitMixedComplexHomologyEquiv R (Or.inl rfl)⟩,
    ⟨hopfOrbitMixedComplexHomologyEquiv R (Or.inr rfl)⟩, fun _ h1 h2 ↦
      hopfOrbitMixedComplex_homology_eq_zero R ⟨h1, h2⟩⟩, fun m ↦
    ⟨hopfOrbitMixedComplex_borelPositiveS1Homology_nontrivial R (p m), fun _ hk' ↦
      hopfOrbitMixedComplex_borelPositiveS1Homology_eq_zero R hk'⟩, ?_⟩
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_top : Tendsto (fun m : ℕ ↦ ((k m : ℕ) : ℝ)) atTop atTop := by
    simpa [k, Nat.cast_mul] using (tendsto_natCast_atTop_atTop.comp
      (tendsto_add_atTop_nat 1)).atTop_mul_const (by positivity : (0 : ℝ) < d)
  have hC : ∀ m : ℕ, |(p m : ℝ) - 2 * a * ((k m : ℕ) : ℝ)| ≤ 0 := fun m ↦ by
    rw [show (p m : ℝ) - 2 * a * ((k m : ℕ) : ℝ) = 0 by
      simp only [p, k, a]; push_cast; field_simp [hd0]; ring, abs_zero]
  refine asymptoticLinearSlope_recovery hC (hk_top.atTop_mul_const hT) (tendsto_const_nhds.congr'
    (Eventually.of_forall fun m ↦ ?_))
  have hkm : ((k m : ℕ) : ℝ) ≠ 0 := by simp only [k]; positivity
  field_simp [hkm, hT.ne']

/-- **Asymptotic linear index-slope recovery along an exhaustion**: specialization of
`asymptoticLinearSlope_recovery` to `E.slope` using `E.tendsto_slope`. -/
theorem FilteredMixedExhaustion.asymptoticLinearSlope_recovery
    {R : Type uR} [CommRing R] (E : FilteredMixedExhaustion.{uR, uM} R)
    {idx k : ℕ → ℝ} {a T C : ℝ} (hC : ∀ ν : ℕ, |idx ν - 2 * a * k ν| ≤ C)
    (hk : Tendsto (fun ν ↦ k ν / E.slope ν) atTop (𝓝 T⁻¹)) :
    Tendsto (fun ν ↦ idx ν / E.slope ν) atTop (𝓝 (2 * a / T)) :=
  Geometry.LiouvilleMaslovMixedS1.asymptoticLinearSlope_recovery hC E.tendsto_slope hk

/-- Finite product `∏_{m : Fin ν} F m` of Connes mixed complexes over `R`. -/
abbrev finProdMixedComplex {R : Type uR} [CommRing R]
    (F : ℕ → ConnesMixedComplex.{uR, uM} R) (ν : ℕ) : ConnesMixedComplex.{uR, uM} R where
  X k := ∀ m : Fin ν, (F m).X k; d i j := LinearMap.pi fun m ↦ (F m).d i j ∘ₗ LinearMap.proj m
  shape_d i j hij := LinearMap.ext fun _ ↦ funext fun m ↦ by simp [(F m).shape_d i j hij]
  d_comp_d' i j k := LinearMap.ext fun x ↦ funext fun m ↦ (F m).d_d_apply i j k (x m)
  B i j := LinearMap.pi fun m ↦ (F m).B i j ∘ₗ LinearMap.proj m
  shape_B i j hij := LinearMap.ext fun _ ↦ funext fun m ↦ by simp [(F m).shape_B i j hij]
  B_comp_B' i j k := LinearMap.ext fun x ↦ funext fun m ↦ (F m).B_B_apply i j k (x m)
  d_comp_B_add_B_comp_d' k := LinearMap.ext fun x ↦ funext fun m ↦ (F m).d_B_add_B_d_apply k (x m)
/-- Canonical inclusion `∏_{m < ν} F m ⟶ ∏_{m < ν + 1} F m` inserting `0` at index `ν`. -/
@[expose] def finProdMixedComplexIncl {R : Type uR} [CommRing R]
    (F : ℕ → ConnesMixedComplex.{uR, uM} R) (ν : ℕ) :
    finProdMixedComplex F ν ⟶ finProdMixedComplex F (ν + 1) where
  f _ := LinearMap.pi fun i ↦ if h : (i : ℕ) < ν then LinearMap.proj (⟨i, h⟩ : Fin ν) else 0
  comm_d _ _ := LinearMap.ext fun _ ↦ funext fun _ ↦ by
    simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.proj_apply]; split_ifs <;>
      first | rfl | simp
  comm_B _ _ := LinearMap.ext fun _ ↦ funext fun _ ↦ by
    simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.proj_apply]; split_ifs <;>
      first | rfl | simp
private def finProdMixedComplexProjLast {R : Type uR} [CommRing R]
    (F : ℕ → ConnesMixedComplex.{uR, uM} R) (ν : ℕ) : finProdMixedComplex F (ν + 1) ⟶ F ν where
  f _ := LinearMap.proj (Fin.last ν); comm_d _ _ := LinearMap.ext fun _ ↦ rfl
  comm_B _ _ := LinearMap.ext fun _ ↦ rfl
private def finProdMixedComplexInclLast {R : Type uR} [CommRing R]
    (F : ℕ → ConnesMixedComplex.{uR, uM} R) (ν : ℕ) : F ν ⟶ finProdMixedComplex F (ν + 1) where
  f k := LinearMap.single R (fun i : Fin (ν + 1) ↦ (F i).X k) (Fin.last ν)
  comm_d _ _ := LinearMap.ext fun _ ↦ funext fun a ↦ by
    simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.proj_apply,
      LinearMap.single_apply]
    by_cases h : a = Fin.last ν
    · subst h; simp only [Pi.single_eq_same]; rfl
    · simp only [Pi.single_eq_of_ne h, map_zero]
  comm_B _ _ := LinearMap.ext fun _ ↦ funext fun a ↦ by
    simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.proj_apply,
      LinearMap.single_apply]
    by_cases h : a = Fin.last ν
    · subst h; simp only [Pi.single_eq_same]; rfl
    · simp only [Pi.single_eq_of_ne h, map_zero]
private lemma finProdMixedComplexInclLast_comp_projLast {R : Type uR} [CommRing R]
    (F : ℕ → ConnesMixedComplex.{uR, uM} R) (ν : ℕ) :
    finProdMixedComplexInclLast F ν ≫ finProdMixedComplexProjLast F ν = 𝟙 (F ν) :=
  ConnesMixedComplex.Hom.ext (funext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp [finProdMixedComplexProjLast, finProdMixedComplexInclLast])
private lemma isIso_finProdMixedComplexIncl_f {R : Type uR} [CommRing R]
    (F : ℕ → ConnesMixedComplex.{uR, uM} R) (ν : ℕ) {k : ℤ} (hsub : Subsingleton ((F ν).X k)) :
    IsIso ((ConnesMixedComplex.toChainComplexMap (finProdMixedComplexIncl F ν)).f k) := by
  let invLin : (finProdMixedComplex F (ν + 1)).X k →ₗ[R] (finProdMixedComplex F ν).X k :=
    LinearMap.pi fun m : Fin ν ↦ LinearMap.proj m.castSucc
  refine ⟨⟨ModuleCat.ofHom invLin, ?_, ?_⟩⟩
  · change ModuleCat.ofHom ((finProdMixedComplexIncl F ν).f k) ≫ ModuleCat.ofHom invLin =
      ModuleCat.ofHom LinearMap.id; rw [← ModuleCat.ofHom_comp]; congr 1
    exact LinearMap.ext fun _ ↦ funext fun m ↦ by simp [invLin, finProdMixedComplexIncl]
  · change ModuleCat.ofHom invLin ≫ ModuleCat.ofHom ((finProdMixedComplexIncl F ν).f k) =
      ModuleCat.ofHom LinearMap.id; rw [← ModuleCat.ofHom_comp]; congr 1
    refine LinearMap.ext fun y ↦ funext fun i ↦ ?_; simp only [LinearMap.comp_apply,
      LinearMap.id_apply, invLin, finProdMixedComplexIncl, LinearMap.pi_apply]; split_ifs with h
    · rcases i with ⟨iv, hiv⟩; rfl
    · rw [LinearMap.zero_apply]; have h' : i = Fin.last ν := Fin.ext (Nat.le_antisymm
        (Nat.lt_succ_iff.mp i.isLt) (Nat.not_lt.mp h))
      subst h'; exact @Subsingleton.elim _ hsub _ _
private lemma isIso_homologyMap_of_isIso_f {R : Type uR} [CommRing R]
    {C D : ConnesMixedComplex.{uR, uM} R} (φ : C ⟶ D) {k : ℤ}
    (h1 : IsIso ((ConnesMixedComplex.toChainComplexMap φ).f (k + 1)))
    (h2 : IsIso ((ConnesMixedComplex.toChainComplexMap φ).f k))
    (h3 : IsIso ((ConnesMixedComplex.toChainComplexMap φ).f (k - 1))) :
    IsIso (HomologicalComplex.homologyMap (ConnesMixedComplex.toChainComplexMap φ) k) := by
  let F := HomologicalComplex.shortComplexFunctor' (ModuleCat.{uM} R) (ComplexShape.down ℤ)
    (k + 1) k (k - 1)
  have : IsIso (F.map (ConnesMixedComplex.toChainComplexMap φ)) :=
    (ShortComplex.isIso_iff _).mpr ⟨h1, h2, h3⟩
  have : IsIso (ShortComplex.homologyMap (F.map (ConnesMixedComplex.toChainComplexMap φ))) :=
    ShortComplex.isIso_homologyMap_of_isIso _
  have hnat := HomologicalComplex.homologyMap_comp_homologyIsoSc'_hom
    (ConnesMixedComplex.toChainComplexMap φ) (k + 1) k (k - 1) (by simp) (by simp)
  rw [← Category.comp_id (HomologicalComplex.homologyMap _ k), ← (D.toChainComplex.homologyIsoSc'
    (k + 1) k (k - 1) (by simp) (by simp)).hom_inv_id, ← Category.assoc, hnat, Category.assoc]
  infer_instance
/-- Concrete **Hopf orbit `FilteredMixedExhaustion`**: direct sum of `hopfOrbitMixedComplex R (p m)`
over `m < ν` with `p m = 2 (m + 1)(n + 2 - d)` (`1 ≤ d < n + 2`) and cofinal slope
`slope ν = (ν + 1) * d * T`. -/
noncomputable def hopfOrbitExhaustion (R : Type uR) [CommRing R] (n d : ℕ) (hd : 1 ≤ d)
    (hdn : d < n + 2) {T : ℝ} (hT : 0 < T) : FilteredMixedExhaustion.{uR, uR} R :=
  let p : ℕ → ℤ := fun m ↦ 2 * ((m + 1 : ℕ) : ℤ) * ((n + 2 : ℤ) - d)
  let F : ℕ → ConnesMixedComplex.{uR, uR} R := fun m ↦ hopfOrbitMixedComplex R (p m)
  { C := finProdMixedComplex F, trans := finProdMixedComplexIncl F, lowerBound := p 0,
    boundedBelow := fun ν m hm ↦ @Pi.instSubsingleton _ _ fun j : Fin ν ↦ iteSub_subsingleton R
      (not_or.mpr (by have hnd : (0 : ℤ) < (n + 2 : ℤ) - d := by omega
                      have hj : (0 : ℤ) ≤ (j : ℕ) := Int.natCast_nonneg _
                      dsimp [p] at hm ⊢; exact ⟨by nlinarith, by nlinarith⟩)),
    cutoff := fun ν ↦ p ν - 2, trans_isIso_le := fun ν m hm ↦ isIso_homologyMap_of_isIso_f _
      (isIso_finProdMixedComplexIncl_f F ν (iteSub_subsingleton R (by omega)))
      (isIso_finProdMixedComplexIncl_f F ν (iteSub_subsingleton R (by omega)))
      (isIso_finProdMixedComplexIncl_f F ν (iteSub_subsingleton R (by omega))),
    slope := fun ν ↦ (((ν + 1) * d : ℕ) : ℝ) * T,
    tendsto_slope := (tendsto_natCast_atTop_atTop.comp
      ((tendsto_add_atTop_nat 1).atTop_mul_const' hd)).atTop_mul_const hT,
    linear_cutoff_bound := by
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpos : (0 : ℝ) < (n + 2 : ℝ) - d := by exact_mod_cast (by omega : 0 < (n + 2 : ℤ) - d)
      refine ⟨2 * ((n + 2 : ℝ) - d) / ((d : ℝ) * T), by positivity, -2, fun ν ↦ ?_⟩
      simp only [p, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_add,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      exact le_of_eq (by field_simp [hd0, hT.ne']; ring) }
/-- **Non-degenerate exhaustion stabilization witness**: for `E := hopfOrbitExhaustion R n d`
(`1 ≤ d < n + 2`, `0 < T`, `[Nontrivial R]`): (1) `E.trans ν` induces `H_k^{S¹}`-isomorphisms for
`k ≤ E.cutoff ν` and stabilizes every degree `k` eventually; (2) `E.trans ν` is strictly
non-isomorphic at `p ν` (`H_{p ν}(E.C ν) = 0` vs nontrivial `H_{p ν}` and `H_{p ν}^{S¹}` at
`ν + 1`); (3) `p ν / E.slope ν → 2 ((n + 2) / d - 1) / T`. -/
theorem hopfOrbitExhaustion_stabilize_witness (R : Type uR) [CommRing R] [Nontrivial R]
    (n d : ℕ) (hd : 1 ≤ d) (hdn : d < n + 2) {T : ℝ} (hT : 0 < T) :
    let E := hopfOrbitExhaustion R n d hd hdn hT
    let p : ℕ → ℤ := fun ν ↦ 2 * ((ν + 1 : ℕ) : ℤ) * ((n + 2 : ℤ) - d)
    (∀ (ν : ℕ) {k : ℤ}, k ≤ E.cutoff ν → IsIso (HomologicalComplex.homologyMap
      (ConnesMixedComplex.borelPositiveS1ComplexMap (E.trans ν)) k)) ∧
    (∀ k : ℤ, ∃ ν₀ : ℕ, ∀ ν : ℕ, ν₀ ≤ ν → IsIso (HomologicalComplex.homologyMap
      (ConnesMixedComplex.borelPositiveS1ComplexMap (E.trans ν)) k)) ∧
    (∀ ν : ℕ, Subsingleton ((E.C ν).homology (p ν)) ∧
      Nontrivial ((E.C (ν + 1)).homology (p ν)) ∧
      Nontrivial ((E.C (ν + 1)).borelPositiveS1Homology (p ν))) ∧
    Tendsto (fun ν : ℕ ↦ (p ν : ℝ) / E.slope ν) atTop (𝓝 (2 * ((n + 2 : ℝ) / d - 1) / T)) := by
  intro E p; let F : ℕ → ConnesMixedComplex.{uR, uR} R := fun m ↦ hopfOrbitMixedComplex R (p m)
  refine ⟨fun ν _ hk ↦ filteredMixedExhaustion_stabilize_borelPositiveS1Homology E ν hk, ?_,
    fun ν ↦ ⟨?_, ?_, ?_⟩, ?_⟩
  · intro k
    obtain ⟨ν₀, hν₀⟩ := filteredMixedExhaustion_eventually_stabilize_borelPositiveS1Homology E k
    exact ⟨ν₀, fun ν hν ↦ (hν₀ ν hν).2⟩
  · have : Subsingleton ((E.C ν).toChainComplex.X (p ν)) := @Pi.instSubsingleton _ _ fun j : Fin ν ↦
      iteSub_subsingleton R (not_or.mpr (by
        have hj : (j : ℕ) + 1 ≤ ν := j.isLt; have hnd : (0 : ℤ) < (n + 2 : ℤ) - d := by omega
        dsimp [p]; exact ⟨by nlinarith, by nlinarith⟩))
    exact (homologyIsoX_of_d_eq_zero (K := (E.C ν).toChainComplex) (p ν)
      (ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ funext fun _ ↦ rfl)
      (ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ funext fun _ ↦ rfl)).toLinearEquiv.subsingleton
  · have hcomp := congrArg (fun φ ↦ HomologicalComplex.homologyMap
        (ConnesMixedComplex.toChainComplexMap φ) (p ν)) (finProdMixedComplexInclLast_comp_projLast
      F ν)
    rw [ConnesMixedComplex.toChainComplexMap_comp, HomologicalComplex.homologyMap_comp,
      ConnesMixedComplex.toChainComplexMap_id, HomologicalComplex.homologyMap_id] at hcomp
    have hinj : Function.Injective (HomologicalComplex.homologyMap
        (ConnesMixedComplex.toChainComplexMap (finProdMixedComplexInclLast F ν)) (p ν)) :=
      Function.HasLeftInverse.injective ⟨_, fun x ↦ by
        simpa using DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hcomp) x⟩
    have : Nontrivial ((F ν).homology (p ν)) :=
      (hopfOrbitMixedComplexHomologyEquiv R (p := p ν) (Or.inl rfl)).symm.injective.nontrivial
    exact hinj.nontrivial
  · have hcomp := congrArg (fun φ ↦ HomologicalComplex.homologyMap
        (ConnesMixedComplex.borelPositiveS1ComplexMap φ) (p ν))
      (finProdMixedComplexInclLast_comp_projLast F ν)
    rw [ConnesMixedComplex.borelPositiveS1ComplexMap_comp, HomologicalComplex.homologyMap_comp,
      ConnesMixedComplex.borelPositiveS1ComplexMap_id, HomologicalComplex.homologyMap_id] at hcomp
    have hinj : Function.Injective (HomologicalComplex.homologyMap
        (ConnesMixedComplex.borelPositiveS1ComplexMap (finProdMixedComplexInclLast F ν)) (p ν)) :=
      Function.HasLeftInverse.injective ⟨_, fun x ↦ by
        simpa using DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hcomp) x⟩
    have : Nontrivial ((F ν).borelPositiveS1Homology (p ν)) :=
      hopfOrbitMixedComplex_borelPositiveS1Homology_nontrivial R (p ν)
    exact hinj.nontrivial
  · have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine E.asymptoticLinearSlope_recovery (k := fun ν ↦ ((ν + 1) * d : ℕ)) (C := 0)
      (fun ν ↦ by rw [show (p ν : ℝ) - 2 * ((n + 2 : ℝ) / d - 1) * (((ν + 1) * d : ℕ) : ℝ) = 0
                      by simp only [p]; push_cast; field_simp [hd0]; ring, abs_zero])
      (tendsto_const_nhds.congr' (Eventually.of_forall fun ν ↦ by
        have hk : (((ν + 1) * d : ℕ) : ℝ) ≠ 0 := by positivity
        simp only [E, hopfOrbitExhaustion]; field_simp [hk, hT.ne']))
/-- **Negative sharpness witness (failure of degree collapse when `B = 0`)**: replacing `B` by `0`
in a single-degree complex at `p` yields nontrivial `H_{p + 2 j}^{S¹}` for every `j : ℕ`. -/
def zeroConnesBComplex (R : Type uR) [CommRing R] (p : ℤ) : ConnesMixedComplex.{uR, uR} R :=
  { X := fun k ↦ ↥(if k = p then (⊤ : Submodule R R) else ⊥), d := fun _ _ ↦ 0,
    shape_d := fun _ _ _ ↦ rfl, d_comp_d' := fun _ _ _ ↦ (by simp), B := fun _ _ ↦ 0,
    shape_B := fun _ _ _ ↦ rfl, B_comp_B' := fun _ _ _ ↦ (by simp),
    d_comp_B_add_B_comp_d' := fun _ ↦ (by simp) }
/-- In degree `p + 2 j`, `H_{p + 2 j}^{S¹}(zeroConnesBComplex R p)` is nontrivial when
`[Nontrivial R]`. -/
theorem borelPositiveS1Homology_nontrivial_of_connesB_zero (R : Type uR) [CommRing R] [Nontrivial R]
    (p : ℤ) (j : ℕ) :
    Nontrivial ((zeroConnesBComplex R p).borelPositiveS1Homology (p + 2 * (j : ℤ))) :=
  let C := zeroConnesBComplex R p
  have hd0 : ∀ a b : ℤ, C.borelPositiveS1Complex.d a b = 0 := fun _ _ ↦
    borelPositiveS1Complex_d_eq_zero C (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  (((homologyIsoX_of_d_eq_zero _ (hd0 _ _) (hd0 _ _)).toLinearEquiv.trans
    (TauCeti.DirectSum.componentLinearEquiv (R := R) (fun i : ℕ ↦ C.X ((p + 2 * (j : ℤ)) - 2 *
      (i : ℤ))) j fun _ hij ↦ iteSub_subsingleton R (by omega))).trans
    (iteSubEquiv R (by ring : (p + 2 * (j : ℤ)) - 2 * (j : ℤ) = p))).symm.injective.nontrivial
/-- **Negative sharpness witness (necessity of `d B + B d = 0`)**: there exist `ℤ`-graded
square-zero operators `d` (degree `-1`) and `B` (degree `+1`) failing `d B + B d = 0` whose
naive positive Borel operator `(d + u B)` fails `(d + u B)² = 0`. -/
theorem not_connesMixedComplex_shift_pair :
    ∃ (X : ℤ → Type) (_ : ∀ k, AddCommGroup (X k)) (d B : ∀ i j : ℤ, X i →ₗ[ℤ] X j),
      (∀ i j, j + 1 ≠ i → d i j = 0) ∧ (∀ i j k, d j k ∘ₗ d i j = 0) ∧
      (∀ i j, i + 1 ≠ j → B i j = 0) ∧ (∀ i j k, B j k ∘ₗ B i j = 0) ∧
      (d 2 1 ∘ₗ B 1 2 + B 0 1 ∘ₗ d 1 0 ≠ 0) ∧
      (let piece : ℤ → Type := fun k ↦ DirectSum ℕ (fun j : ℕ ↦ X (k - 2 * (j : ℤ)))
       let diff : ∀ i j : ℤ, piece i →ₗ[ℤ] piece j := fun i j ↦ DirectSum.toModule ℤ ℕ (piece j)
         fun m ↦ match m with
           | 0 => DirectSum.lof ℤ ℕ (fun n ↦ X (j - 2 * (n : ℤ))) 0 ∘ₗ
               d (i - 2 * (0 : ℤ)) (j - 2 * (0 : ℤ))
           | m' + 1 => DirectSum.lof ℤ ℕ (fun n ↦ X (j - 2 * (n : ℤ))) (m' + 1) ∘ₗ
                 d (i - 2 * ((m' + 1 : ℕ) : ℤ)) (j - 2 * ((m' + 1 : ℕ) : ℤ)) +
               DirectSum.lof ℤ ℕ (fun n ↦ X (j - 2 * (n : ℤ))) m' ∘ₗ
                 B (i - 2 * ((m' + 1 : ℕ) : ℤ)) (j - 2 * (m' : ℤ))
       diff 2 1 ∘ₗ diff 3 2 ≠ 0) := by
  let d : ∀ i j : ℤ, ℤ →ₗ[ℤ] ℤ := fun i j ↦ if i = 2 ∧ j = 1 then LinearMap.id else 0
  let B : ∀ i j : ℤ, ℤ →ₗ[ℤ] ℤ := fun i j ↦ if i = 1 ∧ j = 2 then LinearMap.id else 0
  refine ⟨fun _ ↦ ℤ, fun _ ↦ inferInstance, d, B,
    fun i j hij ↦ by dsimp only [d]; split_ifs with h <;> first | omega | rfl,
    fun i j k ↦ by dsimp only [d]; split_ifs with h1 h2 <;> first | omega | simp,
    fun i j hij ↦ by dsimp only [B]; split_ifs with h <;> first | omega | rfl,
    fun i j k ↦ by dsimp only [B]; split_ifs with h1 h2 <;> first | omega | simp,
    fun h ↦ by have h1 := DFunLike.congr_fun h (1 : ℤ); simp [d, B] at h1, ?_⟩
  intro piece diff h
  have h32 : diff 3 2 (DirectSum.lof ℤ ℕ (fun _ ↦ ℤ) 1 1) = DirectSum.lof ℤ ℕ (fun _ ↦ ℤ) 0 1 := by
    dsimp only [diff]; rw [DirectSum.toModule_lof]; simp [d, B]
  have h21 : diff 2 1 (DirectSum.lof ℤ ℕ (fun _ ↦ ℤ) 0 1) = DirectSum.lof ℤ ℕ (fun _ ↦ ℤ) 0 1 := by
    dsimp only [diff]; rw [DirectSum.toModule_lof]; simp [d]
  have h1 := DFunLike.congr_fun h (DirectSum.lof ℤ ℕ (fun _ ↦ ℤ) 1 1)
  rw [LinearMap.comp_apply, h32, h21, LinearMap.zero_apply] at h1
  have hc := congrArg (fun v : piece 1 ↦ v 0) h1
  simp only [DirectSum.lof_apply, DirectSum.zero_apply] at hc; norm_num at hc
end ExhaustionsAndHopf
end Geometry.LiouvilleMaslovMixedS1
