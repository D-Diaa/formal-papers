/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.QuadraticAlgebra.KoszulDual.QuadraticDual
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

import PaperLib.LinearAlgebra.TensorProduct.SubspacePower
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.LinearAlgebra.TensorAlgebra.ToTensorPower
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import TauCeti.Algebra.Category.GradedModuleCat.Free
import TauCeti.Algebra.Category.GradedModuleCat.MinimalResolution
import TauCeti.Algebra.Category.GradedModuleCat.Projective
import TauCeti.Algebra.Category.GradedModuleCat.Shift
import TauCeti.Algebra.Homology.ChainComplex.Exact
import TauCeti.Algebra.Module.GradedModule.Internal
import TauCeti.Algebra.Module.GradedModule.Linearity
import TauCeti.Algebra.Module.GradedModule.Trivial
import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic
import TauCeti.LinearAlgebra.TensorAlgebra.Grading
import TauCeti.LinearAlgebra.TensorAlgebra.Projection
import TauCeti.LinearAlgebra.TensorPower.Basic

/-!
# Koszul Dual Coalgebra and the Priddy–Koszul Complex

Constructs the Koszul dual coalgebra `A^¡` (`dualCoalgebraPiece`, `dualCoalgebraComul`), its
duality with `(A^!)_n`, and the Priddy–Koszul minimal graded projective complex
`(A ⊗[k] A^¡_•, d_κ)` together with degree-`0` exactness (`H₀ ≅ trivialModule R`) using standard
Lean axioms.

## Main definitions

* `PaperLib.KoszulDual.relSubmodule`, `PaperLib.KoszulDual.dualCoalgebraPiece`,
  `PaperLib.KoszulDual.dualCoalgebraComul`, `PaperLib.KoszulDual.dualCoalgebraPieceEquivDual`:
  Koszul dual coalgebra pieces `A^¡_n`, coassociative comultiplication, and duality with `(A^!)_n`.
* `PaperLib.KoszulDual.priddyTerm`, `PaperLib.KoszulDual.priddyDiff`,
  `PaperLib.KoszulDual.priddyKoszulComplex`, `PaperLib.KoszulDual.priddyAugmentation`,
  `PaperLib.KoszulDual.priddyHomologyZeroIso`, `PaperLib.KoszulDual.priddyResolution`:
  Priddy–Koszul complex, `H₀` isomorphism, and minimal linear graded projective resolution.

## Main results

* `PaperLib.KoszulDual.dualCoalgebraComul_coassoc`: coassociativity of `dualCoalgebraComul`.
* `PaperLib.KoszulDual.finrank_dualCoalgebraPiece_eq`: dimension equality `dim A^¡_n = dim (A^!)_n`.
* `PaperLib.KoszulDual.priddyTerm_isGeneratedInDegree`,
  `PaperLib.KoszulDual.priddyDiff_mem_posIdeal`, `PaperLib.KoszulDual.priddyDiff_comp_priddyDiff`,
  `PaperLib.KoszulDual.priddyKoszulComplex_shortComplex_exact`: generation, minimality, chain
  identity, and degree-`0` exactness.

## References

* S. Priddy, "Koszul resolutions", *Trans. Amer. Math. Soc.* **152** (1970), 39–60.
* A. Polishchuk and L. Positselski, *Quadratic Algebras*, Univ. Lect. Ser. **37**, AMS (2005).
-/

public section

noncomputable section

open scoped TensorProduct DirectSum

namespace PaperLib.KoszulDual

open CategoryTheory CategoryTheory.Abelian
open GradedAlgebra (QuadraticQuotient tensorSquareToTensorAlgebra quadraticIdeal
  quadraticQuotientPiece degOneGrading)
open TauCeti (GradedModuleCat InternalGrading GradedProjectiveResolution tensorAlgebraPiece)

universe uK uV

/-! ### 3. Koszul Dual Coalgebra `A^¡` and Linear Duality -/

section DualCoalgebraGeneral

open TensorProduct (assoc mapIncl tmul_add add_tmul smul_tmul smul_tmul' tmul_smul)

/-- Canonical splitting `V^{⊗ n} ≃ₗ[k] V^{⊗ i} ⊗ (V^{⊗ 2} ⊗ V^{⊗ (n - i - 2)})` for
`i + 2 ≤ n`. -/
@[expose]
def tensorSplitThreeEquiv (k : Type uK) (V : Type uV) [CommRing k] [AddCommGroup V]
    [Module k V] (n i : ℕ) (hi : i + 2 ≤ n) :
    TensorPower k n V ≃ₗ[k]
      TensorPower k i V ⊗[k] (TensorPower k 2 V ⊗[k] TensorPower k (n - i - 2) V) :=
  (TensorPower.cast k V (by omega : n = i + (2 + (n - i - 2)))).trans
    ((TensorPower.mulEquiv (R := k) (M := V) (n := i) (m := 2 + (n - i - 2))).symm.trans
      (TensorProduct.congr (LinearEquiv.refl k _)
        (TensorPower.mulEquiv (R := k) (M := V) (n := 2) (m := n - i - 2)).symm))

variable {k : Type uK} {V : Type uV} [CommRing k] [AddCommGroup V] [Module k V]

private abbrev mulE {a b : ℕ} := TensorPower.mulEquiv (R := k) (M := V) (n := a) (m := b)

private theorem toTensorAlgebra_injective (n : ℕ) :
    Function.Injective (TensorPower.toTensorAlgebra : TensorPower k n V →ₗ[k] _) := fun a b h ↦ by
  have h1 := LinearMap.congr_fun (TensorAlgebra.tensorPowerProjection_comp_toTensorAlgebra n) a
  have h2 := LinearMap.congr_fun (TensorAlgebra.tensorPowerProjection_comp_toTensorAlgebra n) b
  dsimp at h1 h2; rw [← h1, ← h2, h]

private theorem toTensorAlgebra_cast {a b : ℕ} (h : a = b) (x : TensorPower k a V) :
    TensorPower.toTensorAlgebra (TensorPower.cast k V h x) = TensorPower.toTensorAlgebra x := by
  subst h; simp

private theorem toTensorAlgebra_mulEquiv {a b : ℕ} (x : TensorPower k a V) (y : TensorPower k b V) :
    TensorPower.toTensorAlgebra (mulE (x ⊗ₜ[k] y)) =
      TensorPower.toTensorAlgebra x * TensorPower.toTensorAlgebra y := by
  rw [← TensorPower.gMul_def, TensorPower.toTensorAlgebra_gMul]

private theorem toTensorAlgebra_algebraMap₀ (c : k) :
    TensorPower.toTensorAlgebra (TensorPower.algebraMap₀ (R := k) (M := V) c) =
      algebraMap k (TensorAlgebra k V) c := by
  rw [TensorPower.algebraMap₀_eq_smul_one, map_smul, TensorPower.toTensorAlgebra_gOne,
    Algebra.algebraMap_eq_smul_one]

@[simp]
theorem tensorSplitThreeEquiv_symm_tmul {n i : ℕ} (hi : i + 2 ≤ n)
    (a : TensorPower k i V) (r : TensorPower k 2 V) (b : TensorPower k (n - i - 2) V) :
    (tensorSplitThreeEquiv k V n i hi).symm (a ⊗ₜ[k] (r ⊗ₜ[k] b)) =
      TensorPower.cast k V (by omega : i + (2 + (n - i - 2)) = n)
        (TensorPower.mulEquiv (R := k) (M := V) (n := i) (m := 2 + (n - i - 2))
          (a ⊗ₜ[k] TensorPower.mulEquiv (R := k) (M := V) (n := 2) (m := n - i - 2)
            (r ⊗ₜ[k] b))) := rfl

/-- The `i`-th relation insertion `V^{⊗ i} ⊗ relTensorPower R ⊗ V^{⊗ (n - i - 2)} ≤ V^{⊗ n}`. -/
def relSubmodule (R : Submodule k (V ⊗[k] V)) (n i : ℕ) : Submodule k (TensorPower k n V) :=
  if hi : i + 2 ≤ n then
    (LinearMap.range (mapIncl (⊤ : Submodule k (TensorPower k i V))
      (LinearMap.range (mapIncl (relTensorPower R)
        (⊤ : Submodule k (TensorPower k (n - i - 2) V)))))).comap
      (tensorSplitThreeEquiv k V n i hi).toLinearMap
  else ⊤

/-- When `i + 2 ≤ n`, `relSubmodule R n i` is the image of `⊤ ⊗ relTensorPower R ⊗ ⊤` along
`(tensorSplitThreeEquiv k V n i hi).symm`. -/
theorem relSubmodule_of_le (R : Submodule k (V ⊗[k] V)) {n i : ℕ} (hi : i + 2 ≤ n) :
    relSubmodule R n i = (LinearMap.range (mapIncl (⊤ : Submodule k (TensorPower k i V))
      (LinearMap.range (mapIncl (relTensorPower R)
        (⊤ : Submodule k (TensorPower k (n - i - 2) V)))))).map
      (tensorSplitThreeEquiv k V n i hi).symm.toLinearMap := by
  simp only [relSubmodule, hi, ↓reduceDIte]
  rw [← Submodule.comap_equiv_eq_map_symm]

/-- When `n < i + 2`, `relSubmodule R n i` is `⊤`. -/
theorem relSubmodule_of_lt (R : Submodule k (V ⊗[k] V)) {n i : ℕ} (hi : n < i + 2) :
    relSubmodule R n i = ⊤ := by
  simp [relSubmodule, show ¬(i + 2 ≤ n) by omega]

private theorem range_mapIncl_le_iff {M₁ M₂ N : Type*} [AddCommGroup M₁] [Module k M₁]
    [AddCommGroup M₂] [Module k M₂] [AddCommGroup N] [Module k N] (A : Submodule k M₁)
    (B : Submodule k M₂) (f : M₁ ⊗[k] M₂ →ₗ[k] N) (P : Submodule k N) :
    (LinearMap.range (mapIncl A B)).map f ≤ P ↔ ∀ x ∈ A, ∀ y ∈ B, f (x ⊗ₜ[k] y) ∈ P := by
  refine ⟨fun h x hx y hy ↦ h ⟨x ⊗ₜ[k] y, ⟨⟨x, hx⟩ ⊗ₜ ⟨y, hy⟩, rfl⟩, rfl⟩, fun h ↦ ?_⟩
  rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩; induction z using TensorProduct.inductionOn with
  | tmul x y => exact h x.1 x.2 y.1 y.2
  | add _ _ h₁ h₂ => rw [map_add, map_add]; exact P.add_mem h₁ h₂

/-- Inclusion out of `relSubmodule R n i` (`i + 2 ≤ n`) reduces to triple pure tensors. -/
theorem relSubmodule_le_iff (R : Submodule k (V ⊗[k] V)) {n i : ℕ} (hi : i + 2 ≤ n)
    (P : Submodule k (TensorPower k n V)) :
    relSubmodule R n i ≤ P ↔
      ∀ (a : TensorPower k i V) (r : TensorPower k 2 V), r ∈ relTensorPower R →
        ∀ (b : TensorPower k (n - i - 2) V),
          (tensorSplitThreeEquiv k V n i hi).symm (a ⊗ₜ[k] (r ⊗ₜ[k] b)) ∈ P := by
  rw [relSubmodule_of_le R hi, range_mapIncl_le_iff]
  exact ⟨fun h a r hr b ↦ h a trivial _ ⟨⟨r, hr⟩ ⊗ₜ ⟨b, trivial⟩, rfl⟩, fun h a _ w₂ hw₂ ↦
    (range_mapIncl_le_iff (relTensorPower R) ⊤ ((tensorSplitThreeEquiv k V n i hi).symm.toLinearMap
      ∘ₗ TensorProduct.mk k _ _ a) P).2 (fun r hr b _ ↦ h a r hr b) ⟨w₂, hw₂, rfl⟩⟩

private theorem tmul_mem_relSubmodule (R : Submodule k (V ⊗[k] V)) {n i : ℕ} (hi : i + 2 ≤ n)
    (a : TensorPower k i V) {r : TensorPower k 2 V} (hr : r ∈ relTensorPower R)
    (b : TensorPower k (n - i - 2) V) :
    (tensorSplitThreeEquiv k V n i hi).symm (a ⊗ₜ[k] (r ⊗ₜ[k] b)) ∈ relSubmodule R n i :=
  (relSubmodule_le_iff R hi (relSubmodule R n i)).1 le_rfl a r hr b

/-- Degree-`n` piece of the Koszul dual coalgebra `A^¡_n = ⋂ i, relSubmodule R n i`. -/
def dualCoalgebraPiece (R : Submodule k (V ⊗[k] V)) (n : ℕ) : Submodule k (TensorPower k n V) :=
  ⨅ i : Fin (n - 1), relSubmodule R n i.1

theorem dualCoalgebraPiece_eq_iInf (R : Submodule k (V ⊗[k] V)) (n : ℕ) :
    dualCoalgebraPiece R n = ⨅ i : Fin (n - 1), relSubmodule R n i.1 := by rfl

theorem mem_dualCoalgebraPiece_iff (R : Submodule k (V ⊗[k] V)) (n : ℕ) (x : TensorPower k n V) :
    x ∈ dualCoalgebraPiece R n ↔ ∀ i : Fin (n - 1), x ∈ relSubmodule R n i.1 := by
  simp [dualCoalgebraPiece]

@[simp]
theorem dualCoalgebraPiece_zero (R : Submodule k (V ⊗[k] V)) : dualCoalgebraPiece R 0 = ⊤ := by
  simp [dualCoalgebraPiece]

@[simp]
theorem dualCoalgebraPiece_one (R : Submodule k (V ⊗[k] V)) : dualCoalgebraPiece R 1 = ⊤ := by
  simp [dualCoalgebraPiece]

@[simp]
theorem dualCoalgebraPiece_two_eq (R : Submodule k (V ⊗[k] V)) :
    dualCoalgebraPiece R 2 = relTensorPower R := by
  refine le_antisymm ?_ ?_
  · intro x hx
    refine (relSubmodule_le_iff R (by omega : 0 + 2 ≤ 2) (relTensorPower R)).2 (fun a r hr b ↦ ?_)
      ((mem_dualCoalgebraPiece_iff R 2 x).1 hx ⟨0, by omega⟩)
    obtain ⟨c, rfl⟩ := TensorPower.algebraMap₀.surjective a
    obtain ⟨d, rfl⟩ := TensorPower.algebraMap₀.surjective b
    have heq : (tensorSplitThreeEquiv k V 2 0 (by omega)).symm
        (TensorPower.algebraMap₀ c ⊗ₜ[k] (r ⊗ₜ[k] TensorPower.algebraMap₀ d)) = c • d • r :=
      toTensorAlgebra_injective 2 (by
        rw [tensorSplitThreeEquiv_symm_tmul, toTensorAlgebra_cast, toTensorAlgebra_mulEquiv,
          toTensorAlgebra_mulEquiv, toTensorAlgebra_algebraMap₀, toTensorAlgebra_algebraMap₀,
          Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        simp [smul_comm d])
    rw [heq]; exact (relTensorPower R).smul_mem c ((relTensorPower R).smul_mem d hr)
  · intro r hr; rw [mem_dualCoalgebraPiece_iff]; intro i
    rw [show i = ⟨0, by omega⟩ from Fin.ext (by omega)]
    have heq : (tensorSplitThreeEquiv k V 2 0 (by omega)).symm
        (TensorPower.algebraMap₀ (1 : k) ⊗ₜ[k] (r ⊗ₜ[k] TensorPower.algebraMap₀ (1 : k))) = r :=
      toTensorAlgebra_injective 2 (by
        rw [tensorSplitThreeEquiv_symm_tmul, toTensorAlgebra_cast, toTensorAlgebra_mulEquiv,
          toTensorAlgebra_mulEquiv, toTensorAlgebra_algebraMap₀]; simp)
    rw [← heq]; exact tmul_mem_relSubmodule R (by omega) _ hr _

/-- Casting along `m = n` preserves membership in `dualCoalgebraPiece R`. -/
theorem cast_mem_dualCoalgebraPiece (R : Submodule k (V ⊗[k] V)) {m n : ℕ} (h : m = n)
    {x : TensorPower k m V} (hx : x ∈ dualCoalgebraPiece R m) :
    TensorPower.cast k V h x ∈ dualCoalgebraPiece R n := by subst h; simpa using hx

private theorem tensorPowerProjection_toTensorAlgebra (n m : ℕ) (a : TensorPower k m V) :
    TensorAlgebra.tensorPowerProjection n (TensorPower.toTensorAlgebra a) =
      if h : m = n then TensorPower.cast k V h a else 0 :=
  PiTensorProduct.induction_on a (fun _ _ ↦ by
    rw [map_smul, TensorPower.toTensorAlgebra_tprod, map_smul,
      TensorAlgebra.tensorPowerProjection_tprod]
    split_ifs with h <;> [subst h; skip] <;> simp) fun _ _ h₁ h₂ ↦ by
    simp only [map_add, h₁, h₂]; split_ifs <;> simp

/-- Characterization of `(quadraticIdeal R).asIdeal` in homogeneous degree `n`. -/
theorem mem_quadraticIdeal_toTensorAlgebra_iff (R : Submodule k (V ⊗[k] V)) (n : ℕ)
    (x : TensorPower k n V) :
    TensorPower.toTensorAlgebra x ∈ (quadraticIdeal R).asIdeal ↔
      x ∈ ⨆ i : Fin (n - 1), relSubmodule R n i.1 := by
  classical
  let G := tensorAlgebraPiece (degOneGrading k V)
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [← show TensorAlgebra.tensorPowerProjection n (TensorPower.toTensorAlgebra x) = x from
      LinearMap.congr_fun (TensorAlgebra.tensorPowerProjection_comp_toTensorAlgebra n) x]
    rw [quadraticIdeal_eq_span_relTensorPower] at hx
    refine AddSubgroup.closure_induction
      (p := fun w _ ↦ TensorAlgebra.tensorPowerProjection n w ∈ ⨆ i : Fin (n - 1),
        relSubmodule R n i.1) (fun z hz ↦ ?_) (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ (map_add (TensorAlgebra.tensorPowerProjection (R := k) (M := V) n)
        _ _).symm ▸ Submodule.add_mem _ h₁ h₂)
      (fun _ _ h ↦ (map_neg (TensorAlgebra.tensorPowerProjection (R := k) (M := V) n) _).symm ▸
        Submodule.neg_mem _ h)
      (TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure.1 (TwoSidedIdeal.mem_asIdeal.1 hx))
    rcases hz with ⟨_, ⟨u, _, _, ⟨r, hr, rfl⟩, rfl⟩, v, _, rfl⟩
    have hpart (y : TensorAlgebra k V) (d : ℕ) :
        ∃ a : TensorPower k d V, TensorPower.toTensorAlgebra a = (DirectSum.decompose G y d :
          TensorAlgebra k V) :=
            (tensorAlgebraPiece_degOne_natCast d).le (DirectSum.decompose G y d).2
    choose a ha using hpart u; choose b hb using hpart v
    rw [← DirectSum.sum_support_decompose G u, ← DirectSum.sum_support_decompose G v]
    simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
    refine Submodule.sum_mem _ fun iv _ ↦ Submodule.sum_mem _ fun iu _ ↦ ?_
    rcases lt_or_ge iv 0 with hiv | hiv
    · have hbot : (DirectSum.decompose G v iv : TensorAlgebra k V) = 0 :=
        (Submodule.mem_bot k).1
          ((tensorAlgebraPiece_degOne_neg hiv).le (DirectSum.decompose G v iv).2)
      simp [hbot]
    · rcases lt_or_ge iu 0 with hiu | hiu
      · have hbot : (DirectSum.decompose G u iu : TensorAlgebra k V) = 0 :=
          (Submodule.mem_bot k).1
            ((tensorAlgebraPiece_degOne_neg hiu).le (DirectSum.decompose G u iu).2)
        simp [hbot]
      · lift iv to ℕ using hiv; lift iu to ℕ using hiu
        rw [← ha iu, ← hb iv, mul_assoc, ← toTensorAlgebra_mulEquiv, ← toTensorAlgebra_mulEquiv,
          tensorPowerProjection_toTensorAlgebra]
        split_ifs with hdeg
        · refine Submodule.mem_iSup_of_mem ⟨iu, by omega⟩ ?_
          convert tmul_mem_relSubmodule R (by omega) (a iu) hr
            (TensorPower.cast k V (by omega : iv = n - iu - 2) (b iv)) using 1
          apply toTensorAlgebra_injective n
          simp [tensorSplitThreeEquiv_symm_tmul, toTensorAlgebra_cast, toTensorAlgebra_mulEquiv]
        · exact Submodule.zero_mem _
  · let P : Submodule k (TensorPower k n V) :=
      Submodule.comap TensorPower.toTensorAlgebra ((quadraticIdeal R).asIdeal.restrictScalars k)
    refine (iSup_le (fun i ↦ (relSubmodule_le_iff R (by omega : i.1 + 2 ≤ n) P).2
      fun a r hr b ↦ ?_) : ⨆ i : Fin (n - 1), relSubmodule R n i.1 ≤ P) hx
    rw [Submodule.mem_comap, Submodule.restrictScalars_mem, tensorSplitThreeEquiv_symm_tmul,
      toTensorAlgebra_cast, toTensorAlgebra_mulEquiv, toTensorAlgebra_mulEquiv]
    have hmem : TensorPower.toTensorAlgebra r ∈ (quadraticIdeal R).asIdeal := by
      rw [← tensorSquareToTensorAlgebra_tensorPowerTwoEquiv]
      exact GradedAlgebra.tensorSquare_mem_quadraticIdeal hr
    exact (quadraticIdeal R).mul_mem_left _ _ ((quadraticIdeal R).mul_mem_right _ _ hmem)

/-- Kernel of `tensorPowerToQuadraticQuotientPiece R n` is the sum of `relSubmodule R n i`. -/
theorem ker_tensorPowerToQuadraticQuotientPiece (R : Submodule k (V ⊗[k] V)) (n : ℕ) :
    LinearMap.ker (tensorPowerToQuadraticQuotientPiece R n) =
      ⨆ i : Fin (n - 1), relSubmodule R n i.1 := by
  ext x; rw [LinearMap.mem_ker, Subtype.ext_iff, coe_tensorPowerToQuadraticQuotientPiece]
  exact (Ideal.Quotient.eq_zero_iff_mem).trans (mem_quadraticIdeal_toTensorAlgebra_iff R n x)

end DualCoalgebraGeneral

section DualCoalgebraField

open TensorProduct (assoc mapIncl tmul_add add_tmul smul_tmul smul_tmul' tmul_smul)

variable {k : Type uK} {V : Type uV} [Field k] [AddCommGroup V] [Module k V]

private theorem iInf_fin_succ {α : Type*} [CompleteLattice α] {m : ℕ} (f : Fin (m + 1) → α) :
    (⨅ i, f i) = f 0 ⊓ ⨅ i : Fin m, f i.succ :=
  le_antisymm (le_inf (iInf_le _ 0) (le_iInf fun i ↦ iInf_le _ i.succ))
    (le_iInf (Fin.cases inf_le_left fun i ↦ inf_le_right.trans (iInf_le _ i)))

private theorem range_mapIncl_iInf_fin {M N : Type*} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] :
    ∀ (m : ℕ) (P : Fin m → Submodule k M) (Q : Fin m → Submodule k N),
      LinearMap.range (mapIncl (⨅ i, P i) (⨅ i, Q i)) = ⨅ i, LinearMap.range (mapIncl (P i) (Q i))
  | 0, _, _ => by rw [iInf_of_empty, iInf_of_empty, Submodule.range_mapIncl_top_top, iInf_of_empty]
  | m + 1, P, Q => by
    rw [iInf_fin_succ P, iInf_fin_succ Q, Submodule.range_mapIncl_inf,
      range_mapIncl_iInf_fin m (fun i ↦ P i.succ) (fun i ↦ Q i.succ), iInf_fin_succ]

private theorem mulEquiv_tensorSplit_left {a b : ℕ} (i : Fin (a - 1)) (u₁ : TensorPower k i.1 V)
    (r : TensorPower k 2 V) (w₁ : TensorPower k (a - i.1 - 2) V) (w₂ : TensorPower k b V) :
    mulE (a := a) (b := b) (((tensorSplitThreeEquiv k V a i.1 (by omega)).symm
        (u₁ ⊗ₜ[k] (r ⊗ₜ[k] w₁))) ⊗ₜ[k] w₂) =
      (tensorSplitThreeEquiv k V (a + b) i.1 (by omega)).symm (u₁ ⊗ₜ[k] (r ⊗ₜ[k]
        TensorPower.cast k V (by omega : a - i.1 - 2 + b =
          a + b - i.1 - 2) (mulE (w₁ ⊗ₜ[k] w₂)))) :=
  toTensorAlgebra_injective (a + b) (by
    simp [tensorSplitThreeEquiv_symm_tmul, toTensorAlgebra_cast, toTensorAlgebra_mulEquiv,
      mul_assoc])

private theorem mulEquiv_tensorSplit_right {a b : ℕ} (j : Fin (b - 1)) (w₁ : TensorPower k a V)
    (w₂ : TensorPower k j.1 V) (r : TensorPower k 2 V) (w₃ : TensorPower k (a + b - (a +
      j.1) - 2) V) :
    mulE (a := a) (b := b) (w₁ ⊗ₜ[k] ((tensorSplitThreeEquiv k V b j.1 (by omega)).symm
        (w₂ ⊗ₜ[k] (r ⊗ₜ[k] TensorPower.cast k V (by omega : a + b - (a + j.1) - 2 = b - j.1 - 2)
          w₃)))) =
      (tensorSplitThreeEquiv k V (a + b) (a + j.1) (by omega)).symm
        (mulE (w₁ ⊗ₜ[k] w₂) ⊗ₜ[k] (r ⊗ₜ[k] w₃)) :=
  toTensorAlgebra_injective (a + b) (by
    simp [tensorSplitThreeEquiv_symm_tmul, toTensorAlgebra_cast, toTensorAlgebra_mulEquiv,
      mul_assoc])

private theorem map_mulEquiv_range_mapIncl_relSubmodule_left (R : Submodule k (V ⊗[k] V))
    {a b : ℕ} (i : Fin (a - 1)) :
    (LinearMap.range (mapIncl (relSubmodule R a i.1) (⊤ : Submodule k (TensorPower k b V)))).map
        (mulE (a := a) (b := b)).toLinearMap = relSubmodule R (a + b) i.1 := by
  let e := (mulE (a := a - i.1 - 2) (b := b)).trans
    (TensorPower.cast k V (by omega : a - i.1 - 2 + b = a + b - i.1 - 2))
  refine le_antisymm ?_ ((relSubmodule_le_iff R (by omega) _).2 fun u₁ r hr w₃ ↦ ?_)
  · rw [range_mapIncl_le_iff]; intro x hx y _
    let P : Submodule k (TensorPower k a V) := (relSubmodule R (a + b) i.1).comap
      ((mulE (a := a) (b := b)).toLinearMap ∘ₗ (TensorProduct.mk k _ _).flip y)
    refine Submodule.mem_comap.1 (((relSubmodule_le_iff R (by omega : i.1 + 2 ≤ a) P).2
      fun u₁ r hr w₁ ↦ ?_) hx)
    change mulE (_ ⊗ₜ[k] y) ∈ relSubmodule R (a + b) i.1
    rw [mulEquiv_tensorSplit_left i u₁ r w₁ y]; exact tmul_mem_relSubmodule R (by omega) u₁ hr _
  · obtain ⟨z, rfl⟩ := e.surjective w₃
    induction z using TensorProduct.inductionOn with
    | tmul w₁ w₂ =>
      change (tensorSplitThreeEquiv k V (a + b) i.1 (by omega)).symm (u₁ ⊗ₜ[k] (r ⊗ₜ[k]
        TensorPower.cast k V _ (mulE (w₁ ⊗ₜ[k] w₂)))) ∈ _
      rw [← mulEquiv_tensorSplit_left i u₁ r w₁ w₂]
      exact ⟨_, ⟨⟨_, tmul_mem_relSubmodule R (by omega) u₁ hr w₁⟩ ⊗ₜ ⟨w₂, trivial⟩, rfl⟩, rfl⟩
    | add _ _ h₁ h₂ => simp only [tmul_add, map_add] at h₁ h₂ ⊢; exact add_mem h₁ h₂

private theorem map_mulEquiv_range_mapIncl_relSubmodule_right (R : Submodule k (V ⊗[k] V))
    {a b : ℕ} (j : Fin (b - 1)) :
    (LinearMap.range (mapIncl (⊤ : Submodule k (TensorPower k a V)) (relSubmodule R b j.1))).map
        (mulE (a := a) (b := b)).toLinearMap = relSubmodule R (a + b) (a + j.1) := by
  let cR := TensorPower.cast k V (by omega : a + b - (a + j.1) - 2 = b - j.1 - 2)
  refine le_antisymm ?_ ((relSubmodule_le_iff R (by omega) _).2 fun u₁ r hr w₃ ↦ ?_)
  · rw [range_mapIncl_le_iff]; intro w₁ _ y hy
    let P : Submodule k (TensorPower k b V) := (relSubmodule R (a + b) (a + j.1)).comap
      ((mulE (a := a) (b := b)).toLinearMap ∘ₗ TensorProduct.mk k _ _ w₁)
    refine Submodule.mem_comap.1 (((relSubmodule_le_iff R (by omega : j.1 + 2 ≤ b) P).2
      fun w₂ r hr v ↦ ?_) hy)
    change mulE (w₁ ⊗ₜ[k] _) ∈ relSubmodule R (a + b) (a + j.1)
    obtain ⟨v', rfl⟩ := cR.surjective v
    rw [mulEquiv_tensorSplit_right j w₁ w₂ r v']; exact tmul_mem_relSubmodule R (by omega) _ hr v'
  · obtain ⟨y, rfl⟩ := (mulE (a := a) (b := j.1)).surjective u₁
    induction y using TensorProduct.inductionOn with
    | tmul w₁ w₂ =>
      rw [← mulEquiv_tensorSplit_right j w₁ w₂ r w₃]
      exact ⟨_, ⟨⟨w₁, trivial⟩ ⊗ₜ ⟨_, tmul_mem_relSubmodule R (by omega) w₂ hr (cR w₃)⟩, rfl⟩, rfl⟩
    | add _ _ h₁ h₂ => simp only [add_tmul, map_add] at h₁ h₂ ⊢; exact add_mem h₁ h₂

/-- Splitting an element of `dualCoalgebraPiece R (a + b)` lands in
`dualCoalgebraPiece R a ⊗[k] dualCoalgebraPiece R b`. -/
theorem dualCoalgebraPiece_split_mem (R : Submodule k (V ⊗[k] V)) (a b : ℕ)
    (x : dualCoalgebraPiece R (a + b)) :
    (TensorPower.mulEquiv (R := k) (M := V) (n := a) (m := b)).symm x.1 ∈
      LinearMap.range (mapIncl (dualCoalgebraPiece R a) (dualCoalgebraPiece R b)) := by
  rw [← inf_top_eq (dualCoalgebraPiece R a), ← top_inf_eq (dualCoalgebraPiece R b),
    Submodule.range_mapIncl_inf]
  refine ⟨?_, ?_⟩
  · rw [dualCoalgebraPiece_eq_iInf, show (⊤ : Submodule k (TensorPower k b V)) =
        ⨅ _ : Fin (a - 1), ⊤ from iInf_top.symm, range_mapIncl_iInf_fin]
    exact (Submodule.mem_iInf _).2 fun i ↦ by
      rw [← Submodule.mem_map_equiv, map_mulEquiv_range_mapIncl_relSubmodule_left R i]
      exact (mem_dualCoalgebraPiece_iff R (a + b) x.1).1 x.2 ⟨i.1, by omega⟩
  · rw [dualCoalgebraPiece_eq_iInf, show (⊤ : Submodule k (TensorPower k a V)) =
        ⨅ _ : Fin (b - 1), ⊤ from iInf_top.symm, range_mapIncl_iInf_fin]
    exact (Submodule.mem_iInf _).2 fun j ↦ by
      rw [← Submodule.mem_map_equiv, map_mulEquiv_range_mapIncl_relSubmodule_right R j]
      exact (mem_dualCoalgebraPiece_iff R (a + b) x.1).1 x.2 ⟨a + j.1, by omega⟩

/-- Coalgebra comultiplication `A^¡_{a+b} →ₗ[k] A^¡_a ⊗[k] A^¡_b`. -/
def dualCoalgebraComul (R : Submodule k (V ⊗[k] V)) (a b : ℕ) :
    dualCoalgebraPiece R (a + b) →ₗ[k] dualCoalgebraPiece R a ⊗[k] dualCoalgebraPiece R b :=
  (LinearEquiv.ofInjective _ (Module.Flat.tensorProduct_mapIncl_injective_of_right
    (dualCoalgebraPiece R a) (dualCoalgebraPiece R b))).symm.toLinearMap.comp
    (((mulE (a := a) (b := b)).symm.toLinearMap.comp
      (dualCoalgebraPiece R (a + b)).subtype).codRestrict _ (dualCoalgebraPiece_split_mem R a b))

/-- Applying `mapIncl` after `dualCoalgebraComul R a b` recovers `(TensorPower.mulEquiv).symm`. -/
theorem mapIncl_dualCoalgebraComul (R : Submodule k (V ⊗[k] V)) (a b : ℕ)
    (x : dualCoalgebraPiece R (a + b)) :
    mapIncl (dualCoalgebraPiece R a) (dualCoalgebraPiece R b) (dualCoalgebraComul R a b x) =
      (TensorPower.mulEquiv (R := k) (M := V) (n := a) (m := b)).symm x.1 :=
  Subtype.ext_iff.1 ((LinearEquiv.ofInjective _
    (Module.Flat.tensorProduct_mapIncl_injective_of_right (dualCoalgebraPiece R a)
      (dualCoalgebraPiece R b))).apply_symm_apply ⟨_, dualCoalgebraPiece_split_mem R a b x⟩)

/-- Coassociativity of `dualCoalgebraComul`. -/
theorem dualCoalgebraComul_coassoc (R : Submodule k (V ⊗[k] V)) (a b c : ℕ)
    (x : dualCoalgebraPiece R (a + b + c)) :
    (assoc k (dualCoalgebraPiece R a) (dualCoalgebraPiece R b) (dualCoalgebraPiece R c))
        (TensorProduct.map (dualCoalgebraComul R a b) LinearMap.id
          (dualCoalgebraComul R (a + b) c x)) =
      TensorProduct.map LinearMap.id (dualCoalgebraComul R b c)
        (dualCoalgebraComul R a (b + c)
          ⟨TensorPower.cast k V (Nat.add_assoc a b c) x.1,
            cast_mem_dualCoalgebraPiece R (Nat.add_assoc a b c) x.2⟩) := by
  let L := TensorProduct.map (dualCoalgebraPiece R a).subtype
    (mapIncl (dualCoalgebraPiece R b) (dualCoalgebraPiece R c))
  apply TensorProduct.map_injective_of_flat_flat _ _ (Submodule.subtype_injective _)
    (Module.Flat.tensorProduct_mapIncl_injective_of_right _ _)
  have hL : L.comp ((assoc k _ _ _).toLinearMap.comp
        (TensorProduct.map (dualCoalgebraComul R a b) LinearMap.id)) =
      (assoc k (TensorPower k a V) (TensorPower k b V) (TensorPower k c V)).toLinearMap.comp
        ((TensorProduct.map (mulE (a := a) (b := b)).symm.toLinearMap LinearMap.id).comp
          (mapIncl _ _)) := by
    refine TensorProduct.ext' fun y z ↦ ?_
    have hly := LinearMap.congr_fun (show L.comp ((assoc k (dualCoalgebraPiece R a)
        (dualCoalgebraPiece R b) (dualCoalgebraPiece R c)).toLinearMap.comp
        ((TensorProduct.mk k _ _).flip z)) = (assoc k (TensorPower k a V) (TensorPower k b V)
        (TensorPower k c V)).toLinearMap.comp (((TensorProduct.mk k _ _).flip z.1).comp
        (mapIncl _ _)) from TensorProduct.ext' fun _ _ ↦ rfl) (dualCoalgebraComul R a b y)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
      LinearMap.id_apply, LinearMap.flip_apply, TensorProduct.mk_apply] at hly ⊢
    rw [hly, mapIncl_dualCoalgebraComul]; rfl
  have hR : L.comp (TensorProduct.map LinearMap.id (dualCoalgebraComul R b c)) =
      (TensorProduct.map LinearMap.id (mulE (a := b) (b := c)).symm.toLinearMap).comp
        (mapIncl _ _) := TensorProduct.ext' fun y z ↦ by
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply, L]
    rw [mapIncl_dualCoalgebraComul]; rfl
  change (L.comp ((assoc k _ _ _).toLinearMap.comp
      (TensorProduct.map (dualCoalgebraComul R a b) LinearMap.id)))
      (dualCoalgebraComul R (a + b) c x) =
    (L.comp (TensorProduct.map LinearMap.id (dualCoalgebraComul R b c))) _
  rw [hL, hR, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    mapIncl_dualCoalgebraComul, mapIncl_dualCoalgebraComul]
  exact TensorPower.mulEquiv_symm_assoc k V a b c x.1

theorem dualRevPairing_cast {m n : ℕ} (h : m = n)
    (φ : TensorPower k m (Module.Dual k V)) (v : TensorPower k m V) :
    dualRevPairing k V n (TensorPower.cast k (Module.Dual k V) h φ) (TensorPower.cast k V h v) =
      dualRevPairing k V m φ v := by subst h; simp

theorem dualRevPairing_mulEquiv {a b : ℕ} (φ₁ : TensorPower k a (Module.Dual k V))
    (φ₂ : TensorPower k b (Module.Dual k V)) (v₁ : TensorPower k b V) (v₂ : TensorPower k a V) :
    dualRevPairing k V (a + b) (TensorPower.mulEquiv (φ₁ ⊗ₜ[k] φ₂))
        (TensorPower.cast k V (Nat.add_comm b a)
          (TensorPower.mulEquiv (R := k) (M := V) (n := b) (m := a) (v₁ ⊗ₜ[k] v₂))) =
      dualRevPairing k V a φ₁ v₂ * dualRevPairing k V b φ₂ v₁ :=
  PiTensorProduct.induction_on φ₁ (fun _ _ ↦ PiTensorProduct.induction_on φ₂ (fun _ _ ↦
    PiTensorProduct.induction_on v₁ (fun _ _ ↦ PiTensorProduct.induction_on v₂ (fun _ _ ↦ by
      simp only [smul_tmul, tmul_smul, map_smul, LinearMap.smul_apply, ← TensorPower.gMul_def,
        TensorPower.tprod_mul_tprod, TensorPower.cast_tprod, smul_eq_mul, dualRevPairing_tprod,
        Fin.prod_univ_add]
      have h1 i : Fin.cast (Nat.add_comm b a).symm (Fin.castAdd b i).rev = Fin.natAdd b i.rev :=
        Fin.ext (by simp [Fin.rev]; omega)
      have h2 j : Fin.cast (Nat.add_comm b a).symm (Fin.natAdd a j).rev = Fin.castAdd a j.rev :=
        Fin.ext (by simp [Fin.rev]; omega)
      simp only [Function.comp_def, h1, h2, Fin.append_left, Fin.append_right]; ring)
      fun _ _ hx hy ↦ by simp only [tmul_add, map_add, hx, hy, add_mul])
      fun _ _ hx hy ↦ by simp only [add_tmul, map_add, hx, hy, mul_add])
      fun _ _ hx hy ↦ by simp only [tmul_add, map_add, LinearMap.add_apply, hx, hy, mul_add])
      fun _ _ hx hy ↦ by simp only [add_tmul, map_add, LinearMap.add_apply, hx, hy, add_mul]

/-- Orthogonal vanishing under `dualRevPairing k V n` between `relSubmodule (dualRel R) n i` and
`relSubmodule R n (n - 2 - i)`. -/
theorem dualRevPairing_relSubmodule_eq_zero (R : Submodule k (V ⊗[k] V)) (n : ℕ) (i : Fin (n - 1))
    {y : TensorPower k n (Module.Dual k V)} (hy : y ∈ relSubmodule (dualRel R) n i.1)
    {x : TensorPower k n V} (hx : x ∈ relSubmodule R n (n - 2 - i.1)) :
    dualRevPairing k V n y x = 0 := by
  have hi := i.isLt
  let P : Submodule k (TensorPower k n (Module.Dual k V)) :=
    { carrier := {y' | ∀ x' ∈ relSubmodule R n (n - 2 - i.1), dualRevPairing k V n y' x' = 0}
      add_mem' := fun hu hv z hz ↦ by simp [hu z hz, hv z hz]
      zero_mem' := fun _ _ ↦ by simp, smul_mem' := fun _ _ hu z hz ↦ by simp [hu z hz] }
  refine ((relSubmodule_le_iff (dualRel R) (n := n) (i := i.1) (by omega) P).2
    fun φ₁ φ₂ hφ₂ φ₃ ↦ ?_) hy x hx
  change relSubmodule R n (n - 2 - i.1) ≤ LinearMap.ker (dualRevPairing k V n _)
  refine (relSubmodule_le_iff R (n := n) (i := n - 2 - i.1) (by omega) _).2
    fun v₁ v₂ hv₂ v₃ ↦ LinearMap.mem_ker.2 ?_
  let v₁' := TensorPower.cast k V (by omega : n - 2 - i.1 = n - i.1 - 2) v₁
  let v₃' := TensorPower.cast k V (by omega : n - (n - 2 - i.1) - 2 = i.1) v₃
  let v₁₂ := TensorPower.cast k V (Nat.add_comm (n - i.1 - 2) 2) (mulE (v₁' ⊗ₜ[k] v₂))
  have hR : (tensorSplitThreeEquiv k V n (n - 2 - i.1) (by omega)).symm
        (v₁ ⊗ₜ[k] (v₂ ⊗ₜ[k] v₃)) =
      TensorPower.cast k V (by omega : i.1 + (2 + (n - i.1 - 2)) = n)
        (TensorPower.cast k V (Nat.add_comm (2 + (n - i.1 - 2)) i.1) (mulE (v₁₂ ⊗ₜ[k] v₃'))) :=
    toTensorAlgebra_injective n (by
      simp [tensorSplitThreeEquiv_symm_tmul, v₁₂, v₁', v₃', toTensorAlgebra_cast,
        toTensorAlgebra_mulEquiv, mul_assoc])
  rw [tensorSplitThreeEquiv_symm_tmul, hR, dualRevPairing_cast, dualRevPairing_mulEquiv]
  change dualRevPairing k V i.1 φ₁ v₃' *
      dualRevPairing k V (2 + (n - i.1 - 2)) (mulE (φ₂ ⊗ₜ[k] φ₃)) v₁₂ = 0
  rw [show v₁₂ = TensorPower.cast k V (Nat.add_comm (n - i.1 - 2) 2) (mulE (v₁' ⊗ₜ[k] v₂)) from rfl,
    dualRevPairing_mulEquiv]
  have h0 : dualRevPairing k V 2 φ₂ v₂ = 0 := by
    rw [relTensorPower_dualRel, Submodule.mem_comap, Submodule.mem_dualAnnihilator] at hφ₂
    exact hφ₂ v₂ hv₂
  rw [h0, zero_mul, mul_zero]

end DualCoalgebraField

section DualCoalgebraFinite

variable {k : Type uK} {V : Type uV} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Finite dimension of `relSubmodule R n j` when `j + 2 ≤ n`. -/
theorem finrank_relSubmodule {W : Type*} [AddCommGroup W] [Module k W]
    (R : Submodule k (W ⊗[k] W)) {n j : ℕ} (hj : j + 2 ≤ n) :
    Module.finrank k (relSubmodule R n j) = Module.finrank k W ^ (n - 2) * Module.finrank k R := by
  have hR : Module.finrank k (relTensorPower R) = Module.finrank k R := by
    rw [relTensorPower_eq_map]
    exact (Submodule.equivMapOfInjective (tensorPowerTwoEquiv k W).symm.toLinearMap
      (tensorPowerTwoEquiv k W).symm.injective R).finrank_eq.symm
  rw [relSubmodule_of_le R hj, ← (Submodule.equivMapOfInjective _
      (tensorSplitThreeEquiv k W n j hj).symm.injective _).finrank_eq,
    Submodule.finrank_range_mapIncl, finrank_top, Submodule.finrank_range_mapIncl, finrank_top,
    TensorPower.finrank_eq, TensorPower.finrank_eq, hR, mul_left_comm, ← pow_add,
    show j + (n - j - 2) = n - 2 by omega, mul_comm]

/-- Orthogonal complement duality between `relSubmodule (dualRel R) n i` and
`relSubmodule R n (n - 2 - i)` under `revCoPairingEquiv k V n`. -/
theorem revCoPairingEquiv_mem_dualAnnihilator_relSubmodule (R : Submodule k (V ⊗[k] V))
    (n : ℕ) (i : Fin (n - 1)) (x : TensorPower k n V) :
    revCoPairingEquiv k V n x ∈ (relSubmodule (dualRel R) n i.1).dualAnnihilator ↔
      x ∈ relSubmodule R n (n - 2 - i.1) := by
  have hle : relSubmodule R n (n - 2 - i.1) ≤
      (relSubmodule (dualRel R) n i.1).dualAnnihilator.comap
        (revCoPairingEquiv k V n).toLinearMap := fun _ hz ↦
    (Submodule.mem_dualAnnihilator _).2 fun y hy ↦ by
      change revCoPairingEquiv k V n _ y = 0
      rw [revCoPairingEquiv_apply]
      exact dualRevPairing_relSubmodule_eq_zero R n i hy hz
  have hfin : Module.finrank k (relSubmodule R n (n - 2 - i.1)) =
      Module.finrank k ((relSubmodule (dualRel R) n i.1).dualAnnihilator.comap
        (revCoPairingEquiv k V n).toLinearMap) := by
    let e2 := dualRevPairingEquiv k V 2
    have hR : Module.finrank k (relTensorPower R) = Module.finrank k R := by
      rw [relTensorPower_eq_map]
      exact (Submodule.equivMapOfInjective (tensorPowerTwoEquiv k V).symm.toLinearMap
        (tensorPowerTwoEquiv k V).symm.injective R).finrank_eq.symm
    have hDR : Module.finrank k (relTensorPower (dualRel R)) = Module.finrank k (dualRel R) := by
      rw [relTensorPower_eq_map]
      exact (Submodule.equivMapOfInjective
        (tensorPowerTwoEquiv k (Module.Dual k V)).symm.toLinearMap
        (tensorPowerTwoEquiv k (Module.Dual k V)).symm.injective (dualRel R)).finrank_eq.symm
    have hdimDualRel : Module.finrank k (dualRel R) =
        Module.finrank k V ^ 2 - Module.finrank k R := by
      have hsub := Subspace.finrank_add_finrank_dualAnnihilator_eq (relTensorPower R)
      rw [TensorPower.finrank_eq, hR] at hsub
      have heq := (Submodule.equivMapOfInjective e2.symm.toLinearMap e2.symm.injective
        (relTensorPower R).dualAnnihilator).finrank_eq
      rw [← Submodule.comap_equiv_eq_map_symm,
        show (relTensorPower R).dualAnnihilator.comap e2.toLinearMap =
          relTensorPower (dualRel R) by
          rw [relTensorPower_dualRel]; ext φ; simp [e2, dualRevPairingEquiv_apply]] at heq
      rw [heq, hDR] at hsub; omega
    have hsub2 := Subspace.finrank_add_finrank_dualAnnihilator_eq (K := k)
      (V := TensorPower k n (Module.Dual k V)) (relSubmodule (dualRel R) n i.1)
    rw [TensorPower.finrank_eq, Subspace.dual_finrank_eq, finrank_relSubmodule (dualRel R)
      (by omega), Subspace.dual_finrank_eq, hdimDualRel] at hsub2
    have heq2 := (Submodule.equivMapOfInjective (revCoPairingEquiv k V n).symm.toLinearMap
      (revCoPairingEquiv k V n).symm.injective
      (relSubmodule (dualRel R) n i.1).dualAnnihilator).finrank_eq
    rw [Submodule.comap_equiv_eq_map_symm, ← heq2, finrank_relSubmodule R (by omega)]
    have hleN : Module.finrank k V ^ (n - 2) * Module.finrank k R ≤ Module.finrank k V ^ n := by
      rw [← show (n - 2) + 2 = n by have := i.isLt; omega, pow_add]
      have hleR := Submodule.finrank_le R; rw [Module.finrank_tensorProduct, ← sq] at hleR
      exact Nat.mul_le_mul_left _ hleR
    rw [Nat.mul_sub_left_distrib, ← pow_add, show n - 2 + 2 = n by have := i.isLt; omega] at hsub2
    omega
  exact (SetLike.ext_iff.1 (Submodule.eq_of_le_of_finrank_eq hle hfin) x).symm

/-- Canonical linear isomorphism
`dualCoalgebraPiece R n ≃ₗ[k] Module.Dual k (quadraticQuotientPiece (dualRel R) n)`. -/
def dualCoalgebraPieceEquivDual (R : Submodule k (V ⊗[k] V)) (n : ℕ) :
    dualCoalgebraPiece R n ≃ₗ[k] Module.Dual k (quadraticQuotientPiece (dualRel R) n) := by
  let q := tensorPowerToQuadraticQuotientPiece (dualRel R) n
  have hq_surj := tensorPowerToQuadraticQuotientPiece_surjective (dualRel R) n
  have hpiece : dualCoalgebraPiece R n = (LinearMap.ker q).dualAnnihilator.comap
      (revCoPairingEquiv k V n).toLinearMap := by
    rw [ker_tensorPowerToQuadraticQuotientPiece, Submodule.dualAnnihilator_iSup_eq]
    ext x; simp only [Submodule.mem_comap, Submodule.mem_iInf, LinearEquiv.coe_coe,
      mem_dualCoalgebraPiece_iff]
    refine ⟨fun hx i ↦ (revCoPairingEquiv_mem_dualAnnihilator_relSubmodule R n i x).2
      (hx ⟨n - 2 - i.1, by omega⟩), fun hx i ↦ ?_⟩
    have hrev := hx ⟨n - 2 - i.1, by omega⟩
    rwa [revCoPairingEquiv_mem_dualAnnihilator_relSubmodule R n ⟨n - 2 - i.1, by omega⟩ x,
      show n - 2 - (n - 2 - i.1) = i.1 by omega] at hrev
  let f : Module.Dual k (quadraticQuotientPiece (dualRel R) n) →ₗ[k] dualCoalgebraPiece R n :=
    ((revCoPairingEquiv k V n).symm.toLinearMap.comp q.dualMap).codRestrict _ fun ψ ↦ by
      rw [hpiece, Submodule.mem_comap, LinearEquiv.coe_coe, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, Submodule.mem_dualAnnihilator]
      exact fun y hy ↦ by rw [LinearMap.dualMap_apply, LinearMap.mem_ker.1 hy, map_zero]
  refine (LinearEquiv.ofBijective f ⟨fun _ _ h ↦ LinearMap.dualMap_injective_of_surjective
      hq_surj ((revCoPairingEquiv k V n).symm.injective (congrArg Subtype.val h)), fun x ↦ ?_⟩).symm
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id hq_surj
  refine ⟨(revCoPairingEquiv k V n x.1).comp s, Subtype.ext ((revCoPairingEquiv k V n).injective
    (LinearMap.ext fun y ↦ ?_))⟩
  have h0 : revCoPairingEquiv k V n x.1 (y - s (q y)) = 0 :=
    (Submodule.mem_dualAnnihilator _).1 ((SetLike.ext_iff.1 hpiece x.1).1 x.2) _ (by
      rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply q s, hs, LinearMap.id_apply,
        sub_self])
  change (revCoPairingEquiv k V n) ((revCoPairingEquiv k V n).symm (q.dualMap _)) y = _
  rw [LinearEquiv.apply_symm_apply, LinearMap.dualMap_apply]
  change revCoPairingEquiv k V n x.1 (s (q y)) = _; rw [map_sub, sub_eq_zero] at h0; exact h0.symm

@[simp]
theorem coe_dualCoalgebraPieceEquivDual_symm (R : Submodule k (V ⊗[k] V)) (n : ℕ)
    (ψ : Module.Dual k (quadraticQuotientPiece (dualRel R) n)) :
    ((dualCoalgebraPieceEquivDual R n).symm ψ : TensorPower k n V) =
      (revCoPairingEquiv k V n).symm
        ((tensorPowerToQuadraticQuotientPiece (dualRel R) n).dualMap ψ) := by
  rw [dualCoalgebraPieceEquivDual, LinearEquiv.symm_symm]
  rfl

@[simp]
theorem dualCoalgebraPieceEquivDual_apply_quot (R : Submodule k (V ⊗[k] V)) (n : ℕ)
    (x : dualCoalgebraPiece R n) (y : TensorPower k n (Module.Dual k V)) :
    dualCoalgebraPieceEquivDual R n x (tensorPowerToQuadraticQuotientPiece (dualRel R) n y) =
      dualRevPairing k V n y x.1 := by
  have hsym : ((dualCoalgebraPieceEquivDual R n).symm (dualCoalgebraPieceEquivDual R n x)).1 =
      x.1 :=
    congrArg Subtype.val ((dualCoalgebraPieceEquivDual R n).symm_apply_apply x)
  rw [coe_dualCoalgebraPieceEquivDual_symm] at hsym
  have hrev := congrArg (fun z ↦ revCoPairingEquiv k V n z y) hsym
  rw [LinearEquiv.apply_symm_apply, LinearMap.dualMap_apply, revCoPairingEquiv_apply] at hrev
  exact hrev

/-- Dimension equality
`finrank (dualCoalgebraPiece R n) = finrank (quadraticQuotientPiece (dualRel R) n)`. -/
theorem finrank_dualCoalgebraPiece_eq (R : Submodule k (V ⊗[k] V)) (n : ℕ) :
    Module.finrank k (dualCoalgebraPiece R n) =
      Module.finrank k (quadraticQuotientPiece (dualRel R) n) := by
  have hfin : Module.Finite k (quadraticQuotientPiece (dualRel R) n) :=
    Module.Finite.of_surjective (tensorPowerToQuadraticQuotientPiece (dualRel R) n)
      (tensorPowerToQuadraticQuotientPiece_surjective (dualRel R) n)
  rw [(dualCoalgebraPieceEquivDual R n).finrank_eq, Subspace.dual_finrank_eq]

end DualCoalgebraFinite

/-! ### 4. Priddy–Koszul Complex, Exactness at Degree `0`, and Minimality -/

section PriddyGeneral

variable {k : Type uK} {V : Type uV} [CommRing k] [AddCommGroup V] [Module k V]

private theorem mem_singleShift_piece_iff {M : Type*} [AddCommGroup M] [Module k M] (d p : ℤ)
    (x : M) :
    x ∈ ((InternalGrading.ofDecomposition (TauCeti.trivialGrading k M)).shift (-d)).piece p ↔
      p = d ∨ x = 0 := by
  rw [InternalGrading.shift_piece, InternalGrading.ofDecomposition_piece,
    TauCeti.mem_trivialGrading_iff]
  exact or_congr_left ⟨by omega, by omega⟩

private theorem singleShift_piece_self {M : Type*} [AddCommGroup M] [Module k M] (d : ℤ) :
    ((InternalGrading.ofDecomposition (TauCeti.trivialGrading k M)).shift (-d)).piece d = ⊤ := by
  rw [InternalGrading.shift_piece, InternalGrading.ofDecomposition_piece, add_neg_cancel,
    TauCeti.trivialGrading_zero]

private theorem singleShift_piece_ne {M : Type*} [AddCommGroup M] [Module k M] {d p : ℤ}
    (hp : p ≠ d) :
    ((InternalGrading.ofDecomposition (TauCeti.trivialGrading k M)).shift (-d)).piece p = ⊥ := by
  rw [InternalGrading.shift_piece, InternalGrading.ofDecomposition_piece]
  exact TauCeti.trivialGrading_eq_bot k M (by omega)

end PriddyGeneral

section PriddyField

variable {k : Type uK} {V : Type uV} [Field k] [AddCommGroup V] [Module k V]

/-- The `n`-th term `QuadraticQuotient R ⊗[k] dualCoalgebraPiece R n` of the Priddy–Koszul complex,
graded so that `1 ⊗ x` sits in internal degree `n`. -/
@[expose]
def priddyTerm (R : Submodule k (V ⊗[k] V)) (n : ℕ) :
    GradedModuleCat.{max uK uV} (quadraticQuotientPiece R) where
  carrier := QuadraticQuotient R ⊗[k] dualCoalgebraPiece R n
  grading :=
    (InternalGrading.ofDecomposition (quadraticQuotientPiece R)).tensorProduct
      ((InternalGrading.ofDecomposition (TauCeti.trivialGrading k (dualCoalgebraPiece R n))).shift
        (-n))
  gradedSMul := ⟨fun {p q a z} ha hz ↦ by
    let G₀ := InternalGrading.ofDecomposition (quadraticQuotientPiece R)
    let G₁ := (InternalGrading.ofDecomposition
      (TauCeti.trivialGrading k (dualCoalgebraPiece R n))).shift (-n)
    have hf : TauCeti.LinearMap.IsHomogeneous (LinearMap.mulLeft k a) G₀.piece G₀.piece p :=
      TauCeti.LinearMap.isHomogeneous_def.2 fun r _ hx ↦ by
        rw [InternalGrading.ofDecomposition_piece] at hx ⊢
        rw [add_comm r p]; exact SetLike.GradedMul.mul_mem ha hx
    have hs (t : QuadraticQuotient R ⊗[k] dualCoalgebraPiece R n) :
        a • t = (LinearMap.mulLeft k a).rTensor (dualCoalgebraPiece R n) t := by
      induction t using TensorProduct.inductionOn with
      | tmul _ _ => simp [TensorProduct.smul_tmul']
      | add _ _ h₁ h₂ => simp [h₁, h₂]
    rw [hs z, show p +ᵥ q = q + p from add_comm p q]; exact (hf.rTensor G₁).map_mem hz⟩

/-- Pure tensors `a ⊗ₜ[k] x` with `a` of degree `m` sit in degree `m + n` of `priddyTerm R n`. -/
theorem tmul_mem_priddyTerm_piece (R : Submodule k (V ⊗[k] V)) (n : ℕ) {m : ℤ}
    {a : QuadraticQuotient R} (ha : a ∈ quadraticQuotientPiece R m) (x : dualCoalgebraPiece R n) :
    (a ⊗ₜ[k] x : QuadraticQuotient R ⊗[k] dualCoalgebraPiece R n) ∈
      (priddyTerm R n).grading.piece (m + n) :=
  InternalGrading.tmul_mem_tensorProduct _ _
    ((InternalGrading.ofDecomposition_piece (quadraticQuotientPiece R)).symm ▸ ha)
    (by rw [singleShift_piece_self]; exact Submodule.mem_top)

/-- The homogeneous piece `(priddyTerm R n).grading.piece p` vanishes for `p < n`. -/
theorem priddyTerm_piece_eq_bot_of_lt (R : Submodule k (V ⊗[k] V)) (n : ℕ) {p : ℤ} (hp : p < n) :
    (priddyTerm R n).grading.piece p = ⊥ := by
  ext z; simp only [Submodule.mem_bot]
  refine ⟨fun hz ↦ ?_, fun h0 ↦ h0 ▸ Submodule.zero_mem _⟩
  change z ∈ ((InternalGrading.ofDecomposition
      (quadraticQuotientPiece R)).tensorProduct _).piece p at hz
  refine (InternalGrading.tensorProduct_piece_le _ _
    (C := (⊥ : Submodule k (QuadraticQuotient R ⊗[k] dualCoalgebraPiece R n)))
    fun r a ha x hx ↦ ?_) hz
  by_cases h0 : x = 0
  · simp [h0]
  · have hrn : p - r = n := ((mem_singleShift_piece_iff (n : ℤ) (p - r) x).1 hx).resolve_right h0
    have ha0 : a = 0 := by
      rw [InternalGrading.ofDecomposition_piece, quadraticQuotientPiece_neg R (by omega : r < 0),
        Submodule.mem_bot] at ha
      exact ha
    simp [ha0]

/-- Membership in `(priddyTerm R n).grading.piece p` matches
`LinearMap.range (TensorProduct.mapIncl ...)`. -/
theorem mem_priddyTerm_piece_iff (R : Submodule k (V ⊗[k] V)) (n : ℕ) (p : ℤ) (z : priddyTerm R n) :
    z ∈ (priddyTerm R n).grading.piece p ↔
      (z : QuadraticQuotient R ⊗[k] dualCoalgebraPiece R n) ∈
        LinearMap.range (TensorProduct.mapIncl (quadraticQuotientPiece R (p - n))
          (⊤ : Submodule k (dualCoalgebraPiece R n))) := by
  constructor
  · intro hz
    change z ∈ ((InternalGrading.ofDecomposition
      (quadraticQuotientPiece R)).tensorProduct _).piece p at hz
    refine InternalGrading.tensorProduct_piece_le _ _ (fun r a ha x hx ↦ ?_) hz
    by_cases h0 : x = 0
    · simp [h0]
    · have hr : p - r = n := ((mem_singleShift_piece_iff (n : ℤ) (p - r) x).1 hx).resolve_right h0
      have hrp : r = p - n := by omega
      subst hrp; rw [InternalGrading.ofDecomposition_piece] at ha
      exact ⟨⟨a, ha⟩ ⊗ₜ[k] ⟨x, Submodule.mem_top⟩, rfl⟩
  · intro hz
    change (z : QuadraticQuotient R ⊗[k] dualCoalgebraPiece R n) ∈ _ at hz
    obtain ⟨w, hw⟩ := hz
    suffices hmem : ∀ t : ↥(quadraticQuotientPiece R (p - n)) ⊗[k]
          ↥(⊤ : Submodule k (dualCoalgebraPiece R n)),
        (TensorProduct.mapIncl (quadraticQuotientPiece R (p - n))
          (⊤ : Submodule k (dualCoalgebraPiece R n)) t : (priddyTerm R n).carrier) ∈
          (priddyTerm R n).grading.piece p from hw ▸ hmem w
    intro t; induction t using TensorProduct.inductionOn with
    | tmul a x => simpa [sub_add_cancel] using tmul_mem_priddyTerm_piece R n a.2 x.1
    | add _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂

/-- Finite-dimensionality of `(priddyTerm R n).grading.piece p` when `V` is finite-dimensional. -/
theorem priddyTerm_piece_finite [FiniteDimensional k V] (R : Submodule k (V ⊗[k] V))
    (n : ℕ) (p : ℤ) : Module.Finite k ↥((priddyTerm R n).grading.piece p) := by
  let S := LinearMap.range (TensorProduct.mapIncl (quadraticQuotientPiece R (p - n))
    (⊤ : Submodule k (dualCoalgebraPiece R n)))
  have hfin1 : Module.Finite k ↥(quadraticQuotientPiece R (p - n)) := by
    rcases lt_or_ge (p - n) 0 with hneg | hpos
    · rw [quadraticQuotientPiece_neg R hneg]; infer_instance
    · rw [← Int.toNat_of_nonneg hpos]
      exact Module.Finite.of_surjective (tensorPowerToQuadraticQuotientPiece R (p - n).toNat)
        (tensorPowerToQuadraticQuotientPiece_surjective R _)
  have hS : Module.Finite k ↥S := Module.Finite.range _
  exact Module.Finite.equiv (LinearEquiv.symm
    ({ toFun := fun z ↦ ⟨z.1, (mem_priddyTerm_piece_iff R n p z.1).1 z.2⟩
       invFun := fun z ↦ ⟨z.1, (mem_priddyTerm_piece_iff R n p z.1).2 z.2⟩
       left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
       map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      ↥((priddyTerm R n).grading.piece p) ≃ₗ[k] ↥S))

/-- `priddyTerm R n` is generated in internal degree `n` as a module over `QuadraticQuotient R`. -/
theorem priddyTerm_isGeneratedInDegree (R : Submodule k (V ⊗[k] V)) (n : ℕ) :
    (priddyTerm R n).grading.IsGeneratedInDegree (QuadraticQuotient R) n := by
  rw [InternalGrading.isGeneratedInDegree_iff]
  suffices h : ∀ z : QuadraticQuotient R ⊗[k] dualCoalgebraPiece R n,
      (z : priddyTerm R n) ∈ Submodule.span (QuadraticQuotient R)
        ((priddyTerm R n).grading.piece n : Set (priddyTerm R n)) from fun z ↦ h z
  intro z; induction z using TensorProduct.inductionOn with
  | tmul a m =>
    have h1m : ((1 : QuadraticQuotient R) ⊗ₜ[k] m : priddyTerm R n) ∈
        (priddyTerm R n).grading.piece n := by
      simpa using tmul_mem_priddyTerm_piece R n
        (SetLike.GradedOne.one_mem : (1 : QuadraticQuotient R) ∈ quadraticQuotientPiece R 0) m
    have hsm : ((a ⊗ₜ[k] m : QuadraticQuotient R ⊗[k] dualCoalgebraPiece R n) : priddyTerm R n) =
        a • ((1 : QuadraticQuotient R) ⊗ₜ[k] m : priddyTerm R n) := by
      change (a ⊗ₜ[k] m : QuadraticQuotient R ⊗[k] dualCoalgebraPiece R n) =
        (a • (1 ⊗ₜ[k] m) : QuadraticQuotient R ⊗[k] dualCoalgebraPiece R n)
      simp [TensorProduct.smul_tmul']
    rw [hsm]
    exact Submodule.smul_mem
      (Submodule.span (QuadraticQuotient R)
        ((priddyTerm R n).grading.piece n : Set (priddyTerm R n)))
      a (Submodule.subset_span h1m)
  | add _ _ h₁ h₂ => exact add_mem h₁ h₂

/-- `priddyTerm R n` is projective as an ungraded `QuadraticQuotient R`-module. -/
theorem priddyTerm_moduleProjective (R : Submodule k (V ⊗[k] V)) (n : ℕ) :
    Module.Projective (QuadraticQuotient R) (priddyTerm R n) :=
  let b := Module.Free.chooseBasis k (dualCoalgebraPiece R n)
  Module.Projective.of_equiv'
    ((TensorProduct.AlgebraTensorModule.congr
        (LinearEquiv.refl (QuadraticQuotient R) _) b.repr).trans
      ((TensorProduct.finsuppRight k (QuadraticQuotient R) (QuadraticQuotient R) k _).trans
        (Finsupp.mapRange.linearEquiv
          (TensorProduct.AlgebraTensorModule.rid k (QuadraticQuotient R)
            (QuadraticQuotient R))))).symm

/-- `priddyTerm R n` is a projective object in `GradedModuleCat`. -/
instance instProjectivePriddyTerm (R : Submodule k (V ⊗[k] V)) (n : ℕ) :
    Projective (priddyTerm R n) :=
  let : Module.Projective (QuadraticQuotient R) (priddyTerm R n) :=
    priddyTerm_moduleProjective R n
  GradedModuleCat.projective_of_module_projective (priddyTerm R n)

/-- Degree-reindexing isomorphism `A^¡_{n+1} →ₗ[k] A^¡_{1+n}`. -/
@[expose]
def priddyCastSucc (R : Submodule k (V ⊗[k] V)) (n : ℕ) :
    dualCoalgebraPiece R (n + 1) →ₗ[k] dualCoalgebraPiece R (1 + n) :=
  ⟨⟨fun x ↦ ⟨TensorPower.cast k V (Nat.add_comm n 1) x.1,
      cast_mem_dualCoalgebraPiece R (Nat.add_comm n 1) x.2⟩,
    fun _ _ ↦ Subtype.ext (by simp)⟩, fun _ _ ↦ Subtype.ext (by simp)⟩

@[simp]
theorem coe_priddyCastSucc (R : Submodule k (V ⊗[k] V)) (n : ℕ)
    (x : dualCoalgebraPiece R (n + 1)) :
    (priddyCastSucc R n x : TensorPower k (1 + n) V) =
      TensorPower.cast k V (Nat.add_comm n 1) x.1 := rfl

/-- Canonical embedding `A^¡_1 →ₗ[k] QuadraticQuotient R`. -/
@[expose]
def priddyOneToQuot (R : Submodule k (V ⊗[k] V)) :
    dualCoalgebraPiece R 1 →ₗ[k] QuadraticQuotient R :=
  QuadraticQuotient.ι R ∘ₗ (TauCeti.TensorPower.oneEquiv k V).toLinearMap ∘ₗ
    (dualCoalgebraPiece R 1).subtype

theorem priddyOneToQuot_apply (R : Submodule k (V ⊗[k] V)) (u : dualCoalgebraPiece R 1) :
    priddyOneToQuot R u = QuadraticQuotient.ι R (TauCeti.TensorPower.oneEquiv k V u.1) := rfl

theorem mkAlgHom_toTensorAlgebra_one (R : Submodule k (V ⊗[k] V))
    (u : dualCoalgebraPiece R 1) :
    QuadraticQuotient.mkAlgHom R (TensorPower.toTensorAlgebra u.1) = priddyOneToQuot R u := by
  have h := (TauCeti.TensorPower.oneEquiv k V).symm_apply_apply u.1
  rw [TauCeti.TensorPower.oneEquiv_symm_apply] at h; conv_lhs => rw [← h]
  simp [priddyOneToQuot, TensorPower.toTensorAlgebra_tprod, TensorAlgebra.tprod_apply]

/-- Restriction of the Priddy differential to `1 ⊗ A^¡_{n+1}`. -/
@[expose]
def priddyBaseMap (R : Submodule k (V ⊗[k] V)) (n : ℕ) :
    dualCoalgebraPiece R (n + 1) →ₗ[k] priddyTerm R n :=
  ((priddyOneToQuot R).rTensor (dualCoalgebraPiece R n)) ∘ₗ
    (dualCoalgebraComul R 1 n) ∘ₗ priddyCastSucc R n

theorem priddyBaseMap_apply (R : Submodule k (V ⊗[k] V)) (n : ℕ)
    (x : dualCoalgebraPiece R (n + 1)) :
    priddyBaseMap R n x =
      ((priddyOneToQuot R).rTensor (dualCoalgebraPiece R n))
        (dualCoalgebraComul R 1 n (priddyCastSucc R n x)) := rfl

private def liftFromPriddyTerm (R : Submodule k (V ⊗[k] V)) {n : ℕ}
    {N : GradedModuleCat.{max uK uV} (quadraticQuotientPiece R)}
    (f : dualCoalgebraPiece R n →ₗ[k] N)
    (hf : TauCeti.LinearMap.IsHomogeneous f
      ((InternalGrading.ofDecomposition
        (TauCeti.trivialGrading k (dualCoalgebraPiece R n))).shift (-n)).piece N.grading.piece 0) :
    priddyTerm R n ⟶ N :=
  let φ := TensorProduct.AlgebraTensorModule.lift
    { toFun := fun a ↦
        { toFun := fun m ↦ a • f m, map_add' := fun _ _ ↦ by rw [map_add, smul_add]
          map_smul' := fun _ _ ↦ by rw [map_smul, RingHom.id_apply, smul_comm] }
      map_add' := fun _ _ ↦ LinearMap.ext fun m ↦ add_smul _ _ (f m)
      map_smul' := fun _ _ ↦ LinearMap.ext fun m ↦ mul_smul _ _ (f m) }
  GradedModuleCat.ofHom φ <| TauCeti.LinearMap.isHomogeneous_def.2 fun q z hz ↦ by
    rw [add_zero]
    refine InternalGrading.tensorProduct_piece_le_of_add_eq _ _ (n := q)
      (C := ((N.grading.piece q).restrictScalars k).comap (φ.restrictScalars k))
      (fun r _ hrs a ha m hm ↦ ?_) hz
    rw [InternalGrading.ofDecomposition_piece] at ha
    change φ (a ⊗ₜ[k] m) ∈ N.grading.piece q
    rw [TensorProduct.AlgebraTensorModule.lift_tmul, ← hrs]
    exact SetLike.GradedSMul.smul_mem ha (by simpa using hf.map_mem hm)

private theorem liftFromPriddyTerm_tmul (R : Submodule k (V ⊗[k] V)) {n : ℕ}
    {N : GradedModuleCat.{max uK uV} (quadraticQuotientPiece R)}
    (f : dualCoalgebraPiece R n →ₗ[k] N)
    (hf : TauCeti.LinearMap.IsHomogeneous f
      ((InternalGrading.ofDecomposition
        (TauCeti.trivialGrading k (dualCoalgebraPiece R n))).shift (-n)).piece N.grading.piece 0)
    (a : QuadraticQuotient R) (x : dualCoalgebraPiece R n) :
    (liftFromPriddyTerm R f hf).hom (a ⊗ₜ[k] x) = a • f x :=
  TensorProduct.AlgebraTensorModule.lift_tmul _ a x

/-- Extensionality for morphisms out of `priddyTerm R n` on generators `1 ⊗ₜ x`. -/
theorem priddyTerm_hom_ext (R : Submodule k (V ⊗[k] V)) (n : ℕ)
    {N : GradedModuleCat.{max uK uV} (quadraticQuotientPiece R)} {g₁ g₂ : priddyTerm R n ⟶ N}
    (h : ∀ x : dualCoalgebraPiece R n,
      g₁.hom ((1 : QuadraticQuotient R) ⊗ₜ[k] x) = g₂.hom ((1 : QuadraticQuotient R) ⊗ₜ[k] x)) :
    g₁ = g₂ :=
  GradedModuleCat.hom_ext <| LinearMap.ext fun z ↦ by
    suffices ∀ t : QuadraticQuotient R ⊗[k] dualCoalgebraPiece R n, g₁.hom t = g₂.hom t from this z
    intro t; induction t using TensorProduct.inductionOn with
    | tmul a m =>
      let ta : priddyTerm R n := a ⊗ₜ[k] m
      let t1 : priddyTerm R n := (1 : QuadraticQuotient R) ⊗ₜ[k] m
      have hsm : ta = a • t1 := by
        rw [show a • t1 = (a • (1 ⊗ₜ[k] m) : QuadraticQuotient R ⊗[k] dualCoalgebraPiece R n)
          from rfl, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      change g₁.hom ta = g₂.hom ta
      rw [hsm, g₁.hom.map_smul, g₂.hom.map_smul, h]
    | add x y h₁ h₂ =>
      let xa : priddyTerm R n := x
      let ya : priddyTerm R n := y
      rw [show (x + y : QuadraticQuotient R ⊗[k] dualCoalgebraPiece R n) = xa + ya from rfl,
        g₁.hom.map_add, g₂.hom.map_add, h₁, h₂]

private theorem priddyBaseMap_isHomogeneous (R : Submodule k (V ⊗[k] V)) (n : ℕ) :
    TauCeti.LinearMap.IsHomogeneous (priddyBaseMap R n)
      ((InternalGrading.ofDecomposition
        (TauCeti.trivialGrading k (dualCoalgebraPiece R (n + 1)))).shift (-(n + 1 : ℤ))).piece
      (priddyTerm R n).grading.piece 0 :=
  TauCeti.LinearMap.isHomogeneous_def.2 fun p x hx ↦ by
    by_cases hp : p = (n + 1 : ℤ)
    · subst hp; rw [add_zero]
      have h : ∀ t : dualCoalgebraPiece R 1 ⊗[k] dualCoalgebraPiece R n,
          (((priddyOneToQuot R).rTensor (dualCoalgebraPiece R n) t :
            QuadraticQuotient R ⊗[k] _) : priddyTerm R n) ∈
            (priddyTerm R n).grading.piece (n + 1 : ℤ) := fun t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul u y =>
          rw [LinearMap.rTensor_tmul, show (n + 1 : ℤ) = 1 + n by omega]
          exact tmul_mem_priddyTerm_piece R n
            (by rw [← mkAlgHom_toTensorAlgebra_one]
                exact QuadraticQuotient.mkAlgHom_mem_piece R
                  ((tensorAlgebraPiece_degOne_natCast 1).ge ⟨u.1, rfl⟩)) y
        | add _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
      exact h (dualCoalgebraComul R 1 n (priddyCastSucc R n x))
    · rw [singleShift_piece_ne hp] at hx; obtain rfl : x = 0 := hx
      rw [map_zero]; exact Submodule.zero_mem _

/-- The Priddy–Koszul differential `d_κ : priddyTerm R (n + 1) ⟶ priddyTerm R n`. -/
def priddyDiff (R : Submodule k (V ⊗[k] V)) (n : ℕ) : priddyTerm R (n + 1) ⟶ priddyTerm R n :=
  liftFromPriddyTerm R (priddyBaseMap R n) (priddyBaseMap_isHomogeneous R n)

/-- Action of `priddyDiff R n` on a pure tensor `a ⊗ₜ[k] x`. -/
theorem priddyDiff_tmul (R : Submodule k (V ⊗[k] V)) (n : ℕ) (a : QuadraticQuotient R)
    (x : dualCoalgebraPiece R (n + 1)) :
    (priddyDiff R n).hom (a ⊗ₜ[k] x) =
      a • ((priddyOneToQuot R).rTensor (dualCoalgebraPiece R n))
        (dualCoalgebraComul R 1 n (priddyCastSucc R n x)) :=
  liftFromPriddyTerm_tmul R (priddyBaseMap R n) (priddyBaseMap_isHomogeneous R n) a x

/-- Every differential `priddyDiff R n` maps into the positive-degree ideal action
`A₊ • (⊤ : Submodule k (priddyTerm R n))`, proving minimality. -/
theorem priddyDiff_mem_posIdeal (R : Submodule k (V ⊗[k] V)) (n : ℕ) (x : priddyTerm R (n + 1)) :
    (priddyDiff R n).hom x ∈
      (⨆ (i : ℤ) (_ : 0 < i), quadraticQuotientPiece R i) •
        (⊤ : Submodule k (priddyTerm R n)) :=
  InternalGrading.apply_mem_smul_top_of_isGeneratedInDegree (quadraticQuotientPiece R)
    (fun _ hp ↦ quadraticQuotientPiece_neg R hp)
    (by exact_mod_cast priddyTerm_isGeneratedInDegree R (n + 1))
    (priddyTerm_isGeneratedInDegree R n) (by omega) (priddyDiff R n).isHomogeneous x

private theorem mul_priddyOneToQuot_comul_two (R : Submodule k (V ⊗[k] V))
    (r : dualCoalgebraPiece R 2) :
    LinearMap.mul' k (QuadraticQuotient R)
        (TensorProduct.map (priddyOneToQuot R) (priddyOneToQuot R)
          (dualCoalgebraComul R 1 1 r)) = 0 := by
  have h1 : (LinearMap.mul' k (QuadraticQuotient R)).comp
        (TensorProduct.map (priddyOneToQuot R) (priddyOneToQuot R)) =
      (QuadraticQuotient.mkAlgHom R).toLinearMap.comp (TensorPower.toTensorAlgebra.comp
        ((mulE (a := 1) (b := 1)).toLinearMap.comp (TensorProduct.mapIncl _ _))) :=
    TensorProduct.ext' fun u v ↦ by
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
        AlgHom.toLinearMap_apply, LinearEquiv.coe_coe]
      change priddyOneToQuot R u * priddyOneToQuot R v =
        QuadraticQuotient.mkAlgHom R (TensorPower.toTensorAlgebra (mulE (u.1 ⊗ₜ[k] v.1)))
      rw [← mkAlgHom_toTensorAlgebra_one, ← mkAlgHom_toTensorAlgebra_one, ← map_mul,
        ← toTensorAlgebra_mulEquiv]
  rw [← LinearMap.comp_apply (LinearMap.mul' k _), h1, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, mapIncl_dualCoalgebraComul]
  change QuadraticQuotient.mkAlgHom R (TensorPower.toTensorAlgebra
    (mulE ((mulE (a := 1) (b := 1)).symm r.1))) = 0
  rw [LinearEquiv.apply_symm_apply, ← tensorSquareToTensorAlgebra_tensorPowerTwoEquiv]
  exact QuadraticQuotient.mkAlgHom_tensorSquare_eq_zero
    ((mem_relTensorPower_iff R r.1).1 (dualCoalgebraPiece_two_eq R ▸ r.2))

/-- `d_κ² = 0` for the Priddy–Koszul differential. -/
theorem priddyDiff_comp_priddyDiff (R : Submodule k (V ⊗[k] V)) (n : ℕ) :
    priddyDiff R (n + 1) ≫ priddyDiff R n = 0 := by
  apply priddyTerm_hom_ext R (n + 2); intro x
  change (priddyDiff R n).hom ((priddyDiff R (n + 1)).hom
    ((1 : QuadraticQuotient R) ⊗ₜ[k] x)) = 0
  rw [priddyDiff_tmul, one_smul]
  let mulR := (LinearMap.mul' k (QuadraticQuotient R)).rTensor (dualCoalgebraPiece R n)
  let assocS := (TensorProduct.assoc k (QuadraticQuotient R) (QuadraticQuotient R)
    (dualCoalgebraPiece R n)).symm.toLinearMap
  have hsmul (a : QuadraticQuotient R) (t : QuadraticQuotient R ⊗[k] dualCoalgebraPiece R n) :
      (a • (t : priddyTerm R n) : (priddyTerm R n).carrier) = mulR (assocS (a ⊗ₜ[k] t)) := by
    induction t using TensorProduct.inductionOn with
    | tmul _ _ => rw [TensorProduct.smul_tmul', smul_eq_mul]; rfl
    | add _ _ h₁ h₂ => change a • (_ + _) = _; rw [smul_add, TensorProduct.tmul_add, map_add,
        map_add, h₁, h₂]
  let L₁ := ((priddyDiff R n).hom.restrictScalars k).comp ((priddyOneToQuot R).rTensor _)
  let A₁ := assocS.comp (TensorProduct.map (priddyOneToQuot R)
    ((priddyOneToQuot R).rTensor (dualCoalgebraPiece R n)))
  let A₂ := (TensorProduct.map (TensorProduct.map (priddyOneToQuot R) (priddyOneToQuot R))
    (LinearMap.id : dualCoalgebraPiece R n →ₗ[k] _)).comp
    (TensorProduct.assoc k _ _ _).symm.toLinearMap
  have hL : L₁ = mulR.comp (A₁.comp ((TensorProduct.map LinearMap.id
        (dualCoalgebraComul R 1 n)).comp (TensorProduct.map LinearMap.id (priddyCastSucc R n)))) :=
    TensorProduct.ext' fun u v ↦ by
      change (priddyDiff R n).hom (priddyOneToQuot R u ⊗ₜ[k] v) = _
      rw [priddyDiff_tmul]; exact hsmul (priddyOneToQuot R u) (priddyBaseMap R n v)
  have hassoc : A₁ = A₂ := TensorProduct.ext' fun _ y ↦ by
    induction y using TensorProduct.inductionOn with
    | tmul _ _ => rfl
    | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
  let y1 : dualCoalgebraPiece R (1 + 1 + n) :=
    ⟨TensorPower.cast k V (by omega) (priddyCastSucc R (n + 1) x).1,
      cast_mem_dualCoalgebraPiece R _ (priddyCastSucc R _ x).2⟩
  let y1' : dualCoalgebraPiece R (1 + (1 + n)) :=
    ⟨TensorPower.cast k V (Nat.add_assoc 1 1 n) y1.1, cast_mem_dualCoalgebraPiece R _ y1.2⟩
  have hcast : TensorProduct.map LinearMap.id (priddyCastSucc R n)
        (dualCoalgebraComul R 1 (n + 1) (priddyCastSucc R (n + 1) x)) =
      dualCoalgebraComul R 1 (1 + n) y1' := by
    apply Module.Flat.tensorProduct_mapIncl_injective_of_right (dualCoalgebraPiece R 1) _
    have hmap : (TensorProduct.mapIncl (dualCoalgebraPiece R 1)
          (dualCoalgebraPiece R (1 + n))).comp (TensorProduct.map LinearMap.id
            (priddyCastSucc R n)) = (TensorProduct.map LinearMap.id
          (TensorPower.cast k V (Nat.add_comm n 1)).toLinearMap).comp
          (TensorProduct.mapIncl (dualCoalgebraPiece R 1) (dualCoalgebraPiece R (n + 1))) :=
      TensorProduct.ext' fun _ _ ↦ rfl
    rw [← LinearMap.comp_apply (TensorProduct.mapIncl _ _), hmap, LinearMap.comp_apply,
      mapIncl_dualCoalgebraComul, mapIncl_dualCoalgebraComul]
    apply (mulE (a := 1) (b := 1 + n)).injective
    rw [(mulE (a := 1) (b := 1 + n)).apply_symm_apply]
    apply toTensorAlgebra_injective (1 + (1 + n))
    have hL' : TensorPower.toTensorAlgebra.comp
          ((mulE (a := 1) (b := 1 + n)).toLinearMap.comp (TensorProduct.map LinearMap.id
            (TensorPower.cast k V (Nat.add_comm n 1)).toLinearMap)) =
        TensorPower.toTensorAlgebra.comp (mulE (a := 1) (b := n + 1)).toLinearMap :=
      TensorProduct.ext' fun _ _ ↦ by simp [toTensorAlgebra_mulEquiv, toTensorAlgebra_cast]
    change (TensorPower.toTensorAlgebra.comp ((mulE (a := 1) (b := 1 + n)).toLinearMap.comp _)) _ =
      _
    rw [hL', LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    simp [y1', y1, priddyCastSucc, toTensorAlgebra_cast]
  have hco := congrArg (TensorProduct.assoc k _ _ _).symm (dualCoalgebraComul_coassoc R 1 1 n y1)
  rw [LinearEquiv.symm_apply_apply] at hco
  change L₁ _ = 0; rw [hL]; change mulR (A₁ _) = 0; rw [hassoc]
  dsimp only [A₂, LinearMap.comp_apply, LinearEquiv.coe_coe]; rw [hcast, ← hco]
  exact LinearMap.congr_fun (show mulR.comp ((TensorProduct.map
      (TensorProduct.map (priddyOneToQuot R) (priddyOneToQuot R)) LinearMap.id).comp
      (TensorProduct.map (dualCoalgebraComul R 1 1) LinearMap.id)) = 0 from
    TensorProduct.ext' fun r _ ↦ by simp [mulR, mul_priddyOneToQuot_comul_two R r])
    (dualCoalgebraComul R (1 + 1) n y1)

/-- The Priddy–Koszul chain complex `(A ⊗[k] A^¡_•, d_κ)` in `GradedModuleCat`. -/
@[expose]
def priddyKoszulComplex (R : Submodule k (V ⊗[k] V)) :
    ChainComplex (GradedModuleCat.{max uK uV} (quadraticQuotientPiece R)) ℕ :=
  ChainComplex.of (priddyTerm R) (priddyDiff R) (priddyDiff_comp_priddyDiff R)

@[simp]
theorem priddyKoszulComplex_X (R : Submodule k (V ⊗[k] V)) (n : ℕ) :
    (priddyKoszulComplex R).X n = priddyTerm R n := rfl

@[simp]
theorem priddyKoszulComplex_d (R : Submodule k (V ⊗[k] V)) (n : ℕ) :
    (priddyKoszulComplex R).d (n + 1) n = priddyDiff R n :=
  ChainComplex.of_d (priddyTerm R) (priddyDiff R) n

/-- Canonical augmentation `priddyTerm R 0 ⟶ trivialModule R`. -/
def priddyAugmentation (R : Submodule k (V ⊗[k] V)) : priddyTerm R 0 ⟶ trivialModule R :=
  liftFromPriddyTerm R
    { toFun := fun c ↦ ULift.up ((TensorPower.algebraMap₀ (R := k) (M := V)).symm c.1)
      map_add' := fun _ _ ↦ ULift.ext (by simp [map_add]; rfl)
      map_smul' := fun _ _ ↦ ULift.ext (by simp [map_smul]; rfl) }
    (TauCeti.LinearMap.isHomogeneous_def.2 fun p c hc ↦ by
      by_cases hp : p = 0
      · subst hp; rw [add_zero, trivialModule_piece_zero]; exact Submodule.mem_top
      · rw [InternalGrading.shift_piece, InternalGrading.ofDecomposition_piece,
          TauCeti.trivialGrading_eq_bot k _ (by omega)] at hc
        obtain rfl : c = 0 := hc; simp)

theorem priddyAugmentation_tmul (R : Submodule k (V ⊗[k] V)) (a : QuadraticQuotient R)
    (c : dualCoalgebraPiece R 0) :
    (priddyAugmentation R).hom (a ⊗ₜ[k] c) =
      ULift.up (aug R a * (TensorPower.algebraMap₀ (R := k) (M := V)).symm c.1) := by
  change _ = ULift.up (aug R a * (TensorPower.algebraMap₀ (R := k) (M := V)).symm c.1)
  rw [priddyAugmentation, liftFromPriddyTerm_tmul]; rfl

private def priddyOneZero (R : Submodule k (V ⊗[k] V)) : dualCoalgebraPiece R 0 :=
  ⟨TensorPower.algebraMap₀ 1, by simp⟩

/-- `priddyAugmentation R` is surjective. -/
theorem priddyAugmentation_surjective (R : Submodule k (V ⊗[k] V)) :
    Function.Surjective (priddyAugmentation R).hom := by
  rintro ⟨c⟩; refine ⟨algebraMap k _ c ⊗ₜ[k] priddyOneZero R, ?_⟩
  rw [priddyAugmentation_tmul, priddyOneZero, LinearEquiv.symm_apply_apply, mul_one]
  exact ULift.ext (by simp)

/-- `priddyDiff R 0 ≫ priddyAugmentation R = 0`. -/
theorem priddyDiff_zero_comp_priddyAugmentation (R : Submodule k (V ⊗[k] V)) :
    priddyDiff R 0 ≫ priddyAugmentation R = 0 := by
  apply priddyTerm_hom_ext R 1; intro u
  change (priddyAugmentation R).hom ((priddyDiff R 0).hom ((1 : QuadraticQuotient R) ⊗ₜ[k] u)) = 0
  rw [priddyDiff_tmul, one_smul]
  exact LinearMap.congr_fun (show ((priddyAugmentation R).hom.restrictScalars k).comp
      ((priddyOneToQuot R).rTensor (dualCoalgebraPiece R 0)) = 0 from
    TensorProduct.ext' fun v c ↦ by
      change (priddyAugmentation R).hom (priddyOneToQuot R v ⊗ₜ[k] c) = 0
      rw [priddyAugmentation_tmul]; apply ULift.ext; simp [priddyOneToQuot]; rfl)
    (dualCoalgebraComul R 1 0 (priddyCastSucc R 0 u))

private theorem priddyTerm_zero_eq_tmul (R : Submodule k (V ⊗[k] V)) (z : priddyTerm R 0) :
    ∃ a : QuadraticQuotient R, z = a ⊗ₜ[k] priddyOneZero R := by
  suffices h : ∀ t : QuadraticQuotient R ⊗[k] dualCoalgebraPiece R 0,
      ∃ a : QuadraticQuotient R, (t : priddyTerm R 0) = a ⊗ₜ[k] priddyOneZero R from h z
  intro t; induction t using TensorProduct.inductionOn with
  | tmul a c =>
    obtain ⟨r, hr⟩ := (TensorPower.algebraMap₀ (R := k) (M := V)).surjective c.1
    refine ⟨r • a, ?_⟩
    rw [show c = r • priddyOneZero R from Subtype.ext (by
      change c.1 = r • TensorPower.algebraMap₀ 1
      rw [← map_smul, smul_eq_mul, mul_one, hr]), TensorProduct.smul_tmul]
  | add _ _ h₁ h₂ =>
    rcases h₁ with ⟨a₁, h₁⟩; rcases h₂ with ⟨a₂, h₂⟩
    exact ⟨a₁ + a₂, by rw [h₁, h₂, TensorProduct.add_tmul]⟩

private theorem priddyDiff_zero_one (R : Submodule k (V ⊗[k] V)) (v : V) :
    let v₁ : dualCoalgebraPiece R 1 := ⟨(TauCeti.TensorPower.oneEquiv k V).symm v, by simp⟩
    (priddyDiff R 0).hom ((1 : QuadraticQuotient R) ⊗ₜ[k] v₁) =
      QuadraticQuotient.ι R v ⊗ₜ[k] priddyOneZero R := by
  intro v₁
  have hcom : dualCoalgebraComul R 1 0 (priddyCastSucc R 0 v₁) = v₁ ⊗ₜ[k] priddyOneZero R := by
    apply Module.Flat.tensorProduct_mapIncl_injective_of_right (dualCoalgebraPiece R 1) _
    rw [mapIncl_dualCoalgebraComul]; apply (mulE (a := 1) (b := 0)).injective
    rw [(mulE (a := 1) (b := 0)).apply_symm_apply]; apply toTensorAlgebra_injective (1 + 0)
    change TensorPower.toTensorAlgebra (priddyCastSucc R 0 v₁).1 =
      TensorPower.toTensorAlgebra (mulE (v₁.1 ⊗ₜ[k] (priddyOneZero R).1))
    rw [toTensorAlgebra_mulEquiv, priddyOneZero, toTensorAlgebra_algebraMap₀, map_one, mul_one]
    dsimp only [priddyCastSucc, LinearMap.coe_mk, AddHom.coe_mk]; rw [toTensorAlgebra_cast]
  rw [priddyDiff_tmul, one_smul]
  change ((priddyOneToQuot R).rTensor _) (dualCoalgebraComul R 1 0 (priddyCastSucc R 0 v₁)) =
    QuadraticQuotient.ι R v ⊗ₜ[k] priddyOneZero R
  rw [hcom, LinearMap.rTensor_tmul]; simp [priddyOneToQuot, v₁]

/-- Exactness of `priddyTerm R 1 ⟶ priddyTerm R 0 ⟶ trivialModule R` at `priddyTerm R 0`. -/
theorem priddyKoszulComplex_shortComplex_exact (R : Submodule k (V ⊗[k] V)) :
    (ShortComplex.mk (priddyDiff R 0) (priddyAugmentation R)
      (priddyDiff_zero_comp_priddyAugmentation R)).Exact := by
  rw [GradedModuleCat.exact_iff]; intro z; refine ⟨fun hz ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := priddyTerm_zero_eq_tmul R z
    obtain ⟨y, rfl⟩ := QuadraticQuotient.mkAlgHom_surjective R a
    have hyinv : TensorAlgebra.algebraMapInv y = 0 := by
      rw [priddyAugmentation_tmul, priddyOneZero, LinearEquiv.symm_apply_apply, mul_one,
        aug_mkAlgHom] at hz
      exact congrArg ULift.down hz
    have hlift : ∀ u : TensorAlgebra k V, ∃ w : priddyTerm R 1,
        (priddyDiff R 0).hom w = QuadraticQuotient.mkAlgHom R
          (u - algebraMap k _ (TensorAlgebra.algebraMapInv u)) ⊗ₜ[k] priddyOneZero R := by
      intro u; induction u using TensorAlgebra.induction with
      | algebraMap _ => exact ⟨0, by simp; rfl⟩
      | ι v =>
        refine ⟨(1 : QuadraticQuotient R) ⊗ₜ[k]
          ⟨(TauCeti.TensorPower.oneEquiv k V).symm v, by simp⟩, ?_⟩
        rw [show TensorAlgebra.algebraMapInv (TensorAlgebra.ι k v) = 0 by
          simp [TensorAlgebra.algebraMapInv], map_zero, sub_zero, QuadraticQuotient.mkAlgHom_ι]
        exact priddyDiff_zero_one R v
      | mul u₁ u₂ h₁ h₂ =>
        rcases h₁ with ⟨w₁, hw₁⟩; rcases h₂ with ⟨w₂, hw₂⟩
        refine ⟨QuadraticQuotient.mkAlgHom R u₁ • w₂ + TensorAlgebra.algebraMapInv u₂ • w₁, ?_⟩
        rw [map_add, LinearMap.map_smul, LinearMap.map_smul_of_tower, hw₁, hw₂]
        change QuadraticQuotient.mkAlgHom R u₁ •
            (QuadraticQuotient.mkAlgHom R _ ⊗ₜ[k] priddyOneZero R) +
          TensorAlgebra.algebraMapInv u₂ •
            (QuadraticQuotient.mkAlgHom R _ ⊗ₜ[k] priddyOneZero R) =
          QuadraticQuotient.mkAlgHom R _ ⊗ₜ[k] priddyOneZero R
        rw [TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.smul_tmul',
          ← TensorProduct.add_tmul, ← map_mul, ← map_smul, ← map_add]
        congr 2; rw [map_mul, Algebra.smul_def, mul_sub, mul_sub,
          Algebra.commutes (TensorAlgebra.algebraMapInv u₂) u₁, ← map_mul,
          mul_comm (TensorAlgebra.algebraMapInv u₂)]; abel
      | add _ _ h₁ h₂ =>
        rcases h₁ with ⟨w₁, hw₁⟩; rcases h₂ with ⟨w₂, hw₂⟩; refine ⟨w₁ + w₂, ?_⟩
        rw [map_add, hw₁, hw₂]
        change QuadraticQuotient.mkAlgHom R _ ⊗ₜ[k] priddyOneZero R +
          QuadraticQuotient.mkAlgHom R _ ⊗ₜ[k] priddyOneZero R =
          QuadraticQuotient.mkAlgHom R _ ⊗ₜ[k] priddyOneZero R
        rw [← TensorProduct.add_tmul, ← map_add]; congr 2; simp only [map_add]; abel
    obtain ⟨w, hw⟩ := hlift y; exact ⟨w, by simpa [hyinv] using hw⟩
  · rw [← hw, ← LinearMap.comp_apply, ← GradedModuleCat.hom_comp,
      priddyDiff_zero_comp_priddyAugmentation R, GradedModuleCat.hom_zero, LinearMap.zero_apply]

/-- Degree-zero homology of `priddyKoszulComplex R` is isomorphic to `trivialModule R`. -/
def priddyHomologyZeroIso (R : Submodule k (V ⊗[k] V)) :
    (priddyKoszulComplex R).homology 0 ≅ trivialModule R :=
  have h10 : (priddyKoszulComplex R).d 1 0 = priddyDiff R 0 := by simp
  have hε : (priddyKoszulComplex R).d 1 0 ≫ priddyAugmentation R = 0 :=
    h10 ▸ priddyDiff_zero_comp_priddyAugmentation R
  have hex := ChainComplex.of_exact_d_one_zero (priddyTerm R) (priddyDiff R)
    (priddyDiff_comp_priddyDiff R) (priddyAugmentation R)
    (priddyDiff_zero_comp_priddyAugmentation R) (priddyKoszulComplex_shortComplex_exact R)
  have hepi : Epi (priddyAugmentation R) :=
    (GradedModuleCat.epi_iff_surjective _).2 (priddyAugmentation_surjective R)
  have hprev : (ComplexShape.down ℕ).prev 0 = 1 := by simp
  have : IsIso ((priddyKoszulComplex R).descOpcycles (priddyAugmentation R) 1 hprev hε) :=
    (ChainComplex.isIso_descOpcycles_iff _ _ hε).2 ⟨hex, hepi⟩
  (priddyKoszulComplex R).isoHomologyι₀.trans
    (asIso ((priddyKoszulComplex R).descOpcycles (priddyAugmentation R) 1 hprev hε))

/-- Exactness of `priddyKoszulComplex R` at positive homological degree `n + 1`. -/
theorem priddyKoszulComplex_exactAt_succ_iff (R : Submodule k (V ⊗[k] V)) (n : ℕ) :
    (priddyKoszulComplex R).ExactAt (n + 1) ↔
      Function.Exact (priddyDiff R (n + 1)).hom (priddyDiff R n).hom := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)]
  refine (ShortComplex.exact_iff_of_iso
    (S₁ := (priddyKoszulComplex R).sc' (n + 2) (n + 1) n)
    (S₂ := ShortComplex.mk (priddyDiff R (n + 1)) (priddyDiff R n)
      (priddyDiff_comp_priddyDiff R n))
    (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (by simp))).trans GradedModuleCat.exact_iff

/-- Assemble `priddyKoszulComplex R` into a `GradedProjectiveResolution` of
`trivialModule R` whenever it is exact in all positive degrees. -/
def priddyResolution (R : Submodule k (V ⊗[k] V))
    (hexact : ∀ n : ℕ, (priddyKoszulComplex R).ExactAt (n + 1)) :
    GradedProjectiveResolution.{uK, max uK uV, max uK uV, max uK uV}
      (quadraticQuotientPiece R) (trivialModule R).grading where
  X n := priddyTerm R n
  grading n := (priddyTerm R n).grading
  projective n := priddyTerm_moduleProjective R n
  d n := (priddyDiff R n).hom
  «π» := (priddyAugmentation R).hom
  isHomogeneous_d n := (priddyDiff R n).isHomogeneous
  isHomogeneous_π := (priddyAugmentation R).isHomogeneous
  surjective_π := priddyAugmentation_surjective R
  exact_d_π := GradedModuleCat.exact_iff.1 (priddyKoszulComplex_shortComplex_exact R)
  exact_d_d n := (priddyKoszulComplex_exactAt_succ_iff R n).1 (hexact n)

/-- Every `priddyResolution` is linear. -/
theorem priddyResolution_isLinear (R : Submodule k (V ⊗[k] V))
    (hexact : ∀ n : ℕ, (priddyKoszulComplex R).ExactAt (n + 1)) :
    (priddyResolution R hexact).IsLinear :=
  GradedProjectiveResolution.isLinear_iff.2 fun n ↦ priddyTerm_isGeneratedInDegree R n

/-- Every `priddyResolution` is minimal. -/
theorem priddyResolution_isMinimal (R : Submodule k (V ⊗[k] V))
    (hexact : ∀ n : ℕ, (priddyKoszulComplex R).ExactAt (n + 1)) :
    (priddyResolution R hexact).IsMinimal :=
  GradedProjectiveResolution.isMinimal_iff.2 fun n x ↦ priddyDiff_mem_posIdeal R n x

end PriddyField

/-! ### 5. Non-Degenerate Examples -/

section Examples

example :
    let e0 : Fin 2 → ℚ := Pi.single 0 1
    let e1 : Fin 2 → ℚ := Pi.single 1 1
    let R : Submodule ℚ ((Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ)) :=
      Submodule.span ℚ {e0 ⊗ₜ[ℚ] e1 - e1 ⊗ₜ[ℚ] e0}
    dualRel R ≠ ⊥ ∧ dualRel R ≠ ⊤ ∧ dualCoalgebraPiece R 2 ≠ ⊥ ∧
      priddyDiff R 0 ≠ 0 ∧ priddyDiff R 1 ≠ 0 := by
  intro e0 e1 R
  have h1mem : e0 ⊗ₜ[ℚ] e1 - e1 ⊗ₜ[ℚ] e0 ∈ R := Submodule.subset_span rfl
  let φ0 : Module.Dual ℚ (Fin 2 → ℚ) := LinearMap.proj 0
  let φ1 : Module.Dual ℚ (Fin 2 → ℚ) := LinearMap.proj 1
  have h00 : φ0 ⊗ₜ[ℚ] φ0 ∈ dualRel R := fun r hr ↦ by
    rcases Submodule.mem_span_singleton.1 hr with ⟨c, rfl⟩; simp [φ0, e0, e1]
  have h00_ne : (φ0 ⊗ₜ[ℚ] φ0 : Module.Dual ℚ (Fin 2 → ℚ) ⊗[ℚ] Module.Dual ℚ (Fin 2 → ℚ)) ≠ 0 :=
    fun h ↦ by
      have h1 := congrArg (fun t ↦ dualTwoRevPairing ℚ (Fin 2 → ℚ) t (e0 ⊗ₜ[ℚ] e0)) h
      simp [φ0, e0] at h1
  have hnot_top : (φ0 ⊗ₜ[ℚ] φ1 : Module.Dual ℚ (Fin 2 → ℚ) ⊗[ℚ] Module.Dual ℚ (Fin 2 → ℚ)) ∉
      dualRel R := fun h ↦ by
    have h1 := (mem_dualRel_iff R _).1 h _ h1mem; simp [φ0, φ1, e0, e1] at h1
  have h2ne : dualCoalgebraPiece R 2 ≠ ⊥ := fun h ↦ by
    have hmem : (tensorPowerTwoEquiv ℚ (Fin 2 → ℚ)).symm (e0 ⊗ₜ[ℚ] e1 - e1 ⊗ₜ[ℚ] e0) ∈
        dualCoalgebraPiece R 2 := by
      simpa [dualCoalgebraPiece_two_eq, mem_relTensorPower_iff] using h1mem
    rw [h, Submodule.mem_bot] at hmem
    have h1 := congrArg (tensorPowerTwoEquiv ℚ (Fin 2 → ℚ)) hmem
    rw [LinearEquiv.apply_symm_apply, map_zero] at h1
    have h2 := congrArg (GradedAlgebra.evalCoordPair ℚ (0 : Fin 2) (1 : Fin 2)) h1
    simp [e0, e1] at h2
  have hd0 : priddyDiff R 0 ≠ 0 := fun h ↦ by
    let v₁ : dualCoalgebraPiece R 1 :=
      ⟨(TauCeti.TensorPower.oneEquiv ℚ (Fin 2 → ℚ)).symm e0, by simp⟩
    have hz := congrArg (fun f : priddyTerm R 1 ⟶ priddyTerm R 0 ↦
      f.hom ((1 : QuadraticQuotient R) ⊗ₜ[ℚ] v₁)) h
    change (priddyDiff R 0).hom ((1 : QuadraticQuotient R) ⊗ₜ[ℚ] v₁) = 0 at hz
    rw [priddyDiff_zero_one R e0] at hz
    let f : QuadraticQuotient R ⊗[ℚ] dualCoalgebraPiece R 0 →ₗ[ℚ] QuadraticQuotient R :=
      (TensorProduct.rid ℚ (QuadraticQuotient R)).toLinearMap.comp
        (((TensorProduct.congr (LinearEquiv.refl ℚ _)
          (TensorPower.algebraMap₀ (R := ℚ) (M := Fin 2 → ℚ)).symm).toLinearMap.comp
          ((Submodule.subtype (dualCoalgebraPiece R 0)).lTensor _)))
    have hf := congrArg f hz
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.lTensor_tmul,
      Submodule.coe_subtype, TensorProduct.congr_tmul, LinearEquiv.refl_apply, priddyOneZero,
      LinearEquiv.symm_apply_apply, TensorProduct.rid_tmul, one_smul] at hf
    exact one_ne_zero (congrFun (QuadraticQuotient.ι_injective R
      (hf.trans (map_zero _).symm)) 0)
  have hd1 : priddyDiff R 1 ≠ 0 := fun h ↦ by
    let r₂ : dualCoalgebraPiece R 2 :=
      ⟨(tensorPowerTwoEquiv ℚ (Fin 2 → ℚ)).symm (e0 ⊗ₜ[ℚ] e1 - e1 ⊗ₜ[ℚ] e0), by
        simpa [dualCoalgebraPiece_two_eq, mem_relTensorPower_iff] using h1mem⟩
    have hz : ((priddyOneToQuot R).rTensor (dualCoalgebraPiece R 1))
        (dualCoalgebraComul R 1 1 (priddyCastSucc R 1 r₂)) = 0 := by
      have h0 := congrArg (fun f : priddyTerm R 2 ⟶ priddyTerm R 1 ↦
        f.hom ((1 : QuadraticQuotient R) ⊗ₜ[ℚ] r₂)) h
      change (priddyDiff R 1).hom ((1 : QuadraticQuotient R) ⊗ₜ[ℚ] r₂) = 0 at h0
      rwa [priddyDiff_tmul, one_smul] at h0
    let proj : QuadraticQuotient R ⊗[ℚ] ↥(dualCoalgebraPiece R 1) →ₗ[ℚ]
        QuadraticQuotient R ⊗[ℚ] (Fin 2 → ℚ) :=
      TensorProduct.map LinearMap.id ((TauCeti.TensorPower.oneEquiv ℚ (Fin 2 → ℚ)).toLinearMap.comp
        (dualCoalgebraPiece R 1).subtype)
    have hmap : proj.comp ((priddyOneToQuot R).rTensor (dualCoalgebraPiece R 1)) =
        (TensorProduct.map (QuadraticQuotient.ι R) LinearMap.id).comp
          ((TensorProduct.congr (TauCeti.TensorPower.oneEquiv ℚ (Fin 2 → ℚ))
            (TauCeti.TensorPower.oneEquiv ℚ (Fin 2 → ℚ))).toLinearMap.comp
            (TensorProduct.mapIncl (dualCoalgebraPiece R 1) (dualCoalgebraPiece R 1))) :=
      TensorProduct.ext' fun _ _ ↦ rfl
    have hval := LinearMap.congr_fun hmap (dualCoalgebraComul R 1 1 (priddyCastSucc R 1 r₂))
    rw [LinearMap.comp_apply, hz, map_zero, LinearMap.comp_apply, LinearMap.comp_apply,
      mapIncl_dualCoalgebraComul] at hval
    have hrel : (TensorPower.mulEquiv (R := ℚ) (M := Fin 2 → ℚ) (n := 1) (m := 1)).symm
        (priddyCastSucc R 1 r₂).1 = (TensorPower.mulEquiv (n := 1) (m := 1)).symm r₂.1 := by
      congr 1; apply toTensorAlgebra_injective 2; simp [priddyCastSucc]
    rw [hrel] at hval
    have hval' : TensorProduct.map (QuadraticQuotient.ι R) LinearMap.id
        (e0 ⊗ₜ[ℚ] e1 - e1 ⊗ₜ[ℚ] e0) = 0 := by
      have hcongr : TensorProduct.map (TauCeti.TensorPower.oneEquiv ℚ (Fin 2 → ℚ)).toLinearMap
            (TauCeti.TensorPower.oneEquiv ℚ (Fin 2 → ℚ)).toLinearMap
          ((TensorPower.mulEquiv (n := 1) (m := 1)).symm r₂.1) =
          e0 ⊗ₜ[ℚ] e1 - e1 ⊗ₜ[ℚ] e0 := by
        rw [tensorPowerTwoEquiv_eq_comp]
        exact (tensorPowerTwoEquiv ℚ (Fin 2 → ℚ)).apply_symm_apply _
      rw [← hcongr]
      simpa using hval.symm
    let eval1 : QuadraticQuotient R ⊗[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] QuadraticQuotient R :=
      (TensorProduct.rid ℚ (QuadraticQuotient R)).toLinearMap.comp
        ((LinearMap.proj 1 : (Fin 2 → ℚ) →ₗ[ℚ] ℚ).lTensor _)
    have hfin := congrArg eval1 hval'; simp [eval1, e0, e1] at hfin
    exact one_ne_zero (congrFun (QuadraticQuotient.ι_injective R (hfin.trans (map_zero _).symm)) 0)
  exact ⟨fun h ↦ h00_ne (by rw [h, Submodule.mem_bot] at h00; exact h00),
    fun h ↦ hnot_top (h ▸ Submodule.mem_top), h2ne, hd0, hd1⟩

end Examples

end PaperLib.KoszulDual

end

end
