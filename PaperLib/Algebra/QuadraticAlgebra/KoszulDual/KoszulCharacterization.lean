/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.QuadraticAlgebra.KoszulDual.PriddyComplex
public import TauCeti.Algebra.Category.GradedModuleCat.MinimalResolution

import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.LinearAlgebra.TensorAlgebra.ToTensorPower
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic
import TauCeti.Algebra.Category.GradedModuleCat.Concentrated
import TauCeti.Algebra.Category.GradedModuleCat.DegreeQuotient
import TauCeti.Algebra.Category.GradedModuleCat.Projective
import TauCeti.Algebra.Category.GradedModuleCat.Shift
import TauCeti.Algebra.Homology.ChainComplex.Exact
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Algebra.Homology.Ext.Presentation
import TauCeti.Algebra.Module.GradedModule.Internal
import TauCeti.Algebra.Module.GradedModule.Nakayama
import TauCeti.Algebra.Module.GradedModule.Trivial
import TauCeti.LinearAlgebra.TensorAlgebra.Projection
import TauCeti.LinearAlgebra.TensorPower.Basic
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

/-!
# Characterization of Koszul Quadratic Algebras

Develops the characterization of Koszul quadratic algebras `QuadraticQuotient R`
(`R ≤ V ⊗[k] V`) via acyclicity of the Priddy–Koszul complex (`IsKoszulQuadratic R`), existence
of a linear graded projective resolution of `trivialModule R`, diagonal `Ext` vanishing, and
explicit identification `Ext^{n,n}_A(k, k) ≃ₗ[k] (A^!)_n` using standard Lean axioms.

## Main definitions

* `PaperLib.KoszulDual.IsKoszulQuadratic`: positive-degree acyclicity of `priddyKoszulComplex R`.
* `PaperLib.KoszulDual.diagonalExtEquivDual`, `PaperLib.KoszulDual.diagonalExtEquiv`: explicit
  `k`-linear equivalences `Ext^{n,n}_A(k, k) ≃ₗ[k] (A^¡_n)^*` and
  `Ext^{n,n}_A(k, k) ≃ₗ[k] (A^!)_n` under `IsKoszulQuadratic R`.

## Main results

* `PaperLib.KoszulDual.isKoszulQuadratic_of_forall_subsingleton_ext_shift`,
  `PaperLib.KoszulDual.isKoszulQuadratic_iff_exists_isLinear`,
  `PaperLib.KoszulDual.isKoszulQuadratic_iff_subsingleton_ext_shift`: equivalence of Priddy–Koszul
  acyclicity, linear resolutions, and diagonal `Ext` vanishing.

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

/-! ### 1. `IsKoszulQuadratic`, Linear Resolutions, and Diagonal `Ext` -/

section KoszulDefAndExt

variable {k : Type uK} {V : Type uV} [Field k] [AddCommGroup V] [Module k V]

/-- A quadratic algebra `QuadraticQuotient R` is **Koszul** when its Priddy–Koszul complex
`priddyKoszulComplex R` is exact in every positive homological degree `n + 1`. -/
@[expose]
def IsKoszulQuadratic (R : Submodule k (V ⊗[k] V)) : Prop :=
  ∀ n : ℕ, (priddyKoszulComplex R).ExactAt (n + 1)

/-- Definitional unfolding of `IsKoszulQuadratic`. -/
theorem isKoszulQuadratic_def (R : Submodule k (V ⊗[k] V)) :
    IsKoszulQuadratic R = ∀ n : ℕ, (priddyKoszulComplex R).ExactAt (n + 1) := rfl

/-- Characterization of `IsKoszulQuadratic` by positive-degree exactness. -/
@[grind =]
theorem isKoszulQuadratic_iff (R : Submodule k (V ⊗[k] V)) :
    IsKoszulQuadratic R ↔ ∀ n : ℕ, (priddyKoszulComplex R).ExactAt (n + 1) := Iff.rfl

/-- Accessing positive-degree exactness from `IsKoszulQuadratic R`. -/
theorem IsKoszulQuadratic.exactAt {R : Submodule k (V ⊗[k] V)} (h : IsKoszulQuadratic R)
    (n : ℕ) : (priddyKoszulComplex R).ExactAt (n + 1) := h n

/-- Assemble the minimal linear `priddyResolution R` from `IsKoszulQuadratic R`. -/
def IsKoszulQuadratic.resolution {R : Submodule k (V ⊗[k] V)} (h : IsKoszulQuadratic R) :
    GradedProjectiveResolution.{uK, max uK uV, max uK uV, max uK uV}
      (quadraticQuotientPiece R) (trivialModule R).grading :=
  priddyResolution R h

private lemma priddyBaseMap_injective (R : Submodule k (V ⊗[k] V)) (n : ℕ) :
    Function.Injective (priddyBaseMap R n) := by
  have h1 : Function.Injective (priddyCastSucc R n) := fun a b h ↦ Subtype.ext <| by
    have h1 := congrArg (fun z : dualCoalgebraPiece R (1 + n) ↦
      TensorPower.cast k V (Nat.add_comm 1 n) z.1) h
    simpa [coe_priddyCastSucc] using h1
  have h2 : Function.Injective (dualCoalgebraComul R 1 n) := fun a b h ↦ by
    have h' := congrArg (TensorProduct.mapIncl (dualCoalgebraPiece R 1)
      (dualCoalgebraPiece R n)) h
    rw [mapIncl_dualCoalgebraComul, mapIncl_dualCoalgebraComul] at h'
    exact Subtype.ext ((TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := n)).symm.injective
      h')
  have h3 : Function.Injective (priddyOneToQuot R) :=
    (GradedAlgebra.QuadraticQuotient.ι_injective R).comp
      ((TauCeti.TensorPower.oneEquiv k V).injective.comp Subtype.val_injective)
  have h4 : Function.Injective ((priddyOneToQuot R).rTensor (dualCoalgebraPiece R n)) :=
    Module.Flat.rTensor_preserves_injective_linearMap (priddyOneToQuot R) h3
  exact h4.comp (h2.comp h1)

private lemma priddyTerm_succ_piece_self_eq (R : Submodule k (V ⊗[k] V)) (n : ℕ)
    {z : priddyTerm R (n + 1)} (hz : z ∈ (priddyTerm R (n + 1)).grading.piece (n + 1 : ℤ)) :
    ∃ x : dualCoalgebraPiece R (n + 1), z = (1 : QuadraticQuotient R) ⊗ₜ[k] x := by
  rw [mem_priddyTerm_piece_iff, Nat.cast_add, Nat.cast_one, sub_self] at hz
  obtain ⟨w, hw⟩ := hz
  have h : ∀ t : ↥(quadraticQuotientPiece R 0) ⊗[k]
        ↥(⊤ : Submodule k (dualCoalgebraPiece R (n + 1))),
      ∃ x : dualCoalgebraPiece R (n + 1),
        (TensorProduct.mapIncl (quadraticQuotientPiece R 0)
          (⊤ : Submodule k (dualCoalgebraPiece R (n + 1))) t :
          (priddyTerm R (n + 1)).carrier) = (1 : QuadraticQuotient R) ⊗ₜ[k] x := by
    intro t; induction t using TensorProduct.inductionOn with
    | tmul a x =>
      have ha : (a : QuadraticQuotient R) ∈
          LinearMap.range (Algebra.linearMap k (QuadraticQuotient R)) :=
        quadraticQuotientPiece_zero_eq_range R ▸ a.2
      obtain ⟨c, hc⟩ := ha
      refine ⟨c • x.1, ?_⟩
      change (a : QuadraticQuotient R) ⊗ₜ[k] x.1 = (1 : QuadraticQuotient R) ⊗ₜ[k] (c • x.1)
      rw [← hc, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul]
    | add _ _ h₁ h₂ =>
      obtain ⟨x₁, hx₁⟩ := h₁; obtain ⟨x₂, hx₂⟩ := h₂
      refine ⟨x₁ + x₂, ?_⟩
      rw [map_add, hx₁, hx₂, TensorProduct.tmul_add]
  obtain ⟨x, hx⟩ := h w
  exact ⟨x, hw.symm.trans hx⟩

private lemma priddyDiff_inj_on_min_piece (R : Submodule k (V ⊗[k] V)) (n : ℕ)
    {z : priddyTerm R (n + 1)} (hz : z ∈ (priddyTerm R (n + 1)).grading.piece (n + 1 : ℤ))
    (hd : (priddyDiff R n).hom z = 0) : z = 0 := by
  obtain ⟨x, rfl⟩ := priddyTerm_succ_piece_self_eq R n hz
  rw [priddyDiff_tmul, one_smul, ← priddyBaseMap_apply] at hd
  have hx0 : x = 0 := priddyBaseMap_injective R n (hd.trans (map_zero _).symm)
  rw [hx0, TensorProduct.tmul_zero]; rfl

private lemma cast_mem_relSubmodule (R : Submodule k (V ⊗[k] V)) {m n i : ℕ} (hmn : m = n)
    {x : TensorPower k m V} (hx : x ∈ relSubmodule R m i) :
    TensorPower.cast k V hmn x ∈ relSubmodule R n i := by
  subst hmn; simpa using hx

private lemma toTensorAlgebra_injective_aux (n : ℕ) :
    Function.Injective (TensorPower.toTensorAlgebra : TensorPower k n V →ₗ[k] _) := fun a b h ↦ by
  have h1 := LinearMap.congr_fun (TensorAlgebra.tensorPowerProjection_comp_toTensorAlgebra n) a
  have h2 := LinearMap.congr_fun (TensorAlgebra.tensorPowerProjection_comp_toTensorAlgebra n) b
  dsimp at h1 h2; rw [← h1, ← h2, h]

private lemma toTensorAlgebra_cast_aux {a b : ℕ} (h : a = b) (x : TensorPower k a V) :
    TensorPower.toTensorAlgebra (TensorPower.cast k V h x) = TensorPower.toTensorAlgebra x := by
  subst h; simp

private lemma toTensorAlgebra_mulEquiv_aux {a b : ℕ} (x : TensorPower k a V)
    (y : TensorPower k b V) :
    TensorPower.toTensorAlgebra
        (TensorPower.mulEquiv (R := k) (M := V) (n := a) (m := b) (x ⊗ₜ[k] y)) =
      TensorPower.toTensorAlgebra x * TensorPower.toTensorAlgebra y := by
  rw [← TensorPower.gMul_def, TensorPower.toTensorAlgebra_gMul]

private lemma relSubmodule_succ_succ_right (R : Submodule k (V ⊗[k] V)) (n : ℕ) (j : Fin n)
    (v : TensorPower k 1 V) {x : TensorPower k (n + 1) V} (hx : x ∈ relSubmodule R (n + 1) j.1) :
    TensorPower.cast k V (Nat.add_comm 1 (n + 1))
        (TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := n + 1) (v ⊗ₜ[k] x)) ∈
      relSubmodule R (n + 2) (1 + j.1) := by
  apply cast_mem_relSubmodule R (Nat.add_comm 1 (n + 1))
  let P : Submodule k (TensorPower k (1 + (n + 1)) V) := relSubmodule R (1 + (n + 1)) (1 + j.1)
  have hj : 1 + j.1 + 2 ≤ 1 + (n + 1) := by omega
  have hj' : j.1 + 2 ≤ n + 1 := by omega
  let Q : Submodule k (TensorPower k (n + 1) V) :=
    P.comap ((TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := n + 1)).toLinearMap ∘ₗ
      TensorProduct.mk k _ _ v)
  refine Submodule.mem_comap.1 (((relSubmodule_le_iff R hj' Q).2 fun a r hr b ↦ ?_) hx)
  rw [Submodule.mem_comap, LinearMap.comp_apply, TensorProduct.mk_apply, LinearEquiv.coe_coe]
  let cR := TensorPower.cast k V (by omega : 1 + (n + 1) - (1 + j.1) - 2 = n + 1 - j.1 - 2)
  have heq : TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := n + 1)
        (v ⊗ₜ[k] (tensorSplitThreeEquiv k V (n + 1) j.1 hj').symm (a ⊗ₜ[k] (r ⊗ₜ[k] b))) =
      (tensorSplitThreeEquiv k V (1 + (n + 1)) (1 + j.1) hj).symm
        (TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := j.1) (v ⊗ₜ[k] a) ⊗ₜ[k]
          (r ⊗ₜ[k] cR.symm b)) := by
    apply toTensorAlgebra_injective_aux (1 + (n + 1))
    simp [tensorSplitThreeEquiv_symm_tmul, toTensorAlgebra_cast_aux, toTensorAlgebra_mulEquiv_aux,
      cR, mul_assoc]
  rw [heq]
  exact (relSubmodule_le_iff R hj P).1 le_rfl _ r hr _

private lemma relSubmodule_two_add_zero (R : Submodule k (V ⊗[k] V)) (n : ℕ)
    {w : TensorPower k (n + 2) V}
    (hw : (TensorPower.mulEquiv (R := k) (M := V) (n := 2) (m := n)).symm
        (TensorPower.cast k V (by omega : n + 2 = 2 + n) w) ∈
      LinearMap.range (TensorProduct.mapIncl (relTensorPower R)
        (⊤ : Submodule k (TensorPower k n V)))) :
    w ∈ relSubmodule R (n + 2) 0 := by
  have hcast : w = TensorPower.cast k V (by omega : 2 + n = n + 2)
      (TensorPower.mulEquiv (R := k) (M := V) (n := 2) (m := n)
        ((TensorPower.mulEquiv (R := k) (M := V) (n := 2) (m := n)).symm
          (TensorPower.cast k V (by omega : n + 2 = 2 + n) w))) := by
    simp
  rw [hcast]
  apply cast_mem_relSubmodule R (by omega : 2 + n = n + 2)
  obtain ⟨z, hz⟩ := hw
  rw [← hz]
  suffices h : ∀ t : ↥(relTensorPower R) ⊗[k] ↥(⊤ : Submodule k (TensorPower k n V)),
      TensorPower.mulEquiv (R := k) (M := V) (n := 2) (m := n)
        (TensorProduct.mapIncl (relTensorPower R) (⊤ : Submodule k (TensorPower k n V)) t) ∈
      relSubmodule R (2 + n) 0 from h z
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul r b =>
    have h0 : 0 + 2 ≤ 2 + n := by omega
    have heq : TensorPower.mulEquiv (R := k) (M := V) (n := 2) (m := n)
          (TensorProduct.mapIncl (relTensorPower R) ⊤ (r ⊗ₜ[k] b)) =
        (tensorSplitThreeEquiv k V (2 + n) 0 h0).symm
          (TensorPower.algebraMap₀ (1 : k) ⊗ₜ[k] (r.1 ⊗ₜ[k]
            TensorPower.cast k V (by omega : n = 2 + n - 0 - 2) b.1)) := by
      apply toTensorAlgebra_injective_aux (2 + n)
      change TensorPower.toTensorAlgebra (TensorPower.mulEquiv (r.1 ⊗ₜ[k] b.1)) = _
      rw [toTensorAlgebra_mulEquiv_aux, tensorSplitThreeEquiv_symm_tmul, toTensorAlgebra_cast_aux,
        toTensorAlgebra_mulEquiv_aux, toTensorAlgebra_mulEquiv_aux,
        TensorPower.algebraMap₀_eq_smul_one, map_smul, TensorPower.toTensorAlgebra_gOne, one_smul,
        one_mul, toTensorAlgebra_cast_aux]
    rw [heq]
    exact (relSubmodule_le_iff R h0 (relSubmodule R (2 + n) 0)).1 le_rfl _ r.1 r.2 _
  | add _ _ h₁ h₂ => rw [map_add, map_add]; exact add_mem h₁ h₂

private lemma priddyKoszulComplex_exactAt_succ_in_deg_add_two (R : Submodule k (V ⊗[k] V))
    (n : ℕ) {z : priddyTerm R (n + 1)}
    (hz : z ∈ (priddyTerm R (n + 1)).grading.piece (n + 2 : ℤ))
    (hd : (priddyDiff R n).hom z = 0) :
    ∃ w : priddyTerm R (n + 2), (priddyDiff R (n + 1)).hom w = z := by
  have hz' : (z : QuadraticQuotient R ⊗[k] dualCoalgebraPiece R (n + 1)) ∈
      LinearMap.range (TensorProduct.mapIncl (quadraticQuotientPiece R 1)
        (⊤ : Submodule k (dualCoalgebraPiece R (n + 1)))) := by
    have hmem := (mem_priddyTerm_piece_iff R (n + 1) (n + 2) z).1 hz
    rwa [show ((n + 2 : ℤ) - ((n + 1 : ℕ) : ℤ)) = 1 by omega] at hmem
  obtain ⟨z₀, hz₀⟩ := hz'
  let e1 : ↥(quadraticQuotientPiece R 1) ≃ₗ[k] V :=
    (QuadraticQuotient.pieceOneEquiv R).symm
  let e1' : ↥(quadraticQuotientPiece R 1) ≃ₗ[k] TensorPower k 1 V :=
    e1.trans (TauCeti.TensorPower.oneEquiv k V).symm
  let eTop : ↥(⊤ : Submodule k (dualCoalgebraPiece R (n + 1))) ≃ₗ[k]
      dualCoalgebraPiece R (n + 1) := Submodule.topEquiv
  let toTP : ↥(quadraticQuotientPiece R 1) ⊗[k]
        ↥(⊤ : Submodule k (dualCoalgebraPiece R (n + 1))) →ₗ[k]
      TensorPower k (n + 2) V :=
    (TensorPower.cast k V (Nat.add_comm 1 (n + 1))).toLinearMap ∘ₗ
      (TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := n + 1)).toLinearMap ∘ₗ
      TensorProduct.map e1'.toLinearMap ((dualCoalgebraPiece R (n + 1)).subtype ∘ₗ eTop.toLinearMap)
  let w : TensorPower k (n + 2) V := toTP z₀
  have hw_right : ∀ j : Fin n, w ∈ relSubmodule R (n + 2) (1 + j.1) := fun j ↦ by
    suffices h : ∀ t : ↥(quadraticQuotientPiece R 1) ⊗[k]
          ↥(⊤ : Submodule k (dualCoalgebraPiece R (n + 1))),
        toTP t ∈ relSubmodule R (n + 2) (1 + j.1) from h z₀
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a x =>
      have hxmem : x.1.1 ∈ relSubmodule R (n + 1) j.1 :=
        (mem_dualCoalgebraPiece_iff R (n + 1) x.1.1).1 x.1.2 ⟨j.1, by omega⟩
      exact relSubmodule_succ_succ_right R n j (e1' a) hxmem
    | add _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  let q₂ : TensorPower k 2 V →ₗ[k] QuadraticQuotient R :=
    (QuadraticQuotient.mkAlgHom R).toLinearMap ∘ₗ
      (tensorSquareToTensorAlgebra k V) ∘ₗ (tensorPowerTwoEquiv k V).toLinearMap
  have hker_q₂ : LinearMap.ker q₂ = relTensorPower R := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      AlgHom.toLinearMap_apply, QuadraticQuotient.mkAlgHom_tensorSquare_eq_zero_iff,
      mem_relTensorPower_iff]
  have hex_q₂ : Function.Exact (relTensorPower R).subtype q₂ := by
    rw [LinearMap.exact_iff, Submodule.range_subtype, hker_q₂]
  have hex_rTensor : Function.Exact ((relTensorPower R).subtype.rTensor (TensorPower k n V))
      (q₂.rTensor (TensorPower k n V)) :=
    Module.Flat.rTensor_exact (TensorPower k n V) hex_q₂
  have hker_rTensor : LinearMap.ker (q₂.rTensor (TensorPower k n V)) =
      LinearMap.range (TensorProduct.mapIncl (relTensorPower R)
        (⊤ : Submodule k (TensorPower k n V))) := by
    rw [LinearMap.exact_iff.1 hex_rTensor]
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨TensorProduct.map LinearMap.id
        (Submodule.topEquiv (R := k) (M := TensorPower k n V)).symm.toLinearMap t, by
        induction t using TensorProduct.inductionOn with
        | tmul r b => rfl
        | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨TensorProduct.map LinearMap.id
        (Submodule.topEquiv (R := k) (M := TensorPower k n V)).toLinearMap t, by
        induction t using TensorProduct.inductionOn with
        | tmul r b => rfl
        | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]⟩
  let toA : ↥(quadraticQuotientPiece R 1) ⊗[k]
        ↥(⊤ : Submodule k (dualCoalgebraPiece R (n + 1))) →ₗ[k]
      QuadraticQuotient R ⊗[k] TensorPower k n V :=
    (q₂.rTensor (TensorPower k n V)) ∘ₗ
      (TensorPower.mulEquiv (R := k) (M := V) (n := 2) (m := n)).symm.toLinearMap ∘ₗ
      (TensorPower.cast k V (by omega : n + 2 = 2 + n)).toLinearMap ∘ₗ toTP
  let fromDiff : priddyTerm R n →ₗ[k] QuadraticQuotient R ⊗[k] TensorPower k n V :=
    (dualCoalgebraPiece R n).subtype.lTensor (QuadraticQuotient R)
  have hcomm : toA = fromDiff ∘ₗ ((priddyDiff R n).hom.restrictScalars k) ∘ₗ
      TensorProduct.mapIncl (quadraticQuotientPiece R 1)
        (⊤ : Submodule k (dualCoalgebraPiece R (n + 1))) := by
    refine TensorProduct.ext' fun a x ↦ ?_
    let v : V := e1 a
    have ha : (a : QuadraticQuotient R) = QuadraticQuotient.ι R v := by
      simp [v, e1]
    have hx_split :
        ((TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := n)).symm
          (priddyCastSucc R n x.1).1) =
        TensorProduct.mapIncl (dualCoalgebraPiece R 1) (dualCoalgebraPiece R n)
          (dualCoalgebraComul R 1 n (priddyCastSucc R n x.1)) :=
      (mapIncl_dualCoalgebraComul R 1 n (priddyCastSucc R n x.1)).symm
    let c := dualCoalgebraComul R 1 n (priddyCastSucc R n x.1)
    have hstep : ∀ s : dualCoalgebraPiece R 1 ⊗[k] dualCoalgebraPiece R n,
        (q₂.rTensor (TensorPower k n V))
          ((TensorPower.mulEquiv (R := k) (M := V) (n := 2) (m := n)).symm
            (TensorPower.cast k V (by omega : n + 2 = 2 + n)
              (TensorPower.cast k V (Nat.add_comm 1 (n + 1))
                (TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := n + 1)
                  ((TauCeti.TensorPower.oneEquiv k V).symm v ⊗ₜ[k]
                    TensorPower.cast k V (Nat.add_comm 1 n)
                      (TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := n)
                        (TensorProduct.mapIncl (dualCoalgebraPiece R 1)
                          (dualCoalgebraPiece R n) s))))))) =
          fromDiff (QuadraticQuotient.ι R v •
            ((priddyOneToQuot R).rTensor (dualCoalgebraPiece R n) s)) := by
      intro s
      induction s using TensorProduct.inductionOn with
      | tmul u y =>
        have hmul :
            (TensorPower.mulEquiv (R := k) (M := V) (n := 2) (m := n)).symm
              (TensorPower.cast k V (by omega : n + 2 = 2 + n)
                (TensorPower.cast k V (Nat.add_comm 1 (n + 1))
                  (TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := n + 1)
                    ((TauCeti.TensorPower.oneEquiv k V).symm v ⊗ₜ[k]
                      TensorPower.cast k V (Nat.add_comm 1 n)
                        (TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := n)
                          (u.1 ⊗ₜ[k] y.1)))))) =
              TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := 1)
                ((TauCeti.TensorPower.oneEquiv k V).symm v ⊗ₜ[k] u.1) ⊗ₜ[k] y.1 := by
          apply (TensorPower.mulEquiv (R := k) (M := V) (n := 2) (m := n)).injective
          rw [LinearEquiv.apply_symm_apply]
          apply toTensorAlgebra_injective_aux (2 + n)
          rw [toTensorAlgebra_cast_aux, toTensorAlgebra_cast_aux, toTensorAlgebra_mulEquiv_aux,
            toTensorAlgebra_cast_aux, toTensorAlgebra_mulEquiv_aux, ← mul_assoc]
          erw [toTensorAlgebra_mulEquiv_aux, toTensorAlgebra_mulEquiv_aux]
        change (q₂.rTensor (TensorPower k n V))
          ((TensorPower.mulEquiv (R := k) (M := V) (n := 2) (m := n)).symm
            (TensorPower.cast k V _
              (TensorPower.cast k V _
                (TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := n + 1)
                  ((TauCeti.TensorPower.oneEquiv k V).symm v ⊗ₜ[k]
                    TensorPower.cast k V _
                      (TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := n)
                        (u.1 ⊗ₜ[k] y.1))))))) = _
        rw [hmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
        change q₂ (TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := 1)
            ((TauCeti.TensorPower.oneEquiv k V).symm v ⊗ₜ[k] u.1)) ⊗ₜ[k] y.1 =
          fromDiff (QuadraticQuotient.ι R v • (priddyOneToQuot R u ⊗ₜ[k] y))
        have hq2 : q₂ (TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := 1)
              ((TauCeti.TensorPower.oneEquiv k V).symm v ⊗ₜ[k] u.1)) =
            QuadraticQuotient.ι R v * priddyOneToQuot R u := by
          simp only [q₂, LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply]
          rw [tensorSquareToTensorAlgebra_tensorPowerTwoEquiv]
          erw [toTensorAlgebra_mulEquiv_aux]
          rw [map_mul]
          have hv1 : QuadraticQuotient.mkAlgHom R (TensorPower.toTensorAlgebra
              ((TauCeti.TensorPower.oneEquiv k V).symm v)) = QuadraticQuotient.ι R v := by
            rw [TauCeti.TensorPower.oneEquiv_symm_apply, TensorPower.toTensorAlgebra_tprod,
              TensorAlgebra.tprod_apply]
            simp
          rw [hv1, mkAlgHom_toTensorAlgebra_one]
        rw [hq2, TensorProduct.smul_tmul', smul_eq_mul]
        rfl
      | add _ _ h₁ h₂ =>
        simp only [map_add, TensorProduct.tmul_add, smul_add, h₁, h₂]
        exact (map_add fromDiff _ _).symm
    have hx_rec : TensorPower.cast k V (Nat.add_comm 1 n)
        (TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := n)
          (TensorProduct.mapIncl (dualCoalgebraPiece R 1) (dualCoalgebraPiece R n) c)) =
        x.1.1 := by
      rw [← hx_split, LinearEquiv.apply_symm_apply]
      change TensorPower.cast k V (Nat.add_comm 1 n)
        (TensorPower.cast k V (Nat.add_comm n 1) x.1.1) = x.1.1
      simp
    have hLHS : toA (a ⊗ₜ[k] x) =
        (q₂.rTensor (TensorPower k n V))
          ((TensorPower.mulEquiv (R := k) (M := V) (n := 2) (m := n)).symm
            (TensorPower.cast k V (by omega : n + 2 = 2 + n)
              (TensorPower.cast k V (Nat.add_comm 1 (n + 1))
                (TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := n + 1)
                  ((TauCeti.TensorPower.oneEquiv k V).symm v ⊗ₜ[k]
                    TensorPower.cast k V (Nat.add_comm 1 n)
                      (TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := n)
                        (TensorProduct.mapIncl (dualCoalgebraPiece R 1)
                          (dualCoalgebraPiece R n) c))))))) := by
      rw [hx_rec]; rfl
    have hRHS : (fromDiff ∘ₗ ((priddyDiff R n).hom.restrictScalars k) ∘ₗ
          TensorProduct.mapIncl (quadraticQuotientPiece R 1)
            (⊤ : Submodule k (dualCoalgebraPiece R (n + 1)))) (a ⊗ₜ[k] x) =
        fromDiff (QuadraticQuotient.ι R v •
          ((priddyOneToQuot R).rTensor (dualCoalgebraPiece R n) c)) := by
      change fromDiff ((priddyDiff R n).hom (a.1 ⊗ₜ[k] x.1)) = _
      rw [priddyDiff_tmul, ← ha]
    exact hLHS.trans ((hstep c).trans hRHS.symm)
  have htoA : toA z₀ = 0 := by
    have h := LinearMap.congr_fun hcomm z₀
    change toA z₀ = fromDiff ((priddyDiff R n).hom
      (TensorProduct.mapIncl (quadraticQuotientPiece R 1)
        (⊤ : Submodule k (dualCoalgebraPiece R (n + 1))) z₀)) at h
    rw [hz₀, hd, map_zero] at h
    exact h
  have hw_zero : w ∈ relSubmodule R (n + 2) 0 := by
    apply relSubmodule_two_add_zero R n
    rw [← hker_rTensor, LinearMap.mem_ker]
    exact htoA
  have hw_mem : w ∈ dualCoalgebraPiece R (n + 2) := by
    rw [mem_dualCoalgebraPiece_iff]
    intro i
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · rw [show i.1 = 0 from hi0]; exact hw_zero
    · have hj := hw_right ⟨i.1 - 1, by omega⟩
      rwa [show 1 + (i.1 - 1) = i.1 by omega] at hj
  refine ⟨(1 : QuadraticQuotient R) ⊗ₜ[k] ⟨w, hw_mem⟩, ?_⟩
  change (priddyDiff R (n + 1)).hom ((1 : QuadraticQuotient R) ⊗ₜ[k] ⟨w, hw_mem⟩) = z
  rw [priddyDiff_tmul, one_smul]
  let incl : QuadraticQuotient R ⊗[k] dualCoalgebraPiece R (n + 1) →ₗ[k]
      QuadraticQuotient R ⊗[k] TensorPower k (n + 1) V :=
    (dualCoalgebraPiece R (n + 1)).subtype.lTensor (QuadraticQuotient R)
  apply Module.Flat.lTensor_preserves_injective_linearMap (M := QuadraticQuotient R)
    (dualCoalgebraPiece R (n + 1)).subtype (dualCoalgebraPiece R (n + 1)).subtype_injective
  have hdiff_eq :
      incl (((priddyOneToQuot R).rTensor (dualCoalgebraPiece R (n + 1)))
        (dualCoalgebraComul R 1 (n + 1) (priddyCastSucc R (n + 1) ⟨w, hw_mem⟩))) =
      ((QuadraticQuotient.ι R ∘ₗ (TauCeti.TensorPower.oneEquiv k V).toLinearMap).rTensor
        (TensorPower k (n + 1) V))
        ((TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := n + 1)).symm
          (TensorPower.cast k V (Nat.add_comm (n + 1) 1) w)) := by
    have hmap : incl.comp ((priddyOneToQuot R).rTensor (dualCoalgebraPiece R (n + 1))) =
        ((QuadraticQuotient.ι R ∘ₗ (TauCeti.TensorPower.oneEquiv k V).toLinearMap).rTensor
          (TensorPower k (n + 1) V)).comp
          (TensorProduct.mapIncl (dualCoalgebraPiece R 1) (dualCoalgebraPiece R (n + 1))) :=
      TensorProduct.ext' fun _ _ ↦ rfl
    rw [← LinearMap.comp_apply incl, hmap, LinearMap.comp_apply, mapIncl_dualCoalgebraComul]
    rfl
  change incl (((priddyOneToQuot R).rTensor (dualCoalgebraPiece R (n + 1)))
      (dualCoalgebraComul R 1 (n + 1) (priddyCastSucc R (n + 1) ⟨w, hw_mem⟩))) = incl z
  rw [hdiff_eq, ← hz₀]
  suffices hsuff : ∀ t : ↥(quadraticQuotientPiece R 1) ⊗[k]
        ↥(⊤ : Submodule k (dualCoalgebraPiece R (n + 1))),
      ((QuadraticQuotient.ι R ∘ₗ (TauCeti.TensorPower.oneEquiv k V).toLinearMap).rTensor
          (TensorPower k (n + 1) V))
        ((TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := n + 1)).symm
          (TensorPower.cast k V (Nat.add_comm (n + 1) 1) (toTP t))) =
        incl (TensorProduct.mapIncl (quadraticQuotientPiece R 1)
          (⊤ : Submodule k (dualCoalgebraPiece R (n + 1))) t) from hsuff z₀
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul a x =>
    have hcastw : TensorPower.cast k V (Nat.add_comm (n + 1) 1) (toTP (a ⊗ₜ[k] x)) =
        TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := n + 1)
          (e1' a ⊗ₜ[k] x.1.1) := by
      apply toTensorAlgebra_injective_aux (1 + (n + 1))
      simp only [toTP, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul]
      rw [toTensorAlgebra_cast_aux, toTensorAlgebra_cast_aux]
      rfl
    rw [hcastw, LinearEquiv.symm_apply_apply, LinearMap.rTensor_tmul, LinearMap.comp_apply,
      LinearEquiv.coe_coe]
    have heq1 : (TauCeti.TensorPower.oneEquiv k V) (e1' a) = e1 a := by
      simp [e1']
    rw [heq1]
    have ha' : QuadraticQuotient.ι R (e1 a) = (a : QuadraticQuotient R) :=
      QuadraticQuotient.ι_pieceOneEquiv_symm_apply R a
    rw [ha']
    rfl
  | add _ _ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂]

private def syzygyObj (R : Submodule k (V ⊗[k] V)) :
    ℕ → GradedModuleCat.{max uK uV} (quadraticQuotientPiece R)
  | 0 => trivialModule R
  | 1 => GradedModuleCat.kernelObj (priddyAugmentation R)
  | k + 2 => GradedModuleCat.kernelObj (priddyDiff R k)

private def syzygyIncl (R : Submodule k (V ⊗[k] V)) :
    (k : ℕ) → syzygyObj R (k + 1) ⟶ priddyTerm R k
  | 0 => GradedModuleCat.kernelι (priddyAugmentation R)
  | k + 1 => GradedModuleCat.kernelι (priddyDiff R k)

private lemma syzygyIncl_hom_eq (R : Submodule k (V ⊗[k] V)) (m : ℕ) :
    (syzygyIncl R m).hom = match m with
      | 0 => (priddyAugmentation R).hom.ker.subtype
      | k + 1 => (priddyDiff R k).hom.ker.subtype := by
  cases m with
  | zero => exact GradedModuleCat.hom_kernelι (priddyAugmentation R)
  | succ k => exact GradedModuleCat.hom_kernelι (priddyDiff R k)

private lemma syzygyIncl_mono (R : Submodule k (V ⊗[k] V)) (m : ℕ) :
    Mono (syzygyIncl R m) := by
  refine (GradedModuleCat.mono_iff_injective (syzygyIncl R m)).2 ?_
  rw [syzygyIncl_hom_eq]
  cases m with
  | zero => exact Submodule.subtype_injective _
  | succ k => exact Submodule.subtype_injective _

private lemma priddyDiff_zero_mem_ker_aug (R : Submodule k (V ⊗[k] V)) (x : priddyTerm R 1) :
    (priddyDiff R 0).hom x ∈ (priddyAugmentation R).hom.ker := by
  rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← GradedModuleCat.hom_comp,
    priddyDiff_zero_comp_priddyAugmentation, GradedModuleCat.hom_zero, LinearMap.zero_apply]

private lemma priddyDiff_succ_mem_ker (R : Submodule k (V ⊗[k] V)) (m : ℕ)
    (x : priddyTerm R (m + 2)) :
    (priddyDiff R (m + 1)).hom x ∈ (priddyDiff R m).hom.ker := by
  rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← GradedModuleCat.hom_comp,
    priddyDiff_comp_priddyDiff, GradedModuleCat.hom_zero, LinearMap.zero_apply]

private def syzygyProj (R : Submodule k (V ⊗[k] V)) :
    (m : ℕ) → priddyTerm R m ⟶ syzygyObj R m
  | 0 => priddyAugmentation R
  | 1 => GradedModuleCat.ofHom
      ((priddyDiff R 0).hom.codRestrict _ (priddyDiff_zero_mem_ker_aug R))
      (TauCeti.LinearMap.isHomogeneous_def.2 fun p x hx ↦ by
        rw [add_zero]
        have hmem := (priddyDiff R 0).isHomogeneous.map_mem hx
        rw [add_zero] at hmem
        exact (GradedModuleCat.mem_kernelCone_pt_piece_iff (priddyAugmentation R)).2 hmem)
  | m + 2 => GradedModuleCat.ofHom
      ((priddyDiff R (m + 1)).hom.codRestrict _ (priddyDiff_succ_mem_ker R m))
      (TauCeti.LinearMap.isHomogeneous_def.2 fun p x hx ↦ by
        rw [add_zero]
        have hmem := (priddyDiff R (m + 1)).isHomogeneous.map_mem hx
        rw [add_zero] at hmem
        exact (GradedModuleCat.mem_kernelCone_pt_piece_iff (priddyDiff R m)).2 hmem)

private lemma syzygyProj_comp_eq_zero (R : Submodule k (V ⊗[k] V)) (m : ℕ) :
    syzygyIncl R m ≫ syzygyProj R m = 0 := by
  ext x
  cases m with
  | zero =>
    have hx := x.2
    rw [LinearMap.mem_ker] at hx
    change (priddyAugmentation R).hom ((syzygyIncl R 0).hom x) = 0
    rw [syzygyIncl_hom_eq]
    exact hx
  | succ k =>
    cases k with
    | zero =>
      apply Subtype.ext
      have hx := x.2
      rw [LinearMap.mem_ker] at hx
      change (priddyDiff R 0).hom ((syzygyIncl R 1).hom x) = 0
      rw [syzygyIncl_hom_eq]
      exact hx
    | succ j =>
      apply Subtype.ext
      have hx := x.2
      rw [LinearMap.mem_ker] at hx
      change (priddyDiff R (j + 1)).hom ((syzygyIncl R (j + 2)).hom x) = 0
      rw [syzygyIncl_hom_eq]
      exact hx

private lemma syzygyShortComplex_exact (R : Submodule k (V ⊗[k] V)) (m : ℕ) :
    (ShortComplex.mk (syzygyIncl R m) (syzygyProj R m) (syzygyProj_comp_eq_zero R m)).Exact := by
  rw [GradedModuleCat.exact_iff, LinearMap.exact_iff]
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  cases m with
  | zero =>
    rw [show (syzygyIncl R 0).hom = (priddyAugmentation R).hom.ker.subtype from
      GradedModuleCat.hom_kernelι (priddyAugmentation R)]
    refine ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨⟨y, hy⟩, hyx⟩ ↦ by subst hyx; exact hy⟩
  | succ k =>
    cases k with
    | zero =>
      rw [show (syzygyIncl R 1).hom = (priddyDiff R 0).hom.ker.subtype from
        GradedModuleCat.hom_kernelι (priddyDiff R 0)]
      refine ⟨fun hx ↦ ⟨⟨x, Subtype.ext_iff.1 hx⟩, rfl⟩,
        fun ⟨⟨y, hy⟩, hyx⟩ ↦ by subst hyx; exact Subtype.ext hy⟩
    | succ j =>
      rw [show (syzygyIncl R (j + 2)).hom = (priddyDiff R (j + 1)).hom.ker.subtype from
        GradedModuleCat.hom_kernelι (priddyDiff R (j + 1))]
      refine ⟨fun hx ↦ ⟨⟨x, Subtype.ext_iff.1 hx⟩, rfl⟩,
        fun ⟨⟨y, hy⟩, hyx⟩ ↦ by subst hyx; exact Subtype.ext hy⟩

private lemma syzygyProj_epi (R : Submodule k (V ⊗[k] V)) (m : ℕ)
    (hex : ∀ j : ℕ, j + 1 < m → (priddyKoszulComplex R).ExactAt (j + 1)) :
    Epi (syzygyProj R m) := by
  rw [GradedModuleCat.epi_iff_surjective]
  cases m with
  | zero => exact priddyAugmentation_surjective R
  | succ k =>
    cases k with
    | zero =>
      rintro ⟨x, hx⟩
      rw [LinearMap.mem_ker] at hx
      obtain ⟨y, hy⟩ :=
        (GradedModuleCat.exact_iff.1 (priddyKoszulComplex_shortComplex_exact R) x).1 hx
      exact ⟨y, Subtype.ext hy⟩
    | succ j =>
      rintro ⟨x, hx⟩
      rw [LinearMap.mem_ker] at hx
      have hEx := (priddyKoszulComplex_exactAt_succ_iff R j).1 (hex j (by omega))
      obtain ⟨y, hy⟩ := (hEx x).1 hx
      exact ⟨y, Subtype.ext hy⟩

private lemma syzygyShortComplex_shortExact (R : Submodule k (V ⊗[k] V)) (m : ℕ)
    (hex : ∀ j : ℕ, j + 1 < m → (priddyKoszulComplex R).ExactAt (j + 1)) :
    (ShortComplex.mk (syzygyIncl R m) (syzygyProj R m)
      (syzygyProj_comp_eq_zero R m)).ShortExact where
  exact := syzygyShortComplex_exact R m
  mono_f := syzygyIncl_mono R m
  epi_g := syzygyProj_epi R m hex

private lemma subsingleton_hom_priddyTerm_shiftTrivial (R : Submodule k (V ⊗[k] V))
    (m : ℕ) {p : ℤ} (hmp : (m : ℤ) ≠ p) :
    Subsingleton (priddyTerm R m ⟶ (trivialModule R).shiftObj p) := by
  refine ⟨fun f g ↦ ?_⟩
  apply priddyTerm_hom_ext R m
  intro x
  have hx : ((1 : QuadraticQuotient R) ⊗ₜ[k] x : priddyTerm R m) ∈
      (priddyTerm R m).grading.piece m := by
    simpa using tmul_mem_priddyTerm_piece R m
      (SetLike.GradedOne.one_mem : (1 : QuadraticQuotient R) ∈ quadraticQuotientPiece R 0) x
  have hf := GradedModuleCat.map_mem f hx
  have hg := GradedModuleCat.map_mem g hx
  rw [GradedModuleCat.mem_shiftObj_piece_iff, trivialModule_piece_ne_zero R (by omega),
    Submodule.mem_bot] at hf hg
  exact hf.trans hg.symm

private lemma subsingleton_hom_ker_priddyDiff_of_subsingleton_ext_shift
    (R : Submodule k (V ⊗[k] V)) (n : ℕ) (p : ℤ) (hp : (n + 2 : ℤ) < p)
    (hex : ∀ j : ℕ, j < n → (priddyKoszulComplex R).ExactAt (j + 1))
    (hExt : Subsingleton (Ext.{max uK uV} (trivialModule R) ((trivialModule R).shiftObj p)
      (n + 2))) :
    Subsingleton (GradedModuleCat.kernelObj (priddyDiff R n) ⟶ (trivialModule R).shiftObj p) := by
  let _ : HasExt.{max uK uV} (GradedModuleCat.{max uK uV} (quadraticQuotientPiece R)) :=
    hasExt_quadraticQuotient R
  have hshift : ∀ k : ℕ, k ≤ n + 1 →
      Subsingleton (Ext.{max uK uV} (syzygyObj R k) ((trivialModule R).shiftObj p)
        (n + 2 - k)) := by
    intro k hk
    induction k with
    | zero => simpa [syzygyObj] using hExt
    | succ k ih =>
      have ih' := ih (by omega)
      have hS := syzygyShortComplex_shortExact R k (fun j hj ↦ hex j (by omega))
      obtain ⟨m, hm⟩ : ∃ m : ℕ, n + 2 - (k + 1) = m + 1 := ⟨n - k, by omega⟩
      have hm1 : n + 2 - k = m + 2 := by omega
      have hzero : ∀ e : Ext.{max uK uV} (syzygyObj R k) ((trivialModule R).shiftObj p)
          (m + 2), e = 0 := fun e ↦ (hm1 ▸ ih').elim e 0
      rw [hm]
      exact ⟨fun x y ↦ (hS.ext_X₁_eq_zero_of_ext_X₃_eq_zero hzero x).trans
        (hS.ext_X₁_eq_zero_of_ext_X₃_eq_zero hzero y).symm⟩
  have hExt1 : Subsingleton (Ext.{max uK uV} (syzygyObj R (n + 1))
      ((trivialModule R).shiftObj p) 1) := by
    simpa [show n + 2 - (n + 1) = 1 by omega] using hshift (n + 1) le_rfl
  have hSn1 := syzygyShortComplex_shortExact R (n + 1) (fun j hj ↦ hex j (by omega))
  let eHC := TauCeti.homCokernelEquivExt k hSn1 ((trivialModule R).shiftObj p)
  have hSubHC : Subsingleton (TauCeti.HomCokernel k (syzygyIncl R (n + 1))
      ((trivialModule R).shiftObj p)) := eHC.toEquiv.subsingleton
  have hSubP : Subsingleton (priddyTerm R (n + 1) ⟶ (trivialModule R).shiftObj p) :=
    subsingleton_hom_priddyTerm_shiftTrivial R (n + 1) (by omega)
  have hrange : (CategoryTheory.Linear.leftComp k ((trivialModule R).shiftObj p)
      (syzygyIncl R (n + 1))).range = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨g, rfl⟩
    rw [Submodule.mem_bot, hSubP.elim g 0, map_zero]
  refine ⟨fun f₁ f₂ ↦ ?_⟩
  let f₁' : syzygyObj R (n + 2) ⟶ (trivialModule R).shiftObj p := f₁
  let f₂' : syzygyObj R (n + 2) ⟶ (trivialModule R).shiftObj p := f₂
  have hq : Submodule.Quotient.mk (p := (CategoryTheory.Linear.leftComp k
      ((trivialModule R).shiftObj p) (syzygyIncl R (n + 1))).range) f₁' =
      Submodule.Quotient.mk f₂' := hSubHC.elim _ _
  rw [Submodule.Quotient.eq, hrange, Submodule.mem_bot, sub_eq_zero] at hq
  exact hq

private lemma graded_exactAt_succ_of_pieces (R : Submodule k (V ⊗[k] V)) (n : ℕ)
    (hpieces : ∀ (p : ℤ) (z : priddyTerm R (n + 1)),
      z ∈ (priddyTerm R (n + 1)).grading.piece p →
      (priddyDiff R n).hom z = 0 →
      ∃ w : priddyTerm R (n + 2), (priddyDiff R (n + 1)).hom w = z) :
    (priddyKoszulComplex R).ExactAt (n + 1) := by
  rw [priddyKoszulComplex_exactAt_succ_iff]
  intro z
  refine ⟨fun hz ↦ ?_, fun ⟨w, hw⟩ ↦ by
    rw [← hw, ← LinearMap.comp_apply, ← GradedModuleCat.hom_comp, priddyDiff_comp_priddyDiff,
      GradedModuleCat.hom_zero, LinearMap.zero_apply]⟩
  classical
  let G := (priddyTerm R (n + 1)).grading.piece
  have hz_sum : z = ∑ p ∈ (DirectSum.decompose G z).support,
      (DirectSum.decompose G z p : priddyTerm R (n + 1)) :=
    (DirectSum.sum_support_decompose G z).symm
  have hcomp_ker : ∀ p : ℤ,
      (priddyDiff R n).hom (DirectSum.decompose G z p : priddyTerm R (n + 1)) = 0 := by
    have h0 : DirectSum.decomposeAddEquiv ((priddyTerm R n).grading.piece)
        ((priddyDiff R n).hom z) = 0 := by rw [hz, map_zero]
    intro p
    have hp := congrArg (fun f ↦ (f p : priddyTerm R n)) h0
    change (DirectSum.decompose ((priddyTerm R n).grading.piece) ((priddyDiff R n).hom z) p :
      priddyTerm R n) = 0 at hp
    have hdec := (priddyDiff R n).isHomogeneous.map_decompose p z
    rw [add_zero] at hdec
    rw [← hp]
    exact hdec
  have hpart : ∀ p : ℤ, ∃ w : priddyTerm R (n + 2),
      (priddyDiff R (n + 1)).hom w = (DirectSum.decompose G z p : priddyTerm R (n + 1)) :=
    fun p ↦ hpieces p _ (DirectSum.decompose G z p).2 (hcomp_ker p)
  choose ws hws using hpart
  refine ⟨∑ p ∈ (DirectSum.decompose G z).support, ws p, ?_⟩
  rw [map_sum]
  conv_rhs => rw [hz_sum]
  exact Finset.sum_congr rfl fun p _ ↦ hws p

private lemma decompose_eq_zero_of_mem_positive_pieces (R : Submodule k (V ⊗[k] V))
    {a : QuadraticQuotient R}
    (ha : a ∈ ⨆ (i : ℤ) (_ : 0 < i), quadraticQuotientPiece R i) {i : ℤ} (hi : i ≤ 0) :
    DirectSum.decompose (quadraticQuotientPiece R) a i = 0 := by
  let S : Submodule k (QuadraticQuotient R) :=
    { carrier := { b | ∀ j : ℤ, j ≤ 0 → DirectSum.decompose (quadraticQuotientPiece R) b j = 0 }
      zero_mem' := fun _ _ ↦ by simp
      add_mem' := fun hb₁ hb₂ j hj ↦ by simp [hb₁ j hj, hb₂ j hj]
      smul_mem' := fun c _ hb j hj ↦ by
        rw [DirectSum.decompose_smul, DirectSum.smul_apply, hb j hj, smul_zero] }
  have hle : (⨆ (i : ℤ) (_ : 0 < i), quadraticQuotientPiece R i) ≤ S :=
    iSup₂_le fun m hm b hb j hj ↦
      Subtype.ext (DirectSum.decompose_of_mem_ne (quadraticQuotientPiece R) hb (by omega))
  exact hle ha i hi

private lemma ker_priddyDiff_piece_le_positive_smul (R : Submodule k (V ⊗[k] V)) (n : ℕ)
    (q : ℤ)
    (hSub : Subsingleton (GradedModuleCat.kernelObj (priddyDiff R n) ⟶
      (trivialModule R).shiftObj q)) :
    (GradedModuleCat.kernelObj (priddyDiff R n)).grading.piece q ≤
      (⨆ (i : ℤ) (_ : 0 < i), quadraticQuotientPiece R i) •
        (⊤ : Submodule k (GradedModuleCat.kernelObj (priddyDiff R n))) := by
  let K := GradedModuleCat.kernelObj (priddyDiff R n)
  let Q := K.degreeQuotient q
  have hQ : ∀ r, r ≠ q → Q.grading.piece r = ⊥ :=
    fun _ hr ↦ K.degreeQuotient_piece_eq_bot hr
  refine K.piece_le_positive_smul_top_of_subsingleton_hom
    (fun _ hp ↦ quadraticQuotientPiece_neg R hp) q (subsingleton_of_forall_eq 0 fun f ↦ ?_)
  by_contra hf0
  have hne : ∃ x : Q, x ≠ 0 := by
    by_contra hzero; push Not at hzero; exact hf0 (by ext u; exact hzero (f.hom u))
  obtain ⟨x, hx0⟩ := hne
  obtain ⟨φ, _, hφx⟩ := LinearMap.exists_extend_of_notMem
    (0 : (⊥ : Submodule k Q) →ₗ[k] k) (by simpa using hx0) (1 : k)
  obtain ⟨y', hy'⟩ := K.degreeQuotientπ_surjective q x
  have h0 := congrArg (fun g : K ⟶ (trivialModule R).shiftObj q ↦ g.hom y')
    (hSub.elim (K.degreeQuotientπ q ≫ ofLinearMapToShiftTrivial R hQ φ) 0)
  simp only [GradedModuleCat.hom_comp, LinearMap.comp_apply, hy', GradedModuleCat.hom_zero,
    LinearMap.zero_apply] at h0
  have h0' : (ofLinearMapToShiftTrivial R hQ φ).hom x = 0 := h0
  rw [ofLinearMapToShiftTrivial_apply, hφx] at h0'
  exact one_ne_zero (congrArg ULift.down h0')

private lemma ker_priddyDiff_mem_range_of_mem_positive_smul (R : Submodule k (V ⊗[k] V))
    (n : ℕ) (q : ℤ)
    (ih : ∀ r < q, ∀ y ∈ (priddyTerm R (n + 1)).grading.piece r,
      (priddyDiff R n).hom y = 0 →
      ∃ w : priddyTerm R (n + 2), (priddyDiff R (n + 1)).hom w = y)
    {y : priddyTerm R (n + 1)} (hy : y ∈ (priddyTerm R (n + 1)).grading.piece q)
    (hdy : (priddyDiff R n).hom y = 0)
    (hy_smul : (⟨y, hdy⟩ : GradedModuleCat.kernelObj (priddyDiff R n)) ∈
      (⨆ (i : ℤ) (_ : 0 < i), quadraticQuotientPiece R i) •
        (⊤ : Submodule k (GradedModuleCat.kernelObj (priddyDiff R n)))) :
    ∃ w : priddyTerm R (n + 2), (priddyDiff R (n + 1)).hom w = y := by
  classical
  let K := GradedModuleCat.kernelObj (priddyDiff R n)
  let P : Submodule (QuadraticQuotient R) K :=
    { carrier := { u : K | ∃ w : priddyTerm R (n + 2), (priddyDiff R (n + 1)).hom w = u.1 }
      zero_mem' := ⟨0, map_zero _⟩
      add_mem' := fun ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦ ⟨w₁ + w₂, by rw [map_add, hw₁, hw₂]; rfl⟩
      smul_mem' := fun a _ ⟨w, hw⟩ ↦ ⟨a • w, by rw [LinearMap.map_smul, hw]; rfl⟩ }
  let proj : K →+ K.grading.piece q :=
    { toFun := fun u ↦ DirectSum.decompose K.grading.piece u q
      map_zero' := by simp
      map_add' := fun u₁ u₂ ↦ by simp }
  have hproj_mem : ∀ u ∈ (⨆ (i : ℤ) (_ : 0 < i), quadraticQuotientPiece R i) •
        (⊤ : Submodule k K), (proj u : K) ∈ P := by
    intro u hu
    refine Submodule.smul_induction_on
      (p := fun u ↦ (proj u : K) ∈ P) hu (fun a ha v _ ↦ ?_)
      fun _ _ hx₁ hx₂ ↦ by
        rw [map_add, Submodule.coe_add]
        exact P.add_mem hx₁ hx₂
    rw [← DirectSum.sum_support_decompose (quadraticQuotientPiece R) a, Finset.sum_smul, map_sum]
    simp only [AddSubmonoidClass.coe_finsetSum]
    refine Submodule.sum_mem P fun i hi ↦ ?_
    have hi_pos : 0 < i := by
      by_contra hle
      have hz := decompose_eq_zero_of_mem_positive_pieces R ha (not_lt.1 hle)
      exact (DFinsupp.mem_support_iff.1 hi) hz
    rw [← DirectSum.sum_support_decompose K.grading.piece v, Finset.smul_sum, map_sum]
    simp only [AddSubmonoidClass.coe_finsetSum]
    refine Submodule.sum_mem P fun r _ ↦ ?_
    let a_i : QuadraticQuotient R := DirectSum.decompose (quadraticQuotientPiece R) a i
    let v_r : K := DirectSum.decompose K.grading.piece v r
    let _ := K.gradedSMul
    have hdeg : a_i • v_r ∈ K.grading.piece (i + r) :=
      SetLike.GradedSMul.smul_mem (DirectSum.decompose (quadraticQuotientPiece R) a i).2
        (DirectSum.decompose K.grading.piece v r).2
    change (DirectSum.decompose K.grading.piece (a_i • v_r) q : K) ∈ P
    by_cases hir : i + r = q
    · have hdeg' : a_i • v_r ∈ K.grading.piece q := hir ▸ hdeg
      rw [DirectSum.decompose_of_mem_same K.grading.piece hdeg']
      have hr_lt : r < q := by omega
      have hvr_mem : (v_r : priddyTerm R (n + 1)) ∈ (priddyTerm R (n + 1)).grading.piece r :=
        (GradedModuleCat.mem_kernelCone_pt_piece_iff (priddyDiff R n)).1
          (DirectSum.decompose K.grading.piece v r).2
      obtain ⟨w, hw⟩ := ih r hr_lt v_r.1 hvr_mem v_r.2
      exact P.smul_mem a_i ⟨w, hw⟩
    · rw [DirectSum.decompose_of_mem_ne K.grading.piece hdeg hir]
      exact P.zero_mem
  have hyK : (⟨y, hdy⟩ : K) ∈ K.grading.piece q := by
    simpa [K, TauCeti.InternalGrading.mem_submodule_piece] using hy
  have hself := hproj_mem ⟨y, hdy⟩ hy_smul
  change (DirectSum.decompose K.grading.piece (⟨y, hdy⟩ : K) q : K) ∈ P at hself
  rw [DirectSum.decompose_of_mem_same K.grading.piece hyK] at hself
  exact hself

private lemma priddyKoszulComplex_exactAt_of_subsingleton_ext
    (R : Submodule k (V ⊗[k] V)) (n : ℕ)
    (hex : ∀ j : ℕ, j < n → (priddyKoszulComplex R).ExactAt (j + 1))
    (hExt : ∀ p : ℤ, (n + 2 : ℤ) ≠ p →
      Subsingleton (Ext.{max uK uV} (trivialModule R) ((trivialModule R).shiftObj p) (n + 2))) :
    (priddyKoszulComplex R).ExactAt (n + 1) := by
  apply graded_exactAt_succ_of_pieces R n
  intro p z hz hd
  have hm : ∀ m : ℕ, ∀ q : ℤ, q < (n + 2 : ℤ) + m →
      ∀ y : priddyTerm R (n + 1), y ∈ (priddyTerm R (n + 1)).grading.piece q →
      (priddyDiff R n).hom y = 0 →
      ∃ w : priddyTerm R (n + 2), (priddyDiff R (n + 1)).hom w = y := by
    intro m
    induction m with
    | zero =>
      intro q hq y hy hdy
      have hq' : q < (n + 2 : ℤ) := by omega
      rcases lt_trichotomy q (n + 1 : ℤ) with hlt | heq | hgt
      · rw [priddyTerm_piece_eq_bot_of_lt R (n + 1) hlt, Submodule.mem_bot] at hy
        exact ⟨0, by rw [map_zero, hy]⟩
      · subst heq
        exact ⟨0, by rw [map_zero, (priddyDiff_inj_on_min_piece R n hy hdy).symm]⟩
      · omega
    | succ m ih =>
      intro q hq y hy hdy
      rcases lt_or_eq_of_le (show q ≤ (n + 2 : ℤ) + m by omega) with hlt | heq
      · exact ih q hlt y hy hdy
      · subst heq
        rcases eq_or_lt_of_le (show (0 : ℕ) ≤ m from Nat.zero_le m) with hm0 | hmpos
        · subst hm0
          rw [Nat.cast_zero, add_zero] at hy
          exact priddyKoszulComplex_exactAt_succ_in_deg_add_two R n hy hdy
        · have hSub := subsingleton_hom_ker_priddyDiff_of_subsingleton_ext_shift R n
            ((n + 2 : ℤ) + m) (by omega) hex (hExt ((n + 2 : ℤ) + m) (by omega))
          have hK_le := ker_priddyDiff_piece_le_positive_smul R n ((n + 2 : ℤ) + m) hSub
          have hyK : (⟨y, hdy⟩ : GradedModuleCat.kernelObj (priddyDiff R n)) ∈
              (GradedModuleCat.kernelObj (priddyDiff R n)).grading.piece ((n + 2 : ℤ) + m) := by
            simpa [TauCeti.InternalGrading.mem_submodule_piece] using hy
          exact ker_priddyDiff_mem_range_of_mem_positive_smul R n ((n + 2 : ℤ) + m)
            ih hy hdy (hK_le hyK)
  rcases le_or_gt p (n + 2 : ℤ) with hle | hgt
  · exact hm 1 p (by omega) z hz hd
  · obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, p = (n + 2 : ℤ) + m := ⟨(p - (n + 2)).toNat, by omega⟩
    subst hm_eq
    exact hm (m + 1) _ (by omega) z hz hd

/-- If diagonal Ext against shifts of `trivialModule R` vanishes off the diagonal, then
`QuadraticQuotient R` is Koszul (`IsKoszulQuadratic R`). -/
theorem isKoszulQuadratic_of_forall_subsingleton_ext_shift (R : Submodule k (V ⊗[k] V))
    (hExt : ∀ (n : ℕ) (p : ℤ), (n : ℤ) ≠ p →
      Subsingleton (Ext.{max uK uV} (trivialModule R) ((trivialModule R).shiftObj p) n)) :
    IsKoszulQuadratic R := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    exact priddyKoszulComplex_exactAt_of_subsingleton_ext R n ih
      fun p hp ↦ hExt (n + 2) p (by exact_mod_cast hp)

/-- **Koszul characterization via linear resolutions**: `QuadraticQuotient R` is Koszul if and
only if `trivialModule R` admits a linear graded projective resolution. -/
theorem isKoszulQuadratic_iff_exists_isLinear (R : Submodule k (V ⊗[k] V)) :
    IsKoszulQuadratic R ↔
      ∃ r : GradedProjectiveResolution.{uK, max uK uV, max uK uV, max uK uV}
        (quadraticQuotientPiece R) (trivialModule R).grading, r.IsLinear :=
  ⟨fun h ↦ ⟨priddyResolution R h, priddyResolution_isLinear R h⟩,
    fun hr ↦ isKoszulQuadratic_of_forall_subsingleton_ext_shift R
      ((exists_isLinear_trivialModule_iff_subsingleton_ext_shift R).1 hr)⟩

/-- **Koszul characterization via diagonal Ext vanishing**: `QuadraticQuotient R` is Koszul if and
only if `Ext^n_A(k, k(p))` vanishes whenever `(n : ℤ) ≠ p`. -/
theorem isKoszulQuadratic_iff_subsingleton_ext_shift (R : Submodule k (V ⊗[k] V)) :
    IsKoszulQuadratic R ↔
      ∀ (n : ℕ) (p : ℤ), (n : ℤ) ≠ p →
        Subsingleton (Ext.{max uK uV} (trivialModule R) ((trivialModule R).shiftObj p) n) :=
  (isKoszulQuadratic_iff_exists_isLinear R).trans
    (exists_isLinear_trivialModule_iff_subsingleton_ext_shift R)

private def priddyTermLiftShiftTrivial (R : Submodule k (V ⊗[k] V)) (n : ℕ)
    (φ : Module.Dual k (dualCoalgebraPiece R n)) :
    priddyTerm R n ⟶ (trivialModule R).shiftObj n :=
  let gK : (QuadraticQuotient R ⊗[k] dualCoalgebraPiece R n) →ₗ[k] k :=
    φ ∘ₗ (TensorProduct.lid k (dualCoalgebraPiece R n)).toLinearMap ∘ₗ
      ((aug R).toLinearMap.rTensor (dualCoalgebraPiece R n))
  let _ := ((trivialModule R).shiftObj n).isModule
  let gA : priddyTerm R n →ₗ[QuadraticQuotient R] ((trivialModule R).shiftObj n).carrier :=
    { toFun := fun z ↦ ULift.up (gK z)
      map_add' := fun z₁ z₂ ↦ ULift.ext (gK.map_add z₁ z₂)
      map_smul' := fun a z ↦ by
        apply ULift.ext
        change gK (a • (z : QuadraticQuotient R ⊗[k] dualCoalgebraPiece R n)) =
          aug R a * gK z
        induction (z : QuadraticQuotient R ⊗[k] dualCoalgebraPiece R n)
            using TensorProduct.inductionOn with
        | tmul b x =>
          change gK ((a * b) ⊗ₜ[k] x) = aug R a * gK (b ⊗ₜ[k] x)
          simp only [gK, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul,
            AlgHom.toLinearMap_apply, map_mul, TensorProduct.lid_tmul, smul_eq_mul, map_smul]
          ring
        | add t₁ t₂ ht₁ ht₂ =>
          change gK (a • (t₁ + t₂)) = aug R a * gK (t₁ + t₂)
          rw [smul_add, map_add, map_add, mul_add]
          exact congrArg₂ (· + ·) ht₁ ht₂ }
  GradedModuleCat.ofHom gA <| TauCeti.LinearMap.isHomogeneous_def.2 fun q z hz ↦ by
    rw [add_zero, GradedModuleCat.mem_shiftObj_piece_iff]
    by_cases hq : q = (n : ℤ)
    · subst hq; rw [sub_self, trivialModule_piece_zero]; exact Submodule.mem_top
    · rw [trivialModule_piece_ne_zero R (by omega), Submodule.mem_bot]
      apply ULift.ext
      obtain ⟨w, hw⟩ := (mem_priddyTerm_piece_iff R n q z).1 hz
      suffices h0 : ∀ t : ↥(quadraticQuotientPiece R (q - n)) ⊗[k]
            ↥(⊤ : Submodule k (dualCoalgebraPiece R n)),
          gK (TensorProduct.mapIncl (quadraticQuotientPiece R (q - n))
            (⊤ : Submodule k (dualCoalgebraPiece R n)) t) = 0 from hw ▸ h0 w
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul a x =>
        have ha0 : aug R a.1 = 0 := by
          rcases lt_or_gt_of_ne (show q - n ≠ 0 by omega) with hlt | hgt
          · have ha_bot : a.1 ∈ (⊥ : Submodule k (QuadraticQuotient R)) :=
              (quadraticQuotientPiece_neg R hlt) ▸ a.2
            rw [Submodule.mem_bot] at ha_bot
            simp [ha_bot]
          · exact aug_eq_zero_of_mem_piece R hgt a.2
        change gK (a.1 ⊗ₜ[k] x.1) = 0
        simp only [gK, LinearMap.comp_apply, LinearMap.rTensor_tmul,
          AlgHom.toLinearMap_apply, ha0, TensorProduct.zero_tmul, map_zero]
      | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]

private lemma priddyTermLiftShiftTrivial_one_tmul (R : Submodule k (V ⊗[k] V)) (n : ℕ)
    (φ : Module.Dual k (dualCoalgebraPiece R n)) (x : dualCoalgebraPiece R n) :
    ((priddyTermLiftShiftTrivial R n φ).hom ((1 : QuadraticQuotient R) ⊗ₜ[k] x)).down = φ x := by
  change φ ((TensorProduct.lid k (dualCoalgebraPiece R n))
    (((aug R).toLinearMap.rTensor (dualCoalgebraPiece R n))
      ((1 : QuadraticQuotient R) ⊗ₜ[k] x))) = φ x
  rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one, TensorProduct.lid_tmul,
    one_smul]

private def priddyTermHomShiftTrivialEquiv (R : Submodule k (V ⊗[k] V)) (n : ℕ) :
    (priddyTerm R n ⟶ (trivialModule R).shiftObj n) ≃ₗ[k]
      Module.Dual k (dualCoalgebraPiece R n) where
  toFun f :=
    { toFun := fun x ↦ (f.hom ((1 : QuadraticQuotient R) ⊗ₜ[k] x)).down
      map_add' := fun x₁ x₂ ↦ by
        rw [TensorProduct.tmul_add]
        exact congrArg ULift.down (f.hom.map_add _ _)
      map_smul' := fun c x ↦ by
        have hsm : ((1 : QuadraticQuotient R) ⊗ₜ[k] (c • x) : priddyTerm R n) =
            c • ((1 : QuadraticQuotient R) ⊗ₜ[k] x : priddyTerm R n) := by
          change (1 : QuadraticQuotient R) ⊗ₜ[k] (c • x) =
            c • ((1 : QuadraticQuotient R) ⊗ₜ[k] x)
          rw [TensorProduct.tmul_smul]
        change (f.hom ((1 : QuadraticQuotient R) ⊗ₜ[k] (c • x))).down = _
        rw [hsm]
        exact congrArg ULift.down ((f.hom.restrictScalars k).map_smul c
          ((1 : QuadraticQuotient R) ⊗ₜ[k] x)) }
  invFun := priddyTermLiftShiftTrivial R n
  left_inv f := by
    apply priddyTerm_hom_ext R n
    intro x
    apply ULift.ext
    exact priddyTermLiftShiftTrivial_one_tmul R n _ x
  right_inv φ := by
    ext x
    exact priddyTermLiftShiftTrivial_one_tmul R n φ x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def priddyRes (R : Submodule k (V ⊗[k] V)) (hK : IsKoszulQuadratic R) :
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
  exact_d_d n := (priddyKoszulComplex_exactAt_succ_iff R n).1 (hK n)

private lemma priddyRes_isMinimal (R : Submodule k (V ⊗[k] V)) (hK : IsKoszulQuadratic R) :
    (priddyRes R hK).IsMinimal :=
  GradedProjectiveResolution.isMinimal_iff.2 fun n x ↦ priddyDiff_mem_posIdeal R n x

/-- Explicit `k`-linear equivalence `Ext^{n,n}_A(k, k) ≃ₗ[k] Module.Dual k (dualCoalgebraPiece R n)`
for any Koszul quadratic algebra `QuadraticQuotient R` (without finite-dimensionality). -/
def diagonalExtEquivDual {R : Submodule k (V ⊗[k] V)} (hK : IsKoszulQuadratic R) (n : ℕ) :
    Ext.{max uK uV} (trivialModule R) ((trivialModule R).shiftObj n) n ≃ₗ[k]
      Module.Dual k (dualCoalgebraPiece R n) :=
  have hshift : ∀ q, q ≠ (n : ℤ) → ((trivialModule R).shiftObj n).grading.piece q = ⊥ := by
    simpa using GradedModuleCat.shiftObj_piece_eq_bot_of_concentrated
      (fun _ hq ↦ trivialModule_piece_ne_zero R hq) n
  ((priddyRes_isMinimal R hK).extLinearEquiv
    (((trivialModule R).shiftObj n).positive_smul_top_eq_bot_of_concentrated n hshift) n).symm.trans
    (priddyTermHomShiftTrivialEquiv R n)

/-- Explicit `k`-linear equivalence `Ext^{n,n}_A(k, k) ≃ₗ[k] (A^!)_n` for a finite-dimensional
Koszul quadratic algebra `QuadraticQuotient R`. -/
def diagonalExtEquiv [FiniteDimensional k V] {R : Submodule k (V ⊗[k] V)}
    (hK : IsKoszulQuadratic R) (n : ℕ) :
    Ext.{max uK uV} (trivialModule R) ((trivialModule R).shiftObj n) n ≃ₗ[k]
      quadraticQuotientPiece (dualRel R) n :=
  have _ : Module.Finite k (quadraticQuotientPiece (dualRel R) n) :=
    Module.Finite.of_surjective (tensorPowerToQuadraticQuotientPiece (dualRel R) n)
      (tensorPowerToQuadraticQuotientPiece_surjective (dualRel R) n)
  (diagonalExtEquivDual hK n).trans
    ((dualCoalgebraPieceEquivDual R n).symm.dualMap.trans
      (Module.evalEquiv k (quadraticQuotientPiece (dualRel R) n)).symm)

end KoszulDefAndExt

section Witness

private lemma free2_dualCoalgebraPiece_subsingleton (n : ℕ) :
    Subsingleton (dualCoalgebraPiece
      (⊥ : Submodule ℚ ((Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ))) (n + 2)) :=
  ⟨fun a b ↦ by
    let R : Submodule ℚ ((Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ)) := ⊥
    have hz : ∀ x : dualCoalgebraPiece R (n + 2), x.1 = 0 := fun x ↦ by
      have hrel := (mem_dualCoalgebraPiece_iff R (n + 2) x.1).mp x.2 ⟨0, by omega⟩
      rw [relSubmodule_of_le R (by omega)] at hrel
      have hrbot : relTensorPower R = ⊥ := by rw [relTensorPower_eq_map, Submodule.map_bot]
      have hsub1 : ∀ t : ↥(relTensorPower R) ⊗[ℚ]
            ↥(⊤ : Submodule ℚ (TensorPower ℚ n (Fin 2 → ℚ))),
          TensorProduct.mapIncl (relTensorPower R) ⊤ t = 0 := fun t ↦ by
        induction t using TensorProduct.inductionOn with
        | add _ _ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
        | tmul r b =>
          have hr0 : r = 0 := Subtype.ext ((Submodule.mem_bot ℚ).mp (hrbot ▸ r.2))
          rw [hr0, TensorProduct.zero_tmul, map_zero]
      have hsub2 : ∀ t : ↥(⊤ : Submodule ℚ (TensorPower ℚ 0 (Fin 2 → ℚ))) ⊗[ℚ]
            ↥(LinearMap.range (TensorProduct.mapIncl (relTensorPower R)
              (⊤ : Submodule ℚ (TensorPower ℚ n (Fin 2 → ℚ))))),
          TensorProduct.mapIncl ⊤ (LinearMap.range (TensorProduct.mapIncl (relTensorPower R)
            (⊤ : Submodule ℚ (TensorPower ℚ n (Fin 2 → ℚ))))) t = 0 := fun t ↦ by
        induction t using TensorProduct.inductionOn with
        | add _ _ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
        | tmul a c =>
          obtain ⟨t₀, ht₀⟩ := c.2
          have hc0 : c = 0 := Subtype.ext (ht₀ ▸ hsub1 t₀)
          rw [hc0, TensorProduct.tmul_zero, map_zero]
      obtain ⟨t, ht, hxt⟩ := hrel
      obtain ⟨t', rfl⟩ := ht
      rw [hsub2 t', map_zero] at hxt
      exact hxt.symm
    exact Subtype.ext ((hz a).trans (hz b).symm)⟩

private lemma free2_priddyDiff_zero_eq_zero
    (z : (priddyTerm (⊥ : Submodule ℚ ((Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ))) 1).carrier)
    (hz : (priddyDiff (⊥ : Submodule ℚ ((Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ))) 0).hom z = 0) :
    z = 0 := by
  classical
  let R : Submodule ℚ ((Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ)) := ⊥
  let f₀ : (Fin 2 → ℚ) →ₗ[ℚ] MonoidAlgebra ℚ (FreeMonoid (Fin 2)) :=
    { toFun := fun v ↦
        v 0 • MonoidAlgebra.single (FreeMonoid.of 0) 1 +
          v 1 • MonoidAlgebra.single (FreeMonoid.of 1) 1
      map_add' := fun u v ↦ by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun c v ↦ by simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul,
        smul_add, mul_smul] }
  let F : QuadraticQuotient R →ₐ[ℚ] MonoidAlgebra ℚ (FreeMonoid (Fin 2)) :=
    QuadraticQuotient.liftAlgHom R f₀ fun r hr ↦ by
      rw [Submodule.mem_bot ℚ] at hr; subst hr; simp
  let G : MonoidAlgebra ℚ (FreeMonoid (Fin 2)) →ₐ[ℚ] QuadraticQuotient R :=
    MonoidAlgebra.lift ℚ (QuadraticQuotient R) (FreeMonoid (Fin 2))
      (FreeMonoid.lift fun i : Fin 2 ↦ QuadraticQuotient.ι R (Pi.single i 1))
  have hGF : ∀ a, G (F a) = a := fun a ↦ by
    have hcomp : G.comp F = AlgHom.id ℚ (QuadraticQuotient R) := by
      refine QuadraticQuotient.algHom_ext fun v ↦ ?_
      rw [AlgHom.comp_apply, AlgHom.id_apply, QuadraticQuotient.liftAlgHom_ι]
      dsimp only [f₀, LinearMap.coe_mk, AddHom.coe_mk, G]
      rw [map_add, map_smul, map_smul, MonoidAlgebra.lift_single, MonoidAlgebra.lift_single,
        one_smul, one_smul, FreeMonoid.lift_eval_of, FreeMonoid.lift_eval_of, ← map_smul,
        ← map_smul, ← map_add]
      congr 1; funext i; fin_cases i <;> simp
    exact AlgHom.congr_fun hcomp a
  have hFinj : Function.Injective F := fun a b hab ↦ by
    have := congrArg G hab; rwa [hGF, hGF] at this
  let ψ : (priddyTerm R 0).carrier →ₗ[ℚ] MonoidAlgebra ℚ (FreeMonoid (Fin 2)) :=
    (TensorProduct.rid ℚ (MonoidAlgebra ℚ (FreeMonoid (Fin 2)))).toLinearMap ∘ₗ
      TensorProduct.map F.toLinearMap
        ((TensorPower.algebraMap₀ (R := ℚ) (M := Fin 2 → ℚ)).symm.toLinearMap ∘ₗ
          (dualCoalgebraPiece R 0).subtype)
  let π (i : Fin 2) : QuadraticQuotient R ⊗[ℚ] dualCoalgebraPiece R 1 →ₗ[ℚ]
      QuadraticQuotient R :=
    (TensorProduct.rid ℚ (QuadraticQuotient R)).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id
        ((LinearMap.proj i).comp ((TauCeti.TensorPower.oneEquiv ℚ (Fin 2 → ℚ)).toLinearMap ∘ₗ
          (dualCoalgebraPiece R 1).subtype))
  let e (i : Fin 2) : dualCoalgebraPiece R 1 :=
    ⟨(TauCeti.TensorPower.oneEquiv ℚ (Fin 2 → ℚ)).symm (Pi.single i 1),
      by rw [dualCoalgebraPiece_one]; exact Submodule.mem_top⟩
  have hsplit_all : ∀ w : QuadraticQuotient R ⊗[ℚ] dualCoalgebraPiece R 1,
      w = π 0 w ⊗ₜ[ℚ] e 0 + π 1 w ⊗ₜ[ℚ] e 1 := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | add u v hu hv =>
      simp only [map_add, TensorProduct.add_tmul]
      conv_lhs => rw [hu, hv]
      abel
    | tmul a c =>
      have hc : c = (TauCeti.TensorPower.oneEquiv ℚ (Fin 2 → ℚ) c.1) 0 • e 0 +
          (TauCeti.TensorPower.oneEquiv ℚ (Fin 2 → ℚ) c.1) 1 • e 1 := by
        apply Subtype.ext; apply (TauCeti.TensorPower.oneEquiv ℚ (Fin 2 → ℚ)).injective
        ext i; fin_cases i <;> simp [e]
      conv_lhs => rw [hc, TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul]
      simp only [π, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        LinearMap.proj_apply, Submodule.coe_subtype, LinearEquiv.coe_coe,
        TensorProduct.rid_tmul, Algebra.smul_def]
      rfl
  let z' : QuadraticQuotient R ⊗[ℚ] dualCoalgebraPiece R 1 := z
  let t0 : (priddyTerm R (0 + 1)).carrier := π 0 z' ⊗ₜ[ℚ] e 0
  let t1 : (priddyTerm R (0 + 1)).carrier := π 1 z' ⊗ₜ[ℚ] e 1
  have hz_split : z = t0 + t1 := hsplit_all z'
  let c0 : dualCoalgebraPiece R 0 :=
    ⟨(TensorPower.algebraMap₀ (R := ℚ) (M := Fin 2 → ℚ)) 1,
      by rw [dualCoalgebraPiece_zero]; exact Submodule.mem_top⟩
  have hψ : ψ ((priddyDiff R 0).hom z) =
      F (π 0 z') * MonoidAlgebra.single (FreeMonoid.of 0) 1 +
        F (π 1 z') * MonoidAlgebra.single (FreeMonoid.of 1) 1 := by
    have he (i : Fin 2) :
        ψ ((priddyDiff R 0).hom ((π i z' ⊗ₜ[ℚ] e i : QuadraticQuotient R ⊗[ℚ]
            dualCoalgebraPiece R 1) : (priddyTerm R (0 + 1)).carrier)) =
          F (π i z') * MonoidAlgebra.single (FreeMonoid.of i) 1 := by
      rw [priddyDiff_tmul]
      have hc : dualCoalgebraComul R 1 0 (priddyCastSucc R 0 (e i)) = e i ⊗ₜ[ℚ] c0 := by
        let mulE := TensorPower.mulEquiv (R := ℚ) (M := Fin 2 → ℚ) (n := 1) (m := 0)
        apply Module.Flat.tensorProduct_mapIncl_injective_of_right (dualCoalgebraPiece R 1)
        rw [mapIncl_dualCoalgebraComul]
        apply mulE.injective
        rw [mulE.apply_symm_apply]
        have hinj : Function.Injective
            (TensorPower.toTensorAlgebra : TensorPower ℚ (1 + 0) (Fin 2 → ℚ) →ₗ[ℚ] _) :=
          fun a b h ↦ by
            have h1 := LinearMap.congr_fun
              (TensorAlgebra.tensorPowerProjection_comp_toTensorAlgebra (R := ℚ) (M := Fin 2 → ℚ)
                (1 + 0)) a
            have h2 := LinearMap.congr_fun
              (TensorAlgebra.tensorPowerProjection_comp_toTensorAlgebra (R := ℚ) (M := Fin 2 → ℚ)
                (1 + 0)) b
            dsimp at h1 h2; rw [← h1, ← h2, h]
        have hcast : ∀ {a b : ℕ} (h : a = b) (x : TensorPower ℚ a (Fin 2 → ℚ)),
            TensorPower.toTensorAlgebra (TensorPower.cast ℚ (Fin 2 → ℚ) h x) =
              TensorPower.toTensorAlgebra x := fun h x ↦ by subst h; simp
        apply hinj
        change TensorPower.toTensorAlgebra (priddyCastSucc R 0 (e i)).1 =
          TensorPower.toTensorAlgebra (mulE ((e i).1 ⊗ₜ[ℚ] c0.1))
        rw [← TensorPower.gMul_def, TensorPower.toTensorAlgebra_gMul]
        change TensorPower.toTensorAlgebra (priddyCastSucc R 0 (e i)).1 =
          TensorPower.toTensorAlgebra (e i).1 *
            TensorPower.toTensorAlgebra ((TensorPower.algebraMap₀ (R := ℚ) (M := Fin 2 → ℚ)) 1)
        rw [TensorPower.algebraMap₀_eq_smul_one, map_smul, TensorPower.toTensorAlgebra_gOne,
          one_smul, mul_one, coe_priddyCastSucc, hcast]
      rw [hc, LinearMap.rTensor_tmul, priddyOneToQuot_apply]
      have hv : TauCeti.TensorPower.oneEquiv ℚ (Fin 2 → ℚ) (e i).1 = Pi.single i 1 := by simp [e]
      rw [hv]
      have hsm : (π i z' • (QuadraticQuotient.ι R (Pi.single i 1) ⊗ₜ[ℚ] c0 :
            QuadraticQuotient R ⊗[ℚ] dualCoalgebraPiece R 0)) =
          (π i z' * QuadraticQuotient.ι R (Pi.single i 1)) ⊗ₜ[ℚ] c0 := rfl
      rw [hsm]
      change (TensorProduct.rid ℚ (MonoidAlgebra ℚ (FreeMonoid (Fin 2))))
        (TensorProduct.map F.toLinearMap
          ((TensorPower.algebraMap₀ (R := ℚ) (M := Fin 2 → ℚ)).symm.toLinearMap ∘ₗ
            (dualCoalgebraPiece R 0).subtype)
          ((π i z' * QuadraticQuotient.ι R (Pi.single i 1)) ⊗ₜ[ℚ] c0)) = _
      rw [TensorProduct.map_tmul]
      simp only [AlgHom.toLinearMap_apply, LinearMap.comp_apply, Submodule.coe_subtype,
        LinearEquiv.coe_coe, c0, LinearEquiv.symm_apply_apply, TensorProduct.rid_tmul, one_smul,
        map_mul, F, QuadraticQuotient.liftAlgHom_ι, f₀, LinearMap.coe_mk, AddHom.coe_mk]
      fin_cases i <;> simp
    have hd : (priddyDiff R 0).hom z =
        (priddyDiff R 0).hom t0 + (priddyDiff R 0).hom t1 := by
      have h0 : z = (t0 : (priddyTerm R (0 + 1)).carrier) + t1 := hz_split
      conv_lhs => rw [h0]
      exact map_add (priddyDiff R 0).hom t0 t1
    rw [hd, map_add, he 0, he 1]
  rw [hz, map_zero] at hψ
  have hmul_coeff (x : MonoidAlgebra ℚ (FreeMonoid (Fin 2))) (i j : Fin 2)
      (w : FreeMonoid (Fin 2)) :
      (x * MonoidAlgebra.single (FreeMonoid.of i) 1).coeff (w * FreeMonoid.of j) =
        if i = j then x.coeff w else 0 := by
    rw [MonoidAlgebra.coeff_mul, MonoidAlgebra.coeff_single]
    simp only [Finsupp.sum_single_index, ite_self, mul_one, mul_zero]
    rw [Finsupp.sum_eq_single w]
    · have hiff : w * FreeMonoid.of i = w * FreeMonoid.of j ↔ i = j :=
        ⟨fun h ↦ FreeMonoid.of_injective (mul_left_cancel h), fun h ↦ by rw [h]⟩
      simp [hiff]
    · intro u _ hu
      simp only [ite_eq_right_iff]
      intro h
      have hlast : i = j := by
        have h' := congrArg (fun m : FreeMonoid (Fin 2) ↦ m.toList.reverse.head?) h
        simpa [FreeMonoid.toList_mul, FreeMonoid.toList_of] using h'
      subst hlast
      exact absurd (mul_right_cancel h) hu
    · simp
  have hcoeff (i : Fin 2) : F (π i z') = 0 := by
    rw [MonoidAlgebra.ext_iff]
    ext w
    have hw := Finsupp.ext_iff.mp (congrArg MonoidAlgebra.coeff hψ.symm) (w * FreeMonoid.of i)
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, hmul_coeff, hmul_coeff] at hw
    fin_cases i <;> simpa using hw
  have hz0 : z' = 0 := by
    rw [hsplit_all z', hFinj (hcoeff 0 |>.trans (map_zero F).symm),
      hFinj (hcoeff 1 |>.trans (map_zero F).symm), TensorProduct.zero_tmul,
      TensorProduct.zero_tmul, add_zero]
  exact hz0

private lemma free_nondegenerate_isKoszulQuadratic :
    IsKoszulQuadratic (⊥ : Submodule ℚ ((Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ))) := by
  have hterm_sub : ∀ n : ℕ, Subsingleton
      (priddyTerm (⊥ : Submodule ℚ ((Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ))) (n + 2)) := fun n ↦
    ⟨fun x y ↦ by
      have hz : ∀ z : QuadraticQuotient (⊥ : Submodule ℚ ((Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ))) ⊗[ℚ]
            dualCoalgebraPiece (⊥ : Submodule ℚ ((Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ))) (n + 2),
          z = 0 := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | add _ _ h₁ h₂ => rw [h₁, h₂, add_zero]
        | tmul a c =>
          rw [(free2_dualCoalgebraPiece_subsingleton n).elim c 0, TensorProduct.tmul_zero]
      exact (hz x).trans (hz y).symm⟩
  intro n; rcases n with _ | n
  · rw [priddyKoszulComplex_exactAt_succ_iff]
    intro z
    refine ⟨fun hz ↦ ⟨0, (map_zero _).trans (free2_priddyDiff_zero_eq_zero z hz).symm⟩,
      fun ⟨w, hw⟩ ↦ by
        rw [← hw, ← LinearMap.comp_apply, ← GradedModuleCat.hom_comp, priddyDiff_comp_priddyDiff,
          GradedModuleCat.hom_zero, LinearMap.zero_apply]⟩
  · rw [priddyKoszulComplex_exactAt_succ_iff]
    intro z
    refine ⟨fun _ ↦ ⟨0, (hterm_sub n).elim _ _⟩, fun ⟨w, hw⟩ ↦ by
      rw [← hw, ← LinearMap.comp_apply, ← GradedModuleCat.hom_comp, priddyDiff_comp_priddyDiff,
        GradedModuleCat.hom_zero, LinearMap.zero_apply]⟩

/-- Non-degenerate witness of a Koszul quadratic algebra (`k⟨x, y⟩`). -/
example : IsKoszulQuadratic (⊥ : Submodule ℚ ((Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ))) :=
  free_nondegenerate_isKoszulQuadratic

end Witness

end PaperLib.KoszulDual

end

end
