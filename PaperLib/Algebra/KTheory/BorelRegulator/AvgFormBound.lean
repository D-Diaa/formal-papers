/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.AvgPoincare

import all PaperLib.Algebra.KTheory.BorelRegulator.BottTuDescent
import all PaperLib.Algebra.KTheory.BorelRegulator.ProductKugaForms
import all PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.DifferentialForm.Poincare
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Cartan-Frame Norm and Inductive `L¹` Continuity of `btConstAvg`

Proves under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`AvgPoincare` and `ProductKugaForms`, right-`K_∞` invariance of `frameVecNorm`, the pointwise
norm domination `norm_piNormFormAmb_le_frameVecNorm`, and the inductive `[0, 1/2]` / `[1/2, 1]`
affine-split `L¹` continuity bounds `poincareAvg_lintegral_le`, `btFormAvg_lintegral_le`, and
`btConstAvg_abs_le_lintegral`.
-/

public noncomputable section

open AffineMap Bundle Filter Function Matrix MeasureTheory Metric Module NumberField Set Topology
open PaperLib.Algebra.KTheory.BorelRegulator.AvgPoincare
open PaperLib.Algebra.KTheory.BorelRegulator.BorelStableCohomology
open PaperLib.Algebra.KTheory.BorelRegulator.BottTuDescent
open PaperLib.Algebra.KTheory.BorelRegulator.BottTuForms
open PaperLib.Algebra.KTheory.BorelRegulator.CartanCoframe
open PaperLib.Algebra.KTheory.BorelRegulator.CongruenceVoronoiBridge
open PaperLib.Algebra.KTheory.BorelRegulator.GardingEvalLift
open PaperLib.Algebra.KTheory.BorelRegulator.KoopmanFormBridge
open PaperLib.Algebra.KTheory.BorelRegulator.KoopmanFrameEval
open PaperLib.Algebra.KTheory.BorelRegulator.PosDefPolar
open PaperLib.Algebra.KTheory.BorelRegulator.ProductKugaForms
open PaperLib.Algebra.KTheory.BorelRegulator.ProductSpectralGap
open PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
open PaperLib.Algebra.KTheory.BorelRegulator.VoronoiCechComplex
open PaperLib.Algebra.KTheory.BorelRegulator.VoronoiConvexCover
open PaperLib.Algebra.KTheory.BorelRegulator.VoronoiPartitionUnity
open PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open PaperLib.Algebra.KTheory.GarlandSiegel.ArithmeticFiniteGen
open PaperLib.Algebra.KTheory.GarlandSiegel.BochnerCocycleSmooth
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanCurvatureBound
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceRootLift
open PaperLib.Algebra.KTheory.GarlandSiegel.KugaFormSpace
open PaperLib.Algebra.KTheory.VoronoiTorsion.RyshkovConeSpace
open PaperLib.Algebra.KTheory.VoronoiTorsion.VoronoiStarNerve
open TauCeti
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold Matrix MatrixGroups
  Matrix.Norms.L2Operator NNReal NumberField Pointwise
open scoped PaperLib.Algebra.KTheory.BorelRegulator.CongruenceVoronoiBridge
open scoped PaperLib.Algebra.KTheory.BorelRegulator.GardingRep
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SymLie
open scoped PaperLib.Algebra.KTheory.VoronoiTorsion.RyshkovConeSpace

attribute [local instance] Matrix.l2OpNormedAlgebraReal

namespace PaperLib.Algebra.KTheory.BorelRegulator.AvgFormBound

/-! ### 1. Cartan-Frame Norm and Inductive `L¹` Continuity of `btConstAvg` -/

section L2Continuity

variable {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}

/-- Pointwise Euclidean norm of the Cartan-frame components `frameEvalProdFun ωAmb · g`
(`\label{def:br-abt-fvec}`). -/
@[expose]
def frameVecNorm {d : ℕ}
    (ωAmb : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ)
    (g : ArchProd F₀ N) : ℝ :=
  Real.sqrt (∑ I : Fin d → ProdSymIdx F₀ N, (frameEvalProdFun ωAmb I g) ^ 2)

theorem frameVecNorm_nonneg {d : ℕ}
    (ωAmb : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ)
    (g : ArchProd F₀ N) : 0 ≤ frameVecNorm ωAmb g :=
  Real.sqrt_nonneg _

theorem frameVecNorm_cong_inv {d : ℕ}
    {ωAmb : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ}
    (hinv : ∀ (γ : congElem F₀ N) (P : ArchPosCone F₀ N),
      (ωAmb (archConeAct (archEmbed F₀ N γ.1.1) P).1).compContinuousLinearMap
        (archHermAct (archEmbed F₀ N γ.1.1)) = ωAmb P.1)
    (γ : congElem F₀ N) (g : ArchProd F₀ N) :
    frameVecNorm ωAmb (congEmbed F₀ N γ * g) = frameVecNorm ωAmb g := by
  unfold frameVecNorm
  congr 1; refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [frameEvalProdFun_cong_inv hinv I γ g]

omit [NumberField F₀] in
private lemma prodSymElem_inl_fst (w v : RealPlace F₀)
    (a : Fin (Module.finrank ℝ (SymLie ℝ N))) :
    ((prodSymElem (F₀ := F₀) (N := N) (Sum.inl (w, a))).1 v) =
      @ite _ (v = w) (Classical.propDecidable _)
        ⟨(symBasis ℝ N a).val, (symBasis ℝ N a).herm⟩ 0 :=
  rfl

omit [NumberField F₀] in
private lemma prodSymElem_inl_snd (w : RealPlace F₀) (v : ComplexPlace F₀)
    (a : Fin (Module.finrank ℝ (SymLie ℝ N))) :
    ((prodSymElem (F₀ := F₀) (N := N) (Sum.inl (w, a))).2 v) = 0 :=
  rfl

omit [NumberField F₀] in
private lemma prodSymElem_inr_fst (w : ComplexPlace F₀) (v : RealPlace F₀)
    (a : Fin (Module.finrank ℝ (SymLie ℂ N))) :
    ((prodSymElem (F₀ := F₀) (N := N) (Sum.inr (w, a))).1 v) = 0 :=
  rfl

omit [NumberField F₀] in
private lemma prodSymElem_inr_snd (w v : ComplexPlace F₀)
    (a : Fin (Module.finrank ℝ (SymLie ℂ N))) :
    ((prodSymElem (F₀ := F₀) (N := N) (Sum.inr (w, a))).2 v) =
      @ite _ (v = w) (Classical.propDecidable _)
        ⟨(symBasis ℂ N a).val, (symBasis ℂ N a).herm⟩ 0 :=
  rfl

private theorem archHermAct_unitary_prodSymElem (k : ArchProd F₀ N) (hk : IsUnitaryArch k)
    (α : ProdSymIdx F₀ N) :
    archHermAct k (prodSymElem α) =
      ∑ β : ProdSymIdx F₀ N, conjMatProd k hk α β • prodSymElem β := by
  classical
  have hexp_mat : ∀ {𝕜 : Type} [RCLike 𝕜] (u : Matrix.SpecialLinearGroup (Fin N) 𝕜)
      (hu : u.1ᴴ * u.1 = 1) (a : Fin (Module.finrank ℝ (SymLie 𝕜 N))),
      u.1 * (symBasis 𝕜 N a).val * u.1ᴴ =
        ∑ b : Fin (Module.finrank ℝ (SymLie 𝕜 N)), conjMat u hu a b • (symBasis 𝕜 N b).val := by
    intro 𝕜 _ u hu a
    have h1 := ((symBasis 𝕜 N).sum_repr' (conjSym u hu (symBasis 𝕜 N a))).symm
    have hval := congrArg SymLie.val h1
    rw [conjSym_val] at hval
    have hsum : (∑ b : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
          inner ℝ (symBasis 𝕜 N b) (conjSym u hu (symBasis 𝕜 N a)) • symBasis 𝕜 N b).val =
        ∑ b : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
          conjMat u hu a b • (symBasis 𝕜 N b).val := by
      change SymLie.toMat _ = _; rw [map_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by
        rw [map_smul, conj_mat_def, real_inner_comm]; rfl
    exact hval.trans hsum
  rcases α with ⟨w, a⟩ | ⟨w, a⟩
  · refine Prod.ext (funext fun v ↦ Subtype.ext ?_) (funext fun v ↦ Subtype.ext ?_)
    · rw [Prod.fst_sum, Finset.sum_apply, Submodule.coe_sum, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hC0 : ∑ w' : ComplexPlace F₀, ∑ b,
          ((conjMatProd k hk (Sum.inl (w, a)) (Sum.inr (w', b)) •
            prodSymElem (F₀ := F₀) (N := N) (Sum.inr (w', b))).1 v).1 = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp
      rw [hC0, add_zero]
      by_cases hvw : v = w
      · subst hvw
        have h1 : ((archHermAct k (prodSymElem (Sum.inl (v, a)))).1 v).1 =
            (k.1 v).1 * (symBasis ℝ N a).val * (k.1 v).1ᴴ := by
          change (k.1 v).1 * ((if v = v then ⟨(symBasis ℝ N a).val, (symBasis ℝ N a).herm⟩
            else (0 : selfAdjoint _)).1) * (k.1 v).1ᴴ = _
          simp
        rw [h1, Finset.sum_eq_single v]
        · refine (hexp_mat (k.1 v) (hk.1 v) a).trans (Finset.sum_congr rfl fun b _ ↦ ?_)
          simp [prodSymElem_inl_fst]
        · intro w' _ hne; exact Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · have h0 : ((archHermAct k
            (prodSymElem (F₀ := F₀) (N := N) (Sum.inl (w, a)))).1 v).1 = 0 := by
          change (k.1 v).1 * ((if v = w then ⟨(symBasis ℝ N a).val, (symBasis ℝ N a).herm⟩
            else (0 : selfAdjoint _)).1) * (k.1 v).1ᴴ = 0
          simp [hvw]
        rw [h0]; symm
        refine Finset.sum_eq_zero fun w' _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
        by_cases hww' : w = w'
        · subst hww'; simp [prodSymElem_inl_fst, hvw]
        · simp [hww']
    · rw [Prod.snd_sum, Finset.sum_apply, Submodule.coe_sum, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hL : ((archHermAct k (prodSymElem (F₀ := F₀) (N := N) (Sum.inl (w, a)))).2 v).1 = 0 := by
        change (k.2 v).1 * 0 * (k.2 v).1ᴴ = 0; simp
      have h1 : ∑ w' : RealPlace F₀, ∑ b,
          ((conjMatProd k hk (Sum.inl (w, a)) (Sum.inl (w', b)) •
            prodSymElem (F₀ := F₀) (N := N) (Sum.inl (w', b))).2 v).1 = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp only [Prod.smul_snd, Pi.smul_apply, prodSymElem_inl_snd, smul_zero,
            ZeroMemClass.coe_zero]
      have h2 : ∑ w' : ComplexPlace F₀, ∑ b,
          ((conjMatProd k hk (Sum.inl (w, a)) (Sum.inr (w', b)) •
            prodSymElem (F₀ := F₀) (N := N) (Sum.inr (w', b))).2 v).1 = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp
      rw [hL, h1, h2, add_zero]
  · refine Prod.ext (funext fun v ↦ Subtype.ext ?_) (funext fun v ↦ Subtype.ext ?_)
    · rw [Prod.fst_sum, Finset.sum_apply, Submodule.coe_sum, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hL : ((archHermAct k (prodSymElem (F₀ := F₀) (N := N) (Sum.inr (w, a)))).1 v).1 = 0 := by
        change (k.1 v).1 * 0 * (k.1 v).1ᴴ = 0; simp
      rw [hL]
      have h1 : ∑ w' : RealPlace F₀, ∑ b,
          ((conjMatProd k hk (Sum.inr (w, a)) (Sum.inl (w', b)) •
            prodSymElem (F₀ := F₀) (N := N) (Sum.inl (w', b))).1 v).1 = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp
      have h2 : ∑ w' : ComplexPlace F₀, ∑ b,
          ((conjMatProd k hk (Sum.inr (w, a)) (Sum.inr (w', b)) •
            prodSymElem (F₀ := F₀) (N := N) (Sum.inr (w', b))).1 v).1 = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp only [Prod.smul_fst, Pi.smul_apply, prodSymElem_inr_fst, smul_zero,
            ZeroMemClass.coe_zero]
      rw [h1, h2, add_zero]
    · rw [Prod.snd_sum, Finset.sum_apply, Submodule.coe_sum, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hR0 : ∑ w' : RealPlace F₀, ∑ b,
          ((conjMatProd k hk (Sum.inr (w, a)) (Sum.inl (w', b)) •
            prodSymElem (F₀ := F₀) (N := N) (Sum.inl (w', b))).2 v).1 = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp
      rw [hR0, zero_add]
      by_cases hvw : v = w
      · subst hvw
        have h1 : ((archHermAct k (prodSymElem (Sum.inr (v, a)))).2 v).1 =
            (k.2 v).1 * (symBasis ℂ N a).val * (k.2 v).1ᴴ := by
          change (k.2 v).1 * ((if v = v then ⟨(symBasis ℂ N a).val, (symBasis ℂ N a).herm⟩
            else (0 : selfAdjoint _)).1) * (k.2 v).1ᴴ = _
          simp
        rw [h1, Finset.sum_eq_single v]
        · refine (hexp_mat (k.2 v) (hk.2 v) a).trans (Finset.sum_congr rfl fun b _ ↦ ?_)
          simp [prodSymElem_inr_snd]
        · intro w' _ hne; exact Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · have h0 : ((archHermAct k
            (prodSymElem (F₀ := F₀) (N := N) (Sum.inr (w, a)))).2 v).1 = 0 := by
          change (k.2 v).1 * ((if v = w then ⟨(symBasis ℂ N a).val, (symBasis ℂ N a).herm⟩
            else (0 : selfAdjoint _)).1) * (k.2 v).1ᴴ = 0
          simp [hvw]
        rw [h0]; symm
        refine Finset.sum_eq_zero fun w' _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
        by_cases hww' : w = w'
        · subst hww'; simp [prodSymElem_inr_snd, hvw]
        · simp [hww']

/-- Exact right-`K_∞`-invariance of `frameVecNorm` (`\label{prop:br-abt-fvec}`). -/
theorem frameVecNorm_right_unitary {d : ℕ}
    (ωAmb : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ)
    (g k : ArchProd F₀ N) (hk : IsUnitaryArch k) :
    frameVecNorm ωAmb (g * k) = frameVecNorm ωAmb g := by
  classical
  have hk_base : archConeAct k (archConeBasepoint F₀ N) = archConeBasepoint F₀ N := by
    apply Subtype.ext
    refine Prod.ext (funext fun w ↦ Subtype.ext ?_) (funext fun w ↦ Subtype.ext ?_)
    · change (k.1 w).1 * 1 * (k.1 w).1ᴴ = 1
      rw [Matrix.mul_one]; exact (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp (hk.1 w)
    · change (k.2 w).1 * 1 * (k.2 w).1ᴴ = 1
      rw [Matrix.mul_one]; exact (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp (hk.2 w)
  have hgk_base : archConeAct (g * k) (archConeBasepoint F₀ N) =
      archConeAct g (archConeBasepoint F₀ N) := by
    rw [archConeAct_mul, hk_base]
  have hfe : ∀ J₀ : Fin d → ProdSymIdx F₀ N,
      frameEvalProdFun ωAmb J₀ (g * k) =
        ∑ J : Fin d → ProdSymIdx F₀ N,
          (∏ i : Fin d, conjMatProd k hk (J₀ i) (J i)) * frameEvalProdFun ωAmb J g := fun J₀ ↦ by
    change ωAmb (archConeAct (g * k) (archConeBasepoint F₀ N)).1
        (fun i : Fin d ↦ (2 : ℝ) • archHermAct (g * k) (prodSymElem (J₀ i))) =
      ∑ J : Fin d → ProdSymIdx F₀ N,
        (∏ i : Fin d, conjMatProd k hk (J₀ i) (J i)) * frameEvalProdFun ωAmb J g
    rw [hgk_base]
    have hv : (fun i : Fin d ↦ (2 : ℝ) • archHermAct (g * k) (prodSymElem (J₀ i))) =
        fun i : Fin d ↦ ∑ β : ProdSymIdx F₀ N,
          conjMatProd k hk (J₀ i) β • ((2 : ℝ) • archHermAct g (prodSymElem β)) := funext fun i ↦ by
      rw [archHermAct_mul, archHermAct_unitary_prodSymElem k hk (J₀ i), map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [map_smul, smul_comm]
    rw [hv, ContinuousAlternatingMap.map_sum_finset]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [ContinuousAlternatingMap.map_smul_univ]; rfl
  unfold frameVecNorm; congr 1
  simp_rw [hfe, sq]
  calc ∑ J₀ : Fin d → ProdSymIdx F₀ N,
        (∑ J : Fin d → ProdSymIdx F₀ N,
          (∏ i : Fin d, conjMatProd k hk (J₀ i) (J i)) * frameEvalProdFun ωAmb J g) *
        (∑ J' : Fin d → ProdSymIdx F₀ N,
          (∏ i : Fin d, conjMatProd k hk (J₀ i) (J' i)) * frameEvalProdFun ωAmb J' g)
      = ∑ J : Fin d → ProdSymIdx F₀ N, ∑ J' : Fin d → ProdSymIdx F₀ N,
          (frameEvalProdFun ωAmb J g * frameEvalProdFun ωAmb J' g) *
          (∑ J₀ : Fin d → ProdSymIdx F₀ N,
            ∏ i : Fin d, (conjMatProd k hk (J₀ i) (J i) * conjMatProd k hk (J₀ i) (J' i))) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun J _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun J' _ ↦ ?_
        refine Finset.sum_congr rfl fun J₀ _ ↦ ?_
        rw [Finset.prod_mul_distrib]; ring
    _ = ∑ J : Fin d → ProdSymIdx F₀ N, ∑ J' : Fin d → ProdSymIdx F₀ N,
          (frameEvalProdFun ωAmb J g * frameEvalProdFun ωAmb J' g) *
          (if J = J' then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun J' _ ↦ ?_
        congr 1
        rw [← Fintype.prod_sum (fun i α ↦ conjMatProd k hk α (J i) * conjMatProd k hk α (J' i))]
        have horth : ∀ i : Fin d,
            ∑ α : ProdSymIdx F₀ N, conjMatProd k hk α (J i) * conjMatProd k hk α (J' i) =
              if J i = J' i then 1 else 0 := fun i ↦ conjMatProd_orth k hk (J i) (J' i)
        simp_rw [horth]
        by_cases hJJ' : J = J'
        · subst hJJ'; simp
        · rw [ite_eq_right hJJ']
          obtain ⟨i, hi⟩ : ∃ i, J i ≠ J' i := by
            by_contra hall; push Not at hall; exact hJJ' (funext hall)
          exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    _ = ∑ J : Fin d → ProdSymIdx F₀ N, frameEvalProdFun ωAmb J g * frameEvalProdFun ωAmb J g := by
        refine Finset.sum_congr rfl fun J _ ↦ ?_
        simp [Finset.sum_ite_eq]

/-- Pointwise operator-norm bound of `piNormFormAmb β` by `frameVecNorm β ∘ projSL` on compact sets
(`\label{lem:br-abt-pinorm-bd}`). -/
theorem norm_piNormFormAmb_le_frameVecNorm (hN : 1 ≤ N) {d : ℕ}
    (K : Set (ArchHermSpace F₀ N)) (hK : IsCompact K)
    (hK_sub : K ⊆ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N))) :
    ∃ C > 0, ∀ (β : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ)
      (P : ArchPosCone F₀ N), P.1 ∈ K →
      ‖piNormFormAmb β P.1‖ ≤ C * frameVecNorm β (projSL hN P) := by
  have hcont_c : ∀ α : ProdSymIdx F₀ N,
      ContinuousOn (fun x : ArchHermSpace F₀ N ↦ ‖cartanCoordCLM α x‖) K := fun α ↦
    ((contDiffOn_cartanCoordCLM α).continuousOn.mono hK_sub).norm
  choose Mα hMα using fun α : ProdSymIdx F₀ N ↦ hK.exists_bound_of_continuousOn (hcont_c α)
  let M : ℝ := (∑ α : ProdSymIdx F₀ N, max (Mα α) 0) + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ α : ProdSymIdx F₀ N, max (Mα α) 0 := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
    linarith
  have hM_le : ∀ α (x : ArchHermSpace F₀ N), x ∈ K → ‖cartanCoordCLM α x‖ ≤ M := fun α x hx ↦ by
    have h1 : ‖cartanCoordCLM α x‖ ≤ Mα α := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hMα α x hx
    have h1' : ‖cartanCoordCLM α x‖ ≤ max (Mα α) 0 := h1.trans (le_max_left _ _)
    have h2 : max (Mα α) 0 ≤ ∑ γ : ProdSymIdx F₀ N, max (Mα γ) 0 :=
      Finset.single_le_sum (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ α)
    dsimp only [M]; linarith
  let cardD : ℝ := (Fintype.card (Fin d → ProdSymIdx F₀ N) : ℝ)
  have hC_pos : 0 < M ^ d * (Real.sqrt cardD + 1) := by
    have : 0 ≤ Real.sqrt cardD := Real.sqrt_nonneg _
    positivity
  refine ⟨M ^ d * (Real.sqrt cardD + 1), hC_pos, fun β P hPK ↦ ?_⟩
  refine ContinuousAlternatingMap.opNorm_le_bound _
    (mul_nonneg hC_pos.le (frameVecNorm_nonneg _ _)) fun v ↦ ?_
  have hexp : piNormFormAmb β P.1 v =
      ∑ I : Fin d → ProdSymIdx F₀ N,
        (∏ i : Fin d, cartanCoordCLM (I i) P.1 (v i)) * frameEvalProdFun β I (projSL hN P) := by
    change ((β (piNormAmb P.1)).compContinuousLinearMap
      (fderiv ℝ (piNormAmb (F₀ := F₀) (N := N)) P.1)) v = _
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, ← coe_piNorm_eq_amb hN P,
      ← archConeAct_projSL_basepoint hN P]
    have hfd : (fun i : Fin d ↦ fderiv ℝ (piNormAmb (F₀ := F₀) (N := N)) P.1 (v i)) =
        fun i : Fin d ↦ ∑ α : ProdSymIdx F₀ N,
          cartanCoordCLM α P.1 (v i) • ((2 : ℝ) • archHermAct (projSL hN P) (prodSymElem α)) :=
      funext fun i ↦ fderiv_piNormAmb_eq_sum hN P (v i)
    change β (archConeAct (projSL hN P) (archConeBasepoint F₀ N)).1
        (fun i ↦ fderiv ℝ (piNormAmb (F₀ := F₀) (N := N)) P.1 (v i)) = _
    rw [hfd, ContinuousAlternatingMap.map_sum_finset]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [ContinuousAlternatingMap.map_smul_univ]; rfl
  rw [Real.norm_eq_abs, hexp]
  have hcs : ∑ I : Fin d → ProdSymIdx F₀ N, |frameEvalProdFun β I (projSL hN P)| ≤
      Real.sqrt cardD * frameVecNorm β (projSL hN P) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d → ProdSymIdx F₀ N))
      (fun _ ↦ (1 : ℝ)) (fun I ↦ |frameEvalProdFun β I (projSL hN P)|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      sq_abs] at h1
    unfold frameVecNorm
    rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
      ← Real.sqrt_mul (show 0 ≤ cardD from Nat.cast_nonneg _)]
    exact Real.sqrt_le_sqrt h1
  calc |∑ I : Fin d → ProdSymIdx F₀ N,
          (∏ i : Fin d, cartanCoordCLM (I i) P.1 (v i)) * frameEvalProdFun β I (projSL hN P)|
      ≤ ∑ I : Fin d → ProdSymIdx F₀ N,
          |(∏ i : Fin d, cartanCoordCLM (I i) P.1 (v i)) *
            frameEvalProdFun β I (projSL hN P)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ I : Fin d → ProdSymIdx F₀ N,
          (M ^ d * ∏ i : Fin d, ‖v i‖) * |frameEvalProdFun β I (projSL hN P)| := by
        refine Finset.sum_le_sum fun I _ ↦ ?_
        rw [abs_mul, Finset.abs_prod]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        calc ∏ i : Fin d, |cartanCoordCLM (I i) P.1 (v i)|
            ≤ ∏ i : Fin d, (M * ‖v i‖) := by
              gcongr with i _
              exact ((cartanCoordCLM (I i) P.1).le_opNorm (v i)).trans
                (mul_le_mul_of_nonneg_right (hM_le (I i) P.1 hPK) (norm_nonneg _))
          _ = M ^ d * ∏ i : Fin d, ‖v i‖ := by rw [Finset.prod_mul_distrib]; simp
    _ = (M ^ d * ∏ i : Fin d, ‖v i‖) *
          ∑ I : Fin d → ProdSymIdx F₀ N, |frameEvalProdFun β I (projSL hN P)| :=
        (Finset.mul_sum ..).symm
    _ ≤ (M ^ d * ∏ i : Fin d, ‖v i‖) * (Real.sqrt cardD * frameVecNorm β (projSL hN P)) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ ≤ M ^ d * (Real.sqrt cardD + 1) * frameVecNorm β (projSL hN P) * ∏ i : Fin d, ‖v i‖ := by
        have hnn : 0 ≤ M ^ d * frameVecNorm β (projSL hN P) * ∏ i : Fin d, ‖v i‖ :=
          mul_nonneg (mul_nonneg (pow_nonneg hM_pos.le _) (frameVecNorm_nonneg _ _))
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
        nlinarith

/-- Affine change-of-variables bound on `EuclideanSpace ℝ (Fin D)` for `L¹` integrals
(`\label{lem:br-abt-affine}`). -/
private theorem lintegral_comp_affine_le {D : ℕ}
    (L : EuclideanSpace ℝ (Fin D) ≃L[ℝ] EuclideanSpace ℝ (Fin D))
    (b : EuclideanSpace ℝ (Fin D)) {S T : Set (EuclideanSpace ℝ (Fin D))}
    (hSm : MeasurableSet S) (hTm : MeasurableSet T)
    (hmaps : ∀ x ∈ S, L x + b ∈ T)
    (g : EuclideanSpace ℝ (Fin D) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x in S, g (L x + b) ∂volume ≤
      ENNReal.ofReal |(LinearMap.det (L : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] _))⁻¹| *
        ∫⁻ y in T, g y ∂volume := by
  let f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) := fun x ↦ L x + b
  have hdet_ne : LinearMap.det (L : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] _) ≠ 0 :=
    (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero
  have hf_meas : Measurable f := (L.continuous.add continuous_const).measurable
  have hmap_f : Measure.map f (volume : Measure (EuclideanSpace ℝ (Fin D))) =
      ENNReal.ofReal |(LinearMap.det (L : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] _))⁻¹| • volume := by
    have hcomp : f = (fun y ↦ y + b) ∘ (L : EuclideanSpace ℝ (Fin D) → _) := rfl
    rw [hcomp, ← Measure.map_map (measurable_add_const b) L.continuous.measurable]
    change Measure.map (fun y ↦ y + b)
      (Measure.map (⇑(L : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D))) volume) = _
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_ne,
      Measure.map_smul _ (measurable_add_const b).aemeasurable, map_add_right_eq_self]
  calc ∫⁻ x in S, g (f x) ∂volume
      = ∫⁻ x, S.indicator (fun x ↦ g (f x)) x ∂volume := (lintegral_indicator hSm _).symm
    _ ≤ ∫⁻ x, T.indicator g (f x) ∂volume := lintegral_mono fun x ↦ by
        by_cases hx : x ∈ S
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmaps x hx)]
        · simp [hx]
    _ = ∫⁻ y, T.indicator g y ∂(Measure.map f volume) :=
        (lintegral_map (hg.indicator hTm) hf_meas).symm
    _ = ENNReal.ofReal |(LinearMap.det (L : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] _))⁻¹| *
          ∫⁻ y in T, g y ∂volume := by
        rw [hmap_f, lintegral_smul_measure, lintegral_indicator hTm]; rfl

/-- Helper for `poincareAvg_lintegral_le`: `[0, 1/2]` / `[1/2, 1]` Fubini change-of-variables bound
on the Euclidean cone model (`\label{lem:br-abt-kernel}`). -/
private theorem lintegral_avgKernel_le
    (L_S : EuclideanSpace ℝ (Fin (archHermDim F₀ N)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (archHermDim F₀ N)))
    {E E' : Set (EuclideanSpace ℝ (Fin (archHermDim F₀ N)))}
    (hE_c : IsCompact E) (hE_m : MeasurableSet E) (hE'_m : MeasurableSet E')
    {Mρ : ℝ} (hMρ_nn : 0 ≤ Mρ)
    (hMρ : ∀ u ∈ AvgBall F₀ N, avgWeight F₀ N u ≤ Mρ)
    (hseg_mem : ∀ u ∈ AvgBall F₀ N, ∀ v ∈ E, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • L_S u + t • v ∈ E')
    (g : EuclideanSpace ℝ (Fin (archHermDim F₀ N)) → ℝ≥0∞)
    (hgK'_m : Measurable (E'.indicator g)) :
    let D := archHermDim F₀ N
    let volE : ℝ := volume.real E
    let detInv : ℝ := |(LinearMap.det (L_S : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] _))⁻¹|
    ∫⁻ v in E, ∫⁻ u in AvgBall F₀ N, ENNReal.ofReal (avgWeight F₀ N u) *
        (∫⁻ t in Icc (0 : ℝ) 1, E'.indicator g ((1 - t) • L_S u + t • v) ∂volume)
        ∂volume ∂volume ≤
      ENNReal.ofReal (volE * Mρ * ((2 : ℝ) ^ D * detInv) + (2 : ℝ) ^ D) *
        ∫⁻ w in E', g w ∂volume := by
  intro D volE detInv
  let gK' := E'.indicator g
  have hgK'_eq : ∫⁻ w in E', gK' w ∂volume = ∫⁻ w in E', g w ∂volume :=
    setLIntegral_congr_fun hE'_m fun w hw ↦ Set.indicator_of_mem hw g
  have hsplit_t : ∀ (v u : EuclideanSpace ℝ (Fin D)),
      ∫⁻ t in Icc (0 : ℝ) 1, gK' ((1 - t) • L_S u + t • v) ∂volume =
        (∫⁻ t in Icc (0 : ℝ) (1 / 2), gK' ((1 - t) • L_S u + t • v) ∂volume) +
        (∫⁻ t in Ioc (1 / 2 : ℝ) 1, gK' ((1 - t) • L_S u + t • v) ∂volume) := fun v u ↦ by
    have hunion : Icc (0 : ℝ) 1 = Icc (0 : ℝ) (1 / 2) ∪ Ioc (1 / 2 : ℝ) 1 := by
      ext t; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ioc]
      constructor
      · rintro ⟨h0, h1⟩; by_cases h : t ≤ 1 / 2
        · exact Or.inl ⟨h0, h⟩
        · exact Or.inr ⟨lt_of_not_ge h, h1⟩
      · rintro (⟨h0, h⟩ | ⟨h, h1⟩) <;> constructor <;> linarith
    have hdisj : Disjoint (Icc (0 : ℝ) (1 / 2)) (Ioc (1 / 2 : ℝ) 1) :=
      Set.disjoint_left.mpr fun t h1 h2 ↦ not_lt_of_ge h1.2 h2.1
    rw [hunion, lintegral_union measurableSet_Ioc hdisj]
  let scaleEquiv : ∀ (c : ℝ), c ≠ 0 →
      EuclideanSpace ℝ (Fin D) ≃L[ℝ] EuclideanSpace ℝ (Fin D) := fun c hc ↦
    (LinearEquiv.ofLinearMap (c • LinearMap.id) (c⁻¹ • LinearMap.id)
      (LinearMap.ext fun y ↦ by simp [smul_smul, mul_inv_cancel₀ hc])
      (LinearMap.ext fun y ↦ by simp [smul_smul, inv_mul_cancel₀ hc])).toContinuousLinearEquiv
  have hpartA : ∫⁻ v in E, ∫⁻ u in AvgBall F₀ N,
        ENNReal.ofReal (avgWeight F₀ N u) *
          (∫⁻ t in Icc (0 : ℝ) (1 / 2), gK' ((1 - t) • L_S u + t • v) ∂volume) ∂volume ∂volume ≤
      ENNReal.ofReal (volE * Mρ * ((2 : ℝ) ^ D * detInv)) * ∫⁻ w in E', g w ∂volume := by
    have hinner : ∀ v ∈ E, ∫⁻ u in AvgBall F₀ N, ENNReal.ofReal (avgWeight F₀ N u) *
          (∫⁻ t in Icc (0 : ℝ) (1 / 2), gK' ((1 - t) • L_S u + t • v) ∂volume) ∂volume ≤
        ENNReal.ofReal (Mρ * ((2 : ℝ) ^ D * detInv)) * ∫⁻ w in E', g w ∂volume := fun v hv ↦ by
      have hm_ut : Measurable (fun p : EuclideanSpace ℝ (Fin D) × ℝ ↦
          gK' ((1 - p.2) • L_S p.1 + p.2 • v)) :=
        hgK'_m.comp ((((continuous_const.sub continuous_snd).smul
          (L_S.continuous.comp continuous_fst)).add
          (continuous_snd.smul continuous_const)).measurable)
      calc ∫⁻ u in AvgBall F₀ N, ENNReal.ofReal (avgWeight F₀ N u) *
              (∫⁻ t in Icc (0 : ℝ) (1 / 2), gK' ((1 - t) • L_S u + t • v) ∂volume) ∂volume
          ≤ ∫⁻ u in AvgBall F₀ N, ENNReal.ofReal Mρ *
              (∫⁻ t in Icc (0 : ℝ) (1 / 2), gK' ((1 - t) • L_S u + t • v) ∂volume) ∂volume :=
            setLIntegral_mono' measurableSet_closedBall fun u hu ↦
              mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hMρ u hu)) zero_le
        _ = ENNReal.ofReal Mρ * ∫⁻ u in AvgBall F₀ N,
              (∫⁻ t in Icc (0 : ℝ) (1 / 2), gK' ((1 - t) • L_S u + t • v) ∂volume) ∂volume :=
            lintegral_const_mul _ (hm_ut.lintegral_prod_right')
        _ = ENNReal.ofReal Mρ * ∫⁻ t in Icc (0 : ℝ) (1 / 2),
              (∫⁻ u in AvgBall F₀ N, gK' ((1 - t) • L_S u + t • v) ∂volume) ∂volume := by
            congr 1; exact lintegral_lintegral_swap hm_ut.aemeasurable
        _ ≤ ENNReal.ofReal Mρ * ∫⁻ _t in Icc (0 : ℝ) (1 / 2),
              (ENNReal.ofReal ((2 : ℝ) ^ D * detInv) * ∫⁻ w in E', g w ∂volume) ∂volume := by
            refine mul_le_mul_of_nonneg_left
              (setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_) zero_le
            have h1t : (1 / 2 : ℝ) ≤ 1 - t := by linarith [ht.2]
            have h1t_pos : 0 < 1 - t := by linarith
            let Lt : EuclideanSpace ℝ (Fin D) ≃L[ℝ] EuclideanSpace ℝ (Fin D) :=
              L_S.trans (scaleEquiv (1 - t) h1t_pos.ne')
            have hdet_eq : |(LinearMap.det (Lt : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] _))⁻¹| ≤
                (2 : ℝ) ^ D * detInv := by
              have hdet : LinearMap.det (Lt : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] _) =
                  (1 - t) ^ D * LinearMap.det (L_S : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] _) := by
                have hcomp : (Lt : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D)) =
                    ((1 - t) • LinearMap.id).comp
                      (L_S : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D)) :=
                  LinearMap.ext fun _ ↦ rfl
                rw [hcomp, LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, mul_one,
                  finrank_euclideanSpace_fin]
              rw [hdet, mul_inv, abs_mul, abs_inv, abs_pow, abs_of_pos h1t_pos, ← inv_pow]
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              refine pow_le_pow_left₀ (inv_nonneg.mpr h1t_pos.le) ?_ D
              rw [inv_le_comm₀ h1t_pos zero_lt_two]; linarith
            have hmaps : ∀ u ∈ AvgBall F₀ N, Lt u + t • v ∈ E' := fun u hu ↦
              hseg_mem u hu v hv t ⟨ht.1, by linarith [ht.2]⟩
            have hch := lintegral_comp_affine_le Lt (t • v) measurableSet_closedBall hE'_m
              hmaps gK' hgK'_m
            rw [hgK'_eq] at hch
            exact hch.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hdet_eq) zero_le)
        _ ≤ ENNReal.ofReal (Mρ * ((2 : ℝ) ^ D * detInv)) * ∫⁻ w in E', g w ∂volume := by
            rw [setLIntegral_const, Real.volume_Icc, sub_zero]
            have hle1 : ENNReal.ofReal (1 / 2 : ℝ) ≤ 1 := by
              rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
            have hmul : ENNReal.ofReal Mρ * ((ENNReal.ofReal ((2 : ℝ) ^ D * detInv) *
                ∫⁻ w in E', g w ∂volume) * ENNReal.ofReal (1 / 2)) ≤
                ENNReal.ofReal Mρ * ((ENNReal.ofReal ((2 : ℝ) ^ D * detInv) *
                ∫⁻ w in E', g w ∂volume) * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle1 zero_le) zero_le
            refine hmul.trans_eq ?_
            rw [mul_one, ← mul_assoc, ← ENNReal.ofReal_mul hMρ_nn]
    calc ∫⁻ v in E, ∫⁻ u in AvgBall F₀ N, ENNReal.ofReal (avgWeight F₀ N u) *
            (∫⁻ t in Icc (0 : ℝ) (1 / 2), gK' ((1 - t) • L_S u + t • v) ∂volume) ∂volume ∂volume
        ≤ ∫⁻ _v in E, (ENNReal.ofReal (Mρ * ((2 : ℝ) ^ D * detInv)) *
            ∫⁻ w in E', g w ∂volume) ∂volume := setLIntegral_mono' hE_m hinner
      _ = ENNReal.ofReal (volE * Mρ * ((2 : ℝ) ^ D * detInv)) * ∫⁻ w in E', g w ∂volume := by
          rw [setLIntegral_const, show volume E = ENNReal.ofReal volE from
            (ENNReal.ofReal_toReal hE_c.measure_lt_top.ne).symm]
          rw [mul_comm _ (ENNReal.ofReal volE), ← mul_assoc, ← ENNReal.ofReal_mul
            (show 0 ≤ volE from ENNReal.toReal_nonneg), mul_assoc]
  have hpartB : ∫⁻ v in E, ∫⁻ u in AvgBall F₀ N,
        ENNReal.ofReal (avgWeight F₀ N u) *
          (∫⁻ t in Ioc (1 / 2 : ℝ) 1, gK' ((1 - t) • L_S u + t • v) ∂volume) ∂volume ∂volume ≤
      ENNReal.ofReal ((2 : ℝ) ^ D) * ∫⁻ w in E', g w ∂volume := by
    have hm_vu : Measurable (fun p : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) ↦
        ENNReal.ofReal (avgWeight F₀ N p.2) *
          ∫⁻ t in Ioc (1 / 2 : ℝ) 1, gK' ((1 - t) • L_S p.2 + t • p.1) ∂volume) :=
      (((avgBump F₀ N).continuous_normed.comp continuous_snd).measurable.ennreal_ofReal).mul
        ((hgK'_m.comp ((((continuous_const.sub continuous_snd).smul
          (L_S.continuous.comp (continuous_snd.comp continuous_fst))).add
          (continuous_snd.smul
            (continuous_fst.comp continuous_fst))).measurable)).lintegral_prod_right')
    rw [lintegral_lintegral_swap hm_vu.aemeasurable]
    have hinner : ∀ u ∈ AvgBall F₀ N,
        ∫⁻ v in E, ENNReal.ofReal (avgWeight F₀ N u) *
          (∫⁻ t in Ioc (1 / 2 : ℝ) 1, gK' ((1 - t) • L_S u + t • v) ∂volume) ∂volume ≤
        ENNReal.ofReal (avgWeight F₀ N u) *
          (ENNReal.ofReal ((2 : ℝ) ^ D) * ∫⁻ w in E', g w ∂volume) := fun u hu ↦ by
      have hm_vt : Measurable (fun p : EuclideanSpace ℝ (Fin D) × ℝ ↦
          gK' ((1 - p.2) • L_S u + p.2 • p.1)) :=
        hgK'_m.comp ((((continuous_const.sub continuous_snd).smul continuous_const).add
          (continuous_snd.smul continuous_fst)).measurable)
      rw [lintegral_const_mul _ (hm_vt.lintegral_prod_right')]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      rw [lintegral_lintegral_swap hm_vt.aemeasurable]
      calc ∫⁻ t in Ioc (1 / 2 : ℝ) 1,
              (∫⁻ v in E, gK' ((1 - t) • L_S u + t • v) ∂volume) ∂volume
          ≤ ∫⁻ _t in Ioc (1 / 2 : ℝ) 1,
              (ENNReal.ofReal ((2 : ℝ) ^ D) * ∫⁻ w in E', g w ∂volume) ∂volume := by
            refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
            have ht_pos : 0 < t := by linarith [ht.1]
            let Mt : EuclideanSpace ℝ (Fin D) ≃L[ℝ] EuclideanSpace ℝ (Fin D) :=
              scaleEquiv t ht_pos.ne'
            have hdet : |(LinearMap.det (Mt : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] _))⁻¹| ≤
                (2 : ℝ) ^ D := by
              have hd : LinearMap.det (Mt : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] _) = t ^ D := by
                have h1 : (Mt : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] _) = t • LinearMap.id :=
                  LinearMap.ext fun _ ↦ rfl
                rw [h1, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
              rw [hd, abs_inv, abs_pow, abs_of_pos ht_pos, ← inv_pow]
              refine pow_le_pow_left₀ (inv_nonneg.mpr ht_pos.le) ?_ D
              rw [inv_le_comm₀ ht_pos zero_lt_two]; linarith [ht.1]
            have hmaps : ∀ v ∈ E, Mt v + (1 - t) • L_S u ∈ E' := fun v hv ↦ by
              change t • v + (1 - t) • L_S u ∈ E'
              rw [add_comm]
              exact hseg_mem u hu v hv t ⟨ht_pos.le, ht.2⟩
            have hch := lintegral_comp_affine_le Mt ((1 - t) • L_S u) hE_m hE'_m hmaps gK' hgK'_m
            rw [hgK'_eq] at hch
            have hrew : (fun v ↦ gK' ((1 - t) • L_S u + t • v)) =
                fun v ↦ gK' (Mt v + (1 - t) • L_S u) := funext fun v ↦ by
              change gK' ((1 - t) • L_S u + t • v) = gK' (t • v + (1 - t) • L_S u)
              rw [add_comm]
            rw [hrew]
            exact hch.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hdet) zero_le)
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ D) * ∫⁻ w in E', g w ∂volume := by
            rw [setLIntegral_const, Real.volume_Ioc]
            have hle1 : ENNReal.ofReal (1 - (1 / 2 : ℝ)) ≤ 1 := by
              rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
            exact (mul_le_mul_of_nonneg_left hle1 zero_le).trans_eq (mul_one _)
    calc ∫⁻ u in AvgBall F₀ N, ∫⁻ v in E, ENNReal.ofReal (avgWeight F₀ N u) *
            (∫⁻ t in Ioc (1 / 2 : ℝ) 1, gK' ((1 - t) • L_S u + t • v) ∂volume) ∂volume ∂volume
        ≤ ∫⁻ u in AvgBall F₀ N, ENNReal.ofReal (avgWeight F₀ N u) *
            (ENNReal.ofReal ((2 : ℝ) ^ D) * ∫⁻ w in E', g w ∂volume) ∂volume :=
          setLIntegral_mono' measurableSet_closedBall hinner
      _ = (∫⁻ u in AvgBall F₀ N, ENNReal.ofReal (avgWeight F₀ N u) ∂volume) *
            (ENNReal.ofReal ((2 : ℝ) ^ D) * ∫⁻ w in E', g w ∂volume) :=
          lintegral_mul_const _ ((avgBump F₀ N).continuous_normed.measurable.ennreal_ofReal)
      _ ≤ 1 * (ENNReal.ofReal ((2 : ℝ) ^ D) * ∫⁻ w in E', g w ∂volume) := by
          refine mul_le_mul_of_nonneg_right ?_ zero_le
          calc ∫⁻ u in AvgBall F₀ N, ENNReal.ofReal (avgWeight F₀ N u) ∂volume
              ≤ ∫⁻ u, ENNReal.ofReal (avgWeight F₀ N u) ∂volume :=
                setLIntegral_le_lintegral _ _
            _ = ENNReal.ofReal (∫ u, avgWeight F₀ N u ∂volume) :=
                (ofReal_integral_eq_lintegral_ofReal ((avgBump F₀ N).integrable_normed
                  (μ := volume)) (.of_forall fun _ ↦ (avgBump F₀ N).nonneg_normed _)).symm
            _ = 1 := by
                change ENNReal.ofReal (∫ u, (avgBump F₀ N).normed volume u ∂volume) = 1
                rw [(avgBump F₀ N).integral_normed (μ := volume), ENNReal.ofReal_one]
      _ = ENNReal.ofReal ((2 : ℝ) ^ D) * ∫⁻ w in E', g w ∂volume := one_mul _
  have hmA : Measurable (fun p : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) ↦
      ENNReal.ofReal (avgWeight F₀ N p.2) *
        ∫⁻ t in Icc (0 : ℝ) (1 / 2), gK' ((1 - t) • L_S p.2 + t • p.1) ∂volume) :=
    (((avgBump F₀ N).continuous_normed.comp continuous_snd).measurable.ennreal_ofReal).mul
      ((hgK'_m.comp ((((continuous_const.sub continuous_snd).smul
        (L_S.continuous.comp (continuous_snd.comp continuous_fst))).add
        (continuous_snd.smul
          (continuous_fst.comp continuous_fst))).measurable)).lintegral_prod_right')
  have hsum : ∫⁻ v in E, ∫⁻ u in AvgBall F₀ N, ENNReal.ofReal (avgWeight F₀ N u) *
        (∫⁻ t in Icc (0 : ℝ) 1, gK' ((1 - t) • L_S u + t • v) ∂volume) ∂volume ∂volume =
      (∫⁻ v in E, ∫⁻ u in AvgBall F₀ N, ENNReal.ofReal (avgWeight F₀ N u) *
        (∫⁻ t in Icc (0 : ℝ) (1 / 2), gK' ((1 - t) • L_S u + t • v) ∂volume) ∂volume ∂volume) +
      (∫⁻ v in E, ∫⁻ u in AvgBall F₀ N, ENNReal.ofReal (avgWeight F₀ N u) *
        (∫⁻ t in Ioc (1 / 2 : ℝ) 1, gK' ((1 - t) • L_S u + t • v) ∂volume) ∂volume ∂volume) := by
    simp_rw [hsplit_t, mul_add]
    have h1 : ∀ v, ∫⁻ u in AvgBall F₀ N,
          (ENNReal.ofReal (avgWeight F₀ N u) *
            ∫⁻ t in Icc (0 : ℝ) (1 / 2), gK' ((1 - t) • L_S u + t • v) ∂volume +
          ENNReal.ofReal (avgWeight F₀ N u) *
            ∫⁻ t in Ioc (1 / 2 : ℝ) 1, gK' ((1 - t) • L_S u + t • v) ∂volume) ∂volume =
        (∫⁻ u in AvgBall F₀ N, ENNReal.ofReal (avgWeight F₀ N u) *
          ∫⁻ t in Icc (0 : ℝ) (1 / 2), gK' ((1 - t) • L_S u + t • v) ∂volume ∂volume) +
        (∫⁻ u in AvgBall F₀ N, ENNReal.ofReal (avgWeight F₀ N u) *
          ∫⁻ t in Ioc (1 / 2 : ℝ) 1, gK' ((1 - t) • L_S u + t • v) ∂volume ∂volume) := fun v ↦
      lintegral_add_left (hmA.comp (measurable_const.prodMk measurable_id)) _
    simp_rw [h1]
    exact lintegral_add_left (hmA.lintegral_prod_right') _
  rw [hsum]
  calc (∫⁻ v in E, ∫⁻ u in AvgBall F₀ N, ENNReal.ofReal (avgWeight F₀ N u) *
          (∫⁻ t in Icc (0 : ℝ) (1 / 2), gK' ((1 - t) • L_S u + t • v) ∂volume) ∂volume ∂volume) +
        (∫⁻ v in E, ∫⁻ u in AvgBall F₀ N, ENNReal.ofReal (avgWeight F₀ N u) *
          (∫⁻ t in Ioc (1 / 2 : ℝ) 1, gK' ((1 - t) • L_S u + t • v) ∂volume) ∂volume ∂volume)
      ≤ ENNReal.ofReal (volE * Mρ * ((2 : ℝ) ^ D * detInv)) * ∫⁻ w in E', g w ∂volume +
          ENNReal.ofReal ((2 : ℝ) ^ D) * ∫⁻ w in E', g w ∂volume := add_le_add hpartA hpartB
    _ = ENNReal.ofReal (volE * Mρ * ((2 : ℝ) ^ D * detInv) + (2 : ℝ) ^ D) *
          ∫⁻ w in E', g w ∂volume := by
        have h1 : 0 ≤ volE * Mρ * ((2 : ℝ) ^ D * detInv) := by
          have : 0 ≤ volE := ENNReal.toReal_nonneg
          have : 0 ≤ detInv := abs_nonneg _
          positivity
        rw [← add_mul, ← ENNReal.ofReal_add h1 (by positivity)]

private lemma avgWeight_eq :
    avgWeight F₀ N =
      (avgBump F₀ N).normed (volume : Measure (EuclideanSpace ℝ (Fin (archHermDim F₀ N)))) :=
  rfl

private lemma avgBallMeas_eq :
    avgBallMeas F₀ N =
      Measure.comap
        (Subtype.val : AvgBall F₀ N → EuclideanSpace ℝ (Fin (archHermDim F₀ N))) volume :=
  rfl

private lemma avgCenter_eq (S : VoronoiFace F₀ N)
    (u : EuclideanSpace ℝ (Fin (archHermDim F₀ N))) :
    avgCenter S u = congProdHermAct (faceOrbitElem S) ((archHermEquivEucl F₀ N).symm u) :=
  rfl

private lemma poincareAvg_eq {d : ℕ} (S : VoronoiFace F₀ N)
    (η : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin (d + 1)]→L[ℝ] ℝ)
    (x : ArchHermSpace F₀ N) :
    poincareAvg S η x =
      ∫ u : AvgBall F₀ N,
        avgWeight F₀ N u.1 • poincareHomotopy (avgCenter S u.1) η x ∂(avgBallMeas F₀ N) :=
  rfl

/-- `[0, 1/2]` / `[1/2, 1]` inductive `L¹` continuity of `poincareAvg` on compact subsets of
`archPosConeOpens F₀ N` (`\label{prop:br-abt-l1}`). -/
theorem poincareAvg_lintegral_le {d : ℕ} (S : VoronoiFace F₀ N)
    (K : Set (ArchHermSpace F₀ N)) (hK : IsCompact K)
    (hK_sub : K ⊆ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N))) :
    ∃ (K' : Set (ArchHermSpace F₀ N)) (C : ℝ),
      IsCompact K' ∧ K' ⊆ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) ∧ 0 < C ∧
      ∀ (η : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin (d + 1)]→L[ℝ] ℝ),
        ContinuousOn η (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) →
        ∫⁻ v in (archHermEquivEucl F₀ N) '' K,
          ENNReal.ofReal ‖poincareAvg S η ((archHermEquivEucl F₀ N).symm v)‖ ∂volume ≤
          ENNReal.ofReal C *
            ∫⁻ w in (archHermEquivEucl F₀ N) '' K',
              ENNReal.ofReal ‖η ((archHermEquivEucl F₀ N).symm w)‖ ∂volume := by
  let e := archHermEquivEucl F₀ N
  let D := archHermDim F₀ N
  let A : ArchHermSpace F₀ N ≃L[ℝ] ArchHermSpace F₀ N :=
    (LinearEquiv.ofLinearMap (congProdHermAct (faceOrbitElem S)).toLinearMap
      (congProdHermAct (faceOrbitElem S)⁻¹).toLinearMap
      (LinearMap.ext fun H ↦ by
        change congProdHermAct (faceOrbitElem S) (congProdHermAct (faceOrbitElem S)⁻¹ H) = H
        rw [← congProdHermAct_mul, mul_inv_cancel, congProdHermAct_one])
      (LinearMap.ext fun H ↦ by
        change congProdHermAct (faceOrbitElem S)⁻¹ (congProdHermAct (faceOrbitElem S) H) = H
        rw [← congProdHermAct_mul, inv_mul_cancel, congProdHermAct_one])).toContinuousLinearEquiv
  let L_S : EuclideanSpace ℝ (Fin D) ≃L[ℝ] EuclideanSpace ℝ (Fin D) := (e.symm.trans A).trans e
  have hLS_eq : ∀ u, avgCenter S u = e.symm (L_S u) := fun u ↦ by
    simp only [L_S, A, avgCenter_eq, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.symm_apply_apply]; rfl
  let K_ball : Set (ArchHermSpace F₀ N) := avgCenter S '' AvgBall F₀ N
  have hKball_c : IsCompact K_ball := (isCompact_closedBall _ _).image
    ((congProdHermAct (faceOrbitElem S)).continuous.comp e.symm.continuous)
  have hKball_sub : K_ball ⊆ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) := by
    rintro _ ⟨u, hu, rfl⟩; exact avgCenter_mem_cone S hu
  let lineF : (ArchHermSpace F₀ N × ArchHermSpace F₀ N) × ℝ → ArchHermSpace F₀ N :=
    fun p ↦ lineMap p.1.1 p.1.2 p.2
  have hlineF_c : Continuous lineF := by
    change Continuous (fun p : (ArchHermSpace F₀ N × ArchHermSpace F₀ N) × ℝ ↦
      p.2 • (p.1.2 - p.1.1) + p.1.1)
    exact (continuous_snd.smul ((continuous_snd.comp continuous_fst).sub
      (continuous_fst.comp continuous_fst))).add (continuous_fst.comp continuous_fst)
  let K' : Set (ArchHermSpace F₀ N) := lineF '' ((K_ball ×ˢ K) ×ˢ Icc (0 : ℝ) 1)
  have hK'_c : IsCompact K' := ((hKball_c.prod hK).prod isCompact_Icc).image hlineF_c
  have hK'_sub : K' ⊆ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) := by
    rintro _ ⟨⟨⟨y, x⟩, t⟩, ⟨⟨hy, hx⟩, ht⟩, rfl⟩
    exact (convex_archPosConeOpens F₀ N).segment_subset (hKball_sub hy) (hK_sub hx)
      (lineMap_mem_segment ℝ y x ht)
  have hmem_K' : ∀ {u : EuclideanSpace ℝ (Fin D)} {x : ArchHermSpace F₀ N} {t : ℝ},
      u ∈ AvgBall F₀ N → x ∈ K → t ∈ Icc (0 : ℝ) 1 → lineMap (avgCenter S u) x t ∈ K' :=
    fun {u x t} hu hx ht ↦ ⟨((avgCenter S u, x), t), ⟨⟨⟨u, hu, rfl⟩, hx⟩, ht⟩, rfl⟩
  let E : Set (EuclideanSpace ℝ (Fin D)) := e '' K
  let E' : Set (EuclideanSpace ℝ (Fin D)) := e '' K'
  have hE_c : IsCompact E := hK.image e.continuous
  have hE'_c : IsCompact E' := hK'_c.image e.continuous
  have hE_m : MeasurableSet E := hE_c.isClosed.measurableSet
  have hE'_m : MeasurableSet E' := hE'_c.isClosed.measurableSet
  obtain ⟨R, hR⟩ := (hK.prod hKball_c).exists_bound_of_continuousOn
    (continuous_fst.sub continuous_snd).norm.continuousOn
  let R₀ : ℝ := max R 0
  have hR₀ : ∀ x ∈ K, ∀ y ∈ K_ball, ‖x - y‖ ≤ R₀ := fun x hx y hy ↦ by
    have h1 : ‖x - y‖ ≤ R := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hR (x, y) ⟨hx, hy⟩
    exact h1.trans (le_max_left _ _)
  obtain ⟨Mw, hMw⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn
    (avgBump F₀ N).continuous_normed.continuousOn
  let Mρ : ℝ := max Mw 0
  have hMρ : ∀ u ∈ AvgBall F₀ N, avgWeight F₀ N u ≤ Mρ := fun u hu ↦ by
    have h1 : |avgWeight F₀ N u| ≤ Mw := by
      simpa [avgWeight_eq, Real.norm_eq_abs] using hMw u hu
    exact (le_abs_self _).trans (h1.trans (le_max_left _ _))
  let volE : ℝ := volume.real E
  let detInv : ℝ := |(LinearMap.det (L_S : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] _))⁻¹|
  let C : ℝ := R₀ * (volE * Mρ * ((2 : ℝ) ^ D * detInv) + (2 : ℝ) ^ D) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ R₀ * (volE * Mρ * ((2 : ℝ) ^ D * detInv) + (2 : ℝ) ^ D) := by
      have : 0 ≤ volE := ENNReal.toReal_nonneg
      have : 0 ≤ R₀ := le_max_right _ _
      have : 0 ≤ Mρ := le_max_right _ _
      have : 0 ≤ detInv := abs_nonneg _
      positivity
    linarith
  refine ⟨K', C, hK'_c, hK'_sub, hC_pos, fun η hη ↦ ?_⟩
  have _ : CompactSpace (AvgBall F₀ N) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let g : EuclideanSpace ℝ (Fin D) → ℝ≥0∞ :=
    fun w ↦ ENNReal.ofReal ‖η (e.symm w)‖
  let gK' : EuclideanSpace ℝ (Fin D) → ℝ≥0∞ := E'.indicator g
  have hg_cont : ContinuousOn (fun w ↦ ‖η (e.symm w)‖) E' :=
    (hη.comp e.symm.continuous.continuousOn fun w hw ↦ by
      obtain ⟨x, hx, hxw⟩ := hw
      rw [← hxw, ContinuousLinearEquiv.symm_apply_apply]; exact hK'_sub hx).norm
  have hgK'_m : Measurable gK' := by
    classical
    intro s hs
    have hcont_sub : Continuous (fun w : E' ↦ ENNReal.ofReal ‖η (e.symm w.1)‖) :=
      ENNReal.continuous_ofReal.comp (continuousOn_iff_continuous_domRestrict.mp hg_cont)
    have hpre : MeasurableSet (E' ∩ g ⁻¹' s) := by
      have heq : E' ∩ g ⁻¹' s =
          Subtype.val '' ((fun w : E' ↦ ENNReal.ofReal ‖η (e.symm w.1)‖) ⁻¹' s) := by
        ext w; constructor
        · rintro ⟨hw, hws⟩; exact ⟨⟨w, hw⟩, hws, rfl⟩
        · rintro ⟨⟨w, hw⟩, hws, rfl⟩; exact ⟨hw, hws⟩
      rw [heq]
      exact (MeasurableEmbedding.subtype_coe hE'_m).measurableSet_image.mpr
        (hcont_sub.measurable hs)
    have hpre_eq : gK' ⁻¹' s =
        (E' ∩ g ⁻¹' s) ∪ (E'ᶜ ∩ if (0 : ℝ≥0∞) ∈ s then Set.univ else ∅) := by
      ext w; by_cases hw : w ∈ E' <;> simp [gK', hw]
    rw [hpre_eq]
    by_cases h0 : (0 : ℝ≥0∞) ∈ s
    · rw [ite_eq_left h0]; exact hpre.union (hE'_m.compl.inter MeasurableSet.univ)
    · rw [ite_eq_right h0]; exact hpre.union (hE'_m.compl.inter MeasurableSet.empty)
  have hpt : ∀ v ∈ E,
      ENNReal.ofReal ‖poincareAvg S η (e.symm v)‖ ≤
        ENNReal.ofReal R₀ * ∫⁻ u in AvgBall F₀ N,
          ENNReal.ofReal (avgWeight F₀ N u) *
            (∫⁻ t in Icc (0 : ℝ) 1, gK' ((1 - t) • L_S u + t • v) ∂volume) ∂volume := by
    intro v hv
    obtain ⟨x, hxK, rfl⟩ := hv
    rw [ContinuousLinearEquiv.symm_apply_apply]
    have hnorm_poinc : ∀ u : AvgBall F₀ N,
        ‖poincareHomotopy (avgCenter S u.1) η x‖ ≤
          R₀ * ∫ t in Icc (0 : ℝ) 1, ‖η (lineMap (avgCenter S u.1) x t)‖ ∂volume := fun u ↦ by
      rw [poincareHomotopy_apply, intervalIntegral.integral_of_le zero_le_one]
      have hmem_seg : ∀ t ∈ Icc (0 : ℝ) 1, lineMap (avgCenter S u.1) x t ∈ K' := fun t ht ↦
        hmem_K' u.2 hxK ht
      have hcont_t : ContinuousOn (fun t : ℝ ↦ ‖η (lineMap (avgCenter S u.1) x t)‖)
          (Icc (0 : ℝ) 1) :=
        (hη.comp lineMap_continuous.continuousOn fun t ht ↦ hK'_sub (hmem_seg t ht)).norm
      have hint_t : IntegrableOn (fun t : ℝ ↦ ‖η (lineMap (avgCenter S u.1) x t)‖)
          (Icc (0 : ℝ) 1) volume := hcont_t.integrableOn_Icc
      have hIoc_eq : ∫ t in Ioc (0 : ℝ) 1, ‖η (lineMap (avgCenter S u.1) x t)‖ ∂volume =
          ∫ t in Icc (0 : ℝ) 1, ‖η (lineMap (avgCenter S u.1) x t)‖ ∂volume :=
        MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc
      rw [← hIoc_eq, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hint_t.mono_set Ioc_subset_Icc_self |>.const_mul R₀) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 ≤ t := ht.1.le
      have ht1 : t ≤ 1 := ht.2
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ht0 _)]
      calc t ^ d * ‖(η (lineMap (avgCenter S u.1) x t)).curryLeft (x - avgCenter S u.1)‖
          ≤ 1 * (‖η (lineMap (avgCenter S u.1) x t)‖ * ‖x - avgCenter S u.1‖) := by
            refine mul_le_mul (pow_le_one₀ ht0 ht1) ?_ (norm_nonneg _) zero_le_one
            calc ‖(η (lineMap (avgCenter S u.1) x t)).curryLeft (x - avgCenter S u.1)‖
                ≤ ‖(η (lineMap (avgCenter S u.1) x t)).curryLeft‖ * ‖x - avgCenter S u.1‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ = ‖η (lineMap (avgCenter S u.1) x t)‖ * ‖x - avgCenter S u.1‖ := by
                  simp [ContinuousAlternatingMap.norm_curryLeft]
        _ ≤ R₀ * ‖η (lineMap (avgCenter S u.1) x t)‖ := by
            rw [one_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hR₀ x hxK _ ⟨u.1, u.2, rfl⟩) (norm_nonneg _)
    have hcont_u : Continuous (fun u : AvgBall F₀ N ↦
        ∫ t in Icc (0 : ℝ) 1, ‖η (lineMap (avgCenter S u.1) x t)‖ ∂volume) := by
      have hjoint : Continuous (fun p : AvgBall F₀ N × unitInterval ↦
          ‖η (lineMap (avgCenter S p.1.1) x (p.2 : ℝ))‖) :=
        (hη.comp_continuous (by
          change Continuous (fun p : AvgBall F₀ N × unitInterval ↦
            (p.2 : ℝ) • (x - avgCenter S p.1.1) + avgCenter S p.1.1)
          have hctr : Continuous (fun u : AvgBall F₀ N ↦ avgCenter S u.1) :=
            (congProdHermAct (faceOrbitElem S)).continuous.comp
              (e.symm.continuous.comp continuous_subtype_val)
          exact ((continuous_subtype_val.comp continuous_snd).smul
            (continuous_const.sub (hctr.comp continuous_fst))).add
            (hctr.comp continuous_fst))
          fun p ↦ hK'_sub (hmem_K' p.1.2 hxK p.2.2)).norm
      have hcI : Continuous (fun u : AvgBall F₀ N ↦
          ∫ t : unitInterval, ‖η (lineMap (avgCenter S u.1) x (t : ℝ))‖ ∂volume) :=
        continuous_iff_continuousAt.mpr fun u₀ ↦ by
          simpa using continuousAt_integral_smul_of_continuousOn
            (μ := (volume : Measure unitInterval))
            (g := fun _ : unitInterval ↦ (1 : ℝ)) (integrable_const 1) continuous_id isOpen_univ
            hjoint.continuousOn (x₀ := u₀) fun _ ↦ Set.mem_univ _
      refine hcI.congr fun u ↦ ?_
      exact MeasureTheory.integral_subtype_comap measurableSet_Icc
        (fun t : ℝ ↦ ‖η (lineMap (avgCenter S u.1) x t)‖)
    have hbound_inner : Integrable (fun u : AvgBall F₀ N ↦
        avgWeight F₀ N u.1 * ∫ t in Icc (0 : ℝ) 1, ‖η (lineMap (avgCenter S u.1) x t)‖
          ∂volume) (avgBallMeas F₀ N) := by
      obtain ⟨M₁, hM₁⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_u.continuousOn
      have h1 : Integrable (fun u : AvgBall F₀ N ↦
          (∫ t in Icc (0 : ℝ) 1, ‖η (lineMap (avgCenter S u.1) x t)‖ ∂volume) *
            avgWeight F₀ N u.1) (avgBallMeas F₀ N) :=
        integrable_avgWeight_ball.bdd_mul hcont_u.aestronglyMeasurable
          (.of_forall fun u ↦ hM₁ u (Set.mem_univ _))
      exact h1.congr (.of_forall fun u ↦ mul_comm _ _)
    have hbound_int : Integrable (fun u : AvgBall F₀ N ↦
        avgWeight F₀ N u.1 * (R₀ * ∫ t in Icc (0 : ℝ) 1, ‖η (lineMap (avgCenter S u.1) x t)‖
          ∂volume)) (avgBallMeas F₀ N) :=
      (hbound_inner.const_mul R₀).congr (.of_forall fun u ↦ by ring)
    have hnorm_avg : ‖poincareAvg S η x‖ ≤
        R₀ * ∫ u : AvgBall F₀ N, avgWeight F₀ N u.1 *
          (∫ t in Icc (0 : ℝ) 1, ‖η (lineMap (avgCenter S u.1) x t)‖ ∂volume)
          ∂(avgBallMeas F₀ N) := by
      rw [poincareAvg_eq, ← integral_const_mul]
      refine (norm_integral_le_of_norm_le hbound_int (.of_forall fun u ↦ ?_)).trans_eq ?_
      · rw [norm_smul, avgWeight_eq, Real.norm_of_nonneg ((avgBump F₀ N).nonneg_normed _)]
        exact mul_le_mul_of_nonneg_left (hnorm_poinc u) ((avgBump F₀ N).nonneg_normed _)
      · refine integral_congr_ae (.of_forall fun u ↦ ?_); ring
    have hline_eq : ∀ (u : EuclideanSpace ℝ (Fin D)) (t : ℝ),
        lineMap (avgCenter S u) x t = e.symm ((1 - t) • L_S u + t • e x) := fun u t ↦ by
      rw [hLS_eq u, lineMap_apply_module, map_add, map_smul, map_smul,
        ContinuousLinearEquiv.symm_apply_apply]
    calc ENNReal.ofReal ‖poincareAvg S η x‖
        ≤ ENNReal.ofReal (R₀ * ∫ u : AvgBall F₀ N, avgWeight F₀ N u.1 *
            (∫ t in Icc (0 : ℝ) 1, ‖η (lineMap (avgCenter S u.1) x t)‖ ∂volume)
            ∂(avgBallMeas F₀ N)) := ENNReal.ofReal_le_ofReal hnorm_avg
      _ = ENNReal.ofReal R₀ * ENNReal.ofReal (∫ u : AvgBall F₀ N, avgWeight F₀ N u.1 *
            (∫ t in Icc (0 : ℝ) 1, ‖η (lineMap (avgCenter S u.1) x t)‖ ∂volume)
            ∂(avgBallMeas F₀ N)) := ENNReal.ofReal_mul (le_max_right R 0)
      _ = ENNReal.ofReal R₀ * ∫⁻ u : AvgBall F₀ N,
            ENNReal.ofReal (avgWeight F₀ N u.1 *
              (∫ t in Icc (0 : ℝ) 1, ‖η (lineMap (avgCenter S u.1) x t)‖ ∂volume))
            ∂(avgBallMeas F₀ N) := by
          congr 1
          exact ofReal_integral_eq_lintegral_ofReal hbound_inner (.of_forall fun u ↦
            mul_nonneg ((avgBump F₀ N).nonneg_normed _) (integral_nonneg fun _ ↦ norm_nonneg _))
      _ = ENNReal.ofReal R₀ * ∫⁻ u in AvgBall F₀ N,
            ENNReal.ofReal (avgWeight F₀ N u) *
              (∫⁻ t in Icc (0 : ℝ) 1, gK' ((1 - t) • L_S u + t • e x) ∂volume) ∂volume := by
          congr 1
          rw [avgBallMeas_eq, MeasureTheory.lintegral_subtype_comap (s := AvgBall F₀ N)
            measurableSet_closedBall
            (fun u ↦ ENNReal.ofReal (avgWeight F₀ N u *
              ∫ t in Icc (0 : ℝ) 1, ‖η (lineMap (avgCenter S u) x t)‖ ∂volume))]
          refine setLIntegral_congr_fun measurableSet_closedBall fun u hu ↦ ?_
          rw [avgWeight_eq, ENNReal.ofReal_mul ((avgBump F₀ N).nonneg_normed _)]
          congr 1
          have hcont_t : ContinuousOn (fun t : ℝ ↦ ‖η (lineMap (avgCenter S u) x t)‖)
              (Icc (0 : ℝ) 1) :=
            (hη.comp lineMap_continuous.continuousOn fun t ht ↦ hK'_sub (hmem_K' hu hxK ht)).norm
          rw [ofReal_integral_eq_lintegral_ofReal hcont_t.integrableOn_Icc
            (.of_forall fun _ ↦ norm_nonneg _)]
          refine setLIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
          rw [hline_eq u t]
          have hmemE' : (1 - t) • L_S u + t • e x ∈ E' := by
            refine ⟨lineMap (avgCenter S u) x t, hmem_K' hu hxK ht, ?_⟩
            rw [hline_eq u t, ContinuousLinearEquiv.apply_symm_apply]
          simp [gK', g, hmemE']
  have hmeas_inner : Measurable (fun v : EuclideanSpace ℝ (Fin D) ↦
      ∫⁻ u in AvgBall F₀ N, ENNReal.ofReal (avgWeight F₀ N u) *
        ∫⁻ t in Icc (0 : ℝ) 1, gK' ((1 - t) • L_S u + t • v) ∂volume ∂volume) :=
    ((((avgBump F₀ N).continuous_normed.comp continuous_snd).measurable.ennreal_ofReal).mul
      ((hgK'_m.comp ((((continuous_const.sub continuous_snd).smul
        (L_S.continuous.comp (continuous_snd.comp continuous_fst))).add
        (continuous_snd.smul
          (continuous_fst.comp continuous_fst))).measurable)).lintegral_prod_right'))
      |>.lintegral_prod_right'
  have hseg_mem : ∀ u ∈ AvgBall F₀ N, ∀ v ∈ E, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • L_S u + t • v ∈ E' := fun u hu v hv t ht ↦ by
    obtain ⟨x, hxK, hxv⟩ := hv
    refine ⟨lineMap (avgCenter S u) x t, hmem_K' hu hxK ht, ?_⟩
    rw [← hxv, lineMap_apply_module, map_add, map_smul, map_smul, hLS_eq u,
      ContinuousLinearEquiv.apply_symm_apply]
  have hker := lintegral_avgKernel_le L_S hE_c hE_m hE'_m (le_max_right Mw 0) hMρ hseg_mem g hgK'_m
  calc ∫⁻ v in E, ENNReal.ofReal ‖poincareAvg S η (e.symm v)‖ ∂volume
      ≤ ∫⁻ v in E, ENNReal.ofReal R₀ * ∫⁻ u in AvgBall F₀ N,
          ENNReal.ofReal (avgWeight F₀ N u) *
            (∫⁻ t in Icc (0 : ℝ) 1, gK' ((1 - t) • L_S u + t • v) ∂volume) ∂volume ∂volume :=
        setLIntegral_mono' hE_m hpt
    _ = ENNReal.ofReal R₀ * ∫⁻ v in E, ∫⁻ u in AvgBall F₀ N,
          ENNReal.ofReal (avgWeight F₀ N u) *
            (∫⁻ t in Icc (0 : ℝ) 1, gK' ((1 - t) • L_S u + t • v) ∂volume) ∂volume ∂volume :=
        lintegral_const_mul _ hmeas_inner
    _ ≤ ENNReal.ofReal R₀ *
          (ENNReal.ofReal (volE * Mρ * ((2 : ℝ) ^ D * detInv) + (2 : ℝ) ^ D) *
            ∫⁻ w in E', g w ∂volume) :=
        mul_le_mul_of_nonneg_left hker zero_le
    _ ≤ ENNReal.ofReal C * ∫⁻ w in E', g w ∂volume := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ zero_le
        rw [← ENNReal.ofReal_mul (le_max_right R 0)]
        exact ENNReal.ofReal_le_ofReal (by dsimp only [C]; linarith)

private theorem lintegral_finset_sum_aemeas {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ≥0∞}
    (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [lintegral_add_left' (hf a (Finset.mem_insert_self a s)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Inductive `L¹` continuity of `btFormAvg` on compact subsets of `archPosConeOpens F₀ N`
(`\label{prop:br-abt-l1}`). -/
theorem btFormAvg_lintegral_le (hN : 1 ≤ N) {m : ℕ} :
    ∀ (p d : ℕ) (h : p + d = m) (S : Fin (p + 1) → VoronoiFace F₀ N)
      (K : Set (ArchHermSpace F₀ N)), IsCompact K →
      K ⊆ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) →
      ∃ (K' : Set (ArchHermSpace F₀ N)) (C : ℝ),
        IsCompact K' ∧ K' ⊆ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) ∧ 0 < C ∧
        ∀ (ω₀ : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin (m + 1)]→L[ℝ] ℝ),
          ContDiffOn ℝ 1 ω₀ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) →
          (∀ y ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)), extDeriv ω₀ y = 0) →
          (∀ (g : CongProdGroup F₀ N) (y : ArchHermSpace F₀ N),
            y ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) →
              (ω₀ (congProdHermAct g y)).compContinuousLinearMap (congProdHermAct g) = ω₀ y) →
          ∫⁻ v in (archHermEquivEucl F₀ N) '' K,
            ENNReal.ofReal ‖btFormAvg ω₀ p d h S ((archHermEquivEucl F₀ N).symm v)‖ ∂volume ≤
            ENNReal.ofReal C *
              ∫⁻ w in (archHermEquivEucl F₀ N) '' K',
                ENNReal.ofReal ‖ω₀ ((archHermEquivEucl F₀ N).symm w)‖ ∂volume := by
  intro p
  induction p with
  | zero =>
      intro d h S K hK hK_sub
      have hd : d = m := by omega
      subst hd
      obtain ⟨K', C, hK'_c, hK'_sub, hC_pos, hbd⟩ := poincareAvg_lintegral_le (S 0) K hK hK_sub
      exact ⟨K', C, hK'_c, hK'_sub, hC_pos, fun ω₀ hcd _ _ ↦ hbd ω₀ hcd.continuousOn⟩
  | succ p ih =>
      intro d h S K hK hK_sub
      obtain ⟨K₁, C₁, hK₁_c, hK₁_sub, hC₁_pos, hbd₁⟩ :=
        poincareAvg_lintegral_le (S (Fin.last (p + 1))) K hK hK_sub
      choose Kj Cj hKj_c hKj_sub hCj_pos hbdj using fun j : Fin (p + 2) ↦
        ih (d + 1) (by omega) (S ∘ j.succAbove) K₁ hK₁_c hK₁_sub
      let K' : Set (ArchHermSpace F₀ N) := ⋃ j : Fin (p + 2), Kj j
      have hK'_c : IsCompact K' := isCompact_iUnion hKj_c
      have hK'_sub : K' ⊆ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) :=
        Set.iUnion_subset hKj_sub
      let C : ℝ := C₁ * (∑ j : Fin (p + 2), Cj j)
      have hC_pos : 0 < C :=
        mul_pos hC₁_pos (Finset.sum_pos (fun j _ ↦ hCj_pos j) Finset.univ_nonempty)
      refine ⟨K', C, hK'_c, hK'_sub, hC_pos, fun ω₀ hcd hcl hinv ↦ ?_⟩
      obtain ⟨hcd_p, _, _⟩ := btFormAvg_spec hN hcd hcl hinv p (d + 1) (by omega)
      have hcd_diff : ContinuousOn (cechDiffForm (btFormAvg ω₀ p (d + 1) (by omega)) S)
          (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) :=
        (ContDiffOn.sum fun (j : Fin (p + 2)) _ ↦
          (contDiffOn_const (c := (-1 : ℝ) ^ (j : ℕ))).smul (hcd_p (S ∘ j.succAbove))).continuousOn
      have hstep1 := hbd₁ (cechDiffForm (btFormAvg ω₀ p (d + 1) (by omega)) S) hcd_diff
      let e := archHermEquivEucl F₀ N
      have hE₁_m : MeasurableSet (e '' K₁) := (hK₁_c.image e.continuous).isClosed.measurableSet
      have hsum_le : ∫⁻ w in e '' K₁,
            ENNReal.ofReal ‖cechDiffForm (btFormAvg ω₀ p (d + 1) (by omega)) S (e.symm w)‖ ∂volume ≤
          ∑ j : Fin (p + 2), ∫⁻ w in e '' K₁,
            ENNReal.ofReal ‖btFormAvg ω₀ p (d + 1) (by omega) (S ∘ j.succAbove) (e.symm w)‖
            ∂volume := by
        have hpt : ∀ w ∈ e '' K₁,
            ENNReal.ofReal ‖cechDiffForm (btFormAvg ω₀ p (d + 1) (by omega)) S (e.symm w)‖ ≤
              ∑ j : Fin (p + 2),
                ENNReal.ofReal ‖btFormAvg ω₀ p (d + 1) (by omega) (S ∘ j.succAbove) (e.symm w)‖ :=
          fun w _ ↦ by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
            refine ENNReal.ofReal_le_ofReal
              ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
            rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        refine (setLIntegral_mono' hE₁_m hpt).trans_eq ?_
        exact lintegral_finset_sum_aemeas _ fun j _ ↦
          (((hcd_p (S ∘ j.succAbove)).continuousOn.comp e.symm.continuous.continuousOn
            (fun w hw ↦ by
              obtain ⟨x, hx, hxw⟩ := hw
              rw [← hxw, ContinuousLinearEquiv.symm_apply_apply]; exact hK₁_sub hx)).norm
            |>.aemeasurable hE₁_m).ennreal_ofReal
      calc ∫⁻ v in e '' K, ENNReal.ofReal ‖btFormAvg ω₀ (p + 1) d h S (e.symm v)‖ ∂volume
          ≤ ENNReal.ofReal C₁ * ∫⁻ w in e '' K₁,
              ENNReal.ofReal ‖cechDiffForm (btFormAvg ω₀ p (d + 1) (by omega)) S (e.symm w)‖
              ∂volume := hstep1
        _ ≤ ENNReal.ofReal C₁ * ∑ j : Fin (p + 2), ∫⁻ w in e '' K₁,
              ENNReal.ofReal ‖btFormAvg ω₀ p (d + 1) (by omega) (S ∘ j.succAbove) (e.symm w)‖
              ∂volume := mul_le_mul_of_nonneg_left hsum_le zero_le
        _ ≤ ENNReal.ofReal C₁ * ∑ j : Fin (p + 2),
              ENNReal.ofReal (Cj j) *
                ∫⁻ w in e '' K', ENNReal.ofReal ‖ω₀ (e.symm w)‖ ∂volume := by
            refine mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun j _ ↦ (hbdj j ω₀ hcd hcl hinv).trans ?_) zero_le
            exact mul_le_mul_of_nonneg_left
              (lintegral_mono_set (Set.image_mono (Set.subset_iUnion Kj j))) zero_le
        _ = ENNReal.ofReal C * ∫⁻ w in e '' K', ENNReal.ofReal ‖ω₀ (e.symm w)‖ ∂volume := by
            rw [← Finset.sum_mul, ← mul_assoc, ← ENNReal.ofReal_sum_of_nonneg
              (fun j _ ↦ (hCj_pos j).le), ← ENNReal.ofReal_mul hC₁_pos.le]

/-- `L¹` continuity of the top scalar functional `btConstAvg` (`\label{prop:br-abt-const-l1}`). -/
theorem btConstAvg_abs_le_lintegral (hN : 1 ≤ N) {m : ℕ}
    (T : Fin (m + 2) → VoronoiFace F₀ N) :
    ∃ (K_T : Set (ArchHermSpace F₀ N)) (C_T : ℝ),
      IsCompact K_T ∧ K_T ⊆ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) ∧ 0 < C_T ∧
      ∀ (ω₀ : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin (m + 1)]→L[ℝ] ℝ),
        ContDiffOn ℝ 1 ω₀ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) →
        (∀ y ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)), extDeriv ω₀ y = 0) →
        (∀ (g : CongProdGroup F₀ N) (y : ArchHermSpace F₀ N),
          y ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) →
            (ω₀ (congProdHermAct g y)).compContinuousLinearMap (congProdHermAct g) = ω₀ y) →
        ENNReal.ofReal |btConstAvg ω₀ T| ≤
          ENNReal.ofReal C_T *
            ∫⁻ w in (archHermEquivEucl F₀ N) '' K_T,
              ENNReal.ofReal ‖ω₀ ((archHermEquivEucl F₀ N).symm w)‖ ∂volume := by
  let e := archHermEquivEucl F₀ N
  let K₀ : Set (ArchHermSpace F₀ N) := e.symm '' AvgBall F₀ N
  have hK₀_c : IsCompact K₀ := (isCompact_closedBall _ _).image e.symm.continuous
  have hK₀_sub : K₀ ⊆ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) :=
    Set.image_subset_iff.mpr fun _ hu ↦ avgBall_subset_cone hu
  have heK₀ : e '' K₀ = AvgBall F₀ N := by
    ext u; simp [K₀]
  have hvol_pos : 0 < volume.real (AvgBall F₀ N) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume _ avgRadius_pos).ne'
      measure_closedBall_lt_top.ne
  choose Kj Cj hKj_c hKj_sub hCj_pos hbdj using fun j : Fin (m + 2) ↦
    btFormAvg_lintegral_le hN m 0 (Nat.add_zero m) (T ∘ j.succAbove) K₀ hK₀_c hK₀_sub
  let K_T : Set (ArchHermSpace F₀ N) := ⋃ j : Fin (m + 2), Kj j
  have hKT_c : IsCompact K_T := isCompact_iUnion hKj_c
  have hKT_sub : K_T ⊆ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) :=
    Set.iUnion_subset hKj_sub
  let C_T : ℝ := (volume.real (AvgBall F₀ N))⁻¹ * ∑ j : Fin (m + 2), Cj j
  have hCT_pos : 0 < C_T := mul_pos (inv_pos.mpr hvol_pos)
    (Finset.sum_pos (fun j _ ↦ hCj_pos j) Finset.univ_nonempty)
  refine ⟨K_T, C_T, hKT_c, hKT_sub, hCT_pos, fun ω₀ hcd hcl hinv ↦ ?_⟩
  obtain ⟨hcd_m, _, _⟩ := btFormAvg_spec hN hcd hcl hinv m 0 (Nat.add_zero m)
  have hvol_eq : volume (AvgBall F₀ N) = ENNReal.ofReal (volume.real (AvgBall F₀ N)) :=
    (ENNReal.ofReal_toReal measure_closedBall_lt_top.ne).symm
  have hpt : ∀ u ∈ AvgBall F₀ N,
      ENNReal.ofReal |btConstAvg ω₀ T| ≤
        ∑ j : Fin (m + 2),
          ENNReal.ofReal ‖btFormAvg ω₀ m 0 (Nat.add_zero m) (T ∘ j.succAbove) (e.symm u)‖ := by
    intro u hu
    have hP : e.symm u ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) :=
      avgBall_subset_cone hu
    have hc := congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin 0]→L[ℝ] ℝ ↦ α 0)
      (cechDiffForm_btFormAvg_top_const hN hcd hcl hinv T ⟨e.symm u, hP⟩)
    rw [ContinuousAlternatingMap.constOfIsEmpty_apply] at hc
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _), ← hc]
    refine ENNReal.ofReal_le_ofReal ?_
    change |(∑ j : Fin (m + 2), (-1 : ℝ) ^ (j : ℕ) •
      btFormAvg ω₀ m 0 (Nat.add_zero m) (T ∘ j.succAbove) (e.symm u)) 0| ≤ _
    rw [ContinuousAlternatingMap.sum_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul]
    have h1 := (btFormAvg ω₀ m 0 (Nat.add_zero m) (T ∘ j.succAbove) (e.symm u)).le_opNorm 0
    simpa [Real.norm_eq_abs] using h1
  have hmul : ENNReal.ofReal (volume.real (AvgBall F₀ N)) * ENNReal.ofReal |btConstAvg ω₀ T| ≤
      ENNReal.ofReal (∑ j : Fin (m + 2), Cj j) *
        ∫⁻ w in e '' K_T, ENNReal.ofReal ‖ω₀ (e.symm w)‖ ∂volume := by
    calc ENNReal.ofReal (volume.real (AvgBall F₀ N)) * ENNReal.ofReal |btConstAvg ω₀ T|
        = ∫⁻ _u in AvgBall F₀ N, ENNReal.ofReal |btConstAvg ω₀ T| ∂volume := by
          rw [setLIntegral_const, hvol_eq, mul_comm]
      _ ≤ ∫⁻ u in AvgBall F₀ N, ∑ j : Fin (m + 2),
            ENNReal.ofReal ‖btFormAvg ω₀ m 0 (Nat.add_zero m) (T ∘ j.succAbove) (e.symm u)‖
            ∂volume := setLIntegral_mono' measurableSet_closedBall hpt
      _ = ∑ j : Fin (m + 2), ∫⁻ u in e '' K₀,
            ENNReal.ofReal ‖btFormAvg ω₀ m 0 (Nat.add_zero m) (T ∘ j.succAbove) (e.symm u)‖
            ∂volume := by
          rw [heK₀]
          exact lintegral_finset_sum_aemeas _ fun j _ ↦
            (((hcd_m (T ∘ j.succAbove)).continuousOn.comp e.symm.continuous.continuousOn
              fun u hu ↦ avgBall_subset_cone hu).norm.aemeasurable measurableSet_closedBall)
              |>.ennreal_ofReal
      _ ≤ ∑ j : Fin (m + 2), ENNReal.ofReal (Cj j) *
            ∫⁻ w in e '' K_T, ENNReal.ofReal ‖ω₀ (e.symm w)‖ ∂volume :=
          Finset.sum_le_sum fun j _ ↦ (hbdj j ω₀ hcd hcl hinv).trans
            (mul_le_mul_of_nonneg_left
              (lintegral_mono_set (Set.image_mono (Set.subset_iUnion Kj j))) zero_le)
      _ = ENNReal.ofReal (∑ j : Fin (m + 2), Cj j) *
            ∫⁻ w in e '' K_T, ENNReal.ofReal ‖ω₀ (e.symm w)‖ ∂volume := by
          rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ (hCj_pos j).le]
  have hinv_m : ENNReal.ofReal (volume.real (AvgBall F₀ N))⁻¹ *
        (ENNReal.ofReal (volume.real (AvgBall F₀ N)) * ENNReal.ofReal |btConstAvg ω₀ T|) ≤
      ENNReal.ofReal (volume.real (AvgBall F₀ N))⁻¹ *
        (ENNReal.ofReal (∑ j : Fin (m + 2), Cj j) *
          ∫⁻ w in e '' K_T, ENNReal.ofReal ‖ω₀ (e.symm w)‖ ∂volume) :=
    mul_le_mul_of_nonneg_left hmul zero_le
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hvol_pos.le), inv_mul_cancel₀ hvol_pos.ne',
    ENNReal.ofReal_one, one_mul, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hvol_pos.le)]
    at hinv_m
  exact hinv_m


end L2Continuity

/-! ### 2. Ground Realization over `ℚ` at Rank `12` -/

/-- Ground witness over `ℚ` at rank `12` exercising `frameVecNorm_nonneg` and
`btConstAvg_abs_le_lintegral` (`\label{prop:br-afb-ground}`). -/
theorem ground_avg_form_bound (T : Fin 3 → VoronoiFace ℚ 12) :
    ∃ (K : Set (ArchHermSpace ℚ 12)) (C : ℝ),
      IsCompact K ∧ K ⊆ (archPosConeOpens ℚ 12 : Set (ArchHermSpace ℚ 12)) ∧ 0 < C := by
  obtain ⟨K, C, hKc, hKs, hCp, _⟩ := btConstAvg_abs_le_lintegral (F₀ := ℚ) (N := 12) (by omega)
    (m := 1) T
  exact ⟨K, C, hKc, hKs, hCp⟩

end PaperLib.Algebra.KTheory.BorelRegulator.AvgFormBound

end
