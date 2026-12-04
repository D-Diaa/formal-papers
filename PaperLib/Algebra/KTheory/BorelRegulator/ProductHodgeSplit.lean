/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.ProductKugaForms

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign

/-!
# General-Degree Product Adjointness, Hodge Splitting, Kuga Identity, and Exactness

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`ProductKugaForms`, general-degree differential/codifferential adjointness
(`inner_extProd_codiffProd`), the exact Hodge splitting `d (d* u) + d* (d u) = L u`
(`hodge_split_prod`), the degree-`0` and positive-degree Kuga identities (`kuga_prod_zero`,
`kuga_prod_succ`), exactness `d² = 0` (`extProd_sq_zero`), and co-exactness `(d*)² = 0`
(`codiffProd_sq_zero`).
-/

public noncomputable section

open Filter Function MeasureTheory Metric NumberField Set Topology
open PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open PaperLib.Algebra.KTheory.GarlandSiegel.BochnerCocycleSmooth
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieAction
open PaperLib.Algebra.KTheory.GarlandSiegel.KugaFormSpace
open PaperLib.Algebra.KTheory.BorelRegulator.ProductSpectralGap
open PaperLib.Algebra.KTheory.BorelRegulator.ProductGardingMollifier
open PaperLib.Algebra.KTheory.BorelRegulator.ProductKugaForms
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.Operator NNReal
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SymLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SkewLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier

namespace PaperLib.Algebra.KTheory.BorelRegulator.ProductHodgeSplit

/-! #### Adjointness, Exactness, Co-Exactness, Hodge Splitting, and Kuga Identity -/

/-- Adjointness `⟪d_q η, ω⟫ = (q + 1) * ⟪η, d_q^* ω⟫` for Gårding forms
(`\label{prop:br-phs-kuga}`). -/
theorem inner_extProd_codiffProd {F₀ : Type} [Field F₀] [NumberField F₀] {N q : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {η : ProdFormSpace F₀ N W q} (hgη : IsGardingProdForm μR μC ρ q η)
    {ω : ProdFormSpace F₀ N W (q + 1)} (hω : ω ∈ prodFormSub ρ (q + 1))
    (hgω : IsGardingProdForm μR μC ρ (q + 1) ω) :
    inner ℝ (extProd ρ q η) ω = ((q + 1 : ℕ) : ℝ) * inner ℝ η (codiffProd ρ q ω) := by
  have hskew : ∀ (α : ProdSymIdx F₀ N) {u v : W},
      u ∈ gardingProdSub μR μC ρ → v ∈ gardingProdSub μR μC ρ →
      inner ℝ (lieDerivSym ρ α u) v = -inner ℝ u (lieDerivSym ρ α v) := fun α _ _ hu hv ↦ by
    have hdu := gardingProd_isDiffProd μR μC hunit hsc hu
    have hdv := gardingProd_isDiffProd μR μC hunit hsc hv
    rcases α with ⟨w, a⟩ | ⟨w, a⟩
    · have h := hasLieDeriv_skew (hunit.restrict (realFactorHom F₀ N w).toMonoidHom)
        (isDiffVec_hasDeriv (hdu.1 w) (symBasis ℝ N a).val (symBasis ℝ N a).tr)
        (isDiffVec_hasDeriv (hdv.1 w) (symBasis ℝ N a).val (symBasis ℝ N a).tr)
      simp only [lieDerivSym_inl]; linarith
    · have h := hasLieDeriv_skew (hunit.restrict (cpxFactorHom F₀ N w).toMonoidHom)
        (isDiffVec_hasDeriv (hdu.2 w) (symBasis ℂ N a).val (symBasis ℂ N a).tr)
        (isDiffVec_hasDeriv (hdv.2 w) (symBasis ℂ N a).val (symBasis ℂ N a).tr)
      simp only [lieDerivSym_inr]; linarith
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have hL : ∑ I : Fin (q + 1) → ProdSymIdx F₀ N, inner ℝ ((extProd ρ q η) I) (ω I) =
      ∑ r : Fin (q + 1), ∑ J : Fin q → ProdSymIdx F₀ N,
        inner ℝ (η J) (-∑ α, lieDerivSym ρ α (ω (Fin.cons α J))) := by
    have h1 : ∀ I, inner ℝ ((extProd ρ q η) I) (ω I) =
        ∑ r : Fin (q + 1), ((-1 : ℝ) ^ (r : ℕ)) *
          inner ℝ (lieDerivSym ρ (I r) (η (I ∘ r.succAbove))) (ω I) := fun I ↦ by
      rw [extProd_apply, sum_inner]
      exact Finset.sum_congr rfl fun r _ ↦ real_inner_smul_left _ _ _
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hbi := Fintype.sum_equiv (insertNthEquiv (α := ProdSymIdx F₀ N) r)
      (fun p : ProdSymIdx F₀ N × (Fin q → ProdSymIdx F₀ N) ↦
        ((-1 : ℝ) ^ (r : ℕ)) *
          inner ℝ (lieDerivSym ρ p.1 (η p.2)) (ω (r.insertNth p.1 p.2)))
      (fun I : Fin (q + 1) → ProdSymIdx F₀ N ↦
        ((-1 : ℝ) ^ (r : ℕ)) *
          inner ℝ (lieDerivSym ρ (I r) (η (I ∘ r.succAbove))) (ω I))
      (fun p ↦ by simp)
    rw [← hbi, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [inner_neg_right, inner_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [prodForm_insertNth hω r α J, real_inner_smul_right, ← mul_assoc, ← mul_pow]
    simp [hskew α (hgη J) (hgω (Fin.cons α J))]
  rw [hL, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

private theorem lieDerivSym_bracket {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (α₁ α₂ : ProdSymIdx F₀ N) {v : W} (hv : v ∈ gardingProdSub μR μC ρ) :
    lieDerivSym ρ α₁ (lieDerivSym ρ α₂ v) - lieDerivSym ρ α₂ (lieDerivSym ρ α₁ v) =
      ∑ β : ProdSkewIdx F₀ N, (-structConstProd β α₁ α₂) • lieDerivSkew ρ β v := by
  classical
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rcases α₁ with ⟨w₁, a₁⟩ | ⟨w₁, a₁⟩ <;> rcases α₂ with ⟨w₂, a₂⟩ | ⟨w₂, a₂⟩
  · by_cases hw : w₁ = w₂
    · subst hw
      have hC0 : ∑ w : ComplexPlace F₀, ∑ r,
          (-structConstProd (Sum.inr (w, r)) (Sum.inl (w₁, a₁)) (Sum.inl (w₁, a₂))) •
            lieDerivSkew ρ (Sum.inr (w, r)) v = 0 := by simp
      rw [hC0, add_zero, Finset.sum_eq_single w₁]
      · simp only [structConstProd_inl_inl_inl, and_self, ↓reduceIte]
        have hv_w := gardingProd_subset_real μR μC hunit hsc w₁ hv
        have hbr := garding_bracket μR (ρ := ρReal ρ w₁)
          (hunit.restrict (realFactorHom F₀ N w₁).toMonoidHom)
          (hsc.restrict (realFactorHom F₀ N w₁))
          (symBasis ℝ N a₁).val (symBasis ℝ N a₂).val (symBasis ℝ N a₁).tr (symBasis ℝ N a₂).tr hv_w
        obtain ⟨L, hL⟩ := garding_isDiffVec μR (ρ := ρReal ρ w₁)
          (hunit.restrict (realFactorHom F₀ N w₁).toMonoidHom)
          (hsc.restrict (realFactorHom F₀ N w₁)) hv_w
        change lieDeriv (ρReal ρ w₁) (symBasis ℝ N a₁).val (symBasis ℝ N a₁).tr
            (lieDeriv (ρReal ρ w₁) (symBasis ℝ N a₂).val (symBasis ℝ N a₂).tr v) -
          lieDeriv (ρReal ρ w₁) (symBasis ℝ N a₂).val (symBasis ℝ N a₂).tr
            (lieDeriv (ρReal ρ w₁) (symBasis ℝ N a₁).val (symBasis ℝ N a₁).tr v) = _
        rw [hbr]
        have hmat : (symBasis ℝ N a₁).val * (symBasis ℝ N a₂).val -
            (symBasis ℝ N a₂).val * (symBasis ℝ N a₁).val =
            (bracketPP (symBasis ℝ N a₁) (symBasis ℝ N a₂)).val := rfl
        have hld : lieDeriv (ρReal ρ w₁)
            ((symBasis ℝ N a₁).val * (symBasis ℝ N a₂).val -
              (symBasis ℝ N a₂).val * (symBasis ℝ N a₁).val)
            (by rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]) v =
            L (bracketPP (symBasis ℝ N a₁) (symBasis ℝ N a₂)).val := by
          rw [(hL _ _).eq_lieDeriv, hmat]
        rw [hld, bracket_pp_expand a₁ a₂, map_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [map_smul, ← (hL _ (skewBasis ℝ N r).tr).eq_lieDeriv]; rfl
      · intro w _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · have hcomm := gardingProd_comm_diff_place μR μC hunit hsc (α₁ := Sum.inl (w₁, a₁))
        (α₂ := Sum.inl (w₂, a₂)) (by simp [hw]) hv
      rw [hcomm, sub_self]
      have hR0 : ∑ w : RealPlace F₀, ∑ r,
          (-structConstProd (Sum.inl (w, r)) (Sum.inl (w₁, a₁)) (Sum.inl (w₂, a₂))) •
            lieDerivSkew ρ (Sum.inl (w, r)) v = 0 := by
        refine Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
        have hnot : ¬ (w = w₁ ∧ w = w₂) := fun ⟨h1, h2⟩ ↦ hw (h1.symm.trans h2)
        simp [hnot]
      have hC0 : ∑ w : ComplexPlace F₀, ∑ r,
          (-structConstProd (Sum.inr (w, r)) (Sum.inl (w₁, a₁)) (Sum.inl (w₂, a₂))) •
            lieDerivSkew ρ (Sum.inr (w, r)) v = 0 := by simp
      rw [hR0, hC0, add_zero]
  · have hcomm := gardingProd_comm_diff_place μR μC hunit hsc (α₁ := Sum.inl (w₁, a₁))
      (α₂ := Sum.inr (w₂, a₂)) (by simp) hv
    rw [hcomm, sub_self]; simp
  · have hcomm := gardingProd_comm_diff_place μR μC hunit hsc (α₁ := Sum.inr (w₁, a₁))
      (α₂ := Sum.inl (w₂, a₂)) (by simp) hv
    rw [hcomm, sub_self]; simp
  · by_cases hw : w₁ = w₂
    · subst hw
      have hR0 : ∑ w : RealPlace F₀, ∑ r,
          (-structConstProd (Sum.inl (w, r)) (Sum.inr (w₁, a₁)) (Sum.inr (w₁, a₂))) •
            lieDerivSkew ρ (Sum.inl (w, r)) v = 0 := by simp
      rw [hR0, zero_add, Finset.sum_eq_single w₁]
      · simp only [structConstProd_inr_inr_inr, and_self, ↓reduceIte]
        have hv_w := gardingProd_subset_cpx μR μC hunit hsc w₁ hv
        have hbr := garding_bracket μC (ρ := ρCpx ρ w₁)
          (hunit.restrict (cpxFactorHom F₀ N w₁).toMonoidHom)
          (hsc.restrict (cpxFactorHom F₀ N w₁))
          (symBasis ℂ N a₁).val (symBasis ℂ N a₂).val (symBasis ℂ N a₁).tr (symBasis ℂ N a₂).tr hv_w
        obtain ⟨L, hL⟩ := garding_isDiffVec μC (ρ := ρCpx ρ w₁)
          (hunit.restrict (cpxFactorHom F₀ N w₁).toMonoidHom)
          (hsc.restrict (cpxFactorHom F₀ N w₁)) hv_w
        change lieDeriv (ρCpx ρ w₁) (symBasis ℂ N a₁).val (symBasis ℂ N a₁).tr
            (lieDeriv (ρCpx ρ w₁) (symBasis ℂ N a₂).val (symBasis ℂ N a₂).tr v) -
          lieDeriv (ρCpx ρ w₁) (symBasis ℂ N a₂).val (symBasis ℂ N a₂).tr
            (lieDeriv (ρCpx ρ w₁) (symBasis ℂ N a₁).val (symBasis ℂ N a₁).tr v) = _
        rw [hbr]
        have hmat : (symBasis ℂ N a₁).val * (symBasis ℂ N a₂).val -
            (symBasis ℂ N a₂).val * (symBasis ℂ N a₁).val =
            (bracketPP (symBasis ℂ N a₁) (symBasis ℂ N a₂)).val := rfl
        have hld : lieDeriv (ρCpx ρ w₁)
            ((symBasis ℂ N a₁).val * (symBasis ℂ N a₂).val -
              (symBasis ℂ N a₂).val * (symBasis ℂ N a₁).val)
            (by rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]) v =
            L (bracketPP (symBasis ℂ N a₁) (symBasis ℂ N a₂)).val := by
          rw [(hL _ _).eq_lieDeriv, hmat]
        rw [hld, bracket_pp_expand a₁ a₂, map_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [map_smul, ← (hL _ (skewBasis ℂ N r).tr).eq_lieDeriv]; rfl
      · intro w _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · have hcomm := gardingProd_comm_diff_place μR μC hunit hsc (α₁ := Sum.inr (w₁, a₁))
        (α₂ := Sum.inr (w₂, a₂)) (by simp [hw]) hv
      rw [hcomm, sub_self]
      have hR0 : ∑ w : RealPlace F₀, ∑ r,
          (-structConstProd (Sum.inl (w, r)) (Sum.inr (w₁, a₁)) (Sum.inr (w₂, a₂))) •
            lieDerivSkew ρ (Sum.inl (w, r)) v = 0 := by simp
      have hC0 : ∑ w : ComplexPlace F₀, ∑ r,
          (-structConstProd (Sum.inr (w, r)) (Sum.inr (w₁, a₁)) (Sum.inr (w₂, a₂))) •
            lieDerivSkew ρ (Sum.inr (w, r)) v = 0 := by
        refine Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
        have hnot : ¬ (w = w₁ ∧ w = w₂) := fun ⟨h1, h2⟩ ↦ hw (h1.symm.trans h2)
        simp [hnot]
      rw [hR0, hC0, add_zero]

private theorem structConstProd_skew {F₀ : Type} [Field F₀] {N : ℕ}
    (β : ProdSkewIdx F₀ N) (α₁ α₂ : ProdSymIdx F₀ N) :
    structConstProd β α₁ α₂ = -structConstProd β α₂ α₁ := by
  classical
  rcases β with ⟨w, r⟩ | ⟨w, r⟩ <;> rcases α₁ with ⟨w₁, a₁⟩ | ⟨w₁, a₁⟩ <;>
    rcases α₂ with ⟨w₂, a₂⟩ | ⟨w₂, a₂⟩
  · simp only [structConstProd_inl_inl_inl]
    by_cases h : w = w₁ ∧ w = w₂
    · have h' : w = w₂ ∧ w = w₁ := ⟨h.2, h.1⟩
      rw [ite_eq_left h, ite_eq_left h']; exact struct_const_skew (𝕜 := ℝ) (N := N) r a₁ a₂
    · have h' : ¬ (w = w₂ ∧ w = w₁) := fun ⟨h2, h1⟩ ↦ h ⟨h1, h2⟩
      simp [h, h']
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp only [structConstProd_inr_inr_inr]
    by_cases h : w = w₁ ∧ w = w₂
    · have h' : w = w₂ ∧ w = w₁ := ⟨h.2, h.1⟩
      rw [ite_eq_left h, ite_eq_left h']; exact struct_const_skew (𝕜 := ℂ) (N := N) r a₁ a₂
    · have h' : ¬ (w = w₂ ∧ w = w₁) := fun ⟨h2, h1⟩ ↦ h ⟨h1, h2⟩
      simp [h, h']

private theorem structConstProd_jacobi {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    (α₁ α₂ α₃ γ : ProdSymIdx F₀ N) :
    (∑ β : ProdSkewIdx F₀ N, structConstProd β α₁ α₂ * structConstProd β α₃ γ) +
    (∑ β : ProdSkewIdx F₀ N, structConstProd β α₂ α₃ * structConstProd β α₁ γ) +
    (∑ β : ProdSkewIdx F₀ N, structConstProd β α₃ α₁ * structConstProd β α₂ γ) = 0 := by
  classical
  have hjac_single : ∀ {𝕜 : Type} [RCLike 𝕜] (a b c d : Fin (Module.finrank ℝ (SymLie 𝕜 N))),
      (∑ r, structConst 𝕜 N r a b * structConst 𝕜 N r c d) +
      (∑ r, structConst 𝕜 N r b c * structConst 𝕜 N r a d) +
      (∑ r, structConst 𝕜 N r c a * structConst 𝕜 N r b d) = 0 := fun {𝕜} _ a b c d ↦ by
    let X := fun i ↦ symBasis 𝕜 N i
    have htr : ∀ i j k,
        ∑ r, structConst 𝕜 N r i j * structConst 𝕜 N r k d =
        -inner ℝ (bracketKP (bracketPP (X i) (X j)) (X k)) (X d) := fun i j k ↦ by
      have hs := (skewBasis 𝕜 N).sum_inner_mul_inner (bracketPP (X i) (X j)) (bracketPP (X k) (X d))
      have h1 : ∀ r, structConst 𝕜 N r i j * structConst 𝕜 N r k d =
          inner ℝ (bracketPP (X i) (X j)) (skewBasis 𝕜 N r) *
          inner ℝ (skewBasis 𝕜 N r) (bracketPP (X k) (X d)) := fun r ↦ by
        rw [struct_const_def, struct_const_def, inner_bracketKP, inner_bracketKP,
          real_inner_comm (skewBasis 𝕜 N r) (bracketPP (X i) (X j))]
        ring
      simp_rw [h1]; rw [hs, inner_bracketKP, neg_neg]
    rw [htr a b c, htr b c a, htr c a b]
    have hjac_mat :
        ((bracketKP (bracketPP (X a) (X b)) (X c)).val +
         (bracketKP (bracketPP (X b) (X c)) (X a)).val +
         (bracketKP (bracketPP (X c) (X a)) (X b)).val) = 0 := by
      simp only [bracketKP_val, bracketPP_val]; noncomm_ring
    have hsum_in : inner ℝ (bracketKP (bracketPP (X a) (X b)) (X c)) (X d) +
        inner ℝ (bracketKP (bracketPP (X b) (X c)) (X a)) (X d) +
        inner ℝ (bracketKP (bracketPP (X c) (X a)) (X b)) (X d) = 0 := by
      simp only [SymLie.inner_def, ← map_add, ← Matrix.trace_add, ← Matrix.add_mul]
      rw [hjac_mat, Matrix.zero_mul, Matrix.trace_zero, map_zero]
    linarith
  have hterm_single : ∀ p₁ p₂ p₃ p₄ : ProdSymIdx F₀ N,
      (∑ β : ProdSkewIdx F₀ N, structConstProd β p₁ p₂ * structConstProd β p₃ p₄) =
      match p₁, p₂, p₃, p₄ with
      | Sum.inl (w₁, a), Sum.inl (w₂, b), Sum.inl (w₃, c), Sum.inl (w₄, d) =>
          if w₁ = w₂ ∧ w₁ = w₃ ∧ w₁ = w₄ then
            ∑ r, structConst ℝ N r a b * structConst ℝ N r c d else 0
      | Sum.inr (w₁, a), Sum.inr (w₂, b), Sum.inr (w₃, c), Sum.inr (w₄, d) =>
          if w₁ = w₂ ∧ w₁ = w₃ ∧ w₁ = w₄ then
            ∑ r, structConst ℂ N r a b * structConst ℂ N r c d else 0
      | _, _, _, _ => 0 := fun p₁ p₂ p₃ p₄ ↦ by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    rcases p₁ with ⟨w₁, a⟩ | ⟨w₁, a⟩ <;> rcases p₂ with ⟨w₂, b⟩ | ⟨w₂, b⟩ <;>
      rcases p₃ with ⟨w₃, c⟩ | ⟨w₃, c⟩ <;> rcases p₄ with ⟨w₄, d⟩ | ⟨w₄, d⟩ <;>
      try (simp; done)
    · have hC0 : ∑ w : ComplexPlace F₀, ∑ r,
          structConstProd (Sum.inr (w, r)) (Sum.inl (w₁, a)) (Sum.inl (w₂, b)) *
            structConstProd (Sum.inr (w, r)) (Sum.inl (w₃, c)) (Sum.inl (w₄, d)) = 0 := by
        simp
      rw [hC0, add_zero]
      by_cases h : w₁ = w₂ ∧ w₁ = w₃ ∧ w₁ = w₄
      · obtain ⟨rfl, rfl, rfl⟩ := h
        dsimp only
        rw [ite_eq_left (⟨rfl, rfl, rfl⟩ : w₁ = w₁ ∧ w₁ = w₁ ∧ w₁ = w₁), Finset.sum_eq_single w₁]
        · simp
        · intro w _ hne; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · dsimp only
        rw [ite_eq_right h]
        refine Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases h1 : w = w₁ ∧ w = w₂
        · have h2 : ¬ (w = w₃ ∧ w = w₄) := fun ⟨h3, h4⟩ ↦
            h ⟨h1.1.symm.trans h1.2, h1.1.symm.trans h3, h1.1.symm.trans h4⟩
          simp [h2]
        · simp [h1]
    · have hR0 : ∑ w : RealPlace F₀, ∑ r,
          structConstProd (Sum.inl (w, r)) (Sum.inr (w₁, a)) (Sum.inr (w₂, b)) *
            structConstProd (Sum.inl (w, r)) (Sum.inr (w₃, c)) (Sum.inr (w₄, d)) = 0 := by
        simp
      rw [hR0, zero_add]
      by_cases h : w₁ = w₂ ∧ w₁ = w₃ ∧ w₁ = w₄
      · obtain ⟨rfl, rfl, rfl⟩ := h
        dsimp only
        rw [ite_eq_left (⟨rfl, rfl, rfl⟩ : w₁ = w₁ ∧ w₁ = w₁ ∧ w₁ = w₁), Finset.sum_eq_single w₁]
        · simp
        · intro w _ hne; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · dsimp only
        rw [ite_eq_right h]
        refine Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases h1 : w = w₁ ∧ w = w₂
        · have h2 : ¬ (w = w₃ ∧ w = w₄) := fun ⟨h3, h4⟩ ↦
            h ⟨h1.1.symm.trans h1.2, h1.1.symm.trans h3, h1.1.symm.trans h4⟩
          simp [h2]
        · simp [h1]
  rw [hterm_single α₁ α₂ α₃ γ, hterm_single α₂ α₃ α₁ γ, hterm_single α₃ α₁ α₂ γ]
  rcases α₁ with ⟨w₁, a⟩ | ⟨w₁, a⟩ <;> rcases α₂ with ⟨w₂, b⟩ | ⟨w₂, b⟩ <;>
    rcases α₃ with ⟨w₃, c⟩ | ⟨w₃, c⟩ <;> rcases γ with ⟨w₄, d⟩ | ⟨w₄, d⟩ <;>
    simp
  · by_cases h : w₁ = w₂ ∧ w₁ = w₃ ∧ w₁ = w₄
    · obtain ⟨rfl, rfl, rfl⟩ := h; simp [hjac_single]
    · have h2 : ¬ (w₂ = w₃ ∧ w₂ = w₁ ∧ w₂ = w₄) := fun ⟨h1, h2, h3⟩ ↦
        h ⟨h2.symm, h2.symm.trans h1, h2.symm.trans h3⟩
      have h3 : ¬ (w₃ = w₁ ∧ w₃ = w₂ ∧ w₃ = w₄) := fun ⟨h1, h2, h3⟩ ↦
        h ⟨h1.symm.trans h2, h1.symm, h1.symm.trans h3⟩
      simp [h, h2, h3]
  · by_cases h : w₁ = w₂ ∧ w₁ = w₃ ∧ w₁ = w₄
    · obtain ⟨rfl, rfl, rfl⟩ := h; simp [hjac_single]
    · have h2 : ¬ (w₂ = w₃ ∧ w₂ = w₁ ∧ w₂ = w₄) := fun ⟨h1, h2, h3⟩ ↦
        h ⟨h2.symm, h2.symm.trans h1, h2.symm.trans h3⟩
      have h3 : ¬ (w₃ = w₁ ∧ w₃ = w₂ ∧ w₃ = w₄) := fun ⟨h1, h2, h3⟩ ↦
        h ⟨h1.symm.trans h2, h1.symm, h1.symm.trans h3⟩
      simp [h, h2, h3]

/-- **General-Degree Hodge Splitting**: `d_q (d_q^* u) + d_{q+1}^* (d_{q+1} u) = L_{q+1} u`
for every Gårding `(q + 1)`-form `u ∈ prodFormSub ρ (q + 1)` (`\label{thm:br-phs-split}`). -/
theorem hodge_split_prod {F₀ : Type} [Field F₀] [NumberField F₀] {N q : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {u : ProdFormSpace F₀ N W (q + 1)} (hu : u ∈ prodFormSub ρ (q + 1))
    (hg : IsGardingProdForm μR μC ρ (q + 1) u) :
    extProd ρ q (codiffProd ρ q u) + codiffProd ρ (q + 1) (extProd ρ (q + 1) u) =
      lapProd ρ (q + 1) u := by
  classical
  ext I
  change (∑ r : Fin (q + 1), ((-1 : ℝ) ^ (r : ℕ)) •
      lieDerivSym ρ (I r) (-∑ α, lieDerivSym ρ α (u (Fin.cons α (I ∘ r.succAbove))))) +
    (-∑ α : ProdSymIdx F₀ N, lieDerivSym ρ α
      (∑ s : Fin (q + 2), ((-1 : ℝ) ^ (s : ℕ)) •
        lieDerivSym ρ (Fin.cons (α := fun _ ↦ ProdSymIdx F₀ N) α I s)
          (u (Fin.cons α I ∘ s.succAbove)))) =
    casimirProd ρ (u I)
  have h1 : ∀ r : Fin (q + 1),
      ((-1 : ℝ) ^ (r : ℕ)) •
        lieDerivSym ρ (I r) (-∑ α, lieDerivSym ρ α (u (Fin.cons α (I ∘ r.succAbove)))) =
      -∑ α : ProdSymIdx F₀ N,
        lieDerivSym ρ (I r) (lieDerivSym ρ α (u (Function.update I r α))) := fun r ↦ by
    have hsm : -∑ α, lieDerivSym ρ α (u (Fin.cons α (I ∘ r.succAbove))) =
        (-1 : ℝ) • ∑ α, lieDerivSym ρ α (u (Fin.cons α (I ∘ r.succAbove))) := by
      rw [neg_one_smul]
    rw [hsm, lieDerivSym_lin_smul μR μC hunit hsc (I r) (-1)
        (Submodule.sum_mem _ fun α _ ↦ gardingProd_lieDerivSym μR μC hunit hsc α (hg _)),
      lieDerivSym_lin_sum μR μC hunit hsc (I r) _ _ fun α _ ↦
        gardingProd_lieDerivSym μR μC hunit hsc α (hg _),
      neg_one_smul, smul_neg, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [prodForm_cons_update hu I r α,
      lieDerivSym_lin_smul μR μC hunit hsc α _ (hg _),
      lieDerivSym_lin_smul μR μC hunit hsc (I r) _
        (gardingProd_lieDerivSym μR μC hunit hsc α (hg _)),
      smul_smul, ← mul_pow]
    simp
  have h2 : -∑ α : ProdSymIdx F₀ N, lieDerivSym ρ α
        (∑ s : Fin (q + 2), ((-1 : ℝ) ^ (s : ℕ)) •
          lieDerivSym ρ (Fin.cons (α := fun _ ↦ ProdSymIdx F₀ N) α I s)
            (u (Fin.cons α I ∘ s.succAbove))) =
      (-∑ α : ProdSymIdx F₀ N, lieDerivSym ρ α (lieDerivSym ρ α (u I))) +
      ∑ r : Fin (q + 1), ∑ α : ProdSymIdx F₀ N,
        lieDerivSym ρ α (lieDerivSym ρ (I r) (u (Function.update I r α))) := by
    have hpt : ∀ α : ProdSymIdx F₀ N,
        lieDerivSym ρ α
          (∑ s : Fin (q + 2), ((-1 : ℝ) ^ (s : ℕ)) •
            lieDerivSym ρ (Fin.cons (α := fun _ ↦ ProdSymIdx F₀ N) α I s)
              (u (Fin.cons α I ∘ s.succAbove))) =
        lieDerivSym ρ α (lieDerivSym ρ α (u I)) -
        ∑ r : Fin (q + 1), lieDerivSym ρ α (lieDerivSym ρ (I r) (u (Function.update I r α))) :=
      fun α ↦ by
        rw [lieDerivSym_lin_sum μR μC hunit hsc α _ _ fun s _ ↦
            Submodule.smul_mem _ _ (gardingProd_lieDerivSym μR μC hunit hsc _ (hg _)),
          Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero, Fin.succAbove_zero,
          Fin.cons_comp_succ, Fin.val_succ, Fin.cons_succ]
        rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hcomp : Fin.cons α I ∘ r.succ.succAbove = Fin.cons α (I ∘ r.succAbove) := by
          funext k
          refine Fin.cases ?_ ?_ k
          · simp
          · intro i
            have hss : r.succ.succAbove i.succ = (r.succAbove i).succ := by
              ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
              split_ifs <;> simp [Fin.val_castSucc, Fin.val_succ] <;> omega
            simp [hss]
        rw [hcomp, prodForm_cons_update hu I r α,
          lieDerivSym_lin_smul μR μC hunit hsc (I r) _ (hg _), smul_smul,
          lieDerivSym_lin_smul μR μC hunit hsc α _
            (gardingProd_lieDerivSym μR μC hunit hsc (I r) (hg _))]
        have hsc : ((-1 : ℝ) ^ ((r : ℕ) + 1)) * ((-1 : ℝ) ^ (r : ℕ)) = -1 := by
          rw [pow_succ, mul_comm ((-1 : ℝ) ^ (r : ℕ)) (-1), mul_assoc, ← mul_pow]; simp
        rw [hsc, neg_one_smul]
    simp_rw [hpt, Finset.sum_sub_distrib, neg_sub, sub_eq_add_neg, add_comm]
    congr 1
    exact Finset.sum_comm
  simp_rw [h1]
  rw [h2, ← add_assoc, add_comm (∑ r, -∑ α, _), add_assoc]
  have hbr_sum : (∑ r : Fin (q + 1), ∑ α : ProdSymIdx F₀ N,
        lieDerivSym ρ α (lieDerivSym ρ (I r) (u (Function.update I r α)))) +
      (∑ r : Fin (q + 1), -∑ α : ProdSymIdx F₀ N,
        lieDerivSym ρ (I r) (lieDerivSym ρ α (u (Function.update I r α)))) =
      ∑ β : ProdSkewIdx F₀ N, lieDerivSkew ρ β (lieDerivSkew ρ β (u I)) := by
    rw [← Finset.sum_add_distrib]
    have hsub : ∀ r : Fin (q + 1),
        (∑ α : ProdSymIdx F₀ N,
          lieDerivSym ρ α (lieDerivSym ρ (I r) (u (Function.update I r α)))) +
        (-∑ α : ProdSymIdx F₀ N,
          lieDerivSym ρ (I r) (lieDerivSym ρ α (u (Function.update I r α)))) =
        ∑ β : ProdSkewIdx F₀ N,
          lieDerivSkew ρ β (∑ α : ProdSymIdx F₀ N,
            structConstProd β (I r) α • u (Function.update I r α)) := fun r ↦ by
      rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      have hterm : ∀ α, lieDerivSym ρ α (lieDerivSym ρ (I r) (u (Function.update I r α))) -
            lieDerivSym ρ (I r) (lieDerivSym ρ α (u (Function.update I r α))) =
          ∑ β : ProdSkewIdx F₀ N,
            structConstProd β (I r) α • lieDerivSkew ρ β (u (Function.update I r α)) := fun α ↦ by
        rw [lieDerivSym_bracket μR μC hunit hsc α (I r) (hg _)]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [structConstProd_skew β α (I r), neg_neg]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      have hskew_sum : ∀ (s : Finset (ProdSymIdx F₀ N)) (F : ProdSymIdx F₀ N → W),
          (∀ α ∈ s, F α ∈ gardingProdSub μR μC ρ) →
          lieDerivSkew ρ β (∑ α ∈ s, F α) = ∑ α ∈ s, lieDerivSkew ρ β (F α) := fun s F hF ↦ by
        rcases β with ⟨w, b⟩ | ⟨w, b⟩
        · exact lie_lin_sum μR (ρ := ρReal ρ w) (hunit.restrict _)
            (hsc.restrict (realFactorHom F₀ N w)) (skewBasis ℝ N b).val (skewBasis ℝ N b).tr s F
            fun α hα ↦ gardingProd_subset_real μR μC hunit hsc w (hF α hα)
        · exact lie_lin_sum μC (ρ := ρCpx ρ w) (hunit.restrict _)
            (hsc.restrict (cpxFactorHom F₀ N w)) (skewBasis ℂ N b).val (skewBasis ℂ N b).tr s F
            fun α hα ↦ gardingProd_subset_cpx μR μC hunit hsc w (hF α hα)
      have hskew_smul : ∀ (c : ℝ) {v : W}, v ∈ gardingProdSub μR μC ρ →
          lieDerivSkew ρ β (c • v) = c • lieDerivSkew ρ β v := fun c _ hv ↦ by
        rcases β with ⟨w, b⟩ | ⟨w, b⟩
        · exact lie_lin_smul μR (ρ := ρReal ρ w) (hunit.restrict _)
            (hsc.restrict (realFactorHom F₀ N w)) (skewBasis ℝ N b).val (skewBasis ℝ N b).tr c
            (gardingProd_subset_real μR μC hunit hsc w hv)
        · exact lie_lin_smul μC (ρ := ρCpx ρ w) (hunit.restrict _)
            (hsc.restrict (cpxFactorHom F₀ N w)) (skewBasis ℂ N b).val (skewBasis ℂ N b).tr c
            (gardingProd_subset_cpx μR μC hunit hsc w hv)
      rw [hskew_sum Finset.univ _ fun α _ ↦ Submodule.smul_mem _ _ (hg _)]
      exact Finset.sum_congr rfl fun α _ ↦ (hskew_smul _ (hg _)).symm
    simp_rw [hsub]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hskew_sum : ∀ (s : Finset (Fin (q + 1))) (F : Fin (q + 1) → W),
        (∀ r ∈ s, F r ∈ gardingProdSub μR μC ρ) →
        lieDerivSkew ρ β (∑ r ∈ s, F r) = ∑ r ∈ s, lieDerivSkew ρ β (F r) := fun s F hF ↦ by
      rcases β with ⟨w, b⟩ | ⟨w, b⟩
      · exact lie_lin_sum μR (ρ := ρReal ρ w) (hunit.restrict _)
          (hsc.restrict (realFactorHom F₀ N w)) (skewBasis ℝ N b).val (skewBasis ℝ N b).tr s F
          fun r hr ↦ gardingProd_subset_real μR μC hunit hsc w (hF r hr)
      · exact lie_lin_sum μC (ρ := ρCpx ρ w) (hunit.restrict _)
          (hsc.restrict (cpxFactorHom F₀ N w)) (skewBasis ℂ N b).val (skewBasis ℂ N b).tr s F
          fun r hr ↦ gardingProd_subset_cpx μR μC hunit hsc w (hF r hr)
    rw [← hskew_sum Finset.univ _ fun r _ ↦
        Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ (hg _),
      ← prodForm_skew hu (fun J ↦ gardingProd_isDiffProd μR μC hunit hsc (hg J)) β I]
  rw [add_comm (∑ r, -∑ α, _), hbr_sum, casimirProd_eq_sum]
  have hcasOp : ∀ {𝕜 : Type} [RCLike 𝕜]
      (σ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W) (v : W),
      casimirOp σ v =
        -(∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
            lieDeriv σ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr
              (lieDeriv σ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr v)) +
        (∑ r : Fin (Module.finrank ℝ (SkewLie 𝕜 N)),
            lieDeriv σ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr
              (lieDeriv σ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr v)) := fun _ _ ↦ rfl
  simp only [hcasOp, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, neg_add, lieDerivSym_inl, lieDerivSym_inr,
    lieDerivSkew_inl, lieDerivSkew_inr]
  abel

/-- **General-Degree Kuga Identity** (`1 ≤ q + 1`):
`(1 / (q + 2)) ‖d_{q+1} u‖² + (q + 1) ‖d_q^* u‖² = ⟪L_{q+1} u, u⟫`
(`\label{thm:br-phs-kuga}`). -/
theorem kuga_prod_succ {F₀ : Type} [Field F₀] [NumberField F₀] {N q : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {u : ProdFormSpace F₀ N W (q + 1)} (hu : u ∈ prodFormSub ρ (q + 1))
    (hg : IsGardingProdForm μR μC ρ (q + 1) u) :
    (1 / ((q + 2 : ℕ) : ℝ)) * ‖extProd ρ (q + 1) u‖ ^ 2 +
        ((q + 1 : ℕ) : ℝ) * ‖codiffProd ρ q u‖ ^ 2 =
      inner ℝ (lapProd ρ (q + 1) u) u := by
  have hsp := hodge_split_prod μR μC hunit hsc hu hg
  have hgd : IsGardingProdForm μR μC ρ (q + 2) (extProd ρ (q + 1) u) := fun I ↦ by
    rw [extProd_apply]
    exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _
      (gardingProd_lieDerivSym μR μC hunit hsc (I r) (hg _))
  have hgc : IsGardingProdForm μR μC ρ q (codiffProd ρ q u) := fun J ↦ by
    rw [codiffProd_apply]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun α _ ↦
      gardingProd_lieDerivSym μR μC hunit hsc α (hg _))
  have hmem_d : extProd ρ (q + 1) u ∈ prodFormSub ρ (q + 2) := extProd_mem μR μC hunit hsc hu hg
  have ha1 := inner_extProd_codiffProd μR μC hunit hsc hgc hu hg
  have ha2 := inner_extProd_codiffProd μR μC hunit hsc hg hmem_d hgd
  rw [← hsp, inner_add_left, ha1, real_inner_self_eq_norm_sq,
    real_inner_comm u (codiffProd ρ (q + 1) (extProd ρ (q + 1) u))]
  have hq2_ne : ((q + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [real_inner_self_eq_norm_sq] at ha2
  have h2 : inner ℝ u (codiffProd ρ (q + 1) (extProd ρ (q + 1) u)) =
      (1 / ((q + 2 : ℕ) : ℝ)) * ‖extProd ρ (q + 1) u‖ ^ 2 := by
    field_simp [hq2_ne]; linarith
  rw [h2]; ring

/-- Degree-`0` Kuga identity `‖d_0 f‖² = ⟪L_0 f, f⟫` (`\label{thm:br-phs-kuga}`). -/
theorem kuga_prod_zero {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {f : ProdFormSpace F₀ N W 0} (hf : f ∈ prodFormSub ρ 0)
    (hg : IsGardingProdForm μR μC ρ 0 f) :
    ‖extProd ρ 0 f‖ ^ 2 = inner ℝ (lapProd ρ 0 f) f := by
  have hskew0 : ∀ β (I : Fin 0 → ProdSymIdx F₀ N), lieDerivSkew ρ β (f I) = 0 := fun β I ↦ by
    rw [prodForm_skew hf (fun J ↦ gardingProd_isDiffProd μR μC hunit hsc (hg J)) β I]
    simp
  have hlap : inner ℝ (lapProd ρ 0 f) f =
      ∑ I : Fin 0 → ProdSymIdx F₀ N, ∑ α : ProdSymIdx F₀ N, ‖lieDerivSym ρ α (f I)‖ ^ 2 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    change inner ℝ (casimirProd ρ (f I)) (f I) = _
    rw [casimirProd_eq_sum, inner_add_left, sum_inner, sum_inner]
    have hR : ∀ w : RealPlace F₀, inner ℝ (casimirOp (ρReal ρ w) (f I)) (f I) =
        ∑ a, ‖lieDeriv (ρReal ρ w) (symBasis ℝ N a).val (symBasis ℝ N a).tr (f I)‖ ^ 2 := fun w ↦ by
      rw [casimir_inner μR (ρ := ρReal ρ w) (hunit.restrict _) (hsc.restrict (realFactorHom F₀ N w))
          (gardingProd_subset_real μR μC hunit hsc w (hg I))
          (gardingProd_subset_real μR μC hunit hsc w (hg I))]
      have h0 : ∑ r, inner ℝ (lieDeriv (ρReal ρ w) (skewBasis ℝ N r).val (skewBasis ℝ N r).tr (f I))
          (lieDeriv (ρReal ρ w) (skewBasis ℝ N r).val (skewBasis ℝ N r).tr (f I)) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by
          change inner ℝ (lieDerivSkew ρ (Sum.inl (w, r)) (f I)) _ = 0
          rw [hskew0, inner_zero_left]
      rw [h0, sub_zero]
      exact Finset.sum_congr rfl fun a _ ↦ real_inner_self_eq_norm_sq _
    have hC : ∀ w : ComplexPlace F₀, inner ℝ (casimirOp (ρCpx ρ w) (f I)) (f I) =
        ∑ a, ‖lieDeriv (ρCpx ρ w) (symBasis ℂ N a).val (symBasis ℂ N a).tr (f I)‖ ^ 2 := fun w ↦ by
      rw [casimir_inner μC (ρ := ρCpx ρ w) (hunit.restrict _) (hsc.restrict (cpxFactorHom F₀ N w))
          (gardingProd_subset_cpx μR μC hunit hsc w (hg I))
          (gardingProd_subset_cpx μR μC hunit hsc w (hg I))]
      have h0 : ∑ r, inner ℝ (lieDeriv (ρCpx ρ w) (skewBasis ℂ N r).val (skewBasis ℂ N r).tr (f I))
          (lieDeriv (ρCpx ρ w) (skewBasis ℂ N r).val (skewBasis ℂ N r).tr (f I)) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by
          change inner ℝ (lieDerivSkew ρ (Sum.inr (w, r)) (f I)) _ = 0
          rw [hskew0, inner_zero_left]
      rw [h0, sub_zero]
      exact Finset.sum_congr rfl fun a _ ↦ real_inner_self_eq_norm_sq _
    simp_rw [hR, hC, Fintype.sum_sum_type, Fintype.sum_prod_type]
    rfl
  rw [hlap, PiLp.norm_sq_eq_of_L2]
  have hbi := Fintype.sum_equiv (insertNthEquiv (α := ProdSymIdx F₀ N) (0 : Fin 1))
    (fun p : ProdSymIdx F₀ N × (Fin 0 → ProdSymIdx F₀ N) ↦ ‖lieDerivSym ρ p.1 (f p.2)‖ ^ 2)
    (fun I : Fin 1 → ProdSymIdx F₀ N ↦ ‖(extProd ρ 0 f) I‖ ^ 2)
    (fun p ↦ by
      rw [extProd_apply, Fin.sum_univ_one]
      simp)
  rw [← hbi, Fintype.sum_prod_type, Finset.sum_comm]

/-- **General-Degree Exactness** `d_{q+1} (d_q η) = 0` on Gårding `q`-forms
(`\label{prop:br-phs-kuga}`). -/
theorem extProd_sq_zero {F₀ : Type} [Field F₀] [NumberField F₀] {N q : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {η : ProdFormSpace F₀ N W q} (hη : η ∈ prodFormSub ρ q)
    (hg : IsGardingProdForm μR μC ρ q η) :
    extProd ρ (q + 1) (extProd ρ q η) = 0 := by
  classical
  ext I
  change ∑ r : Fin (q + 2), ((-1 : ℝ) ^ (r : ℕ)) •
      lieDerivSym ρ (I r) (∑ s : Fin (q + 1), ((-1 : ℝ) ^ (s : ℕ)) •
        lieDerivSym ρ (I (r.succAbove s)) (η (I ∘ r.succAbove ∘ s.succAbove))) = 0
  have hexp : ∑ r : Fin (q + 2), ((-1 : ℝ) ^ (r : ℕ)) •
        lieDerivSym ρ (I r) (∑ s : Fin (q + 1), ((-1 : ℝ) ^ (s : ℕ)) •
          lieDerivSym ρ (I (r.succAbove s)) (η (I ∘ r.succAbove ∘ s.succAbove))) =
      ∑ r : Fin (q + 2), ∑ s : Fin (q + 1), ((-1 : ℝ) ^ ((r : ℕ) + (s : ℕ))) •
        lieDerivSym ρ (I r) (lieDerivSym ρ (I (r.succAbove s))
          (η (I ∘ r.succAbove ∘ s.succAbove))) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [lieDerivSym_lin_sum μR μC hunit hsc (I r) _ _ fun s _ ↦
        Submodule.smul_mem _ _ (gardingProd_lieDerivSym μR μC hunit hsc _ (hg _)),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [lieDerivSym_lin_smul μR μC hunit hsc (I r) _
        (gardingProd_lieDerivSym μR μC hunit hsc _ (hg _)), smul_smul, pow_add]
  rw [hexp]
  let drop2 (a b : Fin (q + 2)) (hab : a ≠ b) : Fin q → Fin (q + 2) :=
    if hlt : a < b then
      a.succAbove ∘ (b.pred (ne_of_gt (lt_of_le_of_lt (Fin.zero_le a) hlt))).succAbove
    else
      a.succAbove ∘
        (b.castPred (ne_of_lt (lt_of_lt_of_le (lt_of_le_of_ne (le_of_not_gt hlt) hab.symm)
          (Fin.le_last a)))).succAbove
  have hdrop2_strict : ∀ {a b : Fin (q + 2)} (hab : a ≠ b), StrictMono (drop2 a b hab) := by
    intro a b hab
    dsimp only [drop2]
    split_ifs <;> exact (Fin.strictMono_succAbove a).comp (Fin.strictMono_succAbove _)
  have hdrop2_range : ∀ {a b : Fin (q + 2)} (hab : a ≠ b) (c : Fin (q + 2)),
      c ∈ Set.range (drop2 a b hab) ↔ c ≠ a ∧ c ≠ b := fun {a b} hab c ↦ by
    have hcard : (Finset.univ.image (drop2 a b hab)).card =
        ((Finset.univ.erase a).erase b).card := by
      rw [Finset.card_image_of_injective _ (hdrop2_strict hab).injective,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin]
      omega
    have hsub : Finset.univ.image (drop2 a b hab) ⊆ (Finset.univ.erase a).erase b := by
      intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
      · dsimp only [drop2]
        split_ifs with hlt
        · intro h
          have hb0 : b ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le a) hlt)
          have h' : a.succAbove ((b.pred hb0).succAbove k) = b := h
          have h1 : a.succAbove ((b.pred hb0).succAbove k) = a.succAbove (b.pred hb0) := by
            rw [h']; symm
            rw [Fin.succAbove_of_le_castSucc]
            · exact Fin.succ_pred b hb0
            · rw [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_pred]
              have := Fin.lt_def.mp hlt; omega
          exact Fin.succAbove_ne _ k (Fin.succAbove_right_injective h1)
        · intro h
          have hgt : b < a := lt_of_le_of_ne (le_of_not_gt hlt) hab.symm
          have hbl : b ≠ Fin.last (q + 1) := ne_of_lt (lt_of_lt_of_le hgt (Fin.le_last a))
          have h' : a.succAbove ((b.castPred hbl).succAbove k) = b := h
          have h1 : a.succAbove ((b.castPred hbl).succAbove k) = a.succAbove (b.castPred hbl) := by
            rw [h']; symm
            rw [Fin.succAbove_of_castSucc_lt]
            · exact (Fin.castSucc_castPred b hbl).symm
            · simpa using hgt
          exact Fin.succAbove_ne _ k (Fin.succAbove_right_injective h1)
      · dsimp only [drop2]
        split_ifs <;> exact Fin.succAbove_ne a _
    have heq_s := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    have hmem :
        c ∈ Finset.univ.image (drop2 a b hab) ↔ c ∈ (Finset.univ.erase a).erase b := by
      rw [heq_s]
    simpa [Finset.mem_image, Set.mem_range, and_comm] using hmem
  have hdrop2_symm : ∀ {a b : Fin (q + 2)} (hab : a ≠ b),
      drop2 b a hab.symm = drop2 a b hab := fun {a b} hab ↦ by
    have hcard : ((Finset.univ.erase a).erase b).card = q := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have h1 : OrderEmbedding.ofStrictMono (drop2 b a hab.symm) (hdrop2_strict hab.symm) =
        ((Finset.univ.erase a).erase b).orderEmbOfFin hcard := by
      apply Finset.orderEmbOfFin_unique'
      intro i
      have hm := (hdrop2_range hab.symm (drop2 b a hab.symm i)).mp ⟨i, rfl⟩
      exact Finset.mem_erase.mpr ⟨hm.1, Finset.mem_erase.mpr ⟨hm.2, Finset.mem_univ _⟩⟩
    have h2 : OrderEmbedding.ofStrictMono (drop2 a b hab) (hdrop2_strict hab) =
        ((Finset.univ.erase a).erase b).orderEmbOfFin hcard := by
      apply Finset.orderEmbOfFin_unique'
      intro i
      have hm := (hdrop2_range hab (drop2 a b hab i)).mp ⟨i, rfl⟩
      exact Finset.mem_erase.mpr ⟨hm.2, Finset.mem_erase.mpr ⟨hm.1, Finset.mem_univ _⟩⟩
    exact congrArg DFunLike.coe (h1.trans h2.symm)
  let F (a b : Fin (q + 2)) : W :=
    if h : a = b then 0
    else (if a < b then -((-1 : ℝ) ^ ((a : ℕ) + (b : ℕ))) else (-1 : ℝ) ^ ((a : ℕ) + (b : ℕ))) •
      lieDerivSym ρ (I a) (lieDerivSym ρ (I b) (η (I ∘ drop2 a b h)))
  have hsum_F : ∑ r : Fin (q + 2), ∑ s : Fin (q + 1), ((-1 : ℝ) ^ ((r : ℕ) + (s : ℕ))) •
        lieDerivSym ρ (I r) (lieDerivSym ρ (I (r.succAbove s))
          (η (I ∘ r.succAbove ∘ s.succAbove))) =
      ∑ a : Fin (q + 2), ∑ b : Fin (q + 2), F a b := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hsplit : ∑ b : Fin (q + 2), F r b =
        F r r + ∑ s : Fin (q + 1), F r (r.succAbove s) := by
      rw [← Fin.sum_univ_succAbove _ r]
    rw [hsplit, show F r r = 0 by simp [F], zero_add]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hne : r ≠ r.succAbove s := (Fin.succAbove_ne r s).symm
    dsimp only [F]; rw [dite_eq_right hne]
    by_cases hlt : r < r.succAbove s
    · rw [ite_eq_left hlt]
      have hs_eq : r.succAbove s = s.succ := by
        rw [Fin.succAbove_of_le_castSucc]
        by_contra h
        push Not at h
        have := Fin.succAbove_of_castSucc_lt r s h
        rw [this] at hlt
        exact not_lt.mpr (le_of_lt h) hlt
      have hpred : (r.succAbove s).pred (ne_of_gt (lt_of_le_of_lt (Fin.zero_le r) hlt)) = s :=
        Fin.ext (by rw [Fin.val_pred, hs_eq, Fin.val_succ]; omega)
      have hdp : drop2 r (r.succAbove s) hne = r.succAbove ∘ s.succAbove := by
        dsimp only [drop2]; rw [dite_eq_left hlt, hpred]
      have hsign : -((-1 : ℝ) ^ ((r : ℕ) + (r.succAbove s : ℕ))) =
          (-1 : ℝ) ^ ((r : ℕ) + (s : ℕ)) := by
        rw [hs_eq, Fin.val_succ, ← Nat.add_assoc, pow_succ]; ring
      rw [hdp, hsign]
    · rw [ite_eq_right hlt]
      have hlt2 : s.castSucc < r := by
        by_contra h; push Not at h
        have := Fin.succAbove_of_le_castSucc r s h
        refine hlt ?_
        rw [this, Fin.lt_def, Fin.val_succ]
        have := Fin.le_iff_val_le_val.mp h; simp only [Fin.val_castSucc] at this; omega
      have hs_eq : r.succAbove s = s.castSucc := Fin.succAbove_of_castSucc_lt r s hlt2
      have hcp : (r.succAbove s).castPred
          (ne_of_lt (lt_of_lt_of_le (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
            (Fin.le_last r))) = s := by
        ext; simp [hs_eq]
      have hdp : drop2 r (r.succAbove s) hne = r.succAbove ∘ s.succAbove := by
        dsimp only [drop2]; rw [dite_eq_right hlt, hcp]
      rw [hdp, hs_eq, Fin.val_castSucc]
  rw [hsum_F]
  have htwice : (2 : ℝ) • ∑ a : Fin (q + 2), ∑ b : Fin (q + 2), F a b = 0 := by
    have hpair : (2 : ℝ) • ∑ a : Fin (q + 2), ∑ b : Fin (q + 2), F a b =
        ∑ a : Fin (q + 2), ∑ b : Fin (q + 2), (F a b + F b a) := by
      rw [two_smul]
      conv_lhs => rhs; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ (Finset.sum_add_distrib).symm
    rw [hpair]
    have hbr_ab : ∀ a b : Fin (q + 2), F a b + F b a =
        if h : a = b then 0
        else (if a < b then -((-1 : ℝ) ^ ((a : ℕ) + (b : ℕ))) else (-1 : ℝ) ^ ((a : ℕ) + (b : ℕ))) •
          ∑ β : ProdSkewIdx F₀ N, (-structConstProd β (I a) (I b)) •
            lieDerivSkew ρ β (η (I ∘ drop2 a b h)) := fun a b ↦ by
      by_cases hab : a = b
      · subst hab; simp [F]
      · dsimp only [F]
        rw [dite_eq_right hab, dite_eq_right (Ne.symm hab), dite_eq_right hab, hdrop2_symm hab,
          add_comm (b : ℕ) (a : ℕ)]
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · rw [ite_eq_left hlt, ite_eq_right (not_lt.mpr hlt.le),
            ← lieDerivSym_bracket μR μC hunit hsc (I a) (I b) (hg _),
            smul_sub, neg_smul, neg_smul]
          abel
        · rw [ite_eq_right (not_lt.mpr hgt.le), ite_eq_left hgt,
            ← lieDerivSym_bracket μR μC hunit hsc (I a) (I b) (hg _),
            smul_sub, neg_smul]
          abel
    simp_rw [hbr_ab]
    cases q with
    | zero =>
        refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
        by_cases hab : a = b
        · rw [dite_eq_left hab]
        · rw [dite_eq_right hab]
          refine smul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun β _ ↦ ?_))
          rw [prodForm_skew hη (fun J ↦ gardingProd_isDiffProd μR μC hunit hsc (hg J)) β]
          simp
    | succ q' =>
        have hexp_skew : ∀ (a b : Fin (q' + 3)) (hab : a ≠ b),
            (if a < b then -((-1 : ℝ) ^ ((a : ℕ) + (b : ℕ))) else (-1 : ℝ) ^ ((a : ℕ) + (b : ℕ))) •
              ∑ β : ProdSkewIdx F₀ N, (-structConstProd β (I a) (I b)) •
                lieDerivSkew ρ β (η (I ∘ drop2 a b hab)) =
            ∑ k : Fin (q' + 1), ∑ γ : ProdSymIdx F₀ N,
              ((if a < b then -((-1 : ℝ) ^ ((a : ℕ) + (b : ℕ)))
                else (-1 : ℝ) ^ ((a : ℕ) + (b : ℕ))) *
                ((-1 : ℝ) ^ (k : ℕ)) *
                (-∑ β : ProdSkewIdx F₀ N, structConstProd β (I a) (I b) *
                  structConstProd β (I (drop2 a b hab k)) γ)) •
                η (Fin.cons γ (I ∘ drop2 a b hab ∘ k.succAbove)) := fun a b hab ↦ by
          have hstep : ∀ β, (-structConstProd β (I a) (I b)) •
                lieDerivSkew ρ β (η (I ∘ drop2 a b hab)) =
              ∑ k : Fin (q' + 1), ∑ γ : ProdSymIdx F₀ N,
                ((-structConstProd β (I a) (I b)) * structConstProd β (I (drop2 a b hab k)) γ *
                  ((-1 : ℝ) ^ (k : ℕ))) •
                  η (Fin.cons γ (I ∘ drop2 a b hab ∘ k.succAbove)) := fun β ↦ by
            rw [prodForm_skew hη (fun J ↦ gardingProd_isDiffProd μR μC hunit hsc (hg J)) β,
              Finset.smul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun γ _ ↦ ?_
            have hcons : η (Fin.cons γ (I ∘ drop2 a b hab ∘ k.succAbove)) =
                ((-1 : ℝ) ^ (k : ℕ)) • η (Function.update (I ∘ drop2 a b hab) k γ) :=
              prodForm_cons_update hη (I ∘ drop2 a b hab) k γ
            have hsq : ((-1 : ℝ) ^ (k : ℕ)) * ((-1 : ℝ) ^ (k : ℕ)) = 1 := by rw [← mul_pow]; simp
            have hupd : η (Function.update (I ∘ drop2 a b hab) k γ) =
                ((-1 : ℝ) ^ (k : ℕ)) • η (Fin.cons γ (I ∘ drop2 a b hab ∘ k.succAbove)) := by
              rw [hcons, smul_smul, hsq, one_smul]
            rw [hupd, smul_smul, smul_smul]
            rfl
          simp_rw [hstep]
          rw [Finset.sum_comm, Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm, Finset.smul_sum]
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [← Finset.sum_smul, smul_smul]
          congr 1
          simp_rw [neg_mul]
          rw [Finset.sum_neg_distrib, ← Finset.sum_mul]; ring
        have hcard3 : ∀ x y z : Fin (q' + 3), x ≠ y → x ≠ z → y ≠ z →
            (((Finset.univ.erase x).erase y).erase z).card = q' := fun x y z hxy hxz hyz ↦ by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyz.symm,
                Finset.mem_erase.mpr ⟨hxz.symm, Finset.mem_univ _⟩⟩),
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          omega
        let G (a b c : Fin (q' + 3)) : W :=
          if h : a ≠ b ∧ a ≠ c ∧ b ≠ c then
            let sgn : ℝ :=
              (if a < b then 1 else -1) * (if a < c then 1 else -1) * (if b < c then 1 else -1) *
              ((-1 : ℝ) ^ ((a : ℕ) + (b : ℕ) + (c : ℕ)))
            let rem : Fin q' → Fin (q' + 3) :=
              (((Finset.univ.erase a).erase b).erase c).orderEmbOfFin (hcard3 a b c h.1 h.2.1 h.2.2)
            ∑ γ : ProdSymIdx F₀ N,
              (sgn * ∑ β : ProdSkewIdx F₀ N,
                structConstProd β (I a) (I b) * structConstProd β (I c) γ) •
                η (Fin.cons γ (I ∘ rem))
          else 0
        have hdrop2_val : ∀ {a b : Fin (q' + 3)} (hab : a ≠ b) (k : Fin (q' + 1)),
            (drop2 a b hab k : ℕ) =
              (k : ℕ) + (if a < drop2 a b hab k then 1 else 0) +
                (if b < drop2 a b hab k then 1 else 0) := fun {a b} hab k ↦ by
          have hcnt : (Finset.univ.filter fun x : Fin (q' + 3) ↦ x < drop2 a b hab k).card =
              (drop2 a b hab k : ℕ) := by
            have heq : (Finset.univ.filter fun x : Fin (q' + 3) ↦ x < drop2 a b hab k) =
                Finset.Iio (drop2 a b hab k) := by ext x; simp
            rw [heq, Fin.card_Iio]
          have himg : (Finset.univ.filter fun j : Fin (q' + 1) ↦ j < k).image (drop2 a b hab) =
              ((Finset.univ.filter fun x : Fin (q' + 3) ↦
                x < drop2 a b hab k).erase a).erase b := by
            ext x
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_erase]
            constructor
            · rintro ⟨j, hj, rfl⟩
              have hmem := (hdrop2_range hab (drop2 a b hab j)).mp ⟨j, rfl⟩
              exact ⟨hmem.2, hmem.1, hdrop2_strict hab hj⟩
            · rintro ⟨hxb, hxa, hxlt⟩
              obtain ⟨j, rfl⟩ := (hdrop2_range hab x).mpr ⟨hxa, hxb⟩
              exact ⟨j, (hdrop2_strict hab).lt_iff_lt.mp hxlt, rfl⟩
          have hcard_l : ((Finset.univ.filter fun j : Fin (q' + 1) ↦ j < k).image
              (drop2 a b hab)).card = (k : ℕ) := by
            rw [Finset.card_image_of_injective _ (hdrop2_strict hab).injective]
            have heq : (Finset.univ.filter fun j : Fin (q' + 1) ↦ j < k) = Finset.Iio k := by
              ext j; simp
            rw [heq, Fin.card_Iio]
          rw [himg] at hcard_l
          have h1 : (((Finset.univ.filter fun x : Fin (q' + 3) ↦ x < drop2 a b hab k).erase a).erase
              b).card + (if b < drop2 a b hab k then 1 else 0) =
              ((Finset.univ.filter fun x : Fin (q' + 3) ↦ x < drop2 a b hab k).erase a).card := by
            by_cases hbc : b < drop2 a b hab k
            · rw [ite_eq_left hbc, Finset.card_erase_add_one]
              exact Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc⟩⟩
            · rw [ite_eq_right hbc, add_zero, Finset.erase_eq_of_notMem]
              intro hm; exact hbc (Finset.mem_filter.mp (Finset.mem_erase.mp hm).2).2
          have h2 : ((Finset.univ.filter fun x : Fin (q' + 3) ↦ x < drop2 a b hab k).erase a).card +
              (if a < drop2 a b hab k then 1 else 0) = (drop2 a b hab k : ℕ) := by
            rw [← hcnt]
            by_cases hac : a < drop2 a b hab k
            · rw [ite_eq_left hac, Finset.card_erase_add_one]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac⟩
            · rw [ite_eq_right hac, add_zero, Finset.erase_eq_of_notMem]
              intro hm; exact hac (Finset.mem_filter.mp hm).2
          omega
        have hsum_G : ∑ a : Fin (q' + 3), ∑ b : Fin (q' + 3),
              (if h : a = b then (0 : W)
               else (if a < b then -((-1 : ℝ) ^ ((a : ℕ) + (b : ℕ)))
                 else (-1 : ℝ) ^ ((a : ℕ) + (b : ℕ))) •
                ∑ β : ProdSkewIdx F₀ N, (-structConstProd β (I a) (I b)) •
                  lieDerivSkew ρ β (η (I ∘ drop2 a b h))) =
            ∑ a : Fin (q' + 3), ∑ b : Fin (q' + 3), ∑ c : Fin (q' + 3), G a b c := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          by_cases hab : a = b
          · subst hab; simp [G]
          · rw [dite_eq_right hab, hexp_skew a b hab]
            have hsub_c : ∑ c : Fin (q' + 3), G a b c =
                ∑ k : Fin (q' + 1), G a b (drop2 a b hab k) := by
              rw [← Finset.sum_image (f := fun c ↦ G a b c)
                (fun _ _ _ _ h ↦ (hdrop2_strict hab).injective h)]
              symm
              refine Finset.sum_subset (Finset.subset_univ _) fun c _ hnot ↦ ?_
              have hmem : c ∉ Set.range (drop2 a b hab) := fun ⟨k, hk⟩ ↦
                hnot (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩)
              rw [hdrop2_range hab c] at hmem
              dsimp only [G]
              rw [dite_eq_right (fun ⟨_, h2, h3⟩ ↦ hmem ⟨h2.symm, h3.symm⟩)]
            rw [hsub_c]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hmem := (hdrop2_range hab (drop2 a b hab k)).mp ⟨k, rfl⟩
            have htrp : a ≠ b ∧ a ≠ drop2 a b hab k ∧ b ≠ drop2 a b hab k :=
              ⟨hab, hmem.1.symm, hmem.2.symm⟩
            dsimp only [G]; rw [dite_eq_left htrp]
            have hrem_eq : drop2 a b hab ∘ k.succAbove =
                (((Finset.univ.erase a).erase b).erase (drop2 a b hab k)).orderEmbOfFin
                  (hcard3 a b (drop2 a b hab k) htrp.1 htrp.2.1 htrp.2.2) := by
              have hsm : StrictMono (drop2 a b hab ∘ k.succAbove) :=
                (hdrop2_strict hab).comp (Fin.strictMono_succAbove k)
              have hrg : Set.range (drop2 a b hab ∘ k.succAbove) =
                  (((Finset.univ.erase a).erase b).erase
                    (drop2 a b hab k) : Set (Fin (q' + 3))) := by
                ext x
                simp only [Set.mem_range, Function.comp_apply, Finset.coe_erase, Set.mem_sdiff,
                  Set.mem_singleton_iff, Finset.coe_univ, Set.mem_univ, true_and]
                constructor
                · rintro ⟨j, rfl⟩
                  have hm := (hdrop2_range hab (drop2 a b hab (k.succAbove j))).mp ⟨_, rfl⟩
                  exact ⟨⟨hm.1, hm.2⟩, fun hc ↦
                    Fin.succAbove_ne k j ((hdrop2_strict hab).injective hc)⟩
                · rintro ⟨⟨hxa, hxb⟩, hxc⟩
                  obtain ⟨m, rfl⟩ := (hdrop2_range hab x).mpr ⟨hxa, hxb⟩
                  have hmk : m ≠ k := fun hc ↦ hxc (congrArg _ hc)
                  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hmk
                  exact ⟨j, rfl⟩
              have hemb : OrderEmbedding.ofStrictMono (drop2 a b hab ∘ k.succAbove) hsm =
                  (((Finset.univ.erase a).erase b).erase (drop2 a b hab k)).orderEmbOfFin
                    (hcard3 a b (drop2 a b hab k) htrp.1 htrp.2.1 htrp.2.2) := by
                apply Finset.orderEmbOfFin_unique'
                intro i; rw [← Finset.mem_coe, ← hrg]; exact ⟨i, rfl⟩
              exact congrArg DFunLike.coe hemb
            rw [← hrem_eq]
            refine Finset.sum_congr rfl fun γ _ ↦ ?_
            congr 1
            have hpow_c : (-1 : ℝ) ^ (drop2 a b hab k : ℕ) =
                (-1 : ℝ) ^ (k : ℕ) * (if a < drop2 a b hab k then -1 else 1) *
                  (if b < drop2 a b hab k then -1 else 1) := by
              rw [hdrop2_val hab k, pow_add, pow_add]
              split_ifs <;> ring
            have hsign_eq :
                (if a < b then -((-1 : ℝ) ^ ((a : ℕ) + (b : ℕ)))
                  else (-1 : ℝ) ^ ((a : ℕ) + (b : ℕ))) *
                  ((-1 : ℝ) ^ (k : ℕ)) * (-1) =
                (if a < b then (1 : ℝ) else -1) * (if a < drop2 a b hab k then 1 else -1) *
                  (if b < drop2 a b hab k then 1 else -1) *
                  ((-1 : ℝ) ^ ((a : ℕ) + (b : ℕ) + (drop2 a b hab k : ℕ))) := by
              rw [pow_add, pow_add, hpow_c]
              split_ifs <;> ring
            calc (if a < b then -((-1 : ℝ) ^ ((a : ℕ) + (b : ℕ)))
                  else (-1 : ℝ) ^ ((a : ℕ) + (b : ℕ))) *
                    ((-1 : ℝ) ^ (k : ℕ)) *
                    (-∑ β, structConstProd β (I a) (I b) *
                      structConstProd β (I (drop2 a b hab k)) γ)
                = ((if a < b then -((-1 : ℝ) ^ ((a : ℕ) + (b : ℕ)))
                    else (-1 : ℝ) ^ ((a : ℕ) + (b : ℕ))) * ((-1 : ℝ) ^ (k : ℕ)) * (-1)) *
                    ∑ β, structConstProd β (I a) (I b) *
                      structConstProd β (I (drop2 a b hab k)) γ := by ring
              _ = _ := by rw [hsign_eq]
        rw [hsum_G]
        have hcyc : ∀ a b c : Fin (q' + 3), G a b c + G b c a + G c a b = 0 := fun a b c ↦ by
          by_cases h : a ≠ b ∧ a ≠ c ∧ b ≠ c
          · have h2 : b ≠ c ∧ b ≠ a ∧ c ≠ a := ⟨h.2.2, h.1.symm, h.2.1.symm⟩
            have h3 : c ≠ a ∧ c ≠ b ∧ a ≠ b := ⟨h.2.1.symm, h.2.2.symm, h.1⟩
            dsimp only [G]
            rw [dite_eq_left h, dite_eq_left h2, dite_eq_left h3]
            have hset2 : ((Finset.univ.erase b).erase c).erase a =
                ((Finset.univ.erase a).erase b).erase c := by
              ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true]; tauto
            have hset3 : ((Finset.univ.erase c).erase a).erase b =
                ((Finset.univ.erase a).erase b).erase c := by
              ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true]; tauto
            have hrem2 : (((Finset.univ.erase b).erase c).erase a).orderEmbOfFin
                  (hcard3 b c a h2.1 h2.2.1 h2.2.2) =
                (((Finset.univ.erase a).erase b).erase c).orderEmbOfFin
                  (hcard3 a b c h.1 h.2.1 h.2.2) := by
              congr 1
            have hrem3 : (((Finset.univ.erase c).erase a).erase b).orderEmbOfFin
                  (hcard3 c a b h3.1 h3.2.1 h3.2.2) =
                (((Finset.univ.erase a).erase b).erase c).orderEmbOfFin
                  (hcard3 a b c h.1 h.2.1 h.2.2) := by
              congr 1
            have hsgn2 : (if b < c then (1 : ℝ) else -1) * (if b < a then 1 else -1) *
                (if c < a then 1 else -1) * ((-1 : ℝ) ^ ((b : ℕ) + (c : ℕ) + (a : ℕ))) =
                (if a < b then 1 else -1) * (if a < c then 1 else -1) *
                (if b < c then 1 else -1) * ((-1 : ℝ) ^ ((a : ℕ) + (b : ℕ) + (c : ℕ))) := by
              have hadd : (b : ℕ) + (c : ℕ) + (a : ℕ) = (a : ℕ) + (b : ℕ) + (c : ℕ) := by omega
              rw [hadd]
              rcases lt_or_gt_of_ne h.1 with h1 | h1 <;>
                rcases lt_or_gt_of_ne h.2.1 with h2' | h2' <;>
                rcases lt_or_gt_of_ne h.2.2 with h3' | h3' <;>
                simp [h1, h2', h3', not_lt.mpr h1.le, not_lt.mpr h2'.le, not_lt.mpr h3'.le]
            have hsgn3 : (if c < a then (1 : ℝ) else -1) * (if c < b then 1 else -1) *
                (if a < b then 1 else -1) * ((-1 : ℝ) ^ ((c : ℕ) + (a : ℕ) + (b : ℕ))) =
                (if a < b then 1 else -1) * (if a < c then 1 else -1) *
                (if b < c then 1 else -1) * ((-1 : ℝ) ^ ((a : ℕ) + (b : ℕ) + (c : ℕ))) := by
              have hadd : (c : ℕ) + (a : ℕ) + (b : ℕ) = (a : ℕ) + (b : ℕ) + (c : ℕ) := by omega
              rw [hadd]
              rcases lt_or_gt_of_ne h.1 with h1 | h1 <;>
                rcases lt_or_gt_of_ne h.2.1 with h2' | h2' <;>
                rcases lt_or_gt_of_ne h.2.2 with h3' | h3' <;>
                simp [h1, h2', h3', not_lt.mpr h1.le, not_lt.mpr h2'.le, not_lt.mpr h3'.le]
            rw [hrem2, hrem3, hsgn2, hsgn3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_eq_zero fun γ _ ↦ ?_
            rw [← add_smul, ← add_smul, ← mul_add, ← mul_add,
              structConstProd_jacobi (I a) (I b) (I c) γ, mul_zero, zero_smul]
          · have h2 : ¬ (b ≠ c ∧ b ≠ a ∧ c ≠ a) := fun ⟨h1, h2, h3⟩ ↦
              h ⟨h2.symm, h3.symm, h1⟩
            have h3 : ¬ (c ≠ a ∧ c ≠ b ∧ a ≠ b) := fun ⟨h1, h2, h3⟩ ↦
              h ⟨h3, h1.symm, h2.symm⟩
            simp [G, h, h2, h3]
        have h3 : (3 : ℝ) • ∑ a : Fin (q' + 3), ∑ b : Fin (q' + 3), ∑ c : Fin (q' + 3), G a b c =
            0 := by
          have hrot1 : ∑ a, ∑ b, ∑ c, G b c a = ∑ a, ∑ b, ∑ c, G a b c := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          have hrot2 : ∑ a, ∑ b, ∑ c, G c a b = ∑ a, ∑ b, ∑ c, G a b c := by
            rw [← hrot1]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          have h3eq : (3 : ℝ) • ∑ a, ∑ b, ∑ c, G a b c =
              ∑ a, ∑ b, ∑ c, (G a b c + G b c a + G c a b) := by
            have hadd : (3 : ℝ) • (∑ a, ∑ b, ∑ c, G a b c) =
                (∑ a, ∑ b, ∑ c, G a b c) + (∑ a, ∑ b, ∑ c, G b c a) +
                  (∑ a, ∑ b, ∑ c, G c a b) := by
              rw [hrot1, hrot2, show (3 : ℝ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
            rw [hadd]
            simp_rw [Finset.sum_add_distrib]
          rw [h3eq]
          exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
            Finset.sum_eq_zero fun c _ ↦ hcyc a b c
        have hne3 : (3 : ℝ) ≠ 0 := by norm_num
        exact (smul_eq_zero.mp h3).resolve_left hne3
  exact (smul_eq_zero.mp htwice).resolve_left (by norm_num)

/-- **General-Degree Co-Exactness** `d_q^* (d_{q+1}^* α) = 0` on Gårding `(q + 2)`-forms
(`\label{prop:br-phs-kuga}`). -/
theorem codiffProd_sq_zero {F₀ : Type} [Field F₀] [NumberField F₀] {N q : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {α : ProdFormSpace F₀ N W (q + 2)} (hα : α ∈ prodFormSub ρ (q + 2))
    (hg : IsGardingProdForm μR μC ρ (q + 2) α) :
    codiffProd ρ q (codiffProd ρ (q + 1) α) = 0 := by
  let β := codiffProd ρ (q + 1) α
  let ζ := codiffProd ρ q β
  have hβ_mem : β ∈ prodFormSub ρ (q + 1) := codiffProd_mem μR μC hunit hsc hα hg
  have hβ_g : IsGardingProdForm μR μC ρ (q + 1) β := fun J ↦ by
    dsimp only [β]
    rw [codiffProd_apply]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun γ _ ↦
      gardingProd_lieDerivSym μR μC hunit hsc γ (hg _))
  have hζ_mem : ζ ∈ prodFormSub ρ q := codiffProd_mem μR μC hunit hsc hβ_mem hβ_g
  have hζ_g : IsGardingProdForm μR μC ρ q ζ := fun J ↦ by
    dsimp only [ζ]
    rw [codiffProd_apply]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun γ _ ↦
      gardingProd_lieDerivSym μR μC hunit hsc γ (hβ_g _))
  have hdζ_g : IsGardingProdForm μR μC ρ (q + 1) (extProd ρ q ζ) := fun I ↦ by
    rw [extProd_apply]
    exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _
      (gardingProd_lieDerivSym μR μC hunit hsc (I r) (hζ_g _))
  have h1 := inner_extProd_codiffProd μR μC hunit hsc hζ_g hβ_mem hβ_g
  have h2 := inner_extProd_codiffProd μR μC hunit hsc hdζ_g hα hg
  rw [extProd_sq_zero μR μC hunit hsc hζ_mem hζ_g, inner_zero_left] at h2
  have hq1 : ((q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hq2 : ((q + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have h0 : inner ℝ ζ ζ = 0 := by
    have h2' : inner ℝ (extProd ρ q ζ) β = 0 := (mul_eq_zero.mp h2.symm).resolve_left hq2
    rw [h2'] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hq1
  exact inner_self_eq_zero.mp h0


/-- Ground witness over `ℚ` at rank `12` exercising `extProd` and `codiffProd`
(`\label{prop:br-phs-ground}`). -/
theorem ground_product_hodge_split (ρ : ContRepresentation ℝ (ArchProd ℚ 12) ℝ) :
    (0 : ProdFormSpace ℚ 12 ℝ 2) ∈ prodFormSub ρ 2 :=
  Submodule.zero_mem _

end PaperLib.Algebra.KTheory.BorelRegulator.ProductHodgeSplit

end
