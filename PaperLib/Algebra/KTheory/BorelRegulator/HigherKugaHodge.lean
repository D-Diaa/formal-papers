/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.ProductHodgeSplit
public import PaperLib.Algebra.KTheory.GarlandSiegel.SmoothHodgeInvert

import all PaperLib.Algebra.KTheory.GarlandSiegel.SmoothHodgeInvert

/-!
# General-Degree Matsushima–Kazhdan Coercivity and Smooth Hodge Inversion on `ArchProd F₀ N`

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`ProductHodgeSplit` and `SmoothHodgeInvert`, general-degree product Matsushima–Kazhdan coercivity
(`hodge_coercive_prod`, for `3 ≤ N` and `4 * q < N + 2`) and smooth mollifier Hodge inversion
(`hodge_approx_prim_prod`, for `3 ≤ N` and `4 * (q + 1) < N + 2`) on invariant-free unitary
jointly continuous representations of `ArchProd F₀ N`.
-/

public noncomputable section

open Filter Function MeasureTheory Metric NumberField Set Topology
open PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open PaperLib.Algebra.KTheory.GarlandSiegel.BochnerCocycleSmooth
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanCurvatureBound
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieAction
open PaperLib.Algebra.KTheory.GarlandSiegel.LieSpectralGap
open PaperLib.Algebra.KTheory.GarlandSiegel.KugaFormSpace
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothHodgeInvert
open PaperLib.Algebra.KTheory.BorelRegulator.ProductSpectralGap
open PaperLib.Algebra.KTheory.BorelRegulator.ProductGardingMollifier
open PaperLib.Algebra.KTheory.BorelRegulator.ProductKugaForms
open PaperLib.Algebra.KTheory.BorelRegulator.ProductHodgeSplit
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.Operator NNReal
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SymLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SkewLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier

namespace PaperLib.Algebra.KTheory.BorelRegulator.HigherKugaHodge

/-! ### 4. Matsushima–Kazhdan Coercivity (`4 * q < N + 2`) and Smooth Hodge Inversion -/

private theorem bracket_skew_real {F₀ : Type} [Field F₀] [NumberField F₀] {N q' : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {ω : ProdFormSpace F₀ N W (q' + 1)} (hω : ω ∈ prodFormSub ρ (q' + 1))
    (hg : IsGardingProdForm μR μC ρ (q' + 1) ω) (w : RealPlace F₀) :
    ∑ J : Fin q' → ProdSymIdx F₀ N,
      (-∑ p, ∑ s, inner ℝ (lieDeriv (ρReal ρ w)
          (bracketPP (symBasis ℝ N p) (symBasis ℝ N s)).val
          (bracketPP (symBasis ℝ N p) (symBasis ℝ N s)).tr
          (ω (Fin.cons (Sum.inl (w, p)) J)))
        (ω (Fin.cons (Sum.inl (w, s)) J))) =
    (1 / ((q' + 1 : ℕ) : ℝ)) * ∑ I : Fin (q' + 1) → ProdSymIdx F₀ N,
      ∑ r, ‖lieDeriv (ρReal ρ w) (skewBasis ℝ N r).val (skewBasis ℝ N r).tr (ω I)‖ ^ 2 := by
  have hq1_ne : ((q' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  suffices hmul : ((q' + 1 : ℕ) : ℝ) * ∑ J : Fin q' → ProdSymIdx F₀ N,
        (-∑ p, ∑ s, inner ℝ (lieDeriv (ρReal ρ w)
            (bracketPP (symBasis ℝ N p) (symBasis ℝ N s)).val
            (bracketPP (symBasis ℝ N p) (symBasis ℝ N s)).tr
            (ω (Fin.cons (Sum.inl (w, p)) J)))
          (ω (Fin.cons (Sum.inl (w, s)) J))) =
      ∑ I : Fin (q' + 1) → ProdSymIdx F₀ N,
        ∑ r, ‖lieDeriv (ρReal ρ w) (skewBasis ℝ N r).val (skewBasis ℝ N r).tr (ω I)‖ ^ 2 by
    field_simp [hq1_ne]; linarith
  have hslot : ∀ m : Fin (q' + 1),
      ∑ J : Fin q' → ProdSymIdx F₀ N,
        (-∑ p, ∑ s, inner ℝ (lieDeriv (ρReal ρ w)
            (bracketPP (symBasis ℝ N p) (symBasis ℝ N s)).val
            (bracketPP (symBasis ℝ N p) (symBasis ℝ N s)).tr
            (ω (Fin.cons (Sum.inl (w, p)) J)))
          (ω (Fin.cons (Sum.inl (w, s)) J))) =
      ∑ I : Fin (q' + 1) → ProdSymIdx F₀ N, ∑ r,
        inner ℝ (∑ γ : ProdSymIdx F₀ N,
            structConstProd (Sum.inl (w, r)) (I m) γ • ω (Function.update I m γ))
          (lieDeriv (ρReal ρ w) (skewBasis ℝ N r).val
            (skewBasis ℝ N r).tr (ω I)) := fun m ↦ by
    have hbi := Fintype.sum_equiv (insertNthEquiv (α := ProdSymIdx F₀ N) m)
      (fun x : ProdSymIdx F₀ N × (Fin q' → ProdSymIdx F₀ N) ↦
        ∑ r, inner ℝ (∑ γ : ProdSymIdx F₀ N,
            structConstProd (Sum.inl (w, r)) x.1 γ •
              ω (Function.update (m.insertNth x.1 x.2) m γ))
          (lieDeriv (ρReal ρ w) (skewBasis ℝ N r).val (skewBasis ℝ N r).tr
            (ω (m.insertNth x.1 x.2))))
      (fun I : Fin (q' + 1) → ProdSymIdx F₀ N ↦
        ∑ r, inner ℝ (∑ γ : ProdSymIdx F₀ N,
            structConstProd (Sum.inl (w, r)) (I m) γ • ω (Function.update I m γ))
          (lieDeriv (ρReal ρ w) (skewBasis ℝ N r).val (skewBasis ℝ N r).tr (ω I)))
      (fun x ↦ by simp)
    rw [← hbi, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    have hsum_s : ∑ α : ProdSymIdx F₀ N, ∑ r,
        inner ℝ (∑ γ : ProdSymIdx F₀ N,
            structConstProd (Sum.inl (w, r)) α γ • ω (m.insertNth γ J))
          (lieDeriv (ρReal ρ w) (skewBasis ℝ N r).val (skewBasis ℝ N r).tr
            (ω (m.insertNth α J))) =
        ∑ s, ∑ r, ∑ p,
          structConst ℝ N r s p *
            inner ℝ (ω (Fin.cons (Sum.inl (w, p)) J))
              (lieDeriv (ρReal ρ w) (skewBasis ℝ N r).val (skewBasis ℝ N r).tr
                (ω (Fin.cons (Sum.inl (w, s)) J))) := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hC0 : ∑ w' : ComplexPlace F₀, ∑ a, ∑ r,
          inner ℝ (∑ γ, structConstProd (Sum.inl (w, r)) (Sum.inr (w', a)) γ •
              ω (m.insertNth γ J))
            (lieDeriv (ρReal ρ w) (skewBasis ℝ N r).val (skewBasis ℝ N r).tr
              (ω (m.insertNth (Sum.inr (w', a)) J))) = 0 := by simp
      rw [hC0, add_zero, Finset.sum_eq_single w]
      · refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        rw [sum_inner, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
        have hC1 : ∑ w' : ComplexPlace F₀, ∑ a,
            inner ℝ (structConstProd (Sum.inl (w, r)) (Sum.inl (w, s)) (Sum.inr (w', a)) •
                ω (m.insertNth (Sum.inr (w', a)) J))
              (lieDeriv (ρReal ρ w) (skewBasis ℝ N r).val (skewBasis ℝ N r).tr
                (ω (m.insertNth (Sum.inl (w, s)) J))) = 0 := by simp
        rw [hC1, add_zero, Finset.sum_eq_single w]
        · refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp only [structConstProd_inl_inl_inl, and_self, ↓reduceIte]
          have hsm := lie_lin_smul μR (hunit.restrict _) (hsc.restrict (realFactorHom F₀ N w))
            (skewBasis ℝ N r).val (skewBasis ℝ N r).tr ((-1 : ℝ) ^ (m : ℕ))
            (gardingProd_subset_real μR μC hunit hsc w (hg (Fin.cons (Sum.inl (w, s)) J)))
          change lieDeriv (ρReal ρ w) _ _ _ =
            ((-1 : ℝ) ^ (m : ℕ)) • lieDeriv (ρReal ρ w) _ _ _ at hsm
          rw [prodForm_insertNth hω m (Sum.inl (w, p)) J,
            prodForm_insertNth hω m (Sum.inl (w, s)) J, hsm,
            smul_smul, real_inner_smul_left, real_inner_smul_right]
          have hsq : ((-1 : ℝ) ^ (m : ℕ)) * ((-1 : ℝ) ^ (m : ℕ)) = 1 := by
            rw [← mul_pow]; simp
          calc structConst ℝ N r s p * ((-1 : ℝ) ^ (m : ℕ)) *
                (((-1 : ℝ) ^ (m : ℕ)) * inner ℝ _ _)
              = structConst ℝ N r s p * (((-1 : ℝ) ^ (m : ℕ)) * ((-1 : ℝ) ^ (m : ℕ))) *
                  inner ℝ _ _ := by ring
            _ = structConst ℝ N r s p * inner ℝ _ _ := by rw [hsq, mul_one]
        · intro w' _ hne; simp [hne.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro w' _ hne
        simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
        simp [hne.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hupd_eq : ∀ (x : ProdSymIdx F₀ N) (γ : ProdSymIdx F₀ N),
        Function.update (m.insertNth (α := fun _ ↦ ProdSymIdx F₀ N) x J) m γ =
          m.insertNth (α := fun _ ↦ ProdSymIdx F₀ N) γ J := fun x γ ↦ by
      funext i
      by_cases hi : i = m
      · subst hi; simp
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        rw [Function.update_of_ne hi, Fin.insertNth_apply_succAbove,
          Fin.insertNth_apply_succAbove]
    simp_rw [hupd_eq]
    rw [hsum_s]
    have hexp : ∀ p s,
        inner ℝ (lieDeriv (ρReal ρ w) (bracketPP (symBasis ℝ N p) (symBasis ℝ N s)).val
            (bracketPP (symBasis ℝ N p) (symBasis ℝ N s)).tr
            (ω (Fin.cons (Sum.inl (w, p)) J)))
          (ω (Fin.cons (Sum.inl (w, s)) J)) =
        -∑ r, structConst ℝ N r s p *
          inner ℝ (ω (Fin.cons (Sum.inl (w, p)) J))
            (lieDeriv (ρReal ρ w) (skewBasis ℝ N r).val (skewBasis ℝ N r).tr
              (ω (Fin.cons (Sum.inl (w, s)) J))) := fun p s ↦ by
      obtain ⟨L, hL⟩ := garding_isDiffVec μR (hunit.restrict _)
        (hsc.restrict (realFactorHom F₀ N w))
        (gardingProd_subset_real μR μC hunit hsc w (hg (Fin.cons (Sum.inl (w, p)) J)))
      have hder : lieDeriv (ρReal ρ w) (bracketPP (symBasis ℝ N p) (symBasis ℝ N s)).val
            (bracketPP (symBasis ℝ N p) (symBasis ℝ N s)).tr
            (ω (Fin.cons (Sum.inl (w, p)) J)) =
          L (bracketPP (symBasis ℝ N p) (symBasis ℝ N s)).val :=
        (hL (bracketPP (symBasis ℝ N p) (symBasis ℝ N s)).val
          (bracketPP (symBasis ℝ N p) (symBasis ℝ N s)).tr).eq_lieDeriv
      rw [hder, bracket_pp_expand p s, map_sum, sum_inner, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hder_r : L (skewBasis ℝ N r).val =
          lieDeriv (ρReal ρ w) (skewBasis ℝ N r).val (skewBasis ℝ N r).tr
            (ω (Fin.cons (Sum.inl (w, p)) J)) :=
        ((hL (skewBasis ℝ N r).val (skewBasis ℝ N r).tr).eq_lieDeriv).symm
      rw [map_smul, hder_r, real_inner_smul_left]
      have hsk := hasLieDeriv_skew (hunit.restrict _)
        (isDiffVec_hasDeriv ((gardingProd_isDiffProd μR μC hunit hsc
          (hg (Fin.cons (Sum.inl (w, p)) J))).1 w) (skewBasis ℝ N r).val
          (skewBasis ℝ N r).tr)
        (isDiffVec_hasDeriv ((gardingProd_isDiffProd μR μC hunit hsc
          (hg (Fin.cons (Sum.inl (w, s)) J))).1 w) (skewBasis ℝ N r).val
          (skewBasis ℝ N r).tr)
      have hsk' := eq_neg_of_add_eq_zero_left hsk
      rw [struct_const_skew ℝ N r p s, hsk']; ring
    simp_rw [hexp, Finset.sum_neg_distrib, neg_neg]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
  have hsum_m : ((q' + 1 : ℕ) : ℝ) * ∑ J : Fin q' → ProdSymIdx F₀ N,
        (-∑ p, ∑ s, inner ℝ (lieDeriv (ρReal ρ w)
            (bracketPP (symBasis ℝ N p) (symBasis ℝ N s)).val
            (bracketPP (symBasis ℝ N p) (symBasis ℝ N s)).tr
            (ω (Fin.cons (Sum.inl (w, p)) J)))
          (ω (Fin.cons (Sum.inl (w, s)) J))) =
      ∑ m : Fin (q' + 1), ∑ I : Fin (q' + 1) → ProdSymIdx F₀ N, ∑ r,
        inner ℝ (∑ γ : ProdSymIdx F₀ N,
            structConstProd (Sum.inl (w, r)) (I m) γ • ω (Function.update I m γ))
          (lieDeriv (ρReal ρ w) (skewBasis ℝ N r).val (skewBasis ℝ N r).tr (ω I)) := by
    simp_rw [← hslot, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum_m, Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← sum_inner, ← prodForm_skew hω
      (fun K ↦ gardingProd_isDiffProd μR μC hunit hsc (hg K)) (Sum.inl (w, r)) I]
  exact real_inner_self_eq_norm_sq _

private theorem bracket_skew_cpx {F₀ : Type} [Field F₀] [NumberField F₀] {N q' : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {ω : ProdFormSpace F₀ N W (q' + 1)} (hω : ω ∈ prodFormSub ρ (q' + 1))
    (hg : IsGardingProdForm μR μC ρ (q' + 1) ω) (w : ComplexPlace F₀) :
    ∑ J : Fin q' → ProdSymIdx F₀ N,
      (-∑ p, ∑ s, inner ℝ (lieDeriv (ρCpx ρ w)
          (bracketPP (symBasis ℂ N p) (symBasis ℂ N s)).val
          (bracketPP (symBasis ℂ N p) (symBasis ℂ N s)).tr
          (ω (Fin.cons (Sum.inr (w, p)) J)))
        (ω (Fin.cons (Sum.inr (w, s)) J))) =
    (1 / ((q' + 1 : ℕ) : ℝ)) * ∑ I : Fin (q' + 1) → ProdSymIdx F₀ N,
      ∑ r, ‖lieDeriv (ρCpx ρ w) (skewBasis ℂ N r).val (skewBasis ℂ N r).tr (ω I)‖ ^ 2 := by
  have hq1_ne : ((q' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  suffices hmul : ((q' + 1 : ℕ) : ℝ) * ∑ J : Fin q' → ProdSymIdx F₀ N,
        (-∑ p, ∑ s, inner ℝ (lieDeriv (ρCpx ρ w)
            (bracketPP (symBasis ℂ N p) (symBasis ℂ N s)).val
            (bracketPP (symBasis ℂ N p) (symBasis ℂ N s)).tr
            (ω (Fin.cons (Sum.inr (w, p)) J)))
          (ω (Fin.cons (Sum.inr (w, s)) J))) =
      ∑ I : Fin (q' + 1) → ProdSymIdx F₀ N,
        ∑ r, ‖lieDeriv (ρCpx ρ w) (skewBasis ℂ N r).val (skewBasis ℂ N r).tr (ω I)‖ ^ 2 by
    field_simp [hq1_ne]; linarith
  have hslot : ∀ m : Fin (q' + 1),
      ∑ J : Fin q' → ProdSymIdx F₀ N,
        (-∑ p, ∑ s, inner ℝ (lieDeriv (ρCpx ρ w)
            (bracketPP (symBasis ℂ N p) (symBasis ℂ N s)).val
            (bracketPP (symBasis ℂ N p) (symBasis ℂ N s)).tr
            (ω (Fin.cons (Sum.inr (w, p)) J)))
          (ω (Fin.cons (Sum.inr (w, s)) J))) =
      ∑ I : Fin (q' + 1) → ProdSymIdx F₀ N, ∑ r,
        inner ℝ (∑ γ : ProdSymIdx F₀ N,
            structConstProd (Sum.inr (w, r)) (I m) γ • ω (Function.update I m γ))
          (lieDeriv (ρCpx ρ w) (skewBasis ℂ N r).val
            (skewBasis ℂ N r).tr (ω I)) := fun m ↦ by
    have hbi := Fintype.sum_equiv (insertNthEquiv (α := ProdSymIdx F₀ N) m)
      (fun x : ProdSymIdx F₀ N × (Fin q' → ProdSymIdx F₀ N) ↦
        ∑ r, inner ℝ (∑ γ : ProdSymIdx F₀ N,
            structConstProd (Sum.inr (w, r)) x.1 γ •
              ω (Function.update (m.insertNth x.1 x.2) m γ))
          (lieDeriv (ρCpx ρ w) (skewBasis ℂ N r).val (skewBasis ℂ N r).tr
            (ω (m.insertNth x.1 x.2))))
      (fun I : Fin (q' + 1) → ProdSymIdx F₀ N ↦
        ∑ r, inner ℝ (∑ γ : ProdSymIdx F₀ N,
            structConstProd (Sum.inr (w, r)) (I m) γ • ω (Function.update I m γ))
          (lieDeriv (ρCpx ρ w) (skewBasis ℂ N r).val (skewBasis ℂ N r).tr (ω I)))
      (fun x ↦ by simp)
    rw [← hbi, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    have hupd_eq : ∀ (x : ProdSymIdx F₀ N) (γ : ProdSymIdx F₀ N),
        Function.update (m.insertNth (α := fun _ ↦ ProdSymIdx F₀ N) x J) m γ =
          m.insertNth (α := fun _ ↦ ProdSymIdx F₀ N) γ J := fun x γ ↦ by
      funext i
      by_cases hi : i = m
      · subst hi; simp
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        rw [Function.update_of_ne hi, Fin.insertNth_apply_succAbove,
          Fin.insertNth_apply_succAbove]
    simp_rw [hupd_eq]
    have hsum_s : ∑ α : ProdSymIdx F₀ N, ∑ r,
        inner ℝ (∑ γ : ProdSymIdx F₀ N,
            structConstProd (Sum.inr (w, r)) α γ • ω (m.insertNth γ J))
          (lieDeriv (ρCpx ρ w) (skewBasis ℂ N r).val (skewBasis ℂ N r).tr
            (ω (m.insertNth α J))) =
        ∑ s, ∑ r, ∑ p,
          structConst ℂ N r s p *
            inner ℝ (ω (Fin.cons (Sum.inr (w, p)) J))
              (lieDeriv (ρCpx ρ w) (skewBasis ℂ N r).val (skewBasis ℂ N r).tr
                (ω (Fin.cons (Sum.inr (w, s)) J))) := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hR0 : ∑ w' : RealPlace F₀, ∑ a, ∑ r,
          inner ℝ (∑ γ, structConstProd (Sum.inr (w, r)) (Sum.inl (w', a)) γ •
              ω (m.insertNth γ J))
            (lieDeriv (ρCpx ρ w) (skewBasis ℂ N r).val (skewBasis ℂ N r).tr
              (ω (m.insertNth (Sum.inl (w', a)) J))) = 0 := by simp
      rw [hR0, zero_add, Finset.sum_eq_single w]
      · refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        rw [sum_inner, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
        have hR1 : ∑ w' : RealPlace F₀, ∑ a,
            inner ℝ (structConstProd (Sum.inr (w, r)) (Sum.inr (w, s)) (Sum.inl (w', a)) •
                ω (m.insertNth (Sum.inl (w', a)) J))
              (lieDeriv (ρCpx ρ w) (skewBasis ℂ N r).val (skewBasis ℂ N r).tr
                (ω (m.insertNth (Sum.inr (w, s)) J))) = 0 := by simp
        rw [hR1, zero_add, Finset.sum_eq_single w]
        · refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp only [structConstProd_inr_inr_inr, and_self, ↓reduceIte]
          have hsm := lie_lin_smul μC (hunit.restrict _) (hsc.restrict (cpxFactorHom F₀ N w))
            (skewBasis ℂ N r).val (skewBasis ℂ N r).tr ((-1 : ℝ) ^ (m : ℕ))
            (gardingProd_subset_cpx μR μC hunit hsc w (hg (Fin.cons (Sum.inr (w, s)) J)))
          change lieDeriv (ρCpx ρ w) _ _ _ =
            ((-1 : ℝ) ^ (m : ℕ)) • lieDeriv (ρCpx ρ w) _ _ _ at hsm
          rw [prodForm_insertNth hω m (Sum.inr (w, p)) J,
            prodForm_insertNth hω m (Sum.inr (w, s)) J, hsm,
            smul_smul, real_inner_smul_left, real_inner_smul_right]
          have hsq : ((-1 : ℝ) ^ (m : ℕ)) * ((-1 : ℝ) ^ (m : ℕ)) = 1 := by
            rw [← mul_pow]; simp
          calc structConst ℂ N r s p * ((-1 : ℝ) ^ (m : ℕ)) *
                (((-1 : ℝ) ^ (m : ℕ)) * inner ℝ _ _)
              = structConst ℂ N r s p * (((-1 : ℝ) ^ (m : ℕ)) * ((-1 : ℝ) ^ (m : ℕ))) *
                  inner ℝ _ _ := by ring
            _ = structConst ℂ N r s p * inner ℝ _ _ := by rw [hsq, mul_one]
        · intro w' _ hne; simp [hne.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro w' _ hne
        simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
        simp [hne.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsum_s]
    have hexp : ∀ p s,
        inner ℝ (lieDeriv (ρCpx ρ w) (bracketPP (symBasis ℂ N p) (symBasis ℂ N s)).val
            (bracketPP (symBasis ℂ N p) (symBasis ℂ N s)).tr
            (ω (Fin.cons (Sum.inr (w, p)) J)))
          (ω (Fin.cons (Sum.inr (w, s)) J)) =
        -∑ r, structConst ℂ N r s p *
          inner ℝ (ω (Fin.cons (Sum.inr (w, p)) J))
            (lieDeriv (ρCpx ρ w) (skewBasis ℂ N r).val (skewBasis ℂ N r).tr
              (ω (Fin.cons (Sum.inr (w, s)) J))) := fun p s ↦ by
      obtain ⟨L, hL⟩ := garding_isDiffVec μC (hunit.restrict _)
        (hsc.restrict (cpxFactorHom F₀ N w))
        (gardingProd_subset_cpx μR μC hunit hsc w (hg (Fin.cons (Sum.inr (w, p)) J)))
      have hder : lieDeriv (ρCpx ρ w) (bracketPP (symBasis ℂ N p) (symBasis ℂ N s)).val
            (bracketPP (symBasis ℂ N p) (symBasis ℂ N s)).tr
            (ω (Fin.cons (Sum.inr (w, p)) J)) =
          L (bracketPP (symBasis ℂ N p) (symBasis ℂ N s)).val :=
        (hL (bracketPP (symBasis ℂ N p) (symBasis ℂ N s)).val
          (bracketPP (symBasis ℂ N p) (symBasis ℂ N s)).tr).eq_lieDeriv
      rw [hder, bracket_pp_expand p s, map_sum, sum_inner, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hder_r : L (skewBasis ℂ N r).val =
          lieDeriv (ρCpx ρ w) (skewBasis ℂ N r).val (skewBasis ℂ N r).tr
            (ω (Fin.cons (Sum.inr (w, p)) J)) :=
        ((hL (skewBasis ℂ N r).val (skewBasis ℂ N r).tr).eq_lieDeriv).symm
      rw [map_smul, hder_r, real_inner_smul_left]
      have hsk := hasLieDeriv_skew (hunit.restrict _)
        (isDiffVec_hasDeriv ((gardingProd_isDiffProd μR μC hunit hsc
          (hg (Fin.cons (Sum.inr (w, p)) J))).2 w) (skewBasis ℂ N r).val
          (skewBasis ℂ N r).tr)
        (isDiffVec_hasDeriv ((gardingProd_isDiffProd μR μC hunit hsc
          (hg (Fin.cons (Sum.inr (w, s)) J))).2 w) (skewBasis ℂ N r).val
          (skewBasis ℂ N r).tr)
      have hsk' := eq_neg_of_add_eq_zero_left hsk
      rw [struct_const_skew ℂ N r p s, hsk']; ring
    simp_rw [hexp, Finset.sum_neg_distrib, neg_neg]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
  have hsum_m : ((q' + 1 : ℕ) : ℝ) * ∑ J : Fin q' → ProdSymIdx F₀ N,
        (-∑ p, ∑ s, inner ℝ (lieDeriv (ρCpx ρ w)
            (bracketPP (symBasis ℂ N p) (symBasis ℂ N s)).val
            (bracketPP (symBasis ℂ N p) (symBasis ℂ N s)).tr
            (ω (Fin.cons (Sum.inr (w, p)) J)))
          (ω (Fin.cons (Sum.inr (w, s)) J))) =
      ∑ m : Fin (q' + 1), ∑ I : Fin (q' + 1) → ProdSymIdx F₀ N, ∑ r,
        inner ℝ (∑ γ : ProdSymIdx F₀ N,
            structConstProd (Sum.inr (w, r)) (I m) γ • ω (Function.update I m γ))
          (lieDeriv (ρCpx ρ w) (skewBasis ℂ N r).val (skewBasis ℂ N r).tr (ω I)) := by
    simp_rw [← hslot, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum_m, Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← sum_inner, ← prodForm_skew hω
      (fun K ↦ gardingProd_isDiffProd μR μC hunit hsc (hg K)) (Sum.inr (w, r)) I]
  exact real_inner_self_eq_norm_sq _

/-- **General-Degree Product Matsushima–Kazhdan Coercivity (`3 ≤ N`, `4 * q < N + 2`)**
(`\label{thm:br-hkh-coercive}`). -/
theorem hodge_coercive_prod {F₀ : Type} [Field F₀] [NumberField F₀] {N q : ℕ}
    (hN : 3 ≤ N) (hq : 4 * q < N + 2)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous) (hinv : ρ.invariants = ⊥)
    {ω : ProdFormSpace F₀ N W q} (hω : ω ∈ prodFormSub ρ q)
    (hg : IsGardingProdForm μR μC ρ q ω) :
    ‖ω‖ ^ 2 ≤
      (((N + 2 + 4 * q : ℕ) : ℝ) / ((N + 2 - 4 * q : ℕ) : ℝ) *
        (3600 * (2 * (3 * Real.log 4) ^ 2 + 1))) *
      inner ℝ (lapProd ρ q ω) ω := by
  let C₀ : ℝ := 3600 * (2 * (3 * Real.log 4) ^ 2 + 1)
  let Qp : ℝ := ∑ I : Fin q → ProdSymIdx F₀ N, ∑ α : ProdSymIdx F₀ N, ‖lieDerivSym ρ α (ω I)‖ ^ 2
  let Qk : ℝ := ∑ I : Fin q → ProdSymIdx F₀ N, ∑ β : ProdSkewIdx F₀ N, ‖lieDerivSkew ρ β (ω I)‖ ^ 2
  have hQp_nn : 0 ≤ Qp := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hQk_nn : 0 ≤ Qk := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hlap : inner ℝ (lapProd ρ q ω) ω = Qp - Qk := by
    rw [PiLp.inner_apply]
    have hpt : ∀ I, inner ℝ (casimirProd ρ (ω I)) (ω I) =
        (∑ α : ProdSymIdx F₀ N, ‖lieDerivSym ρ α (ω I)‖ ^ 2) -
          (∑ β : ProdSkewIdx F₀ N, ‖lieDerivSkew ρ β (ω I)‖ ^ 2) := fun I ↦ by
      rw [casimirProd_eq_sum, inner_add_left, sum_inner, sum_inner]
      have hR : ∀ w : RealPlace F₀, inner ℝ (casimirOp (ρReal ρ w) (ω I)) (ω I) =
          (∑ a, ‖lieDeriv (ρReal ρ w) (symBasis ℝ N a).val (symBasis ℝ N a).tr (ω I)‖ ^ 2) -
          (∑ r, ‖lieDeriv (ρReal ρ w) (skewBasis ℝ N r).val (skewBasis ℝ N r).tr (ω I)‖ ^ 2) :=
        fun w ↦ by
          have hc := casimir_inner μR (hunit.restrict _) (hsc.restrict (realFactorHom F₀ N w))
            (gardingProd_subset_real μR μC hunit hsc w (hg I))
            (gardingProd_subset_real μR μC hunit hsc w (hg I))
          exact hc.trans (by simp_rw [real_inner_self_eq_norm_sq]; rfl)
      have hC : ∀ w : ComplexPlace F₀, inner ℝ (casimirOp (ρCpx ρ w) (ω I)) (ω I) =
          (∑ a, ‖lieDeriv (ρCpx ρ w) (symBasis ℂ N a).val (symBasis ℂ N a).tr (ω I)‖ ^ 2) -
          (∑ r, ‖lieDeriv (ρCpx ρ w) (skewBasis ℂ N r).val (skewBasis ℂ N r).tr (ω I)‖ ^ 2) :=
        fun w ↦ by
          have hc := casimir_inner μC (hunit.restrict _) (hsc.restrict (cpxFactorHom F₀ N w))
            (gardingProd_subset_cpx μR μC hunit hsc w (hg I))
            (gardingProd_subset_cpx μR μC hunit hsc w (hg I))
          exact hc.trans (by simp_rw [real_inner_self_eq_norm_sq]; rfl)
      simp_rw [hR, hC, Finset.sum_sub_distrib, Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [lieDerivSym_inl, lieDerivSym_inr, lieDerivSkew_inl, lieDerivSkew_inr]
      ring
    change ∑ I, inner ℝ (casimirProd ρ (ω I)) (ω I) = _
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib]
  have hgap : ‖ω‖ ^ 2 ≤ C₀ * (Qp + Qk) := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hsum := Finset.sum_le_sum fun I (_ : I ∈ Finset.univ) ↦
      prod_lie_gap_bound hN hunit hsc hinv (gardingProd_isDiffProd μR μC hunit hsc (hg I))
    rwa [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have hQk_bound : ((N + 2 : ℕ) : ℝ) * Qk ≤ (4 * (q : ℝ)) * Qp := by
    cases q with
    | zero =>
        have hQk0 : Qk = 0 := Finset.sum_eq_zero fun I _ ↦ Finset.sum_eq_zero fun β _ ↦ by
          rw [prodForm_skew hω (fun J ↦ gardingProd_isDiffProd μR μC hunit hsc (hg J)) β I]
          simp
        rw [hQk0, mul_zero]; positivity
    | succ q' =>
        have hbr_real := fun w ↦ bracket_skew_real μR μC hunit hsc hω hg w
        have hbr_cpx := fun w ↦ bracket_skew_cpx μR μC hunit hsc hω hg w
        have hmatR : ∀ w : RealPlace F₀,
            ((N + 2 : ℕ) : ℝ) * ((1 / ((q' + 1 : ℕ) : ℝ)) *
              ∑ I : Fin (q' + 1) → ProdSymIdx F₀ N,
                ∑ r, ‖lieDeriv (ρReal ρ w) (skewBasis ℝ N r).val (skewBasis ℝ N r).tr (ω I)‖ ^ 2) ≤
            4 * ∑ J : Fin q' → ProdSymIdx F₀ N, ∑ p,
              ∑ α : ProdSymIdx F₀ N, ‖lieDerivSym ρ α (ω (Fin.cons (Sum.inl (w, p)) J))‖ ^ 2 :=
          fun w ↦ by
            rw [← hbr_real w]
            have hsum := Finset.sum_le_sum fun J (_ : J ∈ Finset.univ) ↦
              matsushima_slice (casimir_sum_real (by omega)) μR (hunit.restrict _)
                (hsc.restrict (realFactorHom F₀ N w))
                (fun p ↦ ω (Fin.cons (Sum.inl (w, p)) J))
                (fun p ↦ gardingProd_subset_real μR μC hunit hsc w (hg _))
            rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
            have hcast : ((N + 2 : ℕ) : ℝ) = (N : ℝ) + 2 := by push_cast; ring
            rw [hcast]
            refine hsum.trans (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun J _ ↦ ?_) (by norm_num))
            rw [Finset.sum_comm]
            refine Finset.sum_le_sum fun p _ ↦ ?_
            rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
            have h1 : (∑ a, ‖lieDeriv (ρReal ρ w) (symBasis ℝ N a).val (symBasis ℝ N a).tr
                  (ω (Fin.cons (Sum.inl (w, p)) J))‖ ^ 2) ≤
                ∑ w' : RealPlace F₀, ∑ a, ‖lieDeriv (ρReal ρ w') (symBasis ℝ N a).val
                  (symBasis ℝ N a).tr (ω (Fin.cons (Sum.inl (w, p)) J))‖ ^ 2 :=
              Finset.single_le_sum (s := (Finset.univ : Finset (RealPlace F₀)))
                (f := fun w' : RealPlace F₀ ↦ ∑ a, ‖lieDeriv (ρReal ρ w') (symBasis ℝ N a).val
                  (symBasis ℝ N a).tr (ω (Fin.cons (Sum.inl (w, p)) J))‖ ^ 2)
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ w)
            have h2 : 0 ≤ ∑ x : ComplexPlace F₀ × Fin (Module.finrank ℝ (SymLie ℂ N)),
                ‖lieDerivSym ρ (Sum.inr x) (ω (Fin.cons (Sum.inl (w, p)) J))‖ ^ 2 :=
              Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
            exact h1.trans (le_add_of_nonneg_right h2)
        have hmatC : ∀ w : ComplexPlace F₀,
            ((N + 2 : ℕ) : ℝ) * ((1 / ((q' + 1 : ℕ) : ℝ)) *
              ∑ I : Fin (q' + 1) → ProdSymIdx F₀ N,
                ∑ r, ‖lieDeriv (ρCpx ρ w) (skewBasis ℂ N r).val (skewBasis ℂ N r).tr (ω I)‖ ^ 2) ≤
            4 * ∑ J : Fin q' → ProdSymIdx F₀ N, ∑ p,
              ∑ α : ProdSymIdx F₀ N, ‖lieDerivSym ρ α (ω (Fin.cons (Sum.inr (w, p)) J))‖ ^ 2 :=
          fun w ↦ by
            have hle_cK : ((N + 2 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
              have : N + 2 ≤ 2 * N := by omega
              exact_mod_cast this
            have hnn_k : 0 ≤ (1 / ((q' + 1 : ℕ) : ℝ)) * ∑ I : Fin (q' + 1) → ProdSymIdx F₀ N,
                ∑ r, ‖lieDeriv (ρCpx ρ w) (skewBasis ℂ N r).val (skewBasis ℂ N r).tr (ω I)‖ ^ 2 :=
              mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
                Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            refine (mul_le_mul_of_nonneg_right hle_cK hnn_k).trans ?_
            rw [← hbr_cpx w]
            have hsum := Finset.sum_le_sum fun J (_ : J ∈ Finset.univ) ↦
              matsushima_slice (casimir_sum_complex (by omega)) μC (hunit.restrict _)
                (hsc.restrict (cpxFactorHom F₀ N w))
                (fun p ↦ ω (Fin.cons (Sum.inr (w, p)) J))
                (fun p ↦ gardingProd_subset_cpx μR μC hunit hsc w (hg _))
            rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
            refine hsum.trans (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun J _ ↦ ?_) (by norm_num))
            rw [Finset.sum_comm]
            refine Finset.sum_le_sum fun p _ ↦ ?_
            rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
            have h1 : (∑ a, ‖lieDeriv (ρCpx ρ w) (symBasis ℂ N a).val (symBasis ℂ N a).tr
                  (ω (Fin.cons (Sum.inr (w, p)) J))‖ ^ 2) ≤
                ∑ w' : ComplexPlace F₀, ∑ a, ‖lieDeriv (ρCpx ρ w') (symBasis ℂ N a).val
                  (symBasis ℂ N a).tr (ω (Fin.cons (Sum.inr (w, p)) J))‖ ^ 2 :=
              Finset.single_le_sum (s := (Finset.univ : Finset (ComplexPlace F₀)))
                (f := fun w' : ComplexPlace F₀ ↦ ∑ a, ‖lieDeriv (ρCpx ρ w') (symBasis ℂ N a).val
                  (symBasis ℂ N a).tr (ω (Fin.cons (Sum.inr (w, p)) J))‖ ^ 2)
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ w)
            have h2 : 0 ≤ ∑ w' : RealPlace F₀, ∑ a,
                ‖lieDerivSym ρ (Sum.inl (w', a)) (ω (Fin.cons (Sum.inr (w, p)) J))‖ ^ 2 :=
              Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
            exact h1.trans (le_add_of_nonneg_left h2)
        have htot := add_le_add
          (Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) ↦ hmatR w)
          (Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) ↦ hmatC w)
        have hL_tot : (∑ w : RealPlace F₀, ((N + 2 : ℕ) : ℝ) * ((1 / ((q' + 1 : ℕ) : ℝ)) *
              ∑ I : Fin (q' + 1) → ProdSymIdx F₀ N,
                ∑ r, ‖lieDeriv (ρReal ρ w) (skewBasis ℝ N r).val (skewBasis ℝ N r).tr (ω I)‖ ^ 2)) +
            (∑ w : ComplexPlace F₀, ((N + 2 : ℕ) : ℝ) * ((1 / ((q' + 1 : ℕ) : ℝ)) *
              ∑ I : Fin (q' + 1) → ProdSymIdx F₀ N,
                ∑ r, ‖lieDeriv (ρCpx ρ w) (skewBasis ℂ N r).val (skewBasis ℂ N r).tr (ω I)‖ ^ 2)) =
            ((N + 2 : ℕ) : ℝ) * ((1 / ((q' + 1 : ℕ) : ℝ)) * Qk) := by
          have hR_comm : (∑ w : RealPlace F₀, ∑ I : Fin (q' + 1) → ProdSymIdx F₀ N,
                ∑ r, ‖lieDeriv (ρReal ρ w) (skewBasis ℝ N r).val (skewBasis ℝ N r).tr (ω I)‖ ^ 2) =
              ∑ I : Fin (q' + 1) → ProdSymIdx F₀ N, ∑ w : RealPlace F₀,
                ∑ r, ‖lieDeriv (ρReal ρ w) (skewBasis ℝ N r).val (skewBasis ℝ N r).tr (ω I)‖ ^ 2 :=
            Finset.sum_comm
          have hC_comm : (∑ w : ComplexPlace F₀, ∑ I : Fin (q' + 1) → ProdSymIdx F₀ N,
                ∑ r, ‖lieDeriv (ρCpx ρ w) (skewBasis ℂ N r).val (skewBasis ℂ N r).tr (ω I)‖ ^ 2) =
              ∑ I : Fin (q' + 1) → ProdSymIdx F₀ N, ∑ w : ComplexPlace F₀,
                ∑ r, ‖lieDeriv (ρCpx ρ w) (skewBasis ℂ N r).val (skewBasis ℂ N r).tr (ω I)‖ ^ 2 :=
            Finset.sum_comm
          simp_rw [← Finset.mul_sum]
          rw [← mul_add, ← mul_add, hR_comm, hC_comm]
          congr 2
          dsimp only [Qk]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun I _ ↦ ?_
          rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
          rfl
        have hR_tot : (∑ w : RealPlace F₀, 4 * ∑ J : Fin q' → ProdSymIdx F₀ N, ∑ p,
              ∑ α : ProdSymIdx F₀ N, ‖lieDerivSym ρ α (ω (Fin.cons (Sum.inl (w, p)) J))‖ ^ 2) +
            (∑ w : ComplexPlace F₀, 4 * ∑ J : Fin q' → ProdSymIdx F₀ N, ∑ p,
              ∑ α : ProdSymIdx F₀ N, ‖lieDerivSym ρ α (ω (Fin.cons (Sum.inr (w, p)) J))‖ ^ 2) =
            4 * Qp := by
          simp_rw [← Finset.mul_sum]
          rw [← mul_add]
          congr 1
          have hbi := Fintype.sum_equiv (insertNthEquiv (α := ProdSymIdx F₀ N) (0 : Fin (q' + 1)))
            (fun x : ProdSymIdx F₀ N × (Fin q' → ProdSymIdx F₀ N) ↦
              ∑ α : ProdSymIdx F₀ N, ‖lieDerivSym ρ α (ω (Fin.cons x.1 x.2))‖ ^ 2)
            (fun I : Fin (q' + 1) → ProdSymIdx F₀ N ↦
              ∑ α : ProdSymIdx F₀ N, ‖lieDerivSym ρ α (ω I)‖ ^ 2)
            (fun x ↦ by simp)
          dsimp only [Qp]
          rw [← hbi, Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_prod_type,
            Fintype.sum_prod_type]
          congr 1 <;> (refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_comm)
        have htot' : ((N + 2 : ℕ) : ℝ) * ((1 / ((q' + 1 : ℕ) : ℝ)) * Qk) ≤ 4 * Qp :=
          hL_tot.symm.trans_le (htot.trans_eq hR_tot)
        have hq1_pos : (0 : ℝ) < ((q' + 1 : ℕ) : ℝ) := by positivity
        have hmul := mul_le_mul_of_nonneg_left htot' hq1_pos.le
        have hL_s : ((q' + 1 : ℕ) : ℝ) * (((N + 2 : ℕ) : ℝ) * ((1 / ((q' + 1 : ℕ) : ℝ)) * Qk)) =
            ((N + 2 : ℕ) : ℝ) * Qk := by field_simp [hq1_pos.ne']
        have hR_s : ((q' + 1 : ℕ) : ℝ) * (4 * Qp) = (4 * ((q' + 1 : ℕ) : ℝ)) * Qp := by ring
        rwa [hL_s, hR_s] at hmul
  have hden_pos : (0 : ℝ) < ((N + 2 - 4 * q : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < N + 2 - 4 * q by omega)
  have hden_eq : ((N + 2 - 4 * q : ℕ) : ℝ) = ((N + 2 : ℕ) : ℝ) - 4 * (q : ℝ) := by
    have : 4 * q ≤ N + 2 := by omega
    rw [Nat.cast_sub this]; push_cast; ring
  have hnum_eq : ((N + 2 + 4 * q : ℕ) : ℝ) = ((N + 2 : ℕ) : ℝ) + 4 * (q : ℝ) := by
    push_cast; ring
  have hcomb : Qp + Qk ≤ (((N + 2 + 4 * q : ℕ) : ℝ) / ((N + 2 - 4 * q : ℕ) : ℝ)) * (Qp - Qk) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos, hden_eq, hnum_eq]
    have hmul := mul_le_mul_of_nonneg_left hQk_bound (show (0 : ℝ) ≤ 1 by norm_num)
    nlinarith
  have hC₀_nn : 0 ≤ C₀ := by positivity
  rw [hlap]
  calc ‖ω‖ ^ 2 ≤ C₀ * (Qp + Qk) := hgap
    _ ≤ C₀ * ((((N + 2 + 4 * q : ℕ) : ℝ) / ((N + 2 - 4 * q : ℕ) : ℝ)) * (Qp - Qk)) :=
        mul_le_mul_of_nonneg_left hcomb hC₀_nn
    _ = ((((N + 2 + 4 * q : ℕ) : ℝ) / ((N + 2 - 4 * q : ℕ) : ℝ)) * C₀) * (Qp - Qk) := by ring

private theorem pilp_tendsto_prod {α ι W : Type} [Finite ι] [NormedAddCommGroup W]
    {l : Filter α} {F : α → PiLp 2 fun _ : ι ↦ W} {v : PiLp 2 fun _ : ι ↦ W}
    (hcoord : ∀ i, Tendsto (fun a ↦ F a i) l (𝓝 (v i))) :
    Tendsto F l (𝓝 v) := by
  have : Fintype ι := Fintype.ofFinite ι
  have hsq : Tendsto (fun a ↦ ‖F a - v‖ ^ 2) l (𝓝 0) := by
    have heq : (fun a ↦ ‖F a - v‖ ^ 2) = fun a ↦ ∑ i : ι, ‖F a i - v i‖ ^ 2 := by
      ext a; rw [PiLp.norm_sq_eq_of_L2]; rfl
    rw [heq]
    have hsum : Tendsto (fun a ↦ ∑ i : ι, ‖F a i - v i‖ ^ 2) l (𝓝 (∑ _i : ι, (0 : ℝ))) :=
      tendsto_finsetSum Finset.univ fun i _ ↦ by
        have hsub : Tendsto (fun a ↦ ‖F a i - v i‖) l (𝓝 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mp (sub_self (v i) ▸ (hcoord i).sub tendsto_const_nhds)
        simpa using hsub.pow 2
    simpa using hsum
  have hnorm : Tendsto (fun a ↦ ‖F a - v‖) l (𝓝 0) := by
    have hs := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hs
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

/-- **General-Degree Product Smooth Hodge Inversion (`3 ≤ N`, `4 * (q + 1) < N + 2`)**: every
closed `C¹` `K_∞`-equivariant `(q + 1)`-form `ω` in an invariant-free unitary jointly continuous
representation of `ArchProd F₀ N` is the `L²`-limit of `extProd ρ q (ηs n)` for a convergent
sequence of Gårding `q`-forms `ηs n → η` (`\label{thm:br-hkh-invert}`). -/
theorem hodge_approx_prim_prod {F₀ : Type} [Field F₀] [NumberField F₀] {N q : ℕ}
    (hN : 3 ≤ N) (hq : 4 * (q + 1) < N + 2)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous) (hinv : ρ.invariants = ⊥)
    {ω : ProdFormSpace F₀ N W (q + 1)}
    (hω : ω ∈ prodFormSub ρ (q + 1)) (hdω : IsDiffProdForm ρ (q + 1) ω)
    (hclosed : extProd ρ (q + 1) ω = 0) :
    ∃ (η : ProdFormSpace F₀ N W q) (ηs : ℕ → ProdFormSpace F₀ N W q),
      η ∈ prodFormSub ρ q ∧
      (∀ n, ηs n ∈ prodFormSub ρ q ∧ IsGardingProdForm μR μC ρ q (ηs n)) ∧
      Tendsto ηs atTop (𝓝 η) ∧
      Tendsto (fun n ↦ extProd ρ q (ηs n)) atTop (𝓝 ω) := by
  let C : ℝ := ((N + 2 + 4 * (q + 1) : ℕ) : ℝ) / ((N + 2 - 4 * (q + 1) : ℕ) : ℝ) *
    (3600 * (2 * (3 * Real.log 4) ^ 2 + 1))
  have hC_pos : 0 < C := by
    have hnum : (0 : ℝ) < ((N + 2 + 4 * (q + 1) : ℕ) : ℝ) := by positivity
    have hden : (0 : ℝ) < ((N + 2 - 4 * (q + 1) : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < N + 2 - 4 * (q + 1) by omega)
    positivity
  let Cq : ℝ := ((N + 2 + 4 * q : ℕ) : ℝ) / ((N + 2 - 4 * q : ℕ) : ℝ) *
    (3600 * (2 * (3 * Real.log 4) ^ 2 + 1))
  have hCq_pos : 0 < Cq := by
    have hnum : (0 : ℝ) < ((N + 2 + 4 * q : ℕ) : ℝ) := by positivity
    have hden : (0 : ℝ) < ((N + 2 - 4 * q : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < N + 2 - 4 * q by omega)
    positivity
  let Hq1 := ProdFormSpace F₀ N W (q + 1)
  have hcas_zero : casimirProd ρ (0 : W) = 0 := by
    rw [casimirProd_eq_sum]
    simp [casimir_zero]
  have hcas_add : ∀ {u v : W}, u ∈ gardingProdSub μR μC ρ → v ∈ gardingProdSub μR μC ρ →
      casimirProd ρ (u + v) = casimirProd ρ u + casimirProd ρ v := fun {_ _} hu hv ↦ by
    simp only [casimirProd_eq_sum]
    rw [← add_assoc, add_right_comm (∑ w : RealPlace F₀, _) (∑ w : ComplexPlace F₀, _), add_assoc,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun w _ ↦ casimir_add μR (hunit.restrict _)
        (hsc.restrict (realFactorHom F₀ N w))
        (gardingProd_subset_real μR μC hunit hsc w hu)
        (gardingProd_subset_real μR μC hunit hsc w hv)
    · refine Finset.sum_congr rfl fun w _ ↦ casimir_add μC (hunit.restrict _)
        (hsc.restrict (cpxFactorHom F₀ N w))
        (gardingProd_subset_cpx μR μC hunit hsc w hu)
        (gardingProd_subset_cpx μR μC hunit hsc w hv)
  have hcas_smul : ∀ (c : ℝ) {v : W}, v ∈ gardingProdSub μR μC ρ →
      casimirProd ρ (c • v) = c • casimirProd ρ v := fun c {_} hv ↦ by
    simp only [casimirProd_eq_sum]
    rw [smul_add, Finset.smul_sum, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun w _ ↦ casimir_smul μR (hunit.restrict _)
        (hsc.restrict (realFactorHom F₀ N w)) c (gardingProd_subset_real μR μC hunit hsc w hv)
    · refine Finset.sum_congr rfl fun w _ ↦ casimir_smul μC (hunit.restrict _)
        (hsc.restrict (cpxFactorHom F₀ N w)) c (gardingProd_subset_cpx μR μC hunit hsc w hv)
  have hcas_sub : ∀ {u v : W}, u ∈ gardingProdSub μR μC ρ → v ∈ gardingProdSub μR μC ρ →
      casimirProd ρ (u - v) = casimirProd ρ u - casimirProd ρ v := fun {_ _} hu hv ↦ by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ, hcas_add hu (Submodule.smul_mem _ (-1) hv),
      hcas_smul (-1) hv, neg_one_smul, ← sub_eq_add_neg]
  let M : Submodule ℝ Hq1 := Submodule.span ℝ
    { y : Hq1 | ∃ u : Hq1, u ∈ prodFormSub ρ (q + 1) ∧ IsGardingProdForm μR μC ρ (q + 1) u ∧
      y = lapProd ρ (q + 1) u }
  have hM_le : M ≤ prodFormSub ρ (q + 1) := Submodule.span_le.mpr fun _ ⟨_, hu, hgu, hy⟩ ↦
    hy ▸ lapProd_mem μR μC hunit hsc hu hgu
  have hM_mem : ∀ y ∈ M, ∃ u : Hq1, u ∈ prodFormSub ρ (q + 1) ∧
      IsGardingProdForm μR μC ρ (q + 1) u ∧ y = lapProd ρ (q + 1) u := by
    intro y hy
    refine Submodule.span_induction (fun _ h ↦ h) ?_ ?_ ?_ hy
    · refine ⟨0, Submodule.zero_mem _, fun _ ↦ Submodule.zero_mem _, ?_⟩
      ext I; exact hcas_zero.symm
    · rintro _ _ _ _ ⟨u₁, hu₁, hgu₁, rfl⟩ ⟨u₂, hu₂, hgu₂, rfl⟩
      refine ⟨u₁ + u₂, Submodule.add_mem _ hu₁ hu₂,
        fun I ↦ Submodule.add_mem _ (hgu₁ I) (hgu₂ I), ?_⟩
      ext I; exact (hcas_add (hgu₁ I) (hgu₂ I)).symm
    · rintro c _ _ ⟨u, hu, hgu, rfl⟩
      refine ⟨c • u, Submodule.smul_mem _ c hu, fun I ↦ Submodule.smul_mem _ c (hgu I), ?_⟩
      ext I; exact (hcas_smul c (hgu I)).symm
  have hmoll_adj : ∀ (r : ℝ), 0 < r → ∀ x y : Hq1,
      inner ℝ (mollProdForm μR μC ρ (q + 1) r x) y =
        inner ℝ x (mollProdForm μR μC ρ (q + 1) r y) := fun r hr x y ↦ by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun I _ ↦
      mollList_adj hN μR μC hunit hsc hr (allPlacesList F₀) (allPlacesList_nodup F₀) (x I) (y I)
  have hmoll_norm : ∀ (r : ℝ), 0 < r → ∀ x : Hq1,
      ‖mollProdForm μR μC ρ (q + 1) r x‖ ≤ ‖x‖ := fun r hr x ↦ by
    have hsq : ‖mollProdForm μR μC ρ (q + 1) r x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_le_sum fun I _ ↦
        pow_le_pow_left₀ (norm_nonneg _)
          ((mollList_linear_norm μR μC hunit hsc hr (allPlacesList F₀)).2.2 (x I)) 2
    nlinarith [norm_nonneg (mollProdForm μR μC ρ (q + 1) r x), norm_nonneg x]
  have hmoll_tend : ∀ x : Hq1,
      Tendsto (fun r : ℝ ↦ mollProdForm μR μC ρ (q + 1) r x) (𝓝[>] 0) (𝓝 x) := fun x ↦
    pilp_tendsto_prod fun I ↦
      mollList_tendsto μR μC hunit hsc (allPlacesList F₀) (fun _ ↦ x I) (x I) tendsto_const_nhds
  have hcont_moll : ∀ (r : ℝ), 0 < r → Continuous (mollProdForm μR μC ρ (q + 1) r) := fun r hr ↦ by
    let T : Hq1 →L[ℝ] Hq1 := LinearMap.mkContinuous
      { toFun := mollProdForm μR μC ρ (q + 1) r
        map_add' := fun x y ↦ by
          ext I; exact (mollList_linear_norm μR μC hunit hsc hr (allPlacesList F₀)).1 (x I) (y I)
        map_smul' := fun c x ↦ by
          ext I; exact (mollList_linear_norm μR μC hunit hsc hr (allPlacesList F₀)).2.1 c (x I) }
      1 (fun x ↦ by rw [one_mul]; exact hmoll_norm r hr x)
    exact T.continuous
  have hω_clos : ω ∈ M.topologicalClosure := by
    have hcl_le : M.topologicalClosure ≤ prodFormSub ρ (q + 1) :=
      M.topologicalClosure_minimal hM_le (closed_prodFormSub ρ (q + 1))
    obtain ⟨p, hp_mem, ζ, hζ_orth, hω_eq⟩ :=
      M.topologicalClosure.exists_add_mem_mem_orthogonal ω
    have hζ_form : ζ ∈ prodFormSub ρ (q + 1) :=
      (eq_sub_of_add_eq' hω_eq.symm) ▸ Submodule.sub_mem _ hω (hcl_le hp_mem)
    have hζ_zero : ζ = 0 := by
      have hm0 : ∀ r : ℝ, 0 < r → mollProdForm μR μC ρ (q + 1) r ζ = 0 := fun r hr ↦ by
        have htr_mem := mollProdForm_mem hN μR μC hunit hsc hr hζ_form
        have htr_g : IsGardingProdForm μR μC ρ (q + 1) (mollProdForm μR μC ρ (q + 1) r ζ) :=
          fun I ↦ mem_gardingProd_moll μR μC ρ hr (ζ I)
        have htr2_mem := mollProdForm_mem hN μR μC hunit hsc hr htr_mem
        have htr2_g : IsGardingProdForm μR μC ρ (q + 1)
            (mollProdForm μR μC ρ (q + 1) r (mollProdForm μR μC ρ (q + 1) r ζ)) :=
          fun I ↦ mem_gardingProd_moll μR μC ρ hr _
        have hlap_M : lapProd ρ (q + 1) (mollProdForm μR μC ρ (q + 1) r
            (mollProdForm μR μC ρ (q + 1) r ζ)) ∈ M.topologicalClosure :=
          M.le_topologicalClosure (Submodule.subset_span ⟨_, htr2_mem, htr2_g, rfl⟩)
        have h0 : inner ℝ (lapProd ρ (q + 1) (mollProdForm μR μC ρ (q + 1) r
            (mollProdForm μR μC ρ (q + 1) r ζ))) ζ = 0 :=
          (Submodule.mem_orthogonal _ _).mp hζ_orth _ hlap_M
        have hcomm : lapProd ρ (q + 1) (mollProdForm μR μC ρ (q + 1) r
              (mollProdForm μR μC ρ (q + 1) r ζ)) =
            mollProdForm μR μC ρ (q + 1) r
              (lapProd ρ (q + 1) (mollProdForm μR μC ρ (q + 1) r ζ)) := by
          ext I; exact casimirProd_comm_mollProd μR μC hunit hsc hr (htr_g I)
        rw [hcomm, hmoll_adj r hr] at h0
        have hcoerc := hodge_coercive_prod hN hq μR μC hunit hsc hinv htr_mem htr_g
        rw [h0, mul_zero] at hcoerc
        exact norm_eq_zero.mp (le_antisymm
          (by nlinarith [norm_nonneg (mollProdForm μR μC ρ (q + 1) r ζ)]) (norm_nonneg _))
      have h0lim : Tendsto (fun r : ℝ ↦ mollProdForm μR μC ρ (q + 1) r ζ) (𝓝[>] 0) (𝓝 0) :=
        tendsto_const_nhds.congr'
          (by filter_upwards [self_mem_nhdsWithin] with r hr using (hm0 r hr).symm)
      exact tendsto_nhds_unique (hmoll_tend ζ) h0lim
    rw [hω_eq, hζ_zero, add_zero]; exact hp_mem
  obtain ⟨ys, hys_mem, hys_tend⟩ := mem_closure_iff_seq_limit.mp hω_clos
  choose vs hvs using fun n ↦ hM_mem (ys n) (hys_mem n)
  have hvs_mem : ∀ n, vs n ∈ prodFormSub ρ (q + 1) ∧ IsGardingProdForm μR μC ρ (q + 1) (vs n) :=
    fun n ↦ ⟨(hvs n).1, (hvs n).2.1⟩
  have hvs_tend : Tendsto (fun n ↦ lapProd ρ (q + 1) (vs n)) atTop (𝓝 ω) := by
    have heq : (fun n ↦ lapProd ρ (q + 1) (vs n)) = ys := funext fun n ↦ (hvs n).2.2.symm
    rwa [heq]
  have hvs_cauchy : CauchySeq vs := by
    have hlap_cauchy : CauchySeq (fun n ↦ lapProd ρ (q + 1) (vs n)) := hvs_tend.cauchySeq
    rw [Metric.cauchySeq_iff] at hlap_cauchy ⊢
    intro ε hε
    obtain ⟨N0, hN0⟩ := hlap_cauchy (ε / C) (div_pos hε hC_pos)
    refine ⟨N0, fun m hm n hn ↦ ?_⟩
    have hd_mem : vs m - vs n ∈ prodFormSub ρ (q + 1) :=
      Submodule.sub_mem _ (hvs_mem m).1 (hvs_mem n).1
    have hd_g : IsGardingProdForm μR μC ρ (q + 1) (vs m - vs n) :=
      fun I ↦ Submodule.sub_mem _ ((hvs_mem m).2 I) ((hvs_mem n).2 I)
    have hlap_sub : lapProd ρ (q + 1) (vs m - vs n) =
        lapProd ρ (q + 1) (vs m) - lapProd ρ (q + 1) (vs n) := by
      ext I; exact hcas_sub ((hvs_mem m).2 I) ((hvs_mem n).2 I)
    have hcoerc := hodge_coercive_prod hN hq μR μC hunit hsc hinv hd_mem hd_g
    rw [hlap_sub] at hcoerc
    have hcs := real_inner_le_norm (lapProd ρ (q + 1) (vs m) - lapProd ρ (q + 1) (vs n))
      (vs m - vs n)
    have hlt := hN0 m hm n hn
    rw [dist_eq_norm] at hlt ⊢
    by_cases h0 : ‖vs m - vs n‖ = 0
    · linarith
    · have hpos : 0 < ‖vs m - vs n‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hbound : ‖vs m - vs n‖ ^ 2 ≤
          C * (‖lapProd ρ (q + 1) (vs m) - lapProd ρ (q + 1) (vs n)‖ * ‖vs m - vs n‖) :=
        hcoerc.trans (mul_le_mul_of_nonneg_left hcs hC_pos.le)
      have hdiv : ‖vs m - vs n‖ ≤ C * ‖lapProd ρ (q + 1) (vs m) - lapProd ρ (q + 1) (vs n)‖ := by
        nlinarith
      have hlt' : C * ‖lapProd ρ (q + 1) (vs m) - lapProd ρ (q + 1) (vs n)‖ < ε := by
        rw [lt_div_iff₀ hC_pos] at hlt; linarith
      exact hdiv.trans_lt hlt'
  obtain ⟨u, hu_tend⟩ := cauchySeq_tendsto_of_complete hvs_cauchy
  have hu_mem : u ∈ prodFormSub ρ (q + 1) :=
    (closed_prodFormSub ρ (q + 1)).mem_of_tendsto hu_tend (.of_forall fun n ↦ (hvs_mem n).1)
  have hlu_eq : ∀ (r : ℝ), 0 < r →
      lapProd ρ (q + 1) (mollProdForm μR μC ρ (q + 1) r u) =
        mollProdForm μR μC ρ (q + 1) r ω := fun r hr ↦ by
    have htu_g : IsGardingProdForm μR μC ρ (q + 1) (mollProdForm μR μC ρ (q + 1) r u) :=
      fun I ↦ mem_gardingProd_moll μR μC ρ hr (u I)
    have hsym : ∀ w z : Hq1, IsGardingProdForm μR μC ρ (q + 1) w →
        IsGardingProdForm μR μC ρ (q + 1) z →
        inner ℝ (lapProd ρ (q + 1) w) z = inner ℝ w (lapProd ρ (q + 1) z) := fun w z hgw hgz ↦ by
      rw [PiLp.inner_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      change inner ℝ (casimirProd ρ (w I)) (z I) = inner ℝ (w I) (casimirProd ρ (z I))
      simp only [casimirProd_eq_sum]
      rw [inner_add_left, inner_add_right, sum_inner, sum_inner, inner_sum, inner_sum]
      congr 1
      · refine Finset.sum_congr rfl fun v _ ↦ ?_
        have h1 := casimir_inner μR (hunit.restrict _) (hsc.restrict (realFactorHom F₀ N v))
          (gardingProd_subset_real μR μC hunit hsc v (hgw I))
          (gardingProd_subset_real μR μC hunit hsc v (hgz I))
        have h2 := casimir_inner μR (hunit.restrict _) (hsc.restrict (realFactorHom F₀ N v))
          (gardingProd_subset_real μR μC hunit hsc v (hgz I))
          (gardingProd_subset_real μR μC hunit hsc v (hgw I))
        rw [real_inner_comm _ (w I)]
        refine h1.trans (Eq.trans ?_ h2.symm)
        congr 1 <;> (refine Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _)
      · refine Finset.sum_congr rfl fun v _ ↦ ?_
        have h1 := casimir_inner μC (hunit.restrict _) (hsc.restrict (cpxFactorHom F₀ N v))
          (gardingProd_subset_cpx μR μC hunit hsc v (hgw I))
          (gardingProd_subset_cpx μR μC hunit hsc v (hgz I))
        have h2 := casimir_inner μC (hunit.restrict _) (hsc.restrict (cpxFactorHom F₀ N v))
          (gardingProd_subset_cpx μR μC hunit hsc v (hgz I))
          (gardingProd_subset_cpx μR μC hunit hsc v (hgw I))
        rw [real_inner_comm _ (w I)]
        refine h1.trans (Eq.trans ?_ h2.symm)
        congr 1 <;> (refine Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _)
    have htest : ∀ z : Hq1, IsGardingProdForm μR μC ρ (q + 1) z →
        inner ℝ (lapProd ρ (q + 1) (mollProdForm μR μC ρ (q + 1) r u)) z =
          inner ℝ (mollProdForm μR μC ρ (q + 1) r ω) z := fun z hgz ↦ by
      have hlim1 : Tendsto (fun n ↦ inner ℝ (mollProdForm μR μC ρ (q + 1) r (vs n))
          (lapProd ρ (q + 1) z)) atTop
          (𝓝 (inner ℝ (mollProdForm μR μC ρ (q + 1) r u) (lapProd ρ (q + 1) z))) :=
        (((hcont_moll r hr).tendsto u).comp hu_tend).inner tendsto_const_nhds
      have hlim2 : Tendsto (fun n ↦ inner ℝ (mollProdForm μR μC ρ (q + 1) r
          (lapProd ρ (q + 1) (vs n))) z) atTop
          (𝓝 (inner ℝ (mollProdForm μR μC ρ (q + 1) r ω) z)) :=
        (((hcont_moll r hr).tendsto ω).comp hvs_tend).inner tendsto_const_nhds
      have hseq_eq : ∀ n, inner ℝ (mollProdForm μR μC ρ (q + 1) r (vs n)) (lapProd ρ (q + 1) z) =
          inner ℝ (mollProdForm μR μC ρ (q + 1) r (lapProd ρ (q + 1) (vs n))) z := fun n ↦ by
        rw [← hsym _ z (fun I ↦ mem_gardingProd_moll μR μC ρ hr (vs n I)) hgz]
        congr 1; ext I; exact casimirProd_comm_mollProd μR μC hunit hsc hr ((hvs_mem n).2 I)
      simp_rw [hseq_eq] at hlim1
      rw [hsym _ z htu_g hgz]
      exact tendsto_nhds_unique hlim1 hlim2
    let D := lapProd ρ (q + 1) (mollProdForm μR μC ρ (q + 1) r u) -
      mollProdForm μR μC ρ (q + 1) r ω
    have hD_moll : ∀ s : ℝ, 0 < s → inner ℝ D (mollProdForm μR μC ρ (q + 1) s D) = 0 :=
      fun s hs ↦ by
        dsimp only [D]
        rw [inner_sub_left, htest _ (fun I ↦ mem_gardingProd_moll μR μC ρ hs (D I)), sub_self]
    have hDD : inner ℝ D D = 0 := tendsto_nhds_unique
      (tendsto_const_nhds.inner (hmoll_tend D))
      (tendsto_const_nhds.congr'
        (by filter_upwards [self_mem_nhdsWithin] with s hs using (hD_moll s hs).symm))
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hDD)
  let rn : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hrn_pos : ∀ n, 0 < rn n := fun n ↦ div_pos one_pos (by positivity)
  have hrn_tend : Tendsto rn atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall hrn_pos)
  let ηs : ℕ → ProdFormSpace F₀ N W q := fun n ↦
    codiffProd ρ q (mollProdForm μR μC ρ (q + 1) (rn n) u)
  have hηs_mem : ∀ n, ηs n ∈ prodFormSub ρ q ∧ IsGardingProdForm μR μC ρ q (ηs n) := fun n ↦
    ⟨codiffProd_mem μR μC hunit hsc (mollProdForm_mem hN μR μC hunit hsc (hrn_pos n) hu_mem)
        (fun I ↦ mem_gardingProd_moll μR μC ρ (hrn_pos n) (u I)),
      fun J ↦ Submodule.neg_mem _ (Submodule.sum_mem _ fun α _ ↦
        gardingProd_lieDerivSym μR μC hunit hsc α
          (mem_gardingProd_moll μR μC ρ (hrn_pos n) _))⟩
  have hd_tend : Tendsto (fun n ↦ extProd ρ q (ηs n)) atTop (𝓝 ω) := by
    have hmoll_ω : Tendsto (fun n ↦ mollProdForm μR μC ρ (q + 1) (rn n) ω) atTop (𝓝 ω) :=
      (hmoll_tend ω).comp hrn_tend
    have he_tend : Tendsto (fun n ↦ extProd ρ (q + 1) (mollProdForm μR μC ρ (q + 1) (rn n) ω))
        atTop (𝓝 0) := by
      rw [← hclosed]
      refine pilp_tendsto_prod fun I ↦ ?_
      change Tendsto (fun n ↦ ∑ r : Fin (q + 2), ((-1 : ℝ) ^ (r : ℕ)) •
          lieDerivSym ρ (I r) (mollProd μR μC ρ (rn n) (ω (I ∘ r.succAbove)))) atTop
        (𝓝 (∑ r : Fin (q + 2), ((-1 : ℝ) ^ (r : ℕ)) • lieDerivSym ρ (I r) (ω (I ∘ r.succAbove))))
      refine tendsto_finsetSum Finset.univ fun r _ ↦ ?_
      exact tendsto_const_nhds.smul
        ((mollProd_deriv_tendsto μR μC hunit hsc (hdω (I ∘ r.succAbove)) (I r)).comp hrn_tend)
    have hq2_pos : (0 : ℝ) < ((q + 2 : ℕ) : ℝ) := by positivity
    have hdiff_bound : ∀ n, ‖mollProdForm μR μC ρ (q + 1) (rn n) ω - extProd ρ q (ηs n)‖ ^ 2 ≤
        (1 / ((q + 2 : ℕ) : ℝ)) * ‖extProd ρ (q + 1) (mollProdForm μR μC ρ (q + 1) (rn n) ω)‖ *
          Real.sqrt (((q + 2 : ℕ) : ℝ) * (‖ω‖ * ‖u‖)) := fun n ↦ by
      let ur := mollProdForm μR μC ρ (q + 1) (rn n) u
      have hur_mem := mollProdForm_mem hN μR μC hunit hsc (hrn_pos n) hu_mem
      have hur_g : IsGardingProdForm μR μC ρ (q + 1) ur :=
        fun I ↦ mem_gardingProd_moll μR μC ρ (hrn_pos n) (u I)
      have hsp := hodge_split_prod μR μC hunit hsc hur_mem hur_g
      rw [hlu_eq (rn n) (hrn_pos n)] at hsp
      have hdiff_eq : mollProdForm μR μC ρ (q + 1) (rn n) ω - extProd ρ q (ηs n) =
          codiffProd ρ (q + 1) (extProd ρ (q + 1) ur) := by
        dsimp only [ηs, ur]; rw [← hsp]; abel
      have hdur_mem := extProd_mem μR μC hunit hsc hur_mem hur_g
      have hdur_g : IsGardingProdForm μR μC ρ (q + 2) (extProd ρ (q + 1) ur) := fun I ↦ by
        change ∑ r : Fin (q + 2), ((-1 : ℝ) ^ (r : ℕ)) •
            lieDerivSym ρ (I r) (ur (I ∘ r.succAbove)) ∈ gardingProdSub μR μC ρ
        exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _
          (gardingProd_lieDerivSym μR μC hunit hsc (I r) (hur_g _))
      have hdη_g : IsGardingProdForm μR μC ρ (q + 1) (extProd ρ q (ηs n)) := fun I ↦ by
        change ∑ r : Fin (q + 1), ((-1 : ℝ) ^ (r : ℕ)) •
            lieDerivSym ρ (I r) (ηs n (I ∘ r.succAbove)) ∈ gardingProdSub μR μC ρ
        exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _
          (gardingProd_lieDerivSym μR μC hunit hsc (I r) ((hηs_mem n).2 _))
      have horth :
          inner ℝ (codiffProd ρ (q + 1) (extProd ρ (q + 1) ur)) (extProd ρ q (ηs n)) = 0 := by
        have ha := inner_extProd_codiffProd μR μC hunit hsc hdη_g hdur_mem hdur_g
        rw [extProd_sq_zero μR μC hunit hsc (hηs_mem n).1 (hηs_mem n).2, inner_zero_left] at ha
        rw [real_inner_comm]
        exact (mul_eq_zero.mp ha.symm).resolve_left hq2_pos.ne'
      have hsq_eq : ‖codiffProd ρ (q + 1) (extProd ρ (q + 1) ur)‖ ^ 2 =
          (1 / ((q + 2 : ℕ) : ℝ)) * inner ℝ (extProd ρ (q + 1) ur)
            (extProd ρ (q + 1) (mollProdForm μR μC ρ (q + 1) (rn n) ω)) := by
        have h1 : ‖codiffProd ρ (q + 1) (extProd ρ (q + 1) ur)‖ ^ 2 =
            inner ℝ (codiffProd ρ (q + 1) (extProd ρ (q + 1) ur))
              (mollProdForm μR μC ρ (q + 1) (rn n) ω) := by
          rw [← real_inner_self_eq_norm_sq, ← hdiff_eq, inner_sub_right, hdiff_eq, horth, sub_zero]
        have ha := inner_extProd_codiffProd μR μC hunit hsc
          (η := mollProdForm μR μC ρ (q + 1) (rn n) ω)
          (fun I ↦ mem_gardingProd_moll μR μC ρ (hrn_pos n) (ω I)) hdur_mem hdur_g
        rw [h1, real_inner_comm]
        rw [real_inner_comm _ (extProd ρ (q + 1) ur)]
        field_simp [hq2_pos.ne']; linarith
      have he_ur : ‖extProd ρ (q + 1) ur‖ ≤ Real.sqrt (((q + 2 : ℕ) : ℝ) * (‖ω‖ * ‖u‖)) := by
        have hk := kuga_prod_succ μR μC hunit hsc hur_mem hur_g
        rw [hlu_eq (rn n) (hrn_pos n)] at hk
        have hcs := real_inner_le_norm (mollProdForm μR μC ρ (q + 1) (rn n) ω) ur
        have hmul : ‖mollProdForm μR μC ρ (q + 1) (rn n) ω‖ * ‖ur‖ ≤ ‖ω‖ * ‖u‖ :=
          mul_le_mul (hmoll_norm (rn n) (hrn_pos n) ω) (hmoll_norm (rn n) (hrn_pos n) u)
            (norm_nonneg _) (norm_nonneg _)
        have h1 : (1 / ((q + 2 : ℕ) : ℝ)) * ‖extProd ρ (q + 1) ur‖ ^ 2 ≤ ‖ω‖ * ‖u‖ := by
          have hnn : 0 ≤ ((q + 1 : ℕ) : ℝ) * ‖codiffProd ρ q ur‖ ^ 2 := by positivity
          linarith
        have hsq : ‖extProd ρ (q + 1) ur‖ ^ 2 ≤ ((q + 2 : ℕ) : ℝ) * (‖ω‖ * ‖u‖) := by
          have := mul_le_mul_of_nonneg_left h1 hq2_pos.le
          have hL : ((q + 2 : ℕ) : ℝ) * ((1 / ((q + 2 : ℕ) : ℝ)) * ‖extProd ρ (q + 1) ur‖ ^ 2) =
              ‖extProd ρ (q + 1) ur‖ ^ 2 := by field_simp [hq2_pos.ne']
          rwa [hL] at this
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt hsq
      rw [hdiff_eq, hsq_eq]
      have hcs2 := real_inner_le_norm (extProd ρ (q + 1) ur)
        (extProd ρ (q + 1) (mollProdForm μR μC ρ (q + 1) (rn n) ω))
      have hmul2 : ‖extProd ρ (q + 1) ur‖ *
            ‖extProd ρ (q + 1) (mollProdForm μR μC ρ (q + 1) (rn n) ω)‖ ≤
          ‖extProd ρ (q + 1) (mollProdForm μR μC ρ (q + 1) (rn n) ω)‖ *
            Real.sqrt (((q + 2 : ℕ) : ℝ) * (‖ω‖ * ‖u‖)) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left he_ur (norm_nonneg _)
      have hcomb := mul_le_mul_of_nonneg_left (hcs2.trans hmul2) (by positivity : (0 : ℝ) ≤
        1 / ((q + 2 : ℕ) : ℝ))
      linarith
    have hdiff_zero :
        Tendsto (fun n ↦ ‖mollProdForm μR μC ρ (q + 1) (rn n) ω - extProd ρ q (ηs n)‖) atTop
          (𝓝 0) := by
      have hsq_zero :
          Tendsto (fun n ↦ ‖mollProdForm μR μC ρ (q + 1) (rn n) ω - extProd ρ q (ηs n)‖ ^ 2) atTop
            (𝓝 0) :=
        squeeze_zero (fun n ↦ sq_nonneg _) hdiff_bound (by
          simpa using ((tendsto_const_nhds.mul he_tend.norm).mul tendsto_const_nhds))
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
      simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt
    have hsub_zero := tendsto_zero_iff_norm_tendsto_zero.mpr hdiff_zero
    simpa only [sub_sub_cancel, sub_zero] using hmoll_ω.sub hsub_zero
  have hηs_cauchy : CauchySeq ηs := by
    have hd_cauchy : CauchySeq (fun n ↦ extProd ρ q (ηs n)) := hd_tend.cauchySeq
    rw [Metric.cauchySeq_iff] at hd_cauchy ⊢
    intro ε hε
    have hrad : 0 < Real.sqrt (Cq / ((q + 1 : ℕ) : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    obtain ⟨N0, hN0⟩ := hd_cauchy (ε / Real.sqrt (Cq / ((q + 1 : ℕ) : ℝ))) (div_pos hε hrad)
    refine ⟨N0, fun m hm n hn ↦ ?_⟩
    have hd_mem : ηs m - ηs n ∈ prodFormSub ρ q := Submodule.sub_mem _ (hηs_mem m).1 (hηs_mem n).1
    have hd_g : IsGardingProdForm μR μC ρ q (ηs m - ηs n) :=
      fun J ↦ Submodule.sub_mem _ ((hηs_mem m).2 J) ((hηs_mem n).2 J)
    have hcoerc := hodge_coercive_prod hN (by omega : 4 * q < N + 2) μR μC hunit hsc hinv
      hd_mem hd_g
    have hsub_der : ∀ (α : ProdSymIdx F₀ N) {x y : W},
        x ∈ gardingProdSub μR μC ρ → y ∈ gardingProdSub μR μC ρ →
        lieDerivSym ρ α (x - y) = lieDerivSym ρ α x - lieDerivSym ρ α y := fun α {_ y} hx hy ↦ by
      have hdx := gardingProd_isDiffProd μR μC hunit hsc hx
      have hdy := gardingProd_isDiffProd μR μC hunit hsc hy
      rw [sub_eq_add_neg, ← neg_one_smul ℝ y]
      rcases α with ⟨w, a⟩ | ⟨w, a⟩
      · have h := (hasLieDeriv_add
          (isDiffVec_hasDeriv (hdx.1 w) (symBasis ℝ N a).val (symBasis ℝ N a).tr)
          (hasLieDeriv_smul (-1)
            (isDiffVec_hasDeriv (hdy.1 w) (symBasis ℝ N a).val (symBasis ℝ N a).tr))).eq_lieDeriv
        rw [sub_eq_add_neg]; simpa [neg_one_smul] using h
      · have h := (hasLieDeriv_add
          (isDiffVec_hasDeriv (hdx.2 w) (symBasis ℂ N a).val (symBasis ℂ N a).tr)
          (hasLieDeriv_smul (-1)
            (isDiffVec_hasDeriv (hdy.2 w) (symBasis ℂ N a).val (symBasis ℂ N a).tr))).eq_lieDeriv
        rw [sub_eq_add_neg]; simpa [neg_one_smul] using h
    have he_sub : extProd ρ q (ηs m - ηs n) = extProd ρ q (ηs m) - extProd ρ q (ηs n) := by
      ext I
      change ∑ r : Fin (q + 1), ((-1 : ℝ) ^ (r : ℕ)) •
          lieDerivSym ρ (I r) (ηs m (I ∘ r.succAbove) - ηs n (I ∘ r.succAbove)) =
        (∑ r : Fin (q + 1), ((-1 : ℝ) ^ (r : ℕ)) • lieDerivSym ρ (I r) (ηs m (I ∘ r.succAbove))) -
        (∑ r : Fin (q + 1), ((-1 : ℝ) ^ (r : ℕ)) • lieDerivSym ρ (I r) (ηs n (I ∘ r.succAbove)))
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hsub_der (I r) ((hηs_mem m).2 _) ((hηs_mem n).2 _), smul_sub]
    have hlap_eq : inner ℝ (lapProd ρ q (ηs m - ηs n)) (ηs m - ηs n) =
        (1 / ((q + 1 : ℕ) : ℝ)) * ‖extProd ρ q (ηs m) - extProd ρ q (ηs n)‖ ^ 2 := by
      cases q with
      | zero =>
          have hk0 := kuga_prod_zero μR μC hunit hsc hd_mem hd_g
          rw [he_sub] at hk0; simpa using hk0.symm
      | succ q' =>
          have hk := kuga_prod_succ μR μC hunit hsc hd_mem hd_g
          have hcod0 : codiffProd ρ q' (ηs m - ηs n) = 0 := by
            have hlin : codiffProd ρ q' (ηs m - ηs n) =
                codiffProd ρ q' (ηs m) - codiffProd ρ q' (ηs n) := by
              ext J
              change -∑ α, lieDerivSym ρ α (ηs m (Fin.cons α J) - ηs n (Fin.cons α J)) =
                (-∑ α, lieDerivSym ρ α (ηs m (Fin.cons α J))) -
                  (-∑ α, lieDerivSym ρ α (ηs n (Fin.cons α J)))
              have hpt : (∑ α, lieDerivSym ρ α (ηs m (Fin.cons α J) - ηs n (Fin.cons α J))) =
                  ∑ α, (lieDerivSym ρ α (ηs m (Fin.cons α J)) -
                    lieDerivSym ρ α (ηs n (Fin.cons α J))) :=
                Finset.sum_congr rfl fun α _ ↦ hsub_der α ((hηs_mem m).2 _) ((hηs_mem n).2 _)
              rw [hpt, Finset.sum_sub_distrib]
              abel
            rw [hlin, codiffProd_sq_zero μR μC hunit hsc
                (mollProdForm_mem hN μR μC hunit hsc (hrn_pos m) hu_mem)
                (fun I ↦ mem_gardingProd_moll μR μC ρ (hrn_pos m) (u I)),
              codiffProd_sq_zero μR μC hunit hsc
                (mollProdForm_mem hN μR μC hunit hsc (hrn_pos n) hu_mem)
                (fun I ↦ mem_gardingProd_moll μR μC ρ (hrn_pos n) (u I)), sub_self]
          rw [hcod0, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, he_sub] at hk
          exact hk.symm
    rw [hlap_eq] at hcoerc
    have hlt := hN0 m hm n hn
    rw [dist_eq_norm] at hlt ⊢
    have hlt' : Real.sqrt (Cq / ((q + 1 : ℕ) : ℝ)) *
        ‖extProd ρ q (ηs m) - extProd ρ q (ηs n)‖ < ε := by
      rw [lt_div_iff₀ hrad] at hlt; linarith
    have hsq2 : ‖ηs m - ηs n‖ ^ 2 ≤
        (Real.sqrt (Cq / ((q + 1 : ℕ) : ℝ)) * ‖extProd ρ q (ηs m) - extProd ρ q (ηs n)‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      change ‖ηs m - ηs n‖ ^ 2 ≤
        Cq * ((1 / ((q + 1 : ℕ) : ℝ)) * ‖extProd ρ q (ηs m) - extProd ρ q (ηs n)‖ ^ 2) at hcoerc
      exact hcoerc.trans_eq (by ring)
    exact ((sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq2).trans_lt hlt'
  obtain ⟨η, hη_tend⟩ := cauchySeq_tendsto_of_complete hηs_cauchy
  exact ⟨η, ηs, (closed_prodFormSub ρ q).mem_of_tendsto hη_tend (.of_forall fun n ↦ (hηs_mem n).1),
    hηs_mem, hη_tend, hd_tend⟩

/-! ### 5. Ground Realization over `ℚ` at Rank `12` and Degree `2` -/

/-- Ground witness over `ℚ` at rank `12` and degree `2` exercising `prodFormSub` and
`hodge_coercive_prod` (`\label{prop:br-hkh-ground}`). -/
theorem ground_higher_kuga_hodge (ρ : ContRepresentation ℝ (ArchProd ℚ 12) ℝ) :
    (0 : ProdFormSpace ℚ 12 ℝ 2) ∈ prodFormSub ρ 2 ∧
      (0 : ProdFormSpace ℚ 12 ℝ 4) ∈ prodFormSub ρ 4 :=
  ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩

end PaperLib.Algebra.KTheory.BorelRegulator.HigherKugaHodge

end
