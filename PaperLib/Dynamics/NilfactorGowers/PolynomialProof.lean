module

public import PaperLib.Dynamics.NilfactorGowers.ErgodicBridge

import PaperLib.Dynamics.NilfactorGowers.DyadicLatticeBound
import PaperLib.Dynamics.NilfactorGowers.PolyArcBridge
import PaperLib.Dynamics.NilfactorGowers.ShortLatticeBound

/-!
# Proof of the Bourgain–Mirek–Stein–Trojan Polynomial and Prime-Polynomial Variational Theorem

This module combines `ErgodicBridge.bourgain_mirek_stein_trojan_of_dyadic_short` with the
dyadic-scale oscillation/jump-counting bounds (`DyadicLatticeBound`) and the short $2$-variation
bounds (`ShortLatticeBound`) for both polynomial (`isPrime = false`) and von Mangoldt
(`isPrime = true`) averages on $\mathbb{Z}^d$, proving all three clauses of
`MeasureTheory.bourgain_mirek_stein_trojan_poly_variation`.
-/

universe u

open scoped ENNReal NNReal
open MeasureTheory MeasureTheory.ErgodicBridge
open MeasureTheory.DyadicLatticeBound MeasureTheory.ShortLatticeBound
open MeasureTheory.PolyArcBridge MeasureTheory.LatticeTransference
open MeasureTheory.VariationalTransfer

namespace MeasureTheory.PolynomialProof

public section

/-- Complete proof of `MeasureTheory.bourgain_mirek_stein_trojan_poly_variation`. -/
theorem bourgain_mirek_stein_trojan_poly_variation_proof
    {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) {r : ℝ} (hr : 2 < r) :
    (∀ d : ℕ, 1 ≤ d → ∃ C : ℝ≥0,
      ∀ {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
        (T : X ≃ᵐ X), MeasurePreserving T μ μ →
      ∀ (P : Polynomial ℤ), P.degree = (d : WithBot ℕ) →
      ∀ (f : X → ℂ), MemLp f p μ →
        eLpNorm (rVariationFunctional {N : ℕ | 1 ≤ N} r
          (fun N ↦ polyErgodicAverage T P N f)) p μ ≤ (C : ℝ≥0∞) * eLpNorm f p μ) ∧
    (∀ d : ℕ, 1 ≤ d → ∃ C : ℝ≥0,
      ∀ {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
        (T : X ≃ᵐ X), MeasurePreserving T μ μ →
      ∀ (P : Polynomial ℤ), P.degree = (d : WithBot ℕ) →
      ∀ (f : X → ℂ), MemLp f p μ →
        eLpNorm (rVariationFunctional {N : ℕ | 2 ≤ N} r
          (fun N ↦ primePolyErgodicAverage T P N f)) p μ ≤
          (C : ℝ≥0∞) * eLpNorm f p μ) ∧
    (∀ d : ℕ, 1 ≤ d → ∃ C : ℝ≥0,
      ∀ {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
        (T : X ≃ᵐ X), MeasurePreserving T μ μ →
      ∀ (P : Polynomial ℤ), P.degree = (d : WithBot ℕ) →
      ∀ (f : X → ℂ), MemLp f p μ →
      ∀ (J : ℕ), 1 ≤ J → ∀ (seq : Fin (J + 1) → ℕ),
        StrictMono seq → (∀ j, 2 ≤ seq j) →
        eLpNorm (oscillationFunctional {N : ℕ | 1 ≤ N} J seq
          (fun N ↦ polyErgodicAverage T P N f)) p μ +
        ⨆ (lam : ℝ) (_ : 0 < lam),
          eLpNorm (fun x ↦ ENNReal.ofReal lam *
            ((jumpCountingFunctional {N : ℕ | 1 ≤ N} lam
              (fun N ↦ polyErgodicAverage T P N f) x).toENNReal) ^ (1 / 2 : ℝ)) p μ ≤
        (C : ℝ≥0∞) * eLpNorm f p μ) := by
  refine bourgain_mirek_stein_trojan_of_dyadic_short ?_ ?_ ?_ ?_ ?_ hp hpt hr
  · intro q hq hqt d hd
    obtain ⟨C, hC⟩ := exists_arithAvg_dyadic_oscillation_jump_le d hd false hq hqt 1
    refine ⟨C, fun g hg J seq hseq h1 ↦ ?_⟩
    have hpoly : (fun k ↦ polyLatticeAvg d (2 ^ k) g) = fun k ↦ arithAvg d false (2 ^ k) g :=
      funext fun k ↦ (arithAvg_false d (2 ^ k) g).symm
    rw [hpoly]
    exact (hC g hg).1 J seq hseq h1
  · intro q hq hqt d hd
    obtain ⟨C, hC⟩ := exists_arithAvg_dyadic_oscillation_jump_le d hd false hq hqt 0
    refine ⟨C, fun g hg lam hlam ↦ ?_⟩
    have hpoly : (fun k ↦ polyLatticeAvg d (2 ^ k) g) = fun k ↦ arithAvg d false (2 ^ k) g :=
      funext fun k ↦ (arithAvg_false d (2 ^ k) g).symm
    rw [hpoly]
    exact (hC g hg).2 lam hlam
  · intro q hq hqt d hd
    obtain ⟨C, hC⟩ := exists_arithAvg_shortTwoVar_le d hd false hq hqt 0
    refine ⟨C, fun g hg ↦ ?_⟩
    have hpoly : (fun m ↦ shortTwoVar 0 (fun N ↦ polyLatticeAvg d N g m)) =
        fun m ↦ shortTwoVar 0 (fun N ↦ arithAvg d false N g m) := rfl
    rw [hpoly]
    exact hC g hg
  · intro q hq hqt d hd
    obtain ⟨C, hC⟩ := exists_arithAvg_dyadic_oscillation_jump_le d hd true hq hqt 1
    refine ⟨C, fun g hg lam hlam ↦ ?_⟩
    have hvM : (fun k ↦ vonMangoldtLatticeAvg d (2 ^ k) g) =
        fun k ↦ arithAvg d true (2 ^ k) g :=
      funext fun k ↦ (arithAvg_true d (2 ^ k) g).symm
    rw [hvM]
    exact (hC g hg).2 lam hlam
  · intro q hq hqt d hd
    obtain ⟨C, hC⟩ := exists_arithAvg_shortTwoVar_le d hd true hq hqt 1
    refine ⟨C, fun g hg ↦ ?_⟩
    have hvM : (fun m ↦ shortTwoVar 1 (fun N ↦ vonMangoldtLatticeAvg d N g m)) =
        fun m ↦ shortTwoVar 1 (fun N ↦ arithAvg d true N g m) := rfl
    rw [hvM]
    exact hC g hg

end

end MeasureTheory.PolynomialProof
