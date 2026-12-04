/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
public import PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceSiegelDomain
public import PaperLib.Algebra.KTheory.VoronoiTorsion.VoronoiStarNerve

import all PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
import all PaperLib.Algebra.KTheory.VoronoiTorsion.VoronoiStarNerve
import PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
import PaperLib.Algebra.KTheory.GarlandSiegel.SiegelShellMoment
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import PaperLib.Algebra.KTheory.GarlandSiegel.ExactTorsionTrace
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Cross-Place Siegel Ratio Bounds, Split Congruence Product, and Ryshkov Cone Bridge

Develops three geometric bridges connecting congruence Siegel domains and Voronoï star nerves:

1. **Cross-Place Balanced Ratio Bounds (`balSiegel_ratio_le`, `fundDom_ratio_le`)**:
   bounds `‖g_σ‖ * ‖g_τ⁻¹‖ ≤ C · (1 + archEnv g)` across arbitrary archimedean places `σ, τ` using
   the shared balanced diagonal parameter on `BalSiegel`.
2. **Split Finite-Index Level-`3` Congruence Product (`CongProdGroup F₀ N`)**:
   embeds `congElem F₀ N × unitCongThree F₀` injectively into `congThreeKer F₀ N` with finite
   index (`5 ≤ N`), yielding a free action on `VoronoiFace F₀ N` with finitely many orbits.
3. **Equivariant `ArchHermSpace ≃L[ℝ] hermSubspace` Bridge (`archHermToRyshkov`)**:
   identifies the real/complex Hermitian product `ArchHermSpace F₀ N` with `hermSubspace F₀ N`
   equivariantly for `SL_N(𝓞 F₀)` and maps `ArchPosCone F₀ N` onto `archCone F₀ N`.
-/

public noncomputable section

open Filter Function IsDedekindDomain Matrix MeasureTheory Module NumberField Set Submodule
open Topology
open PaperLib.AlgebraicKTheory.SimplicialPoset
open PaperLib.NumberTheory.Iwasawa.VoronoiCellTorsion.PerfectFormCone
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.ArchimedeanTraceCone
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.HermiteOrbitBound
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.MinkowskiTorsionCap
open PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
open PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open PaperLib.Algebra.KTheory.GarlandSiegel.ArithmeticFiniteGen
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceRootLift
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceSiegelDomain
open PaperLib.Algebra.KTheory.GarlandSiegel.ExactTorsionTrace
open PaperLib.Algebra.KTheory.GarlandSiegel.ProjectiveHaarBox
open PaperLib.Algebra.KTheory.GarlandSiegel.SiegelShellMoment
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
open PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
open PaperLib.Algebra.KTheory.VoronoiTorsion.RyshkovConeSpace
open PaperLib.Algebra.KTheory.VoronoiTorsion.VoronoiStarNerve
open scoped BigOperators ComplexOrder ENNReal Matrix MatrixGroups NNReal NumberField Pointwise
open scoped RealInnerProductSpace
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open scoped PaperLib.Algebra.KTheory.VoronoiTorsion.RyshkovConeSpace

namespace PaperLib.Algebra.KTheory.BorelRegulator.CongruenceVoronoiBridge

/-! ### 1. Cross-Place Balanced Matrix-Norm Ratio Bounds -/

private theorem iwasawa_matNorm_bounds {𝕜 : Type*} [RCLike 𝕜] {N : ℕ} (hN : 1 ≤ N)
    {M : ℝ} (hM : 0 ≤ M) (g : Matrix.SpecialLinearGroup (Fin N) 𝕜)
    {u k : GL (Fin N) 𝕜} {d : Fin N → ℝ}
    (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin N) 𝕜)
    (huM : ∀ i j : Fin N, i < j → ‖(u : Matrix (Fin N) (Fin N) 𝕜) i j‖ ≤ M)
    (hd_pos : ∀ i, 0 < d i)
    (hk : k ∈ unitarySubgroup (GL (Fin N) 𝕜))
    (hg_eq : g.1 = (u : Matrix (Fin N) (Fin N) 𝕜) * Matrix.diagonal (fun i ↦ (d i : 𝕜)) *
      (k : Matrix (Fin N) (Fin N) 𝕜)) :
    let K_mat : ℝ := (N : ℝ) ^ 3 * (1 + M) ^ N
    (∀ i, d i ≤ K_mat * matNorm g) ∧
    (∀ i, (d i)⁻¹ ≤ K_mat * matNorm g⁻¹) ∧
    (matNorm g ≤ K_mat * Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ d) ∧
    (matNorm g⁻¹ ≤ K_mat * Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i ↦ (d i)⁻¹)) := by
  intro K_mat
  have hu' := TauCeti.UpperUnitriangularGroup.mem_iff.mp hu
  have hkU : (k : Matrix (Fin N) (Fin N) 𝕜) ∈ Matrix.unitaryGroup (Fin N) 𝕜 :=
    TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp hk
  have hk_invU : ((k⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) ∈
      Matrix.unitaryGroup (Fin N) 𝕜 :=
    TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp (inv_mem hk)
  have hu_inv_tri := TauCeti.UpperUnitriangularGroup.mem_iff.mp (inv_mem hu)
  have hu_inv_le := Dynamics.norm_inv_upperUnitriangular_le hu hM huM
  have hu_ent : ∀ i j : Fin N, ‖(u : Matrix (Fin N) (Fin N) 𝕜) i j‖ ≤ (1 + M) ^ N := fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · calc ‖(u : Matrix (Fin N) (Fin N) 𝕜) i j‖ ≤ M := huM i j hij
        _ ≤ 1 + M := by linarith
        _ = (1 + M) ^ 1 := (pow_one _).symm
        _ ≤ (1 + M) ^ N := pow_le_pow_right₀ (by linarith) hN
    · rw [hu'.apply_diag i, norm_one]; exact one_le_pow₀ (by linarith)
    · rw [hu'.isUpperTriangular hji, norm_zero]; positivity
  have hu_inv_ent : ∀ i j : Fin N,
      ‖((u⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) i j‖ ≤ (1 + M) ^ N := fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hu_inv_le i j hij
    · rw [hu_inv_tri.apply_diag i, norm_one]; exact one_le_pow₀ (by linarith)
    · rw [hu_inv_tri.isUpperTriangular hji, norm_zero]; positivity
  let aGL : GL (Fin N) 𝕜 :=
    Units.mkOfMulEqOne (Matrix.diagonal fun i ↦ (d i : 𝕜))
      (Matrix.diagonal fun i ↦ ((d i : 𝕜))⁻¹) (by
        ext i j
        simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs with h
        · exact mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr (hd_pos i).ne')
        · rfl)
  have htoGL : g.toGL = u * aGL * k := Units.ext hg_eq
  have hinv_eq : (g⁻¹).1 = ((k⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) *
      Matrix.diagonal (fun i ↦ ((d i)⁻¹ : 𝕜)) *
      ((u⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) := by
    have h1 : (g⁻¹).toGL = k⁻¹ * aGL⁻¹ * u⁻¹ := by rw [map_inv, htoGL]; group
    have h2 := congrArg Units.val h1
    have ha_inv : ((aGL⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) =
        Matrix.diagonal (fun i ↦ ((d i)⁻¹ : 𝕜)) := by
      ext i j; change (Matrix.diagonal fun l ↦ ((d l : 𝕜))⁻¹) i j = _; simp [Matrix.diagonal_apply]
    change ((g⁻¹).toGL : Matrix (Fin N) (Fin N) 𝕜) = _
    rw [h2, Units.val_mul, Units.val_mul, ha_inv]
  have ha_eq : Matrix.diagonal (fun i ↦ (d i : 𝕜)) =
      ((u⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) * g.1 *
        ((k⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) := by
    have h1 : aGL = u⁻¹ * g.toGL * k⁻¹ := by rw [htoGL]; group
    have h2 := congrArg Units.val h1
    rw [Units.val_mul, Units.val_mul] at h2
    exact h2
  have hainv_eq : Matrix.diagonal (fun i ↦ ((d i)⁻¹ : 𝕜)) =
      (k : Matrix (Fin N) (Fin N) 𝕜) * (g⁻¹).1 * (u : Matrix (Fin N) (Fin N) 𝕜) := by
    have h1 : aGL⁻¹ = k * (g⁻¹).toGL * u := by rw [map_inv, htoGL]; group
    have h2 := congrArg Units.val h1
    have ha_inv : ((aGL⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) =
        Matrix.diagonal (fun i ↦ ((d i)⁻¹ : 𝕜)) := by
      ext i j; change (Matrix.diagonal fun l ↦ ((d l : 𝕜))⁻¹) i j = _; simp [Matrix.diagonal_apply]
    rw [← ha_inv, h2, Units.val_mul, Units.val_mul]; rfl
  have hN1_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN3_ge : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ hN1_real
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_, ?_⟩
  · have hdi : (d i : 𝕜) =
        ∑ r : Fin N, ∑ s : Fin N,
          ((u⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) i r * g.1 r s *
            ((k⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) s i := by
      have h := congrFun (congrFun ha_eq i) i
      simp only [Matrix.diagonal_apply_eq, Matrix.mul_apply, Finset.sum_mul] at h
      rw [Finset.sum_comm] at h
      exact h
    have hnorm : d i = ‖(d i : 𝕜)‖ := by rw [RCLike.norm_ofReal, abs_of_pos (hd_pos i)]
    rw [hnorm, hdi]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r : Fin N, ‖∑ s : Fin N,
            ((u⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) i r * g.1 r s *
              ((k⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) s i‖
        ≤ ∑ r : Fin N, ∑ s : Fin N,
            ‖((u⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) i r * g.1 r s *
              ((k⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) s i‖ :=
          Finset.sum_le_sum fun r _ ↦ norm_sum_le _ _
      _ ≤ ∑ r : Fin N, ∑ s : Fin N, (1 + M) ^ N * ‖g.1 r s‖ := by
          refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
          rw [norm_mul, norm_mul]
          have h1 := hu_inv_ent i r
          have h2 := unitary_entry_le hk_invU s i
          calc ‖((u⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) i r‖ * ‖g.1 r s‖ *
                ‖((k⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) s i‖
              ≤ ((1 + M) ^ N * ‖g.1 r s‖) * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h2 (norm_nonneg _)
                  (by positivity)
            _ = (1 + M) ^ N * ‖g.1 r s‖ := mul_one _
      _ = (1 + M) ^ N * matNorm g := by
          rw [matNorm_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum ..).symm
      _ ≤ K_mat * matNorm g := by
          dsimp [K_mat]
          have h1 : (1 + M) ^ N ≤ (N : ℝ) ^ 3 * (1 + M) ^ N :=
            le_mul_of_one_le_left (pow_nonneg (by linarith) N) hN3_ge
          exact mul_le_mul_of_nonneg_right h1 (matNorm_nonneg g)
  · have hdi : ((d i)⁻¹ : 𝕜) =
        ∑ r : Fin N, ∑ s : Fin N,
          (k : Matrix (Fin N) (Fin N) 𝕜) i r * (g⁻¹).1 r s *
            (u : Matrix (Fin N) (Fin N) 𝕜) s i := by
      have h := congrFun (congrFun hainv_eq i) i
      simp only [Matrix.diagonal_apply_eq, Matrix.mul_apply, Finset.sum_mul] at h
      rw [Finset.sum_comm] at h
      exact h
    have hnorm : (d i)⁻¹ = ‖((d i : 𝕜))⁻¹‖ := by
      rw [norm_inv, RCLike.norm_ofReal, abs_of_pos (hd_pos i)]
    rw [hnorm, hdi]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r : Fin N, ‖∑ s : Fin N,
            (k : Matrix (Fin N) (Fin N) 𝕜) i r * (g⁻¹).1 r s *
              (u : Matrix (Fin N) (Fin N) 𝕜) s i‖
        ≤ ∑ r : Fin N, ∑ s : Fin N,
            ‖(k : Matrix (Fin N) (Fin N) 𝕜) i r * (g⁻¹).1 r s *
              (u : Matrix (Fin N) (Fin N) 𝕜) s i‖ :=
          Finset.sum_le_sum fun r _ ↦ norm_sum_le _ _
      _ ≤ ∑ r : Fin N, ∑ s : Fin N, (1 + M) ^ N * ‖(g⁻¹).1 r s‖ := by
          refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
          rw [norm_mul, norm_mul]
          have h1 := unitary_entry_le hkU i r
          have h2 := hu_ent s i
          calc ‖(k : Matrix (Fin N) (Fin N) 𝕜) i r‖ * ‖(g⁻¹).1 r s‖ *
                ‖(u : Matrix (Fin N) (Fin N) 𝕜) s i‖
              ≤ (1 * ‖(g⁻¹).1 r s‖) * (1 + M) ^ N :=
                mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h2 (norm_nonneg _)
                  (by positivity)
            _ = (1 + M) ^ N * ‖(g⁻¹).1 r s‖ := by ring
      _ = (1 + M) ^ N * matNorm g⁻¹ := by
          rw [matNorm_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum ..).symm
      _ ≤ K_mat * matNorm g⁻¹ := by
          dsimp [K_mat]
          have h1 : (1 + M) ^ N ≤ (N : ℝ) ^ 3 * (1 + M) ^ N :=
            le_mul_of_one_le_left (pow_nonneg (by linarith) N) hN3_ge
          exact mul_le_mul_of_nonneg_right h1 (matNorm_nonneg g⁻¹)
  · set dmax : ℝ := Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ d
    have hdmax_nn : 0 ≤ dmax := (hd_pos ⟨0, hN⟩).le.trans (Finset.le_sup' d (Finset.mem_univ _))
    rw [matNorm_def]
    calc ∑ i : Fin N, ∑ j : Fin N, ‖g.1 i j‖
        ≤ ∑ _i : Fin N, ∑ _j : Fin N, ((N : ℝ) * (1 + M) ^ N * dmax) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [hg_eq, Matrix.mul_apply]
          refine (norm_sum_le _ _).trans ?_
          calc ∑ l : Fin N, ‖((u : Matrix (Fin N) (Fin N) 𝕜) *
                  Matrix.diagonal (fun r ↦ (d r : 𝕜))) i l *
                  (k : Matrix (Fin N) (Fin N) 𝕜) l j‖
              ≤ ∑ _l : Fin N, ((1 + M) ^ N * dmax) := by
                refine Finset.sum_le_sum fun l _ ↦ ?_
                rw [Matrix.mul_diagonal, norm_mul, norm_mul, RCLike.norm_ofReal,
                  abs_of_pos (hd_pos l)]
                calc ‖(u : Matrix (Fin N) (Fin N) 𝕜) i l‖ * d l *
                      ‖(k : Matrix (Fin N) (Fin N) 𝕜) l j‖
                    ≤ ((1 + M) ^ N * dmax) * 1 :=
                      mul_le_mul (mul_le_mul (hu_ent i l) (Finset.le_sup' d (Finset.mem_univ l))
                        (hd_pos l).le (by positivity))
                        (unitary_entry_le hkU l j) (norm_nonneg _) (by positivity)
                  _ = (1 + M) ^ N * dmax := mul_one _
            _ = (N : ℝ) * (1 + M) ^ N * dmax := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ = K_mat * dmax := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, K_mat]
          ring
  · set imax : ℝ := Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i ↦ (d i)⁻¹)
    have himax_nn : 0 ≤ imax :=
      (inv_pos.mpr (hd_pos ⟨0, hN⟩)).le.trans (Finset.le_sup' (fun i ↦ (d i)⁻¹) (Finset.mem_univ _))
    rw [matNorm_def]
    calc ∑ i : Fin N, ∑ j : Fin N, ‖(g⁻¹).1 i j‖
        ≤ ∑ _i : Fin N, ∑ _j : Fin N, ((N : ℝ) * (1 + M) ^ N * imax) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [hinv_eq, Matrix.mul_apply]
          refine (norm_sum_le _ _).trans ?_
          calc ∑ l : Fin N, ‖(((k⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) *
                  Matrix.diagonal (fun r ↦ ((d r)⁻¹ : 𝕜))) i l *
                  ((u⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) l j‖
              ≤ ∑ _l : Fin N, ((1 + M) ^ N * imax) := by
                refine Finset.sum_le_sum fun l _ ↦ ?_
                rw [Matrix.mul_diagonal, norm_mul, norm_mul, norm_inv, RCLike.norm_ofReal,
                  abs_of_pos (hd_pos l)]
                calc ‖((k⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) i l‖ * (d l)⁻¹ *
                      ‖((u⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) l j‖
                    ≤ (1 * imax) * (1 + M) ^ N :=
                      mul_le_mul (mul_le_mul (unitary_entry_le hk_invU i l)
                        (Finset.le_sup' (fun r ↦ (d r)⁻¹) (Finset.mem_univ l))
                        (inv_pos.mpr (hd_pos l)).le zero_le_one)
                        (hu_inv_ent l j) (norm_nonneg _) (mul_nonneg zero_le_one himax_nn)
                  _ = (1 + M) ^ N * imax := by ring
            _ = (N : ℝ) * (1 + M) ^ N * imax := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ = K_mat * imax := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, K_mat]
          ring

/-- Uniform cross-place matrix-norm ratio bound on `BalSiegel`: because diagonal scales at all
places are balanced within factor `B`, any cross-place product `matNorm x_v * matNorm x_w⁻¹` is
bounded by a constant multiple of `1 + archEnv x` (`\label{prop:br-cvb-ratio}`). -/
theorem balSiegel_ratio_le (F₀ : Type*) [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N)
    {c₀ M B : ℝ} (hM : 0 ≤ M) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ BalSiegel F₀ N c₀ M B,
      (∀ w₁ w₂ : RealPlace F₀, matNorm (x.1 w₁) * matNorm (x.1 w₂)⁻¹ ≤ C * (1 + archEnv x)) ∧
      (∀ w₁ : RealPlace F₀, ∀ w₂ : ComplexPlace F₀,
        matNorm (x.1 w₁) * matNorm (x.2 w₂)⁻¹ ≤ C * (1 + archEnv x)) ∧
      (∀ w₁ : ComplexPlace F₀, ∀ w₂ : RealPlace F₀,
        matNorm (x.2 w₁) * matNorm (x.1 w₂)⁻¹ ≤ C * (1 + archEnv x)) ∧
      (∀ w₁ w₂ : ComplexPlace F₀,
        matNorm (x.2 w₁) * matNorm (x.2 w₂)⁻¹ ≤ C * (1 + archEnv x)) := by
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  let K_mat : ℝ := (N : ℝ) ^ 3 * (1 + M) ^ N
  have hK_pos : 0 < K_mat := by positivity
  refine ⟨(K_mat * B) ^ 4, by positivity, fun x hx ↦ ?_⟩
  obtain ⟨t, ht_pos, _, _, hR, hC⟩ := hx
  obtain ⟨v₀⟩ := (inferInstance : Nonempty (InfinitePlace F₀))
  let tmax : ℝ := Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ t
  let timax : ℝ := Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i ↦ (t i)⁻¹)
  have htmax_pos : 0 < tmax :=
    lt_of_lt_of_le (ht_pos ⟨0, hN⟩) (Finset.le_sup' t (Finset.mem_univ _))
  have htimax_pos : 0 < timax :=
    lt_of_lt_of_le (inv_pos.mpr (ht_pos ⟨0, hN⟩))
      (Finset.le_sup' (fun i ↦ (t i)⁻¹) (Finset.mem_univ _))
  have hprod_le : tmax * timax ≤ (K_mat * B) ^ 2 * (1 + archEnv x) := by
    have hstep : ∀ {𝕜 : Type} [RCLike 𝕜] (g : Matrix.SpecialLinearGroup (Fin N) 𝕜),
        (∃ (u : GL (Fin N) 𝕜) (d : Fin N → ℝ) (k : GL (Fin N) 𝕜),
          u ∈ TauCeti.upperUnitriangularGroup (Fin N) 𝕜 ∧
          (∀ i j : Fin N, i < j → ‖(u : Matrix (Fin N) (Fin N) 𝕜) i j‖ ≤ M) ∧
          (∀ i, 0 < d i) ∧ (∀ (i : ℕ) (hi : i + 1 < N), c₀ * d ⟨i + 1, hi⟩ ≤ d ⟨i, by omega⟩) ∧
          (∀ i, B⁻¹ * t i ≤ d i ∧ d i ≤ B * t i) ∧ k ∈ unitarySubgroup (GL (Fin N) 𝕜) ∧
          g.1 = (u : Matrix (Fin N) (Fin N) 𝕜) * Matrix.diagonal (fun i ↦ (d i : 𝕜)) *
            (k : Matrix (Fin N) (Fin N) 𝕜)) →
        slEnv g ≤ 1 + archEnv x → tmax * timax ≤ (K_mat * B) ^ 2 * (1 + archEnv x) := by
      intro 𝕜 _ g ⟨u, d, k, hu, huM, hd_pos, _, hd_bal, hk, hgx⟩ hsl_le
      have hb := iwasawa_matNorm_bounds hN hM g hu huM hd_pos hk hgx
      have ht1 : tmax ≤ B * K_mat * matNorm g := Finset.sup'_le _ _ fun i _ ↦ by
        have h1 : t i ≤ B * d i := by have := (hd_bal i).1; rwa [inv_mul_le_iff₀ hB_pos] at this
        calc t i ≤ B * d i := h1
          _ ≤ B * (K_mat * matNorm g) := mul_le_mul_of_nonneg_left (hb.1 i) hB_pos.le
          _ = B * K_mat * matNorm g := by ring
      have ht2 : timax ≤ B * K_mat * matNorm g⁻¹ := Finset.sup'_le _ _ fun i _ ↦ by
        have h1 : (t i)⁻¹ ≤ B * (d i)⁻¹ := by
          have h := inv_anti₀ (hd_pos i) (hd_bal i).2; rw [mul_inv] at h
          have h3 := mul_le_mul_of_nonneg_left h hB_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hB_pos.ne', one_mul] at h3
        calc (t i)⁻¹ ≤ B * (d i)⁻¹ := h1
          _ ≤ B * (K_mat * matNorm g⁻¹) := mul_le_mul_of_nonneg_left (hb.2.1 i) hB_pos.le
          _ = B * K_mat * matNorm g⁻¹ := by ring
      calc tmax * timax ≤ (B * K_mat * matNorm g) * (B * K_mat * matNorm g⁻¹) :=
            mul_le_mul ht1 ht2 htimax_pos.le
              (mul_nonneg (mul_nonneg hB_pos.le hK_pos.le) (matNorm_nonneg _))
        _ = (K_mat * B) ^ 2 * slEnv g := by rw [slEnv_def]; ring
        _ ≤ (K_mat * B) ^ 2 * (1 + archEnv x) := mul_le_mul_of_nonneg_left hsl_le (by positivity)
    rcases InfinitePlace.isReal_or_isComplex v₀ with hv₀ | hv₀
    · refine hstep (x.1 ⟨v₀, hv₀⟩) (hR ⟨v₀, hv₀⟩) ?_
      rw [archEnv_apply]; let w₀ : RealPlace F₀ := ⟨v₀, hv₀⟩
      have hsum := Finset.single_le_sum (s := (Finset.univ : Finset (RealPlace F₀)))
        (f := fun w : RealPlace F₀ ↦ slEnv (x.1 w))
        (fun w _ ↦ slEnv_nonneg (x.1 w)) (Finset.mem_univ w₀)
      have hcsum : 0 ≤ ∑ w : ComplexPlace F₀, slEnv (x.2 w) :=
        Finset.sum_nonneg fun w _ ↦ slEnv_nonneg (x.2 w)
      linarith
    · refine hstep (x.2 ⟨v₀, hv₀⟩) (hC ⟨v₀, hv₀⟩) ?_
      rw [archEnv_apply]; let w₀ : ComplexPlace F₀ := ⟨v₀, hv₀⟩
      have hsum := Finset.single_le_sum (s := (Finset.univ : Finset (ComplexPlace F₀)))
        (f := fun w : ComplexPlace F₀ ↦ slEnv (x.2 w))
        (fun w _ ↦ slEnv_nonneg (x.2 w)) (Finset.mem_univ w₀)
      have hrsum : 0 ≤ ∑ w : RealPlace F₀, slEnv (x.1 w) :=
        Finset.sum_nonneg fun w _ ↦ slEnv_nonneg (x.1 w)
      linarith
  have hle_iw : ∀ {𝕜 : Type} [RCLike 𝕜] (g : Matrix.SpecialLinearGroup (Fin N) 𝕜),
      (∃ (u : GL (Fin N) 𝕜) (d : Fin N → ℝ) (k : GL (Fin N) 𝕜),
        u ∈ TauCeti.upperUnitriangularGroup (Fin N) 𝕜 ∧
        (∀ i j : Fin N, i < j → ‖(u : Matrix (Fin N) (Fin N) 𝕜) i j‖ ≤ M) ∧
        (∀ i, 0 < d i) ∧ (∀ (i : ℕ) (hi : i + 1 < N), c₀ * d ⟨i + 1, hi⟩ ≤ d ⟨i, by omega⟩) ∧
        (∀ i, B⁻¹ * t i ≤ d i ∧ d i ≤ B * t i) ∧ k ∈ unitarySubgroup (GL (Fin N) 𝕜) ∧
        g.1 = (u : Matrix (Fin N) (Fin N) 𝕜) * Matrix.diagonal (fun i ↦ (d i : 𝕜)) *
          (k : Matrix (Fin N) (Fin N) 𝕜)) →
      matNorm g ≤ K_mat * B * tmax ∧ matNorm g⁻¹ ≤ K_mat * B * timax := by
    intro 𝕜 _ g ⟨u, d, k, hu, huM, hd_pos, _, hd_bal, hk, hgx⟩
    have hb := iwasawa_matNorm_bounds hN hM g hu huM hd_pos hk hgx
    refine ⟨hb.2.2.1.trans ?_, hb.2.2.2.trans ?_⟩
    · have h1 : Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ d ≤ B * tmax :=
        Finset.sup'_le _ _ fun i _ ↦ (hd_bal i).2.trans
          (mul_le_mul_of_nonneg_left (Finset.le_sup' t (Finset.mem_univ i)) hB_pos.le)
      calc K_mat * Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ d
          ≤ K_mat * (B * tmax) := mul_le_mul_of_nonneg_left h1 hK_pos.le
        _ = K_mat * B * tmax := by ring
    · have h1 : Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i ↦ (d i)⁻¹) ≤ B * timax :=
        Finset.sup'_le _ _ fun i _ ↦ by
          have hdi : (d i)⁻¹ ≤ B * (t i)⁻¹ := by
            have h := inv_anti₀ (mul_pos (inv_pos.mpr hB_pos) (ht_pos i)) (hd_bal i).1
            rwa [mul_inv, inv_inv] at h
          exact hdi.trans (mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun j ↦ (t j)⁻¹) (Finset.mem_univ i)) hB_pos.le)
      calc K_mat * Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i ↦ (d i)⁻¹)
          ≤ K_mat * (B * timax) := mul_le_mul_of_nonneg_left h1 hK_pos.le
        _ = K_mat * B * timax := by ring
  have hR_le : ∀ w : RealPlace F₀,
      matNorm (x.1 w) ≤ K_mat * B * tmax ∧ matNorm (x.1 w)⁻¹ ≤ K_mat * B * timax :=
    fun w ↦ hle_iw (x.1 w) (hR w)
  have hC_le : ∀ w : ComplexPlace F₀,
      matNorm (x.2 w) ≤ K_mat * B * tmax ∧ matNorm (x.2 w)⁻¹ ≤ K_mat * B * timax :=
    fun w ↦ hle_iw (x.2 w) (hC w)
  have hcomb : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ K_mat * B * tmax → b ≤ K_mat * B * timax →
      a * b ≤ (K_mat * B) ^ 4 * (1 + archEnv x) := fun {a b} _ hb ha1 hb1 ↦ by
    calc a * b ≤ (K_mat * B * tmax) * (K_mat * B * timax) :=
          mul_le_mul ha1 hb1 hb (by positivity)
      _ = (K_mat * B) ^ 2 * (tmax * timax) := by ring
      _ ≤ (K_mat * B) ^ 2 * ((K_mat * B) ^ 2 * (1 + archEnv x)) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = (K_mat * B) ^ 4 * (1 + archEnv x) := by ring
  exact ⟨fun w₁ w₂ ↦ hcomb (matNorm_nonneg _) (matNorm_nonneg _) (hR_le w₁).1 (hR_le w₂).2,
    fun w₁ w₂ ↦ hcomb (matNorm_nonneg _) (matNorm_nonneg _) (hR_le w₁).1 (hC_le w₂).2,
    fun w₁ w₂ ↦ hcomb (matNorm_nonneg _) (matNorm_nonneg _) (hC_le w₁).1 (hR_le w₂).2,
    fun w₁ w₂ ↦ hcomb (matNorm_nonneg _) (matNorm_nonneg _) (hC_le w₁).1 (hC_le w₂).2⟩


private theorem one_le_matNorm {𝕜 : Type*} [NormedField 𝕜] {N : ℕ} (hN : 1 ≤ N)
    (g : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    (1 : ℝ) ≤ matNorm g := by
  by_contra hlt
  push Not at hlt
  have hdet : (1 : ℝ) ≤ (matNorm g) ^ N := by
    have h1 : (1 : ℝ) = ‖g.1.det‖ := by rw [g.2, norm_one]
    rw [h1, Matrix.det_apply]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ σ : Equiv.Perm (Fin N),
        ‖Equiv.Perm.sign σ • ∏ i : Fin N, g.1 (σ i) i‖ ≤ ∏ i : Fin N, ‖g.1 (σ i) i‖ := fun σ ↦ by
      rw [Units.smul_def, zsmul_eq_mul, norm_mul, norm_prod]
      have hs : ‖((Equiv.Perm.sign σ : ℤ) : 𝕜)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hs, one_mul]
    calc ∑ σ : Equiv.Perm (Fin N), ‖Equiv.Perm.sign σ • ∏ i : Fin N, g.1 (σ i) i‖
        ≤ ∑ σ : Equiv.Perm (Fin N), ∏ i : Fin N, ‖g.1 (σ i) i‖ :=
          Finset.sum_le_sum fun σ _ ↦ hterm σ
      _ ≤ ∑ f : Fin N → Fin N, ∏ i : Fin N, ‖g.1 (f i) i‖ := by
          have hinj : Function.Injective (fun σ : Equiv.Perm (Fin N) ↦ (σ : Fin N → Fin N)) :=
            fun _ _ h ↦ Equiv.ext (congrFun h)
          rw [← Finset.sum_image (f := fun f : Fin N → Fin N ↦ ∏ i : Fin N, ‖g.1 (f i) i‖)
            (fun _ _ _ _ h ↦ hinj h)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
            Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
      _ = ∏ i : Fin N, ∑ j : Fin N, ‖g.1 j i‖ :=
          (Fintype.prod_sum (fun i j ↦ ‖g.1 j i‖)).symm
      _ ≤ ∏ _i : Fin N, matNorm g := by
          gcongr with i _
          rw [matNorm_def]
          exact Finset.sum_le_sum fun j _ ↦
            Finset.single_le_sum (f := fun k ↦ ‖g.1 j k‖) (fun _ _ ↦ norm_nonneg _)
              (Finset.mem_univ i)
      _ = (matNorm g) ^ N := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hlt_pow : (matNorm g) ^ N < 1 := pow_lt_one₀ (matNorm_nonneg g) hlt (by omega)
  linarith

/-- Uniform cross-place matrix-norm ratio bound on `C.fundDom` (`\label{prop:br-cvb-ratio}`). -/
theorem fundDom_ratio_le {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N)
    (C : CongCover F₀ N) :
    ∃ K : ℝ, 0 < K ∧ ∀ q ∈ C.fundDom,
      (∀ w₁ w₂ : RealPlace F₀, matNorm (q.1 w₁) * matNorm (q.1 w₂)⁻¹ ≤ K * (1 + archEnv q)) ∧
      (∀ w₁ : RealPlace F₀, ∀ w₂ : ComplexPlace F₀,
        matNorm (q.1 w₁) * matNorm (q.2 w₂)⁻¹ ≤ K * (1 + archEnv q)) ∧
      (∀ w₁ : ComplexPlace F₀, ∀ w₂ : RealPlace F₀,
        matNorm (q.2 w₁) * matNorm (q.1 w₂)⁻¹ ≤ K * (1 + archEnv q)) ∧
      (∀ w₁ w₂ : ComplexPlace F₀,
        matNorm (q.2 w₁) * matNorm (q.2 w₂)⁻¹ ≤ K * (1 + archEnv q)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := balSiegel_ratio_le F₀ hN C.nonnegUnip C.oneLeBal
  let M_a : ℝ := 1 + ∑ a : Fin C.numCusps, (1 + archEnv (C.archMat a)) *
    (1 + archEnv (C.archMat a)⁻¹)
  have hM_pos : 0 < M_a := by
    have : 0 ≤ ∑ a : Fin C.numCusps,
        (1 + archEnv (C.archMat a)) * (1 + archEnv (C.archMat a)⁻¹) :=
      Finset.sum_nonneg fun a _ ↦ mul_nonneg (add_nonneg zero_le_one (archEnv_nonneg _))
        (add_nonneg zero_le_one (archEnv_nonneg _))
    linarith
  have hmat_le_env : ∀ (x : ArchProd F₀ N),
      (∀ w : RealPlace F₀, matNorm (x.1 w) ≤ 1 + archEnv x ∧ matNorm (x.1 w)⁻¹ ≤ 1 + archEnv x) ∧
      (∀ w : ComplexPlace F₀,
        matNorm (x.2 w) ≤ 1 + archEnv x ∧ matNorm (x.2 w)⁻¹ ≤ 1 + archEnv x) := fun x ↦ by
    refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩
    · have hsl : slEnv (x.1 w) ≤ archEnv x := by
        rw [archEnv_apply]
        have h1 := Finset.single_le_sum (s := (Finset.univ : Finset (RealPlace F₀)))
          (f := fun v : RealPlace F₀ ↦ slEnv (x.1 v))
          (fun v _ ↦ slEnv_nonneg (x.1 v)) (Finset.mem_univ w)
        have h2 : 0 ≤ ∑ v : ComplexPlace F₀, slEnv (x.2 v) :=
          Finset.sum_nonneg fun v _ ↦ slEnv_nonneg (x.2 v)
        linarith
      have h1a := one_le_matNorm hN (x.1 w)⁻¹
      have h1b := one_le_matNorm hN (x.1 w)
      have hmn1 : 0 ≤ matNorm (x.1 w) := matNorm_nonneg _
      have hmn2 : 0 ≤ matNorm (x.1 w)⁻¹ := matNorm_nonneg _
      have hsd : slEnv (x.1 w) = matNorm (x.1 w) * matNorm (x.1 w)⁻¹ := slEnv_def _
      exact ⟨by nlinarith, by nlinarith⟩
    · have hsl : slEnv (x.2 w) ≤ archEnv x := by
        rw [archEnv_apply]
        have h1 := Finset.single_le_sum (s := (Finset.univ : Finset (ComplexPlace F₀)))
          (f := fun v : ComplexPlace F₀ ↦ slEnv (x.2 v))
          (fun v _ ↦ slEnv_nonneg (x.2 v)) (Finset.mem_univ w)
        have h2 : 0 ≤ ∑ v : RealPlace F₀, slEnv (x.1 v) :=
          Finset.sum_nonneg fun v _ ↦ slEnv_nonneg (x.1 v)
        linarith
      have h1a := one_le_matNorm hN (x.2 w)⁻¹
      have h1b := one_le_matNorm hN (x.2 w)
      have hmn1 : 0 ≤ matNorm (x.2 w) := matNorm_nonneg _
      have hmn2 : 0 ≤ matNorm (x.2 w)⁻¹ := matNorm_nonneg _
      have hsd : slEnv (x.2 w) = matNorm (x.2 w) * matNorm (x.2 w)⁻¹ := slEnv_def _
      exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨C₀ * M_a ^ 2, by positivity, fun q hq ↦ ?_⟩
  let a := C.cuspIdx q
  let s := C.archMat a * q
  have hs : s ∈ BalSiegel F₀ N C.ratioParam C.unipParam C.balParam := C.fundSiegel q hq
  have hq_eq : q = (C.archMat a)⁻¹ * s := by dsimp [s]; group
  have hs_env : 1 + archEnv s ≤ (1 + archEnv (C.archMat a)) * (1 + archEnv q) :=
    archEnv_mul (C.archMat a) q
  have ha_le : (1 + archEnv (C.archMat a)) * (1 + archEnv (C.archMat a)⁻¹) ≤ M_a := by
    have hsum := Finset.single_le_sum
      (f := fun b : Fin C.numCusps ↦ (1 + archEnv (C.archMat b)) * (1 + archEnv (C.archMat b)⁻¹))
      (fun b _ ↦ mul_nonneg (add_nonneg zero_le_one (archEnv_nonneg _))
        (add_nonneg zero_le_one (archEnv_nonneg _)))
      (Finset.mem_univ a)
    dsimp [M_a]; linarith
  have hA1 : 1 + archEnv (C.archMat a) ≤ M_a := by
    have hge1 : 1 ≤ 1 + archEnv (C.archMat a)⁻¹ := by linarith [archEnv_nonneg (C.archMat a)⁻¹]
    nlinarith [archEnv_nonneg (C.archMat a)]
  have hAi1 : 1 + archEnv (C.archMat a)⁻¹ ≤ M_a := by
    have hge1 : 1 ≤ 1 + archEnv (C.archMat a) := by linarith [archEnv_nonneg (C.archMat a)]
    nlinarith [archEnv_nonneg (C.archMat a)⁻¹]
  have hba := hC₀ s hs
  have h1q : 0 ≤ 1 + archEnv q := add_nonneg zero_le_one (archEnv_nonneg q)
  have h1a : 0 ≤ 1 + archEnv (C.archMat a) := add_nonneg zero_le_one (archEnv_nonneg _)
  have h1ai : 0 ≤ 1 + archEnv (C.archMat a)⁻¹ := add_nonneg zero_le_one (archEnv_nonneg _)
  have hstep : ∀ {r₁ r₂ s₁ s₂ : ℝ}, 0 ≤ r₂ → 0 ≤ s₁ → 0 ≤ s₂ →
      r₁ ≤ (1 + archEnv (C.archMat a)⁻¹) * s₁ → r₂ ≤ (1 + archEnv (C.archMat a)) * s₂ →
      s₁ * s₂ ≤ C₀ * (1 + archEnv s) → r₁ * r₂ ≤ C₀ * M_a ^ 2 * (1 + archEnv q) :=
    fun {r₁ r₂ s₁ s₂} hr₂_nn hs₁ hs₂ hr₁ hr₂ hss ↦ by
      have h1 : r₁ * r₂ ≤
          (1 + archEnv (C.archMat a)⁻¹) * (1 + archEnv (C.archMat a)) * (s₁ * s₂) := by
        have hm := mul_le_mul hr₁ hr₂ hr₂_nn (mul_nonneg h1ai hs₁)
        linarith
      have h2 : s₁ * s₂ ≤ C₀ * ((1 + archEnv (C.archMat a)) * (1 + archEnv q)) :=
        hss.trans (mul_le_mul_of_nonneg_left hs_env hC₀_pos.le)
      have h3 : (1 + archEnv (C.archMat a)⁻¹) * (1 + archEnv (C.archMat a)) ≤ M_a := by
        linarith [ha_le]
      calc r₁ * r₂
          ≤ (1 + archEnv (C.archMat a)⁻¹) * (1 + archEnv (C.archMat a)) *
              (C₀ * ((1 + archEnv (C.archMat a)) * (1 + archEnv q))) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg h1ai h1a))
        _ = C₀ * (((1 + archEnv (C.archMat a)⁻¹) * (1 + archEnv (C.archMat a))) *
              (1 + archEnv (C.archMat a))) * (1 + archEnv q) := by ring
        _ ≤ C₀ * (M_a * M_a) * (1 + archEnv q) := by
            gcongr
        _ = C₀ * M_a ^ 2 * (1 + archEnv q) := by ring
  have hqR : ∀ w : RealPlace F₀,
      matNorm (q.1 w) ≤ (1 + archEnv (C.archMat a)⁻¹) * matNorm (s.1 w) ∧
      matNorm (q.1 w)⁻¹ ≤ (1 + archEnv (C.archMat a)) * matNorm (s.1 w)⁻¹ := fun w ↦ by
    have he1 : q.1 w = ((C.archMat a)⁻¹).1 w * s.1 w := by rw [hq_eq]; rfl
    have he2 : (q.1 w)⁻¹ = (s.1 w)⁻¹ * (C.archMat a).1 w := by
      rw [he1, _root_.mul_inv_rev]; change (s.1 w)⁻¹ * ((C.archMat a).1 w)⁻¹⁻¹ = _; rw [inv_inv]
    refine ⟨?_, ?_⟩
    · rw [he1]
      exact (matNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
        ((hmat_le_env (C.archMat a)⁻¹).1 w).1 (matNorm_nonneg _))
    · rw [he2]
      refine (matNorm_mul _ _).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ((hmat_le_env (C.archMat a)).1 w).1 (matNorm_nonneg _)
  have hqC : ∀ w : ComplexPlace F₀,
      matNorm (q.2 w) ≤ (1 + archEnv (C.archMat a)⁻¹) * matNorm (s.2 w) ∧
      matNorm (q.2 w)⁻¹ ≤ (1 + archEnv (C.archMat a)) * matNorm (s.2 w)⁻¹ := fun w ↦ by
    have he1 : q.2 w = ((C.archMat a)⁻¹).2 w * s.2 w := by rw [hq_eq]; rfl
    have he2 : (q.2 w)⁻¹ = (s.2 w)⁻¹ * (C.archMat a).2 w := by
      rw [he1, _root_.mul_inv_rev]; change (s.2 w)⁻¹ * ((C.archMat a).2 w)⁻¹⁻¹ = _; rw [inv_inv]
    refine ⟨?_, ?_⟩
    · rw [he1]
      exact (matNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
        ((hmat_le_env (C.archMat a)⁻¹).2 w).1 (matNorm_nonneg _))
    · rw [he2]
      refine (matNorm_mul _ _).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ((hmat_le_env (C.archMat a)).2 w).1 (matNorm_nonneg _)
  exact ⟨fun w₁ w₂ ↦ hstep (matNorm_nonneg _) (matNorm_nonneg _) (matNorm_nonneg _)
      (hqR w₁).1 (hqR w₂).2 (hba.1 w₁ w₂),
    fun w₁ w₂ ↦ hstep (matNorm_nonneg _) (matNorm_nonneg _) (matNorm_nonneg _)
      (hqR w₁).1 (hqC w₂).2 (hba.2.1 w₁ w₂),
    fun w₁ w₂ ↦ hstep (matNorm_nonneg _) (matNorm_nonneg _) (matNorm_nonneg _)
      (hqC w₁).1 (hqR w₂).2 (hba.2.2.1 w₁ w₂),
    fun w₁ w₂ ↦ hstep (matNorm_nonneg _) (matNorm_nonneg _) (matNorm_nonneg _)
      (hqC w₁).1 (hqC w₂).2 (hba.2.2.2 w₁ w₂)⟩

/-! ### 2. Split Finite-Index Level-`3` Congruence Product `CongProdGroup F₀ N` -/

/-- Principal level-`3` congruence subgroup of the unit group `(𝓞 F₀)ˣ`
(`\label{def:br-cvb-prod}`). -/
@[expose]
def unitCongThree (F₀ : Type*) [Field F₀] : Subgroup (𝓞 F₀)ˣ :=
  (Units.map (Ideal.Quotient.mk (natScaleIdeal F₀ 3)).toMonoidHom).ker

/-- Membership characterization for `unitCongThree F₀` (`\label{def:br-cvb-prod}`). -/
@[simp]
theorem mem_unitCongThree_iff {F₀ : Type*} [Field F₀] (u : (𝓞 F₀)ˣ) :
    u ∈ unitCongThree F₀ ↔ (u : 𝓞 F₀) - 1 ∈ natScaleIdeal F₀ 3 := by
  rw [unitCongThree, MonoidHom.mem_ker, Units.ext_iff]
  change Ideal.Quotient.mk (natScaleIdeal F₀ 3) (u : 𝓞 F₀) = 1 ↔ _
  rw [← map_one (Ideal.Quotient.mk (natScaleIdeal F₀ 3)), Ideal.Quotient.eq]

/-- Split product group `congElem F₀ N × unitCongThree F₀` embedding into `congThreeKer F₀ N`
(`\label{def:br-cvb-prod}`). -/
abbrev CongProdGroup (F₀ : Type*) [Field F₀] (N : ℕ) : Type _ :=
  congElem F₀ N × unitCongThree F₀

/-- Split projection `CongProdGroup F₀ N →* congElem F₀ N` (`\label{def:br-cvb-prod}`). -/
@[expose]
def congProdProj (F₀ : Type*) [Field F₀] (N : ℕ) :
    CongProdGroup F₀ N →* congElem F₀ N :=
  MonoidHom.fst (congElem F₀ N) (unitCongThree F₀)

/-- Canonical section `congElem F₀ N →* CongProdGroup F₀ N` (`\label{def:br-cvb-prod}`). -/
@[expose]
def congProdIncl (F₀ : Type*) [Field F₀] (N : ℕ) :
    congElem F₀ N →* CongProdGroup F₀ N :=
  MonoidHom.inl (congElem F₀ N) (unitCongThree F₀)

/-- Section identity `congProdProj.comp congProdIncl = id` (`\label{def:br-cvb-prod}`). -/
@[simp]
theorem congProdProj_comp_incl (F₀ : Type*) [Field F₀] (N : ℕ) :
    (congProdProj F₀ N).comp (congProdIncl F₀ N) = MonoidHom.id (congElem F₀ N) := by
  ext γ; rfl

private def scalarUnitGL {R : Type*} [CommRing R] (N : ℕ) : Rˣ →* GL (Fin N) R where
  toFun u := Matrix.GeneralLinearGroup.scalar (Fin N) u
  map_one' := Units.ext <| Matrix.ext fun i j ↦ by
    simp [Matrix.GeneralLinearGroup.scalar, Matrix.one_apply]
  map_mul' u v := Units.ext <| Matrix.ext fun i j ↦ by
    simp [Matrix.GeneralLinearGroup.scalar]

private theorem scalarUnitGL_mem_congThree {F₀ : Type*} [Field F₀] {N : ℕ}
    (u : unitCongThree F₀) :
    scalarUnitGL N u.1 ∈ congThreeKer F₀ N := by
  change scalarUnitGL N u.1 ∈ congruenceKer F₀ N (natScaleIdeal F₀ 3)
  rw [mem_congruenceKer_iff]
  intro i j
  by_cases hij : i = j
  · subst hij
    simpa [scalarUnitGL, Matrix.GeneralLinearGroup.scalar, Matrix.diagonal_apply] using
      (mem_unitCongThree_iff u.1).mp u.2
  · simp [scalarUnitGL, Matrix.GeneralLinearGroup.scalar, hij, Matrix.one_apply_ne hij]

private theorem congElem_toGL_mem_congThree {F₀ : Type*} [Field F₀] {N : ℕ}
    (γ : congElem F₀ N) :
    γ.1.1.toGL ∈ congThreeKer F₀ N := by
  change γ.1.1.toGL ∈ congruenceKer F₀ N (natScaleIdeal F₀ 3)
  rw [mem_congruenceKer_iff]
  have hmem : γ.1.1 ∈ pureCongThree F₀ N := mem_congElem.mp γ.2
  intro i j
  have h1 := congrFun (congrFun (congrArg Subtype.val hmem) i) j
  simp only [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
    Matrix.SpecialLinearGroup.coe_one] at h1
  have hone : Ideal.Quotient.mk (Ideal.span {(3 : 𝓞 F₀)})
      ((1 : Matrix (Fin N) (Fin N) (𝓞 F₀)) i j) =
      (1 : Matrix (Fin N) (Fin N) (𝓞 F₀ ⧸ Ideal.span {(3 : 𝓞 F₀)})) i j := by
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]
  rw [← hone, Ideal.Quotient.eq] at h1
  exact h1

/-- Canonical homomorphism `CongProdGroup F₀ N →* congThreeKer F₀ N` sending `(γ, u)` to
`γ · (u • I_N)` (`\label{def:br-cvb-prod}`). -/
def congProdToGL (F₀ : Type*) [Field F₀] (N : ℕ) :
    CongProdGroup F₀ N →* congThreeKer F₀ N where
  toFun p := ⟨p.1.1.1.toGL * scalarUnitGL N p.2.1,
    mul_mem (congElem_toGL_mem_congThree p.1) (scalarUnitGL_mem_congThree p.2)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' p q := by
    apply Subtype.ext
    change (p.1.1.1 * q.1.1.1).toGL * scalarUnitGL N (p.2.1 * q.2.1) =
      (p.1.1.1.toGL * scalarUnitGL N p.2.1) * (q.1.1.1.toGL * scalarUnitGL N q.2.1)
    rw [map_mul, map_mul]
    have hcomm : scalarUnitGL N p.2.1 * q.1.1.1.toGL = q.1.1.1.toGL * scalarUnitGL N p.2.1 := by
      apply Units.ext
      change Matrix.diagonal (fun _ ↦ (p.2.1 : 𝓞 F₀)) * q.1.1.1.1 =
        q.1.1.1.1 * Matrix.diagonal (fun _ ↦ (p.2.1 : 𝓞 F₀))
      ext i j
      simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
    calc p.1.1.1.toGL * q.1.1.1.toGL * (scalarUnitGL N p.2.1 * scalarUnitGL N q.2.1)
        = p.1.1.1.toGL * (q.1.1.1.toGL * scalarUnitGL N p.2.1) * scalarUnitGL N q.2.1 := by group
      _ = p.1.1.1.toGL * (scalarUnitGL N p.2.1 * q.1.1.1.toGL) * scalarUnitGL N q.2.1 := by
          rw [hcomm]
      _ = _ := by group

/-- Value of `congProdToGL` on the canonical `congElem` section (`\label{prop:br-cvb-prod}`). -/
@[simp]
theorem congProdToGL_incl_coe (F₀ : Type*) [Field F₀] {N : ℕ} (γ : congElem F₀ N) :
    (congProdToGL F₀ N (congProdIncl F₀ N γ)).1 = γ.1.1.toGL := by
  change γ.1.1.toGL * scalarUnitGL N 1 = γ.1.1.toGL
  rw [map_one, mul_one]

/-- Injectivity of `congProdToGL F₀ N` for `1 ≤ N` over any number field `F₀`
(`\label{thm:br-cvb-prod}`). -/
theorem congProdToGL_injective (F₀ : Type*) [Field F₀] [NumberField F₀]
    {N : ℕ} (hN : 1 ≤ N) :
    Function.Injective (congProdToGL F₀ N) := by
  rw [injective_iff_map_eq_one]
  rintro ⟨γ, u⟩ h1
  have hval : γ.1.1.toGL * scalarUnitGL N u.1 = 1 := congrArg Subtype.val h1
  have hdet : (γ.1.1.toGL * scalarUnitGL N u.1).val.det = 1 := by rw [hval, Units.val_one, det_one]
  rw [Units.val_mul, det_mul] at hdet
  have hdetγ : (γ.1.1.toGL.val : Matrix (Fin N) (Fin N) (𝓞 F₀)).det = 1 := γ.1.1.2
  have hdetu : (scalarUnitGL N u.1).val.det = (u.1 : 𝓞 F₀) ^ N := by
    change (Matrix.diagonal (fun _ : Fin N ↦ (u.1 : 𝓞 F₀))).det = _
    rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hdetγ, one_mul, hdetu] at hdet
  have hu_pow : (scalarUnitGL N u.1) ^ N = 1 := by
    rw [← map_pow]
    have huN : u.1 ^ N = 1 := Units.ext (by simpa using hdet)
    rw [huN, map_one]
  have hs_one : scalarUnitGL N u.1 = 1 :=
    eq_one_of_mem_congruenceKer_oddPrime F₀ Nat.prime_three (by norm_num)
      (scalarUnitGL_mem_congThree u) (by omega) hu_pow
  have hu_one : u = 1 := Subtype.ext <| Units.ext <| by
    have h0 := congrArg (fun M : Matrix (Fin N) (Fin N) (𝓞 F₀) ↦ M ⟨0, hN⟩ ⟨0, hN⟩)
      (congrArg Units.val hs_one)
    simpa [scalarUnitGL, Matrix.GeneralLinearGroup.scalar, Matrix.diagonal_apply] using h0
  rw [hu_one, Subgroup.coe_one, map_one, mul_one] at hval
  have hγ_one : γ = 1 :=
    Subtype.ext <| Subtype.ext <| Subtype.ext (congrArg Units.val hval)
  exact Prod.ext hγ_one hu_one

/-- Finite index of `(congProdToGL F₀ N).range` inside `congThreeKer F₀ N` for `5 ≤ N`
(`\label{thm:br-cvb-prod}`). -/
theorem finiteIndex_congProd (F₀ : Type*) [Field F₀] [NumberField F₀]
    {N : ℕ} (hN : 5 ≤ N) :
    (congProdToGL F₀ N).range.FiniteIndex := by
  classical
  have h3_ne : (3 : 𝓞 F₀) ≠ 0 := fun h0 ↦ by
    have h := congrArg (algebraMap (𝓞 F₀) F₀) h0
    norm_num at h
  let Q3 := 𝓞 F₀ ⧸ natScaleIdeal F₀ 3
  have _ : Finite Q3 :=
    Ring.HasFiniteQuotients.finiteQuotient (Submodule.span_singleton_eq_bot.not.mpr h3_ne)
  have _ : Finite Q3ˣ :=
    Finite.of_injective (fun v : Q3ˣ ↦ (v.val, v.inv)) fun _ _ h ↦ Units.ext (congrArg Prod.fst h)
  have _ : (unitCongThree F₀).FiniteIndex :=
    Subgroup.finiteIndex_ker (Units.map (Ideal.Quotient.mk (natScaleIdeal F₀ 3)).toMonoidHom)
  let U_pow : Subgroup (𝓞 F₀)ˣ := (unitCongThree F₀).map (powMonoidHom N)
  have hUpow_fi : U_pow.FiniteIndex := by
    let Q_u := (𝓞 F₀)ˣ ⧸ U_pow
    have hfg_u : Group.FG (𝓞 F₀)ˣ := Group.fg_iff_monoid_fg.mpr inferInstance
    have hfg_Qu : Group.FG Q_u := Group.fg_of_surjective (QuotientGroup.mk'_surjective U_pow)
    have hfg_add : AddGroup.FG (Additive Q_u) := AddGroup.fg_iff_mul_fg.mpr hfg_Qu
    let k : ℕ := (unitCongThree F₀).index
    have hk_pos : 0 < k := Subgroup.index_pos
    have htors : ∀ a : Additive Q_u, a ∈ addTorsionSubgroup (Additive Q_u) := fun a ↦ by
      obtain ⟨v, hv⟩ := QuotientGroup.mk'_surjective U_pow (Additive.toMul a)
      rw [mem_addTorsionSubgroup_iff]
      refine ⟨k * N, Nat.mul_pos hk_pos (by omega), ?_⟩
      rw [← ofMul_toMul a, ← hv, ← ofMul_pow, ← map_pow]
      have hmem : v ^ (k * N) ∈ U_pow := by
        rw [pow_mul]
        exact ⟨v ^ k, Subgroup.pow_index_mem (unitCongThree F₀) v, rfl⟩
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff (v ^ (k * N))).mpr hmem, ofMul_one]
    have hfin_add : Finite (Additive Q_u) :=
      (finite_and_subsingleton_of_fg_torsion (Additive Q_u) hfg_add htors).1
    have _ : Finite Q_u := Finite.of_equiv (Additive Q_u) Additive.toMul
    exact Subgroup.finiteIndex_of_finite_quotient
  have _ : Finite ((𝓞 F₀)ˣ ⧸ U_pow) := Subgroup.finite_quotient_of_finiteIndex
  let H_sl : Subgroup (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) :=
    pureCongThree F₀ N ⊓ elemSubgroup N (𝓞 F₀)
  have _ : H_sl.FiniteIndex := (finite_index_cong F₀ hN).1
  have _ : Finite (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀) ⧸ H_sl) :=
    Subgroup.finite_quotient_of_finiteIndex
  let detHom : congThreeKer F₀ N →* (𝓞 F₀)ˣ :=
    (Matrix.GeneralLinearGroup.det).comp (congThreeKer F₀ N).subtype
  let hasLift (c : (𝓞 F₀)ˣ ⧸ U_pow) : Prop :=
    ∃ g : congThreeKer F₀ N, QuotientGroup.mk (s := U_pow) (detHom g) = c
  let repU (c : (𝓞 F₀)ˣ ⧸ U_pow) : congThreeKer F₀ N :=
    if h : hasLift c then h.choose else 1
  have hrepU : ∀ (c : (𝓞 F₀)ˣ ⧸ U_pow), hasLift c →
      QuotientGroup.mk (s := U_pow) (detHom (repU c)) = c := fun c hc ↦ by
    dsimp only [repU]; rw [dite_eq_left hc]; exact hc.choose_spec
  let hasSL (d : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀) ⧸ H_sl) : Prop :=
    ∃ x : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀),
      x ∈ pureCongThree F₀ N ∧ QuotientGroup.mk (s := H_sl) x = d
  let repSL (d : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀) ⧸ H_sl) :
      Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀) :=
    if h : hasSL d then h.choose else 1
  have hrepSL : ∀ (d : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀) ⧸ H_sl), hasSL d →
      repSL d ∈ pureCongThree F₀ N ∧ QuotientGroup.mk (s := H_sl) (repSL d) = d := fun d hd ↦ by
    dsimp only [repSL]; rw [dite_eq_left hd]; exact hd.choose_spec
  let repSL3 (d : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀) ⧸ H_sl) : congThreeKer F₀ N :=
    if h : hasSL d then
      ⟨(repSL d).toGL, by
        have hmem := (hrepSL d h).1
        change (repSL d).toGL ∈ congruenceKer F₀ N (natScaleIdeal F₀ 3)
        rw [mem_congruenceKer_iff]
        intro i j
        have h1 := congrFun (congrFun (congrArg Subtype.val hmem) i) j
        simp only [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
          Matrix.SpecialLinearGroup.coe_one] at h1
        have hone : Ideal.Quotient.mk (Ideal.span {(3 : 𝓞 F₀)})
            ((1 : Matrix (Fin N) (Fin N) (𝓞 F₀)) i j) =
            (1 : Matrix (Fin N) (Fin N) (𝓞 F₀ ⧸ Ideal.span {(3 : 𝓞 F₀)})) i j := by
          by_cases hij : i = j
          · subst hij; simp
          · simp [Matrix.one_apply_ne hij]
        rw [← hone, Ideal.Quotient.eq] at h1
        exact h1⟩
    else 1
  let H := (congProdToGL F₀ N).range
  let surjMap : ((𝓞 F₀)ˣ ⧸ U_pow) × (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀) ⧸ H_sl) →
      congThreeKer F₀ N ⧸ H :=
    fun p ↦ QuotientGroup.mk (s := H) (repU p.1 * repSL3 p.2)
  have hsurj : Function.Surjective surjMap := fun q ↦ by
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    let c := QuotientGroup.mk (s := U_pow) (detHom g)
    have hc : hasLift c := ⟨g, rfl⟩
    have hdet_in : detHom ((repU c)⁻¹ * g) ∈ U_pow := by
      rw [map_mul, map_inv]
      exact QuotientGroup.eq.mp (hrepU c hc)
    obtain ⟨u, hu_mem, hu_pow⟩ := hdet_in
    let u3 : unitCongThree F₀ := ⟨u, hu_mem⟩
    let sGL : congThreeKer F₀ N := ⟨scalarUnitGL N u, scalarUnitGL_mem_congThree u3⟩
    let x3 : congThreeKer F₀ N := (repU c)⁻¹ * g * sGL⁻¹
    have hx_det : x3.1.val.det = 1 := by
      have hdet_x : detHom x3 = 1 := by
        dsimp only [x3]
        rw [map_mul, map_inv]
        have hdet_s : detHom sGL = u ^ N := Units.ext <| by
          change (Matrix.diagonal (fun _ : Fin N ↦ (u : 𝓞 F₀))).det = (u : 𝓞 F₀) ^ N
          rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hdet_s, ← hu_pow]
        exact mul_inv_cancel _
      exact congrArg Units.val hdet_x
    let xSL : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀) := ⟨x3.1.val, hx_det⟩
    have hx_pure : xSL ∈ pureCongThree F₀ N := by
      rw [pureCongThree_eq]
      apply Subtype.ext
      ext i j
      simp only [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
        Matrix.SpecialLinearGroup.coe_one]
      have hmem : (x3.1.val - 1) i j ∈ Ideal.span {(3 : 𝓞 F₀)} :=
        (mem_congruenceKer_iff F₀ N (natScaleIdeal F₀ 3) x3.1).mp x3.2 i j
      have hone : Ideal.Quotient.mk (Ideal.span {(3 : 𝓞 F₀)})
          ((1 : Matrix (Fin N) (Fin N) (𝓞 F₀)) i j) =
          (1 : Matrix (Fin N) (Fin N) (𝓞 F₀ ⧸ Ideal.span {(3 : 𝓞 F₀)})) i j := by
        by_cases hij : i = j
        · subst hij; simp
        · simp [Matrix.one_apply_ne hij]
      change Ideal.Quotient.mk (Ideal.span {(3 : 𝓞 F₀)}) (x3.1.val i j) =
        (1 : Matrix (Fin N) (Fin N) (𝓞 F₀ ⧸ Ideal.span {(3 : 𝓞 F₀)})) i j
      rw [← hone, Ideal.Quotient.eq]
      exact hmem
    let d := QuotientGroup.mk (s := H_sl) xSL
    have hd : hasSL d := ⟨xSL, hx_pure, rfl⟩
    have hγ_mem : (repSL d)⁻¹ * xSL ∈ H_sl := QuotientGroup.eq.mp (hrepSL d hd).2
    let γ : congElem F₀ N := ⟨⟨(repSL d)⁻¹ * xSL, hγ_mem.2⟩, hγ_mem.1⟩
    refine ⟨(c, d), QuotientGroup.eq.mpr ?_⟩
    have heq_x : (repSL3 d).1 = (repSL d).toGL := by
      dsimp only [repSL3]; rw [dite_eq_left hd]
    have hprod : (repU c * repSL3 d)⁻¹ * g = congProdToGL F₀ N (γ, u3) := by
      apply Subtype.ext
      have h1 : (repSL3 d)⁻¹ * x3 = ⟨γ.1.1.toGL, congElem_toGL_mem_congThree γ⟩ := by
        apply Subtype.ext
        apply Units.ext
        have : (repSL3 d)⁻¹.1.val = ((repSL d)⁻¹).1 := by
          change ((repSL3 d).1⁻¹).val = _
          rw [heq_x]
          rfl
        change (repSL3 d)⁻¹.1.val * x3.1.val = ((repSL d)⁻¹ * xSL).1
        rw [this]
        rfl
      have h2 : (repU c * repSL3 d)⁻¹ * g = ((repSL3 d)⁻¹ * x3) * sGL := by
        dsimp only [x3]; group
      rw [h2, h1]
      rfl
    rw [hprod]
    exact ⟨(γ, u3), rfl⟩
  have _ : Finite (congThreeKer F₀ N ⧸ H) := Finite.of_surjective surjMap hsurj
  exact Subgroup.finiteIndex_of_finite_quotient

/-- Left action of `CongProdGroup F₀ N` on `VoronoiFace F₀ N` via `congProdToGL`
(`\label{def:br-cvb-prod}`). -/
scoped instance instMulActionCongProdFace (F₀ : Type) [Field F₀] [NumberField F₀] (N : ℕ) :
    MulAction (CongProdGroup F₀ N) (VoronoiFace F₀ N) where
  smul p S := (congProdToGL F₀ N p).1 • S
  one_smul S := by
    change (congProdToGL F₀ N 1).1 • S = S
    rw [map_one]
    exact one_smul _ S
  mul_smul p q S := by
    change (congProdToGL F₀ N (p * q)).1 • S = (congProdToGL F₀ N p).1 • (congProdToGL F₀ N q).1 • S
    rw [map_mul]
    exact mul_smul _ _ S

/-- Trivial stabilizers of `CongProdGroup F₀ N` on `VoronoiFace F₀ N` (`1 ≤ N`)
(`\label{thm:br-cvb-prod}`). -/
theorem stabilizer_congProd_face (F₀ : Type) [Field F₀] [NumberField F₀]
    {N : ℕ} (hN : 1 ≤ N) (S : VoronoiFace F₀ N) :
    MulAction.stabilizer (CongProdGroup F₀ N) S = ⊥ := by
  rw [eq_bot_iff]
  intro p hp
  have hmem : congProdToGL F₀ N p ∈ MulAction.stabilizer (congThreeKer F₀ N) S := hp
  rw [free_cong_face F₀ hN S, Subgroup.mem_bot] at hmem
  exact congProdToGL_injective F₀ hN (hmem.trans (map_one _).symm)

/-- Finiteness of `CongProdGroup F₀ N`-orbits on `VoronoiFace F₀ N` (`5 ≤ N`)
(`\label{thm:br-cvb-prod}`). -/
theorem finite_orbits_congProd_face (F₀ : Type) [Field F₀] [NumberField F₀]
    {N : ℕ} (hN : 5 ≤ N) :
    Finite (MulAction.orbitRel.Quotient (CongProdGroup F₀ N) (VoronoiFace F₀ N)) := by
  classical
  have hfi : (congProdToGL F₀ N).range.FiniteIndex := finiteIndex_congProd F₀ hN
  have _ : Finite (congThreeKer F₀ N ⧸ (congProdToGL F₀ N).range) :=
    Subgroup.finite_quotient_of_finiteIndex
  have h0 := (face_orbit_bound F₀ (by omega : 1 ≤ N) (k := 0) (Nat.zero_le _)).1
  let e0 : VoronoiFace F₀ N ≃ StrictChain (VoronoiFace F₀ N) 0 :=
    { toFun := fun S ↦ ⟨fun _ ↦ S, fun i j hij ↦ absurd hij (by omega)⟩
      invFun := fun σ ↦ σ 0
      left_inv := fun _ ↦ rfl
      right_inv := fun σ ↦ StrictChain.ext (funext fun i ↦ by fin_cases i; rfl) }
  let toOrb0 : MulAction.orbitRel.Quotient (congThreeKer F₀ N) (VoronoiFace F₀ N) →
      MulAction.orbitRel.Quotient (congThreeKer F₀ N) (StrictChain (VoronoiFace F₀ N) 0) :=
    Quotient.map' e0 fun _ _ ⟨g, hg⟩ ↦
      ⟨g, StrictChain.ext (funext fun i ↦ by fin_cases i; exact hg)⟩
  have hinj0 : Function.Injective toOrb0 := fun q₁ q₂ hq ↦
    Quotient.inductionOn₂' q₁ q₂ (fun S₁ S₂ h ↦ by
      obtain ⟨g, hg⟩ := Quotient.exact h
      exact Quotient.sound ⟨g, congrArg (fun τ : StrictChain (VoronoiFace F₀ N) 0 ↦ τ 0) hg⟩) hq
  have _ : Finite (MulAction.orbitRel.Quotient (congThreeKer F₀ N) (VoronoiFace F₀ N)) :=
    Finite.of_injective toOrb0 hinj0
  let surjOrb :
      (congThreeKer F₀ N ⧸ (congProdToGL F₀ N).range) ×
        MulAction.orbitRel.Quotient (congThreeKer F₀ N) (VoronoiFace F₀ N) →
      MulAction.orbitRel.Quotient (CongProdGroup F₀ N) (VoronoiFace F₀ N) :=
    fun p ↦ Quotient.mk'' ((p.1.out⁻¹).1 • p.2.out)
  have hsurj : Function.Surjective surjOrb := fun q ↦ by
    obtain ⟨S, rfl⟩ := Quotient.exists_rep q
    let o : MulAction.orbitRel.Quotient (congThreeKer F₀ N) (VoronoiFace F₀ N) := Quotient.mk'' S
    obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq o)
    let c : congThreeKer F₀ N ⧸ (congProdToGL F₀ N).range := QuotientGroup.mk g
    obtain ⟨p, hp⟩ := QuotientGroup.eq.mp (Quotient.out_eq c)
    refine ⟨(c, o), Quotient.sound ⟨p, ?_⟩⟩
    change (congProdToGL F₀ N p).1 • S = (c.out⁻¹).1 • o.out
    have hval : (congProdToGL F₀ N p).1 = (c.out⁻¹ * g).1 := congrArg Subtype.val hp
    rw [hval, Subgroup.coe_mul, mul_smul]
    exact congrArg ((c.out⁻¹).1 • ·) hg
  exact Finite.of_surjective surjOrb hsurj

/-! ### 3. Equivariant `ArchHermSpace ≃L[ℝ] hermSubspace` Bridge -/

/-- Public dual congruence action `g •_dual q = (g_σ q_σ g_σ*)_σ` of `GL_N(𝓞 F)` on
`hermSubspace F N` (`\label{def:br-cvb-bridge}`). -/
def hermDualAct (F : Type) [Field F] [NumberField F] {N : ℕ}
    (g : GL (Fin N) (𝓞 F)) (q : ↥(hermSubspace F N)) : ↥(hermSubspace F N) :=
  dualHerm F g q

/-- Public primal congruence action `g •_primal y = (g_σ* y_σ g_σ)_σ` of `GL_N(𝓞 F)` on
`hermSubspace F N` (`\label{def:br-cvb-bridge}`). -/
def hermPrimalAct (F : Type) [Field F] [NumberField F] {N : ℕ}
    (g : GL (Fin N) (𝓞 F)) (y : ↥(hermSubspace F N)) : ↥(hermSubspace F N) :=
  primalHerm F g y

/-- Matrix evaluation of `hermDualAct` (`\label{prop:br-cvb-bridge}`). -/
theorem fromHerm_hermDualAct (F : Type) [Field F] [NumberField F] {N : ℕ}
    (g : GL (Fin N) (𝓞 F)) (q : ↥(hermSubspace F N)) :
    fromHerm (hermDualAct F g q) = fun σ ↦
      (g.val.map (σ.comp (algebraMap (𝓞 F) F))) * fromHerm q σ *
        (g.val.map (σ.comp (algebraMap (𝓞 F) F)))ᴴ :=
  dualHerm_eval F g q

/-- Matrix evaluation of `hermPrimalAct` (`\label{prop:br-cvb-bridge}`). -/
theorem fromHerm_hermPrimalAct (F : Type) [Field F] [NumberField F] {N : ℕ}
    (g : GL (Fin N) (𝓞 F)) (y : ↥(hermSubspace F N)) :
    fromHerm (hermPrimalAct F g y) = archCongruence F g (fromHerm y) :=
  fromHerm_primal F g y

/-- Inner-product duality `⟪hermDualAct g q, hermPrimalAct g⁻¹ y⟫ = ⟪q, y⟫`
(`\label{prop:br-cvb-bridge}`). -/
theorem inner_hermDual_primal (F : Type) [Field F] [NumberField F] {N : ℕ}
    (g : GL (Fin N) (𝓞 F)) (q y : ↥(hermSubspace F N)) :
    inner ℝ (hermDualAct F g q) (hermPrimalAct F g⁻¹ y) = inner ℝ q y :=
  inner_dual_primal F g q y

/-- Dual action preserves `archCone F N` (`\label{prop:br-cvb-bridge}`). -/
theorem hermDualAct_mem_cone (F : Type) [Field F] [NumberField F] {N : ℕ}
    (g : GL (Fin N) (𝓞 F)) {q : ↥(hermSubspace F N)} (hq : q ∈ archCone F N) :
    hermDualAct F g q ∈ archCone F N :=
  dualHerm_cone F g hq

/-- Dual action on `rankOneHerm` (`\label{prop:br-cvb-bridge}`). -/
theorem hermDualAct_rankOne (F : Type) [Field F] [NumberField F] {N : ℕ}
    (g : GL (Fin N) (𝓞 F)) (v : Fin N → 𝓞 F) :
    hermDualAct F g (rankOneHerm F v) = rankOneHerm F (g.val *ᵥ v) :=
  dual_rank_eq F g v

/-- Dual action equivariance on `faceSet` (`\label{prop:br-cvb-bridge}`). -/
theorem faceSet_hermDualAct (F : Type) [Field F] [NumberField F] {N : ℕ}
    (g : GL (Fin N) (𝓞 F)) (q : ↥(hermSubspace F N)) :
    faceSet F (hermDualAct F g q) = (fun v ↦ g.val *ᵥ v) '' faceSet F q :=
  faceSet_dual F g q

/-- Multiplicativity of `hermDualAct` (`\label{prop:br-cvb-bridge}`). -/
theorem hermDualAct_mul (F : Type) [Field F] [NumberField F] {N : ℕ}
    (g₁ g₂ : GL (Fin N) (𝓞 F)) (q : ↥(hermSubspace F N)) :
    hermDualAct F (g₁ * g₂) q = hermDualAct F g₁ (hermDualAct F g₂ q) :=
  fromHerm_inj <| funext fun σ ↦ by
    rw [fromHerm_hermDualAct, fromHerm_hermDualAct, fromHerm_hermDualAct]
    let φ : 𝓞 F →+* ℂ := σ.comp (algebraMap (𝓞 F) F)
    have hmul : (g₁ * g₂).val.map φ = g₁.val.map φ * g₂.val.map φ :=
      (φ.mapMatrix).map_mul g₁.val g₂.val
    dsimp only
    rw [hmul, conjTranspose_mul]
    simp only [φ, Matrix.mul_assoc]

/-- Identity law for `hermDualAct` (`\label{prop:br-cvb-bridge}`). -/
theorem hermDualAct_one (F : Type) [Field F] [NumberField F] {N : ℕ}
    (q : ↥(hermSubspace F N)) :
    hermDualAct F 1 q = q :=
  fromHerm_inj <| funext fun σ ↦ by
    rw [fromHerm_hermDualAct]
    have h1 : ((1 : GL (Fin N) (𝓞 F)).val).map (σ.comp (algebraMap (𝓞 F) F)) = 1 :=
      ((σ.comp (algebraMap (𝓞 F) F)).mapMatrix).map_one
    dsimp only
    rw [h1, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- Multiplicativity of `hermPrimalAct` (`\label{prop:br-cvb-bridge}`). -/
theorem hermPrimalAct_mul (F : Type) [Field F] [NumberField F] {N : ℕ}
    (g₁ g₂ : GL (Fin N) (𝓞 F)) (y : ↥(hermSubspace F N)) :
    hermPrimalAct F (g₁ * g₂) y = hermPrimalAct F g₂ (hermPrimalAct F g₁ y) :=
  fromHerm_inj <| by
    rw [fromHerm_hermPrimalAct, fromHerm_hermPrimalAct, fromHerm_hermPrimalAct,
      archCongruence_mul]

/-- Identity law for `hermPrimalAct` (`\label{prop:br-cvb-bridge}`). -/
theorem hermPrimalAct_one (F : Type) [Field F] [NumberField F] {N : ℕ}
    (y : ↥(hermSubspace F N)) :
    hermPrimalAct F 1 y = y :=
  fromHerm_inj <| by rw [fromHerm_hermPrimalAct, archCongruence_one]

/-- Place-embedding identity for the archimedean bridge (`\label{prop:br-cvb-bridge}`). -/
theorem mk_realFieldHom {F₀ : Type} [Field F₀] (w : RealPlace F₀) :
    InfinitePlace.mk (Complex.ofRealHom.comp (realFieldHom w)) = w.1 := by
  ext x
  change ‖(realFieldHom w x : ℂ)‖ = w.1 x
  rw [Complex.norm_real, realFieldHom_norm]

/-- Place-embedding identity for the archimedean bridge (`\label{prop:br-cvb-bridge}`). -/
theorem mk_cpxFieldHom {F₀ : Type} [Field F₀] (w : ComplexPlace F₀) :
    InfinitePlace.mk (cpxFieldHom w) = w.1 := by
  ext x
  change ‖cpxFieldHom w x‖ = w.1 x
  exact cpxFieldHom_norm w x

/-- Place-embedding identity for the archimedean bridge (`\label{prop:br-cvb-bridge}`). -/
theorem emb_eq_realFieldHom {F₀ : Type} [Field F₀] (σ : F₀ →+* ℂ)
    (hR : (InfinitePlace.mk σ).IsReal) :
    σ = Complex.ofRealHom.comp (realFieldHom ⟨InfinitePlace.mk σ, hR⟩) := by
  have hmk : InfinitePlace.mk (Complex.ofRealHom.comp (realFieldHom ⟨InfinitePlace.mk σ, hR⟩)) =
      InfinitePlace.mk σ := mk_realFieldHom ⟨InfinitePlace.mk σ, hR⟩
  rcases InfinitePlace.mk_eq_iff.mp hmk with h | h
  · exact h.symm
  · have hconj : ComplexEmbedding.conjugate
        (Complex.ofRealHom.comp (realFieldHom ⟨InfinitePlace.mk σ, hR⟩)) =
        Complex.ofRealHom.comp (realFieldHom ⟨InfinitePlace.mk σ, hR⟩) := by
      ext x; simp [ComplexEmbedding.conjugate_coe_eq]
    rw [hconj] at h
    exact h.symm

/-- Place-embedding identity for the archimedean bridge (`\label{prop:br-cvb-bridge}`). -/
theorem emb_eq_cpxFieldHom_or_conj {F₀ : Type} [Field F₀] (σ : F₀ →+* ℂ)
    (hC : (InfinitePlace.mk σ).IsComplex) :
    σ = cpxFieldHom ⟨InfinitePlace.mk σ, hC⟩ ∨
      σ = ComplexEmbedding.conjugate (cpxFieldHom ⟨InfinitePlace.mk σ, hC⟩) := by
  have hmk : InfinitePlace.mk (cpxFieldHom ⟨InfinitePlace.mk σ, hC⟩) = InfinitePlace.mk σ :=
    mk_cpxFieldHom ⟨InfinitePlace.mk σ, hC⟩
  rcases InfinitePlace.mk_eq_iff.mp hmk with h | h
  · exact Or.inl h.symm
  · exact Or.inr h.symm

/-- Place-embedding identity for the archimedean bridge (`\label{prop:br-cvb-bridge}`). -/
theorem cpxFieldHom_ne_conj {F₀ : Type} [Field F₀] (w : ComplexPlace F₀) :
    ComplexEmbedding.conjugate (cpxFieldHom w) ≠ cpxFieldHom w := by
  intro heq
  have hreal : ComplexEmbedding.IsReal (cpxFieldHom w) :=
    ComplexEmbedding.isReal_iff.mpr heq
  have hw_real : w.1.IsReal := ⟨cpxFieldHom w, hreal, mk_cpxFieldHom w⟩
  exact (InfinitePlace.not_isReal_iff_isComplex.mpr w.2) hw_real

/-- Matrix-family realization of `ArchHermSpace F₀ N` indexed by `F₀ →+* ℂ`
(`\label{def:br-cvb-bridge}`). -/
@[expose]
def toRyshkovFamily {F₀ : Type} [Field F₀] {N : ℕ}
    (H : ArchHermSpace F₀ N) (σ : F₀ →+* ℂ) : Matrix (Fin N) (Fin N) ℂ := by
  classical
  exact if hR : (InfinitePlace.mk σ).IsReal then
    ((H.1 ⟨InfinitePlace.mk σ, hR⟩).1).map Complex.ofReal
  else
    let w : ComplexPlace F₀ := ⟨InfinitePlace.mk σ, InfinitePlace.not_isReal_iff_isComplex.mp hR⟩
    if σ = cpxFieldHom w then (H.2 w).1 else ((H.2 w).1).map star

private theorem toRyshkovFamily_herm {F₀ : Type} [Field F₀] {N : ℕ}
    (H : ArchHermSpace F₀ N) (σ : F₀ →+* ℂ) :
    (toRyshkovFamily H σ).IsHermitian := by
  classical
  unfold toRyshkovFamily
  by_cases hR : (InfinitePlace.mk σ).IsReal
  · rw [dite_eq_left hR]
    rw [Matrix.IsHermitian, ← Matrix.ext_iff]
    intro i j
    have hij : (H.1 ⟨InfinitePlace.mk σ, hR⟩).1 j i = (H.1 ⟨InfinitePlace.mk σ, hR⟩).1 i j := by
      simpa [Matrix.conjTranspose_apply] using
        congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M i j)
          (Matrix.isHermitian_iff_isSelfAdjoint.mpr (H.1 ⟨InfinitePlace.mk σ, hR⟩).2).eq
    simp [Matrix.conjTranspose_apply, hij]
  · rw [dite_eq_right hR]
    dsimp only
    split_ifs with hEq
    · exact Matrix.isHermitian_iff_isSelfAdjoint.mpr
        (H.2 ⟨InfinitePlace.mk σ, InfinitePlace.not_isReal_iff_isComplex.mp hR⟩).2
    · rw [Matrix.IsHermitian, ← Matrix.ext_iff]
      intro i j
      have hij := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M i j)
        (Matrix.isHermitian_iff_isSelfAdjoint.mpr
          (H.2 ⟨InfinitePlace.mk σ, InfinitePlace.not_isReal_iff_isComplex.mp hR⟩).2).eq
      simpa [Matrix.conjTranspose_apply] using congrArg star hij

private theorem toRyshkovFamily_conj {F₀ : Type} [Field F₀] {N : ℕ}
    (H : ArchHermSpace F₀ N) (σ : F₀ →+* ℂ) :
    toRyshkovFamily H (ComplexEmbedding.conjugate σ) = (toRyshkovFamily H σ).map star := by
  classical
  unfold toRyshkovFamily
  have hmk : InfinitePlace.mk (ComplexEmbedding.conjugate σ) = InfinitePlace.mk σ :=
    InfinitePlace.mk_conjugate_eq σ
  by_cases hR : (InfinitePlace.mk σ).IsReal
  · have hR' : (InfinitePlace.mk (ComplexEmbedding.conjugate σ)).IsReal := hmk.symm ▸ hR
    rw [dite_eq_left hR', dite_eq_left hR]
    have hsub : (⟨InfinitePlace.mk (ComplexEmbedding.conjugate σ), hR'⟩ : RealPlace F₀) =
        ⟨InfinitePlace.mk σ, hR⟩ := Subtype.ext hmk
    rw [hsub]; ext i j; simp
  · have hR' : ¬ (InfinitePlace.mk (ComplexEmbedding.conjugate σ)).IsReal := hmk.symm ▸ hR
    rw [dite_eq_right hR', dite_eq_right hR]
    dsimp only
    let w : ComplexPlace F₀ := ⟨InfinitePlace.mk σ, InfinitePlace.not_isReal_iff_isComplex.mp hR⟩
    have hsub : (⟨InfinitePlace.mk (ComplexEmbedding.conjugate σ),
        InfinitePlace.not_isReal_iff_isComplex.mp hR'⟩ : ComplexPlace F₀) = w := Subtype.ext hmk
    change (if ComplexEmbedding.conjugate σ = cpxFieldHom _ then _ else _) =
      (if σ = cpxFieldHom w then (H.2 w).1 else (H.2 w).1.map star).map star
    rw [hsub]
    rcases emb_eq_cpxFieldHom_or_conj σ w.2 with hσ | hσ
    · have hne : ComplexEmbedding.conjugate σ ≠ cpxFieldHom w := by
        rw [hσ]; exact cpxFieldHom_ne_conj w
      rw [ite_eq_right hne, ite_eq_left hσ]
    · have heq : ComplexEmbedding.conjugate σ = cpxFieldHom w := by
        rw [hσ]; ext x; simp; rfl
      have hne : σ ≠ cpxFieldHom w := by
        rw [hσ]; exact cpxFieldHom_ne_conj w
      rw [ite_eq_left heq, ite_eq_right hne]
      ext i j; simp

private theorem toRyshkovFamily_add {F₀ : Type} [Field F₀] {N : ℕ}
    (H₁ H₂ : ArchHermSpace F₀ N) :
    toRyshkovFamily (H₁ + H₂) = toRyshkovFamily H₁ + toRyshkovFamily H₂ := by
  classical
  funext σ
  change toRyshkovFamily (H₁ + H₂) σ = toRyshkovFamily H₁ σ + toRyshkovFamily H₂ σ
  unfold toRyshkovFamily
  by_cases hR : (InfinitePlace.mk σ).IsReal
  · simp only [hR, ↓reduceDIte]; ext i j
    exact Complex.ofReal_add _ _
  · simp only [hR, ↓reduceDIte]
    split_ifs
    · ext i j; rfl
    · ext i j; exact map_add (starRingEnd ℂ) _ _

private theorem toRyshkovFamily_smul {F₀ : Type} [Field F₀] {N : ℕ}
    (c : ℝ) (H : ArchHermSpace F₀ N) :
    toRyshkovFamily (c • H) = c • toRyshkovFamily H := by
  classical
  funext σ
  change toRyshkovFamily (c • H) σ = c • toRyshkovFamily H σ
  unfold toRyshkovFamily
  by_cases hR : (InfinitePlace.mk σ).IsReal
  · simp only [hR, ↓reduceDIte]; ext i j
    exact Complex.ofReal_mul _ _
  · simp only [hR, ↓reduceDIte]
    split_ifs
    · ext i j; exact Complex.real_smul ..
    · ext i j
      change (starRingEnd ℂ) ((c : ℂ) * _) = (c : ℂ) * (starRingEnd ℂ) _
      rw [map_mul, Complex.conj_ofReal]

/-- Canonical continuous linear equivalence `ArchHermSpace F₀ N ≃L[ℝ] ↥(hermSubspace F₀ N)`
(`\label{def:br-cvb-bridge}`). -/
def archHermToRyshkov (F₀ : Type) [Field F₀] [NumberField F₀] (N : ℕ) :
    ArchHermSpace F₀ N ≃L[ℝ] ↥(hermSubspace F₀ N) := by
  let _ : FiniteDimensional ℝ (ArchHermSpace F₀ N) := inferInstance
  let _ : FiniteDimensional ℝ ↥(hermSubspace F₀ N) :=
    FiniteDimensional.finiteDimensional_submodule (hermSubspace F₀ N)
  let fwd : ArchHermSpace F₀ N →ₗ[ℝ] ↥(hermSubspace F₀ N) :=
    { toFun := fun H ↦ (exists_herm_family F₀ (toRyshkovFamily H)
          (toRyshkovFamily_herm H) (toRyshkovFamily_conj H)).choose
      map_add' := fun H₁ H₂ ↦ fromHerm_inj <| by
        rw [fromHerm_add,
          (exists_herm_family F₀ _ (toRyshkovFamily_herm (H₁ + H₂))
            (toRyshkovFamily_conj (H₁ + H₂))).choose_spec,
          (exists_herm_family F₀ _ (toRyshkovFamily_herm H₁)
            (toRyshkovFamily_conj H₁)).choose_spec,
          (exists_herm_family F₀ _ (toRyshkovFamily_herm H₂)
            (toRyshkovFamily_conj H₂)).choose_spec,
          toRyshkovFamily_add]
      map_smul' := fun c H ↦ fromHerm_inj <| by
        rw [RingHom.id_apply, fromHerm_smul,
          (exists_herm_family F₀ _ (toRyshkovFamily_herm (c • H))
            (toRyshkovFamily_conj (c • H))).choose_spec,
          (exists_herm_family F₀ _ (toRyshkovFamily_herm H)
            (toRyshkovFamily_conj H)).choose_spec,
          toRyshkovFamily_smul] }
  let bwdFun : ↥(hermSubspace F₀ N) → ArchHermSpace F₀ N := fun y ↦
    (fun w ↦ ⟨(fromHerm y (Complex.ofRealHom.comp (realFieldHom w))).map Complex.re, by
        change IsSelfAdjoint _
        rw [← Matrix.isHermitian_iff_isSelfAdjoint, Matrix.IsHermitian, ← Matrix.ext_iff]
        intro i j
        have hij := congrArg Complex.re
          (fromHerm_herm y (Complex.ofRealHom.comp (realFieldHom w)) i j)
        simpa [Matrix.conjTranspose_apply] using hij⟩,
     fun w ↦ ⟨fromHerm y (cpxFieldHom w), Matrix.isHermitian_iff_isSelfAdjoint.mp (y.2.1 _)⟩)
  have hleft : LeftInverse bwdFun fwd := fun H ↦ by
    have hspec : fromHerm (fwd H) = toRyshkovFamily H :=
      (exists_herm_family F₀ _ (toRyshkovFamily_herm H) (toRyshkovFamily_conj H)).choose_spec
    refine Prod.ext (funext fun w ↦ Subtype.ext <| Matrix.ext fun i j ↦ ?_)
      (funext fun w ↦ Subtype.ext <| Matrix.ext fun i j ↦ ?_)
    · change (fromHerm (fwd H) (Complex.ofRealHom.comp (realFieldHom w)) i j).re = (H.1 w).1 i j
      rw [hspec]; unfold toRyshkovFamily
      have hmk := mk_realFieldHom w
      have hR : (InfinitePlace.mk (Complex.ofRealHom.comp (realFieldHom w))).IsReal := hmk ▸ w.2
      simp only [hR, ↓reduceDIte]
      have hw : (⟨InfinitePlace.mk (Complex.ofRealHom.comp (realFieldHom w)), hR⟩ :
          RealPlace F₀) = w := Subtype.ext hmk
      rw [hw]; simp
    · change fromHerm (fwd H) (cpxFieldHom w) i j = (H.2 w).1 i j
      rw [hspec]; unfold toRyshkovFamily
      have hmk := mk_cpxFieldHom w
      have hR : ¬ (InfinitePlace.mk (cpxFieldHom w)).IsReal := by
        rw [hmk]; exact InfinitePlace.not_isReal_iff_isComplex.mpr w.2
      simp only [hR, ↓reduceDIte]
      have hw : (⟨InfinitePlace.mk (cpxFieldHom w),
          InfinitePlace.not_isReal_iff_isComplex.mp hR⟩ : ComplexPlace F₀) = w := Subtype.ext hmk
      simp [hw]
  have hright : RightInverse bwdFun fwd := fun y ↦ fromHerm_inj <| funext fun σ ↦ by
    classical
    have hspec : fromHerm (fwd (bwdFun y)) = toRyshkovFamily (bwdFun y) :=
      (exists_herm_family F₀ _ (toRyshkovFamily_herm (bwdFun y))
        (toRyshkovFamily_conj (bwdFun y))).choose_spec
    rw [hspec]; unfold toRyshkovFamily
    by_cases hR : (InfinitePlace.mk σ).IsReal
    · simp only [hR, ↓reduceDIte]
      have hσ := emb_eq_realFieldHom σ hR
      have hreal_ent : ∀ i j : Fin N, (fromHerm y σ i j).im = 0 := fun i j ↦ by
        have hconj := congrFun (congrFun (y.2.2 σ) i) j
        have hσc : ComplexEmbedding.conjugate σ = σ := by
          rw [hσ]; ext x; simp [ComplexEmbedding.conjugate_coe_eq]
        rw [hσc] at hconj
        have hconj' : fromHerm y σ i j = star (fromHerm y σ i j) := hconj
        exact Complex.conj_eq_iff_im.mp hconj'.symm
      ext i j; apply Complex.ext
      · simp [bwdFun, ← hσ]
      · simp [hreal_ent i j]
    · simp only [hR, ↓reduceDIte]
      let w : ComplexPlace F₀ := ⟨InfinitePlace.mk σ, InfinitePlace.not_isReal_iff_isComplex.mp hR⟩
      rcases emb_eq_cpxFieldHom_or_conj σ w.2 with hσ | hσ
      · simp [bwdFun, ← hσ]
      · have hne : σ ≠ cpxFieldHom w := by rw [hσ]; exact cpxFieldHom_ne_conj w
        have hσ' : σ = ComplexEmbedding.conjugate (cpxFieldHom w) := hσ
        change (if σ = cpxFieldHom w then ((bwdFun y).2 w).1 else ((bwdFun y).2 w).1.map star) = _
        rw [ite_eq_right hne, hσ']
        exact (y.2.2 (cpxFieldHom w)).symm
  exact (LinearEquiv.ofBijective fwd ⟨hleft.injective, hright.surjective⟩).toContinuousLinearEquiv

/-- Matrix evaluation of `archHermToRyshkov` at every complex embedding `σ : F₀ →+* ℂ`
(`\label{prop:br-cvb-bridge}`). -/
theorem fromHerm_archHermToRyshkov {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    (H : ArchHermSpace F₀ N) :
    fromHerm (archHermToRyshkov F₀ N H) = toRyshkovFamily H :=
  (exists_herm_family F₀ (toRyshkovFamily H)
    (toRyshkovFamily_herm H) (toRyshkovFamily_conj H)).choose_spec

private theorem posDef_map_ofReal_iff {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) :
    (A.map Complex.ofReal).PosDef ↔ A.PosDef := by
  constructor
  · intro hC
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hA fun x hx ↦ ?_
    let xc : Fin N → ℂ := fun i ↦ (x i : ℂ)
    have hxc : xc ≠ 0 := fun h0 ↦ hx (funext fun i ↦ Complex.ofReal_eq_zero.mp (congrFun h0 i))
    have hpos := (Complex.lt_def.mp (hC.dotProduct_mulVec_pos hxc)).1
    have heq : (star xc ⬝ᵥ (A.map Complex.ofReal *ᵥ xc)).re = star x ⬝ᵥ (A *ᵥ x) := by
      simp [xc, dotProduct, mulVec, Finset.mul_sum, Complex.re_sum]
    simpa [heq] using hpos
  · intro hR
    have hHc : (A.map Complex.ofReal).IsHermitian := by
      rw [Matrix.IsHermitian, ← Matrix.ext_iff]
      intro i j
      have hij : A j i = A i j := by
        simpa [Matrix.conjTranspose_apply] using
          congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M i j) hA.eq
      simp [Matrix.conjTranspose_apply, hij]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHc fun z hz ↦ ?_
    let xr : Fin N → ℝ := fun i ↦ (z i).re
    let xi : Fin N → ℝ := fun i ↦ (z i).im
    have hsplit : star z ⬝ᵥ (A.map Complex.ofReal *ᵥ z) =
        ((star xr ⬝ᵥ (A *ᵥ xr) + star xi ⬝ᵥ (A *ᵥ xi) : ℝ) : ℂ) := by
      have hsym : ∀ i j, A j i = A i j := fun i j ↦ by
        simpa [Matrix.conjTranspose_apply] using
          congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M i j) hA.eq
      apply Complex.ext
      · simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum,
          Complex.ofReal_re, Matrix.map_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_im,
          zero_mul, sub_zero, add_zero, Complex.star_def, Complex.conj_re, Complex.conj_im,
          neg_mul, sub_neg_eq_add, star_trivial, xr, xi]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
      · simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, Complex.im_sum,
          Complex.ofReal_im, Matrix.map_apply, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
          zero_mul, sub_zero, add_zero, Complex.star_def, Complex.conj_re, Complex.conj_im,
          neg_mul, xr, xi]
        have hswap : ∑ i : Fin N, ∑ j : Fin N, (z i).im * (A i j * (z j).re) =
            ∑ i : Fin N, ∑ j : Fin N, (z i).re * (A i j * (z j).im) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [hsym j i]; ring
        simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, hswap, add_neg_cancel]
    rw [hsplit, Complex.lt_def]
    refine ⟨?_, by simp⟩
    simp only [Complex.zero_re, Complex.ofReal_re]
    have hnn_r : 0 ≤ star xr ⬝ᵥ (A *ᵥ xr) :=
      if h : xr = 0 then by simp [h] else (hR.dotProduct_mulVec_pos h).le
    have hnn_i : 0 ≤ star xi ⬝ᵥ (A *ᵥ xi) :=
      if h : xi = 0 then by simp [h] else (hR.dotProduct_mulVec_pos h).le
    by_cases hr0 : xr = 0
    · have hi0 : xi ≠ 0 := fun hi ↦ hz (funext fun k ↦ Complex.ext (congrFun hr0 k) (congrFun hi k))
      linarith [hR.dotProduct_mulVec_pos hi0]
    · linarith [hR.dotProduct_mulVec_pos hr0]

private theorem posDef_map_star_iff {N : ℕ} {B : Matrix (Fin N) (Fin N) ℂ} (hB : B.IsHermitian) :
    (B.map star).PosDef ↔ B.PosDef := by
  have h1 : ∀ (M : Matrix (Fin N) (Fin N) ℂ), M.IsHermitian → M.PosDef → (M.map star).PosDef := by
    intro M hM hMp
    have hMs : (M.map star).IsHermitian := by
      rw [Matrix.IsHermitian, ← Matrix.ext_iff]
      intro i j
      have hij := congrArg (fun X : Matrix (Fin N) (Fin N) ℂ ↦ X i j) hM.eq
      simpa [Matrix.conjTranspose_apply] using congrArg star hij
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hMs fun z hz ↦ ?_
    have hzs : star z ≠ 0 := fun h0 ↦ hz (by simpa using congrArg star h0)
    have hpos := hMp.dotProduct_mulVec_pos hzs
    have heq : star z ⬝ᵥ (M.map star *ᵥ z) = star (star (star z) ⬝ᵥ (M *ᵥ star z)) := by
      simp [dotProduct, mulVec, Finset.mul_sum, star_sum]
    rw [heq, Complex.lt_def]
    have hp := Complex.lt_def.mp hpos
    simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.zero_re,
      Complex.zero_im] at hp ⊢
    exact ⟨hp.1, by linarith [hp.2]⟩
  refine ⟨fun hs ↦ ?_, h1 B hB⟩
  have hss : (B.map star).map star = B := by ext i j; simp
  rw [← hss]
  exact h1 (B.map star) hs.1 hs

/-- Positive-cone preservation under `archHermToRyshkov` (`\label{prop:br-cvb-bridge}`). -/
theorem archHermToRyshkov_mem_cone_iff {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    (H : ArchHermSpace F₀ N) :
    archHermToRyshkov F₀ N H ∈ archCone F₀ N ↔ H ∈ archPosConeOpens F₀ N := by
  rw [mem_archPosConeOpens]
  constructor
  · intro hC
    refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩
    · have hσ := hC.1 (Complex.ofRealHom.comp (realFieldHom w))
      rw [fromHerm_archHermToRyshkov] at hσ
      unfold toRyshkovFamily at hσ
      have hmk := mk_realFieldHom w
      have hR : (InfinitePlace.mk (Complex.ofRealHom.comp (realFieldHom w))).IsReal := hmk ▸ w.2
      simp only [hR, ↓reduceDIte] at hσ
      have hw : (⟨InfinitePlace.mk (Complex.ofRealHom.comp (realFieldHom w)), hR⟩ :
          RealPlace F₀) = w := Subtype.ext hmk
      rw [hw] at hσ
      exact (posDef_map_ofReal_iff (Matrix.isHermitian_iff_isSelfAdjoint.mpr (H.1 w).2)).mp hσ
    · have hσ := hC.1 (cpxFieldHom w)
      rw [fromHerm_archHermToRyshkov] at hσ
      unfold toRyshkovFamily at hσ
      have hmk := mk_cpxFieldHom w
      have hR : ¬ (InfinitePlace.mk (cpxFieldHom w)).IsReal := by
        rw [hmk]; exact InfinitePlace.not_isReal_iff_isComplex.mpr w.2
      simp only [hR, ↓reduceDIte] at hσ
      have hw : (⟨InfinitePlace.mk (cpxFieldHom w),
          InfinitePlace.not_isReal_iff_isComplex.mp hR⟩ : ComplexPlace F₀) = w := Subtype.ext hmk
      simpa [hw] using hσ
  · intro hP
    refine ⟨fun σ ↦ ?_, (archHermToRyshkov F₀ N H).2.2⟩
    rw [fromHerm_archHermToRyshkov]
    unfold toRyshkovFamily
    by_cases hR : (InfinitePlace.mk σ).IsReal
    · simp only [hR, ↓reduceDIte]
      exact (posDef_map_ofReal_iff (Matrix.isHermitian_iff_isSelfAdjoint.mpr (H.1 _).2)).mpr
        (hP.1 _)
    · simp only [hR, ↓reduceDIte]
      split_ifs
      · exact hP.2 _
      · exact (posDef_map_star_iff (Matrix.isHermitian_iff_isSelfAdjoint.mpr (H.2 _).2)).mpr
          (hP.2 _)

/-- Positive-cone bijection `ArchPosCone F₀ N → ↥(archCone F₀ N)`
(`\label{def:br-cvb-bridge}`). -/
@[expose]
def archPosConeToRyshkov {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    (P : ArchPosCone F₀ N) : ↥(archCone F₀ N) :=
  ⟨archHermToRyshkov F₀ N P.1, (archHermToRyshkov_mem_cone_iff P.1).mpr P.2⟩

/-- Orbit map `g ↦ g · I ∈ ↥(archCone F₀ N)` on `ArchProd F₀ N`
(`\label{def:br-cvb-bridge}`). -/
@[expose]
def archProdToRyshkov {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    (g : ArchProd F₀ N) : ↥(archCone F₀ N) :=
  archPosConeToRyshkov (archConeAct g (archConeBasepoint F₀ N))

/-- Exact `SL_N(𝓞 F₀)` equivariance of `archHermToRyshkov` (`\label{prop:br-cvb-bridge}`). -/
theorem archHermToRyshkov_archEmbed {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    (γ : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) (H : ArchHermSpace F₀ N) :
    archHermToRyshkov F₀ N (archHermAct (archEmbed F₀ N γ) H) =
      hermDualAct F₀ γ.toGL (archHermToRyshkov F₀ N H) := by
  classical
  apply fromHerm_inj
  funext σ
  rw [fromHerm_archHermToRyshkov, fromHerm_hermDualAct, fromHerm_archHermToRyshkov]
  dsimp only
  unfold toRyshkovFamily
  by_cases hR : (InfinitePlace.mk σ).IsReal
  · simp only [hR, ↓reduceDIte]
    let w : RealPlace F₀ := ⟨InfinitePlace.mk σ, hR⟩
    have hσ := emb_eq_realFieldHom σ hR
    have hγ : ((archEmbed F₀ N γ).1 w).1.map Complex.ofReal =
        γ.1.map (σ.comp (algebraMap (𝓞 F₀) F₀)) := by
      ext i j
      simp only [Matrix.map_apply, RingHom.comp_apply]
      rw [archEmbed_fst, hσ]
      rfl
    have hγH : (((archEmbed F₀ N γ).1 w).1ᴴ).map Complex.ofReal =
        (γ.1.map (σ.comp (algebraMap (𝓞 F₀) F₀)))ᴴ := by
      ext i j
      simp only [Matrix.map_apply, Matrix.conjTranspose_apply, RingHom.comp_apply, star_trivial,
        Complex.star_def]
      rw [archEmbed_fst, hσ]
      simp [w]
    change (((archEmbed F₀ N γ).1 w).1 * (H.1 w).1 * ((archEmbed F₀ N γ).1 w).1ᴴ).map
        Complex.ofRealHom = _
    rw [Matrix.map_mul, Matrix.map_mul]
    change (((archEmbed F₀ N γ).1 w).1).map Complex.ofReal * ((H.1 w).1).map Complex.ofReal *
        (((archEmbed F₀ N γ).1 w).1ᴴ).map Complex.ofReal = _
    rw [hγ, hγH]
    rfl
  · simp only [hR, ↓reduceDIte]
    let w : ComplexPlace F₀ := ⟨InfinitePlace.mk σ, InfinitePlace.not_isReal_iff_isComplex.mp hR⟩
    change (if σ = cpxFieldHom w then ((archHermAct (archEmbed F₀ N γ) H).2 w).1
      else ((archHermAct (archEmbed F₀ N γ) H).2 w).1.map star) =
      γ.1.map (σ.comp (algebraMap (𝓞 F₀) F₀)) *
        (if σ = cpxFieldHom w then (H.2 w).1 else (H.2 w).1.map star) *
        (γ.1.map (σ.comp (algebraMap (𝓞 F₀) F₀)))ᴴ
    rcases emb_eq_cpxFieldHom_or_conj σ w.2 with hσ | hσ
    · rw [ite_eq_left hσ, ite_eq_left hσ]
      have hγ : ((archEmbed F₀ N γ).2 w).1 = γ.1.map (σ.comp (algebraMap (𝓞 F₀) F₀)) := by
        ext i j
        simp only [Matrix.map_apply, RingHom.comp_apply]
        rw [archEmbed_snd, hσ]
        simp [Matrix.SpecialLinearGroup.map_apply_coe, w]
      change ((archEmbed F₀ N γ).2 w).1 * (H.2 w).1 * ((archEmbed F₀ N γ).2 w).1ᴴ = _
      rw [hγ]
    · have hne : σ ≠ cpxFieldHom w := by rw [hσ]; exact cpxFieldHom_ne_conj w
      rw [ite_eq_right hne, ite_eq_right hne]
      have hγ : (((archEmbed F₀ N γ).2 w).1).map (starRingEnd ℂ) =
          γ.1.map (σ.comp (algebraMap (𝓞 F₀) F₀)) := by
        ext i j
        simp only [Matrix.map_apply, RingHom.comp_apply]
        rw [archEmbed_snd, hσ, ComplexEmbedding.conjugate_coe_eq]
        simp [Matrix.SpecialLinearGroup.map_apply_coe, w]
      have hγH : (((archEmbed F₀ N γ).2 w).1ᴴ).map (starRingEnd ℂ) =
          (γ.1.map (σ.comp (algebraMap (𝓞 F₀) F₀)))ᴴ := by
        ext i j
        simp only [Matrix.map_apply, Matrix.conjTranspose_apply, RingHom.comp_apply,
          Complex.star_def, RingHomCompTriple.comp_apply]
        rw [archEmbed_snd, hσ, ComplexEmbedding.conjugate_coe_eq]
        simp [Matrix.SpecialLinearGroup.map_apply_coe, w]
      change (((archEmbed F₀ N γ).2 w).1 * (H.2 w).1 * ((archEmbed F₀ N γ).2 w).1ᴴ).map
          (starRingEnd ℂ) = _
      rw [Matrix.map_mul, Matrix.map_mul, hγ, hγH]
      rfl


/-! ### 4. Ground Realization over `ℚ` at Rank `12` -/

/-- Ground witness over `ℚ` at rank `12` exercising `congProdToGL_injective`,
`finiteIndex_congProd`, `finite_orbits_congProd_face`, and `archHermToRyshkov_archEmbed`
(`\label{prop:br-cvb-ground}`). -/
theorem ground_congruence_voronoi_bridge :
    Function.Injective (congProdToGL ℚ 12) ∧
      (congProdToGL ℚ 12).range.FiniteIndex ∧
      Finite (MulAction.orbitRel.Quotient (CongProdGroup ℚ 12) (VoronoiFace ℚ 12)) ∧
      archHermToRyshkov ℚ 12 (archConeBasepoint ℚ 12).1 ∈ archCone ℚ 12 :=
  ⟨congProdToGL_injective ℚ (by omega), finiteIndex_congProd ℚ (by omega),
    finite_orbits_congProd_face ℚ (by omega), (archPosConeToRyshkov (archConeBasepoint ℚ 12)).2⟩

end PaperLib.Algebra.KTheory.BorelRegulator.CongruenceVoronoiBridge

end
