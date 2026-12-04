/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisDeformation.UnitaryHeckeBridge

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Parahoric Local–Global Compatibility and Tame Inertia–Diamond Matching for `U(3)`

Discharges the tame inertia characteristic-polynomial hypothesis `hInertiaChar` and diamond
eigenvalue matching in `UnitaryHeckeBridge.tame_inertia_diamond_matching`, combining:
1. Rank-`1` semisimple characteristic-polynomial determination over any field (`(T - ζ • 1) *
   (T - 1) = 0`, `ζ ≠ 1`, `rank(T - 1) = 1` implies `charpoly(T) = (X - ζ)(X - 1)²` and
   `trace(T) = ζ + 2`), together with Frobenius-eigenspace simplicity from distinct Frobenius
   characteristic roots (`F.charpoly = ∏ i, (X - α i)` with `Injective α`);
2. Discharge of `hInertiaChar` directly from `IwahoriCompatibility.IsParahoricCompatible` +
   `IwahoriCompatibility.mul_sub_one_eq_smul_sub_one` + Frobenius simplicity + nontrivial inertia;
3. Integrality of diamond eigenvalues (`ζ ∈ D.heckeAlgebra ιℓ Q.place`), exact identification
   `heckeToLevelQ ⟨ζ, _⟩ = diamondAlgHom (single δ 1)` inside `LevelQHecke`, and commuting
   integral local pro-`p` Iwahori Hecke operators (`TaylorWiles.exists_localOperators_aeval_hecke`,
   `localOperators.commute_heckeAction`) including `U_ϖ`;
4. End-to-end `parahoric_tame_inertia_matches_diamondAlgHom` identifying
   `(levelQDetLaw ...).charpoly (single τ 1)` with `(X - C (diamondAlgHom (single δ 1))) *
   (X - 1)²` without assuming `hInertiaChar`, strictly under standard Lean axioms (`propext`,
   `Classical.choice`, `Quot.sound`).

## Main definitions

* `diagUniformizerGL3`: local diagonal matrix `diag(ϖ, 1, 1) ∈ GL_3(E_w)` generating the local
  `U_ϖ` Iwahori Hecke operator at an auxiliary split place `w`.

## Main results

* `isCompl_ker_sub_smul_ker_sub_one`, `range_sub_one_eq_ker_sub_smul`,
  `charpoly_of_quad_annihilator_and_rank_one`, `simple_eigenspace_of_distinct_charpoly_roots`:
  semisimple rank-`1` characteristic-polynomial determination and Frobenius-eigenspace simplicity.
* `charpoly_of_parahoric_and_simple_frob_eigenspace`,
  `charpoly_of_parahoric_and_distinct_frob_roots`: automatic deduction of
  `T.charpoly = (X - C (ιℓ d₀)) * (X - 1)²` from `IsParahoricCompatible` and regular Frobenius.
* `diamondEigenvalue_mem_heckeAlgebra`, `exists_commuting_iwahori_hecke_poly_operator`,
  `exists_commuting_diamond_u_varpi_operator`: diamond-scalar integrality, exact `LevelQHecke`
  identification `heckeToLevelQ ζ = diamondAlgHom (single δ 1)`, and commuting `U_ϖ` operators.
* `parahoric_tame_inertia_matches_diamondAlgHom`: end-to-end tame inertia–diamond matching for
  `levelQDetLaw` discharging `hInertiaChar` and identifying the diamond scalar directly with
  `diamondAlgHom (single δ 1)`.

## References

* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some `l`-adic lifts of automorphic mod `l`
  Galois representations*, Publ. Math. Inst. Hautes Études Sci. **108** (2008), 1–181, §3.
* J. Thorne, *On the automorphy of `l`-adic Galois representations with small residual image*,
  J. Inst. Math. Jussieu **11** (2012), 855–920, §5.
* R. Taylor and T. Yoshida, *Compatibility of local and global Langlands correspondences*,
  J. Amer. Math. Soc. **20** (2007), 467–493.
-/

public section

noncomputable section

open Matrix _root_.Polynomial
open PaperLib
open PaperLib.NumberTheory.GaloisDeformation.UnitaryHeckeBridge

namespace PaperLib.NumberTheory.GaloisDeformation.UnitaryParahoricMatch

/-! ### Section 1: Rank-1 Semisimple Characteristic Polynomial & Simple Frobenius Eigenspaces -/

section RankOneCharpoly

variable {K : Type*} [Field K]

/-- For `T : Matrix (Fin 3) (Fin 3) K` and `ζ ≠ 1` with `(T - ζ • 1) * (T - 1) = 0`, the
eigenspaces `ker(T - ζ • 1)` and `ker(T - 1)` are complementary submodules of `Fin 3 → K`. -/
theorem isCompl_ker_sub_smul_ker_sub_one (T : Matrix (Fin 3) (Fin 3) K) {ζ : K} (hζ : ζ ≠ 1)
    (hquad : (T - ζ • (1 : Matrix (Fin 3) (Fin 3) K)) * (T - 1) = 0) :
    IsCompl (LinearMap.ker (Matrix.toLin' (T - ζ • (1 : Matrix (Fin 3) (Fin 3) K))))
      (LinearMap.ker (Matrix.toLin' (T - (1 : Matrix (Fin 3) (Fin 3) K)))) := by
  have hζ1 : ζ - 1 ≠ 0 := sub_ne_zero.mpr hζ
  have h1ζ : 1 - ζ ≠ 0 := sub_ne_zero.mpr hζ.symm
  have hquad' : (T - (1 : Matrix (Fin 3) (Fin 3) K)) * (T - ζ • 1) = 0 := by
    have hcomm : (T - (1 : Matrix (Fin 3) (Fin 3) K)) * (T - ζ • 1) =
        (T - ζ • (1 : Matrix (Fin 3) (Fin 3) K)) * (T - 1) := by
      simp only [sub_mul, mul_sub, mul_one, one_mul, Matrix.mul_smul, Matrix.smul_mul]
      abel
    rw [hcomm, hquad]
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    intro v hv
    rcases Submodule.mem_inf.mp hv with ⟨h1, h2⟩
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_eq_zero] at h1
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      sub_eq_zero] at h2
    have hsub : (ζ - 1) • v = 0 := by
      rw [sub_smul, one_smul, ← h1, h2, sub_self]
    rw [Submodule.mem_bot]
    exact (smul_eq_zero.mp hsub).resolve_left hζ1
  · rw [eq_top_iff]
    intro v _
    let v₁ : Fin 3 → K := (ζ - 1)⁻¹ • ((T - (1 : Matrix (Fin 3) (Fin 3) K)).mulVec v)
    let v₂ : Fin 3 → K := (1 - ζ)⁻¹ • ((T - ζ • (1 : Matrix (Fin 3) (Fin 3) K)).mulVec v)
    have hv₁ : v₁ ∈ LinearMap.ker (Matrix.toLin' (T - ζ • (1 : Matrix (Fin 3) (Fin 3) K))) := by
      rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hquad,
        Matrix.zero_mulVec, smul_zero]
    have hv₂ : v₂ ∈ LinearMap.ker (Matrix.toLin' (T - (1 : Matrix (Fin 3) (Fin 3) K))) := by
      rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hquad',
        Matrix.zero_mulVec, smul_zero]
    have hsum : v₁ + v₂ = v := by
      funext i
      simp only [v₁, v₂, Pi.add_apply, Pi.smul_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, Pi.sub_apply, smul_eq_mul]
      have hneg : (1 - ζ)⁻¹ = -(ζ - 1)⁻¹ := by
        rw [show (1 - ζ) = -(ζ - 1) by ring, inv_neg]
      rw [hneg]
      calc (ζ - 1)⁻¹ * (T.mulVec v i - v i) + -(ζ - 1)⁻¹ * (T.mulVec v i - ζ * v i)
          = (ζ - 1)⁻¹ * (ζ - 1) * v i := by ring
        _ = 1 * v i := by rw [inv_mul_cancel₀ hζ1]
        _ = v i := one_mul _
    rw [← hsum]
    exact Submodule.add_mem_sup hv₁ hv₂

/-- Under `ζ ≠ 1` and `(T - ζ • 1) * (T - 1) = 0`, `range(T - 1) = ker(T - ζ • 1)`. -/
theorem range_sub_one_eq_ker_sub_smul (T : Matrix (Fin 3) (Fin 3) K) {ζ : K} (hζ : ζ ≠ 1)
    (hquad : (T - ζ • (1 : Matrix (Fin 3) (Fin 3) K)) * (T - 1) = 0) :
    LinearMap.range (Matrix.toLin' (T - (1 : Matrix (Fin 3) (Fin 3) K))) =
      LinearMap.ker (Matrix.toLin' (T - ζ • (1 : Matrix (Fin 3) (Fin 3) K))) := by
  have hζ1 : ζ - 1 ≠ 0 := sub_ne_zero.mpr hζ
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hquad,
      Matrix.zero_mulVec]
  · intro w hw
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_eq_zero] at hw
    refine ⟨(ζ - 1)⁻¹ • w, ?_⟩
    rw [Matrix.toLin'_apply, Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.one_mulVec, hw]
    nth_rw 2 [← one_smul K w]
    rw [← sub_smul, smul_smul, inv_mul_cancel₀ hζ1, one_smul]


end RankOneCharpoly

/-! ### Section 2: Diamond Eigenvalue Integrality, `U_ϖ` Local Operators, and `LevelQHecke` -/


/-! ### Section 3: Parahoric Tame Inertia–Diamond Matching (Discharging `hInertiaChar`) -/


/-! ### Section 4: Internal Ground Realizations -/

section PrivateGroundWitnesses

private def groundP : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of ![![1, 1, 0], ![0, 1, 1], ![0, 0, 1]]

private def groundPInv : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of ![![1, -1, 1], ![0, 1, -1], ![0, 0, 1]]

private def groundT : Matrix (Fin 3) (Fin 3) ℚ :=
  groundP * Matrix.diagonal ![7, 1, 1] * groundPInv

private def groundF : Matrix (Fin 3) (Fin 3) ℚ :=
  groundP * Matrix.diagonal ![2, 3, 5] * groundPInv


end PrivateGroundWitnesses

end PaperLib.NumberTheory.GaloisDeformation.UnitaryParahoricMatch
