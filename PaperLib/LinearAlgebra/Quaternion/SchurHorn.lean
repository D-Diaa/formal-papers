/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Quaternion
public import TauCeti.Analysis.Matrix.UnitaryGroup.SchurHorn

import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Quaternion.UnitaryMatrix
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# Path-Connectedness of `Sp(n)`, the Quaternionic Schur–Horn Theorem, and Orbit Recentering

Topological and convex-geometric foundations for quaternionic isospectral Hermitian orbits under
$\mathrm{Sp}(n) = \mathrm{U}_n(\mathbb{H})$, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Path-connectedness of $\mathrm{Sp}(n)$**: Every `U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])`
   joins to `1` by induction on `n` (rotating `(0, 0)` into $\mathbb{R}_{\ge 0}$ along `S³`,
   rotating column `0` onto $e_0$ in a $2$-plane, and reducing to `Fin n`), transported to any
   `[Fintype ι] [DecidableEq ι]` via `Fintype.equivFin`.
2. **Quaternionic Schur–Horn theorem**: For `Matrix.reDiag H i = (H i i).re` and
   `Matrix.quatHermitianOrbit μ = {U * diag(μ) * Uᴴ | U ∈ Sp(n)}`, `(‖U k i‖ ^ 2)` is doubly
   stochastic, giving `reDiag H ∈ convexHull ℝ (Set.range (μ ∘ ·))`; lifting real orthogonal
   matrices gives `reDiag '' quatHermitianOrbit μ = convexHull ℝ (Set.range (μ ∘ ·))`, alongside
   `(A * B).trace.re = (B * A).trace.re`, compactness, and path-connectedness.
3. **Recentering equivariant homeomorphism**: `Matrix.quatShift c B = B - (c : ℍ[ℝ]) • 1` is
   smooth (`ContDiff`) for the Frobenius norm, $\mathrm{Sp}(n)$-equivariant, intertwines `reDiag`
   with `-c`-translation, and induces `Matrix.quatHermitianOrbitRecenterHomeomorph c μ`.

## Main definitions

* `Matrix.reDiag`: real diagonal extraction `fun i ↦ (H i i).re` on square quaternionic matrices.
* `Matrix.quatHermitianOrbit`: the $\mathrm{Sp}(\iota)$-orbit of `diagonal (fun i ↦ (μ i : ℍ[ℝ]))`.
* `Matrix.quatShift`: scalar shift `B - (c : ℍ[ℝ]) • 1` on square quaternionic matrices.
* `Matrix.quatHermitianOrbitRecenterHomeomorph`: the $\mathrm{Sp}(\iota)$-equivariant
  homeomorphism `↥(quatHermitianOrbit μ) ≃ₜ ↥(quatHermitianOrbit (fun i ↦ μ i - c))`.

## Main results

* `Matrix.pathConnectedSpace_unitary_quaternion_fin`,
  `Matrix.pathConnectedSpace_unitary_quaternion`, `Matrix.instPathConnectedSpaceUnitaryQuaternion`:
  path-connectedness of `unitary (Matrix ι ι ℍ[ℝ])`.
* `Matrix.isHermitian_of_mem_quatHermitianOrbit`, `Matrix.quatHermitianOrbit_comp_perm`,
  `Matrix.isCompact_quatHermitianOrbit`, `Matrix.isPathConnected_quatHermitianOrbit`,
  `Matrix.conj_unitary_mem_quatHermitianOrbit`: basic topological and symmetry properties of
  quaternionic Hermitian orbits.
* `Matrix.of_norm_sq_mem_doublyStochastic_quaternion`,
  `Matrix.reDiag_mem_convexHull_of_mem_quatHermitianOrbit`,
  `Matrix.exists_mem_quatHermitianOrbit_reDiag_eq_of_mem_convexHull`,
  `Matrix.image_reDiag_quatHermitianOrbit`: the quaternionic Schur–Horn theorem.
* `Matrix.re_trace_mul_comm_quaternion`, `Matrix.re_trace_mul_conjTranspose_eq_sum_norm_sq`,
  `Matrix.sum_reDiag_eq_sum_of_mem_quatHermitianOrbit`: real-part trace identities.
* `Matrix.quatShift_conj_unitary`, `Matrix.reDiag_quatShift`,
  `Matrix.mem_quatHermitianOrbit_quatShift_iff`, `Matrix.contDiff_quatShift`,
  `Matrix.quatHermitianOrbitRecenterHomeomorph_conj_unitary`,
  `Matrix.reDiag_quatHermitianOrbitRecenterHomeomorph`: recentering equivariance and smoothness.
* `Matrix.exists_nondiag_mem_quatHermitianOrbit_fin_two`: concrete non-diagonal `2 × 2` witness.

## References

* L. Rodman, *Topics in Quaternion Linear Algebra*, Princeton University Press, Princeton, NJ,
  2014, `doi:10.23943/princeton/9780691161853.001.0001`, ISBN 978-0-691-16185-3.
* F. Zhang, *Quaternions and matrices of quaternions*, Linear Algebra Appl. **251** (1997),
  21–57, `doi:10.1016/0024-3795(95)00543-9`.
* A. Horn, *Doubly Stochastic Matrices and the Diagonal of a Rotation Matrix*, Amer. J. Math.
  **76** (1954), no. 3, 620–630, `doi:10.2307/2372705`.
* M. C. Fickus, D. G. Mixon, M. J. Poteet, and N. Strawn, *Constructing all self-adjoint matrices
  with prescribed spectrum and diagonal*, Adv. Comput. Math. **39** (2013), no. 3–4, 585–609,
  `doi:10.1007/s10444-013-9298-z`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  `doi:10.1017/cbo9781139020411`, ISBN 978-0-521-54823-6.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics **218**,
  Springer, New York, 2012, `doi:10.1007/978-1-4419-9982-5`.

## Tags

quaternion, compact symplectic group, Schur–Horn theorem, doubly stochastic matrix, permutohedron,
Hermitian orbit
-/

public section

open scoped Quaternion Matrix

namespace Matrix

private theorem re_finset_sum {α : Type*} (s : Finset α) (f : α → ℍ[ℝ]) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)) f s

private theorem coe_finset_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : ℍ[ℝ]) = ∑ i ∈ s, (f i : ℍ[ℝ]) :=
  map_sum (algebraMap ℝ ℍ[ℝ]) f s

/-! ### 1. Path-connectedness of `Sp(n) = unitary (Matrix ι ι ℍ[ℝ])` -/

section PathConnectedUnitary

private def liftFinSucc {k : ℕ} (A : Matrix (Fin k) (Fin k) ℍ[ℝ]) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℍ[ℝ] :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases (1 : ℍ[ℝ]) (fun _ ↦ 0) j)
      (fun i' ↦ Fin.cases (0 : ℍ[ℝ]) (fun j' ↦ A i' j') j) i

private theorem liftFinSucc_injective {k : ℕ} :
    Function.Injective (liftFinSucc (k := k)) := fun _ _ h ↦
  Matrix.ext fun i j ↦ congr_fun₂ h i.succ j.succ

private theorem liftFinSucc_one {k : ℕ} :
    liftFinSucc (1 : Matrix (Fin k) (Fin k) ℍ[ℝ]) = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  refine Fin.cases ?_ (fun _ ↦ ?_) i <;> refine Fin.cases ?_ (fun _ ↦ ?_) j <;>
    simp [liftFinSucc, Matrix.one_apply, eq_comm]

private theorem liftFinSucc_conjTranspose {k : ℕ} (A : Matrix (Fin k) (Fin k) ℍ[ℝ]) :
    (liftFinSucc A)ᴴ = liftFinSucc Aᴴ := by
  refine Matrix.ext fun i j ↦ ?_
  refine Fin.cases ?_ (fun _ ↦ ?_) i <;> refine Fin.cases ?_ (fun _ ↦ ?_) j <;>
    simp [liftFinSucc, Matrix.conjTranspose_apply]

private theorem liftFinSucc_mul {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℍ[ℝ]) :
    liftFinSucc A * liftFinSucc B = liftFinSucc (A * B) := by
  refine Matrix.ext fun i j ↦ ?_
  refine Fin.cases ?_ (fun _ ↦ ?_) i <;> refine Fin.cases ?_ (fun _ ↦ ?_) j <;>
    simp [liftFinSucc, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem liftFinSucc_mem_unitary {k : ℕ} {U : Matrix (Fin k) (Fin k) ℍ[ℝ]}
    (hU : U ∈ unitary (Matrix (Fin k) (Fin k) ℍ[ℝ])) :
    liftFinSucc U ∈ unitary (Matrix (Fin (k + 1)) (Fin (k + 1)) ℍ[ℝ]) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hU ⊢
  rw [liftFinSucc_conjTranspose, liftFinSucc_mul, liftFinSucc_mul, hU.1, hU.2, liftFinSucc_one]
  exact ⟨rfl, rfl⟩

private theorem liftFinSucc_mem_unitary_iff {k : ℕ} {U : Matrix (Fin k) (Fin k) ℍ[ℝ]} :
    liftFinSucc U ∈ unitary (Matrix (Fin (k + 1)) (Fin (k + 1)) ℍ[ℝ]) ↔
      U ∈ unitary (Matrix (Fin k) (Fin k) ℍ[ℝ]) := by
  refine ⟨fun hU ↦ ?_, liftFinSucc_mem_unitary⟩
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hU ⊢
  refine ⟨liftFinSucc_injective ?_, liftFinSucc_injective ?_⟩
  · rw [← liftFinSucc_mul, ← liftFinSucc_conjTranspose, liftFinSucc_one]
    exact hU.1
  · rw [← liftFinSucc_mul, ← liftFinSucc_conjTranspose, liftFinSucc_one]
    exact hU.2

private theorem continuous_liftFinSucc {k : ℕ} :
    Continuous (fun V : unitary (Matrix (Fin k) (Fin k) ℍ[ℝ]) ↦
      (⟨liftFinSucc V.1, liftFinSucc_mem_unitary V.2⟩ :
        unitary (Matrix (Fin (k + 1)) (Fin (k + 1)) ℍ[ℝ]))) := by
  refine continuous_induced_rng.mpr (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    first
    | exact continuous_const
    | exact (continuous_apply j').comp ((continuous_apply i').comp continuous_subtype_val)

private theorem joined_one_unitary_quat (u : unitary ℍ[ℝ]) : Joined (1 : unitary ℍ[ℝ]) u := by
  have hpc := isPathConnected_sphere (by rw [Quaternion.rank_eq_four]; norm_num) (0 : ℍ[ℝ])
    zero_le_one
  have hnorm (q : ℍ[ℝ]) : q ∈ unitary ℍ[ℝ] ↔ ‖q‖ = 1 := by
    rw [Unitary.mem_iff, Quaternion.star_mul_self, Quaternion.self_mul_star, and_self,
      ← Quaternion.coe_one, Quaternion.coe_inj, Quaternion.normSq_eq_norm_mul_self]
    exact ⟨fun h ↦ by nlinarith [norm_nonneg q], fun h ↦ by rw [h, mul_one]⟩
  obtain ⟨γ, hγ⟩ := hpc.joinedIn 1 (by simp) u.1 (by simp [(hnorm u.1).1 u.2])
  exact ⟨⟨⟨fun t ↦ ⟨γ t, (hnorm (γ t)).2 (by simpa [Metric.mem_sphere] using hγ t)⟩,
    continuous_induced_rng.mpr γ.continuous⟩, Subtype.ext γ.source, Subtype.ext γ.target⟩⟩

private theorem exists_unitary_quat_mul_nonneg (q : ℍ[ℝ]) :
    ∃ u : unitary ℍ[ℝ], ∃ r : ℝ, 0 ≤ r ∧ q * u.1 = (r : ℍ[ℝ]) := by
  by_cases hq : q = 0
  · exact ⟨1, 0, le_rfl, by simp [hq]⟩
  have hn : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 hq
  have hu : (‖q‖⁻¹ : ℝ) • star q ∈ unitary ℍ[ℝ] := by
    have hns : Quaternion.normSq ((‖q‖⁻¹ : ℝ) • star q) = 1 := by
      rw [Quaternion.normSq_smul, Quaternion.normSq_star, Quaternion.normSq_eq_norm_mul_self]
      field_simp
    rw [Unitary.mem_iff, Quaternion.star_mul_self, Quaternion.self_mul_star, hns,
      Quaternion.coe_one]
    exact ⟨rfl, rfl⟩
  refine ⟨⟨(‖q‖⁻¹ : ℝ) • star q, hu⟩, ‖q‖, norm_nonneg q, ?_⟩
  rw [mul_smul_comm, Quaternion.self_mul_star, ← Quaternion.coe_mul_eq_smul,
    Quaternion.normSq_eq_norm_mul_self, ← Quaternion.coe_mul]
  exact congrArg Quaternion.coe (by field_simp)

private def headPhaseUnitary (n : ℕ) (v : unitary ℍ[ℝ]) :
    unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) :=
  ⟨diagonal (Function.update (1 : Fin (n + 1) → ℍ[ℝ]) 0 v.1),
    diagonal_update_one_mem_unitary_iff.mpr v.2⟩

private theorem continuous_headPhaseUnitary (n : ℕ) : Continuous (headPhaseUnitary n) := by
  refine continuous_induced_rng.mpr (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
  by_cases hij : i = j
  · subst hij
    by_cases hi0 : i = 0
    · subst hi0; simpa [headPhaseUnitary] using continuous_subtype_val
    · simp [headPhaseUnitary, hi0, continuous_const]
  · simp [headPhaseUnitary, hij, continuous_const]

private noncomputable def rotPlane {n : ℕ} (e₀ w₀ : Fin (n + 1) → ℍ[ℝ]) (θ : ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ] :=
  1 + (Real.cos θ - 1) • (vecMulVec e₀ (star e₀) + vecMulVec w₀ (star w₀)) +
    Real.sin θ • (vecMulVec w₀ (star e₀) - vecMulVec e₀ (star w₀))

private theorem rotPlane_conjTranspose {n : ℕ} (e₀ w₀ : Fin (n + 1) → ℍ[ℝ]) (θ : ℝ) :
    (rotPlane e₀ w₀ θ)ᴴ = rotPlane e₀ w₀ (-θ) := by
  have hsmul (c : ℝ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) : (c • M)ᴴ = c • Mᴴ :=
    Matrix.ext fun _ _ ↦ by simp [Matrix.conjTranspose_apply]
  rw [rotPlane, Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    hsmul, hsmul, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_vecMulVec, Matrix.conjTranspose_vecMulVec,
    Matrix.conjTranspose_vecMulVec, Matrix.conjTranspose_vecMulVec]
  simp only [star_star, rotPlane, Real.cos_neg, Real.sin_neg, neg_smul, ← smul_neg, neg_sub]

private theorem vecMulVec_star_mul {n : ℕ} (u : Fin (n + 1) → ℍ[ℝ]) {v x z : Fin (n + 1) → ℍ[ℝ]} :
    (star v ⬝ᵥ x = 0 → vecMulVec u (star v) * vecMulVec x (star z) = 0) ∧
    (star v ⬝ᵥ x = 1 → vecMulVec u (star v) * vecMulVec x (star z) = vecMulVec u (star z)) :=
  ⟨fun h ↦ by rw [vecMulVec_mul_vecMulVec, h, zero_smul]; exact Matrix.ext fun _ _ ↦ by simp,
   fun h ↦ by rw [vecMulVec_mul_vecMulVec, h, one_smul]⟩

private theorem rotPlane_mul_neg {n : ℕ} {e₀ w₀ : Fin (n + 1) → ℍ[ℝ]}
    (he₀ : star e₀ ⬝ᵥ e₀ = 1) (hw₀ : star w₀ ⬝ᵥ w₀ = 1) (hew : star e₀ ⬝ᵥ w₀ = 0)
    (hwe : star w₀ ⬝ᵥ e₀ = 0) (θ : ℝ) : rotPlane e₀ w₀ θ * rotPlane e₀ w₀ (-θ) = 1 := by
  let A := vecMulVec e₀ (star e₀) + vecMulVec w₀ (star w₀)
  let B := vecMulVec w₀ (star e₀) - vecMulVec e₀ (star w₀)
  have hAA : A * A = A := by
    simp only [A, add_mul, mul_add, (vecMulVec_star_mul _).2 he₀,
      (vecMulVec_star_mul _).2 hw₀, (vecMulVec_star_mul _).1 hew, (vecMulVec_star_mul _).1 hwe,
      add_zero, zero_add]
  have hAB : A * B = B := by
    simp only [A, B, add_mul, mul_sub, (vecMulVec_star_mul _).2 he₀,
      (vecMulVec_star_mul _).2 hw₀, (vecMulVec_star_mul _).1 hew, (vecMulVec_star_mul _).1 hwe,
      add_zero, zero_add]
  have hBA : B * A = B := by
    simp only [A, B, sub_mul, mul_add, (vecMulVec_star_mul _).2 he₀,
      (vecMulVec_star_mul _).2 hw₀, (vecMulVec_star_mul _).1 hew, (vecMulVec_star_mul _).1 hwe,
      sub_zero, zero_sub]
    abel
  have hBB : B * B = -A := by
    simp only [A, B, sub_mul, mul_sub, (vecMulVec_star_mul _).2 he₀,
      (vecMulVec_star_mul _).2 hw₀, (vecMulVec_star_mul _).1 hew, (vecMulVec_star_mul _).1 hwe,
      sub_zero, zero_sub]
    abel
  change (1 + (Real.cos θ - 1) • A + Real.sin θ • B) *
      (1 + (Real.cos (-θ) - 1) • A + Real.sin (-θ) • B) = 1
  rw [Real.cos_neg, Real.sin_neg, neg_smul]
  calc
    (1 + (Real.cos θ - 1) • A + Real.sin θ • B) *
        (1 + (Real.cos θ - 1) • A + -(Real.sin θ • B))
      = 1 + (2 * (Real.cos θ - 1) + (Real.cos θ - 1) * (Real.cos θ - 1) +
          Real.sin θ * Real.sin θ) • A := by
        simp only [add_mul, mul_add, mul_neg, one_mul, mul_one, smul_mul_assoc,
          mul_smul_comm, hAA, hAB, hBA, hBB, smul_neg]
        module
    _ = 1 := by
      rw [show 2 * (Real.cos θ - 1) + (Real.cos θ - 1) * (Real.cos θ - 1) +
          Real.sin θ * Real.sin θ = 0 by linear_combination Real.cos_sq_add_sin_sq θ,
        zero_smul, add_zero]

private noncomputable def rotPlaneUnitary {n : ℕ} {e₀ w₀ : Fin (n + 1) → ℍ[ℝ]}
    (he₀ : star e₀ ⬝ᵥ e₀ = 1) (hw₀ : star w₀ ⬝ᵥ w₀ = 1) (hew : star e₀ ⬝ᵥ w₀ = 0)
    (hwe : star w₀ ⬝ᵥ e₀ = 0) (θ : ℝ) : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) :=
  ⟨rotPlane e₀ w₀ θ, by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, rotPlane_conjTranspose]
    exact ⟨by simpa only [neg_neg] using rotPlane_mul_neg he₀ hw₀ hew hwe (-θ),
      rotPlane_mul_neg he₀ hw₀ hew hwe θ⟩⟩

private theorem continuous_rotPlaneUnitary {n : ℕ} {e₀ w₀ : Fin (n + 1) → ℍ[ℝ]}
    (he₀ : star e₀ ⬝ᵥ e₀ = 1) (hw₀ : star w₀ ⬝ᵥ w₀ = 1) (hew : star e₀ ⬝ᵥ w₀ = 0)
    (hwe : star w₀ ⬝ᵥ e₀ = 0) : Continuous (rotPlaneUnitary he₀ hw₀ hew hwe) := by
  refine continuous_induced_rng.mpr ?_
  change Continuous fun θ : ℝ ↦ 1 + (Real.cos θ - 1) • (vecMulVec e₀ (star e₀) +
    vecMulVec w₀ (star w₀)) + Real.sin θ • (vecMulVec w₀ (star e₀) - vecMulVec e₀ (star w₀))
  exact (continuous_const.add ((Real.continuous_cos.sub continuous_const).smul
    continuous_const)).add (Real.continuous_sin.smul continuous_const)

private theorem rotPlane_mulVec {n : ℕ} {e₀ w₀ : Fin (n + 1) → ℍ[ℝ]} (he₀ : star e₀ ⬝ᵥ e₀ = 1)
    (hwe : star w₀ ⬝ᵥ e₀ = 0) (θ : ℝ) :
    rotPlane e₀ w₀ θ *ᵥ e₀ = Real.cos θ • e₀ + Real.sin θ • w₀ := by
  simp only [rotPlane, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, he₀, hwe, MulOpposite.op_one, MulOpposite.op_zero,
    one_smul, zero_smul, add_zero, sub_zero]
  module

private theorem joined_unitary_fin_succ_e0 {n : ℕ}
    (U : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ])) :
    ∃ U₂ : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]),
      Joined U U₂ ∧ U₂.1 *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  -- Step 1: Rotate `(0, 0)` into `ℝ≥0` along `S³` via right multiplication by `headPhaseUnitary`.
  obtain ⟨u, r, hr0, hqu⟩ := exists_unitary_quat_mul_nonneg (U.1 0 0)
  let U₁ : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) := U * headPhaseUnitary n u
  have hJ₁ : Joined U U₁ := by
    simpa [U₁, show headPhaseUnitary n 1 = 1 from Subtype.ext (by simp [headPhaseUnitary])] using
      (joined_one_unitary_quat u).map (continuous_const.mul (continuous_headPhaseUnitary n))
  let e₀ : Fin (n + 1) → ℍ[ℝ] := Pi.single 0 1
  let y : Fin (n + 1) → ℍ[ℝ] := U₁.1 *ᵥ e₀
  have hy0 : y 0 = (r : ℍ[ℝ]) := by
    change ((U.1 * diagonal (Function.update (1 : Fin (n + 1) → ℍ[ℝ]) 0 u.1)) *ᵥ e₀) 0 = _
    simpa [e₀, Matrix.mulVec_single_one, Matrix.mul_diagonal, Function.update_self] using hqu
  have hy_norm : star y ⬝ᵥ y = 1 := by
    have h00 := congr_fun₂ U₁.2.1 0 0
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply] at h00
    simpa [y, e₀, dotProduct, Matrix.mulVec_single_one, Matrix.conjTranspose_apply] using h00
  let s : ℝ := ∑ i : Fin n, Quaternion.normSq (y i.succ)
  have hy_sum : r ^ 2 + s = 1 := by
    have hsum := Quaternion.coe_inj.mp (by
      simpa [TauCeti.star_dotProduct_self_quaternion] using
        hy_norm : ((∑ i : Fin (n + 1), Quaternion.normSq (y i) : ℝ) : ℍ[ℝ]) = ((1 : ℝ) : ℍ[ℝ]))
    rw [Fin.sum_univ_succ] at hsum
    simpa [s, hy0, Quaternion.normSq_coe, sq] using hsum
  -- Step 2: Decompose `y = r • e₀ + w'` and finish immediately when `w' = 0`.
  let w' : Fin (n + 1) → ℍ[ℝ] := y - r • e₀
  have hw'0 : w' 0 = 0 := by simp [w', hy0, e₀, Algebra.smul_def]
  have hw'_succ (i : Fin n) : w' i.succ = y i.succ := by simp [w', e₀, Fin.succ_ne_zero]
  by_cases hw' : w' = 0
  · refine ⟨U₁, hJ₁, ?_⟩
    have hs0 : s = 0 := Finset.sum_eq_zero fun i _ ↦ by
      have := congr_fun hw' i.succ
      rw [hw'_succ i] at this
      simp [this]
    have hr_eq : r = 1 := by nlinarith
    change y = e₀
    rw [sub_eq_zero.mp hw', hr_eq, one_smul]
  · -- Step 3: When `w' ≠ 0`, rotate in `span {e₀, w₀}` by `θ₁ = arccos r` to send `y` back to `e₀`.
    have hs_pos : 0 < s := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hw'
      obtain ⟨j, hj⟩ : ∃ j : Fin n, y j.succ ≠ 0 :=
        Fin.cases (fun h0 ↦ (h0 hw'0).elim) (fun j hj ↦ ⟨j, by rwa [← hw'_succ]⟩) i hi
      exact lt_of_lt_of_le
        (lt_of_le_of_ne Quaternion.normSq_nonneg (Ne.symm (mt Quaternion.normSq_eq_zero.mp hj)))
        (Finset.single_le_sum (f := fun k : Fin n ↦ Quaternion.normSq (y k.succ))
          (fun _ _ ↦ Quaternion.normSq_nonneg) (Finset.mem_univ j))
    let rho := Real.sqrt s
    have hrho_pos : 0 < rho := Real.sqrt_pos.mpr hs_pos
    have hrho_sq : rho ^ 2 = s := Real.sq_sqrt hs_pos.le
    let w₀ := rho⁻¹ • w'
    have he₀_dot : star e₀ ⬝ᵥ e₀ = 1 := by rw [dotProduct, Fin.sum_univ_succ]; simp [e₀]
    have hew : star e₀ ⬝ᵥ w₀ = 0 := by rw [dotProduct, Fin.sum_univ_succ]; simp [e₀, w₀, hw'0]
    have hwe : star w₀ ⬝ᵥ e₀ = 0 := by rw [dotProduct, Fin.sum_univ_succ]; simp [e₀, w₀, hw'0]
    have hw₀_dot : star w₀ ⬝ᵥ w₀ = 1 := by
      have hstar : star w₀ = rho⁻¹ • star w' := by funext i; simp [w₀]
      rw [hstar, smul_dotProduct, dotProduct_smul, smul_smul,
        TauCeti.star_dotProduct_self_quaternion,
        show ∑ i : Fin (n + 1), Quaternion.normSq (w' i) = s by
          simp [s, Fin.sum_univ_succ, hw'0, hw'_succ],
        ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul]
      exact congrArg Quaternion.coe (by rw [← hrho_sq]; field_simp)
    let θ₁ := Real.arccos r
    have hcos : Real.cos θ₁ = r := Real.cos_arccos (by linarith) (by nlinarith [hs_pos])
    have hsin : Real.sin θ₁ = rho := by
      rw [Real.sin_arccos, show 1 - r ^ 2 = s by linarith,
        Real.sqrt_eq_iff_eq_sq hs_pos.le hrho_pos.le]
      exact hrho_sq.symm
    let R := rotPlaneUnitary he₀_dot hw₀_dot hew hwe
    let U₂ : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) := star (R θ₁) * U₁
    have hJ₂ : Joined U₁ U₂ := by
      have hmap : Joined (star (R 0) * U₁) (star (R θ₁) * U₁) :=
        (PathConnectedSpace.joined (0 : ℝ) θ₁).map ((continuous_inv.comp
          (continuous_rotPlaneUnitary he₀_dot hw₀_dot hew hwe)).mul continuous_const)
      rw [show R 0 = 1 from Subtype.ext (by simp [R, rotPlaneUnitary, rotPlane]), star_one,
        one_mul] at hmap
      exact hmap
    have hR₁y : (R θ₁).1 *ᵥ e₀ = y := by
      change rotPlane e₀ w₀ θ₁ *ᵥ e₀ = y
      rw [rotPlane_mulVec he₀_dot hwe θ₁, hcos, hsin]
      simp only [w₀, smul_smul, mul_inv_cancel₀ hrho_pos.ne', one_smul, w', add_sub_cancel]
    have hU₂e₀ : U₂.1 *ᵥ e₀ = e₀ := by
      rw [show U₂.1 = (R θ₁).1ᴴ * U₁.1 from rfl, ← Matrix.mulVec_mulVec]
      change (R θ₁).1ᴴ *ᵥ y = e₀
      rw [← hR₁y, Matrix.mulVec_mulVec, show (R θ₁).1ᴴ * (R θ₁).1 = 1 from by
        simpa [Matrix.star_eq_conjTranspose] using (R θ₁).2.1, Matrix.one_mulVec]
    exact ⟨U₂, hJ₁.trans hJ₂, hU₂e₀⟩

private theorem joined_one_unitary_fin :
    ∀ (n : ℕ) (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])), Joined U 1
  | 0, U => by rw [show U = 1 from Subtype.ext (Matrix.ext fun i _ ↦ Fin.elim0 i)]
  | n + 1, U => by
      -- Step 1: Join `U` to `U₂` with first column `e₀`, forcing row `0` off-diagonals to `0`.
      obtain ⟨U₂, hU₂, hcol0⟩ := joined_unitary_fin_succ_e0 U
      have hU₂_col0 (i : Fin (n + 1)) : U₂.1 i 0 = if i = 0 then (1 : ℍ[ℝ]) else 0 := by
        simpa [Matrix.mulVec_single_one, Pi.single_apply] using congr_fun hcol0 i
      have hU₂_row0 (j : Fin n) : U₂.1 0 j.succ = 0 := by
        have h00 := congr_fun₂ U₂.2.2 0 0
        rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_succ] at h00
        simp only [Matrix.conjTranspose_apply, Matrix.one_apply_eq, hU₂_col0 0, ↓reduceIte,
          Quaternion.self_mul_star, Quaternion.normSq.map_one, Quaternion.coe_one,
          ← coe_finset_sum] at h00
        have hsum0 : ∑ k : Fin n, Quaternion.normSq (U₂.1 0 k.succ) = 0 := by
          linarith [Quaternion.coe_inj.mp (by
            simpa only [Quaternion.coe_add, Quaternion.coe_one] using h00 :
              ((1 + ∑ j : Fin n, Quaternion.normSq (U₂.1 0 j.succ) : ℝ) : ℍ[ℝ]) =
                ((1 : ℝ) : ℍ[ℝ]))]
        exact Quaternion.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
          Quaternion.normSq_nonneg).mp hsum0 j (Finset.mem_univ j))
      -- Step 2: Restrict to the trailing `Fin n × Fin n` unitary block `U'` and apply induction.
      let U' : Matrix (Fin n) (Fin n) ℍ[ℝ] := U₂.1.submatrix Fin.succ Fin.succ
      have hlift : liftFinSucc U' = U₂.1 := by
        refine Matrix.ext fun i j ↦ ?_
        refine Fin.cases ?_ (fun _ ↦ ?_) i <;> refine Fin.cases ?_ (fun _ ↦ ?_) j <;>
          simp [liftFinSucc, U', hU₂_col0, hU₂_row0]
      have hU' : U' ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) :=
        liftFinSucc_mem_unitary_iff.mp (hlift.symm ▸ U₂.2)
      have hJ' := (joined_one_unitary_fin n ⟨U', hU'⟩).map continuous_liftFinSucc
      rw [show (⟨liftFinSucc U', liftFinSucc_mem_unitary hU'⟩ :
          unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ])) = U₂ from Subtype.ext hlift,
        show (⟨liftFinSucc (1 : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])).1,
          liftFinSucc_mem_unitary (1 : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])).2⟩ :
          unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ])) = 1 from
          Subtype.ext liftFinSucc_one] at hJ'
      exact hU₂.trans hJ'

/-- **Path-connectedness of $\mathrm{Sp}(n)$ (`Fin n` version)**:
`unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])` is path-connected for every `n : ℕ`. -/
theorem pathConnectedSpace_unitary_quaternion_fin (n : ℕ) :
    PathConnectedSpace (unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) :=
  ⟨⟨1⟩, fun U V ↦ (joined_one_unitary_fin n U).trans (joined_one_unitary_fin n V).symm⟩

private theorem reindex_mem_unitary {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) {U : Matrix m m ℍ[ℝ]}
    (hU : U ∈ unitary (Matrix m m ℍ[ℝ])) : Matrix.reindex e e U ∈ unitary (Matrix n n ℍ[ℝ]) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hU ⊢
  exact ⟨by rw [Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv _ _ _ e.symm, hU.1, Matrix.submatrix_one_equiv],
    by rw [Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv _ _ _ e.symm, hU.2, Matrix.submatrix_one_equiv]⟩

/-- **Path-connectedness of $\mathrm{Sp}(\iota)$**: for any finite index type `ι`,
`unitary (Matrix ι ι ℍ[ℝ])` is path-connected. -/
theorem pathConnectedSpace_unitary_quaternion {ι : Type*} [Fintype ι] [DecidableEq ι] :
    PathConnectedSpace (unitary (Matrix ι ι ℍ[ℝ])) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let _ := pathConnectedSpace_unitary_quaternion_fin (Fintype.card ι)
  exact (show unitary (Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℍ[ℝ]) ≃ₜ
      unitary (Matrix ι ι ℍ[ℝ]) from
    { toFun := fun U ↦ ⟨Matrix.reindex e.symm e.symm U.1, reindex_mem_unitary e.symm U.2⟩
      invFun := fun V ↦ ⟨Matrix.reindex e e V.1, reindex_mem_unitary e V.2⟩
      left_inv := fun _ ↦ Subtype.ext (by simp)
      right_inv := fun _ ↦ Subtype.ext (by simp)
      continuous_toFun := continuous_induced_rng.mpr (continuous_pi fun i ↦ continuous_pi fun j ↦
        (continuous_apply (e j)).comp ((continuous_apply (e i)).comp continuous_subtype_val))
      continuous_invFun := continuous_induced_rng.mpr (continuous_pi fun i ↦ continuous_pi fun j ↦
        (continuous_apply (e.symm j)).comp
          ((continuous_apply (e.symm i)).comp continuous_subtype_val)) }).pathConnectedSpace

/-- Registered `PathConnectedSpace` instance for `unitary (Matrix ι ι ℍ[ℝ])`. -/
instance instPathConnectedSpaceUnitaryQuaternion {ι : Type*} [Fintype ι] [DecidableEq ι] :
    PathConnectedSpace (unitary (Matrix ι ι ℍ[ℝ])) :=
  pathConnectedSpace_unitary_quaternion

end PathConnectedUnitary

/-! ### 2. Real diagonal map, quaternionic Hermitian orbits, trace identities, and Schur–Horn -/

section ReDiag

/-- The real diagonal map extracting `(H i i).re` from a square quaternionic matrix `H`. -/
@[expose]
def reDiag {ι : Type*} (H : Matrix ι ι ℍ[ℝ]) (i : ι) : ℝ := (H i i).re

/-- Defining formula for `Matrix.reDiag`. -/
theorem reDiag_def {ι : Type*} (H : Matrix ι ι ℍ[ℝ]) : reDiag H = fun i ↦ (H i i).re := rfl

/-- Coordinatewise evaluation of `Matrix.reDiag`. -/
@[simp, grind =]
theorem reDiag_apply {ι : Type*} (H : Matrix ι ι ℍ[ℝ]) (i : ι) : reDiag H i = (H i i).re := rfl

/-- For a quaternionic Hermitian matrix `H`, `H i i = (reDiag H i : ℍ[ℝ])`. -/
theorem coe_reDiag_of_isHermitian {ι : Type*} {H : Matrix ι ι ℍ[ℝ]}
    (hH : H.IsHermitian) (i : ι) : ((reDiag H i : ℝ) : ℍ[ℝ]) = H i i :=
  (Quaternion.star_eq_self.mp (by
    simpa [Matrix.conjTranspose_apply] using congr_fun₂ hH.eq i i)).symm

/-- The real diagonal map `Matrix.reDiag` is continuous on `Matrix ι ι ℍ[ℝ]`. -/
@[fun_prop]
theorem continuous_reDiag {ι : Type*} : Continuous (reDiag : Matrix ι ι ℍ[ℝ] → ι → ℝ) :=
  continuous_pi fun i ↦
    Quaternion.continuous_re.comp ((continuous_apply i).comp (continuous_apply i))

end ReDiag

section OrbitAndSchurHorn

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The quaternionic Hermitian unitary orbit of `μ : ι → ℝ`:
`{U * diagonal (fun i ↦ (μ i : ℍ[ℝ])) * Uᴴ | U ∈ unitary (Matrix ι ι ℍ[ℝ])}`. -/
@[expose]
def quatHermitianOrbit (μ : ι → ℝ) : Set (Matrix ι ι ℍ[ℝ]) :=
  {H | ∃ U ∈ unitary (Matrix ι ι ℍ[ℝ]), H = U * diagonal (fun i ↦ (μ i : ℍ[ℝ])) * Uᴴ}

/-- Defining formula for `Matrix.quatHermitianOrbit`. -/
theorem quatHermitianOrbit_def (μ : ι → ℝ) : quatHermitianOrbit μ =
    {H | ∃ U ∈ unitary (Matrix ι ι ℍ[ℝ]), H = U * diagonal (fun i ↦ (μ i : ℍ[ℝ])) * Uᴴ} := rfl

/-- Membership characterization for `Matrix.quatHermitianOrbit`. -/
@[simp, grind =]
theorem mem_quatHermitianOrbit_iff {μ : ι → ℝ} {H : Matrix ι ι ℍ[ℝ]} : H ∈ quatHermitianOrbit μ ↔
    ∃ U ∈ unitary (Matrix ι ι ℍ[ℝ]), H = U * diagonal (fun i ↦ (μ i : ℍ[ℝ])) * Uᴴ := Iff.rfl

/-- Every matrix in `Matrix.quatHermitianOrbit μ` is Hermitian. -/
theorem isHermitian_of_mem_quatHermitianOrbit {μ : ι → ℝ} {H : Matrix ι ι ℍ[ℝ]}
    (hH : H ∈ quatHermitianOrbit μ) : H.IsHermitian := by
  obtain ⟨U, _, rfl⟩ := hH
  refine isHermitian_mul_mul_conjTranspose U (Matrix.ext fun i j ↦ ?_)
  by_cases hij : i = j <;> simp [Matrix.conjTranspose_apply, hij, Ne.symm]

private theorem permMatrix_mem_unitary_quat (σ : Equiv.Perm ι) :
    σ.permMatrix ℍ[ℝ] ∈ unitary (Matrix ι ι ℍ[ℝ]) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
    ← Matrix.permMatrix_mul, ← Matrix.permMatrix_mul, mul_inv_cancel, inv_mul_cancel,
    Matrix.permMatrix_one]
  exact ⟨rfl, rfl⟩

private theorem permMatrix_mul_diagonal_mul_conjTranspose (σ : Equiv.Perm ι) (d : ι → ℍ[ℝ]) :
    σ.permMatrix ℍ[ℝ] * diagonal d * (σ.permMatrix ℍ[ℝ])ᴴ = diagonal (d ∘ σ) := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply]
  have hL (k : ι) : (σ.permMatrix ℍ[ℝ] * diagonal d) i k = if σ i = k then d (σ i) else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single k (fun _ _ ht ↦ by simp [diagonal_apply_ne _ ht])
      (by simp)]
    simp [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply]
    split_ifs with h <;> simp [h]
  simp_rw [hL, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single (σ i) (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp)]
  by_cases hij : i = j
  · subst hij; simp [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply]
  · have hne : σ j ≠ σ i := fun h ↦ hij (σ.injective h).symm
    simp [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, hij, hne]

/-- Permuting the spectrum `μ` preserves `Matrix.quatHermitianOrbit`. -/
theorem quatHermitianOrbit_comp_perm (μ : ι → ℝ) (σ : Equiv.Perm ι) :
    quatHermitianOrbit (μ ∘ σ) = quatHermitianOrbit μ := by
  ext H
  refine ⟨?_, ?_⟩
  · rintro ⟨U, hU, rfl⟩
    refine ⟨U * σ.permMatrix ℍ[ℝ], mul_mem hU (permMatrix_mem_unitary_quat σ), ?_⟩
    have hperm : σ.permMatrix ℍ[ℝ] * diagonal (fun i ↦ (μ i : ℍ[ℝ])) *
        (σ.permMatrix ℍ[ℝ])ᴴ = diagonal (fun i ↦ ((μ ∘ σ) i : ℍ[ℝ])) :=
      permMatrix_mul_diagonal_mul_conjTranspose σ _
    rw [← hperm]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  · rintro ⟨U, hU, rfl⟩
    refine ⟨U * σ⁻¹.permMatrix ℍ[ℝ], mul_mem hU (permMatrix_mem_unitary_quat σ⁻¹), ?_⟩
    have hperm : σ⁻¹.permMatrix ℍ[ℝ] * diagonal (fun i ↦ ((μ ∘ σ) i : ℍ[ℝ])) *
        (σ⁻¹.permMatrix ℍ[ℝ])ᴴ = diagonal (fun i ↦ (μ i : ℍ[ℝ])) := by
      rw [permMatrix_mul_diagonal_mul_conjTranspose]
      simp [Function.comp_def]
    rw [← hperm]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem quatHermitianOrbit_eq_range (μ : ι → ℝ) :
    quatHermitianOrbit μ = Set.range fun U : unitary (Matrix ι ι ℍ[ℝ]) ↦
      U.1 * diagonal (fun i ↦ (μ i : ℍ[ℝ])) * U.1ᴴ := by
  ext H; simp [eq_comm]

/-- The quaternionic Hermitian orbit `Matrix.quatHermitianOrbit μ` is compact. -/
theorem isCompact_quatHermitianOrbit (μ : ι → ℝ) : IsCompact (quatHermitianOrbit μ) := by
  rw [quatHermitianOrbit_eq_range]
  exact isCompact_range
    ((continuous_subtype_val.mul continuous_const).mul continuous_subtype_val.matrix_conjTranspose)

/-- The quaternionic Hermitian orbit `Matrix.quatHermitianOrbit μ` is path-connected. -/
theorem isPathConnected_quatHermitianOrbit (μ : ι → ℝ) :
    IsPathConnected (quatHermitianOrbit μ) := by
  rw [quatHermitianOrbit_eq_range]
  exact isPathConnected_range
    ((continuous_subtype_val.mul continuous_const).mul continuous_subtype_val.matrix_conjTranspose)

/-- Unitary conjugation preserves `Matrix.quatHermitianOrbit`. -/
theorem conj_unitary_mem_quatHermitianOrbit {μ : ι → ℝ} {U : Matrix ι ι ℍ[ℝ]}
    (hU : U ∈ unitary (Matrix ι ι ℍ[ℝ])) {H : Matrix ι ι ℍ[ℝ]}
    (hH : H ∈ quatHermitianOrbit μ) : U * H * Uᴴ ∈ quatHermitianOrbit μ := by
  obtain ⟨V, hV, rfl⟩ := hH
  exact ⟨U * V, mul_mem hU hV, by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]⟩

/-- The squared norms `‖U k i‖ ^ 2` of a quaternionic unitary matrix form a doubly stochastic
matrix. -/
theorem of_norm_sq_mem_doublyStochastic_quaternion {U : Matrix ι ι ℍ[ℝ]}
    (hU : U ∈ unitary (Matrix ι ι ℍ[ℝ])) :
    Matrix.of (fun k i ↦ ‖U k i‖ ^ 2) ∈ doublyStochastic ℝ ι := by
  refine mem_doublyStochastic_iff_sum.2
    ⟨fun _ _ ↦ by rw [of_apply]; positivity, fun k ↦ ?_, fun i ↦ ?_⟩
  · have h := congr_fun₂ hU.2 k k
    simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq,
      ← coe_finset_sum, ← Quaternion.coe_one] at h
    simpa only [of_apply] using Quaternion.coe_inj.mp h
  · have h := congr_fun₂ hU.1 i i
    simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq, Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, ← sq,
      ← coe_finset_sum, ← Quaternion.coe_one] at h
    simpa only [of_apply] using Quaternion.coe_inj.mp h

/-- Diagonal entries of `U * diagonal μ * Uᴴ` over `ℍ[ℝ]` are `∑ i, ‖U k i‖ ^ 2 * μ i`. -/
theorem reDiag_mul_diagonal_mul_conjTranspose (U : Matrix ι ι ℍ[ℝ]) (μ : ι → ℝ) (k : ι) :
    reDiag (U * diagonal (fun i ↦ (μ i : ℍ[ℝ])) * Uᴴ) k = ∑ i, ‖U k i‖ ^ 2 * μ i := by
  rw [reDiag_apply, Matrix.mul_apply, re_finset_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  rw [mul_assoc, Quaternion.coe_commutes, ← mul_assoc, Quaternion.self_mul_star,
    Quaternion.normSq_eq_norm_mul_self, ← sq, ← Quaternion.coe_mul, Quaternion.re_coe]

/-- **Forward quaternionic Schur theorem**: for every `H ∈ quatHermitianOrbit μ`, `reDiag H` lies
in `convexHull ℝ (Set.range fun σ ↦ μ ∘ σ)`. -/
theorem reDiag_mem_convexHull_of_mem_quatHermitianOrbit {μ : ι → ℝ} {H : Matrix ι ι ℍ[ℝ]}
    (hH : H ∈ quatHermitianOrbit μ) :
    reDiag H ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm ι ↦ μ ∘ σ) := by
  obtain ⟨U, hU, rfl⟩ := hH
  convert Matrix.mulVec_mem_convexHull_range_comp_perm
    (of_norm_sq_mem_doublyStochastic_quaternion hU) μ using 1
  ext k
  simp_rw [reDiag_mul_diagonal_mul_conjTranspose]
  simp [Matrix.mulVec, dotProduct]

/-- **Converse quaternionic Horn theorem**: every point in the permutohedron of `μ` is realized
as `reDiag H` for some `H ∈ quatHermitianOrbit μ`. -/
theorem exists_mem_quatHermitianOrbit_reDiag_eq_of_mem_convexHull {μ d : ι → ℝ}
    (hd : d ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm ι ↦ μ ∘ σ)) :
    ∃ H ∈ quatHermitianOrbit μ, reDiag H = d := by
  obtain ⟨Q, hQ, hQd⟩ :=
    Matrix.exists_mem_unitaryGroup_re_diag_mul_diagonal_mul_star_eq (𝕜 := ℝ) hd
  let f : ℝ →+* ℍ[ℝ] := algebraMap ℝ ℍ[ℝ]
  let U : Matrix ι ι ℍ[ℝ] := Q.map f
  have hU_star : Uᴴ = (star Q).map f :=
    Matrix.ext fun i j ↦ by simp [U, Matrix.conjTranspose_apply, Matrix.star_apply, f]
  have hU : U ∈ unitary (Matrix ι ι ℍ[ℝ]) := by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, hU_star]
    exact ⟨by rw [← Matrix.map_mul, Matrix.mem_unitaryGroup_iff'.mp hQ,
        Matrix.map_one f (map_zero f) (map_one f)],
      by rw [← Matrix.map_mul, Matrix.mem_unitaryGroup_iff.mp hQ,
        Matrix.map_one f (map_zero f) (map_one f)]⟩
  refine ⟨U * diagonal (fun i ↦ (μ i : ℍ[ℝ])) * Uᴴ, ⟨U, hU, rfl⟩, ?_⟩
  have hdiag : diagonal (fun i ↦ (μ i : ℍ[ℝ])) = (diagonal μ).map f := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j <;> simp [f, hij]
  rw [show U * diagonal (fun i ↦ (μ i : ℍ[ℝ])) * Uᴴ = (Q * diagonal μ * star Q).map f by
    rw [hdiag, hU_star, ← Matrix.map_mul, ← Matrix.map_mul]]
  ext k
  rw [reDiag_apply, Matrix.map_apply]
  simpa [f] using hQd k

/-- **Quaternionic Schur–Horn theorem**: `reDiag '' quatHermitianOrbit μ` equals
`convexHull ℝ (Set.range fun σ : Equiv.Perm ι ↦ μ ∘ σ)`. -/
theorem image_reDiag_quatHermitianOrbit (μ : ι → ℝ) :
    reDiag '' quatHermitianOrbit μ = convexHull ℝ (Set.range fun σ : Equiv.Perm ι ↦ μ ∘ σ) := by
  ext d
  refine ⟨?_, fun hd ↦ exists_mem_quatHermitianOrbit_reDiag_eq_of_mem_convexHull hd⟩
  rintro ⟨H, hH, rfl⟩
  exact reDiag_mem_convexHull_of_mem_quatHermitianOrbit hH

/-- **Real-part cyclic invariance of quaternionic matrix trace**:
`(A * B).trace.re = (B * A).trace.re`. -/
theorem re_trace_mul_comm_quaternion {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℍ[ℝ]) (B : Matrix n m ℍ[ℝ]) : (A * B).trace.re = (B * A).trace.re := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, re_finset_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Quaternion.re_mul]
  ring

/-- The real part of the trace of `A * Aᴴ` equals `∑ i, ∑ j, ‖A i j‖ ^ 2`. -/
theorem re_trace_mul_conjTranspose_eq_sum_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℍ[ℝ]) : (A * Aᴴ).trace.re = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    re_finset_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Quaternion.self_mul_star, Quaternion.re_coe, Quaternion.normSq_eq_norm_mul_self, sq]

/-- Every matrix `H ∈ quatHermitianOrbit μ` has real trace sum `∑ i, reDiag H i = ∑ i, μ i`. -/
theorem sum_reDiag_eq_sum_of_mem_quatHermitianOrbit {μ : ι → ℝ} {H : Matrix ι ι ℍ[ℝ]}
    (hH : H ∈ quatHermitianOrbit μ) : ∑ i, reDiag H i = ∑ i, μ i := by
  obtain ⟨U, hU, rfl⟩ := hH
  have htr : ∑ i, reDiag (U * diagonal (fun i ↦ (μ i : ℍ[ℝ])) * Uᴴ) i =
      (U * (diagonal (fun i ↦ (μ i : ℍ[ℝ])) * Uᴴ)).trace.re := by
    simp [Matrix.trace, Matrix.mul_assoc, re_finset_sum]
  rw [htr, re_trace_mul_comm_quaternion, Matrix.mul_assoc,
    show Uᴴ * U = 1 from by simpa [Matrix.star_eq_conjTranspose] using hU.1, Matrix.mul_one]
  simp [Matrix.trace, re_finset_sum]

end OrbitAndSchurHorn

/-! ### 3. Recentering equivariant homeomorphism and smooth map -/

section Recenter

variable {ι : Type*} [DecidableEq ι]

/-- Shifting a square quaternionic matrix by a real multiple of the identity:
`quatShift c B = B - (c : ℍ[ℝ]) • (1 : Matrix ι ι ℍ[ℝ])`. -/
@[expose]
def quatShift (c : ℝ) (B : Matrix ι ι ℍ[ℝ]) : Matrix ι ι ℍ[ℝ] :=
  B - (c : ℍ[ℝ]) • (1 : Matrix ι ι ℍ[ℝ])

/-- Defining formula for `Matrix.quatShift`. -/
theorem quatShift_def (c : ℝ) (B : Matrix ι ι ℍ[ℝ]) :
    quatShift c B = B - (c : ℍ[ℝ]) • (1 : Matrix ι ι ℍ[ℝ]) := rfl

private theorem coe_smul_eq_real_smul {α : Type*} (c : ℝ) (A : Matrix α α ℍ[ℝ]) :
    (c : ℍ[ℝ]) • A = c • A :=
  Matrix.ext fun _ _ ↦ by simp [Quaternion.coe_mul_eq_smul]

/-- Entrywise evaluation of `Matrix.quatShift`. -/
@[simp, grind =]
theorem quatShift_apply (c : ℝ) (B : Matrix ι ι ℍ[ℝ]) (i j : ι) :
    quatShift c B i j = B i j - if i = j then (c : ℍ[ℝ]) else 0 := by
  simp [quatShift, Matrix.one_apply]

/-- Shifting by `0` is the identity. -/
@[simp, grind =]
theorem quatShift_zero (B : Matrix ι ι ℍ[ℝ]) : quatShift 0 B = B := by
  simp [quatShift]

/-- Composition law for `Matrix.quatShift`. -/
@[simp, grind =]
theorem quatShift_quatShift (c₁ c₂ : ℝ) (B : Matrix ι ι ℍ[ℝ]) :
    quatShift c₁ (quatShift c₂ B) = quatShift (c₁ + c₂) B := by
  simp only [quatShift, coe_smul_eq_real_smul]
  rw [add_smul]
  abel

/-- Shifting a real diagonal matrix by `c` subtracts `c` from each diagonal entry. -/
theorem quatShift_diagonal (c : ℝ) (μ : ι → ℝ) :
    quatShift c (diagonal fun i ↦ (μ i : ℍ[ℝ])) = diagonal fun i ↦ ((μ i - c : ℝ) : ℍ[ℝ]) := by
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j <;> simp [hij]

/-- Conjugate transpose commutes with `Matrix.quatShift`. -/
@[simp, grind =]
theorem conjTranspose_quatShift (c : ℝ) (B : Matrix ι ι ℍ[ℝ]) :
    (quatShift c B)ᴴ = quatShift c Bᴴ := by
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j <;> simp [Matrix.conjTranspose_apply, hij, Ne.symm]

/-- `Matrix.quatShift c` preserves Hermiticity. -/
theorem isHermitian_quatShift_iff (c : ℝ) (B : Matrix ι ι ℍ[ℝ]) :
    (quatShift c B).IsHermitian ↔ B.IsHermitian := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congrArg (quatShift (-c)) h.eq
    rw [conjTranspose_quatShift] at h1
    simpa [Matrix.IsHermitian] using h1
  · rw [Matrix.IsHermitian, conjTranspose_quatShift, h.eq]

/-- `Matrix.quatShift c` is equivariant under quaternionic unitary conjugation. -/
theorem quatShift_conj_unitary [Fintype ι] (c : ℝ) {U : Matrix ι ι ℍ[ℝ]}
    (hU : U ∈ unitary (Matrix ι ι ℍ[ℝ])) (B : Matrix ι ι ℍ[ℝ]) :
    U * quatShift c B * Uᴴ = quatShift c (U * B * Uᴴ) := by
  simp only [quatShift, coe_smul_eq_real_smul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one]
  rw [show U * Uᴴ = 1 from by simpa [Matrix.star_eq_conjTranspose] using hU.2]

/-- Intertwining between `Matrix.reDiag` and `Matrix.quatShift`. -/
theorem reDiag_quatShift (c : ℝ) (B : Matrix ι ι ℍ[ℝ]) :
    reDiag (quatShift c B) = fun i ↦ reDiag B i - c := by
  ext i; simp [reDiag]

/-- Shifting by `c` maps `quatHermitianOrbit μ` bijectively onto
`quatHermitianOrbit (fun i ↦ μ i - c)`. -/
theorem mem_quatHermitianOrbit_quatShift_iff [Fintype ι] (c : ℝ) (μ : ι → ℝ)
    (B : Matrix ι ι ℍ[ℝ]) :
    quatShift c B ∈ quatHermitianOrbit (fun i ↦ μ i - c) ↔ B ∈ quatHermitianOrbit μ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨U, hU, hB⟩
    refine ⟨U, hU, ?_⟩
    have hshift : quatShift c B = quatShift c (U * diagonal (fun i ↦ (μ i : ℍ[ℝ])) * Uᴴ) := by
      rw [hB, ← quatShift_conj_unitary c hU, quatShift_diagonal]
    simpa using congrArg (quatShift (-c)) hshift
  · rintro ⟨U, hU, rfl⟩
    exact ⟨U, hU, by rw [← quatShift_conj_unitary c hU, quatShift_diagonal]⟩

/-- `Matrix.quatShift c` is continuous on `Matrix ι ι ℍ[ℝ]`. -/
@[fun_prop]
theorem continuous_quatShift (c : ℝ) : Continuous (quatShift (ι := ι) c) := by
  change Continuous fun B : Matrix ι ι ℍ[ℝ] ↦ B - (c : ℍ[ℝ]) • (1 : Matrix ι ι ℍ[ℝ])
  exact continuous_id.sub continuous_const

open scoped Matrix.Norms.Frobenius in
/-- `Matrix.quatShift c` is smooth (`C^ω`) on `Matrix ι ι ℍ[ℝ]` for the Frobenius norm. -/
theorem contDiff_quatShift [Fintype ι] (c : ℝ) {r : WithTop ℕ∞} :
    ContDiff ℝ r (quatShift (ι := ι) c) := by
  change ContDiff ℝ r fun B : Matrix ι ι ℍ[ℝ] ↦ B - (c : ℍ[ℝ]) • (1 : Matrix ι ι ℍ[ℝ])
  exact contDiff_id.sub contDiff_const

/-- **Equivariant recentering homeomorphism** on quaternionic Hermitian orbits. -/
@[expose]
def quatHermitianOrbitRecenterHomeomorph [Fintype ι] (c : ℝ) (μ : ι → ℝ) :
    ↥(quatHermitianOrbit μ) ≃ₜ ↥(quatHermitianOrbit (fun i ↦ μ i - c)) where
  toFun B := ⟨quatShift c B.1, (mem_quatHermitianOrbit_quatShift_iff c μ B.1).mpr B.2⟩
  invFun B := ⟨quatShift (-c) B.1,
    (mem_quatHermitianOrbit_quatShift_iff c μ (quatShift (-c) B.1)).mp
      (by rw [quatShift_quatShift, add_neg_cancel, quatShift_zero]; exact B.2)⟩
  left_inv B := Subtype.ext (by simp)
  right_inv B := Subtype.ext (by simp)
  continuous_toFun :=
    continuous_induced_rng.mpr ((continuous_quatShift c).comp continuous_subtype_val)
  continuous_invFun :=
    continuous_induced_rng.mpr ((continuous_quatShift (-c)).comp continuous_subtype_val)

/-- Underlying matrix of `Matrix.quatHermitianOrbitRecenterHomeomorph`. -/
@[simp]
theorem coe_quatHermitianOrbitRecenterHomeomorph_apply [Fintype ι] (c : ℝ) (μ : ι → ℝ)
    (B : ↥(quatHermitianOrbit μ)) :
    (quatHermitianOrbitRecenterHomeomorph c μ B : Matrix ι ι ℍ[ℝ]) = quatShift c B.1 := rfl

/-- Underlying matrix of the inverse of `Matrix.quatHermitianOrbitRecenterHomeomorph`. -/
@[simp]
theorem coe_quatHermitianOrbitRecenterHomeomorph_symm_apply [Fintype ι] (c : ℝ) (μ : ι → ℝ)
    (B : ↥(quatHermitianOrbit (fun i ↦ μ i - c))) :
    ((quatHermitianOrbitRecenterHomeomorph c μ).symm B : Matrix ι ι ℍ[ℝ]) =
      quatShift (-c) B.1 := rfl

/-- Unitary conjugation equivariance of `Matrix.quatHermitianOrbitRecenterHomeomorph`. -/
theorem quatHermitianOrbitRecenterHomeomorph_conj_unitary [Fintype ι] (c : ℝ) (μ : ι → ℝ)
    {U : Matrix ι ι ℍ[ℝ]} (hU : U ∈ unitary (Matrix ι ι ℍ[ℝ]))
    (B : ↥(quatHermitianOrbit μ)) :
    quatHermitianOrbitRecenterHomeomorph c μ
        ⟨U * B.1 * Uᴴ, conj_unitary_mem_quatHermitianOrbit hU B.2⟩ =
      ⟨U * (quatHermitianOrbitRecenterHomeomorph c μ B : Matrix ι ι ℍ[ℝ]) * Uᴴ,
        conj_unitary_mem_quatHermitianOrbit hU (quatHermitianOrbitRecenterHomeomorph c μ B).2⟩ :=
  Subtype.ext (quatShift_conj_unitary c hU B.1).symm

/-- Commuting diagram for `Matrix.quatHermitianOrbitRecenterHomeomorph` and `Matrix.reDiag`. -/
theorem reDiag_quatHermitianOrbitRecenterHomeomorph [Fintype ι] (c : ℝ) (μ : ι → ℝ)
    (B : ↥(quatHermitianOrbit μ)) :
    reDiag (quatHermitianOrbitRecenterHomeomorph c μ B : Matrix ι ι ℍ[ℝ]) =
      fun i ↦ reDiag B.1 i - c := reDiag_quatShift c B.1

end Recenter

/-! ### 4. Concrete nontrivial witness on `Fin 2` -/

section Witness

private noncomputable def witnessU : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  Matrix.of fun i j ↦ if i = j then ⟨3 / 5, 0, 0, 0⟩ else ⟨0, 0, 4 / 5, 0⟩

private theorem witnessU_mem_unitary : witnessU ∈ unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  have hmul (i j : Fin 2) : (witnessUᴴ * witnessU) i j = (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) i j ∧
      (witnessU * witnessUᴴ) i j = (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) i j := by
    fin_cases i <;> fin_cases j <;> simp only [witnessU, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.one_apply] <;> constructor <;> ext <;> norm_num
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]
  exact ⟨Matrix.ext fun i j ↦ (hmul i j).1, Matrix.ext fun i j ↦ (hmul i j).2⟩

/-- Concrete nontrivial witness on `Fin 2`: a non-diagonal quaternionic Hermitian matrix with
`(H 0 1).imJ ≠ 0` in `quatHermitianOrbit ![3, -1]`, its Schur–Horn diagonal `![11 / 25, 39 / 25]`,
and its recentered traceless image `quatShift 1 H ∈ quatHermitianOrbit ![2, -2]`. -/
theorem exists_nondiag_mem_quatHermitianOrbit_fin_two :
    ∃ H : Matrix (Fin 2) (Fin 2) ℍ[ℝ],
      H ∈ quatHermitianOrbit ![3, -1] ∧ (H 0 1).imJ ≠ 0 ∧ reDiag H = ![11 / 25, 39 / 25] ∧
      reDiag H ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin 2) ↦ ![3, -1] ∘ σ) ∧
      quatShift 1 H ∈ quatHermitianOrbit ![2, -2] ∧ ∑ i : Fin 2, reDiag (quatShift 1 H) i = 0 := by
  let μ : Fin 2 → ℝ := ![3, -1]
  let H : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := witnessU * diagonal (fun i ↦ (μ i : ℍ[ℝ])) * witnessUᴴ
  have hH_mem : H ∈ quatHermitianOrbit μ := ⟨witnessU, witnessU_mem_unitary, rfl⟩
  have h01 : (H 0 1).imJ ≠ 0 := by
    have himJ : (H 0 1).imJ = -48 / 25 := by
      simp only [H, μ, witnessU, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Fin.sum_univ_two, Fin.isValue]
      norm_num
    rw [himJ]
    norm_num
  have hdiag : reDiag H = ![11 / 25, 39 / 25] := by
    ext i
    fin_cases i <;>
      · simp only [reDiag_apply, H, μ, witnessU, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.of_apply, Fin.sum_univ_two, Fin.isValue]
        norm_num
  have hshift : quatShift 1 H ∈ quatHermitianOrbit ![2, -2] := by
    have hmu : (fun i : Fin 2 ↦ μ i - 1) = ![2, -2] := by
      ext i
      fin_cases i <;> simp [μ] <;> norm_num
    rw [← hmu]
    exact (mem_quatHermitianOrbit_quatShift_iff 1 μ H).mpr hH_mem
  refine ⟨H, hH_mem, h01, hdiag, reDiag_mem_convexHull_of_mem_quatHermitianOrbit hH_mem,
    hshift, ?_⟩
  rw [sum_reDiag_eq_sum_of_mem_quatHermitianOrbit hshift, Fin.sum_univ_two]
  norm_num

end Witness

end Matrix
