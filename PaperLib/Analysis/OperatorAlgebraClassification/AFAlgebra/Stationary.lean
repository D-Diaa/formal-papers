module

public import PaperLib.Analysis.OperatorAlgebraClassification.AFAlgebra.Elliott
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Stationary Bratteli Diagrams, Unimodular Dimension Groups, and Companion Matrices
Develops stationary Bratteli diagrams `Order.BratteliDiagram.stationary A d` (constant stage rank
`n` and constant incidence matrix `A : Matrix (Fin n) (Fin n) ℕ`), linking them to unimodular union
cones (`Order.unimodularUnionCone`), Elliott's unital and stable AF-algebra classification
(`CStarAlgebra.BratteliAFAlgebra`), algebraic unit eigenvalues of unimodular matrices, and
$\mathrm{GL}_n(\mathbb{Z})$-companion matrices (`Matrix.AreCompanion`).

## Main declarations
- **Stationary diagrams**: `Order.simplicialTransMatrix_const`, `Order.BratteliDiagram.stationary`,
  `stationary_stageDim`, `stationary_intStageDim`, `simplicialTransMatrix_stationary`,
  `isUnital_stationary_iff`, `isPrimitive_stationary_iff`, `stationaryShiftOrderIso`.
- **Unimodular link & Elliott classification**: `Order.natMatOfGL`,
  `stationaryUnimodularOrderIso`, `stationaryDimensionGroupInitDimIso`,
  `stationarySubmatrixOrderIso`, `CStarAlgebra.nonempty_stabilizedEquiv_stationary_of_initDim`,
  `CStarAlgebra.exists_stabilizedEquiv_stationary_shift`,
  `CStarAlgebra.exists_starAlgEquiv_stationary_submatrix`.
- **Unimodular eigenvalues**: `Matrix.isUnit_charpoly_coeff_zero_iff`,
  `Matrix.isUnit_of_aeval_charpoly_eq_zero`, `Matrix.not_isUnit_eigenvalue_of_det_two`.
- **Companion matrices & $D = 15$ witnesses**: `Matrix.AreCompanion`, `areCompanion_symm`,
  `areCompanion_congr_gl`, `permGL`, `not_areCompanion_of_le_one`, `companionMatrix15A`,
  `companionMatrix15B`, `areCompanion_companionMatrix15A_companionMatrix15B`,
  `not_areCompanion_companionMatrix15A_transpose`,
  `CStarAlgebra.nonempty_starAlgEquiv_companion15A_transpose`.
-/

public section

open scoped Matrix Polynomial

/-! ### Section 1: Stationary Bratteli Diagrams -/

namespace Order

/-- Composite transition matrix from stage `i` to stage `j` (`i ≤ j`) for a constant matrix
system `(fun _ ↦ n, fun _ ↦ M)` equals `M ^ (j - i)`. -/
theorem simplicialTransMatrix_const {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) {i j : ℕ}
    (hij : i ≤ j) : simplicialTransMatrix (fun _ ↦ n) (fun _ ↦ M) i j hij = M ^ (j - i) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ k hik ih => rw [simplicialTransMatrix_succ_of_le _ _ hik, ih, Nat.succ_sub hik, pow_succ']

private lemma simplicialTransMap_const {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) {i j : ℕ}
    (hij : i ≤ j) (x : Fin n → ℤ) :
    simplicialTransMap (fun _ ↦ n) (fun _ ↦ M) i j hij x = (M ^ (j - i)).mulVec x := by
  rw [simplicialTransMap_apply, simplicialTransMatrix_const]

private lemma natMatrix_map_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (m : ℕ) :
    (A ^ m).map (Nat.cast : ℕ → ℤ) = (A.map (Nat.cast : ℕ → ℤ)) ^ m := by
  induction m with
  | zero => ext i j; by_cases h : i = j <;> simp [h]
  | succ m ih => rw [pow_succ, pow_succ, ← ih]; exact Matrix.map_mul (f := Nat.castRingHom ℤ)

private lemma intMap_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (i j : Fin n) :
    0 ≤ (A.map (Nat.cast : ℕ → ℤ)) i j := Nat.cast_nonneg _

namespace BratteliDiagram

/-- Stationary Bratteli diagram with constant stage rank `n`, constant incidence matrix
`A : Matrix (Fin n) (Fin n) ℕ`, and initial stage-`0` dimension vector `initDim : Fin n → ℕ`. -/
@[expose] def stationary {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (initDim : Fin n → ℕ) :
    BratteliDiagram where
  rank _ := n; mult _ := A; initDim := initDim

section StationaryAPI
variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (d : Fin n → ℕ)
theorem stationary_def : stationary A d = ⟨fun _ ↦ n, fun _ ↦ A, d⟩ := rfl

@[simp, grind =] theorem stationary_rank (k : ℕ) : (stationary A d).rank k = n := rfl

@[simp, grind =] theorem stationary_mult (k : ℕ) : (stationary A d).mult k = A := rfl

@[simp, grind =] theorem stationary_initDim : (stationary A d).initDim = d := rfl

@[simp, grind =] theorem stationary_intMult (k : ℕ) :
    (stationary A d).intMult k = A.map (Nat.cast : ℕ → ℤ) := rfl

@[simp, grind =] theorem stationary_intInitDim (j : Fin n) :
    (stationary A d).intInitDim j = (d j : ℤ) := rfl

/-- Stage-`k` natural size vector of `stationary A d` equals `(A ^ k).mulVec d`. -/
@[simp, grind =] theorem stationary_stageDim (k : ℕ) :
    (stationary A d).stageDim k = (A ^ k).mulVec d := by
  induction k with
  | zero => simp
  | succ k ih =>
    change A.mulVec ((stationary A d).stageDim k) = (A ^ (k + 1)).mulVec d
    rw [ih, Matrix.mulVec_mulVec, ← pow_succ']

/-- Stage-`k` integer size vector of `stationary A d`. -/
@[simp, grind =] theorem stationary_intStageDim (k : ℕ) :
    (stationary A d).intStageDim k =
      ((A.map (Nat.cast : ℕ → ℤ)) ^ k).mulVec (fun j ↦ (d j : ℤ)) := by
  have h := stationary_stageDim A d k; funext (i : Fin n)
  change ((stationary A d).stageDim k i : ℤ) = _
  rw [congrFun h i, ← natMatrix_map_pow]; simp [Matrix.mulVec, dotProduct]

/-- Transition matrix of `stationary A d` from stage `i` to stage `j` (`i ≤ j`). -/
@[simp, grind =] theorem simplicialTransMatrix_stationary {i j : ℕ} (hij : i ≤ j) :
    simplicialTransMatrix (stationary A d).rank (stationary A d).intMult i j hij =
      (A.map (Nat.cast : ℕ → ℤ)) ^ (j - i) :=
  simplicialTransMatrix_const (A.map (Nat.cast : ℕ → ℤ)) hij

/-- Stage-to-stage linear transition map of `stationary A d`. -/
@[grind =] theorem simplicialTransMap_stationary {i j : ℕ} (hij : i ≤ j) (x : Fin n → ℤ) :
    simplicialTransMap (stationary A d).rank (stationary A d).intMult i j hij x =
      ((A.map (Nat.cast : ℕ → ℤ)) ^ (j - i)).mulVec x :=
  simplicialTransMap_const (A.map (Nat.cast : ℕ → ℤ)) hij x

/-- Exact characterization of unitality for `stationary A d`. -/
@[simp, grind =] theorem isUnital_stationary_iff :
    (stationary A d).IsUnital ↔
      (∀ j : Fin n, 1 ≤ d j) ∧ (∀ i : Fin n, ∃ j : Fin n, 1 ≤ A i j) := by
  rw [isUnital_iff]
  exact ⟨fun ⟨hd, hA⟩ ↦ ⟨hd, hA 0⟩, fun ⟨hd, hA⟩ ↦ ⟨hd, fun _ ↦ hA⟩⟩

/-- Exact characterization of primitivity for `stationary A d`: some `A ^ m` (`0 < m`) has all
entries at least `1`. -/
@[simp, grind =] theorem isPrimitive_stationary_iff :
    (stationary A d).IsPrimitive ↔ ∃ m : ℕ, 0 < m ∧ ∀ i j : Fin n, 1 ≤ (A ^ m) i j := by
  rw [isPrimitive_iff]
  refine ⟨fun h ↦ ?_, fun ⟨m, hm, hpos⟩ k ↦ ?_⟩
  · obtain ⟨m, hm, hmat⟩ := h 0; refine ⟨m, hm, fun i j ↦ ?_⟩
    have hij := hmat i j
    rw [simplicialTransMatrix_stationary, Nat.sub_zero, ← natMatrix_map_pow] at hij
    exact Int.ofNat_le.mp hij
  · refine ⟨k + m, Nat.lt_add_of_pos_right hm, fun i j ↦ ?_⟩
    rw [simplicialTransMatrix_stationary, Nat.add_sub_cancel_left, ← natMatrix_map_pow]
    exact Int.ofNat_le.mpr (hpos i j)
end StationaryAPI

theorem isPrimitive_stationary_iff_of_initDim {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (d₁ d₂ : Fin n → ℕ) : (stationary A d₁).IsPrimitive ↔ (stationary A d₂).IsPrimitive := by
  simp only [isPrimitive_stationary_iff]

/-- Every strictly positive matrix `A` yields a primitive stationary diagram (`m = 1`). -/
theorem isPrimitive_stationary_of_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : ∀ i j : Fin n, 1 ≤ A i j) (d : Fin n → ℕ) : (stationary A d).IsPrimitive :=
  (isPrimitive_stationary_iff A d).mpr ⟨1, Nat.zero_lt_one, fun i j ↦ by simpa using hA i j⟩

/-- Every strictly positive matrix `A` and positive `d` yield a unital stationary diagram. -/
theorem isUnital_stationary_of_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : ∀ i j : Fin n, 1 ≤ A i j) {d : Fin n → ℕ} (hd : ∀ j : Fin n, 1 ≤ d j) :
    (stationary A d).IsUnital :=
  (isUnital_stationary_iff A d).mpr ⟨hd, fun i ↦ ⟨i, hA i i⟩⟩

/-- Every primitive stationary diagram with positive initial vector `d` is automatically unital. -/
theorem isUnital_stationary_of_isPrimitive {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    {d : Fin n → ℕ} (hP : (stationary A d).IsPrimitive) (hd : ∀ j : Fin n, 1 ≤ d j) :
    (stationary A d).IsUnital := by
  rw [isUnital_stationary_iff]; refine ⟨hd, fun i ↦ ?_⟩
  obtain ⟨m, hm, hpos⟩ := (isPrimitive_stationary_iff A d).mp hP
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  by_contra hzero; push Not at hzero
  have hrow : ∀ j : Fin n, A i j = 0 := fun j ↦ Nat.lt_one_iff.mp (hzero j)
  have h0 : (A ^ (k + 1)) i i = 0 := by
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hrow j, zero_mul]
  have hp := hpos i i; rw [show k.succ = k + 1 from rfl, h0] at hp; omega

theorem stationary_allOnes_eq :
    stationary (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℕ)) (fun _ ↦ 1) = stationaryAllOnesBratteli := rfl

theorem stationary_decoupledDyadic_eq :
    stationary (Matrix.of fun i j : Fin 2 ↦ if i.1 = j.1 then 2 else 0) (fun _ ↦ 1) =
      decoupledDyadicBratteli := rfl

section ConstLift
variable {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℤ}
  (h₁ : ∀ i j, 0 ≤ M₁ i j) (h₂ : ∀ i j, 0 ≤ M₂ i j)
  (fwd : ∀ _ : ℕ, (Fin n → ℤ) →ₗ[ℤ] SimplicialLimitGroup (fun _ ↦ n) (fun _ ↦ M₂))
  (hfwd : ∀ ⦃i j : ℕ⦄ (hij : i ≤ j) (v : Fin n → ℤ),
    fwd j (simplicialTransMap (fun _ ↦ n) (fun _ ↦ M₁) i j hij v) = fwd i v)
  (bwd : ∀ _ : ℕ, (Fin n → ℤ) →ₗ[ℤ] SimplicialLimitGroup (fun _ ↦ n) (fun _ ↦ M₁))
  (hbwd : ∀ ⦃i j : ℕ⦄ (hij : i ≤ j) (w : Fin n → ℤ),
    bwd j (simplicialTransMap (fun _ ↦ n) (fun _ ↦ M₂) i j hij w) = bwd i w)
  (hleft : ∀ k (v : Fin n → ℤ),
    DirectLimit.Module.lift ℤ ℕ (fun _ ↦ Fin n → ℤ) (simplicialTransMap (fun _ ↦ n) (fun _ ↦ M₂))
      bwd hbwd (fwd k v) = simplicialOf (fun _ ↦ n) (fun _ ↦ M₁) k v)
  (hright : ∀ k (w : Fin n → ℤ),
    DirectLimit.Module.lift ℤ ℕ (fun _ ↦ Fin n → ℤ) (simplicialTransMap (fun _ ↦ n) (fun _ ↦ M₁))
      fwd hfwd (bwd k w) = simplicialOf (fun _ ↦ n) (fun _ ↦ M₂) k w)
  (hc₁ : ∀ k (v : Fin n → ℤ), v ∈ stdSimplicialCone n →
    fwd k v ∈ simplicialLimitCone (fun _ ↦ n) (fun _ ↦ M₂) (fun _ ↦ h₂))
  (hc₂ : ∀ k (w : Fin n → ℤ), w ∈ stdSimplicialCone n →
    bwd k w ∈ simplicialLimitCone (fun _ ↦ n) (fun _ ↦ M₁) (fun _ ↦ h₁))
private noncomputable def liftConstOrderIso :
    WithCone (simplicialLimitCone (fun _ ↦ n) (fun _ ↦ M₁) (fun _ ↦ h₁)) ≃+o
      WithCone (simplicialLimitCone (fun _ ↦ n) (fun _ ↦ M₂) (fun _ ↦ h₂)) := by
  let F := DirectLimit.Module.lift ℤ ℕ (fun _ ↦ Fin n → ℤ)
    (simplicialTransMap (fun _ ↦ n) (fun _ ↦ M₁)) fwd hfwd
  let B := DirectLimit.Module.lift ℤ ℕ (fun _ ↦ Fin n → ℤ)
    (simplicialTransMap (fun _ ↦ n) (fun _ ↦ M₂)) bwd hbwd
  have hF : ∀ k v, F (simplicialOf (fun _ ↦ n) (fun _ ↦ M₁) k v) = fwd k v := fun k v ↦ by
    rw [simplicialOf_def]; exact DirectLimit.Module.lift_of (G := fun _ : ℕ ↦ Fin n → ℤ)
      (f := simplicialTransMap (fun _ ↦ n) (fun _ ↦ M₁)) fwd hfwd (i := k) v
  have hB : ∀ k w, B (simplicialOf (fun _ ↦ n) (fun _ ↦ M₂) k w) = bwd k w := fun k w ↦ by
    rw [simplicialOf_def]; exact DirectLimit.Module.lift_of (G := fun _ : ℕ ↦ Fin n → ℤ)
      (f := simplicialTransMap (fun _ ↦ n) (fun _ ↦ M₂)) bwd hbwd (i := k) w
  let e : SimplicialLimitGroup (fun _ ↦ n) (fun _ ↦ M₁) ≃+
      SimplicialLimitGroup (fun _ ↦ n) (fun _ ↦ M₂) :=
    { toFun := F, invFun := B, map_add' := map_add F,
      left_inv := fun g ↦ by
        obtain ⟨k, v, rfl⟩ := exists_simplicialOf _ _ g; rw [hF]; exact hleft k v
      right_inv := fun g ↦ by
        obtain ⟨k, w, rfl⟩ := exists_simplicialOf _ _ g; rw [hB]; exact hright k w }
  exact WithCone.orderAddMonoidIsoMk e fun g ↦ ⟨fun hg ↦ by
    obtain ⟨k, w, hw, hkw⟩ := mem_simplicialLimitCone_iff.mp hg
    have hg_eq : g = B (simplicialOf (fun _ ↦ n) (fun _ ↦ M₂) k w) := by
      rw [hkw]; exact (e.left_inv g).symm
    rw [hg_eq, hB]; exact hc₂ k w hw, fun hg ↦ by
    obtain ⟨k, v, hv, rfl⟩ := mem_simplicialLimitCone_iff.mp hg
    change F (simplicialOf (fun _ ↦ n) (fun _ ↦ M₁) k v) ∈ _; rw [hF]; exact hc₁ k v hv⟩

private lemma liftConstOrderIso_stage (k : ℕ) (v : Fin n → ℤ) :
    WithCone.ofCone (simplicialLimitCone (fun _ ↦ n) (fun _ ↦ M₂) (fun _ ↦ h₂))
        (liftConstOrderIso h₁ h₂ fwd hfwd bwd hbwd hleft hright hc₁ hc₂
          (simplicialOrderHom (fun _ ↦ n) (fun _ ↦ M₁) (fun _ ↦ h₁) k v)) = fwd k v := by
  rw [liftConstOrderIso, WithCone.ofCone_orderAddMonoidIsoMk_apply,
    ofCone_simplicialOrderHom_apply, simplicialOf_def]
  exact DirectLimit.Module.lift_of (G := fun _ : ℕ ↦ Fin n → ℤ)
    (f := simplicialTransMap (fun _ ↦ n) (fun _ ↦ M₁)) fwd hfwd (i := k) v

private lemma liftConstOrderIso_symm_stage (k : ℕ) (w : Fin n → ℤ) :
    WithCone.ofCone (simplicialLimitCone (fun _ ↦ n) (fun _ ↦ M₁) (fun _ ↦ h₁))
        ((liftConstOrderIso h₁ h₂ fwd hfwd bwd hbwd hleft hright hc₁ hc₂).symm
          (simplicialOrderHom (fun _ ↦ n) (fun _ ↦ M₂) (fun _ ↦ h₂) k w)) = bwd k w := by
  have h0 : simplicialOrderHom (fun _ ↦ n) (fun _ ↦ M₂) (fun _ ↦ h₂) k w =
      WithCone.toCone _ (simplicialOf (fun _ ↦ n) (fun _ ↦ M₂) k w) := rfl
  rw [h0, liftConstOrderIso, WithCone.orderAddMonoidIsoMk_symm_toCone, WithCone.ofCone_toCone]
  change DirectLimit.Module.lift ℤ ℕ (fun _ ↦ Fin n → ℤ)
    (simplicialTransMap (fun _ ↦ n) (fun _ ↦ M₂)) bwd hbwd
    (simplicialOf (fun _ ↦ n) (fun _ ↦ M₂) k w) = _
  rw [simplicialOf_def]; exact DirectLimit.Module.lift_of (G := fun _ : ℕ ↦ Fin n → ℤ)
    (f := simplicialTransMap (fun _ ↦ n) (fun _ ↦ M₂)) bwd hbwd (i := k) w
end ConstLift

private noncomputable def shiftConstIso {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    WithCone (simplicialLimitCone (fun _ ↦ n) (fun _ ↦ A.map (Nat.cast : ℕ → ℤ))
      (fun _ ↦ intMap_nonneg A)) ≃+o
    WithCone (simplicialLimitCone (fun _ ↦ n) (fun _ ↦ A.map (Nat.cast : ℕ → ℤ))
      (fun _ ↦ intMap_nonneg A)) :=
  liftConstOrderIso (intMap_nonneg A) (intMap_nonneg A)
    (fun k ↦ simplicialOf (fun _ ↦ n) (fun _ ↦ A.map (Nat.cast : ℕ → ℤ)) (k + 1))
    (fun i j hij x ↦ by
      have hs : simplicialTransMap (fun _ ↦ n) (fun _ ↦ A.map (Nat.cast : ℕ → ℤ)) (i + 1) (j + 1)
          (Nat.succ_le_succ hij) x =
          simplicialTransMap (fun _ ↦ n) (fun _ ↦ A.map (Nat.cast : ℕ → ℤ)) i j hij x := by
        rw [simplicialTransMap_const, simplicialTransMap_const, Nat.add_sub_add_right]
      rw [← hs]; exact simplicialOf_transMap (fun _ ↦ n) _ (Nat.succ_le_succ hij) x)
    (fun k ↦ (simplicialOf (fun _ ↦ n) (fun _ ↦ A.map (Nat.cast : ℕ → ℤ)) k).comp
      (Matrix.mulVecLin (A.map (Nat.cast : ℕ → ℤ))))
    (fun i j hij x ↦ by
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply]
      have hc : (A.map (Nat.cast : ℕ → ℤ)).mulVec
          (simplicialTransMap (fun _ ↦ n) (fun _ ↦ A.map (Nat.cast : ℕ → ℤ)) i j hij x) =
          simplicialTransMap (fun _ ↦ n) (fun _ ↦ A.map (Nat.cast : ℕ → ℤ)) i j hij
            ((A.map (Nat.cast : ℕ → ℤ)).mulVec x) := by
        rw [simplicialTransMap_const, simplicialTransMap_const, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec, ← pow_succ', ← pow_succ]
      rw [hc]; exact simplicialOf_transMap (fun _ ↦ n) _ hij _)
    (fun k v ↦ by
      rw [simplicialOf_def, DirectLimit.Module.lift_of]
      exact simplicialOf_step (fun _ ↦ n) (fun _ ↦ A.map (Nat.cast : ℕ → ℤ)) k v)
    (fun k w ↦ by
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply]
      rw [simplicialOf_def, DirectLimit.Module.lift_of]
      exact simplicialOf_step (fun _ ↦ n) (fun _ ↦ A.map (Nat.cast : ℕ → ℤ)) k w)
    (fun k v hv ↦ mem_simplicialLimitCone_iff.mpr ⟨k + 1, v, hv, rfl⟩)
    (fun k w hw ↦ mem_simplicialLimitCone_iff.mpr
      ⟨k, (A.map (Nat.cast : ℕ → ℤ)).mulVec w,
        mulVec_mem_stdSimplicialCone (intMap_nonneg A) hw, rfl⟩)

private lemma shiftConstIso_stage {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (k : ℕ)
    (x : Fin n → ℤ) :
    WithCone.ofCone _ (shiftConstIso A (simplicialOrderHom (fun _ ↦ n)
      (fun _ ↦ A.map (Nat.cast : ℕ → ℤ)) (fun _ ↦ intMap_nonneg A) k x)) =
      simplicialOf (fun _ ↦ n) (fun _ ↦ A.map (Nat.cast : ℕ → ℤ)) (k + 1) x := by
  rw [shiftConstIso, liftConstOrderIso_stage]

private lemma shiftConstIso_symm_stage {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (k : ℕ)
    (x : Fin n → ℤ) :
    WithCone.ofCone _ ((shiftConstIso A).symm (simplicialOrderHom (fun _ ↦ n)
      (fun _ ↦ A.map (Nat.cast : ℕ → ℤ)) (fun _ ↦ intMap_nonneg A) k x)) =
      simplicialOf (fun _ ↦ n) (fun _ ↦ A.map (Nat.cast : ℕ → ℤ)) k
        ((A.map (Nat.cast : ℕ → ℤ)).mulVec x) := by
  rw [shiftConstIso, liftConstOrderIso_symm_stage]; rfl

/-- Canonical shift order automorphism on `(stationary A d).DimensionGroup`, shifting stage `k` to
stage `k + 1` (inverse to multiplication by `A.map Nat.cast` at every stage). -/
noncomputable def stationaryShiftOrderIso {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (d : Fin n → ℕ) : (stationary A d).DimensionGroup ≃+o (stationary A d).DimensionGroup :=
  shiftConstIso A

theorem stationaryShiftOrderIso_stageOrderHom {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (d : Fin n → ℕ) (k : ℕ) (x : Fin n → ℤ) :
    stationaryShiftOrderIso A d ((stationary A d).stageOrderHom k x) =
      (stationary A d).stageOrderHom (k + 1) x := by
  exact (WithCone.ofCone _).injective (shiftConstIso_stage A k x)

theorem stationaryShiftOrderIso_symm_stageOrderHom {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (d : Fin n → ℕ) (k : ℕ) (x : Fin n → ℤ) :
    (stationaryShiftOrderIso A d).symm ((stationary A d).stageOrderHom k x) =
      (stationary A d).stageOrderHom k ((A.map (Nat.cast : ℕ → ℤ)).mulVec x) := by
  exact (WithCone.ofCone _).injective (shiftConstIso_symm_stage A k x)

end BratteliDiagram

/-! ### Section 2: Unimodular Link, Permutation Similarity, and Elliott AF Classification -/

/-- Nonnegative natural-number matrix extracted entrywise via `Int.toNat` from `U ∈ GL (Fin n) ℤ`.
(Exact recovery holds under `∀ i j, 0 ≤ U.1 i j`.) -/
@[expose] def natMatOfGL {n : ℕ} (U : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℕ := U.1.map Int.toNat

theorem natMatOfGL_def {n : ℕ} (U : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    natMatOfGL U = U.1.map Int.toNat := rfl

@[simp, grind =] theorem natMatOfGL_apply {n : ℕ} (U : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (i j : Fin n) : natMatOfGL U i j = (U.1 i j).toNat := rfl

/-- Casting `natMatOfGL U` to `ℤ` recovers `U.1` whenever `∀ i j, 0 ≤ U.1 i j`. -/
@[simp] theorem map_natCast_natMatOfGL {n : ℕ} (U : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (hU : ∀ i j : Fin n, 0 ≤ U.1 i j) : (natMatOfGL U).map (Nat.cast : ℕ → ℤ) = U.1 := by
  ext i j; exact Int.toNat_of_nonneg (hU i j)

/-- Every row of a nonnegative unimodular matrix `U ∈ GL (Fin n) ℤ` contains an entry `≥ 1`. -/
theorem exists_pos_entry_natMatOfGL {n : ℕ} (U : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (hU : ∀ i j : Fin n, 0 ≤ U.1 i j) (i : Fin n) : ∃ j : Fin n, 1 ≤ natMatOfGL U i j := by
  by_contra h; push Not at h
  have hzero : ∀ j : Fin n, U.1 i j = 0 := fun j ↦ by
    have hj0 : (U.1 i j).toNat = 0 := Nat.lt_one_iff.mp (h j); have hnn := hU i j; omega
  have hid := congrFun (congrFun U.val_inv i) i; simp [Matrix.mul_apply, hzero] at hid

namespace BratteliDiagram
private noncomputable def congrConstIso {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℤ}
    (h₁ : ∀ i j, 0 ≤ M₁ i j) (h₂ : ∀ i j, 0 ≤ M₂ i j) (h : M₁ = M₂) :
    WithCone (simplicialLimitCone (fun _ ↦ n) (fun _ ↦ M₁) (fun _ ↦ h₁)) ≃+o
      WithCone (simplicialLimitCone (fun _ ↦ n) (fun _ ↦ M₂) (fun _ ↦ h₂)) := by
  subst h; exact OrderAddMonoidIso.refl _

private lemma congrConstIso_stage {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℤ}
    (h₁ : ∀ i j, 0 ≤ M₁ i j) (h₂ : ∀ i j, 0 ≤ M₂ i j) (h : M₁ = M₂) (k : ℕ) (x : Fin n → ℤ) :
    congrConstIso h₁ h₂ h (simplicialOrderHom (fun _ ↦ n) (fun _ ↦ M₁) (fun _ ↦ h₁) k x) =
      simplicialOrderHom (fun _ ↦ n) (fun _ ↦ M₂) (fun _ ↦ h₂) k x := by subst h; rfl

theorem stationary_intMult_natMatOfGL {n : ℕ} (U : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (hU : ∀ i j : Fin n, 0 ≤ U.1 i j) (d : Fin n → ℕ) (k : ℕ) :
    (stationary (natMatOfGL U) d).intMult k = U.1 := map_natCast_natMatOfGL U hU

@[grind =] theorem isUnital_stationary_natMatOfGL_iff {n : ℕ}
    (U : Matrix.GeneralLinearGroup (Fin n) ℤ) (hU : ∀ i j : Fin n, 0 ≤ U.1 i j) (d : Fin n → ℕ) :
    (stationary (natMatOfGL U) d).IsUnital ↔ ∀ j : Fin n, 1 ≤ d j := by
  rw [isUnital_stationary_iff]
  exact ⟨fun ⟨hd, _⟩ ↦ hd, fun hd ↦ ⟨hd, exists_pos_entry_natMatOfGL U hU⟩⟩

section UnimodularAPI
variable {n : ℕ} (U : Matrix.GeneralLinearGroup (Fin n) ℤ) (hU : ∀ i j : Fin n, 0 ≤ U.1 i j)
  (d : Fin n → ℕ)

/-- Canonical ordered group isomorphism identifying `(stationary (natMatOfGL U) d).DimensionGroup`
with `WithCone (unimodularUnionCone (fun _ ↦ U) (fun _ ↦ hU))`. -/
noncomputable def stationaryUnimodularOrderIso :
    (stationary (natMatOfGL U) d).DimensionGroup ≃+o
      WithCone (unimodularUnionCone (fun _ ↦ U) (fun _ ↦ hU)) :=
  (congrConstIso (intMap_nonneg (natMatOfGL U)) hU (map_natCast_natMatOfGL U hU)).trans
    (unimodularSimplicialOrderAddMonoidIso (fun _ ↦ U) (fun _ ↦ hU))

theorem ofCone_stationary_unimodularIso_apply (k : ℕ) (x : Fin n → ℤ) :
    WithCone.ofCone (unimodularUnionCone (fun _ ↦ U) (fun _ ↦ hU))
      (stationaryUnimodularOrderIso U hU d
        ((stationary (natMatOfGL U) d).stageOrderHom k x)) = ((U ^ k)⁻¹).intPiAddEquiv x := by
  change WithCone.ofCone _ (((congrConstIso (intMap_nonneg (natMatOfGL U)) hU
      (map_natCast_natMatOfGL U hU)).trans
    (unimodularSimplicialOrderAddMonoidIso (fun _ ↦ U) (fun _ ↦ hU)))
    (simplicialOrderHom (fun _ ↦ n) _ (fun _ ↦ intMap_nonneg (natMatOfGL U)) k x)) = _
  rw [OrderAddMonoidIso.trans_apply, congrConstIso_stage,
    ofCone_unimodularSimplicialOrderAddMonoidIso_apply, unimodularCumul_const]

@[simp] theorem stationary_unimodularIso_orderUnit :
    stationaryUnimodularOrderIso U hU d
        (stationary (natMatOfGL U) d).orderUnit =
      WithCone.toCone (unimodularUnionCone (fun _ ↦ U) (fun _ ↦ hU)) (fun j ↦ (d j : ℤ)) :=
  (WithCone.ofCone _).injective <|
    (ofCone_stationary_unimodularIso_apply U hU d 0 (fun j ↦ (d j : ℤ))).trans <| by
      rw [pow_zero, inv_one, WithCone.ofCone_toCone]; simp

@[simp] theorem stationary_unimodularIso_symm_toCone (x : Fin n → ℤ) :
    (stationaryUnimodularOrderIso U hU d).symm
        (WithCone.toCone (unimodularUnionCone (fun _ ↦ U) (fun _ ↦ hU)) x) =
      (stationary (natMatOfGL U) d).stageOrderHom 0 x :=
  (stationaryUnimodularOrderIso U hU d).injective <|
    (WithCone.ofCone _).injective <|
      (congrArg (WithCone.ofCone _)
        (OrderAddMonoidIso.apply_symm_apply
          (stationaryUnimodularOrderIso U hU d)
          (WithCone.toCone _ x))).trans <|
        (WithCone.ofCone_toCone _ x).trans
          ((ofCone_stationary_unimodularIso_apply U hU d 0 x).trans (by simp)).symm

/-- Under `stationaryUnimodularOrderIso`, the shift acts as `U⁻¹`. -/
theorem ofCone_stationary_unimodularIso_shift (k : ℕ) (x : Fin n → ℤ) :
    WithCone.ofCone (unimodularUnionCone (fun _ ↦ U) (fun _ ↦ hU))
      (stationaryUnimodularOrderIso U hU d
        (stationaryShiftOrderIso (natMatOfGL U) d
          ((stationary (natMatOfGL U) d).stageOrderHom k x))) =
      (U⁻¹).intPiAddEquiv (WithCone.ofCone (unimodularUnionCone (fun _ ↦ U) (fun _ ↦ hU))
        (stationaryUnimodularOrderIso U hU d
          ((stationary (natMatOfGL U) d).stageOrderHom k x))) := by
  have h1 := congrArg (fun g ↦ WithCone.ofCone _
    (stationaryUnimodularOrderIso U hU d g))
    (stationaryShiftOrderIso_stageOrderHom (natMatOfGL U) d k x)
  refine (h1.trans (ofCone_stationary_unimodularIso_apply U hU d (k + 1) x)).trans
    (Eq.trans ?_ (congrArg (U⁻¹).intPiAddEquiv
      (ofCone_stationary_unimodularIso_apply U hU d k x)).symm)
  change ((U ^ (k + 1))⁻¹).1.mulVec x = (U⁻¹).1.mulVec (((U ^ k)⁻¹).1.mulVec x)
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, pow_succ, mul_inv_rev]
end UnimodularAPI

/-- Nonemptiness of normalized states on `stationary (natMatOfGL U) d` for `0 < n` and `d ≥ 1`. -/
theorem nonempty_dimensionState_stationary_natMatOfGL {n : ℕ} (hn : 0 < n)
    (U : Matrix.GeneralLinearGroup (Fin n) ℤ) (hU : ∀ i j : Fin n, 0 ≤ U.1 i j)
    {d : Fin n → ℕ} (hd : ∀ j : Fin n, 1 ≤ d j) :
    Nonempty (DimensionState (stationary (natMatOfGL U) d).orderUnit) := by
  obtain ⟨s⟩ := nonempty_dimensionState_unimodular hn (A := fun _ ↦ U) (fun _ ↦ hU)
    fun j ↦ Int.ofNat_le.mpr (hd j)
  exact ⟨(DimensionState.congr
    (stationaryUnimodularOrderIso U hU d)
    (stationary_unimodularIso_orderUnit U hU d)) s⟩

/-- Canonical identity order isomorphism between `(stationary A d₁).DimensionGroup` and
`(stationary A d₂).DimensionGroup` (independent of initial dimension vector). -/
@[expose] noncomputable def stationaryDimensionGroupInitDimIso {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℕ) (d₁ d₂ : Fin n → ℕ) :
    (stationary A d₁).DimensionGroup ≃+o (stationary A d₂).DimensionGroup :=
  OrderAddMonoidIso.refl _

theorem stationaryDimensionGroupInitDimIso_stageOrderHom {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℕ) (d₁ d₂ : Fin n → ℕ) (k : ℕ) (x : Fin n → ℤ) :
    stationaryDimensionGroupInitDimIso A d₁ d₂ ((stationary A d₁).stageOrderHom k x) =
      (stationary A d₂).stageOrderHom k x := rfl

private def permLin {n : ℕ} (τ : Equiv.Perm (Fin n)) : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ) where
  toFun v := v ∘ τ; map_add' _ _ := rfl; map_smul' _ _ := rfl

private lemma permLin_apply {n : ℕ} (τ : Equiv.Perm (Fin n)) (v : Fin n → ℤ) :
    permLin τ v = v ∘ τ := rfl

private lemma submatrix_mulVec_comp {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (σ : Equiv.Perm (Fin n)) (v : Fin n → ℤ) :
    (M.submatrix σ σ).mulVec (v ∘ σ) = M.mulVec v ∘ σ := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
  exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl

private lemma submatrix_pow {R : Type*} [Semiring R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (σ : Equiv.Perm (Fin n)) (m : ℕ) : (A.submatrix σ σ) ^ m = (A ^ m).submatrix σ σ := by
  induction m with
  | zero =>
    ext i j; simp only [pow_zero, Matrix.submatrix_apply]
    by_cases h : i = j <;> [subst h; simp [h, σ.injective.ne h]]; simp
  | succ m ih =>
    rw [pow_succ, pow_succ, ih]; ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl

private noncomputable def submatrixConstIso {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (σ : Equiv.Perm (Fin n)) :
    WithCone (simplicialLimitCone (fun _ ↦ n) (fun _ ↦ A.map (Nat.cast : ℕ → ℤ))
      (fun _ ↦ intMap_nonneg A)) ≃+o
    WithCone (simplicialLimitCone (fun _ ↦ n) (fun _ ↦ (A.submatrix σ σ).map (Nat.cast : ℕ → ℤ))
      (fun _ ↦ intMap_nonneg (A.submatrix σ σ))) :=
  liftConstOrderIso (intMap_nonneg A) (intMap_nonneg (A.submatrix σ σ))
    (fun k ↦ (simplicialOf (fun _ ↦ n) (fun _ ↦ (A.submatrix σ σ).map (Nat.cast : ℕ → ℤ)) k).comp
      (permLin σ))
    (fun i j hij v ↦ by
      simp only [LinearMap.comp_apply, permLin_apply]
      have hmap : ((A.map (Nat.cast : ℕ → ℤ)) ^ (j - i)).mulVec v ∘ σ =
          simplicialTransMap (fun _ ↦ n) (fun _ ↦ (A.submatrix σ σ).map (Nat.cast : ℕ → ℤ))
            i j hij (v ∘ σ) := by
        rw [simplicialTransMap_const]; exact (submatrix_mulVec_comp _ σ v).symm.trans
          (congrArg (fun M ↦ M.mulVec (v ∘ σ)) (submatrix_pow _ σ (j - i)).symm)
      rw [simplicialTransMap_const, hmap]
      exact simplicialOf_transMap (fun _ ↦ n) _ hij (v ∘ σ))
    (fun k ↦ (simplicialOf (fun _ ↦ n) (fun _ ↦ A.map (Nat.cast : ℕ → ℤ)) k).comp (permLin σ.symm))
    (fun i j hij w ↦ by
      simp only [LinearMap.comp_apply, permLin_apply]
      have hmap : (((A.submatrix σ σ).map (Nat.cast : ℕ → ℤ)) ^ (j - i)).mulVec w ∘ σ.symm =
          simplicialTransMap (fun _ ↦ n) (fun _ ↦ A.map (Nat.cast : ℕ → ℤ))
            i j hij (w ∘ σ.symm) := by
        rw [simplicialTransMap_const]
        have hsub : (A.submatrix σ σ).map (Nat.cast : ℕ → ℤ) =
            (A.map (Nat.cast : ℕ → ℤ)).submatrix σ σ := rfl
        rw [hsub, submatrix_pow]
        have h1 := submatrix_mulVec_comp ((A.map (Nat.cast : ℕ → ℤ)) ^ (j - i)) σ (w ∘ σ.symm)
        rw [show (w ∘ σ.symm) ∘ σ = w by ext i; simp] at h1
        ext i; simpa using congrFun h1 (σ.symm i)
      rw [simplicialTransMap_const, hmap]
      exact simplicialOf_transMap (fun _ ↦ n) _ hij (w ∘ σ.symm))
    (fun k v ↦ by
      simp only [LinearMap.comp_apply, permLin_apply]
      rw [simplicialOf_def, DirectLimit.Module.lift_of]
      simp only [LinearMap.comp_apply, permLin_apply]
      exact congrArg (simplicialOf (fun _ ↦ n) _ k) (by ext i; simp))
    (fun k w ↦ by
      simp only [LinearMap.comp_apply, permLin_apply]
      rw [simplicialOf_def, DirectLimit.Module.lift_of]
      simp only [LinearMap.comp_apply, permLin_apply]
      exact congrArg (simplicialOf (fun _ ↦ n) _ k) (by ext i; simp))
    (fun k v hv ↦ mem_simplicialLimitCone_iff.mpr ⟨k, v ∘ σ, fun i ↦ hv (σ i), rfl⟩)
    (fun k w hw ↦ mem_simplicialLimitCone_iff.mpr ⟨k, w ∘ σ.symm, fun i ↦ hw (σ.symm i), rfl⟩)

private lemma submatrixConstIso_stage {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (σ : Equiv.Perm (Fin n)) (k : ℕ) (v : Fin n → ℤ) :
    WithCone.ofCone _ (submatrixConstIso A σ (simplicialOrderHom (fun _ ↦ n)
      (fun _ ↦ A.map (Nat.cast : ℕ → ℤ)) (fun _ ↦ intMap_nonneg A) k v)) =
      simplicialOf (fun _ ↦ n) (fun _ ↦ (A.submatrix σ σ).map (Nat.cast : ℕ → ℤ)) k (v ∘ σ) := by
  rw [submatrixConstIso, liftConstOrderIso_stage]; rfl

private lemma submatrixConstIso_symm_stage {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (σ : Equiv.Perm (Fin n)) (k : ℕ) (w : Fin n → ℤ) :
    WithCone.ofCone _ ((submatrixConstIso A σ).symm (simplicialOrderHom (fun _ ↦ n)
      (fun _ ↦ (A.submatrix σ σ).map (Nat.cast : ℕ → ℤ))
      (fun _ ↦ intMap_nonneg (A.submatrix σ σ)) k w)) =
      simplicialOf (fun _ ↦ n) (fun _ ↦ A.map (Nat.cast : ℕ → ℤ)) k (w ∘ σ.symm) := by
  rw [submatrixConstIso, liftConstOrderIso_symm_stage]; rfl

section SubmatrixAPI
variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (d : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
theorem isUnital_stationary_submatrix_iff :
    (stationary (A.submatrix σ σ) (d ∘ σ)).IsUnital ↔ (stationary A d).IsUnital := by
  simp only [isUnital_stationary_iff, Function.comp_apply, Matrix.submatrix_apply]
  refine ⟨fun ⟨hd, hA⟩ ↦ ⟨fun j ↦ by simpa using hd (σ.symm j), fun i ↦ ?_⟩,
    fun ⟨hd, hA⟩ ↦ ⟨fun j ↦ hd (σ j), fun i ↦ ?_⟩⟩
  · obtain ⟨j, hj⟩ := hA (σ.symm i); exact ⟨σ j, by simpa using hj⟩
  · obtain ⟨j, hj⟩ := hA (σ i); exact ⟨σ.symm j, by simpa using hj⟩

theorem isPrimitive_stationary_submatrix_iff :
    (stationary (A.submatrix σ σ) (d ∘ σ)).IsPrimitive ↔ (stationary A d).IsPrimitive := by
  simp only [isPrimitive_stationary_iff, submatrix_pow, Matrix.submatrix_apply]
  exact exists_congr fun m ↦ and_congr_right fun _ ↦
    ⟨fun h i j ↦ by simpa using h (σ.symm i) (σ.symm j), fun h i j ↦ h (σ i) (σ j)⟩

/-- Order isomorphism between the dimension groups of `stationary A d` and its permutation
conjugate `stationary (A.submatrix σ σ) (d ∘ σ)`, acting at every stage by `v ↦ v ∘ σ`. -/
noncomputable def stationarySubmatrixOrderIso :
    (stationary A d).DimensionGroup ≃+o
      (stationary (A.submatrix σ σ) (d ∘ σ)).DimensionGroup :=
  submatrixConstIso A σ

theorem stationarySubmatrixOrderIso_stageOrderHom (k : ℕ) (v : Fin n → ℤ) :
    stationarySubmatrixOrderIso A d σ ((stationary A d).stageOrderHom k v) =
      (stationary (A.submatrix σ σ) (d ∘ σ)).stageOrderHom k (v ∘ σ) := by
  exact (WithCone.ofCone _).injective (submatrixConstIso_stage A σ k v)

theorem stationarySubmatrixOrderIso_symm_stageOrderHom (k : ℕ) (w : Fin n → ℤ) :
    (stationarySubmatrixOrderIso A d σ).symm
        ((stationary (A.submatrix σ σ) (d ∘ σ)).stageOrderHom k w) =
      (stationary A d).stageOrderHom k (w ∘ σ.symm) := by
  exact (WithCone.ofCone _).injective (submatrixConstIso_symm_stage A σ k w)

@[simp] theorem stationarySubmatrixOrderIso_orderUnit :
    stationarySubmatrixOrderIso A d σ (stationary A d).orderUnit =
      (stationary (A.submatrix σ σ) (d ∘ σ)).orderUnit :=
  stationarySubmatrixOrderIso_stageOrderHom A d σ 0 (fun j ↦ (d j : ℤ))
end SubmatrixAPI
end BratteliDiagram
end Order

namespace CStarAlgebra
open Order.BratteliDiagram

/-- Every unital stationary diagram of rank `0 < n` yields a nontrivial AF $C^*$-algebra. -/
theorem nontrivial_bratteliAFAlgebra_stationary {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℕ} {d : Fin n → ℕ} (hU : (stationary A d).IsUnital) :
    Nontrivial (BratteliAFAlgebra (stationary A d)) :=
  nontrivial_bratteliAFAlgebra_of_isUnital hU fun _ ↦ hn

/-- **Initial-vector invariance under stable isomorphism**: for any `A` and any two unital initial
vectors `d₁, d₂`, `BratteliAFAlgebra (stationary A d₁)` and `BratteliAFAlgebra (stationary A d₂)`
are stably $*$-isomorphic. -/
theorem nonempty_stabilizedEquiv_stationary_of_initDim {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    {d₁ d₂ : Fin n → ℕ} (h₁ : (stationary A d₁).IsUnital) (h₂ : (stationary A d₂).IsUnital) :
    Nonempty (CompactStabilization (BratteliAFAlgebra (stationary A d₁))
      ≃⋆ₐ[ℂ] CompactStabilization (BratteliAFAlgebra (stationary A d₂))) :=
  (nonempty_stabilizedEquiv_bratteliAF_iff h₁ h₂).mpr
    ⟨stationaryDimensionGroupInitDimIso A d₁ d₂⟩

/-- Every unital stationary AF $C^*$-algebra admits a stabilized $*$-automorphism lifting the
canonical Bratteli shift automorphism on its dimension group. -/
theorem exists_stabilizedEquiv_stationary_shift {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    {d : Fin n → ℕ} (hU : (stationary A d).IsUnital) :
    ∃ e : CompactStabilization (BratteliAFAlgebra (stationary A d)) ≃⋆ₐ[ℂ]
        CompactStabilization (BratteliAFAlgebra (stationary A d)),
      dimensionGroupIsoOfStabilizedEquiv hU hU e = stationaryShiftOrderIso A d :=
  exists_stabilizedEquiv_of_dimensionGroupIso hU hU (stationaryShiftOrderIso A d)

/-- **Permutation similarity (lifting form)**: unital $*$-isomorphism lifting
`stationarySubmatrixOrderIso A d σ` on $K_0$. -/
theorem exists_starAlgEquiv_stationary_submatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    {d : Fin n → ℕ} (hU : (stationary A d).IsUnital) (σ : Equiv.Perm (Fin n)) :
    ∃ e : BratteliAFAlgebra (stationary A d) ≃⋆ₐ[ℂ]
        BratteliAFAlgebra (stationary (A.submatrix σ σ) (d ∘ σ)),
      dimensionGroupIsoOfStarAlgEquiv hU
          ((isUnital_stationary_submatrix_iff A d σ).mpr hU) e =
        stationarySubmatrixOrderIso A d σ :=
  exists_starAlgEquiv_of_dimensionGroupIso hU ((isUnital_stationary_submatrix_iff A d σ).mpr hU)
    (stationarySubmatrixOrderIso A d σ) (stationarySubmatrixOrderIso_orderUnit A d σ)

/-- **Permutation similarity**: simultaneously permuting rows and columns of `A` (and `d`) yields a
unitally $*$-isomorphic stationary AF $C^*$-algebra. -/
theorem nonempty_starAlgEquiv_stationary_submatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    {d : Fin n → ℕ} (hU : (stationary A d).IsUnital) (σ : Equiv.Perm (Fin n)) :
    Nonempty (BratteliAFAlgebra (stationary A d) ≃⋆ₐ[ℂ]
      BratteliAFAlgebra (stationary (A.submatrix σ σ) (d ∘ σ))) :=
  let ⟨e, _⟩ := exists_starAlgEquiv_stationary_submatrix hU σ; ⟨e⟩

end CStarAlgebra

/-! ### Section 3: Unimodular Eigenvalues Are Algebraic Units -/

namespace Matrix

section EigenvalueUnits
variable {m : Type*} [Fintype m] [DecidableEq m] {R S : Type*} [CommRing R] [CommRing S]
/-- The constant coefficient of `A.charpoly` is a unit if and only if `A.det` is a unit. -/
theorem isUnit_charpoly_coeff_zero_iff {A : Matrix m m R} :
    IsUnit (A.charpoly.coeff 0) ↔ IsUnit A.det := by
  rw [det_eq_sign_charpoly_coeff, IsUnit.mul_iff]
  exact ⟨fun h ↦ ⟨(isUnit_one.neg).pow _, h⟩, fun ⟨_, h⟩ ↦ h⟩

theorem isUnit_charpoly_coeff_zero_of_isUnit_det {A : Matrix m m R} (h : IsUnit A.det) :
    IsUnit (A.charpoly.coeff 0) := isUnit_charpoly_coeff_zero_iff.mpr h

/-- Any root `μ` (in an `R`-algebra `S`) of a polynomial `p : R[X]` whose constant term is a unit
is itself a unit in `S`. -/
theorem isUnit_of_aeval_eq_zero_of_isUnit_coeff_zero [Algebra R S] {p : R[X]}
    (hp : IsUnit (p.coeff 0)) {μ : S} (hμ : Polynomial.aeval μ p = 0) : IsUnit μ := by
  have hdecomp := congrArg (Polynomial.aeval μ) (Polynomial.divX_mul_X_add p)
  rw [hμ, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at hdecomp
  have hmul : μ * (-Polynomial.aeval μ p.divX) = algebraMap R S (p.coeff 0) := by
    calc μ * (-Polynomial.aeval μ p.divX) = -(Polynomial.aeval μ p.divX * μ) := by ring
      _ = algebraMap R S (p.coeff 0) := (eq_neg_of_add_eq_zero_right hdecomp).symm
  exact (IsUnit.mul_iff.mp (hmul.symm ▸ hp.map (algebraMap R S))).1

/-- **Unimodular eigenvalues are algebraic units**: if `IsUnit A.det` and `μ : S` in any
commutative `R`-algebra `S` (every commutative ring `S` when `R = ℤ`) satisfies
`Polynomial.aeval μ A.charpoly = 0`, then `IsUnit μ`. -/
theorem isUnit_of_aeval_charpoly_eq_zero [Algebra R S] {A : Matrix m m R} (hA : IsUnit A.det)
    {μ : S} (hμ : Polynomial.aeval μ A.charpoly = 0) : IsUnit μ :=
  isUnit_of_aeval_eq_zero_of_isUnit_coeff_zero (isUnit_charpoly_coeff_zero_of_isUnit_det hA) hμ

/-- Specialization of `isUnit_of_aeval_charpoly_eq_zero` to `U : Matrix.GeneralLinearGroup m R`. -/
theorem isUnit_of_aeval_charpoly_gl_eq_zero [Algebra R S] (U : Matrix.GeneralLinearGroup m R)
    {μ : S} (hμ : Polynomial.aeval μ U.1.charpoly = 0) : IsUnit μ :=
  isUnit_of_aeval_charpoly_eq_zero ((isUnit_iff_isUnit_det U.1).mp U.isUnit) hμ
end EigenvalueUnits

/-- Hypothesis-sharpness witness: `diag(2, 1) ∈ M₂(ℤ)` has `det = 2 ≠ ±1` and non-unit root `2`. -/
theorem not_isUnit_eigenvalue_of_det_two :
    let M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 else 0
    M.det = 2 ∧ ¬ IsUnit M.det ∧ Polynomial.aeval (2 : ℤ) M.charpoly = 0 ∧ ¬ IsUnit (2 : ℤ) := by
  let M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 else 0
  have hdet : M.det = 2 := by simp [M, Matrix.det_fin_two]
  have htr : M.trace = 3 := by simp [M, Matrix.trace, Fin.sum_univ_two]
  have hcp : M.charpoly = Polynomial.X ^ 2 - 3 * Polynomial.X + 2 := by
    rw [Matrix.charpoly_fin_two, htr, hdet]; simp
  refine ⟨hdet, by rw [hdet, Int.isUnit_iff]; omega, by rw [hcp]; norm_num,
    by rw [Int.isUnit_iff]; omega⟩

/-! ### Section 4: Companion Matrices (`Matrix.AreCompanion`) and $D = 15$ Witnesses -/

/-- Two integer matrices `A, B : Matrix (Fin n) (Fin n) ℤ` are **companion matrices** if they share
the same characteristic polynomial yet are **not** conjugate over `GL (Fin n) ℤ`. -/
@[expose] def AreCompanion {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  A.charpoly = B.charpoly ∧ ¬ ∃ U : Matrix.GeneralLinearGroup (Fin n) ℤ, U.1 * A * (U⁻¹).1 = B

section CompanionAPI
variable {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ}
theorem areCompanion_def (A B : Matrix (Fin n) (Fin n) ℤ) :
    AreCompanion A B = (A.charpoly = B.charpoly ∧
      ¬ ∃ U : Matrix.GeneralLinearGroup (Fin n) ℤ, U.1 * A * (U⁻¹).1 = B) := rfl

@[grind =] theorem areCompanion_iff :
    AreCompanion A B ↔ A.charpoly = B.charpoly ∧
      ¬ ∃ U : Matrix.GeneralLinearGroup (Fin n) ℤ, U.1 * A * (U⁻¹).1 = B := Iff.rfl

private lemma charpoly_gl_conj (U : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (A : Matrix (Fin n) (Fin n) ℤ) : (U.1 * A * (U⁻¹).1).charpoly = A.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-- Conjugacy equation rewrite `U * A * U⁻¹ = B ↔ U * A = B * U`. -/
theorem gl_conj_eq_iff_mul_eq_mul (U : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (A B : Matrix (Fin n) (Fin n) ℤ) : U.1 * A * (U⁻¹).1 = B ↔ U.1 * A = B * U.1 :=
  ⟨fun h ↦ by rw [← h, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one],
   fun h ↦ by rw [h, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]⟩

theorem areCompanion_symm (h : AreCompanion A B) : AreCompanion B A := by
  refine ⟨h.1.symm, fun ⟨U, hU⟩ ↦ h.2 ⟨U⁻¹, ?_⟩⟩
  rw [inv_inv, ← hU]; simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

theorem areCompanion_comm : AreCompanion A B ↔ AreCompanion B A :=
  ⟨areCompanion_symm, areCompanion_symm⟩

theorem not_areCompanion_self (A : Matrix (Fin n) (Fin n) ℤ) : ¬ AreCompanion A A :=
  fun h ↦ h.2 ⟨1, by simp⟩

theorem not_areCompanion_of_gl_conj (U : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (h : U.1 * A * (U⁻¹).1 = B) : ¬ AreCompanion A B := fun hC ↦ hC.2 ⟨U, h⟩

theorem det_eq_of_areCompanion (h : AreCompanion A B) : A.det = B.det := by
  rw [det_eq_sign_charpoly_coeff, det_eq_sign_charpoly_coeff, h.1]

theorem trace_eq_of_areCompanion (h : AreCompanion A B) : A.trace = B.trace := by
  rw [trace_eq_neg_charpoly_nextCoeff, trace_eq_neg_charpoly_nextCoeff, h.1]

theorem isUnit_det_iff_of_areCompanion (h : AreCompanion A B) : IsUnit A.det ↔ IsUnit B.det := by
  rw [det_eq_of_areCompanion h]

/-- `Matrix.AreCompanion` is invariant under independent `GL (Fin n) ℤ` conjugation. -/
theorem areCompanion_congr_gl (U V : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    AreCompanion (U.1 * A * (U⁻¹).1) (V.1 * B * (V⁻¹).1) ↔ AreCompanion A B := by
  rw [areCompanion_iff, areCompanion_iff, charpoly_gl_conj U A, charpoly_gl_conj V B]
  refine and_congr_right fun _ ↦ not_congr ⟨fun ⟨W, hW⟩ ↦ ⟨V⁻¹ * W * U, ?_⟩,
    fun ⟨W, hW⟩ ↦ ⟨V * W * U⁻¹, ?_⟩⟩
  · rw [gl_conj_eq_iff_mul_eq_mul] at hW ⊢
    have h1 : W.1 * (U.1 * A) = V.1 * B * (V⁻¹).1 * W.1 * U.1 := by
      simpa only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one] using congrArg (· * U.1) hW
    simp only [Units.val_mul, Matrix.mul_assoc]; rw [h1]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V⁻¹).1 V.1, Units.inv_mul, Matrix.one_mul]
  · rw [gl_conj_eq_iff_mul_eq_mul] at hW ⊢; simp only [Units.val_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U⁻¹).1 U.1, Units.inv_mul, Matrix.one_mul, ← Matrix.mul_assoc W.1 A,
      hW, Matrix.mul_assoc B, ← Matrix.mul_assoc (V⁻¹).1 V.1, Units.inv_mul, Matrix.one_mul]
end CompanionAPI

/-- The permutation matrix in `GL (Fin n) ℤ` associated to `σ : Equiv.Perm (Fin n)`. -/
@[expose] def permGL {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix.GeneralLinearGroup (Fin n) ℤ where
  val := Matrix.of fun i j ↦ if σ i = j then 1 else 0
  inv := Matrix.of fun i j ↦ if σ.symm i = j then 1 else 0
  val_inv := by
    ext i k; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Equiv.symm_apply_apply]
  inv_val := by
    ext i k; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Equiv.apply_symm_apply]

@[simp, grind =] theorem permGL_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (permGL σ).1 i j = if σ i = j then 1 else 0 := rfl

@[simp, grind =] theorem permGL_inv_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    ((permGL σ)⁻¹).1 i j = if σ.symm i = j then 1 else 0 := rfl

theorem permGL_conj_eq_submatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (σ : Equiv.Perm (Fin n)) : (permGL σ).1 * A * ((permGL σ)⁻¹).1 = A.submatrix σ σ := by
  ext i k; rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, permGL_apply, permGL_inv_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.submatrix_apply]
  rw [Finset.sum_eq_single (σ k)]
  · simp
  · intro j _ hjk
    have : σ.symm j ≠ k := fun h ↦ hjk (by rw [← h, Equiv.apply_symm_apply]); simp [this]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem not_areCompanion_submatrix_perm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (σ : Equiv.Perm (Fin n)) : ¬ AreCompanion A (A.submatrix σ σ) :=
  not_areCompanion_of_gl_conj (permGL σ) (permGL_conj_eq_submatrix A σ)

/-- No companion pairs exist for `n ≤ 1`: `n = 2` is the minimal dimension. -/
theorem not_areCompanion_of_le_one :
    ∀ {n : ℕ}, n ≤ 1 → ∀ (A B : Matrix (Fin n) (Fin n) ℤ), ¬ AreCompanion A B
  | 0, _, A, B, hC => not_areCompanion_self A ((by ext i; exact Fin.elim0 i : A = B) ▸ hC)
  | 1, _, A, B, hC => by
    have htr := trace_eq_of_areCompanion hC
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one] at htr
    exact not_areCompanion_self A ((by ext i j; fin_cases i; fin_cases j; exact htr : A = B) ▸ hC)
  | _ + 2, hn, _, _, _ => by omega

/-! #### Concrete $D = 15$ Companion Matrices -/

/-- First concrete $D = 15$ unimodular companion matrix (`4, 15; 1, 4`, eigenvalues `4 ± √15`). -/
@[expose] def companionMatrix15A : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 4 | 0, 1 => 15 | 1, 0 => 1 | 1, 1 => 4

/-- Second concrete $D = 15$ unimodular companion matrix (`4, 3; 5, 4`, eigenvalues `4 ± √15`). -/
@[expose] def companionMatrix15B : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 4 | 0, 1 => 3 | 1, 0 => 5 | 1, 1 => 4

theorem companionMatrix15A_def :
    companionMatrix15A =
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 4 | 0, 1 => 15 | 1, 0 => 1 | 1, 1 => 4 := rfl

theorem companionMatrix15B_def :
    companionMatrix15B =
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 4 | 0, 1 => 3 | 1, 0 => 5 | 1, 1 => 4 := rfl

@[simp] theorem det_companionMatrix15A : companionMatrix15A.det = 1 := by
  norm_num [companionMatrix15A, Matrix.det_fin_two]

@[simp] theorem det_companionMatrix15B : companionMatrix15B.det = 1 := by
  norm_num [companionMatrix15B, Matrix.det_fin_two]

@[simp] theorem trace_companionMatrix15A : companionMatrix15A.trace = 8 := by
  norm_num [companionMatrix15A, Matrix.trace, Fin.sum_univ_two]

@[simp] theorem trace_companionMatrix15B : companionMatrix15B.trace = 8 := by
  norm_num [companionMatrix15B, Matrix.trace, Fin.sum_univ_two]

@[simp] theorem charpoly_companionMatrix15A :
    companionMatrix15A.charpoly = Polynomial.X ^ 2 - 8 * Polynomial.X + 1 := by
  rw [Matrix.charpoly_fin_two, trace_companionMatrix15A, det_companionMatrix15A]; simp

@[simp] theorem charpoly_companionMatrix15B :
    companionMatrix15B.charpoly = Polynomial.X ^ 2 - 8 * Polynomial.X + 1 := by
  rw [Matrix.charpoly_fin_two, trace_companionMatrix15B, det_companionMatrix15B]; simp

private lemma aeval_charpoly_15_sign (s : ℝ) (hs : s ^ 2 = 15) :
    Polynomial.aeval (4 + s) companionMatrix15A.charpoly = 0 := by
  rw [charpoly_companionMatrix15A]
  simp only [map_add, map_sub, map_pow, map_mul, map_one, map_ofNat, Polynomial.aeval_X]
  linarith [show (4 + s) ^ 2 = 16 + 8 * s + s ^ 2 by ring]

/-- `4 + √15` and `4 - √15` are roots of `companionMatrix15A.charpoly` in `ℝ`. -/
theorem aeval_charpoly_companionMatrix15A_add_sqrt :
    Polynomial.aeval (4 + Real.sqrt 15) companionMatrix15A.charpoly = 0 :=
  aeval_charpoly_15_sign (Real.sqrt 15) (Real.sq_sqrt (by norm_num))

theorem aeval_charpoly_companionMatrix15A_sub_sqrt :
    Polynomial.aeval (4 - Real.sqrt 15) companionMatrix15A.charpoly = 0 := by
  rw [sub_eq_add_neg]
  exact aeval_charpoly_15_sign (-Real.sqrt 15) (by rw [neg_sq]; exact Real.sq_sqrt (by norm_num))

/-- `companionMatrix15A` bundled as an element of `GL (Fin 2) ℤ`. -/
@[expose] def companionGL15A : Matrix.GeneralLinearGroup (Fin 2) ℤ where
  val := companionMatrix15A
  inv := Matrix.of fun i j ↦ match i, j with | 0, 0 => 4 | 0, 1 => -15 | 1, 0 => -1 | 1, 1 => 4
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [companionMatrix15A, Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [companionMatrix15A, Matrix.mul_apply, Fin.sum_univ_two]

/-- `companionMatrix15B` bundled as an element of `GL (Fin 2) ℤ`. -/
@[expose] def companionGL15B : Matrix.GeneralLinearGroup (Fin 2) ℤ where
  val := companionMatrix15B
  inv := Matrix.of fun i j ↦ match i, j with | 0, 0 => 4 | 0, 1 => -3 | 1, 0 => -5 | 1, 1 => 4
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [companionMatrix15B, Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [companionMatrix15B, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem companionGL15A_val : companionGL15A.1 = companionMatrix15A := rfl

@[simp] theorem companionGL15B_val : companionGL15B.1 = companionMatrix15B := rfl

theorem companionMatrix15A_pos (i j : Fin 2) : 1 ≤ companionMatrix15A i j := by
  fin_cases i <;> fin_cases j <;> norm_num [companionMatrix15A]

theorem companionMatrix15B_pos (i j : Fin 2) : 1 ≤ companionMatrix15B i j := by
  fin_cases i <;> fin_cases j <;> norm_num [companionMatrix15B]

theorem companionGL15A_nonneg (i j : Fin 2) : 0 ≤ companionGL15A.1 i j :=
  zero_le_one.trans (companionMatrix15A_pos i j)

theorem companionGL15B_nonneg (i j : Fin 2) : 0 ≤ companionGL15B.1 i j :=
  zero_le_one.trans (companionMatrix15B_pos i j)

theorem natMatOfGL_companionGL15A_pos (i j : Fin 2) : 1 ≤ Order.natMatOfGL companionGL15A i j := by
  have h := companionMatrix15A_pos i j; rw [Order.natMatOfGL_apply, companionGL15A_val]; omega

theorem natMatOfGL_companionGL15B_pos (i j : Fin 2) : 1 ≤ Order.natMatOfGL companionGL15B i j := by
  have h := companionMatrix15B_pos i j; rw [Order.natMatOfGL_apply, companionGL15B_val]; omega

theorem isPrimitive_stationary_companion15A (d : Fin 2 → ℕ) :
    (Order.BratteliDiagram.stationary (Order.natMatOfGL companionGL15A) d).IsPrimitive :=
  Order.BratteliDiagram.isPrimitive_stationary_of_pos natMatOfGL_companionGL15A_pos d

theorem isPrimitive_stationary_companion15B (d : Fin 2 → ℕ) :
    (Order.BratteliDiagram.stationary (Order.natMatOfGL companionGL15B) d).IsPrimitive :=
  Order.BratteliDiagram.isPrimitive_stationary_of_pos natMatOfGL_companionGL15B_pos d

theorem isUnital_stationary_companion15A {d : Fin 2 → ℕ} (hd : ∀ j : Fin 2, 1 ≤ d j) :
    (Order.BratteliDiagram.stationary (Order.natMatOfGL companionGL15A) d).IsUnital :=
  Order.BratteliDiagram.isUnital_stationary_of_pos natMatOfGL_companionGL15A_pos hd

theorem isUnital_stationary_companion15B {d : Fin 2 → ℕ} (hd : ∀ j : Fin 2, 1 ≤ d j) :
    (Order.BratteliDiagram.stationary (Order.natMatOfGL companionGL15B) d).IsUnital :=
  Order.BratteliDiagram.isUnital_stationary_of_pos natMatOfGL_companionGL15B_pos hd

/-- **Positive `[Nontrivial]` companion-matrix witness** ($D = 15$): `companionMatrix15A` and
`companionMatrix15B` share characteristic polynomial `X ^ 2 - 8 * X + 1` yet are NOT conjugate in
`GL (Fin 2) ℤ` (`det U = 5 a² - 3 c² ≡ 2 c² ≢ ±1 (mod 5)`). -/
theorem areCompanion_companionMatrix15A_companionMatrix15B :
    AreCompanion companionMatrix15A companionMatrix15B := by
  refine ⟨by rw [charpoly_companionMatrix15A, charpoly_companionMatrix15B], fun ⟨U, hU⟩ ↦ ?_⟩
  rw [gl_conj_eq_iff_mul_eq_mul] at hU
  set a : ℤ := U.1 0 0; set b : ℤ := U.1 0 1; set c : ℤ := U.1 1 0; set d : ℤ := U.1 1 1
  have h00 := congrFun (congrFun hU 0) 0; have h01 := congrFun (congrFun hU 0) 1
  simp only [companionMatrix15A, companionMatrix15B, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply] at h00 h01
  change a * 4 + b * 1 = 4 * a + 3 * c at h00; change a * 15 + b * 4 = 4 * b + 3 * d at h01
  have hb : b = 3 * c := by linarith
  have hd : d = 5 * a := by linarith
  have hdet_eq : U.1.det = 5 * a ^ 2 - 3 * c ^ 2 := by
    rw [Matrix.det_fin_two]; change a * d - b * c = 5 * a ^ 2 - 3 * c ^ 2; rw [hb, hd]; ring
  have hpm : 5 * a ^ 2 - 3 * c ^ 2 = 1 ∨ 5 * a ^ 2 - 3 * c ^ 2 = -1 := by
    have := (Matrix.isUnit_iff_isUnit_det U.1).mp U.isUnit; rwa [hdet_eq, Int.isUnit_iff] at this
  set q : ℤ := c / 5; set r : ℤ := c % 5
  have hmod5 : (5 * a ^ 2 - 3 * c ^ 2) % 5 = (-(3 * r ^ 2)) % 5 := by
    rw [show 5 * a ^ 2 - 3 * c ^ 2 = -(3 * r ^ 2) + (a ^ 2 - 15 * q ^ 2 - 6 * q * r) * 5 by
      rw [(Int.mul_ediv_add_emod c 5).symm]; ring, Int.add_mul_emod_self_right]
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
    have := Int.emod_nonneg c (by norm_num : (5 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos c (by norm_num : (0 : ℤ) < 5); omega
  rcases hpm with h | h <;> rw [h] at hmod5 <;>
    rcases hr with hr | hr | hr | hr | hr <;> rw [hr] at hmod5 <;> norm_num at hmod5

/-- Negative witness (reflexivity failure): `companionMatrix15A` is not companion to itself. -/
theorem not_areCompanion_companionMatrix15A_self :
    ¬ AreCompanion companionMatrix15A companionMatrix15A := not_areCompanion_self companionMatrix15A

/-- The `2 × 2` swap matrix (`0, 1; 1, 0`) as an element of `GL (Fin 2) ℤ` (`det = -1`). -/
@[expose] def swapGL2 : Matrix.GeneralLinearGroup (Fin 2) ℤ where
  val := Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0
  inv := Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem det_swapGL2 : swapGL2.1.det = -1 := by norm_num [swapGL2, Matrix.det_fin_two]

/-- Negative witness (distinct conjugate matrices): `companionMatrix15A` and its transpose
(`4, 1; 15, 4`) are conjugate in `GL (Fin 2) ℤ` via `swapGL2` (`det = -1`), hence NOT companion. -/
theorem not_areCompanion_companionMatrix15A_transpose :
    ¬ AreCompanion companionMatrix15A
      (Matrix.of fun i j ↦ match i, j with | 0, 0 => 4 | 0, 1 => 1 | 1, 0 => 15 | 1, 1 => 4) :=
  not_areCompanion_of_gl_conj swapGL2 <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [swapGL2, companionMatrix15A, Matrix.mul_apply, Fin.sum_univ_two]

end Matrix

namespace CStarAlgebra
open Order Order.BratteliDiagram Matrix

/-- Both concrete $D = 15$ companion diagrams yield nontrivial AF $C^*$-algebras. -/
theorem nontrivial_bratteliAFAlgebra_companion15 :
    Nontrivial (BratteliAFAlgebra (stationary (natMatOfGL companionGL15A) ![1, 1])) ∧
      Nontrivial (BratteliAFAlgebra (stationary (natMatOfGL companionGL15B) ![1, 1])) := by
  have hd : ∀ j : Fin 2, 1 ≤ (![1, 1] : Fin 2 → ℕ) j := fun j ↦ by fin_cases j <;> norm_num
  exact ⟨nontrivial_bratteliAFAlgebra_stationary Nat.two_pos (isUnital_stationary_companion15A hd),
    nontrivial_bratteliAFAlgebra_stationary Nat.two_pos (isUnital_stationary_companion15B hd)⟩

/-- Unital $*$-isomorphism between the stationary AF $C^*$-algebras of `companionGL15A`
(`4, 15; 1, 4`) and its transpose permutation conjugate (`4, 1; 15, 4`). -/
theorem nonempty_starAlgEquiv_companion15A_transpose :
    Nonempty (BratteliAFAlgebra (stationary (natMatOfGL companionGL15A) ![1, 1]) ≃⋆ₐ[ℂ]
      BratteliAFAlgebra (stationary
        ((natMatOfGL companionGL15A).submatrix (Equiv.swap 0 1) (Equiv.swap 0 1))
        (![1, 1] ∘ Equiv.swap 0 1))) :=
  nonempty_starAlgEquiv_stationary_submatrix
    (isUnital_stationary_companion15A fun j ↦ by fin_cases j <;> norm_num) (Equiv.swap 0 1)

end CStarAlgebra
