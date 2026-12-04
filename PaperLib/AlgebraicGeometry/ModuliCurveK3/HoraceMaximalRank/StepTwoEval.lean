module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.HoraceTwoTooth

import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.LinearCombination

/-!
# Step 2 Specialization Matrix and Kernel-Vanishing Witness

Constructs the polynomial sample-row evaluation matrix `stepTwoEvalMat` for Case 2 of the Horace
induction (`r → r + 2`, `s → s + 1`, `2 * s = r`) and proves `exists_stepTwo_eval_ker_zero`:
given a rational comb `C0 : PreComb k r s` with nonzero spine parameters and trivial quadric
kernel, there exist evaluation parameters `(t1, t2)` and polynomial tooth lifts `(G, z1, z2)`
whose specialization matrix `stepTwoEvalMat` has trivial kernel at `ε = 0`.

## Main declarations

* `AlgebraicGeometry.stepTwoRowVec`, `AlgebraicGeometry.stepTwoRowVec_def`: sample curve vectors
  forming the rows of the Step 2 specialization matrix.
* `AlgebraicGeometry.stepTwoEvalMat`, `AlgebraicGeometry.stepTwoEvalMat_def`: quadric evaluation
  matrix on the sample rows of the Step 2 family.
* `AlgebraicGeometry.exists_stepTwo_eval_ker_zero`: existence of Step 2 tooth lifts whose
  specialization matrix has trivial kernel at `ε = 0`.
-/

public section

open scoped Polynomial

namespace AlgebraicGeometry

open PaperLib.AlgebraicGeometry (PreComb eval_mulVec_poly eval_veroneseHom_poly
  exists_curve_params_linearIndependent exists_curve_params_annihilate)

section StepTwoEvaluation

private theorem mulVec_quadricEvalMat_eval {k : Type*} [Field k] {ι : Type*} {r : ℕ}
    (rowVec : ι → Fin (r + 1) → k[X]) (ε : k) (Q : Quadric k r) (idx : ι) :
    ((Matrix.of fun i p ↦ quadricEvalVec (rowVec i) p).map (Polynomial.eval ε)).mulVec Q idx =
      evalQuadric Q (fun d ↦ (rowVec idx d).eval ε) := by
  rw [evalQuadric_eq_dotProduct, Matrix.mulVec, dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have h := quadricEvalVec_map (Polynomial.evalRingHom ε) (rowVec idx) p
  change (quadricEvalVec (rowVec idx) p).eval ε =
    quadricEvalVec (fun d ↦ (rowVec idx d).eval ε) p at h
  simp only [Matrix.map_apply, Matrix.of_apply, h, mul_comm]

/-- Sample curve vectors forming the rows of the Step 2 specialization matrix. -/
noncomputable def stepTwoRowVec (k : Type*) [Field k] (r s : ℕ)
    (G : Fin s → Matrix (Fin (r + 3)) (Fin (r + 3)) k[X])
    (z1 z2 : Fin s → Fin (r + 3) → k[X]) :
    (Fin (2 * r + 1) ⊕ Fin 4 ⊕ (Fin s × Fin (2 * r + 1)) ⊕
      (Fin s × Fin 2) ⊕ Fin (2 * r + 5)) → Fin (r + 3) → k[X] := fun idx ↦
  match idx with
  | Sum.inl n => (horaceSpineTwo k r).mulVec
      (veroneseHom (r + 2) 1 (Polynomial.C ((n.val : k) + 2)))
  | Sum.inr (Sum.inl j) =>
      if j.val = 0 then horaceLinePtTwo1 k r 1
      else if j.val = 1 then horaceLinePtTwo1 k r 2
      else if j.val = 2 then horaceLinePtTwo2 k r 1
      else horaceLinePtTwo2 k r 2
  | Sum.inr (Sum.inr (Sum.inl (i, n))) =>
      (G i).mulVec (veroneseHom (r + 2) (Polynomial.C ((n.val : k) + 2)) 1)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, b)))) => if b.val = 0 then z1 i else z2 i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr n))) =>
      (stepTwoGlast k r).mulVec (veroneseHom (r + 2) (Polynomial.C (n.val : k)) 1)

/-- Definitional formula for `stepTwoRowVec`. -/
@[simp]
theorem stepTwoRowVec_def (k : Type*) [Field k] (r s : ℕ)
    (G : Fin s → Matrix (Fin (r + 3)) (Fin (r + 3)) k[X])
    (z1 z2 : Fin s → Fin (r + 3) → k[X])
    (idx : Fin (2 * r + 1) ⊕ Fin 4 ⊕ (Fin s × Fin (2 * r + 1)) ⊕
      (Fin s × Fin 2) ⊕ Fin (2 * r + 5)) :
    stepTwoRowVec k r s G z1 z2 idx =
      match idx with
      | Sum.inl n => (horaceSpineTwo k r).mulVec
          (veroneseHom (r + 2) 1 (Polynomial.C ((n.val : k) + 2)))
      | Sum.inr (Sum.inl j) =>
          if j.val = 0 then horaceLinePtTwo1 k r 1
          else if j.val = 1 then horaceLinePtTwo1 k r 2
          else if j.val = 2 then horaceLinePtTwo2 k r 1
          else horaceLinePtTwo2 k r 2
      | Sum.inr (Sum.inr (Sum.inl (i, n))) =>
          (G i).mulVec (veroneseHom (r + 2) (Polynomial.C ((n.val : k) + 2)) 1)
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, b)))) => if b.val = 0 then z1 i else z2 i
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr n))) =>
          (stepTwoGlast k r).mulVec (veroneseHom (r + 2) (Polynomial.C (n.val : k)) 1) := by
  rfl

/-- Quadric evaluation matrix at the sample rows of the Step 2 family. -/
noncomputable def stepTwoEvalMat (k : Type*) [Field k] (r s : ℕ)
    (G : Fin s → Matrix (Fin (r + 3)) (Fin (r + 3)) k[X])
    (z1 z2 : Fin s → Fin (r + 3) → k[X]) :
    Matrix (Fin (2 * r + 1) ⊕ Fin 4 ⊕ (Fin s × Fin (2 * r + 1)) ⊕
      (Fin s × Fin 2) ⊕ Fin (2 * r + 5)) (Sym2 (Fin (r + 3))) k[X] :=
  Matrix.of fun idx p ↦ quadricEvalVec (stepTwoRowVec k r s G z1 z2 idx) p

/-- Definitional formula for `stepTwoEvalMat`. -/
@[simp]
theorem stepTwoEvalMat_def (k : Type*) [Field k] (r s : ℕ)
    (G : Fin s → Matrix (Fin (r + 3)) (Fin (r + 3)) k[X])
    (z1 z2 : Fin s → Fin (r + 3) → k[X]) :
    stepTwoEvalMat k r s G z1 z2 =
      Matrix.of fun idx p ↦ quadricEvalVec (stepTwoRowVec k r s G z1 z2 idx) p := by
  rfl

/-- Given a rational comb `C0 : PreComb k r s` with `2 ≤ r`, `2 * s = r`, nonzero spine
parameters, and trivial quadric kernel, constructs evaluation parameters `(t1, t2)` and
polynomial tooth lifts `(G, z1, z2)` for Case 2 of the Horace induction whose specialization
matrix `stepTwoEvalMat` has trivial kernel at `ε = 0`. -/
theorem exists_stepTwo_eval_ker_zero {k : Type*} [Field k] [CharZero k] {r s : ℕ}
    (hr : 2 ≤ r) (h2s : 2 * s = r)
    (C0 : PreComb k r s) (hC0_sp : ∀ i j, C0.spinePt i j ≠ 0)
    (hC0_bot : C0.quadricKer = ⊥) :
    ∃ (t1 t2 : Fin s → k) (G : Fin s → Matrix (Fin (r + 3)) (Fin (r + 3)) k[X])
      (z1 z2 : Fin s → Fin (r + 3) → k[X]),
      (∀ i, t1 i ≠ t2 i) ∧
      (∀ i m, C0.toothParam i m ≠ t1 i) ∧
      (∀ i m, C0.toothParam i m ≠ t2 i) ∧
      (∀ i, (G i).det ≠ 0) ∧
      (∀ (i : Fin s) (ε : k), ((G i).map (Polynomial.eval ε)).det ≠ 0 →
        (∀ m : Fin (r + 1), ∃ c : k, c ≠ 0 ∧
          ((G i).map (Polynomial.eval ε)).mulVec
              (veroneseHom (r + 2) ((C0.toothParam i m - t1 i) / (t2 i - t1 i)) 1) =
            c • ((horaceSpineTwo k r).map (Polynomial.eval ε)).mulVec
                  (veroneseHom (r + 2) 1 (C0.spinePt i m.castSucc))) ∧
        (∃ c : k, c ≠ 0 ∧
          ((G i).map (Polynomial.eval ε)).mulVec (veroneseHom (r + 2) 0 1) =
            c • (fun d ↦ (horaceLinePtTwo1 k r 2 d).eval ε)) ∧
        (∃ c : k, c ≠ 0 ∧
          ((G i).map (Polynomial.eval ε)).mulVec (veroneseHom (r + 2) 1 1) =
            c • (fun d ↦ (horaceLinePtTwo2 k r 2 d).eval ε)) ∧
        (∃ c : k, c ≠ 0 ∧
          ((G i).map (Polynomial.eval ε)).mulVec (veroneseHom (r + 2) 1 0) =
            c • ((horaceSpineTwo k r).map (Polynomial.eval ε)).mulVec
                  (veroneseHom (r + 2) 1 (C0.spinePt i (Fin.last (r + 1)))))) ∧
      (∀ i, (Polynomial.X : k[X]) • z1 i =
        (G i).mulVec (veroneseHom (r + 2) Polynomial.X 1)) ∧
      (∀ i, (Polynomial.X : k[X]) • z2 i =
        (G i).mulVec (veroneseHom (r + 2) (1 + Polynomial.X) 1)) ∧
      Module.finrank k (LinearMap.ker
        ((stepTwoEvalMat k r s G z1 z2).map (Polynomial.eval 0)).mulVecLin) = 0 := by
  classical
  let slast := stepTwoSlast k r
  let wlast := stepTwoWlast k r
  let Glast := stepTwoGlast k r
  let w0 : Fin (r + 3) → k := fun j ↦ (wlast j).eval 0
  obtain ⟨_, _, _, _, _, _, _, hw0_ne, _⟩ := stepTwo_lastTooth_props k r
  let PΛ : k[X] := ∏ m : Fin r, (Polynomial.X - Polynomial.C (m.val : k))
  have hPΛ_ne : PΛ ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _).ne_zero
  let α1 : k := (r : k)
  let α2 : k := ((r + 1 : ℕ) : k)
  let β1 : k := ((r + 2 : ℕ) : k)
  let c1 : k := -w0 (Fin.last r).castSucc.castSucc
  let c2 : k := w0 (Fin.last (r + 2))
  have hc1_ne : c1 ≠ 0 := neg_ne_zero.mpr (hw0_ne (Fin.last r).castSucc.castSucc)
  have hc2_ne : c2 ≠ 0 := hw0_ne (Fin.last (r + 2))
  -- Step 1: Choose `t1 : Fin s → k` linearly independent with `e_r`.
  let er : Fin (r + 1) → k := Pi.single (Fin.last r) 1
  have her_ne : er ≠ 0 := by intro h; simpa [er] using congrFun h (Fin.last r)
  obtain ⟨t1, ht1S, hq1_li⟩ := exists_curve_params_linearIndependent (by omega : s ≤ r)
    C0.tooth C0.tooth_det_ne_zero (fun i ↦ Finset.univ.image (C0.toothParam i)) er her_ne
  have ht1 : ∀ (i : Fin s) (m : Fin (r + 1)), C0.toothParam i m ≠ t1 i := fun i m h ↦
    ht1S i (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, h⟩)
  -- Step 2: Subspaces `K₁, K₂, W₁`, maps `φ₁, φ₂`, and `Z = U.comap φ₂`.
  let K1 : Submodule k (Fin (r + 1) → k) :=
    LinearMap.ker (LinearMap.proj (R := k) (Fin.last r))
  let K2 : Submodule k (Fin (r + 1) → k) :=
    LinearMap.ker (LinearMap.proj (R := k) (0 : Fin (r + 1)))
  let evMat1 : Matrix (Fin (s + 1)) (Fin (r + 1)) k :=
    Matrix.of fun j ↦
      Fin.cons (α := fun _ ↦ Fin (r + 1) → k) er
        (fun i ↦ (C0.tooth i).mulVec (veroneseHom r (t1 i) 1)) j
  have hev1_ker_dim : Module.finrank k (LinearMap.ker evMat1.mulVecLin) = s := by
    have hsurj : Function.Surjective evMat1.mulVecLin := by
      have hrank : Module.finrank k (LinearMap.range evMat1.mulVecLin) = s + 1 := by
        have htrans : Matrix.rank evMat1 = Matrix.rank evMat1.transpose :=
          (Matrix.rank_transpose evMat1).symm
        have hr2 : Module.finrank k (LinearMap.range evMat1.transpose.mulVecLin) = s + 1 := by
          rw [Matrix.range_mulVecLin]
          have hcol : evMat1.transpose.col =
              Fin.cons (α := fun _ ↦ Fin (r + 1) → k) er
                (fun i ↦ (C0.tooth i).mulVec (veroneseHom r (t1 i) 1)) := by
            ext j d; rfl
          rw [hcol]
          simpa using finrank_span_eq_card hq1_li
        simpa [Matrix.rank] using htrans.trans hr2
      rw [← LinearMap.range_eq_top]
      exact Submodule.eq_top_of_finrank_eq
        (by rw [hrank, Module.finrank_pi, Fintype.card_fin])
    have hrn := LinearMap.finrank_range_add_finrank_ker evMat1.mulVecLin
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_fin, Fintype.card_fin] at hrn
    omega
  let φ1 : K1 →ₗ[k] k[X] :=
    { toFun := fun M1 ↦
        (Polynomial.X - Polynomial.C β1) *
          (∑ m : Fin r, Polynomial.C (w0 m.castSucc.castSucc.castSucc *
            (∑ d : Fin (r + 1), M1.1 d * (slast m) ^ d.val)) *
            ∏ l ∈ Finset.univ.erase m, (Polynomial.X - Polynomial.C (l.val : k))) +
        Polynomial.C (w0 (Fin.last (r + 2)) * M1.1 0) * PΛ
      map_add' := fun x y ↦ by
        simp only [Submodule.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add,
          map_add]
        ring
      map_smul' := fun c x ↦ by
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Polynomial.smul_eq_C_mul]
        have h1 : ∀ m : Fin r, ∑ d : Fin (r + 1), (c * x.1 d) * (slast m) ^ d.val =
            c * ∑ d : Fin (r + 1), x.1 d * (slast m) ^ d.val := fun m ↦ by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ by ring
        simp_rw [h1, mul_left_comm (w0 _) c, map_mul, mul_assoc, ← Finset.mul_sum]
        ring }
  let φ2 : K2 →ₗ[k] k[X] :=
    { toFun := fun M2 ↦
        (Polynomial.X - Polynomial.C α1) * (Polynomial.X - Polynomial.C α2) *
          (∑ m : Fin r, Polynomial.C (w0 m.castSucc.castSucc.castSucc *
            (∑ d : Fin (r + 1), M2.1 d * (slast m) ^ d.val)) *
            ∏ l ∈ Finset.univ.erase m, (Polynomial.X - Polynomial.C (l.val : k))) +
        (Polynomial.C (w0 (Fin.last r).castSucc.castSucc) * (Polynomial.X - Polynomial.C α2) +
         Polynomial.C (2 * w0 (Fin.last (r + 1)).castSucc) * (Polynomial.X - Polynomial.C α1)) *
        Polynomial.C (M2.1 (Fin.last r)) * PΛ
      map_add' := fun x y ↦ by
        simp only [Submodule.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add,
          map_add]
        ring
      map_smul' := fun c x ↦ by
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Polynomial.smul_eq_C_mul]
        have h1 : ∀ m : Fin r, ∑ d : Fin (r + 1), (c * x.1 d) * (slast m) ^ d.val =
            c * ∑ d : Fin (r + 1), x.1 d * (slast m) ^ d.val := fun m ↦ by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ by ring
        simp_rw [h1, mul_left_comm (w0 _) c, map_mul, mul_assoc, ← Finset.mul_sum]
        ring }
  have hPΛ_eval : ∀ m : Fin r, PΛ.eval (m.val : k) = 0 := fun m ↦ by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp)
  have hlag_prod_ne : ∀ m : Fin r,
      (∏ l ∈ Finset.univ.erase m, (Polynomial.X - Polynomial.C (l.val : k))).eval (m.val : k) ≠
        0 := fun m ↦ by
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun l hl ↦ ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_ne_zero.mpr fun h ↦
      (Finset.mem_erase.mp hl).1 (Fin.ext (Nat.cast_injective h.symm))
  have hlag_sum_eval : ∀ (v : Fin (r + 1) → k) (m : Fin r),
      (∑ l : Fin r, Polynomial.C (w0 l.castSucc.castSucc.castSucc *
          (∑ d : Fin (r + 1), v d * (slast l) ^ d.val)) *
        ∏ j ∈ Finset.univ.erase l, (Polynomial.X - Polynomial.C (j.val : k))).eval (m.val : k) =
      w0 m.castSucc.castSucc.castSucc * (∑ d : Fin (r + 1), v d * (slast m) ^ d.val) *
        (∏ j ∈ Finset.univ.erase m, (Polynomial.X - Polynomial.C (j.val : k))).eval
          (m.val : k) := by
    intro v m
    rw [← Polynomial.coe_evalRingHom, map_sum, Finset.sum_eq_single m]
    · simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
    · intro l _ hlm
      have h0 : (∏ j ∈ Finset.univ.erase l,
          (Polynomial.X - Polynomial.C (j.val : k))).eval (m.val : k) = 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero
          (Finset.mem_erase.mpr ⟨hlm.symm, Finset.mem_univ _⟩) (by simp)
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hφ1_disj : ∀ (M1 : K1) (c : k), φ1 M1 = c • PΛ → M1 = 0 ∧ c = 0 := by
    intro M1 c heq
    have hdots : ∀ m : Fin r, ∑ d : Fin (r + 1), M1.1 d * (slast m) ^ d.val = 0 := by
      intro m
      have hev := congrArg (Polynomial.eval (m.val : k)) heq
      simp only [φ1, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hlag_sum_eval,
        Polynomial.eval_smul, smul_eq_mul, hPΛ_eval, mul_zero, add_zero] at hev
      have hβ : (m.val : k) - β1 ≠ 0 := by
        apply sub_ne_zero.mpr; intro h
        have : m.val = r + 2 := Nat.cast_injective h
        have := m.isLt; omega
      have h1 := (mul_eq_zero.mp hev).resolve_left hβ
      have h2 := (mul_eq_zero.mp h1).resolve_right (hlag_prod_ne m)
      exact (mul_eq_zero.mp h2).resolve_left (hw0_ne m.castSucc.castSucc.castSucc)
    have hM1_0 : M1 = 0 := Subtype.ext (vandermonde_last_dot_zero M1.1 M1.2 hdots)
    rw [hM1_0, map_zero] at heq
    exact ⟨hM1_0, (smul_eq_zero.mp heq.symm).resolve_right hPΛ_ne⟩
  have hφ2_disj : ∀ (M2 : K2) (c : k), φ2 M2 = c • PΛ → M2 = 0 ∧ c = 0 := by
    intro M2 c heq
    have hdots : ∀ m : Fin r, ∑ d : Fin (r + 1), M2.1 d * (slast m) ^ d.val = 0 := by
      intro m
      have hev := congrArg (Polynomial.eval (m.val : k)) heq
      simp only [φ2, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hlag_sum_eval,
        Polynomial.eval_smul, smul_eq_mul, hPΛ_eval, mul_zero, add_zero] at hev
      have hα1 : (m.val : k) - α1 ≠ 0 := by
        apply sub_ne_zero.mpr; intro h
        have : m.val = r := Nat.cast_injective h
        have := m.isLt; omega
      have hα2 : (m.val : k) - α2 ≠ 0 := by
        apply sub_ne_zero.mpr; intro h
        have : m.val = r + 1 := Nat.cast_injective h
        have := m.isLt; omega
      have h1 := (mul_eq_zero.mp hev).resolve_left (mul_ne_zero hα1 hα2)
      have h2 := (mul_eq_zero.mp h1).resolve_right (hlag_prod_ne m)
      exact (mul_eq_zero.mp h2).resolve_left (hw0_ne m.castSucc.castSucc.castSucc)
    have hM2_0 : M2 = 0 := Subtype.ext (vandermonde_zero_dot_zero M2.1 M2.2 hdots)
    rw [hM2_0, map_zero] at heq
    exact ⟨hM2_0, (smul_eq_zero.mp heq.symm).resolve_right hPΛ_ne⟩
  have hφ2_inj : Function.Injective φ2 := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    exact (hφ2_disj x 0 (by simpa using hx)).1
  let W1 : Submodule k K1 := (LinearMap.ker evMat1.mulVecLin).comap K1.subtype
  have hW1_dim : Module.finrank k W1 ≤ s := by
    calc
      Module.finrank k W1
          = Module.finrank k (Submodule.map K1.subtype W1) :=
            (Submodule.equivMapOfInjective K1.subtype K1.injective_subtype W1).finrank_eq
      _ ≤ Module.finrank k (LinearMap.ker evMat1.mulVecLin) :=
            Submodule.finrank_mono (Submodule.map_comap_le _ _)
      _ = s := hev1_ker_dim
  let U : Submodule k k[X] := Submodule.map φ1 W1 ⊔ (k ∙ PΛ)
  have hU_fin : Module.Finite k U := by
    have _ : Module.Finite k (Submodule.map φ1 W1) := Module.Finite.map W1 φ1
    have _ : Module.Finite k (k ∙ PΛ) :=
      Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton PΛ)
    exact Submodule.finite_sup _ _
  have hU_dim : Module.finrank k U ≤ s + 1 := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.map φ1 W1) (k ∙ PΛ)
    change Module.finrank k U + _ = _ at hsup
    have h1 : Module.finrank k (Submodule.map φ1 W1) ≤ s :=
      (Submodule.finrank_map_le φ1 W1).trans hW1_dim
    have h2 : Module.finrank k (k ∙ PΛ) ≤ 1 := le_of_eq (finrank_span_singleton hPΛ_ne)
    omega
  have hU_lt : U ⊓ LinearMap.range φ2 < U := by
    refine lt_of_le_of_ne inf_le_left fun heq ↦ ?_
    have hmem : PΛ ∈ U ⊓ LinearMap.range φ2 := heq.symm ▸
      Submodule.mem_sup_right (Submodule.mem_span_singleton_self PΛ)
    rcases hmem.2 with ⟨M2, hM2⟩
    exact one_ne_zero (hφ2_disj M2 1 (by simpa using hM2)).2
  have hZ_dim : Module.finrank k (U.comap φ2) ≤ s := by
    have hmap_eq : Submodule.map φ2 (U.comap φ2) = U ⊓ LinearMap.range φ2 := by
      ext p
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.mem_inf,
        LinearMap.mem_range]
      constructor
      · rintro ⟨M2, hM2, rfl⟩; exact ⟨hM2, M2, rfl⟩
      · rintro ⟨hp, M2, rfl⟩; exact ⟨M2, hp, rfl⟩
    have hfin_eq : Module.finrank k (U.comap φ2) =
        Module.finrank k ↥(U ⊓ LinearMap.range φ2) := by
      rw [← hmap_eq]
      exact (Submodule.equivMapOfInjective φ2 hφ2_inj _).finrank_eq
    have hlt := Submodule.finrank_lt_finrank_of_lt hU_lt
    omega
  let toDual : (Fin (r + 1) → k) →ₗ[k] ((Fin (r + 1) → k) →ₗ[k] k) :=
    { toFun := fun v ↦
        { toFun := fun w ↦ ∑ a : Fin (r + 1), v a * w a
          map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c x ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ by ring }
      map_add' := fun u v ↦ LinearMap.ext fun w ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ LinearMap.ext fun w ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ by ring }
  have htoDual_inj : Function.Injective toDual := by
    intro u v huv; ext a
    have h := congrArg (fun f : (Fin (r + 1) → k) →ₗ[k] k ↦ f (Pi.single a 1)) huv
    simpa [toDual, Pi.single_apply] using h
  let Zdual : Submodule k ((Fin (r + 1) → k) →ₗ[k] k) :=
    Submodule.map (toDual.comp K2.subtype) (U.comap φ2)
  have hZdual_dim : Module.finrank k Zdual ≤ s :=
    (Submodule.finrank_map_le _ _).trans hZ_dim
  obtain ⟨t2, ht2S, ht2_ann⟩ := exists_curve_params_annihilate C0.tooth C0.tooth_det_ne_zero
    (fun i ↦ insert (t1 i) (Finset.univ.image (C0.toothParam i))) Zdual hZdual_dim
  have ht12 : ∀ i : Fin s, t1 i ≠ t2 i := fun i h ↦
    ht2S i (by rw [← h]; exact Finset.mem_insert_self _ _)
  have ht2 : ∀ (i : Fin s) (m : Fin (r + 1)), C0.toothParam i m ≠ t2 i := fun i m h ↦
    ht2S i (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, h⟩))
  -- Step 3: Lift all `s` teeth via `horaceLiftToothTwo`.
  have hlift := fun i : Fin s ↦
    horaceLiftToothTwo C0 i (hC0_sp i) (t1 i) (t2 i) (ht12 i) (ht1 i) (ht2 i)
  let G : Fin s → Matrix (Fin (r + 3)) (Fin (r + 3)) k[X] := fun i ↦ (hlift i).choose
  let z1 : Fin s → Fin (r + 3) → k[X] := fun i ↦ (hlift i).choose_spec.choose
  let z2 : Fin s → Fin (r + 3) → k[X] := fun i ↦ (hlift i).choose_spec.choose_spec.choose
  let cD : Fin s → k := fun i ↦ (hlift i).choose_spec.choose_spec.choose_spec.choose
  let aL1 : Fin s → k :=
    fun i ↦ (hlift i).choose_spec.choose_spec.choose_spec.choose_spec.choose
  let bL1 : Fin s → k :=
    fun i ↦ (hlift i).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let aL2 : Fin s → k := fun i ↦
    (hlift i).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let bL2 : Fin s → k := fun i ↦ (hlift i).choose_spec.choose_spec.choose_spec.choose_spec
    |>.choose_spec.choose_spec.choose_spec.choose
  have hspec := fun i : Fin s ↦ (hlift i).choose_spec.choose_spec.choose_spec.choose_spec
    |>.choose_spec.choose_spec.choose_spec.choose_spec
  -- Step 4: Stack sample rows into a polynomial matrix `M`.
  let ptsSmall : Fin (2 * r + 1) → k := fun n ↦ (n.val : k) + 2
  have hptsSmall_inj : Function.Injective ptsSmall := fun a b h ↦ by
    dsimp only [ptsSmall] at h; exact Fin.ext (Nat.cast_injective (add_right_cancel h))
  have hptsSmall_ne0 : ∀ n, ptsSmall n ≠ 0 := fun n ↦ by
    simp only [ptsSmall]; exact_mod_cast (by omega : n.val + 2 ≠ 0)
  have hptsSmall_ne1 : ∀ n, ptsSmall n - 1 ≠ 0 := fun n ↦ by
    apply sub_ne_zero.mpr; simp only [ptsSmall]; intro h
    have : n.val + 2 = 1 := by exact_mod_cast h
    omega
  let ptsBig : Fin (2 * r + 5) → k := fun n ↦ (n.val : k)
  have hptsBig_inj : Function.Injective ptsBig := fun a b h ↦ by
    dsimp only [ptsBig] at h; exact Fin.ext (Nat.cast_injective h)
  let rowVec := stepTwoRowVec k r s G z1 z2
  let M := stepTwoEvalMat k r s G z1 z2
  -- Step 5: Prove `ker M(0) = ⊥`.
  have hker0 : Module.finrank k (LinearMap.ker (M.map (Polynomial.eval 0)).mulVecLin) = 0 := by
    rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
    intro Q hQ
    have hrow : ∀ idx, evalQuadric Q (fun d ↦ (rowVec idx d).eval 0) = 0 := fun idx ↦ by
      have h := congrFun (LinearMap.mem_ker.mp hQ) idx
      change ((Matrix.of fun i p ↦ quadricEvalVec (rowVec i) p).map (Polynomial.eval 0)).mulVec
        Q idx = 0 at h
      rwa [mulVec_quadricEvalMat_eval] at h
    let resΛ : Quadric k r := fun p ↦ Q (p.map fun a ↦ a.castSucc.castSucc)
    have hresΛ_mem : resΛ ∈ C0.quadricKer := by
      rw [PreComb.mem_quadricKer_iff]
      refine ⟨fun u v ↦ ?_, fun i ↦ ?_⟩
      · have h0 := evalQuadric_curve_eq_zero_of_samples_snd 1 resΛ ptsSmall hptsSmall_inj
          (fun n ↦ ?_) u v
        · simpa only [Matrix.one_mulVec] using h0
        · have hn := hrow (Sum.inl n)
          have hv : (fun d ↦ (rowVec (Sum.inl n) d).eval 0) =
              ptsSmall n • embedΛ (veroneseHom r 1 (ptsSmall n)) 0 0 := by
            ext d
            have h := congrFun
              (horaceSpineTwo_mulVec_veroneseHom r 1 (Polynomial.C (ptsSmall n))) d
            simp only [rowVec, stepTwoRowVec_def, ptsSmall, h]
            refine Fin.lastCases (by simp) (fun d1 ↦ Fin.lastCases (by simp) (fun l ↦ ?_) d1) d
            simp only [embedΛ_castSucc_castSucc, Pi.smul_apply, smul_eq_mul,
              veroneseHom_apply, one_pow, one_mul, Polynomial.eval_mul, Polynomial.eval_sub,
              Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C,
              zero_mul, sub_zero, mul_one]
            ring
          rw [hv, evalQuadric_smul, evalQuadric_embedΛ_zero] at hn
          have h1 := (mul_eq_zero.mp hn).resolve_left (pow_ne_zero 2 (hptsSmall_ne0 n))
          simpa only [Matrix.one_mulVec] using h1
      · let Tshift : Matrix (Fin 2) (Fin 2) k := !![t2 i - t1 i, t1 i; 0, 1]
        have hvan : ∀ u v : k, evalQuadric resΛ
            ((C0.tooth i * symPowMat r Tshift).mulVec (veroneseHom r u v)) = 0 := by
          refine evalQuadric_curve_eq_zero_of_samples (C0.tooth i * symPowMat r Tshift) resΛ
            ptsSmall hptsSmall_inj fun n ↦ ?_
          have hn := hrow (Sum.inr (Sum.inr (Sum.inl (i, n))))
          have hv : (fun d ↦ (rowVec (Sum.inr (Sum.inr (Sum.inl (i, n)))) d).eval 0) =
              ((G i).map (Polynomial.eval 0)).mulVec (veroneseHom (r + 2) (ptsSmall n) 1) := by
            simpa [rowVec, ptsSmall] using
              (eval_mulVec_poly (G i) (veroneseHom (r + 2) (Polynomial.C (ptsSmall n)) 1) 0).trans
                (by congr 1; rw [eval_veroneseHom_poly]; simp [ptsSmall])
          rw [hv, (hspec i).2.2.2.2.2.2.2.1 (ptsSmall n) 1, evalQuadric_smul,
            evalQuadric_embedΛ_zero] at hn
          have hfac_ne : cD i * ptsSmall n * (ptsSmall n - 1) ≠ 0 :=
            mul_ne_zero (mul_ne_zero (hspec i).2.1 (hptsSmall_ne0 n)) (hptsSmall_ne1 n)
          have h0 := (mul_eq_zero.mp hn).resolve_left (pow_ne_zero 2 hfac_ne)
          have hTm : (symPowMat r Tshift).mulVec (veroneseHom r (ptsSmall n) 1) =
              veroneseHom r ((t2 i - t1 i) * ptsSmall n + t1 i * 1) 1 := by
            simpa [Tshift] using symPowMat_mulVec_veroneseHom r Tshift (ptsSmall n) 1
          simpa [← Matrix.mulVec_mulVec, hTm] using h0
        intro u v
        have hdiff : t2 i - t1 i ≠ 0 := sub_ne_zero.mpr (ht12 i).symm
        have h := hvan ((u - t1 i * v) / (t2 i - t1 i)) v
        have hTm : (symPowMat r Tshift).mulVec
            (veroneseHom r ((u - t1 i * v) / (t2 i - t1 i)) v) = veroneseHom r u v := by
          have hlin : (t2 i - t1 i) * ((u - t1 i * v) / (t2 i - t1 i)) + t1 i * v = u := by
            field_simp [hdiff]; ring
          simpa [Tshift, hlin] using
            symPowMat_mulVec_veroneseHom r Tshift ((u - t1 i * v) / (t2 i - t1 i)) v
        simpa [← Matrix.mulVec_mulVec, hTm] using h
    have hresΛ0 : resΛ = 0 := by rwa [hC0_bot, Submodule.mem_bot] at hresΛ_mem
    have hΛ : ∀ a b : Fin (r + 1), Q s(a.castSucc.castSucc, b.castSucc.castSucc) = 0 :=
      fun a b ↦ congrFun hresΛ0 s(a, b)
    have h11 : Q s((Fin.last (r + 1)).castSucc, (Fin.last (r + 1)).castSucc) = 0 := by
      have h := hrow (Sum.inr (Sum.inl 0))
      have hv : (fun d ↦ (rowVec (Sum.inr (Sum.inl 0)) d).eval 0) = embedΛ 0 1 0 := by
        simpa [rowVec] using horaceLinePtTwo1_eval_zero (k := k) r 1
      rw [hv] at h
      have hsq : evalQuadric Q (embedΛ (0 : Fin (r + 1) → k) 1 0) =
          Q s((Fin.last (r + 1)).castSucc, (Fin.last (r + 1)).castSucc) := by
        rw [evalQuadric_eq_dotProduct, dotProduct,
          Finset.sum_eq_single s((Fin.last (r + 1)).castSucc, (Fin.last (r + 1)).castSucc)]
        · simp [quadricEvalVec_mk]
        · intro p _ hp
          induction p using Sym2.ind with
          | _ x y =>
            revert hp
            refine Fin.lastCases (fun _ ↦ by simp [quadricEvalVec_mk]) (fun x1 ↦ ?_) x
            refine Fin.lastCases ?_ (fun _ _ ↦ by simp [quadricEvalVec_mk]) x1
            refine Fin.lastCases (fun _ ↦ by simp [quadricEvalVec_mk]) (fun y1 ↦ ?_) y
            refine Fin.lastCases (fun hp ↦ absurd rfl hp)
              (fun _ _ ↦ by simp [quadricEvalVec_mk]) y1
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rwa [hsq] at h
    have h22 : Q s(Fin.last (r + 2), Fin.last (r + 2)) = 0 := by
      have h := hrow (Sum.inr (Sum.inl 2))
      have hv : (fun d ↦ (rowVec (Sum.inr (Sum.inl 2)) d).eval 0) = embedΛ 0 0 1 := by
        simpa [rowVec] using horaceLinePtTwo2_eval_zero (k := k) r 1
      rw [hv] at h
      have hsq : evalQuadric Q (embedΛ (0 : Fin (r + 1) → k) 0 1) =
          Q s(Fin.last (r + 2), Fin.last (r + 2)) := by
        rw [evalQuadric_eq_dotProduct, dotProduct,
          Finset.sum_eq_single s(Fin.last (r + 2), Fin.last (r + 2))]
        · simp [quadricEvalVec_mk]
        · intro p _ hp
          induction p using Sym2.ind with
          | _ x y =>
            revert hp
            refine Fin.lastCases ?_ (fun x1 _ ↦ by
              refine Fin.lastCases (by simp [quadricEvalVec_mk])
                (fun _ ↦ by simp [quadricEvalVec_mk]) x1) x
            refine Fin.lastCases (fun hp ↦ absurd rfl hp) (fun y1 _ ↦ by
              refine Fin.lastCases (by simp [quadricEvalVec_mk])
                (fun _ ↦ by simp [quadricEvalVec_mk]) y1) y
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rwa [hsq] at h
    let M1 : Fin (r + 1) → k := fun a ↦ Q s(a.castSucc.castSucc, (Fin.last (r + 1)).castSucc)
    let M2 : Fin (r + 1) → k := fun a ↦ Q s(a.castSucc.castSucc, Fin.last (r + 2))
    let b : k := Q s((Fin.last (r + 1)).castSucc, Fin.last (r + 2))
    have hM1_r : M1 (Fin.last r) = 0 := by
      have h := hrow (Sum.inr (Sum.inl 1))
      have hv : (fun d ↦ (rowVec (Sum.inr (Sum.inl 1)) d).eval 0) = embedΛ er 1 0 := by
        simpa [rowVec, er, show (2 : k) - 1 = 1 by norm_num] using
          horaceLinePtTwo1_eval_zero (k := k) r 2
      rw [hv, evalQuadric_of_vanish_Λ Q hΛ h11 h22] at h
      simp only [embedΛ_last_castSucc, embedΛ_last, embedΛ_castSucc_castSucc,
        one_mul, zero_mul, add_zero, mul_zero] at h
      rw [Finset.sum_eq_single (Fin.last r)] at h
      · simpa [er, M1] using h
      · intro a _ ha; simp [er, Pi.single_eq_of_ne ha]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    have hM2_0 : M2 0 = 0 := by
      have h := hrow (Sum.inr (Sum.inl 3))
      have hv : (fun d ↦ (rowVec (Sum.inr (Sum.inl 3)) d).eval 0) =
          embedΛ (Pi.single (0 : Fin (r + 1)) (1 : k)) 0 1 := by
        simpa [rowVec, show (2 : k) - 1 = 1 by norm_num] using
          horaceLinePtTwo2_eval_zero (k := k) r 2
      rw [hv, evalQuadric_of_vanish_Λ Q hΛ h11 h22] at h
      simp only [embedΛ_last_castSucc, embedΛ_last, embedΛ_castSucc_castSucc,
        one_mul, zero_mul, zero_add, mul_zero, add_zero] at h
      rw [Finset.sum_eq_single (0 : Fin (r + 1))] at h
      · simpa [M2] using h
      · intro a _ ha; simp [Pi.single_eq_of_ne ha]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    have hM1_q : ∀ i : Fin s,
        ∑ a : Fin (r + 1), M1 a * (C0.tooth i).mulVec (veroneseHom r (t1 i) 1) a = 0 := by
      intro i
      have h := hrow (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, 0)))))
      rw [show (fun d ↦ (rowVec (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, 0))))) d).eval 0) =
        (fun d ↦ (z1 i d).eval 0) from rfl, (hspec i).2.2.2.2.2.2.2.2.2.1,
        evalQuadric_of_vanish_Λ Q hΛ h11 h22] at h
      simp only [Pi.add_apply, Pi.smul_apply, embedΛ_last_castSucc, embedΛ_last,
        embedΛ_castSucc_castSucc, smul_eq_mul, mul_zero, zero_mul, zero_add, add_zero,
        mul_one, mul_add, Finset.sum_add_distrib] at h
      have hsum_er : ∑ a : Fin (r + 1), M1 a * (bL1 i * er a) = 0 := by
        rw [Finset.sum_eq_single (Fin.last r)]
        · simp [er, hM1_r]
        · intro a _ ha; simp [er, Pi.single_eq_of_ne ha]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      change bL1 i * (∑ a : Fin (r + 1), M1 a *
          (aL1 i * (C0.tooth i).mulVec (veroneseHom r (t1 i) 1) a)) +
        bL1 i * (∑ a : Fin (r + 1), M1 a * (bL1 i * er a)) = 0 at h
      rw [hsum_er, mul_zero, add_zero] at h
      have heq : bL1 i * (aL1 i * ∑ a : Fin (r + 1),
          M1 a * (C0.tooth i).mulVec (veroneseHom r (t1 i) 1) a) =
          bL1 i * ∑ a : Fin (r + 1), M1 a *
            (aL1 i * (C0.tooth i).mulVec (veroneseHom r (t1 i) 1) a) := by
        congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by ring
      have hmul : bL1 i * (aL1 i * ∑ a : Fin (r + 1),
          M1 a * (C0.tooth i).mulVec (veroneseHom r (t1 i) 1) a) = 0 := heq.trans h
      exact (mul_eq_zero.mp
        ((mul_eq_zero.mp hmul).resolve_left (hspec i).2.2.2.1)).resolve_left (hspec i).2.2.1
    have hM2_q : ∀ i : Fin s,
        ∑ a : Fin (r + 1), M2 a * (C0.tooth i).mulVec (veroneseHom r (t2 i) 1) a = 0 := by
      intro i
      have h := hrow (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, 1)))))
      rw [show (fun d ↦ (rowVec (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, 1))))) d).eval 0) =
        (fun d ↦ (z2 i d).eval 0) from rfl, (hspec i).2.2.2.2.2.2.2.2.2.2.2,
        evalQuadric_of_vanish_Λ Q hΛ h11 h22] at h
      simp only [Pi.add_apply, Pi.smul_apply, embedΛ_last_castSucc, embedΛ_last,
        embedΛ_castSucc_castSucc, smul_eq_mul, mul_zero, zero_mul, zero_add, add_zero,
        mul_one, mul_add, Finset.sum_add_distrib] at h
      have hsum_e0 : ∑ a : Fin (r + 1), M2 a *
          (bL2 i * (Pi.single (M := fun _ : Fin (r + 1) ↦ k) (0 : Fin (r + 1)) (1 : k)) a) =
          0 := by
        rw [Finset.sum_eq_single (0 : Fin (r + 1))]
        · simp [hM2_0]
        · intro a _ ha; simp [Pi.single_eq_of_ne ha]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      change bL2 i * (∑ a : Fin (r + 1), M2 a *
          (aL2 i * (C0.tooth i).mulVec (veroneseHom r (t2 i) 1) a)) +
        bL2 i * (∑ a : Fin (r + 1), M2 a *
          (bL2 i * (Pi.single (M := fun _ : Fin (r + 1) ↦ k) (0 : Fin (r + 1)) (1 : k)) a)) = 0
        at h
      rw [hsum_e0, mul_zero, add_zero] at h
      have heq : bL2 i * (aL2 i * ∑ a : Fin (r + 1),
          M2 a * (C0.tooth i).mulVec (veroneseHom r (t2 i) 1) a) =
          bL2 i * ∑ a : Fin (r + 1), M2 a *
            (aL2 i * (C0.tooth i).mulVec (veroneseHom r (t2 i) 1) a) := by
        congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by ring
      have hmul : bL2 i * (aL2 i * ∑ a : Fin (r + 1),
          M2 a * (C0.tooth i).mulVec (veroneseHom r (t2 i) 1) a) = 0 := heq.trans h
      exact (mul_eq_zero.mp
        ((mul_eq_zero.mp hmul).resolve_left (hspec i).2.2.2.2.2.1)).resolve_left
          (hspec i).2.2.2.2.1
    -- From `Glast(0)` samples, obtain `C c1 * φ1 M1 + C c2 * φ2 M2 + C (b * c1 * c2) * PΛ = 0`.
    have hGlast0_van : ∀ u v : k,
        evalQuadric Q ((Glast.map (Polynomial.eval 0)).mulVec (veroneseHom (r + 2) u v)) = 0 := by
      refine evalQuadric_curve_eq_zero_of_samples (Glast.map (Polynomial.eval 0)) Q ptsBig
        hptsBig_inj fun n ↦ ?_
      have hn := hrow (Sum.inr (Sum.inr (Sum.inr (Sum.inr n))))
      have hv : (fun d ↦ (rowVec (Sum.inr (Sum.inr (Sum.inr (Sum.inr n)))) d).eval 0) =
          (Glast.map (Polynomial.eval 0)).mulVec (veroneseHom (r + 2) (ptsBig n) 1) := by
        simpa [rowVec, Glast, ptsBig] using
          (eval_mulVec_poly Glast (veroneseHom (r + 2) (Polynomial.C (ptsBig n)) 1) 0).trans
            (by congr 1; rw [eval_veroneseHom_poly]; simp [ptsBig])
      rwa [hv] at hn
    let M1sub : K1 := ⟨M1, hM1_r⟩
    let M2sub : K2 := ⟨M2, hM2_0⟩
    have hpoly_rel :
        Polynomial.C c1 * φ1 M1sub + Polynomial.C c2 * φ2 M2sub +
          Polynomial.C (b * c1 * c2) * PΛ = 0 := by
      let F : k[X] := PΛ * (Polynomial.X - Polynomial.C α1) * (Polynomial.X - Polynomial.C α2) *
        (Polynomial.X - Polynomial.C β1)
      have hF_ne : F ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero hPΛ_ne ?_) ?_) ?_ <;>
          exact Polynomial.X_sub_C_ne_zero _
      let R : k[X] :=
        Polynomial.C c1 * φ1 M1sub + Polynomial.C c2 * φ2 M2sub + Polynomial.C (b * c1 * c2) * PΛ
      have hFR_eval : ∀ T : k, (F * R).eval T = 0 := fun T ↦ by
        have h1 := stepTwo_glast_eval_factor Q hΛ h11 h22 hM1_r hM2_0 T
        exact h1.symm.trans (hGlast0_van T 1)
      have hFR0 : F * R = 0 := Polynomial.funext fun T ↦ by simpa using hFR_eval T
      exact (mul_eq_zero.mp hFR0).resolve_left hF_ne
    -- Deduce `M1sub ∈ W1`, `M2sub ∈ U.comap φ2`, hence `M2 = 0`, `b = 0`, `M1 = 0`, `Q = 0`.
    have hM1_W1 : M1sub ∈ W1 := by
      change M1 ∈ LinearMap.ker evMat1.mulVecLin
      rw [LinearMap.mem_ker]
      ext j
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · simp only [evMat1, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
          Matrix.of_apply, Fin.cons_zero, Pi.zero_apply]
        rw [Finset.sum_eq_single (Fin.last r)]
        · simp [er, hM1_r]
        · intro a _ ha; simp [er, Pi.single_eq_of_ne ha]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · simpa [evMat1, Matrix.mulVec, dotProduct, mul_comm] using hM1_q i
    have hM2_Z : M2sub ∈ U.comap φ2 := by
      change φ2 M2sub ∈ U
      have hφ2_eq : φ2 M2sub = (-c1 / c2) • φ1 M1sub + (-b * c1) • PΛ := by
        have h0 : Polynomial.C c2 * φ2 M2sub =
            Polynomial.C (-c1) * φ1 M1sub + Polynomial.C (-b * c1 * c2) * PΛ := by
          have hrel := hpoly_rel
          simp only [map_neg, map_mul] at hrel ⊢
          linear_combination hrel
        have h1 := congrArg (Polynomial.C c2⁻¹ * ·) h0
        simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc2_ne, map_one, one_mul,
          mul_add] at h1
        rw [h1]
        simp only [Polynomial.smul_eq_C_mul]
        congr 1 <;> congr 1 <;> field_simp [hc2_ne]
      rw [hφ2_eq]
      exact Submodule.add_mem U
        (Submodule.smul_mem U _ (Submodule.mem_sup_left ⟨M1sub, hM1_W1, rfl⟩))
        (Submodule.smul_mem U _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self PΛ)))
    have hM2_0' : M2 = 0 := by
      have hmem : toDual M2 ∈ Zdual := ⟨M2sub, hM2_Z, rfl⟩
      have h0 : toDual M2 = 0 := ht2_ann (toDual M2) hmem (fun i ↦ hM2_q i)
      exact htoDual_inj (h0.trans (map_zero toDual).symm)
    have hM2sub0 : M2sub = 0 := Subtype.ext hM2_0'
    rw [hM2sub0, map_zero, mul_zero, add_zero] at hpoly_rel
    have hφ1_eq : φ1 M1sub = (-b * c2) • PΛ := by
      have h0 : Polynomial.C c1 * φ1 M1sub = Polynomial.C (-b * c1 * c2) * PΛ := by
        have hrel := hpoly_rel
        simp only [map_neg, map_mul] at hrel ⊢
        linear_combination hrel
      have h1 := congrArg (Polynomial.C c1⁻¹ * ·) h0
      simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc1_ne, map_one, one_mul] at h1
      rw [h1, Polynomial.smul_eq_C_mul]
      congr 2; field_simp [hc1_ne]
    obtain ⟨hM1sub0, hbc2⟩ := hφ1_disj M1sub (-b * c2) hφ1_eq
    have hM1_0' : M1 = 0 := congrArg Subtype.val hM1sub0
    have hb0 : b = 0 := neg_eq_zero.mp ((mul_eq_zero.mp hbc2).resolve_right hc2_ne)
    ext p
    induction p using Sym2.ind with
    | _ x y =>
      refine Fin.lastCases ?_ (fun x1 ↦ ?_) x
      · refine Fin.lastCases h22 (fun y1 ↦ ?_) y
        refine Fin.lastCases (by rw [Sym2.eq_swap]; exact hb0) (fun a ↦ ?_) y1
        rw [Sym2.eq_swap]; exact congrFun hM2_0' a
      · refine Fin.lastCases ?_ (fun a ↦ ?_) x1
        · refine Fin.lastCases hb0 (fun y1 ↦ ?_) y
          refine Fin.lastCases h11 (fun a ↦ ?_) y1
          rw [Sym2.eq_swap]; exact congrFun hM1_0' a
        · refine Fin.lastCases (congrFun hM2_0' a) (fun y1 ↦ ?_) y
          refine Fin.lastCases (congrFun hM1_0' a) (fun b' ↦ hΛ a b') y1
  exact ⟨t1, t2, G, z1, z2, ht12, ht1, ht2, fun i ↦ (hspec i).1,
    fun i ↦ (hspec i).2.2.2.2.2.2.1, fun i ↦ (hspec i).2.2.2.2.2.2.2.2.1,
    fun i ↦ (hspec i).2.2.2.2.2.2.2.2.2.2.1, hker0⟩

end StepTwoEvaluation

end AlgebraicGeometry
