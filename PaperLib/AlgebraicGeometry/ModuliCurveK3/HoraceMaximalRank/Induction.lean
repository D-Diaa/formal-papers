module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.HoraceQuadricRank.OneHyperplaneLift
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.HoraceQuadricRank.PreComb

import PaperLib.AlgebraicGeometry.ModuliCurveK3.HoraceMaximalRank.StepTwoEval
import PaperLib.AlgebraicGeometry.ModuliCurveK3.HoraceOneHyperplane.LastTooth
import PaperLib.AlgebraicGeometry.ModuliCurveK3.HoraceOneHyperplane.StepOdd
import PaperLib.AlgebraicGeometry.ModuliCurveK3.HoraceOneHyperplane.StepOne
import Mathlib.Tactic.LinearCombination

/-!
# Maximal Quadric Rank Induction for Rational Combs

Completes the Horace induction for rational combs (`PreComb k r s`):

1. `exists_preComb_step_two`: Case 2 (`r → r + 2`, `s → s + 1`, `2 * s = r`) using
   two-hyperplane Horace (`horaceSpineTwo`, `horaceLiftToothTwo`, `stepTwoGlast`, and
   `exists_stepTwo_eval_ker_zero`).
2. `exists_preComb_excess`: duplicating tooth `0` when `s` exceeds `(r + 1) / 2`.
3. `exists_preComb_maximalQuadricRank`: for every `2 ≤ r` and `1 ≤ s`, there exists
   `C : PreComb k r s` with `Module.finrank k C.quadricKer ≤ r.choose 2 - s * (r - 1)`.

## Main declarations

* `AlgebraicGeometry.exists_preComb_step_two`: Case 2 (`r → r + 2`, `s → s + 1`, `2 * s = r`)
  two-hyperplane Horace step preserving `quadricKer = 0`.
* `AlgebraicGeometry.exists_preComb_excess`: duplicating tooth `0` to increase `s` while
  preserving `quadricKer = 0`.
* `AlgebraicGeometry.exists_preComb_maximalQuadricRank`: maximal quadric rank for rational combs
  in all degrees `r ≥ 2` and genera `s ≥ 1`.
-/

public section

open scoped Polynomial

namespace AlgebraicGeometry

open PaperLib.AlgebraicGeometry (PreComb eval_mulVec_poly eval_veroneseHom_poly
  exists_preComb_r_eq_two)

section MaximalRankInduction

private theorem choose_two_sub_eq_zero {r s : ℕ} (h : r ≤ 2 * s) :
    r.choose 2 - s * (r - 1) = 0 := by
  have h1 : 2 * r.choose 2 = r * (r - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd
  have h2 : r * (r - 1) ≤ 2 * (s * (r - 1)) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right (r - 1) h
  omega

/-- **Case 2 of Horace induction** (`r → r + 2`, `s → s + 1`, with `2 * s = r`):
lifts a `PreComb k r s` with injective quadric map (`quadricKer = 0`) to a
`PreComb k (r + 2) (s + 1)` with `quadricKer = 0`. -/
theorem exists_preComb_step_two {k : Type*} [Field k] [CharZero k] {r s : ℕ}
    (hr : 2 ≤ r) (h2s : 2 * s = r)
    (C : PreComb k r s) (hC : Module.finrank k C.quadricKer = 0) :
    ∃ C' : PreComb k (r + 2) (s + 1), Module.finrank k C'.quadricKer = 0 := by
  classical
  obtain ⟨C0, hC0_sp, hC0_ker_eq⟩ := C.exists_shiftSpine_ne_zero
  have hC0_bot : C0.quadricKer = ⊥ := Submodule.finrank_eq_zero.mp (hC0_ker_eq.trans hC)
  obtain ⟨t1, t2, G, z1, z2, ht12, ht1, ht2, hG_det, hG_hits, hz1_eq, hz2_eq, hker0⟩ :=
    exists_stepTwo_eval_ker_zero hr h2s C0 hC0_sp hC0_bot
  let slast := stepTwoSlast k r
  let alast := stepTwoAlast k r
  let Elast := stepTwoElast k r
  let wlast := stepTwoWlast k r
  let Glast := stepTwoGlast k r
  let g₀ := horaceSpineTwo k r
  let ptsSmall : Fin (2 * r + 1) → k := fun n ↦ (n.val : k) + 2
  let ptsBig : Fin (2 * r + 5) → k := fun n ↦ (n.val : k)
  let rowVec := stepTwoRowVec k r s G z1 z2
  let M := stepTwoEvalMat k r s G z1 z2
  obtain ⟨hElast0_det, _, _, _, _, _, _, hw0_ne, hGlast_det⟩ := stepTwo_lastTooth_props k r
  -- Step 6: Choose generic `ε ≠ 0` avoiding bad polynomials and build `C'`.
  have hElast_det : Elast.det ≠ 0 := by
    intro h0; apply hElast0_det
    have hdet : (Elast.map (Polynomial.eval (0 : k))).det = Elast.det.eval 0 :=
      (RingHom.map_det (Polynomial.evalRingHom (0 : k)) Elast).symm
    rw [hdet, h0, Polynomial.eval_zero]
  have hwlast_ne : ∀ j : Fin (r + 3), wlast j ≠ 0 := fun j h0 ↦
    hw0_ne j (by change (wlast j).eval 0 = 0; rw [h0, Polynomial.eval_zero])
  have hlin_ne : ∀ (a : k), a ≠ 0 →
      ∀ b : k, Polynomial.C a * Polynomial.X - Polynomial.C b ≠ 0 := fun a ha b h0 ↦ by
    have hc := congrArg (fun p : k[X] ↦ p.coeff 1) h0
    simp [ha] at hc
  have hquad_ne : ∀ (a : k), Polynomial.C a * Polynomial.X ^ 2 - 1 ≠ 0 := fun a h0 ↦ by
    have hv := congrArg (Polynomial.eval 0) h0
    simp at hv
  let P_sp_old : k[X] :=
    ∏ i : Fin s, ∏ j : Fin (r + 2),
      (Polynomial.C (2 * C0.spinePt i j) * Polynomial.X - 1) *
      (Polynomial.C (2 : k) * Polynomial.X - Polynomial.C (C0.spinePt i j))
  let P_sp_last : k[X] :=
    ∏ m : Fin r,
      (Polynomial.C (2 * slast m) * Polynomial.X - 1) *
      (Polynomial.C (3 * slast m) * Polynomial.X - 1) *
      (Polynomial.C (2 : k) * Polynomial.X - Polynomial.C (slast m)) *
      (Polynomial.C (3 : k) * Polynomial.X - Polynomial.C (slast m))
  let P_quad : k[X] :=
    (Polynomial.C (4 : k) * Polynomial.X ^ 2 - 1) *
    (Polynomial.C (6 : k) * Polynomial.X ^ 2 - 1) *
    (Polynomial.C (9 : k) * Polynomial.X ^ 2 - 1)
  let Pbad : k[X] :=
    Polynomial.X * g₀.det * Elast.det * Glast.det *
      (∏ i : Fin s, (G i).det) * (∏ j : Fin (r + 3), wlast j) *
      P_sp_old * P_sp_last * P_quad
  have hPbad_ne : Pbad ≠ 0 := by
    have h2ne : (2 : k) ≠ 0 := by norm_num
    have h3ne : (3 : k) ≠ 0 := by norm_num
    have h1 : P_sp_old ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ mul_ne_zero
        (by simpa [map_one] using hlin_ne (2 * C0.spinePt i j) (mul_ne_zero h2ne (hC0_sp i j)) 1)
        (hlin_ne 2 h2ne (C0.spinePt i j))
    have h2 : P_sp_last ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ ↦
      mul_ne_zero (mul_ne_zero (mul_ne_zero
        (by simpa [map_one] using
          hlin_ne (2 * slast m) (mul_ne_zero h2ne (stepTwoSlast_ne_zero m)) 1)
        (by simpa [map_one] using
          hlin_ne (3 * slast m) (mul_ne_zero h3ne (stepTwoSlast_ne_zero m)) 1))
        (hlin_ne 2 h2ne (slast m)))
        (hlin_ne 3 h3ne (slast m))
    have h3 : P_quad ≠ 0 := mul_ne_zero (mul_ne_zero (hquad_ne 4) (hquad_ne 6)) (hquad_ne 9)
    have hG_ne : (∏ i : Fin s, (G i).det) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ hG_det i
    have hw_ne : (∏ j : Fin (r + 3), wlast j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ hwlast_ne j
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero (horaceSpineTwo_det_ne_zero k r))
        hElast_det) hGlast_det) hG_ne) hw_ne) h1) h2) h3
  obtain ⟨ε, hPbadε, hkerε⟩ := exists_param_finrank_ker_le M hPbad_ne
  simp only [Pbad, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod,
    mul_ne_zero_iff] at hPbadε
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hε0, hg0_det_p⟩, hElast_det_p⟩, hGlast_det_p⟩, hG_det_p⟩,
    hwlast_p⟩, hPsp_old_p⟩, hPsp_last_p⟩, hPquad_p⟩ := hPbadε
  let g0ε : Matrix (Fin (r + 3)) (Fin (r + 3)) k := g₀.map (Polynomial.eval ε)
  have hg0ε_det : g0ε.det ≠ 0 := by
    have hd : g0ε.det = g₀.det.eval ε := (RingHom.map_det (Polynomial.evalRingHom ε) g₀).symm
    rwa [hd]
  have hg0ε_inv : g0ε⁻¹ * g0ε = 1 :=
    Matrix.nonsing_inv_mul g0ε (isUnit_iff_ne_zero.mpr hg0ε_det)
  have hElastε_det : (Elast.map (Polynomial.eval ε)).det ≠ 0 := by
    have hd : (Elast.map (Polynomial.eval ε)).det = Elast.det.eval ε :=
      (RingHom.map_det (Polynomial.evalRingHom ε) Elast).symm
    rwa [hd]
  have hGlastε_det : (Glast.map (Polynomial.eval ε)).det ≠ 0 := by
    have hd : (Glast.map (Polynomial.eval ε)).det = Glast.det.eval ε :=
      (RingHom.map_det (Polynomial.evalRingHom ε) Glast).symm
    rwa [hd]
  have hGε_det : ∀ i : Fin s, ((G i).map (Polynomial.eval ε)).det ≠ 0 := fun i ↦ by
    have h := (Finset.prod_ne_zero_iff.mp hG_det_p) i (Finset.mem_univ i)
    have hd : ((G i).map (Polynomial.eval ε)).det = (G i).det.eval ε :=
      (RingHom.map_det (Polynomial.evalRingHom ε) (G i)).symm
    rwa [hd]
  have hwlastε_ne : ∀ j : Fin (r + 3), (wlast j).eval ε ≠ 0 := fun j ↦
    (Finset.prod_ne_zero_iff.mp hwlast_p) j (Finset.mem_univ j)
  have h2ε_ne : 2 * ε ≠ 0 := mul_ne_zero (by norm_num) hε0
  have h3ε_ne : 3 * ε ≠ 0 := mul_ne_zero (by norm_num) hε0
  simp only [P_quad, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, mul_ne_zero_iff] at hPquad_p
  obtain ⟨⟨hq4, hq6⟩, hq9⟩ := hPquad_p
  have h2inv_ne_2 : (2 * ε)⁻¹ ≠ 2 * ε := fun h ↦ hq4 (by
    have h1 := congrArg (2 * ε * ·) h
    rw [mul_inv_cancel₀ h2ε_ne] at h1; linear_combination -h1)
  have h2inv_ne_3 : (2 * ε)⁻¹ ≠ 3 * ε := fun h ↦ hq6 (by
    have h1 := congrArg (2 * ε * ·) h
    rw [mul_inv_cancel₀ h2ε_ne] at h1; linear_combination -h1)
  have h3inv_ne_2 : (3 * ε)⁻¹ ≠ 2 * ε := fun h ↦ hq6 (by
    have h1 := congrArg (3 * ε * ·) h
    rw [mul_inv_cancel₀ h3ε_ne] at h1; linear_combination -h1)
  have h3inv_ne_3 : (3 * ε)⁻¹ ≠ 3 * ε := fun h ↦ hq9 (by
    have h1 := congrArg (3 * ε * ·) h
    rw [mul_inv_cancel₀ h3ε_ne] at h1; linear_combination -h1)
  have h2inv_ne_3inv : (2 * ε)⁻¹ ≠ (3 * ε)⁻¹ := fun h ↦ by
    have h1 : 2 * ε = 3 * ε := inv_injective h
    have : (1 : k) * ε = 0 := by linear_combination -h1
    exact hε0 (by simpa using this)
  have h2_ne_3 : 2 * ε ≠ 3 * ε := fun h ↦ by
    have : (1 : k) * ε = 0 := by linear_combination -h
    exact hε0 (by simpa using this)
  simp only [P_sp_old, Polynomial.eval_prod] at hPsp_old_p
  simp only [P_sp_last, Polynomial.eval_prod] at hPsp_last_p
  have hsp_old_ne1 : ∀ (i : Fin s) (j : Fin (r + 2)), C0.spinePt i j ≠ (2 * ε)⁻¹ := by
    intro i j h
    have hp := (Finset.prod_ne_zero_iff.mp
      ((Finset.prod_ne_zero_iff.mp hPsp_old_p) i (Finset.mem_univ i))) j (Finset.mem_univ j)
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, mul_ne_zero_iff] at hp
    apply hp.1
    rw [h]; field_simp [hε0]; ring
  have hsp_old_ne2 : ∀ (i : Fin s) (j : Fin (r + 2)), C0.spinePt i j ≠ 2 * ε := by
    intro i j h
    have hp := (Finset.prod_ne_zero_iff.mp
      ((Finset.prod_ne_zero_iff.mp hPsp_old_p) i (Finset.mem_univ i))) j (Finset.mem_univ j)
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, mul_ne_zero_iff] at hp
    exact hp.2 (by rw [h]; ring)
  have hsp_last_ne : ∀ m : Fin r,
      slast m ≠ (2 * ε)⁻¹ ∧ slast m ≠ (3 * ε)⁻¹ ∧
        slast m ≠ 2 * ε ∧ slast m ≠ 3 * ε := by
    intro m
    have hp := (Finset.prod_ne_zero_iff.mp hPsp_last_p) m (Finset.mem_univ m)
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, mul_ne_zero_iff] at hp
    refine ⟨fun h ↦ hp.1.1.1 (by rw [h]; field_simp [hε0]; ring),
      fun h ↦ hp.1.1.2 (by rw [h]; field_simp [hε0]; ring),
      fun h ↦ hp.1.2 (by rw [h]; ring),
      fun h ↦ hp.2 (by rw [h]; ring)⟩
  -- Assemble `C' : PreComb k (r + 2) (s + 1)`
  let Glastε : Matrix (Fin (r + 3)) (Fin (r + 3)) k := Glast.map (Polynomial.eval ε)
  have hGlastε_map : Glastε =
      lagrangeCurveMat (r + 2) (Elast.map (Polynomial.eval ε))
        (fun j ↦ (wlast j).eval ε) alast :=
    stepTwoGlast_map_eval r ε
  let tooth' : Fin (s + 1) → Matrix (Fin (r + 3)) (Fin (r + 3)) k :=
    Fin.snoc (fun i : Fin s ↦ g0ε⁻¹ * (G i).map (Polynomial.eval ε)) (g0ε⁻¹ * Glastε)
  let tp' : Fin (s + 1) → Fin (r + 3) → k :=
    Fin.snoc (fun i : Fin s ↦
      embedΛ (fun m : Fin (r + 1) ↦ (C0.toothParam i m - t1 i) / (t2 i - t1 i)) 0 1) alast
  let spLast : Fin (r + 4) → k :=
    Fin.snoc (embedΛ (Fin.snoc slast (2 * ε)⁻¹) (3 * ε)⁻¹ (2 * ε)) (3 * ε)
  have hspLast_inj : Function.Injective spLast := by
    have h1 : Function.Injective (Fin.snoc slast (2 * ε)⁻¹) :=
      snoc_of_injective stepTwoSlast_injective (fun m ↦ (hsp_last_ne m).1)
    have h2 : Function.Injective (Fin.snoc (Fin.snoc slast (2 * ε)⁻¹) (3 * ε)⁻¹) :=
      snoc_of_injective h1 (Fin.lastCases (by simpa using h2inv_ne_3inv)
        (fun m ↦ by simpa using (hsp_last_ne m).2.1))
    have h3 : Function.Injective
        (Fin.snoc (Fin.snoc (Fin.snoc slast (2 * ε)⁻¹) (3 * ε)⁻¹) (2 * ε)) :=
      snoc_of_injective h2 (Fin.lastCases (by simpa using h3inv_ne_2)
        (Fin.lastCases (by simpa using h2inv_ne_2) (fun m ↦ by simpa using (hsp_last_ne m).2.2.1)))
    exact snoc_of_injective h3 (Fin.lastCases (by simpa using h2_ne_3)
      (Fin.lastCases (by simpa using h3inv_ne_3)
        (Fin.lastCases (by simpa using h2inv_ne_3) (fun m ↦ by simpa using (hsp_last_ne m).2.2.2))))
  let spinePt' : Fin (s + 1) → Fin (r + 4) → k :=
    Fin.snoc (fun i : Fin s ↦
      Fin.snoc (embedΛ (fun m : Fin (r + 1) ↦ C0.spinePt i m.castSucc) (2 * ε)⁻¹ (2 * ε))
        (C0.spinePt i (Fin.last (r + 1)))) spLast
  let C' : PreComb k (r + 2) (s + 1) :=
    { tooth := tooth'
      tooth_det_ne_zero := fun i ↦ by
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [tooth', Fin.snoc_last, Matrix.det_mul, Matrix.det_nonsing_inv,
            Ring.inverse_eq_inv']
          exact mul_ne_zero (inv_ne_zero hg0ε_det) hGlastε_det
        · simp only [tooth', Fin.snoc_castSucc, Matrix.det_mul, Matrix.det_nonsing_inv,
            Ring.inverse_eq_inv']
          exact mul_ne_zero (inv_ne_zero hg0ε_det) (hGε_det j)
      spinePt := spinePt'
      spinePt_injective := fun i ↦ by
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [spinePt', Fin.snoc_last]
          exact hspLast_inj
        · simp only [spinePt', Fin.snoc_castSucc]
          exact embedΛ_spinePt_injective (C0.spinePt_injective j)
            h2inv_ne_2 (hsp_old_ne1 j) (hsp_old_ne2 j)
      toothParam := tp'
      toothParam_injective := fun i ↦ by
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [tp', Fin.snoc_last]
          exact stepTwoAlast_injective
        · simp only [tp', Fin.snoc_castSucc]
          exact embedΛ_tp_injective (C0.toothParam_injective j) (ht12 j) (ht1 j) (ht2 j)
      hits_finite := fun i m ↦ by
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [tooth', tp', spinePt', Fin.snoc_last]
          rw [← Matrix.mulVec_mulVec, hGlastε_map, lagrangeCurveMat_at_param]
          have hfac : ∀ n : Fin (r + 3),
              (wlast n).eval ε *
                ∏ j ∈ Finset.univ.erase n, (alast n - alast j) ≠ 0 := fun n ↦
            mul_ne_zero (hwlastε_ne n) (Finset.prod_ne_zero_iff.mpr fun j hj ↦
              sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hj).1 (stepTwoAlast_injective h).symm)
          refine Fin.lastCases ?_ (fun m1 ↦ ?_) m
          · refine ⟨((wlast (Fin.last (r + 2))).eval ε *
                ∏ j ∈ Finset.univ.erase (Fin.last (r + 2)),
                  (alast (Fin.last (r + 2)) - alast j)) * ε⁻¹,
              mul_ne_zero (hfac _) (inv_ne_zero hε0), ?_⟩
            simp only [spLast, Fin.snoc_castSucc, embedΛ_last]
            rw [stepTwoElast_map_col_last r ε, horaceLinePtTwo2_eval_eq hε0, Matrix.mulVec_smul,
              Matrix.mulVec_smul, Matrix.mulVec_mulVec, hg0ε_inv, Matrix.one_mulVec, smul_smul]
          · refine Fin.lastCases ?_ (fun m2 ↦ ?_) m1
            · refine ⟨((wlast (Fin.last (r + 1)).castSucc).eval ε *
                  ∏ j ∈ Finset.univ.erase (Fin.last (r + 1)).castSucc,
                    (alast (Fin.last (r + 1)).castSucc - alast j)) *
                  (ε⁻¹ * (3 * ε) ^ (r + 2)),
                mul_ne_zero (hfac _)
                  (mul_ne_zero (inv_ne_zero hε0) (pow_ne_zero _ h3ε_ne)), ?_⟩
              simp only [spLast, Fin.snoc_castSucc, embedΛ_last_castSucc]
              rw [stepTwoElast_map_col_r1 r ε,
                horaceLinePtTwo1_eval_eq hε0 (by norm_num : (3 : k) ≠ 0),
                Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hg0ε_inv,
                Matrix.one_mulVec, smul_smul]
            · refine Fin.lastCases ?_ (fun l ↦ ?_) m2
              · refine ⟨((wlast (Fin.last r).castSucc.castSucc).eval ε *
                    ∏ j ∈ Finset.univ.erase (Fin.last r).castSucc.castSucc,
                      (alast (Fin.last r).castSucc.castSucc - alast j)) *
                    (ε⁻¹ * (2 * ε) ^ (r + 2)),
                  mul_ne_zero (hfac _)
                    (mul_ne_zero (inv_ne_zero hε0) (pow_ne_zero _ h2ε_ne)), ?_⟩
                simp only [spLast, Fin.snoc_castSucc, embedΛ_castSucc_castSucc, Fin.snoc_last]
                rw [stepTwoElast_map_col_r r ε,
                  horaceLinePtTwo1_eval_eq hε0 (by norm_num : (2 : k) ≠ 0),
                  Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hg0ε_inv,
                  Matrix.one_mulVec, smul_smul]
              · refine ⟨((wlast l.castSucc.castSucc.castSucc).eval ε *
                    ∏ j ∈ Finset.univ.erase l.castSucc.castSucc.castSucc,
                      (alast l.castSucc.castSucc.castSucc - alast j)) * (slast l)⁻¹,
                  mul_ne_zero (hfac _) (inv_ne_zero (stepTwoSlast_ne_zero l)), ?_⟩
                simp only [spLast, Fin.snoc_castSucc, embedΛ_castSucc_castSucc]
                rw [stepTwoElast_map_col_m r ε l, Matrix.mulVec_smul, Matrix.mulVec_smul,
                  Matrix.mulVec_mulVec, hg0ε_inv, Matrix.one_mulVec, smul_smul]
        · have hhi := hG_hits j ε (hGε_det j)
          refine Fin.lastCases ?_ (fun m1 ↦ ?_) m
          · obtain ⟨c, hc, heq⟩ := hhi.2.2.1
            refine ⟨c * ε⁻¹, mul_ne_zero hc (inv_ne_zero hε0), ?_⟩
            simp only [tooth', tp', spinePt', Fin.snoc_castSucc, embedΛ_last]
            rw [← Matrix.mulVec_mulVec, heq, Matrix.mulVec_smul, horaceLinePtTwo2_eval_eq hε0,
              Matrix.mulVec_smul, Matrix.mulVec_mulVec, hg0ε_inv, Matrix.one_mulVec, smul_smul]
          · refine Fin.lastCases ?_ (fun l ↦ ?_) m1
            · obtain ⟨c, hc, heq⟩ := hhi.2.1
              refine ⟨c * (ε⁻¹ * (2 * ε) ^ (r + 2)),
                mul_ne_zero hc (mul_ne_zero (inv_ne_zero hε0) (pow_ne_zero _ h2ε_ne)), ?_⟩
              simp only [tooth', tp', spinePt', Fin.snoc_castSucc, embedΛ_last_castSucc]
              rw [← Matrix.mulVec_mulVec, heq, Matrix.mulVec_smul,
                horaceLinePtTwo1_eval_eq hε0 (by norm_num : (2 : k) ≠ 0),
                Matrix.mulVec_smul, Matrix.mulVec_mulVec, hg0ε_inv, Matrix.one_mulVec, smul_smul]
            · obtain ⟨c, hc, heq⟩ := hhi.1 l
              refine ⟨c, hc, ?_⟩
              simp only [tooth', tp', spinePt', Fin.snoc_castSucc, embedΛ_castSucc_castSucc]
              rw [← Matrix.mulVec_mulVec, heq, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
                hg0ε_inv, Matrix.one_mulVec]
      hits_inf := fun i ↦ by
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · refine ⟨(Elast.map (Polynomial.eval ε)).det * ε⁻¹,
            mul_ne_zero hElastε_det (inv_ne_zero hε0), ?_⟩
          simp only [tooth', spinePt', spLast, Fin.snoc_last]
          rw [← Matrix.mulVec_mulVec, hGlastε_map, lagrangeCurveMat_at_inf]
          have hev : (Elast.map (Polynomial.eval ε)).mulVec (fun m ↦ (wlast m).eval ε) =
              (Elast.map (Polynomial.eval ε)).det •
                (fun d ↦ (horaceLinePtTwo2 k r 3 d).eval ε) := by
            have h := congrArg (fun v : Fin (r + 3) → k[X] ↦ fun d ↦ (v d).eval ε)
              (stepTwoElast_mulVec_wlast (k := k) r)
            have hL := eval_mulVec_poly Elast wlast ε
            have hdet : Elast.det.eval ε = (Elast.map (Polynomial.eval ε)).det :=
              RingHom.map_det (Polynomial.evalRingHom ε) Elast
            have hR : (fun d ↦ ((Elast.det • horaceLinePtTwo2 k r 3) d).eval ε) =
                (Elast.map (Polynomial.eval ε)).det •
                  (fun d ↦ (horaceLinePtTwo2 k r 3 d).eval ε) := by
              ext d; simp [Pi.smul_apply, smul_eq_mul, Polynomial.eval_mul, hdet]
            exact hL.symm.trans (h.trans hR)
          rw [hev, horaceLinePtTwo2_eval_eq hε0, Matrix.mulVec_smul, Matrix.mulVec_smul,
            Matrix.mulVec_mulVec, hg0ε_inv, Matrix.one_mulVec, smul_smul]
        · obtain ⟨c, hc, heq⟩ := (hG_hits j ε (hGε_det j)).2.2.2
          refine ⟨c, hc, ?_⟩
          simp only [tooth', spinePt', Fin.snoc_castSucc, Fin.snoc_last]
          rw [← Matrix.mulVec_mulVec, heq, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
            hg0ε_inv, Matrix.one_mulVec] }
  refine ⟨C', Nat.eq_zero_of_le_zero ?_⟩
  let e := pullbackQuadricEquiv g0ε⁻¹
    (by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hg0ε_det)
  have hsub : Submodule.map e.toLinearMap C'.quadricKer ≤
      LinearMap.ker (M.map (Polynomial.eval ε)).mulVecLin := by
    rintro _ ⟨Q, hQ, rfl⟩
    change Q ∈ C'.quadricKer at hQ
    rw [PreComb.mem_quadricKer_iff] at hQ
    rw [LinearMap.mem_ker]
    ext idx
    change (M.map (Polynomial.eval ε)).mulVec (e Q) idx = 0
    dsimp only [M]
    rw [stepTwoEvalMat_def]
    have hmul : ((Matrix.of fun i p ↦ quadricEvalVec (rowVec i) p).map (Polynomial.eval ε)).mulVec
        (e Q) idx = evalQuadric (e Q) (fun d ↦ (rowVec idx d).eval ε) := by
      rw [evalQuadric_eq_dotProduct, Matrix.mulVec, dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have h := quadricEvalVec_map (Polynomial.evalRingHom ε) (rowVec idx) p
      change (quadricEvalVec (rowVec idx) p).eval ε =
        quadricEvalVec (fun d ↦ (rowVec idx d).eval ε) p at h
      simp only [Matrix.map_apply, Matrix.of_apply, h]
    rw [hmul]
    simp only [e, pullbackQuadricEquiv_apply, evalQuadric_pullbackQuadric]
    rcases idx with n | j | ⟨i, n⟩ | ⟨i, b⟩ | n
    · have hv : (fun d ↦ (rowVec (Sum.inl n) d).eval ε) =
          g0ε.mulVec (veroneseHom (r + 2) 1 (ptsSmall n)) := by
        simpa [rowVec, g0ε, g₀, ptsSmall] using
          (eval_mulVec_poly g₀ (veroneseHom (r + 2) 1 (Polynomial.C (ptsSmall n))) ε).trans
            (by congr 1; rw [eval_veroneseHom_poly]; simp [ptsSmall])
      rw [hv, Matrix.mulVec_mulVec, hg0ε_inv, Matrix.one_mulVec]
      exact hQ.1 1 (ptsSmall n)
    · fin_cases j
      · change evalQuadric Q
            (g0ε⁻¹.mulVec (fun d ↦ (rowVec (Sum.inr (Sum.inl 0)) d).eval ε)) = 0
        have h1 : (fun d ↦ (rowVec (Sum.inr (Sum.inl 0)) d).eval ε) =
            (ε⁻¹ * (1 * ε) ^ (r + 2)) •
              g0ε.mulVec (veroneseHom (r + 2) 1 ((1 * ε)⁻¹)) := by
          simpa [rowVec, g0ε, g₀] using
            horaceLinePtTwo1_eval_eq (r := r) hε0 one_ne_zero
        rw [h1, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hg0ε_inv, Matrix.one_mulVec,
          evalQuadric_smul, hQ.1 1 ((1 * ε)⁻¹), mul_zero]
      · change evalQuadric Q
            (g0ε⁻¹.mulVec (fun d ↦ (rowVec (Sum.inr (Sum.inl 1)) d).eval ε)) = 0
        have h1 : (fun d ↦ (rowVec (Sum.inr (Sum.inl 1)) d).eval ε) =
            (ε⁻¹ * (2 * ε) ^ (r + 2)) •
              g0ε.mulVec (veroneseHom (r + 2) 1 ((2 * ε)⁻¹)) := by
          simpa [rowVec, g0ε, g₀] using
            horaceLinePtTwo1_eval_eq (r := r) hε0 (by norm_num : (2 : k) ≠ 0)
        rw [h1, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hg0ε_inv, Matrix.one_mulVec,
          evalQuadric_smul, hQ.1 1 ((2 * ε)⁻¹), mul_zero]
      · change evalQuadric Q
            (g0ε⁻¹.mulVec (fun d ↦ (rowVec (Sum.inr (Sum.inl 2)) d).eval ε)) = 0
        have h1 : (fun d ↦ (rowVec (Sum.inr (Sum.inl 2)) d).eval ε) =
            ε⁻¹ • g0ε.mulVec (veroneseHom (r + 2) 1 (1 * ε)) := by
          simpa [rowVec, g0ε, g₀] using
            horaceLinePtTwo2_eval_eq (r := r) (d := (1 : k)) hε0
        rw [h1, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hg0ε_inv, Matrix.one_mulVec,
          evalQuadric_smul, hQ.1 1 (1 * ε), mul_zero]
      · change evalQuadric Q
            (g0ε⁻¹.mulVec (fun d ↦ (rowVec (Sum.inr (Sum.inl 3)) d).eval ε)) = 0
        have h1 : (fun d ↦ (rowVec (Sum.inr (Sum.inl 3)) d).eval ε) =
            ε⁻¹ • g0ε.mulVec (veroneseHom (r + 2) 1 (2 * ε)) := by
          simpa [rowVec, g0ε, g₀] using
            horaceLinePtTwo2_eval_eq (r := r) (d := (2 : k)) hε0
        rw [h1, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hg0ε_inv, Matrix.one_mulVec,
          evalQuadric_smul, hQ.1 1 (2 * ε), mul_zero]
    · have hv : (fun d ↦ (rowVec (Sum.inr (Sum.inr (Sum.inl (i, n)))) d).eval ε) =
          ((G i).map (Polynomial.eval ε)).mulVec (veroneseHom (r + 2) (ptsSmall n) 1) := by
        simpa [rowVec, ptsSmall] using
          (eval_mulVec_poly (G i) (veroneseHom (r + 2) (Polynomial.C (ptsSmall n)) 1) ε).trans
            (by congr 1; rw [eval_veroneseHom_poly]; simp [ptsSmall])
      rw [hv, Matrix.mulVec_mulVec]
      simpa [C', tooth'] using hQ.2 i.castSucc (ptsSmall n) 1
    · fin_cases b
      · simp only [rowVec, stepTwoRowVec_def, Fin.zero_eta, Fin.val_zero, ↓reduceIte]
        have h := congrArg (fun v : Fin (r + 3) → k[X] ↦ fun d ↦ (v d).eval ε) (hz1_eq i)
        have hv : ε • (fun d ↦ (z1 i d).eval ε) =
            ((G i).map (Polynomial.eval ε)).mulVec (veroneseHom (r + 2) ε 1) := by
          have hR : (fun d ↦ ((G i).mulVec
              (veroneseHom (r + 2) Polynomial.X 1) d).eval ε) =
              ((G i).map (Polynomial.eval ε)).mulVec (veroneseHom (r + 2) ε 1) := by
            rw [eval_mulVec_poly, eval_veroneseHom_poly]; simp
          ext d
          have hd := congrFun (h.trans hR) d
          simpa [Pi.smul_apply, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_X] using hd
        have h2 : ε ^ 2 * evalQuadric Q (g0ε⁻¹.mulVec (fun d ↦ (z1 i d).eval ε)) = 0 := by
          rw [← evalQuadric_smul, ← Matrix.mulVec_smul, hv, Matrix.mulVec_mulVec]
          simpa [C', tooth'] using hQ.2 i.castSucc ε 1
        exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 hε0)
      · simp only [rowVec, stepTwoRowVec_def, Fin.mk_one, Fin.val_one, one_ne_zero, ↓reduceIte]
        have h := congrArg (fun v : Fin (r + 3) → k[X] ↦ fun d ↦ (v d).eval ε) (hz2_eq i)
        have hv : ε • (fun d ↦ (z2 i d).eval ε) =
            ((G i).map (Polynomial.eval ε)).mulVec (veroneseHom (r + 2) (1 + ε) 1) := by
          have hR : (fun d ↦ ((G i).mulVec
              (veroneseHom (r + 2) (1 + Polynomial.X) 1) d).eval ε) =
              ((G i).map (Polynomial.eval ε)).mulVec (veroneseHom (r + 2) (1 + ε) 1) := by
            rw [eval_mulVec_poly, eval_veroneseHom_poly]; simp
          ext d
          have hd := congrFun (h.trans hR) d
          simpa [Pi.smul_apply, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_X] using hd
        have h2 : ε ^ 2 * evalQuadric Q (g0ε⁻¹.mulVec (fun d ↦ (z2 i d).eval ε)) = 0 := by
          rw [← evalQuadric_smul, ← Matrix.mulVec_smul, hv, Matrix.mulVec_mulVec]
          simpa [C', tooth'] using hQ.2 i.castSucc (1 + ε) 1
        exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 hε0)
    · have hv : (fun d ↦ (rowVec (Sum.inr (Sum.inr (Sum.inr (Sum.inr n)))) d).eval ε) =
          Glastε.mulVec (veroneseHom (r + 2) (ptsBig n) 1) := by
        simpa [rowVec, Glastε, Glast, ptsBig] using
          (eval_mulVec_poly Glast (veroneseHom (r + 2) (Polynomial.C (ptsBig n)) 1) ε).trans
            (by congr 1; rw [eval_veroneseHom_poly]; simp [ptsBig])
      rw [hv, Matrix.mulVec_mulVec]
      simpa [C', tooth'] using hQ.2 (Fin.last s) (ptsBig n) 1
  calc
    Module.finrank k C'.quadricKer
        = Module.finrank k (Submodule.map e.toLinearMap C'.quadricKer) :=
          (LinearEquiv.finrank_map_eq e _).symm
    _ ≤ Module.finrank k (LinearMap.ker (M.map (Polynomial.eval ε)).mulVecLin) :=
          Submodule.finrank_mono hsub
    _ ≤ Module.finrank k (LinearMap.ker (M.map (Polynomial.eval 0)).mulVecLin) := hkerε
    _ = 0 := hker0

/-- When `1 ≤ s₀ ≤ s` and a `PreComb k r s₀` already has injective quadric restriction
(`quadricKer = 0`), duplicating tooth `0` produces a `PreComb k r s` with `quadricKer = 0`. -/
theorem exists_preComb_excess {k : Type*} [Field k] {r s₀ s : ℕ}
    (hs₀ : 1 ≤ s₀) (hle : s₀ ≤ s)
    (C : PreComb k r s₀) (hC : Module.finrank k C.quadricKer = 0) :
    ∃ C' : PreComb k r s, Module.finrank k C'.quadricKer = 0 := by
  let idx : Fin s → Fin s₀ := fun i ↦
    if h : i.val < s₀ then ⟨i.val, h⟩ else ⟨0, by omega⟩
  let C' : PreComb k r s :=
    { tooth := fun i ↦ C.tooth (idx i)
      tooth_det_ne_zero := fun i ↦ C.tooth_det_ne_zero (idx i)
      spinePt := fun i ↦ C.spinePt (idx i)
      spinePt_injective := fun i ↦ C.spinePt_injective (idx i)
      toothParam := fun i ↦ C.toothParam (idx i)
      toothParam_injective := fun i ↦ C.toothParam_injective (idx i)
      hits_finite := fun i ↦ C.hits_finite (idx i)
      hits_inf := fun i ↦ C.hits_inf (idx i) }
  refine ⟨C', Nat.eq_zero_of_le_zero ?_⟩
  have hsub : C'.quadricKer ≤ C.quadricKer := by
    intro Q hQ
    rw [PreComb.mem_quadricKer_iff] at hQ ⊢
    refine ⟨hQ.1, fun j ↦ ?_⟩
    have hj : idx ⟨j.val, lt_of_lt_of_le j.isLt hle⟩ = j := by
      simp only [idx, j.isLt, ↓reduceDIte]
    simpa [C', hj] using hQ.2 ⟨j.val, lt_of_lt_of_le j.isLt hle⟩
  exact (Submodule.finrank_mono hsub).trans (le_of_eq hC)

/-- **Maximal quadric rank for rational combs in all `(r, s)` with `2 ≤ r` and `1 ≤ s`**:
there exists `C : PreComb k r s` whose space of vanishing quadrics has dimension at most
`r.choose 2 - s * (r - 1)`. -/
theorem exists_preComb_maximalQuadricRank {k : Type*} [Field k] [CharZero k] {r s : ℕ}
    (hr : 2 ≤ r) (hs : 1 ≤ s) :
    ∃ C : PreComb k r s,
      Module.finrank k C.quadricKer ≤ r.choose 2 - s * (r - 1) := by
  induction r using Nat.strongRecOn generalizing s with
  | ind r ih =>
    by_cases hr2 : r = 2
    · subst hr2
      obtain ⟨C, hC⟩ := exists_preComb_r_eq_two (k := k) hs
      exact ⟨C, by rw [hC]; simp⟩
    · by_cases h1 : 2 * s ≤ r - 1
      · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        obtain ⟨C, hC⟩ := ih r' (by omega) (by omega) hs
        exact exists_preComb_step_one (by omega) (by omega) C hC
      · by_cases h2 : 2 * s = r
        · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
          obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
          obtain ⟨C, hC⟩ := ih r' (by omega) (by omega) (s := s') (by omega)
          have hC0 : Module.finrank k C.quadricKer = 0 := by
            have hz := choose_two_sub_eq_zero (r := r') (s := s') (by omega)
            omega
          obtain ⟨C', hC'⟩ := exists_preComb_step_two (by omega) (by omega) C hC0
          exact ⟨C', by omega⟩
        · by_cases h3 : 2 * s = r + 1
          · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
            obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
            obtain ⟨C, hC⟩ := ih r' (by omega) (by omega) (s := s') (by omega)
            have hC0 : Module.finrank k C.quadricKer = 0 := by
              have hz := choose_two_sub_eq_zero (r := r') (s := s') (by omega)
              omega
            obtain ⟨C', hC'⟩ := exists_preComb_step_odd C hC0
            exact ⟨C', by omega⟩
          · let s0 : ℕ := (r + 1) / 2
            have hs0_ge : 1 ≤ s0 := by omega
            have hs0_le : s0 ≤ s := by omega
            have hex0 : ∃ C0 : PreComb k r s0, Module.finrank k C0.quadricKer = 0 := by
              by_cases he : 2 * s0 = r
              · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
                obtain ⟨s', hs'⟩ : ∃ s', s0 = s' + 1 := ⟨s0 - 1, by omega⟩
                rw [hs']
                obtain ⟨C, hC⟩ := ih r' (by omega) (by omega) (s := s') (by omega)
                have hC0 : Module.finrank k C.quadricKer = 0 := by
                  have hz := choose_two_sub_eq_zero (r := r') (s := s') (by omega)
                  omega
                exact exists_preComb_step_two (by omega) (by omega) C hC0
              · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
                obtain ⟨s', hs'⟩ : ∃ s', s0 = s' + 1 := ⟨s0 - 1, by omega⟩
                rw [hs']
                obtain ⟨C, hC⟩ := ih r' (by omega) (by omega) (s := s') (by omega)
                have hC0 : Module.finrank k C.quadricKer = 0 := by
                  have hz := choose_two_sub_eq_zero (r := r') (s := s') (by omega)
                  omega
                exact exists_preComb_step_odd C hC0
            obtain ⟨C0, hC0⟩ := hex0
            obtain ⟨C', hC'⟩ := exists_preComb_excess hs0_ge hs0_le C0 hC0
            exact ⟨C', by omega⟩

end MaximalRankInduction

end AlgebraicGeometry
