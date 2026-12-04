module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.HoraceQuadricRank.OneHyperplaneLift
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.HoraceQuadricRank.PreComb

import PaperLib.AlgebraicGeometry.ModuliCurveK3.HoraceOneHyperplane.LastTooth
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.LinearCombination

/-!
# Case 2 One-Hyperplane Horace Odd Step (`r → r + 1`, `s → s + 1`)

Proves `exists_preComb_step_odd`: given a rational comb `PreComb k r s` with `quadricKer = ⊥`,
constructs a lifted comb `PreComb k (r + 1) (s + 1)` with `quadricKer = ⊥` by adjoining the
Lagrange last tooth `stepOddGlast` and specializing via one-hyperplane Horace degeneration.

## Main declarations

* `AlgebraicGeometry.exists_preComb_step_odd`: Case 2 (`r → r + 1`, `s → s + 1`) one-hyperplane
  Horace odd step preserving `quadricKer = ⊥`.
-/

public section

open scoped BigOperators Polynomial

namespace AlgebraicGeometry

open PaperLib.AlgebraicGeometry (PreComb eval_mulVec_poly eval_veroneseHom_poly)

section OneHyperplaneStepOdd

/-- **Case 2 of Horace induction** (`r → r + 1`, `s → s + 1`): lifts any `PreComb k r s` with
`finrank k C.quadricKer = 0` to a `PreComb k (r + 1) (s + 1)` with
`finrank k C'.quadricKer = 0`. -/
theorem exists_preComb_step_odd {k : Type*} [Field k] [CharZero k] {r s : ℕ}
    (C : PreComb k r s) (hC : Module.finrank k C.quadricKer = 0) :
    ∃ C' : PreComb k (r + 1) (s + 1), Module.finrank k C'.quadricKer = 0 := by
  classical
  -- Step 1: Pick any `tq i ∉ range (C.toothParam i)` and lift the first `s` teeth.
  let tq : Fin s → k := fun i ↦
    Classical.choose (Infinite.exists_notMem_finset (Finset.univ.image (C.toothParam i)))
  have htq : ∀ (i : Fin s) (m : Fin (r + 1)), C.toothParam i m ≠ tq i := fun i m h ↦
    Classical.choose_spec (Infinite.exists_notMem_finset (Finset.univ.image (C.toothParam i)))
      (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, h⟩)
  have hlift := fun i : Fin s ↦ horaceLiftToothOne C i (tq i) (htq i)
  let G : Fin s → Matrix (Fin (r + 2)) (Fin (r + 2)) k[X] := fun i ↦ (hlift i).choose
  have hspec := fun i : Fin s ↦
    (hlift i).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  -- Step 2: Construct the `(s + 1)`-th tooth `Glast(X)`.
  let g₀ := horaceSpineOne k r
  let slast : Fin (r + 1) → k := fun m ↦ (m.val : k)
  have hslast_inj : Function.Injective slast := fun a b h ↦ by
    dsimp only [slast] at h; exact Fin.ext (Nat.cast_injective h)
  let Elast := stepOddElast k r
  let wlast := stepOddWlast k r
  let alast : Fin (r + 2) → k := fun m ↦ (m.val : k)
  have halast_inj : Function.Injective alast := fun a b h ↦ by
    dsimp only [alast] at h; exact Fin.ext (Nat.cast_injective h)
  let Glast := stepOddGlast k r
  let V : Matrix (Fin (r + 1)) (Fin (r + 1)) k :=
    Matrix.of fun d m ↦ veroneseHom r 1 (slast m) d
  let Elast0 : Matrix (Fin (r + 2)) (Fin (r + 2)) k := Elast.map (Polynomial.eval 0)
  let wlast0 : Fin (r + 2) → k := fun m ↦ (wlast m).eval 0
  obtain ⟨hV_det, hxlast0, hElast0_lastRow, hwlast0_ne, _, hGlast_det⟩ :=
    stepOdd_lastTooth_props (k := k) r
  have hEwlast : Elast.mulVec wlast = Elast.det • horaceLinePtOne k r 3 :=
    stepOddElast_mulVec_stepOddWlast k r
  have hGlast0_map : Glast.map (Polynomial.eval 0) =
      lagrangeCurveMat (r + 1) Elast0 wlast0 alast :=
    stepOddGlast_map k r 0
  -- Step 3: Stack sample rows into `M(X)` and show `ker M(0) = ⊥`.
  let pts : Fin (2 * r + 3) → k := fun n ↦ (n.val : k) + 1
  have hpts_inj : Function.Injective pts := fun a b h ↦ by
    dsimp only [pts] at h; exact Fin.ext (Nat.cast_injective (add_right_cancel h))
  have hpts_ne : ∀ n, pts n ≠ 0 := fun n ↦ by
    simp only [pts]; exact_mod_cast Nat.succ_ne_zero n.val
  let ptsSmall : Fin (2 * r + 1) → k := fun n ↦ pts ⟨n.val, by omega⟩
  have hptsSmall_inj : Function.Injective ptsSmall := fun a b h ↦
    Fin.ext (congrArg (Fin.val : Fin (2 * r + 3) → ℕ) (hpts_inj h))
  let rowVec : (Fin (2 * r + 1) ⊕ Fin 1 ⊕ (Fin s × Fin (2 * r + 1)) ⊕ Fin (2 * r + 3)) →
      Fin (r + 2) → k[X] := fun idx ↦
    match idx with
    | Sum.inl n => g₀.mulVec (veroneseHom (r + 1) 1 (Polynomial.C (ptsSmall n)))
    | Sum.inr (Sum.inl _) => horaceLinePtOne k r 1
    | Sum.inr (Sum.inr (Sum.inl (i, n))) =>
        (G i).mulVec (veroneseHom (r + 1) (Polynomial.C (ptsSmall n)) 1)
    | Sum.inr (Sum.inr (Sum.inr n)) =>
        Glast.mulVec (veroneseHom (r + 1) (Polynomial.C (pts n)) 1)
  let M : Matrix (Fin (2 * r + 1) ⊕ Fin 1 ⊕ (Fin s × Fin (2 * r + 1)) ⊕ Fin (2 * r + 3))
      (Sym2 (Fin (r + 2))) k[X] :=
    Matrix.of fun idx p ↦ quadricEvalVec (rowVec idx) p
  have hker0 : Module.finrank k (LinearMap.ker (M.map (Polynomial.eval 0)).mulVecLin) = 0 := by
    rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
    intro Q hQ
    have hrow : ∀ idx, evalQuadric Q (fun d ↦ (rowVec idx d).eval 0) = 0 := by
      intro idx
      have h := congrFun (LinearMap.mem_ker.mp hQ) idx
      change ((Matrix.of fun i p ↦ quadricEvalVec (rowVec i) p).map (Polynomial.eval 0)).mulVec
        Q idx = 0 at h
      rwa [mulVec_quadricEvalMat_eval_one] at h
    let QH : Quadric k r := fun p ↦ Q (p.map Fin.castSucc)
    have hQH_mem : QH ∈ C.quadricKer := by
      rw [PreComb.mem_quadricKer_iff]
      refine ⟨fun u v ↦ ?_, fun i ↦ ?_⟩
      · have h0 := evalQuadric_curve_eq_zero_of_samples_snd 1 QH ptsSmall hptsSmall_inj
          (fun n ↦ ?_) u v
        · simpa only [Matrix.one_mulVec] using h0
        · have hn := hrow (Sum.inl n)
          have hv : (fun d ↦ (rowVec (Sum.inl n) d).eval 0) =
              Fin.snoc (veroneseHom r 1 (ptsSmall n)) 0 := by
            ext d
            have h := congrFun
              (horaceSpineOne_mulVec_veroneseHom r 1 (Polynomial.C (ptsSmall n))) d
            simp only [rowVec, g₀, h]
            refine Fin.lastCases (by simp) (fun l ↦ by simp [veroneseHom_apply]) d
          rw [hv, ← evalQuadric_resH_eq] at hn
          change evalQuadric QH (veroneseHom r 1 (ptsSmall n)) = 0 at hn
          simpa only [Matrix.one_mulVec] using hn
      · let Tshift : Matrix (Fin 2) (Fin 2) k := !![1, tq i; 0, 1]
        have hvan : ∀ u v : k,
            evalQuadric QH ((C.tooth i * symPowMat r Tshift).mulVec (veroneseHom r u v)) = 0 := by
          refine evalQuadric_curve_eq_zero_of_samples (C.tooth i * symPowMat r Tshift) QH
            ptsSmall hptsSmall_inj fun n ↦ ?_
          have hn := hrow (Sum.inr (Sum.inr (Sum.inl (i, n))))
          have hv : (fun d ↦ (rowVec (Sum.inr (Sum.inr (Sum.inl (i, n)))) d).eval 0) =
              ((G i).map (Polynomial.eval 0)).mulVec (veroneseHom (r + 1) (ptsSmall n) 1) := by
            simpa [rowVec] using
              (eval_mulVec_poly (G i) (veroneseHom (r + 1) (Polynomial.C (ptsSmall n)) 1) 0).trans
                (by rw [eval_veroneseHom_poly]; simp)
          rw [hv, (hspec i).2.2.2.2.2.1 (ptsSmall n) 1, evalQuadric_smul,
            ← evalQuadric_resH_eq] at hn
          have h0 := (mul_eq_zero.mp hn).resolve_left
            (pow_ne_zero 2 (mul_ne_zero (hspec i).2.1 (hpts_ne ⟨n.val, by omega⟩)))
          have hTm : (symPowMat r Tshift).mulVec (veroneseHom r (ptsSmall n) 1) =
              veroneseHom r (ptsSmall n + tq i * 1) 1 := by
            simpa [Tshift] using symPowMat_mulVec_veroneseHom r Tshift (ptsSmall n) 1
          simpa [← Matrix.mulVec_mulVec, hTm] using h0
        intro u v
        have h := hvan (u - tq i * v) v
        have hTm : (symPowMat r Tshift).mulVec (veroneseHom r (u - tq i * v) v) =
            veroneseHom r u v := by
          simpa [Tshift] using symPowMat_mulVec_veroneseHom r Tshift (u - tq i * v) v
        simpa [← Matrix.mulVec_mulVec, hTm] using h
    have hQH0 : QH = 0 := by
      have hbot : C.quadricKer = ⊥ := Submodule.finrank_eq_zero.mp hC
      rw [hbot, Submodule.mem_bot] at hQH_mem; exact hQH_mem
    have hH : ∀ a b : Fin (r + 1), Q s(a.castSucc, b.castSucc) = 0 := fun a b ↦
      congrFun hQH0 s(a, b)
    have hlast : Q s(Fin.last (r + 1), Fin.last (r + 1)) = 0 := by
      have h1 := hrow (Sum.inr (Sum.inl 0))
      have hv1 : (fun d ↦ (rowVec (Sum.inr (Sum.inl 0)) d).eval 0) = Fin.snoc 0 1 := by
        simpa [rowVec] using horaceLinePtOne_eval_zero r (1 : k)
      rw [hv1, evalQuadric_snoc_zero_one] at h1
      exact h1
    have hGlast_van : ∀ u v : k,
        evalQuadric Q ((Glast.map (Polynomial.eval 0)).mulVec (veroneseHom (r + 1) u v)) = 0 := by
      refine evalQuadric_curve_eq_zero_of_samples (Glast.map (Polynomial.eval 0)) Q pts hpts_inj
        fun n ↦ ?_
      have hn := hrow (Sum.inr (Sum.inr (Sum.inr n)))
      have hv : (fun d ↦ (rowVec (Sum.inr (Sum.inr (Sum.inr n))) d).eval 0) =
          (Glast.map (Polynomial.eval 0)).mulVec (veroneseHom (r + 1) (pts n) 1) := by
        simpa [rowVec] using
          (eval_mulVec_poly Glast (veroneseHom (r + 1) (Polynomial.C (pts n)) 1) 0).trans
            (by rw [eval_veroneseHom_poly]; simp)
      rwa [hv] at hn
    let Mvec : Fin (r + 1) → k := fun a ↦ Q s(a.castSucc, Fin.last (r + 1))
    let P_M : k[X] := ∑ a : Fin (r + 1), Polynomial.C (Mvec a) *
      ((Glast.map (Polynomial.eval 0)).map Polynomial.C).mulVec
        (veroneseHom (r + 1) Polynomial.X 1) a.castSucc
    have hPM_eval : ∀ t : k, P_M.eval t = ∑ a : Fin (r + 1), Mvec a *
        ((Glast.map (Polynomial.eval 0)).mulVec (veroneseHom (r + 1) t 1) a.castSucc) := by
      intro t
      change Polynomial.evalRingHom t P_M = _
      dsimp only [P_M]; rw [map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C]
      congr 1
      have hmv := congrFun (eval_mulVec_poly ((Glast.map (Polynomial.eval 0)).map Polynomial.C)
        (veroneseHom (r + 1) Polynomial.X 1) t) a.castSucc
      rw [eval_veroneseHom_poly, Polynomial.eval_X, Polynomial.eval_one] at hmv
      have hmat : ((Glast.map (Polynomial.eval 0)).map Polynomial.C).map (Polynomial.eval t) =
          Glast.map (Polynomial.eval 0) := by ext i j; simp
      rw [hmat] at hmv
      exact hmv
    have hPM_zero : P_M = 0 := by
      by_contra hPM_ne
      let Qfac : k[X] := P_M * ∏ l : Fin (r + 1), (Polynomial.X - Polynomial.C (alast l.castSucc))
      have hQfac_ne : Qfac ≠ 0 := mul_ne_zero hPM_ne
        (Finset.prod_ne_zero_iff.mpr fun l _ ↦ Polynomial.X_sub_C_ne_zero _)
      obtain ⟨t, ht⟩ := exists_eval_ne_zero_of_poly_ne_zero hQfac_ne
      simp only [Qfac, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at ht
      have hvan := hGlast_van t 1
      rw [evalQuadric_of_vanish_H Q hH hlast] at hvan
      have hlast_coord : ((Glast.map (Polynomial.eval 0)).mulVec (veroneseHom (r + 1) t 1))
          (Fin.last (r + 1)) ≠ 0 := by
        rw [hGlast0_map, lagrangeCurveMat_mulVec_veroneseHom]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Elast0, Elast,
          hElast0_lastRow]
        rw [Finset.sum_eq_single (Fin.last (r + 1))]
        · simp only [↓reduceIte, mul_one]
          refine mul_ne_zero (hwlast0_ne (Fin.last (r + 1)))
            (Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_)
          have hne : j ≠ Fin.last (r + 1) := (Finset.mem_erase.mp hj).1
          have h := ht.2 (j.castPred hne) (Finset.mem_univ _)
          simpa [Fin.castSucc_castPred] using h
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact ht.1 (by rw [hPM_eval t]; exact (mul_eq_zero.mp hvan).resolve_left hlast_coord)
    have hM_van : ∀ m : Fin (r + 1), ∑ a : Fin (r + 1), V a m * Mvec a = 0 := by
      intro m
      have h0 := congrArg (Polynomial.eval (alast m.castSucc)) hPM_zero
      rw [Polynomial.eval_zero, hPM_eval, hGlast0_map, lagrangeCurveMat_at_param] at h0
      have hfac_ne : wlast0 m.castSucc *
          ∏ l ∈ Finset.univ.erase m.castSucc, (alast m.castSucc - alast l) ≠ 0 :=
        mul_ne_zero (hwlast0_ne m.castSucc) (Finset.prod_ne_zero_iff.mpr fun l hl ↦
          sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hl).1 (halast_inj h).symm)
      have hsum : (wlast0 m.castSucc *
          ∏ l ∈ Finset.univ.erase m.castSucc, (alast m.castSucc - alast l)) *
          ∑ a : Fin (r + 1), V a m * Mvec a = 0 := by
        rw [Finset.mul_sum, ← h0]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hcol : Elast0.col m.castSucc a.castSucc = V a m := by
          have hx := congrFun (hxlast0 m) a.castSucc
          simpa [Elast0, Elast, V, slast, Matrix.col_apply] using hx
        rw [Pi.smul_apply, smul_eq_mul, hcol]; ring
      exact (mul_eq_zero.mp hsum).resolve_left hfac_ne
    have hM0 : Mvec = 0 := by
      have hV' : V.transpose.det ≠ 0 := by rwa [Matrix.det_transpose]
      exact Matrix.eq_zero_of_mulVec_eq_zero hV' (funext fun m ↦ by
        simpa [Matrix.mulVec, dotProduct] using hM_van m)
    ext p
    induction p using Sym2.ind with
    | _ x y =>
      refine Fin.lastCases ?_ (fun a ↦ ?_) x
      · refine Fin.lastCases hlast (fun b ↦ ?_) y
        rw [Sym2.eq_swap]; exact congrFun hM0 b
      · refine Fin.lastCases (congrFun hM0 a) (fun b ↦ hH a b) y
  -- Step 4: Pick generic `ε : k` by `exists_param_finrank_ker_le`.
  let q : k[X] := Polynomial.X * (∏ i : Fin s, (G i).det) * Glast.det *
    (∏ p : Fin s × Fin (r + 2), (1 - Polynomial.C (2 * C.spinePt p.1 p.2) * Polynomial.X)) *
    (∏ m : Fin (r + 1), (1 - Polynomial.C (2 * slast m) * Polynomial.X) *
      (1 - Polynomial.C (3 * slast m) * Polynomial.X))
  have hq_ne : q ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero Polynomial.X_ne_zero ?_) hGlast_det) ?_) ?_
    · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hspec i).1
    · refine Finset.prod_ne_zero_iff.mpr fun p _ h0 ↦ ?_
      have := congrArg (Polynomial.eval 0) h0; simp at this
    · refine Finset.prod_ne_zero_iff.mpr fun m _ ↦ mul_ne_zero ?_ ?_
      · intro h0; have := congrArg (Polynomial.eval 0) h0; simp at this
      · intro h0; have := congrArg (Polynomial.eval 0) h0; simp at this
  obtain ⟨ε, hqε, hkerε⟩ := exists_param_finrank_ker_le M hq_ne
  simp only [q, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_C, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hqε
  obtain ⟨⟨⟨⟨hε0, hGε_det⟩, hGlastε_det⟩, hspε_ne⟩, hslastε_ne⟩ := hqε
  let g0ε : Matrix (Fin (r + 2)) (Fin (r + 2)) k := g₀.map (Polynomial.eval ε)
  have hg0ε_det : g0ε.det ≠ 0 := by
    have h := RingHom.map_det (Polynomial.evalRingHom ε) g₀
    change g₀.det.eval ε = g0ε.det at h
    rw [← h, show g₀.det = Polynomial.X from horaceSpineOne_det k r, Polynomial.eval_X]
    exact hε0
  have hg0ε_inv : g0ε⁻¹ * g0ε = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg0ε_det)
  have hGε_det' : ∀ i : Fin s, ((G i).map (Polynomial.eval ε)).det ≠ 0 := fun i ↦ by
    have h := RingHom.map_det (Polynomial.evalRingHom ε) (G i)
    change (G i).det.eval ε = ((G i).map (Polynomial.eval ε)).det at h
    rw [← h]
    exact hGε_det i (Finset.mem_univ i)
  have h2ε_ne : (2 : k) * ε ≠ 0 := mul_ne_zero (by norm_num) hε0
  have h3ε_ne : (3 : k) * ε ≠ 0 := mul_ne_zero (by norm_num) hε0
  let Glastε : Matrix (Fin (r + 2)) (Fin (r + 2)) k := Glast.map (Polynomial.eval ε)
  have hGlastε_det' : Glastε.det ≠ 0 := by
    have h := RingHom.map_det (Polynomial.evalRingHom ε) Glast
    change Glast.det.eval ε = Glastε.det at h
    rw [← h]
    exact hGlastε_det
  have hGlastε_map : Glastε =
      lagrangeCurveMat (r + 1) (Elast.map (Polynomial.eval ε))
        (fun m ↦ (wlast m).eval ε) alast :=
    stepOddGlast_map k r ε
  have hwlastε_ne : ∀ m : Fin (r + 2), (wlast m).eval ε ≠ 0 := by
    have h := hGlastε_det'
    rw [hGlastε_map, lagrangeCurveMat_def, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_diagonal] at h
    intro m hm; apply h
    rw [Finset.prod_eq_zero (Finset.mem_univ m) hm, mul_zero, zero_mul]
  have hElastε_det : (Elast.map (Polynomial.eval ε)).det ≠ 0 := by
    have h := hGlastε_det'
    rw [hGlastε_map, lagrangeCurveMat_def, Matrix.det_mul, Matrix.det_mul] at h
    exact left_ne_zero_of_mul (left_ne_zero_of_mul h)
  let tooth' : Fin (s + 1) → Matrix (Fin (r + 2)) (Fin (r + 2)) k :=
    Fin.snoc (fun i ↦ g0ε⁻¹ * (G i).map (Polynomial.eval ε)) (g0ε⁻¹ * Glastε)
  let spinePt' : Fin (s + 1) → Fin (r + 3) → k :=
    Fin.snoc
      (fun i ↦
        Fin.snoc (Fin.snoc (fun m : Fin (r + 1) ↦ C.spinePt i m.castSucc) ((2 * ε)⁻¹))
          (C.spinePt i (Fin.last (r + 1))))
      (Fin.snoc (Fin.snoc slast ((2 * ε)⁻¹)) ((3 * ε)⁻¹))
  let tp' : Fin (s + 1) → Fin (r + 2) → k :=
    Fin.snoc (fun i ↦ Fin.snoc (fun m ↦ C.toothParam i m - tq i) 0) alast
  have hsp_last_inj :
      Function.Injective (Fin.snoc (Fin.snoc slast ((2 * ε)⁻¹)) ((3 * ε)⁻¹)) := by
    have h23 : (2 * ε)⁻¹ ≠ (3 * ε)⁻¹ := fun h ↦ by
      have h1 : (2 : k) * ε = 3 * ε := inv_injective h
      have h2 : (1 : k) * ε = 0 := by linear_combination h1.symm
      exact hε0 (by simpa using h2)
    have hnot2 : ∀ m : Fin (r + 1), slast m ≠ (2 * ε)⁻¹ := fun m h ↦ by
      apply (hslastε_ne m (Finset.mem_univ m)).1; rw [h]; field_simp [h2ε_ne]; ring
    have hnot3 : ∀ m : Fin (r + 1), slast m ≠ (3 * ε)⁻¹ := fun m h ↦ by
      apply (hslastε_ne m (Finset.mem_univ m)).2; rw [h]; field_simp [h3ε_ne]; ring
    intro a b hab
    revert hab
    refine Fin.lastCases ?_ (fun a' ↦ ?_) a
    · refine Fin.lastCases (fun _ ↦ rfl) (fun b' ↦ ?_) b
      refine Fin.lastCases ?_ (fun l h ↦ ?_) b'
      · intro h; simp only [Fin.snoc_last, Fin.snoc_castSucc] at h; exact absurd h.symm h23
      · simp only [Fin.snoc_last, Fin.snoc_castSucc] at h; exact absurd h.symm (hnot3 l)
    · refine Fin.lastCases ?_ (fun b' ↦ ?_) b
      · refine Fin.lastCases ?_ (fun l h ↦ ?_) a'
        · intro h; simp only [Fin.snoc_last, Fin.snoc_castSucc] at h; exact absurd h h23
        · simp only [Fin.snoc_last, Fin.snoc_castSucc] at h; exact absurd h (hnot3 l)
      · refine Fin.lastCases ?_ (fun l₁ ↦ ?_) a'
        · refine Fin.lastCases (fun _ ↦ rfl) (fun l₂ h ↦ ?_) b'
          simp only [Fin.snoc_castSucc, Fin.snoc_last] at h; exact absurd h.symm (hnot2 l₂)
        · refine Fin.lastCases ?_ (fun l₂ h ↦ ?_) b'
          · intro h; simp only [Fin.snoc_castSucc, Fin.snoc_last] at h; exact absurd h (hnot2 l₁)
          · simp only [Fin.snoc_castSucc] at h
            exact congrArg (Fin.castSucc ∘ Fin.castSucc) (hslast_inj h)
  let C' : PreComb k (r + 1) (s + 1) :=
    { tooth := tooth'
      tooth_det_ne_zero := fun i ↦ by
        refine Fin.lastCases ?_ ?_ i
        · simp only [tooth', Fin.snoc_last, Matrix.det_mul, Matrix.det_nonsing_inv,
            Ring.inverse_eq_inv']
          exact mul_ne_zero (inv_ne_zero hg0ε_det) hGlastε_det'
        · intro j
          simp only [tooth', Fin.snoc_castSucc, Matrix.det_mul, Matrix.det_nonsing_inv,
            Ring.inverse_eq_inv']
          exact mul_ne_zero (inv_ne_zero hg0ε_det) (hGε_det' j)
      spinePt := spinePt'
      spinePt_injective := fun i ↦ by
        refine Fin.lastCases (by simpa [spinePt'] using hsp_last_inj) (fun j ↦ ?_) i
        simpa [spinePt'] using snoc_spinePt_injective (C.spinePt_injective j) (fun l h ↦ by
          apply hspε_ne (j, l) (Finset.mem_univ _); rw [h]; field_simp [h2ε_ne]; ring)
      toothParam := tp'
      toothParam_injective := fun i ↦ by
        refine Fin.lastCases (by simpa [tp'] using halast_inj) (fun j ↦ ?_) i
        simpa [tp'] using snoc_shift_tp_injective (C.toothParam_injective j) (htq j)
      hits_finite := fun i m ↦ by
        refine Fin.lastCases ?_ ?_ i
        · simp only [tooth', tp', spinePt', Fin.snoc_last]
          rw [← Matrix.mulVec_mulVec, hGlastε_map, lagrangeCurveMat_at_param]
          have hfac : ∀ n : Fin (r + 2), (wlast n).eval ε *
              ∏ l ∈ Finset.univ.erase n, (alast n - alast l) ≠ 0 := fun n ↦
            mul_ne_zero (hwlastε_ne n) (Finset.prod_ne_zero_iff.mpr fun l hl ↦
              sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hl).1 (halast_inj h).symm)
          refine Fin.lastCases ?_ ?_ m
          · refine ⟨((wlast (Fin.last (r + 1))).eval ε *
                ∏ l ∈ Finset.univ.erase (Fin.last (r + 1)),
                  (alast (Fin.last (r + 1)) - alast l)) *
                (ε⁻¹ * (2 * ε) ^ (r + 1)),
              mul_ne_zero (hfac (Fin.last (r + 1)))
                (mul_ne_zero (inv_ne_zero hε0) (pow_ne_zero _ h2ε_ne)), ?_⟩
            have hcol : (Elast.map (Polynomial.eval ε)).col (Fin.last (r + 1)) =
                fun d ↦ (horaceLinePtOne k r 2 d).eval ε := by
              ext d; simp [Elast, Matrix.col_apply]
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            rw [hcol, horaceLinePtOne_eval_eq hε0 (by norm_num : (2 : k) ≠ 0),
              Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hg0ε_inv,
              Matrix.one_mulVec, smul_smul]
          · intro l
            refine ⟨(wlast l.castSucc).eval ε *
                ∏ j ∈ Finset.univ.erase l.castSucc, (alast l.castSucc - alast j),
              hfac l.castSucc, ?_⟩
            have hcol : (Elast.map (Polynomial.eval ε)).col l.castSucc =
                g0ε.mulVec (veroneseHom (r + 1) 1 (slast l)) := by
              have h : (fun d ↦ (g₀.mulVec
                  (veroneseHom (r + 1) 1 (Polynomial.C (slast l))) d).eval ε) =
                  g0ε.mulVec (veroneseHom (r + 1) 1 (slast l)) := by
                simpa [g0ε] using
                  (eval_mulVec_poly g₀ (veroneseHom (r + 1) 1 (Polynomial.C (slast l))) ε).trans
                    (by rw [eval_veroneseHom_poly]; simp)
              ext d; simpa [Elast, g₀, slast, Matrix.col_apply] using congrFun h d
            simp only [Fin.snoc_castSucc]
            rw [hcol, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hg0ε_inv, Matrix.one_mulVec]
        · intro j
          have hhi := (hspec j).2.2.2.2.1 ε (hGε_det' j)
          refine Fin.lastCases ?_ ?_ m
          · obtain ⟨c, hc, heq⟩ := hhi.2.1
            refine ⟨c * (ε⁻¹ * (2 * ε) ^ (r + 1)),
              mul_ne_zero hc (mul_ne_zero (inv_ne_zero hε0) (pow_ne_zero _ h2ε_ne)), ?_⟩
            simp only [tooth', tp', spinePt', Fin.snoc_castSucc, Fin.snoc_last]
            rw [← Matrix.mulVec_mulVec, heq, Matrix.mulVec_smul,
              horaceLinePtOne_eval_eq hε0 (by norm_num : (2 : k) ≠ 0),
              Matrix.mulVec_smul, Matrix.mulVec_mulVec, hg0ε_inv, Matrix.one_mulVec, smul_smul]
          · intro l
            obtain ⟨c, hc, heq⟩ := hhi.1 l
            refine ⟨c, hc, ?_⟩
            simp only [tooth', tp', spinePt', Fin.snoc_castSucc]
            rw [← Matrix.mulVec_mulVec, heq, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
              hg0ε_inv, Matrix.one_mulVec]
      hits_inf := fun i ↦ by
        refine Fin.lastCases ?_ ?_ i
        · refine ⟨(Elast.map (Polynomial.eval ε)).det * (ε⁻¹ * (3 * ε) ^ (r + 1)),
            mul_ne_zero hElastε_det (mul_ne_zero (inv_ne_zero hε0) (pow_ne_zero _ h3ε_ne)), ?_⟩
          simp only [tooth', spinePt', Fin.snoc_last]
          rw [← Matrix.mulVec_mulVec, hGlastε_map, lagrangeCurveMat_at_inf]
          have hev : (Elast.map (Polynomial.eval ε)).mulVec (fun m ↦ (wlast m).eval ε) =
              (Elast.map (Polynomial.eval ε)).det •
                (fun d ↦ (horaceLinePtOne k r 3 d).eval ε) := by
            have h := congrArg (fun v : Fin (r + 2) → k[X] ↦ fun d ↦ (v d).eval ε) hEwlast
            have hL := eval_mulVec_poly Elast wlast ε
            have hdet : Elast.det.eval ε = (Elast.map (Polynomial.eval ε)).det :=
              RingHom.map_det (Polynomial.evalRingHom ε) Elast
            have hR : (fun d ↦ ((Elast.det • horaceLinePtOne k r 3) d).eval ε) =
                (Elast.map (Polynomial.eval ε)).det •
                  (fun d ↦ (horaceLinePtOne k r 3 d).eval ε) := by
              ext d; simp [Pi.smul_apply, smul_eq_mul, Polynomial.eval_mul, hdet]
            rw [← hL, h, hR]
          rw [hev, horaceLinePtOne_eval_eq hε0 (by norm_num : (3 : k) ≠ 0),
            Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hg0ε_inv,
            Matrix.one_mulVec, smul_smul]
        · intro j
          obtain ⟨c, hc, heq⟩ := ((hspec j).2.2.2.2.1 ε (hGε_det' j)).2.2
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
    change ((Matrix.of fun i p ↦ quadricEvalVec (rowVec i) p).map (Polynomial.eval ε)).mulVec
      (e Q) idx = 0
    rw [mulVec_quadricEvalMat_eval_one]
    simp only [e, pullbackQuadricEquiv_apply, evalQuadric_pullbackQuadric]
    rcases idx with n | _ | ⟨i, n⟩ | n
    · have hv : (fun d ↦ (rowVec (Sum.inl n) d).eval ε) =
          g0ε.mulVec (veroneseHom (r + 1) 1 (ptsSmall n)) := by
        simpa [rowVec, g0ε] using
          (eval_mulVec_poly g₀ (veroneseHom (r + 1) 1 (Polynomial.C (ptsSmall n))) ε).trans
            (by rw [eval_veroneseHom_poly]; simp)
      rw [hv, Matrix.mulVec_mulVec, hg0ε_inv, Matrix.one_mulVec]
      exact hQ.1 1 (ptsSmall n)
    · have h := congrArg (fun v : Fin (r + 2) → k[X] ↦ fun d ↦ (v d).eval ε)
        (horaceLinePtOne_mul_X r (1 : k))
      have hv : ε • (fun d ↦ (horaceLinePtOne k r 1 d).eval ε) =
          g0ε.mulVec (veroneseHom (r + 1) (1 * ε) 1) := by
        have hR : (fun d ↦ (g₀.mulVec
            (veroneseHom (r + 1) (Polynomial.C (1 : k) * Polynomial.X) 1) d).eval ε) =
            g0ε.mulVec (veroneseHom (r + 1) (1 * ε) 1) := by
          rw [eval_mulVec_poly, eval_veroneseHom_poly]
          simp [g0ε]
        ext d
        have hd := congrFun (h.trans hR) d
        simpa [Pi.smul_apply, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_X] using hd
      have h2 : ε ^ 2 * evalQuadric Q
          (g0ε⁻¹.mulVec (fun d ↦ (horaceLinePtOne k r 1 d).eval ε)) = 0 := by
        rw [← evalQuadric_smul, ← Matrix.mulVec_smul, hv, Matrix.mulVec_mulVec, hg0ε_inv,
          Matrix.one_mulVec]
        exact hQ.1 (1 * ε) 1
      exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 hε0)
    · have hv : (fun d ↦ (rowVec (Sum.inr (Sum.inr (Sum.inl (i, n)))) d).eval ε) =
          ((G i).map (Polynomial.eval ε)).mulVec (veroneseHom (r + 1) (ptsSmall n) 1) := by
        simpa [rowVec] using
          (eval_mulVec_poly (G i) (veroneseHom (r + 1) (Polynomial.C (ptsSmall n)) 1) ε).trans
            (by rw [eval_veroneseHom_poly]; simp)
      rw [hv, Matrix.mulVec_mulVec]
      simpa [C', tooth'] using hQ.2 i.castSucc (ptsSmall n) 1
    · have hv : (fun d ↦ (rowVec (Sum.inr (Sum.inr (Sum.inr n))) d).eval ε) =
          Glastε.mulVec (veroneseHom (r + 1) (pts n) 1) := by
        simpa [rowVec, Glastε] using
          (eval_mulVec_poly Glast (veroneseHom (r + 1) (Polynomial.C (pts n)) 1) ε).trans
            (by rw [eval_veroneseHom_poly]; simp)
      rw [hv, Matrix.mulVec_mulVec]
      simpa [C', tooth'] using hQ.2 (Fin.last s) (pts n) 1
  calc
    Module.finrank k C'.quadricKer
        = Module.finrank k (Submodule.map e.toLinearMap C'.quadricKer) :=
          (LinearEquiv.finrank_map_eq e _).symm
    _ ≤ Module.finrank k (LinearMap.ker (M.map (Polynomial.eval ε)).mulVecLin) :=
          Submodule.finrank_mono hsub
    _ ≤ Module.finrank k (LinearMap.ker (M.map (Polynomial.eval 0)).mulVecLin) := hkerε
    _ = 0 := hker0

end OneHyperplaneStepOdd

end AlgebraicGeometry
