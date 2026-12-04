module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.HoraceQuadricRank.OneHyperplaneLift
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.HoraceQuadricRank.PreComb

import PaperLib.AlgebraicGeometry.ModuliCurveK3.HoraceOneHyperplane.LastTooth
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Case 1 One-Hyperplane Horace Inductive Step (`r → r + 1`, `2 * s ≤ r`)

Proves `exists_preComb_step_one`: given a rational comb `PreComb k r s` with `2 ≤ r`, `2 * s ≤ r`,
and `finrank k C.quadricKer ≤ r.choose 2 - s * (r - 1)`, constructs a lifted comb
`PreComb k (r + 1) s` with `finrank k C'.quadricKer ≤ (r + 1).choose 2 - s * r` via one-hyperplane
Horace specialization.

## Main declarations

* `AlgebraicGeometry.exists_preComb_step_one`: Case 1 (`r → r + 1`, `2 * s ≤ r`) one-hyperplane
  Horace inductive step for rational combs.
-/

public section

open scoped BigOperators Polynomial

namespace AlgebraicGeometry

open PaperLib.AlgebraicGeometry (PreComb eval_mulVec_poly eval_veroneseHom_poly
  exists_curve_params_linearIndependent)

section OneHyperplaneStepOne

/-- **Case 1 of Horace induction** (`r → r + 1` with `2 ≤ r` and `2 * s ≤ r`): lifts a
`PreComb k r s` satisfying `finrank k C.quadricKer ≤ r.choose 2 - s * (r - 1)` to a
`PreComb k (r + 1) s` satisfying `finrank k C'.quadricKer ≤ (r + 1).choose 2 - s * r`. -/
theorem exists_preComb_step_one {k : Type*} [Field k] [CharZero k] {r s : ℕ}
    (hr : 2 ≤ r) (h2s : 2 * s ≤ r)
    (C : PreComb k r s) (hC : Module.finrank k C.quadricKer ≤ r.choose 2 - s * (r - 1)) :
    ∃ C' : PreComb k (r + 1) s,
      Module.finrank k C'.quadricKer ≤ (r + 1).choose 2 - s * r := by
  classical
  -- Step 1: Choose `tq : Fin s → k` with `{e_r, q₀, ..., q_{s-1}}` linearly independent.
  let er : Fin (r + 1) → k := Pi.single (Fin.last r) 1
  have her_ne : er ≠ 0 := by intro h; simpa [er] using congrFun h (Fin.last r)
  obtain ⟨tq, htqS, hq_li⟩ := exists_curve_params_linearIndependent (by omega : s ≤ r)
    C.tooth C.tooth_det_ne_zero (fun i ↦ Finset.univ.image (C.toothParam i)) er her_ne
  have htq : ∀ (i : Fin s) (m : Fin (r + 1)), C.toothParam i m ≠ tq i := fun i m h ↦
    htqS i (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, h⟩)
  -- Step 2: Lift every tooth `i : Fin s` via `horaceLiftToothOne`.
  have hlift := fun i : Fin s ↦ horaceLiftToothOne C i (tq i) (htq i)
  let G : Fin s → Matrix (Fin (r + 2)) (Fin (r + 2)) k[X] := fun i ↦ (hlift i).choose
  let z : Fin s → Fin (r + 2) → k[X] := fun i ↦ (hlift i).choose_spec.choose
  let cD : Fin s → k := fun i ↦ (hlift i).choose_spec.choose_spec.choose
  let aL : Fin s → k := fun i ↦ (hlift i).choose_spec.choose_spec.choose_spec.choose
  let bL : Fin s → k := fun i ↦ (hlift i).choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hspec := fun i : Fin s ↦
    (hlift i).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  -- Step 3: Stack sample rows into a polynomial matrix `M`.
  let pts : Fin (2 * r + 1) → k := fun n ↦ (n.val : k) + 1
  have hpts_inj : Function.Injective pts := fun a b h ↦ by
    dsimp only [pts] at h; exact Fin.ext (Nat.cast_injective (add_right_cancel h))
  have hpts_ne : ∀ n, pts n ≠ 0 := fun n ↦ by
    simp only [pts]; exact_mod_cast Nat.succ_ne_zero n.val
  let g₀ := horaceSpineOne k r
  let rowVec : (Fin (2 * r + 1) ⊕ Fin 2 ⊕ (Fin s × Fin (2 * r + 1)) ⊕ Fin s) →
      Fin (r + 2) → k[X] := fun idx ↦
    match idx with
    | Sum.inl n => g₀.mulVec (veroneseHom (r + 1) 1 (Polynomial.C (pts n)))
    | Sum.inr (Sum.inl j) => horaceLinePtOne k r (if j = 0 then 1 else 2)
    | Sum.inr (Sum.inr (Sum.inl (i, n))) =>
        (G i).mulVec (veroneseHom (r + 1) (Polynomial.C (pts n)) 1)
    | Sum.inr (Sum.inr (Sum.inr i)) => z i
  let M : Matrix (Fin (2 * r + 1) ⊕ Fin 2 ⊕ (Fin s × Fin (2 * r + 1)) ⊕ Fin s)
      (Sym2 (Fin (r + 2))) k[X] :=
    Matrix.of fun idx p ↦ quadricEvalVec (rowVec idx) p
  -- Step 4: Bound `finrank k (ker M(0))`.
  have hker0 : Module.finrank k (LinearMap.ker (M.map (Polynomial.eval 0)).mulVecLin) ≤
      (r + 1).choose 2 - s * r := by
    let K0 := LinearMap.ker (M.map (Polynomial.eval 0)).mulVecLin
    let resH : Quadric k (r + 1) →ₗ[k] Quadric k r :=
      { toFun := fun Q p ↦ Q (p.map Fin.castSucc)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hK0_row : ∀ Q ∈ K0, ∀ idx, evalQuadric Q (fun d ↦ (rowVec idx d).eval 0) = 0 := by
      intro Q hQ idx
      have h := congrFun (LinearMap.mem_ker.mp hQ) idx
      change ((Matrix.of fun i p ↦ quadricEvalVec (rowVec i) p).map (Polynomial.eval 0)).mulVec
        Q idx = 0 at h
      rwa [mulVec_quadricEvalMat_eval_one] at h
    -- First show `resH` maps `K0` into `C.quadricKer`.
    have hres_le : Submodule.map resH K0 ≤ C.quadricKer := by
      rintro _ ⟨Q, hQ, rfl⟩
      rw [PreComb.mem_quadricKer_iff]
      refine ⟨fun u v ↦ ?_, fun i ↦ ?_⟩
      · have h0 := evalQuadric_curve_eq_zero_of_samples_snd 1 (resH Q) pts hpts_inj (fun n ↦ ?_)
          u v
        · simpa only [Matrix.one_mulVec] using h0
        · have hn := hK0_row Q hQ (Sum.inl n)
          have hv : (fun d ↦ (rowVec (Sum.inl n) d).eval 0) =
              Fin.snoc (veroneseHom r 1 (pts n)) 0 := by
            ext d
            have h := congrFun (horaceSpineOne_mulVec_veroneseHom r 1 (Polynomial.C (pts n))) d
            simp only [rowVec, g₀, h]
            refine Fin.lastCases (by simp) (fun l ↦ by simp [veroneseHom_apply]) d
          rw [hv, ← evalQuadric_resH_eq] at hn
          change evalQuadric (resH Q) (veroneseHom r 1 (pts n)) = 0 at hn
          simpa only [Matrix.one_mulVec] using hn
      · let Tshift : Matrix (Fin 2) (Fin 2) k := !![1, tq i; 0, 1]
        have hvan : ∀ u v : k, evalQuadric (resH Q)
            ((C.tooth i * symPowMat r Tshift).mulVec (veroneseHom r u v)) = 0 := by
          refine evalQuadric_curve_eq_zero_of_samples (C.tooth i * symPowMat r Tshift) (resH Q)
            pts hpts_inj fun n ↦ ?_
          have hn := hK0_row Q hQ (Sum.inr (Sum.inr (Sum.inl (i, n))))
          have hv : (fun d ↦ (rowVec (Sum.inr (Sum.inr (Sum.inl (i, n)))) d).eval 0) =
              ((G i).map (Polynomial.eval 0)).mulVec (veroneseHom (r + 1) (pts n) 1) := by
            simpa [rowVec] using
              (eval_mulVec_poly (G i) (veroneseHom (r + 1) (Polynomial.C (pts n)) 1) 0).trans
                (by rw [eval_veroneseHom_poly]; simp)
          rw [hv, (hspec i).2.2.2.2.2.1 (pts n) 1, evalQuadric_smul, ← evalQuadric_resH_eq] at hn
          have hmul_ne : cD i * pts n ≠ 0 := mul_ne_zero (hspec i).2.1 (hpts_ne n)
          have h0 : evalQuadric (resH Q)
              ((C.tooth i).mulVec (veroneseHom r (pts n + tq i * 1) 1)) = 0 :=
            (mul_eq_zero.mp hn).resolve_left (pow_ne_zero 2 hmul_ne)
          have hTm : (symPowMat r Tshift).mulVec (veroneseHom r (pts n) 1) =
              veroneseHom r (pts n + tq i * 1) 1 := by
            simpa [Tshift] using symPowMat_mulVec_veroneseHom r Tshift (pts n) 1
          simpa [← Matrix.mulVec_mulVec, hTm] using h0
        intro u v
        have h := hvan (u - tq i * v) v
        have hTm : (symPowMat r Tshift).mulVec (veroneseHom r (u - tq i * v) v) =
            veroneseHom r u v := by
          simpa [Tshift] using symPowMat_mulVec_veroneseHom r Tshift (u - tq i * v) v
        simpa [← Matrix.mulVec_mulVec, hTm] using h
    -- Second bound `finrank k (K0 ⊓ ker resH) ≤ r - s`.
    let K_ker : Submodule k (Quadric k (r + 1)) := K0 ⊓ LinearMap.ker resH
    let toLin : Quadric k (r + 1) →ₗ[k] (Fin (r + 1) → k) :=
      { toFun := fun Q a ↦ Q s(a.castSucc, Fin.last (r + 1))
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hK_ker_last : ∀ Q ∈ K_ker, Q s(Fin.last (r + 1), Fin.last (r + 1)) = 0 := by
      rintro Q ⟨hQ0, _⟩
      have h1 := hK0_row Q hQ0 (Sum.inr (Sum.inl 0))
      have hv1 : (fun d ↦ (rowVec (Sum.inr (Sum.inl 0)) d).eval 0) = Fin.snoc 0 1 := by
        simpa [rowVec] using horaceLinePtOne_eval_zero r (1 : k)
      rw [hv1, evalQuadric_snoc_zero_one] at h1
      exact h1
    have hK_ker_dim : Module.finrank k K_ker ≤ r - s := by
      let evMat : Matrix (Fin (s + 1)) (Fin (r + 1)) k :=
        Matrix.of fun j ↦
          Fin.cons (α := fun _ ↦ Fin (r + 1) → k) er
            (fun i ↦ (C.tooth i).mulVec (veroneseHom r (tq i) 1)) j
      have htoLin_inj : Function.Injective (toLin.domRestrict K_ker) := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        rintro ⟨Q, hQ0, hQH⟩ hto0
        apply Subtype.ext
        have hH : ∀ a b : Fin (r + 1), Q s(a.castSucc, b.castSucc) = 0 := fun a b ↦
          congrFun (LinearMap.mem_ker.mp hQH) s(a, b)
        have hlast := hK_ker_last Q ⟨hQ0, hQH⟩
        have hcross : ∀ a : Fin (r + 1), Q s(a.castSucc, Fin.last (r + 1)) = 0 := fun a ↦
          congrFun (LinearMap.mem_ker.mp hto0) a
        ext p
        induction p using Sym2.ind with
        | _ x y =>
          refine Fin.lastCases ?_ (fun a ↦ ?_) x
          · refine Fin.lastCases hlast (fun b ↦ ?_) y
            rw [Sym2.eq_swap]; exact hcross b
          · refine Fin.lastCases (hcross a) (fun b ↦ hH a b) y
      have htoLin_range : Submodule.map toLin K_ker ≤ LinearMap.ker evMat.mulVecLin := by
        rintro _ ⟨Q, ⟨hQ0, hQH⟩, rfl⟩
        rw [LinearMap.mem_ker]
        have hH : ∀ a b : Fin (r + 1), Q s(a.castSucc, b.castSucc) = 0 := fun a b ↦
          congrFun (LinearMap.mem_ker.mp hQH) s(a, b)
        have hlast := hK_ker_last Q ⟨hQ0, hQH⟩
        have her0 : ∑ a : Fin (r + 1), Q s(a.castSucc, Fin.last (r + 1)) * er a = 0 := by
          have h2 := hK0_row Q hQ0 (Sum.inr (Sum.inl 1))
          have hv2 : (fun d ↦ (rowVec (Sum.inr (Sum.inl 1)) d).eval 0) = Fin.snoc er 1 := by
            simpa [rowVec, er, show (2 : k) - 1 = 1 by norm_num] using
              horaceLinePtOne_eval_zero r (2 : k)
          rw [hv2, evalQuadric_of_vanish_H Q hH hlast] at h2
          simpa using h2
        ext j
        refine Fin.cases ?_ ?_ j
        · simpa [evMat, Matrix.mulVec, dotProduct, toLin, mul_comm] using her0
        · intro i
          have hzi := hK0_row Q hQ0 (Sum.inr (Sum.inr (Sum.inr i)))
          rw [show (fun d ↦ (rowVec (Sum.inr (Sum.inr (Sum.inr i))) d).eval 0) =
            (fun d ↦ (z i d).eval 0) from rfl, (hspec i).2.2.2.2.2.2.2,
            evalQuadric_of_vanish_H Q hH hlast] at hzi
          simp only [Pi.add_apply, Pi.smul_apply, Fin.snoc_last, Fin.snoc_castSucc, smul_eq_mul,
            mul_zero, zero_add, mul_one, mul_add, Finset.sum_add_distrib] at hzi
          have hsum_er : ∑ a : Fin (r + 1),
              Q s(a.castSucc, Fin.last (r + 1)) * (bL i * er a) = 0 := by
            have h1 : ∑ a : Fin (r + 1),
                Q s(a.castSucc, Fin.last (r + 1)) * (bL i * er a) =
                bL i * ∑ a : Fin (r + 1), Q s(a.castSucc, Fin.last (r + 1)) * er a := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by ring
            rw [h1, her0, mul_zero]
          change bL i * ∑ a : Fin (r + 1), Q s(a.castSucc, Fin.last (r + 1)) *
              (aL i * (C.tooth i).mulVec (veroneseHom r (tq i) 1) a) +
            bL i * ∑ a : Fin (r + 1), Q s(a.castSucc, Fin.last (r + 1)) * (bL i * er a) = 0 at hzi
          rw [hsum_er, mul_zero, add_zero] at hzi
          have hmul : bL i * (aL i * ∑ a : Fin (r + 1),
              Q s(a.castSucc, Fin.last (r + 1)) *
                (C.tooth i).mulVec (veroneseHom r (tq i) 1) a) = 0 := by
            have heq : bL i * (aL i * ∑ a : Fin (r + 1),
                Q s(a.castSucc, Fin.last (r + 1)) *
                  (C.tooth i).mulVec (veroneseHom r (tq i) 1) a) =
                bL i * ∑ a : Fin (r + 1), Q s(a.castSucc, Fin.last (r + 1)) *
                  (aL i * (C.tooth i).mulVec (veroneseHom r (tq i) 1) a) := by
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ ↦ by ring
            exact heq.trans hzi
          have h0 := (mul_eq_zero.mp
            ((mul_eq_zero.mp hmul).resolve_left (hspec i).2.2.2.1)).resolve_left
              (hspec i).2.2.1
          simpa [evMat, Matrix.mulVec, dotProduct, toLin, mul_comm] using h0
      have hev_ker : Module.finrank k (LinearMap.ker evMat.mulVecLin) = r - s := by
        have hsurj : Function.Surjective evMat.mulVecLin := by
          have hrank : Module.finrank k (LinearMap.range evMat.mulVecLin) = s + 1 := by
            have htrans : Matrix.rank evMat = Matrix.rank evMat.transpose :=
              (Matrix.rank_transpose evMat).symm
            have hr2 : Module.finrank k (LinearMap.range evMat.transpose.mulVecLin) = s + 1 := by
              rw [Matrix.range_mulVecLin]
              have hcol : evMat.transpose.col =
                  Fin.cons (α := fun _ ↦ Fin (r + 1) → k) er
                    (fun i ↦ (C.tooth i).mulVec (veroneseHom r (tq i) 1)) := by
                ext j d; rfl
              rw [hcol]
              simpa using finrank_span_eq_card hq_li
            simpa [Matrix.rank] using htrans.trans hr2
          rw [← LinearMap.range_eq_top]
          exact Submodule.eq_top_of_finrank_eq
            (by rw [hrank, Module.finrank_pi, Fintype.card_fin])
        have hrn := LinearMap.finrank_range_add_finrank_ker evMat.mulVecLin
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Module.finrank_pi,
          Fintype.card_fin, Fintype.card_fin] at hrn
        omega
      calc
        Module.finrank k K_ker
            = Module.finrank k (LinearMap.range (toLin.domRestrict K_ker)) :=
              (LinearMap.finrank_range_of_inj htoLin_inj).symm
        _ = Module.finrank k (Submodule.map toLin K_ker) := by rw [LinearMap.range_domRestrict]
        _ ≤ Module.finrank k (LinearMap.ker evMat.mulVecLin) :=
              Submodule.finrank_mono htoLin_range
        _ = r - s := hev_ker
    have hrn := LinearMap.finrank_range_add_finrank_ker (resH.domRestrict K0)
    have hker_eq : Module.finrank k (LinearMap.ker (resH.domRestrict K0)) =
        Module.finrank k K_ker := by
      let e : LinearMap.ker (resH.domRestrict K0) ≃ₗ[k] K_ker :=
        { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
          invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact e.finrank_eq
    have hrange_le : Module.finrank k (LinearMap.range (resH.domRestrict K0)) ≤
        r.choose 2 - s * (r - 1) := by
      rw [LinearMap.range_domRestrict]
      exact (Submodule.finrank_mono hres_le).trans hC
    have harith : r.choose 2 - s * (r - 1) + (r - s) = (r + 1).choose 2 - s * r := by
      have hch1 : r.choose 2 = r * (r - 1) / 2 := Nat.choose_two_right r
      have hstep : (r + 1).choose 2 = r.choose 2 + r := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      have hle1 : s * (r - 1) ≤ r.choose 2 := by
        rw [hch1]
        have h1 : 2 * (s * (r - 1)) ≤ r * (r - 1) := by
          calc
            2 * (s * (r - 1)) = (2 * s) * (r - 1) := by ring
            _ ≤ r * (r - 1) := Nat.mul_le_mul_right _ h2s
        omega
      have hle2 : s * r = s * (r - 1) + s := by
        have h1 : r = (r - 1) + 1 := by omega
        conv_lhs => rw [h1]
        ring
      omega
    calc
      Module.finrank k K0
          = Module.finrank k (LinearMap.range (resH.domRestrict K0)) +
            Module.finrank k (LinearMap.ker (resH.domRestrict K0)) := hrn.symm
      _ ≤ (r.choose 2 - s * (r - 1)) + (r - s) := by
            rw [hker_eq]; exact Nat.add_le_add hrange_le hK_ker_dim
      _ = (r + 1).choose 2 - s * r := harith
  -- Step 5: Pick generic `ε : k` by `exists_param_finrank_ker_le`.
  let q : k[X] := Polynomial.X * (∏ i : Fin s, (G i).det) *
    ∏ p : Fin s × Fin (r + 2), (1 - Polynomial.C (2 * C.spinePt p.1 p.2) * Polynomial.X)
  have hq_ne : q ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero ?_) ?_
    · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hspec i).1
    · refine Finset.prod_ne_zero_iff.mpr fun p _ h0 ↦ ?_
      have := congrArg (Polynomial.eval 0) h0
      simp at this
  obtain ⟨ε, hqε, hkerε⟩ := exists_param_finrank_ker_le M hq_ne
  simp only [q, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_C, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hqε
  obtain ⟨⟨hε0, hGε_det⟩, hspε_ne⟩ := hqε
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
  have hy2ε := horaceLinePtOne_eval_eq (r := r) hε0 (by norm_num : (2 : k) ≠ 0)
  let C' : PreComb k (r + 1) s :=
    { tooth := fun i ↦ g0ε⁻¹ * (G i).map (Polynomial.eval ε)
      tooth_det_ne_zero := fun i ↦ by
        rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
        exact mul_ne_zero (inv_ne_zero hg0ε_det) (hGε_det' i)
      spinePt := fun i ↦
        Fin.snoc (Fin.snoc (fun m : Fin (r + 1) ↦ C.spinePt i m.castSucc) ((2 * ε)⁻¹))
          (C.spinePt i (Fin.last (r + 1)))
      spinePt_injective := fun i ↦ snoc_spinePt_injective (C.spinePt_injective i) (fun j h ↦ by
        apply hspε_ne (i, j) (Finset.mem_univ _); rw [h]; field_simp [h2ε_ne]; ring)
      toothParam := fun i ↦ Fin.snoc (fun m ↦ C.toothParam i m - tq i) 0
      toothParam_injective := fun i ↦ snoc_shift_tp_injective (C.toothParam_injective i) (htq i)
      hits_finite := fun i m ↦ by
        have hhi := (hspec i).2.2.2.2.1 ε (hGε_det' i)
        refine Fin.lastCases ?_ ?_ m
        · obtain ⟨c, hc, heq⟩ := hhi.2.1
          refine ⟨c * (ε⁻¹ * (2 * ε) ^ (r + 1)),
            mul_ne_zero hc (mul_ne_zero (inv_ne_zero hε0) (pow_ne_zero _ h2ε_ne)), ?_⟩
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          rw [← Matrix.mulVec_mulVec, heq, Matrix.mulVec_smul, hy2ε, Matrix.mulVec_smul,
            Matrix.mulVec_mulVec, hg0ε_inv, Matrix.one_mulVec, smul_smul]
        · intro l
          obtain ⟨c, hc, heq⟩ := hhi.1 l
          refine ⟨c, hc, ?_⟩
          simp only [Fin.snoc_castSucc]
          rw [← Matrix.mulVec_mulVec, heq, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
            hg0ε_inv, Matrix.one_mulVec]
      hits_inf := fun i ↦ by
        obtain ⟨c, hc, heq⟩ := ((hspec i).2.2.2.2.1 ε (hGε_det' i)).2.2
        refine ⟨c, hc, ?_⟩
        simp only [Fin.snoc_last]
        rw [← Matrix.mulVec_mulVec, heq, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
          hg0ε_inv, Matrix.one_mulVec] }
  refine ⟨C', ?_⟩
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
    rcases idx with n | j | ⟨i, n⟩ | i
    · have hv : (fun d ↦ (rowVec (Sum.inl n) d).eval ε) =
          g0ε.mulVec (veroneseHom (r + 1) 1 (pts n)) := by
        simpa [rowVec, g0ε] using
          (eval_mulVec_poly g₀ (veroneseHom (r + 1) 1 (Polynomial.C (pts n))) ε).trans
            (by rw [eval_veroneseHom_poly]; simp)
      rw [hv, Matrix.mulVec_mulVec, hg0ε_inv, Matrix.one_mulVec]
      exact hQ.1 1 (pts n)
    · let cj : k := if j = 0 then 1 else 2
      have h := congrArg (fun v : Fin (r + 2) → k[X] ↦ fun d ↦ (v d).eval ε)
        (horaceLinePtOne_mul_X r cj)
      have hv : ε • (fun d ↦ (horaceLinePtOne k r cj d).eval ε) =
          g0ε.mulVec (veroneseHom (r + 1) (cj * ε) 1) := by
        have hR : (fun d ↦ (g₀.mulVec
            (veroneseHom (r + 1) (Polynomial.C cj * Polynomial.X) 1) d).eval ε) =
            g0ε.mulVec (veroneseHom (r + 1) (cj * ε) 1) := by
          simpa [g0ε] using
            (eval_mulVec_poly g₀
              (veroneseHom (r + 1) (Polynomial.C cj * Polynomial.X) 1) ε).trans
              (by rw [eval_veroneseHom_poly]; simp)
        ext d
        have hd := congrFun (h.trans hR) d
        simpa [Pi.smul_apply, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_X] using hd
      have h2 : ε ^ 2 * evalQuadric Q
          (g0ε⁻¹.mulVec (fun d ↦ (horaceLinePtOne k r cj d).eval ε)) = 0 := by
        rw [← evalQuadric_smul, ← Matrix.mulVec_smul, hv, Matrix.mulVec_mulVec, hg0ε_inv,
          Matrix.one_mulVec]
        exact hQ.1 (cj * ε) 1
      exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 hε0)
    · have hv : (fun d ↦ (rowVec (Sum.inr (Sum.inr (Sum.inl (i, n)))) d).eval ε) =
          ((G i).map (Polynomial.eval ε)).mulVec (veroneseHom (r + 1) (pts n) 1) := by
        simpa [rowVec] using
          (eval_mulVec_poly (G i) (veroneseHom (r + 1) (Polynomial.C (pts n)) 1) ε).trans
            (by rw [eval_veroneseHom_poly]; simp)
      rw [hv, Matrix.mulVec_mulVec]
      exact hQ.2 i (pts n) 1
    · have h := congrArg (fun v : Fin (r + 2) → k[X] ↦ fun d ↦ (v d).eval ε)
        (hspec i).2.2.2.2.2.2.1
      have hv : ε • (fun d ↦ (z i d).eval ε) =
          ((G i).map (Polynomial.eval ε)).mulVec (veroneseHom (r + 1) ε 1) := by
        have hR : (fun d ↦ ((G i).mulVec (veroneseHom (r + 1) Polynomial.X 1) d).eval ε) =
            ((G i).map (Polynomial.eval ε)).mulVec (veroneseHom (r + 1) ε 1) := by
          exact (eval_mulVec_poly (G i) (veroneseHom (r + 1) Polynomial.X 1) ε).trans
            (by rw [eval_veroneseHom_poly]; simp)
        ext d
        have hd := congrFun (h.trans hR) d
        simpa [z, Pi.smul_apply, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_X] using hd
      have h2 : ε ^ 2 * evalQuadric Q (g0ε⁻¹.mulVec (fun d ↦ (z i d).eval ε)) = 0 := by
        rw [← evalQuadric_smul, ← Matrix.mulVec_smul, hv, Matrix.mulVec_mulVec]
        exact hQ.2 i ε 1
      exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 hε0)
  calc
    Module.finrank k C'.quadricKer
        = Module.finrank k (Submodule.map e.toLinearMap C'.quadricKer) :=
          (LinearEquiv.finrank_map_eq e _).symm
    _ ≤ Module.finrank k (LinearMap.ker (M.map (Polynomial.eval ε)).mulVecLin) :=
          Submodule.finrank_mono hsub
    _ ≤ Module.finrank k (LinearMap.ker (M.map (Polynomial.eval 0)).mulVecLin) := hkerε
    _ ≤ (r + 1).choose 2 - s * r := hker0

end OneHyperplaneStepOne

end AlgebraicGeometry
