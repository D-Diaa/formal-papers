module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombNormalExt

/-!
# Local Node Normal Bundle Synthesis and Regularity

For an aligned nodal rational comb `C : RationalComb k r s` (`r ≥ 2`), this module builds the
local node normal-bundle machinery on `S = Localization.Away (sNode0 hr C i m)`:

- Local branch parameters `nodeParamSp`, `nodeParamTh`, and division by `(X - C t₀)` / `(X - C t₁)`
  (`exists_div_X_sub_spinePt_ev0S`, `exists_div_X_sub_toothPt_ev1S`).
- Uniformizer factorings `ev0S(b) = (X - C t₀) * ev0S(nodeWb)` and
  `ev1S(a) = (X - C t₁) * ev1S(nodeWa)` with nonvanishing node values.
- Change-of-basis matrices `(nodeMatSp, nodeInvSp)` on the spine and `(nodeMatTh, nodeInvTh)` on
  tooth `i.succ` between `compLocalGen0` and the node coordinates `(g, a)` / `(g, b)`.
- Local node synthesis (`exists_nodeNormal0_of_u`) and regularity analysis
  (`nodeNormal0_u_regular_of_eval_zero`).

## Main declarations

* `AlgebraicGeometry.nodeParamSp`, `AlgebraicGeometry.nodeParamTh`: local branch coordinate
  parameters in `Localization.Away (sNode0 hr C i m)` lifting `X` along the spine and tooth
  `i.succ`.
* `AlgebraicGeometry.poly_mem_range_ev0S`, `AlgebraicGeometry.poly_mem_range_ev1S`,
  `AlgebraicGeometry.exists_div_X_sub_spinePt_ev0S`,
  `AlgebraicGeometry.exists_div_X_sub_toothPt_ev1S`: polynomial lifting and division by
  `X - C (C.spinePt i m)` / `X - C (C.toothPt i m)` for elements vanishing at `nodePt C 0 i m`.
* `AlgebraicGeometry.exists_nodeWb`, `AlgebraicGeometry.exists_nodeWa`,
  `AlgebraicGeometry.nodeWb`, `AlgebraicGeometry.nodeWa`: uniformizer factorings of `nodeB0` on
  the spine and `nodeA0` on tooth `i.succ` with cofactors nonvanishing at `nodePt C 0 i m`.
* `AlgebraicGeometry.nodeVerSp`, `AlgebraicGeometry.nodeVerTh`,
  `AlgebraicGeometry.nodeMatSp`, `AlgebraicGeometry.nodeInvSp`,
  `AlgebraicGeometry.nodeMatTh`, `AlgebraicGeometry.nodeInvTh`: lifted Veronese generators and
  mutually inverse change-of-basis matrices to the local node generators `(g, a)` and `(g, b)`.
* `AlgebraicGeometry.exists_nodeNormal0_of_u`: local node normal-bundle synthesis realizing
  prescribed spine/tooth rational coordinates and node value on `nodeA0 * nodeB0`.
* `AlgebraicGeometry.nodeNormal0_u_regular_of_eval_zero`: regularity at the node of the induced
  spine and tooth normal coordinates when the section vanishes at `nodePt C 0 i m` on
  `nodeA0 * nodeB0`.
-/

@[expose] public section

open scoped BigOperators Polynomial Matrix

namespace AlgebraicGeometry

section LocalNodeNormal

open PaperLib.AlgebraicGeometry (nodePt compPt nodePt_eq_tooth eval_div_pow_eq_eval_compPt
  evChartComp_ker_le_mvMaxIdeal nodeTuple nodeSeq)

variable {k : Type*} [Field k] {r s : ℕ}

private theorem nodeSeq_of_lt (hr : 2 ≤ r) {α : Type*} (g : Fin (r - 2) → α) (c : α)
    (j : Fin (r - 1)) (hj : j.val < r - 2) :
    nodeSeq hr g c j = g ⟨j.val, hj⟩ := by
  change Fin.snoc (α := fun _ ↦ α) g c (Fin.cast (by omega) j) = g ⟨j.val, hj⟩
  simp [Fin.snoc, hj]
  rfl

private theorem nodeSeq_last (hr : 2 ≤ r) {α : Type*} (g : Fin (r - 2) → α) (c : α)
    (j : Fin (r - 1)) (hj : ¬ j.val < r - 2) :
    nodeSeq hr g c j = c := by
  change Fin.snoc (α := fun _ ↦ α) g c (Fin.cast (by omega) j) = c
  simp [Fin.snoc, hj]

private theorem nodeTuple_eq_nodeSeq (hr : 2 ≤ r) {α : Type*} (g : Fin (r - 2) → α) (a b : α)
    (j : Fin (r - 1)) :
    nodeTuple hr g a b ⟨j.val, by omega⟩ = nodeSeq hr g a j := by
  change Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) g a) b _ =
    Fin.snoc (α := fun _ ↦ α) g a _
  have hlt : j.val < (r - 2) + 1 := by omega
  simp [Fin.snoc, hlt]
  rfl

private theorem nodeSeq0_last (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) :
    nodeSeq0 hr C i m ⟨r - 2, by omega⟩ = nodeA0 hr C i m * nodeB0 hr C i m := by
  rw [nodeSeq0_def]
  exact nodeSeq_last hr _ _ ⟨r - 2, by omega⟩ (by dsimp only; omega)

/-- Coordinate element `t_S ∈ Localization.Away (sNode0 hr C i m)` mapping to `X` under `ev0S`
and to `C.spinePt i m` under `evNodePt0`. -/
noncomputable def nodeParamSp (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) : Localization.Away (sNode0 hr C i m) :=
  algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i m))
      (compLin C 0 0 (⟨0, by omega⟩ : Fin r).succ) *
    locAwayLiftOfDvd (compLin0_dvd_sNode0 hr C i m)
      (IsLocalization.Away.invSelf (compLin C 0 0 0))

/-- Coordinate element `t'_S ∈ Localization.Away (sNode0 hr C i m)` mapping to `X` under `ev1S`
and to `C.toothPt i m` under `evNodePt0`. -/
noncomputable def nodeParamTh (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) : Localization.Away (sNode0 hr C i m) :=
  algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i m))
      (compLin C i.succ 0 (⟨0, by omega⟩ : Fin r).succ) *
    locAwayLiftOfDvd (compLinTooth_dvd_sNode0 hr C i m)
      (IsLocalization.Away.invSelf (compLin C i.succ 0 0))

/-- The spine branch parameter `nodeParamSp` evaluates to `X` under `ev0S`. -/
@[simp]
theorem ev0S_nodeParamSp (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2)) :
    ev0S hr C i m (nodeParamSp hr C i m) = algebraMap k[X] (RatFunc k) Polynomial.X := by
  dsimp only [nodeParamSp]
  rw [map_mul, ev0S_def, evLocComp_algebraMap, evLocComp_locAwayLiftOfDvd]
  have hL0 : evChartComp C 0 0 (compLin C 0 0 0) =
      1 / algebraMap k[X] (RatFunc k) (compF C 0) := by
    have h := evChartComp_compLin C 0 0 (compF_ne_zero C 0) 0
    rw [← compF_def] at h
    simpa using h
  have hL1 : evChartComp C 0 0 (compLin C 0 0 (⟨0, by omega⟩ : Fin r).succ) =
      algebraMap k[X] (RatFunc k) Polynomial.X / algebraMap k[X] (RatFunc k) (compF C 0) := by
    have h := evChartComp_compLin C 0 0 (compF_ne_zero C 0) (⟨0, by omega⟩ : Fin r).succ
    rw [← compF_def] at h
    simpa using h
  have hF0 : algebraMap k[X] (RatFunc k) (compF C 0) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (compF_ne_zero C 0)
  have hinv : evLocComp C 0 0 (compLin C 0 0 0)
      (evChartComp_ne_zero_of_dvd C 0 0 (compLin0_dvd_sNode0 hr C i m)
        (sNode0_ev0_ne_zero hr C i m))
      (IsLocalization.Away.invSelf (compLin C 0 0 0)) =
      algebraMap k[X] (RatFunc k) (compF C 0) := by
    have hmul := congrArg (evLocComp C 0 0 (compLin C 0 0 0)
      (evChartComp_ne_zero_of_dvd C 0 0 (compLin0_dvd_sNode0 hr C i m)
        (sNode0_ev0_ne_zero hr C i m)))
      (IsLocalization.Away.mul_invSelf (compLin C 0 0 0))
    rw [map_mul, map_one, evLocComp_algebraMap, hL0] at hmul
    field_simp [hF0] at hmul
    exact hmul
  rw [hL1, hinv]
  field_simp [hF0]

/-- The tooth branch parameter `nodeParamTh` evaluates to `X` under `ev1S`. -/
@[simp]
theorem ev1S_nodeParamTh (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2)) :
    ev1S hr C i m (nodeParamTh hr C i m) = algebraMap k[X] (RatFunc k) Polynomial.X := by
  dsimp only [nodeParamTh]
  rw [map_mul, ev1S_def, evLocComp_algebraMap, evLocComp_locAwayLiftOfDvd]
  have hL0 : evChartComp C i.succ 0 (compLin C i.succ 0 0) =
      1 / algebraMap k[X] (RatFunc k) (compF C i.succ) := by
    have h := evChartComp_compLin C i.succ 0 (compF_ne_zero C i.succ) 0
    rw [← compF_def] at h
    simpa using h
  have hL1 : evChartComp C i.succ 0 (compLin C i.succ 0 (⟨0, by omega⟩ : Fin r).succ) =
      algebraMap k[X] (RatFunc k) Polynomial.X / algebraMap k[X] (RatFunc k) (compF C i.succ) := by
    have h := evChartComp_compLin C i.succ 0 (compF_ne_zero C i.succ) (⟨0, by omega⟩ : Fin r).succ
    rw [← compF_def] at h
    simpa using h
  have hF0 : algebraMap k[X] (RatFunc k) (compF C i.succ) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (compF_ne_zero C i.succ)
  have hinv : evLocComp C i.succ 0 (compLin C i.succ 0 0)
      (evChartComp_ne_zero_of_dvd C i.succ 0 (compLinTooth_dvd_sNode0 hr C i m)
        (sNode0_ev1_ne_zero hr C i m))
      (IsLocalization.Away.invSelf (compLin C i.succ 0 0)) =
      algebraMap k[X] (RatFunc k) (compF C i.succ) := by
    have hmul := congrArg (evLocComp C i.succ 0 (compLin C i.succ 0 0)
      (evChartComp_ne_zero_of_dvd C i.succ 0 (compLinTooth_dvd_sNode0 hr C i m)
        (sNode0_ev1_ne_zero hr C i m)))
      (IsLocalization.Away.mul_invSelf (compLin C i.succ 0 0))
    rw [map_mul, map_one, evLocComp_algebraMap, hL0] at hmul
    field_simp [hF0] at hmul
    exact hmul
  rw [hL1, hinv]
  field_simp [hF0]

/-- Evaluating the spine branch parameter `nodeParamSp` at `nodePt C 0 i m` gives
`C.spinePt i m`. -/
@[simp]
theorem evNodePt0_nodeParamSp (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) :
    evNodePt0 hr C i m (nodeParamSp hr C i m) = C.spinePt i m := by
  obtain ⟨P, Q, hQ, hev, hval⟩ := exists_rat_eval_of_ev0S hr C i m (nodeParamSp hr C i m)
  rw [ev0S_nodeParamSp] at hev
  have hQ0 : Q ≠ 0 := fun h ↦ hQ (by simp [h])
  have heq_rat : algebraMap k[X] (RatFunc k) (Polynomial.X * Q) =
      algebraMap k[X] (RatFunc k) P := by
    rw [map_mul, hev]
    exact div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero hQ0)
  have heq : Polynomial.X * Q = P := IsFractionRing.injective k[X] (RatFunc k) heq_rat
  rw [← hval, ← heq, Polynomial.eval_mul, Polynomial.eval_X, mul_div_cancel_right₀ _ hQ]

/-- Evaluating the tooth branch parameter `nodeParamTh` at `nodePt C 0 i m` gives
`C.toothPt i m`. -/
@[simp]
theorem evNodePt0_nodeParamTh (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) :
    evNodePt0 hr C i m (nodeParamTh hr C i m) = C.toothPt i m := by
  obtain ⟨P, Q, hQ, hev, hval⟩ := exists_rat_eval_of_ev1S hr C i m (nodeParamTh hr C i m)
  rw [ev1S_nodeParamTh] at hev
  have hQ0 : Q ≠ 0 := fun h ↦ hQ (by simp [h])
  have heq_rat : algebraMap k[X] (RatFunc k) (Polynomial.X * Q) =
      algebraMap k[X] (RatFunc k) P := by
    rw [map_mul, hev]
    exact div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero hQ0)
  have heq : Polynomial.X * Q = P := IsFractionRing.injective k[X] (RatFunc k) heq_rat
  rw [← hval, ← heq, Polynomial.eval_mul, Polynomial.eval_X, mul_div_cancel_right₀ _ hQ]

/-- Polynomials in `k[X]` lift to `Localization.Away (sNode0 hr C i m)` under `ev0S`. -/
theorem poly_mem_range_ev0S (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2))
    (P : k[X]) :
    ev0S hr C i m (Polynomial.aeval (nodeParamSp hr C i m) P) =
      algebraMap k[X] (RatFunc k) P := by
  have h : (ev0S hr C i m).comp (Polynomial.aeval (nodeParamSp hr C i m)) =
      IsScalarTower.toAlgHom k k[X] (RatFunc k) := by
    apply Polynomial.algHom_ext
    simp
  exact AlgHom.congr_fun h P

/-- Polynomials in `k[X]` lift to `Localization.Away (sNode0 hr C i m)` under `ev1S`. -/
theorem poly_mem_range_ev1S (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2))
    (P : k[X]) :
    ev1S hr C i m (Polynomial.aeval (nodeParamTh hr C i m) P) =
      algebraMap k[X] (RatFunc k) P := by
  have h : (ev1S hr C i m).comp (Polynomial.aeval (nodeParamTh hr C i m)) =
      IsScalarTower.toAlgHom k k[X] (RatFunc k) := by
    apply Polynomial.algHom_ext
    simp
  exact AlgHom.congr_fun h P

/-- Division by `(X - C (C.spinePt i m))` preserves `Set.range (ev0S hr C i m)` for elements
vanishing at `nodePt C 0 i m`. -/
theorem exists_div_X_sub_spinePt_ev0S (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) {x : Localization.Away (sNode0 hr C i m)}
    (hx0 : evNodePt0 hr C i m x = 0) :
    ∃ y : Localization.Away (sNode0 hr C i m),
      ev0S hr C i m x =
        algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (C.spinePt i m)) *
          ev0S hr C i m y := by
  let S := Localization.Away (sNode0 hr C i m)
  let t₀ := C.spinePt i m
  have hF0 : (compF C 0).eval t₀ ≠ 0 := compF_eval_spine_ne_zero C i m
  obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj (sNode0 hr C i m) x
  have hp_pt : MvPolynomial.eval (nodePt C 0 i m) p = 0 := by
    have h := congrArg (evNodePt0 hr C i m) hp
    simp only [map_mul, map_pow, evNodePt0_algebraMap, hx0, zero_mul] at h
    exact h.symm
  have hp_mem : evU0Comp C 0 p ∈ compChart0 C 0 := (evU0_mem_combChart0 C p).1 0
  obtain ⟨N₁, P₁, _, hP₁⟩ := (mem_compChart0_iff C 0 _).mp hp_mem
  have hP1_eval : P₁.eval t₀ = 0 := by
    have hdiv : P₁.eval t₀ / (compF C 0).eval t₀ ^ N₁ = 0 := by
      change evChartComp C 0 0 p = _ at hP₁
      rw [compF_def] at hF0 hP₁ ⊢
      exact (eval_div_pow_eq_eval_compPt C 0 0 t₀ hF0 p N₁ P₁ hP₁).trans hp_pt
    exact (div_eq_zero_iff.mp hdiv).resolve_right (pow_ne_zero N₁ hF0)
  obtain ⟨Q₁, hQ₁⟩ := Polynomial.dvd_iff_isRoot.mpr hP1_eval
  let invF : S := algebraMap (MvPolynomial (Fin r) k) S (compLin C 0 0 0)
  have hev_invF : ev0S hr C i m invF = 1 / algebraMap k[X] (RatFunc k) (compF C 0) := by
    dsimp only [invF]
    rw [ev0S_algebraMap]
    have h := evChartComp_compLin C 0 0 (compF_ne_zero C 0) 0
    rw [← compF_def] at h
    simpa using h
  let y : S :=
    Polynomial.aeval (nodeParamSp hr C i m) Q₁ * invF ^ N₁ *
      (IsLocalization.Away.invSelf (sNode0 hr C i m) : S) ^ n
  refine ⟨y, ?_⟩
  have hx_mul := congrArg (ev0S hr C i m) hp
  simp only [map_mul, map_pow] at hx_mul
  have hs_ne : ev0S hr C i m (algebraMap (MvPolynomial (Fin r) k) S (sNode0 hr C i m)) ^ n ≠ 0 := by
    rw [ev0S_algebraMap]
    exact pow_ne_zero n (sNode0_ev0_ne_zero hr C i m)
  have hcancel : ev0S hr C i m ((IsLocalization.Away.invSelf (sNode0 hr C i m) : S) ^ n) *
      ev0S hr C i m (algebraMap (MvPolynomial (Fin r) k) S (sNode0 hr C i m)) ^ n = 1 := by
    rw [← map_pow, ← map_mul, ← mul_pow, mul_comm, IsLocalization.Away.mul_invSelf, one_pow,
      map_one]
  apply mul_right_cancel₀ hs_ne
  rw [hx_mul]
  dsimp only [y]
  simp only [map_mul, map_pow, poly_mem_range_ev0S, hev_invF]
  rw [ev0S_algebraMap]
  change evU0Comp C 0 p = _
  rw [hP₁, hQ₁, map_mul]
  have hmul : algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C t₀) *
      (algebraMap k[X] (RatFunc k) Q₁ * (1 / algebraMap k[X] (RatFunc k) (compF C 0)) ^ N₁ *
        ev0S hr C i m (IsLocalization.Away.invSelf (sNode0 hr C i m)) ^ n) *
      ev0S hr C i m (algebraMap (MvPolynomial (Fin r) k) S (sNode0 hr C i m)) ^ n =
      algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C t₀) *
        algebraMap k[X] (RatFunc k) Q₁ * (1 / algebraMap k[X] (RatFunc k) (compF C 0)) ^ N₁ *
        (ev0S hr C i m ((IsLocalization.Away.invSelf (sNode0 hr C i m) : S) ^ n) *
          ev0S hr C i m (algebraMap (MvPolynomial (Fin r) k) S (sNode0 hr C i m)) ^ n) := by
    rw [map_pow]; ring
  rw [hmul, hcancel, mul_one, one_div, inv_pow, div_eq_mul_inv]

/-- Division by `(X - C (C.toothPt i m))` preserves `Set.range (ev1S hr C i m)` for elements
vanishing at `nodePt C 0 i m`. -/
theorem exists_div_X_sub_toothPt_ev1S (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) {x : Localization.Away (sNode0 hr C i m)}
    (hx0 : evNodePt0 hr C i m x = 0) :
    ∃ y : Localization.Away (sNode0 hr C i m),
      ev1S hr C i m x =
        algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (C.toothPt i m)) *
          ev1S hr C i m y := by
  let S := Localization.Away (sNode0 hr C i m)
  let t₁ := C.toothPt i m
  have hF0 : (compF C i.succ).eval t₁ ≠ 0 := compF_eval_tooth_ne_zero C i m
  obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj (sNode0 hr C i m) x
  have hp_pt : MvPolynomial.eval (nodePt C 0 i m) p = 0 := by
    have h := congrArg (evNodePt0 hr C i m) hp
    simp only [map_mul, map_pow, evNodePt0_algebraMap, hx0, zero_mul] at h
    exact h.symm
  have hp_mem : evU0Comp C i.succ p ∈ compChart0 C i.succ := (evU0_mem_combChart0 C p).1 i.succ
  obtain ⟨N₁, P₁, _, hP₁⟩ := (mem_compChart0_iff C i.succ _).mp hp_mem
  have hP1_eval : P₁.eval t₁ = 0 := by
    have hdiv : P₁.eval t₁ / (compF C i.succ).eval t₁ ^ N₁ = 0 := by
      change evChartComp C i.succ 0 p = _ at hP₁
      rw [compF_def] at hF0 hP₁ ⊢
      have h1 := eval_div_pow_eq_eval_compPt C i.succ 0 t₁ hF0 p N₁ P₁ hP₁
      rwa [← nodePt_eq_tooth C 0 i m, hp_pt] at h1
    exact (div_eq_zero_iff.mp hdiv).resolve_right (pow_ne_zero N₁ hF0)
  obtain ⟨Q₁, hQ₁⟩ := Polynomial.dvd_iff_isRoot.mpr hP1_eval
  let invF : S := algebraMap (MvPolynomial (Fin r) k) S (compLin C i.succ 0 0)
  have hev_invF : ev1S hr C i m invF = 1 / algebraMap k[X] (RatFunc k) (compF C i.succ) := by
    dsimp only [invF]
    rw [ev1S_algebraMap]
    have h := evChartComp_compLin C i.succ 0 (compF_ne_zero C i.succ) 0
    rw [← compF_def] at h
    simpa using h
  let y : S :=
    Polynomial.aeval (nodeParamTh hr C i m) Q₁ * invF ^ N₁ *
      (IsLocalization.Away.invSelf (sNode0 hr C i m) : S) ^ n
  refine ⟨y, ?_⟩
  have hx_mul := congrArg (ev1S hr C i m) hp
  simp only [map_mul, map_pow] at hx_mul
  have hs_ne : ev1S hr C i m (algebraMap (MvPolynomial (Fin r) k) S (sNode0 hr C i m)) ^ n ≠ 0 := by
    rw [ev1S_algebraMap]
    exact pow_ne_zero n (sNode0_ev1_ne_zero hr C i m)
  have hcancel : ev1S hr C i m ((IsLocalization.Away.invSelf (sNode0 hr C i m) : S) ^ n) *
      ev1S hr C i m (algebraMap (MvPolynomial (Fin r) k) S (sNode0 hr C i m)) ^ n = 1 := by
    rw [← map_pow, ← map_mul, ← mul_pow, mul_comm, IsLocalization.Away.mul_invSelf, one_pow,
      map_one]
  apply mul_right_cancel₀ hs_ne
  rw [hx_mul]
  dsimp only [y]
  simp only [map_mul, map_pow, poly_mem_range_ev1S, hev_invF]
  rw [ev1S_algebraMap]
  change evU0Comp C i.succ p = _
  rw [hP₁, hQ₁, map_mul]
  have hmul : algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C t₁) *
      (algebraMap k[X] (RatFunc k) Q₁ * (1 / algebraMap k[X] (RatFunc k) (compF C i.succ)) ^ N₁ *
        ev1S hr C i m (IsLocalization.Away.invSelf (sNode0 hr C i m)) ^ n) *
      ev1S hr C i m (algebraMap (MvPolynomial (Fin r) k) S (sNode0 hr C i m)) ^ n =
      algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C t₁) *
        algebraMap k[X] (RatFunc k) Q₁ * (1 / algebraMap k[X] (RatFunc k) (compF C i.succ)) ^ N₁ *
        (ev1S hr C i m ((IsLocalization.Away.invSelf (sNode0 hr C i m) : S) ^ n) *
          ev1S hr C i m (algebraMap (MvPolynomial (Fin r) k) S (sNode0 hr C i m)) ^ n) := by
    rw [map_pow]; ring
  rw [hmul, hcancel, mul_one, one_div, inv_pow, div_eq_mul_inv]

/-- Uniformizer factoring of `nodeB0` along the spine branch:
`ev0S(b) = (X - C (C.spinePt i m)) * ev0S(w_b)` with `evNodePt0(w_b) ≠ 0`. -/
theorem exists_nodeWb (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2)) :
    ∃ w : Localization.Away (sNode0 hr C i m),
      ev0S hr C i m (algebraMap (MvPolynomial (Fin r) k) _ (nodeB0 hr C i m)) =
        algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (C.spinePt i m)) *
          ev0S hr C i m w ∧
      evNodePt0 hr C i m w ≠ 0 := by
  let S := Localization.Away (sNode0 hr C i m)
  have hb0 : evNodePt0 hr C i m (algebraMap (MvPolynomial (Fin r) k) S (nodeB0 hr C i m)) = 0 := by
    rw [evNodePt0_algebraMap, ← mem_mvMaxIdeal_iff, nodePt_eq_tooth C 0 i m]
    exact evChartComp_ker_le_mvMaxIdeal C i.succ 0 (C.toothPt i m)
      (by simpa [compF_def] using compF_eval_tooth_ne_zero C i m) (nodeB0_mem hr C i m)
  obtain ⟨w, hw⟩ := exists_div_X_sub_spinePt_ev0S hr C i m hb0
  refine ⟨w, hw, ?_⟩
  have ht_mem : nodeParamSp hr C i m - algebraMap k S (C.spinePt i m) ∈
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) S) (mvMaxIdeal (nodePt C 0 i m)) := by
    rw [← ker_evNodePt0 hr C i m, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_sub, evNodePt0_nodeParamSp, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      sub_self]
  rw [map_mvMaxIdeal_eq_sup_sNode0 hr C i m, map_compIdeal0_tooth_sNode0 hr C i m] at ht_mem
  have hle_sup : Ideal.map (algebraMap (MvPolynomial (Fin r) k) S) (compIdeal0 C 0) ⊔
      Ideal.span (Set.range (algebraMap (MvPolynomial (Fin r) k) S ∘
        nodeSeq hr (nodeG0 hr C i m) (nodeB0 hr C i m))) ≤
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) S) (compIdeal0 C 0) ⊔
        Ideal.span {algebraMap (MvPolynomial (Fin r) k) S (nodeB0 hr C i m)} := by
    refine sup_le le_sup_left (Ideal.span_le.mpr ?_)
    rintro _ ⟨j, rfl⟩
    change algebraMap (MvPolynomial (Fin r) k) S
      (nodeSeq hr (nodeG0 hr C i m) (nodeB0 hr C i m) j) ∈ _
    by_cases hj : j.val < r - 2
    · rw [nodeSeq_of_lt hr _ _ j hj]
      exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (nodeG0_mem hr C i m ⟨j.val, hj⟩).1)
    · rw [nodeSeq_last hr _ _ j hj]
      exact Ideal.mem_sup_right (Ideal.subset_span rfl)
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (hle_sup ht_mem)
  obtain ⟨h, rfl⟩ := Ideal.mem_span_singleton.mp hv
  have hu0 : ev0S hr C i m u = 0 := by
    have hker : u ∈ RingHom.ker (ev0S hr C i m).toRingHom := by
      rw [ker_ev0S]; exact hu
    exact hker
  have hev := congrArg (ev0S hr C i m) huv
  rw [map_add, hu0, zero_add, map_mul, map_sub, ev0S_nodeParamSp, AlgHom.commutes, hw] at hev
  have hlin_eq : algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (C.spinePt i m)) =
      algebraMap k[X] (RatFunc k) Polynomial.X - algebraMap k (RatFunc k) (C.spinePt i m) := by
    rw [map_sub, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  have hlin_ne : algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (C.spinePt i m)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero _)
  have hev_one : ev0S hr C i m (h * w) = ev0S hr C i m 1 := by
    rw [map_mul, map_one]
    apply mul_left_cancel₀ hlin_ne
    rw [← hlin_eq] at hev
    calc algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (C.spinePt i m)) *
            (ev0S hr C i m h * ev0S hr C i m w)
        = algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (C.spinePt i m)) *
            ev0S hr C i m w * ev0S hr C i m h := by ring
      _ = algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (C.spinePt i m)) := hev
      _ = algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (C.spinePt i m)) * 1 :=
            (mul_one _).symm
  have hpt := evNodePt0_eq_of_ev0S_eq hr C i m hev_one
  rw [map_mul, map_one] at hpt
  exact right_ne_zero_of_mul_eq_one hpt

/-- Uniformizer factoring of `nodeA0` along tooth `i.succ`:
`ev1S(a) = (X - C (C.toothPt i m)) * ev1S(w_a)` with `evNodePt0(w_a) ≠ 0`. -/
theorem exists_nodeWa (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2)) :
    ∃ w : Localization.Away (sNode0 hr C i m),
      ev1S hr C i m (algebraMap (MvPolynomial (Fin r) k) _ (nodeA0 hr C i m)) =
        algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (C.toothPt i m)) *
          ev1S hr C i m w ∧
      evNodePt0 hr C i m w ≠ 0 := by
  let S := Localization.Away (sNode0 hr C i m)
  have ha0 : evNodePt0 hr C i m (algebraMap (MvPolynomial (Fin r) k) S (nodeA0 hr C i m)) = 0 := by
    rw [evNodePt0_algebraMap, ← mem_mvMaxIdeal_iff]
    exact evChartComp_ker_le_mvMaxIdeal C 0 0 (C.spinePt i m)
      (by simpa [compF_def] using compF_eval_spine_ne_zero C i m) (nodeA0_mem hr C i m)
  obtain ⟨w, hw⟩ := exists_div_X_sub_toothPt_ev1S hr C i m ha0
  refine ⟨w, hw, ?_⟩
  have ht_mem : nodeParamTh hr C i m - algebraMap k S (C.toothPt i m) ∈
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) S) (mvMaxIdeal (nodePt C 0 i m)) := by
    rw [← ker_evNodePt0 hr C i m, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_sub, evNodePt0_nodeParamTh, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      sub_self]
  rw [map_mvMaxIdeal_eq_sup_sNode0 hr C i m, map_compIdeal0_spine_sNode0 hr C i m] at ht_mem
  have hle_sup : Ideal.span (Set.range (algebraMap (MvPolynomial (Fin r) k) S ∘
        nodeSeq hr (nodeG0 hr C i m) (nodeA0 hr C i m))) ⊔
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) S) (compIdeal0 C i.succ) ≤
      Ideal.span {algebraMap (MvPolynomial (Fin r) k) S (nodeA0 hr C i m)} ⊔
        Ideal.map (algebraMap (MvPolynomial (Fin r) k) S) (compIdeal0 C i.succ) := by
    refine sup_le (Ideal.span_le.mpr ?_) le_sup_right
    rintro _ ⟨j, rfl⟩
    change algebraMap (MvPolynomial (Fin r) k) S
      (nodeSeq hr (nodeG0 hr C i m) (nodeA0 hr C i m) j) ∈ _
    by_cases hj : j.val < r - 2
    · rw [nodeSeq_of_lt hr _ _ j hj]
      exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (nodeG0_mem hr C i m ⟨j.val, hj⟩).2)
    · rw [nodeSeq_last hr _ _ j hj]
      exact Ideal.mem_sup_left (Ideal.subset_span rfl)
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (hle_sup ht_mem)
  obtain ⟨h, rfl⟩ := Ideal.mem_span_singleton.mp hu
  have hv0 : ev1S hr C i m v = 0 := by
    have hker : v ∈ RingHom.ker (ev1S hr C i m).toRingHom := by
      rw [ker_ev1S]; exact hv
    exact hker
  have hev := congrArg (ev1S hr C i m) huv
  rw [map_add, hv0, add_zero, map_mul, map_sub, ev1S_nodeParamTh, AlgHom.commutes, hw] at hev
  have hlin_eq : algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (C.toothPt i m)) =
      algebraMap k[X] (RatFunc k) Polynomial.X - algebraMap k (RatFunc k) (C.toothPt i m) := by
    rw [map_sub, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  have hlin_ne : algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (C.toothPt i m)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero _)
  have hev_one : ev1S hr C i m (h * w) = ev1S hr C i m 1 := by
    rw [map_mul, map_one]
    apply mul_left_cancel₀ hlin_ne
    rw [← hlin_eq] at hev
    calc algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (C.toothPt i m)) *
            (ev1S hr C i m h * ev1S hr C i m w)
        = algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (C.toothPt i m)) *
            ev1S hr C i m w * ev1S hr C i m h := by ring
      _ = algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (C.toothPt i m)) := hev
      _ = algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (C.toothPt i m)) * 1 :=
            (mul_one _).symm
  have hpt := evNodePt0_eq_of_ev1S_eq hr C i m hev_one
  rw [map_mul, map_one] at hpt
  exact right_ne_zero_of_mul_eq_one hpt

/-- Chosen cofactor `w_b` in `ev0S(b) = (X - C (C.spinePt i m)) * ev0S(w_b)`. -/
noncomputable def nodeWb (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2)) :
    Localization.Away (sNode0 hr C i m) :=
  (exists_nodeWb hr C i m).choose

/-- Chosen cofactor `w_a` in `ev1S(a) = (X - C (C.toothPt i m)) * ev1S(w_a)`. -/
noncomputable def nodeWa (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2)) :
    Localization.Away (sNode0 hr C i m) :=
  (exists_nodeWa hr C i m).choose

/-- Spine-branch uniformizer factorization of `nodeB0` via `nodeWb`. -/
theorem ev0S_nodeB0_eq (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2)) :
    ev0S hr C i m (algebraMap (MvPolynomial (Fin r) k) _ (nodeB0 hr C i m)) =
      algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (C.spinePt i m)) *
        ev0S hr C i m (nodeWb hr C i m) :=
  (exists_nodeWb hr C i m).choose_spec.1

/-- The spine uniformizer cofactor `nodeWb` does not vanish at `nodePt C 0 i m`. -/
theorem evNodePt0_nodeWb_ne_zero (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) :
    evNodePt0 hr C i m (nodeWb hr C i m) ≠ 0 :=
  (exists_nodeWb hr C i m).choose_spec.2

/-- Tooth-branch uniformizer factorization of `nodeA0` via `nodeWa`. -/
theorem ev1S_nodeA0_eq (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2)) :
    ev1S hr C i m (algebraMap (MvPolynomial (Fin r) k) _ (nodeA0 hr C i m)) =
      algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (C.toothPt i m)) *
        ev1S hr C i m (nodeWa hr C i m) :=
  (exists_nodeWa hr C i m).choose_spec.1

/-- The tooth uniformizer cofactor `nodeWa` does not vanish at `nodePt C 0 i m`. -/
theorem evNodePt0_nodeWa_ne_zero (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) :
    evNodePt0 hr C i m (nodeWa hr C i m) ≠ 0 :=
  (exists_nodeWa hr C i m).choose_spec.2

/-- Local Veronese generators on the spine lifted to `Localization.Away (sNode0 hr C i m)`. -/
noncomputable def nodeVerSp (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2)) :
    Fin (r - 1) → Localization.Away (sNode0 hr C i m) :=
  locAwayLiftOfDvd (compLin0_dvd_sNode0 hr C i m) ∘ compLocalGen0 hr C 0 0

/-- Local Veronese generators on tooth `i.succ` lifted to `Localization.Away (sNode0 hr C i m)`. -/
noncomputable def nodeVerTh (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2)) :
    Fin (r - 1) → Localization.Away (sNode0 hr C i m) :=
  locAwayLiftOfDvd (compLinTooth_dvd_sNode0 hr C i m) ∘ compLocalGen0 hr C i.succ 0

/-- Existence of mutually inverse change-of-basis matrices on `D(sNode0 hr C i m)` relating
the local spine generators `(g, a)` and `nodeVerSp` modulo the localized ideal
`compIdeal0 C 0`. -/
theorem exists_nodeMatSp (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) :
    let S := Localization.Away (sNode0 hr C i m)
    let eSp : Fin (r - 1) → S :=
      algebraMap (MvPolynomial (Fin r) k) S ∘ nodeSeq hr (nodeG0 hr C i m) (nodeA0 hr C i m)
    ∃ M N : Matrix (Fin (r - 1)) (Fin (r - 1)) S,
      (∀ j, eSp j = ∑ l, M j l * nodeVerSp hr C i m l) ∧
      (∀ l, nodeVerSp hr C i m l = ∑ j, N l j * eSp j) ∧
      (∀ j l, (M * N) j l - (1 : Matrix _ _ S) j l ∈
        Ideal.map (algebraMap (MvPolynomial (Fin r) k) S) (compIdeal0 C 0)) ∧
      (∀ j l, (N * M) j l - (1 : Matrix _ _ S) j l ∈
        Ideal.map (algebraMap (MvPolynomial (Fin r) k) S) (compIdeal0 C 0)) := by
  let S := Localization.Away (sNode0 hr C i m)
  let eSp : Fin (r - 1) → S :=
    algebraMap (MvPolynomial (Fin r) k) S ∘ nodeSeq hr (nodeG0 hr C i m) (nodeA0 hr C i m)
  have hspan_f : Ideal.span (Set.range (nodeVerSp hr C i m)) =
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) S) (compIdeal0 C 0) := by
    have hdvd := compLin0_dvd_sNode0 hr C i m
    rw [← map_ideal_locAwayLiftOfDvd hdvd (compIdeal0 C 0),
      show compIdeal0 C 0 = RingHom.ker (evChartComp C 0 0).toRingHom from rfl,
      ← span_compLocalGen0 hr C 0 0 (compF_ne_zero C 0), Ideal.map_span, ← Set.range_comp]
    rfl
  have hspan_e : Ideal.span (Set.range eSp) =
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) S) (compIdeal0 C 0) :=
    (map_compIdeal0_spine_sNode0 hr C i m).symm
  have hreg_f : IsRegSeq (nodeVerSp hr C i m) :=
    isRegSeq_locAwayLiftOfDvd (compLin0_dvd_sNode0 hr C i m) (isRegSeq_compLocalGen0 hr C 0 0)
  have hreg_e : IsRegSeq eSp := by
    have ht := (isRegSeq_nodeTuple0 hr C i m).take (m := r - 1) (by omega)
    convert ht using 1
    funext j
    change algebraMap (MvPolynomial (Fin r) k) S
      (nodeSeq hr (nodeG0 hr C i m) (nodeA0 hr C i m) j) =
      algebraMap (MvPolynomial (Fin r) k) S (nodeTuple0 hr C i m ⟨j.val, by omega⟩)
    rw [nodeTuple0_def, nodeTuple_eq_nodeSeq]
  obtain ⟨M, N, h1, h2, h3, h4⟩ :=
    exists_change_of_basis_matrices (hspan_f.trans hspan_e.symm) hreg_f hreg_e
  rw [hspan_e] at h3
  rw [hspan_f] at h4
  exact ⟨M, N, h1, h2, h3, h4⟩

/-- Existence of mutually inverse change-of-basis matrices on `D(sNode0 hr C i m)` relating
the local tooth generators `(g, b)` and `nodeVerTh` modulo the localized ideal
`compIdeal0 C i.succ`. -/
theorem exists_nodeMatTh (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) :
    let S := Localization.Away (sNode0 hr C i m)
    let eTh : Fin (r - 1) → S :=
      algebraMap (MvPolynomial (Fin r) k) S ∘ nodeSeq hr (nodeG0 hr C i m) (nodeB0 hr C i m)
    ∃ M N : Matrix (Fin (r - 1)) (Fin (r - 1)) S,
      (∀ j, eTh j = ∑ l, M j l * nodeVerTh hr C i m l) ∧
      (∀ l, nodeVerTh hr C i m l = ∑ j, N l j * eTh j) ∧
      (∀ j l, (M * N) j l - (1 : Matrix _ _ S) j l ∈
        Ideal.map (algebraMap (MvPolynomial (Fin r) k) S) (compIdeal0 C i.succ)) ∧
      (∀ j l, (N * M) j l - (1 : Matrix _ _ S) j l ∈
        Ideal.map (algebraMap (MvPolynomial (Fin r) k) S) (compIdeal0 C i.succ)) := by
  let S := Localization.Away (sNode0 hr C i m)
  let eTh : Fin (r - 1) → S :=
    algebraMap (MvPolynomial (Fin r) k) S ∘ nodeSeq hr (nodeG0 hr C i m) (nodeB0 hr C i m)
  have hspan_f : Ideal.span (Set.range (nodeVerTh hr C i m)) =
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) S) (compIdeal0 C i.succ) := by
    have hdvd := compLinTooth_dvd_sNode0 hr C i m
    rw [← map_ideal_locAwayLiftOfDvd hdvd (compIdeal0 C i.succ),
      show compIdeal0 C i.succ = RingHom.ker (evChartComp C i.succ 0).toRingHom from rfl,
      ← span_compLocalGen0 hr C i.succ 0 (compF_ne_zero C i.succ), Ideal.map_span, ← Set.range_comp]
    rfl
  have hspan_e : Ideal.span (Set.range eTh) =
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) S) (compIdeal0 C i.succ) :=
    (map_compIdeal0_tooth_sNode0 hr C i m).symm
  have hreg_f : IsRegSeq (nodeVerTh hr C i m) :=
    isRegSeq_locAwayLiftOfDvd (compLinTooth_dvd_sNode0 hr C i m)
      (isRegSeq_compLocalGen0 hr C i.succ 0)
  have hreg_e : IsRegSeq eTh := by
    have ht := (isRegSeq_nodeTuple0_swap hr C i m).take (m := r - 1) (by omega)
    convert ht using 1
    funext j
    change algebraMap (MvPolynomial (Fin r) k) S
      (nodeSeq hr (nodeG0 hr C i m) (nodeB0 hr C i m) j) =
      algebraMap (MvPolynomial (Fin r) k) S
        (nodeTuple hr (nodeG0 hr C i m) (nodeB0 hr C i m) (nodeA0 hr C i m) ⟨j.val, by omega⟩)
    rw [nodeTuple_eq_nodeSeq]
  obtain ⟨M, N, h1, h2, h3, h4⟩ :=
    exists_change_of_basis_matrices (hspan_f.trans hspan_e.symm) hreg_f hreg_e
  rw [hspan_e] at h3
  rw [hspan_f] at h4
  exact ⟨M, N, h1, h2, h3, h4⟩

/-- Change-of-basis matrix expressing `(g, a)` in terms of `nodeVerSp` on `D(sNode0 hr C i m)`. -/
noncomputable def nodeMatSp (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2)) :
    Matrix (Fin (r - 1)) (Fin (r - 1)) (Localization.Away (sNode0 hr C i m)) :=
  (exists_nodeMatSp hr C i m).choose

/-- Inverse change-of-basis matrix expressing `nodeVerSp` in terms of `(g, a)`. -/
noncomputable def nodeInvSp (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2)) :
    Matrix (Fin (r - 1)) (Fin (r - 1)) (Localization.Away (sNode0 hr C i m)) :=
  (exists_nodeMatSp hr C i m).choose_spec.choose

/-- Change-of-basis matrix expressing `(g, b)` in terms of `nodeVerTh` on `D(sNode0 hr C i m)`. -/
noncomputable def nodeMatTh (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2)) :
    Matrix (Fin (r - 1)) (Fin (r - 1)) (Localization.Away (sNode0 hr C i m)) :=
  (exists_nodeMatTh hr C i m).choose

/-- Inverse change-of-basis matrix expressing `nodeVerTh` in terms of `(g, b)`. -/
noncomputable def nodeInvTh (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2)) :
    Matrix (Fin (r - 1)) (Fin (r - 1)) (Localization.Away (sNode0 hr C i m)) :=
  (exists_nodeMatTh hr C i m).choose_spec.choose

/-- Expresses the `j`-th spine node generator `(g, a)` as a `nodeMatSp`-linear combination of
`nodeVerSp`. -/
theorem nodeMatSp_eq (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2))
    (j : Fin (r - 1)) :
    algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i m))
        (nodeSeq hr (nodeG0 hr C i m) (nodeA0 hr C i m) j) =
      ∑ l, nodeMatSp hr C i m j l * nodeVerSp hr C i m l :=
  (exists_nodeMatSp hr C i m).choose_spec.choose_spec.1 j

/-- Expresses the `l`-th lifted Veronese spine generator `nodeVerSp` as a `nodeInvSp`-linear
combination of the spine node generators `(g, a)`. -/
theorem nodeInvSp_eq (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2))
    (l : Fin (r - 1)) :
    nodeVerSp hr C i m l =
      ∑ j, nodeInvSp hr C i m l j *
        algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i m))
          (nodeSeq hr (nodeG0 hr C i m) (nodeA0 hr C i m) j) :=
  (exists_nodeMatSp hr C i m).choose_spec.choose_spec.2.1 l

/-- Expresses the `j`-th tooth node generator `(g, b)` as a `nodeMatTh`-linear combination of
`nodeVerTh`. -/
theorem nodeMatTh_eq (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2))
    (j : Fin (r - 1)) :
    algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i m))
        (nodeSeq hr (nodeG0 hr C i m) (nodeB0 hr C i m) j) =
      ∑ l, nodeMatTh hr C i m j l * nodeVerTh hr C i m l :=
  (exists_nodeMatTh hr C i m).choose_spec.choose_spec.1 j

/-- Expresses the `l`-th lifted Veronese tooth generator `nodeVerTh` as a `nodeInvTh`-linear
combination of the tooth node generators `(g, b)`. -/
theorem nodeInvTh_eq (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2))
    (l : Fin (r - 1)) :
    nodeVerTh hr C i m l =
      ∑ j, nodeInvTh hr C i m l j *
        algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i m))
          (nodeSeq hr (nodeG0 hr C i m) (nodeB0 hr C i m) j) :=
  (exists_nodeMatTh hr C i m).choose_spec.choose_spec.2.1 l

/-- The product `nodeMatSp * nodeInvSp` evaluates to the identity matrix along the spine via
`ev0S`. -/
theorem nodeMatSp_mul_nodeInvSp_ev0S (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) :
    (nodeMatSp hr C i m).map (ev0S hr C i m) * (nodeInvSp hr C i m).map (ev0S hr C i m) = 1 := by
  rw [← Matrix.map_mul]
  ext j l
  have hmem := (exists_nodeMatSp hr C i m).choose_spec.choose_spec.2.2.1 j l
  have hker : (nodeMatSp hr C i m * nodeInvSp hr C i m) j l - (1 : Matrix _ _ _) j l ∈
      RingHom.ker (ev0S hr C i m).toRingHom := by
    rw [ker_ev0S]; exact hmem
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, sub_eq_zero] at hker
  simp only [Matrix.map_apply]
  rw [hker]
  by_cases hjl : j = l <;> simp [Matrix.one_apply, hjl]

/-- The product `nodeInvSp * nodeMatSp` evaluates to the identity matrix along the spine via
`ev0S`. -/
theorem nodeInvSp_mul_nodeMatSp_ev0S (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) :
    (nodeInvSp hr C i m).map (ev0S hr C i m) * (nodeMatSp hr C i m).map (ev0S hr C i m) = 1 := by
  rw [← Matrix.map_mul]
  ext j l
  have hmem := (exists_nodeMatSp hr C i m).choose_spec.choose_spec.2.2.2 j l
  have hker : (nodeInvSp hr C i m * nodeMatSp hr C i m) j l - (1 : Matrix _ _ _) j l ∈
      RingHom.ker (ev0S hr C i m).toRingHom := by
    rw [ker_ev0S]; exact hmem
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, sub_eq_zero] at hker
  simp only [Matrix.map_apply]
  rw [hker]
  by_cases hjl : j = l <;> simp [Matrix.one_apply, hjl]

/-- The product `nodeMatSp * nodeInvSp` evaluates to the identity matrix at `nodePt C 0 i m` via
`evNodePt0`. -/
theorem nodeMatSp_mul_nodeInvSp_pt (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) :
    (nodeMatSp hr C i m).map (evNodePt0 hr C i m) *
      (nodeInvSp hr C i m).map (evNodePt0 hr C i m) = 1 := by
  rw [← Matrix.map_mul]
  ext j l
  have h := congrFun (congrFun (nodeMatSp_mul_nodeInvSp_ev0S hr C i m) j) l
  rw [← Matrix.map_mul] at h
  simp only [Matrix.map_apply] at h ⊢
  have h1 : ev0S hr C i m ((nodeMatSp hr C i m * nodeInvSp hr C i m) j l) =
      ev0S hr C i m ((1 : Matrix (Fin (r - 1)) (Fin (r - 1)) _) j l) := by
    rw [h]; by_cases hjl : j = l <;> simp [Matrix.one_apply, hjl]
  rw [evNodePt0_eq_of_ev0S_eq hr C i m h1]
  by_cases hjl : j = l <;> simp [Matrix.one_apply, hjl]

/-- The product `nodeMatTh * nodeInvTh` evaluates to the identity matrix along tooth `i.succ` via
`ev1S`. -/
theorem nodeMatTh_mul_nodeInvTh_ev1S (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) :
    (nodeMatTh hr C i m).map (ev1S hr C i m) * (nodeInvTh hr C i m).map (ev1S hr C i m) = 1 := by
  rw [← Matrix.map_mul]
  ext j l
  have hmem := (exists_nodeMatTh hr C i m).choose_spec.choose_spec.2.2.1 j l
  have hker : (nodeMatTh hr C i m * nodeInvTh hr C i m) j l - (1 : Matrix _ _ _) j l ∈
      RingHom.ker (ev1S hr C i m).toRingHom := by
    rw [ker_ev1S]; exact hmem
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, sub_eq_zero] at hker
  simp only [Matrix.map_apply]
  rw [hker]
  by_cases hjl : j = l <;> simp [Matrix.one_apply, hjl]

/-- The product `nodeInvTh * nodeMatTh` evaluates to the identity matrix along tooth `i.succ` via
`ev1S`. -/
theorem nodeInvTh_mul_nodeMatTh_ev1S (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) :
    (nodeInvTh hr C i m).map (ev1S hr C i m) * (nodeMatTh hr C i m).map (ev1S hr C i m) = 1 := by
  rw [← Matrix.map_mul]
  ext j l
  have hmem := (exists_nodeMatTh hr C i m).choose_spec.choose_spec.2.2.2 j l
  have hker : (nodeInvTh hr C i m * nodeMatTh hr C i m) j l - (1 : Matrix _ _ _) j l ∈
      RingHom.ker (ev1S hr C i m).toRingHom := by
    rw [ker_ev1S]; exact hmem
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, sub_eq_zero] at hker
  simp only [Matrix.map_apply]
  rw [hker]
  by_cases hjl : j = l <;> simp [Matrix.one_apply, hjl]

/-- The product `nodeMatTh * nodeInvTh` evaluates to the identity matrix at `nodePt C 0 i m` via
`evNodePt0`. -/
theorem nodeMatTh_mul_nodeInvTh_pt (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) :
    (nodeMatTh hr C i m).map (evNodePt0 hr C i m) *
      (nodeInvTh hr C i m).map (evNodePt0 hr C i m) = 1 := by
  rw [← Matrix.map_mul]
  ext j l
  have h := congrFun (congrFun (nodeMatTh_mul_nodeInvTh_ev1S hr C i m) j) l
  rw [← Matrix.map_mul] at h
  simp only [Matrix.map_apply] at h ⊢
  have h1 : ev1S hr C i m ((nodeMatTh hr C i m * nodeInvTh hr C i m) j l) =
      ev1S hr C i m ((1 : Matrix (Fin (r - 1)) (Fin (r - 1)) _) j l) := by
    rw [h]; by_cases hjl : j = l <;> simp [Matrix.one_apply, hjl]
  rw [evNodePt0_eq_of_ev1S_eq hr C i m h1]
  by_cases hjl : j = l <;> simp [Matrix.one_apply, hjl]

/-- Multiplying a lifted spine Veronese generator `nodeVerSp` by `nodeB0` lands in the localized
comb ideal `combIdeal0 C` on `D(sNode0 hr C i m)`. -/
theorem nodeB0_mul_nodeVerSp_mem (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) (l : Fin (r - 1)) :
    algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i m)) (nodeB0 hr C i m) *
        nodeVerSp hr C i m l ∈
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i m)))
        (combIdeal0 C) := by
  rw [map_combIdeal0_sNode0_eq_inf hr C i m, Ideal.mem_inf]
  refine ⟨Ideal.mul_mem_left _ _ ?_,
    Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (nodeB0_mem ..))⟩
  have hmem := nodeInvSp_eq hr C i m l
  rw [hmem, map_compIdeal0_spine_sNode0 hr C i m]
  exact Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

/-- Multiplying a lifted tooth Veronese generator `nodeVerTh` by `nodeA0` lands in the localized
comb ideal `combIdeal0 C` on `D(sNode0 hr C i m)`. -/
theorem nodeA0_mul_nodeVerTh_mem (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) (l : Fin (r - 1)) :
    algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i m)) (nodeA0 hr C i m) *
        nodeVerTh hr C i m l ∈
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i m)))
        (combIdeal0 C) := by
  rw [map_combIdeal0_sNode0_eq_inf hr C i m, Ideal.mem_inf]
  refine ⟨Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (nodeA0_mem ..)),
    Ideal.mul_mem_left _ _ ?_⟩
  have hmem := nodeInvTh_eq hr C i m l
  rw [hmem, map_compIdeal0_tooth_sNode0 hr C i m]
  exact Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

/-- Each local node regular-sequence generator `nodeSeq0 hr C i m j` lies in the localized comb
ideal `combIdeal0 C` on `D(sNode0 hr C i m)`. -/
theorem nodeSeq0_mem_I_S (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2))
    (j : Fin (r - 1)) :
    algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i m))
        (nodeSeq0 hr C i m j) ∈
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i m)))
        (combIdeal0 C) := by
  rw [map_combIdeal0_sNode0 hr C i m]
  exact Ideal.subset_span ⟨j, rfl⟩

private theorem nodeB0_mul_nodeVerSp_eq_sum (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) (l : Fin (r - 1)) :
    let S := Localization.Away (sNode0 hr C i m)
    let I_S := Ideal.map (algebraMap (MvPolynomial (Fin r) k) S) (combIdeal0 C)
    (⟨algebraMap (MvPolynomial (Fin r) k) S (nodeB0 hr C i m) *
        nodeVerSp hr C i m l, nodeB0_mul_nodeVerSp_mem hr C i m l⟩ : I_S) =
      ∑ j : Fin (r - 1),
        (if j.val < r - 2 then
          nodeInvSp hr C i m l j * algebraMap (MvPolynomial (Fin r) k) S (nodeB0 hr C i m)
        else nodeInvSp hr C i m l j) •
          ⟨algebraMap (MvPolynomial (Fin r) k) S (nodeSeq0 hr C i m j),
            nodeSeq0_mem_I_S hr C i m j⟩ := by
  let S := Localization.Away (sNode0 hr C i m)
  apply Subtype.ext
  rw [Submodule.coe_sum]
  simp only [Submodule.coe_smul, smul_eq_mul]
  rw [nodeInvSp_eq hr C i m l, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j.val < r - 2
  · simp only [hj, ↓reduceIte, nodeSeq0_def]
    rw [nodeSeq_of_lt hr _ _ j hj, nodeSeq_of_lt hr _ _ j hj]
    ring
  · simp only [hj, ↓reduceIte, nodeSeq0_def]
    rw [nodeSeq_last hr _ _ j hj, nodeSeq_last hr _ _ j hj, map_mul]
    ring

private theorem nodeA0_mul_nodeVerTh_eq_sum (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) (l : Fin (r - 1)) :
    let S := Localization.Away (sNode0 hr C i m)
    let I_S := Ideal.map (algebraMap (MvPolynomial (Fin r) k) S) (combIdeal0 C)
    (⟨algebraMap (MvPolynomial (Fin r) k) S (nodeA0 hr C i m) *
        nodeVerTh hr C i m l, nodeA0_mul_nodeVerTh_mem hr C i m l⟩ : I_S) =
      ∑ j : Fin (r - 1),
        (if j.val < r - 2 then
          nodeInvTh hr C i m l j * algebraMap (MvPolynomial (Fin r) k) S (nodeA0 hr C i m)
        else nodeInvTh hr C i m l j) •
          ⟨algebraMap (MvPolynomial (Fin r) k) S (nodeSeq0 hr C i m j),
            nodeSeq0_mem_I_S hr C i m j⟩ := by
  let S := Localization.Away (sNode0 hr C i m)
  apply Subtype.ext
  rw [Submodule.coe_sum]
  simp only [Submodule.coe_smul, smul_eq_mul]
  rw [nodeInvTh_eq hr C i m l, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j.val < r - 2
  · simp only [hj, ↓reduceIte, nodeSeq0_def]
    rw [nodeSeq_of_lt hr _ _ j hj, nodeSeq_of_lt hr _ _ j hj]
    ring
  · simp only [hj, ↓reduceIte, nodeSeq0_def]
    rw [nodeSeq_last hr _ _ j hj, nodeSeq_last hr _ _ j hj, map_mul]
    ring

/-- The chart-`0` comb ideal `combIdeal0 C` is contained in the kernel of `evChartComp C α 0` for
every component `α`. -/
theorem combIdeal0_le_ker (C : RationalComb k r s) (α : Fin (s + 1)) :
    combIdeal0 C ≤ RingHom.ker (evChartComp C α 0).toRingHom :=
  (combIdeal0_eq_iInf C).le.trans (iInf_le (fun β ↦ compIdeal0 C β) α)

/-- The chart-`1` comb ideal `combIdeal1 C` is contained in the kernel of
`evChartComp C α (Fin.last r)` for every component `α`. -/
theorem combIdeal1_le_ker (C : RationalComb k r s) (α : Fin (s + 1)) :
    combIdeal1 C ≤ RingHom.ker (evChartComp C α (Fin.last r)).toRingHom :=
  (combIdeal1_eq_iInf C).le.trans (iInf_le (fun β ↦ compIdeal1 C β) α)

/-- **Local node normal-bundle synthesis**: given `u_sp, u_th : Fin (r - 1) → RatFunc k` whose
transformed node coordinates lift to `y_sp, y_th : Fin (r - 1) → S` with matching node values,
there exists a normal section `φ` on `S = Localization.Away (sNode0 hr C i m)` realizing
`u_sp` on the spine, `u_th` on tooth `i.succ`, and `evNodePt0 (y_sp ⟨r - 2, _⟩)` on `a * b`. -/
theorem exists_nodeNormal0_of_u (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2))
    (u_sp u_th : Fin (r - 1) → RatFunc k)
    (y_sp y_th : Fin (r - 1) → Localization.Away (sNode0 hr C i m))
    (hsp_lt : ∀ j : Fin (r - 1), j.val < r - 2 →
      ev0S hr C i m (y_sp j) = ((nodeMatSp hr C i m).map (ev0S hr C i m)).mulVec u_sp j)
    (hsp_last : ev0S hr C i m (y_sp ⟨r - 2, by omega⟩) =
      ev0S hr C i m (algebraMap (MvPolynomial (Fin r) k) _ (nodeB0 hr C i m)) *
        ((nodeMatSp hr C i m).map (ev0S hr C i m)).mulVec u_sp ⟨r - 2, by omega⟩)
    (hth_lt : ∀ j : Fin (r - 1), j.val < r - 2 →
      ev1S hr C i m (y_th j) = ((nodeMatTh hr C i m).map (ev1S hr C i m)).mulVec u_th j)
    (hth_last : ev1S hr C i m (y_th ⟨r - 2, by omega⟩) =
      ev1S hr C i m (algebraMap (MvPolynomial (Fin r) k) _ (nodeA0 hr C i m)) *
        ((nodeMatTh hr C i m).map (ev1S hr C i m)).mulVec u_th ⟨r - 2, by omega⟩)
    (hmatch : ∀ j : Fin (r - 1), evNodePt0 hr C i m (y_sp j) = evNodePt0 hr C i m (y_th j)) :
    let S := Localization.Away (sNode0 hr C i m)
    let I_S := Ideal.map (algebraMap (MvPolynomial (Fin r) k) S) (combIdeal0 C)
    ∃ φ : I_S →ₗ[S] (S ⧸ I_S),
      (∀ l : Fin (r - 1),
        evLocCompQuot C 0 0 (combIdeal0 C) (combIdeal0_le_ker C 0)
          (sNode0 hr C i m) (sNode0_ev0_ne_zero hr C i m)
          (φ ⟨algebraMap (MvPolynomial (Fin r) k) S (nodeB0 hr C i m) * nodeVerSp hr C i m l,
            nodeB0_mul_nodeVerSp_mem hr C i m l⟩) =
          ev0S hr C i m (algebraMap (MvPolynomial (Fin r) k) S (nodeB0 hr C i m)) * u_sp l) ∧
      (∀ l : Fin (r - 1),
        evLocCompQuot C i.succ 0 (combIdeal0 C) (combIdeal0_le_ker C i.succ)
          (sNode0 hr C i m) (sNode0_ev1_ne_zero hr C i m)
          (φ ⟨algebraMap (MvPolynomial (Fin r) k) S (nodeA0 hr C i m) * nodeVerTh hr C i m l,
            nodeA0_mul_nodeVerTh_mem hr C i m l⟩) =
          ev1S hr C i m (algebraMap (MvPolynomial (Fin r) k) S (nodeA0 hr C i m)) * u_th l) ∧
      evalAtNodePt0 hr C i m
        (φ ⟨algebraMap (MvPolynomial (Fin r) k) S (nodeA0 hr C i m * nodeB0 hr C i m),
          by
            rw [← nodeSeq0_last hr C i m]
            exact nodeSeq0_mem_I_S hr C i m ⟨r - 2, by omega⟩⟩) =
        evNodePt0 hr C i m (y_sp ⟨r - 2, by omega⟩) := by
  let S := Localization.Away (sNode0 hr C i m)
  let I_S := Ideal.map (algebraMap (MvPolynomial (Fin r) k) S) (combIdeal0 C)
  have hglue : ∀ j : Fin (r - 1), ∃ y : S,
      ev0S hr C i m y = ev0S hr C i m (y_sp j) ∧ ev1S hr C i m y = ev1S hr C i m (y_th j) :=
    fun j ↦ exists_glued_mod_I_S hr C i m (hmatch j)
  choose y hy0 hy1 using hglue
  obtain ⟨φ, hφ, _⟩ := exists_normal_of_isRegSeq (map_combIdeal0_sNode0 hr C i m)
    (isRegSeq_nodeSeq0 hr C i m) (fun j ↦ Ideal.Quotient.mk I_S (y j))
  have hφ' : ∀ j : Fin (r - 1),
      φ ⟨algebraMap (MvPolynomial (Fin r) k) S (nodeSeq0 hr C i m j),
          nodeSeq0_mem_I_S hr C i m j⟩ = Ideal.Quotient.mk I_S (y j) := hφ
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro l
    rw [nodeB0_mul_nodeVerSp_eq_sum hr C i m l, map_sum, map_sum]
    have hterm : ∀ j : Fin (r - 1),
        evLocCompQuot C 0 0 (combIdeal0 C) (combIdeal0_le_ker C 0)
          (sNode0 hr C i m) (sNode0_ev0_ne_zero hr C i m)
          (φ ((if j.val < r - 2 then
              nodeInvSp hr C i m l j *
                algebraMap (MvPolynomial (Fin r) k) S (nodeB0 hr C i m)
            else nodeInvSp hr C i m l j) •
              ⟨algebraMap (MvPolynomial (Fin r) k) S (nodeSeq0 hr C i m j),
                nodeSeq0_mem_I_S hr C i m j⟩)) =
        ev0S hr C i m (algebraMap (MvPolynomial (Fin r) k) S (nodeB0 hr C i m)) *
          (ev0S hr C i m (nodeInvSp hr C i m l j) *
            ((nodeMatSp hr C i m).map (ev0S hr C i m)).mulVec u_sp j) := fun j ↦ by
      rw [LinearMap.map_smul, hφ' j, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
        ← map_mul, evLocCompQuot_mk, map_mul]
      change ev0S hr C i m _ * ev0S hr C i m (y j) = _
      rw [hy0 j]
      by_cases hj : j.val < r - 2
      · simp only [hj, ↓reduceIte, map_mul, hsp_lt j hj]; ring
      · have hjeq : j = ⟨r - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
        simp only [hj, ↓reduceIte]
        rw [hjeq, hsp_last]; ring
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum]
    congr 1
    have hmv : (((nodeInvSp hr C i m).map (ev0S hr C i m) *
        (nodeMatSp hr C i m).map (ev0S hr C i m)).mulVec u_sp) l = u_sp l := by
      rw [nodeInvSp_mul_nodeMatSp_ev0S hr C i m, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec] at hmv
    exact hmv
  · intro l
    rw [nodeA0_mul_nodeVerTh_eq_sum hr C i m l, map_sum, map_sum]
    have hterm : ∀ j : Fin (r - 1),
        evLocCompQuot C i.succ 0 (combIdeal0 C) (combIdeal0_le_ker C i.succ)
          (sNode0 hr C i m) (sNode0_ev1_ne_zero hr C i m)
          (φ ((if j.val < r - 2 then
              nodeInvTh hr C i m l j *
                algebraMap (MvPolynomial (Fin r) k) S (nodeA0 hr C i m)
            else nodeInvTh hr C i m l j) •
              ⟨algebraMap (MvPolynomial (Fin r) k) S (nodeSeq0 hr C i m j),
                nodeSeq0_mem_I_S hr C i m j⟩)) =
        ev1S hr C i m (algebraMap (MvPolynomial (Fin r) k) S (nodeA0 hr C i m)) *
          (ev1S hr C i m (nodeInvTh hr C i m l j) *
            ((nodeMatTh hr C i m).map (ev1S hr C i m)).mulVec u_th j) := fun j ↦ by
      rw [LinearMap.map_smul, hφ' j, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
        ← map_mul, evLocCompQuot_mk, map_mul]
      change ev1S hr C i m _ * ev1S hr C i m (y j) = _
      rw [hy1 j]
      by_cases hj : j.val < r - 2
      · simp only [hj, ↓reduceIte, map_mul, hth_lt j hj]; ring
      · have hjeq : j = ⟨r - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
        simp only [hj, ↓reduceIte]
        rw [hjeq, hth_last]; ring
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum]
    congr 1
    have hmv : (((nodeInvTh hr C i m).map (ev1S hr C i m) *
        (nodeMatTh hr C i m).map (ev1S hr C i m)).mulVec u_th) l = u_th l := by
      rw [nodeInvTh_mul_nodeMatTh_ev1S hr C i m, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec] at hmv
    exact hmv
  · have harg : (⟨algebraMap (MvPolynomial (Fin r) k) S (nodeA0 hr C i m * nodeB0 hr C i m),
          by rw [← nodeSeq0_last hr C i m]; exact nodeSeq0_mem_I_S hr C i m ⟨r - 2, by omega⟩⟩ :
          I_S) =
        ⟨algebraMap (MvPolynomial (Fin r) k) S (nodeSeq0 hr C i m ⟨r - 2, by omega⟩),
          nodeSeq0_mem_I_S hr C i m ⟨r - 2, by omega⟩⟩ :=
      Subtype.ext (by dsimp only; rw [nodeSeq0_last hr C i m])
    rw [harg, hφ' ⟨r - 2, by omega⟩, evalAtNodePt0_mk]
    exact evNodePt0_eq_of_ev0S_eq hr C i m (hy0 ⟨r - 2, by omega⟩)

/-- **Local node regularity analysis**: if a normal section `φ` on `D(sNode0 hr C i m)` vanishes
at `nodePt C 0 i m` on `a * b`, then its induced `compLocalGen0` coordinates on both the spine
and tooth `i.succ` are regular at `C.spinePt i m` (resp. `C.toothPt i m`). -/
theorem nodeNormal0_u_regular_of_eval_zero (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2))
    (φ :
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i m)))
          (combIdeal0 C) →ₗ[Localization.Away (sNode0 hr C i m)]
        (Localization.Away (sNode0 hr C i m) ⧸
          Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i m)))
            (combIdeal0 C)))
    (h0 : evalAtNodePt0 hr C i m
      (φ ⟨algebraMap (MvPolynomial (Fin r) k) _ (nodeA0 hr C i m * nodeB0 hr C i m),
        by
          rw [← nodeSeq0_last hr C i m]
          exact nodeSeq0_mem_I_S hr C i m ⟨r - 2, by omega⟩⟩) = 0) :
    let S := Localization.Away (sNode0 hr C i m)
    (∀ l : Fin (r - 1), ∃ P Q : k[X], Q.eval (C.spinePt i m) ≠ 0 ∧
      (ev0S hr C i m (algebraMap (MvPolynomial (Fin r) k) S (nodeB0 hr C i m)))⁻¹ *
        evLocCompQuot C 0 0 (combIdeal0 C) (combIdeal0_le_ker C 0)
          (sNode0 hr C i m) (sNode0_ev0_ne_zero hr C i m)
          (φ ⟨algebraMap (MvPolynomial (Fin r) k) S (nodeB0 hr C i m) * nodeVerSp hr C i m l,
            nodeB0_mul_nodeVerSp_mem hr C i m l⟩) =
        algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q) ∧
    (∀ l : Fin (r - 1), ∃ P Q : k[X], Q.eval (C.toothPt i m) ≠ 0 ∧
      (ev1S hr C i m (algebraMap (MvPolynomial (Fin r) k) S (nodeA0 hr C i m)))⁻¹ *
        evLocCompQuot C i.succ 0 (combIdeal0 C) (combIdeal0_le_ker C i.succ)
          (sNode0 hr C i m) (sNode0_ev1_ne_zero hr C i m)
          (φ ⟨algebraMap (MvPolynomial (Fin r) k) S (nodeA0 hr C i m) * nodeVerTh hr C i m l,
            nodeA0_mul_nodeVerTh_mem hr C i m l⟩) =
        algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q) := by
  let S := Localization.Away (sNode0 hr C i m)
  let I_S := Ideal.map (algebraMap (MvPolynomial (Fin r) k) S) (combIdeal0 C)
  have hlift : ∀ j : Fin (r - 1), ∃ y : S,
      Ideal.Quotient.mk I_S y =
        φ ⟨algebraMap (MvPolynomial (Fin r) k) S (nodeSeq0 hr C i m j),
          nodeSeq0_mem_I_S hr C i m j⟩ :=
    fun j ↦ Ideal.Quotient.mk_surjective _
  choose y hy using hlift
  have hy_last0 : evNodePt0 hr C i m (y ⟨r - 2, by omega⟩) = 0 := by
    rw [← evalAtNodePt0_mk hr C i m, hy ⟨r - 2, by omega⟩]
    refine (congrArg (evalAtNodePt0 hr C i m) ?_).trans h0
    congr 1
    exact Subtype.ext (by dsimp only; rw [nodeSeq0_last hr C i m])
  have hreg_add : ∀ (z : k) (a b : RatFunc k),
      (∃ P Q : k[X], Q.eval z ≠ 0 ∧
        a = algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q) →
      (∃ P Q : k[X], Q.eval z ≠ 0 ∧
        b = algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q) →
      ∃ P Q : k[X], Q.eval z ≠ 0 ∧
        a + b = algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q := by
    rintro z _ _ ⟨P₁, Q₁, hQ1, rfl⟩ ⟨P₂, Q₂, hQ2, rfl⟩
    refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, by simp [hQ1, hQ2], ?_⟩
    have h1 : algebraMap k[X] (RatFunc k) Q₁ ≠ 0 :=
      RatFunc.algebraMap_ne_zero (fun h ↦ hQ1 (by simp [h]))
    have h2 : algebraMap k[X] (RatFunc k) Q₂ ≠ 0 :=
      RatFunc.algebraMap_ne_zero (fun h ↦ hQ2 (by simp [h]))
    simp only [map_add, map_mul]
    field_simp [h1, h2]
  have hreg_mul : ∀ (z : k) (a b : RatFunc k),
      (∃ P Q : k[X], Q.eval z ≠ 0 ∧
        a = algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q) →
      (∃ P Q : k[X], Q.eval z ≠ 0 ∧
        b = algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q) →
      ∃ P Q : k[X], Q.eval z ≠ 0 ∧
        a * b = algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q := by
    rintro z _ _ ⟨P₁, Q₁, hQ1, rfl⟩ ⟨P₂, Q₂, hQ2, rfl⟩
    refine ⟨P₁ * P₂, Q₁ * Q₂, by simp [hQ1, hQ2], ?_⟩
    simp only [map_mul, div_mul_div_comm]
  have hreg_sum : ∀ (z : k) (fs : Finset (Fin (r - 1))) (f : Fin (r - 1) → RatFunc k),
      (∀ j ∈ fs, ∃ P Q : k[X], Q.eval z ≠ 0 ∧
        f j = algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q) →
      ∃ P Q : k[X], Q.eval z ≠ 0 ∧
        ∑ j ∈ fs, f j = algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q := by
    intro z fs f hf
    induction fs using Finset.induction_on with
    | empty => exact ⟨0, 1, by simp, by simp⟩
    | insert a fs ha ih =>
      rw [Finset.sum_insert ha]
      exact hreg_add z _ _ (hf a (Finset.mem_insert_self a fs))
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
  constructor
  · intro l
    have hb_ne : ev0S hr C i m (algebraMap (MvPolynomial (Fin r) k) S (nodeB0 hr C i m)) ≠ 0 := by
      rw [ev0S_nodeB0_eq]
      refine mul_ne_zero (RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero _)) ?_
      intro h0
      have := evNodePt0_eq_of_ev0S_eq hr C i m (h0.trans (map_zero _).symm)
      rw [map_zero] at this
      exact evNodePt0_nodeWb_ne_zero hr C i m this
    obtain ⟨w_z, hw_z⟩ := exists_div_X_sub_spinePt_ev0S hr C i m hy_last0
    have hlast_reg : ∃ P Q : k[X], Q.eval (C.spinePt i m) ≠ 0 ∧
        (ev0S hr C i m (algebraMap (MvPolynomial (Fin r) k) S (nodeB0 hr C i m)))⁻¹ *
          ev0S hr C i m (y ⟨r - 2, by omega⟩) =
        algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q := by
      obtain ⟨P₁, Q₁, hQ1, h1, _⟩ := exists_rat_eval_of_ev0S hr C i m w_z
      obtain ⟨P₂, Q₂, hQ2, h2, hval2⟩ := exists_rat_eval_of_ev0S hr C i m (nodeWb hr C i m)
      have hP2_ne : P₂.eval (C.spinePt i m) ≠ 0 := by
        intro hz
        rw [hz, zero_div] at hval2
        exact evNodePt0_nodeWb_ne_zero hr C i m hval2.symm
      refine ⟨P₁ * Q₂, Q₁ * P₂, by simp [hQ1, hP2_ne], ?_⟩
      rw [ev0S_nodeB0_eq, hw_z, h1, h2]
      have hlin_ne : algebraMap k[X] (RatFunc k)
          (Polynomial.X - Polynomial.C (C.spinePt i m)) ≠ 0 :=
        RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero _)
      have hQ1_ne : algebraMap k[X] (RatFunc k) Q₁ ≠ 0 :=
        RatFunc.algebraMap_ne_zero (fun h ↦ hQ1 (by simp [h]))
      have hQ2_ne : algebraMap k[X] (RatFunc k) Q₂ ≠ 0 :=
        RatFunc.algebraMap_ne_zero (fun h ↦ hQ2 (by simp [h]))
      have hP2_rat : algebraMap k[X] (RatFunc k) P₂ ≠ 0 :=
        RatFunc.algebraMap_ne_zero (fun h ↦ hP2_ne (by simp [h]))
      simp only [map_mul]
      field_simp [hlin_ne, hQ1_ne, hQ2_ne, hP2_rat]
    rw [nodeB0_mul_nodeVerSp_eq_sum hr C i m l, map_sum, map_sum, Finset.mul_sum]
    refine hreg_sum (C.spinePt i m) Finset.univ _ fun j _ ↦ ?_
    rw [LinearMap.map_smul, ← hy j, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
      evLocCompQuot_mk, ← ev0S_def, map_mul]
    by_cases hj : j.val < r - 2
    · simp only [hj, ↓reduceIte, map_mul]
      have hrew : (ev0S hr C i m (algebraMap (MvPolynomial (Fin r) k) S (nodeB0 hr C i m)))⁻¹ *
            (ev0S hr C i m (nodeInvSp hr C i m l j) *
              ev0S hr C i m (algebraMap (MvPolynomial (Fin r) k) S (nodeB0 hr C i m)) *
              ev0S hr C i m (y j)) =
          ev0S hr C i m (nodeInvSp hr C i m l j * y j) := by
        rw [map_mul]; field_simp [hb_ne]
      rw [hrew]
      obtain ⟨P, Q, hQ, hPQ, _⟩ := exists_rat_eval_of_ev0S hr C i m (nodeInvSp hr C i m l j * y j)
      exact ⟨P, Q, hQ, hPQ⟩
    · have hjeq : j = ⟨r - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
      simp only [hj, ↓reduceIte]
      rw [hjeq]
      have hrew : (ev0S hr C i m (algebraMap (MvPolynomial (Fin r) k) S (nodeB0 hr C i m)))⁻¹ *
            (ev0S hr C i m (nodeInvSp hr C i m l ⟨r - 2, by omega⟩) *
              ev0S hr C i m (y ⟨r - 2, by omega⟩)) =
          ev0S hr C i m (nodeInvSp hr C i m l ⟨r - 2, by omega⟩) *
            ((ev0S hr C i m (algebraMap (MvPolynomial (Fin r) k) S (nodeB0 hr C i m)))⁻¹ *
              ev0S hr C i m (y ⟨r - 2, by omega⟩)) := by ring
      rw [hrew]
      obtain ⟨P, Q, hQ, hPQ, _⟩ :=
        exists_rat_eval_of_ev0S hr C i m (nodeInvSp hr C i m l ⟨r - 2, by omega⟩)
      exact hreg_mul (C.spinePt i m) _ _ ⟨P, Q, hQ, hPQ⟩ hlast_reg
  · intro l
    have ha_ne : ev1S hr C i m (algebraMap (MvPolynomial (Fin r) k) S (nodeA0 hr C i m)) ≠ 0 := by
      rw [ev1S_nodeA0_eq]
      refine mul_ne_zero (RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero _)) ?_
      intro h0
      have := evNodePt0_eq_of_ev1S_eq hr C i m (h0.trans (map_zero _).symm)
      rw [map_zero] at this
      exact evNodePt0_nodeWa_ne_zero hr C i m this
    obtain ⟨w_z, hw_z⟩ := exists_div_X_sub_toothPt_ev1S hr C i m hy_last0
    have hlast_reg : ∃ P Q : k[X], Q.eval (C.toothPt i m) ≠ 0 ∧
        (ev1S hr C i m (algebraMap (MvPolynomial (Fin r) k) S (nodeA0 hr C i m)))⁻¹ *
          ev1S hr C i m (y ⟨r - 2, by omega⟩) =
        algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q := by
      obtain ⟨P₁, Q₁, hQ1, h1, _⟩ := exists_rat_eval_of_ev1S hr C i m w_z
      obtain ⟨P₂, Q₂, hQ2, h2, hval2⟩ := exists_rat_eval_of_ev1S hr C i m (nodeWa hr C i m)
      have hP2_ne : P₂.eval (C.toothPt i m) ≠ 0 := by
        intro hz
        rw [hz, zero_div] at hval2
        exact evNodePt0_nodeWa_ne_zero hr C i m hval2.symm
      refine ⟨P₁ * Q₂, Q₁ * P₂, by simp [hQ1, hP2_ne], ?_⟩
      rw [ev1S_nodeA0_eq, hw_z, h1, h2]
      have hlin_ne : algebraMap k[X] (RatFunc k)
          (Polynomial.X - Polynomial.C (C.toothPt i m)) ≠ 0 :=
        RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero _)
      have hQ1_ne : algebraMap k[X] (RatFunc k) Q₁ ≠ 0 :=
        RatFunc.algebraMap_ne_zero (fun h ↦ hQ1 (by simp [h]))
      have hQ2_ne : algebraMap k[X] (RatFunc k) Q₂ ≠ 0 :=
        RatFunc.algebraMap_ne_zero (fun h ↦ hQ2 (by simp [h]))
      have hP2_rat : algebraMap k[X] (RatFunc k) P₂ ≠ 0 :=
        RatFunc.algebraMap_ne_zero (fun h ↦ hP2_ne (by simp [h]))
      simp only [map_mul]
      field_simp [hlin_ne, hQ1_ne, hQ2_ne, hP2_rat]
    rw [nodeA0_mul_nodeVerTh_eq_sum hr C i m l, map_sum, map_sum, Finset.mul_sum]
    refine hreg_sum (C.toothPt i m) Finset.univ _ fun j _ ↦ ?_
    rw [LinearMap.map_smul, ← hy j, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
      evLocCompQuot_mk, ← ev1S_def, map_mul]
    by_cases hj : j.val < r - 2
    · simp only [hj, ↓reduceIte, map_mul]
      have hrew : (ev1S hr C i m (algebraMap (MvPolynomial (Fin r) k) S (nodeA0 hr C i m)))⁻¹ *
            (ev1S hr C i m (nodeInvTh hr C i m l j) *
              ev1S hr C i m (algebraMap (MvPolynomial (Fin r) k) S (nodeA0 hr C i m)) *
              ev1S hr C i m (y j)) =
          ev1S hr C i m (nodeInvTh hr C i m l j * y j) := by
        rw [map_mul]; field_simp [ha_ne]
      rw [hrew]
      obtain ⟨P, Q, hQ, hPQ, _⟩ := exists_rat_eval_of_ev1S hr C i m (nodeInvTh hr C i m l j * y j)
      exact ⟨P, Q, hQ, hPQ⟩
    · have hjeq : j = ⟨r - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
      simp only [hj, ↓reduceIte]
      rw [hjeq]
      have hrew : (ev1S hr C i m (algebraMap (MvPolynomial (Fin r) k) S (nodeA0 hr C i m)))⁻¹ *
            (ev1S hr C i m (nodeInvTh hr C i m l ⟨r - 2, by omega⟩) *
              ev1S hr C i m (y ⟨r - 2, by omega⟩)) =
          ev1S hr C i m (nodeInvTh hr C i m l ⟨r - 2, by omega⟩) *
            ((ev1S hr C i m (algebraMap (MvPolynomial (Fin r) k) S (nodeA0 hr C i m)))⁻¹ *
              ev1S hr C i m (y ⟨r - 2, by omega⟩)) := by ring
      rw [hrew]
      obtain ⟨P, Q, hQ, hPQ, _⟩ :=
        exists_rat_eval_of_ev1S hr C i m (nodeInvTh hr C i m l ⟨r - 2, by omega⟩)
      exact hreg_mul (C.toothPt i m) _ _ ⟨P, Q, hQ, hPQ⟩ hlast_reg

end LocalNodeNormal

end AlgebraicGeometry
