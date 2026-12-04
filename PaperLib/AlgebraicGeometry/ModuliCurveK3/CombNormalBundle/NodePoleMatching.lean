module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombNodeNormal

import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Scalar Veronese Coordinates, Node Pole Lifts, and Tooth Lagrange Matching

For an aligned nodal rational comb `C : RationalComb k r s` (`r ≥ 2`), this module provides the
local scalar-coordinate and pole-matching machinery used to assemble global normal-bundle sections:

1. **Scalar Veronese coordinates** (`uFromQBase`, `qFromUBase`, `uFromQ_simplePole`,
   `nodeToothPolyU`): base-field counterparts of `uFromQ` / `qFromU`, isolation of simple poles
   in `uFromQ X`, and polynomial lifts along tooth `i.succ`.
2. **Local node pole lifts** (`exists_node_y_sp_of_pole`, `exists_node_y_th_of_pole`): given a
   prescribed nodal residue value `lam : k` and a lifted regular part on `Localization.Away sNode0`,
   constructs spine and tooth branch normal coordinates realizing `lam` at `nodePt0`.
3. **Tooth Lagrange matching** (`exists_tooth_lagrange_match`): adjusts tooth coordinates by a
   degree-`≤ r + 2` Lagrange polynomial `Δ` so that all `r - 1` node coordinates match across
   spine and tooth while preserving the prescribed nodal value at the last coordinate.

## Main declarations

* `AlgebraicGeometry.uFromQBase`, `AlgebraicGeometry.qFromUBase`,
  `AlgebraicGeometry.algebraMap_uFromQBase`, `AlgebraicGeometry.algebraMap_qFromUBase`,
  `AlgebraicGeometry.uFromQBase_qFromUBase`, `AlgebraicGeometry.qFromUBase_uFromQBase`,
  `AlgebraicGeometry.uFromQBase_nontrivial_witness`:
  base-field Veronese normal coordinate conversion, mutual inversion, and non-vacuity witness.
* `AlgebraicGeometry.uFromQ_simplePole`: simple-pole decomposition of `uFromQ X` up to a
  polynomial error in `k[X]`.
* `AlgebraicGeometry.nodeToothPolyU`, `AlgebraicGeometry.ev1S_nodeToothPolyU`,
  `AlgebraicGeometry.evNodePt0_nodeToothPolyU`: polynomial lifts of `uFromQ` along tooth `i.succ`.
* `AlgebraicGeometry.exists_node_y_sp_of_pole`, `AlgebraicGeometry.exists_node_y_th_of_pole`:
  local spine and tooth branch normal lifts with prescribed nodal value `lam`.
* `AlgebraicGeometry.exists_tooth_lagrange_match`: Lagrange polynomial adjustment matching spine
  and tooth normal coordinates at all `r + 2` nodes on tooth `i.succ`.
-/

@[expose] public section

open scoped BigOperators Polynomial

namespace AlgebraicGeometry

open PaperLib.AlgebraicGeometry (uFromQ qFromU qFromU_uFromQ uFromQ_qFromU)

section ScalarVeroneseCoord

variable {k : Type*} [Field k] {r s : ℕ}

/-- Scalar-field version of `uFromQ`: converts normalized coordinates `q : Fin (r - 1) → k`
at `c : k` into `compLocalGen0` coordinates `u : Fin (r - 1) → k`. -/
noncomputable def uFromQBase (hr : 2 ≤ r) (c : k) (q : Fin (r - 1) → k) : Fin (r - 1) → k :=
  fun b ↦ ∑ a ∈ Finset.range (b.val + 1),
    ((b.val - a + 1 : ℕ) : k) * c ^ (b.val - a) *
      q (if h : a < r - 1 then ⟨r - 2 - a, by omega⟩ else ⟨0, by omega⟩)

/-- Scalar-field version of `qFromU`: inverse of `uFromQBase` via second differences at `c : k`. -/
noncomputable def qFromUBase (hr : 2 ≤ r) (c : k) (u : Fin (r - 1) → k) : Fin (r - 1) → k :=
  let uPad : ℕ → k := fun m ↦ if h : 2 ≤ m ∧ m ≤ r then u ⟨m - 2, by omega⟩ else 0
  fun j ↦ uPad (r - j.val) - 2 * c * uPad (r - 1 - j.val) + c ^ 2 * uPad (r - 2 - j.val)

/-- Compatibility of `uFromQBase` with `uFromQ` under `algebraMap k (RatFunc k)`. -/
theorem algebraMap_uFromQBase (hr : 2 ≤ r) (c : k) (q : Fin (r - 1) → k) (l : Fin (r - 1)) :
    algebraMap k (RatFunc k) (uFromQBase hr c q l) =
      uFromQ (algebraMap k (RatFunc k) c) (fun j ↦ algebraMap k (RatFunc k) (q j)) l := by
  dsimp only [uFromQBase]
  change algebraMap k (RatFunc k) _ =
    ∑ a ∈ (Finset.range (l.val + 1)).attach,
      ((l.val - a.1 + 1 : ℕ) : RatFunc k) * (algebraMap k (RatFunc k) c) ^ (l.val - a.1) *
        algebraMap k (RatFunc k)
          (q ⟨r - 2 - a.1, by have := Finset.mem_range.mp a.2; omega⟩)
  rw [map_sum, ← Finset.sum_attach (Finset.range (l.val + 1))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have ha : a.1 < r - 1 := by have := Finset.mem_range.mp a.2; omega
  simp only [map_mul, map_pow, map_natCast, ha, ↓reduceDIte]

/-- Compatibility of `qFromUBase` with `qFromU` under `algebraMap k (RatFunc k)`. -/
theorem algebraMap_qFromUBase (hr : 2 ≤ r) (c : k) (u : Fin (r - 1) → k) (j : Fin (r - 1)) :
    algebraMap k (RatFunc k) (qFromUBase hr c u j) =
      qFromU (algebraMap k (RatFunc k) c) (fun l ↦ algebraMap k (RatFunc k) (u l)) j := by
  let uPad : ℕ → k := fun m ↦ if h : 2 ≤ m ∧ m ≤ r then u ⟨m - 2, by omega⟩ else 0
  have hpad : ∀ m : ℕ, algebraMap k (RatFunc k) (uPad m) =
      if h : 2 ≤ m ∧ m ≤ r then algebraMap k (RatFunc k) (u ⟨m - 2, by omega⟩) else 0 := fun m ↦ by
    dsimp only [uPad]
    split_ifs <;> simp
  change algebraMap k (RatFunc k)
      (uPad (r - j.val) - 2 * c * uPad (r - 1 - j.val) + c ^ 2 * uPad (r - 2 - j.val)) = _
  rw [map_add, map_sub, map_mul, map_mul, map_mul, map_pow, map_ofNat, hpad, hpad, hpad]
  rfl

/-- `uFromQBase hr c` is a left inverse to `qFromUBase hr c`. -/
@[simp]
theorem uFromQBase_qFromUBase (hr : 2 ≤ r) (c : k) (u : Fin (r - 1) → k) :
    uFromQBase hr c (qFromUBase hr c u) = u := by
  ext l
  apply (algebraMap k (RatFunc k)).injective
  rw [algebraMap_uFromQBase]
  have hfun : (fun j ↦ algebraMap k (RatFunc k) (qFromUBase hr c u j)) =
      qFromU (algebraMap k (RatFunc k) c) (fun b ↦ algebraMap k (RatFunc k) (u b)) :=
    funext (algebraMap_qFromUBase hr c u)
  rw [hfun, uFromQ_qFromU]

/-- `qFromUBase hr c` is a left inverse to `uFromQBase hr c`. -/
@[simp]
theorem qFromUBase_uFromQBase (hr : 2 ≤ r) (c : k) (q : Fin (r - 1) → k) :
    qFromUBase hr c (uFromQBase hr c q) = q := by
  ext j
  apply (algebraMap k (RatFunc k)).injective
  rw [algebraMap_qFromUBase]
  have hfun : (fun l ↦ algebraMap k (RatFunc k) (uFromQBase hr c q l)) =
      uFromQ (algebraMap k (RatFunc k) c) (fun a ↦ algebraMap k (RatFunc k) (q a)) :=
    funext (algebraMap_uFromQBase hr c q)
  rw [hfun, qFromU_uFromQ]

/-- Evaluating `uFromQ X` on a simple-pole tuple `res j / (X - C z)` isolates the pole
`uFromQBase hr z res l / (X - C z)` up to a polynomial error in `k[X]`. -/
theorem uFromQ_simplePole (hr : 2 ≤ r) (z : k) (res : Fin (r - 1) → k) :
    ∃ P : Fin (r - 1) → k[X], ∀ l : Fin (r - 1),
      uFromQ (algebraMap k[X] (RatFunc k) Polynomial.X)
        (fun j ↦ algebraMap k (RatFunc k) (res j) /
          algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C z)) l =
        algebraMap k (RatFunc k) (uFromQBase hr z res l) /
          algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C z) +
          algebraMap k[X] (RatFunc k) (P l) := by
  have hdvd : ∀ n : ℕ, ∃ Q : k[X],
      Polynomial.X ^ n - Polynomial.C (z ^ n) = (Polynomial.X - Polynomial.C z) * Q := fun n ↦ by
    refine Polynomial.dvd_iff_isRoot.mpr ?_
    simp [Polynomial.IsRoot]
  choose Q hQ using hdvd
  let t : RatFunc k := algebraMap k[X] (RatFunc k) Polynomial.X
  let d : RatFunc k := algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C z)
  have hd0 : d ≠ 0 := RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero z)
  refine ⟨fun l ↦ ∑ a ∈ Finset.range (l.val + 1),
      Polynomial.C (((l.val - a + 1 : ℕ) : k) *
        res (if h : a < r - 1 then ⟨r - 2 - a, by omega⟩ else ⟨0, by omega⟩)) *
      Q (l.val - a), fun l ↦ ?_⟩
  rw [algebraMap_uFromQBase]
  change ∑ a ∈ (Finset.range (l.val + 1)).attach,
      ((l.val - a.1 + 1 : ℕ) : RatFunc k) * t ^ (l.val - a.1) *
        (algebraMap k (RatFunc k)
          (res ⟨r - 2 - a.1, by have := Finset.mem_range.mp a.2; omega⟩) / d) =
    (∑ a ∈ (Finset.range (l.val + 1)).attach,
      ((l.val - a.1 + 1 : ℕ) : RatFunc k) * (algebraMap k (RatFunc k) z) ^ (l.val - a.1) *
        algebraMap k (RatFunc k)
          (res ⟨r - 2 - a.1, by have := Finset.mem_range.mp a.2; omega⟩)) / d +
      algebraMap k[X] (RatFunc k) _
  rw [map_sum, ← Finset.sum_attach (Finset.range (l.val + 1))]
  rw [div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have ha : a.1 < r - 1 := by have := Finset.mem_range.mp a.2; omega
  have hQrat : t ^ (l.val - a.1) =
      (algebraMap k (RatFunc k) z) ^ (l.val - a.1) +
        d * algebraMap k[X] (RatFunc k) (Q (l.val - a.1)) := by
    have h1 := congrArg (algebraMap k[X] (RatFunc k)) (hQ (l.val - a.1))
    rw [map_sub, map_mul, map_pow, map_pow, map_pow] at h1
    change t ^ (l.val - a.1) - (algebraMap k[X] (RatFunc k) (Polynomial.C z)) ^ (l.val - a.1) =
      d * algebraMap k[X] (RatFunc k) (Q (l.val - a.1)) at h1
    rw [show algebraMap k[X] (RatFunc k) (Polynomial.C z) = algebraMap k (RatFunc k) z from
      (IsScalarTower.algebraMap_apply k k[X] (RatFunc k) z).symm] at h1
    linear_combination h1
  simp only [ha, ↓reduceDIte, map_mul, map_natCast]
  change ((l.val - a.1 + 1 : ℕ) : RatFunc k) * t ^ (l.val - a.1) *
      (algebraMap k (RatFunc k) (res ⟨r - 2 - a.1, by omega⟩) / d) =
    ((l.val - a.1 + 1 : ℕ) : RatFunc k) * (algebraMap k (RatFunc k) z) ^ (l.val - a.1) *
      algebraMap k (RatFunc k) (res ⟨r - 2 - a.1, by omega⟩) * d⁻¹ +
    ((l.val - a.1 + 1 : ℕ) : RatFunc k) *
      algebraMap k (RatFunc k) (res ⟨r - 2 - a.1, by omega⟩) *
      algebraMap k[X] (RatFunc k) (Q (l.val - a.1))
  rw [hQrat]
  field_simp [hd0]

/-- Lift of `uFromQ X (algebraMap ∘ Δ)` into `Localization.Away (sNode0 hr C i m)` along
tooth `i.succ`, evaluating to `uFromQBase hr (C.toothPt i m) (eval (C.toothPt i m) ∘ Δ)` at
`nodePt0 C i m`. -/
noncomputable def nodeToothPolyU (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s)
    (m : Fin (r + 2)) (Δ : Fin (r - 1) → k[X]) :
    Fin (r - 1) → Localization.Away (sNode0 hr C i m) :=
  fun l ↦ ∑ a ∈ Finset.range (l.val + 1),
    ((l.val - a + 1 : ℕ) : Localization.Away (sNode0 hr C i m)) *
      (nodeParamTh hr C i m) ^ (l.val - a) *
      Polynomial.aeval (nodeParamTh hr C i m)
        (Δ (if h : a < r - 1 then ⟨r - 2 - a, by omega⟩ else ⟨0, by omega⟩))

/-- Evaluating `nodeToothPolyU` along tooth `i.succ` via `ev1S` recovers `uFromQ X`. -/
theorem ev1S_nodeToothPolyU (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s)
    (m : Fin (r + 2)) (Δ : Fin (r - 1) → k[X]) (l : Fin (r - 1)) :
    ev1S hr C i m (nodeToothPolyU hr C i m Δ l) =
      uFromQ (algebraMap k[X] (RatFunc k) Polynomial.X)
        (fun j ↦ algebraMap k[X] (RatFunc k) (Δ j)) l := by
  dsimp only [nodeToothPolyU]
  rw [map_sum, ← Finset.sum_attach (Finset.range (l.val + 1))]
  change ∑ a ∈ (Finset.range (l.val + 1)).attach, _ =
    ∑ a ∈ (Finset.range (l.val + 1)).attach,
      ((l.val - a.1 + 1 : ℕ) : RatFunc k) *
        (algebraMap k[X] (RatFunc k) Polynomial.X) ^ (l.val - a.1) *
        algebraMap k[X] (RatFunc k)
          (Δ ⟨r - 2 - a.1, by have := Finset.mem_range.mp a.2; omega⟩)
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have ha : a.1 < r - 1 := by have := Finset.mem_range.mp a.2; omega
  simp only [ha, ↓reduceDIte, map_mul, map_natCast, map_pow, ev1S_nodeParamTh, poly_mem_range_ev1S]

/-- Evaluating `nodeToothPolyU` at the node point `evNodePt0` yields `uFromQBase` at
`C.toothPt i m`. -/
theorem evNodePt0_nodeToothPolyU (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s)
    (m : Fin (r + 2)) (Δ : Fin (r - 1) → k[X]) (l : Fin (r - 1)) :
    evNodePt0 hr C i m (nodeToothPolyU hr C i m Δ l) =
      uFromQBase hr (C.toothPt i m) (fun j ↦ (Δ j).eval (C.toothPt i m)) l := by
  dsimp only [nodeToothPolyU, uFromQBase]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_mul, map_mul, map_natCast, map_pow, evNodePt0_nodeParamTh]
  congr 1
  have h1 := (Polynomial.aeval_algHom_apply (evNodePt0 hr C i m) (nodeParamTh hr C i m)
    (Δ (if h : a < r - 1 then ⟨r - 2 - a, by omega⟩ else ⟨0, by omega⟩))).symm
  rw [evNodePt0_nodeParamTh] at h1
  rw [h1, Polynomial.aeval_def]; rfl

end ScalarVeroneseCoord

/-- Non-vacuity witness for scalar Veronese coordinate conversion: for `r = 2` over `ℚ` at `c = 0`,
`uFromQBase` maps the nonzero tuple `q = fun _ ↦ 1` to a nonzero tuple whose `0`-th entry is `1`,
and `qFromUBase` recovers `q`. -/
theorem uFromQBase_nontrivial_witness :
    uFromQBase (le_refl 2) (0 : ℚ) (fun _ ↦ 1) ⟨0, by omega⟩ = 1 ∧
    uFromQBase (le_refl 2) (0 : ℚ) (fun _ ↦ 1) ≠ 0 ∧
    qFromUBase (le_refl 2) (0 : ℚ) (uFromQBase (le_refl 2) (0 : ℚ) (fun _ ↦ 1)) =
      fun _ ↦ 1 := by
  have h0 : uFromQBase (le_refl 2) (0 : ℚ) (fun _ ↦ 1) ⟨0, by omega⟩ = 1 := by
    simp [uFromQBase]
  refine ⟨h0, ?_, qFromUBase_uFromQBase (le_refl 2) (0 : ℚ) (fun _ ↦ 1)⟩
  intro hzero
  have h1 := congrFun hzero ⟨0, by omega⟩
  rw [h0] at h1
  exact one_ne_zero h1

section NodePoleMatching

variable {k : Type*} [Field k] {r s : ℕ}

private theorem evNodePt0_nodeA0 (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) :
    evNodePt0 hr C i m
      (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i m))
        (nodeA0 hr C i m)) = 0 := by
  have h0 : ev0S hr C i m (algebraMap _ _ (nodeA0 hr C i m)) = ev0S hr C i m 0 := by
    rw [map_zero, ev0S_def, evLocComp_algebraMap]
    exact nodeA0_mem hr C i m
  simpa using evNodePt0_eq_of_ev0S_eq hr C i m h0

private theorem evNodePt0_nodeB0 (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) :
    evNodePt0 hr C i m
      (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i m))
        (nodeB0 hr C i m)) = 0 := by
  have h0 : ev1S hr C i m (algebraMap _ _ (nodeB0 hr C i m)) = ev1S hr C i m 0 := by
    rw [map_zero, ev1S_def, evLocComp_algebraMap]
    exact nodeB0_mem hr C i m
  simpa using evNodePt0_eq_of_ev1S_eq hr C i m h0

/-- Given a spine-branch normal coordinate `u_sp` at node `(i, m)` decomposed into the canonical
simple pole for value `lam` plus a lifted regular part `ev0S ∘ u_reg`, produces `y_sp` satisfying
the spine hypotheses of `exists_nodeNormal0_of_u` with `evNodePt0 (y_sp last) = lam`. -/
theorem exists_node_y_sp_of_pole (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) (lam : k)
    (u_reg : Fin (r - 1) → Localization.Away (sNode0 hr C i m)) :
    let S := Localization.Away (sNode0 hr C i m)
    let u_res : Fin (r - 1) → k :=
      ((nodeInvSp hr C i m).map (evNodePt0 hr C i m)).mulVec
        (fun j ↦ if j.val < r - 2 then 0 else lam / evNodePt0 hr C i m (nodeWb hr C i m))
    let u_sp : Fin (r - 1) → RatFunc k := fun l ↦
      algebraMap k (RatFunc k) (u_res l) /
        algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (C.spinePt i m)) +
        ev0S hr C i m (u_reg l)
    ∃ y_sp : Fin (r - 1) → S,
      (∀ j : Fin (r - 1), j.val < r - 2 →
        ev0S hr C i m (y_sp j) = ((nodeMatSp hr C i m).map (ev0S hr C i m)).mulVec u_sp j) ∧
      ev0S hr C i m (y_sp ⟨r - 2, by omega⟩) =
        ev0S hr C i m (algebraMap (MvPolynomial (Fin r) k) S (nodeB0 hr C i m)) *
          ((nodeMatSp hr C i m).map (ev0S hr C i m)).mulVec u_sp ⟨r - 2, by omega⟩ ∧
      evNodePt0 hr C i m (y_sp ⟨r - 2, by omega⟩) = lam := by
  let S := Localization.Away (sNode0 hr C i m)
  let t₀ := C.spinePt i m
  let d : RatFunc k := algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C t₀)
  have hd0 : d ≠ 0 := RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero t₀)
  let cLast : k := lam / evNodePt0 hr C i m (nodeWb hr C i m)
  let target : Fin (r - 1) → k := fun j ↦ if j.val < r - 2 then 0 else cLast
  let u_res : Fin (r - 1) → k := ((nodeInvSp hr C i m).map (evNodePt0 hr C i m)).mulVec target
  let u_sp : Fin (r - 1) → RatFunc k := fun l ↦
    algebraMap k (RatFunc k) (u_res l) / d + ev0S hr C i m (u_reg l)
  have hmat_diff : ∀ j l : Fin (r - 1), ∃ q : S,
      ev0S hr C i m (nodeMatSp hr C i m j l) =
        algebraMap k (RatFunc k) (evNodePt0 hr C i m (nodeMatSp hr C i m j l)) +
          d * ev0S hr C i m q := fun j l ↦ by
    have h0 : evNodePt0 hr C i m
        (nodeMatSp hr C i m j l -
          algebraMap k S (evNodePt0 hr C i m (nodeMatSp hr C i m j l))) = 0 := by
      rw [map_sub, AlgHom.commutes]; exact sub_self _
    obtain ⟨q, hq⟩ := exists_div_X_sub_spinePt_ev0S hr C i m h0
    refine ⟨q, ?_⟩
    rw [map_sub, AlgHom.commutes] at hq
    linear_combination hq
  choose qM hqM using hmat_diff
  let y_reg : Fin (r - 1) → S := fun j ↦
    ∑ l : Fin (r - 1), ((u_res l) • qM j l + nodeMatSp hr C i m j l * u_reg l)
  have hmulvec : ∀ j : Fin (r - 1),
      ((nodeMatSp hr C i m).map (ev0S hr C i m)).mulVec u_sp j =
        algebraMap k (RatFunc k) (target j) / d + ev0S hr C i m (y_reg j) := fun j ↦ by
    have hpt : (((nodeMatSp hr C i m).map (evNodePt0 hr C i m)).mulVec u_res) j = target j := by
      dsimp only [u_res]
      rw [Matrix.mulVec_mulVec, nodeMatSp_mul_nodeInvSp_pt hr C i m, Matrix.one_mulVec]
    rw [← hpt]
    change ∑ l : Fin (r - 1), ev0S hr C i m (nodeMatSp hr C i m j l) * u_sp l =
      algebraMap k (RatFunc k)
        (∑ l : Fin (r - 1), evNodePt0 hr C i m (nodeMatSp hr C i m j l) * u_res l) / d +
        ev0S hr C i m (y_reg j)
    dsimp only [y_reg]
    rw [map_sum, div_eq_mul_inv, Finset.sum_mul, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hqM j l, map_add, map_mul, map_smul, map_mul, Algebra.smul_def]
    dsimp only [u_sp]
    rw [hqM j l]
    field_simp [hd0]; ring
  let y_sp : Fin (r - 1) → S := fun j ↦
    if j.val < r - 2 then y_reg j
    else cLast • nodeWb hr C i m +
      algebraMap (MvPolynomial (Fin r) k) S (nodeB0 hr C i m) * y_reg j
  refine ⟨y_sp, fun j hj ↦ ?_, ?_, ?_⟩
  · dsimp only [y_sp]
    simp only [hj, ↓reduceIte]
    rw [hmulvec j]
    simp only [target, hj, ↓reduceIte, map_zero, zero_div, zero_add]
  · dsimp only [y_sp]
    simp only [lt_self_iff_false, ↓reduceIte]
    rw [hmulvec ⟨r - 2, by omega⟩, map_add, map_smul, map_mul, Algebra.smul_def]
    simp only [target, lt_self_iff_false, ↓reduceIte]
    rw [ev0S_nodeB0_eq hr C i m]
    change algebraMap k (RatFunc k) cLast * ev0S hr C i m (nodeWb hr C i m) +
        d * ev0S hr C i m (nodeWb hr C i m) * ev0S hr C i m (y_reg ⟨r - 2, by omega⟩) =
      d * ev0S hr C i m (nodeWb hr C i m) *
        (algebraMap k (RatFunc k) cLast / d + ev0S hr C i m (y_reg ⟨r - 2, by omega⟩))
    field_simp [hd0]
  · dsimp only [y_sp]
    simp only [lt_self_iff_false, ↓reduceIte]
    rw [map_add, map_smul, map_mul, evNodePt0_nodeB0 hr C i m, zero_mul, add_zero, smul_eq_mul]
    exact div_mul_cancel₀ lam (evNodePt0_nodeWb_ne_zero hr C i m)

/-- Tooth-branch analogue of `exists_node_y_sp_of_pole` at node `(i, m)`. -/
theorem exists_node_y_th_of_pole (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) (lam : k)
    (u_reg : Fin (r - 1) → Localization.Away (sNode0 hr C i m)) :
    let S := Localization.Away (sNode0 hr C i m)
    let u_res : Fin (r - 1) → k :=
      ((nodeInvTh hr C i m).map (evNodePt0 hr C i m)).mulVec
        (fun j ↦ if j.val < r - 2 then 0 else lam / evNodePt0 hr C i m (nodeWa hr C i m))
    let u_th : Fin (r - 1) → RatFunc k := fun l ↦
      algebraMap k (RatFunc k) (u_res l) /
        algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (C.toothPt i m)) +
        ev1S hr C i m (u_reg l)
    ∃ y_th : Fin (r - 1) → S,
      (∀ j : Fin (r - 1), j.val < r - 2 →
        ev1S hr C i m (y_th j) = ((nodeMatTh hr C i m).map (ev1S hr C i m)).mulVec u_th j) ∧
      ev1S hr C i m (y_th ⟨r - 2, by omega⟩) =
        ev1S hr C i m (algebraMap (MvPolynomial (Fin r) k) S (nodeA0 hr C i m)) *
          ((nodeMatTh hr C i m).map (ev1S hr C i m)).mulVec u_th ⟨r - 2, by omega⟩ ∧
      evNodePt0 hr C i m (y_th ⟨r - 2, by omega⟩) = lam := by
  let S := Localization.Away (sNode0 hr C i m)
  let t₁ := C.toothPt i m
  let d : RatFunc k := algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C t₁)
  have hd0 : d ≠ 0 := RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero t₁)
  let cLast : k := lam / evNodePt0 hr C i m (nodeWa hr C i m)
  let target : Fin (r - 1) → k := fun j ↦ if j.val < r - 2 then 0 else cLast
  let u_res : Fin (r - 1) → k := ((nodeInvTh hr C i m).map (evNodePt0 hr C i m)).mulVec target
  let u_th : Fin (r - 1) → RatFunc k := fun l ↦
    algebraMap k (RatFunc k) (u_res l) / d + ev1S hr C i m (u_reg l)
  have hmat_diff : ∀ j l : Fin (r - 1), ∃ q : S,
      ev1S hr C i m (nodeMatTh hr C i m j l) =
        algebraMap k (RatFunc k) (evNodePt0 hr C i m (nodeMatTh hr C i m j l)) +
          d * ev1S hr C i m q := fun j l ↦ by
    have h0 : evNodePt0 hr C i m
        (nodeMatTh hr C i m j l -
          algebraMap k S (evNodePt0 hr C i m (nodeMatTh hr C i m j l))) = 0 := by
      rw [map_sub, AlgHom.commutes]; exact sub_self _
    obtain ⟨q, hq⟩ := exists_div_X_sub_toothPt_ev1S hr C i m h0
    refine ⟨q, ?_⟩
    rw [map_sub, AlgHom.commutes] at hq
    linear_combination hq
  choose qM hqM using hmat_diff
  let y_reg : Fin (r - 1) → S := fun j ↦
    ∑ l : Fin (r - 1), ((u_res l) • qM j l + nodeMatTh hr C i m j l * u_reg l)
  have hmulvec : ∀ j : Fin (r - 1),
      ((nodeMatTh hr C i m).map (ev1S hr C i m)).mulVec u_th j =
        algebraMap k (RatFunc k) (target j) / d + ev1S hr C i m (y_reg j) := fun j ↦ by
    have hpt : (((nodeMatTh hr C i m).map (evNodePt0 hr C i m)).mulVec u_res) j = target j := by
      dsimp only [u_res]
      rw [Matrix.mulVec_mulVec, nodeMatTh_mul_nodeInvTh_pt hr C i m, Matrix.one_mulVec]
    rw [← hpt]
    change ∑ l : Fin (r - 1), ev1S hr C i m (nodeMatTh hr C i m j l) * u_th l =
      algebraMap k (RatFunc k)
        (∑ l : Fin (r - 1), evNodePt0 hr C i m (nodeMatTh hr C i m j l) * u_res l) / d +
        ev1S hr C i m (y_reg j)
    dsimp only [y_reg]
    rw [map_sum, div_eq_mul_inv, Finset.sum_mul, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hqM j l, map_add, map_mul, map_smul, map_mul, Algebra.smul_def]
    dsimp only [u_th]
    rw [hqM j l]
    field_simp [hd0]; ring
  let y_th : Fin (r - 1) → S := fun j ↦
    if j.val < r - 2 then y_reg j
    else cLast • nodeWa hr C i m +
      algebraMap (MvPolynomial (Fin r) k) S (nodeA0 hr C i m) * y_reg j
  refine ⟨y_th, fun j hj ↦ ?_, ?_, ?_⟩
  · dsimp only [y_th]
    simp only [hj, ↓reduceIte]
    rw [hmulvec j]
    simp only [target, hj, ↓reduceIte, map_zero, zero_div, zero_add]
  · dsimp only [y_th]
    simp only [lt_self_iff_false, ↓reduceIte]
    rw [hmulvec ⟨r - 2, by omega⟩, map_add, map_smul, map_mul, Algebra.smul_def]
    simp only [target, lt_self_iff_false, ↓reduceIte]
    rw [ev1S_nodeA0_eq hr C i m]
    change algebraMap k (RatFunc k) cLast * ev1S hr C i m (nodeWa hr C i m) +
        d * ev1S hr C i m (nodeWa hr C i m) * ev1S hr C i m (y_reg ⟨r - 2, by omega⟩) =
      d * ev1S hr C i m (nodeWa hr C i m) *
        (algebraMap k (RatFunc k) cLast / d + ev1S hr C i m (y_reg ⟨r - 2, by omega⟩))
    field_simp [hd0]
  · dsimp only [y_th]
    simp only [lt_self_iff_false, ↓reduceIte]
    rw [map_add, map_smul, map_mul, evNodePt0_nodeA0 hr C i m, zero_mul, add_zero, smul_eq_mul]
    exact div_mul_cancel₀ lam (evNodePt0_nodeWa_ne_zero hr C i m)

/-- Lagrange adjustment on tooth `i.succ`: given `(y_sp, y_th_raw)` already matching at
`j = last`, builds a degree-`≤ r + 2` polynomial `Δ : Fin (r - 1) → k[X]` such that adding
`nodeToothPolyU hr C i m Δ` to `u_th_raw` produces `y_th` matching `y_sp` at all `j` while
preserving `evNodePt0 (y_th last)`. -/
theorem exists_tooth_lagrange_match (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s)
    (u_th_raw : Fin (r + 2) → Fin (r - 1) → RatFunc k)
    (y_sp y_th_raw : ∀ m : Fin (r + 2), Fin (r - 1) → Localization.Away (sNode0 hr C i m))
    (hth_lt : ∀ (m : Fin (r + 2)) (j : Fin (r - 1)), j.val < r - 2 →
      ev1S hr C i m (y_th_raw m j) =
        ((nodeMatTh hr C i m).map (ev1S hr C i m)).mulVec (u_th_raw m) j)
    (hth_last : ∀ m : Fin (r + 2),
      ev1S hr C i m (y_th_raw m ⟨r - 2, by omega⟩) =
        ev1S hr C i m (algebraMap (MvPolynomial (Fin r) k) _ (nodeA0 hr C i m)) *
          ((nodeMatTh hr C i m).map (ev1S hr C i m)).mulVec (u_th_raw m) ⟨r - 2, by omega⟩)
    (hmatch_last : ∀ m : Fin (r + 2),
      evNodePt0 hr C i m (y_sp m ⟨r - 2, by omega⟩) =
        evNodePt0 hr C i m (y_th_raw m ⟨r - 2, by omega⟩)) :
    ∃ (Δ : Fin (r - 1) → k[X])
      (y_th : ∀ m : Fin (r + 2), Fin (r - 1) → Localization.Away (sNode0 hr C i m)),
      (∀ j : Fin (r - 1), (Δ j).natDegree ≤ r + 2) ∧
      (∀ (m : Fin (r + 2)) (j : Fin (r - 1)), j.val < r - 2 →
        ev1S hr C i m (y_th m j) =
          ((nodeMatTh hr C i m).map (ev1S hr C i m)).mulVec
            (fun l ↦ u_th_raw m l +
              uFromQ (algebraMap k[X] (RatFunc k) Polynomial.X)
                (fun a ↦ algebraMap k[X] (RatFunc k) (Δ a)) l) j) ∧
      (∀ m : Fin (r + 2),
        ev1S hr C i m (y_th m ⟨r - 2, by omega⟩) =
          ev1S hr C i m (algebraMap (MvPolynomial (Fin r) k) _ (nodeA0 hr C i m)) *
            ((nodeMatTh hr C i m).map (ev1S hr C i m)).mulVec
              (fun l ↦ u_th_raw m l +
                uFromQ (algebraMap k[X] (RatFunc k) Polynomial.X)
                  (fun a ↦ algebraMap k[X] (RatFunc k) (Δ a)) l) ⟨r - 2, by omega⟩) ∧
      (∀ (m : Fin (r + 2)) (j : Fin (r - 1)),
        evNodePt0 hr C i m (y_sp m j) = evNodePt0 hr C i m (y_th m j)) := by
  let diff_y : Fin (r + 2) → Fin (r - 1) → k := fun m j ↦
    evNodePt0 hr C i m (y_sp m j) - evNodePt0 hr C i m (y_th_raw m j)
  let u_adj : Fin (r + 2) → Fin (r - 1) → k := fun m ↦
    ((nodeInvTh hr C i m).map (evNodePt0 hr C i m)).mulVec (diff_y m)
  let δ : Fin (r + 2) → Fin (r - 1) → k := fun m ↦ qFromUBase hr (C.toothPt i m) (u_adj m)
  let Δ : Fin (r - 1) → k[X] := fun j ↦
    Lagrange.interpolate Finset.univ (C.toothPt i) (fun m ↦ δ m j)
  have hinj : Set.InjOn (C.toothPt i) (Finset.univ : Finset (Fin (r + 2))) :=
    (C.toothPt_injective i).injOn
  have hΔ_deg : ∀ j : Fin (r - 1), (Δ j).natDegree ≤ r + 2 := fun j ↦ by
    have hlt := Lagrange.degree_interpolate_lt (r := fun m ↦ δ m j) hinj
    rw [Finset.card_univ, Fintype.card_fin] at hlt
    by_cases h0 : Δ j = 0
    · simp [h0]
    · rw [Polynomial.degree_eq_natDegree h0] at hlt
      have hnat : (Δ j).natDegree < r + 2 := WithBot.coe_lt_coe.mp hlt
      omega
  have hΔ_eval : ∀ (m : Fin (r + 2)) (j : Fin (r - 1)), (Δ j).eval (C.toothPt i m) = δ m j :=
    fun m j ↦ Lagrange.eval_interpolate_at_node (fun m' ↦ δ m' j) hinj (Finset.mem_univ m)
  let u_Δ : ∀ m : Fin (r + 2), Fin (r - 1) → Localization.Away (sNode0 hr C i m) := fun m ↦
    nodeToothPolyU hr C i m Δ
  let y_th : ∀ m : Fin (r + 2), Fin (r - 1) → Localization.Away (sNode0 hr C i m) := fun m j ↦
    if j.val < r - 2 then y_th_raw m j + (nodeMatTh hr C i m).mulVec (u_Δ m) j
    else y_th_raw m j +
      algebraMap (MvPolynomial (Fin r) k) _ (nodeA0 hr C i m) *
        (nodeMatTh hr C i m).mulVec (u_Δ m) j
  refine ⟨Δ, y_th, hΔ_deg, fun m j hj ↦ ?_, fun m ↦ ?_, fun m j ↦ ?_⟩
  · dsimp only [y_th]
    simp only [hj, ↓reduceIte, map_add, hth_lt m j hj]
    have hmul : ev1S hr C i m ((nodeMatTh hr C i m).mulVec (u_Δ m) j) =
        ((nodeMatTh hr C i m).map (ev1S hr C i m)).mulVec
          (uFromQ (algebraMap k[X] (RatFunc k) Polynomial.X)
            (fun a ↦ algebraMap k[X] (RatFunc k) (Δ a))) j := by
      change ev1S hr C i m (∑ l : Fin (r - 1), nodeMatTh hr C i m j l * u_Δ m l) =
        ∑ l : Fin (r - 1), ev1S hr C i m (nodeMatTh hr C i m j l) * _
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_mul, ev1S_nodeToothPolyU]
    rw [hmul, ← Pi.add_apply, ← Matrix.mulVec_add]
    rfl
  · dsimp only [y_th]
    simp only [lt_self_iff_false, ↓reduceIte, map_add, map_mul, hth_last m]
    have hmul : ev1S hr C i m ((nodeMatTh hr C i m).mulVec (u_Δ m) ⟨r - 2, by omega⟩) =
        ((nodeMatTh hr C i m).map (ev1S hr C i m)).mulVec
          (uFromQ (algebraMap k[X] (RatFunc k) Polynomial.X)
            (fun a ↦ algebraMap k[X] (RatFunc k) (Δ a))) ⟨r - 2, by omega⟩ := by
      change ev1S hr C i m (∑ l : Fin (r - 1), nodeMatTh hr C i m _ l * u_Δ m l) =
        ∑ l : Fin (r - 1), ev1S hr C i m (nodeMatTh hr C i m _ l) * _
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_mul, ev1S_nodeToothPolyU]
    rw [hmul, ← mul_add, ← Pi.add_apply, ← Matrix.mulVec_add]
    rfl
  · dsimp only [y_th]
    by_cases hj : j.val < r - 2
    · simp only [hj, ↓reduceIte, map_add]
      have hmv : evNodePt0 hr C i m ((nodeMatTh hr C i m).mulVec (u_Δ m) j) = diff_y m j := by
        change evNodePt0 hr C i m (∑ l : Fin (r - 1), nodeMatTh hr C i m j l * u_Δ m l) = _
        rw [map_sum]
        have hsum : (∑ l : Fin (r - 1), evNodePt0 hr C i m (nodeMatTh hr C i m j l * u_Δ m l)) =
            (((nodeMatTh hr C i m).map (evNodePt0 hr C i m)).mulVec (u_adj m)) j := by
          change _ = ∑ l : Fin (r - 1), evNodePt0 hr C i m (nodeMatTh hr C i m j l) * u_adj m l
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [map_mul, evNodePt0_nodeToothPolyU]
          have hfun : (fun a ↦ (Δ a).eval (C.toothPt i m)) = δ m := funext (hΔ_eval m)
          rw [hfun, uFromQBase_qFromUBase]
        rw [hsum]
        dsimp only [u_adj]
        rw [Matrix.mulVec_mulVec, nodeMatTh_mul_nodeInvTh_pt hr C i m, Matrix.one_mulVec]
      rw [hmv]; dsimp only [diff_y]; ring
    · have hjeq : j = ⟨r - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hjeq]
      simp only [lt_self_iff_false, ↓reduceIte, map_add, map_mul, evNodePt0_nodeA0 hr C i m,
        zero_mul, add_zero]
      exact hmatch_last m

end NodePoleMatching

end AlgebraicGeometry
