module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombNormalTransition

import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombNormalBundle.CoverRealization
import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombNormalBundle.NodePoleMatching

/-!
# Global Node-Smoothing Normal-Bundle Sections

For an aligned nodal rational comb `C : RationalComb k r s` (`r ≥ 2`, `k` algebraically closed),
this module constructs global normal-bundle sections on `(U₀, U₁)` gluing under `chartGlueEquiv`
with arbitrary prescribed node values:

1. **Nodal equation membership & chart transport** (`nodeA0_mul_nodeB0_mem_I_S`,
   `realizesQ_iff_transport_chartGlue`): places the nodal equation `nodeA0 * nodeB0` in the
   localized ideal at `sNode0` and specializes `RealizesQ` chart-transition compatibility to
   `chartGlueEquiv`.
2. **Global normal sections with prescribed node values** (`exists_global_normal_with_nodeValues`,
   `exists_global_nodeSmoothing_normal`): for any `lam : Fin s → Fin (r + 2) → k`, builds global
   normal sections `(ν₀, ν₁)` gluing across `U₀₁` and evaluating to `lam i m` on `nodeA0 * nodeB0`
   at every node `(i, m)`. Taking `lam ≡ 1` produces the first-order node-smoothing normal section.

## Main declarations

* `AlgebraicGeometry.nodeA0_mul_nodeB0_mem_I_S`: membership of `nodeA0 * nodeB0` in the localized
  ideal `combIdeal0 C` on `Localization.Away (sNode0 hr C i m)`.
* `AlgebraicGeometry.realizesQ_iff_transport_chartGlue`: equivalence of `RealizesQ` under the
  canonical chart transition `chartGlueEquiv`.
* `AlgebraicGeometry.exists_global_normal_with_nodeValues`: existence of global gluing normal
  sections `(ν₀, ν₁)` taking arbitrary prescribed values `lam i m` on `nodeA0 * nodeB0` at every
  node `(i, m)`.
* `AlgebraicGeometry.exists_global_nodeSmoothing_normal`: existence of the first-order
  node-smoothing global normal section evaluating to `1` at every node.
-/

@[expose] public section

open scoped BigOperators Polynomial

namespace AlgebraicGeometry

open PaperLib.AlgebraicGeometry (uFromQ vFromQ)

section GlobalNodeSmoothing

variable {k : Type*} [Field k] {r s : ℕ}

private theorem sum_mem_range_algHom {A B : Type*} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (f : A →ₐ[k] B) {ι : Type*} (s : Finset ι) (g : ι → B)
    (hg : ∀ x ∈ s, g x ∈ Set.range f) :
    (∑ x ∈ s, g x) ∈ Set.range f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, map_zero f⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    obtain ⟨xa, hxa⟩ := hg a (Finset.mem_insert_self a s)
    obtain ⟨xs, hxs⟩ := ih fun x hx ↦ hg x (Finset.mem_insert_of_mem hx)
    exact ⟨xa + xs, by rw [map_add, hxa, hxs]⟩

private theorem smul_mem_range_algHom {A B : Type*} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (f : A →ₐ[k] B) (c : k) {y : B} (hy : y ∈ Set.range f) :
    algebraMap k B c * y ∈ Set.range f := by
  obtain ⟨x, rfl⟩ := hy
  refine ⟨c • x, ?_⟩
  rw [map_smul, Algebra.smul_def]

/-- The nodal product `nodeA0 * nodeB0` belongs to `combIdeal0 C` localized at `sNode0`. -/
theorem nodeA0_mul_nodeB0_mem_I_S (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) :
    algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i m))
        (nodeA0 hr C i m * nodeB0 hr C i m) ∈
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i m)))
        (combIdeal0 C) := by
  have heq : nodeSeq0 hr C i m ⟨r - 2, by omega⟩ = nodeA0 hr C i m * nodeB0 hr C i m := by
    rw [nodeSeq0_def]
    change Fin.snoc (α := fun _ ↦ MvPolynomial (Fin r) k) (nodeG0 hr C i m)
      (nodeA0 hr C i m * nodeB0 hr C i m) (Fin.last (r - 2)) = nodeA0 hr C i m * nodeB0 hr C i m
    exact Fin.snoc_last _ _
  rw [← heq]
  exact nodeSeq0_mem_I_S hr C i m ⟨r - 2, by omega⟩

/-- Specialization of `realizesQ_iff_transport_of_chartGlue` to the canonical chart transition
`chartGlueEquiv k hr1 : Away xLast ≃ₐ[k] Away yZero`. -/
theorem realizesQ_iff_transport_chartGlue (hr : 2 ≤ r) (C : RationalComb k r s)
    (q : Fin (s + 1) → Fin (r - 1) → RatFunc k)
    (φ₀ :
      Ideal.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (chart0Last (Nat.le_of_succ_le hr)) :
            MvPolynomial (Fin r) k))) (combIdeal0 C)
        →ₗ[Localization.Away (MvPolynomial.X (chart0Last (Nat.le_of_succ_le hr)) :
          MvPolynomial (Fin r) k)]
        (Localization.Away (MvPolynomial.X (chart0Last (Nat.le_of_succ_le hr)) :
          MvPolynomial (Fin r) k) ⧸
          Ideal.map (algebraMap (MvPolynomial (Fin r) k)
            (Localization.Away (MvPolynomial.X (chart0Last (Nat.le_of_succ_le hr)) :
              MvPolynomial (Fin r) k))) (combIdeal0 C))) :
    let hr1 : 1 ≤ r := Nat.le_of_succ_le hr
    RealizesQ hr C 0 (compF_ne_zero C) (combIdeal0 C) (combIdeal0_eq_iInf C)
        (MvPolynomial.X (chart0Last hr1)) q φ₀ ↔
      RealizesQ hr C (Fin.last r) (compG_ne_zero C) (combIdeal1 C) (combIdeal1_eq_iInf C)
        (MvPolynomial.X (chart1Zero hr1)) q
        (transportNormal (chartGlueEquiv k hr1).toRingEquiv
          (map_combIdeal0_chartGlueEquiv hr1 C) φ₀) := by
  let P := MvPolynomial (Fin r) k
  have hr1 : 1 ≤ r := Nat.le_of_succ_le hr
  let xLast : P := MvPolynomial.X (chart0Last hr1)
  let yZero : P := MvPolynomial.X (chart1Zero hr1)
  have hu0 : IsUnit ((IsScalarTower.toAlgHom k P (Localization.Away xLast)) xLast) :=
    IsLocalization.Away.algebraMap_isUnit xLast
  have hu1 : IsUnit ((IsScalarTower.toAlgHom k P (Localization.Away yZero)) yZero) :=
    IsLocalization.Away.algebraMap_isUnit yZero
  have hid0 : IsLocalization.Away.liftAlgHom (S := Localization.Away xLast)
      (f := IsScalarTower.toAlgHom k P (Localization.Away xLast)) xLast hu0 = AlgHom.id k _ := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers xLast)
    refine RingHom.ext fun p ↦ ?_
    change IsLocalization.Away.liftAlgHom (S := Localization.Away xLast)
        (f := IsScalarTower.toAlgHom k P (Localization.Away xLast)) xLast hu0
        (algebraMap P (Localization.Away xLast) p) = algebraMap P (Localization.Away xLast) p
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]; rfl
  have hid1 : IsLocalization.Away.liftAlgHom (S := Localization.Away yZero)
      (f := IsScalarTower.toAlgHom k P (Localization.Away yZero)) yZero hu1 = AlgHom.id k _ := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers yZero)
    refine RingHom.ext fun p ↦ ?_
    change IsLocalization.Away.liftAlgHom (S := Localization.Away yZero)
        (f := IsScalarTower.toAlgHom k P (Localization.Away yZero)) yZero hu1
        (algebraMap P (Localization.Away yZero) p) = algebraMap P (Localization.Away yZero) p
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]; rfl
  have hsq : (chartGlueEquiv k hr1).toAlgHom.comp
        (IsLocalization.Away.liftAlgHom (S := Localization.Away xLast)
          (f := IsScalarTower.toAlgHom k P _) xLast (IsLocalization.Away.algebraMap_isUnit _)) =
      (IsLocalization.Away.liftAlgHom (S := Localization.Away yZero)
        (f := IsScalarTower.toAlgHom k P _) yZero
        (IsLocalization.Away.algebraMap_isUnit _)).comp (chartGlueEquiv k hr1).toAlgHom := by
    rw [hid0, hid1, AlgHom.comp_id, AlgHom.id_comp]
  exact realizesQ_iff_transport_of_chartGlue hr C xLast yZero (chartGlueEquiv k hr1)
    (IsLocalization.Away.algebraMap_isUnit _) (IsLocalization.Away.algebraMap_isUnit _)
    hsq (map_combIdeal0_chartGlueEquiv hr1 C) q φ₀

/-- **Global normal sections with prescribed node values**: for any `lam : Fin s → Fin (r + 2) → k`,
there exist normal sections `ν₀` on `U₀` and `ν₁` on `U₁` gluing on `U₀₁` under `chartGlueEquiv`
such that at every node `(i, m)`, `ν₀` evaluates to `lam i m` on `nodeA0 * nodeB0`. -/
theorem exists_global_normal_with_nodeValues [IsAlgClosed k] (hr : 2 ≤ r) (C : RationalComb k r s)
    (lam : Fin s → Fin (r + 2) → k) :
    let P := MvPolynomial (Fin r) k
    have hr1 : 1 ≤ r := Nat.le_of_succ_le hr
    ∃ (ν₀ : combIdeal0 C →ₗ[P] (P ⧸ combIdeal0 C))
      (ν₁ : combIdeal1 C →ₗ[P] (P ⧸ combIdeal1 C)),
      transportNormal (chartGlueEquiv k hr1).toRingEquiv (map_combIdeal0_chartGlueEquiv hr1 C)
          (restrictNormalAway (combIdeal0 C) (MvPolynomial.X (chart0Last hr1)) ν₀) =
        restrictNormalAway (combIdeal1 C) (MvPolynomial.X (chart1Zero hr1)) ν₁ ∧
      ∀ (i : Fin s) (m : Fin (r + 2)),
        evalAtNodePt0 hr C i m
          (restrictNormalAway (combIdeal0 C) (sNode0 hr C i m) ν₀
            ⟨algebraMap P _ (nodeA0 hr C i m * nodeB0 hr C i m),
              nodeA0_mul_nodeB0_mem_I_S hr C i m⟩) = lam i m := by
  let P := MvPolynomial (Fin r) k
  have hr1 : 1 ≤ r := Nat.le_of_succ_le hr
  let t : RatFunc k := algebraMap k[X] (RatFunc k) Polynomial.X
  let u_res_sp : Fin s → Fin (r + 2) → Fin (r - 1) → k := fun i m ↦
    ((nodeInvSp hr C i m).map (evNodePt0 hr C i m)).mulVec
      (fun j ↦ if j.val < r - 2 then 0 else lam i m / evNodePt0 hr C i m (nodeWb hr C i m))
  let res_q_sp : Fin s → Fin (r + 2) → Fin (r - 1) → k := fun i m ↦
    qFromUBase hr (C.spinePt i m) (u_res_sp i m)
  let u_res_th : Fin s → Fin (r + 2) → Fin (r - 1) → k := fun i m ↦
    ((nodeInvTh hr C i m).map (evNodePt0 hr C i m)).mulVec
      (fun j ↦ if j.val < r - 2 then 0 else lam i m / evNodePt0 hr C i m (nodeWa hr C i m))
  let res_q_th : Fin s → Fin (r + 2) → Fin (r - 1) → k := fun i m ↦
    qFromUBase hr (C.toothPt i m) (u_res_th i m)
  let q_sp : Fin (r - 1) → RatFunc k := fun j ↦
    ∑ p : Fin s × Fin (r + 2),
      algebraMap k (RatFunc k) (res_q_sp p.1 p.2 j) /
        algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (C.spinePt p.1 p.2))
  let q_th_raw : Fin s → Fin (r - 1) → RatFunc k := fun i j ↦
    ∑ m' : Fin (r + 2),
      algebraMap k (RatFunc k) (res_q_th i m' j) /
        algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (C.toothPt i m'))
  -- Step 1: Decompose `uFromQ X q_sp` and `uFromQ X (q_th_raw i)` at each node `(i, m)`.
  have hsp_node : ∀ (i : Fin s) (m : Fin (r + 2)),
      ∃ y_sp : Fin (r - 1) → Localization.Away (sNode0 hr C i m),
        (∀ j : Fin (r - 1), j.val < r - 2 →
          ev0S hr C i m (y_sp j) =
            ((nodeMatSp hr C i m).map (ev0S hr C i m)).mulVec (uFromQ t q_sp) j) ∧
        ev0S hr C i m (y_sp ⟨r - 2, by omega⟩) =
          ev0S hr C i m (algebraMap P _ (nodeB0 hr C i m)) *
            ((nodeMatSp hr C i m).map (ev0S hr C i m)).mulVec (uFromQ t q_sp)
              ⟨r - 2, by omega⟩ ∧
        evNodePt0 hr C i m (y_sp ⟨r - 2, by omega⟩) = lam i m := fun i m ↦ by
    obtain ⟨P_err, hP_err⟩ := uFromQ_simplePole hr (C.spinePt i m) (res_q_sp i m)
    have hq_rest_mem : ∀ j : Fin (r - 1),
        (∑ p ∈ Finset.univ.erase (i, m),
          algebraMap k (RatFunc k) (res_q_sp p.1 p.2 j) /
            algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (C.spinePt p.1 p.2))) ∈
          Set.range (ev0S hr C i m) := fun j ↦
      sum_mem_range_algHom (ev0S hr C i m) _ _ fun p hp ↦ by
        rw [div_eq_mul_inv]
        exact smul_mem_range_algHom (ev0S hr C i m) _
          (inv_X_sub_other_spinePt_mem_range_ev0S hr C i m p.1 p.2 (Finset.mem_erase.mp hp).1)
    have hu_rest_mem : ∀ l : Fin (r - 1),
        uFromQ t (fun j ↦ ∑ p ∈ Finset.univ.erase (i, m),
          algebraMap k (RatFunc k) (res_q_sp p.1 p.2 j) /
            algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (C.spinePt p.1 p.2))) l ∈
          Set.range (ev0S hr C i m) := fun l ↦ by
      rw [ev0S_def]
      exact uFromQ_mem_range_evLocComp hr C 0 0 (compF_ne_zero C 0) (sNode0 hr C i m)
        (sNode0_ev0_ne_zero hr C i m) (compLin0_dvd_sNode0 hr C i m) _
        (fun j ↦ by rw [← ev0S_def]; exact hq_rest_mem j) l
    choose x_rest hx_rest using hu_rest_mem
    let u_reg : Fin (r - 1) → Localization.Away (sNode0 hr C i m) := fun l ↦
      Polynomial.aeval (nodeParamSp hr C i m) (P_err l) + x_rest l
    obtain ⟨y_sp, hy_lt, hy_last, hy_pt⟩ := exists_node_y_sp_of_pole hr C i m (lam i m) u_reg
    have hu_eq : uFromQ t q_sp = fun l ↦
        algebraMap k (RatFunc k) (u_res_sp i m l) /
          algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (C.spinePt i m)) +
          ev0S hr C i m (u_reg l) := by
      ext l
      have hsplit : q_sp =
          (fun j ↦ algebraMap k (RatFunc k) (res_q_sp i m j) /
            algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (C.spinePt i m))) +
          (fun j ↦ ∑ p ∈ Finset.univ.erase (i, m),
            algebraMap k (RatFunc k) (res_q_sp p.1 p.2 j) /
              algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (C.spinePt p.1 p.2))) := by
        ext j
        dsimp only [q_sp, Pi.add_apply]
        exact (Finset.add_sum_erase _ _ (Finset.mem_univ (i, m))).symm
      rw [hsplit, uFromQ_add hr, Pi.add_apply, hP_err l, uFromQBase_qFromUBase]
      dsimp only [u_reg]
      rw [map_add, poly_mem_range_ev0S, hx_rest l, add_assoc]
    rw [← hu_eq] at hy_lt hy_last
    exact ⟨y_sp, hy_lt, hy_last, hy_pt⟩
  choose y_sp hy_sp_lt hy_sp_last hy_sp_pt using hsp_node
  have hth_node : ∀ (i : Fin s) (m : Fin (r + 2)),
      ∃ y_th_raw : Fin (r - 1) → Localization.Away (sNode0 hr C i m),
        (∀ j : Fin (r - 1), j.val < r - 2 →
          ev1S hr C i m (y_th_raw j) =
            ((nodeMatTh hr C i m).map (ev1S hr C i m)).mulVec (uFromQ t (q_th_raw i)) j) ∧
        ev1S hr C i m (y_th_raw ⟨r - 2, by omega⟩) =
          ev1S hr C i m (algebraMap P _ (nodeA0 hr C i m)) *
            ((nodeMatTh hr C i m).map (ev1S hr C i m)).mulVec (uFromQ t (q_th_raw i))
              ⟨r - 2, by omega⟩ ∧
        evNodePt0 hr C i m (y_th_raw ⟨r - 2, by omega⟩) = lam i m := fun i m ↦ by
    obtain ⟨P_err, hP_err⟩ := uFromQ_simplePole hr (C.toothPt i m) (res_q_th i m)
    have hq_rest_mem : ∀ j : Fin (r - 1),
        (∑ m' ∈ Finset.univ.erase m,
          algebraMap k (RatFunc k) (res_q_th i m' j) /
            algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (C.toothPt i m'))) ∈
          Set.range (ev1S hr C i m) := fun j ↦
      sum_mem_range_algHom (ev1S hr C i m) _ _ fun m' hm' ↦ by
        rw [div_eq_mul_inv]
        exact smul_mem_range_algHom (ev1S hr C i m) _
          (inv_X_sub_other_toothPt_mem_range_ev1S hr C i m m' (Finset.mem_erase.mp hm').1)
    have hu_rest_mem : ∀ l : Fin (r - 1),
        uFromQ t (fun j ↦ ∑ m' ∈ Finset.univ.erase m,
          algebraMap k (RatFunc k) (res_q_th i m' j) /
            algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (C.toothPt i m'))) l ∈
          Set.range (ev1S hr C i m) := fun l ↦ by
      rw [ev1S_def]
      exact uFromQ_mem_range_evLocComp hr C i.succ 0 (compF_ne_zero C i.succ) (sNode0 hr C i m)
        (sNode0_ev1_ne_zero hr C i m) (compLinTooth_dvd_sNode0 hr C i m) _
        (fun j ↦ by rw [← ev1S_def]; exact hq_rest_mem j) l
    choose x_rest hx_rest using hu_rest_mem
    let u_reg : Fin (r - 1) → Localization.Away (sNode0 hr C i m) := fun l ↦
      Polynomial.aeval (nodeParamTh hr C i m) (P_err l) + x_rest l
    obtain ⟨y_th_raw, hy_lt, hy_last, hy_pt⟩ := exists_node_y_th_of_pole hr C i m (lam i m) u_reg
    have hu_eq : uFromQ t (q_th_raw i) = fun l ↦
        algebraMap k (RatFunc k) (u_res_th i m l) /
          algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (C.toothPt i m)) +
          ev1S hr C i m (u_reg l) := by
      ext l
      have hsplit : q_th_raw i =
          (fun j ↦ algebraMap k (RatFunc k) (res_q_th i m j) /
            algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (C.toothPt i m))) +
          (fun j ↦ ∑ m' ∈ Finset.univ.erase m,
            algebraMap k (RatFunc k) (res_q_th i m' j) /
              algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (C.toothPt i m'))) := by
        ext j
        dsimp only [q_th_raw, Pi.add_apply]
        exact (Finset.add_sum_erase _ _ (Finset.mem_univ m)).symm
      rw [hsplit, uFromQ_add hr, Pi.add_apply, hP_err l, uFromQBase_qFromUBase]
      dsimp only [u_reg]
      rw [map_add, poly_mem_range_ev1S, hx_rest l, add_assoc]
    rw [← hu_eq] at hy_lt hy_last
    exact ⟨y_th_raw, hy_lt, hy_last, hy_pt⟩
  choose y_th_raw hy_th_raw_lt hy_th_raw_last hy_th_raw_pt using hth_node
  -- Step 2: Lagrange polynomial adjustment on each tooth `i.succ`.
  have hlag : ∀ i : Fin s, ∃ (Δ : Fin (r - 1) → k[X])
      (y_th : ∀ m : Fin (r + 2), Fin (r - 1) → Localization.Away (sNode0 hr C i m)),
      (∀ j : Fin (r - 1), (Δ j).natDegree ≤ r + 2) ∧
      (∀ (m : Fin (r + 2)) (j : Fin (r - 1)), j.val < r - 2 →
        ev1S hr C i m (y_th m j) =
          ((nodeMatTh hr C i m).map (ev1S hr C i m)).mulVec
            (uFromQ t (fun a ↦ q_th_raw i a + algebraMap k[X] (RatFunc k) (Δ a))) j) ∧
      (∀ m : Fin (r + 2),
        ev1S hr C i m (y_th m ⟨r - 2, by omega⟩) =
          ev1S hr C i m (algebraMap P _ (nodeA0 hr C i m)) *
            ((nodeMatTh hr C i m).map (ev1S hr C i m)).mulVec
              (uFromQ t (fun a ↦ q_th_raw i a + algebraMap k[X] (RatFunc k) (Δ a)))
              ⟨r - 2, by omega⟩) ∧
      (∀ (m : Fin (r + 2)) (j : Fin (r - 1)),
        evNodePt0 hr C i m (y_sp i m j) = evNodePt0 hr C i m (y_th m j)) := fun i ↦ by
    obtain ⟨Δ, y_th, hdeg, hlt, hlast, hmatch⟩ := exists_tooth_lagrange_match hr C i
      (fun m ↦ uFromQ t (q_th_raw i)) (y_sp i) (y_th_raw i)
      (hy_th_raw_lt i) (hy_th_raw_last i) (fun m ↦ (hy_sp_pt i m).trans (hy_th_raw_pt i m).symm)
    refine ⟨Δ, y_th, hdeg, ?_, ?_, hmatch⟩
    · intro m j hj
      have hadd : (fun l ↦ uFromQ t (q_th_raw i) l +
          uFromQ t (fun a ↦ algebraMap k[X] (RatFunc k) (Δ a)) l) =
          uFromQ t (fun a ↦ q_th_raw i a + algebraMap k[X] (RatFunc k) (Δ a)) :=
        (uFromQ_add hr t (q_th_raw i) (fun a ↦ algebraMap k[X] (RatFunc k) (Δ a))).symm
      rw [← hadd]; exact hlt m j hj
    · intro m
      have hadd : (fun l ↦ uFromQ t (q_th_raw i) l +
          uFromQ t (fun a ↦ algebraMap k[X] (RatFunc k) (Δ a)) l) =
          uFromQ t (fun a ↦ q_th_raw i a + algebraMap k[X] (RatFunc k) (Δ a)) :=
        (uFromQ_add hr t (q_th_raw i) (fun a ↦ algebraMap k[X] (RatFunc k) (Δ a))).symm
      rw [← hadd]; exact hlast m
  choose Δ y_th hΔ_deg hy_th_lt hy_th_last hmatch using hlag
  let q : Fin (s + 1) → Fin (r - 1) → RatFunc k :=
    Fin.cases q_sp (fun i j ↦ q_th_raw i j + algebraMap k[X] (RatFunc k) (Δ i j))
  -- Step 3: Build node normal sections on `U₀` and `U₁`.
  have hnode0 : ∀ (i : Fin s) (m : Fin (r + 2)),
      ∃ φ : Ideal.map (algebraMap P (Localization.Away (sNode0 hr C i m))) (combIdeal0 C)
          →ₗ[Localization.Away (sNode0 hr C i m)]
          (Localization.Away (sNode0 hr C i m) ⧸
            Ideal.map (algebraMap P (Localization.Away (sNode0 hr C i m))) (combIdeal0 C)),
        RealizesQ hr C 0 (compF_ne_zero C) (combIdeal0 C) (combIdeal0_eq_iInf C)
          (sNode0 hr C i m) q φ ∧
        evalAtNodePt0 hr C i m
          (φ ⟨algebraMap P _ (nodeA0 hr C i m * nodeB0 hr C i m),
            nodeA0_mul_nodeB0_mem_I_S hr C i m⟩) = lam i m := fun i m ↦ by
    obtain ⟨φ, hsp, hth, hval⟩ := exists_nodeNormal0_of_u hr C i m
      (uFromQ t (q 0)) (uFromQ t (q i.succ)) (y_sp i m) (y_th i m)
      (hy_sp_lt i m) (hy_sp_last i m) (hy_th_lt i m) (hy_th_last i m) (hmatch i m)
    exact ⟨φ, realizesQ_of_nodeNormal0 hr C i m q φ hsp hth, hval.trans (hy_sp_pt i m)⟩
  choose φ_node0 hφ_node0_real hφ_node0_val using hnode0
  -- Step 4: Build smooth open normal sections on `U₀` and `U₁`.
  have hsmooth0 : ∀ u : SmoothOpenIdx r s,
      ∃ φ : Ideal.map (algebraMap P (Localization.Away (smoothOpenElem C 0 u))) (combIdeal0 C)
          →ₗ[Localization.Away (smoothOpenElem C 0 u)]
          (Localization.Away (smoothOpenElem C 0 u) ⧸
            Ideal.map (algebraMap P (Localization.Away (smoothOpenElem C 0 u))) (combIdeal0 C)),
        RealizesQ hr C 0 (compF_ne_zero C) (combIdeal0 C) (combIdeal0_eq_iInf C)
          (smoothOpenElem C 0 u) q φ := fun ⟨β, b, g⟩ ↦ by
    apply exists_smoothNormal_of_realizesQ hr C 0 (compF_ne_zero C) (combIdeal0 C)
      (combIdeal0_eq_iInf C) (β, b, g) q
    cases b with
    | false =>
      refine Fin.cases ?_ (fun i ↦ ?_) β
      · intro hs l
        refine uFromQ_mem_range_evLocComp hr C 0 0 (compF_ne_zero C 0) _ hs
          (smoothOpenElem_lin_dvd C 0 (0, false, g)) (q 0) (fun j ↦ ?_) l
        exact sum_mem_range_algHom _ _ _ fun p _ ↦ by
          rw [div_eq_mul_inv]
          exact smul_mem_range_algHom _ _
            (inv_X_sub_C_mem_range_evLocComp0 hr1 C 0 _ hs
              (smoothOpenElem_lin_dvd C 0 (0, false, g)) (C.spinePt p.1 p.2)
              (compF_eval_spine_ne_zero C p.1 p.2)
              (smoothOpenElem_eval_spineNode_eq_zero C 0 false g p.1 p.2
                ((compPoly_eval C p.1.succ 0 (C.toothPt p.1 p.2)).symm ▸
                  compF_eval_tooth_ne_zero C p.1 p.2)))
      · intro hs l
        refine uFromQ_mem_range_evLocComp hr C i.succ 0 (compF_ne_zero C i.succ) _ hs
          (smoothOpenElem_lin_dvd C 0 (i.succ, false, g)) (q i.succ) (fun j ↦ ?_) l
        obtain ⟨x1, hx1⟩ := sum_mem_range_algHom
            (evLocComp C i.succ 0 (smoothOpenElem C 0 (i.succ, false, g)) hs)
            Finset.univ (fun m' ↦ algebraMap k (RatFunc k) (res_q_th i m' j) /
              algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (C.toothPt i m')))
            fun m' _ ↦ by
              rw [div_eq_mul_inv]
              exact smul_mem_range_algHom _ _
                (inv_X_sub_C_mem_range_evLocComp0 hr1 C i.succ _ hs
                  (smoothOpenElem_lin_dvd C 0 (i.succ, false, g)) (C.toothPt i m')
                  (compF_eval_tooth_ne_zero C i m')
                  (smoothOpenElem_eval_toothNode_eq_zero C 0 false g i m'
                    (C.node_X0_ne_zero i m')))
        obtain ⟨x2, hx2⟩ := poly_mem_range_evLocComp hr1 C i.succ 0 (compF_ne_zero C i.succ) _ hs
          (smoothOpenElem_lin_dvd C 0 (i.succ, false, g)) (Δ i j)
        exact ⟨x1 + x2, by rw [map_add, hx1, hx2]; rfl⟩
    | true =>
      refine Fin.cases ?_ (fun i ↦ ?_) β
      · intro hs l
        refine vFromQ_mem_range_evLocComp hr C 0 0 (compF_ne_zero C 0) _ hs
          (smoothOpenElem_lin_dvd C 0 (0, true, g)) (q 0) (fun j ↦ ?_) l
        change t⁻¹ ^ (r + 2) * ∑ p : Fin s × Fin (r + 2), _ ∈ _
        rw [Finset.mul_sum]
        exact sum_mem_range_algHom _ _ _ fun p _ ↦ by
          rw [div_eq_mul_inv, ← mul_assoc, mul_comm (t⁻¹ ^ (r + 2)), mul_assoc]
          exact smul_mem_range_algHom _ _
            (inv_X_pow_mul_inv_X_sub_C_mem_range_evLocComp0 hr1 C 0 _ hs
              (smoothOpenElem_lin_dvd C 0 (0, true, g)) (r + 2) (C.spinePt p.1 p.2)
              (compF_eval_spine_ne_zero C p.1 p.2)
              (smoothOpenElem_eval_spineNode_eq_zero C 0 true g p.1 p.2
                ((compPoly_eval C p.1.succ 0 (C.toothPt p.1 p.2)).symm ▸
                  compF_eval_tooth_ne_zero C p.1 p.2)))
      · intro hs l
        refine vFromQ_mem_range_evLocComp hr C i.succ 0 (compF_ne_zero C i.succ) _ hs
          (smoothOpenElem_lin_dvd C 0 (i.succ, true, g)) (q i.succ) (fun j ↦ ?_) l
        change t⁻¹ ^ (r + 2) * ((∑ m' : Fin (r + 2), _) + _) ∈ _
        rw [mul_add, Finset.mul_sum]
        obtain ⟨x1, hx1⟩ := sum_mem_range_algHom
            (evLocComp C i.succ 0 (smoothOpenElem C 0 (i.succ, true, g)) hs)
            Finset.univ (fun m' ↦ t⁻¹ ^ (r + 2) *
              (algebraMap k (RatFunc k) (res_q_th i m' j) /
                algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (C.toothPt i m'))))
            fun m' _ ↦ by
              rw [div_eq_mul_inv, ← mul_assoc, mul_comm (t⁻¹ ^ (r + 2)), mul_assoc]
              exact smul_mem_range_algHom _ _
                (inv_X_pow_mul_inv_X_sub_C_mem_range_evLocComp0 hr1 C i.succ _ hs
                  (smoothOpenElem_lin_dvd C 0 (i.succ, true, g)) (r + 2) (C.toothPt i m')
                  (compF_eval_tooth_ne_zero C i m')
                  (smoothOpenElem_eval_toothNode_eq_zero C 0 true g i m'
                    (C.node_X0_ne_zero i m')))
        obtain ⟨x2, hx2⟩ := inv_X_pow_mul_compO0_subset_range_evLocComp hr1 C i.succ _ hs
          (smoothOpenElem_lin_dvd C 0 (i.succ, true, g)) (poly_mem_compO0 C i.succ (hΔ_deg i j))
        exact ⟨x1 + x2, by rw [map_add, hx1, hx2]⟩
  choose φ_sm0 hφ_sm0 using hsmooth0
  have hsmooth1 : ∀ u : SmoothOpenIdx r s,
      ∃ φ : Ideal.map (algebraMap P (Localization.Away (smoothOpenElem C (Fin.last r) u)))
            (combIdeal1 C)
          →ₗ[Localization.Away (smoothOpenElem C (Fin.last r) u)]
          (Localization.Away (smoothOpenElem C (Fin.last r) u) ⧸
            Ideal.map (algebraMap P (Localization.Away (smoothOpenElem C (Fin.last r) u)))
              (combIdeal1 C)),
        RealizesQ hr C (Fin.last r) (compG_ne_zero C) (combIdeal1 C) (combIdeal1_eq_iInf C)
          (smoothOpenElem C (Fin.last r) u) q φ := fun ⟨β, b, g⟩ ↦ by
    apply exists_smoothNormal_of_realizesQ hr C (Fin.last r) (compG_ne_zero C) (combIdeal1 C)
      (combIdeal1_eq_iInf C) (β, b, g) q
    cases b with
    | false =>
      refine Fin.cases ?_ (fun i ↦ ?_) β
      · intro hs l
        refine uFromQ_mem_range_evLocComp hr C 0 (Fin.last r) (compG_ne_zero C 0) _ hs
          (smoothOpenElem_lin_dvd C (Fin.last r) (0, false, g)) (q 0) (fun j ↦ ?_) l
        exact sum_mem_range_algHom _ _ _ fun p _ ↦ by
          rw [div_eq_mul_inv]
          exact smul_mem_range_algHom _ _
            (inv_X_sub_C_mem_range_evLocComp1 hr1 C 0 _ hs
              (smoothOpenElem_lin_dvd C (Fin.last r) (0, false, g)) (C.spinePt p.1 p.2)
              (compG_eval_spine_ne_zero C p.1 p.2)
              (smoothOpenElem_eval_spineNode_eq_zero C (Fin.last r) false g p.1 p.2
                ((compPoly_eval C p.1.succ (Fin.last r) (C.toothPt p.1 p.2)).symm ▸
                  compG_eval_tooth_ne_zero C p.1 p.2)))
      · intro hs l
        refine uFromQ_mem_range_evLocComp hr C i.succ (Fin.last r) (compG_ne_zero C i.succ) _ hs
          (smoothOpenElem_lin_dvd C (Fin.last r) (i.succ, false, g)) (q i.succ) (fun j ↦ ?_) l
        obtain ⟨x1, hx1⟩ := sum_mem_range_algHom
            (evLocComp C i.succ (Fin.last r)
              (smoothOpenElem C (Fin.last r) (i.succ, false, g)) hs)
            Finset.univ (fun m' ↦ algebraMap k (RatFunc k) (res_q_th i m' j) /
              algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (C.toothPt i m')))
            fun m' _ ↦ by
              rw [div_eq_mul_inv]
              exact smul_mem_range_algHom _ _
                (inv_X_sub_C_mem_range_evLocComp1 hr1 C i.succ _ hs
                  (smoothOpenElem_lin_dvd C (Fin.last r) (i.succ, false, g)) (C.toothPt i m')
                  (compG_eval_tooth_ne_zero C i m')
                  (smoothOpenElem_eval_toothNode_eq_zero C (Fin.last r) false g i m'
                    (C.node_Xr_ne_zero i m')))
        obtain ⟨x2, hx2⟩ := poly_mem_range_evLocComp hr1 C i.succ (Fin.last r)
          (compG_ne_zero C i.succ) _ hs (smoothOpenElem_lin_dvd C (Fin.last r) (i.succ, false, g))
          (Δ i j)
        exact ⟨x1 + x2, by rw [map_add, hx1, hx2]; rfl⟩
    | true =>
      refine Fin.cases ?_ (fun i ↦ ?_) β
      · intro hs l
        refine vFromQ_mem_range_evLocComp hr C 0 (Fin.last r) (compG_ne_zero C 0) _ hs
          (smoothOpenElem_lin_dvd C (Fin.last r) (0, true, g)) (q 0) (fun j ↦ ?_) l
        change t⁻¹ ^ (r + 2) * ∑ p : Fin s × Fin (r + 2), _ ∈ _
        rw [Finset.mul_sum]
        exact sum_mem_range_algHom _ _ _ fun p _ ↦ by
          rw [div_eq_mul_inv, ← mul_assoc, mul_comm (t⁻¹ ^ (r + 2)), mul_assoc]
          exact smul_mem_range_algHom _ _
            (inv_X_pow_mul_inv_X_sub_C_mem_range_evLocComp1 hr1 C 0 _ hs
              (smoothOpenElem_lin_dvd C (Fin.last r) (0, true, g)) (r + 2) (C.spinePt p.1 p.2)
              (compG_eval_spine_ne_zero C p.1 p.2)
              (smoothOpenElem_eval_spineNode_eq_zero C (Fin.last r) true g p.1 p.2
                ((compPoly_eval C p.1.succ (Fin.last r) (C.toothPt p.1 p.2)).symm ▸
                  compG_eval_tooth_ne_zero C p.1 p.2)))
      · intro hs l
        refine vFromQ_mem_range_evLocComp hr C i.succ (Fin.last r) (compG_ne_zero C i.succ) _ hs
          (smoothOpenElem_lin_dvd C (Fin.last r) (i.succ, true, g)) (q i.succ) (fun j ↦ ?_) l
        change t⁻¹ ^ (r + 2) * ((∑ m' : Fin (r + 2), _) + _) ∈ _
        rw [mul_add, Finset.mul_sum]
        obtain ⟨x1, hx1⟩ := sum_mem_range_algHom
            (evLocComp C i.succ (Fin.last r)
              (smoothOpenElem C (Fin.last r) (i.succ, true, g)) hs)
            Finset.univ (fun m' ↦ t⁻¹ ^ (r + 2) *
              (algebraMap k (RatFunc k) (res_q_th i m' j) /
                algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (C.toothPt i m'))))
            fun m' _ ↦ by
              rw [div_eq_mul_inv, ← mul_assoc, mul_comm (t⁻¹ ^ (r + 2)), mul_assoc]
              exact smul_mem_range_algHom _ _
                (inv_X_pow_mul_inv_X_sub_C_mem_range_evLocComp1 hr1 C i.succ _ hs
                  (smoothOpenElem_lin_dvd C (Fin.last r) (i.succ, true, g)) (r + 2) (C.toothPt i m')
                  (compG_eval_tooth_ne_zero C i m')
                  (smoothOpenElem_eval_toothNode_eq_zero C (Fin.last r) true g i m'
                    (C.node_Xr_ne_zero i m')))
        obtain ⟨x2, hx2⟩ := inv_X_pow_mul_compO1_subset_range_evLocComp hr1 C i.succ _ hs
          (smoothOpenElem_lin_dvd C (Fin.last r) (i.succ, true, g))
          (poly_mem_compO1 C i.succ (hΔ_deg i j))
        exact ⟨x1 + x2, by rw [map_add, hx1, hx2]⟩
  choose φ_sm1 hφ_sm1 using hsmooth1
  -- Step 5: Assemble cover families on `U₀` and `U₁` and glue.
  let φ0 : ∀ u : CoverIdx r s,
      Ideal.map (algebraMap P (Localization.Away (coverElem0 hr C u))) (combIdeal0 C)
        →ₗ[Localization.Away (coverElem0 hr C u)]
        (Localization.Away (coverElem0 hr C u) ⧸
          Ideal.map (algebraMap P (Localization.Away (coverElem0 hr C u))) (combIdeal0 C)) :=
    fun u ↦ match u with
      | Sum.inl s0 => φ_sm0 s0
      | Sum.inr p => φ_node0 p.1 p.2
  have hφ0_real : ∀ u : CoverIdx r s,
      RealizesQ hr C 0 (compF_ne_zero C) (combIdeal0 C) (combIdeal0_eq_iInf C)
        (coverElem0 hr C u) q (φ0 u) := fun u ↦ match u with
      | Sum.inl s0 => hφ_sm0 s0
      | Sum.inr p => hφ_node0_real p.1 p.2
  let φ1 : ∀ u : CoverIdx r s,
      Ideal.map (algebraMap P (Localization.Away (coverElem1 hr C u))) (combIdeal1 C)
        →ₗ[Localization.Away (coverElem1 hr C u)]
        (Localization.Away (coverElem1 hr C u) ⧸
          Ideal.map (algebraMap P (Localization.Away (coverElem1 hr C u))) (combIdeal1 C)) :=
    fun u ↦ match u with
      | Sum.inl s1 => φ_sm1 s1
      | Sum.inr p =>
        transportNormal (nodeGlueEquiv hr C p.1 p.2).toRingEquiv
          (map_combIdeal0_nodeGlueEquiv hr C p.1 p.2) (φ_node0 p.1 p.2)
  have hφ1_real : ∀ u : CoverIdx r s,
      RealizesQ hr C (Fin.last r) (compG_ne_zero C) (combIdeal1 C) (combIdeal1_eq_iInf C)
        (coverElem1 hr C u) q (φ1 u) := fun u ↦ match u with
      | Sum.inl s1 => hφ_sm1 s1
      | Sum.inr p => by
        obtain ⟨h0, h1, hsq⟩ := nodeGlueEquiv_compat hr C p.1 p.2
        exact (realizesQ_iff_transport_of_chartGlue hr C (sNode0 hr C p.1 p.2)
          (sNode1 hr C p.1 p.2) (nodeGlueEquiv hr C p.1 p.2) h0 h1 hsq
          (map_combIdeal0_nodeGlueEquiv hr C p.1 p.2) q (φ_node0 p.1 p.2)).mp
          (hφ_node0_real p.1 p.2)
  obtain ⟨ν₀, hν₀_loc, hν₀_real⟩ := exists_global_glue_of_realizesQ hr C 0 (compF_ne_zero C)
    (combIdeal0 C) (combIdeal0_eq_iInf C) (coverElem0 hr C) (combIdeal0_sup_cover_eq_top hr C)
    q φ0 hφ0_real
  obtain ⟨ν₁, hν₁_loc, hν₁_real⟩ := exists_global_glue_of_realizesQ hr C (Fin.last r)
    (compG_ne_zero C) (combIdeal1 C) (combIdeal1_eq_iInf C) (coverElem1 hr C)
    (combIdeal1_sup_cover_eq_top hr C) q φ1 hφ1_real
  refine ⟨ν₀, ν₁, ?_, fun i m ↦ ?_⟩
  · have htr_real : RealizesQ hr C (Fin.last r) (compG_ne_zero C) (combIdeal1 C)
        (combIdeal1_eq_iInf C) (MvPolynomial.X (chart1Zero hr1)) q
        (transportNormal (chartGlueEquiv k hr1).toRingEquiv (map_combIdeal0_chartGlueEquiv hr1 C)
          (restrictNormalAway (combIdeal0 C) (MvPolynomial.X (chart0Last hr1)) ν₀)) :=
      (realizesQ_iff_transport_chartGlue hr C q _).mp (hν₀_real (MvPolynomial.X (chart0Last hr1)))
    exact normalAway_eq_of_realizesQ hr C (Fin.last r) (compG_ne_zero C) (combIdeal1 C)
      (combIdeal1_eq_iInf C) (MvPolynomial.X (chart1Zero hr1))
      htr_real (hν₁_real (MvPolynomial.X (chart1Zero hr1)))
  · have hloc := hν₀_loc (Sum.inr (i, m))
    change restrictNormalAway (combIdeal0 C) (sNode0 hr C i m) ν₀ = φ_node0 i m at hloc
    rw [hloc]
    exact hφ_node0_val i m

/-- **Global first-order node-smoothing normal section**: evaluates to `1` on `nodeA0 * nodeB0`
at every node `(i, m)` and glues across `U₀` and `U₁` under `chartGlueEquiv`. -/
theorem exists_global_nodeSmoothing_normal [IsAlgClosed k] (hr : 2 ≤ r) (C : RationalComb k r s) :
    let P := MvPolynomial (Fin r) k
    have hr1 : 1 ≤ r := Nat.le_of_succ_le hr
    ∃ (ν₀ : combIdeal0 C →ₗ[P] (P ⧸ combIdeal0 C))
      (ν₁ : combIdeal1 C →ₗ[P] (P ⧸ combIdeal1 C)),
      transportNormal (chartGlueEquiv k hr1).toRingEquiv (map_combIdeal0_chartGlueEquiv hr1 C)
          (restrictNormalAway (combIdeal0 C) (MvPolynomial.X (chart0Last hr1)) ν₀) =
        restrictNormalAway (combIdeal1 C) (MvPolynomial.X (chart1Zero hr1)) ν₁ ∧
      ∀ (i : Fin s) (m : Fin (r + 2)),
        evalAtNodePt0 hr C i m
          (restrictNormalAway (combIdeal0 C) (sNode0 hr C i m) ν₀
            ⟨algebraMap P _ (nodeA0 hr C i m * nodeB0 hr C i m),
              nodeA0_mul_nodeB0_mem_I_S hr C i m⟩) = 1 :=
  exists_global_normal_with_nodeValues hr C (fun _ _ ↦ 1)

end GlobalNodeSmoothing

end AlgebraicGeometry
