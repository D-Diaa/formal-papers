module

public import PaperLib.Computability.Complexity.MaxLin.GSInitialOrder
public import PaperLib.FieldTheory.FunctionField.GarciaStichtenoth.InitialOrder
public import PaperLib.FieldTheory.FunctionField.GarciaStichtenoth.LaurentCode

/-!
# Evaluation and Laurent-Series Specification of the GS Initial Order

This module defines the closed-form initial order basis `gsInitBasis` of the level-`m` second
Garcia–Stichtenoth tower and proves:

1. exactness of the denominator list recurrence `gsDenomList` and truncated algebra multiplication
   `algMul`;
2. the pole bound `-ord_{P_∞}(gsInitBasis h t) ≤ 2 * (Q ^ m) ^ 3` at the unique infinite place;
3. exactness of the constructive splitting-point evaluation table `gsBuildInitEval`;
4. exactness of the constructive uniformly shifted Laurent series table `gsBuildInitSer` against
   `TauCeti.Place.laurentCoeff`.

## Main definitions

* `PaperLib.Computability.gsInitBasis`: closed-form product basis of the initial `E[X]`-order.

## Main results

* `PaperLib.Computability.gsDenomList_spec`: exact polynomial recovery for `gsDenomList`.
* `PaperLib.Computability.gsInitBasis_ord_inftyPlace_ge`: uniform pole bound `≤ 2 * D ^ 3`.
* `PaperLib.Computability.gsBuildInitEval_spec`: exact splitting-point evaluation table.
* `PaperLib.Computability.gsBuildInitSer_spec`: exact shifted Laurent series table at `P_∞`.

## References

* Arnaldo Garcia and Henning Stichtenoth, *On the asymptotic behaviour of some towers of function
  fields over finite fields*, J. Number Theory 61 (1996), no. 2, 248–273,
  `doi:10.1006/jnth.1996.0147`.
* Ken W. Shum, Ilia Aleshnikov, P. Vijay Kumar, Henning Stichtenoth, and Vinay Deolalikar, *A
  low-complexity algorithm for the construction of algebraic-geometric codes better than the
  Gilbert–Varshamov bound*, IEEE Trans. Inform. Theory 47 (2001), no. 6, 2225–2241,
  `doi:10.1109/18.945244`.
-/

public section

open Polynomial Matrix TauCeti PaperLib.FieldTheory PaperLib.PowerSeries PaperLib.RingTheory
open scoped IntermediateField BigOperators

namespace PaperLib.Computability

/-! ### 6. Exact Specification of the Constructive Initial Order -/

section InitialOrderSpec

theorem listToPoly_polyPowTrunc_of_lt {E : Type*} [CommRing E] {L : ℕ} {p : List E} :
    ∀ n : ℕ, (∀ k : ℕ, L ≤ k → ((listToPoly p) ^ n).coeff k = 0) →
      (∀ r ≤ n, ∀ k : ℕ, L ≤ k → ((listToPoly p) ^ r).coeff k = 0) →
      listToPoly (polyPowTrunc L p n) = (listToPoly p) ^ n
  | 0, h0, _ => by
    ext k
    rw [coeff_listToPoly, polyPowTrunc_zero, getD_psOne, pow_zero, Polynomial.coeff_one]
    by_cases hk : k < L
    · rw [ite_eq_left hk]
    · rw [ite_eq_right hk]
      have := h0 k (Nat.le_of_not_lt hk)
      simpa [Polynomial.coeff_one] using this.symm
  | n + 1, hsucc, hall => by
    rw [polyPowTrunc_succ, pow_succ']
    have hprev := listToPoly_polyPowTrunc_of_lt n (hall n (Nat.le_succ n))
      (fun r hr => hall r (hr.trans (Nat.le_succ n)))
    rw [← hprev]
    refine listToPoly_polyMulTrunc_of_lt fun k hk => ?_
    rw [hprev, ← pow_succ']
    exact hsucc k hk

theorem natDegree_lt_imp_coeff_eq_zero {E : Type*} [Semiring E] {p : E[X]} {L : ℕ}
    (hp : p.natDegree < L) : ∀ k : ℕ, L ≤ k → p.coeff k = 0 := fun _ hk =>
  Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hp hk)

/-- Exactness of `gsDenomList E L Q m` whenever `Q ≥ 2` and `Q ^ (2 * m + 2) < L`. -/
theorem gsDenomList_spec {E : Type*} [CommRing E] [Nontrivial E] {L Q : ℕ}
    (hQ : 2 ≤ Q) :
    ∀ (m : ℕ), Q ^ (2 * m + 2) < L →
      (gsDenomList E L Q m).length = m + 1 ∧
      ∀ k ≤ m,
        let pe := (gsDenomList E L Q m).getD k ([], [])
        pe.1.length = L ∧ pe.2.length = L ∧
        listToPoly pe.1 = gsDenomP E Q k ∧
        listToPoly pe.2 = gsDenomE E Q k
  | 0, hL => by
    have hL2 : Q ^ 2 < L := by simpa using hL
    have hQ1 : Q - 1 < L := by
      have : Q ≤ Q ^ 2 := by nlinarith
      omega
    have hQL : Q < L := by
      have : Q ≤ Q ^ 2 := by nlinarith
      omega
    refine ⟨rfl, fun k hk => ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0
    rw [gsDenomList_zero]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
    refine ⟨length_polyAdd L _ _, length_polyMonomial E L Q, ?_, ?_⟩
    · ext d
      rw [coeff_listToPoly, getD_polyAdd, gsDenomP_zero, Polynomial.coeff_add,
        Polynomial.coeff_X_pow, Polynomial.coeff_one]
      by_cases hd : d < L
      · rw [ite_eq_left hd, getD_psOne, ite_eq_left hd, getD_polyMonomial, ite_eq_left hd]
      · rw [ite_eq_right hd]
        have h1 : d ≠ Q - 1 := by omega
        have h2 : d ≠ 0 := by omega
        simp [h1, h2]
    · exact listToPoly_polyMonomial hQL
  | m + 1, hL => by
    have hL_prev : Q ^ (2 * m + 2) < L := by
      have : Q ^ (2 * m + 2) ≤ Q ^ (2 * (m + 1) + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    obtain ⟨hlen_prev, hprev⟩ := gsDenomList_spec (E := E) hQ m hL_prev
    refine ⟨length_gsDenomList E L Q (m + 1), fun k hk => ?_⟩
    by_cases hkm : k ≤ m
    · have hget : (gsDenomList E L Q (m + 1)).getD k ([], []) =
          (gsDenomList E L Q m).getD k ([], []) := by
        rw [gsDenomList_succ, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega : k < (gsDenomList E L Q m).length),
          ← List.getD_eq_getElem?_getD]
      rw [hget]
      exact hprev k hkm
    · have hkeq : k = m + 1 := by omega
      subst hkeq
      have hget : (gsDenomList E L Q (m + 1)).getD (m + 1) ([], []) =
          gsDenomListStep L Q ((gsDenomList E L Q m).getD m ([], [])) := by
        rw [gsDenomList_succ, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega : (gsDenomList E L Q m).length ≤ m + 1),
          hlen_prev, Nat.sub_self]
        rfl
      rw [hget]
      obtain ⟨_, _, hp_eq, he_eq⟩ := hprev m le_rfl
      obtain ⟨hdp, hde⟩ := natDegree_gsDenom_le (E := E) hQ m
      obtain ⟨hdp1, hde1⟩ := natDegree_gsDenom_le (E := E) hQ (m + 1)
      simp only [gsDenomListStep_fst, gsDenomListStep_snd]
      refine ⟨length_polyMulTrunc L _ _, length_polyPowTrunc L _ _, ?_, ?_⟩
      · have hp2 : listToPoly (polyMulTrunc L ((gsDenomList E L Q m).getD m ([], [])).1
            ((gsDenomList E L Q m).getD m ([], [])).1) = gsDenomP E Q m ^ 2 := by
          rw [listToPoly_polyMulTrunc_of_lt, hp_eq, sq]
          intro d hd
          rw [hp_eq]
          refine natDegree_lt_imp_coeff_eq_zero ?_ d hd
          have h1 : (gsDenomP E Q m * gsDenomP E Q m).natDegree ≤ 2 * Q ^ (2 * m + 1) := by
            calc _ ≤ (gsDenomP E Q m).natDegree + (gsDenomP E Q m).natDegree :=
                  Polynomial.natDegree_mul_le
              _ ≤ 2 * Q ^ (2 * m + 1) := by omega
          have h2 : 2 * Q ^ (2 * m + 1) ≤ Q ^ (2 * m + 2) := by
            rw [show Q ^ (2 * m + 2) = Q * Q ^ (2 * m + 1) by rw [pow_succ']]
            exact Nat.mul_le_mul_right _ hQ
          omega
        rw [listToPoly_polyMulTrunc_of_lt, hp2, he_eq, gsDenomP_succ]
        intro d hd
        rw [hp2, he_eq, ← gsDenomP_succ]
        refine natDegree_lt_imp_coeff_eq_zero ?_ d hd
        have : Q ^ (2 * (m + 1) + 1) ≤ Q ^ (2 * (m + 1) + 2) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega
      · have hpQm1 : listToPoly (polyPowTrunc L ((gsDenomList E L Q m).getD m ([], [])).1 (Q - 1)) =
            gsDenomP E Q m ^ (Q - 1) := by
          rw [listToPoly_polyPowTrunc_of_lt (Q - 1), hp_eq]
          · intro d hd
            rw [hp_eq]
            refine natDegree_lt_imp_coeff_eq_zero ?_ d hd
            have h1 : (gsDenomP E Q m ^ (Q - 1)).natDegree ≤ (Q - 1) * Q ^ (2 * m + 1) :=
              Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hdp)
            have h2 : (Q - 1) * Q ^ (2 * m + 1) ≤ Q ^ (2 * m + 2) := by
              rw [show Q ^ (2 * m + 2) = Q * Q ^ (2 * m + 1) by rw [pow_succ']]
              exact Nat.mul_le_mul_right _ (Nat.sub_le Q 1)
            omega
          · intro r hr d hd
            rw [hp_eq]
            refine natDegree_lt_imp_coeff_eq_zero ?_ d hd
            have h1 : (gsDenomP E Q m ^ r).natDegree ≤ (Q - 1) * Q ^ (2 * m + 1) :=
              Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_right _ hr).trans
                (Nat.mul_le_mul_left _ hdp))
            have h2 : (Q - 1) * Q ^ (2 * m + 1) ≤ Q ^ (2 * m + 2) := by
              rw [show Q ^ (2 * m + 2) = Q * Q ^ (2 * m + 1) by rw [pow_succ']]
              exact Nat.mul_le_mul_right _ (Nat.sub_le Q 1)
            omega
        have heBase : listToPoly (polyMulTrunc L
            (polyPowTrunc L ((gsDenomList E L Q m).getD m ([], [])).1 (Q - 1))
            ((gsDenomList E L Q m).getD m ([], [])).2) =
            gsDenomP E Q m ^ (Q - 1) * gsDenomE E Q m := by
          rw [listToPoly_polyMulTrunc_of_lt, hpQm1, he_eq]
          intro d hd
          rw [hpQm1, he_eq]
          refine natDegree_lt_imp_coeff_eq_zero ?_ d hd
          have h1 : (gsDenomP E Q m ^ (Q - 1) * gsDenomE E Q m).natDegree ≤
              (Q - 1) * Q ^ (2 * m + 1) + Q ^ (2 * m + 2) :=
            Polynomial.natDegree_mul_le.trans (Nat.add_le_add
              (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hdp)) hde)
          have hpow : Q ^ (2 * m + 2) = Q * Q ^ (2 * m + 1) := by rw [pow_succ']
          have hpow2 : Q ^ (2 * (m + 1) + 2) = Q * Q * Q ^ (2 * m + 2) := by
            rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 2 by omega, pow_add]; ring
          have h2 : (Q - 1) * Q ^ (2 * m + 1) + Q ^ (2 * m + 2) ≤ Q ^ (2 * (m + 1) + 2) := by
            rw [hpow2, hpow]
            calc (Q - 1) * Q ^ (2 * m + 1) + Q * Q ^ (2 * m + 1)
                ≤ Q * Q ^ (2 * m + 1) + Q * Q ^ (2 * m + 1) :=
                  Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.sub_le Q 1)) _
              _ = (2 * Q) * Q ^ (2 * m + 1) := by ring
              _ ≤ (Q * Q * Q) * Q ^ (2 * m + 1) := Nat.mul_le_mul_right _ (by nlinarith)
              _ = Q * Q * (Q * Q ^ (2 * m + 1)) := by ring
          omega
        rw [listToPoly_polyPowTrunc_of_lt Q, heBase, ← gsDenomE_succ]
        · intro d hd
          rw [heBase, ← gsDenomE_succ]
          exact natDegree_lt_imp_coeff_eq_zero (lt_of_le_of_lt hde1 hL) d hd
        · intro r hr d hd
          rw [heBase]
          refine natDegree_lt_imp_coeff_eq_zero ?_ d hd
          have h1 : ((gsDenomP E Q m ^ (Q - 1) * gsDenomE E Q m) ^ r).natDegree ≤
              r * ((Q - 1) * Q ^ (2 * m + 1) + Q ^ (2 * m + 2)) :=
            Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left r
              (Polynomial.natDegree_mul_le.trans (Nat.add_le_add
                (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hdp)) hde)))
          have h2 : r * ((Q - 1) * Q ^ (2 * m + 1) + Q ^ (2 * m + 2)) ≤
              Q * ((Q - 1) * Q ^ (2 * m + 1) + Q ^ (2 * m + 2)) := Nat.mul_le_mul_right _ hr
          have h3 : Q * ((Q - 1) * Q ^ (2 * m + 1) + Q ^ (2 * m + 2)) ≤ Q ^ (2 * (m + 1) + 2) := by
            have hpow : Q ^ (2 * m + 2) = Q * Q ^ (2 * m + 1) := by rw [pow_succ']
            have hpow2 : Q ^ (2 * (m + 1) + 2) = Q * Q * Q ^ (2 * m + 2) := by
              rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 2 by omega, pow_add]; ring
            rw [hpow2, hpow]
            calc Q * ((Q - 1) * Q ^ (2 * m + 1) + Q * Q ^ (2 * m + 1))
                ≤ Q * (Q * Q ^ (2 * m + 1) + Q * Q ^ (2 * m + 1)) :=
                  Nat.mul_le_mul_left Q
                    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.sub_le Q 1)) _)
              _ = (2 * Q * Q) * Q ^ (2 * m + 1) := by ring
              _ ≤ (Q * Q * Q) * Q ^ (2 * m + 1) := Nat.mul_le_mul_right _ (by nlinarith)
              _ = Q * Q * (Q * Q ^ (2 * m + 1)) := by ring
          omega

/-- Exact specification of `algMul` when all intermediate products have degree `< L`. -/
theorem algMul_spec {E : Type*} [CommRing E] {L D : ℕ}
    {TL : List (List (List (List E)))} {aL bL : List (List E)}
    {T : Fin D → Fin D → Fin D → E[X]} {a b : Fin D → E[X]}
    (hTL_len : TL.length = D)
    (hTL_eq : ∀ i j k : Fin D, listToPoly (((TL.getD i.val []).getD j.val []).getD k.val []) =
      T i j k)
    (ha_eq : ∀ i : Fin D, listToPoly (aL.getD i.val []) = a i)
    (hb_eq : ∀ j : Fin D, listToPoly (bL.getD j.val []) = b j)
    (hdeg_ab : ∀ i j : Fin D, (a i * b j).natDegree < L)
    (hdeg_abT : ∀ i j k : Fin D, (a i * b j * T i j k).natDegree < L) :
    (algMul L TL aL bL).length = D ∧
    ∀ k : Fin D,
      ((algMul L TL aL bL).getD k.val []).length = L ∧
      listToPoly ((algMul L TL aL bL).getD k.val []) =
        ∑ i : Fin D, ∑ j : Fin D, a i * b j * T i j k := by
  refine ⟨by rw [length_algMul, hTL_len], fun k => ?_⟩
  have hget : (algMul L TL aL bL).getD k.val [] =
      polySum L ((List.range D).flatMap fun i =>
        (List.range D).map fun j =>
          polyMulTrunc L (polyMulTrunc L (aL.getD i []) (bL.getD j []))
            (((TL.getD i []).getD j []).getD k.val [])) := by
    rw [getD_algMul L TL aL bL (hTL_len.symm ▸ k.isLt), hTL_len]
  rw [hget]
  refine ⟨length_polySum L _, ?_⟩
  rw [listToPoly_polySum fun p hp d hd => by
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hp
    obtain ⟨i, _, j, _, rfl⟩ := hp
    rw [getD_polyMulTrunc, ite_eq_right (Nat.not_lt.mpr hd)]]
  rw [List.map_flatMap]
  change (((List.range D).map fun a =>
    ((List.range D).map fun j =>
      polyMulTrunc L (polyMulTrunc L (aL.getD a []) (bL.getD j []))
        (((TL.getD a []).getD j []).getD k.val [])).map listToPoly).flatten).sum = _
  rw [List.sum_flatten]
  have hsum_range : ∀ (n : ℕ) (f : ℕ → E[X]), ((List.range n).map f).sum =
      ∑ i ∈ Finset.range n, f i := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, Finset.sum_range_succ, ih]
  rw [List.map_map, hsum_range, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, List.map_map]
  rw [hsum_range, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [Function.comp_apply]
  have hab : listToPoly (polyMulTrunc L (aL.getD i.val []) (bL.getD j.val [])) = a i * b j := by
    rw [listToPoly_polyMulTrunc_of_lt, ha_eq i, hb_eq j]
    intro d hd; rw [ha_eq i, hb_eq j]
    exact natDegree_lt_imp_coeff_eq_zero (hdeg_ab i j) d hd
  rw [listToPoly_polyMulTrunc_of_lt, hab, hTL_eq i j k]
  intro d hd; rw [hab, hTL_eq i j k]
  exact natDegree_lt_imp_coeff_eq_zero (hdeg_abT i j k) d hd

/-- Canonical closed-form initial basis `v_t = ∏_{j < m} (p_j(x_0) * x_{j + 1}) ^ d_j` for a
level-`m` Garcia–Stichtenoth tower, where `d_j = (t / Q ^ j) % Q` are the base-`Q` digits of `t`. -/
noncomputable def gsInitBasis {E K : Type*} [Field E] [Field K] [Algebra E K]
    {Q m : ℕ} {x : Fin (m + 1) → K} (_h : IsGSTower E Q m x) : Fin (Q ^ m) → K :=
  fun t =>
    ∏ j : Fin m, (aeval (x 0) (gsDenomP E Q j.val) * x j.succ) ^ ((t.val / Q ^ j.val) % Q)

theorem gsInitBasis_zero {E K : Type*} [Field E] [Field K] [Algebra E K]
    {Q : ℕ} {x : Fin 1 → K} (h : IsGSTower E Q 0 x) (t : Fin (Q ^ 0)) :
    gsInitBasis h t = 1 := by
  simp [gsInitBasis]

theorem gsInitBasis_succ {E K : Type*} [Field E] [Field K] [Algebra E K]
    {Q m : ℕ} (hQ : 0 < Q) {x : Fin (m + 2) → K} (h : IsGSTower E Q (m + 1) x)
    (t : Fin (Q ^ (m + 1))) :
    let km : Fin (m + 2) := ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩
    let h₀ := h.isGSTower_prefix km
    let D := Q ^ m
    have hD : 0 < D := pow_pos hQ m
    gsInitBasis h t =
      (aeval (x 0) (gsDenomP E Q m) * x (Fin.last (m + 1))) ^ (t.val / D) *
        algebraMap (h.level km) K (gsInitBasis h₀ ⟨t.val % D, Nat.mod_lt _ hD⟩) := by
  intro km h₀ D hD
  rw [gsInitBasis, Fin.prod_univ_castSucc, mul_comm]
  congr 1
  · have hlt : t.val / D < Q := by
      have ht : t.val < D * Q := by simpa [D, pow_succ] using t.isLt
      exact Nat.div_lt_of_lt_mul (mul_comm D Q ▸ ht)
    simp only [Fin.val_last, Fin.succ_last]
    rw [Nat.mod_eq_of_lt (by simpa [D] using hlt)]
  · rw [gsInitBasis, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hdig : (t.val / Q ^ j.val) % Q = ((t.val % D) / Q ^ j.val) % Q := by
      have hdiv_mod : t.val = D * (t.val / D) + t.val % D := (Nat.div_add_mod t.val D).symm
      have hQj_pos : 0 < Q ^ j.val := pow_pos hQ j.val
      have hD_eq : D = Q ^ j.val * Q ^ (m - j.val) := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt j.isLt)]
      obtain ⟨c, hc⟩ := dvd_pow_self Q (show m - j.val ≠ 0 by omega)
      calc (t.val / Q ^ j.val) % Q
          = ((Q ^ j.val * (Q ^ (m - j.val) * (t.val / D)) + t.val % D) / Q ^ j.val) % Q := by
            rw [← mul_assoc, ← hD_eq, ← hdiv_mod]
        _ = (Q * (c * (t.val / D)) + (t.val % D) / Q ^ j.val) % Q := by
            rw [Nat.mul_add_div hQj_pos, hc, mul_assoc]
        _ = ((t.val % D) / Q ^ j.val) % Q := Nat.mul_add_mod _ _ _
    simp only [Fin.val_castSucc]
    rw [hdig, map_pow, map_mul]
    congr 1
    congr 1
    · have h0 : algebraMap (h.level km) K (h.prefixCoord km 0) = x 0 := rfl
      rw [← h0, Polynomial.aeval_algebraMap_apply]

private theorem gsDenomP_ord_inftyPlace_ge {E K : Type*} [Field E] [Fintype E] [Field K]
    [Algebra E K] {Q m : ℕ} (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    {x : Fin (m + 1) → K} (h : IsGSTower E Q m x) (p : E[X]) :
    -((Q ^ m : ℤ) * (p.natDegree : ℤ)) ≤ (h.inftyPlace hQ hcard).ord (aeval (x 0) p) := by
  let Pinf := h.inftyPlace hQ hcard
  have hord0 : Pinf.ord (x 0) = -((Q ^ m : ℕ) : ℤ) := by
    simpa [Pinf] using h.ord_inftyPlace hQ hcard 0
  have hval_le : Pinf.valuation (aeval (x 0) p) ≤
      WithZero.exp ((Q ^ m : ℤ) * (p.natDegree : ℤ)) := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p, map_sum]
    refine Valuation.map_sum_le Pinf.valuation fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    by_cases hc : p.coeff k = 0
    · simp [hc]
    · have hne : algebraMap E K (p.coeff k) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap E K).injective).mpr hc
      rw [map_mul, Place.valuation_eq_exp_neg_ord _ hne, Place.ord_algebraMap Pinf (p.coeff k),
        neg_zero, WithZero.exp_zero, one_mul,
        Place.valuation_eq_exp_neg_ord _ (pow_ne_zero k (h.coord_ne_zero hQ 0)),
        Pinf.ord_pow, hord0]
      rw [WithZero.exp_le_exp]
      have hkle : (k : ℤ) ≤ (p.natDegree : ℤ) := by omega
      have hQpos : (0 : ℤ) ≤ (Q ^ m : ℤ) := by positivity
      push_cast
      nlinarith
  by_cases hp0 : aeval (x 0) p = 0
  · rw [hp0, Pinf.ord_zero]
    exact neg_nonpos.mpr (by positivity)
  · rw [Place.valuation_eq_exp_neg_ord _ hp0, WithZero.exp_le_exp] at hval_le
    linarith

/-- **Pole bound at `P_∞` for `gsInitBasis`:** `-ord_{P_∞}(v_t) ≤ 2 * (Q ^ m) ^ 3` for all `t`. -/
theorem gsInitBasis_ord_inftyPlace_ge {E K : Type*} [Field E] [Fintype E] [Field K]
    [Algebra E K] {Q m : ℕ} (hQ : 4 ≤ Q) (hcard : Fintype.card E = Q ^ 2)
    {x : Fin (m + 1) → K} (h : IsGSTower E Q m x) (t : Fin (Q ^ m)) :
    -(2 * ((Q ^ m : ℕ) : ℤ) ^ 3) ≤ (h.inftyPlace (by omega) hcard).ord (gsInitBasis h t) := by
  let Pinf := h.inftyPlace (by omega) hcard
  have hQ1 : 1 < Q := by omega
  have hne : ∀ j : Fin m, (aeval (x 0) (gsDenomP E Q j.val) * x j.succ) ^
      ((t.val / Q ^ j.val) % Q) ≠ 0 := by
    intro j
    refine pow_ne_zero _ (mul_ne_zero ?_ (h.coord_ne_zero hQ1 j.succ))
    intro h0
    have hmon := (gsDenom_monic (E := E) hQ1 j.val).1.ne_zero
    exact h.transcendental_zero ⟨gsDenomP E Q j.val, hmon, h0⟩
  rw [gsInitBasis, Pinf.ord_prod _ fun j _ => hne j]
  have hterm : ∀ j : Fin m,
      -((Q - 1 : ℤ) * ((Q ^ m : ℤ) * (Q ^ (2 * j.val + 1) : ℤ) + (Q ^ m : ℤ))) ≤
        Pinf.ord ((aeval (x 0) (gsDenomP E Q j.val) * x j.succ) ^
          ((t.val / Q ^ j.val) % Q)) := by
    intro j
    rw [Pinf.ord_pow, Pinf.ord_mul (fun h0 => h.transcendental_zero
      ⟨gsDenomP E Q j.val, (gsDenom_monic (E := E) hQ1 j.val).1.ne_zero, h0⟩)
      (h.coord_ne_zero hQ1 j.succ)]
    have hp_ord := gsDenomP_ord_inftyPlace_ge hQ1 hcard h (gsDenomP E Q j.val)
    have hdp : ((gsDenomP E Q j.val).natDegree : ℤ) ≤ (Q ^ (2 * j.val + 1) : ℤ) := by
      exact_mod_cast (natDegree_gsDenom_le (E := E) (by omega) j.val).1
    have hx_ord : -(Q ^ m : ℤ) ≤ Pinf.ord (x j.succ) := by
      rw [h.ord_inftyPlace hQ1 hcard j.succ]
      have : Q ^ (m - j.succ.val) ≤ Q ^ m := Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
      exact_mod_cast Int.neg_le_neg (Int.ofNat_le.mpr this)
    have hdig_le : (((t.val / Q ^ j.val) % Q : ℕ) : ℤ) ≤ (Q - 1 : ℤ) := by
      have : (t.val / Q ^ j.val) % Q < Q := Nat.mod_lt _ (by omega)
      omega
    have hbase : -((Q ^ m : ℤ) * (Q ^ (2 * j.val + 1) : ℤ) + (Q ^ m : ℤ)) ≤
        Pinf.ord (aeval (x 0) (gsDenomP E Q j.val)) + Pinf.ord (x j.succ) := by
      have hQpos : (0 : ℤ) ≤ (Q ^ m : ℤ) := by positivity
      nlinarith
    have hdig_nn : (0 : ℤ) ≤ (((t.val / Q ^ j.val) % Q : ℕ) : ℤ) := Int.natCast_nonneg _
    have hpos_b : (0 : ℤ) ≤ (Q ^ m : ℤ) * (Q ^ (2 * j.val + 1) : ℤ) + (Q ^ m : ℤ) := by positivity
    nlinarith
  have hsum_le : -(∑ j : Fin m, (Q - 1 : ℤ) * ((Q ^ m : ℤ) * (Q ^ (2 * j.val + 1) : ℤ) +
      (Q ^ m : ℤ))) ≤
      ∑ j : Fin m, Pinf.ord ((aeval (x 0) (gsDenomP E Q j.val) * x j.succ) ^
        ((t.val / Q ^ j.val) % Q)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun j _ => hterm j
  refine le_trans ?_ hsum_le
  rw [neg_le_neg_iff]
  have hgeom : ∀ n : ℕ, ∑ k ∈ Finset.range n, (Q - 1 : ℤ) * (Q ^ (2 * k + 1) : ℤ) ≤
      (Q ^ (2 * n) : ℤ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, show 2 * (n + 1) = (2 * n) + 2 by omega, pow_add, pow_add,
        pow_one]
      have hpos : (0 : ℤ) ≤ (Q : ℤ) ^ (2 * n) := by positivity
      have hQ2 : (1 : ℤ) + (Q - 1) * Q ≤ Q ^ 2 := by nlinarith
      nlinarith
  have hm_bound : ∀ n : ℕ, (n : ℤ) * (Q - 1 : ℤ) ≤ (Q ^ (2 * n) : ℤ) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      push_cast
      rw [show 2 * (k + 1) = (2 * k) + 2 by omega, pow_add]
      have h1 : (1 : ℤ) ≤ (Q : ℤ) ^ (2 * k) := one_le_pow₀ (by omega)
      have hQ_sub : (Q - 1 : ℤ) ≤ (Q : ℤ) ^ 2 - 1 := by nlinarith
      have hmul : (Q : ℤ) ^ 2 - 1 ≤ (Q : ℤ) ^ (2 * k) * ((Q : ℤ) ^ 2 - 1) := by nlinarith
      linarith
  calc ∑ j : Fin m, (Q - 1 : ℤ) * ((Q ^ m : ℤ) * (Q ^ (2 * j.val + 1) : ℤ) + (Q ^ m : ℤ))
      = (Q ^ m : ℤ) * (∑ k ∈ Finset.range m, (Q - 1 : ℤ) * (Q ^ (2 * k + 1) : ℤ)) +
          (Q ^ m : ℤ) * ((m : ℤ) * (Q - 1 : ℤ)) := by
        rw [Fin.sum_univ_eq_sum_range (fun k => (Q - 1 : ℤ) * ((Q ^ m : ℤ) *
          (Q ^ (2 * k + 1) : ℤ) + (Q ^ m : ℤ)))]
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun k _ => by ring
        · simp; ring
    _ ≤ (Q ^ m : ℤ) * (Q ^ (2 * m) : ℤ) + (Q ^ m : ℤ) * (Q ^ (2 * m) : ℤ) := by
        have hpos : (0 : ℤ) ≤ (Q ^ m : ℤ) := by positivity
        exact add_le_add (mul_le_mul_of_nonneg_left (hgeom m) hpos)
          (mul_le_mul_of_nonneg_left (hm_bound m) hpos)
    _ = 2 * ((Q ^ m : ℕ) : ℤ) ^ 3 := by
        push_cast; rw [← pow_add, show m + 2 * m = 3 * m by omega, mul_comm 3 m, pow_mul]; ring

/-- Every `gsInitBasis h t` is integral at every splitting place `gsPlace h α`. -/
theorem gsInitBasis_mem_integers_gsPlace {E K : Type*} [Field E] [Fintype E] [DecidableEq E]
    [Field K] [Algebra E K] {Q m : ℕ} (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    {x : Fin (m + 1) → K} (h : IsGSTower E Q m x) (t : Fin (Q ^ m))
    {α : Fin (m + 1) → E} (hα : α ∈ gsPoints E Q m) :
    gsInitBasis h t ∈ (h.gsPlace hQ hcard hα).integers := by
  let P := h.gsPlace hQ hcard hα
  rw [gsInitBasis]
  refine prod_mem fun j _ =>
    pow_mem (mul_mem ?_ (h.coord_mem_integers_gsPlace hQ hcard hα j.succ)) _
  rw [Polynomial.as_sum_range_C_mul_X_pow (gsDenomP E Q j.val), map_sum]
  refine sum_mem fun k _ => ?_
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  exact mul_mem (P.algebraMap_mem_integers _)
    (pow_mem (h.coord_mem_integers_gsPlace hQ hcard hα 0) k)

/-- Exact evaluation of `gsInitBasis h t` at `gsPlace h α`: equals the product
`∏ j, (p_j(α 0) * α (j + 1)) ^ d_j`. -/
theorem gsEval_gsInitBasis {E K : Type*} [Field E] [Fintype E] [DecidableEq E]
    [Field K] [Algebra E K] {Q m : ℕ} (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    {x : Fin (m + 1) → K} (h : IsGSTower E Q m x) (t : Fin (Q ^ m))
    {α : Fin (m + 1) → E} (hα : α ∈ gsPoints E Q m) :
    h.gsEval hQ hcard hα ⟨gsInitBasis h t, gsInitBasis_mem_integers_gsPlace hQ hcard h t hα⟩ =
      ∏ j : Fin m, ((gsDenomP E Q j.val).eval (α 0) * α j.succ) ^ ((t.val / Q ^ j.val) % Q) := by
  let P := h.gsPlace hQ hcard hα
  have hp_mem : ∀ j : Fin m, aeval (x 0) (gsDenomP E Q j.val) ∈ P.integers := fun j => by
    rw [Polynomial.as_sum_range_C_mul_X_pow (gsDenomP E Q j.val), map_sum]
    refine sum_mem fun k _ => ?_
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    exact mul_mem (P.algebraMap_mem_integers _)
      (pow_mem (h.coord_mem_integers_gsPlace hQ hcard hα 0) k)
  have hp_eval : ∀ j : Fin m,
      h.gsEval hQ hcard hα ⟨aeval (x 0) (gsDenomP E Q j.val), hp_mem j⟩ =
        (gsDenomP E Q j.val).eval (α 0) := by
    intro j
    have heq : (⟨aeval (x 0) (gsDenomP E Q j.val), hp_mem j⟩ : P.integers) =
        ∑ k ∈ Finset.range ((gsDenomP E Q j.val).natDegree + 1),
          algebraMap E P.integers ((gsDenomP E Q j.val).coeff k) *
            ⟨x 0, h.coord_mem_integers_gsPlace hQ hcard hα 0⟩ ^ k := by
      apply Subtype.ext
      push_cast
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow (gsDenomP E Q j.val), map_sum]
      refine Finset.sum_congr rfl fun k _ => by
        rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [heq, map_sum]
    conv_rhs => rw [Polynomial.eval_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, AlgHom.commutes, map_pow, h.gsEval_coord hQ hcard hα 0]
    rfl
  have hprod : (⟨gsInitBasis h t, gsInitBasis_mem_integers_gsPlace hQ hcard h t hα⟩ : P.integers) =
      ∏ j : Fin m, (⟨aeval (x 0) (gsDenomP E Q j.val), hp_mem j⟩ *
        ⟨x j.succ, h.coord_mem_integers_gsPlace hQ hcard hα j.succ⟩) ^
          ((t.val / Q ^ j.val) % Q) := by
    apply Subtype.ext; push_cast; rfl
  rw [hprod, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow, map_mul, hp_eval j, h.gsEval_coord hQ hcard hα j.succ]

/-- Exactness of `gsBuildInitEval`: agrees with `gsEval_gsInitBasis` at every point in `pts`. -/
theorem gsBuildInitEval_spec {E K : Type*} [Field E] [Fintype E] [DecidableEq E]
    [Field K] [Algebra E K] {Q m L : ℕ} (hQ : 2 ≤ Q) (hcard : Fintype.card E = Q ^ 2)
    (hL : Q ^ (2 * m + 2) < L) {x : Fin (m + 1) → K} (h : IsGSTower E Q m x)
    (pts : List (List E)) :
    (gsBuildInitEval L Q m pts).length = Q ^ m ∧
    (∀ row ∈ gsBuildInitEval L Q m pts, row.length = pts.length) ∧
    ∀ (idx : ℕ) (_hidx : idx < pts.length) (α : Fin (m + 1) → E) (hα : α ∈ gsPoints E Q m),
      pts.getD idx [] = List.ofFn α →
      ∀ t : Fin (Q ^ m),
        ((gsBuildInitEval L Q m pts).getD t.val []).getD idx 0 =
          h.gsEval (by omega) hcard hα
            ⟨gsInitBasis h t, gsInitBasis_mem_integers_gsPlace (by omega) hcard h t hα⟩ := by
  obtain ⟨_, hden⟩ := gsDenomList_spec (E := E) hQ m hL
  let denoms := gsDenomList E L Q m
  let step : ℕ × List (List E) → ℕ × List (List E) := fun st =>
    let k := st.1
    let curEval := st.2
    let pk := (denoms.getD k ([], [])).1
    let uVals : List E := pts.map fun tup => polyEval (tup.getD 0 0) pk * tup.getD (k + 1) 0
    let nextEval := (List.range Q).flatMap fun q =>
      curEval.map fun row =>
        (List.range pts.length).map fun idx => (uVals.getD idx 0) ^ q * row.getD idx 0
    (k + 1, nextEval)
  have hsum_const : ∀ (l : List ℕ) (c : ℕ), (l.map fun _ => c).sum = l.length * c := by
    intro l c
    induction l with
    | nil => simp
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul,
        add_comm]
  have hinv : ∀ (n : ℕ) (hn : n ≤ m),
      let st := step^[n] (0, [List.replicate pts.length 1])
      st.1 = n ∧ st.2.length = Q ^ n ∧ (∀ row ∈ st.2, row.length = pts.length) ∧
      ∀ (idx : ℕ) (hidx : idx < pts.length) (α : Fin (m + 1) → E),
        pts.getD idx [] = List.ofFn α →
        ∀ t : Fin (Q ^ n),
          (st.2.getD t.val []).getD idx 0 =
            ∏ j : Fin n, ((gsDenomP E Q j.val).eval (α 0) * α ⟨j.val + 1, by omega⟩) ^
              ((t.val / Q ^ j.val) % Q) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨rfl, rfl, fun row hrow => by
        simp only [Function.iterate_zero, id_eq, List.mem_singleton] at hrow
        rw [hrow]
        exact List.length_replicate,
        fun idx hidx α _ t => ?_⟩
      have ht0 : t.val = 0 := by have := t.isLt; simp at this; omega
      simp [ht0, List.getD_eq_getElem?_getD, hidx]
    | succ n ih =>
      intro hn
      obtain ⟨h1, hlen, hrows, heval⟩ := ih (by omega)
      set prev := (step^[n] (0, [List.replicate pts.length 1])).2
      have hsucc : step^[n + 1] (0, [List.replicate pts.length 1]) =
          (n + 1, (List.range Q).flatMap fun q =>
            prev.map fun row =>
              (List.range pts.length).map fun idx =>
                ((pts.map fun tup => polyEval (tup.getD 0 0) (denoms.getD n ([], [])).1 *
                  tup.getD (n + 1) 0).getD idx 0) ^ q * row.getD idx 0) := by
        dsimp only [prev]
        rw [Function.iterate_succ_apply']
        simp only [step, h1]
      rw [hsucc]
      refine ⟨rfl, ?_, ?_, ?_⟩
      · rw [List.length_flatMap]
        simp only [List.length_map, hlen]
        rw [hsum_const, List.length_range, pow_succ']
      · intro row hrow
        simp only [List.mem_flatMap, List.mem_map] at hrow
        obtain ⟨_, _, _, _, rfl⟩ := hrow
        simp
      · intro idx hidx α hpts t
        have hDpos : 0 < Q ^ n := pow_pos (by omega) n
        set q := t.val / Q ^ n
        set r := t.val % Q ^ n
        have hq : q < Q := Nat.div_lt_of_lt_mul (by rw [mul_comm]; simpa [pow_succ'] using t.isLt)
        have hr : r < Q ^ n := Nat.mod_lt _ hDpos
        have hflat_get : ∀ (L_outer : List (List (List E))),
            (∀ blk ∈ L_outer, blk.length = Q ^ n) →
            ∀ (a b : ℕ), a < L_outer.length → b < Q ^ n →
              L_outer.flatten.getD (a * Q ^ n + b) [] = (L_outer.getD a []).getD b [] := by
          intro L_outer
          induction L_outer with
          | nil => intro _ a _ ha; simp at ha
          | cons blk blks ihb =>
            intro hblks a b ha hb
            have hblk := hblks blk List.mem_cons_self
            cases a with
            | zero =>
              simp only [Nat.zero_mul, Nat.zero_add, List.flatten_cons, List.getD_eq_getElem?_getD,
                List.getElem?_cons_zero, Option.getD_some,
                List.getElem?_append_left (by omega : b < blk.length)]
            | succ a =>
              have hshift : (a + 1) * Q ^ n + b = blk.length + (a * Q ^ n + b) := by
                rw [hblk]; ring
              rw [List.flatten_cons, hshift]
              simp only [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (Nat.le_add_right _ _),
                Nat.add_sub_cancel_left, List.getElem?_cons_succ]
              exact ihb (fun x hx => hblks x (List.mem_cons_of_mem _ hx)) a b (by simpa using ha) hb
        let blocks : List (List (List E)) := (List.range Q).map fun q' =>
          prev.map fun row =>
            (List.range pts.length).map fun idx' =>
              ((pts.map fun tup => polyEval (tup.getD 0 0) (denoms.getD n ([], [])).1 *
                tup.getD (n + 1) 0).getD idx' 0) ^ q' * row.getD idx' 0
        have ht_eq : t.val = q * Q ^ n + r := by rw [mul_comm, Nat.div_add_mod]
        have hflat_eq : ((List.range Q).flatMap fun q' =>
            prev.map fun row =>
              (List.range pts.length).map fun idx' =>
                ((pts.map fun tup => polyEval (tup.getD 0 0) (denoms.getD n ([], [])).1 *
                  tup.getD (n + 1) 0).getD idx' 0) ^ q' * row.getD idx' 0) = blocks.flatten := rfl
        rw [hflat_eq, ht_eq, hflat_get blocks (fun blk hblk => by
          simp only [blocks, List.mem_map] at hblk
          obtain ⟨_, _, rfl⟩ := hblk; simp [hlen]) q r (by simp [blocks, hq]) hr]
        have hblk_get : (blocks.getD q []).getD r [] =
            (List.range pts.length).map fun idx' =>
              ((pts.map fun tup => polyEval (tup.getD 0 0) (denoms.getD n ([], [])).1 *
                tup.getD (n + 1) 0).getD idx' 0) ^ q * (prev.getD r []).getD idx' 0 := by
          simp only [blocks, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range hq, Option.map_some, Option.getD_some,
            List.getElem?_eq_getElem (by omega : r < prev.length)]
        rw [hblk_get]
        have hidx_get : ((List.range pts.length).map fun idx' =>
            ((pts.map fun tup => polyEval (tup.getD 0 0) (denoms.getD n ([], [])).1 *
              tup.getD (n + 1) 0).getD idx' 0) ^ q * (prev.getD r []).getD idx' 0).getD idx 0 =
            ((pts.map fun tup => polyEval (tup.getD 0 0) (denoms.getD n ([], [])).1 *
              tup.getD (n + 1) 0).getD idx 0) ^ q * (prev.getD r []).getD idx 0 := by
          simp [List.getD_eq_getElem?_getD, hidx]
        rw [hidx_get, heval idx hidx α hpts ⟨r, hr⟩]
        have hu_val : (pts.map fun tup => polyEval (tup.getD 0 0) (denoms.getD n ([], [])).1 *
            tup.getD (n + 1) 0).getD idx 0 =
            (gsDenomP E Q n).eval (α 0) * α ⟨n + 1, by omega⟩ := by
          have hget_pts : (pts.map fun tup => polyEval (tup.getD 0 0) (denoms.getD n ([], [])).1 *
              tup.getD (n + 1) 0).getD idx 0 =
              polyEval ((pts.getD idx []).getD 0 0) (denoms.getD n ([], [])).1 *
                (pts.getD idx []).getD (n + 1) 0 := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
          rw [hget_pts, hpts, polyEval_eq_eval_listToPoly, (hden n (by omega)).2.2.1]
          simp [List.getD_eq_getElem?_getD, show n + 1 < m + 1 by omega]
        rw [hu_val]
        conv_rhs => rw [Fin.prod_univ_castSucc, mul_comm]
        congr 1
        · simp only [Fin.val_last]
          rw [mul_comm q (Q ^ n), Nat.mul_add_div hDpos, Nat.div_eq_of_lt hr, add_zero,
            Nat.mod_eq_of_lt hq]
        · refine Finset.prod_congr rfl fun j _ => ?_
          simp only [Fin.val_castSucc]
          congr 1
          have hD_eq : Q ^ n = Q ^ j.val * Q ^ (n - j.val) := by
            rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt j.isLt)]
          have hQj_pos : 0 < Q ^ j.val := pow_pos (by omega) j.val
          have hQ_dvd : Q ∣ Q ^ (n - j.val) := dvd_pow_self Q (by omega)
          obtain ⟨c, hc⟩ := hQ_dvd
          conv_rhs => rw [mul_comm q (Q ^ n), hD_eq, mul_assoc, Nat.mul_add_div hQj_pos,
            hc, mul_assoc, Nat.mul_add_mod]
  obtain ⟨_, hlen, hrows, heval⟩ := hinv m le_rfl
  refine ⟨hlen, hrows, fun idx hidx α hα hpts t => ?_⟩
  rw [gsEval_gsInitBasis (by omega) hcard h t hα]
  exact heval idx hidx α hpts t

/-- Exactness of `gsBuildInitSer`: when `coordSeries` agrees with `t ^ (Q ^ (m - i)) * x_i` mod
`t ^ N` and `2 * (Q ^ m) ^ 3 ≤ L_pole`, entry `t` of `gsBuildInitSer` agrees with
`t ^ L_pole * gsInitBasis h t` mod `t ^ N`. -/
theorem gsBuildInitSer_spec {E K : Type*} [Field E] [Fintype E] [Field K] [Algebra E K]
    {Q m N L_pole : ℕ} (hQ : 4 ≤ Q) (hcard : Fintype.card E = Q ^ 2)
    (hL_pole : 2 * (Q ^ m) ^ 3 ≤ L_pole)
    {x : Fin (m + 1) → K} (h : IsGSTower E Q m x)
    {coordSeries : List (List E)} {shifts : List ℕ}
    (hshifts : ∀ i : Fin (m + 1), shifts.getD i.val 0 = Q ^ (m - i.val)) :
    let Pinf := h.inftyPlace (by omega) hcard
    let hdeg : Pinf.degree = 1 := h.degree_inftyPlace (by omega) hcard
    let t_unif : K := (x (Fin.last m))⁻¹
    let ht : Pinf.ord t_unif = 1 := by
      rw [Pinf.ord_inv]
      have h1 : Pinf.ord (x (Fin.last m)) = -1 := by
        simpa [Pinf, Fin.val_last] using h.ord_inftyPlace (by omega) hcard (Fin.last m)
      rw [h1]; norm_num
    (∀ (i : Fin (m + 1)) (k : ℕ), k < N →
      (coordSeries.getD i.val []).getD k 0 =
        Pinf.laurentCoeff hdeg ht (k : ℤ) (t_unif ^ (Q ^ (m - i.val)) * x i)) →
    let ser := gsBuildInitSer N Q m (Q ^ m) L_pole coordSeries shifts
    ser.length = Q ^ m ∧
    (∀ row ∈ ser, row.length = N) ∧
    ∀ (idx : Fin (Q ^ m)) (k : ℕ), k < N →
      (ser.getD idx.val []).getD k 0 =
        Pinf.laurentCoeff hdeg ht (k : ℤ) (t_unif ^ L_pole * gsInitBasis h idx) := by
  intro Pinf hdeg t_unif ht hcs
  have hQ1 : 1 < Q := by omega
  set D := Q ^ m
  have ht_int : t_unif ∈ Pinf.integers := Pinf.mem_integers_iff_ord_nonneg.mpr (by omega)
  have hx_shift_int : ∀ i : Fin (m + 1), t_unif ^ (Q ^ (m - i.val)) * x i ∈ Pinf.integers := by
    intro i
    rw [Pinf.mem_integers_iff_ord_nonneg,
      Pinf.ord_mul (pow_ne_zero _ (inv_ne_zero (h.coord_ne_zero hQ1 (Fin.last m))))
        (h.coord_ne_zero hQ1 i),
      Pinf.ord_pow, ht, h.ord_inftyPlace hQ1 hcard i]
    simp
  -- Local helper: `list_agree_mul` and `list_agree_pow` for `polyPowTrunc`!
  have hagree_mul : ∀ {a b : K} (_ha : a ∈ Pinf.integers) (_hb : b ∈ Pinf.integers)
      {fa fb : List E},
      (∀ k < N, fa.getD k 0 = Pinf.laurentCoeff hdeg ht (k : ℤ) a) →
      (∀ k < N, fb.getD k 0 = Pinf.laurentCoeff hdeg ht (k : ℤ) b) →
      ∀ k < N, (polyMulTrunc N fa fb).getD k 0 = Pinf.laurentCoeff hdeg ht (k : ℤ) (a * b) := by
    intro a b ha hb fa fb hfa hfb k hk
    rw [getD_polyMulTrunc, ite_eq_left hk]
    have hab : a * b ∈ Pinf.integers := mul_mem ha hb
    have hcoeff_mul : Pinf.laurentCoeff hdeg ht (k : ℤ) (a * b) =
        ∑ i ∈ Finset.range (k + 1),
          Pinf.laurentCoeff hdeg ht (i : ℤ) a * Pinf.laurentCoeff hdeg ht ((k - i : ℕ) : ℤ) b := by
      have hcoe : ∀ (z : K) (hz : z ∈ Pinf.integers) (r : ℕ),
          Pinf.laurentCoeff hdeg ht (r : ℤ) z =
            PowerSeries.coeff r (Pinf.powerSeriesExpansion hdeg ht ⟨z, hz⟩) := fun z hz r => by
        rw [Place.laurentCoeff_apply]
        exact (congrArg (fun s => HahnSeries.coeff s (r : ℤ))
          (Pinf.laurentSeriesExpansion_coe hdeg ht ⟨z, hz⟩)).trans
            (HahnSeries.ofPowerSeries_apply_coeff _ r)
      rw [hcoe (a * b) hab k, show (⟨a * b, hab⟩ : Pinf.integers) = ⟨a, ha⟩ * ⟨b, hb⟩ from rfl,
        map_mul, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => PowerSeries.coeff i (Pinf.powerSeriesExpansion hdeg ht ⟨a, ha⟩) *
            PowerSeries.coeff j (Pinf.powerSeriesExpansion hdeg ht ⟨b, hb⟩)) k]
      refine Finset.sum_congr rfl fun i _ => by rw [hcoe a ha i, hcoe b hb (k - i)]
    rw [hcoeff_mul, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (listToPoly fa).coeff i * (listToPoly fb).coeff j) k]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_lt : i < N := by rw [Finset.mem_range] at hi; omega
    rw [coeff_listToPoly, coeff_listToPoly, hfa i hi_lt, hfb (k - i) (by omega)]
  have hagree_pow : ∀ {a : K} (_ha : a ∈ Pinf.integers) {fa : List E},
      (∀ k < N, fa.getD k 0 = Pinf.laurentCoeff hdeg ht (k : ℤ) a) →
      ∀ (r : ℕ) (k : ℕ), k < N →
        (polyPowTrunc N fa r).getD k 0 = Pinf.laurentCoeff hdeg ht (k : ℤ) (a ^ r) := by
    intro a ha fa hfa r
    induction r with
    | zero =>
      intro k hk
      rw [polyPowTrunc_zero, getD_psOne, ite_eq_left hk, pow_zero,
        show (1 : K) = algebraMap E K 1 from (map_one _).symm,
        Pinf.laurentCoeff_algebraMap hdeg ht (k : ℤ) 1]
      simp
    | succ r ihr =>
      intro k hk
      rw [polyPowTrunc_succ, pow_succ']
      exact hagree_mul ha (pow_mem ha r) hfa ihr k hk
  -- Exact denominator shift recurrence `dp_k, de_k` (`dp_0 = (Q-1)D`, `de_0 = QD`, etc.)!
  let s0 := coordSeries.getD 0 []
  let p0Ser := polyAdd N (polyPowTrunc N s0 (Q - 1)) (polyMonomial E N ((Q - 1) * D))
  let e0Ser := polyPowTrunc N s0 Q
  let initDen : (List E × ℕ) × (List E × ℕ) := ((p0Ser, (Q - 1) * D), (e0Ser, Q * D))
  let step : (ℕ × ((List E × ℕ) × (List E × ℕ))) × List (List E × ℕ) →
      (ℕ × ((List E × ℕ) × (List E × ℕ))) × List (List E × ℕ) := fun st =>
    let k := st.1.1
    let den := st.1.2
    let cur := st.2
    let pS := den.1.1; let sp := den.1.2
    let xNextS := coordSeries.getD (k + 1) []
    let sxNext := shifts.getD (k + 1) 0
    let uS := polyMulTrunc N pS xNextS
    let su := sp + sxNext
    let next := (List.range Q).flatMap fun q =>
      let uPow := polyPowTrunc N uS q
      cur.map fun pair => (polyMulTrunc N uPow pair.1, q * su + pair.2)
    ((k + 1, gsDenomSerStep N Q den), next)
  have hsum_const : ∀ (l : List ℕ) (c : ℕ), (l.map fun _ => c).sum = l.length * c := by
    intro l c
    induction l with
    | nil => simp
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul,
        add_comm]
  -- Inductive invariant for `(step^[n] ((0, initDen), [(psOne N, 0)]))`!
  have hinv : ∀ (n : ℕ) (hn : n ≤ m),
      let st := step^[n] ((0, initDen), [(psOne N, 0)])
      let den := st.1.2
      st.1.1 = n ∧
      den.1.2 ≤ D * Q ^ (2 * n + 1) ∧
      den.2.2 ≤ D * Q ^ (2 * n + 2) ∧
      t_unif ^ den.1.2 * aeval (x 0) (gsDenomP E Q n) ∈ Pinf.integers ∧
      t_unif ^ den.2.2 * aeval (x 0) (gsDenomE E Q n) ∈ Pinf.integers ∧
      (∀ k < N, den.1.1.getD k 0 =
        Pinf.laurentCoeff hdeg ht (k : ℤ) (t_unif ^ den.1.2 * aeval (x 0) (gsDenomP E Q n))) ∧
      (∀ k < N, den.2.1.getD k 0 =
        Pinf.laurentCoeff hdeg ht (k : ℤ) (t_unif ^ den.2.2 * aeval (x 0) (gsDenomE E Q n))) ∧
      st.2.length = Q ^ n ∧
      ∀ idx : Fin (Q ^ n),
        let pair := st.2.getD idx.val ([], 0)
        pair.2 ≤ ∑ j ∈ Finset.range n, (Q - 1) * (D * Q ^ (2 * j + 1) + D) ∧
        t_unif ^ pair.2 *
          (∏ j : Fin n, (aeval (x 0) (gsDenomP E Q j.val) * x ⟨j.val + 1, by omega⟩) ^
            ((idx.val / Q ^ j.val) % Q)) ∈ Pinf.integers ∧
        ∀ k < N, pair.1.getD k 0 =
          Pinf.laurentCoeff hdeg ht (k : ℤ) (t_unif ^ pair.2 *
            ∏ j : Fin n, (aeval (x 0) (gsDenomP E Q j.val) * x ⟨j.val + 1, by omega⟩) ^
              ((idx.val / Q ^ j.val) % Q)) := by
    intro n
    induction n with
    | zero =>
      intro _
      have hs0_int : t_unif ^ D * x 0 ∈ Pinf.integers := by simpa [D] using hx_shift_int 0
      have hp0_eq : t_unif ^ ((Q - 1) * D) * aeval (x 0) (gsDenomP E Q 0) =
          (t_unif ^ D * x 0) ^ (Q - 1) + t_unif ^ ((Q - 1) * D) := by
        rw [gsDenomP_zero, map_add, map_pow, Polynomial.aeval_X, map_one, mul_pow, ← pow_mul,
          mul_comm D (Q - 1), mul_add, mul_one]
      have he0_eq : t_unif ^ (Q * D) * aeval (x 0) (gsDenomE E Q 0) = (t_unif ^ D * x 0) ^ Q := by
        rw [gsDenomE_zero, map_pow, Polynomial.aeval_X, mul_pow, ← pow_mul, mul_comm D Q]
      have hp0_int : t_unif ^ ((Q - 1) * D) * aeval (x 0) (gsDenomP E Q 0) ∈ Pinf.integers := by
        rw [hp0_eq]; exact add_mem (pow_mem hs0_int _) (pow_mem ht_int _)
      have he0_int : t_unif ^ (Q * D) * aeval (x 0) (gsDenomE E Q 0) ∈ Pinf.integers := by
        rw [he0_eq]; exact pow_mem hs0_int _
      have hp0_agree : ∀ k < N, p0Ser.getD k 0 =
          Pinf.laurentCoeff hdeg ht (k : ℤ)
            (t_unif ^ ((Q - 1) * D) * aeval (x 0) (gsDenomP E Q 0)) := by
        intro k hk
        rw [hp0_eq, map_add]
        simp only [p0Ser, getD_polyAdd, hk, ↓reduceIte]
        congr 1
        · exact hagree_pow hs0_int (fun j hj => by simpa [s0, D] using hcs 0 j hj) (Q - 1) k hk
        · rw [Place.laurentCoeff_apply,
            show t_unif ^ ((Q - 1) * D) = t_unif ^ (((Q - 1) * D : ℕ) : ℤ) from
              (zpow_natCast _ _).symm,
            Place.laurentSeriesExpansion_zpow_uniformizer, HahnSeries.coeff_single]
          rw [getD_polyMonomial, ite_eq_left hk]
          simp only [Int.ofNat_inj]
      have he0_agree : ∀ k < N, e0Ser.getD k 0 =
          Pinf.laurentCoeff hdeg ht (k : ℤ) (t_unif ^ (Q * D) * aeval (x 0) (gsDenomE E Q 0)) := by
        intro k hk
        rw [he0_eq]
        exact hagree_pow hs0_int (fun j hj => by simpa [s0, D] using hcs 0 j hj) Q k hk
      rw [Function.iterate_zero, id_eq]
      dsimp only [initDen]
      refine ⟨rfl,
        by rw [mul_comm (Q - 1) D]; exact Nat.mul_le_mul_left D (by simp),
        by rw [mul_comm Q D]; exact Nat.mul_le_mul_left D (by simp; nlinarith),
        hp0_int, he0_int, hp0_agree, he0_agree, rfl, fun idx => ?_⟩
      have hidx0 : idx.val = 0 := by have := idx.isLt; simp at this; omega
      simp only [hidx0, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
        Finset.range_zero, Finset.sum_empty, le_refl, pow_zero, Finset.univ_eq_empty,
        Finset.prod_empty, mul_one, true_and]
      refine ⟨one_mem _, fun k hk => ?_⟩
      rw [← List.getD_eq_getElem?_getD, getD_psOne, ite_eq_left hk,
        show (1 : K) = algebraMap E K 1 from (map_one _).symm,
        Pinf.laurentCoeff_algebraMap hdeg ht (k : ℤ) 1]
      simp
    | succ n ih =>
      intro hn
      obtain ⟨hstep_n, hsp_le, hse_le, hp_int, he_int, hp_ag, he_ag, hlen_prev, hprev⟩ :=
        ih (by omega)
      set stPrev := step^[n] ((0, initDen), [(psOne N, 0)])
      set den := stPrev.1.2
      set cur := stPrev.2
      have hstep_eq : step^[n + 1] ((0, initDen), [(psOne N, 0)]) =
          ((n + 1, gsDenomSerStep N Q den),
            (List.range Q).flatMap fun q =>
              let uS := polyMulTrunc N den.1.1 (coordSeries.getD (n + 1) [])
              let su := den.1.2 + shifts.getD (n + 1) 0
              let uPow := polyPowTrunc N uS q
              cur.map fun pair => (polyMulTrunc N uPow pair.1, q * su + pair.2)) := by
        rw [Function.iterate_succ_apply']
        change step stPrev = _
        simp only [step, hstep_n]
        rfl
      rw [hstep_eq]
      -- Check denominator shift bounds and exact series at `n + 1`.
      have hsp1 : 2 * den.1.2 + den.2.2 ≤ D * Q ^ (2 * (n + 1) + 1) := by
        have hpow : Q ^ (2 * n + 2) = Q * Q ^ (2 * n + 1) := by rw [pow_succ']
        have hpow2 : Q ^ (2 * (n + 1) + 1) = Q * Q * Q ^ (2 * n + 1) := by
          rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add]; ring
        have hQ2 : Q + 2 ≤ Q * Q := by nlinarith
        calc 2 * den.1.2 + den.2.2
            ≤ 2 * (D * Q ^ (2 * n + 1)) + D * Q ^ (2 * n + 2) := by omega
          _ = D * ((Q + 2) * Q ^ (2 * n + 1)) := by rw [hpow]; ring
          _ ≤ D * (Q * Q * Q ^ (2 * n + 1)) := Nat.mul_le_mul_left D (Nat.mul_le_mul_right _ hQ2)
          _ = D * Q ^ (2 * (n + 1) + 1) := by rw [hpow2]
      have hse1 : Q * ((Q - 1) * den.1.2 + den.2.2) ≤ D * Q ^ (2 * (n + 1) + 2) := by
        have hpow : Q ^ (2 * n + 2) = Q * Q ^ (2 * n + 1) := by rw [pow_succ']
        have hpow2 : Q ^ (2 * (n + 1) + 2) = Q * Q * Q ^ (2 * n + 2) := by
          rw [show 2 * (n + 1) + 2 = (2 * n + 2) + 2 by omega, pow_add]; ring
        have h2Q : 2 * Q - 1 ≤ Q * Q := by
          have : 2 * Q ≤ Q * Q := by nlinarith
          omega
        have hinner : (Q - 1) * (D * Q ^ (2 * n + 1)) + D * Q ^ (2 * n + 2) ≤
            D * ((2 * Q - 1) * Q ^ (2 * n + 1)) := by
          rw [hpow]
          have h1Q : 1 ≤ Q := by omega
          have h12Q : 1 ≤ 2 * Q := by omega
          zify [h1Q, h12Q]; ring_nf; exact le_rfl
        calc Q * ((Q - 1) * den.1.2 + den.2.2)
            ≤ Q * ((Q - 1) * (D * Q ^ (2 * n + 1)) + D * Q ^ (2 * n + 2)) :=
              Nat.mul_le_mul_left Q (Nat.add_le_add (Nat.mul_le_mul_left _ hsp_le) hse_le)
          _ ≤ Q * (D * ((2 * Q - 1) * Q ^ (2 * n + 1))) := Nat.mul_le_mul_left Q hinner
          _ = D * ((2 * Q - 1) * Q ^ (2 * n + 2)) := by rw [hpow]; ring
          _ ≤ D * (Q * Q * Q ^ (2 * n + 2)) := Nat.mul_le_mul_left D (Nat.mul_le_mul_right _ h2Q)
          _ = D * Q ^ (2 * (n + 1) + 2) := by rw [hpow2]
      have hp1_eq : t_unif ^ (2 * den.1.2 + den.2.2) * aeval (x 0) (gsDenomP E Q (n + 1)) =
          (t_unif ^ den.1.2 * aeval (x 0) (gsDenomP E Q n)) *
            (t_unif ^ den.1.2 * aeval (x 0) (gsDenomP E Q n)) *
            (t_unif ^ den.2.2 * aeval (x 0) (gsDenomE E Q n)) := by
        rw [gsDenomP_succ, map_mul, map_pow, pow_add, two_mul, pow_add, sq]; ring
      have he1_eq : t_unif ^ (Q * ((Q - 1) * den.1.2 + den.2.2)) *
            aeval (x 0) (gsDenomE E Q (n + 1)) =
          ((t_unif ^ den.1.2 * aeval (x 0) (gsDenomP E Q n)) ^ (Q - 1) *
            (t_unif ^ den.2.2 * aeval (x 0) (gsDenomE E Q n))) ^ Q := by
        rw [gsDenomE_succ, map_pow, map_mul, map_pow, mul_pow, ← pow_mul]
        conv_rhs =>
          rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
        have hexp : t_unif ^ (den.1.2 * ((Q - 1) * Q)) *
              aeval (x 0) (gsDenomP E Q n) ^ ((Q - 1) * Q) *
              (t_unif ^ (den.2.2 * Q) * aeval (x 0) (gsDenomE E Q n) ^ Q) =
            (t_unif ^ (den.1.2 * ((Q - 1) * Q)) * t_unif ^ (den.2.2 * Q)) *
              (aeval (x 0) (gsDenomP E Q n) ^ ((Q - 1) * Q) *
                aeval (x 0) (gsDenomE E Q n) ^ Q) := by ring
        rw [hexp, ← pow_add, show den.1.2 * ((Q - 1) * Q) + den.2.2 * Q =
          Q * ((Q - 1) * den.1.2 + den.2.2) by ring]
      have hp1_int : t_unif ^ (2 * den.1.2 + den.2.2) *
          aeval (x 0) (gsDenomP E Q (n + 1)) ∈ Pinf.integers := by
        rw [hp1_eq]; exact mul_mem (mul_mem hp_int hp_int) he_int
      have he1_int : t_unif ^ (Q * ((Q - 1) * den.1.2 + den.2.2)) *
          aeval (x 0) (gsDenomE E Q (n + 1)) ∈ Pinf.integers := by
        rw [he1_eq]; exact pow_mem (mul_mem (pow_mem hp_int _) he_int) _
      have hp1_ag : ∀ k < N, (gsDenomSerStep N Q den).1.1.getD k 0 =
          Pinf.laurentCoeff hdeg ht (k : ℤ)
            (t_unif ^ (2 * den.1.2 + den.2.2) * aeval (x 0) (gsDenomP E Q (n + 1))) := by
        intro k hk
        rw [hp1_eq]
        exact hagree_mul (mul_mem hp_int hp_int) he_int (hagree_mul hp_int hp_int hp_ag hp_ag)
          he_ag k hk
      have he1_ag : ∀ k < N, (gsDenomSerStep N Q den).2.1.getD k 0 =
          Pinf.laurentCoeff hdeg ht (k : ℤ)
            (t_unif ^ (Q * ((Q - 1) * den.1.2 + den.2.2)) *
              aeval (x 0) (gsDenomE E Q (n + 1))) := by
        intro k hk
        rw [he1_eq]
        exact hagree_pow (mul_mem (pow_mem hp_int _) he_int)
          (hagree_mul (pow_mem hp_int _) he_int (hagree_pow hp_int hp_ag (Q - 1)) he_ag) Q k hk
      -- Now check `next` list length and each entry!
      have hlen_next : ((List.range Q).flatMap fun q =>
          let uS := polyMulTrunc N den.1.1 (coordSeries.getD (n + 1) [])
          let su := den.1.2 + shifts.getD (n + 1) 0
          let uPow := polyPowTrunc N uS q
          cur.map fun pair => (polyMulTrunc N uPow pair.1, q * su + pair.2)).length =
          Q ^ (n + 1) := by
        rw [List.length_flatMap]
        simp only [List.length_map, hlen_prev]
        rw [hsum_const, List.length_range, pow_succ']
      refine ⟨rfl, hsp1, hse1, hp1_int, he1_int, hp1_ag, he1_ag, hlen_next, fun idx => ?_⟩
      have hQn_pos : 0 < Q ^ n := pow_pos (by omega) n
      set q := idx.val / Q ^ n
      set r := idx.val % Q ^ n
      have hq : q < Q := Nat.div_lt_of_lt_mul (by rw [mul_comm]; simpa [pow_succ'] using idx.isLt)
      have hr : r < Q ^ n := Nat.mod_lt _ hQn_pos
      have hflat_get : ∀ (L_outer : List (List (List E × ℕ))),
          (∀ blk ∈ L_outer, blk.length = Q ^ n) →
          ∀ (a b : ℕ), a < L_outer.length → b < Q ^ n →
            L_outer.flatten.getD (a * Q ^ n + b) ([], 0) =
              (L_outer.getD a []).getD b ([], 0) := by
        intro L_outer
        induction L_outer with
        | nil => intro _ a _ ha; simp at ha
        | cons blk blks ihb =>
          intro hblks a b ha hb
          have hblk := hblks blk List.mem_cons_self
          cases a with
          | zero =>
            simp only [Nat.zero_mul, Nat.zero_add, List.flatten_cons, List.getD_eq_getElem?_getD,
              List.getElem?_cons_zero, Option.getD_some,
              List.getElem?_append_left (by omega : b < blk.length)]
          | succ a =>
            have hshift : (a + 1) * Q ^ n + b = blk.length + (a * Q ^ n + b) := by
              rw [hblk]; ring
            rw [List.flatten_cons, hshift]
            simp only [List.getD_eq_getElem?_getD,
              List.getElem?_append_right (Nat.le_add_right _ _),
              Nat.add_sub_cancel_left, List.getElem?_cons_succ]
            exact ihb (fun z hz => hblks z (List.mem_cons_of_mem _ hz)) a b (by simpa using ha) hb
      let uS := polyMulTrunc N den.1.1 (coordSeries.getD (n + 1) [])
      let su := den.1.2 + shifts.getD (n + 1) 0
      let blocks : List (List (List E × ℕ)) := (List.range Q).map fun q' =>
        cur.map fun pair => (polyMulTrunc N (polyPowTrunc N uS q') pair.1, q' * su + pair.2)
      have hidx_eq : idx.val = q * Q ^ n + r := by rw [mul_comm, Nat.div_add_mod]
      have hpair_eq : ((List.range Q).flatMap fun q' =>
          cur.map fun pair => (polyMulTrunc N (polyPowTrunc N uS q') pair.1, q' * su + pair.2)).getD
            idx.val ([], 0) =
          (polyMulTrunc N (polyPowTrunc N uS q) (cur.getD r ([], 0)).1,
            q * su + (cur.getD r ([], 0)).2) := by
        change blocks.flatten.getD idx.val ([], 0) = _
        rw [hidx_eq, hflat_get blocks (fun blk hblk => by
          simp only [blocks, List.mem_map] at hblk
          obtain ⟨_, _, rfl⟩ := hblk; simp [hlen_prev]) q r (by simp [blocks, hq]) hr]
        simp only [blocks, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hq,
          Option.map_some, Option.getD_some,
          List.getElem?_eq_getElem (by omega : r < cur.length)]
      dsimp only
      rw [hpair_eq]
      obtain ⟨hr_le, hr_int, hr_ag⟩ := hprev ⟨r, hr⟩
      have hsh_n1 : shifts.getD (n + 1) 0 = Q ^ (m - (n + 1)) := hshifts ⟨n + 1, by omega⟩
      have hsu_le : su ≤ D * Q ^ (2 * n + 1) + D := by
        have h1 : Q ^ (m - (n + 1)) ≤ D := Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
        dsimp only [su]; rw [hsh_n1]; omega
      have hq_le : q ≤ Q - 1 := by omega
      have hsh_bound : q * su + (cur.getD r ([], 0)).2 ≤
          ∑ j ∈ Finset.range (n + 1), (Q - 1) * (D * Q ^ (2 * j + 1) + D) := by
        rw [Finset.sum_range_succ, add_comm]
        exact Nat.add_le_add hr_le (Nat.mul_le_mul hq_le hsu_le)
      have hu_elem : t_unif ^ su * (aeval (x 0) (gsDenomP E Q n) * x ⟨n + 1, by omega⟩) =
          (t_unif ^ den.1.2 * aeval (x 0) (gsDenomP E Q n)) *
            (t_unif ^ (Q ^ (m - (n + 1))) * x ⟨n + 1, by omega⟩) := by
        dsimp only [su]; rw [hsh_n1, pow_add]; ring
      have hu_int : t_unif ^ su * (aeval (x 0) (gsDenomP E Q n) * x ⟨n + 1, by omega⟩) ∈
          Pinf.integers := by
        rw [hu_elem]; exact mul_mem hp_int (hx_shift_int ⟨n + 1, by omega⟩)
      have hu_ag : ∀ k < N, uS.getD k 0 = Pinf.laurentCoeff hdeg ht (k : ℤ)
          (t_unif ^ su * (aeval (x 0) (gsDenomP E Q n) * x ⟨n + 1, by omega⟩)) := by
        intro k hk
        rw [hu_elem]
        exact hagree_mul hp_int (hx_shift_int ⟨n + 1, by omega⟩) hp_ag (hcs ⟨n + 1, by omega⟩) k hk
      have hprod_split :
          t_unif ^ (q * su + (cur.getD r ([], 0)).2) *
            (∏ j : Fin (n + 1), (aeval (x 0) (gsDenomP E Q j.val) * x ⟨j.val + 1, by omega⟩) ^
              ((idx.val / Q ^ j.val) % Q)) =
          (t_unif ^ su * (aeval (x 0) (gsDenomP E Q n) * x ⟨n + 1, by omega⟩)) ^ q *
            (t_unif ^ (cur.getD r ([], 0)).2 *
              ∏ j : Fin n, (aeval (x 0) (gsDenomP E Q j.val) * x ⟨j.val + 1, by omega⟩) ^
                ((r / Q ^ j.val) % Q)) := by
        rw [Fin.prod_univ_castSucc, pow_add]
        have hlast_dig : (idx.val / Q ^ n) % Q = q := Nat.mod_eq_of_lt hq
        simp only [Fin.val_last, hlast_dig]
        have hpref : ∏ j : Fin n, (aeval (x 0) (gsDenomP E Q j.val) * x ⟨j.val + 1, by omega⟩) ^
            ((idx.val / Q ^ j.val) % Q) =
            ∏ j : Fin n, (aeval (x 0) (gsDenomP E Q j.val) * x ⟨j.val + 1, by omega⟩) ^
              ((r / Q ^ j.val) % Q) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          congr 1
          have hD_eq : Q ^ n = Q ^ j.val * Q ^ (n - j.val) := by
            rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt j.isLt)]
          have hQj_pos : 0 < Q ^ j.val := pow_pos (by omega) j.val
          obtain ⟨c, hc⟩ := dvd_pow_self Q (show n - j.val ≠ 0 by omega)
          conv_lhs => rw [hidx_eq, mul_comm q (Q ^ n), hD_eq, mul_assoc, Nat.mul_add_div hQj_pos,
            hc, mul_assoc, Nat.mul_add_mod]
        simp only [Fin.val_castSucc]
        rw [hpref]
        conv_rhs => rw [mul_pow, ← pow_mul, mul_comm su q]
        ring
      refine ⟨hsh_bound, by rw [hprod_split]; exact mul_mem (pow_mem hu_int q) hr_int,
        fun k hk => ?_⟩
      rw [hprod_split]
      exact hagree_mul (pow_mem hu_int q) hr_int (hagree_pow hu_int hu_ag q) hr_ag k hk
  obtain ⟨_, _, _, _, _, _, _, hlen_raw, hraw⟩ := hinv m le_rfl
  set raw := (step^[m] ((0, initDen), [(psOne N, 0)])).2
  refine ⟨by
      change (raw.map fun pair => psShiftRight N (L_pole - pair.2) pair.1).length = Q ^ m
      rw [List.length_map, hlen_raw],
    fun row hrow => length_mem_gsBuildInitSer hrow,
    fun idx k hk => ?_⟩
  have hget_ser : ((gsBuildInitSer N Q m D L_pole coordSeries shifts).getD idx.val []).getD k 0 =
      (psShiftRight N (L_pole - (raw.getD idx.val ([], 0)).2)
        (raw.getD idx.val ([], 0)).1).getD k 0 := by
    have hlt : idx.val < raw.length := by rw [hlen_raw]; exact idx.isLt
    change ((raw.map fun pair => psShiftRight N (L_pole - pair.2) pair.1).getD idx.val []).getD
      k 0 = _
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
  rw [hget_ser, getD_psShiftRight, ite_eq_left hk]
  obtain ⟨hsh_le, hint_raw, hag_raw⟩ := hraw idx
  -- Show `(raw.getD idx.val ([], 0)).2 ≤ 2 * D ^ 3 ≤ L_pole`!
  have hsh_le_2D3 : (raw.getD idx.val ([], 0)).2 ≤ L_pole := by
    have hgeom : ∀ n : ℕ, ∑ j ∈ Finset.range n, (Q - 1) * Q ^ (2 * j + 1) ≤ Q ^ (2 * n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Finset.sum_range_succ, show 2 * (n + 1) = (2 * n) + 2 by omega, pow_add, pow_add,
          pow_one]
        have h1 : 1 + (Q - 1) * Q ≤ Q ^ 2 := by
          have h1Q : 1 ≤ Q := by omega
          zify [h1Q]; nlinarith
        calc ∑ j ∈ Finset.range n, (Q - 1) * Q ^ (2 * j + 1) + (Q - 1) * (Q ^ (2 * n) * Q)
            ≤ Q ^ (2 * n) + (Q - 1) * (Q ^ (2 * n) * Q) := Nat.add_le_add_right ihn _
          _ = Q ^ (2 * n) * (1 + (Q - 1) * Q) := by ring
          _ ≤ Q ^ (2 * n) * Q ^ 2 := Nat.mul_le_mul_left _ h1
    have hm_le : ∀ k : ℕ, k * (Q - 1) ≤ Q ^ (2 * k) := by
      intro k
      induction k with
      | zero => simp
      | succ n ihn =>
        rw [show 2 * (n + 1) = (2 * n) + 2 by omega, pow_add]
        have h1 : 1 ≤ Q ^ (2 * n) := Nat.one_le_pow _ _ (by omega)
        have hQ2 : Q - 1 + 1 ≤ Q ^ 2 := by
          have : Q ≤ Q ^ 2 := by nlinarith
          omega
        calc (n + 1) * (Q - 1) = n * (Q - 1) + (Q - 1) := by ring
          _ ≤ Q ^ (2 * n) + (Q - 1) := Nat.add_le_add_right ihn _
          _ ≤ Q ^ (2 * n) * Q ^ 2 := by nlinarith
    have hsum_le : ∑ j ∈ Finset.range m, (Q - 1) * (D * Q ^ (2 * j + 1) + D) ≤ 2 * D ^ 3 := by
      calc ∑ j ∈ Finset.range m, (Q - 1) * (D * Q ^ (2 * j + 1) + D)
          = D * (∑ j ∈ Finset.range m, (Q - 1) * Q ^ (2 * j + 1)) + D * (m * (Q - 1)) := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun j _ => by ring
            · simp [Finset.sum_const, smul_eq_mul]; ring
        _ ≤ D * Q ^ (2 * m) + D * Q ^ (2 * m) :=
            Nat.add_le_add (Nat.mul_le_mul_left D (hgeom m)) (Nat.mul_le_mul_left D (hm_le m))
        _ = 2 * D ^ 3 := by
            have : Q ^ (2 * m) = D ^ 2 := by dsimp [D]; rw [mul_comm, pow_mul]
            rw [this]; ring
    exact hsh_le.trans (hsum_le.trans hL_pole)
  set sh := (raw.getD idx.val ([], 0)).2
  set Δ := L_pole - sh
  have hshift_eq : t_unif ^ L_pole * gsInitBasis h idx =
      t_unif ^ Δ * (t_unif ^ sh * gsInitBasis h idx) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hsh_le_2D3]
  rw [hshift_eq, Place.laurentCoeff_apply, map_mul,
    show t_unif ^ Δ = t_unif ^ (Δ : ℤ) from (zpow_natCast _ _).symm,
    Place.laurentSeriesExpansion_zpow_uniformizer, HahnSeries.coeff_single_mul, one_mul]
  by_cases hΔ : Δ ≤ k
  · rw [ite_eq_left hΔ, hag_raw (k - Δ) (by omega), Place.laurentCoeff_apply]
    congr 1
    exact Int.ofNat_sub hΔ
  · rw [ite_eq_right hΔ]
    have hlt_ord : (k : ℤ) - (Δ : ℤ) < Pinf.ord (t_unif ^ sh * gsInitBasis h idx) := by
      have hnn : 0 ≤ Pinf.ord (t_unif ^ sh * gsInitBasis h idx) :=
        Pinf.mem_integers_iff_ord_nonneg.mp hint_raw
      omega
    rw [← Place.laurentCoeff_apply]
    exact (Pinf.laurentCoeff_eq_zero_of_lt_ord hdeg ht hlt_ord).symm


end InitialOrderSpec

end PaperLib.Computability
