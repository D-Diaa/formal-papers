/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.ModularCyclic.CalderbankSloane

/-!
# Cardinalities, $p$-Torsion, and Witnesses for Calderbank--Sloane Ideals

This module establishes the exact cardinality formula and $p$-torsion ideal generator for arbitrary
Calderbank--Sloane divisor-chain ideals in `(ZMod (p ^ k))[X] ⧸ Ideal.span {X ^ n - 1}`,
specializes these structural results to the quadratic case `k = 2` when `Nat.Coprime n p`, and
records both a concrete cardinality witness over `ZMod 9` at length `4` and a coprimality
sharpness witness over `ZMod 4` at length `2`. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `ModularCyclic.natCard_calderbankSloane_ideal`: exact cardinality
  `p ^ ∑ j, (n - (f j).natDegree)` of a Calderbank--Sloane ideal.
* `ModularCyclic.pTorsion_calderbankSloane_ideal`: generation of the $p$-torsion ideal of a
  Calderbank--Sloane ideal by `p ^ (k - 1) * f ⟨k - 1, _⟩`.
* `ModularCyclic.calderbankSloane_sq_span_eq_pair`,
  `ModularCyclic.calderbankSloane_sq_span_eq_mul_right`,
  `ModularCyclic.calderbankSloane_sq_pTorsion_eq`,
  `ModularCyclic.natCard_calderbankSloane_sq_ideal`: `k = 2` specializations for `X ^ n - 1 = f *
  h * g` under `Nat.Coprime n p`.
* `ModularCyclic.calderbankSloane_witness_zmod9_len4`,
  `ModularCyclic.not_unique_monic_divisor_lift_zmod4_len2`: concrete positive witness and
  coprimality sharpness counterexample.

## References

* A. R. Calderbank and N. J. A. Sloane, *Modular and p-adic cyclic codes*, Des. Codes Cryptogr.
  **6** (1995), 21–35, doi:10.1007/bf01390768.
* G. H. Norton and A. Sălăgean, *On the Structure of Linear and Cyclic Codes over a Finite Chain
  Ring*, Appl. Algebra Engrg. Comm. Comput. **10** (2000), 489–506, doi:10.1007/pl00012382.
* A. R. Hammons, P. V. Kumar, A. R. Calderbank, N. J. A. Sloane, and P. Solé, *The Z4-linearity
  of Kerdock, Preparata, Goethals, and related codes*, IEEE Trans. Inform. Theory **40** (1994),
  301–319, doi:10.1109/18.312154.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University Press,
  Cambridge, 2003, ISBN 978-0-521-78280-7.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  Amsterdam, 1977, ISBN 0-444-85193-3.

## Tags

cyclic codes, prime-power rings, Calderbank--Sloane ideal, torsion ideal, cardinality
-/

public section

open Finset Polynomial

namespace ModularCyclic

section CardinalityAndTorsion

private lemma monic_X_pow_sub_one_ring {R : Type*} [Ring R] (n : ℕ) [NeZero n] :
    (X ^ n - 1 : R[X]).Monic := by
  simpa only [C_1] using monic_X_pow_sub_C (1 : R) (NeZero.ne n)

private lemma nontrivial_zmodPrimePow (p k : ℕ) [Fact p.Prime] [NeZero k] :
    Nontrivial (ZMod (p ^ k)) := by
  rw [ZMod.nontrivial_iff]
  exact ne_of_gt (one_lt_pow₀ (Nat.Prime.one_lt Fact.out) (NeZero.ne k))

private lemma zmodPrimePow_p_pow_self (p k : ℕ) :
    ((p : (ZMod (p ^ k))[X]) ^ k) = 0 := by
  rw [← C_eq_natCast, ← map_pow, ← Nat.cast_pow, ZMod.natCast_self, map_zero]

private lemma zmodModPHom_cast_val (p k : ℕ) [Fact p.Prime] [NeZero k] (a : ZMod p) :
    zmodModPHom p k (a.val : ZMod (p ^ k)) = a := by
  have : NeZero p := ⟨(Nat.Prime.pos Fact.out).ne'⟩
  change ZMod.cast (a.val : ZMod (p ^ k)) = a
  rw [ZMod.cast_natCast (dvd_pow_self p (NeZero.ne k)), ZMod.natCast_zmod_val]

private lemma coeff_sum_C_mul_X_pow {R : Type*} [CommRing R] {d : ℕ} (v : Fin d → R) (t : ℕ) :
    (∑ i : Fin d, C (v i) * X ^ i.val).coeff t =
      if h : t < d then v ⟨t, h⟩ else 0 := by
  change (Polynomial.lcoeff R t) (∑ i : Fin d, C (v i) * X ^ i.val) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, coeff_C_mul_X_pow]
  split_ifs with ht
  · rw [Finset.sum_eq_single ⟨t, ht⟩]
    · simp
    · intro x _ hxt
      rw [ite_eq_right]
      intro h
      exact absurd (Fin.ext h.symm) hxt
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  · refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [ite_eq_right]
    intro h
    exact absurd (h ▸ x.isLt) ht

private lemma poly0OfVec_eq_zero {p d : ℕ} [Fact p.Prime] {v : Fin d → ZMod p}
    (h0 : (∑ i : Fin d, C (v i) * X ^ i.val) = 0) : v = 0 := by
  ext i
  have hi := congrArg (fun p₀ : (ZMod p)[X] ↦ p₀.coeff i.val) h0
  rw [coeff_zero, coeff_sum_C_mul_X_pow] at hi
  split_ifs at hi with hlt
  · exact hi
  · exact absurd i.isLt hlt

private lemma natDegree_poly0OfVec_lt {p d : ℕ} [Fact p.Prime] {v : Fin d → ZMod p}
    (hv : v ≠ 0) : (∑ i : Fin d, C (v i) * X ^ i.val).natDegree < d := by
  have hdeg : (∑ i : Fin d, C (v i) * X ^ i.val).degree < (d : WithBot ℕ) := by
    refine (degree_sum_le Finset.univ (fun i : Fin d ↦ C (v i) * X ^ i.val)).trans_lt ?_
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun i _ ↦
      (degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.mpr i.isLt)
  have hne : (∑ i : Fin d, C (v i) * X ^ i.val) ≠ 0 := fun h0 ↦ hv (poly0OfVec_eq_zero h0)
  exact (Polynomial.natDegree_lt_iff_degree_lt hne).mpr hdeg

private lemma zmodPolyModP_liftPoly0 (p k d : ℕ) [Fact p.Prime] [NeZero k] (v : Fin d → ZMod p) :
    zmodPolyModP p k (∑ i : Fin d, C ((v i).val : ZMod (p ^ k)) * X ^ i.val) =
      ∑ i : Fin d, C (v i) * X ^ i.val := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, zmodPolyModP_C, zmodModPHom_cast_val, map_pow, zmodPolyModP_X]

private lemma natCard_quot_step {p k n : ℕ} [Fact p.Prime] [NeZero k] [NeZero n]
    {f : Fin k → (ZMod (p ^ k))[X]} (hf : IsCalderbankSloaneChain p k n f)
    {m : ℕ} (hm : m < k) :
    let I_Xn : Ideal (ZMod (p ^ k))[X] := Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ k))[X])
    let π := Ideal.Quotient.mk I_Xn
    let J : Ideal ((ZMod (p ^ k))[X] ⧸ I_Xn) :=
      Ideal.span (Set.range fun j : Fin k ↦ π ((p : (ZMod (p ^ k))[X]) ^ j.val * f j))
    let F : ℕ → AddSubgroup ((ZMod (p ^ k))[X] ⧸ I_Xn) := fun s ↦
      (J ⊓ Ideal.span ({π ((p : (ZMod (p ^ k))[X]) ^ s)} : Set _)).toAddSubgroup
    Nat.card (↥(F m) ⧸ ((F (m + 1)).comap (F m).subtype)) =
      p ^ (n - (f ⟨m, hm⟩).natDegree) := by
  classical
  -- Step 1: Set up `d = n - deg(f m)` and the polynomial lift map `(Fin d → ZMod p) → ↥(F m)`.
  intro I_Xn π J F
  let Rq := (ZMod (p ^ k))[X] ⧸ I_Xn
  let m_fin : Fin k := ⟨m, hm⟩
  let fm₀ : (ZMod p)[X] := zmodPolyModP p k (f m_fin)
  have hfm_mon : (f m_fin).Monic := (hf.1 m_fin).1
  have hfm_dvd : f m_fin ∣ X ^ n - 1 := (hf.1 m_fin).2
  have hfm₀_mon : fm₀.Monic := monic_zmodPolyModP hfm_mon
  have hXn0_mon : (X ^ n - 1 : (ZMod p)[X]).Monic := monic_X_pow_sub_one_ring n
  have hfm₀_dvd : fm₀ ∣ X ^ n - 1 := by
    rw [← zmodPolyModP_X_pow_sub_one p k n]
    exact map_dvd (zmodPolyModP p k) hfm_dvd
  have hfm_deg_le : (f m_fin).natDegree ≤ n := by
    rw [← natDegree_zmodPolyModP_of_monic hfm_mon]
    exact (Polynomial.natDegree_le_of_dvd hfm₀_dvd hXn0_mon.ne_zero).trans_eq
      (by rw [← C_1, natDegree_X_pow_sub_C])
  set d : ℕ := n - (f m_fin).natDegree
  let liftPoly : (Fin d → ZMod p) → (ZMod (p ^ k))[X] :=
    fun v ↦ ∑ i : Fin d, C ((v i).val : ZMod (p ^ k)) * X ^ i.val
  let toPoly0 : (Fin d → ZMod p) → (ZMod p)[X] := fun v ↦ ∑ i : Fin d, C (v i) * X ^ i.val
  let toFm : (Fin d → ZMod p) → ↥(F m) := fun v ↦
    ⟨π ((p : (ZMod (p ^ k))[X]) ^ m * f m_fin * liftPoly v), by
      refine ⟨?_, ?_⟩
      · change π ((p : (ZMod (p ^ k))[X]) ^ m * f m_fin * liftPoly v) ∈ J
        rw [mul_comm ((p : (ZMod (p ^ k))[X]) ^ m * f m_fin), map_mul]
        exact J.mul_mem_left _ (Ideal.subset_span ⟨m_fin, rfl⟩)
      · change π ((p : (ZMod (p ^ k))[X]) ^ m * f m_fin * liftPoly v) ∈
          Ideal.span ({π ((p : (ZMod (p ^ k))[X]) ^ m)} : Set Rq)
        rw [mul_assoc, map_mul]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)⟩
  -- Step 2: Show the quotient map `(Fin d → ZMod p) → ↥(F m) ⧸ F (m + 1)` is an `AddMonoidHom`.
  let Q := ↥(F m) ⧸ ((F (m + 1)).comap (F m).subtype)
  let qMap : (Fin d → ZMod p) → Q := fun v ↦ QuotientAddGroup.mk (toFm v)
  have hqMap_add : ∀ u v : Fin d → ZMod p, qMap (u + v) = qMap u + qMap v := by
    intro u v
    dsimp [qMap]
    change (QuotientAddGroup.mk (toFm (u + v)) : Q) =
      QuotientAddGroup.mk (toFm u) + QuotientAddGroup.mk (toFm v)
    rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq, AddSubgroup.mem_comap,
      AddSubgroup.coe_subtype]
    let diff_lift : (ZMod (p ^ k))[X] :=
      liftPoly (u + v) - (liftPoly u + liftPoly v)
    have hdiff_mod : zmodPolyModP p k diff_lift = 0 := by
      dsimp [diff_lift]
      rw [map_sub, map_add, zmodPolyModP_liftPoly0, zmodPolyModP_liftPoly0,
        zmodPolyModP_liftPoly0]
      ext t
      simp only [coeff_sub, coeff_add, coeff_sum_C_mul_X_pow, coeff_zero]
      split_ifs <;> simp
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp
      ((zmodPrimePow_p_pow_mem_succ_iff (j := 0) (NeZero.pos k)).mpr hdiff_mod)
    rw [pow_zero, one_mul, pow_one] at hz
    have hval_diff : (toFm (u + v) : Rq) - ((toFm u : Rq) + (toFm v : Rq)) =
        π ((p : (ZMod (p ^ k))[X]) ^ (m + 1) * (f m_fin * z)) := by
      dsimp [toFm]
      rw [← map_add, ← map_sub]
      congr 1
      calc (p : (ZMod (p ^ k))[X]) ^ m * f m_fin * liftPoly (u + v) -
            ((p : (ZMod (p ^ k))[X]) ^ m * f m_fin * liftPoly u +
              (p : (ZMod (p ^ k))[X]) ^ m * f m_fin * liftPoly v)
          = (p : (ZMod (p ^ k))[X]) ^ m * f m_fin * diff_lift := by
              dsimp [diff_lift]; ring
        _ = (p : (ZMod (p ^ k))[X]) ^ (m + 1) * (f m_fin * z) := by
              rw [hz]; ring
    have hin_Fm1 : π ((p : (ZMod (p ^ k))[X]) ^ (m + 1) * (f m_fin * z)) ∈ F (m + 1) := by
      refine ⟨?_, ?_⟩
      · change π ((p : (ZMod (p ^ k))[X]) ^ (m + 1) * (f m_fin * z)) ∈ J
        have heq : (p : (ZMod (p ^ k))[X]) ^ (m + 1) * (f m_fin * z) =
            ((p : (ZMod (p ^ k))[X]) * z) * ((p : (ZMod (p ^ k))[X]) ^ m * f m_fin) := by
          rw [pow_succ]; ring
        rw [heq, map_mul]
        exact J.mul_mem_left _ (Ideal.subset_span ⟨m_fin, rfl⟩)
      · change π ((p : (ZMod (p ^ k))[X]) ^ (m + 1) * (f m_fin * z)) ∈
          Ideal.span ({π ((p : (ZMod (p ^ k))[X]) ^ (m + 1))} : Set Rq)
        rw [map_mul]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    have hcoe_eq : (-(toFm (u + v)) + (toFm u + toFm v) : ↥(F m)).1 =
        -((toFm (u + v) : Rq) - ((toFm u : Rq) + (toFm v : Rq))) := by
      simp [AddSubgroup.coe_add]; ring
    rw [hcoe_eq, hval_diff]
    exact (F (m + 1)).neg_mem hin_Fm1
  -- Step 3: Prove bijectivity of `qHom` (injectivity via degree bound, surjectivity via `%ₘ`).
  let qHom : (Fin d → ZMod p) →+ Q := AddMonoidHom.mk' qMap hqMap_add
  have hbij : Function.Bijective qHom := by
    refine ⟨(injective_iff_map_eq_zero qHom).mpr fun v hv ↦ ?_, fun y ↦ ?_⟩
    · have hv' : (QuotientAddGroup.mk (toFm v) : Q) = 0 := hv
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_comap, AddSubgroup.coe_subtype] at hv'
      have hv_in_P : π ((p : (ZMod (p ^ k))[X]) ^ m * (f m_fin * liftPoly v)) ∈
          Ideal.span ({π ((p : (ZMod (p ^ k))[X]) ^ (m + 1))} : Set Rq) := by
        simpa [toFm, F, mul_assoc] using hv'.2
      have hdvd_Xn : X ^ n - 1 ∣ zmodPolyModP p k (f m_fin * liftPoly v) :=
        (zmodPrimePow_quot_p_pow_mem_succ_iff hm _).mp hv_in_P
      have hlift_map : zmodPolyModP p k (liftPoly v) = toPoly0 v := zmodPolyModP_liftPoly0 p k d v
      rw [map_mul, hlift_map] at hdvd_Xn
      by_contra hv0
      have hto0 : toPoly0 v ≠ 0 := fun h0 ↦ hv0 (poly0OfVec_eq_zero h0)
      have hdeg_lt : (fm₀ * toPoly0 v).natDegree < n := by
        rw [hfm₀_mon.natDegree_mul' hto0, natDegree_zmodPolyModP_of_monic hfm_mon]
        have hdeg_v : (toPoly0 v).natDegree < d := natDegree_poly0OfVec_lt hv0
        omega
      have hprod_ne : fm₀ * toPoly0 v ≠ 0 := mul_ne_zero hfm₀_mon.ne_zero hto0
      have hle := Polynomial.natDegree_le_of_dvd hdvd_Xn hprod_ne
      rw [← C_1, natDegree_X_pow_sub_C] at hle
      change n ≤ (fm₀ * toPoly0 v).natDegree at hle
      omega
    · obtain ⟨⟨x, hxFm⟩, rfl⟩ := QuotientAddGroup.mk_surjective y
      obtain ⟨hxJ, hxPm⟩ := hxFm
      obtain ⟨r', hr'⟩ := Ideal.mem_span_singleton.mp hxPm
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r'
      have hx_eq : x = π ((p : (ZMod (p ^ k))[X]) ^ m * r) := by
        rw [hr', ← map_mul, mul_comm]
      have hdvd_fm : fm₀ ∣ zmodPolyModP p k r := by
        refine (calderbankSloane_residue_ideal_mem_iff hf m_fin r).mp ⟨0, ?_⟩
        rw [mul_zero, add_zero]
        change π ((p : (ZMod (p ^ k))[X]) ^ m * r) ∈ J
        rwa [← hx_eq]
      obtain ⟨q₀, hq₀⟩ := hdvd_fm
      obtain ⟨g₀_comp, hg₀_eq⟩ := hfm₀_dvd
      have hq₀_mod : (q₀ %ₘ g₀_comp).natDegree < d ∨ q₀ %ₘ g₀_comp = 0 := by
        rcases eq_or_ne (q₀ %ₘ g₀_comp) 0 with h0 | hne
        · exact Or.inr h0
        · left
          have hg₀_mon : g₀_comp.Monic := hfm₀_mon.of_mul_monic_left (hg₀_eq ▸ hXn0_mon)
          have hg₀_deg : g₀_comp.natDegree = d := by
            have hmul := hfm₀_mon.natDegree_mul hg₀_mon
            rw [← hg₀_eq, ← C_1, natDegree_X_pow_sub_C,
              natDegree_zmodPolyModP_of_monic hfm_mon] at hmul
            omega
          have hdeg_lt := degree_modByMonic_lt q₀ hg₀_mon
          rw [← hg₀_deg]
          exact (Polynomial.natDegree_lt_iff_degree_lt hne).mpr
            (hdeg_lt.trans_eq (Polynomial.degree_eq_natDegree hg₀_mon.ne_zero))
      let q₀' := q₀ %ₘ g₀_comp
      let v : Fin d → ZMod p := fun i ↦ q₀'.coeff i.val
      have hv_poly : toPoly0 v = q₀' := by
        ext t
        dsimp [toPoly0]
        rw [coeff_sum_C_mul_X_pow]
        split_ifs with ht
        · rfl
        · rcases hq₀_mod with hlt | h0
          · exact (coeff_eq_zero_of_natDegree_lt (hlt.trans_le (Nat.le_of_not_lt ht))).symm
          · simp [q₀', h0]
      refine ⟨v, ?_⟩
      change (QuotientAddGroup.mk (toFm v) : Q) = QuotientAddGroup.mk ⟨x, ⟨hxJ, hxPm⟩⟩
      rw [QuotientAddGroup.eq, AddSubgroup.mem_comap, AddSubgroup.coe_subtype]
      have hsub : x - (toFm v : Rq) =
          π ((p : (ZMod (p ^ k))[X]) ^ m * (r - f m_fin * liftPoly v)) := by
        dsimp [toFm]
        rw [hx_eq, ← map_sub]
        congr 1
        ring
      have hdvd_Xn : X ^ n - 1 ∣ zmodPolyModP p k (r - f m_fin * liftPoly v) := by
        have hlift_map : zmodPolyModP p k (liftPoly v) = toPoly0 v := zmodPolyModP_liftPoly0 p k d v
        rw [map_sub, map_mul, hq₀, hlift_map, hv_poly, ← mul_sub]
        have hmod_dvd : g₀_comp ∣ q₀ - q₀' := by
          have := modByMonic_add_div q₀ g₀_comp
          exact ⟨q₀ /ₘ g₀_comp, by linear_combination -this⟩
        obtain ⟨u, hu⟩ := hmod_dvd
        rw [hu, ← mul_assoc, ← hg₀_eq]
        exact dvd_mul_right _ u
      have hm_in_P : π ((p : (ZMod (p ^ k))[X]) ^ m * (r - f m_fin * liftPoly v)) ∈
          Ideal.span ({π ((p : (ZMod (p ^ k))[X]) ^ (m + 1))} : Set Rq) :=
        (zmodPrimePow_quot_p_pow_mem_succ_iff hm _).mpr hdvd_Xn
      have hm_in_J : π ((p : (ZMod (p ^ k))[X]) ^ m * (r - f m_fin * liftPoly v)) ∈ J := by
        rw [← hsub]
        exact J.sub_mem hxJ (toFm v).2.1
      have hmem_Fm1 : x - (toFm v : Rq) ∈ F (m + 1) := by
        rw [hsub]
        exact ⟨hm_in_J, hm_in_P⟩
      have hcoe_sub : (-(toFm v) + ⟨x, ⟨hxJ, hxPm⟩⟩ : ↥(F m)).1 = x - (toFm v : Rq) := by
        rw [AddSubgroup.coe_add, AddSubgroup.coe_neg, sub_eq_add_neg, add_comm]
      change (-(toFm v) + ⟨x, ⟨hxJ, hxPm⟩⟩ : ↥(F m)).1 ∈ F (m + 1)
      rwa [hcoe_sub]
  rw [← Nat.card_congr (Equiv.ofBijective qHom hbij)]
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]

/-- The natural cardinality of the Calderbank--Sloane ideal generated by `f` in
`(ZMod (p ^ k))[X] ⧸ Ideal.span {X ^ n - 1}` is `p ^ ∑ j, (n - (f j).natDegree)`. -/
theorem natCard_calderbankSloane_ideal {p k n : ℕ} [Fact p.Prime] [NeZero k] [NeZero n]
    {f : Fin k → (ZMod (p ^ k))[X]} (hf : IsCalderbankSloaneChain p k n f) :
    Nat.card (Ideal.span (Set.range fun j : Fin k ↦
        Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ k))[X]))
          ((p : (ZMod (p ^ k))[X]) ^ j.val * f j)) :
        Ideal ((ZMod (p ^ k))[X] ⧸ Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ k))[X]))) =
      p ^ ∑ j : Fin k, (n - (f j).natDegree) := by
  classical
  -- Step 1: Define the descending filtration `F m = J ∩ (p ^ m)` and verify `F 0 = J`, `F k = ⊥`.
  let I_Xn : Ideal (ZMod (p ^ k))[X] := Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ k))[X])
  let π := Ideal.Quotient.mk I_Xn
  let Rq := (ZMod (p ^ k))[X] ⧸ I_Xn
  let J : Ideal Rq :=
    Ideal.span (Set.range fun j : Fin k ↦ π ((p : (ZMod (p ^ k))[X]) ^ j.val * f j))
  let F : ℕ → AddSubgroup Rq := fun m ↦
    (J ⊓ Ideal.span ({π ((p : (ZMod (p ^ k))[X]) ^ m)} : Set Rq)).toAddSubgroup
  have hF_anti : ∀ m : ℕ, F (m + 1) ≤ F m := fun m x hx ↦ by
    refine ⟨hx.1, ?_⟩
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hx.2
    change x ∈ Ideal.span ({π ((p : (ZMod (p ^ k))[X]) ^ m)} : Set Rq)
    rw [Ideal.mem_span_singleton]
    refine ⟨π (p : (ZMod (p ^ k))[X]) * w, ?_⟩
    rw [hw, pow_succ, map_mul, mul_assoc]
  have hF_0 : F 0 = J.toAddSubgroup := by
    ext x; simp [F]
  have hF_k : F k = ⊥ := by
    ext x
    simp only [F, Submodule.mem_toAddSubgroup, Submodule.mem_inf, Ideal.mem_span_singleton,
      zmodPrimePow_p_pow_self, map_zero, zero_dvd_iff, AddSubgroup.mem_bot]
    exact ⟨fun ⟨_, h0⟩ ↦ h0, fun h0 ↦ ⟨h0 ▸ J.zero_mem, h0⟩⟩
  -- Step 2: Compute `Nat.card ↥(F (k - s))` by induction on `s ≤ k` using `natCard_quot_step`.
  suffices hcard_tail : ∀ (s : ℕ), s ≤ k →
      Nat.card ↥(F (k - s)) = p ^ ∑ j : Fin k with k - s ≤ j.val, (n - (f j).natDegree) by
    have h0 := hcard_tail k le_rfl
    rw [Nat.sub_self, hF_0] at h0
    refine h0.trans (congrArg (p ^ ·) ?_)
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp
  intro s hs
  induction s with
  | zero =>
    rw [Nat.sub_zero, hF_k]
    have hbot_card : Nat.card ↥(⊥ : AddSubgroup Rq) = 1 := Nat.card_unique
    have hsum0 : (∑ j : Fin k with k ≤ j.val, (n - (f j).natDegree)) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      exfalso
      have := (Finset.mem_filter.mp hj).2
      omega
    rw [hbot_card, hsum0, pow_zero]
  | succ s ih =>
    have ih' := ih (Nat.le_of_succ_le hs)
    have hlt : k - (s + 1) < k := by omega
    have hsub : k - (s + 1) + 1 = k - s := by omega
    have hle : F (k - s) ≤ F (k - (s + 1)) := hsub ▸ hF_anti (k - (s + 1))
    have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
      ((F (k - s)).comap (F (k - (s + 1))).subtype)
    have hcomap_card : Nat.card ↥((F (k - s)).comap (F (k - (s + 1))).subtype) =
        Nat.card ↥(F (k - s)) := by
      refine Nat.card_congr ?_
      exact
        { toFun := fun ⟨⟨x, _⟩, hx⟩ ↦ ⟨x, hx⟩
          invFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, hle hx⟩, hx⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hquot : Nat.card (↥(F (k - (s + 1))) ⧸
        ((F (k - s)).comap (F (k - (s + 1))).subtype)) =
        p ^ (n - (f ⟨k - (s + 1), hlt⟩).natDegree) := by
      have hqs := natCard_quot_step hf hlt
      convert hqs using 2
      rw [hsub]
    rw [hlag, hcomap_card, ih', hquot, ← pow_add]
    congr 1
    let idx : Fin k := ⟨k - (s + 1), hlt⟩
    have hfilt : Finset.univ.filter (fun j : Fin k ↦ k - (s + 1) ≤ j.val) =
        insert idx (Finset.univ.filter (fun j : Fin k ↦ k - s ≤ j.val)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, idx]
      omega
    have hnotmem : idx ∉ Finset.univ.filter (fun j : Fin k ↦ k - s ≤ j.val) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, idx]
      omega
    rw [hfilt, Finset.sum_insert hnotmem, add_comm]

private lemma p_mul_modByMonic_eq_zero {p k n : ℕ} [Fact p.Prime] [NeZero k] [NeZero n]
    {w u : (ZMod (p ^ k))[X]}
    (hu : (p : (ZMod (p ^ k))[X]) * w = (X ^ n - 1) * u) :
    (p : (ZMod (p ^ k))[X]) * (w %ₘ (X ^ n - 1)) = 0 := by
  have hXn_mon : (X ^ n - 1 : (ZMod (p ^ k))[X]).Monic := monic_X_pow_sub_one_ring n
  have hrem_mem : (p : (ZMod (p ^ k))[X]) * (w %ₘ (X ^ n - 1)) ∈
      Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ k))[X]) := by
    have hwdiv := modByMonic_add_div w (X ^ n - 1)
    rw [Ideal.mem_span_singleton]
    refine ⟨u - (p : (ZMod (p ^ k))[X]) * (w /ₘ (X ^ n - 1)), ?_⟩
    have heq : (p : (ZMod (p ^ k))[X]) * (w %ₘ (X ^ n - 1)) =
        (p : (ZMod (p ^ k))[X]) * w -
          (p : (ZMod (p ^ k))[X]) * ((X ^ n - 1) * (w /ₘ (X ^ n - 1))) := by
      linear_combination (p : (ZMod (p ^ k))[X]) * hwdiv
    rw [heq, hu]
    ring
  have hdeg_lt : ((p : (ZMod (p ^ k))[X]) * (w %ₘ (X ^ n - 1))).degree <
      (X ^ n - 1 : (ZMod (p ^ k))[X]).degree := by
    have : Nontrivial (ZMod (p ^ k)) := nontrivial_zmodPrimePow p k
    have hp_deg : ((p : (ZMod (p ^ k))[X])).degree ≤ 0 := by
      rw [← C_eq_natCast]; exact degree_C_le
    refine (degree_mul_le _ _).trans_lt ?_
    have hle := add_le_add hp_deg (le_refl (w %ₘ (X ^ n - 1)).degree)
    rw [zero_add] at hle
    exact hle.trans_lt (degree_modByMonic_lt w hXn_mon)
  rw [Ideal.mem_span_singleton] at hrem_mem
  by_contra hne
  obtain ⟨v, hv⟩ := hrem_mem
  have hv0 : v ≠ 0 := fun h0 ↦ hne (by rw [hv, h0, mul_zero])
  have hle : (X ^ n - 1 : (ZMod (p ^ k))[X]).degree ≤
      ((p : (ZMod (p ^ k))[X]) * (w %ₘ (X ^ n - 1))).degree := by
    rw [hv, hXn_mon.degree_mul_comm, hXn_mon.degree_mul]
    have hv_nonneg : (0 : WithBot ℕ) ≤ v.degree := by
      rw [Polynomial.degree_eq_natDegree hv0]; exact WithBot.coe_le_coe.mpr (Nat.zero_le _)
    have hle' : (X ^ n - 1 : (ZMod (p ^ k))[X]).degree ≤
        (X ^ n - 1 : (ZMod (p ^ k))[X]).degree + v.degree := by
      simpa using add_le_add_right hv_nonneg (X ^ n - 1 : (ZMod (p ^ k))[X]).degree
    rwa [add_comm]
  exact not_lt_of_ge hle hdeg_lt

private lemma exists_p_pow_pred_mul_eq_of_p_mul_eq_zero {p k : ℕ} [Fact p.Prime] [NeZero k]
    {q : (ZMod (p ^ k))[X]} (hq : (p : (ZMod (p ^ k))[X]) * q = 0) :
    ∃ r : (ZMod (p ^ k))[X], q = (p : (ZMod (p ^ k))[X]) ^ (k - 1) * r := by
  rw [← pow_one (p : (ZMod (p ^ k))[X])] at hq
  have hdvd_pow :=
    (zmodPrimePow_p_pow_mul_eq_zero_iff (Nat.succ_le_of_lt (NeZero.pos k))).mp hq
  let r : (ZMod (p ^ k))[X] :=
    ∑ i ∈ q.support, monomial i (((q.coeff i).val / p ^ (k - 1) : ℕ) : ZMod (p ^ k))
  refine ⟨r, ?_⟩
  ext i
  rw [← C_eq_natCast, ← map_pow, coeff_C_mul]
  change q.coeff i = (p : ZMod (p ^ k)) ^ (k - 1) * (Polynomial.lcoeff (ZMod (p ^ k)) i) r
  have hsum : (Polynomial.lcoeff (ZMod (p ^ k)) i) r =
      ∑ x ∈ q.support,
        (monomial x (((q.coeff x).val / p ^ (k - 1) : ℕ) : ZMod (p ^ k))).coeff i :=
    map_sum (Polynomial.lcoeff (ZMod (p ^ k)) i) _ _
  rw [hsum]
  simp only [coeff_monomial_apply]
  by_cases hi0 : q.coeff i = 0
  · have hzero : ∑ x ∈ q.support,
        (if x = i then (((q.coeff x).val / p ^ (k - 1) : ℕ) : ZMod (p ^ k)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [ite_eq_right]
      rintro rfl
      exact absurd hi0 (mem_support_iff.mp hx)
    rw [hi0, hzero, mul_zero]
  · have hsum_one : ∑ x ∈ q.support,
        (if x = i then (((q.coeff x).val / p ^ (k - 1) : ℕ) : ZMod (p ^ k)) else 0) =
        (((q.coeff i).val / p ^ (k - 1) : ℕ) : ZMod (p ^ k)) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hxi; simp [hxi]
      · intro hi_nmem; exact absurd (mem_support_iff.mpr hi0) hi_nmem
    rw [hsum_one, ← Nat.cast_pow, ← Nat.cast_mul, Nat.mul_div_cancel' (hdvd_pow i),
      ZMod.natCast_zmod_val]

/-- The $p$-torsion ideal `{x ∈ I | (p : R_{p,k,n}) * x = 0}` of a Calderbank--Sloane ideal `I`
with divisor chain `f` is generated by `p ^ (k - 1) * f ⟨k - 1, _⟩`. -/
theorem pTorsion_calderbankSloane_ideal {p k n : ℕ} [Fact p.Prime] [NeZero k] [NeZero n]
    {f : Fin k → (ZMod (p ^ k))[X]} (hf : IsCalderbankSloaneChain p k n f) :
    { x : (ZMod (p ^ k))[X] ⧸ Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ k))[X]) |
        x ∈ Ideal.span (Set.range fun j : Fin k ↦
          Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ k))[X]))
            ((p : (ZMod (p ^ k))[X]) ^ j.val * f j)) ∧
        (p : (ZMod (p ^ k))[X] ⧸ Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ k))[X])) * x = 0 } =
      (Ideal.span ({(Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ k))[X]))
        ((p : (ZMod (p ^ k))[X]) ^ (k - 1) * f ⟨k - 1, Nat.sub_lt (NeZero.pos k) zero_lt_one⟩) :
          (ZMod (p ^ k))[X] ⧸ Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ k))[X]))} :
          Set ((ZMod (p ^ k))[X] ⧸ Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ k))[X]))) :
        Set ((ZMod (p ^ k))[X] ⧸ Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ k))[X]))) := by
  classical
  let I_Xn : Ideal (ZMod (p ^ k))[X] := Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ k))[X])
  let π := Ideal.Quotient.mk I_Xn
  let Rq := (ZMod (p ^ k))[X] ⧸ I_Xn
  let J : Ideal Rq :=
    Ideal.span (Set.range fun j : Fin k ↦ π ((p : (ZMod (p ^ k))[X]) ^ j.val * f j))
  let k₁ : Fin k := ⟨k - 1, Nat.sub_lt (NeZero.pos k) zero_lt_one⟩
  ext x
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Ideal.mem_span_singleton]
  change (x ∈ J ∧ (p : Rq) * x = 0) ↔
    ∃ a : Rq, x = π ((p : (ZMod (p ^ k))[X]) ^ (k - 1) * f k₁) * a
  constructor
  · -- Step 1: Lift `x` to `w`, annihilate `p * (w %ₘ (X ^ n - 1))`, and factor out `p ^ (k - 1)`.
    rintro ⟨hxJ, hpx⟩
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hpx' : π ((p : (ZMod (p ^ k))[X]) * w) = 0 := by simpa using hpx
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hpx'
    obtain ⟨u, hu⟩ := hpx'
    have hmul0 : (p : (ZMod (p ^ k))[X]) * (w %ₘ (X ^ n - 1)) = 0 :=
      p_mul_modByMonic_eq_zero hu
    obtain ⟨r, hw_rem_eq⟩ := exists_p_pow_pred_mul_eq_of_p_mul_eq_zero hmul0
    have hπw_eq : π w = π ((p : (ZMod (p ^ k))[X]) ^ (k - 1) * r) := by
      rw [← hw_rem_eq]
      apply Ideal.Quotient.eq.mpr
      rw [Ideal.mem_span_singleton]
      exact ⟨w /ₘ (X ^ n - 1), by linear_combination -(modByMonic_add_div w (X ^ n - 1))⟩
    -- Step 2: Use residue divisibility `f k₁ ∣ r (mod p)` and `p ^ k = 0` to factor `p ^ (k - 1) *
    -- r`.
    have hr_dvd : zmodPolyModP p k (f k₁) ∣ zmodPolyModP p k r := by
      refine (calderbankSloane_residue_ideal_mem_iff hf k₁ r).mp ⟨0, ?_⟩
      rw [mul_zero, add_zero]
      change π ((p : (ZMod (p ^ k))[X]) ^ (k - 1) * r) ∈ J
      rwa [← hπw_eq]
    obtain ⟨a₀, ha₀⟩ := hr_dvd
    obtain ⟨a, ha⟩ := zmodPolyModP_surjective p k a₀
    have hdiff0 : zmodPolyModP p k (r - f k₁ * a) = 0 := by
      rw [map_sub, map_mul, ha, ← ha₀, sub_self]
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp
      ((zmodPrimePow_p_pow_mem_succ_iff (j := 0) (NeZero.pos k)).mpr hdiff0)
    rw [pow_zero, one_mul, pow_one] at hz
    have hpow_k : (p : (ZMod (p ^ k))[X]) ^ (k - 1) * (r - f k₁ * a) = 0 := by
      rw [hz, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (NeZero.pos k),
        zmodPrimePow_p_pow_self, zero_mul]
    have h_eq_mul : (p : (ZMod (p ^ k))[X]) ^ (k - 1) * r =
        ((p : (ZMod (p ^ k))[X]) ^ (k - 1) * f k₁) * a := by
      have : (p : (ZMod (p ^ k))[X]) ^ (k - 1) * r -
          ((p : (ZMod (p ^ k))[X]) ^ (k - 1) * f k₁) * a = 0 := by
        linear_combination hpow_k
      exact sub_eq_zero.mp this
    exact ⟨π a, by rw [hπw_eq, h_eq_mul, map_mul]⟩
  · rintro ⟨a, rfl⟩
    refine ⟨J.mul_mem_right a (Ideal.subset_span ⟨k₁, rfl⟩), ?_⟩
    obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
    change π (p : (ZMod (p ^ k))[X]) *
      (π ((p : (ZMod (p ^ k))[X]) ^ (k - 1) * f k₁) * π a') = 0
    rw [← map_mul, ← map_mul, ← mul_assoc, ← mul_assoc]
    have hpk : (p : (ZMod (p ^ k))[X]) * (p : (ZMod (p ^ k))[X]) ^ (k - 1) = 0 := by
      rw [← pow_succ', Nat.sub_add_cancel (NeZero.pos k), zmodPrimePow_p_pow_self]
    rw [hpk, zero_mul, zero_mul, map_zero]

/-! ### Specializations to `k = 2` and concrete witnesses -/

private lemma isCalderbankSloaneChain_sq {p n : ℕ} {f h g : (ZMod (p ^ 2))[X]}
    (hf : f.Monic) (hh : h.Monic) (hXn : X ^ n - 1 = f * h * g) :
    IsCalderbankSloaneChain p 2 n ![f * h, f] := by
  refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases j
    · exact ⟨hf.mul hh, ⟨g, by simpa using hXn⟩⟩
    · exact ⟨hf, ⟨h * g, by simpa [mul_assoc] using hXn⟩⟩
  · fin_cases i <;> fin_cases j
    · exact dvd_rfl
    · exact ⟨h, rfl⟩
    · simp at hij
    · exact dvd_rfl

private lemma calderbankSloane_sq_span_eq_range {p n : ℕ} [Fact p.Prime] [NeZero n]
    (hnp : Nat.Coprime n p) {f h g : (ZMod (p ^ 2))[X]}
    (hf : f.Monic) (hh : h.Monic) (hXn : X ^ n - 1 = f * h * g) :
    Ideal.span ({(Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ 2))[X]))
        (f * h + (p : (ZMod (p ^ 2))[X]) * f) :
        (ZMod (p ^ 2))[X] ⧸ Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ 2))[X]))} :
        Set ((ZMod (p ^ 2))[X] ⧸ Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ 2))[X]))) =
      Ideal.span (Set.range fun j : Fin 2 ↦
        Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ 2))[X]))
          ((p : (ZMod (p ^ 2))[X]) ^ j.val * (![f * h, f] : Fin 2 → (ZMod (p ^ 2))[X]) j)) := by
  let fseq : Fin 2 → (ZMod (p ^ 2))[X] := ![f * h, f]
  have hchain : IsCalderbankSloaneChain p 2 n fseq := isCalderbankSloaneChain_sq hf hh hXn
  rw [calderbankSloane_span_eq_singleton hnp hchain]
  congr 2
  simp [calderbankSloaneGen_two, fseq]

/-- For `k = 2` and `X ^ n - 1 = f * h * g` with `f, h` monic over `ZMod (p ^ 2)` (`p` prime,
`n ≠ 0`, `Nat.Coprime n p`), the ideal generated by `f * h + p * f` equals `(f * h, p * f)`. -/
theorem calderbankSloane_sq_span_eq_pair {p n : ℕ} [Fact p.Prime] [NeZero n]
    (hnp : Nat.Coprime n p) {f h g : (ZMod (p ^ 2))[X]}
    (hf : f.Monic) (hh : h.Monic) (hXn : X ^ n - 1 = f * h * g) :
    Ideal.span ({(Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ 2))[X]))
        (f * h + (p : (ZMod (p ^ 2))[X]) * f) :
        (ZMod (p ^ 2))[X] ⧸ Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ 2))[X]))} :
        Set ((ZMod (p ^ 2))[X] ⧸ Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ 2))[X]))) =
      Ideal.span
        ({(Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ 2))[X])) (f * h) :
            (ZMod (p ^ 2))[X] ⧸ Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ 2))[X])),
          Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ 2))[X]))
            ((p : (ZMod (p ^ 2))[X]) * f)} :
          Set ((ZMod (p ^ 2))[X] ⧸ Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ 2))[X]))) := by
  let fseq : Fin 2 → (ZMod (p ^ 2))[X] := ![f * h, f]
  have hrange : Set.range (fun j : Fin 2 ↦
      Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ 2))[X]))
        ((p : (ZMod (p ^ 2))[X]) ^ j.val * fseq j)) =
      {Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ 2))[X])) (f * h),
       Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ 2))[X]))
        ((p : (ZMod (p ^ 2))[X]) * f)} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff,
      Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, fseq, Matrix.cons_val_zero,
      Matrix.cons_val_one, eq_comm]
  rw [calderbankSloane_sq_span_eq_range hnp hf hh hXn, hrange]

/-- For `k = 2` and `X ^ n - 1 = f * h * g` with `h` monic over `ZMod (p ^ 2)` (`p` prime,
`Nat.Coprime n p`), the ideal `(f * h, p * f)` equals `(f * h, p * f * g)`. -/
theorem calderbankSloane_sq_span_eq_mul_right {p n : ℕ} [Fact p.Prime]
    (hnp : Nat.Coprime n p) {f h g : (ZMod (p ^ 2))[X]}
    (hh : h.Monic) (hXn : X ^ n - 1 = f * h * g) :
    Ideal.span
        ({(Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ 2))[X])) (f * h) :
            (ZMod (p ^ 2))[X] ⧸ Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ 2))[X])),
          Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ 2))[X]))
            ((p : (ZMod (p ^ 2))[X]) * f)} :
          Set ((ZMod (p ^ 2))[X] ⧸ Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ 2))[X]))) =
      Ideal.span
        ({(Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ 2))[X])) (f * h) :
            (ZMod (p ^ 2))[X] ⧸ Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ 2))[X])),
          Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ 2))[X]))
            ((p : (ZMod (p ^ 2))[X]) * f * g)} :
          Set ((ZMod (p ^ 2))[X] ⧸ Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ 2))[X]))) := by
  let I_Xn : Ideal (ZMod (p ^ 2))[X] := Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ 2))[X])
  let π := Ideal.Quotient.mk I_Xn
  have hsep : (X ^ n - 1 : (ZMod p)[X]).Separable := separable_X_pow_sub_one_zmodP hnp
  have hXn0 : zmodPolyModP p 2 (f * h * g) = X ^ n - 1 := by
    rw [← hXn, zmodPolyModP_X_pow_sub_one]
  have hcop0 : IsCoprime (zmodPolyModP p 2 h) (zmodPolyModP p 2 g) := by
    have hsep_hg : (zmodPolyModP p 2 h * zmodPolyModP p 2 g).Separable := by
      have : zmodPolyModP p 2 f * (zmodPolyModP p 2 h * zmodPolyModP p 2 g) = X ^ n - 1 := by
        rw [← map_mul, ← map_mul, ← mul_assoc, hXn0]
      exact (this ▸ hsep).of_dvd (dvd_mul_left _ _)
    exact hsep_hg.isCoprime
  obtain ⟨u, v, huv⟩ := (isCoprime_zmodPrimePow_iff hh).mpr hcop0
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · have hid : (p : (ZMod (p ^ 2))[X]) * f =
          ((p : (ZMod (p ^ 2))[X]) * u) * (f * h) + v * ((p : (ZMod (p ^ 2))[X]) * f * g) := by
        calc (p : (ZMod (p ^ 2))[X]) * f
            = (p : (ZMod (p ^ 2))[X]) * f * (u * h + v * g) := by rw [huv, mul_one]
          _ = ((p : (ZMod (p ^ 2))[X]) * u) * (f * h) +
                v * ((p : (ZMod (p ^ 2))[X]) * f * g) := by ring
      have h_eq : π ((p : (ZMod (p ^ 2))[X]) * f) =
          π ((p : (ZMod (p ^ 2))[X]) * u) * π (f * h) +
            π v * π ((p : (ZMod (p ^ 2))[X]) * f * g) := by
        rw [← map_mul, ← map_mul, ← map_add, ← hid]
      change π ((p : (ZMod (p ^ 2))[X]) * f) ∈
        Ideal.span ({π (f * h), π ((p : (ZMod (p ^ 2))[X]) * f * g)} : Set _)
      rw [h_eq]
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
        (Ideal.mul_mem_left _ _
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  · rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · change π ((p : (ZMod (p ^ 2))[X]) * f * g) ∈
        Ideal.span ({π (f * h), π ((p : (ZMod (p ^ 2))[X]) * f)} : Set _)
      rw [map_mul]
      exact Ideal.mul_mem_right (π g) _
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

/-- For `k = 2` and `X ^ n - 1 = f * h * g` with `f, h` monic over `ZMod (p ^ 2)` (`p` prime,
`n ≠ 0`, `Nat.Coprime n p`), the $p$-torsion of `(f * h + p * f)` is `(p * f)`. -/
theorem calderbankSloane_sq_pTorsion_eq {p n : ℕ} [Fact p.Prime] [NeZero n]
    (hnp : Nat.Coprime n p) {f h g : (ZMod (p ^ 2))[X]}
    (hf : f.Monic) (hh : h.Monic) (hXn : X ^ n - 1 = f * h * g) :
    { x : (ZMod (p ^ 2))[X] ⧸ Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ 2))[X]) |
        x ∈ Ideal.span ({(Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ 2))[X]))
            (f * h + (p : (ZMod (p ^ 2))[X]) * f) :
            (ZMod (p ^ 2))[X] ⧸ Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ 2))[X]))} :
            Set ((ZMod (p ^ 2))[X] ⧸ Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ 2))[X]))) ∧
        (p : (ZMod (p ^ 2))[X] ⧸ Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ 2))[X])) * x = 0 } =
      (Ideal.span ({(Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ 2))[X]))
        ((p : (ZMod (p ^ 2))[X]) * f) :
          (ZMod (p ^ 2))[X] ⧸ Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ 2))[X]))} :
          Set ((ZMod (p ^ 2))[X] ⧸ Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ 2))[X]))) :
        Set ((ZMod (p ^ 2))[X] ⧸ Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ 2))[X]))) := by
  have htor := pTorsion_calderbankSloane_ideal (isCalderbankSloaneChain_sq hf hh hXn)
  rw [calderbankSloane_sq_span_eq_range hnp hf hh hXn]
  simpa using htor

/-- For `k = 2` and `X ^ n - 1 = f * h * g` monic over `ZMod (p ^ 2)` (`p` prime, `n ≠ 0`,
`Nat.Coprime n p`), the cardinality of `(f * h + p * f)` is `p ^ (h.natDegree + 2 * g.natDegree)`.
-/
theorem natCard_calderbankSloane_sq_ideal {p n : ℕ} [Fact p.Prime] [NeZero n]
    (hnp : Nat.Coprime n p) {f h g : (ZMod (p ^ 2))[X]}
    (hf : f.Monic) (hh : h.Monic) (hg : g.Monic) (hXn : X ^ n - 1 = f * h * g) :
    Nat.card (Ideal.span ({(Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ 2))[X]))
        (f * h + (p : (ZMod (p ^ 2))[X]) * f) :
        (ZMod (p ^ 2))[X] ⧸ Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ 2))[X]))} :
        Set ((ZMod (p ^ 2))[X] ⧸ Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ 2))[X]))) :
        Ideal ((ZMod (p ^ 2))[X] ⧸ Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ 2))[X]))) =
      p ^ (h.natDegree + 2 * g.natDegree) := by
  let fseq : Fin 2 → (ZMod (p ^ 2))[X] := ![f * h, f]
  have hcard := natCard_calderbankSloane_ideal (isCalderbankSloaneChain_sq hf hh hXn)
  rw [← calderbankSloane_sq_span_eq_range hnp hf hh hXn] at hcard
  have : Nontrivial (ZMod (p ^ 2)) := nontrivial_zmodPrimePow p 2
  have hn_deg : n = f.natDegree + h.natDegree + g.natDegree := by
    have hmul : (f * h * g).natDegree = f.natDegree + h.natDegree + g.natDegree := by
      rw [(hf.mul hh).natDegree_mul hg, hf.natDegree_mul hh]
    rw [← hXn, ← C_1, natDegree_X_pow_sub_C] at hmul
    exact hmul
  have hexp : (∑ j : Fin 2, (n - (fseq j).natDegree)) = h.natDegree + 2 * g.natDegree := by
    rw [Fin.sum_univ_two]
    dsimp [fseq]
    rw [hf.natDegree_mul hh]
    omega
  rwa [hexp] at hcard

section ConcreteWitnesses

local instance instFactPrime2_CalderbankSloaneCard : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance instFactPrime3_CalderbankSloaneCard : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Concrete witness for `\label{thm:calderbank-sloane-card}` and
`\label{rem:calderbank-sloane-witness-sharpness}` over `ZMod 9` (`p = 3, k = 2`) at length `n = 4`:
factoring `X ^ 4 - 1 = (X - 1) * (X + 1) * (X ^ 2 + 1)`, the ideal `(f * h + 3 * f)` has
cardinality `3 ^ (1 + 2 * 2) = 243`. -/
theorem calderbankSloane_witness_zmod9_len4 :
    let f : (ZMod (3 ^ 2))[X] := X - 1
    let h : (ZMod (3 ^ 2))[X] := X + 1
    let g : (ZMod (3 ^ 2))[X] := X ^ 2 + 1
    Nat.Coprime 4 3 ∧
      f.Monic ∧ h.Monic ∧ g.Monic ∧
      (X ^ 4 - 1 : (ZMod (3 ^ 2))[X]) = f * h * g ∧
      Nat.card (Ideal.span ({(Ideal.Quotient.mk
          (Ideal.span ({X ^ 4 - 1} : Set (ZMod (3 ^ 2))[X]))
          (f * h + (3 : (ZMod (3 ^ 2))[X]) * f) :
          (ZMod (3 ^ 2))[X] ⧸ Ideal.span ({X ^ 4 - 1} : Set (ZMod (3 ^ 2))[X]))} :
          Set ((ZMod (3 ^ 2))[X] ⧸ Ideal.span ({X ^ 4 - 1} : Set (ZMod (3 ^ 2))[X]))) :
          Ideal ((ZMod (3 ^ 2))[X] ⧸ Ideal.span ({X ^ 4 - 1} : Set (ZMod (3 ^ 2))[X]))) = 243 := by
  intro f h g
  have : Nontrivial (ZMod (3 ^ 2)) := nontrivial_zmodPrimePow 3 2
  have hcop : Nat.Coprime 4 3 := by decide
  have hf : f.Monic := monic_X_sub_C 1
  have hh : h.Monic := monic_X_add_C 1
  have hg : g.Monic := monic_X_pow_add (lt_of_le_of_lt (degree_one_le) (by decide))
  have hXn : (X ^ 4 - 1 : (ZMod (3 ^ 2))[X]) = f * h * g := by
    dsimp [f, h, g]; ring
  have hcard := natCard_calderbankSloane_sq_ideal hcop hf hh hg hXn
  have hfh : h.natDegree + 2 * g.natDegree = 5 := by
    have hh_deg : h.natDegree = 1 := natDegree_X_add_C 1
    have hg_deg : g.natDegree = 2 := by
      dsimp [g]; rw [← C_1]; exact natDegree_X_pow_add_C
    rw [hh_deg, hg_deg]
  rw [hfh] at hcard
  exact ⟨hcop, hf, hh, hg, hXn, by simpa using hcard⟩

/-- Sharpness witness for `\label{rem:calderbank-sloane-witness-sharpness}`: when
`Nat.Coprime n p` fails (`p = 2, n = 2, k = 2`), unique Henselian monic divisor lifting fails:
`X - 1` and `X + 1` in `(ZMod 4)[X]` are distinct monic divisors of `X ^ 2 - 1` with identical
modulo-`2` reduction `X + 1`. -/
theorem not_unique_monic_divisor_lift_zmod4_len2 :
    (X - 1 : (ZMod 4)[X]).Monic ∧ (X + 1 : (ZMod 4)[X]).Monic ∧
      (X - 1 : (ZMod 4)[X]) ∣ X ^ 2 - 1 ∧ (X + 1 : (ZMod 4)[X]) ∣ X ^ 2 - 1 ∧
      (X - 1 : (ZMod 4)[X]) ≠ X + 1 ∧
      zmodPolyModP 2 2 (X - 1) = zmodPolyModP 2 2 (X + 1) := by
  refine ⟨by simpa only [C_1] using monic_X_sub_C (1 : ZMod 4),
    by simpa only [C_1] using monic_X_add_C (1 : ZMod 4),
    ⟨X + 1, by ring⟩, ⟨X - 1, by ring⟩, ?_, ?_⟩
  · intro heq
    have hc : ((X - 1 : (ZMod 4)[X]).coeff 0) = ((X + 1 : (ZMod 4)[X]).coeff 0) :=
      congrArg (fun q : (ZMod 4)[X] ↦ q.coeff 0) heq
    have hc' : (-1 : ZMod 4) = 1 := by simpa only [coeff_sub, coeff_add, coeff_X_zero,
      AddMonoidAlgebra.coeff_one_zero, zero_sub, zero_add] using hc
    exact absurd hc' (by decide)
  · ext i
    simp only [coeff_zmodPolyModP, coeff_sub, coeff_add, coeff_X, coeff_one]
    rcases i with _ | _ | i <;> simp

end ConcreteWitnesses

end CardinalityAndTorsion

end ModularCyclic
