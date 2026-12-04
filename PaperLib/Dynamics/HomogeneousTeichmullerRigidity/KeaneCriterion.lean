module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.IntervalExchangeBase

import PaperLib.Dynamics.Surface.KeaneMinimality

/-!
# Keane's Rational-Independence Minimality Criterion for Single-Permutation IETs

Bridges the single-permutation interval exchange transformation `Dynamics.ietEquiv` to the bundled
`Dynamics.IntervalExchange` API in `PaperLib.Dynamics.Surface.KeaneMinimality`, proving that
every irreducible permutation $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$ ($n \ge 2$) paired with a
$\mathbb{Q}$-linearly independent positive length vector satisfies Keane's infinite distinct orbit
condition (IDOC) and is therefore topologically minimal (`Dynamics.IsMinimalIET`). Combining this
with `Dynamics.ae_linearIndependent_rat_volume` and
`Dynamics.linearIndependent_rat_mem_residual_ietPositiveCone` yields both Lebesgue almost-everywhere
and Baire-residual topological minimality.

## Main declarations

- `Dynamics.isMinimalIET_of_linearIndependent_rat`: Keane's minimality criterion for
  `IsIrreducibleIETPerm σ` and `LinearIndependent ℚ l`.
- `Dynamics.ae_isMinimalIET_of_isIrreducibleIETPerm`: Lebesgue a.e. topological minimality on
  `ietPositiveCone n`.
- `Dynamics.minimal_mem_residual_of_isIrreducibleIETPerm`: Baire residuality of topological
  minimality in `ietPositiveCone n`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Dynamics

section KeaneCriterion

private def toSurfaceIET {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) (l : Fin n → ℝ)
    (hl : IsPosLengthVec l) : IntervalExchange n where
  one_le := hn
  length := l
  length_pos := hl
  perm := σ

private lemma toSurfaceIET_totalLength {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n))
    (l : Fin n → ℝ) (hl : IsPosLengthVec l) :
    (toSurfaceIET hn σ l hl).totalLength = ietTotalLength l := by
  rw [IntervalExchange.totalLength_def, ietTotalLength_apply]; rfl

private lemma toSurfaceIET_domain {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) (l : Fin n → ℝ)
    (hl : IsPosLengthVec l) :
    (toSurfaceIET hn σ l hl).domain = ietInterval l := by
  rw [IntervalExchange.domain_def, ietInterval_def, toSurfaceIET_totalLength]

private lemma toSurfaceIET_partEndpoint_castSucc {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n))
    (l : Fin n → ℝ) (hl : IsPosLengthVec l) (i : Fin n) :
    (toSurfaceIET hn σ l hl).partEndpoint i.castSucc = ietTopLeft (stdPermPair σ) l i := by
  rw [IntervalExchange.partEndpoint_def, ietTopLeft_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, Fin.lt_def,
    stdPermPair_top_val]

private lemma toSurfaceIET_subinterval {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n))
    (l : Fin n → ℝ) (hl : IsPosLengthVec l) (i : Fin n) :
    (toSurfaceIET hn σ l hl).subinterval i = ietTopSubinterval (stdPermPair σ) l i := by
  rw [IntervalExchange.subinterval_def, IntervalExchange.partEndpoint_succ,
    toSurfaceIET_partEndpoint_castSucc, ietTopSubinterval_def, ← ietTopLeft_def, ← ietTopRight_def,
    ietTopRight_eq_add]
  rfl

private lemma toSurfaceIET_translation {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n))
    (l : Fin n → ℝ) (hl : IsPosLengthVec l) (i : Fin n) :
    (toSurfaceIET hn σ l hl).translation i = ietTranslationVec (stdPermPair σ) l i := by
  rw [IntervalExchange.translation_def, ietTranslationVec_apply, ietTopLeft_def, ietTopLeft_def]
  congr 1

private lemma toSurfaceIET_apply {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) (l : Fin n → ℝ)
    (hl : IsPosLengthVec l) (x : ℝ) :
    toSurfaceIET hn σ l hl x = ietMap (stdPermPair σ) l x := by
  by_cases hx : x ∈ ietInterval l
  · have hx_dom : x ∈ (toSurfaceIET hn σ l hl).domain := (toSurfaceIET_domain hn σ l hl).symm ▸ hx
    obtain ⟨i, hi⟩ := (toSurfaceIET hn σ l hl).exists_mem_subinterval_of_mem_domain hx_dom
    rw [(toSurfaceIET hn σ l hl).apply_of_mem_subinterval hi,
      ietMap_of_mem_ietTopSubinterval hl.nonneg (toSurfaceIET_subinterval hn σ l hl i ▸ hi),
      toSurfaceIET_translation]
  · have hx_ndom : x ∉ (toSurfaceIET hn σ l hl).domain :=
      (toSurfaceIET_domain hn σ l hl).symm ▸ hx
    rw [(toSurfaceIET hn σ l hl).apply_of_notMem_domain hx_ndom,
      ietMap_of_notMem_ietInterval hl.nonneg hx]

private lemma coe_ietEquiv_zpow_nat {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) (l : Fin n → ℝ)
    (hl : IsPosLengthVec l) (m : ℕ) (x : ietInterval l) :
    ((ietEquiv σ l hl ^ (m : ℤ)) x : ℝ) = ((toSurfaceIET hn σ l hl : ℝ → ℝ)^[m]) x.1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_comm, zpow_one_add, Equiv.Perm.mul_apply, coe_ietEquiv_apply, ih,
      Function.iterate_succ_apply', toSurfaceIET_apply]

private lemma finset_eq_lt_card_of_downward_closed {n : ℕ} {S : Finset (Fin n)}
    (hdown : ∀ i j : Fin n, i ≤ j → j ∈ S → i ∈ S) :
    ∀ i : Fin n, i ∈ S ↔ i.val < S.card := by
  have heq : S = Finset.univ.filter fun j : Fin n ↦ j.val < S.card := by
    by_contra hne
    have hnot_sub : ¬ S ⊆ Finset.univ.filter fun j : Fin n ↦ j.val < S.card := by
      intro hsub
      have hcard_lt : (Finset.univ.filter fun j : Fin n ↦ j.val < S.card).card = S.card := by
        have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
        have himg : (Finset.univ.filter fun j : Fin n ↦ j.val < S.card) =
            (Finset.range S.card).attach.map
              ⟨fun k ↦ ⟨k.1, lt_of_lt_of_le (Finset.mem_range.mp k.2) hle⟩,
                fun a b h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_attach, true_and]
          refine ⟨fun hj ↦ ⟨⟨j.val, Finset.mem_range.mpr hj⟩, Fin.ext rfl⟩, ?_⟩
          rintro ⟨⟨k, hk⟩, rfl⟩
          exact Finset.mem_range.mp hk
        rw [himg, Finset.card_map, Finset.card_attach, Finset.card_range]
      exact hne (Finset.eq_of_subset_of_card_le hsub hcard_lt.le)
    rw [Finset.not_subset] at hnot_sub
    obtain ⟨j, hjS, hj_not⟩ := hnot_sub
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj_not
    have hsub_le : (Finset.univ.filter fun i : Fin n ↦ i ≤ j) ⊆ S :=
      fun i hi ↦ hdown i j (Finset.mem_filter.mp hi).2 hjS
    have hcard_le : (Finset.univ.filter fun i : Fin n ↦ i ≤ j).card = j.val + 1 := by
      have himg : (Finset.univ.filter fun i : Fin n ↦ i ≤ j) =
          (Finset.range (j.val + 1)).attach.map
            ⟨fun k ↦ ⟨k.1, lt_of_lt_of_le (Finset.mem_range.mp k.2) j.isLt⟩,
              fun a b h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, true_and]
        refine ⟨fun hi ↦ ⟨⟨i.val, Finset.mem_range.mpr (Nat.lt_succ_of_le hi)⟩, Fin.ext rfl⟩, ?_⟩
        rintro ⟨⟨k, hk⟩, rfl⟩
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [himg, Finset.card_map, Finset.card_attach, Finset.card_range]
    have hge := Finset.card_le_card hsub_le
    rw [hcard_le] at hge
    omega
  intro i
  have hmem : i ∈ S ↔ i ∈ Finset.univ.filter fun j : Fin n ↦ j.val < S.card := by
    conv_lhs => rw [heq]
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hmem

private lemma iterate_partEndpoint_ne_of_linearIndependent_rat {n : ℕ} (hn : 2 ≤ n)
    {σ : Equiv.Perm (Fin n)} (hirr : IsIrreducibleIETPerm σ) {l : Fin n → ℝ}
    (hl : IsPosLengthVec l) (hli : LinearIndependent ℚ l) {p q : Fin n} (_hp : 1 ≤ p.val)
    (hq : 1 ≤ q.val) {m : ℕ} (hm : 1 ≤ m) :
    ((toSurfaceIET (by omega) σ l hl : ℝ → ℝ)^[m])
        ((toSurfaceIET (by omega) σ l hl).partEndpoint p.castSucc) ≠
      (toSurfaceIET (by omega) σ l hl).partEndpoint q.castSucc := by
  classical
  let T := toSurfaceIET (by omega : 1 ≤ n) σ l hl
  intro heq
  have hdom : ∀ k : ℕ, ((T : ℝ → ℝ)^[k]) (T.partEndpoint p.castSucc) ∈ T.domain := fun k ↦ by
    induction k with
    | zero => exact T.subinterval_subset_domain p (T.left_mem_subinterval p)
    | succ r ih => rw [Function.iterate_succ_apply']; exact T.mapsTo_domain ih
  let visit : ℕ → Fin n := fun k ↦
    Classical.choose (T.exists_mem_subinterval_of_mem_domain (hdom k))
  have hvis_mem : ∀ k : ℕ,
      ((T : ℝ → ℝ)^[k]) (T.partEndpoint p.castSucc) ∈ T.subinterval (visit k) :=
    fun k ↦ Classical.choose_spec (T.exists_mem_subinterval_of_mem_domain (hdom k))
  have hvis0 : visit 0 = p :=
    T.subinterval_eq_of_mem (hvis_mem 0) (T.left_mem_subinterval p)
  have hiter_sum : ∀ r : ℕ,
      ((T : ℝ → ℝ)^[r]) (T.partEndpoint p.castSucc) =
        T.partEndpoint p.castSucc + ∑ k ∈ Finset.range r, T.translation (visit k) := fun r ↦ by
    induction r with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', T.apply_of_mem_subinterval (hvis_mem k), ih,
        Finset.sum_range_succ, add_assoc]
  let c : Fin n → ℕ := fun i ↦ ((Finset.range m).filter fun k ↦ visit k = i).card
  have hcp : 1 ≤ c p := by
    have h0 : 0 ∈ (Finset.range m).filter fun k ↦ visit k = p :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hvis0⟩
    exact Finset.card_pos.mpr ⟨0, h0⟩
  have hsum_trans : (∑ k ∈ Finset.range m, T.translation (visit k)) =
      ∑ i : Fin n, (c i : ℝ) * T.translation i := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := visit) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_congr rfl (fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]),
      Finset.sum_const, nsmul_eq_mul]
  have hlin_real :
      T.partEndpoint p.castSucc + (∑ i : Fin n, (c i : ℝ) * T.translation i) -
        T.partEndpoint q.castSucc = 0 := by
    have h := hiter_sum m
    rw [heq, hsum_trans] at h
    linarith
  have hswap_lt :
      (∑ i : Fin n, (c i : ℝ) * ∑ j : Fin n with j < i, l j) =
        ∑ j : Fin n, (∑ i : Fin n with j < i, (c i : ℝ)) * l j := by
    simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_filter]
    exact Finset.sum_comm
  have hswap_perm :
      (∑ i : Fin n, (c i : ℝ) * ∑ j : Fin n with σ j < σ i, l j) =
        ∑ j : Fin n, (∑ i : Fin n with σ j < σ i, (c i : ℝ)) * l j := by
    simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_filter]
    exact Finset.sum_comm
  have htrans_expand : (∑ i : Fin n, (c i : ℝ) * T.translation i) =
      ∑ j : Fin n,
        ((∑ i : Fin n with σ j < σ i, (c i : ℝ)) - ∑ i : Fin n with j < i, (c i : ℝ)) * l j := by
    have h1 : ∀ i : Fin n, (c i : ℝ) * T.translation i =
        (c i : ℝ) * (∑ j : Fin n with σ j < σ i, l j) -
          (c i : ℝ) * (∑ j : Fin n with j < i, l j) := fun i ↦ by
      rw [T.translation_def, mul_sub]
      congr 2
    simp_rw [h1, Finset.sum_sub_distrib, hswap_perm, hswap_lt, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  let coeff : Fin n → ℤ := fun j ↦
    (if j.val < p.val then 1 else 0) +
      (∑ i : Fin n with σ j < σ i, (c i : ℤ)) -
      (∑ i : Fin n with j < i, (c i : ℤ)) -
      (if j.val < q.val then 1 else 0)
  have hcomb : (∑ j : Fin n, ((coeff j : ℚ) • l j)) = 0 := by
    have hcast : ∀ j : Fin n, ((coeff j : ℚ) • l j) =
        ((if j.val < p.val then (1 : ℝ) else 0) +
          ((∑ i : Fin n with σ j < σ i, (c i : ℝ)) - ∑ i : Fin n with j < i, (c i : ℝ)) -
          (if j.val < q.val then (1 : ℝ) else 0)) * l j := fun j ↦ by
      rw [Rat.smul_def, Rat.cast_intCast]
      dsimp only [coeff]
      split_ifs <;> push_cast <;> ring
    simp_rw [hcast, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hp_sum : (∑ j : Fin n, (if j.val < p.val then (1 : ℝ) else 0) * l j) =
        T.partEndpoint p.castSucc := by
      rw [T.partEndpoint_def, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Fin.val_castSucc]; split_ifs <;> simp [T, toSurfaceIET]
    have hq_sum : (∑ j : Fin n, (if j.val < q.val then (1 : ℝ) else 0) * l j) =
        T.partEndpoint q.castSucc := by
      rw [T.partEndpoint_def, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Fin.val_castSucc]; split_ifs <;> simp [T, toSurfaceIET]
    rw [hp_sum, hq_sum, ← htrans_expand]
    exact hlin_real
  have hcoeff_zero : ∀ j : Fin n, coeff j = 0 := fun j ↦ by
    have hq0 : (coeff j : ℚ) = 0 :=
      Fintype.linearIndependent_iff.mp hli (fun i ↦ (coeff i : ℚ)) hcomb j
    exact_mod_cast hq0
  let F : Fin n → ℕ := fun j ↦ ∑ i : Fin n with σ i ≤ σ j, c i
  have hF_eq : ∀ j : Fin n, (F j : ℤ) =
      (∑ i : Fin n with i ≤ j, (c i : ℤ)) +
        (if j.val < p.val then 1 else 0) - (if j.val < q.val then 1 else 0) := fun j ↦ by
    have htot1 : (∑ i : Fin n with σ i ≤ σ j, (c i : ℤ)) +
        (∑ i : Fin n with σ j < σ i, (c i : ℤ)) = ∑ i : Fin n, (c i : ℤ) := by
      have hnot : (Finset.univ.filter fun i : Fin n ↦ σ j < σ i) =
          Finset.univ.filter fun i : Fin n ↦ ¬ σ i ≤ σ j := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      rw [hnot]
      exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ σ i ≤ σ j) _
    have htot2 : (∑ i : Fin n with i ≤ j, (c i : ℤ)) +
        (∑ i : Fin n with j < i, (c i : ℤ)) = ∑ i : Fin n, (c i : ℤ) := by
      have hnot : (Finset.univ.filter fun i : Fin n ↦ j < i) =
          Finset.univ.filter fun i : Fin n ↦ ¬ i ≤ j := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      rw [hnot]
      exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i ≤ j) _
    have hc0 := hcoeff_zero j
    dsimp only [coeff] at hc0
    have hFcast : (F j : ℤ) = ∑ i : Fin n with σ i ≤ σ j, (c i : ℤ) := by
      dsimp only [F]; push_cast; rfl
    linarith
  have hF_step : ∀ (j : Fin n) (hj : j.val + 1 < n),
      (F ⟨j.val + 1, hj⟩ : ℤ) - (F j : ℤ) =
        (c ⟨j.val + 1, hj⟩ : ℤ) - (if (⟨j.val + 1, hj⟩ : Fin n) = p then 1 else 0) +
          (if (⟨j.val + 1, hj⟩ : Fin n) = q then 1 else 0) := fun j hj ↦ by
    let j' : Fin n := ⟨j.val + 1, hj⟩
    have hsum_diff : (∑ i : Fin n with i ≤ j', (c i : ℤ)) =
        (∑ i : Fin n with i ≤ j, (c i : ℤ)) + (c j' : ℤ) := by
      have hfilt : (Finset.univ.filter fun i : Fin n ↦ i ≤ j') =
          insert j' (Finset.univ.filter fun i : Fin n ↦ i ≤ j) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
          Fin.ext_iff, j']
        omega
      have hnot : j' ∉ (Finset.univ.filter fun i : Fin n ↦ i ≤ j) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, j']; omega
      rw [hfilt, Finset.sum_insert hnot, add_comm]
    have hiff_p : (if j'.val < p.val then (1 : ℤ) else 0) - (if j.val < p.val then 1 else 0) =
        -(if j' = p then 1 else 0) := by
      dsimp only [j']
      by_cases hjp : j.val + 1 = p.val
      · have hjeq : (⟨j.val + 1, hj⟩ : Fin n) = p := Fin.ext hjp
        simp [hjeq, show ¬ j.val + 1 < p.val by omega, show j.val < p.val by omega]
      · have hjne : (⟨j.val + 1, hj⟩ : Fin n) ≠ p := fun h ↦ hjp (congrArg Fin.val h)
        simp only [hjne, ↓reduceIte, neg_zero]
        by_cases hlt : j.val < p.val
        · simp [hlt, show j.val + 1 < p.val by omega]
        · simp [hlt, show ¬ j.val + 1 < p.val by omega]
    have hiff_q : (if j'.val < q.val then (1 : ℤ) else 0) - (if j.val < q.val then 1 else 0) =
        -(if j' = q then 1 else 0) := by
      dsimp only [j']
      by_cases hjq : j.val + 1 = q.val
      · have hjeq : (⟨j.val + 1, hj⟩ : Fin n) = q := Fin.ext hjq
        simp [hjeq, show ¬ j.val + 1 < q.val by omega, show j.val < q.val by omega]
      · have hjne : (⟨j.val + 1, hj⟩ : Fin n) ≠ q := fun h ↦ hjq (congrArg Fin.val h)
        simp only [hjne, ↓reduceIte, neg_zero]
        by_cases hlt : j.val < q.val
        · simp [hlt, show j.val + 1 < q.val by omega]
        · simp [hlt, show ¬ j.val + 1 < q.val by omega]
    rw [hF_eq j', hF_eq j, hsum_diff]
    linarith
  have hF_mono : Monotone F := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hab)
    induction d generalizing b with
    | zero =>
      have heqb : a = b := Fin.ext (by omega)
      subst heqb; exact le_rfl
    | succ r ih =>
      let b' : Fin n := ⟨a.val + r, by omega⟩
      have hb'_le : a ≤ b' := Fin.le_def.mpr (by dsimp [b']; omega)
      have hb_eq : b = ⟨b'.val + 1, by dsimp [b']; omega⟩ := Fin.ext (by dsimp [b']; omega)
      have hstep := hF_step b' (by dsimp [b']; omega)
      have hstep_nn : (0 : ℤ) ≤ (F ⟨b'.val + 1, by dsimp [b']; omega⟩ : ℤ) - (F b' : ℤ) := by
        rw [hstep]
        split_ifs with h1 h2
        · have : (1 : ℤ) ≤ (c p : ℤ) := by exact_mod_cast hcp
          rw [h1]; linarith
        · have : (1 : ℤ) ≤ (c p : ℤ) := by exact_mod_cast hcp
          rw [h1]; linarith
        · have : (0 : ℤ) ≤ (c ⟨b'.val + 1, by dsimp [b']; omega⟩ : ℤ) := Nat.cast_nonneg _
          linarith
        · have : (0 : ℤ) ≤ (c ⟨b'.val + 1, by dsimp [b']; omega⟩ : ℤ) := Nat.cast_nonneg _
          linarith
      have hle_step : F b' ≤ F b := by
        rw [hb_eq]; exact_mod_cast sub_nonneg.mp hstep_nn
      exact (ih hb'_le (by dsimp [b'])).trans hle_step
  let q_prev : Fin n := ⟨q.val - 1, by omega⟩
  have hq_succ : q = ⟨q_prev.val + 1, by dsimp [q_prev]; omega⟩ :=
    Fin.ext (by dsimp [q_prev]; omega)
  have hF_strict : F q_prev < F q := by
    have hstep := hF_step q_prev (by dsimp [q_prev]; omega)
    rw [← hq_succ] at hstep
    have hpos : (1 : ℤ) ≤ (F q : ℤ) - (F q_prev : ℤ) := by
      rw [hstep]; simp only [↓reduceIte]
      split_ifs with hqp
      · have : (1 : ℤ) ≤ (c p : ℤ) := by exact_mod_cast hcp
        rw [hqp]; linarith
      · have : (0 : ℤ) ≤ (c q : ℤ) := Nat.cast_nonneg _
        linarith
    have hlt_int : (F q_prev : ℤ) < (F q : ℤ) := by linarith
    exact_mod_cast hlt_int
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ F i ≤ F q_prev
  have hS_down : ∀ i j : Fin n, i ≤ j → j ∈ S → i ∈ S := fun i j hij hjS ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hF_mono hij).trans (Finset.mem_filter.mp hjS).2⟩
  have hS_sigma_down : ∀ i j : Fin n, σ i ≤ σ j → j ∈ S → i ∈ S := fun i j hij hjS ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
    have hFi_le : F i ≤ F j :=
      Finset.sum_le_sum_of_subset fun r hr ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ r, (Finset.mem_filter.mp hr).2.trans hij⟩
    exact hFi_le.trans (Finset.mem_filter.mp hjS).2
  have hS_iff_lt : ∀ i : Fin n, i ∈ S ↔ i.val < S.card :=
    finset_eq_lt_card_of_downward_closed hS_down
  let Sσ : Finset (Fin n) := S.map σ.toEmbedding
  have hSσ_card : Sσ.card = S.card := Finset.card_map _
  have hSσ_down : ∀ a b : Fin n, a ≤ b → b ∈ Sσ → a ∈ Sσ := fun a b hab hb ↦ by
    obtain ⟨j, hjS, rfl⟩ := Finset.mem_map.mp hb
    exact Finset.mem_map.mpr ⟨σ.symm a,
      hS_sigma_down (σ.symm a) j (by simpa using hab) hjS, σ.apply_symm_apply a⟩
  have hS_iff_sigma : ∀ i : Fin n, i ∈ S ↔ (σ i).val < S.card := fun i ↦ by
    have h1 := finset_eq_lt_card_of_downward_closed hSσ_down (σ i)
    rw [hSσ_card] at h1
    rw [← h1]
    simp [Sσ]
  have hk_pos : 0 < S.card :=
    Finset.card_pos.mpr ⟨q_prev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
  have hk_lt : S.card < n := by
    have hq_not : q ∉ S := fun hqS ↦ not_lt_of_ge (Finset.mem_filter.mp hqS).2 hF_strict
    have hlt_card : S.card < (Finset.univ : Finset (Fin n)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, fun h ↦
        hq_not (h ▸ Finset.mem_univ q)⟩)
    simpa using hlt_card
  obtain ⟨i, hi_lt, hσi_ge⟩ := isIrreducibleIETPerm_iff.mp hirr S.card hk_pos hk_lt
  have hσi_lt : (σ i).val < S.card := (hS_iff_sigma i).mp ((hS_iff_lt i).mpr hi_lt)
  omega

private lemma satisfiesKeaneIDOC_of_linearIndependent_rat {n : ℕ} (hn : 2 ≤ n)
    {σ : Equiv.Perm (Fin n)} (hirr : IsIrreducibleIETPerm σ) {l : Fin n → ℝ}
    (hl : IsPosLengthVec l) (hli : LinearIndependent ℚ l) :
    (toSurfaceIET (by omega) σ l hl).SatisfiesKeaneIDOC := by
  let T := toSurfaceIET (by omega : 1 ≤ n) σ l hl
  have hinj_T : Function.Injective (T : ℝ → ℝ) := fun x y hxy ↦ by
    have h := congrArg (T.symm : ℝ → ℝ) hxy
    simpa using h
  have hinj_iter : ∀ k : ℕ, Function.Injective ((T : ℝ → ℝ)^[k]) := fun k ↦ hinj_T.iterate k
  refine ⟨hn, fun i hi ↦ ?_, fun i j hi hj hij ↦ ?_⟩
  · intro hfin
    have : Finite (T.forwardOrbit (T.partEndpoint i.castSucc)) := hfin.to_subtype
    obtain ⟨a, b, hab, heq⟩ :=
      Finite.exists_ne_map_eq_of_infinite (f := fun m : ℕ ↦
        (⟨((T : ℝ → ℝ)^[m]) (T.partEndpoint i.castSucc), ⟨m, rfl⟩⟩ : T.forwardOrbit _))
    have heq' : ((T : ℝ → ℝ)^[a]) (T.partEndpoint i.castSucc) =
        ((T : ℝ → ℝ)^[b]) (T.partEndpoint i.castSucc) := congrArg Subtype.val heq
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hrel : ((T : ℝ → ℝ)^[b - a]) (T.partEndpoint i.castSucc) =
          T.partEndpoint i.castSucc := by
        apply hinj_iter a
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le]
        exact heq'.symm
      exact iterate_partEndpoint_ne_of_linearIndependent_rat hn hirr hl hli hi hi
        (Nat.sub_pos_of_lt hlt) hrel
    · have hrel : ((T : ℝ → ℝ)^[a - b]) (T.partEndpoint i.castSucc) =
          T.partEndpoint i.castSucc := by
        apply hinj_iter b
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le hgt.le]
        exact heq'
      exact iterate_partEndpoint_ne_of_linearIndependent_rat hn hirr hl hli hi hi
        (Nat.sub_pos_of_lt hgt) hrel
  · rw [Set.disjoint_left]
    rintro x ⟨a, rfl⟩ ⟨b, heq⟩
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have hrel : ((T : ℝ → ℝ)^[b - a]) (T.partEndpoint j.castSucc) =
          T.partEndpoint i.castSucc := by
        apply hinj_iter a
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le]
        exact heq
      exact iterate_partEndpoint_ne_of_linearIndependent_rat hn hirr hl hli hj hi
        (Nat.sub_pos_of_lt hlt) hrel
    · have hpt : T.partEndpoint j.castSucc = T.partEndpoint i.castSucc := hinj_iter a heq
      have hcast : j.castSucc = i.castSucc := T.strictMono_partEndpoint.injective hpt
      exact hij (Fin.ext (by simpa using congrArg Fin.val hcast.symm))
    · have hrel : ((T : ℝ → ℝ)^[a - b]) (T.partEndpoint i.castSucc) =
          T.partEndpoint j.castSucc := by
        apply hinj_iter b
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le hgt.le]
        exact heq.symm
      exact iterate_partEndpoint_ne_of_linearIndependent_rat hn hirr hl hli hi hj
        (Nat.sub_pos_of_lt hgt) hrel

/-- **Keane's Minimality Criterion**: for every `n ≥ 2`, irreducible permutation `σ`, and
`ℚ`-linearly independent positive length vector `l`, the interval exchange transformation
`ietEquiv σ l hl` is topologically minimal. -/
theorem isMinimalIET_of_linearIndependent_rat {n : ℕ} (hn : 2 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hirr : IsIrreducibleIETPerm σ) {l : Fin n → ℝ} (hl : IsPosLengthVec l)
    (hli : LinearIndependent ℚ l) : IsMinimalIET σ l hl := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [isMinimalIET_iff_forall_dense]
  let T := toSurfaceIET (by omega : 1 ≤ n) σ l hl
  have hK : T.SatisfiesKeaneIDOC := satisfiesKeaneIDOC_of_linearIndependent_rat hn hirr hl hli
  intro x
  rw [Metric.dense_iff]
  intro y r hr
  have hx_dom : x.1 ∈ T.domain := (toSurfaceIET_domain (by omega) σ l hl).symm ▸ x.2
  have hy_dom : y.1 ∈ T.domain := (toSurfaceIET_domain (by omega) σ l hl).symm ▸ y.2
  have hy_clos : y.1 ∈ closure (T.forwardOrbit x.1) := hK.domain_subset_closure_orbit hx_dom hy_dom
  obtain ⟨z, ⟨m, rfl⟩, hz_dist⟩ := Metric.mem_closure_iff.mp hy_clos r hr
  refine ⟨(ietEquiv σ l hl ^ (m : ℤ)) x, ?_, ⟨(m : ℤ), rfl⟩⟩
  rw [Metric.mem_ball, Subtype.dist_eq, coe_ietEquiv_zpow_nat (by omega) σ l hl m x, dist_comm]
  exact hz_dist

/-- For every `n ≥ 2` and irreducible permutation `σ`, Lebesgue almost every positive length vector
yields a topologically minimal interval exchange transformation. -/
theorem ae_isMinimalIET_of_isIrreducibleIETPerm {n : ℕ} (hn : 2 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hirr : IsIrreducibleIETPerm σ) :
    ∀ᵐ l : Fin n → ℝ ∂volume, ∀ hl : IsPosLengthVec l, IsMinimalIET σ l hl := by
  filter_upwards [ae_linearIndependent_rat_volume n] with l hli hl
  exact isMinimalIET_of_linearIndependent_rat hn hirr hl hli

/-- For every `n ≥ 2` and irreducible permutation `σ`, the set of topologically minimal positive
length vectors is Baire residual in `ietPositiveCone n`. -/
theorem minimal_mem_residual_of_isIrreducibleIETPerm {n : ℕ} (hn : 2 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hirr : IsIrreducibleIETPerm σ) :
    {l : ietPositiveCone n | IsMinimalIET σ l.1 l.2} ∈ residual (ietPositiveCone n) :=
  mem_of_superset (linearIndependent_rat_mem_residual_ietPositiveCone n) fun l hli ↦
    isMinimalIET_of_linearIndependent_rat hn hirr l.2 hli

end KeaneCriterion

end Dynamics
