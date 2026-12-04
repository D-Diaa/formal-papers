/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Div
public import PaperLib.RingTheory.MvPolynomial.MonomialStability
public import PaperLib.RingTheory.MvPolynomial.VeroneseIdeal

import PaperLib.Algebra.Order.FloorDiv
import PaperLib.RingTheory.MvPolynomial.PolymatroidalLowDegree

/-!
# Stability Indices of Squarefree Veronese Ideals

Over a field `k` and finite variable index set `V`, this module establishes the
Herzog–Rauf–Vlădoiu stability formulas for squarefree Veronese ideals
`MvPolynomial.squarefreeVeroneseIdeal V k d` (`I_{V, d}`). All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `MvPolynomial.idealOfVars_mem_squarefreeVeroneseIdeal_pow_associatedPrimes_iff`: for
  `2 ≤ d < Fintype.card V`, `idealOfVars V k ∈ (squarefreeVeroneseIdeal V k d ^ t).associatedPrimes`
  holds if and only if `1 ≤ t ∧ Fintype.card V - 1 ≤ t * (Fintype.card V - d)`.
* `MvPolynomial.depthStabilityIndex_squarefreeVeroneseIdeal`,
  `MvPolynomial.assStabilityIndex_squarefreeVeroneseIdeal`: for `2 ≤ d < Fintype.card V`, both
  `depthStabilityIndex (squarefreeVeroneseIdeal V k d)` and
  `assStabilityIndex (squarefreeVeroneseIdeal V k d)` equal
  `(Fintype.card V - 1) ⌈/⌉ (Fintype.card V - d)`.
* `MvPolynomial.depthStabilityIndex_squarefreeVeroneseIdeal_eq_ceil`,
  `MvPolynomial.assStabilityIndex_squarefreeVeroneseIdeal_eq_ceil`: semifield ceiling forms
  `⌈((Fintype.card V - 1 : ℕ) : K) / ((Fintype.card V - d : ℕ) : K)⌉₊`.
* `MvPolynomial.assStabilityIndex_squarefreeVeroneseIdeal_one`,
  `MvPolynomial.depthStabilityIndex_squarefreeVeroneseIdeal_one`,
  `MvPolynomial.squarefreeVeroneseIdeal_card_eq_prod_singleton`,
  `MvPolynomial.assStabilityIndex_squarefreeVeroneseIdeal_card`,
  `MvPolynomial.depthStabilityIndex_squarefreeVeroneseIdeal_card`: boundary cases `d = 1` and
  `d = Fintype.card V` (`assStabilityIndex = 1`, `depthStabilityIndex = 1`, and singleton ideal
  product factorization).
* `MvPolynomial.veroneseStability_witness_finFive_rat`: concrete witness on
  `squarefreeVeroneseIdeal (Fin 5) ℚ 3`.

## References

* J. Herzog and T. Hibi, *Monomial Ideals*, Graduate Texts in Mathematics 260, Springer, 2011,
  `doi:10.1007/978-0-85729-106-6`.
* W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, Cambridge University Press, 1998,
  `doi:10.1017/cbo9780511608681`.
* J. Herzog, A. Rauf, and M. Vlădoiu, *The stable set of associated prime ideals of a
  polymatroidal ideal*, J. Algebraic Combin. **37** (2013), 289–312,
  `doi:10.1007/s10801-012-0367-z`.
* J. Herzog and A. A. Qureshi, *Persistence and stability properties of powers of ideals*,
  J. Pure Appl. Algebra **219** (2015), 530–542, `doi:10.1016/j.jpaa.2014.05.011`.
* M. T. Keller, Y.-H. Shen, N. Streib, and S. J. Young, *On the Stanley depth of squarefree
  Veronese ideals*, J. Algebraic Combin. **33** (2011), 313–324,
  `doi:10.1007/s10801-010-0249-1`.

## Tags

MvPolynomial, squarefree Veronese ideal, stability index, associated primes, depth
-/

public section

universe v u

namespace MvPolynomial

section VeroneseStability

private lemma notMem_associatedPrimes_top {A : Type*} [CommRing A] (P : Ideal A) :
    P ∉ (⊤ : Ideal A).associatedPrimes := by
  rw [Ideal.ideal_associatedPrimes_eq_quotient, associatedPrimes.eq_empty_of_subsingleton]
  exact Set.notMem_empty P

private lemma card_subtype_ne_eq {V : Type*} [Fintype V] (i : V)
    [Fintype ↥({u : V | u ≠ i} : Set V)] :
    Fintype.card ↥({u : V | u ≠ i} : Set V) = Fintype.card V - 1 := by
  classical
  convert Fintype.card_subtype_compl (fun u : V ↦ u = i) using 2
  rw [Fintype.card_subtype_eq]

private lemma balancedExponent_exists {V : Type*} [Fintype V] {m b : ℕ}
    (hm : m ≤ Fintype.card V * b) :
    ∃ α : V →₀ ℕ, (∀ v : V, α v ≤ b) ∧ α.degree = m := by
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn0 | hn_pos
  · exact ⟨0, fun _ ↦ Nat.zero_le b, by simp [show m = 0 by simpa [hn0] using hm]⟩
  · let n := Fintype.card V
    let q := m / n
    let r := m % n
    let e : V ≃ Fin n := Fintype.equivFin V
    let f : Fin n → ℕ := fun i ↦ q + if i.1 < r then 1 else 0
    let α : V →₀ ℕ := Finsupp.equivFunOnFinite.symm (f ∘ e)
    have hmod : n * q + r = m := Nat.div_add_mod m n
    have hr_lt : r < n := Nat.mod_lt m hn_pos
    have hqb : q ≤ b := Nat.div_le_of_le_mul hm
    refine ⟨α, fun v ↦ ?_, ?_⟩
    · change f (e v) ≤ b
      dsimp only [f]
      split_ifs with hlt
      · have hq_lt : q < b := Nat.lt_of_not_ge fun hbq ↦ by
          have : n * b ≤ n * q := Nat.mul_le_mul_left n hbq
          have hnm : n * q + r ≤ n * b := hmod.symm ▸ hm
          omega
        omega
      · exact hqb.trans (by omega)
    · rw [Finsupp.degree_eq_sum]
      have hα_sum : ∑ v : V, α v = ∑ i : Fin n, f i := by
        simpa [α, Function.comp_apply] using Equiv.sum_comp e f
      have hfilt : Finset.univ.filter (fun i : Fin n ↦ i.1 < r) = Finset.Iio ⟨r, hr_lt⟩ := by
        ext i
        simp [Fin.lt_def]
      rw [hα_sum]
      simp only [f, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, Finset.sum_boole, hfilt, Fin.card_Iio, Nat.cast_id]
      exact hmod

private lemma sum_min_single_add_eq {V : Type*} [Fintype V] {α : V →₀ ℕ} {t : ℕ}
    (hα_le : ∀ v : V, α v ≤ t - 1) (ht1 : 1 ≤ t) (w : V) :
    ∑ v : V, min ((Finsupp.single w (1 : ℕ) + α) v) t = α.degree + 1 := by
  classical
  have hle_t : ∀ v : V, (Finsupp.single w (1 : ℕ) + α) v ≤ t := fun v ↦ by
    rw [Finsupp.add_apply]
    have hαv := hα_le v
    by_cases hvw : w = v <;> simp [hvw] <;> omega
  calc ∑ v : V, min ((Finsupp.single w (1 : ℕ) + α) v) t
      = ∑ v : V, (Finsupp.single w (1 : ℕ) + α) v :=
        Finset.sum_congr rfl fun v _ ↦ Nat.min_eq_left (hle_t v)
    _ = (Finsupp.single w (1 : ℕ) + α).degree := (Finsupp.degree_eq_sum _).symm
    _ = 1 + α.degree := by rw [map_add, Finsupp.degree_single]
    _ = α.degree + 1 := Nat.add_comm 1 _

private lemma one_le_ceilDiv_of_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 1 ≤ a ⌈/⌉ b := by
  rw [Nat.ceilDiv_eq_add_pred_div]
  exact Nat.div_pos (by omega) hb

private lemma idealOfVars_mem_stableAssociatedPrimes_squarefreeVeroneseIdeal
    {V : Type v} {k : Type u} [Field k] [Fintype V] {d : ℕ}
    (hd₁ : 1 ≤ d) (hd₂ : d < Fintype.card V) :
    idealOfVars V k ∈ stableAssociatedPrimes (squarefreeVeroneseIdeal V k d) := by
  let I := squarefreeVeroneseIdeal V k d
  have hfull := isFullSupported_squarefreeVeroneseIdeal (V := V) (R := k) hd₁ hd₂.le
  have hgcd := isGcdFree_squarefreeVeroneseIdeal (V := V) (R := k) hd₂
  have hne_top : I ≠ ⊤ := by
    intro htop
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    have hv := (isFullSupported_iff I).mp hfull v₀
    rw [htop, idealVarSupport_top] at hv
    exact Set.notMem_empty _ hv
  have hI_poly :=
    (isMatroidalIdeal_squarefreeVeroneseIdeal (V := V) (R := k) d).isPolymatroidalIdeal
  exact (hI_poly.idealOfVars_mem_stableAssociatedPrimes_iff_componentCount_eq_one
    hfull hgcd hne_top).mpr (linearRelationComponentCount_squarefreeVeroneseIdeal hd₁ hd₂)

/-- **Maximal-ideal associated-prime power criterion (`[HRV 5.7]`)**: over a field `k` and finite
variable set `V`, for `2 ≤ d < Fintype.card V`, `idealOfVars V k` is an associated prime of
`squarefreeVeroneseIdeal V k d ^ t` if and only if
`1 ≤ t ∧ Fintype.card V - 1 ≤ t * (Fintype.card V - d)`. -/
theorem idealOfVars_mem_squarefreeVeroneseIdeal_pow_associatedPrimes_iff
    {V : Type v} {k : Type u} [Field k] [Fintype V] {d t : ℕ}
    (hd₂ : 2 ≤ d) (hdn : d < Fintype.card V) :
    idealOfVars V k ∈ (squarefreeVeroneseIdeal V k d ^ t).associatedPrimes ↔
      1 ≤ t ∧ Fintype.card V - 1 ≤ t * (Fintype.card V - d) := by
  let n := Fintype.card V
  let I := squarefreeVeroneseIdeal V k d
  have hI_sq : IsSquarefreeMonomialIdeal I := isSquarefreeMonomialIdeal_squarefreeVeroneseIdeal d
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  constructor
  · intro hmem
    have ht1 : 1 ≤ t := Nat.pos_of_ne_zero fun ht0 ↦ by
      subst ht0
      rw [pow_zero, Ideal.one_eq_top] at hmem
      exact notMem_associatedPrimes_top _ hmem
    rw [← coordVarIdeal_univ k (ι := V),
      hI_sq.mem_associatedPrimes_coordVarIdeal_pow_iff t Set.univ, coordVarIdeal_univ] at hmem
    obtain ⟨α, hα_lt, hcol⟩ := hmem
    obtain ⟨v₀⟩ := hneV
    have hv₀_mem : X (R := k) v₀ ∈ (I ^ t).colon ({monomial α (1 : k)} : Set _) := by
      rw [hcol, idealOfVars]
      exact Ideal.subset_span ⟨v₀, rfl⟩
    rw [Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial, one_mul,
      monomial_mem_squarefreeVeroneseIdeal_pow_iff] at hv₀_mem
    have hdeg_le : ∑ v : V, min ((Finsupp.single v₀ (1 : ℕ) + α) v) t ≤ α.degree + 1 := by
      calc ∑ v : V, min ((Finsupp.single v₀ (1 : ℕ) + α) v) t
          ≤ ∑ v : V, (Finsupp.single v₀ (1 : ℕ) + α) v :=
            Finset.sum_le_sum fun v _ ↦ Nat.min_le_left _ _
        _ = (Finsupp.single v₀ (1 : ℕ) + α).degree := (Finsupp.degree_eq_sum _).symm
        _ = 1 + α.degree := by rw [map_add, Finsupp.degree_single]
        _ = α.degree + 1 := Nat.add_comm 1 _
    have hα_deg : α.degree ≤ t * n - n := by
      rw [Finsupp.degree_eq_sum]
      calc ∑ v : V, α v ≤ ∑ _v : V, (t - 1) :=
            Finset.sum_le_sum fun v _ ↦ by have := hα_lt v (Set.mem_univ v); omega
        _ = n * (t - 1) := by simp [n]
        _ = t * n - n := by rw [Nat.mul_sub_left_distrib, mul_one, mul_comm n t]
    have hdn_le : t * d ≤ t * n := Nat.mul_le_mul_left t hdn.le
    have h_le_n : n ≤ t * n := Nat.le_mul_of_pos_left n ht1
    refine ⟨ht1, ?_⟩
    rw [Nat.mul_sub_left_distrib t n d]
    omega
  · rintro ⟨ht1, hbound⟩
    have hm_le : t * d - 1 ≤ n * (t - 1) := by
      have hdn_le : t * d ≤ t * n := Nat.mul_le_mul_left t hdn.le
      have h_le_n : n ≤ t * n := Nat.le_mul_of_pos_left n ht1
      rw [Nat.mul_sub_left_distrib t n d] at hbound
      rw [Nat.mul_sub_left_distrib n t 1, mul_one, mul_comm n t]
      omega
    obtain ⟨α, hα_le, hα_deg⟩ := balancedExponent_exists (V := V) hm_le
    have hα_lt : ∀ v ∈ (Set.univ : Set V), α v < t := fun v _ ↦ by
      have := hα_le v
      omega
    have htd_pos : 0 < t * d := Nat.mul_pos ht1 (by omega)
    have hnot_mem : monomial α (1 : k) ∉ I ^ t := by
      rw [monomial_mem_squarefreeVeroneseIdeal_pow_iff]
      have hsum_eq : ∑ v : V, min (α v) t = α.degree := by
        rw [Finsupp.degree_eq_sum]
        exact Finset.sum_congr rfl fun v _ ↦ Nat.min_eq_left (by have := hα_le v; omega)
      rw [hsum_eq, hα_deg]
      omega
    have hcol : (I ^ t).colon ({monomial α (1 : k)} : Set _) = idealOfVars V k := by
      have hmon_col : IsMonomialIdeal ((I ^ t).colon ({monomial α (1 : k)} : Set _)) :=
        (hI_sq.isMonomialIdeal.pow t).isMonomialIdeal_colon_singleton_monomial α
      refine le_antisymm ?_ ?_
      · intro f hf
        rw [← coordVarIdeal_univ, mem_coordVarIdeal_iff]
        intro γ hγ
        have hγ_mem : monomial γ (1 : k) ∈ (I ^ t).colon ({monomial α (1 : k)} : Set _) :=
          hmon_col.mem_iff.mp hf γ hγ
        rw [Submodule.mem_colon_singleton, smul_eq_mul, monomial_mul_monomial, one_mul] at hγ_mem
        have hγ0 : γ ≠ 0 := fun h0 ↦ hnot_mem (by rwa [h0, zero_add] at hγ_mem)
        obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hγ0
        exact ⟨v, Set.mem_univ v, Finsupp.mem_support_iff.mp hv⟩
      · rw [idealOfVars, Ideal.span_le]
        rintro _ ⟨w, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial,
          one_mul, monomial_mem_squarefreeVeroneseIdeal_pow_iff,
          sum_min_single_add_eq hα_le ht1 w, hα_deg]
        omega
    rw [← coordVarIdeal_univ k (ι := V),
      hI_sq.mem_associatedPrimes_coordVarIdeal_pow_iff t Set.univ, coordVarIdeal_univ]
    exact ⟨α, hα_lt, hcol⟩

/-- **Depth stability index of squarefree Veronese ideals (`[HRV 5.7]`)**: over a field `k` and
finite variable set `V`, for `2 ≤ d < Fintype.card V`,
`depthStabilityIndex (squarefreeVeroneseIdeal V k d)` equals
`(Fintype.card V - 1) ⌈/⌉ (Fintype.card V - d)`. -/
theorem depthStabilityIndex_squarefreeVeroneseIdeal
    {V : Type v} {k : Type u} [Field k] [Fintype V] {d : ℕ}
    (hd₂ : 2 ≤ d) (hdn : d < Fintype.card V) :
    depthStabilityIndex (squarefreeVeroneseIdeal V k d) =
      (Fintype.card V - 1) ⌈/⌉ (Fintype.card V - d) := by
  let I := squarefreeVeroneseIdeal V k d
  have hI_poly :=
    (isMatroidalIdeal_squarefreeVeroneseIdeal (V := V) (R := k) d).isPolymatroidalIdeal
  have hmem := idealOfVars_mem_stableAssociatedPrimes_squarefreeVeroneseIdeal (V := V) (k := k)
    (by omega) hdn
  rw [depthStabilityIndex_eq_sInf_idealOfVars_mem hI_poly.isMonomialIdeal
    hI_poly.depth_idealOfVars_quotient_pow_antitone hmem]
  have hpos : 0 < Fintype.card V - d := by omega
  have h1 : 1 ≤ (Fintype.card V - 1) ⌈/⌉ (Fintype.card V - d) :=
    one_le_ceilDiv_of_pos (by omega) hpos
  have hset : {t : ℕ | 1 ≤ t ∧ idealOfVars V k ∈ (I ^ t).associatedPrimes} =
      {t : ℕ | (Fintype.card V - 1) ⌈/⌉ (Fintype.card V - d) ≤ t} := by
    ext t
    simp only [Set.mem_ofPred_eq]
    rw [idealOfVars_mem_squarefreeVeroneseIdeal_pow_associatedPrimes_iff hd₂ hdn]
    constructor
    · rintro ⟨_, _, hmul⟩
      rw [mul_comm] at hmul
      exact (ceilDiv_le_iff_le_mul hpos).mpr hmul
    · intro hle
      refine ⟨h1.trans hle, h1.trans hle, ?_⟩
      rw [mul_comm]
      exact (ceilDiv_le_iff_le_mul hpos).mp hle
  rw [hset]
  let k₀ := (Fintype.card V - 1) ⌈/⌉ (Fintype.card V - d)
  have hk₀_mem : k₀ ∈ {t : ℕ | k₀ ≤ t} := Set.mem_ofPred_eq.mpr le_rfl
  exact le_antisymm (Nat.sInf_le hk₀_mem) (le_csInf ⟨k₀, hk₀_mem⟩ fun _ h ↦ h)

/-- **Associated-prime stability index of squarefree Veronese ideals (`[HRV 5.7]`)**: over a field
`k` and finite variable set `V`, for `2 ≤ d < Fintype.card V`,
`assStabilityIndex (squarefreeVeroneseIdeal V k d) = (Fintype.card V - 1) ⌈/⌉ (Fintype.card V - d)`.
-/
theorem assStabilityIndex_squarefreeVeroneseIdeal
    {V : Type v} {k : Type u} [Field k] [Fintype V] {d : ℕ}
    (hd₂ : 2 ≤ d) (hdn : d < Fintype.card V) :
    assStabilityIndex (squarefreeVeroneseIdeal V k d) =
      (Fintype.card V - 1) ⌈/⌉ (Fintype.card V - d) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd₂
  induction m generalizing V with
  | zero =>
    have hI_mat := isMatroidalIdeal_squarefreeVeroneseIdeal (V := V) (R := k) 2
    have hfull := isFullSupported_squarefreeVeroneseIdeal (V := V) (R := k) (by omega) hdn.le
    have hne_bot : squarefreeVeroneseIdeal V k 2 ≠ ⊥ := by
      rw [ne_eq, squarefreeVeroneseIdeal_eq_bot_iff]
      omega
    have hd2 : IsGeneratedInSingleDegree (squarefreeVeroneseIdeal V k 2) 2 := by
      rw [squarefreeVeroneseIdeal_def]
      exact isGeneratedInSingleDegree_veroneseTypeIdeal 2 _
    have hmem := idealOfVars_mem_stableAssociatedPrimes_squarefreeVeroneseIdeal (V := V) (k := k)
      (by omega) hdn
    rw [zero_add, hI_mat.assStabilityIndex_eq_two_of_deg_two_of_mem hfull hne_bot hd2 hmem]
    have hpos : 0 < Fintype.card V - 2 := by omega
    refine (le_antisymm ((ceilDiv_le_iff_le_mul hpos).mpr (by omega)) ?_).symm
    rw [Nat.ceilDiv_eq_add_pred_div]
    exact Nat.le_div_iff_mul_le hpos |>.mpr (by omega)
  | succ m ih =>
    classical
    let d := m + 3
    let I := squarefreeVeroneseIdeal V k d
    let n := Fintype.card V
    let k₀ := (n - 1) ⌈/⌉ (n - d)
    have hd₂' : 2 ≤ d := by omega
    have hdn' : d < n := hdn
    have hpos : 0 < n - d := by omega
    have hk₀_pos : 1 ≤ k₀ := one_le_ceilDiv_of_pos (by omega) hpos
    have hI_poly : IsPolymatroidalIdeal I :=
      (isMatroidalIdeal_squarefreeVeroneseIdeal (V := V) (R := k) d).isPolymatroidalIdeal
    have hmem_st := idealOfVars_mem_stableAssociatedPrimes_squarefreeVeroneseIdeal (V := V) (k := k)
      (by omega) hdn'
    have h_low : k₀ ≤ assStabilityIndex I := by
      have hk₀_eq : k₀ = depthStabilityIndex I :=
        (depthStabilityIndex_squarefreeVeroneseIdeal (V := V) (k := k) hd₂' hdn').symm
      rw [hk₀_eq]
      exact hI_poly.depthStabilityIndex_le_assStabilityIndex_of_idealOfVars_mem hmem_st
    have hmax_k₀ : idealOfVars V k ∈ (I ^ k₀).associatedPrimes := by
      rw [idealOfVars_mem_squarefreeVeroneseIdeal_pow_associatedPrimes_iff hd₂' hdn']
      refine ⟨hk₀_pos, ?_⟩
      rw [mul_comm]
      exact (ceilDiv_le_iff_le_mul hpos).mp le_rfl
    have h_high : assStabilityIndex I ≤ k₀ := by
      refine assStabilityIndex_le_of_forall hk₀_pos fun t ht ↦ ?_
      refine Set.Subset.antisymm (fun P hPt ↦ ?_) (hI_poly.associatedPrimes_pow_mono ht)
      by_cases hPmax : P = idealOfVars V k
      · exact hPmax ▸ hmax_k₀
      · have hI_t_mon := (hI_poly.pow t).isMonomialIdeal
        have hI_k₀_mon := (hI_poly.pow k₀).isMonomialIdeal
        obtain ⟨i, Q, hQ, rfl⟩ :=
          hI_t_mon.mem_associatedPrimes_ne_idealOfVars_iff.mp ⟨hPt, hPmax⟩
        rw [monomialLocalization_pow,
          monomialLocalization_squarefreeVeroneseIdeal_ne hdn'.le i] at hQ
        let W := ↥({u : V | u ≠ i} : Set V)
        have hcardW : Fintype.card W = n - 1 := card_subtype_ne_eq i
        have hdn_W : m + 2 < Fintype.card W := by rw [hcardW]; omega
        let J : Ideal (MvPolynomial W k) := squarefreeVeroneseIdeal W k (m + 2)
        have hJ_poly : IsPolymatroidalIdeal J :=
          (isMatroidalIdeal_squarefreeVeroneseIdeal (V := W) (R := k) (m + 2)).isPolymatroidalIdeal
        have hJ_le_k₀ : assStabilityIndex J ≤ k₀ := by
          rw [ih (by omega) hdn_W, hcardW, show n - 1 - (m + 2) = n - d by omega,
            ceilDiv_le_iff_le_mul hpos]
          have hk₀_mul : n - 1 ≤ (n - d) * k₀ := (ceilDiv_le_iff_le_mul hpos).mp le_rfl
          omega
        have hJ_eq := associatedPrimes_pow_eq_of_assStabilityIndex_le hJ_poly.exists_assStability
          (hJ_le_k₀.trans ht)
        have hJ_eq' := associatedPrimes_pow_eq_of_assStabilityIndex_le hJ_poly.exists_assStability
          hJ_le_k₀
        change Q ∈ (J ^ t).associatedPrimes at hQ
        rw [hJ_eq, ← hJ_eq'] at hQ
        have hQ_k₀ : Q ∈ (squarefreeVeroneseIdeal W k (d - 1) ^ k₀).associatedPrimes := hQ
        rw [← monomialLocalization_squarefreeVeroneseIdeal_ne hdn'.le i,
          ← monomialLocalization_pow] at hQ_k₀
        exact (hI_k₀_mon.mem_associatedPrimes_ne_idealOfVars_iff.mpr ⟨i, Q, hQ_k₀, rfl⟩).1
    exact le_antisymm h_high h_low

/-- Semifield ceiling form of `depthStabilityIndex_squarefreeVeroneseIdeal` (`[HRV 5.7]`): for any
linearly ordered semifield `K` with `FloorSemiring K` and `2 ≤ d < Fintype.card V`,
`depthStabilityIndex (squarefreeVeroneseIdeal V k d)` equals
`⌈((Fintype.card V - 1 : ℕ) : K) / ((Fintype.card V - d : ℕ) : K)⌉₊`. -/
theorem depthStabilityIndex_squarefreeVeroneseIdeal_eq_ceil
    {V : Type v} {k : Type u} (K : Type*) [Field k] [Fintype V]
    [Semifield K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
    {d : ℕ} (hd₂ : 2 ≤ d) (hdn : d < Fintype.card V) :
    depthStabilityIndex (squarefreeVeroneseIdeal V k d) =
      ⌈((Fintype.card V - 1 : ℕ) : K) / ((Fintype.card V - d : ℕ) : K)⌉₊ := by
  rw [depthStabilityIndex_squarefreeVeroneseIdeal hd₂ hdn, Nat.ceil_div_eq_ceilDiv]

/-- Semifield ceiling form of `assStabilityIndex_squarefreeVeroneseIdeal` (`[HRV 5.7]`): for any
linearly ordered semifield `K` with `FloorSemiring K` and `2 ≤ d < Fintype.card V`,
`assStabilityIndex (squarefreeVeroneseIdeal V k d)` equals
`⌈((Fintype.card V - 1 : ℕ) : K) / ((Fintype.card V - d : ℕ) : K)⌉₊`. -/
theorem assStabilityIndex_squarefreeVeroneseIdeal_eq_ceil
    {V : Type v} {k : Type u} (K : Type*) [Field k] [Fintype V]
    [Semifield K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
    {d : ℕ} (hd₂ : 2 ≤ d) (hdn : d < Fintype.card V) :
    assStabilityIndex (squarefreeVeroneseIdeal V k d) =
      ⌈((Fintype.card V - 1 : ℕ) : K) / ((Fintype.card V - d : ℕ) : K)⌉₊ := by
  rw [assStabilityIndex_squarefreeVeroneseIdeal hd₂ hdn, Nat.ceil_div_eq_ceilDiv]

/-- Boundary case `d = 1`: `assStabilityIndex (squarefreeVeroneseIdeal V k 1) = 1`. -/
theorem assStabilityIndex_squarefreeVeroneseIdeal_one
    {V : Type v} {k : Type u} [Field k] [Finite V] :
    assStabilityIndex (squarefreeVeroneseIdeal V k 1) = 1 := by
  rw [squarefreeVeroneseIdeal_def]
  exact (isGeneratedInSingleDegree_veroneseTypeIdeal 1 _).assStabilityIndex_eq_one

/-- Boundary case `d = 1`: `depthStabilityIndex (squarefreeVeroneseIdeal V k 1) = 1`. -/
theorem depthStabilityIndex_squarefreeVeroneseIdeal_one
    {V : Type v} {k : Type u} [Field k] [Finite V] :
    depthStabilityIndex (squarefreeVeroneseIdeal V k 1) = 1 := by
  rw [squarefreeVeroneseIdeal_def]
  exact (isGeneratedInSingleDegree_veroneseTypeIdeal 1 _).depthStabilityIndex_eq_one

/-- Boundary factorization `d = Fintype.card V`: `squarefreeVeroneseIdeal V R (Fintype.card V)`
equals the product of singleton coordinate variable ideals over any `Fin (Fintype.card V) ≃ V`. -/
theorem squarefreeVeroneseIdeal_card_eq_prod_singleton
    {V R : Type*} [CommSemiring R] [Nontrivial R] [Fintype V]
    (e : Fin (Fintype.card V) ≃ V) :
    squarefreeVeroneseIdeal V R (Fintype.card V) =
      ∏ a : Fin (Fintype.card V), coordVarIdeal R ({e a} : Set V) := by
  classical
  let S : Fin (Fintype.card V) → Set V := fun a ↦ {e a}
  have hdisj : Pairwise fun a b ↦ Disjoint (S a) (S b) := fun a b hne ↦
    Set.disjoint_singleton.mpr fun h ↦ hne (e.injective h)
  have hpow : (∏ a : Fin (Fintype.card V), coordVarIdeal R (S a)) =
      ∏ a : Fin (Fintype.card V), (coordVarIdeal R (S a)) ^ 1 :=
    Finset.prod_congr rfl fun _ _ ↦ (pow_one _).symm
  have hmon_rhs : IsMonomialIdeal (∏ a : Fin (Fintype.card V), coordVarIdeal R (S a)) := by
    rw [hpow, prod_coordVarIdeal_pow_eq_iInf S hdisj Finset.univ 1]
    simp only [Finset.mem_univ, iInf_pos, pow_one]
    exact isMonomialIdeal_iInf fun a ↦ isMonomialIdeal_coordVarIdeal R (S a)
  refine ((isMatroidalIdeal_squarefreeVeroneseIdeal (V := V) (R := R)
    (Fintype.card V)).isPolymatroidalIdeal.isMonomialIdeal.ext_iff hmon_rhs).mpr fun β ↦ ?_
  rw [squarefreeVeroneseIdeal_def, monomial_mem_veroneseTypeIdeal_iff,
    hpow, prod_coordVarIdeal_pow_eq_iInf S hdisj Finset.univ 1]
  simp only [Finset.mem_univ, iInf_pos, pow_one, Ideal.mem_iInf, mem_coordVarIdeal_monomial_one_iff]
  constructor
  · intro hcard a
    refine ⟨e a, rfl, ?_⟩
    by_contra! hlt
    have hnot : e a ∉ β.support := Finsupp.notMem_support_iff.mpr (by omega)
    have hle : ∑ v ∈ β.support, min (β v) 1 ≤ (Finset.univ.erase (e a)).card := by
      calc ∑ v ∈ β.support, min (β v) 1
          ≤ ∑ _v ∈ β.support, 1 := Finset.sum_le_sum fun _ _ ↦ Nat.min_le_right _ _
        _ = β.support.card := by simp
        _ ≤ (Finset.univ.erase (e a)).card :=
            Finset.card_le_card (Finset.subset_erase.mpr ⟨Finset.subset_univ _, hnot⟩)
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hle
    have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨e a⟩
    omega
  · intro hall
    have hsupp : β.support = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro v
      obtain ⟨w, hw, hw1⟩ := hall (e.symm v)
      rw [Set.mem_singleton_iff, Equiv.apply_symm_apply] at hw
      exact Finsupp.mem_support_iff.mpr (by rw [← hw]; omega)
    rw [hsupp]
    calc Fintype.card V = ∑ _v : V, 1 := by simp
      _ ≤ ∑ v : V, min (β v) 1 := Finset.sum_le_sum fun v _ ↦ by
          have hv := Finsupp.mem_support_iff.mp (hsupp ▸ Finset.mem_univ v)
          exact le_min (Nat.pos_of_ne_zero hv) le_rfl

/-- Boundary case `d = Fintype.card V`:
`assStabilityIndex (squarefreeVeroneseIdeal V k (Fintype.card V)) = 1`. -/
theorem assStabilityIndex_squarefreeVeroneseIdeal_card
    {V : Type v} {k : Type u} [Field k] [Fintype V] :
    assStabilityIndex (squarefreeVeroneseIdeal V k (Fintype.card V)) = 1 := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  rw [squarefreeVeroneseIdeal_card_eq_prod_singleton e]
  exact assStabilityIndex_prod_coordVarIdeal_eq_one (fun a ↦ {e a})
    (fun a b hne ↦ Set.disjoint_singleton.mpr fun h ↦ hne (e.injective h))
    fun a ↦ ⟨e a, rfl⟩

/-- Boundary case `d = Fintype.card V`:
`depthStabilityIndex (squarefreeVeroneseIdeal V k (Fintype.card V)) = 1`. -/
theorem depthStabilityIndex_squarefreeVeroneseIdeal_card
    {V : Type v} {k : Type u} [Field k] [Fintype V] :
    depthStabilityIndex (squarefreeVeroneseIdeal V k (Fintype.card V)) = 1 := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  rw [squarefreeVeroneseIdeal_card_eq_prod_singleton e]
  exact depthStabilityIndex_prod_coordVarIdeal_eq_one (fun a ↦ {e a})
    (fun a b hne ↦ Set.disjoint_singleton.mpr fun h ↦ hne (e.injective h))
    fun a ↦ ⟨e a, rfl⟩

end VeroneseStability

section Witness

/-- Concrete witness on `I := squarefreeVeroneseIdeal (Fin 5) ℚ 3`: `assStabilityIndex I = 2`,
`depthStabilityIndex I = 2`, `idealOfVars (Fin 5) ℚ ∉ I.associatedPrimes`, and
`idealOfVars (Fin 5) ℚ ∈ (I ^ 2).associatedPrimes`. -/
theorem veroneseStability_witness_finFive_rat :
    let I := squarefreeVeroneseIdeal (Fin 5) ℚ 3
    assStabilityIndex I = 2 ∧
      depthStabilityIndex I = 2 ∧
      idealOfVars (Fin 5) ℚ ∉ I.associatedPrimes ∧
      idealOfVars (Fin 5) ℚ ∈ (I ^ 2).associatedPrimes := by
  intro I
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [I]
    rw [assStabilityIndex_squarefreeVeroneseIdeal (by decide) (by decide)]
    decide
  · dsimp only [I]
    rw [depthStabilityIndex_squarefreeVeroneseIdeal (by decide) (by decide)]
    decide
  · dsimp only [I]
    rw [← pow_one (squarefreeVeroneseIdeal (Fin 5) ℚ 3),
      idealOfVars_mem_squarefreeVeroneseIdeal_pow_associatedPrimes_iff (by decide) (by decide)]
    decide
  · dsimp only [I]
    rw [idealOfVars_mem_squarefreeVeroneseIdeal_pow_associatedPrimes_iff (by decide) (by decide)]
    decide

end Witness

end MvPolynomial

