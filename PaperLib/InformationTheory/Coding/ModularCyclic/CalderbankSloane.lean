module

public import PaperLib.InformationTheory.Coding.ModularCyclic.HenselianLift

import TauCeti.RingTheory.Polynomial.Factors

/-!
# Calderbank--Sloane Ideal Structure of Simple-Root Modular Cyclic Codes

Single-generator filtration theorem, existence and uniqueness of Calderbank--Sloane divisor
chains, and principal ideal ring structure for
`(ZMod (p ^ k))[X] ⧸ Ideal.span {X ^ n - 1}` when `p` is prime, `k, n ≥ 1`, and
`Nat.Coprime n p`.

## Main declarations

* `ModularCyclic.IsCalderbankSloaneChain`, `ModularCyclic.calderbankSloaneGen`,
  `ModularCyclic.calderbankSloane_span_eq_singleton`,
   `ModularCyclic.existsUnique_calderbankSloaneChain`,
  `ModularCyclic.isPrincipalIdealRing_zmodPrimePowQuotXPowSubOne`.
-/

@[expose] public section

open Finset Polynomial

namespace ModularCyclic

section CalderbankSloane

/-- A **Calderbank--Sloane divisor chain** of length `k` for `X ^ n - 1` over `ZMod (p ^ k)` is
a tuple `f : Fin k → (ZMod (p ^ k))[X]` of monic divisors of `X ^ n - 1` satisfying
`f j ∣ f i` whenever `i ≤ j`. -/
def IsCalderbankSloaneChain (p k n : ℕ) (f : Fin k → (ZMod (p ^ k))[X]) : Prop :=
  (∀ j, (f j).Monic ∧ f j ∣ X ^ n - 1) ∧ ∀ i j : Fin k, i ≤ j → f j ∣ f i

/-- Unfolding `ModularCyclic.IsCalderbankSloaneChain`. -/
@[simp, grind =]
theorem isCalderbankSloaneChain_iff (p k n : ℕ) (f : Fin k → (ZMod (p ^ k))[X]) :
    IsCalderbankSloaneChain p k n f ↔
      (∀ j, (f j).Monic ∧ f j ∣ X ^ n - 1) ∧ ∀ i j : Fin k, i ≤ j → f j ∣ f i :=
  Iff.rfl

/-- The canonical Calderbank--Sloane single generator `∑ j : Fin k, p ^ j * f j`. -/
noncomputable def calderbankSloaneGen (p k : ℕ) (f : Fin k → (ZMod (p ^ k))[X]) :
    (ZMod (p ^ k))[X] :=
  ∑ j : Fin k, (p : (ZMod (p ^ k))[X]) ^ j.val * f j

/-- Defining equation for `ModularCyclic.calderbankSloaneGen`. -/
theorem calderbankSloaneGen_def (p k : ℕ) (f : Fin k → (ZMod (p ^ k))[X]) :
    calderbankSloaneGen p k f = ∑ j : Fin k, (p : (ZMod (p ^ k))[X]) ^ j.val * f j := rfl

/-- Specialization of `ModularCyclic.calderbankSloaneGen` to `k = 2`. -/
@[simp, grind =]
theorem calderbankSloaneGen_two (p : ℕ) (f : Fin 2 → (ZMod (p ^ 2))[X]) :
    calderbankSloaneGen p 2 f = f 0 + (p : (ZMod (p ^ 2))[X]) * f 1 := by
  simp [calderbankSloaneGen_def, Fin.sum_univ_two]

private lemma monic_X_pow_sub_one_ring {R : Type*} [Ring R] (n : ℕ) [NeZero n] :
    (X ^ n - 1 : R[X]).Monic := by
  simpa only [C_1] using monic_X_pow_sub_C (1 : R) (NeZero.ne n)

private lemma zmodPrimePow_p_pow_self (p k : ℕ) :
    ((p : (ZMod (p ^ k))[X]) ^ k) = 0 := by
  rw [← C_eq_natCast, ← map_pow, ← Nat.cast_pow, ZMod.natCast_self, map_zero]

private lemma calderbankSloane_local_unit {p k n : ℕ} [Fact p.Prime] [NeZero k] [NeZero n]
    (hnp : Nat.Coprime n p) {q : (ZMod (p ^ k))[X]} (hqm : q.Monic) (hqd : q ∣ X ^ n - 1)
    (hq0_irr : Irreducible (zmodPolyModP p k q))
    {f : Fin k → (ZMod (p ^ k))[X]} (hf : IsCalderbankSloaneChain p k n f)
    {j₀ : Fin k} (hj₀ : ¬ q ∣ f j₀) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {q})
      (∑ m : Fin k with j₀ ≤ m, (p : (ZMod (p ^ k))[X]) ^ (m.val - j₀.val) * f m)) := by
  set S : (ZMod (p ^ k))[X] :=
    ∑ m : Fin k with j₀ ≤ m, (p : (ZMod (p ^ k))[X]) ^ (m.val - j₀.val) * f m
  have hsplit : S = f j₀ +
      ∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ j₀ < m),
        (p : (ZMod (p ^ k))[X]) ^ (m.val - j₀.val) * f m := by
    dsimp [S]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)]
    simp only [Nat.sub_self, pow_zero, one_mul]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext m
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hne, hle⟩ ↦ lt_of_le_of_ne hle (Ne.symm hne), fun hlt ↦ ⟨hlt.ne', hlt.le⟩⟩
  have hnil : IsNilpotent (Ideal.Quotient.mk (Ideal.span {q})
      (∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ j₀ < m),
        (p : (ZMod (p ^ k))[X]) ^ (m.val - j₀.val) * f m)) := by
    refine ⟨k, ?_⟩
    rw [← map_pow]
    have hpow : (∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ j₀ < m),
        (p : (ZMod (p ^ k))[X]) ^ (m.val - j₀.val) * f m) ^ k = 0 := by
      have hdiv : (p : (ZMod (p ^ k))[X]) ∣
          ∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ j₀ < m),
            (p : (ZMod (p ^ k))[X]) ^ (m.val - j₀.val) * f m := by
        refine Finset.dvd_sum fun m hm ↦ ?_
        have hpos : 0 < m.val - j₀.val := Nat.sub_pos_of_lt (Finset.mem_filter.mp hm).2
        refine dvd_mul_of_dvd_left ?_ _
        rw [← Nat.succ_pred_eq_of_pos hpos, pow_succ']
        exact dvd_mul_right _ _
      obtain ⟨w, hw⟩ := hdiv
      rw [hw, mul_pow, zmodPrimePow_p_pow_self, zero_mul]
    rw [hpow, map_zero]
  have hcop : IsCoprime q (f j₀) := by
    rw [isCoprime_zmodPrimePow_iff hqm]
    refine hq0_irr.coprime_iff_not_dvd.mpr fun hdiv ↦ hj₀ ?_
    exact (dvd_iff_zmodPolyModP_dvd (p := p) (k := k) (n := n) hnp hqm hqd
      (hf.1 j₀).1 (hf.1 j₀).2).mpr hdiv
  have hunit_f : IsUnit (Ideal.Quotient.mk (Ideal.span {q}) (f j₀)) := by
    obtain ⟨u, v, huv⟩ := hcop
    refine isUnit_iff_exists_inv'.mpr ⟨Ideal.Quotient.mk (Ideal.span {q}) v, ?_⟩
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {q})), Ideal.Quotient.eq,
      Ideal.mem_span_singleton]
    exact ⟨-u, by linear_combination huv⟩
  rw [hsplit, map_add, add_comm]
  exact hnil.isUnit_add_right_of_commute hunit_f (Commute.all _ _)

private lemma calderbankSloane_local_gen {p k n : ℕ} [Fact p.Prime] [NeZero k] [NeZero n]
    (hnp : Nat.Coprime n p) {q : (ZMod (p ^ k))[X]} (hqm : q.Monic) (hqd : q ∣ X ^ n - 1)
    (hq0_irr : Irreducible (zmodPolyModP p k q))
    {f : Fin k → (ZMod (p ^ k))[X]} (hf : IsCalderbankSloaneChain p k n f) (j : Fin k) :
    Ideal.Quotient.mk (Ideal.span {q}) ((p : (ZMod (p ^ k))[X]) ^ j.val * f j) ∈
      Ideal.span {Ideal.Quotient.mk (Ideal.span {q}) (calderbankSloaneGen p k f)} := by
  classical
  let π := Ideal.Quotient.mk (Ideal.span {q})
  by_cases hjq : q ∣ f j
  · have h0 : π ((p : (ZMod (p ^ k))[X]) ^ j.val * f j) = 0 := by
      rw [map_mul, (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hjq)),
        mul_zero]
    rw [h0]
    exact Ideal.zero_mem _
  · let P : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ ¬ q ∣ f i)
    have hjP : j ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjq⟩
    let j₀ : Fin k := P.min' ⟨j, hjP⟩
    have hj₀_mem : j₀ ∈ P := Finset.min'_mem P ⟨j, hjP⟩
    have hj₀_not : ¬ q ∣ f j₀ := (Finset.mem_filter.mp hj₀_mem).2
    have hj₀_le : j₀ ≤ j := Finset.min'_le P j hjP
    have hlt_dvd : ∀ i : Fin k, i < j₀ → q ∣ f i := fun i hi ↦ by
      by_contra hnot
      exact absurd (Finset.min'_le P i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩))
        (not_le.mpr hi)
    have hF_eq : π (calderbankSloaneGen p k f) =
        π ((p : (ZMod (p ^ k))[X]) ^ j₀.val) *
          π (∑ m : Fin k with j₀ ≤ m, (p : (ZMod (p ^ k))[X]) ^ (m.val - j₀.val) * f m) := by
      rw [← map_mul]
      apply Ideal.Quotient.eq.mpr
      have hdiff : calderbankSloaneGen p k f - (p : (ZMod (p ^ k))[X]) ^ j₀.val *
          ∑ m : Fin k with j₀ ≤ m, (p : (ZMod (p ^ k))[X]) ^ (m.val - j₀.val) * f m =
          ∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ m < j₀),
            (p : (ZMod (p ^ k))[X]) ^ m.val * f m := by
        rw [calderbankSloaneGen, Finset.mul_sum]
        have hsum_part : (∑ m : Fin k, (p : (ZMod (p ^ k))[X]) ^ m.val * f m) =
            (∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ m < j₀),
              (p : (ZMod (p ^ k))[X]) ^ m.val * f m) +
            ∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ j₀ ≤ m),
              (p : (ZMod (p ^ k))[X]) ^ m.val * f m := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin k ↦ m < j₀)]
          congr 2; ext m; simp [not_lt]
        rw [hsum_part]
        have hge : (∑ m : Fin k with j₀ ≤ m,
            (p : (ZMod (p ^ k))[X]) ^ j₀.val *
              ((p : (ZMod (p ^ k))[X]) ^ (m.val - j₀.val) * f m)) =
            ∑ m : Fin k with j₀ ≤ m, (p : (ZMod (p ^ k))[X]) ^ m.val * f m := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hle : j₀.val ≤ m.val := (Finset.mem_filter.mp hm).2
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hle]
        rw [hge, add_sub_cancel_right]
      rw [hdiff, Ideal.mem_span_singleton]
      refine Finset.dvd_sum fun m hm ↦ ?_
      exact dvd_mul_of_dvd_right (hlt_dvd m (Finset.mem_filter.mp hm).2) _
    have hu := calderbankSloane_local_unit hnp hqm hqd hq0_irr hf hj₀_not
    rw [Ideal.mem_span_singleton]
    obtain ⟨u, hu_eq⟩ := hu
    refine ⟨π ((p : (ZMod (p ^ k))[X]) ^ (j.val - j₀.val) * f j) * (u⁻¹ : _), ?_⟩
    calc π ((p : (ZMod (p ^ k))[X]) ^ j.val * f j)
        = π ((p : (ZMod (p ^ k))[X]) ^ j₀.val) *
            π ((p : (ZMod (p ^ k))[X]) ^ (j.val - j₀.val) * f j) := by
          rw [← map_mul, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hj₀_le]
      _ = (π ((p : (ZMod (p ^ k))[X]) ^ j₀.val) * ↑u) *
            (π ((p : (ZMod (p ^ k))[X]) ^ (j.val - j₀.val) * f j) * (↑u⁻¹ : _)) := by
          rw [mul_right_comm (π _), ← mul_assoc (π _), mul_assoc (π _ * π _),
            Units.inv_mul, mul_one]
      _ = π (calderbankSloaneGen p k f) *
            (π ((p : (ZMod (p ^ k))[X]) ^ (j.val - j₀.val) * f j) * (↑u⁻¹ : _)) := by
          rw [hF_eq, hu_eq]

/-- For a Calderbank--Sloane chain `f`, the ideal generated by `{p ^ j * f j | j : Fin k}` in
`(ZMod (p ^ k))[X] ⧸ Ideal.span {X ^ n - 1}` is principal, generated by
`calderbankSloaneGen p k f = ∑ j, p ^ j * f j`. -/
theorem calderbankSloane_span_eq_singleton {p k n : ℕ} [Fact p.Prime] [NeZero k] [NeZero n]
    (hnp : Nat.Coprime n p) {f : Fin k → (ZMod (p ^ k))[X]}
    (hf : IsCalderbankSloaneChain p k n f) :
    Ideal.span (Set.range fun j : Fin k ↦
        Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ k))[X]))
          ((p : (ZMod (p ^ k))[X]) ^ j.val * f j)) =
      Ideal.span {(Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ k))[X]))
        (calderbankSloaneGen p k f) :
          (ZMod (p ^ k))[X] ⧸ Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ k))[X]))} := by
  classical
  let I_Xn : Ideal (ZMod (p ^ k))[X] := Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ k))[X])
  let π : (ZMod (p ^ k))[X] →+* ((ZMod (p ^ k))[X] ⧸ I_Xn) := Ideal.Quotient.mk I_Xn
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    let Xn₀ : (ZMod p)[X] := X ^ n - 1
    have hsep : Xn₀.Separable := separable_X_pow_sub_one_zmodP hnp
    have hsq : Squarefree Xn₀ := hsep.squarefree
    have hXn₀_ne : Xn₀ ≠ 0 := hsq.ne_zero
    have : Finite Xn₀.Factors := Polynomial.Factors.finite hXn₀_ne
    let _ : Fintype Xn₀.Factors := Fintype.ofFinite _
    let equiv := monicDivisorXPowSubOneEquiv p k n hnp
    let q : Xn₀.Factors → (ZMod (p ^ k))[X] := fun r ↦
      (equiv.symm ⟨(r : (ZMod p)[X]), r.monic, r.dvd⟩).1
    have hqm : ∀ r : Xn₀.Factors, (q r).Monic := fun r ↦
      (equiv.symm ⟨(r : (ZMod p)[X]), r.monic, r.dvd⟩).2.1
    have hqd : ∀ r : Xn₀.Factors, q r ∣ X ^ n - 1 := fun r ↦
      (equiv.symm ⟨(r : (ZMod p)[X]), r.monic, r.dvd⟩).2.2
    have hq_map : ∀ r : Xn₀.Factors, zmodPolyModP p k (q r) = (r : (ZMod p)[X]) := fun r ↦
      zmodPolyModP_monicDivisorXPowSubOneEquiv_symm p k n hnp _
    have hq_irr : ∀ r : Xn₀.Factors, Irreducible (zmodPolyModP p k (q r)) := fun r ↦ by
      rw [hq_map]; exact r.irreducible
    have hq_cop : Pairwise (fun r₁ r₂ : Xn₀.Factors ↦ IsCoprime (q r₁) (q r₂)) := by
      intro r₁ r₂ hne
      rw [isCoprime_zmodPrimePow_iff (hqm r₁), hq_map, hq_map]
      exact Polynomial.Factors.isCoprime hne
    have hprod_eq : (∏ r : Xn₀.Factors, q r) = X ^ n - 1 := by
      have hprod_mon : (∏ r : Xn₀.Factors, q r).Monic :=
        monic_prod_of_monic _ _ fun r _ ↦ hqm r
      have hprod_dvd : (∏ r : Xn₀.Factors, q r) ∣ X ^ n - 1 :=
        Fintype.prod_dvd_of_coprime hq_cop hqd
      have hprod_map : zmodPolyModP p k (∏ r : Xn₀.Factors, q r) = Xn₀ := by
        rw [map_prod]
        simp_rw [hq_map]
        exact eq_of_monic_of_associated (monic_prod_of_monic _ _ fun r _ ↦ r.monic)
          (monic_X_pow_sub_one_ring n) (Polynomial.Factors.associated_prod hsq)
      have hu := existsUnique_monic_dvd_X_pow_sub_one_lift (p := p) (k := k) (n := n) hnp
        Xn₀ (monic_X_pow_sub_one_ring n) dvd_rfl
      exact hu.unique ⟨hprod_mon, hprod_dvd, hprod_map⟩
        ⟨monic_X_pow_sub_one_ring n, dvd_rfl, zmodPolyModP_X_pow_sub_one p k n⟩
    have hI_cop : Pairwise (fun r₁ r₂ : Xn₀.Factors ↦
        IsCoprime (Ideal.span {q r₁}) (Ideal.span {q r₂})) :=
      fun _ _ hne ↦ (Ideal.isCoprime_span_singleton_iff _ _).mpr (hq_cop hne)
    have hI_inf : I_Xn = ⨅ r : Xn₀.Factors, Ideal.span {q r} := by
      rw [Ideal.iInf_span_singleton hq_cop]
      exact congrArg (fun g ↦ Ideal.span ({g} : Set (ZMod (p ^ k))[X])) hprod_eq.symm
    have hloc_all : ∀ r : Xn₀.Factors, ∃ c : (ZMod (p ^ k))[X],
        Ideal.Quotient.mk (Ideal.span {q r}) ((p : (ZMod (p ^ k))[X]) ^ j.val * f j) =
          Ideal.Quotient.mk (Ideal.span {q r}) (c * calderbankSloaneGen p k f) := by
      intro r
      obtain ⟨c', hc'⟩ := Ideal.mem_span_singleton.mp
        (calderbankSloane_local_gen hnp (hqm r) (hqd r) (hq_irr r) hf j)
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c'
      exact ⟨c, by rw [map_mul, ← map_mul, hc', map_mul, mul_comm]⟩
    choose c hc using hloc_all
    obtain ⟨C_poly, hC_poly⟩ := Ideal.exists_forall_sub_mem_ideal hI_cop c
    change π ((p : (ZMod (p ^ k))[X]) ^ j.val * f j) ∈ Ideal.span {π (calderbankSloaneGen p k f)}
    rw [Ideal.mem_span_singleton]
    refine ⟨π C_poly, ?_⟩
    rw [← map_mul, mul_comm (calderbankSloaneGen p k f) C_poly]
    apply Ideal.Quotient.eq.mpr
    rw [hI_inf, Ideal.mem_iInf]
    intro r
    have hdiff1 : (p : (ZMod (p ^ k))[X]) ^ j.val * f j - C_poly * calderbankSloaneGen p k f =
        ((p : (ZMod (p ^ k))[X]) ^ j.val * f j - c r * calderbankSloaneGen p k f) -
          (C_poly - c r) * calderbankSloaneGen p k f := by ring
    rw [hdiff1]
    refine Ideal.sub_mem _ ?_ (Ideal.mul_mem_right _ _ (hC_poly r))
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    exact hc r
  · rw [Ideal.span_singleton_le_iff_mem]
    change Ideal.Quotient.mk I_Xn (calderbankSloaneGen p k f) ∈ _
    rw [calderbankSloaneGen, map_sum]
    refine Ideal.sum_mem _ fun j _ ↦ Ideal.subset_span ⟨j, rfl⟩

/-! ### Existence, uniqueness, and $p$-adic residue characterization -/

/-- For `m ≤ k`, `p ^ m * a = 0` in `(ZMod (p ^ k))[X]` iff `p ^ (k - m)` divides each coefficient
representative `(a.coeff i).val`. -/
theorem zmodPrimePow_p_pow_mul_eq_zero_iff {p k : ℕ} [Fact p.Prime]
    {m : ℕ} (hm : m ≤ k) {a : (ZMod (p ^ k))[X]} :
    (p : (ZMod (p ^ k))[X]) ^ m * a = 0 ↔
      ∀ i, (p ^ (k - m) : ℕ) ∣ (a.coeff i).val := by
  have hp_pos : 0 < p := Nat.Prime.pos Fact.out
  have hpk_pos : 0 < p ^ k := pow_pos hp_pos k
  have : NeZero (p ^ k) := ⟨hpk_pos.ne'⟩
  rw [AddMonoidAlgebra.ext_iff, DFunLike.ext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [coeff_zero, ← C_eq_natCast, ← map_pow, coeff_C_mul, ← Nat.cast_pow,
    ← ZMod.natCast_zmod_val (a.coeff i), ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  have hpk_eq : p ^ k = p ^ m * p ^ (k - m) := by
    rw [← pow_add, Nat.add_sub_cancel' hm]
  have hpm_ne : p ^ m ≠ 0 := pow_ne_zero m hp_pos.ne'
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (a.coeff i).val_lt]
  constructor
  · intro h
    conv_lhs at h => rw [hpk_eq]
    exact (mul_dvd_mul_iff_left hpm_ne).mp h
  · intro h
    conv_lhs => rw [hpk_eq]
    exact mul_dvd_mul_left (p ^ m) h

/-- For `j < k`, `p ^ j * b ∈ Ideal.span {p ^ (j + 1)}` in `(ZMod (p ^ k))[X]` iff
`zmodPolyModP p k b = 0`. -/
theorem zmodPrimePow_p_pow_mem_succ_iff {p k : ℕ} [Fact p.Prime] [NeZero k]
    {j : ℕ} (hj : j < k) {b : (ZMod (p ^ k))[X]} :
    (p : (ZMod (p ^ k))[X]) ^ j * b ∈
        Ideal.span ({(p : (ZMod (p ^ k))[X]) ^ (j + 1)} : Set _) ↔
      zmodPolyModP p k b = 0 := by
  have hp_pos : 0 < p := Nat.Prime.pos Fact.out
  have : NeZero (p ^ k) := ⟨(pow_pos hp_pos k).ne'⟩
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨q, hq⟩
    have hmul : (p : (ZMod (p ^ k))[X]) ^ (k - 1) * b = 0 := by
      have hpow_le : (k - 1) - j + (j + 1) = k := by omega
      calc (p : (ZMod (p ^ k))[X]) ^ (k - 1) * b
          = (p : (ZMod (p ^ k))[X]) ^ ((k - 1) - j) *
              ((p : (ZMod (p ^ k))[X]) ^ j * b) := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
        _ = (p : (ZMod (p ^ k))[X]) ^ ((k - 1) - j) *
              ((p : (ZMod (p ^ k))[X]) ^ (j + 1) * q) := by rw [hq]
        _ = (p : (ZMod (p ^ k))[X]) ^ k * q := by
            rw [← mul_assoc, ← pow_add, hpow_le]
        _ = 0 := by rw [zmodPrimePow_p_pow_self, zero_mul]
    have hdvd := (zmodPrimePow_p_pow_mul_eq_zero_iff (Nat.sub_le k 1)).mp hmul
    rw [AddMonoidAlgebra.ext_iff, DFunLike.ext_iff]
    intro i
    rw [coeff_zero, coeff_zmodPolyModP, zmodModPHom_apply, ← ZMod.natCast_zmod_val (b.coeff i),
      ZMod.cast_natCast (dvd_pow_self p (NeZero.ne k)), ZMod.natCast_eq_zero_iff]
    have hkm : k - (k - 1) = 1 := by omega
    simpa [hkm] using hdvd i
  · intro hb0
    have hcoeff : ∀ i, p ∣ (b.coeff i).val := fun i ↦ by
      have hi := congrArg (fun q : (ZMod p)[X] ↦ q.coeff i) hb0
      rw [coeff_zero, coeff_zmodPolyModP, zmodModPHom_apply, ← ZMod.natCast_zmod_val (b.coeff i),
        ZMod.cast_natCast (dvd_pow_self p (NeZero.ne k)), ZMod.natCast_eq_zero_iff] at hi
      exact hi
    let q : (ZMod (p ^ k))[X] :=
      ∑ i ∈ b.support, monomial i (((b.coeff i).val / p : ℕ) : ZMod (p ^ k))
    have hbq : b = (p : (ZMod (p ^ k))[X]) * q := by
      ext i
      rw [← C_eq_natCast, coeff_C_mul]
      change b.coeff i = p * (Polynomial.lcoeff (ZMod (p ^ k)) i) q
      have hsum : (Polynomial.lcoeff (ZMod (p ^ k)) i) q =
          ∑ x ∈ b.support, (monomial x (((b.coeff x).val / p : ℕ) : ZMod (p ^ k))).coeff i :=
        map_sum (Polynomial.lcoeff (ZMod (p ^ k)) i) _ b.support
      rw [hsum]
      simp only [coeff_monomial, Finsupp.single_apply]
      by_cases hi0 : b.coeff i = 0
      · have hzero : ∑ x ∈ b.support,
            (if x = i then (((b.coeff x).val / p : ℕ) : ZMod (p ^ k)) else 0) = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          rw [ite_eq_right]
          rintro rfl
          exact absurd hi0 (mem_support_iff.mp hx)
        rw [hi0, hzero, mul_zero]
      · have hsum_one : ∑ x ∈ b.support,
            (if x = i then (((b.coeff x).val / p : ℕ) : ZMod (p ^ k)) else 0) =
            ((b.coeff i).val / p : ℕ) := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro x _ hxi
            simp [hxi]
          · intro hi_nmem
            exact absurd (mem_support_iff.mpr hi0) hi_nmem
        rw [hsum_one, ← Nat.cast_mul, Nat.mul_div_cancel' (hcoeff i), ZMod.natCast_zmod_val]
    refine ⟨q, ?_⟩
    rw [hbq, ← mul_assoc, ← pow_succ]

/-- In `(ZMod (p ^ k))[X] ⧸ Ideal.span {X ^ n - 1}`, `p ^ j * b ∈ Ideal.span {p ^ (j + 1)}`
(`j < k`) iff `X ^ n - 1 ∣ zmodPolyModP p k b`. -/
theorem zmodPrimePow_quot_p_pow_mem_succ_iff {p k n : ℕ} [Fact p.Prime] [NeZero k] [NeZero n]
    {j : ℕ} (hj : j < k) (b : (ZMod (p ^ k))[X]) :
    Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ k))[X]))
        ((p : (ZMod (p ^ k))[X]) ^ j * b) ∈
        Ideal.span ({(Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ k))[X]))
          ((p : (ZMod (p ^ k))[X]) ^ (j + 1)) :
            (ZMod (p ^ k))[X] ⧸ Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ k))[X]))}) ↔
      X ^ n - 1 ∣ zmodPolyModP p k b := by
  let I_Xn : Ideal (ZMod (p ^ k))[X] := Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ k))[X])
  let π := Ideal.Quotient.mk I_Xn
  have hXn_mon : (X ^ n - 1 : (ZMod (p ^ k))[X]).Monic := monic_X_pow_sub_one_ring n
  have hXn0_mon : (X ^ n - 1 : (ZMod p)[X]).Monic := monic_X_pow_sub_one_ring n
  constructor
  · intro hmem
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨c', hc'⟩ := hmem
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c'
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hc'
    obtain ⟨w, hw⟩ := hc'
    have hrem : (p : (ZMod (p ^ k))[X]) ^ j * (b %ₘ (X ^ n - 1)) -
        (p : (ZMod (p ^ k))[X]) ^ (j + 1) * (c %ₘ (X ^ n - 1)) ∈ I_Xn := by
      rw [Ideal.mem_span_singleton]
      have hcdiv : c %ₘ (X ^ n - 1) + (X ^ n - 1) * (c /ₘ (X ^ n - 1)) = c :=
        modByMonic_add_div c (X ^ n - 1)
      have hbdiv : b %ₘ (X ^ n - 1) + (X ^ n - 1) * (b /ₘ (X ^ n - 1)) = b :=
        modByMonic_add_div b (X ^ n - 1)
      refine ⟨w - (p : (ZMod (p ^ k))[X]) ^ j * (b /ₘ (X ^ n - 1)) +
        (p : (ZMod (p ^ k))[X]) ^ (j + 1) * (c /ₘ (X ^ n - 1)), ?_⟩
      have heq : (p : (ZMod (p ^ k))[X]) ^ j * (b %ₘ (X ^ n - 1)) -
          (p : (ZMod (p ^ k))[X]) ^ (j + 1) * (c %ₘ (X ^ n - 1)) =
          ((p : (ZMod (p ^ k))[X]) ^ j * b - (p : (ZMod (p ^ k))[X]) ^ (j + 1) * c) -
            (p : (ZMod (p ^ k))[X]) ^ j * ((X ^ n - 1) * (b /ₘ (X ^ n - 1))) +
            (p : (ZMod (p ^ k))[X]) ^ (j + 1) * ((X ^ n - 1) * (c /ₘ (X ^ n - 1))) := by
        linear_combination (p : (ZMod (p ^ k))[X]) ^ j * hbdiv -
          (p : (ZMod (p ^ k))[X]) ^ (j + 1) * hcdiv
      rw [heq, hw]
      ring
    have hdeg_lt : ((p : (ZMod (p ^ k))[X]) ^ j * (b %ₘ (X ^ n - 1)) -
        (p : (ZMod (p ^ k))[X]) ^ (j + 1) * (c %ₘ (X ^ n - 1))).degree <
        (X ^ n - 1 : (ZMod (p ^ k))[X]).degree := by
      have hp_pos : 0 < p := Nat.Prime.pos Fact.out
      have : Nontrivial (ZMod (p ^ k)) := by
        rw [ZMod.nontrivial_iff]
        exact ne_of_gt (one_lt_pow₀ (Nat.Prime.one_lt Fact.out) (NeZero.ne k))
      have hb_lt := degree_modByMonic_lt b hXn_mon
      have hc_lt := degree_modByMonic_lt c hXn_mon
      have hdeg_mul_p_le : ∀ (m : ℕ) (r : (ZMod (p ^ k))[X]),
          ((p : (ZMod (p ^ k))[X]) ^ m * r).degree ≤ r.degree := fun m r ↦ by
        have hpn : ((p : (ZMod (p ^ k))[X]) ^ m).degree ≤ 0 := by
          rw [← C_eq_natCast, ← map_pow]; exact degree_C_le
        refine (degree_mul_le _ _).trans ?_
        have := add_le_add hpn (le_refl r.degree)
        rwa [zero_add] at this
      exact lt_of_le_of_lt (degree_sub_le _ _)
        (max_lt ((hdeg_mul_p_le j _).trans_lt hb_lt) ((hdeg_mul_p_le (j + 1) _).trans_lt hc_lt))
    have hdiff0 : (p : (ZMod (p ^ k))[X]) ^ j * (b %ₘ (X ^ n - 1)) -
        (p : (ZMod (p ^ k))[X]) ^ (j + 1) * (c %ₘ (X ^ n - 1)) = 0 := by
      rw [Ideal.mem_span_singleton] at hrem
      by_contra hne
      obtain ⟨u, hu⟩ := hrem
      have hu0 : u ≠ 0 := fun h0 ↦ hne (by rw [hu, h0, mul_zero])
      have hle : (X ^ n - 1 : (ZMod (p ^ k))[X]).degree ≤
          ((p : (ZMod (p ^ k))[X]) ^ j * (b %ₘ (X ^ n - 1)) -
            (p : (ZMod (p ^ k))[X]) ^ (j + 1) * (c %ₘ (X ^ n - 1))).degree := by
        rw [hu, hXn_mon.degree_mul_comm, hXn_mon.degree_mul]
        have hu_nonneg : (0 : WithBot ℕ) ≤ u.degree := by
          rw [Polynomial.degree_eq_natDegree hu0]; exact WithBot.coe_le_coe.mpr (Nat.zero_le _)
        have hle' : (X ^ n - 1 : (ZMod (p ^ k))[X]).degree ≤
            (X ^ n - 1 : (ZMod (p ^ k))[X]).degree + u.degree := by
          simpa using add_le_add_right hu_nonneg (X ^ n - 1 : (ZMod (p ^ k))[X]).degree
        rwa [add_comm]
      exact not_lt_of_ge hle hdeg_lt
    have hmem_p : (p : (ZMod (p ^ k))[X]) ^ j * (b %ₘ (X ^ n - 1)) ∈
        Ideal.span ({(p : (ZMod (p ^ k))[X]) ^ (j + 1)} : Set _) := by
      rw [Ideal.mem_span_singleton]
      exact ⟨c %ₘ (X ^ n - 1), sub_eq_zero.mp hdiff0⟩
    have hmap_rem0 : zmodPolyModP p k (b %ₘ (X ^ n - 1)) = 0 :=
      (zmodPrimePow_p_pow_mem_succ_iff hj).mp hmem_p
    have hmap_rem : (zmodPolyModP p k b) %ₘ (X ^ n - 1) = 0 := by
      rw [← zmodPolyModP_X_pow_sub_one p k n, zmodPolyModP_def, coe_mapRingHom,
        ← map_modByMonic (zmodModPHom p k) hXn_mon]
      exact hmap_rem0
    exact (modByMonic_eq_zero_iff_dvd hXn0_mon).mp hmap_rem
  · intro hdvd
    have hmap_rem0 : zmodPolyModP p k (b %ₘ (X ^ n - 1)) = 0 := by
      rw [zmodPolyModP_def, coe_mapRingHom, map_modByMonic _ hXn_mon,
        ← coe_mapRingHom, ← zmodPolyModP_def, zmodPolyModP_X_pow_sub_one,
        modByMonic_eq_zero_iff_dvd hXn0_mon]
      exact hdvd
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp
      ((zmodPrimePow_p_pow_mem_succ_iff hj).mpr hmap_rem0)
    rw [Ideal.mem_span_singleton]
    refine ⟨π q, ?_⟩
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    have hbdiv := modByMonic_add_div b (X ^ n - 1)
    refine ⟨(p : (ZMod (p ^ k))[X]) ^ j * (b /ₘ (X ^ n - 1)), ?_⟩
    have heq : (p : (ZMod (p ^ k))[X]) ^ j * b =
        (p : (ZMod (p ^ k))[X]) ^ j * (b %ₘ (X ^ n - 1)) +
          (X ^ n - 1) * ((p : (ZMod (p ^ k))[X]) ^ j * (b /ₘ (X ^ n - 1))) := by
      linear_combination -(p : (ZMod (p ^ k))[X]) ^ j * hbdiv
    rw [heq, hq]
    ring

/-- Residue characterization of a Calderbank--Sloane chain ideal: `p ^ j * (q + p * z)` lies in
the ideal generated by `{p ^ i * f i | i}` for some `z` iff `zmodPolyModP p k (f j)` divides
`zmodPolyModP p k q`. -/
theorem calderbankSloane_residue_ideal_mem_iff {p k n : ℕ} [Fact p.Prime] [NeZero k]
    [NeZero n] {f : Fin k → (ZMod (p ^ k))[X]}
    (hf : IsCalderbankSloaneChain p k n f) (j : Fin k) (q : (ZMod (p ^ k))[X]) :
    (∃ z : (ZMod (p ^ k))[X],
        Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ k))[X]))
          ((p : (ZMod (p ^ k))[X]) ^ j.val * (q + (p : (ZMod (p ^ k))[X]) * z)) ∈
        Ideal.span (Set.range fun i : Fin k ↦
          Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ k))[X]))
            ((p : (ZMod (p ^ k))[X]) ^ i.val * f i))) ↔
      zmodPolyModP p k (f j) ∣ zmodPolyModP p k q := by
  classical
  let I_Xn : Ideal (ZMod (p ^ k))[X] := Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ k))[X])
  let π := Ideal.Quotient.mk I_Xn
  have hfj_dvd_fi : ∀ i : Fin k, i ≤ j → f j ∣ f i := fun i hij ↦ hf.2 i j hij
  constructor
  · rintro ⟨z, hz⟩
    rw [Ideal.mem_span_range_iff_exists_fun] at hz
    obtain ⟨c', hc'⟩ := hz
    choose c hc using fun i ↦ Ideal.Quotient.mk_surjective (c' i)
    have hsum_eq : π ((p : (ZMod (p ^ k))[X]) ^ j.val * (q + (p : (ZMod (p ^ k))[X]) * z)) =
        π (∑ i : Fin k, c i * ((p : (ZMod (p ^ k))[X]) ^ i.val * f i)) := by
      rw [map_sum]
      refine hc'.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [← hc i, ← map_mul]
    have hsplit_i : (∑ i : Fin k, c i * ((p : (ZMod (p ^ k))[X]) ^ i.val * f i)) =
        (∑ i : Fin k with i ≤ j, c i * ((p : (ZMod (p ^ k))[X]) ^ i.val * f i)) +
          (∑ i : Fin k with j < i, c i * ((p : (ZMod (p ^ k))[X]) ^ i.val * f i)) := by
      have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k ↦ i ≤ j)
        (fun i : Fin k ↦ c i * ((p : (ZMod (p ^ k))[X]) ^ i.val * f i))).symm
      refine hpart.trans (congrArg _ ?_)
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    have hle_sum_dvd : f j ∣ ∑ i : Fin k with i ≤ j,
        c i * ((p : (ZMod (p ^ k))[X]) ^ i.val * f i) := by
      refine Finset.dvd_sum fun i hi ↦ ?_
      exact dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_right (hfj_dvd_fi i (Finset.mem_filter.mp hi).2) _) _
    obtain ⟨U, hU⟩ := hle_sum_dvd
    have hgt_sum_mul : ∃ w : (ZMod (p ^ k))[X],
        (∑ i : Fin k with j < i, c i * ((p : (ZMod (p ^ k))[X]) ^ i.val * f i)) =
          (p : (ZMod (p ^ k))[X]) ^ (j.val + 1) * w := by
      have hterm : ∀ i : Fin k, j < i →
          (p : (ZMod (p ^ k))[X]) ^ (j.val + 1) ∣
            c i * ((p : (ZMod (p ^ k))[X]) ^ i.val * f i) := fun i hi ↦ by
        refine dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ?_ _) _
        exact pow_dvd_pow _ hi
      exact Finset.dvd_sum fun i hi ↦ hterm i (Finset.mem_filter.mp hi).2
    obtain ⟨W, hW⟩ := hgt_sum_mul
    have hdiff_in_p : π ((p : (ZMod (p ^ k))[X]) ^ j.val * q - f j * U) ∈
        Ideal.span ({π ((p : (ZMod (p ^ k))[X]) ^ (j.val + 1))} : Set _) := by
      have hdiff_eq : (p : (ZMod (p ^ k))[X]) ^ j.val * q - f j * U =
          ((p : (ZMod (p ^ k))[X]) ^ j.val * (q + (p : (ZMod (p ^ k))[X]) * z) -
            ∑ i : Fin k, c i * ((p : (ZMod (p ^ k))[X]) ^ i.val * f i)) +
          (p : (ZMod (p ^ k))[X]) ^ (j.val + 1) * (W - z) := by
        rw [hsplit_i, hU, hW]
        ring
      rw [hdiff_eq, map_add, map_sub (f := π), hsum_eq, sub_self, zero_add, map_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    obtain ⟨hj_comp, hhj_eq⟩ := (hf.1 j).2
    have hmul_comp : π ((p : (ZMod (p ^ k))[X]) ^ j.val * (hj_comp * q)) ∈
        Ideal.span ({π ((p : (ZMod (p ^ k))[X]) ^ (j.val + 1))} : Set _) := by
      have h1 : (p : (ZMod (p ^ k))[X]) ^ j.val * (hj_comp * q) =
          hj_comp * ((p : (ZMod (p ^ k))[X]) ^ j.val * q - f j * U) +
            (X ^ n - 1) * U := by
        rw [hhj_eq]
        ring
      rw [h1, map_add, map_mul]
      have hXn_zero : π ((X ^ n - 1) * U) = 0 := by
        rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), zero_mul]
      rw [hXn_zero, add_zero]
      exact Ideal.mul_mem_left _ _ hdiff_in_p
    have hdvd_Xn : X ^ n - 1 ∣ zmodPolyModP p k (hj_comp * q) :=
      (zmodPrimePow_quot_p_pow_mem_succ_iff j.2 (hj_comp * q)).mp hmul_comp
    rw [map_mul] at hdvd_Xn
    have hfj0_mul : zmodPolyModP p k (f j) * zmodPolyModP p k hj_comp = X ^ n - 1 := by
      rw [← map_mul, ← hhj_eq, zmodPolyModP_X_pow_sub_one]
    have hdvd_prod : zmodPolyModP p k (f j) * zmodPolyModP p k hj_comp ∣
        zmodPolyModP p k hj_comp * zmodPolyModP p k q := hfj0_mul ▸ hdvd_Xn
    have hhj0_ne : zmodPolyModP p k hj_comp ≠ 0 := by
      intro h0
      have hXn0_ne : (X ^ n - 1 : (ZMod p)[X]) ≠ 0 :=
        (monic_X_pow_sub_one_ring n).ne_zero
      apply hXn0_ne
      rw [← hfj0_mul, h0, mul_zero]
    rw [mul_comm (zmodPolyModP p k (f j))] at hdvd_prod
    exact (mul_dvd_mul_iff_left hhj0_ne).mp hdvd_prod
  · rintro ⟨a₀, ha₀⟩
    obtain ⟨a, ha⟩ := zmodPolyModP_surjective p k a₀
    have hq_diff : zmodPolyModP p k (q - f j * a) = 0 := by
      rw [map_sub, map_mul, ha, ← ha₀, sub_self]
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp
      ((zmodPrimePow_p_pow_mem_succ_iff (j := 0) (NeZero.pos k)).mpr hq_diff)
    rw [pow_zero, one_mul, pow_one] at hz
    refine ⟨-z, ?_⟩
    have hinner : q + (p : (ZMod (p ^ k))[X]) * (-z) = f j * a := by
      rw [mul_neg, ← hz]; ring
    change π ((p : (ZMod (p ^ k))[X]) ^ j.val * (q + (p : (ZMod (p ^ k))[X]) * (-z))) ∈
      Ideal.span (Set.range fun i : Fin k ↦ π ((p : (ZMod (p ^ k))[X]) ^ i.val * f i))
    rw [hinner, mul_comm (f j) a, ← mul_assoc, mul_comm ((p : (ZMod (p ^ k))[X]) ^ j.val) a,
      mul_assoc, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

private lemma exists_calderbankSloaneChain {p k n : ℕ} [Fact p.Prime] [NeZero k] [NeZero n]
    (hnp : Nat.Coprime n p)
    (I : Ideal ((ZMod (p ^ k))[X] ⧸ Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ k))[X]))) :
    ∃ f : Fin k → (ZMod (p ^ k))[X], IsCalderbankSloaneChain p k n f ∧
      I = Ideal.span (Set.range fun j : Fin k ↦
        Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ k))[X]))
          ((p : (ZMod (p ^ k))[X]) ^ j.val * f j)) := by
  classical
  let I_Xn : Ideal (ZMod (p ^ k))[X] := Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ k))[X])
  let π : (ZMod (p ^ k))[X] →+* ((ZMod (p ^ k))[X] ⧸ I_Xn) := Ideal.Quotient.mk I_Xn
  let L : Fin k → Ideal (ZMod p)[X] := fun j ↦
    { carrier := { q₀ : (ZMod p)[X] | ∃ q z : (ZMod (p ^ k))[X],
        zmodPolyModP p k q = q₀ ∧ π ((p : (ZMod (p ^ k))[X]) ^ j.val *
          (q + (p : (ZMod (p ^ k))[X]) * z)) ∈ I }
      zero_mem' := ⟨0, 0, map_zero _, by simp [I.zero_mem]⟩
      add_mem' := by
        rintro _ _ ⟨q₁, z₁, rfl, h₁⟩ ⟨q₂, z₂, rfl, h₂⟩
        refine ⟨q₁ + q₂, z₁ + z₂, map_add _ _ _, ?_⟩
        convert I.add_mem h₁ h₂ using 1
        rw [← map_add]; congr 1; ring
      smul_mem' := by
        rintro a₀ _ ⟨q, z, rfl, hq⟩
        obtain ⟨a, rfl⟩ := zmodPolyModP_surjective p k a₀
        refine ⟨a * q, a * z, map_mul _ _ _, ?_⟩
        have heq : (p : (ZMod (p ^ k))[X]) ^ j.val * (a * q + (p : (ZMod (p ^ k))[X]) * (a * z)) =
            a * ((p : (ZMod (p ^ k))[X]) ^ j.val * (q + (p : (ZMod (p ^ k))[X]) * z)) := by ring
        rw [heq, map_mul]
        exact I.mul_mem_left _ hq }
  have hXn_mem_L : ∀ j : Fin k, (X ^ n - 1 : (ZMod p)[X]) ∈ L j := fun j ↦
    ⟨X ^ n - 1, 0, zmodPolyModP_X_pow_sub_one p k n, by
      have h0 : π ((p : (ZMod (p ^ k))[X]) ^ j.val *
          ((X ^ n - 1) + (p : (ZMod (p ^ k))[X]) * 0)) = 0 := by
        rw [mul_zero, add_zero, map_mul,
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)),
          mul_zero]
      rw [h0]; exact I.zero_mem⟩
  have hL_mono : ∀ i j : Fin k, i ≤ j → L i ≤ L j := by
    intro i j hij q₀ ⟨q, z, hqm, hmem⟩
    have hmul : π ((p : (ZMod (p ^ k))[X]) ^ (j.val - i.val)) *
        π ((p : (ZMod (p ^ k))[X]) ^ i.val * (q + (p : (ZMod (p ^ k))[X]) * z)) ∈ I :=
      I.mul_mem_left _ hmem
    rw [← map_mul, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hij] at hmul
    exact ⟨q, z, hqm, hmul⟩
  have hL_gen : ∀ j : Fin k, ∃ g₀ : (ZMod p)[X], g₀.Monic ∧ g₀ ∣ X ^ n - 1 ∧
      L j = Ideal.span {g₀} := by
    intro j
    have hne : Submodule.IsPrincipal.generator (L j) ≠ 0 := by
      intro h0
      have hbot : L j = ⊥ := (Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero (L j)).mpr h0
      have hmem : (X ^ n - 1 : (ZMod p)[X]) ∈ (⊥ : Ideal (ZMod p)[X]) := hbot ▸ hXn_mem_L j
      rw [Ideal.mem_bot] at hmem
      exact (monic_X_pow_sub_one_ring n).ne_zero hmem
    let g := Submodule.IsPrincipal.generator (L j)
    let g₀ := g * C g.leadingCoeff⁻¹
    have hunit : IsUnit (C g.leadingCoeff⁻¹) :=
      isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hne)).isUnit
    have hmon : g₀.Monic := monic_mul_leadingCoeff_inv hne
    have hspan : L j = Ideal.span {g₀} := by
      rw [← Ideal.span_singleton_generator (L j), Ideal.span_singleton_eq_span_singleton]
      exact (associated_mul_unit_right g (C g.leadingCoeff⁻¹) hunit)
    have hdvd : g₀ ∣ X ^ n - 1 := by
      have hmem := hXn_mem_L j
      rw [hspan, Ideal.mem_span_singleton] at hmem
      exact hmem
    exact ⟨g₀, hmon, hdvd, hspan⟩
  choose g₀ hg₀_mon hg₀_dvd hg₀_span using hL_gen
  let equiv := monicDivisorXPowSubOneEquiv p k n hnp
  let f : Fin k → (ZMod (p ^ k))[X] := fun j ↦
    (equiv.symm ⟨g₀ j, hg₀_mon j, hg₀_dvd j⟩).1
  have hf_mon : ∀ j, (f j).Monic := fun j ↦ (equiv.symm ⟨g₀ j, hg₀_mon j, hg₀_dvd j⟩).2.1
  have hf_dvd : ∀ j, f j ∣ X ^ n - 1 := fun j ↦ (equiv.symm ⟨g₀ j, hg₀_mon j, hg₀_dvd j⟩).2.2
  have hf_map : ∀ j, zmodPolyModP p k (f j) = g₀ j := fun j ↦
    zmodPolyModP_monicDivisorXPowSubOneEquiv_symm p k n hnp _
  have hf_chain : IsCalderbankSloaneChain p k n f := by
    refine ⟨fun j ↦ ⟨hf_mon j, hf_dvd j⟩, fun i j hij ↦ ?_⟩
    rw [dvd_iff_zmodPolyModP_dvd hnp (hf_mon j) (hf_dvd j) (hf_mon i) (hf_dvd i), hf_map, hf_map]
    have hmem_gi : g₀ i ∈ L j := hL_mono i j hij (by rw [hg₀_span i]; exact Ideal.subset_span rfl)
    rwa [hg₀_span j, Ideal.mem_span_singleton] at hmem_gi
  have hp_mem : ∀ j : Fin k, π ((p : (ZMod (p ^ k))[X]) ^ j.val * f j) ∈ I := by
    intro j
    suffices hdesc : ∀ d : ℕ, ∀ j : Fin k, k - j.val ≤ d →
        π ((p : (ZMod (p ^ k))[X]) ^ j.val * f j) ∈ I from hdesc (k - j.val) j le_rfl
    intro d
    induction d with
    | zero =>
      intro j hj
      exfalso; have := j.isLt; omega
    | succ d ih =>
      intro j hj
      have hj_base : g₀ j ∈ L j := by rw [hg₀_span j]; exact Ideal.subset_span rfl
      obtain ⟨q, z₀, hqm, hmem₀⟩ := hj_base
      have hq_diff : zmodPolyModP p k (q - f j) = 0 := by
        rw [map_sub, hqm, hf_map, sub_self]
      obtain ⟨w₀, hw₀⟩ := Ideal.mem_span_singleton.mp
        ((zmodPrimePow_p_pow_mem_succ_iff (j := 0) (NeZero.pos k)).mpr hq_diff)
      rw [pow_zero, one_mul, pow_one] at hw₀
      have hstep0 : π ((p : (ZMod (p ^ k))[X]) ^ j.val * f j +
          (p : (ZMod (p ^ k))[X]) ^ (j.val + 1) * (z₀ + w₀)) ∈ I := by
        have heq : (p : (ZMod (p ^ k))[X]) ^ j.val * f j +
            (p : (ZMod (p ^ k))[X]) ^ (j.val + 1) * (z₀ + w₀) =
            (p : (ZMod (p ^ k))[X]) ^ j.val * (q + (p : (ZMod (p ^ k))[X]) * z₀) := by
          have hw₀' : f j + (p : (ZMod (p ^ k))[X]) * w₀ = q := by
            rw [← hw₀]; ring
          calc (p : (ZMod (p ^ k))[X]) ^ j.val * f j +
              (p : (ZMod (p ^ k))[X]) ^ (j.val + 1) * (z₀ + w₀)
              = (p : (ZMod (p ^ k))[X]) ^ j.val *
                  ((f j + (p : (ZMod (p ^ k))[X]) * w₀) + (p : (ZMod (p ^ k))[X]) * z₀) := by
                ring
            _ = (p : (ZMod (p ^ k))[X]) ^ j.val * (q + (p : (ZMod (p ^ k))[X]) * z₀) := by
                rw [hw₀']
        rw [heq]; exact hmem₀
      have hclimb : ∀ m : ℕ, j.val + 1 ≤ m → m ≤ k →
          ∃ z : (ZMod (p ^ k))[X], π ((p : (ZMod (p ^ k))[X]) ^ j.val * f j +
            (p : (ZMod (p ^ k))[X]) ^ m * z) ∈ I := by
        intro m hjm hmk
        induction m, hjm using Nat.le_induction with
        | base => exact ⟨z₀ + w₀, hstep0⟩
        | succ m hjm ih_m =>
          obtain ⟨z, hz⟩ := ih_m (Nat.le_of_succ_le hmk)
          have hm_lt : m < k := hmk
          let m_fin : Fin k := ⟨m, hm_lt⟩
          have hm_lt_d : k - m_fin.val ≤ d := by dsimp [m_fin]; omega
          have hm_in_I : π ((p : (ZMod (p ^ k))[X]) ^ m * f m_fin) ∈ I := ih m_fin hm_lt_d
          obtain ⟨hj_comp, hhj_eq⟩ := hf_dvd j
          have h_ann : π ((p : (ZMod (p ^ k))[X]) ^ m * (hj_comp * z)) ∈ I := by
            have heq : (p : (ZMod (p ^ k))[X]) ^ m * (hj_comp * z) =
                hj_comp * ((p : (ZMod (p ^ k))[X]) ^ j.val * f j +
                  (p : (ZMod (p ^ k))[X]) ^ m * z) -
                  (p : (ZMod (p ^ k))[X]) ^ j.val * (X ^ n - 1) := by
              rw [hhj_eq]; ring
            rw [heq, map_sub, map_mul, map_mul (f := π) ((p : (ZMod (p ^ k))[X]) ^ j.val)]
            have hXn_0 : π (X ^ n - 1) = 0 :=
              Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
            rw [hXn_0, mul_zero, sub_zero]
            exact I.mul_mem_left _ hz
          have h_in_Lm : zmodPolyModP p k (hj_comp * z) ∈ L m_fin :=
            ⟨hj_comp * z, 0, rfl, by simpa using h_ann⟩
          rw [hg₀_span m_fin, Ideal.mem_span_singleton, map_mul, ← hf_map m_fin] at h_in_Lm
          have hfj_dvd_fm : zmodPolyModP p k (f m_fin) ∣ zmodPolyModP p k (f j) := by
            rw [← dvd_iff_zmodPolyModP_dvd hnp (hf_mon m_fin) (hf_dvd m_fin)
              (hf_mon j) (hf_dvd j)]
            exact hf_chain.2 j m_fin (by change j.val ≤ m; omega)
          have hcop : IsCoprime (zmodPolyModP p k (f m_fin)) (zmodPolyModP p k hj_comp) := by
            have hsep : (X ^ n - 1 : (ZMod p)[X]).Separable := separable_X_pow_sub_one_zmodP hnp
            have hmul : zmodPolyModP p k (f j) * zmodPolyModP p k hj_comp = X ^ n - 1 := by
              rw [← map_mul, ← hhj_eq, zmodPolyModP_X_pow_sub_one]
            have hcop_j : IsCoprime (zmodPolyModP p k (f j)) (zmodPolyModP p k hj_comp) :=
              (hmul ▸ hsep).isCoprime
            exact hcop_j.of_isCoprime_of_dvd_left hfj_dvd_fm
          have h_dvd_z : zmodPolyModP p k (f m_fin) ∣ zmodPolyModP p k z :=
            hcop.dvd_of_dvd_mul_left h_in_Lm
          obtain ⟨q₀, hq₀⟩ := h_dvd_z
          obtain ⟨q_m, hqm_eq⟩ := zmodPolyModP_surjective p k q₀
          have hz_diff : zmodPolyModP p k (z - q_m * f m_fin) = 0 := by
            rw [map_sub, map_mul, hqm_eq, hq₀, mul_comm, sub_self]
          obtain ⟨z_next, hz_next⟩ := Ideal.mem_span_singleton.mp
            ((zmodPrimePow_p_pow_mem_succ_iff (j := 0) (NeZero.pos k)).mpr hz_diff)
          rw [pow_zero, one_mul, pow_one] at hz_next
          refine ⟨z_next, ?_⟩
          have heq_next : (p : (ZMod (p ^ k))[X]) ^ j.val * f j +
              (p : (ZMod (p ^ k))[X]) ^ (m + 1) * z_next =
              ((p : (ZMod (p ^ k))[X]) ^ j.val * f j + (p : (ZMod (p ^ k))[X]) ^ m * z) -
                q_m * ((p : (ZMod (p ^ k))[X]) ^ m * f m_fin) := by
            have hz' : z = q_m * f m_fin + (p : (ZMod (p ^ k))[X]) * z_next := by
              rw [← hz_next]; ring
            rw [hz']; ring
          rw [heq_next, map_sub, map_mul]
          exact I.sub_mem hz (I.mul_mem_left _ hm_in_I)
      obtain ⟨z_k, hzk⟩ := hclimb k j.isLt le_rfl
      rw [zmodPrimePow_p_pow_self, zero_mul, add_zero] at hzk
      exact hzk
  refine ⟨f, hf_chain, le_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective x
    suffices hrem : ∀ m : ℕ, m ≤ k → ∃ r : (ZMod (p ^ k))[X],
        π w - π ((p : (ZMod (p ^ k))[X]) ^ m * r) ∈
          Ideal.span (Set.range fun j : Fin k ↦ π ((p : (ZMod (p ^ k))[X]) ^ j.val * f j)) by
      obtain ⟨r, hr⟩ := hrem k le_rfl
      rw [zmodPrimePow_p_pow_self, zero_mul, map_zero, sub_zero] at hr
      exact hr
    intro m hm
    induction m with
    | zero =>
      exact ⟨w, by rw [pow_zero, one_mul, sub_self]; exact Ideal.zero_mem _⟩
    | succ m ih =>
      obtain ⟨r, hr⟩ := ih (Nat.le_of_succ_le hm)
      let m_fin : Fin k := ⟨m, hm⟩
      have h_in_I : π ((p : (ZMod (p ^ k))[X]) ^ m * r) ∈ I := by
        have hsub_in_I : π w - π ((p : (ZMod (p ^ k))[X]) ^ m * r) ∈ I := by
          refine Ideal.span_le.mpr ?_ hr
          rintro _ ⟨j, rfl⟩
          exact hp_mem j
        have := I.sub_mem hx hsub_in_I
        rwa [sub_sub_cancel] at this
      have hr_in_Lm : zmodPolyModP p k r ∈ L m_fin := ⟨r, 0, rfl, by simpa using h_in_I⟩
      rw [hg₀_span m_fin, Ideal.mem_span_singleton, ← hf_map m_fin] at hr_in_Lm
      obtain ⟨q₀, hq₀⟩ := hr_in_Lm
      obtain ⟨q_m, hqm_eq⟩ := zmodPolyModP_surjective p k q₀
      have hr_diff : zmodPolyModP p k (r - q_m * f m_fin) = 0 := by
        rw [map_sub, map_mul, hqm_eq, hq₀, mul_comm, sub_self]
      obtain ⟨r_next, hr_next⟩ := Ideal.mem_span_singleton.mp
        ((zmodPrimePow_p_pow_mem_succ_iff (j := 0) (NeZero.pos k)).mpr hr_diff)
      rw [pow_zero, one_mul, pow_one] at hr_next
      refine ⟨r_next, ?_⟩
      have heq : π w - π ((p : (ZMod (p ^ k))[X]) ^ (m + 1) * r_next) =
          (π w - π ((p : (ZMod (p ^ k))[X]) ^ m * r)) +
            π q_m * π ((p : (ZMod (p ^ k))[X]) ^ m * f m_fin) := by
        rw [← map_mul π q_m, ← map_sub π w, ← map_sub π w, ← map_add π]
        congr 1
        have hr' : r = q_m * f m_fin + (p : (ZMod (p ^ k))[X]) * r_next := by
          rw [← hr_next]; ring
        rw [hr']; ring
      rw [heq]
      exact Ideal.add_mem _ hr
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range.mpr ⟨m_fin, rfl⟩)))
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact hp_mem j

/-- Every ideal of `(ZMod (p ^ k))[X] ⧸ Ideal.span {X ^ n - 1}` (`p` prime, `k, n ≠ 0`,
`Nat.Coprime n p`) is generated by a unique Calderbank--Sloane divisor chain `f`. -/
theorem existsUnique_calderbankSloaneChain {p k n : ℕ} [Fact p.Prime] [NeZero k] [NeZero n]
    (hnp : Nat.Coprime n p)
    (I : Ideal ((ZMod (p ^ k))[X] ⧸ Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ k))[X]))) :
    ∃! f : Fin k → (ZMod (p ^ k))[X], IsCalderbankSloaneChain p k n f ∧
      I = Ideal.span (Set.range fun j : Fin k ↦
        Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ k))[X]))
          ((p : (ZMod (p ^ k))[X]) ^ j.val * f j)) := by
  obtain ⟨f, hf, hI⟩ := exists_calderbankSloaneChain hnp I
  refine ⟨f, ⟨hf, hI⟩, ?_⟩
  rintro f' ⟨hf', hI'⟩
  funext j
  have hspan_eq : Ideal.span (Set.range fun i : Fin k ↦
      Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ k))[X]))
        ((p : (ZMod (p ^ k))[X]) ^ i.val * f i)) =
      Ideal.span (Set.range fun i : Fin k ↦
        Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ k))[X]))
          ((p : (ZMod (p ^ k))[X]) ^ i.val * f' i)) := hI.symm.trans hI'
  have h1 : zmodPolyModP p k (f j) ∣ zmodPolyModP p k (f' j) := by
    have hmem : ∃ z : (ZMod (p ^ k))[X],
        Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ k))[X]))
          ((p : (ZMod (p ^ k))[X]) ^ j.val * (f' j + (p : (ZMod (p ^ k))[X]) * z)) ∈
        Ideal.span (Set.range fun i : Fin k ↦
          Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ k))[X]))
            ((p : (ZMod (p ^ k))[X]) ^ i.val * f i)) := by
      refine ⟨0, ?_⟩
      rw [mul_zero, add_zero, hspan_eq]
      exact Ideal.subset_span ⟨j, rfl⟩
    exact (calderbankSloane_residue_ideal_mem_iff hf j (f' j)).mp hmem
  have h2 : zmodPolyModP p k (f' j) ∣ zmodPolyModP p k (f j) := by
    have hmem : ∃ z : (ZMod (p ^ k))[X],
        Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ k))[X]))
          ((p : (ZMod (p ^ k))[X]) ^ j.val * (f j + (p : (ZMod (p ^ k))[X]) * z)) ∈
        Ideal.span (Set.range fun i : Fin k ↦
          Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ k))[X]))
            ((p : (ZMod (p ^ k))[X]) ^ i.val * f' i)) := by
      refine ⟨0, ?_⟩
      rw [mul_zero, add_zero, ← hspan_eq]
      exact Ideal.subset_span ⟨j, rfl⟩
    exact (calderbankSloane_residue_ideal_mem_iff hf' j (f j)).mp hmem
  have hdvd1 : f j ∣ f' j :=
    (dvd_iff_zmodPolyModP_dvd hnp (hf.1 j).1 (hf.1 j).2 (hf'.1 j).1 (hf'.1 j).2).mpr h1
  have hdvd2 : f' j ∣ f j :=
    (dvd_iff_zmodPolyModP_dvd hnp (hf'.1 j).1 (hf'.1 j).2 (hf.1 j).1 (hf.1 j).2).mpr h2
  obtain ⟨u, hu⟩ := hdvd1
  obtain ⟨v, hv⟩ := hdvd2
  have : Nontrivial (ZMod (p ^ k)) := by
    rw [ZMod.nontrivial_iff]
    exact ne_of_gt (one_lt_pow₀ (Nat.Prime.one_lt Fact.out) (NeZero.ne k))
  have hdeg_eq : (f j).natDegree = (f' j).natDegree :=
    le_antisymm ((hf.1 j).1.natDegree_le_of_dvd (hf'.1 j).1.ne_zero ⟨u, hu⟩)
      ((hf'.1 j).1.natDegree_le_of_dvd (hf.1 j).1.ne_zero ⟨v, hv⟩)
  have hu_mon : u.Monic := (hf.1 j).1.of_mul_monic_left (hu ▸ (hf'.1 j).1)
  have hu_deg : u.natDegree = 0 := by
    have hm := (hf.1 j).1.natDegree_mul hu_mon
    rw [← hu] at hm
    omega
  exact (by rw [hu, hu_mon.natDegree_eq_zero.mp hu_deg, mul_one] : f' j = f j)

/-- When `p` is prime, `k, n ≠ 0`, and `Nat.Coprime n p`, the quotient ring
`(ZMod (p ^ k))[X] ⧸ Ideal.span {X ^ n - 1}` is a principal ideal ring. -/
theorem isPrincipalIdealRing_zmodPrimePowQuotXPowSubOne {p k n : ℕ} [Fact p.Prime] [NeZero k]
    [NeZero n] (hnp : Nat.Coprime n p) :
    IsPrincipalIdealRing
      ((ZMod (p ^ k))[X] ⧸ Ideal.span ({X ^ n - 1} : Set (ZMod (p ^ k))[X])) where
  principal I := by
    obtain ⟨f, hf, hI⟩ := exists_calderbankSloaneChain hnp I
    exact ⟨⟨Ideal.Quotient.mk _ (calderbankSloaneGen p k f), by
      rw [hI, calderbankSloane_span_eq_singleton hnp hf]⟩⟩

end CalderbankSloane

end ModularCyclic
