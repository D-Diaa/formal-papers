module

public import PaperLib.NumberTheory.DiophantineApproximation.TwistedReduction

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic
import TauCeti.NumberTheory.Height.Twisted.Determinant

/-!
# Weight Rounding, Perturbation, and Local Determinant Bounds

Auxiliary lemmas for the quantitative Subspace Theorem covering construction:

- `NumberField.exists_fin_rpow_interval`: log-grid interval covering of `[A, A ^ ((1 + γ) ^ K)]`.
- `NumberField.twistedHeight_le_rpow_mul_of_sub_le`: pointwise weight-perturbation bound for
  `twistedHeight`.
- `NumberField.exists_zero_sum_grid_approx` and `NumberField.exists_floor_grid_approx`: bounded
  integer-grid approximations of continuous weight vectors with and without a zero-sum constraint.
- `NumberField.normAbs_dotProduct_le`, `NumberField.normAbs_det_le_prod_iSup`, and
  `NumberField.inv_factorial_mul_pow_le_normAbs_det`: local Cauchy/Leibniz bounds and the global
  product-formula lower bound on local determinants.
-/

public noncomputable section

open AbsoluteValue Finset Function Module NumberField Real Set Submodule TauCeti
open TauCeti.GlobalNumberFields
open scoped BigOperators Matrix NumberField

namespace NumberField

/-! ### Section 1: Interval Covering, Weight Perturbation, and Grid Rounding -/

section GridAndPerturbation

/-- A function taking a constant value `f₀` outside a `Finset S` has finite range. -/
theorem finite_range_of_out_eq {α β : Type*} {S : Finset α} {f : α → β} {f₀ : β}
    (h : ∀ x ∉ S, f x = f₀) : (Set.range f).Finite := by
  refine ((S.finite_toSet.image f).union (Set.finite_singleton f₀)).subset ?_
  rintro _ ⟨x, rfl⟩
  by_cases hx : x ∈ S
  · exact Or.inl ⟨x, hx, rfl⟩
  · exact Or.inr (h x hx)

/-- Product of reals `≥ 1` over a `Finset` is `≥ 1`. -/
theorem one_le_finset_prod {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Any `Q ∈ [A, A ^ ((1 + γ) ^ K)]` (with `1 ≤ A`, `1 ≤ K`) lies in `[R_j, R_j ^ (1 + γ)]`
for some `j : Fin K`, where `R_j = A ^ ((1 + γ) ^ j)`. -/
theorem exists_fin_rpow_interval {A γ Q : ℝ} {K : ℕ}
    (hA : 1 ≤ A) (hK : 1 ≤ K) (hAQ : A ≤ Q)
    (hQle : Q ≤ A ^ ((1 + γ) ^ K)) :
    ∃ j : Fin K, A ^ ((1 + γ) ^ j.1) ≤ Q ∧ Q ≤ (A ^ ((1 + γ) ^ j.1)) ^ (1 + γ) := by
  have hApos : 0 < A := zero_lt_one.trans_le hA
  induction K with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine ⟨⟨0, Nat.zero_lt_one⟩, ?_, ?_⟩
      · simpa using hAQ
      · simpa [pow_zero, Real.rpow_one] using hQle
    · by_cases hle : Q ≤ A ^ ((1 + γ) ^ m)
      · obtain ⟨j, hj1, hj2⟩ := ih hm hle
        exact ⟨j.castSucc, hj1, hj2⟩
      · push Not at hle
        refine ⟨Fin.last m, hle.le, ?_⟩
        rw [Fin.val_last, ← Real.rpow_mul hApos.le, ← pow_succ]
        exact hQle

/-- Pointwise weight perturbation bound for `twistedHeight`: if `1 ≤ Q` and
`c₁ v i - c₂ v i ≤ η` for all `v ∈ S, i : Fin n`, then
`twistedHeight L c₂ Q x ≤ Q ^ (S.card * η) * twistedHeight L c₁ Q x`. -/
theorem twistedHeight_le_rpow_mul_of_sub_le {K : Type*} [Field K] [NumberField K]
    {n : ℕ} {S : Finset (Place K)} {L : Place K → Fin n → Fin n → K}
    {c₁ c₂ : Place K → Fin n → ℝ} {Q η : ℝ}
    (hL : ∀ v, LinearIndependent K (L v))
    (hLout : ∀ v ∉ S, L v = coordForms K n v)
    (hc₁out : ∀ v ∉ S, c₁ v = 0)
    (hc₂out : ∀ v ∉ S, c₂ v = 0)
    (hQ : 1 ≤ Q)
    (hsub : ∀ v ∈ S, ∀ i : Fin n, c₁ v i - c₂ v i ≤ η)
    {x : Fin n → K} (hx : x ≠ 0) :
    twistedHeight L c₂ Q x ≤ Q ^ ((S.card : ℝ) * η) * twistedHeight L c₁ Q x := by
  classical
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ
  have hLfin : (Set.range L).Finite :=
    finite_range_of_out_eq (f₀ := fun i : Fin n ↦ Pi.single i (1 : K)) fun v hv ↦ by
      rw [hLout v hv]; ext i j; exact congrFun (coordForms_apply v i) j
  have hsup1 : Function.HasFiniteSupport c₁ := S.finite_toSet.subset fun v hv ↦ by
    by_contra hvS; exact hv (hc₁out v hvS)
  have hsup2 : Function.HasFiniteSupport c₂ := S.finite_toSet.subset fun v hv ↦ by
    by_contra hvS; exact hv (hc₂out v hvS)
  have hfin1 := hasFiniteMulSupport_twistedLocalHeight (Q := Q) hL hLfin hsup1 hx
  have hfin2 := hasFiniteMulSupport_twistedLocalHeight (Q := Q) hL hLfin hsup2 hx
  let f : Place K → ℝ := fun v ↦ if v ∈ S then Q ^ η else 1
  have hsupf : Function.mulSupport f ⊆ (S : Set (Place K)) := fun v hv ↦ by
    by_contra hvS
    have hvS' : v ∉ S := by simpa using hvS
    exact hv (by simp [f, hvS'])
  have hloc (v : Place K) :
      twistedLocalHeight L c₂ Q v x ≤ f v * twistedLocalHeight L c₁ Q v x := by
    by_cases hv : v ∈ S
    · simp only [f, hv, ↓reduceIte, twistedLocalHeight_def,
        Real.mul_iSup_of_nonneg (Real.rpow_nonneg hQpos.le _)]
      refine Real.iSup_le (fun i ↦ ?_)
        (Real.iSup_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg hQpos.le _)
          (mul_nonneg (normAbs_nonneg _ _) (Real.rpow_nonneg hQpos.le _)))
      refine le_trans ?_
        (le_ciSup (f := fun j ↦ Q ^ η * (normAbs v (L v j ⬝ᵥ x) * Q ^ (-c₁ v j)))
          (Set.finite_range _).bddAbove i)
      have hexp : -c₂ v i ≤ η + -c₁ v i := by linarith [hsub v hv i]
      calc normAbs v (L v i ⬝ᵥ x) * Q ^ (-c₂ v i)
          ≤ normAbs v (L v i ⬝ᵥ x) * Q ^ (η + -c₁ v i) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ hexp)
              (normAbs_nonneg _ _)
        _ = Q ^ η * (normAbs v (L v i ⬝ᵥ x) * Q ^ (-c₁ v i)) := by
            rw [Real.rpow_add hQpos]; ring
    · simp only [f, hv, ↓reduceIte, one_mul, twistedLocalHeight_def, hc₁out v hv, hc₂out v hv]
      exact le_rfl
  let T : Finset (Place K) := S ∪ (hfin1.toFinset ∪ hfin2.toFinset)
  have hprod_f : ∏ v ∈ T, f v = Q ^ ((S.card : ℝ) * η) := by
    rw [← finprod_eq_prod_of_mulSupport_subset f
      (hsupf.trans (Finset.coe_subset.mpr Finset.subset_union_left)),
      finprod_eq_prod_of_mulSupport_subset f hsupf]
    calc ∏ v ∈ S, f v = ∏ _v ∈ S, Q ^ η := Finset.prod_congr rfl fun v hv ↦ by simp [f, hv]
      _ = (Q ^ η) ^ S.card := Finset.prod_const _
      _ = Q ^ ((S.card : ℝ) * η) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hQpos.le, mul_comm]
  rw [twistedHeight_of_ne_zero hx, twistedHeight_of_ne_zero hx,
    finprod_eq_prod_of_mulSupport_subset _ (s := T)
      (fun v hv ↦ Finset.mem_union_right _ (Finset.mem_union_right _ (hfin2.mem_toFinset.mpr hv))),
    finprod_eq_prod_of_mulSupport_subset _ (s := T)
      (fun v hv ↦ Finset.mem_union_right _ (Finset.mem_union_left _ (hfin1.mem_toFinset.mpr hv))),
    ← hprod_f, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun v _ ↦ twistedLocalHeight_nonneg hQpos.le v x)
    fun v _ ↦ hloc v

/-- Zero-sum grid rounding: given a zero-sum weight vector `c_star` supported on nonempty `S` with
`∑ |c_star| ≤ C`, and step `η > 0`, produces an integer array `k : S → Fin n → ℤ` whose scaled
weight `c u i = k u i * η` (`u ∈ S`, `0` outside) has zero sum, `c_star u i - c u i ≤ η`,
`∑ |c| ≤ C + 2 * (n * S.card) * η`, and `|k u i| ≤ (C + 2 * n * S.card * η) / η`. -/
theorem exists_zero_sum_grid_approx {K : Type*} [Field K]
    [DecidableEq (Place K)]
    {n : ℕ} (hn : 1 ≤ n) {S : Finset (Place K)} (hSne : S.Nonempty)
    (c_star : Place K → Fin n → ℝ) {C η : ℝ} (hη : 0 < η)
    (hsum0 : ∑ u ∈ S, ∑ i : Fin n, c_star u i = 0)
    (habs : ∑ u ∈ S, ∑ i : Fin n, |c_star u i| ≤ C) :
    ∃ k : S → Fin n → ℤ,
      let c : Place K → Fin n → ℝ :=
        fun u i ↦ if hu : u ∈ S then (k ⟨u, hu⟩ i : ℝ) * η else 0
      (∑ u ∈ S, ∑ i : Fin n, c u i = 0) ∧
      (∀ u ∈ S, ∀ i : Fin n, c_star u i - c u i ≤ η) ∧
      (∑ u ∈ S, ∑ i : Fin n, |c u i| ≤ C + 2 * (S.card * n : ℝ) * η) ∧
      (∀ (u : S) (i : Fin n),
        |(k u i : ℝ)| ≤ (C + 2 * (S.card * n : ℝ) * η) / η) := by
  obtain ⟨u₀, hu₀⟩ := hSne
  let i₀ : Fin n := ⟨0, by omega⟩
  let p₀ : S × Fin n := (⟨u₀, hu₀⟩, i₀)
  let k₀ : S × Fin n → ℤ := fun p ↦ ⌊c_star p.1.1 p.2 / η⌋
  let k : S → Fin n → ℤ := fun u i ↦
    if (u, i) = p₀ then -∑ p ∈ (Finset.univ : Finset (S × Fin n)).erase p₀, k₀ p
    else k₀ (u, i)
  let c : Place K → Fin n → ℝ :=
    fun u i ↦ if hu : u ∈ S then (k ⟨u, hu⟩ i : ℝ) * η else 0
  have hsum_k : ∑ p : S × Fin n, k p.1 p.2 = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)]
    have hrest :
        ∑ p ∈ (Finset.univ : Finset (S × Fin n)).erase p₀, k p.1 p.2 =
          ∑ p ∈ (Finset.univ : Finset (S × Fin n)).erase p₀, k₀ p := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      simp [k, (Finset.mem_erase.mp hp).1]
    rw [hrest]
    simp [k]
  have hsum_c : ∑ u ∈ S, ∑ i : Fin n, c u i = 0 := by
    have h1 : ∑ u ∈ S, ∑ i : Fin n, c u i = ∑ p : S × Fin n, (k p.1 p.2 : ℝ) * η := by
      rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort S (fun u ↦ ∑ i : Fin n, c u i)]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      simp [c, u.2]
    rw [h1, ← Finset.sum_mul, ← Int.cast_sum, hsum_k, Int.cast_zero, zero_mul]
  have hdiff_ne (p : S × Fin n) (hp : p ≠ p₀) :
      0 ≤ c_star p.1.1 p.2 - c p.1.1 p.2 ∧ c_star p.1.1 p.2 - c p.1.1 p.2 < η := by
    have hcp : c p.1.1 p.2 = (k₀ p : ℝ) * η := by simp [c, k, hp, p.1.2]
    rw [hcp]
    have hfl1 : (k₀ p : ℝ) ≤ c_star p.1.1 p.2 / η := Int.floor_le _
    have hfl2 : c_star p.1.1 p.2 / η < (k₀ p : ℝ) + 1 := Int.lt_floor_add_one _
    have h1 : (k₀ p : ℝ) * η ≤ c_star p.1.1 p.2 := (le_div_iff₀ hη).mp hfl1
    have h2 : c_star p.1.1 p.2 < ((k₀ p : ℝ) + 1) * η := (div_lt_iff₀ hη).mp hfl2
    exact ⟨by linarith, by linarith⟩
  have hdiff_p₀_eq :
      c p₀.1.1 p₀.2 - c_star p₀.1.1 p₀.2 =
        ∑ p ∈ (Finset.univ : Finset (S × Fin n)).erase p₀,
          (c_star p.1.1 p.2 - c p.1.1 p.2) := by
    have hsum_diff : ∑ p : S × Fin n, (c_star p.1.1 p.2 - c p.1.1 p.2) = 0 := by
      rw [Finset.sum_sub_distrib]
      have hcs : ∑ p : S × Fin n, c_star p.1.1 p.2 = 0 := by
        rw [Fintype.sum_prod_type, Finset.sum_coe_sort S (fun u ↦ ∑ i : Fin n, c_star u i)]
        exact hsum0
      have hc' : ∑ p : S × Fin n, c p.1.1 p.2 = 0 := by
        rw [Fintype.sum_prod_type, Finset.sum_coe_sort S (fun u ↦ ∑ i : Fin n, c u i)]
        exact hsum_c
      rw [hcs, hc', sub_self]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)] at hsum_diff
    linarith
  have hdiff_p₀_nonneg : 0 ≤ c p₀.1.1 p₀.2 - c_star p₀.1.1 p₀.2 := by
    rw [hdiff_p₀_eq]
    exact Finset.sum_nonneg fun p hp ↦ (hdiff_ne p (Finset.mem_erase.mp hp).1).1
  have hdiff_p₀_le : c p₀.1.1 p₀.2 - c_star p₀.1.1 p₀.2 ≤ (S.card * n : ℝ) * η := by
    rw [hdiff_p₀_eq]
    calc ∑ p ∈ (Finset.univ : Finset (S × Fin n)).erase p₀,
            (c_star p.1.1 p.2 - c p.1.1 p.2)
        ≤ ∑ _p ∈ (Finset.univ : Finset (S × Fin n)).erase p₀, η :=
          Finset.sum_le_sum fun p hp ↦ (hdiff_ne p (Finset.mem_erase.mp hp).1).2.le
      _ = (((Finset.univ : Finset (S × Fin n)).erase p₀).card : ℝ) * η := by
          simp
      _ ≤ (Fintype.card (S × Fin n) : ℝ) * η := by
          gcongr
          exact_mod_cast Finset.card_erase_le
      _ = (S.card * n : ℝ) * η := by
          simp [Fintype.card_prod]
  have hsub : ∀ u ∈ S, ∀ i : Fin n, c_star u i - c u i ≤ η := fun u hu i ↦ by
    by_cases hp : (⟨u, hu⟩, i) = p₀
    · have h0 : c_star u i - c u i ≤ 0 := by
        have := hdiff_p₀_nonneg
        rw [← hp] at this
        linarith
      exact h0.trans hη.le
    · exact (hdiff_ne (⟨u, hu⟩, i) hp).2.le
  have habs_diff :
      ∑ p : S × Fin n, |c p.1.1 p.2 - c_star p.1.1 p.2| ≤ 2 * (S.card * n : ℝ) * η := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀), abs_of_nonneg hdiff_p₀_nonneg]
    have hrest :
        ∑ p ∈ (Finset.univ : Finset (S × Fin n)).erase p₀, |c p.1.1 p.2 - c_star p.1.1 p.2| =
          c p₀.1.1 p₀.2 - c_star p₀.1.1 p₀.2 := by
      rw [hdiff_p₀_eq]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [abs_sub_comm, abs_of_nonneg (hdiff_ne p (Finset.mem_erase.mp hp).1).1]
    rw [hrest]
    linarith
  have hc_abs : ∑ u ∈ S, ∑ i : Fin n, |c u i| ≤ C + 2 * (S.card * n : ℝ) * η := by
    have hrew : ∑ u ∈ S, ∑ i : Fin n, |c u i| = ∑ p : S × Fin n, |c p.1.1 p.2| := by
      rw [Fintype.sum_prod_type, Finset.sum_coe_sort S (fun u ↦ ∑ i : Fin n, |c u i|)]
    have hcs_rew :
        ∑ p : S × Fin n, |c_star p.1.1 p.2| = ∑ u ∈ S, ∑ i : Fin n, |c_star u i| := by
      rw [Fintype.sum_prod_type, Finset.sum_coe_sort S (fun u ↦ ∑ i : Fin n, |c_star u i|)]
    rw [hrew]
    calc ∑ p : S × Fin n, |c p.1.1 p.2|
        ≤ ∑ p : S × Fin n, (|c_star p.1.1 p.2| + |c p.1.1 p.2 - c_star p.1.1 p.2|) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          have htri := abs_add_le (c_star p.1.1 p.2) (c p.1.1 p.2 - c_star p.1.1 p.2)
          simpa using htri
      _ = (∑ p : S × Fin n, |c_star p.1.1 p.2|) +
            ∑ p : S × Fin n, |c p.1.1 p.2 - c_star p.1.1 p.2| := Finset.sum_add_distrib
      _ ≤ C + 2 * (S.card * n : ℝ) * η := by rw [hcs_rew]; linarith
  refine ⟨k, hsum_c, hsub, hc_abs, fun u i ↦ ?_⟩
  have hle_sum : |c u.1 i| ≤ ∑ v ∈ S, ∑ j : Fin n, |c v j| := by
    calc |c u.1 i| ≤ ∑ j : Fin n, |c u.1 j| :=
          Finset.single_le_sum (f := fun j ↦ |c u.1 j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
      _ ≤ ∑ v ∈ S, ∑ j : Fin n, |c v j| :=
          Finset.single_le_sum (f := fun v ↦ ∑ j : Fin n, |c v j|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) u.2
  have hku : |(k u i : ℝ)| * η = |c u.1 i| := by
    simp [c, u.2, abs_mul, abs_of_pos hη]
  exact (le_div_iff₀ hη).mpr (by rw [hku]; exact hle_sum.trans hc_abs)

/-- Floor grid rounding without a zero-sum constraint: `k u i = ⌊c_star u i / η⌋` gives
`c u i ≤ c_star u i`, `c_star u i - c u i ≤ η`, `∑ |c| ≤ C + (S.card * n) * η`, and
`|k u i| ≤ (C + (S.card * n) * η) / η`. -/
theorem exists_floor_grid_approx {K : Type*} [Field K]
    [DecidableEq (Place K)]
    {n : ℕ} {S : Finset (Place K)}
    (c_star : Place K → Fin n → ℝ) {C η : ℝ} (hη : 0 < η)
    (habs : ∑ u ∈ S, ∑ i : Fin n, |c_star u i| ≤ C) :
    ∃ k : S → Fin n → ℤ,
      let c : Place K → Fin n → ℝ :=
        fun u i ↦ if hu : u ∈ S then (k ⟨u, hu⟩ i : ℝ) * η else 0
      (∀ u ∈ S, ∀ i : Fin n, c u i ≤ c_star u i) ∧
      (∀ u ∈ S, ∀ i : Fin n, c_star u i - c u i ≤ η) ∧
      (∑ u ∈ S, ∑ i : Fin n, |c u i| ≤ C + (S.card * n : ℝ) * η) ∧
      (∀ (u : S) (i : Fin n),
        |(k u i : ℝ)| ≤ (C + (S.card * n : ℝ) * η) / η) := by
  let k : S → Fin n → ℤ := fun u i ↦ ⌊c_star u.1 i / η⌋
  let c : Place K → Fin n → ℝ :=
    fun u i ↦ if hu : u ∈ S then (k ⟨u, hu⟩ i : ℝ) * η else 0
  have hle (u : Place K) (hu : u ∈ S) (i : Fin n) : c u i ≤ c_star u i := by
    simp only [c, hu, ↓reduceDIte, k]
    exact (le_div_iff₀ hη).mp (Int.floor_le _)
  have hsub (u : Place K) (hu : u ∈ S) (i : Fin n) : c_star u i - c u i ≤ η := by
    simp only [c, hu, ↓reduceDIte, k]
    have hlt : c_star u i / η < (⌊c_star u i / η⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have := (div_lt_iff₀ hη).mp hlt
    linarith
  have hc_abs : ∑ u ∈ S, ∑ i : Fin n, |c u i| ≤ C + (S.card * n : ℝ) * η := by
    calc ∑ u ∈ S, ∑ i : Fin n, |c u i|
        ≤ ∑ u ∈ S, ∑ i : Fin n, (|c_star u i| + η) := by
          refine Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun i _ ↦ ?_
          have h1 : |c u i - c_star u i| ≤ η := by
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hle u hu i))]
            exact hsub u hu i
          have htri := abs_add_le (c_star u i) (c u i - c_star u i)
          simpa using htri.trans (by linarith)
      _ = (∑ u ∈ S, ∑ i : Fin n, |c_star u i|) + (S.card * n : ℝ) * η := by
          simp [Finset.sum_add_distrib, mul_assoc]
      _ ≤ C + (S.card * n : ℝ) * η := by linarith
  refine ⟨k, hle, hsub, hc_abs, fun u i ↦ ?_⟩
  have hle_sum : |c u.1 i| ≤ ∑ v ∈ S, ∑ j : Fin n, |c v j| := by
    calc |c u.1 i| ≤ ∑ j : Fin n, |c u.1 j| :=
          Finset.single_le_sum (f := fun j ↦ |c u.1 j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
      _ ≤ ∑ v ∈ S, ∑ j : Fin n, |c v j| :=
          Finset.single_le_sum (f := fun v ↦ ∑ j : Fin n, |c v j|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) u.2
  have hku : |(k u i : ℝ)| * η = |c u.1 i| := by
    simp [c, u.2, abs_mul, abs_of_pos hη]
  exact (le_div_iff₀ hη).mpr (by rw [hku]; exact hle_sum.trans hc_abs)

end GridAndPerturbation

/-! ### Section 2: Local Normalization and Determinant Bounds -/

section LocalNormBounds

theorem nat_factorial_le_pow (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (k + 1) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ k) k))

theorem prod_placeArchFactor_le {K : Type*} [Field K] [NumberField K]
    {C : ℝ} (hC : 1 ≤ C) (S : Finset (Place K)) :
    ∏ v ∈ S, placeArchFactor C v ≤ C := by
  classical
  have hfin := hasFiniteMulSupport_placeArchFactor (K := K) C
  let T : Finset (Place K) := S ∪ hfin.toFinset
  have hT_eq : ∏ v ∈ T, placeArchFactor C v = C := by
    rw [← finprod_eq_prod_of_mulSupport_subset _
      (fun v hv ↦ Finset.mem_coe.mpr (Finset.mem_union_right _ (hfin.mem_toFinset.mpr hv)))]
    exact finprod_placeArchFactor_eq (zero_lt_one.trans_le hC)
  have hsub : S ⊆ T := Finset.subset_union_left
  have h1 : 1 ≤ ∏ v ∈ T \ S, placeArchFactor C v :=
    one_le_finset_prod fun v _ ↦ one_le_placeArchFactor hC v
  calc ∏ v ∈ S, placeArchFactor C v
      ≤ (∏ v ∈ T \ S, placeArchFactor C v) * ∏ v ∈ S, placeArchFactor C v :=
        le_mul_of_one_le_left
          (Finset.prod_nonneg fun v _ ↦ zero_le_one.trans (one_le_placeArchFactor hC v)) h1
    _ = ∏ v ∈ T, placeArchFactor C v := Finset.prod_sdiff hsub
    _ = C := hT_eq

/-- Local Cauchy bound: `normAbs u (a ⬝ᵥ x) ≤ placeArchFactor n u * (⨆ j, normAbs u (a j)) *
(⨆ j, normAbs u (x j))`. -/
theorem normAbs_dotProduct_le {K : Type*} [Field K] [NumberField K]
    {n : ℕ} (hn : 1 ≤ n) (u : Place K) (a x : Fin n → K) :
    normAbs u (a ⬝ᵥ x) ≤
      placeArchFactor (n : ℝ) u * (⨆ j : Fin n, normAbs u (a j)) *
        (⨆ j : Fin n, normAbs u (x j)) := by
  have h1 := normAbs_sum_le u (Finset.univ : Finset (Fin n)) (fun j ↦ a j * x j)
  have hmax' : max (1 : ℝ) ((Finset.univ : Finset (Fin n)).card : ℝ) = (n : ℝ) := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact max_eq_right (by exact_mod_cast hn)
  rw [dotProduct]
  refine h1.trans ?_
  rw [hmax', mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (one_le_placeArchFactor
    (by exact_mod_cast hn) u))
  refine Real.iSup_le (fun j ↦ ?_) (mul_nonneg (Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _)
    (Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _))
  rw [map_mul]
  exact mul_le_mul
    (le_ciSup (f := fun k ↦ normAbs u (a k)) (Set.finite_range _).bddAbove j.1)
    (le_ciSup (f := fun k ↦ normAbs u (x k)) (Set.finite_range _).bddAbove j.1)
    (normAbs_nonneg _ _) (Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _)

/-- Local Leibniz bound on `normAbs w (Matrix.of A).det`:
`normAbs w (Matrix.of A).det ≤ placeArchFactor n! w * ∏ i, ⨆ j, normAbs w (A i j)`. -/
theorem normAbs_det_le_prod_iSup {K : Type*} [Field K] [NumberField K]
    {n : ℕ} (w : Place K) (A : Fin n → Fin n → K) :
    normAbs w (Matrix.of A).det ≤
      placeArchFactor (n.factorial : ℝ) w * ∏ i : Fin n, ⨆ j : Fin n, normAbs w (A i j) := by
  rw [Matrix.det_apply]
  have h1 := normAbs_sum_le w (Finset.univ : Finset (Equiv.Perm (Fin n)))
    (fun σ ↦ Equiv.Perm.sign σ • ∏ i : Fin n, (Matrix.of A) (σ i) i)
  have hcard : max (1 : ℝ) ((Finset.univ : Finset (Equiv.Perm (Fin n))).card : ℝ) =
      (n.factorial : ℝ) := by
    simp only [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    exact max_eq_right (Nat.one_le_cast.mpr (Nat.factorial_pos n))
  refine h1.trans ?_
  rw [hcard]
  refine mul_le_mul_of_nonneg_left ?_
    (zero_le_one.trans (one_le_placeArchFactor (Nat.one_le_cast.mpr (Nat.factorial_pos n)) w))
  refine Real.iSup_le (fun σ ↦ ?_)
    (Finset.prod_nonneg fun _ _ ↦ Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _)
  have hsign : normAbs w (Equiv.Perm.sign σ.1 • ∏ i : Fin n, (Matrix.of A) (σ.1 i) i) =
      normAbs w (∏ i : Fin n, A (σ.1 i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ.1) with h | h <;> simp [h]
  rw [hsign, _root_.map_prod]
  have hperm : ∏ i : Fin n, ⨆ j : Fin n, normAbs w (A (σ.1 i) j) =
      ∏ i : Fin n, ⨆ j : Fin n, normAbs w (A i j) :=
    Equiv.prod_comp σ.1 (fun i ↦ ⨆ j : Fin n, normAbs w (A i j))
  rw [← hperm]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ normAbs_nonneg _ _) fun i _ ↦
    le_ciSup (f := fun j ↦ normAbs w (A (σ.1 i) j)) (Set.finite_range _).bddAbove i

/-- Product-formula lower bound on `normAbs u (Matrix.of A).det` for a normalized invertible
matrix `A` whose rows have absolute height `≤ M`:
`((n! : ℝ) * M ^ n)⁻¹ ≤ normAbs u (Matrix.of A).det`. -/
theorem inv_factorial_mul_pow_le_normAbs_det {K : Type*} [Field K] [NumberField K]
    {n : ℕ} (u : Place K) {A : Fin n → Fin n → K} {M : ℝ}
    (hM1 : 1 ≤ M) (hdet : (Matrix.of A).det ≠ 0)
    (hnorm : ∀ i : Fin n, ∃ j : Fin n, A i j = 1)
    (hM : ∀ i : Fin n, twistedHeight (coordForms K n) 0 1 (A i) ≤ M) :
    ((n.factorial : ℝ) * M ^ n)⁻¹ ≤ normAbs u (Matrix.of A).det := by
  classical
  have hrow_ne (i : Fin n) : A i ≠ 0 := by
    obtain ⟨j, hj⟩ := hnorm i
    intro h0; exact (one_ne_zero (α := K)) (by simpa [hj] using congrFun h0 j)
  let g : Place K → ℝ := fun w ↦
    placeArchFactor (n.factorial : ℝ) w * ∏ i : Fin n, ⨆ j : Fin n, normAbs w (A i j)
  have hg1 (w : Place K) : 1 ≤ g w :=
    one_le_mul_of_one_le_of_one_le
      (one_le_placeArchFactor (Nat.one_le_cast.mpr (Nat.factorial_pos n)) w)
      (one_le_finset_prod fun i _ ↦ one_le_iSup_normAbs_of_exists_eq_one (hnorm i) w)
  have hfin_pf := hasFiniteMulSupport_placeArchFactor (K := K) (n.factorial : ℝ)
  have hfin_row (i : Fin n) :
      Function.HasFiniteMulSupport (fun w : Place K ↦ ⨆ j : Fin n, normAbs w (A i j)) :=
    hasFiniteMulSupport_iSup_normAbs (hrow_ne i)
  have hfin_det := hasFiniteMulSupport_normAbs hdet
  let T : Finset (Place K) :=
    insert u (hfin_det.toFinset ∪ (hfin_pf.toFinset ∪
      Finset.univ.biUnion fun i : Fin n ↦ (hfin_row i).toFinset))
  have hprod_g : ∏ w ∈ T, g w ≤ (n.factorial : ℝ) * M ^ n := by
    simp only [g, Finset.prod_mul_distrib, Finset.prod_comm (s := T) (t := Finset.univ)]
    have hpf_eq : ∏ w ∈ T, placeArchFactor (n.factorial : ℝ) w = (n.factorial : ℝ) := by
      rw [← finprod_eq_prod_of_mulSupport_subset _
        (fun w hw ↦ Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_union_left _ (hfin_pf.mem_toFinset.mpr hw)))))]
      exact finprod_placeArchFactor_eq (Nat.cast_pos.mpr (Nat.factorial_pos n))
    have hrow_eq (i : Fin n) :
        ∏ w ∈ T, ⨆ j : Fin n, normAbs w (A i j) = twistedHeight (coordForms K n) 0 1 (A i) := by
      rw [twistedHeight_of_ne_zero (hrow_ne i)]
      simp_rw [twistedLocalHeight_coordForms_zero]
      exact (finprod_eq_prod_of_mulSupport_subset _ fun w hw ↦ Finset.mem_coe.mpr
        (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (hfin_row i).mem_toFinset.mpr hw⟩))))).symm
    rw [hpf_eq]
    simp_rw [hrow_eq]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc ∏ i : Fin n, twistedHeight (coordForms K n) 0 1 (A i)
        ≤ ∏ _i : Fin n, M := Finset.prod_le_prod₀
            (fun i _ ↦ twistedHeight_nonneg zero_le_one (A i)) (fun i _ ↦ hM i)
      _ = M ^ n := by simp
  have hprod_one : ∏ w ∈ T, normAbs w (Matrix.of A).det = 1 := by
    rw [← finprod_eq_prod_of_mulSupport_subset _
      (fun w hw ↦ Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (hfin_det.mem_toFinset.mpr hw))))]
    exact finprod_normAbs_eq_one hdet
  have h1_le : 1 ≤ normAbs u (Matrix.of A).det * ((n.factorial : ℝ) * M ^ n) := by
    calc (1 : ℝ) = ∏ w ∈ T, normAbs w (Matrix.of A).det := hprod_one.symm
      _ = normAbs u (Matrix.of A).det * ∏ w ∈ T.erase u, normAbs w (Matrix.of A).det :=
          (Finset.mul_prod_erase T _ (Finset.mem_insert_self u _)).symm
      _ ≤ normAbs u (Matrix.of A).det * ∏ w ∈ T.erase u, g w :=
          mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod₀ (fun _ _ ↦ normAbs_nonneg _ _)
              fun w _ ↦ normAbs_det_le_prod_iSup w A)
            (normAbs_nonneg _ _)
      _ ≤ normAbs u (Matrix.of A).det * (g u * ∏ w ∈ T.erase u, g w) :=
          mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_left
              (Finset.prod_nonneg fun w _ ↦ zero_le_one.trans (hg1 w)) (hg1 u))
            (normAbs_nonneg _ _)
      _ = normAbs u (Matrix.of A).det * ∏ w ∈ T, g w := by
          rw [Finset.mul_prod_erase T g (Finset.mem_insert_self u _)]
      _ ≤ normAbs u (Matrix.of A).det * ((n.factorial : ℝ) * M ^ n) :=
          mul_le_mul_of_nonneg_left hprod_g (normAbs_nonneg _ _)
  have hden_pos : 0 < (n.factorial : ℝ) * M ^ n := by
    have hfp : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hMp : 0 < M := zero_lt_one.trans_le hM1
    positivity
  rwa [inv_le_iff_one_le_mul₀' hden_pos, mul_comm]

end LocalNormBounds

end NumberField
