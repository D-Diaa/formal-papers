/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.Partition.MeanderDeterminant
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Algebra.Order.Floor

import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kronecker Linear Independence and Weingarten Truncated-Character Asymptotics

Linear-independence criteria for Kronecker partition indicator vectors from Gram determinants, the
`s`-divisible noncrossing partition families `NC^{(s)}(k)`, and the universal Weingarten asymptotic
trace formula for truncated character moments over arbitrary finite partition families:

1. **`s`-divisible noncrossing partition families**: `Finpartition.ncDivisibleFinset s k`
   (`NC^{(s)}(k)`), recovering `NC(k)` at `s = 1` and `NC_even(k)` at `s = 2`, and always contained
   in `NC(k)`.
2. **Strict join block bound and Kronecker Gram linear independence**: for distinct partitions
   `P ≠ Q`, `2 * #(P ⊔ Q).parts < #P.parts + #Q.parts`; whenever `det G_{D, N} ≠ 0` over a field
   `K`, the Kronecker indicator vectors `(ξ_P)_{P ∈ D}` in `(ι → Fin N) → K` are `K`-linearly
   independent and span a subspace of dimension `#D` (and likewise for any subset `D' ⊆ D`).
3. **Universal Weingarten truncated-character asymptotic formula**: for any finite family `D` of
   partitions of `Fin k` and real truncation parameter `t ≥ 0`,
   `lim_{N → ∞} Tr((G_{D, N})⁻¹ * G_{D, ⌊t * N⌋₊}) = ∑ P ∈ D, t ^ #P.parts`.

## Main declarations

* `Finpartition.ncDivisibleFinset`, `Finpartition.mem_ncDivisibleFinset_iff`,
  `Finpartition.ncDivisibleFinset_one`, `Finpartition.ncDivisibleFinset_two`,
  `Finpartition.ncDivisibleFinset_subset_ncFinset`: `s`-divisible noncrossing partition families.
* `Finpartition.two_mul_card_parts_sup_lt_of_ne`,
  `Finpartition.linearIndependent_kroneckerInd_of_det_ne_zero`,
  `Finpartition.finrank_span_kroneckerInd_of_det_ne_zero`,
  `Finpartition.linearIndependent_kroneckerInd_of_subset`,
  `Finpartition.trace_inv_gramMatrixSubfamily_self`: strict join block bound, Kronecker linear
  independence, span dimension `#D`, and untruncated Weingarten trace `#D`.
* `Finpartition.tendsto_trace_inv_gramMatrixSubfamily_mul_floor`: universal Weingarten asymptotic
  limit `∑ P ∈ D, t ^ #P.parts` for truncated character moments.
-/

public section

open Filter Finset Topology

namespace Finpartition

/-! ### 1. `s`-divisible noncrossing partition families `NC^{(s)}(k)` -/

section DivisibleNoncrossing

/-- Finite family `NC^{(s)}(k)` of noncrossing partitions of `univ : Finset (Fin k)` every block of
which has cardinality divisible by `s`. -/
def ncDivisibleFinset (s k : ℕ) : Finset (Finpartition (univ : Finset (Fin k))) :=
  univ.filter fun P ↦ P.IsNoncrossing ∧ ∀ B ∈ P.parts, s ∣ #B

/-- Membership characterization for `Finpartition.ncDivisibleFinset`. -/
@[simp, grind =]
theorem mem_ncDivisibleFinset_iff {s k : ℕ} {P : Finpartition (univ : Finset (Fin k))} :
    P ∈ ncDivisibleFinset s k ↔ P.IsNoncrossing ∧ ∀ B ∈ P.parts, s ∣ #B := by
  simp [ncDivisibleFinset]

/-- At `s = 1`, `ncDivisibleFinset 1 k = ncFinset k`. -/
@[simp, grind =]
theorem ncDivisibleFinset_one (k : ℕ) : ncDivisibleFinset 1 k = ncFinset k := by
  ext P; simp

/-- At `s = 2`, `ncDivisibleFinset 2 k = ncEvenFinset k`. -/
@[simp, grind =]
theorem ncDivisibleFinset_two (k : ℕ) : ncDivisibleFinset 2 k = ncEvenFinset k := by
  ext P; simp [even_iff_two_dvd]

/-- Every `s`-divisible noncrossing partition belongs to `ncFinset k`. -/
theorem ncDivisibleFinset_subset_ncFinset (s k : ℕ) :
    ncDivisibleFinset s k ⊆ ncFinset k := by
  intro P hP
  exact mem_ncFinset_iff.mpr (mem_ncDivisibleFinset_iff.mp hP).1

end DivisibleNoncrossing

/-! ### 2. Strict join block bound and Kronecker Gram linear independence -/

section KroneckerLinearIndependence

open PaperLib.Finpartition (kroneckerInd gramEntry_def sum_kroneckerInd_mul_eq_gramEntry)

/-- **Strict join block bound**: for any two distinct partitions `P ≠ Q` of a finite set `s`,
`2 * #(P ⊔ Q).parts < #P.parts + #Q.parts`. -/
theorem two_mul_card_parts_sup_lt_of_ne {α : Type*} [DecidableEq α] {s : Finset α}
    {P Q : Finpartition s} (hne : P ≠ Q) :
    2 * #(P ⊔ Q).parts < #P.parts + #Q.parts := by
  have hPle : #(P ⊔ Q).parts ≤ #P.parts := card_parts_le_of_le le_sup_left
  have hQle : #(P ⊔ Q).parts ≤ #Q.parts := card_parts_le_of_le le_sup_right
  by_cases hPeq : P = P ⊔ Q
  · have hQlt : Q < P ⊔ Q := lt_of_le_of_ne le_sup_right fun hQeq ↦ hne (hPeq.trans hQeq.symm)
    have hlt := card_parts_lt_of_lt hQlt
    omega
  · have hPlt : P < P ⊔ Q := lt_of_le_of_ne le_sup_left hPeq
    have hlt := card_parts_lt_of_lt hPlt
    omega

/-- **Kronecker Gram linear-independence criterion**: over any field `K`, if
`det (gramMatrixSubfamily K N D) ≠ 0`, then the Kronecker indicator vectors
`(fun s : ι → Fin N ↦ kroneckerInd K P.1 s)_{P ∈ D}` are `K`-linearly independent. -/
theorem linearIndependent_kroneckerInd_of_det_ne_zero
    {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] {N : ℕ}
    {D : Finset (Finpartition (univ : Finset ι))}
    (hdet : (gramMatrixSubfamily K N D).det ≠ 0) :
    LinearIndependent K (fun (P : D) (s : ι → Fin N) ↦ kroneckerInd K P.1 s) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let G : Matrix D D K := gramMatrixSubfamily K N D
  let Rg : Matrix Unit D K := Matrix.of fun _ P ↦ g P
  have hRgG : Rg * G = 0 := by
    ext ⟨⟩ Q
    simp only [Rg, G, gramMatrixSubfamily_apply, Matrix.mul_apply, Matrix.of_apply,
      Matrix.zero_apply]
    have hsum : ∑ P : D, g P * (N : K) ^ #(P.1 ⊔ Q.1).parts =
        ∑ s : ι → Fin N, (∑ P : D, g P • (fun t : ι → Fin N ↦ kroneckerInd K P.1 t)) s *
          kroneckerInd K Q.1 s := by
      simp_rw [← gramEntry_def, ← sum_kroneckerInd_mul_eq_gramEntry, Finset.mul_sum,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    rw [hsum, hg]
    simp
  have hRg_zero : Rg = 0 := by
    calc Rg = Rg * 1 := (Matrix.mul_one Rg).symm
      _ = Rg * (G * G⁻¹) := by rw [Matrix.mul_nonsing_inv G hdet.isUnit]
      _ = (Rg * G) * G⁻¹ := (Matrix.mul_assoc Rg G G⁻¹).symm
      _ = 0 := by rw [hRgG, Matrix.zero_mul]
  intro P
  simpa [Rg] using congrArg (fun M : Matrix Unit D K ↦ M () P) hRg_zero

/-- **Span dimension of Kronecker indicator vectors**: when `det G_{D, N} ≠ 0` over a field `K`, the
subspace spanned by `(ξ_P)_{P ∈ D}` in `(ι → Fin N) → K` has dimension `#D`. -/
theorem finrank_span_kroneckerInd_of_det_ne_zero
    {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] {N : ℕ}
    {D : Finset (Finpartition (univ : Finset ι))}
    (hdet : (gramMatrixSubfamily K N D).det ≠ 0) :
    Module.finrank K
      (Submodule.span K
        (Set.range (fun (P : D) (s : ι → Fin N) ↦ kroneckerInd K P.1 s))) = #D := by
  rw [finrank_span_eq_card (linearIndependent_kroneckerInd_of_det_ne_zero hdet), Fintype.card_coe]

/-- **Subset monotonicity of Kronecker linear independence**: if `det G_{D, N} ≠ 0` over `K` and
`D' ⊆ D`, then `(ξ_P)_{P ∈ D'}` is also `K`-linearly independent. -/
theorem linearIndependent_kroneckerInd_of_subset
    {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] {N : ℕ}
    {D' D : Finset (Finpartition (univ : Finset ι))}
    (hsub : D' ⊆ D) (hdet : (gramMatrixSubfamily K N D).det ≠ 0) :
    LinearIndependent K (fun (P : D') (s : ι → Fin N) ↦ kroneckerInd K P.1 s) :=
  (linearIndependent_kroneckerInd_of_det_ne_zero hdet).comp
    (fun P : D' ↦ ⟨P.1, hsub P.2⟩)
    (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))

/-- **Untruncated Weingarten trace**: whenever `det G_{D, N} ≠ 0` in `ℝ`,
`Tr((G_{D, N})⁻¹ * G_{D, N}) = #D`. -/
theorem trace_inv_gramMatrixSubfamily_self
    {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    {D : Finset (Finpartition (univ : Finset ι))}
    (hdet : (gramMatrixSubfamily ℝ N D).det ≠ 0) :
    ((gramMatrixSubfamily ℝ N D)⁻¹ * gramMatrixSubfamily ℝ N D).trace = (#D : ℝ) := by
  rw [Matrix.nonsing_inv_mul _ hdet.isUnit, Matrix.trace_one, Fintype.card_coe]

end KroneckerLinearIndependence

/-! ### 3. Universal Weingarten truncated-character asymptotic formula -/

section WeingartenAsymptotics

private lemma tendsto_sum_atTop {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (g i))) :
    Tendsto (fun N ↦ ∑ i ∈ s, f i N) atTop (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma tendsto_prod_atTop {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (g i))) :
    Tendsto (fun N ↦ ∏ i ∈ s, f i N) atTop (nhds (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (mem_insert_self a s)).mul (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma tendsto_det_of_tendsto_entries {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℕ → Matrix n n ℝ} {L : Matrix n n ℝ}
    (h : ∀ i j : n, Tendsto (fun N ↦ M N i j) atTop (nhds (L i j))) :
    Tendsto (fun N ↦ (M N).det) atTop (nhds L.det) := by
  simp only [Matrix.det_apply]
  refine tendsto_sum_atTop _ fun σ _ ↦ ?_
  simpa only [Units.smul_def, zsmul_eq_mul] using
    tendsto_const_nhds.mul (tendsto_prod_atTop _ fun i _ ↦ h (σ i) i)

private lemma tendsto_adjugate_of_tendsto_entries {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℕ → Matrix n n ℝ} {L : Matrix n n ℝ}
    (h : ∀ i j : n, Tendsto (fun N ↦ M N i j) atTop (nhds (L i j))) (i j : n) :
    Tendsto (fun N ↦ (M N).adjugate i j) atTop (nhds (L.adjugate i j)) := by
  simp only [Matrix.adjugate_apply]
  refine tendsto_det_of_tendsto_entries fun r c ↦ ?_
  by_cases hrj : r = j
  · subst hrj
    simp only [Matrix.updateRow_self]
    exact tendsto_const_nhds
  · simp only [Matrix.updateRow_ne hrj]
    exact h r c

private lemma tendsto_floor_div_natCast {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N : ℕ ↦ (⌊t * (N : ℝ)⌋₊ : ℝ) / (N : ℝ)) atTop (nhds t) := by
  have hlow : Tendsto (fun N : ℕ ↦ t - (1 : ℝ) / (N : ℝ)) atTop (nhds t) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hlt : t * (N : ℝ) - 1 ≤ (⌊t * (N : ℝ)⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one (t * (N : ℝ))]
    calc t - (1 : ℝ) / (N : ℝ)
        = (t * (N : ℝ) - 1) / (N : ℝ) := by field_simp
      _ ≤ (⌊t * (N : ℝ)⌋₊ : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right hlt hNpos.le
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hle : (⌊t * (N : ℝ)⌋₊ : ℝ) ≤ t * (N : ℝ) :=
      Nat.floor_le (mul_nonneg ht hNpos.le)
    exact (div_le_iff₀ hNpos).mpr hle

/-- **Universal Weingarten truncated-character asymptotic formula**: for any finite family `D` of
partitions of `Fin k` and real truncation parameter `t ≥ 0`,
`lim_{N → ∞} Tr((G_{D, N})⁻¹ * G_{D, ⌊t * N⌋₊}) = ∑ P ∈ D, t ^ #P.parts`. -/
theorem tendsto_trace_inv_gramMatrixSubfamily_mul_floor
    {k : ℕ} (D : Finset (Finpartition (univ : Finset (Fin k)))) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto
      (fun N : ℕ ↦
        ((gramMatrixSubfamily ℝ N D)⁻¹ * gramMatrixSubfamily ℝ ⌊t * (N : ℝ)⌋₊ D).trace)
      atTop (nhds (∑ P ∈ D, t ^ #P.parts)) := by
  let sN (N : ℕ) : ℝ := Real.sqrt (N : ℝ)
  let Δ (N : ℕ) : Matrix D D ℝ := Matrix.diagonal fun P : D ↦ (sN N)⁻¹ ^ #P.1.parts
  let Δinv (N : ℕ) : Matrix D D ℝ := Matrix.diagonal fun P : D ↦ (sN N) ^ #P.1.parts
  let A (N : ℕ) : Matrix D D ℝ := Δ N * gramMatrixSubfamily ℝ N D * Δ N
  let B (N : ℕ) : Matrix D D ℝ := Δ N * gramMatrixSubfamily ℝ ⌊t * (N : ℝ)⌋₊ D * Δ N
  have hsN_ne : ∀ {N : ℕ}, 1 ≤ N → sN N ≠ 0 := fun {N} hN ↦
    Real.sqrt_ne_zero'.mpr (by exact_mod_cast hN)
  have hΔ_mul_inv : ∀ {N : ℕ}, 1 ≤ N → Δ N * Δinv N = 1 := by
    intro N hN
    ext P Q
    simp only [Δ, Δinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hPQ
    · rw [← mul_pow, inv_mul_cancel₀ (hsN_ne hN), one_pow]
    · rfl
  have hA_entry : ∀ {N : ℕ}, 1 ≤ N → ∀ P Q : D,
      A N P Q =
        (sN N)⁻¹ ^ #P.1.parts * (sN N ^ (2 * #(P.1 ⊔ Q.1).parts)) * (sN N)⁻¹ ^ #Q.1.parts := by
    intro N _ P Q
    simp only [A, Δ, Matrix.mul_diagonal, Matrix.diagonal_mul, gramMatrixSubfamily_apply]
    have hsq : (N : ℝ) = sN N ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg N)).symm
    rw [hsq, ← pow_mul]
  have hA_diag : ∀ {N : ℕ}, 1 ≤ N → ∀ P : D, A N P P = 1 := by
    intro N hN P
    rw [hA_entry hN P P, sup_idem, two_mul, pow_add]
    have hne : sN N ^ #P.1.parts ≠ 0 := pow_ne_zero _ (hsN_ne hN)
    rw [inv_pow]
    field_simp
  have hA_tendsto : ∀ P Q : D,
      Tendsto (fun N ↦ A N P Q) atTop (nhds ((1 : Matrix D D ℝ) P Q)) := by
    intro P Q
    by_cases hPQ : P = Q
    · subst hPQ
      simp only [Matrix.one_apply_eq]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact (hA_diag hN P).symm
    · simp only [Matrix.one_apply_ne hPQ]
      have hlt : 2 * #(P.1 ⊔ Q.1).parts < #P.1.parts + #Q.1.parts :=
        two_mul_card_parts_sup_lt_of_ne (Subtype.coe_ne_coe.mpr hPQ)
      set d : ℕ := #P.1.parts + #Q.1.parts - 2 * #(P.1 ⊔ Q.1).parts
      have hd_pos : 1 ≤ d := by omega
      have hadd : #P.1.parts + #Q.1.parts = 2 * #(P.1 ⊔ Q.1).parts + d := by omega
      have hpow_eq : ∀ {N : ℕ}, 1 ≤ N → A N P Q = (sN N)⁻¹ ^ d := by
        intro N hN
        rw [hA_entry hN P Q]
        calc (sN N)⁻¹ ^ #P.1.parts * sN N ^ (2 * #(P.1 ⊔ Q.1).parts) * (sN N)⁻¹ ^ #Q.1.parts
            = (sN N)⁻¹ ^ (#P.1.parts + #Q.1.parts) * sN N ^ (2 * #(P.1 ⊔ Q.1).parts) := by
                rw [pow_add]; ring
          _ = (sN N)⁻¹ ^ (2 * #(P.1 ⊔ Q.1).parts) * (sN N)⁻¹ ^ d *
                sN N ^ (2 * #(P.1 ⊔ Q.1).parts) := by
                rw [hadd, pow_add]
          _ = ((sN N)⁻¹ * sN N) ^ (2 * #(P.1 ⊔ Q.1).parts) * (sN N)⁻¹ ^ d := by
                rw [mul_pow]; ring
          _ = (sN N)⁻¹ ^ d := by
                rw [inv_mul_cancel₀ (hsN_ne hN), one_pow, one_mul]
      have hinv_tendsto : Tendsto (fun N : ℕ ↦ (sN N)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      have hd_tendsto : Tendsto (fun N : ℕ ↦ (sN N)⁻¹ ^ d) atTop (nhds 0) := by
        simpa only [zero_pow (Nat.pos_iff_ne_zero.mp hd_pos)] using hinv_tendsto.pow d
      refine hd_tendsto.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact (hpow_eq hN).symm
  have hAdet_tendsto : Tendsto (fun N ↦ (A N).det) atTop (nhds 1) := by
    simpa only [Matrix.det_one] using tendsto_det_of_tendsto_entries hA_tendsto
  have hAinv_tendsto : ∀ P Q : D,
      Tendsto (fun N ↦ (A N)⁻¹ P Q) atTop (nhds ((1 : Matrix D D ℝ) P Q)) := by
    intro P Q
    have hadj := tendsto_adjugate_of_tendsto_entries hA_tendsto P Q
    rw [Matrix.adjugate_one] at hadj
    have hprod := (hAdet_tendsto.inv₀ one_ne_zero).mul hadj
    rw [inv_one, one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N _
    simp [Matrix.inv_def, Ring.inverse_eq_inv]
  have hB_eq : ∀ {N : ℕ}, 1 ≤ N → ∀ P Q : D,
      B N P Q = ((⌊t * (N : ℝ)⌋₊ : ℝ) / (N : ℝ)) ^ #(P.1 ⊔ Q.1).parts * A N P Q := by
    intro N hN P Q
    have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
    simp only [B, A, Δ, Matrix.mul_diagonal, Matrix.diagonal_mul, gramMatrixSubfamily_apply]
    have hfl : (⌊t * (N : ℝ)⌋₊ : ℝ) = ((⌊t * (N : ℝ)⌋₊ : ℝ) / (N : ℝ)) * (N : ℝ) := by
      field_simp
    conv_lhs => rw [hfl, mul_pow]
    ring
  let Bt : Matrix D D ℝ := Matrix.diagonal fun P : D ↦ t ^ #P.1.parts
  have hB_tendsto : ∀ P Q : D, Tendsto (fun N ↦ B N P Q) atTop (nhds (Bt P Q)) := by
    intro P Q
    have hprod := ((tendsto_floor_div_natCast ht).pow #(P.1 ⊔ Q.1).parts).mul (hA_tendsto P Q)
    have hlim_eq : t ^ #(P.1 ⊔ Q.1).parts * (1 : Matrix D D ℝ) P Q = Bt P Q := by
      by_cases hPQ : P = Q
      · subst hPQ; simp [Bt]
      · simp [Bt, hPQ]
    rw [hlim_eq] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (hB_eq hN P Q).symm
  have htr_AB : Tendsto (fun N ↦ ((A N)⁻¹ * B N).trace) atTop (nhds (∑ P ∈ D, t ^ #P.parts)) := by
    have hsum : Tendsto (fun N ↦ ∑ P : D, ∑ Q : D, (A N)⁻¹ P Q * B N Q P) atTop
        (nhds (∑ P : D, ∑ Q : D, (1 : Matrix D D ℝ) P Q * Bt Q P)) :=
      tendsto_sum_atTop _ fun P _ ↦
        tendsto_sum_atTop _ fun Q _ ↦ (hAinv_tendsto P Q).mul (hB_tendsto Q P)
    have hlim : (∑ P : D, ∑ Q : D, (1 : Matrix D D ℝ) P Q * Bt Q P) = ∑ P ∈ D, t ^ #P.parts := by
      have h1 : (∑ P : D, ∑ Q : D, (1 : Matrix D D ℝ) P Q * Bt Q P) = ∑ P : D, t ^ #P.1.parts := by
        refine Finset.sum_congr rfl fun P _ ↦ ?_
        rw [Fintype.sum_eq_single P (fun Q hQP ↦ by simp [Ne.symm hQP])]
        simp [Bt]
      rw [h1, sum_coe_sort D (fun P ↦ t ^ #P.parts)]
    rw [hlim] at hsum
    exact hsum
  have hAdet_ev : ∀ᶠ N in atTop, (A N).det ≠ 0 :=
    hAdet_tendsto.eventually_ne one_ne_zero
  refine htr_AB.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hAdet_ev] with N hN hAdet
  let G := gramMatrixSubfamily ℝ N D
  let Gt := gramMatrixSubfamily ℝ ⌊t * (N : ℝ)⌋₊ D
  have hMG : (Δ N * (A N)⁻¹ * Δ N) * G = 1 := by
    calc (Δ N * (A N)⁻¹ * Δ N) * G
        = (Δ N * (A N)⁻¹ * Δ N) * (G * (Δ N * Δinv N)) := by
            rw [hΔ_mul_inv hN, Matrix.mul_one]
      _ = Δ N * ((A N)⁻¹ * (Δ N * G * Δ N)) * Δinv N := by
            simp only [Matrix.mul_assoc]
      _ = Δ N * ((A N)⁻¹ * A N) * Δinv N := rfl
      _ = Δ N * 1 * Δinv N := by rw [Matrix.nonsing_inv_mul _ hAdet.isUnit]
      _ = 1 := by rw [Matrix.mul_one, hΔ_mul_inv hN]
  have hGunit : IsUnit G.det := by
    have hd := congrArg Matrix.det hMG
    rw [Matrix.det_mul, Matrix.det_one, mul_comm] at hd
    exact IsUnit.of_mul_eq_one _ hd
  have hGinv : G⁻¹ = Δ N * (A N)⁻¹ * Δ N := by
    calc G⁻¹ = 1 * G⁻¹ := (Matrix.one_mul _).symm
      _ = ((Δ N * (A N)⁻¹ * Δ N) * G) * G⁻¹ := by rw [hMG]
      _ = (Δ N * (A N)⁻¹ * Δ N) * (G * G⁻¹) := by rw [Matrix.mul_assoc]
      _ = Δ N * (A N)⁻¹ * Δ N := by rw [Matrix.mul_nonsing_inv _ hGunit, Matrix.mul_one]
  calc ((A N)⁻¹ * B N).trace
      = ((A N)⁻¹ * (Δ N * Gt * Δ N)).trace := rfl
    _ = (((A N)⁻¹ * (Δ N * Gt)) * Δ N).trace := by simp only [Matrix.mul_assoc]
    _ = (Δ N * ((A N)⁻¹ * (Δ N * Gt))).trace := Matrix.trace_mul_comm _ _
    _ = ((Δ N * (A N)⁻¹ * Δ N) * Gt).trace := by simp only [Matrix.mul_assoc]
    _ = (G⁻¹ * Gt).trace := by rw [hGinv]

end WeingartenAsymptotics

end Finpartition
