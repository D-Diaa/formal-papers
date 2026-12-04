/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.Combinatorics.Young.OfRowLens
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Cauchy
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.FullColumns
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# Casselman--Shalika Spherical Whittaker Unfolding and the Jacquet--Shalika Bound

Unramified local Casselman--Shalika spherical Whittaker combinatorics, mirabolic-versus-projection
Rankin--Selberg unfolding, and the unconditional Jacquet--Shalika unitary Whittaker $L^2$-bound,
verified down to standard Lean axioms:
* **Rank-cutoff vanishing and restricted Schur pairings**:
  `RankinSelbergConvolution.CasselmanShalika.schurPoly_eq_zero_of_card_lt_length`,
  `RankinSelbergConvolution.CasselmanShalika.aeval_schurPoly_eq_zero_of_card_lt_length`,
  `RankinSelbergConvolution.CasselmanShalika.schurDegreePairing`, and
  `RankinSelbergConvolution.CasselmanShalika.sum_aeval_schurPoly_mul_eq_sum_filter_min`;
* **Dominant coweights, mirabolic boundary cone, and column-shift Schur identity**:
  `RankinSelbergConvolution.CasselmanShalika.IsDominantCoweight`,
  `RankinSelbergConvolution.CasselmanShalika.IsMirabolicCoweight`,
  `RankinSelbergConvolution.CasselmanShalika.existsUnique_mirabolic_add_const`,
  `RankinSelbergConvolution.CasselmanShalika.dominantCoweightEquivMirabolicProd`, and
  `RankinSelbergConvolution.CasselmanShalika.coweightSchur_add_const`;
* **Equal-rank mirabolic--Tate unfolding vs strict-rank projection unfolding**:
  `RankinSelbergConvolution.CasselmanShalika.mirabolicDegreePairing`,
  `RankinSelbergConvolution.CasselmanShalika.localEulerFactor`,
  `RankinSelbergConvolution.CasselmanShalika.tsum_schurDegreePairing_eq_localEulerFactor`,
  `RankinSelbergConvolution.CasselmanShalika.equalRank_mirabolic_tate_unfolding`, and
  `RankinSelbergConvolution.CasselmanShalika.strictRank_mirabolic_projection_unfolding`;
* **Jacquet--Shalika unitary Whittaker $L^2$-bound and $\mathrm{Re}(s) \ge 1$ convergence**:
  `RankinSelbergConvolution.CasselmanShalika.whittakerL2Term`,
  `RankinSelbergConvolution.CasselmanShalika.norm_lt_sqrt_of_summable_whittakerNormSq`,
  `RankinSelbergConvolution.CasselmanShalika.summable_whittakerL2Term_iff`,
  `RankinSelbergConvolution.CasselmanShalika.norm_mul_star_cpow_lt_one_of_re_ge_one`,
  `RankinSelbergConvolution.CasselmanShalika.summable_rankinSelberg_of_re_ge_one`, and
  `RankinSelbergConvolution.CasselmanShalika.localEulerFactor_ne_zero_of_re_ge_one`;
* **Classical $\mathrm{GL}_2$ tempered witness and non-tempered sharpness counterexample**:
  `RankinSelbergConvolution.CasselmanShalika.temperedGL2Satake`,
  `RankinSelbergConvolution.CasselmanShalika.summable_whittakerL2Term_temperedGL2Satake`,
  `RankinSelbergConvolution.CasselmanShalika.tsum_whittakerL2Term_temperedGL2Satake`,
  `RankinSelbergConvolution.CasselmanShalika.trivialGL2Satake`,
  `RankinSelbergConvolution.CasselmanShalika.not_summable_whittakerL2Term_trivialGL2Satake`, and
  `RankinSelbergConvolution.CasselmanShalika.not_summable_whittakerNormSq_four_two_half`.

## Main declarations

- `RankinSelbergConvolution.CasselmanShalika.schurPoly_eq_zero_of_card_lt_length`,
  `RankinSelbergConvolution.CasselmanShalika.aeval_schurPoly_eq_zero_of_card_lt_length`,
  `RankinSelbergConvolution.CasselmanShalika.schurDegreePairing`,
  `RankinSelbergConvolution.CasselmanShalika.schurDegreePairing_def`,
  `RankinSelbergConvolution.CasselmanShalika.schurDegreePairing_zero`,
  `RankinSelbergConvolution.CasselmanShalika.sum_aeval_schurPoly_mul_eq_sum_filter_min`,
  `RankinSelbergConvolution.CasselmanShalika.schurDegreePairing_eq_sum_filter_min`
- `RankinSelbergConvolution.CasselmanShalika.IsDominantCoweight`,
  `RankinSelbergConvolution.CasselmanShalika.isDominantCoweight_iff`,
  `RankinSelbergConvolution.CasselmanShalika.isDominantCoweight_zero`,
  `RankinSelbergConvolution.CasselmanShalika.IsMirabolicCoweight`,
  `RankinSelbergConvolution.CasselmanShalika.isMirabolicCoweight_iff`,
  `RankinSelbergConvolution.CasselmanShalika.isMirabolicCoweight_zero`,
  `RankinSelbergConvolution.CasselmanShalika.mirabolicPart`,
  `RankinSelbergConvolution.CasselmanShalika.mirabolicPart_apply`,
  `RankinSelbergConvolution.CasselmanShalika.centralShift`,
  `RankinSelbergConvolution.CasselmanShalika.centralShift_def`,
  `RankinSelbergConvolution.CasselmanShalika.coweightSchur`,
  `RankinSelbergConvolution.CasselmanShalika.coweightSchur_def`,
  `RankinSelbergConvolution.CasselmanShalika.isMirabolicCoweight_mirabolicPart`,
  `RankinSelbergConvolution.CasselmanShalika.mirabolicPart_add_centralShift`,
  `RankinSelbergConvolution.CasselmanShalika.isDominantCoweight_add_const`,
  `RankinSelbergConvolution.CasselmanShalika.existsUnique_mirabolic_add_const`,
  `RankinSelbergConvolution.CasselmanShalika.dominantCoweightEquivMirabolicProd`,
  `RankinSelbergConvolution.CasselmanShalika.coweightSchur_add_const`,
  `RankinSelbergConvolution.CasselmanShalika.coweightSchur_eq_central_mul_mirabolicPart`
- `RankinSelbergConvolution.CasselmanShalika.mirabolicDegreePairing`,
  `RankinSelbergConvolution.CasselmanShalika.mirabolicDegreePairing_def`,
  `RankinSelbergConvolution.CasselmanShalika.localEulerFactor`,
  `RankinSelbergConvolution.CasselmanShalika.localEulerFactor_def`,
  `RankinSelbergConvolution.CasselmanShalika.summable_norm_schurDegreePairing_mul_pow`,
  `RankinSelbergConvolution.CasselmanShalika.tsum_schurDegreePairing_mul_pow`,
  `RankinSelbergConvolution.CasselmanShalika.tsum_schurDegreePairing_eq_localEulerFactor`,
  `RankinSelbergConvolution.CasselmanShalika.schurDegreePairing_eq_mirabolicDegreePairing_of_lt`,
  `RankinSelbergConvolution.CasselmanShalika.schurDegreePairing_add_succ_eq_mirabolic_add_central`,
  `RankinSelbergConvolution.CasselmanShalika.summable_norm_mirabolicDegreePairing_eq_rank`,
  `RankinSelbergConvolution.CasselmanShalika.central_tate_series_eq_inv`,
  `RankinSelbergConvolution.CasselmanShalika.equalRank_mirabolic_tate_unfolding`,
  `RankinSelbergConvolution.CasselmanShalika.rowLen_last_ofPartition_eq_zero_of_lt`,
  `RankinSelbergConvolution.CasselmanShalika.mirabolicDegreePairing_eq_schurDegreePairing_of_lt`,
  `RankinSelbergConvolution.CasselmanShalika.strictRank_mirabolic_projection_unfolding`
- `RankinSelbergConvolution.CasselmanShalika.whittakerL2Term`,
  `RankinSelbergConvolution.CasselmanShalika.whittakerL2Term_def`,
  `RankinSelbergConvolution.CasselmanShalika.whittakerL2Term_eq_zpow`,
  `RankinSelbergConvolution.CasselmanShalika.whittakerL2Term_nonneg`,
  `RankinSelbergConvolution.CasselmanShalika.norm_lt_sqrt_of_summable_whittakerNormSq`,
  `RankinSelbergConvolution.CasselmanShalika.summable_whittakerL2Term_iff`,
  `RankinSelbergConvolution.CasselmanShalika.norm_mul_star_cpow_lt_one_of_re_ge_one`,
  `RankinSelbergConvolution.CasselmanShalika.summable_rankinSelberg_of_re_ge_one`,
  `RankinSelbergConvolution.CasselmanShalika.localEulerFactor_ne_zero_of_re_ge_one`
- `RankinSelbergConvolution.CasselmanShalika.temperedGL2Satake`,
  `RankinSelbergConvolution.CasselmanShalika.temperedGL2Satake_zero`,
  `RankinSelbergConvolution.CasselmanShalika.temperedGL2Satake_one`,
  `RankinSelbergConvolution.CasselmanShalika.norm_temperedGL2Satake_lt_sqrt_four`,
  `RankinSelbergConvolution.CasselmanShalika.summable_whittakerL2Term_temperedGL2Satake`,
  `RankinSelbergConvolution.CasselmanShalika.tsum_whittakerL2Term_temperedGL2Satake`,
  `RankinSelbergConvolution.CasselmanShalika.trivialGL2Satake`,
  `RankinSelbergConvolution.CasselmanShalika.trivialGL2Satake_zero`,
  `RankinSelbergConvolution.CasselmanShalika.trivialGL2Satake_one`,
  `RankinSelbergConvolution.CasselmanShalika.prod_trivialGL2Satake_eq_one`,
  `RankinSelbergConvolution.CasselmanShalika.not_summable_whittakerL2Term_trivialGL2Satake`,
  `RankinSelbergConvolution.CasselmanShalika.not_summable_whittakerNormSq_four_two_half`
-/

public section

open Finset MvPolynomial

namespace PaperLib.RankinSelbergConvolution.CasselmanShalika

/-! ### Section 1: Rank-Cutoff Vanishing of Schur Polynomials and Restricted Pairings -/

/-- **Rank-cutoff vanishing of Schur polynomials**: if a partition `μ` of `k` has strictly more
parts than the rank `n` of the alphabet `Fin n`, its Schur polynomial vanishes identically because
no semistandard Young tableau in `Fin n` can be strictly increasing down column `0` of length
`μ.parts.card > n`. -/
theorem schurPoly_eq_zero_of_card_lt_length {R : Type*} [CommSemiring R] {n k : ℕ}
    (μ : k.Partition) (h : n < μ.parts.card) :
    TauCeti.schurPoly (Fin n) R μ = 0 := by
  apply TauCeti.schurPoly_eq_zero_of_card_lt
  simpa only [Fintype.card_fin] using h

/-- Evaluating a Schur polynomial on `Fin n` at `α : Fin n → ℂ` gives `0` whenever `n` is strictly
smaller than the number of parts of `μ`. -/
theorem aeval_schurPoly_eq_zero_of_card_lt_length {n k : ℕ} (α : Fin n → ℂ)
    (μ : k.Partition) (h : n < μ.parts.card) :
    MvPolynomial.aeval α (TauCeti.schurPoly (Fin n) ℂ μ) = 0 := by
  rw [schurPoly_eq_zero_of_card_lt_length μ h, map_zero]

/-- Degree-`k` unramified Schur pairing `∑_{μ ⊢ k} s_μ(α) s_μ(β)` for Satake parameters
`α : Fin n → ℂ` and `β : Fin m → ℂ`. -/
@[expose]
noncomputable def schurDegreePairing {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (k : ℕ) : ℂ :=
  ∑ μ : k.Partition,
    MvPolynomial.aeval α (TauCeti.schurPoly (Fin n) ℂ μ) *
      MvPolynomial.aeval β (TauCeti.schurPoly (Fin m) ℂ μ)

/-- Unfolding formula for `schurDegreePairing`. -/
lemma schurDegreePairing_def {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (k : ℕ) :
    schurDegreePairing α β k =
      ∑ μ : k.Partition,
        MvPolynomial.aeval α (TauCeti.schurPoly (Fin n) ℂ μ) *
          MvPolynomial.aeval β (TauCeti.schurPoly (Fin m) ℂ μ) :=
  rfl

/-- At degree `0`, the unique empty partition has Schur polynomial `1`, so
`schurDegreePairing α β 0 = 1`. -/
lemma schurDegreePairing_zero {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) :
    schurDegreePairing α β 0 = 1 := by
  rw [schurDegreePairing_def, Finset.univ_unique, Finset.sum_singleton]
  simp only [TauCeti.schurPoly_partition_zero, map_one, mul_one]

/-- **Rank-cutoff restriction of the Schur pairing**: every summand of
`∑_{μ ⊢ k} s_μ(α) s_μ(β)` with `min n m < μ.parts.card` vanishes, reducing the sum to
`{μ : k.Partition | μ.parts.card ≤ min n m}`. -/
theorem sum_aeval_schurPoly_mul_eq_sum_filter_min {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ)
    (k : ℕ) :
    (∑ μ : k.Partition,
        MvPolynomial.aeval α (TauCeti.schurPoly (Fin n) ℂ μ) *
          MvPolynomial.aeval β (TauCeti.schurPoly (Fin m) ℂ μ)) =
      ∑ μ ∈ Finset.univ.filter (fun μ : k.Partition ↦ μ.parts.card ≤ min n m),
        MvPolynomial.aeval α (TauCeti.schurPoly (Fin n) ℂ μ) *
          MvPolynomial.aeval β (TauCeti.schurPoly (Fin m) ℂ μ) := by
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro μ _ hnot
  have hnot_le : ¬ μ.parts.card ≤ min n m := fun hle ↦
    hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ μ, hle⟩)
  have hlt : min n m < μ.parts.card := Nat.lt_of_not_le hnot_le
  rw [min_lt_iff] at hlt
  rcases hlt with hn | hm
  · rw [aeval_schurPoly_eq_zero_of_card_lt_length α μ hn, zero_mul]
  · rw [aeval_schurPoly_eq_zero_of_card_lt_length β μ hm, mul_zero]

/-- Restatement of `sum_aeval_schurPoly_mul_eq_sum_filter_min` for `schurDegreePairing`. -/
theorem schurDegreePairing_eq_sum_filter_min {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (k : ℕ) :
    schurDegreePairing α β k =
      ∑ μ ∈ Finset.univ.filter (fun μ : k.Partition ↦ μ.parts.card ≤ min n m),
        MvPolynomial.aeval α (TauCeti.schurPoly (Fin n) ℂ μ) *
          MvPolynomial.aeval β (TauCeti.schurPoly (Fin m) ℂ μ) :=
  sum_aeval_schurPoly_mul_eq_sum_filter_min α β k

/-! ### Section 2: Dominant Coweight Cones, Mirabolic Decomposition, and Column-Shift Identity -/

/-- A non-negative coweight `δ : Fin n → ℕ` of `GL_n` is dominant if its entries are weakly
decreasing (`Antitone δ`). -/
@[expose]
def IsDominantCoweight {n : ℕ} (δ : Fin n → ℕ) : Prop :=
  Antitone δ

/-- Characterization of `IsDominantCoweight` as `Antitone`. -/
@[simp]
lemma isDominantCoweight_iff {n : ℕ} (δ : Fin n → ℕ) :
    IsDominantCoweight δ ↔ Antitone δ :=
  Iff.rfl

/-- The zero coweight is dominant. -/
theorem isDominantCoweight_zero {n : ℕ} : IsDominantCoweight (0 : Fin n → ℕ) := by
  intro _ _ _
  exact le_rfl

/-- A coweight `δ : Fin (n + 1) → ℕ` of `GL_{n+1}` lies in the mirabolic boundary cone
(corresponding to the Levi subgroup `GL_n ⊂ P_{n+1}`) if `δ` is dominant and its last entry
`δ (Fin.last n)` vanishes. -/
@[expose]
def IsMirabolicCoweight {n : ℕ} (δ : Fin (n + 1) → ℕ) : Prop :=
  IsDominantCoweight δ ∧ δ (Fin.last n) = 0

/-- Unfolding equivalence for `IsMirabolicCoweight`. -/
@[simp]
lemma isMirabolicCoweight_iff {n : ℕ} (δ : Fin (n + 1) → ℕ) :
    IsMirabolicCoweight δ ↔ IsDominantCoweight δ ∧ δ (Fin.last n) = 0 :=
  Iff.rfl

/-- The zero coweight on `Fin (n + 1)` lies in the mirabolic boundary cone. -/
theorem isMirabolicCoweight_zero {n : ℕ} : IsMirabolicCoweight (0 : Fin (n + 1) → ℕ) :=
  ⟨isDominantCoweight_zero, rfl⟩

/-- Mirabolic boundary projection `δ₀(i) = δ(i) - δ(last n)` of a coweight `δ : Fin (n + 1) → ℕ`. -/
@[expose]
def mirabolicPart {n : ℕ} (δ : Fin (n + 1) → ℕ) (i : Fin (n + 1)) : ℕ :=
  δ i - δ (Fin.last n)

/-- Coordinate evaluation of `mirabolicPart`. -/
@[simp]
lemma mirabolicPart_apply {n : ℕ} (δ : Fin (n + 1) → ℕ) (i : Fin (n + 1)) :
    mirabolicPart δ i = δ i - δ (Fin.last n) :=
  rfl

/-- Central-torus shift `r(δ) = δ(last n)` of a coweight `δ : Fin (n + 1) → ℕ`. -/
@[expose]
def centralShift {n : ℕ} (δ : Fin (n + 1) → ℕ) : ℕ :=
  δ (Fin.last n)

/-- Unfolding formula for `centralShift`. -/
lemma centralShift_def {n : ℕ} (δ : Fin (n + 1) → ℕ) :
    centralShift δ = δ (Fin.last n) :=
  rfl

/-- Normalized Casselman--Shalika spherical Whittaker value `s_δ(α)` of a dominant coweight
`δ : Fin n → ℕ` evaluated at Satake parameters `α : Fin n → ℂ`. -/
@[expose]
noncomputable def coweightSchur {n : ℕ} (α : Fin n → ℂ) (δ : Fin n → ℕ)
    (hδ : IsDominantCoweight δ) : ℂ :=
  MvPolynomial.aeval α (TauCeti.diagramSchurPoly n ℂ (YoungDiagram.ofRowLensFin δ hδ))

/-- Unfolding formula for `coweightSchur`. -/
lemma coweightSchur_def {n : ℕ} (α : Fin n → ℂ) (δ : Fin n → ℕ) (hδ : IsDominantCoweight δ) :
    coweightSchur α δ hδ =
      MvPolynomial.aeval α (TauCeti.diagramSchurPoly n ℂ (YoungDiagram.ofRowLensFin δ hδ)) :=
  rfl

/-- For every dominant coweight `δ : Fin (n + 1) → ℕ`, `mirabolicPart δ` lies in the mirabolic
boundary cone. -/
theorem isMirabolicCoweight_mirabolicPart {n : ℕ} {δ : Fin (n + 1) → ℕ}
    (hδ : IsDominantCoweight δ) :
    IsMirabolicCoweight (mirabolicPart δ) := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    exact Nat.sub_le_sub_right (hδ hij) (δ (Fin.last n))
  · simp only [mirabolicPart_apply, Nat.sub_self]

/-- Every dominant coweight `δ : Fin (n + 1) → ℕ` equals `mirabolicPart δ + centralShift δ`
pointwise. -/
theorem mirabolicPart_add_centralShift {n : ℕ} {δ : Fin (n + 1) → ℕ}
    (hδ : IsDominantCoweight δ) (i : Fin (n + 1)) :
    mirabolicPart δ i + centralShift δ = δ i := by
  have hle : δ (Fin.last n) ≤ δ i := hδ (Fin.le_last i)
  exact Nat.sub_add_cancel hle

/-- Adding a non-negative constant central shift `r` to a dominant coweight preserves dominance. -/
theorem isDominantCoweight_add_const {n : ℕ} {δ : Fin n → ℕ} (hδ : IsDominantCoweight δ)
    (r : ℕ) :
    IsDominantCoweight (fun i ↦ δ i + r) := by
  intro i j hij
  exact Nat.add_le_add_right (hδ hij) r

/-- **Mirabolic cone plus central torus decomposition**: every dominant coweight
`δ : Fin (n + 1) → ℕ` splits uniquely as `δ i = δ₀ i + r` for a mirabolic coweight `δ₀`
(`δ₀ (Fin.last n) = 0`) and a central shift `r : ℕ`. -/
theorem existsUnique_mirabolic_add_const {n : ℕ} {δ : Fin (n + 1) → ℕ}
    (hδ : IsDominantCoweight δ) :
    ∃! p : {δ₀ : Fin (n + 1) → ℕ // IsMirabolicCoweight δ₀} × ℕ,
      ∀ i : Fin (n + 1), δ i = p.1.1 i + p.2 := by
  refine ⟨(⟨mirabolicPart δ, isMirabolicCoweight_mirabolicPart hδ⟩, centralShift δ), ?_, ?_⟩
  · intro i
    exact (mirabolicPart_add_centralShift hδ i).symm
  · rintro ⟨⟨δ₀, hδ₀⟩, r⟩ hp
    dsimp only at hp
    have hr : r = centralShift δ := by
      have hlast := hp (Fin.last n)
      rw [hδ₀.2, zero_add] at hlast
      exact hlast.symm
    subst hr
    have hfun : δ₀ = mirabolicPart δ := by
      funext i
      have hi := hp i
      have hmir := mirabolicPart_add_centralShift hδ i
      omega
    subst hfun
    rfl

/-- Canonical bijection between dominant coweights of `GL_{n+1}` and pairs `(δ₀, r)` consisting
of a mirabolic boundary coweight `δ₀` and a central shift `r : ℕ`. -/
@[expose]
def dominantCoweightEquivMirabolicProd (n : ℕ) :
    {δ : Fin (n + 1) → ℕ // IsDominantCoweight δ} ≃
      {δ₀ : Fin (n + 1) → ℕ // IsMirabolicCoweight δ₀} × ℕ where
  toFun d := (⟨mirabolicPart d.1, isMirabolicCoweight_mirabolicPart d.2⟩, centralShift d.1)
  invFun p := ⟨fun i ↦ p.1.1 i + p.2, isDominantCoweight_add_const p.1.2.1 p.2⟩
  left_inv d := by
    ext i
    exact mirabolicPart_add_centralShift d.2 i
  right_inv p := by
    rcases p with ⟨⟨δ₀, hδ₀⟩, r⟩
    have hlast : δ₀ (Fin.last n) + r = r := by
      rw [hδ₀.2, zero_add]
    have hfun : (fun i ↦ (δ₀ i + r) - (δ₀ (Fin.last n) + r)) = δ₀ := by
      funext i
      rw [hlast, Nat.add_sub_cancel]
    ext1
    · exact Subtype.ext hfun
    · exact hlast

/-- **Column-shift Schur identity**: adding `r` to every coordinate of a dominant coweight
`δ : Fin n → ℕ` (prepending `r` full columns of height `n`, corresponding to central translation
by `ϖ^r I_n`) multiplies `coweightSchur α δ` by `(∏ i : Fin n, α i) ^ r`. -/
theorem coweightSchur_add_const {n : ℕ} (α : Fin n → ℂ) (δ : Fin n → ℕ)
    (hδ : IsDominantCoweight δ) (r : ℕ) :
    coweightSchur α (fun i ↦ δ i + r) (isDominantCoweight_add_const hδ r) =
      (∏ i : Fin n, α i) ^ r * coweightSchur α δ hδ := by
  have hcol₁ : (YoungDiagram.ofRowLensFin δ hδ).colLen 0 ≤ n :=
    YoungDiagram.colLen_zero_ofRowLensFin_le δ hδ
  have hcol₂ :
      (YoungDiagram.ofRowLensFin (fun i ↦ δ i + r)
        (isDominantCoweight_add_const hδ r)).colLen 0 ≤ n :=
    YoungDiagram.colLen_zero_ofRowLensFin_le _ _
  have hrow : ∀ j < n,
      (YoungDiagram.ofRowLensFin (fun i ↦ δ i + r)
        (isDominantCoweight_add_const hδ r)).rowLen j =
        (YoungDiagram.ofRowLensFin δ hδ).rowLen j + r := by
    intro j hj
    have h₁ := YoungDiagram.rowLen_ofRowLensFin (fun i ↦ δ i + r)
      (isDominantCoweight_add_const hδ r) ⟨j, hj⟩
    have h₂ := YoungDiagram.rowLen_ofRowLensFin δ hδ ⟨j, hj⟩
    simpa only [h₂] using h₁
  rw [coweightSchur_def, coweightSchur_def]
  rw [TauCeti.diagramSchurPoly_eq_prod_X_pow_mul_of_rowLen_eq_add ℂ hcol₁ hcol₂ hrow]
  simp only [map_mul, map_pow, map_prod, MvPolynomial.aeval_X]

/-- On `GL_{n+1}`, the Casselman--Shalika value at any dominant coweight `δ` factors into the
central-character power `(∏ i, α i) ^ centralShift δ` times the mirabolic boundary value at
`mirabolicPart δ`. -/
theorem coweightSchur_eq_central_mul_mirabolicPart {n : ℕ} (α : Fin (n + 1) → ℂ)
    (δ : Fin (n + 1) → ℕ) (hδ : IsDominantCoweight δ) :
    coweightSchur α δ hδ =
      (∏ i : Fin (n + 1), α i) ^ centralShift δ *
        coweightSchur α (mirabolicPart δ) (isMirabolicCoweight_mirabolicPart hδ).1 := by
  have heq : δ = fun i ↦ mirabolicPart δ i + centralShift δ := by
    funext i
    exact (mirabolicPart_add_centralShift hδ i).symm
  have hshift := coweightSchur_add_const α (mirabolicPart δ)
    (isMirabolicCoweight_mirabolicPart hδ).1 (centralShift δ)
  have hcongr :
      coweightSchur α δ hδ =
        coweightSchur α (fun i ↦ mirabolicPart δ i + centralShift δ)
          (isDominantCoweight_add_const (isMirabolicCoweight_mirabolicPart hδ).1
            (centralShift δ)) := by
    congr 1
  exact hcongr.trans hshift

/-! ### Section 3: Equal-Rank Mirabolic--Tate Unfolding vs Strict-Rank Projection Unfolding -/

/-- Degree-`k` mirabolic boundary pairing on `GL_{n+1} × GL_m`, summing over partitions `μ` of `k`
with `μ.parts.card ≤ n` (equivalently `(ofPartition μ).rowLen n = 0`). -/
@[expose]
noncomputable def mirabolicDegreePairing {n m : ℕ} (α : Fin (n + 1) → ℂ) (β : Fin m → ℂ)
    (k : ℕ) : ℂ :=
  ∑ μ ∈ Finset.univ.filter (fun μ : k.Partition ↦ μ.parts.card ≤ n),
    MvPolynomial.aeval α (TauCeti.schurPoly (Fin (n + 1)) ℂ μ) *
      MvPolynomial.aeval β (TauCeti.schurPoly (Fin m) ℂ μ)

/-- Unfolding formula for `mirabolicDegreePairing`. -/
lemma mirabolicDegreePairing_def {n m : ℕ} (α : Fin (n + 1) → ℂ) (β : Fin m → ℂ) (k : ℕ) :
    mirabolicDegreePairing α β k =
      ∑ μ ∈ Finset.univ.filter (fun μ : k.Partition ↦ μ.parts.card ≤ n),
        MvPolynomial.aeval α (TauCeti.schurPoly (Fin (n + 1)) ℂ μ) *
          MvPolynomial.aeval β (TauCeti.schurPoly (Fin m) ℂ μ) :=
  rfl

/-- Unramified local Rankin--Selberg Euler factor
`∏_{i, j} (1 - α_i β_j q^{-s})⁻¹`. -/
@[expose]
noncomputable def localEulerFactor {n m : ℕ} (q : ℝ) (α : Fin n → ℂ) (β : Fin m → ℂ)
    (s : ℂ) : ℂ :=
  ∏ i : Fin n, ∏ j : Fin m, (1 - α i * β j * (q : ℂ) ^ (-s))⁻¹

/-- Unfolding formula for `localEulerFactor`. -/
lemma localEulerFactor_def {n m : ℕ} (q : ℝ) (α : Fin n → ℂ) (β : Fin m → ℂ) (s : ℂ) :
    localEulerFactor q α β s =
      ∏ i : Fin n, ∏ j : Fin m, (1 - α i * β j * (q : ℂ) ^ (-s))⁻¹ :=
  rfl

private lemma cpow_neg_nat_mul (q : ℝ) (s : ℂ) (k : ℕ) :
    ((q : ℂ) ^ (-s)) ^ k = (q : ℂ) ^ (-(k : ℂ) * s) := by
  rw [← Complex.cpow_nat_mul, neg_mul, mul_neg]

private lemma prod_geometric_powerSeries_summable_and_tsum {I : Type*}
    (s : Finset I) {γ : I → ℂ} (hγ : ∀ p ∈ s, ‖γ p‖ < 1) :
    Summable (fun k : ℕ ↦
        ‖PowerSeries.coeff k (∏ p ∈ s, PowerSeries.mk (fun r : ℕ ↦ γ p ^ r))‖) ∧
      (∑' k : ℕ, PowerSeries.coeff k (∏ p ∈ s, PowerSeries.mk (fun r : ℕ ↦ γ p ^ r))) =
        ∏ p ∈ s, (1 - γ p)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    refine ⟨?_, ?_⟩
    · refine summable_of_ne_finset_zero (s := {0}) ?_
      intro k hk
      rw [Finset.mem_singleton] at hk
      simp [PowerSeries.coeff_one, hk]
    · rw [tsum_eq_single 0]
      · simp
      · intro k hk
        simp [PowerSeries.coeff_one, hk]
  | @insert a s ha ih =>
    have ha_lt : ‖γ a‖ < 1 := hγ a (Finset.mem_insert_self a s)
    have hs_lt : ∀ p ∈ s, ‖γ p‖ < 1 := fun p hp ↦ hγ p (Finset.mem_insert_of_mem hp)
    obtain ⟨hsum_s, htsum_s⟩ := ih hs_lt
    have hf_norm : Summable (fun r : ℕ ↦ ‖PowerSeries.coeff r (PowerSeries.mk (γ a ^ ·))‖) := by
      simpa only [PowerSeries.coeff_mk, norm_pow] using
        summable_geometric_of_lt_one (norm_nonneg (γ a)) ha_lt
    have hf_tsum :
        (∑' r : ℕ, PowerSeries.coeff r (PowerSeries.mk (γ a ^ ·))) = (1 - γ a)⁻¹ := by
      simpa only [PowerSeries.coeff_mk] using tsum_geometric_of_norm_lt_one ha_lt
    have hcoeff : ∀ k : ℕ,
        PowerSeries.coeff k (∏ p ∈ insert a s, PowerSeries.mk (fun r : ℕ ↦ γ p ^ r)) =
          ∑ kl ∈ Finset.antidiagonal k,
            PowerSeries.coeff kl.1 (PowerSeries.mk (γ a ^ ·)) *
              PowerSeries.coeff kl.2 (∏ p ∈ s, PowerSeries.mk (fun r : ℕ ↦ γ p ^ r)) := by
      intro k
      rw [Finset.prod_insert ha, PowerSeries.coeff_mul]
    refine ⟨?_, ?_⟩
    · simpa only [hcoeff] using
        summable_norm_sum_mul_antidiagonal_of_summable_norm hf_norm hsum_s
    · simp_rw [hcoeff]
      rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_norm hsum_s]
      rw [hf_tsum, htsum_s, Finset.prod_insert ha]

private lemma mk_schurDegreePairing_mul_pow {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (x : ℂ) :
    PowerSeries.mk (fun k : ℕ ↦ schurDegreePairing α β k * x ^ k) =
      ∏ p : Fin n × Fin m, PowerSeries.mk (fun r : ℕ ↦ (α p.1 * β p.2 * x) ^ r) := by
  have hterm : ∀ k : ℕ,
      schurDegreePairing α β k * x ^ k =
        ∑ μ : k.Partition,
          MvPolynomial.aeval (fun i ↦ x * α i) (TauCeti.schurPoly (Fin n) ℂ μ) *
            MvPolynomial.aeval β (TauCeti.schurPoly (Fin m) ℂ μ) := by
    intro k
    rw [schurDegreePairing_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hhom :
        MvPolynomial.aeval (fun i ↦ x * α i) (TauCeti.schurPoly (Fin n) ℂ μ) =
          x ^ k * MvPolynomial.aeval α (TauCeti.schurPoly (Fin n) ℂ μ) := by
      simpa only [MvPolynomial.aeval_def] using
        (TauCeti.isHomogeneous_schurPoly (σ := Fin n) (R := ℂ) μ).eval₂_const_mul
          (algebraMap ℂ ℂ) α x
    rw [hhom]
    ring
  simp_rw [hterm]
  rw [TauCeti.mk_sum_aeval_schurPoly_mul_aeval_schurPoly]
  rw [← Fintype.prod_prod_type
    (fun p : Fin n × Fin m ↦ PowerSeries.mk fun r : ℕ ↦ (x * α p.1 * β p.2) ^ r)]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  ext r
  simp only [PowerSeries.coeff_mk]
  ring

/-- Absolute summability of `schurDegreePairing α β k * x ^ k` whenever `‖α i * β j * x‖ < 1` for
all `i, j`. -/
theorem summable_norm_schurDegreePairing_mul_pow {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ)
    {x : ℂ} (hx : ∀ i j, ‖α i * β j * x‖ < 1) :
    Summable (fun k : ℕ ↦ ‖schurDegreePairing α β k * x ^ k‖) := by
  have hprod := prod_geometric_powerSeries_summable_and_tsum
    (Finset.univ : Finset (Fin n × Fin m))
    (γ := fun p ↦ α p.1 * β p.2 * x) (fun p _ ↦ hx p.1 p.2)
  have hmk := mk_schurDegreePairing_mul_pow α β x
  have hcoeff : ∀ k : ℕ,
      schurDegreePairing α β k * x ^ k =
        PowerSeries.coeff k
          (∏ p : Fin n × Fin m, PowerSeries.mk (fun r : ℕ ↦ (α p.1 * β p.2 * x) ^ r)) := by
    intro k
    simpa only [PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff k) hmk
  simpa only [hcoeff] using hprod.1

/-- **Analytic Cauchy--Rankin--Selberg identity**: when `‖α i * β j * x‖ < 1` for all `i, j`,
`∑' k, schurDegreePairing α β k * x ^ k = ∏ i, ∏ j, (1 - α i * β j * x)⁻¹`. -/
theorem tsum_schurDegreePairing_mul_pow {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ)
    {x : ℂ} (hx : ∀ i j, ‖α i * β j * x‖ < 1) :
    (∑' k : ℕ, schurDegreePairing α β k * x ^ k) =
      ∏ i : Fin n, ∏ j : Fin m, (1 - α i * β j * x)⁻¹ := by
  have hprod := prod_geometric_powerSeries_summable_and_tsum
    (Finset.univ : Finset (Fin n × Fin m))
    (γ := fun p ↦ α p.1 * β p.2 * x) (fun p _ ↦ hx p.1 p.2)
  have hmk := mk_schurDegreePairing_mul_pow α β x
  have hcoeff : ∀ k : ℕ,
      schurDegreePairing α β k * x ^ k =
        PowerSeries.coeff k
          (∏ p : Fin n × Fin m, PowerSeries.mk (fun r : ℕ ↦ (α p.1 * β p.2 * x) ^ r)) := by
    intro k
    simpa only [PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff k) hmk
  simp_rw [hcoeff]
  rw [hprod.2, Fintype.prod_prod_type]

/-- Evaluation of the local Casselman--Shalika Schur series `∑' k, C_k(α, β) q^{-k s}` as
`localEulerFactor q α β s` in the convergence region `∀ i j, ‖α i * β j * q^{-s}‖ < 1`. -/
theorem tsum_schurDegreePairing_eq_localEulerFactor {n m : ℕ} (q : ℝ) (α : Fin n → ℂ)
    (β : Fin m → ℂ) (s : ℂ) (hs : ∀ i j, ‖α i * β j * (q : ℂ) ^ (-s)‖ < 1) :
    (∑' k : ℕ, schurDegreePairing α β k * (q : ℂ) ^ (-(k : ℂ) * s)) =
      localEulerFactor q α β s := by
  simp_rw [← cpow_neg_nat_mul q s]
  rw [tsum_schurDegreePairing_mul_pow α β hs, localEulerFactor_def]

/-- For degrees `k < n + 1`, every partition of `k` has at most `k ≤ n` parts, so the full
`GL_{n+1}` Schur pairing coincides with `mirabolicDegreePairing`. -/
theorem schurDegreePairing_eq_mirabolicDegreePairing_of_lt {n : ℕ} (α β : Fin (n + 1) → ℂ)
    {k : ℕ} (hk : k < n + 1) :
    schurDegreePairing α β k = mirabolicDegreePairing α β k := by
  rw [schurDegreePairing_def, mirabolicDegreePairing_def]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro μ _ hnot
  exfalso
  apply hnot
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ μ, ?_⟩
  have hcard : μ.parts.card ≤ k := Nat.Partition.card_parts_le μ
  omega

private lemma schurPoly_fin_eq_diagramSchurPoly {N k : ℕ} (μ : k.Partition) :
    TauCeti.schurPoly (Fin N) ℂ μ =
      TauCeti.diagramSchurPoly N ℂ (YoungDiagram.ofPartition μ) := by
  rw [TauCeti.schurPoly_eq_rename, TauCeti.rename_diagramSchurPoly]

private lemma antitone_rowLen_add_one (D : YoungDiagram) (N : ℕ) :
    Antitone (fun i : Fin N ↦ D.rowLen i + 1) :=
  fun i j hij ↦ Nat.add_le_add_right (D.rowLen_anti i j hij) 1

private lemma antitone_rowLen_sub_one (D : YoungDiagram) (N : ℕ) :
    Antitone (fun i : Fin N ↦ D.rowLen i - 1) :=
  fun i j hij ↦ Nat.sub_le_sub_right (D.rowLen_anti i j hij) 1

private noncomputable def prependColPartition {n k : ℕ} (ν : k.Partition)
    (hν : ν.parts.card ≤ n + 1) :
    (k + (n + 1)).Partition :=
  let D := YoungDiagram.ofPartition ν
  (YoungDiagram.ofRowLensFin (fun i : Fin (n + 1) ↦ D.rowLen i + 1)
    (antitone_rowLen_add_one D (n + 1))).toPartition (by
    have hcol : D.colLen 0 ≤ n + 1 := by
      rwa [YoungDiagram.colLen_zero_ofPartition]
    rw [YoungDiagram.card_ofRowLensFin, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_fin, smul_eq_mul, mul_one,
      Fin.sum_univ_eq_sum_range (fun i ↦ D.rowLen i) (n + 1),
      ← YoungDiagram.card_eq_sum_range_rowLen D hcol, YoungDiagram.card_ofPartition])

private lemma ofPartition_prependColPartition {n k : ℕ} (ν : k.Partition)
    (hν : ν.parts.card ≤ n + 1) :
    YoungDiagram.ofPartition (prependColPartition ν hν) =
      YoungDiagram.ofRowLensFin
        (fun i : Fin (n + 1) ↦ (YoungDiagram.ofPartition ν).rowLen i + 1)
        (antitone_rowLen_add_one (YoungDiagram.ofPartition ν) (n + 1)) := by
  unfold prependColPartition
  exact YoungDiagram.ofPartition_toPartition _

private lemma card_parts_prependColPartition {n k : ℕ} (ν : k.Partition)
    (hν : ν.parts.card ≤ n + 1) :
    (prependColPartition ν hν).parts.card = n + 1 := by
  rw [← YoungDiagram.colLen_zero_ofPartition, ofPartition_prependColPartition]
  set E := YoungDiagram.ofRowLensFin
    (fun i : Fin (n + 1) ↦ (YoungDiagram.ofPartition ν).rowLen i + 1)
    (antitone_rowLen_add_one (YoungDiagram.ofPartition ν) (n + 1))
  have hle : E.colLen 0 ≤ n + 1 := YoungDiagram.colLen_zero_ofRowLensFin_le _ _
  have hpos : 0 < E.rowLen n := by
    have hr := YoungDiagram.rowLen_ofRowLensFin
      (fun i : Fin (n + 1) ↦ (YoungDiagram.ofPartition ν).rowLen i + 1)
      (antitone_rowLen_add_one (YoungDiagram.ofPartition ν) (n + 1))
      (Fin.last n)
    change 0 < E.rowLen (Fin.last n)
    rw [hr]
    exact Nat.succ_pos _
  have hmem : (n, 0) ∈ E := YoungDiagram.mem_iff_lt_rowLen.mpr hpos
  have hlt : n < E.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp hmem
  omega

private noncomputable def removeColPartition {n k : ℕ} (μ : (k + (n + 1)).Partition)
    (hμ : μ.parts.card = n + 1) :
    k.Partition :=
  let E := YoungDiagram.ofPartition μ
  (YoungDiagram.ofRowLensFin (fun i : Fin (n + 1) ↦ E.rowLen i - 1)
    (antitone_rowLen_sub_one E (n + 1))).toPartition (by
    have hcol : E.colLen 0 = n + 1 := by
      rw [YoungDiagram.colLen_zero_ofPartition, hμ]
    have hge : ∀ i : Fin (n + 1), 1 ≤ E.rowLen i := by
      intro i
      have hlt : (i : ℕ) < E.colLen 0 := by
        rw [hcol]
        exact i.isLt
      exact YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hlt)
    have hsum :
        (∑ i : Fin (n + 1), (E.rowLen i - 1)) + (n + 1) = ∑ i : Fin (n + 1), E.rowLen i := by
      calc
        (∑ i : Fin (n + 1), (E.rowLen i - 1)) + (n + 1)
            = ∑ i : Fin (n + 1), ((E.rowLen i - 1) + 1) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
                  mul_one]
        _ = ∑ i : Fin (n + 1), E.rowLen i :=
              Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hge i)
    have htot : ∑ i : Fin (n + 1), E.rowLen i = k + (n + 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ E.rowLen i) (n + 1),
        ← YoungDiagram.card_eq_sum_range_rowLen E hcol.le, YoungDiagram.card_ofPartition]
    rw [YoungDiagram.card_ofRowLensFin]
    omega)

private lemma ofPartition_removeColPartition {n k : ℕ} (μ : (k + (n + 1)).Partition)
    (hμ : μ.parts.card = n + 1) :
    YoungDiagram.ofPartition (removeColPartition μ hμ) =
      YoungDiagram.ofRowLensFin
        (fun i : Fin (n + 1) ↦ (YoungDiagram.ofPartition μ).rowLen i - 1)
        (antitone_rowLen_sub_one (YoungDiagram.ofPartition μ) (n + 1)) := by
  unfold removeColPartition
  exact YoungDiagram.ofPartition_toPartition _

private lemma card_parts_removeColPartition_le {n k : ℕ} (μ : (k + (n + 1)).Partition)
    (hμ : μ.parts.card = n + 1) :
    (removeColPartition μ hμ).parts.card ≤ n + 1 := by
  rw [← YoungDiagram.colLen_zero_ofPartition, ofPartition_removeColPartition]
  exact YoungDiagram.colLen_zero_ofRowLensFin_le _ _

/-- **Single-column shift recurrence for equal-rank `GL_{n+1}` Schur pairings**:
`C_{k+n+1}(α, β) = C_{k+n+1}^{mir}(α, β) + (∏_i α_i)(∏_j β_j) C_k(α, β)`. -/
theorem schurDegreePairing_add_succ_eq_mirabolic_add_central {n : ℕ}
    (α β : Fin (n + 1) → ℂ) (k : ℕ) :
    schurDegreePairing α β (k + (n + 1)) =
      mirabolicDegreePairing α β (k + (n + 1)) +
        ((∏ i : Fin (n + 1), α i) * (∏ j : Fin (n + 1), β j)) * schurDegreePairing α β k := by
  have hmin : min (n + 1) (n + 1) = n + 1 := min_self (n + 1)
  rw [schurDegreePairing_eq_sum_filter_min, schurDegreePairing_eq_sum_filter_min, hmin,
    mirabolicDegreePairing_def]
  set Sfull := Finset.univ.filter (fun μ : (k + (n + 1)).Partition ↦ μ.parts.card ≤ n + 1)
  set Smir := Finset.univ.filter (fun μ : (k + (n + 1)).Partition ↦ μ.parts.card ≤ n)
  set Stop := Finset.univ.filter (fun μ : (k + (n + 1)).Partition ↦ μ.parts.card = n + 1)
  have hpart : Sfull = Smir ∪ Stop := by
    ext μ
    simp only [Sfull, Smir, Stop, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hdisj : Disjoint Smir Stop := by
    rw [Finset.disjoint_left]
    intro μ h₁ h₂
    simp only [Smir, Stop, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    omega
  rw [hpart, Finset.sum_union hdisj]
  congr 1
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij'
    (fun ν hν ↦ prependColPartition ν (Finset.mem_filter.mp hν).2)
    (fun μ hμ ↦ removeColPartition μ (Finset.mem_filter.mp hμ).2)
    ?_ ?_ ?_ ?_ ?_
  · intro ν hν
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, card_parts_prependColPartition ν (Finset.mem_filter.mp hν).2⟩
  · intro μ hμ
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, card_parts_removeColPartition_le μ (Finset.mem_filter.mp hμ).2⟩
  · intro ν hν
    have hν_le : ν.parts.card ≤ n + 1 := (Finset.mem_filter.mp hν).2
    apply YoungDiagram.ofPartition_injective
    rw [ofPartition_removeColPartition]
    apply YoungDiagram.rowLen_injective
    funext j
    by_cases hj : j < n + 1
    · have h₁ := YoungDiagram.rowLen_ofRowLensFin
        (fun i : Fin (n + 1) ↦
          (YoungDiagram.ofPartition (prependColPartition ν hν_le)).rowLen i - 1)
        (antitone_rowLen_sub_one _ (n + 1)) ⟨j, hj⟩
      have h₂ : (YoungDiagram.ofPartition (prependColPartition ν hν_le)).rowLen j =
          (YoungDiagram.ofPartition ν).rowLen j + 1 := by
        rw [ofPartition_prependColPartition]
        exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨j, hj⟩
      simpa only [h₂, Nat.add_sub_cancel] using h₁
    · have hge : n + 1 ≤ j := Nat.le_of_not_lt hj
      rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hge]
      have hcol : (YoungDiagram.ofPartition ν).colLen 0 ≤ j := by
        rw [YoungDiagram.colLen_zero_ofPartition]
        exact hν_le.trans hge
      exact (YoungDiagram.rowLen_eq_zero_of_colLen_le hcol).symm
  · intro μ hμ
    have hμ_eq : μ.parts.card = n + 1 := (Finset.mem_filter.mp hμ).2
    apply YoungDiagram.ofPartition_injective
    rw [ofPartition_prependColPartition]
    apply YoungDiagram.rowLen_injective
    funext j
    by_cases hj : j < n + 1
    · have h₁ := YoungDiagram.rowLen_ofRowLensFin
        (fun i : Fin (n + 1) ↦
          (YoungDiagram.ofPartition (removeColPartition μ hμ_eq)).rowLen i + 1)
        (antitone_rowLen_add_one _ (n + 1)) ⟨j, hj⟩
      have h₂ : (YoungDiagram.ofPartition (removeColPartition μ hμ_eq)).rowLen j =
          (YoungDiagram.ofPartition μ).rowLen j - 1 := by
        rw [ofPartition_removeColPartition]
        exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨j, hj⟩
      have hlt_col : j < (YoungDiagram.ofPartition μ).colLen 0 := by
        rwa [YoungDiagram.colLen_zero_ofPartition, hμ_eq]
      have hpos : 1 ≤ (YoungDiagram.ofPartition μ).rowLen j :=
        YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hlt_col)
      simpa only [h₂, Nat.sub_add_cancel hpos] using h₁
    · have hge : n + 1 ≤ j := Nat.le_of_not_lt hj
      rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hge]
      have hcol : (YoungDiagram.ofPartition μ).colLen 0 ≤ j := by
        rw [YoungDiagram.colLen_zero_ofPartition, hμ_eq]
        exact hge
      exact (YoungDiagram.rowLen_eq_zero_of_colLen_le hcol).symm
  · intro ν hν
    have hν_le : ν.parts.card ≤ n + 1 := (Finset.mem_filter.mp hν).2
    have hcol₁ : (YoungDiagram.ofPartition ν).colLen 0 ≤ n + 1 := by
      rwa [YoungDiagram.colLen_zero_ofPartition]
    have hcol₂ : (YoungDiagram.ofPartition (prependColPartition ν hν_le)).colLen 0 ≤ n + 1 := by
      rw [YoungDiagram.colLen_zero_ofPartition, card_parts_prependColPartition]
    have hrow : ∀ j < n + 1,
        (YoungDiagram.ofPartition (prependColPartition ν hν_le)).rowLen j =
          (YoungDiagram.ofPartition ν).rowLen j + 1 := by
      intro j hj
      rw [ofPartition_prependColPartition]
      exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨j, hj⟩
    have hschur :
        TauCeti.schurPoly (Fin (n + 1)) ℂ (prependColPartition ν hν_le) =
          (∏ i : Fin (n + 1), (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℂ)) *
            TauCeti.schurPoly (Fin (n + 1)) ℂ ν := by
      rw [schurPoly_fin_eq_diagramSchurPoly, schurPoly_fin_eq_diagramSchurPoly]
      simpa only [pow_one] using
        TauCeti.diagramSchurPoly_eq_prod_X_pow_mul_of_rowLen_eq_add ℂ hcol₁ hcol₂ hrow
    rw [hschur]
    simp only [map_mul, map_prod, MvPolynomial.aeval_X]
    ring

private lemma prod_fin_succ_lt_one {n : ℕ} {f : Fin (n + 1) → ℝ}
    (h0 : ∀ i, 0 ≤ f i) (hlt : ∀ i, f i < 1) :
    ∏ i : Fin (n + 1), f i < 1 := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_one]
    exact hlt 0
  | succ m ih =>
    rw [Fin.prod_univ_succ]
    have hih : ∏ i : Fin (m + 1), f i.succ < 1 :=
      ih (fun i ↦ h0 i.succ) (fun i ↦ hlt i.succ)
    calc
      f 0 * ∏ i : Fin (m + 1), f i.succ ≤ f 0 * 1 :=
        mul_le_mul_of_nonneg_left hih.le (h0 0)
      _ = f 0 := mul_one _
      _ < 1 := hlt 0

private lemma norm_central_factor_lt_one {n : ℕ} {α β : Fin (n + 1) → ℂ} {x : ℂ}
    (hx : ∀ i j, ‖α i * β j * x‖ < 1) :
    ‖((∏ i : Fin (n + 1), α i) * (∏ j : Fin (n + 1), β j)) * x ^ (n + 1)‖ < 1 := by
  have hrew :
      ((∏ i : Fin (n + 1), α i) * (∏ j : Fin (n + 1), β j)) * x ^ (n + 1) =
        ∏ i : Fin (n + 1), (α i * β i * x) := by
    rw [← Finset.prod_mul_distrib, ← Fin.prod_const (n + 1) x, ← Finset.prod_mul_distrib]
  rw [hrew, norm_prod]
  exact prod_fin_succ_lt_one (fun _ ↦ norm_nonneg _) (fun i ↦ hx i i)

/-- Absolute summability of the equal-rank mirabolic boundary series when
`∀ i j, ‖α i * β j * q^{-s}‖ < 1`. -/
theorem summable_norm_mirabolicDegreePairing_eq_rank {n : ℕ} (q : ℝ) (α β : Fin (n + 1) → ℂ)
    (s : ℂ) (hs : ∀ i j, ‖α i * β j * (q : ℂ) ^ (-s)‖ < 1) :
    Summable (fun k : ℕ ↦ ‖mirabolicDegreePairing α β k * (q : ℂ) ^ (-(k : ℂ) * s)‖) := by
  set x : ℂ := (q : ℂ) ^ (-s)
  set ω : ℂ := (∏ i : Fin (n + 1), α i) * (∏ j : Fin (n + 1), β j)
  simp_rw [← cpow_neg_nat_mul q s]
  have hA : Summable (fun k : ℕ ↦ ‖schurDegreePairing α β k * x ^ k‖) :=
    summable_norm_schurDegreePairing_mul_pow α β hs
  set B : ℕ → ℂ := fun d ↦ schurDegreePairing α β d * x ^ d - mirabolicDegreePairing α β d * x ^ d
  have hB_shift : ∀ k : ℕ,
      ‖B (k + (n + 1))‖ = ‖ω * x ^ (n + 1)‖ * ‖schurDegreePairing α β k * x ^ k‖ := by
    intro k
    have hrec := schurDegreePairing_add_succ_eq_mirabolic_add_central α β k
    have hBk : B (k + (n + 1)) = (ω * x ^ (n + 1)) * (schurDegreePairing α β k * x ^ k) := by
      dsimp only [B, ω]
      rw [hrec, pow_add]
      ring
    rw [hBk, norm_mul]
  have hB_norm : Summable (fun d : ℕ ↦ ‖B d‖) := by
    rw [← summable_nat_add_iff (n + 1)]
    simpa only [hB_shift] using hA.mul_left ‖ω * x ^ (n + 1)‖
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_ (hA.add hB_norm)
  intro d
  have hMd : mirabolicDegreePairing α β d * x ^ d =
      schurDegreePairing α β d * x ^ d - B d := by
    dsimp only [B]
    ring
  rw [hMd]
  exact norm_sub_le _ _

/-- Closed-form geometric evaluation of the central `Z_{n+1}` Tate series in the convergence
region `∀ i j, ‖α i * β j * q^{-s}‖ < 1`. -/
theorem central_tate_series_eq_inv {n : ℕ} (q : ℝ) (α β : Fin (n + 1) → ℂ) (s : ℂ)
    (hs : ∀ i j, ‖α i * β j * (q : ℂ) ^ (-s)‖ < 1) :
    (∑' r : ℕ,
        (((∏ i : Fin (n + 1), α i) * (∏ j : Fin (n + 1), β j)) *
          (q : ℂ) ^ (-((n + 1 : ℕ) : ℂ) * s)) ^ r) =
      (1 - ((∏ i : Fin (n + 1), α i) * (∏ j : Fin (n + 1), β j)) *
        (q : ℂ) ^ (-((n + 1 : ℕ) : ℂ) * s))⁻¹ := by
  rw [← cpow_neg_nat_mul q s (n + 1)]
  exact tsum_geometric_of_norm_lt_one (norm_central_factor_lt_one hs)

/-- **Equal-rank (`m = n + 1`) mirabolic--Tate unfolding**: multiplying the central `Z_{n+1}` Tate
geometric series by the mirabolic boundary series reconstructs `localEulerFactor q α β s`. -/
theorem equalRank_mirabolic_tate_unfolding {n : ℕ} (q : ℝ) (α β : Fin (n + 1) → ℂ) (s : ℂ)
    (hs : ∀ i j, ‖α i * β j * (q : ℂ) ^ (-s)‖ < 1) :
    (∑' r : ℕ,
        (((∏ i : Fin (n + 1), α i) * (∏ j : Fin (n + 1), β j)) *
          (q : ℂ) ^ (-((n + 1 : ℕ) : ℂ) * s)) ^ r) *
      (∑' k : ℕ, mirabolicDegreePairing α β k * (q : ℂ) ^ (-(k : ℂ) * s)) =
      localEulerFactor q α β s := by
  set x : ℂ := (q : ℂ) ^ (-s)
  set ω : ℂ := (∏ i : Fin (n + 1), α i) * (∏ j : Fin (n + 1), β j)
  have hω_lt : ‖ω * x ^ (n + 1)‖ < 1 := norm_central_factor_lt_one hs
  have hne : 1 - ω * x ^ (n + 1) ≠ 0 := by
    intro hz
    have heq : ω * x ^ (n + 1) = 1 := (sub_eq_zero.mp hz).symm
    rw [heq, norm_one] at hω_lt
    exact lt_irrefl 1 hω_lt
  rw [central_tate_series_eq_inv q α β s hs]
  simp_rw [← cpow_neg_nat_mul q s]
  have hA : Summable (fun k : ℕ ↦ schurDegreePairing α β k * x ^ k) :=
    (summable_norm_schurDegreePairing_mul_pow α β hs).of_norm
  have hM : Summable (fun k : ℕ ↦ mirabolicDegreePairing α β k * x ^ k) := by
    have hMn := summable_norm_mirabolicDegreePairing_eq_rank q α β s hs
    simp_rw [← cpow_neg_nat_mul q s] at hMn
    exact hMn.of_norm
  set B : ℕ → ℂ := fun d ↦ schurDegreePairing α β d * x ^ d - mirabolicDegreePairing α β d * x ^ d
  have hB : Summable B := hA.sub hM
  have hB_init : ∑ d ∈ Finset.range (n + 1), B d = 0 := by
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hd_lt : d < n + 1 := Finset.mem_range.mp hd
    dsimp only [B]
    rw [schurDegreePairing_eq_mirabolicDegreePairing_of_lt α β hd_lt, sub_self]
  have hB_shift : ∀ k : ℕ,
      B (k + (n + 1)) = (ω * x ^ (n + 1)) * (schurDegreePairing α β k * x ^ k) := by
    intro k
    dsimp only [B, ω]
    rw [schurDegreePairing_add_succ_eq_mirabolic_add_central α β k, pow_add]
    ring
  have hB_tsum :
      (∑' d : ℕ, B d) =
        (ω * x ^ (n + 1)) * (∑' k : ℕ, schurDegreePairing α β k * x ^ k) := by
    rw [← hB.sum_add_tsum_nat_add (n + 1), hB_init, zero_add]
    simp_rw [hB_shift]
    exact tsum_mul_left
  have hM_tsum :
      (∑' k : ℕ, mirabolicDegreePairing α β k * x ^ k) =
        (1 - ω * x ^ (n + 1)) * (∑' k : ℕ, schurDegreePairing α β k * x ^ k) := by
    calc
      (∑' k : ℕ, mirabolicDegreePairing α β k * x ^ k)
          = (∑' k : ℕ, schurDegreePairing α β k * x ^ k) - (∑' d : ℕ, B d) := by
              rw [hA.tsum_sub hM]
              ring
      _ = (1 - ω * x ^ (n + 1)) * (∑' k : ℕ, schurDegreePairing α β k * x ^ k) := by
              rw [hB_tsum]
              ring
  rw [hM_tsum, inv_mul_cancel_left₀ hne, tsum_schurDegreePairing_mul_pow α β hs,
    localEulerFactor_def]

/-- In strict rank `m < n + 1`, every partition `μ` with `μ.parts.card ≤ m` already defines a
coweight in the mirabolic boundary cone on `Fin (n + 1)` (`rowLen n = 0`). -/
theorem rowLen_last_ofPartition_eq_zero_of_lt {n m k : ℕ} (hm : m < n + 1) {μ : k.Partition}
    (hμ : μ.parts.card ≤ m) :
    IsMirabolicCoweight (fun i : Fin (n + 1) ↦ (YoungDiagram.ofPartition μ).rowLen i) := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    exact (YoungDiagram.ofPartition μ).rowLen_anti i j hij
  · apply YoungDiagram.rowLen_eq_zero_of_colLen_le
    rw [YoungDiagram.colLen_zero_ofPartition]
    change μ.parts.card ≤ n
    omega

/-- In strict rank `m < n + 1`, `mirabolicDegreePairing` already equals the full
`schurDegreePairing` with no missing central-shift terms. -/
theorem mirabolicDegreePairing_eq_schurDegreePairing_of_lt {n m : ℕ} (hm : m < n + 1)
    (α : Fin (n + 1) → ℂ) (β : Fin m → ℂ) (k : ℕ) :
    mirabolicDegreePairing α β k = schurDegreePairing α β k := by
  rw [mirabolicDegreePairing_def, schurDegreePairing_eq_sum_filter_min]
  have hmin : min (n + 1) m = m := min_eq_right hm.le
  rw [hmin]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro μ hμ
    rw [Finset.mem_filter] at hμ ⊢
    exact ⟨hμ.1, by omega⟩
  · intro μ _ h₂
    have hnot_le : ¬ μ.parts.card ≤ m := fun hle ↦
      h₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ μ, hle⟩)
    have hgt : m < μ.parts.card := Nat.lt_of_not_le hnot_le
    rw [aeval_schurPoly_eq_zero_of_card_lt_length β μ hgt, mul_zero]

/-- **Strict-rank (`m < n + 1`) projection unfolding**: the mirabolic boundary series alone
evaluates to `localEulerFactor q α β s`, with no central Tate factor. -/
theorem strictRank_mirabolic_projection_unfolding {n m : ℕ} (hm : m < n + 1) (q : ℝ)
    (α : Fin (n + 1) → ℂ) (β : Fin m → ℂ) (s : ℂ)
    (hs : ∀ i j, ‖α i * β j * (q : ℂ) ^ (-s)‖ < 1) :
    (∑' k : ℕ, mirabolicDegreePairing α β k * (q : ℂ) ^ (-(k : ℂ) * s)) =
      localEulerFactor q α β s := by
  simp_rw [mirabolicDegreePairing_eq_schurDegreePairing_of_lt hm α β]
  exact tsum_schurDegreePairing_eq_localEulerFactor q α β s hs

/-! ### Section 4: Jacquet--Shalika Whittaker $L^2$-Bound and Critical-Boundary Convergence -/

/-- Local unramified Whittaker $L^2$-norm series term at `s = 1`:
`(∑_{μ ⊢ k} ‖s_μ(α)‖ ^ 2) * (q⁻¹) ^ k`. -/
@[expose]
noncomputable def whittakerL2Term (q : ℝ) {n : ℕ} (α : Fin n → ℂ) (k : ℕ) : ℝ :=
  (∑ μ : k.Partition, ‖MvPolynomial.aeval α (TauCeti.schurPoly (Fin n) ℂ μ)‖ ^ 2) * (q⁻¹) ^ k

/-- Unfolding formula for `whittakerL2Term`. -/
lemma whittakerL2Term_def (q : ℝ) {n : ℕ} (α : Fin n → ℂ) (k : ℕ) :
    whittakerL2Term q α k =
      (∑ μ : k.Partition, ‖MvPolynomial.aeval α (TauCeti.schurPoly (Fin n) ℂ μ)‖ ^ 2) *
        (q⁻¹) ^ k :=
  rfl

/-- Integer-power restatement of `whittakerL2Term`. -/
lemma whittakerL2Term_eq_zpow (q : ℝ) {n : ℕ} (α : Fin n → ℂ) (k : ℕ) :
    whittakerL2Term q α k =
      (∑ μ : k.Partition, ‖MvPolynomial.aeval α (TauCeti.schurPoly (Fin n) ℂ μ)‖ ^ 2) *
        q ^ (-(k : ℤ)) := by
  rw [whittakerL2Term_def, zpow_neg, zpow_natCast, inv_pow]

/-- Nonnegativity of `whittakerL2Term` for `q ≥ 0`. -/
lemma whittakerL2Term_nonneg {q : ℝ} (hq : 0 ≤ q) {n : ℕ} (α : Fin n → ℂ) (k : ℕ) :
    0 ≤ whittakerL2Term q α k := by
  rw [whittakerL2Term_def]
  refine mul_nonneg ?_ (pow_nonneg (inv_nonneg.mpr hq) k)
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma aeval_star_schurPoly {n k : ℕ} (α : Fin n → ℂ) (μ : k.Partition) :
    MvPolynomial.aeval (fun j ↦ star (α j)) (TauCeti.schurPoly (Fin n) ℂ μ) =
      star (MvPolynomial.aeval α (TauCeti.schurPoly (Fin n) ℂ μ)) := by
  rw [← TauCeti.map_schurPoly (σ := Fin n) μ (Nat.castRingHom ℂ)]
  induction (TauCeti.schurPoly (Fin n) ℕ μ) using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [map_add, star_add, hp₁, hp₂]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X, star_mul', hp]

private lemma cast_sum_norm_sq_schurPoly {n : ℕ} (α : Fin n → ℂ) (k : ℕ) :
    ((∑ μ : k.Partition, ‖MvPolynomial.aeval α (TauCeti.schurPoly (Fin n) ℂ μ)‖ ^ 2 : ℝ) : ℂ) =
      schurDegreePairing α (fun j ↦ star (α j)) k := by
  rw [schurDegreePairing_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [aeval_star_schurPoly, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma one_sub_mul_geometric_powerSeries (γ : ℂ) :
    (1 - PowerSeries.C γ * PowerSeries.X) * PowerSeries.mk (fun r : ℕ ↦ γ ^ r) = 1 := by
  ext k
  rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul]
  cases k with
  | zero =>
    simp [PowerSeries.coeff_zero_X_mul]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte, pow_succ', sub_self]

private lemma tsum_coeff_one_sub_mul {G : PowerSeries ℂ} {z : ℂ} (γ : ℂ)
    (hG : Summable (fun k : ℕ ↦ PowerSeries.coeff k G * z ^ k)) :
    Summable (fun k : ℕ ↦
        PowerSeries.coeff k ((1 - PowerSeries.C γ * PowerSeries.X) * G) * z ^ k) ∧
      (∑' k : ℕ,
          PowerSeries.coeff k ((1 - PowerSeries.C γ * PowerSeries.X) * G) * z ^ k) =
        (1 - γ * z) * (∑' k : ℕ, PowerSeries.coeff k G * z ^ k) := by
  set u : ℕ → ℂ := fun k ↦ PowerSeries.coeff k G * z ^ k
  set v : ℕ → ℂ := fun k ↦ PowerSeries.coeff k (PowerSeries.C γ * (PowerSeries.X * G)) * z ^ k
  have hv0 : v 0 = 0 := by
    simp [v, PowerSeries.coeff_zero_X_mul]
  have hv_succ : ∀ k : ℕ, v (k + 1) = (γ * z) * u k := by
    intro k
    simp only [v, u, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, pow_succ]
    ring
  have hv : Summable v := by
    rw [← summable_nat_add_iff 1]
    simpa only [hv_succ] using hG.mul_left (γ * z)
  have hterm : ∀ k : ℕ,
      PowerSeries.coeff k ((1 - PowerSeries.C γ * PowerSeries.X) * G) * z ^ k = u k - v k := by
    intro k
    rw [sub_mul, one_mul, mul_assoc, map_sub, sub_mul]
  refine ⟨?_, ?_⟩
  · simpa only [hterm] using hG.sub hv
  · simp_rw [hterm]
    rw [hG.tsum_sub hv]
    have hv_tsum : (∑' k : ℕ, v k) = (γ * z) * (∑' k : ℕ, u k) := by
      have hsplit := hv.sum_add_tsum_nat_add 1
      rw [Finset.sum_range_one, hv0, zero_add] at hsplit
      rw [← hsplit]
      simp_rw [hv_succ]
      exact tsum_mul_left
    rw [hv_tsum]
    ring

private lemma tsum_coeff_prod_one_sub_mul {I : Type*} (s : Finset I)
    (γ : I → ℂ) {G : PowerSeries ℂ} {z : ℂ}
    (hG : Summable (fun k : ℕ ↦ PowerSeries.coeff k G * z ^ k)) :
    Summable (fun k : ℕ ↦
        PowerSeries.coeff k
          ((∏ p ∈ s, (1 - PowerSeries.C (γ p) * PowerSeries.X)) * G) * z ^ k) ∧
      (∑' k : ℕ,
          PowerSeries.coeff k
            ((∏ p ∈ s, (1 - PowerSeries.C (γ p) * PowerSeries.X)) * G) * z ^ k) =
        (∏ p ∈ s, (1 - γ p * z)) * (∑' k : ℕ, PowerSeries.coeff k G * z ^ k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, one_mul, one_mul]
    exact ⟨hG, rfl⟩
  | @insert a s ha ih =>
    obtain ⟨hs_sum, hs_tsum⟩ := ih
    rw [Finset.prod_insert ha, mul_assoc]
    obtain ⟨ha_sum, ha_tsum⟩ := tsum_coeff_one_sub_mul (γ a) hs_sum
    refine ⟨ha_sum, ?_⟩
    rw [ha_tsum, hs_tsum, Finset.prod_insert ha, mul_assoc]

/-- **Jacquet--Shalika unitary Whittaker $L^2$-bound (JS 1981, Part I, Corollary 2.5)**:
if `1 < q` and the local Whittaker $L^2$-series at `s = 1` is summable, then
`‖α i‖ < Real.sqrt q` for every `i : Fin n`. -/
theorem norm_lt_sqrt_of_summable_whittakerNormSq {n : ℕ} {q : ℝ} (hq : 1 < q)
    {α : Fin n → ℂ}
    (hsum : Summable (fun k : ℕ ↦
      (∑ μ : k.Partition, ‖MvPolynomial.aeval α (TauCeti.schurPoly (Fin n) ℂ μ)‖ ^ 2) *
        (q⁻¹) ^ k)) :
    ∀ i : Fin n, ‖α i‖ < Real.sqrt q := by
  intro i₀
  by_contra hnot
  have hge : Real.sqrt q ≤ ‖α i₀‖ := le_of_not_gt hnot
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hsq_ge : q ≤ ‖α i₀‖ ^ 2 := by
    calc
      q = Real.sqrt q ^ 2 := (Real.sq_sqrt hq_pos.le).symm
      _ ≤ ‖α i₀‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg q) hge 2
  have hnorm_sq_pos : 0 < ‖α i₀‖ ^ 2 := hq_pos.trans_le hsq_ge
  set t₀ : ℝ := (‖α i₀‖ ^ 2)⁻¹
  have ht₀_pos : 0 < t₀ := inv_pos.mpr hnorm_sq_pos
  have ht₀_le : t₀ ≤ q⁻¹ := inv_anti₀ hq_pos hsq_ge
  set c : ℕ → ℝ := fun k ↦
    ∑ μ : k.Partition, ‖MvPolynomial.aeval α (TauCeti.schurPoly (Fin n) ℂ μ)‖ ^ 2
  have hc_nonneg : ∀ k : ℕ, 0 ≤ c k := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_t₀ : Summable (fun k : ℕ ↦ c k * t₀ ^ k) := by
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hc_nonneg k) (pow_nonneg ht₀_pos.le k))
      ?_ hsum
    intro k
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₀_pos.le ht₀_le k) (hc_nonneg k)
  set F : PowerSeries ℂ := PowerSeries.mk (fun k : ℕ ↦ (c k : ℂ))
  have hF_sum : Summable (fun k : ℕ ↦ PowerSeries.coeff k F * (t₀ : ℂ) ^ k) := by
    have hcast : (fun k : ℕ ↦ PowerSeries.coeff k F * (t₀ : ℂ) ^ k) =
        fun k : ℕ ↦ ((c k * t₀ ^ k : ℝ) : ℂ) := by
      funext k
      simp [F]
    rw [hcast]
    exact Complex.summable_ofReal.mpr hsum_t₀
  have hF_eq :
      F = ∏ p : Fin n × Fin n, PowerSeries.mk (fun r : ℕ ↦ (α p.1 * star (α p.2)) ^ r) := by
    ext k
    dsimp only [F, c]
    rw [PowerSeries.coeff_mk, cast_sum_norm_sq_schurPoly]
    have hmk := mk_schurDegreePairing_mul_pow α (fun j ↦ star (α j)) 1
    simpa only [one_pow, mul_one, PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff k) hmk
  have hprod_one :
      (∏ p : Fin n × Fin n, (1 - PowerSeries.C (α p.1 * star (α p.2)) * PowerSeries.X)) * F =
        1 := by
    rw [hF_eq, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun p _ ↦ ?_
    exact one_sub_mul_geometric_powerSeries (α p.1 * star (α p.2))
  have heval := (tsum_coeff_prod_one_sub_mul (Finset.univ : Finset (Fin n × Fin n))
    (fun p ↦ α p.1 * star (α p.2)) hF_sum).2
  rw [hprod_one] at heval
  have hlhs : (∑' k : ℕ, PowerSeries.coeff k (1 : PowerSeries ℂ) * (t₀ : ℂ) ^ k) = 1 := by
    rw [tsum_eq_single 0]
    · simp
    · intro k hk
      simp [PowerSeries.coeff_one, hk]
  have hzero_fac :
      1 - α i₀ * star (α i₀) * (t₀ : ℂ) = 0 := by
    have hmul : α i₀ * star (α i₀) = ((‖α i₀‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hmul]
    dsimp [t₀]
    rw [Complex.ofReal_inv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hnorm_sq_pos.ne'), sub_self]
  have hprod_zero :
      (∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)),
        (1 - α p.1 * star (α p.2) * (t₀ : ℂ))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (i₀, i₀)) hzero_fac
  rw [hlhs, hprod_zero, zero_mul] at heval
  exact one_ne_zero heval

/-- Exact equivalence between summability of `whittakerL2Term q α` and the Jacquet--Shalika bound
`∀ i, ‖α i‖ < Real.sqrt q` for `1 < q`. -/
theorem summable_whittakerL2Term_iff {n : ℕ} {q : ℝ} (hq : 1 < q) (α : Fin n → ℂ) :
    Summable (whittakerL2Term q α) ↔ ∀ i : Fin n, ‖α i‖ < Real.sqrt q := by
  constructor
  · exact norm_lt_sqrt_of_summable_whittakerNormSq hq
  · intro hbound
    have hq_pos : 0 < q := zero_lt_one.trans hq
    have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
    have hx : ∀ i j : Fin n, ‖α i * star (α j) * (q⁻¹ : ℂ)‖ < 1 := by
      intro i j
      rw [norm_mul, norm_mul, norm_star, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hq_pos.le]
      have hprod_lt : ‖α i‖ * ‖α j‖ < q := by
        calc
          ‖α i‖ * ‖α j‖ ≤ ‖α i‖ * Real.sqrt q :=
            mul_le_mul_of_nonneg_left (hbound j).le (norm_nonneg _)
          _ < Real.sqrt q * Real.sqrt q :=
            mul_lt_mul_of_pos_right (hbound i) hsqrt_pos
          _ = q := Real.mul_self_sqrt hq_pos.le
      calc
        ‖α i‖ * ‖α j‖ * q⁻¹ < q * q⁻¹ :=
          mul_lt_mul_of_pos_right hprod_lt (inv_pos.mpr hq_pos)
        _ = 1 := mul_inv_cancel₀ hq_pos.ne'
    have hnorm := summable_norm_schurDegreePairing_mul_pow α (fun j ↦ star (α j)) hx
    have heq : ∀ k : ℕ,
        ‖schurDegreePairing α (fun j ↦ star (α j)) k * (q⁻¹ : ℂ) ^ k‖ = whittakerL2Term q α k := by
      intro k
      have hcast :
          schurDegreePairing α (fun j ↦ star (α j)) k * (q⁻¹ : ℂ) ^ k =
            (whittakerL2Term q α k : ℂ) := by
        rw [whittakerL2Term_def, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv,
          cast_sum_norm_sq_schurPoly]
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (whittakerL2Term_nonneg hq_pos.le α k)]
    simpa only [heq] using hnorm

/-- **Critical-boundary bound (`Re(s) ≥ 1`)**: if both `α` and `β` have convergent local Whittaker
$L^2$-series at `q > 1`, then `‖α i * star (β j) * q^{-s}‖ < 1` for every `s` with `1 ≤ s.re`
(including on the critical boundary `s.re = 1`). -/
theorem norm_mul_star_cpow_lt_one_of_re_ge_one {n m : ℕ} {q : ℝ} (hq : 1 < q)
    {α : Fin n → ℂ} {β : Fin m → ℂ}
    (hα : Summable (whittakerL2Term q α)) (hβ : Summable (whittakerL2Term q β))
    {s : ℂ} (hs : 1 ≤ s.re) (i : Fin n) (j : Fin m) :
    ‖α i * star (β j) * (q : ℂ) ^ (-s)‖ < 1 := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have hαi : ‖α i‖ < Real.sqrt q := norm_lt_sqrt_of_summable_whittakerNormSq hq hα i
  have hβj : ‖β j‖ < Real.sqrt q := norm_lt_sqrt_of_summable_whittakerNormSq hq hβ j
  have hprod_lt : ‖α i‖ * ‖β j‖ < q := by
    calc
      ‖α i‖ * ‖β j‖ ≤ ‖α i‖ * Real.sqrt q :=
        mul_le_mul_of_nonneg_left hβj.le (norm_nonneg _)
      _ < Real.sqrt q * Real.sqrt q :=
        mul_lt_mul_of_pos_right hαi hsqrt_pos
      _ = q := Real.mul_self_sqrt hq_pos.le
  have hcpow_le : ‖(q : ℂ) ^ (-s)‖ ≤ q⁻¹ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hq_pos, Complex.neg_re]
    calc
      q ^ (-s.re) ≤ q ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hq.le (neg_le_neg hs)
      _ = q⁻¹ := Real.rpow_neg_one q
  rw [norm_mul, norm_mul, norm_star]
  calc
    ‖α i‖ * ‖β j‖ * ‖(q : ℂ) ^ (-s)‖ ≤ ‖α i‖ * ‖β j‖ * q⁻¹ :=
      mul_le_mul_of_nonneg_left hcpow_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ < q * q⁻¹ := mul_lt_mul_of_pos_right hprod_lt (inv_pos.mpr hq_pos)
    _ = 1 := mul_inv_cancel₀ hq_pos.ne'

/-- Absolute convergence and Euler-factor evaluation of the local Rankin--Selberg series for all
`s` with `1 ≤ s.re` whenever `α` and `β` have summable local Whittaker $L^2$-series. -/
theorem summable_rankinSelberg_of_re_ge_one {n m : ℕ} {q : ℝ} (hq : 1 < q)
    {α : Fin n → ℂ} {β : Fin m → ℂ}
    (hα : Summable (whittakerL2Term q α)) (hβ : Summable (whittakerL2Term q β))
    {s : ℂ} (hs : 1 ≤ s.re) :
    Summable (fun k : ℕ ↦
        ‖schurDegreePairing α (fun j ↦ star (β j)) k * (q : ℂ) ^ (-(k : ℂ) * s)‖) ∧
      (∑' k : ℕ, schurDegreePairing α (fun j ↦ star (β j)) k * (q : ℂ) ^ (-(k : ℂ) * s)) =
        localEulerFactor q α (fun j ↦ star (β j)) s := by
  have hlt : ∀ i j, ‖α i * star (β j) * (q : ℂ) ^ (-s)‖ < 1 :=
    norm_mul_star_cpow_lt_one_of_re_ge_one hq hα hβ hs
  refine ⟨?_, tsum_schurDegreePairing_eq_localEulerFactor q α (fun j ↦ star (β j)) s hlt⟩
  simp_rw [← cpow_neg_nat_mul q s]
  exact summable_norm_schurDegreePairing_mul_pow α (fun j ↦ star (β j)) hlt

/-- Nonvanishing of `localEulerFactor q α (star ∘ β) s` on the closed half-plane `1 ≤ s.re`
whenever `α` and `β` have summable local Whittaker $L^2$-series at `q > 1`. -/
theorem localEulerFactor_ne_zero_of_re_ge_one {n m : ℕ} {q : ℝ} (hq : 1 < q)
    {α : Fin n → ℂ} {β : Fin m → ℂ}
    (hα : Summable (whittakerL2Term q α)) (hβ : Summable (whittakerL2Term q β))
    {s : ℂ} (hs : 1 ≤ s.re) :
    localEulerFactor q α (fun j ↦ star (β j)) s ≠ 0 := by
  rw [localEulerFactor_def]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
  apply inv_ne_zero
  intro hsub
  have heq : α i * star (β j) * (q : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp hsub).symm
  have hlt := norm_mul_star_cpow_lt_one_of_re_ge_one hq hα hβ hs i j
  rw [heq, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-! ### Section 5: Classical Tempered Witness and Non-Tempered Sharpness Counterexample -/

/-- Classical tempered `GL_2` Satake parameter `(1, -1)`. -/
@[expose]
def temperedGL2Satake : Fin 2 → ℂ :=
  ![1, -1]

/-- First coordinate of `temperedGL2Satake`. -/
@[simp]
lemma temperedGL2Satake_zero : temperedGL2Satake 0 = 1 :=
  rfl

/-- Second coordinate of `temperedGL2Satake`. -/
@[simp]
lemma temperedGL2Satake_one : temperedGL2Satake 1 = -1 :=
  rfl

private lemma sqrt_four_eq_two : Real.sqrt 4 = 2 := by
  have h4 : (4 : ℝ) = 2 ^ 2 := by
    norm_num
  rw [h4, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

/-- Each entry of `temperedGL2Satake = ![1, -1]` has norm `1 < 2 = Real.sqrt 4`. -/
theorem norm_temperedGL2Satake_lt_sqrt_four (i : Fin 2) :
    ‖temperedGL2Satake i‖ < Real.sqrt 4 := by
  rw [sqrt_four_eq_two]
  fin_cases i
  · simp only [Fin.zero_eta, temperedGL2Satake_zero, norm_one]
    norm_num
  · simp only [Fin.mk_one, temperedGL2Satake_one, norm_neg, norm_one]
    norm_num

/-- Explicit summability of the local Whittaker $L^2$-series for `temperedGL2Satake` at `q = 4`. -/
theorem summable_whittakerL2Term_temperedGL2Satake :
    Summable (whittakerL2Term 4 temperedGL2Satake) := by
  rw [summable_whittakerL2Term_iff (by norm_num : (1 : ℝ) < 4)]
  exact norm_temperedGL2Satake_lt_sqrt_four

/-- Exact rational evaluation `256 / 225` of the local Whittaker $L^2$-series for
`temperedGL2Satake = ![1, -1]` at `q = 4`. -/
theorem tsum_whittakerL2Term_temperedGL2Satake :
    (∑' k : ℕ, whittakerL2Term 4 temperedGL2Satake k) = 256 / 225 := by
  have hx : ∀ i j : Fin 2,
      ‖temperedGL2Satake i * star (temperedGL2Satake j) * (4⁻¹ : ℂ)‖ < 1 := by
    intro i j
    fin_cases i
    · fin_cases j
      · norm_num [temperedGL2Satake]
      · norm_num [temperedGL2Satake]
    · fin_cases j
      · norm_num [temperedGL2Satake]
      · norm_num [temperedGL2Satake]
  have htsum := tsum_schurDegreePairing_mul_pow temperedGL2Satake
    (fun j ↦ star (temperedGL2Satake j)) hx
  have hcast : ∀ k : ℕ,
      schurDegreePairing temperedGL2Satake (fun j ↦ star (temperedGL2Satake j)) k * (4⁻¹ : ℂ) ^ k =
        (whittakerL2Term 4 temperedGL2Satake k : ℂ) := by
    intro k
    rw [whittakerL2Term_def, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv,
      cast_sum_norm_sq_schurPoly]
    norm_num
  simp_rw [hcast] at htsum
  rw [← Complex.ofReal_tsum] at htsum
  have hrhs :
      (∏ i : Fin 2, ∏ j : Fin 2,
        (1 - temperedGL2Satake i * star (temperedGL2Satake j) * (4⁻¹ : ℂ))⁻¹) =
        ((256 / 225 : ℝ) : ℂ) := by
    rw [Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
    norm_num [temperedGL2Satake]
  rw [hrhs] at htsum
  exact Complex.ofReal_injective htsum

/-- Non-tempered Satake parameter `(√q, (√q)⁻¹)` of the trivial representation of `GL_2`. -/
@[expose]
noncomputable def trivialGL2Satake (q : ℝ) : Fin 2 → ℂ :=
  ![(Real.sqrt q : ℂ), ((Real.sqrt q)⁻¹ : ℂ)]

/-- First coordinate of `trivialGL2Satake`. -/
@[simp]
lemma trivialGL2Satake_zero (q : ℝ) :
    trivialGL2Satake q 0 = (Real.sqrt q : ℂ) :=
  rfl

/-- Second coordinate of `trivialGL2Satake`. -/
@[simp]
lemma trivialGL2Satake_one (q : ℝ) :
    trivialGL2Satake q 1 = ((Real.sqrt q)⁻¹ : ℂ) :=
  rfl

/-- `trivialGL2Satake q` has trivial (unit) central character `α_0 * α_1 = 1` for `0 < q`. -/
theorem prod_trivialGL2Satake_eq_one {q : ℝ} (hq : 0 < q) :
    ∏ i : Fin 2, trivialGL2Satake q i = 1 := by
  rw [Fin.prod_univ_two, trivialGL2Satake_zero, trivialGL2Satake_one, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hq).ne', Complex.ofReal_one]

/-- **Sharpness counterexample**: for every `q > 1`, the trivial-representation Satake parameter
`trivialGL2Satake q = ![√q, (√q)⁻¹]` has divergent local Whittaker $L^2$-series, proving sharpness
of the strict inequality `‖α i‖ < √q`. -/
theorem not_summable_whittakerL2Term_trivialGL2Satake {q : ℝ} (hq : 1 < q) :
    ¬ Summable (whittakerL2Term q (trivialGL2Satake q)) := by
  intro hsum
  have hlt := norm_lt_sqrt_of_summable_whittakerNormSq hq hsum 0
  rw [trivialGL2Satake_zero, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg q)] at hlt
  exact lt_irrefl (Real.sqrt q) hlt

/-- Concrete dyadic sharpness witness at `q = 4`: for `α = ![2, 2⁻¹]`, `‖α 0‖ = 2 = √4` and
`(∑_{μ ⊢ k} ‖s_μ(2, 1/2)‖ ^ 2) * (4⁻¹) ^ k` is not summable. -/
theorem not_summable_whittakerNormSq_four_two_half :
    ¬ Summable (fun k : ℕ ↦
      (∑ μ : k.Partition,
        ‖MvPolynomial.aeval ![(2 : ℂ), (2⁻¹ : ℂ)] (TauCeti.schurPoly (Fin 2) ℂ μ)‖ ^ 2) *
        (4⁻¹ : ℝ) ^ k) := by
  have heq : (![(2 : ℂ), (2⁻¹ : ℂ)] : Fin 2 → ℂ) = trivialGL2Satake 4 := by
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, trivialGL2Satake_zero, sqrt_four_eq_two,
        Complex.ofReal_ofNat]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, trivialGL2Satake_one,
        sqrt_four_eq_two, Complex.ofReal_ofNat]
  rw [heq]
  exact not_summable_whittakerL2Term_trivialGL2Satake (by norm_num : (1 : ℝ) < 4)

end PaperLib.RankinSelbergConvolution.CasselmanShalika
