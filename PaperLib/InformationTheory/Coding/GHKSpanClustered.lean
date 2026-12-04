module

public import PaperLib.InformationTheory.Coding.GHKTransition
public import PaperLib.InformationTheory.Coding.CoveringRate
public import PaperLib.InformationTheory.Coding.LocalPropertyThreshold
public import Mathlib.InformationTheory.Hamming

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Guruswami–Håstad–Kopparty (GHK) Span-Clustered Matrix Bounds

This module proves Theorem 6.1 and the accompanying entropy corollary of
Guruswami–Håstad–Kopparty (2011) for spanning `(ρ, L + 1)`-span-clustered matrices over a finite
field `F` of size `q` and radius `0 < ρ < 1 - 1/q`:

* `ghkConst`: the explicit constant `K'_{ρ,q}`.
* `ghkConst_le_exp`: `K'_{ρ,q} ≤ exp (5000 * (log q)^2 / min {ρ, (1 - 1/q - ρ)^2})`.
* `ghk_center_zero_card_le`: center-0 full-column-rank GHK cardinality bound saving `9 n` in the
  exponent.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.InformationTheory.Coding.IsRhoClustered`: a set `W` lies in a Hamming ball of radius
  `ρ n`.
* `PaperLib.InformationTheory.Coding.IsSpanClustered`: literal span-clustered property of `A`.
* `PaperLib.InformationTheory.Coding.IsSpanningSpanClustered`: spanning span-clustered property
  of `A` (matching GHK Theorem 6.1).
* `PaperLib.InformationTheory.Coding.IsCenterZeroSpanClustered`: center-0 spanning
  span-clustered property for a full-column-rank matrix `A`.
* `PaperLib.InformationTheory.Coding.ghkConst`: the explicit constant `K'_{ρ,q}`.

## Main results

* `PaperLib.InformationTheory.Coding.ghkConst_le_exp`
* `PaperLib.InformationTheory.Coding.ghk_center_zero_card_le`

## References

* V. Guruswami, J. Håstad, and S. Kopparty, *On the list-decodability of random linear codes*,
  IEEE Trans. Inform. Theory 57(2), 2011, pp. 718–725. doi:10.1109/TIT.2010.2095170.

## Tags

random linear codes, list decoding, GHK, span-clustered, coding theory
-/

public section

namespace PaperLib.InformationTheory.Coding

section GHKSpanClustered

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- A finite set `W ⊆ Fin n → F` is `ρ`-clustered if it is contained in some Hamming ball of
relative radius `ρ`. -/
def IsRhoClustered {n : ℕ} (ρ : ℝ) (W : Finset (Fin n → F)) : Prop :=
  ∃ z : Fin n → F, ∀ w ∈ W, (hammingDist w z : ℝ) ≤ ρ * (n : ℝ)

omit [Fintype F] in
@[simp]
theorem isRhoClustered_empty {n : ℕ} (ρ : ℝ) :
    IsRhoClustered (F := F) (n := n) ρ ∅ :=
  ⟨0, by simp⟩

/-- Literal `(ρ, L)`-span-clustered property: `colSpan A` contains a `ρ`-clustered set of size
`L`. -/
def IsSpanClustered {n b : ℕ} (ρ : ℝ) (L : ℕ) (A : Matrix (Fin n) (Fin b) F) : Prop :=
  ∃ W : Finset (Fin n → F), L ≤ W.card ∧ (∀ w ∈ W, w ∈ colSpan A) ∧ IsRhoClustered ρ W

/-- Spanning `(ρ, L)`-span-clustered property (matching GHK Thm. 6.1): `colSpan A` is spanned by a
`ρ`-clustered subset `W ⊆ colSpan A` of size at least `L`. -/
def IsSpanningSpanClustered {n b : ℕ} (ρ : ℝ) (L : ℕ) (A : Matrix (Fin n) (Fin b) F) : Prop :=
  ∃ W : Finset (Fin n → F),
    L ≤ W.card ∧ (∀ w ∈ W, w ∈ colSpan A) ∧
    Submodule.span F (W : Set (Fin n → F)) = colSpan A ∧ IsRhoClustered ρ W

/-- Center-0 spanning `(ρ, L)`-span-clustered property for a full-column-rank matrix `A`. -/
def IsCenterZeroSpanClustered {n b : ℕ} (ρ : ℝ) (L : ℕ) (A : Matrix (Fin n) (Fin b) F) : Prop :=
  HasFullColRank A ∧
    ∃ W : Finset (Fin n → F),
      L ≤ W.card ∧ (∀ w ∈ W, w ∈ colSpan A) ∧
      Submodule.span F (W : Set (Fin n → F)) = colSpan A ∧
      ∀ w ∈ W, (hammingNorm w : ℝ) ≤ ρ * (n : ℝ)

omit [Field F] [Fintype F] in
theorem isRhoClustered_iff {n : ℕ} {ρ : ℝ} {W : Finset (Fin n → F)} :
    IsRhoClustered ρ W ↔
      ∃ z : Fin n → F, ∀ w ∈ W, (hammingDist w z : ℝ) ≤ ρ * (n : ℝ) := Iff.rfl

omit [Fintype F] in
theorem isSpanClustered_iff {n b : ℕ} {ρ : ℝ} {L : ℕ} {A : Matrix (Fin n) (Fin b) F} :
    IsSpanClustered ρ L A ↔
      ∃ W : Finset (Fin n → F), L ≤ W.card ∧ (∀ w ∈ W, w ∈ colSpan A) ∧ IsRhoClustered ρ W :=
  Iff.rfl

omit [Fintype F] in
theorem isSpanningSpanClustered_iff {n b : ℕ} {ρ : ℝ} {L : ℕ} {A : Matrix (Fin n) (Fin b) F} :
    IsSpanningSpanClustered ρ L A ↔
      ∃ W : Finset (Fin n → F),
        L ≤ W.card ∧ (∀ w ∈ W, w ∈ colSpan A) ∧
        Submodule.span F (W : Set (Fin n → F)) = colSpan A ∧ IsRhoClustered ρ W :=
  Iff.rfl

omit [Fintype F] in
theorem isCenterZeroSpanClustered_iff {n b : ℕ} {ρ : ℝ} {L : ℕ} {A : Matrix (Fin n) (Fin b) F} :
    IsCenterZeroSpanClustered ρ L A ↔
      HasFullColRank A ∧
        ∃ W : Finset (Fin n → F),
          L ≤ W.card ∧ (∀ w ∈ W, w ∈ colSpan A) ∧
          Submodule.span F (W : Set (Fin n → F)) = colSpan A ∧
          ∀ w ∈ W, (hammingNorm w : ℝ) ≤ ρ * (n : ℝ) :=
  Iff.rfl

/-- Explicit GHK constant `K'_{ρ,q}`. -/
noncomputable def ghkConst (q : ℕ) (ρ : ℝ) : ℝ :=
  let c1 : ℕ := Nat.ceil (9 / (Real.qaryEntropyBase q ρ - Real.qaryEntropyBase q (ρ / 2)))
  let δp : ℝ := min ρ ((1 - 1 / (q : ℝ) - ρ) ^ 2) / (256 * Real.log (q : ℝ))
  let r0 : ℕ := Nat.ceil (9 / δp)
  (q : ℝ) ^ (c1 + 2 * r0 + 1)

theorem ghkConst_eq (q : ℕ) (ρ : ℝ) :
    ghkConst q ρ =
      (q : ℝ) ^
        (Nat.ceil (9 / (Real.qaryEntropyBase q ρ - Real.qaryEntropyBase q (ρ / 2))) +
          2 * Nat.ceil
            (9 / (min ρ ((1 - 1 / (q : ℝ) - ρ) ^ 2) / (256 * Real.log (q : ℝ)))) + 1) := by rfl

theorem ghkConst_pos {q : ℕ} (hq : 1 ≤ q) (ρ : ℝ) : 0 < ghkConst q ρ := by
  unfold ghkConst
  positivity

theorem one_le_ghkConst {q : ℕ} (hq : 1 ≤ q) (ρ : ℝ) : 1 ≤ ghkConst q ρ := by
  unfold ghkConst
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  exact one_le_pow₀ hq1

/-- Asymptotic upper bound (`eq:GHKCAsymptotics`):
`ghkConst q ρ ≤ exp (5000 * (log q)^2 / min {ρ, (1 - 1/q - ρ)^2})`. -/
theorem ghkConst_le_exp {q : ℕ} (hq : 2 ≤ q) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1 - 1 / (q : ℝ)) :
    ghkConst q ρ ≤
      Real.exp (5000 * (Real.log (q : ℝ)) ^ 2 / min ρ ((1 - 1 / (q : ℝ) - ρ) ^ 2)) := by
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hqR
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (q : ℝ) := by
    have h1 := Real.log_two_gt_d9
    have h2 : Real.log 2 ≤ Real.log (q : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hq)
    linarith
  let M := min ρ ((1 - 1 / (q : ℝ) - ρ) ^ 2)
  have hM_pos : 0 < M := lt_min hρ0 (sq_pos_of_pos (by linarith))
  have hM_le1 : M ≤ 1 := (min_le_left ρ _).trans (by
    have : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
    linarith)
  have hgap := qaryEntropy_half_gap hq hρ0 hρ1
  have hgap_pos : 0 < Real.qaryEntropyBase q ρ - Real.qaryEntropyBase q (ρ / 2) :=
    lt_of_lt_of_le (by positivity) hgap
  let c1 : ℕ := Nat.ceil (9 / (Real.qaryEntropyBase q ρ - Real.qaryEntropyBase q (ρ / 2)))
  let δp : ℝ := M / (256 * Real.log (q : ℝ))
  let r0 : ℕ := Nat.ceil (9 / δp)
  have hc1_le : (c1 : ℝ) ≤ 72 * Real.log (q : ℝ) / ρ + 1 := by
    have h1 : (c1 : ℝ) ≤ 9 / (Real.qaryEntropyBase q ρ - Real.qaryEntropyBase q (ρ / 2)) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : 9 / (Real.qaryEntropyBase q ρ - Real.qaryEntropyBase q (ρ / 2)) ≤
        9 / (ρ / (8 * Real.log (q : ℝ))) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hgap
    have h3 : 9 / (ρ / (8 * Real.log (q : ℝ))) = 72 * Real.log (q : ℝ) / ρ := by
      field_simp [hρ0.ne', hlogq.ne']; ring
    linarith
  have hr0_le : (r0 : ℝ) ≤ 2304 * Real.log (q : ℝ) / M + 1 := by
    have hδp_pos : 0 < δp := by dsimp only [δp]; positivity
    have h1 : (r0 : ℝ) ≤ 9 / δp + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : 9 / δp = 2304 * Real.log (q : ℝ) / M := by
      dsimp only [δp]; field_simp [hM_pos.ne', hlogq.ne']; ring
    linarith
  have hρ_M : 72 * Real.log (q : ℝ) / ρ ≤ 72 * Real.log (q : ℝ) / M :=
    div_le_div_of_nonneg_left (by positivity) hM_pos (min_le_left _ _)
  unfold ghkConst
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq_pos]
  refine Real.exp_le_exp.mpr ?_
  have hsum_le : ((c1 + 2 * r0 + 1 : ℕ) : ℝ) ≤ 4700 * (Real.log (q : ℝ) / M) + 4 := by
    have hlogM_nn : 0 ≤ Real.log (q : ℝ) / M := by positivity
    have h1 : 72 * Real.log (q : ℝ) / ρ = 72 * (Real.log (q : ℝ) / ρ) := by ring
    have h2 : 72 * Real.log (q : ℝ) / M = 72 * (Real.log (q : ℝ) / M) := by ring
    have h3 : 2304 * Real.log (q : ℝ) / M = 2304 * (Real.log (q : ℝ) / M) := by ring
    push_cast; linarith
  have h4_le : 4 * Real.log (q : ℝ) ≤ 8 * ((Real.log (q : ℝ)) ^ 2 / M) := by
    rw [← mul_div_assoc, le_div_iff₀ hM_pos]; nlinarith
  calc
    Real.log (q : ℝ) * ((c1 + 2 * r0 + 1 : ℕ) : ℝ)
        ≤ Real.log (q : ℝ) * (4700 * (Real.log (q : ℝ) / M) + 4) :=
      mul_le_mul_of_nonneg_left hsum_le hlogq.le
    _ = 4700 * ((Real.log (q : ℝ)) ^ 2 / M) + 4 * Real.log (q : ℝ) := by ring
    _ ≤ 4700 * ((Real.log (q : ℝ)) ^ 2 / M) + 8 * ((Real.log (q : ℝ)) ^ 2 / M) := by linarith
    _ ≤ 5000 * ((Real.log (q : ℝ)) ^ 2 / M) := by
      have : 0 ≤ (Real.log (q : ℝ)) ^ 2 / M := by positivity
      linarith
    _ = 5000 * (Real.log (q : ℝ)) ^ 2 / M := by ring

private lemma ghk_goodM_card_le {n b k m r0 : ℕ} (hn : 0 < n) (hkm : k + m = b)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1 - 1 / (Fintype.card F : ℝ))
    (hBα_card : ((Finset.univ.filter fun v : Fin n → F ↦
        (hammingNorm v : ℝ) ≤ (ρ / 2) * (n : ℝ)).card : ℝ) ≤
      (Fintype.card F : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase (Fintype.card F) (ρ / 2)))
    (hmu_ge : ∀ v : Fin n → F, (hammingNorm v : ℝ) ≤ ρ * (n : ℝ) →
      (Fintype.card F : ℝ) ^ (-((n : ℝ) * Real.qaryEntropyBase (Fintype.card F) ρ)) ≤
        ∏ i : Fin n, (muRho F hρ0 hρ1 (v i)).toReal)
    (hr0_ge : 9 ≤ (r0 : ℝ) * (min ρ ((1 - 1 / (Fintype.card F : ℝ) - ρ) ^ 2) /
      (256 * Real.log (Fintype.card F : ℝ))))
    {idx : Fin r0 → Fin m} {d_mat : Fin r0 → Fin k → F}
    {c_mat : Fin r0 → Fin m → F} {a_vec : Fin r0 → F}
    (hidx_inj : Function.Injective idx) (ha_nz : ∀ t : Fin r0, a_vec t ≠ 0) :
    ((Finset.univ.filter fun p : (Fin k → Fin n → F) × (Fin m → Fin n → F) ↦
        (∀ j : Fin k, (hammingNorm (p.1 j) : ℝ) ≤ (ρ / 2) * (n : ℝ)) ∧
        (∀ j : Fin m, (hammingNorm (p.2 j) : ℝ) ≤ ρ * (n : ℝ)) ∧
        (∀ t : Fin r0,
          let y := (∑ r : Fin k, d_mat t r • p.1 r) + (∑ j : Fin m, c_mat t j • p.2 j)
          (∀ j : Fin m, idx t ≤ j → c_mat t j = 0) ∧
          (ρ / 2) * (n : ℝ) ≤ (hammingNorm y : ℝ) ∧
          (hammingNorm (y + a_vec t • p.2 (idx t)) : ℝ) ≤ ρ * (n : ℝ))).card : ℝ) ≤
      (Fintype.card F : ℝ) ^ (((b : ℝ) * Real.qaryEntropyBase (Fintype.card F) ρ - 9) * (n : ℝ))
    := by
  classical
  let q := Fintype.card F
  have hq_ge2 : 2 ≤ q := Fintype.one_lt_card
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hqR
  let δp : ℝ := min ρ ((1 - 1 / (q : ℝ) - ρ) ^ 2) / (256 * Real.log (q : ℝ))
  have hδp_pos : 0 < δp := by
    have : 0 < min ρ ((1 - 1 / (q : ℝ) - ρ) ^ 2) := lt_min hρ0 (sq_pos_of_pos (by linarith))
    dsimp only [δp]; positivity
  let Bα := Finset.univ.filter fun v : Fin n → F ↦ (hammingNorm v : ℝ) ≤ (ρ / 2) * (n : ℝ)
  let GoodMv (M_u : Fin k → (Fin n → F)) :=
    Finset.univ.filter fun M_v : Fin m → (Fin n → F) ↦
    (∀ j : Fin m, (hammingNorm (M_v j) : ℝ) ≤ ρ * (n : ℝ)) ∧
    (∀ t : Fin r0,
      let y := (∑ r : Fin k, d_mat t r • M_u r) + (∑ j : Fin m, c_mat t j • M_v j)
      (∀ j : Fin m, idx t ≤ j → c_mat t j = 0) ∧
      (ρ / 2) * (n : ℝ) ≤ (hammingNorm y : ℝ) ∧
      (hammingNorm (y + a_vec t • M_v (idx t)) : ℝ) ≤ ρ * (n : ℝ))
  have hMv_le : ∀ M_u : Fin k → (Fin n → F),
      ((GoodMv M_u).card : ℝ) ≤
        (q : ℝ) ^ ((m : ℝ) * (n : ℝ) * Real.qaryEntropyBase q ρ - (r0 : ℝ) * δp * (n : ℝ)) := by
    intro M_u
    let H : Finset (Fin m) := Finset.univ.image idx
    have hH_card : H.card = r0 := by
      rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Fintype.card_fin]
    let Q : ∀ j : Fin m, (Fin j.val → (Fin n → F)) → (Fin n → F) → Prop :=
      fun j prev v ↦ ∀ t : Fin r0, idx t = j →
        (∀ l : Fin m, j ≤ l → c_mat t l = 0) ∧
        (let y := (∑ r : Fin k, d_mat t r • M_u r) +
          ∑ l : Fin j.val, c_mat t (l.castLE j.isLt.le) • prev l
         (ρ / 2) * (n : ℝ) ≤ (hammingNorm y : ℝ) ∧
         (hammingNorm (y + a_vec t • v) : ℝ) ≤ ρ * (n : ℝ))
    have hQ_bound : ∀ j ∈ H, ∀ prev : Fin j.val → (Fin n → F),
        ∑ v ∈ Finset.univ.filter (Q j prev), ∏ i : Fin n, (muRho F hρ0 hρ1 (v i)).toReal ≤
          (q : ℝ) ^ (-(δp * (n : ℝ))) := by
      intro j hj prev; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hj
      by_cases hcond : (∀ l : Fin m, idx t ≤ l → c_mat t l = 0) ∧
          (ρ / 2) * (n : ℝ) ≤ (hammingNorm ((∑ r : Fin k, d_mat t r • M_u r) +
            ∑ l : Fin (idx t).val, c_mat t (l.castLE (idx t).isLt.le) • prev l) : ℝ)
      · let y := (∑ r : Fin k, d_mat t r • M_u r) +
          ∑ l : Fin (idx t).val, c_mat t (l.castLE (idx t).isLt.le) • prev l
        have hsub_v : Finset.univ.filter (Q (idx t) prev) ⊆
            Finset.univ.filter fun v : Fin n →
              F ↦ (hammingNorm (y + a_vec t • v) : ℝ) ≤ ρ * (n : ℝ) := by
          intro v hv; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ((Finset.mem_filter.mp hv).2 t rfl).2.2⟩
        calc _ ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin n →
          F ↦ (hammingNorm (y + a_vec t • v) : ℝ) ≤ ρ * (n : ℝ)),
                  ∏ i : Fin n, (muRho F hρ0 hρ1 (v i)).toReal :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_v fun _ _ _ ↦
                Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
          _ ≤ (q : ℝ) ^ (-(δp * (n : ℝ))) := by
            refine (muRho_transition_prob_le (F :=
              F) hn hρ0 hρ1 hcond.2 (ha_nz t)).trans (le_of_eq ?_)
            congr 1; dsimp only [δp, q]; ring
      · have hempty : Finset.univ.filter (Q (idx t) prev) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro v _ hQv; exact hcond ⟨(hQv t rfl).1,
            (hQv t rfl).2.1⟩
        rw [hempty, Finset.sum_empty]; positivity
    have hchain :
        ∑ M ∈ Finset.univ.filter (fun M : Fin m → (Fin n → F) ↦
            ∀ j ∈ H, Q j (fun r ↦ M (r.castLE j.isLt.le)) (M j)),
            ∏ j : Fin m, ∏ i : Fin n, (muRho F hρ0 hρ1 (M j i)).toReal ≤
          (q : ℝ) ^ (-((H.card : ℝ) * δp * (n : ℝ))) := by
      have hc := sum_muRho_prod_le hρ0 hρ1 hδp_pos.le m H Q (fun j hj prev ↦ by
        have hind : (∑ v : Fin n → F,
            {v | Q j prev v}.indicator
              (fun v ↦ ∏ i : Fin n, (muRho F hρ0 hρ1 (v i)).toReal) v) =
          ∑ v ∈ Finset.univ.filter (Q j prev),
            ∏ i : Fin n, (muRho F hρ0 hρ1 (v i)).toReal := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases hv : Q j prev v
          · rw [Set.indicator_of_mem hv, ite_eq_left hv]
          · rw [Set.indicator_of_notMem hv, ite_eq_right hv]
        rw [hind]
        exact hQ_bound j hj prev)
      have hindM : (∑ M : Fin m → (Fin n → F),
          {M | ∀ j ∈ H, Q j (fun r ↦ M (r.castLE j.isLt.le)) (M j)}.indicator
            (fun M ↦ ∏ j : Fin m, ∏ i : Fin n, (muRho F hρ0 hρ1 (M j i)).toReal) M) =
        ∑ M ∈ Finset.univ.filter (fun M : Fin m → (Fin n → F) ↦
            ∀ j ∈ H, Q j (fun r ↦ M (r.castLE j.isLt.le)) (M j)),
            ∏ j : Fin m, ∏ i : Fin n, (muRho F hρ0 hρ1 (M j i)).toReal := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun M _ ↦ ?_
        by_cases hM : ∀ j ∈ H, Q j (fun r ↦ M (r.castLE j.isLt.le)) (M j)
        · rw [Set.indicator_of_mem hM, ite_eq_left hM]
        · rw [Set.indicator_of_notMem hM, ite_eq_right hM]
      rw [← hindM]
      exact hc
    rw [hH_card] at hchain
    have hsub_M : GoodMv M_u ⊆ Finset.univ.filter (fun M_v : Fin m → (Fin n → F) ↦
        ∀ j ∈ H, Q j (fun r ↦ M_v (r.castLE j.isLt.le)) (M_v j)) := by
      intro M_v hMv; obtain ⟨_, hMvt⟩ := (Finset.mem_filter.mp hMv).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj t ht ↦ ?_⟩
      subst ht; obtain ⟨hc0, hwt, hB⟩ := hMvt t
      have hsum_trunc : ∑ j : Fin m, c_mat t j • M_v j =
          ∑ l : Fin (idx t).val,
            c_mat t (l.castLE (idx t).isLt.le) • M_v (l.castLE (idx t).isLt.le) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m ↦ j < idx t)]
        have hpart2 : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ j < idx t),
          c_mat t j • M_v j = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            rw [hc0 j (not_lt.mp (Finset.mem_filter.mp hj).2), zero_smul]
        rw [hpart2, add_zero]
        refine (Finset.sum_bij (fun l _ ↦ l.castLE (idx t).isLt.le)
          (fun l _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩)
          (fun l₁ _ l₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _,
            Fin.ext rfl⟩)
          (fun _ _ ↦ rfl)).symm
      rw [hsum_trunc] at hwt hB; exact ⟨hc0, hwt, hB⟩
    have hlow_M :
        ((GoodMv M_u).card : ℝ) *
          (q : ℝ) ^ (-((m : ℝ) * (n : ℝ) * Real.qaryEntropyBase q ρ)) ≤
        ∑ M_v ∈ GoodMv M_u, ∏ j : Fin m, ∏ i : Fin n,
          (muRho F hρ0 hρ1 (M_v j i)).toReal := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun M_v hMv ↦ ?_
      calc (q : ℝ) ^ (-((m : ℝ) * (n : ℝ) * Real.qaryEntropyBase q ρ))
          = ∏ _j : Fin m, (q : ℝ) ^ (-((n : ℝ) * Real.qaryEntropyBase q ρ)) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
              ← Real.rpow_mul hq_pos.le]; congr 1; ring
        _ ≤ ∏ j : Fin m, ∏ i : Fin n, (muRho F hρ0 hρ1 (M_v j i)).toReal :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg hq_pos.le _) fun j _ ↦
            hmu_ge _ ((Finset.mem_filter.mp hMv).2.1 j)
    have hchain' :
        ∑ M_v ∈ GoodMv M_u, ∏ j : Fin m, ∏ i : Fin n, (muRho F hρ0 hρ1 (M_v j i)).toReal ≤
          (q : ℝ) ^ (-((r0 : ℝ) * δp * (n : ℝ))) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_M fun _ _ _ ↦
        Finset.prod_nonneg fun _ _ ↦
          Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).trans ?_
      refine le_trans (le_of_eq ?_) hchain
      exact Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl
    have htot := hlow_M.trans hchain'
    refine ((le_div_iff₀ (Real.rpow_pos_of_pos hq_pos _)).mpr htot).trans (le_of_eq ?_)
    rw [← Real.rpow_sub hq_pos]; congr 1; ring
  let U_set := Finset.univ.filter fun M_u : Fin k → (Fin n → F) ↦ ∀ j : Fin k, M_u j ∈ Bα
  have hU_card : U_set.card = Bα.card ^ k := by
    rw [← Fintype.card_coe]
    have he : {M_u : Fin k → (Fin n → F) // M_u ∈ U_set} ≃ (Fin k → {v : Fin n →
      F // v ∈ Bα}) :=
      { toFun := fun ⟨M_u, h⟩ j ↦ ⟨M_u j, (Finset.mem_filter.mp h).2 j⟩
        invFun := fun f ↦ ⟨fun j ↦ (f j).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun j ↦ (f j).2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr he, Fintype.card_pi]; simp [Fintype.card_subtype]
  have hcard_GoodM :
      ((Finset.univ.filter fun p : (Fin k → Fin n → F) × (Fin m → Fin n → F) ↦
        (∀ j : Fin k, (hammingNorm (p.1 j) : ℝ) ≤ (ρ / 2) * (n : ℝ)) ∧
        (∀ j : Fin m, (hammingNorm (p.2 j) : ℝ) ≤ ρ * (n : ℝ)) ∧
        (∀ t : Fin r0,
          let y := (∑ r : Fin k, d_mat t r • p.1 r) + (∑ j : Fin m, c_mat t j • p.2 j)
          (∀ j : Fin m, idx t ≤ j → c_mat t j = 0) ∧
          (ρ / 2) * (n : ℝ) ≤ (hammingNorm y : ℝ) ∧
          (hammingNorm (y + a_vec t • p.2 (idx t)) : ℝ) ≤ ρ * (n : ℝ))).card : ℝ) ≤
      (Bα.card : ℝ) ^ k *
        (q : ℝ) ^ ((m : ℝ) * (n : ℝ) * Real.qaryEntropyBase q ρ - (r0 : ℝ) * δp * (n : ℝ)) := by
    have hle_sig :
        (Finset.univ.filter fun p : (Fin k → Fin n → F) × (Fin m → Fin n → F) ↦
          (∀ j : Fin k, (hammingNorm (p.1 j) : ℝ) ≤ (ρ / 2) * (n : ℝ)) ∧
          (∀ j : Fin m, (hammingNorm (p.2 j) : ℝ) ≤ ρ * (n : ℝ)) ∧
          (∀ t : Fin r0,
            let y := (∑ r : Fin k, d_mat t r • p.1 r) + (∑ j : Fin m, c_mat t j • p.2 j)
            (∀ j : Fin m, idx t ≤ j → c_mat t j = 0) ∧
            (ρ / 2) * (n : ℝ) ≤ (hammingNorm y : ℝ) ∧
            (hammingNorm (y + a_vec t • p.2 (idx t)) : ℝ) ≤ ρ * (n : ℝ))).card ≤
        (U_set.sigma GoodMv).card := by
      refine Finset.card_le_card_of_injOn
        (fun p : (Fin k → Fin n → F) × (Fin m → Fin n → F) ↦
          (⟨p.1, p.2⟩ : Σ _ : Fin k → Fin n → F, Fin m → Fin n → F))
        (fun p hp ↦ ?_)
        (fun p₁ _ p₂ _ h ↦ Prod.ext (congrArg Sigma.fst h) (by simpa using congrArg Sigma.snd h))
      obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
      exact Finset.mem_coe.mpr (Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 j⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h3⟩⟩)
    have hle1 : ((Finset.univ.filter fun p : (Fin k → Fin n → F) × (Fin m → Fin n → F) ↦
        (∀ j : Fin k, (hammingNorm (p.1 j) : ℝ) ≤ (ρ / 2) * (n : ℝ)) ∧
        (∀ j : Fin m, (hammingNorm (p.2 j) : ℝ) ≤ ρ * (n : ℝ)) ∧
        (∀ t : Fin r0,
          let y := (∑ r : Fin k, d_mat t r • p.1 r) + (∑ j : Fin m, c_mat t j • p.2 j)
          (∀ j : Fin m, idx t ≤ j → c_mat t j = 0) ∧
          (ρ / 2) * (n : ℝ) ≤ (hammingNorm y : ℝ) ∧
          (hammingNorm (y + a_vec t • p.2 (idx t)) : ℝ) ≤ ρ * (n : ℝ))).card : ℝ) ≤
        ∑ M_u ∈ U_set, ((GoodMv M_u).card : ℝ) := by
      exact_mod_cast hle_sig.trans (le_of_eq (Finset.card_sigma _ _))
    calc _ ≤ ∑ _M_u ∈ U_set, (q : ℝ) ^ ((m : ℝ) * (n : ℝ) * Real.qaryEntropyBase q ρ -
      (r0 : ℝ) * δp * (n : ℝ)) :=
          hle1.trans (Finset.sum_le_sum fun M_u _ ↦ hMv_le M_u)
      _ = (Bα.card : ℝ) ^ k * _ := by
        rw [Finset.sum_const, hU_card, nsmul_eq_mul]; push_cast; rfl
  have hBα_le_ρ : (Bα.card : ℝ) ^ k ≤
    (q : ℝ) ^ ((k : ℝ) * (n : ℝ) * Real.qaryEntropyBase q ρ) := by
    have hmono : Real.qaryEntropyBase q (ρ / 2) ≤ Real.qaryEntropyBase q ρ :=
      (Real.qaryEntropyBase_strictMonoOn hq_ge2).monotoneOn
        ⟨by linarith, by linarith⟩ ⟨hρ0.le, hρ1.le⟩ (by linarith)
    have h2 := hBα_card.trans (Real.rpow_le_rpow_of_exponent_le hqR.le
      (mul_le_mul_of_nonneg_left hmono hn_pos.le))
    rw [← Real.rpow_natCast (Bα.card : ℝ)]
    exact (Real.rpow_le_rpow (Nat.cast_nonneg _) h2 (Nat.cast_nonneg k)).trans
      (le_of_eq (by rw [← Real.rpow_mul hq_pos.le]; congr 1; ring))
  refine (hcard_GoodM.trans (mul_le_mul_of_nonneg_right hBα_le_ρ (by positivity))).trans ?_
  rw [← Real.rpow_add hq_pos]; refine Real.rpow_le_rpow_of_exponent_le hqR.le ?_
  have hkmR : (k : ℝ) + (m : ℝ) = (b : ℝ) := by exact_mod_cast hkm
  have h9 : 9 * (n : ℝ) ≤ (r0 : ℝ) * δp * (n : ℝ) := by
    have := mul_le_mul_of_nonneg_right hr0_ge hn_pos.le
    linarith
  have hq_exp :
      (m : ℝ) * (n : ℝ) * Real.qaryEntropyBase q ρ - (r0 : ℝ) * δp * (n : ℝ) +
          (k : ℝ) * (n : ℝ) * Real.qaryEntropyBase q ρ =
        (b : ℝ) * (n : ℝ) * Real.qaryEntropyBase q ρ - (r0 : ℝ) * δp * (n : ℝ) := by
    rw [← hkmR]; ring
  linarith

private lemma ghk_small_k_slice_le {n b k L c1 r0 : ℕ} (hn : 0 < n) (hb : 1 ≤ b)
    (hk1 : k < c1) (hkb_lt : k < b) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1 - 1 / (Fintype.card F : ℝ))
    (hL : (Fintype.card F : ℝ) ^ (c1 + 2 * r0 + 1) * (b : ℝ) ≤ (L : ℝ))
    (hBα_card : ((Finset.univ.filter fun v : Fin n → F ↦
        (hammingNorm v : ℝ) ≤ (ρ / 2) * (n : ℝ)).card : ℝ) ≤
      (Fintype.card F : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase (Fintype.card F) (ρ / 2)))
    (hmu_ge : ∀ v : Fin n → F, (hammingNorm v : ℝ) ≤ ρ * (n : ℝ) →
      (Fintype.card F : ℝ) ^ (-((n : ℝ) * Real.qaryEntropyBase (Fintype.card F) ρ)) ≤
        ∏ i : Fin n, (muRho F hρ0 hρ1 (v i)).toReal)
    (hr0_ge : 9 ≤ (r0 : ℝ) * (min ρ ((1 - 1 / (Fintype.card F : ℝ) - ρ) ^ 2) /
      (256 * Real.log (Fintype.card F : ℝ))))
    (hS_span_top : ∀ A : Matrix (Fin n) (Fin b) F,
      IsCenterZeroSpanClustered ρ (L + 1) A →
      Submodule.span F {u : Fin b → F |
        A.mulVec u ∈ Finset.univ.filter fun v : Fin n → F ↦ (hammingNorm v : ℝ) ≤ ρ * (n : ℝ)} =
        ⊤) :
    let q := Fintype.card F
    let Bα := Finset.univ.filter fun v : Fin n → F ↦ (hammingNorm v : ℝ) ≤ (ρ / 2) * (n : ℝ)
    ({A : Matrix (Fin n) (Fin b) F | IsCenterZeroSpanClustered ρ (L + 1) A ∧
        Module.finrank F (Submodule.span F {u : Fin b → F | A.mulVec u ∈ Bα}) = k}.ncard : ℝ) ≤
      ((b : ℝ) ^ r0 + 1) * (q : ℝ) ^ (b * b + b * r0 + r0) *
        (q : ℝ) ^ (((b : ℝ) * Real.qaryEntropyBase q ρ - 9) * (n : ℝ)) := by
  classical
  intro q Bα
  let S_good := Finset.univ.filter fun A : Matrix (Fin n) (Fin b) F ↦
    IsCenterZeroSpanClustered ρ (L + 1) A
  have hncard_slice :
      {A : Matrix (Fin n) (Fin b) F | IsCenterZeroSpanClustered ρ (L + 1) A ∧
        Module.finrank F (Submodule.span F {u : Fin b → F | A.mulVec u ∈ Bα}) = k}.ncard =
      (S_good.filter fun A ↦
        Module.finrank F (Submodule.span F {u : Fin b → F | A.mulVec u ∈ Bα}) = k).card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext A; simp [S_good]
  rw [hncard_slice]
  let Bρ := Finset.univ.filter fun v : Fin n → F ↦ (hammingNorm v : ℝ) ≤ ρ * (n : ℝ)
  have hq_ge2 : 2 ≤ q := Fintype.one_lt_card
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hm_pos : 1 ≤ b - k := by omega
  let m := b - k
  let Spec := (Fin r0 → Fin m) × (Fin r0 → Fin k → F) × (Fin r0 → Fin m → F) ×
    (Fin r0 → F) × Matrix (Fin b) (Fin b) F
  let ValidSpec := Finset.univ.filter fun s : Spec ↦
    Function.Injective s.1 ∧ ∀ t : Fin r0, s.2.2.2.1 t ≠ 0
  let GoodM (s : Spec) :=
    Finset.univ.filter fun p : (Fin k → (Fin n → F)) × (Fin m → (Fin n → F)) ↦
    (∀ j : Fin k, p.1 j ∈ Bα) ∧ (∀ j : Fin m, p.2 j ∈ Bρ) ∧
    (∀ t : Fin r0,
      let y := (∑ r : Fin k, s.2.1 t r • p.1 r) + (∑ j : Fin m, s.2.2.1 t j • p.2 j)
      (∀ j : Fin m, s.1 t ≤ j → s.2.2.1 t j = 0) ∧
      (ρ / 2) * (n : ℝ) ≤ (hammingNorm y : ℝ) ∧
      y + s.2.2.2.1 t • p.2 (s.1 t) ∈ Bρ)
  let evalA (s : Spec) (p : (Fin k → (Fin n → F)) × (Fin m → (Fin n → F))) :
      Matrix (Fin n) (Fin b) F :=
    Matrix.of (fun i j ↦ if h : j.val < k then p.1 ⟨j.val, h⟩ i
      else p.2 ⟨j.val - k, by omega⟩ i) * s.2.2.2.2
  have hcov2 :
      (S_good.filter fun A ↦
        Module.finrank F (Submodule.span F {u : Fin b → F | A.mulVec u ∈ Bα}) = k) ⊆
      ValidSpec.biUnion fun s ↦ (GoodM s).image (evalA s) := by
    intro A hA
    have hA_sc := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2
    have hdim : Module.finrank F (Submodule.span F {u : Fin b → F | A.mulVec u ∈ Bα}) = k :=
      (Finset.mem_filter.mp hA).2
    obtain ⟨hfullA, W, hWL, hWsub, _, hWBρ⟩ := id hA_sc
    let U0 := Submodule.span F {u : Fin b → F | A.mulVec u ∈ Bα}
    obtain ⟨e, he_li, he1, _, he_span⟩ :=
      exists_basis_split_of_span_eq_top (hS_span_top A hA_sc)
    have : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
    let bE : Module.Basis (Fin b) F (Fin b → F) :=
      basisOfLinearIndependentOfCardEqFinrank he_li
      (by rw [Fintype.card_fin, Module.finrank_pi, Fintype.card_fin])
    let π : (Fin b → F) →ₗ[F] (Fin m → F) :=
      { toFun := fun x j ↦ bE.repr x ⟨k + j.val, by omega⟩
        map_add' := fun x y ↦ by ext j; simp
        map_smul' := fun c x ↦ by ext j; simp }
    have hU0_eq : U0 = Submodule.span F (Set.range fun r : Fin k ↦ e ⟨r.val, by omega⟩) := by
      dsimp only [U0]; rw [← he_span]; congr 1; ext x; simp only [Set.mem_range]
      constructor <;> rintro ⟨r, rfl⟩
      · exact ⟨r.cast hdim, by congr 1⟩
      · exact ⟨r.cast hdim.symm, by congr 1⟩
    have hker_π : LinearMap.ker π = U0 := by
      ext x; simp only [LinearMap.mem_ker, π, LinearMap.coe_mk, AddHom.coe_mk, funext_iff,
        Pi.zero_apply]
      have hrepr : x = ∑ j : Fin b, bE.repr x j • e j := by
        simpa [bE, coe_basisOfLinearIndependentOfCardEqFinrank] using (bE.sum_repr x).symm
      constructor
      · intro hx; rw [hrepr]
        refine U0.sum_mem fun j _ ↦ ?_
        by_cases hj : j.val < k
        · exact U0.smul_mem _ (hU0_eq ▸ Submodule.subset_span ⟨⟨j.val, hj⟩, rfl⟩)
        · have h0 : bE.repr x j = 0 := by
            have := hx ⟨j.val - k, by omega⟩
            have hidx : (⟨k + (j.val - k), by omega⟩ : Fin b) = j := Fin.ext (by dsimp; omega)
            simpa [hidx] using this
          rw [h0, zero_smul]; exact U0.zero_mem
      · intro hx j
        rw [hU0_eq, Submodule.mem_span_range_iff_exists_fun] at hx
        obtain ⟨c, rfl⟩ := hx
        simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hbr : bE.repr (e ⟨r.val, by omega⟩) ⟨k + j.val, by omega⟩ = 0 := by
          have heq : e ⟨r.val, by omega⟩ = bE ⟨r.val, by omega⟩ :=
            (congrFun (coe_basisOfLinearIndependentOfCardEqFinrank he_li _) _).symm
          have hne : (⟨r.val, by omega⟩ : Fin b) ≠ ⟨k + j.val, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          rw [heq, bE.repr_self, Finsupp.single_apply]
          simp only [hne, ↓reduceIte]
        rw [hbr, mul_zero]
    let S_fin := Finset.univ.filter fun x : Fin b → F ↦ A.mulVec x ∈ Bρ
    let S_bar := S_fin.image π
    have hSfin_ge : L + 1 ≤ S_fin.card := by
      have hinj : ∀ w ∈ W, ∃ x ∈ S_fin, A.mulVec x = w := fun w hw ↦ by
        obtain ⟨x, hAx⟩ := (mem_colSpan_iff_exists_mulVec A w).mp (hWsub w hw)
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAx.symm ▸ hWBρ w hw⟩⟩, hAx⟩
      choose xf hxf_mem hxf_eq using hinj
      refine hWL.trans (Finset.card_le_card_of_injOn (fun w ↦ if h : w ∈ W then xf w h else 0)
        (fun w hw ↦ by
          have hw' : w ∈ W := Finset.mem_coe.mp hw
          simp only [Finset.mem_coe, hw', ↓reduceDIte]
          exact hxf_mem w hw')
        fun w₁ hw₁ w₂ hw₂ h ↦ ?_)
      have hw₁' : w₁ ∈ W := Finset.mem_coe.mp hw₁
      have hw₂' : w₂ ∈ W := Finset.mem_coe.mp hw₂
      simp only [hw₁', hw₂', ↓reduceDIte] at h
      rw [← hxf_eq w₁ hw₁', ← hxf_eq w₂ hw₂']; exact congrArg A.mulVec h
    have hSfin_le_fib : S_fin.card ≤ q ^ k * S_bar.card := by
      have hcardU0 : Fintype.card U0 = q ^ k := by
        rw [Module.card_eq_pow_finrank (K := F) (V := U0), hdim]
      have hfib : ∀ y ∈ S_bar, (S_fin.filter fun x ↦ π x = y).card ≤ q ^ k := fun y _ ↦ by
        by_cases hne : (S_fin.filter fun x ↦ π x = y).Nonempty
        · obtain ⟨x₀, hx₀⟩ := hne
          rw [← hcardU0, ← Fintype.card_coe]
          refine Fintype.card_le_of_injective
            (fun ⟨x, hx⟩ ↦ ⟨x - x₀, hker_π ▸ by simp [map_sub, (Finset.mem_filter.mp hx).2,
              (Finset.mem_filter.mp hx₀).2]⟩)
            (fun _ _ h ↦ Subtype.ext (sub_left_inj.mp (congrArg Subtype.val h)))
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
      calc S_fin.card = ∑ y ∈ S_bar, (S_fin.filter fun x ↦ π x = y).card :=
            Finset.card_eq_sum_card_fiberwise (fun x hx ↦ Finset.mem_image_of_mem π hx)
        _ ≤ ∑ _y ∈ S_bar, q ^ k := Finset.sum_le_sum hfib
        _ = q ^ k * S_bar.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    have hSbar_span : Submodule.span F (S_bar : Set (Fin m → F)) = ⊤ := by
      have h1 : Submodule.span F (S_bar : Set (Fin m → F)) =
          (Submodule.span F (S_fin : Set (Fin b → F))).map π := by
            rw [Submodule.map_span]; congr 1; simp [S_bar]
      rw [h1, show Submodule.span F (S_fin : Set (Fin b →
        F)) = ⊤ from by simpa [S_fin, Bρ] using hS_span_top A hA_sc,
        Submodule.map_top, LinearMap.range_eq_top]
      intro y
      refine ⟨∑ j : Fin m, y j • e ⟨k + j.val, by omega⟩, ?_⟩
      ext j
      simp only [π, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · have heq : e ⟨k + j.val, by omega⟩ = bE ⟨k + j.val, by omega⟩ :=
          (congrFun (coe_basisOfLinearIndependentOfCardEqFinrank he_li _) _).symm
        rw [heq, bE.repr_self, Finsupp.single_eq_same, mul_one]
      · intro r _ hrj
        have heq : e ⟨k + r.val, by omega⟩ = bE ⟨k + r.val, by omega⟩ :=
          (congrFun (coe_basisOfLinearIndependentOfCardEqFinrank he_li _) _).symm
        have hne : (⟨k + r.val, by omega⟩ : Fin b) ≠ ⟨k + j.val, by omega⟩ := by
          intro h; apply hrj; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
        rw [heq, bE.repr_self, Finsupp.single_apply]
        simp only [hne, ↓reduceIte, mul_zero]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    obtain ⟨v_bar, heavy, hv_bar_li, hv_bar_S, hheavy, hSbar_card⟩ :=
      exists_greedy_basis_heavy hm_pos hSbar_span
    have hr0_le_heavy : r0 ≤ heavy.card := by
      by_contra hlt; push Not at hlt
      have hS_bound : (S_fin.card : ℝ) ≤ (q : ℝ) ^ (c1 + 2 * r0 + 1) * (b : ℝ) := by
        have h1 : (S_fin.card : ℝ) ≤ (q : ℝ) ^ k * (S_bar.card : ℝ) := by
          exact_mod_cast hSfin_le_fib
        have h2 : (q : ℝ) ^ k ≤ (q : ℝ) ^ c1 := pow_le_pow_right₀ hqR.le (by omega)
        have h3 : (q : ℝ) ^ (2 * heavy.card + 1) ≤ (q : ℝ) ^ (2 * r0 + 1) :=
          pow_le_pow_right₀ hqR.le (by omega)
        have hm_le_b : (m : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : m ≤ b)
        calc (S_fin.card : ℝ) ≤ (q : ℝ) ^ k * (S_bar.card : ℝ) := h1
          _ ≤ (q : ℝ) ^ c1 * ((q : ℝ) ^ (2 * r0 + 1) * (b : ℝ)) :=
            mul_le_mul h2
              (hSbar_card.trans (mul_le_mul h3 hm_le_b (Nat.cast_nonneg m) (by positivity)))
              (Nat.cast_nonneg _) (by positivity)
          _ = (q : ℝ) ^ (c1 + 2 * r0 + 1) * (b : ℝ) := by rw [← mul_assoc, ← pow_add]; ring_nf
      have h2 : (L : ℝ) + 1 ≤ (S_fin.card : ℝ) := by exact_mod_cast hSfin_ge
      linarith
    choose v hv_mem hv_pi using (fun j : Fin m ↦ Finset.mem_image.mp (hv_bar_S j))
    let f : Fin b → (Fin b → F) := fun j ↦
      if h : j.val < k then e ⟨j.val, by omega⟩ else v ⟨j.val - k, by omega⟩
    have hf_li : LinearIndependent F f := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hπ_sum : ∑ j : Fin m, g ⟨k + j.val, by omega⟩ • v_bar j = 0 := by
        have h0 := congrArg π hg; rw [map_zero, map_sum] at h0
        have hsplit : ∑ j : Fin b, π (g j • f j) =
          ∑ j : Fin m, g ⟨k + j.val, by omega⟩ • v_bar j := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin b ↦ j.val < k)]
          have hpart1 : ∑ j ∈ Finset.univ.filter (fun j : Fin b ↦ j.val < k), π (g j • f j) =
            0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              have hjlt : j.val < k := (Finset.mem_filter.mp hj).2
              have hfj : f j ∈ U0 := by
                dsimp only [f]; simp only [hjlt, ↓reduceDIte]
                exact hU0_eq ▸ Submodule.subset_span ⟨⟨j.val, hjlt⟩, rfl⟩
              rw [map_smul, LinearMap.mem_ker.mp (hker_π.symm ▸ hfj), smul_zero]
          rw [hpart1, zero_add]
          refine Finset.sum_bij
            (fun j hj ↦ (⟨j.val - k, by have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin m))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun j₁ hj₁ j₂ hj₂ heq ↦ by
              have h1 : ¬ j₁.val < k := (Finset.mem_filter.mp hj₁).2
              have h2 : ¬ j₂.val < k := (Finset.mem_filter.mp hj₂).2
              have h3 : j₁.val - k = j₂.val - k := congrArg Fin.val heq
              exact Fin.ext (by omega))
            (fun r _ ↦ ⟨⟨k + r.val, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
              Fin.ext (by dsimp; omega)⟩)
            (fun j hj ↦ by
              have hnot : ¬ j.val < k := (Finset.mem_filter.mp hj).2
              have hidx : (⟨k + (j.val - k), by omega⟩ : Fin b) = j :=
                Fin.ext (by dsimp; omega)
              rw [hidx, map_smul]; dsimp only [f]; simp only [hnot, ↓reduceDIte, hv_pi])
        rwa [hsplit] at h0
      have hg_tail := Fintype.linearIndependent_iff.mp hv_bar_li _ hπ_sum
      have hg_head : ∀ r : Fin k, g ⟨r.val, by omega⟩ = 0 := by
        have hsum_k : ∑ r : Fin k, g ⟨r.val, by omega⟩ • e ⟨r.val, by omega⟩ = 0 := by
          rw [← hg, ← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun j : Fin b ↦ j.val < k)]
          have hpart2 : ∑ j ∈ Finset.univ.filter (fun j : Fin b ↦ ¬ j.val < k), g j • f j = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              have hnot : ¬ j.val < k := (Finset.mem_filter.mp hj).2
              have hidx : (⟨k + (j.val - k), by omega⟩ : Fin b) = j :=
                Fin.ext (by dsimp; omega)
              rw [← hidx, hg_tail ⟨j.val - k, by omega⟩, zero_smul]
          rw [hpart2, add_zero]
          refine Finset.sum_bij (fun (r : Fin k) _ ↦ (⟨r.val, by omega⟩ : Fin b))
            (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩)
            (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _,
              Fin.ext rfl⟩)
            (fun r _ ↦ by dsimp only [f]; simp only [r.isLt, ↓reduceDIte])
        exact Fintype.linearIndependent_iff.mp
          (he_li.comp (fun r : Fin k ↦ (⟨r.val, by omega⟩ : Fin b))
            (by rintro r₁ r₂ h; dsimp only at h; exact Fin.ext (Fin.mk.inj h))) _ hsum_k
      intro j; by_cases hj : j.val < k
      · exact hg_head ⟨j.val, hj⟩
      · have hidx : (⟨k + (j.val - k), by omega⟩ : Fin b) = j := Fin.ext (by dsimp; omega)
        rw [← hidx]; exact hg_tail ⟨j.val - k, by omega⟩
    obtain ⟨H_sub, hH_sub, hH_card⟩ := Finset.exists_subset_card_eq hr0_le_heavy
    let idxEquiv : Fin r0 ≃ H_sub := (Fintype.equivOfCardEq (by simp [hH_card])).symm
    let idx : Fin r0 → Fin m := fun t ↦ (idxEquiv t).1
    have hidx_inj : Function.Injective idx := fun t₁ t₂ h ↦ idxEquiv.injective (Subtype.ext h)
    have hstep_lift : ∀ t : Fin r0, ∃ (d_t : Fin k → F) (c_t : Fin m → F) (a_t : F),
        (∀ j : Fin m, idx t ≤ j → c_t j = 0) ∧ a_t ≠ 0 ∧
        (let y := (∑ r : Fin k, d_t r • (A.mulVec (e ⟨r.val, by omega⟩))) +
          (∑ j : Fin m, c_t j • (A.mulVec (v j)))
         (ρ / 2) * (n : ℝ) ≤ (hammingNorm y : ℝ) ∧
           y + a_t • (A.mulVec (v (idx t))) ∈ Bρ) := by
      intro t
      obtain ⟨c_t, a_t, hc_zero, ⟨j₀, hj₀, hcj₀⟩, ha_t, hmem_bar⟩ :=
        hheavy (idx t) (hH_sub (idxEquiv t).2)
      obtain ⟨w, hw_mem, hw_pi⟩ := Finset.mem_image.mp hmem_bar
      let z_v := (∑ j : Fin m, c_t j • v j) + a_t • v (idx t)
      have hdiff_ker : w - z_v ∈ U0 := by
        rw [← hker_π, LinearMap.mem_ker, map_sub, hw_pi]
        simp only [z_v, map_add, map_sum, map_smul, hv_pi]
        abel
      have hdiff_span : w - z_v ∈
          Submodule.span F (Set.range fun r : Fin k ↦ e ⟨r.val, by omega⟩) :=
        hU0_eq ▸ hdiff_ker
      obtain ⟨d_t, hd_t⟩ :=
        (Submodule.mem_span_range_iff_exists_fun (R := F)).mp hdiff_span
      have hw_eq : w = (∑ r : Fin k, d_t r • e ⟨r.val, by omega⟩) +
          (∑ j : Fin m, c_t j • v j) + a_t • v (idx t) := by
        have := hd_t; rw [eq_sub_iff_add_eq] at this; simpa [z_v, add_assoc] using this.symm
      let y_vec := (∑ r : Fin k, d_t r • e ⟨r.val, by omega⟩) + ∑ j : Fin m, c_t j • v j
      have hy_not_U0 : y_vec ∉ U0 := by
        intro hy_in; rw [← hker_π, LinearMap.mem_ker] at hy_in
        have hπy : π y_vec = ∑ j : Fin m, c_t j • v_bar j := by
          simp only [y_vec, map_add, map_sum, map_smul, hv_pi]
          have h0 : ∑ r : Fin k, d_t r • π (e ⟨r.val, by omega⟩) = 0 :=
            Finset.sum_eq_zero fun r _ ↦ by
              have hr : e ⟨r.val, by omega⟩ ∈ U0 := hU0_eq ▸ Submodule.subset_span ⟨r, rfl⟩
              rw [LinearMap.mem_ker.mp (hker_π.symm ▸ hr), smul_zero]
          rw [h0, zero_add]
        rw [hπy] at hy_in
        exact hcj₀ (Fintype.linearIndependent_iff.mp hv_bar_li c_t hy_in j₀)
      have hy_wt : (ρ / 2) * (n : ℝ) ≤ (hammingNorm (A.mulVec y_vec) : ℝ) := by
        by_contra hlt; push Not at hlt
        exact hy_not_U0 (Submodule.subset_span (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hlt.le⟩))
      have hAy : A.mulVec y_vec = (∑ r : Fin k, d_t r • A.mulVec (e ⟨r.val, by omega⟩)) +
          (∑ j : Fin m, c_t j • A.mulVec (v j)) := by
        simp [y_vec, Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_smul]
      have hAw : A.mulVec w = A.mulVec y_vec + a_t • A.mulVec (v (idx t)) := by
        rw [hw_eq]; simp [y_vec, Matrix.mulVec_add, Matrix.mulVec_smul]
      exact ⟨d_t, c_t, a_t, hc_zero, ha_t, hAy ▸ hy_wt,
        by rw [← hAy, ← hAw]; exact (Finset.mem_filter.mp hw_mem).2⟩
    choose d_mat c_mat a_vec hc_zero ha_nz hstep_prop using hstep_lift
    let F_mat : Matrix (Fin b) (Fin b) F := fun r j ↦ f j r
    have hF_full : HasFullColRank F_mat :=
      (hasFullColRank_iff_linearIndependent F_mat).mpr hf_li
    have hF_top : LinearMap.range F_mat.mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        rw [← Matrix.rank, rank_eq_finrank_colSpan,
          (hasFullColRank_iff_finrank F_mat).mp hF_full,
          Module.finrank_pi, Fintype.card_fin])
    have hexP : ∀ j : Fin b, ∃ v : Fin b → F, F_mat.mulVecLin v = Pi.single j 1 := fun j ↦ by
      rw [← LinearMap.mem_range, hF_top]; trivial
    choose P_cols hP_cols using hexP
    let P : Matrix (Fin b) (Fin b) F := fun r j ↦ P_cols j r
    have hFP : F_mat * P = 1 := by
      ext r j; rw [Matrix.mul_apply, Matrix.one_apply]
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, P,
        Pi.single_apply] using congrFun (hP_cols j) r
    let s : Spec := (idx, d_mat, c_mat, a_vec, P)
    refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx_inj,
      ha_nz⟩,
      Finset.mem_image.mpr ⟨(fun r ↦ A.mulVec (e ⟨r.val, by omega⟩), fun j ↦ A.mulVec (v j)),
        ?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r ↦ he1 ⟨r.val,
      by omega⟩ (by dsimp; omega),
        fun j ↦ (Finset.mem_filter.mp (hv_mem j)).2, fun t ↦ ⟨hc_zero t, (hstep_prop t).1,
          (hstep_prop t).2⟩⟩
    · dsimp only [evalA, s]
      have hAF : Matrix.of (fun i j ↦ if h : j.val < k then A.mulVec (e ⟨j.val, by omega⟩) i
          else A.mulVec (v ⟨j.val - k, by omega⟩) i) = A * F_mat := by
        ext i j; rw [Matrix.of_apply, Matrix.mul_apply]
        by_cases hj : j.val < k <;> simp [hj, Matrix.mulVec, dotProduct, F_mat, f]
      rw [hAF, Matrix.mul_assoc, hFP, Matrix.mul_one]
  have hGoodM_le : ∀ s ∈ ValidSpec,
      ((GoodM s).card : ℝ) ≤
        (q : ℝ) ^ (((b : ℝ) * Real.qaryEntropyBase q ρ - 9) * (n : ℝ)) := by
    intro s hs
    obtain ⟨hidx_inj, ha_nz⟩ := (Finset.mem_filter.mp hs).2
    have hsub : GoodM s ⊆
        Finset.univ.filter fun p : (Fin k → Fin n → F) × (Fin m → Fin n → F) ↦
          (∀ j : Fin k, (hammingNorm (p.1 j) : ℝ) ≤ (ρ / 2) * (n : ℝ)) ∧
          (∀ j : Fin m, (hammingNorm (p.2 j) : ℝ) ≤ ρ * (n : ℝ)) ∧
          (∀ t : Fin r0,
            let y := (∑ r : Fin k, s.2.1 t r • p.1 r) + (∑ j : Fin m, s.2.2.1 t j • p.2 j)
            (∀ j : Fin m, s.1 t ≤ j → s.2.2.1 t j = 0) ∧
            (ρ / 2) * (n : ℝ) ≤ (hammingNorm y : ℝ) ∧
            (hammingNorm (y + s.2.2.2.1 t • p.2 (s.1 t)) : ℝ) ≤ ρ * (n : ℝ)) := by
      intro p hp
      obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun j ↦ (Finset.mem_filter.mp (h1 j)).2,
        fun j ↦ (Finset.mem_filter.mp (h2 j)).2,
        fun t ↦ ⟨(h3 t).1, (h3 t).2.1, (Finset.mem_filter.mp (h3 t).2.2).2⟩⟩
    exact (by exact_mod_cast Finset.card_le_card hsub : ((GoodM s).card : ℝ) ≤ _).trans
      (ghk_goodM_card_le (F := F) hn (by omega : k + m = b) hρ0 hρ1 hBα_card hmu_ge
        hr0_ge hidx_inj ha_nz)
  have hVS_card : (ValidSpec.card : ℝ) ≤ (b : ℝ) ^ r0 * (q : ℝ) ^ (b * b + b * r0 + r0) := by
    have h1 : (ValidSpec.card : ℝ) ≤ (Fintype.card Spec : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    have h2 : Fintype.card Spec =
      m ^ r0 * q ^ (k * r0) * q ^ (m * r0) * q ^ r0 * q ^ (b * b) := by
      have hcard_bb : Fintype.card (Matrix (Fin b) (Fin b) F) = q ^ (b * b) := by
        change Fintype.card (Fin b → Fin b → F) = _
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← pow_mul]
      simp only [Spec, Fintype.card_prod, Fintype.card_pi, hcard_bb,
        Fintype.card_fin, Finset.prod_const, Finset.card_univ, ← pow_mul]
      dsimp only [q]; ring_nf
    rw [h2] at h1
    have h3 : (ValidSpec.card : ℝ) ≤ (m : ℝ) ^ r0 * (q : ℝ) ^ (b * b + b * r0 + r0) := by
      refine h1.trans (le_of_eq ?_); push_cast
      have hpow : (q : ℝ) ^ (k * r0) * (q : ℝ) ^ (m * r0) * (q : ℝ) ^ r0 * (q : ℝ) ^ (b * b) =
          (q : ℝ) ^ (b * b + b * r0 + r0) := by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1
        have hkm : k + m = b := by omega
        calc k * r0 + m * r0 + r0 + b * b = (k + m) * r0 + r0 + b * b := by ring
          _ = b * b + b * r0 + r0 := by rw [hkm]; ring
      calc (m : ℝ) ^ r0 * (q : ℝ) ^ (k * r0) * (q : ℝ) ^ (m * r0) * (q : ℝ) ^ r0 *
            (q : ℝ) ^ (b * b)
          = (m : ℝ) ^ r0 *
              ((q : ℝ) ^ (k * r0) * (q : ℝ) ^ (m * r0) * (q : ℝ) ^ r0 * (q : ℝ) ^ (b * b)) := by
            ring
        _ = (m : ℝ) ^ r0 * (q : ℝ) ^ (b * b + b * r0 + r0) := by rw [hpow]
    exact h3.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg m) (by exact_mod_cast (by omega : m ≤
        b)) r0) (by positivity))
  have htot_card :
      ((S_good.filter fun A ↦
        Module.finrank F (Submodule.span F {u : Fin b → F | A.mulVec u ∈ Bα}) = k).card : ℝ) ≤
        ∑ s ∈ ValidSpec, ((GoodM s).card : ℝ) := by
    have h1 := (Finset.card_le_card hcov2).trans Finset.card_biUnion_le
    have h2 := Finset.sum_le_sum fun s (_ : s ∈ ValidSpec) ↦ Finset.card_image_le (f :=
      evalA s) (s := GoodM s)
    exact_mod_cast h1.trans h2
  calc _ ≤ ∑ _s ∈ ValidSpec, (q : ℝ) ^ (((b : ℝ) * Real.qaryEntropyBase q ρ - 9) * (n : ℝ)) :=
        htot_card.trans (Finset.sum_le_sum hGoodM_le)
    _ = (ValidSpec.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((b : ℝ) ^ r0 * (q : ℝ) ^ (b * b + b * r0 + r0)) * _ :=
      mul_le_mul_of_nonneg_right hVS_card (by positivity)
    _ ≤ (((b : ℝ) ^ r0 + 1) * (q : ℝ) ^ (b * b + b * r0 + r0)) * _ := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : (0 : ℝ) ≤ (q : ℝ) ^ (b * b + b * r0 + r0) := by positivity
      nlinarith

/-- Center-0 GHK bound for full-column-rank matrices. -/
theorem ghk_center_zero_card_le {n b L : ℕ} (hn : 0 < n) (hb : 1 ≤ b) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1 - 1 / (Fintype.card F : ℝ))
    (hL : ghkConst (Fintype.card F) ρ * (b : ℝ) ≤ (L : ℝ)) :
    let q := Fintype.card F
    let δp := min ρ ((1 - 1 / (q : ℝ) - ρ) ^ 2) / (256 * Real.log (q : ℝ))
    let r0 := Nat.ceil (9 / δp)
    ({A : Matrix (Fin n) (Fin b) F | IsCenterZeroSpanClustered ρ (L + 1) A}.ncard : ℝ) ≤
      ((b + 1 : ℕ) : ℝ) * ((b : ℝ) ^ r0 + 1) * (q : ℝ) ^ (b * b + b * r0 + r0) *
        (q : ℝ) ^ (((b : ℝ) * Real.qaryEntropyBase q ρ - 9) * (n : ℝ)) := by
  classical
  intro q δp r0
  have hncard_cz :
      {A : Matrix (Fin n) (Fin b) F | IsCenterZeroSpanClustered ρ (L + 1) A}.ncard =
        (Finset.univ.filter fun A : Matrix (Fin n) (Fin b) F ↦
          IsCenterZeroSpanClustered ρ (L + 1) A).card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext A; simp
  rw [hncard_cz]
  have hq_ge2 : 2 ≤ q := Fintype.one_lt_card
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hqR
  have hδp_pos : 0 < δp := by
    have : 0 < min ρ ((1 - 1 / (q : ℝ) - ρ) ^ 2) := lt_min hρ0 (sq_pos_of_pos (by linarith))
    dsimp only [δp]; positivity
  let c1 : ℕ := Nat.ceil (9 / (Real.qaryEntropyBase q ρ - Real.qaryEntropyBase q (ρ / 2)))
  have hgap := qaryEntropy_half_gap hq_ge2 hρ0 hρ1
  have hgap_pos : 0 < Real.qaryEntropyBase q ρ - Real.qaryEntropyBase q (ρ / 2) :=
    lt_of_lt_of_le (by positivity) hgap
  have hc1_ge : 9 ≤ (c1 : ℝ) * (Real.qaryEntropyBase q ρ - Real.qaryEntropyBase q (ρ / 2)) :=
    (div_le_iff₀ hgap_pos).mp (Nat.le_ceil _)
  have hr0_ge : 9 ≤ (r0 : ℝ) * δp := (div_le_iff₀ hδp_pos).mp (Nat.le_ceil _)
  let Bρ := Finset.univ.filter fun v : Fin n → F ↦ (hammingNorm v : ℝ) ≤ ρ * (n : ℝ)
  let Bα := Finset.univ.filter fun v : Fin n → F ↦ (hammingNorm v : ℝ) ≤ (ρ / 2) * (n : ℝ)
  have hBρ_card : (Bρ.card : ℝ) ≤ (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q ρ) := by
    have hsub : Bρ = TauCeti.hammingBall (0 : Fin n → F) ⌊ρ * (n : ℝ)⌋₊ := by
      ext v; simp only [Bρ, Finset.mem_filter, Finset.mem_univ, true_and, TauCeti.mem_hammingBall,
        hammingDist_zero_left]
      exact ⟨fun h ↦ Nat.le_floor h,
        fun h ↦ (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))⟩
    rw [hsub, TauCeti.card_hammingBall]
    simpa using TauCeti.hammingBallVolume_floor_le_rpow_qaryEntropyBase hq_ge2 hn ⟨hρ0.le, hρ1.le⟩
  have hBα_card : (Bα.card : ℝ) ≤ (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q (ρ / 2)) := by
    have hsub : Bα = TauCeti.hammingBall (0 : Fin n → F) ⌊(ρ / 2) * (n : ℝ)⌋₊ := by
      ext v; simp only [Bα, Finset.mem_filter, Finset.mem_univ, true_and, TauCeti.mem_hammingBall,
        hammingDist_zero_left]
      exact ⟨fun h ↦ Nat.le_floor h,
        fun h ↦ (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))⟩
    rw [hsub, TauCeti.card_hammingBall]
    have hρ1' : ρ < 1 - 1 / (q : ℝ) := hρ1
    have hρ_half0 : (0 : ℝ) ≤ ρ / 2 := by linarith
    have hρ_half1 : ρ / 2 ≤ 1 - 1 / (q : ℝ) := by linarith
    simpa using TauCeti.hammingBallVolume_floor_le_rpow_qaryEntropyBase hq_ge2 hn
      ⟨hρ_half0, hρ_half1⟩
  have hmu_ge : ∀ v ∈ Bρ,
      (q : ℝ) ^ (-((n : ℝ) * Real.qaryEntropyBase q ρ)) ≤
        ∏ i : Fin n, (muRho F hρ0 hρ1 (v i)).toReal := by
    intro v hv
    have hwt : (hammingNorm v : ℝ) ≤ ρ * (n : ℝ) := (Finset.mem_filter.mp hv).2
    have hqm1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    have h1ρ : (0 : ℝ) < 1 - ρ := by
      have : (0 : ℝ) < 1 / (q : ℝ) := by positivity
      linarith
    have hprod_eq :
        ∏ i : Fin n, (muRho F hρ0 hρ1 (v i)).toReal =
          (1 - ρ) ^ (n - hammingNorm v) * (ρ / ((q : ℝ) - 1)) ^ hammingNorm v := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ v i ≠ 0)]
      have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ v i ≠ 0),
          (muRho F hρ0 hρ1 (v i)).toReal = (ρ / ((q : ℝ) - 1)) ^ hammingNorm v := by
        have hc : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ v i ≠ 0),
            (muRho F hρ0 hρ1 (v i)).toReal = ρ / ((q : ℝ) - 1) := fun i hi ↦ by
          have hne := (Finset.mem_filter.mp hi).2
          rw [muRho_apply_toReal]; simp only [hne, ↓reduceIte]; rfl
        rw [Finset.prod_congr rfl hc, Finset.prod_const]; rfl
      have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ v i ≠ 0),
          (muRho F hρ0 hρ1 (v i)).toReal = (1 - ρ) ^ (n - hammingNorm v) := by
        have hc : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ v i ≠ 0),
            (muRho F hρ0 hρ1 (v i)).toReal = 1 - ρ := fun i hi ↦ by
          have heq := not_not.mp (Finset.mem_filter.mp hi).2
          rw [muRho_apply_toReal]; simp only [heq, ↓reduceIte]
        have hcard : (Finset.univ.filter (fun i : Fin n ↦ ¬ v i ≠ 0)).card = n - hammingNorm v := by
          have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
            (p := fun i : Fin n ↦ v i ≠ 0)
          simp only [Finset.card_univ, Fintype.card_fin] at h
          change hammingNorm v + (Finset.univ.filter (fun i : Fin n ↦ ¬ v i ≠ 0)).card = n at h
          omega
        rw [Finset.prod_congr rfl hc, Finset.prod_const, hcard]
      rw [h1, h2, mul_comm]
    rw [hprod_eq]
    have hratio_lt1 : ρ / (((q : ℝ) - 1) * (1 - ρ)) ≤ 1 := by
      rw [div_le_one (mul_pos hqm1 h1ρ)]
      have hqρ : (q : ℝ) * ρ ≤ (q : ℝ) - 1 := by
        have := mul_le_mul_of_nonneg_left hρ1.le hq_pos.le
        have : (q : ℝ) * (1 - 1 / (q : ℝ)) = (q : ℝ) - 1 := by field_simp [hq_pos.ne']
        linarith
      nlinarith
    have hrewrite :
        (1 - ρ) ^ (n - hammingNorm v) * (ρ / ((q : ℝ) - 1)) ^ hammingNorm v =
          (1 - ρ) ^ n * (ρ / (((q : ℝ) - 1) * (1 - ρ))) ^ hammingNorm v := by
      have hw_le : hammingNorm v ≤ n := by
        simpa [Fintype.card_fin] using hammingNorm_le_card_fintype (x := v)
      rw [div_pow, div_pow, mul_pow]
      field_simp [h1ρ.ne', hqm1.ne']
      rw [← pow_add, Nat.sub_add_cancel hw_le]
    rw [hrewrite]
    have hpow_ge :
        (ρ / (((q : ℝ) - 1) * (1 - ρ))) ^ (ρ * (n : ℝ)) ≤
          (ρ / (((q : ℝ) - 1) * (1 - ρ))) ^ (hammingNorm v : ℝ) := by
      have hbase_pos : 0 < ρ / (((q : ℝ) - 1) * (1 - ρ)) := by positivity
      have h1 := Real.rpow_le_rpow_of_exponent_le (one_le_inv₀ hbase_pos |>.mpr hratio_lt1) hwt
      rw [Real.inv_rpow hbase_pos.le, Real.inv_rpow hbase_pos.le] at h1
      exact (inv_le_inv₀ (Real.rpow_pos_of_pos hbase_pos _)
        (Real.rpow_pos_of_pos hbase_pos _)).mp h1
    rw [← Real.rpow_natCast (1 - ρ), ← Real.rpow_natCast (ρ / (((q : ℝ) - 1) * (1 - ρ)))]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hpow_ge (Real.rpow_nonneg h1ρ.le _))
    rw [Real.rpow_def_of_pos hq_pos, Real.rpow_def_of_pos h1ρ,
      Real.rpow_def_of_pos (by positivity : 0 < ρ / (((q : ℝ) - 1) * (1 - ρ))), ← Real.exp_add]
    congr 1
    rw [Real.log_div hρ0.ne' (mul_pos hqm1 h1ρ).ne', Real.log_mul hqm1.ne' h1ρ.ne',
      Real.qaryEntropyBase_eq_logb]
    simp only [Real.logb]; field_simp [hlogq.ne']; ring
  have hS_span_top : ∀ A : Matrix (Fin n) (Fin b) F,
      IsCenterZeroSpanClustered ρ (L + 1) A →
      Submodule.span F {u : Fin b → F | A.mulVec u ∈ Bρ} = ⊤ := by
    intro A ⟨hfullA, W, _, hWsub, hWspan, hWBρ⟩
    apply eq_top_iff.mpr; intro u _
    have hAu : A.mulVec u ∈ colSpan A := (mem_colSpan_iff_exists_mulVec A _).mpr ⟨u, rfl⟩
    rw [← hWspan, Submodule.mem_span_finset] at hAu
    obtain ⟨c, -, hc⟩ := hAu
    have hex : ∀ w ∈ W, ∃ v : Fin b → F, A.mulVec v = w := fun w hw ↦
      (mem_colSpan_iff_exists_mulVec A w).mp (hWsub w hw)
    choose vf hvf using hex
    have hsum_eq : A.mulVec (∑ w ∈ W.attach, c w.1 • vf w.1 w.2) = A.mulVec u := by
      rw [Matrix.mulVec_sum]
      calc ∑ w ∈ W.attach, A.mulVec (c w.1 • vf w.1 w.2)
          = ∑ w ∈ W.attach, c w.1 • w.1 :=
            Finset.sum_congr rfl fun w _ ↦ by rw [Matrix.mulVec_smul, hvf w.1 w.2]
        _ = ∑ w ∈ W, c w • w := Finset.sum_attach W (fun w ↦ c w • w)
        _ = A.mulVec u := hc
    rw [((hasFullColRank_iff_mulVec_injective A).mp hfullA hsum_eq).symm]
    refine Submodule.sum_mem _ fun w _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hvf w.1 w.2).symm ▸ hWBρ w.1 w.2⟩
  let S_good := Finset.univ.filter fun A : Matrix (Fin n) (Fin b) F ↦
    IsCenterZeroSpanClustered ρ (L + 1) A
  have hslice : ∀ k ∈ Finset.range (b + 1),
      ((S_good.filter fun A ↦
          Module.finrank F (Submodule.span F {u : Fin b → F | A.mulVec u ∈ Bα}) = k).card : ℝ) ≤
        ((b : ℝ) ^ r0 + 1) * (q : ℝ) ^ (b * b + b * r0 + r0) *
          (q : ℝ) ^ (((b : ℝ) * Real.qaryEntropyBase q ρ - 9) * (n : ℝ)) := by
    intro k hk_mem
    have hkb : k ≤ b := Nat.le_of_lt_succ (Finset.mem_range.mp hk_mem)
    by_cases hk1 : c1 ≤ k
    · let T_M := Finset.univ.filter fun M : Matrix (Fin n) (Fin b) F ↦
        (∀ j : Fin b, j.val < k → (fun i ↦ M i j) ∈ Bα) ∧
        (∀ j : Fin b, k ≤ j.val → (fun i ↦ M i j) ∈ Bρ)
      have hcov :
          (S_good.filter fun A ↦
            Module.finrank F (Submodule.span F {u : Fin b → F | A.mulVec u ∈ Bα}) = k) ⊆
          (T_M ×ˢ (Finset.univ : Finset (Matrix (Fin b) (Fin b) F))).image (fun p ↦ p.1 * p.2) := by
        intro A hA
        have hA_sc := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2
        have hdim : Module.finrank F (Submodule.span F {u : Fin b → F | A.mulVec u ∈ Bα}) = k :=
          (Finset.mem_filter.mp hA).2
        obtain ⟨e, he_li, he1, he2, _⟩ := exists_basis_split_of_span_eq_top (hS_span_top A hA_sc)
        let E : Matrix (Fin b) (Fin b) F := fun r j ↦ e j r
        have hE_full : HasFullColRank E := (hasFullColRank_iff_linearIndependent E).mpr he_li
        have hE_top : LinearMap.range E.mulVecLin = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by
            rw [← Matrix.rank, rank_eq_finrank_colSpan, (hasFullColRank_iff_finrank E).mp hE_full,
              Module.finrank_pi, Fintype.card_fin])
        have hexP : ∀ j : Fin b, ∃ v : Fin b → F, E.mulVecLin v = Pi.single j 1 := fun j ↦ by
          rw [← LinearMap.mem_range, hE_top]; trivial
        choose P_cols hP_cols using hexP
        let P : Matrix (Fin b) (Fin b) F := fun r j ↦ P_cols j r
        have hEP : E * P = 1 := by
          ext r j; rw [Matrix.mul_apply, Matrix.one_apply]
          simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, P,
            Pi.single_apply] using congrFun (hP_cols j) r
        refine Finset.mem_image.mpr ⟨(A * E, P), Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
          · have hcol : (fun i ↦ (A * E) i j) = A.mulVec (e j) := by
              ext i; rw [Matrix.mul_apply]; simp [Matrix.mulVec, dotProduct, E]
            rw [hcol]; exact he1 j (hdim ▸ hj)
          · have hcol : (fun i ↦ (A * E) i j) = A.mulVec (e j) := by
              ext i; rw [Matrix.mul_apply]; simp [Matrix.mulVec, dotProduct, E]
            rw [hcol]; exact he2 j (hdim ▸ hj)
        · rw [Matrix.mul_assoc, hEP, Matrix.mul_one]
      have hTM_card : (T_M.card : ℝ) ≤ (Bα.card : ℝ) ^ k * (Bρ.card : ℝ) ^ (b - k) := by
        let eM : {M : Matrix (Fin n) (Fin b) F // M ∈ T_M} ≃
            (Fin k → {v : Fin n → F // v ∈ Bα}) × (Fin (b - k) → {v : Fin n → F // v ∈ Bρ}) :=
          { toFun := fun ⟨M, hM⟩ ↦
              (fun j ↦ ⟨fun i ↦ M i ⟨j.val, by omega⟩, (Finset.mem_filter.mp hM).2.1 _ j.isLt⟩,
               fun j ↦ ⟨fun i ↦ M i ⟨k + j.val, by omega⟩,
                 (Finset.mem_filter.mp hM).2.2 _ (Nat.le_add_right k j.val)⟩)
            invFun := fun ⟨f1, f2⟩ ↦
              ⟨fun i j ↦ if h : j.val < k then (f1 ⟨j.val, h⟩).1 i
                else (f2 ⟨j.val - k, by omega⟩).1 i,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  fun j hj ↦ by
                    have h : (fun i ↦ if h : j.val < k then (f1 ⟨j.val, h⟩).1 i
                        else (f2 ⟨j.val - k, by omega⟩).1 i) = (f1 ⟨j.val, hj⟩).1 :=
                      funext fun i ↦ by simp only [hj, ↓reduceDIte]
                    rw [h]; exact (f1 ⟨j.val, hj⟩).2,
                  fun j hj ↦ by
                    have hnot : ¬ j.val < k := by omega
                    have h : (fun i ↦ if h : j.val < k then (f1 ⟨j.val, h⟩).1 i
                        else (f2 ⟨j.val - k, by omega⟩).1 i) = (f2 ⟨j.val - k, by omega⟩).1 :=
                      funext fun i ↦ by simp only [hnot, ↓reduceDIte]
                    rw [h]; exact (f2 ⟨j.val - k, by omega⟩).2⟩⟩
            left_inv := fun ⟨M, _⟩ ↦ by
              apply Subtype.ext; ext i j; by_cases hj : j.val < k
              · simp [hj]
              · simp [hj, show k + (j.val - k) = j.val by omega]
            right_inv := fun ⟨f1, f2⟩ ↦ by
              refine Prod.ext ?_ ?_
              · ext j i; dsimp only; simp only [j.isLt, ↓reduceDIte]
              · ext j i; dsimp only
                have hnot : ¬ k + j.val < k := by omega
                simp only [hnot, ↓reduceDIte]
                have hidx : (⟨k + j.val - k, by omega⟩ : Fin (b - k)) = j :=
                  Fin.ext (by dsimp; omega)
                rw [hidx] }
        have hcard_eq : T_M.card = Bα.card ^ k * Bρ.card ^ (b - k) := by
          rw [← Fintype.card_coe, Fintype.card_congr eM, Fintype.card_prod, Fintype.card_pi,
            Fintype.card_pi]
          simp [Fintype.card_subtype]
        rw [hcard_eq]; push_cast; rfl
      have hcard_le := (Finset.card_le_card hcov).trans Finset.card_image_le
      have hcard_mat : Fintype.card (Matrix (Fin b) (Fin b) F) = q ^ (b * b) := by
        change Fintype.card (Fin b → Fin b → F) = q ^ (b * b)
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← pow_mul]
      rw [Finset.card_product, Finset.card_univ, hcard_mat] at hcard_le
      have hcast : ((S_good.filter fun A ↦
          Module.finrank F (Submodule.span F {u : Fin b → F | A.mulVec u ∈ Bα}) = k).card : ℝ) ≤
          (T_M.card : ℝ) * (q : ℝ) ^ (b * b) := by
        have := (Nat.cast_le (α := ℝ)).mpr hcard_le
        simpa [Nat.cast_mul, Nat.cast_pow] using this
      have hB_prod : (Bα.card : ℝ) ^ k * (Bρ.card : ℝ) ^ (b - k) ≤
          (q : ℝ) ^ (((b : ℝ) * Real.qaryEntropyBase q ρ - 9) * (n : ℝ)) := by
        have h1 : (Bα.card : ℝ) ^ k ≤
          (q : ℝ) ^ ((k : ℝ) * ((n : ℝ) * Real.qaryEntropyBase q (ρ / 2))) := by
          rw [← Real.rpow_natCast (Bα.card : ℝ)]
          exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hBα_card (Nat.cast_nonneg k)).trans
            (le_of_eq (by rw [← Real.rpow_mul hq_pos.le]; congr 1; ring))
        have h2 : (Bρ.card : ℝ) ^ (b - k) ≤
            (q : ℝ) ^ (((b - k : ℕ) : ℝ) * ((n : ℝ) * Real.qaryEntropyBase q ρ)) := by
          rw [← Real.rpow_natCast (Bρ.card : ℝ)]
          exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hBρ_card (Nat.cast_nonneg _)).trans
            (le_of_eq (by rw [← Real.rpow_mul hq_pos.le]; congr 1; ring))
        refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans ?_
        rw [← Real.rpow_add hq_pos]
        refine Real.rpow_le_rpow_of_exponent_le hqR.le ?_
        rw [Nat.cast_sub hkb]
        have hk_ge : (c1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have h9 : 9 ≤ (k : ℝ) * (Real.qaryEntropyBase q ρ - Real.qaryEntropyBase q (ρ / 2)) :=
          hc1_ge.trans (mul_le_mul_of_nonneg_right hk_ge hgap_pos.le)
        nlinarith
      have hfac1 : (1 : ℝ) ≤ ((b : ℝ) ^ r0 + 1) * (q : ℝ) ^ (b * r0 + r0) := by
        have h1 : (1 : ℝ) ≤ (b : ℝ) ^ r0 + 1 := by
          linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) b) r0]
        have h2 : (1 : ℝ) ≤ (q : ℝ) ^ (b * r0 + r0) := one_le_pow₀ hqR.le
        nlinarith
      have hpow_eq : (q : ℝ) ^ (b * b + b * r0 + r0) =
        (q : ℝ) ^ (b * b) * (q : ℝ) ^ (b * r0 + r0) := by
        rw [← pow_add]; congr 1; ring
      rw [hpow_eq]
      calc
        _ ≤ (T_M.card : ℝ) * (q : ℝ) ^ (b * b) := hcast
        _ ≤ (q : ℝ) ^ (((b : ℝ) * Real.qaryEntropyBase q ρ - 9) * (n : ℝ)) * (q : ℝ) ^ (b * b) :=
          mul_le_mul_of_nonneg_right (hTM_card.trans hB_prod) (by positivity)
        _ ≤ ((b : ℝ) ^ r0 + 1) * ((q : ℝ) ^ (b * b) * (q : ℝ) ^ (b * r0 + r0)) *
              (q : ℝ) ^ (((b : ℝ) * Real.qaryEntropyBase q ρ - 9) * (n : ℝ)) := by
          have : 0 ≤ (q : ℝ) ^ (b * b) * (q : ℝ) ^ (((b : ℝ) * Real.qaryEntropyBase q ρ -
            9) * (n : ℝ)) := by
            positivity
          nlinarith
    · push Not at hk1
      by_cases hkb_eq : k = b
      · have hempty : (S_good.filter fun A ↦
            Module.finrank F (Submodule.span F {u : Fin b → F | A.mulVec u ∈ Bα}) = k) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro A hA _
          obtain ⟨hfullA, W, hWL, hWsub, _, _⟩ := (Finset.mem_filter.mp hA).2
          have hW_le : W.card ≤ q ^ b := by
            have hcardC : Fintype.card (colSpan A) = q ^ b := by
              rw [Module.card_eq_pow_finrank (K := F) (V := colSpan A),
                (hasFullColRank_iff_finrank A).mp hfullA]
            rw [← hcardC, ← Fintype.card_coe]
            exact Fintype.card_le_of_injective (fun w : W ↦ (⟨w.1, hWsub w.1 w.2⟩ : colSpan A))
              (by rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ h; dsimp only at h
                  exact Subtype.ext (Subtype.mk.inj h))
          have hL_gt : (q : ℝ) ^ b < (L + 1 : ℝ) := by
            have h1 : (q : ℝ) ^ b < ghkConst q ρ := by
              unfold ghkConst; exact pow_lt_pow_right₀ hqR (by omega)
            have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
            have hghk_pos : (0 : ℝ) < ghkConst q ρ := by unfold ghkConst; positivity
            nlinarith
          have : (W.card : ℝ) ≤ (q : ℝ) ^ b := by exact_mod_cast hW_le
          have : (L + 1 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hWL
          linarith
        rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
      · have hL_pow : (q : ℝ) ^ (c1 + 2 * r0 + 1) * (b : ℝ) ≤ (L : ℝ) := hL
        have hncard_slice :
            (S_good.filter fun A ↦
              Module.finrank F (Submodule.span F {u : Fin b → F | A.mulVec u ∈ Bα}) = k).card =
            {A : Matrix (Fin n) (Fin b) F | IsCenterZeroSpanClustered ρ (L + 1) A ∧
              Module.finrank F (Submodule.span F {u : Fin b → F | A.mulVec u ∈ Bα}) = k}.ncard := by
          rw [← Set.ncard_coe_finset]
          congr 1; ext A; simp [S_good]
        rw [hncard_slice]
        exact ghk_small_k_slice_le (F := F) hn hb hk1 (by omega : k < b) hρ0 hρ1 hL_pow
          hBα_card (fun v hv ↦ hmu_ge v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩))
          hr0_ge hS_span_top
  have hpart : (S_good.card : ℝ) = ∑ k ∈ Finset.range (b + 1),
      ((S_good.filter fun A ↦
        Module.finrank F (Submodule.span F {u : Fin b → F | A.mulVec u ∈ Bα}) = k).card : ℝ) := by
    have hmaps : ∀ A ∈ S_good,
        Module.finrank F (Submodule.span F {u : Fin b →
          F | A.mulVec u ∈ Bα}) ∈ Finset.range (b + 1) := fun A _ ↦ by
      rw [Finset.mem_range]
      have hle := Submodule.finrank_le (Submodule.span F {u : Fin b → F | A.mulVec u ∈ Bα})
      simp only [Module.finrank_pi, Fintype.card_fin] at hle; omega
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise hmaps)
  rw [hpart]
  calc _ ≤ ∑ _k ∈ Finset.range (b + 1), (((b : ℝ) ^ r0 + 1) * (q : ℝ) ^ (b * b + b * r0 + r0) *
            (q : ℝ) ^ (((b : ℝ) * Real.qaryEntropyBase q ρ - 9) * (n : ℝ))) :=
              Finset.sum_le_sum hslice
    _ = ((b + 1 : ℕ) : ℝ) * ((b : ℝ) ^ r0 + 1) * (q : ℝ) ^ (b * b + b * r0 + r0) *
          (q : ℝ) ^ (((b : ℝ) * Real.qaryEntropyBase q ρ - 9) * (n : ℝ)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

end GHKSpanClustered

end PaperLib.InformationTheory.Coding
