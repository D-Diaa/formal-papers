module

public import PaperLib.InformationTheory.Coding.GHKSpanClustered

import PaperLib.InformationTheory.Coding.EntropyTail
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
# Guruswami–Håstad–Kopparty (GHK) General Bounds and Entropy Corollary

This module lifts the center-0 full-column-rank bound from
`PaperLib.InformationTheory.Coding.GHKSpanClustered` to arbitrary-center and arbitrary-rank
spanning `(ρ, L + 1)`-span-clustered matrices over a finite field `F` of size `q` and radius
`0 < ρ < 1 - 1/q`, and derives the accompanying GHK entropy bound:

* `ghk_spanning_spanClustered_card_le_large`: for `L ≥ 2 * K'_{ρ,q} * b` and sufficiently large
  `n`, `|{A ∈ F^{n × b} | IsSpanningSpanClustered ρ (L + 1) A}| ≤ q ^ ((b * h_q(ρ) - 6) * n)`.
* `ghk_spanning_spanClustered_card_le_general`: for all `b ≥ 1`, `L`, and sufficiently large `n`,
  `|{A ∈ F^{n × b} | IsSpanningSpanClustered ρ (L + 1) A}| ≤ q ^ ((b * h_q(ρ) + 1) * n)`.
* `ghk_entropy_le_of_spanning_spanClustered`: for sufficiently large `n`, every spanning
  `(ρ, L + 1)`-span-clustered `n`-feasible distribution `τ` over `Fin b → F` satisfies
  `H_q(τ) ≤ b * (h_q(ρ) + 5 * (2 * K'_{ρ,q}) / L) - 3`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.InformationTheory.Coding.ghk_spanning_spanClustered_card_le_large`
* `PaperLib.InformationTheory.Coding.ghk_spanning_spanClustered_card_le_general`
* `PaperLib.InformationTheory.Coding.ghk_entropy_le_of_spanning_spanClustered`

## References

* V. Guruswami, J. Håstad, and S. Kopparty, *On the list-decodability of random linear codes*,
  IEEE Trans. Inform. Theory 57(2), 2011, pp. 718–725. doi:10.1109/TIT.2010.2095170.

## Tags

random linear codes, list decoding, GHK, span-clustered, entropy, coding theory
-/

public section

namespace PaperLib.InformationTheory.Coding

section GHKEntropyBound

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma ncard_setOf_eq_card_filter {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] :
    {x : α | P x}.ncard = (Finset.univ.filter P).card := by
  rw [← Set.ncard_coe_finset]
  congr 1; ext; simp

private lemma ghk_fullColRank_bound {n b r L : ℕ} (hn : 0 < n) (hb : 1 ≤ b)
    (hr1 : 1 ≤ r) (hrb : r ≤ b) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1 - 1 / (Fintype.card F : ℝ))
    (hL : 2 * ghkConst (Fintype.card F) ρ * (b : ℝ) ≤ (L : ℝ)) :
    let q := Fintype.card F
    let δp := min ρ ((1 - 1 / (q : ℝ) - ρ) ^ 2) / (256 * Real.log (q : ℝ))
    let r0 := Nat.ceil (9 / δp)
    let C_cz (d : ℕ) : ℝ :=
      ((d + 1 : ℕ) : ℝ) * ((d : ℝ) ^ r0 + 1) * (q : ℝ) ^ (d * d + d * r0 + r0)
    ({A : Matrix (Fin n) (Fin r) F |
        HasFullColRank A ∧ IsSpanningSpanClustered ρ (L + 1) A}.ncard : ℝ) ≤
      (C_cz (r - 1) * (q : ℝ) ^ (r * r) + C_cz r * (q : ℝ) ^ ((r + 1) * r) +
        C_cz (r + 1) * (q : ℝ) ^ ((r + 1) * (r + 1))) *
        (q : ℝ) ^ (((r : ℝ) * Real.qaryEntropyBase q ρ - 7) * (n : ℝ)) := by
  classical
  intro q δp r0 C_cz
  rw [ncard_setOf_eq_card_filter]
  have hq_ge2 : 2 ≤ q := Fintype.one_lt_card
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let S_r := Finset.univ.filter fun A : Matrix (Fin n) (Fin r) F ↦
    HasFullColRank A ∧ IsSpanningSpanClustered ρ (L + 1) A
  let HasAffDim (d : ℕ) (A : Matrix (Fin n) (Fin r) F) : Prop :=
    ∃ (W : Finset (Fin n → F)) (z : Fin n → F),
      L + 1 ≤ W.card ∧ (∀ w ∈ W, w ∈ colSpan A) ∧
      Submodule.span F (W : Set (Fin n → F)) = colSpan A ∧
      (∀ w ∈ W, (hammingDist w z : ℝ) ≤ ρ * (n : ℝ)) ∧
      Module.finrank F (Submodule.span F ((W.image fun w ↦ w - z : Finset (Fin n →
        F)) : Set (Fin n → F))) = d
  have hL_r : ∀ d, d ≤ r + 1 → ghkConst q ρ * (d : ℝ) ≤ (L : ℝ) := fun d hd ↦ by
    have hd_le : (d : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast (by omega : d ≤ 2 * b)
    have : 0 ≤ ghkConst q ρ := (ghkConst_pos (by omega) ρ).le
    nlinarith
  have hdim_d : ∀ (d : ℕ) (hd1 : 1 ≤ d) (hd_hi : d ≤ r + 1),
      ((S_r.filter (HasAffDim d)).card : ℝ) ≤
        C_cz d * (q : ℝ) ^ ((d + 1) * r) *
          (q : ℝ) ^ (((r : ℝ) * Real.qaryEntropyBase q ρ - 7) * (n : ℝ)) := by
    intro d hd1 hd_hi
    let CZ_d := Finset.univ.filter fun B : Matrix (Fin n) (Fin d) F ↦
      IsCenterZeroSpanClustered ρ (L + 1) B
    let Coeff := Matrix (Fin (d + 1)) (Fin r) F
    let buildA (B : Matrix (Fin n) (Fin d) F) (z : Fin n →
      F) (P : Coeff) : Matrix (Fin n) (Fin r) F :=
      Matrix.of (fun i l ↦ if h : l.val < d then B i ⟨l.val, h⟩ else z i) * P
    have hcov_d :
        (S_r.filter (HasAffDim d)) ⊆
        (CZ_d ×ˢ (Finset.univ : Finset (Fin n → F)) ×ˢ (Finset.univ : Finset Coeff)).image
          (fun p ↦ buildA p.1 p.2.1 p.2.2) := by
      intro A hA
      obtain ⟨W, z, hWL, hWsub, hWspan, hWdist, hVdim⟩ := (Finset.mem_filter.mp hA).2
      let V' := Submodule.span F ((W.image fun w ↦ w - z : Finset (Fin n → F)) : Set (Fin n → F))
      let bV := Module.finBasis F V'
      let B : Matrix (Fin n) (Fin d) F := fun i j ↦ (bV (j.cast hVdim.symm) : Fin n → F) i
      have hB_colSpan : colSpan B = V' := by
        apply le_antisymm
        · rw [colSpan_eq_span_range, Submodule.span_le]
          rintro _ ⟨j, rfl⟩; exact (bV (j.cast hVdim.symm)).2
        · intro v hv
          have hv' : (⟨v, hv⟩ : V') ∈ Submodule.span F (Set.range bV) := by
            rw [bV.span_eq]; trivial
          have hmap : (Submodule.span F (Set.range bV)).map V'.subtype ≤ colSpan B := by
            rw [Submodule.map_span, Submodule.span_le]
            rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
            rw [colSpan_eq_span_range]
            exact Submodule.subset_span ⟨j.cast hVdim, rfl⟩
          exact hmap ⟨⟨v, hv⟩, hv', rfl⟩
      have hB_cz : IsCenterZeroSpanClustered ρ (L + 1) B := by
        rw [isCenterZeroSpanClustered_iff]
        refine ⟨(hasFullColRank_iff_finrank B).mpr (by rw [hB_colSpan, hVdim]),
          W.image (fun w ↦ w - z), ?_, ?_, hB_colSpan.symm, ?_⟩
        · rw [Finset.card_image_of_injective _ (fun w₁ w₂ h ↦ sub_left_inj.mp h)]; exact hWL
        · intro u hu; rw [hB_colSpan]; exact Submodule.subset_span hu
        · intro u hu; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
          rw [show w - z = -z + w by abel, ← hammingDist_eq_hammingNorm, hammingDist_comm]
          exact hWdist w hw
      have hA_le_sup : colSpan A ≤ V' ⊔ F ∙ z := by
        rw [← hWspan, Submodule.span_le]; intro w hw; rw [show w = (w - z) + z by abel]
        exact Submodule.add_mem _
          (Submodule.mem_sup_left (Submodule.subset_span (Finset.mem_image_of_mem _ hw)))
          (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton z)))
      have hex_col : ∀ j : Fin r, ∃ p : Fin (d + 1) → F,
          (∑ l : Fin (d + 1), p l • (fun i ↦ if h : l.val < d then B i ⟨l.val, h⟩ else z i)) =
            (fun i ↦ A i j) := fun j ↦ by
        have hj : (fun i ↦ A i j) ∈ V' ⊔ F ∙ z :=
          hA_le_sup (colSpan_eq_span_range A ▸ Submodule.subset_span ⟨j, rfl⟩)
        rw [Submodule.mem_sup] at hj; obtain ⟨u, hu, v, hv, hsum⟩ := hj
        obtain ⟨cz, rfl⟩ := Submodule.mem_span_singleton.mp hv
        rw [← hB_colSpan, colSpan_eq_span_range, Submodule.mem_span_range_iff_exists_fun] at hu
        obtain ⟨c, hc⟩ := hu
        refine ⟨Fin.snoc c cz, ?_⟩
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte,
          Fin.val_last, lt_irrefl, Fin.eta]
        rw [hc, hsum]
      choose P_cols hP_cols using hex_col
      let P : Coeff := fun l j ↦ P_cols j l
      refine Finset.mem_image.mpr ⟨(B, z, P),
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB_cz⟩,
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, ?_⟩
      ext i j; have hi := congrFun (hP_cols j) i
      change (Matrix.of (fun (i : Fin n) (l : Fin (d + 1)) ↦
        if h : l.val < d then B i ⟨l.val, h⟩ else z i) * P) i j = A i j
      rw [Matrix.mul_apply]
      simp only [Matrix.of_apply, P]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
      refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans hi
      split_ifs <;> ring
    have hcard_le := (Finset.card_le_card hcov_d).trans Finset.card_image_le
    have hcard_coeff : Fintype.card Coeff = q ^ ((d + 1) * r) := by
      change Fintype.card (Fin (d + 1) → Fin r → F) = _
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul,
        mul_comm r]
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ,
      Fintype.card_pi, hcard_coeff] at hcard_le
    have hcz_bound :
        (CZ_d.card : ℝ) ≤
          ((d + 1 : ℕ) : ℝ) * ((d : ℝ) ^ r0 + 1) * (q : ℝ) ^ (d * d + d * r0 + r0) *
            (q : ℝ) ^ (((d : ℝ) * Real.qaryEntropyBase q ρ - 9) * (n : ℝ)) := by
      dsimp only [CZ_d]
      rw [← ncard_setOf_eq_card_filter]
      exact ghk_center_zero_card_le (F := F) hn hd1 hρ0 hρ1 (hL_r d hd_hi)
    have hcast : ((S_r.filter (HasAffDim d)).card : ℝ) ≤
        (CZ_d.card : ℝ) * (q : ℝ) ^ n * (q : ℝ) ^ ((d + 1) * r) := by
      have := (Nat.cast_le (α := ℝ)).mpr hcard_le
      simpa [Nat.cast_mul, Nat.cast_pow, pow_mul, q, mul_assoc, mul_comm,
        mul_left_comm] using this
    have hpow_exp :
        (q : ℝ) ^ n * (q : ℝ) ^ (((d : ℝ) * Real.qaryEntropyBase q ρ - 9) * (n : ℝ)) ≤
          (q : ℝ) ^ (((r : ℝ) * Real.qaryEntropyBase q ρ - 7) * (n : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hq_pos]
      refine Real.rpow_le_rpow_of_exponent_le hqR.le ?_
      have h1q : (0 : ℝ) < 1 / (q : ℝ) := by positivity
      have hh_pos : 0 ≤ Real.qaryEntropyBase q ρ :=
        Real.qaryEntropyBase_nonneg q hρ0.le (by linarith)
      have hh_le1 : Real.qaryEntropyBase q ρ ≤ 1 :=
        Real.qaryEntropyBase_le_one hq_ge2 hρ0.le (by linarith)
      have hd_le : (d : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast hd_hi
      have hmul : (d : ℝ) * Real.qaryEntropyBase q ρ - 8 ≤
          (r : ℝ) * Real.qaryEntropyBase q ρ - 7 := by nlinarith
      have hrew : (n : ℝ) + ((d : ℝ) * Real.qaryEntropyBase q ρ - 9) * (n : ℝ) =
          ((d : ℝ) * Real.qaryEntropyBase q ρ - 8) * (n : ℝ) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hmul hn_pos.le
    calc _ ≤ (CZ_d.card : ℝ) * (q : ℝ) ^ n * (q : ℝ) ^ ((d + 1) * r) := hcast
      _ ≤ (C_cz d * (q : ℝ) ^ (((d : ℝ) * Real.qaryEntropyBase q ρ - 9) * (n : ℝ))) *
            (q : ℝ) ^ n * (q : ℝ) ^ ((d + 1) * r) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcz_bound (by positivity))
          (by positivity)
      _ = C_cz d * (q : ℝ) ^ ((d + 1) * r) *
            ((q : ℝ) ^ n * (q : ℝ) ^ (((d : ℝ) * Real.qaryEntropyBase q ρ - 9) * (n : ℝ))) := by
              ring
      _ ≤ C_cz d * (q : ℝ) ^ ((d + 1) * r) *
            (q : ℝ) ^ (((r : ℝ) * Real.qaryEntropyBase q ρ - 7) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow_exp (by positivity)
  have hS_r_sub :
      S_r ⊆ S_r.filter (HasAffDim (r - 1)) ∪ S_r.filter (HasAffDim r) ∪
        S_r.filter (HasAffDim (r + 1)) := by
    intro A hA
    obtain ⟨hfullA, hAsc⟩ := (Finset.mem_filter.mp hA).2
    obtain ⟨W, hWL, hWsub, hWspan, hWcl⟩ := isSpanningSpanClustered_iff.mp hAsc
    obtain ⟨z, hz⟩ := isRhoClustered_iff.mp hWcl
    let V' := Submodule.span F ((W.image fun w ↦ w - z : Finset (Fin n → F)) : Set (Fin n → F))
    have hA_le : colSpan A ≤ V' ⊔ F ∙ z := by
      rw [← hWspan, Submodule.span_le]; intro w hw; rw [show w = (w - z) + z by abel]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.subset_span (Finset.mem_image_of_mem _ hw)))
        (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton z)))
    have hV_le : V' ≤ colSpan A ⊔ F ∙ z := by
      rw [Submodule.span_le]; intro u hu
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      exact Submodule.sub_mem _ (Submodule.mem_sup_left (hWsub w hw))
        (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton z)))
    have hdim_A : Module.finrank F (colSpan A) = r := (hasFullColRank_iff_finrank A).mp hfullA
    have hlo : r ≤ Module.finrank F V' + 1 := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq V' (F ∙ z)
      have h2 : Module.finrank F (F ∙ z) ≤ 1 := (finrank_span_le_card _).trans (by simp)
      have h3 := Submodule.finrank_mono hA_le; rw [hdim_A] at h3; omega
    have hhi : Module.finrank F V' ≤ r + 1 := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (colSpan A) (F ∙ z)
      have h2 : Module.finrank F (F ∙ z) ≤ 1 := (finrank_span_le_card _).trans (by simp)
      have h3 := Submodule.finrank_mono hV_le; rw [hdim_A] at h1; omega
    rcases (by omega : Module.finrank F V' = r - 1 ∨ Module.finrank F V' = r ∨
      Module.finrank F V' = r + 1)
      with h0 | h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA, W, z,
      hWL, hWsub, hWspan, hz, h0⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hA, W, z,
      hWL, hWsub, hWspan, hz, h1⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hA, W, z, hWL, hWsub, hWspan, hz,
      h2⟩)
  have hcard_u : (S_r.card : ℝ) ≤
      ((S_r.filter (HasAffDim (r - 1))).card : ℝ) +
      ((S_r.filter (HasAffDim r)).card : ℝ) +
      ((S_r.filter (HasAffDim (r + 1))).card : ℝ) := by
    exact_mod_cast ((Finset.card_le_card hS_r_sub).trans (Finset.card_union_le _ _)).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have hslice_rm1 :
      ((S_r.filter (HasAffDim (r - 1))).card : ℝ) ≤
        C_cz (r - 1) * (q : ℝ) ^ (r * r) * (q : ℝ) ^ (((r : ℝ) * Real.qaryEntropyBase q ρ -
          7) * (n : ℝ)) := by
    by_cases hr_eq1 : r = 1
    · subst hr_eq1
      have hempty : S_r.filter (HasAffDim 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; rintro A _ ⟨W, z, hWL, _, _, _, hdim0⟩
        have hbot := Submodule.finrank_eq_zero.mp hdim0
        have hcard_le1 : W.card ≤ 1 := by
          have hsub : W.image (fun w ↦ w - z) ⊆ {0} := fun u hu ↦ by
            rw [Finset.mem_singleton]
            have hu0 : u ∈ (⊥ : Submodule F (Fin n → F)) := hbot ▸ Submodule.subset_span hu
            simpa using hu0
          have := Finset.card_le_card hsub
          rwa [Finset.card_image_of_injective _ (fun w₁ w₂ h ↦ sub_left_inj.mp h),
            Finset.card_singleton] at this
        have hL1 : (1 : ℝ) ≤ (L : ℝ) := by
          have : (1 : ℝ) ≤ ghkConst q ρ := one_le_ghkConst (by omega) ρ
          have : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
          nlinarith
        have : (L + 1 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hWL
        have : (W.card : ℝ) ≤ 1 := by exact_mod_cast hcard_le1
        linarith
      rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
    · simpa [Nat.sub_add_cancel hr1] using hdim_d (r - 1) (by omega) (by omega)
  have hslice_r := hdim_d r hr1 (by omega)
  have hslice_rp1 :
      ((S_r.filter (HasAffDim (r + 1))).card : ℝ) ≤
        C_cz (r + 1) * (q : ℝ) ^ ((r + 1) * (r + 1)) *
          (q : ℝ) ^ (((r : ℝ) * Real.qaryEntropyBase q ρ - 7) * (n : ℝ)) := by
    refine (hdim_d (r + 1) (by omega) (le_refl _)).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (by positivity)
    exact pow_le_pow_right₀ hqR.le (by nlinarith)
  linarith

/-- **GHK Theorem 6.1 (Sharp Bound)**: for `L ≥ 2 * ghkConst q ρ * b` and sufficiently large `n`,
the number of spanning `(ρ, L + 1)`-span-clustered matrices in `F^{n × b}` is at most
`q ^ ((b * h_q(ρ) - 6) * n)` (hence also `≤ q ^ ((b * h_q(ρ) - 4) * n)`). -/
theorem ghk_spanning_spanClustered_card_le_large {b L : ℕ} (hb : 1 ≤ b) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1 - 1 / (Fintype.card F : ℝ))
    (hL : 2 * ghkConst (Fintype.card F) ρ * (b : ℝ) ≤ (L : ℝ)) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ({A : Matrix (Fin n) (Fin b) F | IsSpanningSpanClustered ρ (L + 1) A}.ncard : ℝ) ≤
        (Fintype.card F : ℝ) ^ (((b : ℝ) * Real.qaryEntropyBase (Fintype.card F) ρ -
          6) * (n : ℝ)) := by
  classical
  let q := Fintype.card F
  have hq_ge2 : 2 ≤ q := Fintype.one_lt_card
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  let δp := min ρ ((1 - 1 / (q : ℝ) - ρ) ^ 2) / (256 * Real.log (q : ℝ))
  let r0 := Nat.ceil (9 / δp)
  let C_cz (d : ℕ) : ℝ :=
    ((d + 1 : ℕ) : ℝ) * ((d : ℝ) ^ r0 + 1) * (q : ℝ) ^ (d * d + d * r0 + r0)
  have hC_cz_mono : ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → C_cz d₁ ≤ C_cz d₂ := by
    intro d₁ d₂ hd
    dsimp only [C_cz]
    have h1 : ((d₁ + 1 : ℕ) : ℝ) ≤ ((d₂ + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hd 1
    have h2 : (d₁ : ℝ) ^ r0 + 1 ≤ (d₂ : ℝ) ^ r0 + 1 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg d₁)
        (by exact_mod_cast hd : (d₁ : ℝ) ≤ (d₂ : ℝ)) r0
      linarith
    have h3 : (q : ℝ) ^ (d₁ * d₁ + d₁ * r0 + r0) ≤ (q : ℝ) ^ (d₂ * d₂ + d₂ * r0 + r0) :=
      pow_le_pow_right₀ hqR.le (by nlinarith)
    exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity)
      (by positivity)
  let C_tot : ℝ :=
    (b : ℝ) * (q : ℝ) ^ (b * b) *
      (C_cz (b - 1) * (q : ℝ) ^ (b * b) + C_cz b * (q : ℝ) ^ ((b + 1) * b) +
        C_cz (b + 1) * (q : ℝ) ^ ((b + 1) * (b + 1)))
  have hC_pos : 0 < C_tot := by
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    have hcz : ∀ d, 0 < C_cz d := fun d ↦ by
      dsimp only [C_cz]
      have : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d)
      have : (0 : ℝ) < (d : ℝ) ^ r0 + 1 := by
        linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) d) r0]
      positivity
    dsimp only [C_tot]; have := hcz (b - 1); have := hcz b; have := hcz (b + 1); positivity
  let N₀ := max 1 (Nat.ceil (Real.logb (q : ℝ) C_tot))
  refine ⟨N₀, fun n hnN ↦ ?_⟩
  rw [ncard_setOf_eq_card_filter]
  have hn : 0 < n := Nat.lt_of_lt_of_le (by omega) (le_trans (le_max_left _ _) hnN)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hfull_bound : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hrb : r ≤ b),
      ((Finset.univ.filter fun A : Matrix (Fin n) (Fin r) F ↦
          HasFullColRank A ∧ IsSpanningSpanClustered ρ (L + 1) A).card : ℝ) ≤
        (C_cz (r - 1) * (q : ℝ) ^ (r * r) + C_cz r * (q : ℝ) ^ ((r + 1) * r) +
          C_cz (r + 1) * (q : ℝ) ^ ((r + 1) * (r + 1))) *
          (q : ℝ) ^ (((r : ℝ) * Real.qaryEntropyBase q ρ - 7) * (n : ℝ)) :=
    fun r hr1 hrb ↦ by
      rw [← ncard_setOf_eq_card_filter]
      exact ghk_fullColRank_bound (F := F) hn hb hr1 hrb hρ0 hρ1 hL
  -- Step 2: Partition arbitrary-rank spanning SC matrices by `r = finrank (colSpan A) ∈ [1, b]`.
  let S_all := Finset.univ.filter fun A : Matrix (Fin n) (Fin b) F ↦
    IsSpanningSpanClustered ρ (L + 1) A
  have hpart_r : (S_all.card : ℝ) = ∑ r ∈ Finset.Icc 1 b,
      ((S_all.filter fun A ↦ Module.finrank F (colSpan A) = r).card : ℝ) := by
    have hmaps : ∀ A ∈ S_all, Module.finrank F (colSpan A) ∈ Finset.Icc 1 b := by
      intro A hA
      obtain ⟨W, hWL, hWsub, _, _⟩ := isSpanningSpanClustered_iff.mp (Finset.mem_filter.mp hA).2
      rw [Finset.mem_Icc]
      constructor
      · by_contra h0
        have hbot : colSpan A = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
        have hsub : W ⊆ {0} := fun w hw ↦ by
          have hw0 : w ∈ (⊥ : Submodule F (Fin n → F)) := hbot ▸ hWsub w hw
          exact Finset.mem_singleton.mpr (by simpa using hw0)
        have hle1 : W.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
        have hL1 : (1 : ℝ) ≤ (L : ℝ) := by
          have : (1 : ℝ) ≤ ghkConst q ρ := one_le_ghkConst (by omega) ρ
          have : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
          nlinarith
        have : (L + 1 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hWL
        have : (W.card : ℝ) ≤ 1 := by exact_mod_cast hle1
        linarith
      · rw [(LinearEquiv.ofEq _ _ (colSpan_eq_span_range A)).finrank_eq]
        refine (finrank_span_le_card _).trans ?_
        rw [Set.toFinset_range]
        exact Finset.card_image_le.trans (by simp)
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise hmaps)
  have hr_bound : ∀ r ∈ Finset.Icc 1 b,
      ((S_all.filter fun A ↦ Module.finrank F (colSpan A) = r).card : ℝ) ≤
        (q : ℝ) ^ (b * b) *
          (C_cz (b - 1) * (q : ℝ) ^ (b * b) + C_cz b * (q : ℝ) ^ ((b + 1) * b) +
            C_cz (b + 1) * (q : ℝ) ^ ((b + 1) * (b + 1))) *
          (q : ℝ) ^ (((b : ℝ) * Real.qaryEntropyBase q ρ - 7) * (n : ℝ)) := by
    intro r hr_mem
    obtain ⟨hr1, hrb⟩ := Finset.mem_Icc.mp hr_mem
    let S_r := Finset.univ.filter fun A : Matrix (Fin n) (Fin r) F ↦
      HasFullColRank A ∧ IsSpanningSpanClustered ρ (L + 1) A
    have hcov_r : (S_all.filter fun A ↦ Module.finrank F (colSpan A) = r) ⊆
        (S_r ×ˢ (Finset.univ : Finset (Matrix (Fin r) (Fin b) F))).image (fun p ↦ p.1 * p.2) := by
      intro A hA
      have hAsc := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2
      have hdim : Module.finrank F (colSpan A) = r := (Finset.mem_filter.mp hA).2
      let bA := Module.finBasis F (colSpan A)
      let A' : Matrix (Fin n) (Fin r) F := fun i j ↦ (bA (j.cast hdim.symm) : Fin n → F) i
      have hA'_col : colSpan A' = colSpan A := by
        apply le_antisymm
        · rw [colSpan_eq_span_range, Submodule.span_le]
          rintro _ ⟨j, rfl⟩; exact (bA (j.cast hdim.symm)).2
        · intro v hv
          have hv' : (⟨v, hv⟩ : colSpan A) ∈ Submodule.span F (Set.range bA) := by
            rw [bA.span_eq]; trivial
          have hmap : (Submodule.span F (Set.range bA)).map (colSpan A).subtype ≤ colSpan A' := by
            rw [Submodule.map_span, Submodule.span_le]
            rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
            rw [colSpan_eq_span_range]
            exact Submodule.subset_span ⟨j.cast hdim, rfl⟩
          exact hmap ⟨⟨v, hv⟩, hv', rfl⟩
      have hA'_mem : A' ∈ S_r := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hasFullColRank_iff_finrank A').mpr (by rw [hA'_col, hdim]), ?_⟩
        rw [isSpanningSpanClustered_iff]
        obtain ⟨W, hWL, hWsub, hWspan, hWr⟩ := isSpanningSpanClustered_iff.mp hAsc
        exact ⟨W, hWL, fun w hw ↦ hA'_col.symm ▸ hWsub w hw, hWspan.trans hA'_col.symm, hWr⟩
      have hexP : ∀ j : Fin b, ∃ p : Fin r →
        F, ∑ l : Fin r, p l • (fun i ↦ A' i l) = fun i ↦ A i j := fun j ↦ by
        have : (fun i ↦ A i j) ∈ colSpan A' :=
          hA'_col.symm ▸ (colSpan_eq_span_range A ▸ Submodule.subset_span ⟨j, rfl⟩)
        rw [colSpan_eq_span_range] at this
        exact (Submodule.mem_span_range_iff_exists_fun (R := F)).mp this
      choose P_cols hP_cols using hexP
      let P : Matrix (Fin r) (Fin b) F := fun l j ↦ P_cols j l
      refine Finset.mem_image.mpr ⟨(A', P), Finset.mem_product.mpr ⟨hA'_mem, Finset.mem_univ _⟩, ?_⟩
      ext i j; have hi := congrFun (hP_cols j) i
      rw [Matrix.mul_apply]
      simpa [Finset.sum_apply, P, mul_comm] using hi
    have hcard_le := (Finset.card_le_card hcov_r).trans Finset.card_image_le
    have hcard_mat : Fintype.card (Matrix (Fin r) (Fin b) F) = q ^ (r * b) := by
      change Fintype.card (Fin r → Fin b → F) = _
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul,
        mul_comm b]
    rw [Finset.card_product, Finset.card_univ, hcard_mat] at hcard_le
    have hcast : ((S_all.filter fun A ↦ Module.finrank F (colSpan A) = r).card : ℝ) ≤
        (S_r.card : ℝ) * (q : ℝ) ^ (b * b) := by
      have h1 : ((S_all.filter fun A ↦ Module.finrank F (colSpan A) = r).card : ℝ) ≤
          (S_r.card : ℝ) * (q : ℝ) ^ (r * b) := by
        have := (Nat.cast_le (α := ℝ)).mpr hcard_le
        simpa [Nat.cast_mul, Nat.cast_pow, pow_mul, mul_comm, q] using this
      exact h1.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hqR.le (Nat.mul_le_mul_right b hrb)) (Nat.cast_nonneg _))
    have hpow_r : (q : ℝ) ^ (((r : ℝ) * Real.qaryEntropyBase q ρ - 7) * (n : ℝ)) ≤
        (q : ℝ) ^ (((b : ℝ) * Real.qaryEntropyBase q ρ - 7) * (n : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le hqR.le ?_
      have h1q : (0 : ℝ) < 1 / (q : ℝ) := by positivity
      have hh_pos : 0 ≤ Real.qaryEntropyBase q ρ :=
        Real.qaryEntropyBase_nonneg q hρ0.le (by linarith)
      have hrbR : (r : ℝ) ≤ (b : ℝ) := by exact_mod_cast hrb
      exact mul_le_mul_of_nonneg_right (by nlinarith) hn_pos.le
    have hcoeff_r :
        C_cz (r - 1) * (q : ℝ) ^ (r * r) + C_cz r * (q : ℝ) ^ ((r + 1) * r) +
          C_cz (r + 1) * (q : ℝ) ^ ((r + 1) * (r + 1)) ≤
        C_cz (b - 1) * (q : ℝ) ^ (b * b) + C_cz b * (q : ℝ) ^ ((b + 1) * b) +
          C_cz (b + 1) * (q : ℝ) ^ ((b + 1) * (b + 1)) := by
      have h1 := mul_le_mul (hC_cz_mono (Nat.sub_le_sub_right hrb 1))
        (pow_le_pow_right₀ hqR.le (Nat.mul_le_mul hrb hrb)) (by positivity) (by positivity)
      have h2 := mul_le_mul (hC_cz_mono hrb)
        (pow_le_pow_right₀ hqR.le (Nat.mul_le_mul (Nat.add_le_add_right hrb 1) hrb)) (by positivity)
          (by positivity)
      have h3 := mul_le_mul (hC_cz_mono (Nat.add_le_add_right hrb 1))
        (pow_le_pow_right₀ hqR.le
          (Nat.mul_le_mul (Nat.add_le_add_right hrb 1) (Nat.add_le_add_right hrb 1)))
        (by positivity) (by positivity)
      linarith
    calc _ ≤ (S_r.card : ℝ) * (q : ℝ) ^ (b * b) := hcast
      _ ≤ ((C_cz (r - 1) * (q : ℝ) ^ (r * r) + C_cz r * (q : ℝ) ^ ((r + 1) * r) +
            C_cz (r + 1) * (q : ℝ) ^ ((r + 1) * (r + 1))) *
            (q : ℝ) ^ (((r : ℝ) * Real.qaryEntropyBase q ρ - 7) * (n : ℝ))) * (q : ℝ) ^ (b * b) :=
        mul_le_mul_of_nonneg_right (hfull_bound r hr1 hrb) (by positivity)
      _ ≤ ((C_cz (b - 1) * (q : ℝ) ^ (b * b) + C_cz b * (q : ℝ) ^ ((b + 1) * b) +
            C_cz (b + 1) * (q : ℝ) ^ ((b + 1) * (b + 1))) *
            (q : ℝ) ^ (((b : ℝ) * Real.qaryEntropyBase q ρ - 7) * (n : ℝ))) * (q : ℝ) ^ (b * b) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hcoeff_r hpow_r (by positivity) (by positivity))
          (by positivity)
      _ = _ := by ring
  rw [hpart_r]
  have hC_le_qn : C_tot ≤ (q : ℝ) ^ (n : ℝ) := by
    have hlog : Real.logb (q : ℝ) C_tot ≤ (n : ℝ) := by
      have h1 : Nat.ceil (Real.logb (q : ℝ) C_tot) ≤ n := le_trans (le_max_right 1 _) hnN
      have h2 := Nat.le_ceil (Real.logb (q : ℝ) C_tot)
      have h3 : (Nat.ceil (Real.logb (q : ℝ) C_tot) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
      linarith
    calc C_tot = (q : ℝ) ^ (Real.logb (q : ℝ) C_tot) := (Real.rpow_logb hq_pos hqR.ne' hC_pos).symm
      _ ≤ (q : ℝ) ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hqR.le hlog
  calc _ ≤ ∑ _r ∈ Finset.Icc 1 b,
          ((q : ℝ) ^ (b * b) *
            (C_cz (b - 1) * (q : ℝ) ^ (b * b) + C_cz b * (q : ℝ) ^ ((b + 1) * b) +
              C_cz (b + 1) * (q : ℝ) ^ ((b + 1) * (b + 1))) *
            (q : ℝ) ^ (((b : ℝ) * Real.qaryEntropyBase q ρ - 7) * (n : ℝ))) :=
              Finset.sum_le_sum hr_bound
    _ = C_tot * (q : ℝ) ^ (((b : ℝ) * Real.qaryEntropyBase q ρ - 7) * (n : ℝ)) := by
      rw [Finset.sum_const, Nat.card_Icc, show b + 1 - 1 =
        b by omega, nsmul_eq_mul]; dsimp only [C_tot]; ring
    _ ≤ (q : ℝ) ^ (n : ℝ) * (q : ℝ) ^ (((b : ℝ) * Real.qaryEntropyBase q ρ - 7) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hC_le_qn (by positivity)
    _ = (q : ℝ) ^ (((b : ℝ) * Real.qaryEntropyBase q ρ - 6) * (n : ℝ)) := by
      rw [← Real.rpow_add hq_pos]; congr 1; ring

private lemma ghk_general_cover_card_le {n b L : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) :
    let Bρ := Finset.univ.filter fun v : Fin n → F ↦ (hammingNorm v : ℝ) ≤ ρ * (n : ℝ)
    {A : Matrix (Fin n) (Fin b) F | IsSpanningSpanClustered ρ (L + 1) A}.ncard ≤
      Fintype.card F ^ n * Bρ.card ^ b * Fintype.card F ^ (b * b) := by
  classical
  intro Bρ
  rw [ncard_setOf_eq_card_filter]
  let q := Fintype.card F
  let buildG (p : (Fin n → F) × (Fin b → (Fin n → F)) × Matrix (Fin b) (Fin b) F) :
      Matrix (Fin n) (Fin b) F :=
    Matrix.of (fun i j ↦ p.1 i + p.2.1 j i) * p.2.2
  let W_dom := (Finset.univ : Finset (Fin n → F)) ×ˢ
    (Finset.univ.filter fun w : Fin b → (Fin n → F) ↦ ∀ j, w j ∈ Bρ) ×ˢ
    (Finset.univ : Finset (Matrix (Fin b) (Fin b) F))
  have hcov : (Finset.univ.filter fun A : Matrix (Fin n) (Fin b) F ↦
      IsSpanningSpanClustered ρ (L + 1) A) ⊆ W_dom.image buildG := by
    intro A hA
    obtain ⟨W, _, hWsub, hWspan, hWcl⟩ :=
      isSpanningSpanClustered_iff.mp (Finset.mem_filter.mp hA).2
    obtain ⟨z, hz⟩ := isRhoClustered_iff.mp hWcl
    have h0_Bρ : (0 : Fin n → F) ∈ Bρ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hammingNorm_zero, Nat.cast_zero]; positivity⟩
    obtain ⟨I, hIW, hI_span, hI_li⟩ := exists_linearIndependent F (W : Set (Fin n → F))
    let _ : Fintype I := Fintype.ofFinite I
    have hI_card : Fintype.card I ≤ b := by
      have h1 : Module.finrank F (Submodule.span F I) = Fintype.card I := by
        have hsp : Submodule.span F I =
            Submodule.span F (Set.range (Subtype.val : I → Fin n → F)) := by simp
        rw [hsp, finrank_span_eq_card hI_li]
      rw [← h1, hI_span, hWspan, (LinearEquiv.ofEq _ _ (colSpan_eq_span_range A)).finrank_eq]
      refine (finrank_span_le_card _).trans ?_
      rw [Set.toFinset_range]
      exact Finset.card_image_le.trans (by simp)
    let r := Fintype.card I
    let eI : Fin r ≃ I := (Fintype.equivFin I).symm
    let w : Fin b → (Fin n → F) := fun j ↦ if h : j.val < r then (eI ⟨j.val, h⟩).1 - z else 0
    have hw_Bρ : ∀ j : Fin b, w j ∈ Bρ := fun j ↦ by
      dsimp only [w]; split_ifs with h
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [show (eI ⟨j.val, h⟩).1 - z = -z + (eI ⟨j.val, h⟩).1 by abel,
          ← hammingDist_eq_hammingNorm, hammingDist_comm]
        exact hz _ (hIW (eI ⟨j.val, h⟩).2)
      · exact h0_Bρ
    have hcol_in : ∀ j : Fin b,
        (fun i ↦ A i j) ∈ Submodule.span F (Set.range fun l : Fin b ↦ z + w l) := fun j ↦ by
      have hj : (fun i ↦ A i j) ∈ Submodule.span F I := by
        rw [hI_span, hWspan, colSpan_eq_span_range]; exact Submodule.subset_span ⟨j, rfl⟩
      refine Submodule.span_le.mpr (fun x hx ↦ ?_) hj
      obtain ⟨t, ht⟩ := eI.surjective ⟨x, hx⟩
      refine Submodule.subset_span ⟨⟨t.val, Nat.lt_of_lt_of_le t.isLt hI_card⟩, ?_⟩
      dsimp only [w]; simp only [t.isLt, ↓reduceDIte]; rw [congrArg Subtype.val ht]; abel
    choose P_cols hP_cols using
      fun j : Fin b ↦ (Submodule.mem_span_range_iff_exists_fun (R := F)).mp (hcol_in j)
    let P : Matrix (Fin b) (Fin b) F := fun l j ↦ P_cols j l
    refine Finset.mem_image.mpr ⟨(z, w, P),
      Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_Bρ⟩,
          Finset.mem_univ _⟩⟩, ?_⟩
    ext i j; have hi := congrFun (hP_cols j) i
    change (Matrix.of (fun (i : Fin n) (j : Fin b) ↦ z i + w j i) * P) i j = A i j
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, P]
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi
    refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans hi
    ring
  have hcard_le := (Finset.card_le_card hcov).trans Finset.card_image_le
  have hW_card : W_dom.card = q ^ n * Bρ.card ^ b * q ^ (b * b) := by
    dsimp only [W_dom]
    have hcard_mat : Fintype.card (Matrix (Fin b) (Fin b) F) = q ^ (b * b) := by
      change Fintype.card (Fin b → Fin b → F) = _
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← pow_mul]
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ,
      Fintype.card_pi, hcard_mat]
    have hB_pi : (Finset.univ.filter fun w : Fin b → (Fin n → F) ↦ ∀ j, w j ∈ Bρ).card =
        Bρ.card ^ b := by
      rw [← Fintype.card_coe]
      have he : {w : Fin b → (Fin n → F) // w ∈ Finset.univ.filter fun w ↦ ∀ j, w j ∈ Bρ} ≃
          (Fin b → {v : Fin n → F // v ∈ Bρ}) :=
        { toFun := fun ⟨w, h⟩ j ↦ ⟨w j, (Finset.mem_filter.mp h).2 j⟩
          invFun := fun f ↦ ⟨fun j ↦ (f j).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun j ↦ (f j).2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr he, Fintype.card_pi]; simp [Fintype.card_subtype]
    rw [hB_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]
  exact hW_card ▸ hcard_le

/-- **GHK Theorem 6.1 (General Bound `eq:cXLargeEllBound`)**: for any `b ≥ 1`, `L`, and
`0 < ρ < 1 - 1/q`, for sufficiently large `n`, the number of spanning `(ρ, L + 1)`-span-clustered
matrices in `F^{n × b}` is at most `q ^ ((b * h_q(ρ) + 1) * n)`. -/
theorem ghk_spanning_spanClustered_card_le_general {b L : ℕ} (hb : 1 ≤ b) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1 - 1 / (Fintype.card F : ℝ)) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ({A : Matrix (Fin n) (Fin b) F | IsSpanningSpanClustered ρ (L + 1) A}.ncard : ℝ) ≤
        (Fintype.card F : ℝ) ^ (((b : ℝ) * Real.qaryEntropyBase (Fintype.card F) ρ +
          1) * (n : ℝ)) := by
  classical
  let q := Fintype.card F
  have hq_ge2 : 2 ≤ q := Fintype.one_lt_card
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  obtain ⟨C_tail, hC_tail_pos, htail⟩ :=
    TauCeti.exists_binomLeTailProb_le_div_sqrt_mul_rpow hq_ge2 hρ0 hρ1
  let N₀ := max 1 (Nat.ceil ((C_tail * ((b + 1 : ℕ) : ℝ) * (q : ℝ) ^ (b * b)) ^ 2) + 1)
  refine ⟨N₀, fun n hnN ↦ ?_⟩
  have hn : 0 < n := Nat.lt_of_lt_of_le (by omega) (le_trans (le_max_left _ _) hnN)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let Bρ := Finset.univ.filter fun v : Fin n → F ↦ (hammingNorm v : ℝ) ≤ ρ * (n : ℝ)
  have hBρ_sqrt : (Bρ.card : ℝ) ≤
    C_tail / Real.sqrt (n : ℝ) * (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q ρ) := by
    have hsub : Bρ = TauCeti.hammingBall (0 : Fin n → F) ⌊ρ * (n : ℝ)⌋₊ := by
      ext v; simp only [Bρ, Finset.mem_filter, Finset.mem_univ, true_and, TauCeti.mem_hammingBall,
        hammingDist_zero_left]
      exact ⟨fun h ↦ Nat.le_floor h,
        fun h ↦ (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))⟩
    rw [hsub, TauCeti.card_hammingBall, Fintype.card_fin]
    have h1q : (0 : ℝ) < 1 / (q : ℝ) := by positivity
    have hbin := TauCeti.binomLeTailProb_eq_hammingBallVolume_div (s := q) (N := n) (δ := ρ)
      (by omega) hρ0.le (by linarith)
    have hbound := htail n hn
    rw [hbin, div_le_iff₀ (pow_pos hq_pos n)] at hbound
    refine hbound.trans (le_of_eq ?_)
    rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hq_pos]; congr 2; ring
  have hsqrt_le : C_tail / Real.sqrt (n : ℝ) * (q : ℝ) ^ (b * b) ≤ 1 := by
    have hgt : (C_tail * ((b + 1 : ℕ) : ℝ) * (q : ℝ) ^ (b * b)) ^ 2 < (n : ℝ) := by
      have h1 : Nat.ceil ((C_tail * ((b + 1 : ℕ) : ℝ) * (q : ℝ) ^ (b * b)) ^ 2) < n := by
        have := le_trans (le_max_right 1 _) hnN; omega
      have h2 := Nat.le_ceil ((C_tail * ((b + 1 : ℕ) : ℝ) * (q : ℝ) ^ (b * b)) ^ 2)
      have h3 : (Nat.ceil ((C_tail * ((b +
        1 : ℕ) : ℝ) * (q : ℝ) ^ (b * b)) ^ 2) : ℝ) < (n : ℝ) := by
        exact_mod_cast h1
      linarith
    have hlt_sqrt : C_tail * ((b + 1 : ℕ) : ℝ) * (q : ℝ) ^ (b * b) < Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (show 0 ≤ C_tail * ((b + 1 : ℕ) : ℝ) * (q : ℝ) ^ (b * b) by positivity)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hgt
    rw [div_mul_eq_mul_div, div_le_one (Real.sqrt_pos.mpr hn_pos)]
    have hb1 : (1 : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ b + 1)
    have hle_b1 : C_tail * (q : ℝ) ^ (b * b) ≤
        C_tail * ((b + 1 : ℕ) : ℝ) * (q : ℝ) ^ (b * b) := by
      have hcq : 0 ≤ C_tail * (q : ℝ) ^ (b * b) := by positivity
      calc C_tail * (q : ℝ) ^ (b * b) = 1 * (C_tail * (q : ℝ) ^ (b * b)) := (one_mul _).symm
        _ ≤ ((b + 1 : ℕ) : ℝ) * (C_tail * (q : ℝ) ^ (b * b)) :=
          mul_le_mul_of_nonneg_right hb1 hcq
        _ = C_tail * ((b + 1 : ℕ) : ℝ) * (q : ℝ) ^ (b * b) := by ring
    linarith
  have hBρ_pow_le : (Bρ.card : ℝ) ^ b * (q : ℝ) ^ (b * b) ≤
      (q : ℝ) ^ ((b : ℝ) * (n : ℝ) * Real.qaryEntropyBase q ρ) := by
    have hC_div_le1 : C_tail / Real.sqrt (n : ℝ) ≤ 1 := by
      have : (1 : ℝ) ≤ (q : ℝ) ^ (b * b) := one_le_pow₀ hqR.le; nlinarith
    have hpow_C : (C_tail / Real.sqrt (n : ℝ)) ^ b ≤ C_tail / Real.sqrt (n : ℝ) :=
      (pow_le_pow_of_le_one (by positivity) hC_div_le1 hb).trans (le_of_eq (pow_one _))
    have h1 : (Bρ.card : ℝ) ^ b ≤
        (C_tail / Real.sqrt (n : ℝ)) ^ b * (q : ℝ) ^ ((b : ℝ) * (n : ℝ) * Real.qaryEntropyBase q ρ)
          := by
      calc (Bρ.card : ℝ) ^ b
          ≤ (C_tail / Real.sqrt (n : ℝ) * (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q ρ)) ^ b :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hBρ_sqrt b
        _ = (C_tail / Real.sqrt (n : ℝ)) ^ b *
              ((q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q ρ)) ^ b := mul_pow _ _ _
        _ = _ := by
          rw [← Real.rpow_natCast ((q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q ρ)),
            ← Real.rpow_mul hq_pos.le]
          congr 2; ring
    calc (Bρ.card : ℝ) ^ b * (q : ℝ) ^ (b * b)
        ≤ ((C_tail / Real.sqrt (n : ℝ)) ^ b * (q : ℝ) ^ (b * b)) *
            (q : ℝ) ^ ((b : ℝ) * (n : ℝ) * Real.qaryEntropyBase q ρ) := by
          have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (q : ℝ) ^ (b * b)); linarith
      _ ≤ (C_tail / Real.sqrt (n : ℝ) * (q : ℝ) ^ (b * b)) *
            (q : ℝ) ^ ((b : ℝ) * (n : ℝ) * Real.qaryEntropyBase q ρ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_C (by positivity))
          (by positivity)
      _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hsqrt_le (by positivity)
      _ = _ := one_mul _
  have hcast : ({A : Matrix (Fin n) (Fin b) F | IsSpanningSpanClustered ρ (L + 1) A}.ncard : ℝ) ≤
        (q : ℝ) ^ n * ((Bρ.card : ℝ) ^ b * (q : ℝ) ^ (b * b)) := by
    have := (Nat.cast_le (α := ℝ)).mpr
      (ghk_general_cover_card_le (F := F) (n := n) (b := b) (L := L) hρ0)
    simpa [Nat.cast_mul, Nat.cast_pow, mul_assoc, q, Bρ] using this
  refine hcast.trans ((mul_le_mul_of_nonneg_left hBρ_pow_le (by positivity)).trans (le_of_eq ?_))
  rw [← Real.rpow_natCast, ← Real.rpow_add hq_pos]; congr 1; ring

/-- **GHK Entropy Corollary (`cor:GHKEntropy`)**: for `1 ≤ b`, `1 ≤ L`, and sufficiently large `n`,
every `n`-feasible distribution `τ` over `Fin b → F` whose type class contains a spanning
`(ρ, L + 1)`-span-clustered matrix satisfies
`H_q(τ) ≤ b * (h_q(ρ) + 5 * (2 * ghkConst q ρ) / L) - 3`. -/
theorem ghk_entropy_le_of_spanning_spanClustered {b L : ℕ} (hb : 1 ≤ b) (hL : 1 ≤ L) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1 - 1 / (Fintype.card F : ℝ)) :
    ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 0 < n), N₀ ≤ n →
      ∀ τ : PMF (Fin b → F),
        (∃ A ∈ typeClassFinset n hn τ, IsSpanningSpanClustered ρ (L + 1) A) →
        pmfEntropyBase (Fintype.card F) τ ≤
          (b : ℝ) * (Real.qaryEntropyBase (Fintype.card F) ρ +
            5 * (2 * ghkConst (Fintype.card F) ρ) / (L : ℝ)) - 3 := by
  classical
  let q := Fintype.card F
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := F))
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  obtain ⟨N_gen, hgen⟩ := ghk_spanning_spanClustered_card_le_general (F := F) (b := b) (L :=
    L) hb hρ0 hρ1
  have hlog_ev : ∃ N_poly : ℕ, ∀ n ≥ N_poly,
      (q : ℝ) ^ b * Real.logb (q : ℝ) ((n : ℝ) + 1) ≤ (n : ℝ) := by
    let M : ℝ := 4 * (q : ℝ) ^ b / Real.log (q : ℝ) + 2
    refine ⟨Nat.ceil (M ^ 2) + 1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hqR
    have hsqrt : Real.log ((n : ℝ) + 1) ≤ 2 * Real.sqrt ((n : ℝ) + 1) := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.sqrt ((n : ℝ) + 1))
      have h2 : Real.log (Real.sqrt ((n : ℝ) + 1)) = Real.log ((n : ℝ) + 1) / 2 := by
        rw [Real.sqrt_eq_rpow, Real.log_rpow (by positivity)]; ring
      linarith
    have hM_le : M ≤ Real.sqrt (n : ℝ) := by
      have h1 : M ^ 2 < (n : ℝ) := by
        have hltR : (Nat.ceil (M ^ 2) : ℝ) < (n : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil (M ^ 2) < n)
        linarith [Nat.le_ceil (M ^ 2)]
      rw [← Real.sqrt_sq (show 0 ≤ M by dsimp only [M]; positivity)]
      exact (Real.sqrt_lt_sqrt (sq_nonneg M) h1).le
    have hsqrt_n1 : Real.sqrt ((n : ℝ) + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
      have h1 : (n : ℝ) + 1 ≤ 4 * (n : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        linarith
      calc Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt (4 * (n : ℝ)) := Real.sqrt_le_sqrt h1
        _ = 2 * Real.sqrt (n : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) =
            2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hbound : (q : ℝ) ^ b * (Real.log ((n : ℝ) + 1) / Real.log (q : ℝ)) ≤
      M * Real.sqrt (n : ℝ) := by
      have h1 : Real.log ((n : ℝ) + 1) ≤ 4 * Real.sqrt (n : ℝ) := by linarith
      have h2 : (q : ℝ) ^ b * (Real.log ((n : ℝ) + 1) / Real.log (q : ℝ)) ≤
          (4 * (q : ℝ) ^ b / Real.log (q : ℝ)) * Real.sqrt (n : ℝ) := by
        refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 hlogq.le)
          (by positivity)).trans (le_of_eq (by ring))
      exact h2.trans (mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (Real.sqrt_nonneg _))
    rw [Real.logb]
    exact hbound.trans ((mul_le_mul_of_nonneg_right hM_le (Real.sqrt_nonneg _)).trans
      (le_of_eq (Real.mul_self_sqrt hn_pos.le)))
  obtain ⟨N_poly, hpoly⟩ := hlog_ev
  have hperm_sc : ∀ {n : ℕ} (hn : 0 < n) {τ : PMF (Fin b → F)} {A₀ : Matrix (Fin n) (Fin b) F},
      A₀ ∈ typeClassFinset n hn τ → IsSpanningSpanClustered ρ (L + 1) A₀ →
      (typeClassFinset n hn τ).card ≤
        {A : Matrix (Fin n) (Fin b) F | IsSpanningSpanClustered ρ (L + 1) A}.ncard := by
    intro n hn τ A₀ hA₀ hA₀_sc
    rw [ncard_setOf_eq_card_filter]
    refine Finset.card_le_card_of_injOn (Matrix.of : (Fin n → Fin b → F) → Matrix (Fin n) (Fin b) F)
      (fun A' hA' ↦ ?_) (fun _ _ _ _ h ↦ Matrix.of.injective h)
    have hA : A' ∈ typeClassFinset n hn τ := Finset.mem_coe.mp hA'
    let A : Matrix (Fin n) (Fin b) F := Matrix.of A'
    obtain ⟨π, hπ⟩ := (empDist_eq_iff_exists_perm hn A₀ A).mp
      ((mem_typeClassFinset.mp hA₀).trans (mem_typeClassFinset.mp hA).symm)
    obtain ⟨W, hWL, hWsub, hWspan, hWcl⟩ := isSpanningSpanClustered_iff.mp hA₀_sc
    obtain ⟨z, hz⟩ := isRhoClustered_iff.mp hWcl
    let permVec : (Fin n → F) → (Fin n → F) := fun v i ↦ v (π i)
    have hperm_inj : Function.Injective permVec := fun u v h ↦ funext fun i ↦ by
      have := congrFun h (π⁻¹ i); simpa [permVec] using this
    have hAi : ∀ i j, A i j = A₀ (π i) j := fun i j ↦ congrFun (congrFun hπ.symm i) j
    have hmap_mem : ∀ w ∈ W, permVec w ∈ colSpan A := fun w hw ↦ by
      have hwC := hWsub w hw
      rw [colSpan_eq_span_range, Submodule.mem_span_range_iff_exists_fun] at hwC ⊢
      obtain ⟨c, hc⟩ := hwC
      exact ⟨c, by ext i; simpa [permVec, Finset.sum_apply, hAi] using congrFun hc (π i)⟩
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      isSpanningSpanClustered_iff.mpr
        ⟨W.image permVec, ?_, ?_, ?_, isRhoClustered_iff.mpr ⟨permVec z, ?_⟩⟩⟩)
    · rw [Finset.card_image_of_injective _ hperm_inj]; exact hWL
    · intro u hu; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu; exact hmap_mem w hw
    · apply le_antisymm
      · rw [Submodule.span_le]; intro u hu
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu; exact hmap_mem w hw
      · rw [colSpan_eq_span_range, Submodule.span_le]; rintro _ ⟨j, rfl⟩
        have hcol : (fun i ↦ A₀ i j) ∈ Submodule.span F (W : Set (Fin n → F)) :=
          hWspan.symm ▸ (colSpan_eq_span_range A₀ ▸ Submodule.subset_span ⟨j, rfl⟩)
        rw [Submodule.mem_span_finset] at hcol; obtain ⟨c, -, hc⟩ := hcol
        have hcolA : (fun i ↦ A i j) = ∑ w ∈ W, c w • permVec w := by
          ext i; simpa [permVec, Finset.sum_apply, hAi] using (congrFun hc (π i)).symm
        dsimp only
        rw [hcolA]
        exact Submodule.sum_mem _ fun w hw ↦
          Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ hw))
    · intro u hu; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
      have hdist : hammingDist (permVec w) (permVec z) = hammingDist w z := by
        unfold hammingDist permVec
        refine Finset.card_bij (fun i _ ↦ π i) ?_ ?_ ?_
        · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
        · intro _ _ _ _ h; exact π.injective h
        · intro j hj
          refine ⟨π⁻¹ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, π.apply_symm_apply j⟩
          simpa using (Finset.mem_filter.mp hj).2
      rw [hdist]; exact hz w hw
  by_cases hL_ge : 2 * ghkConst q ρ * (b : ℝ) ≤ (L : ℝ)
  · obtain ⟨N_sharp, hsharp⟩ := ghk_spanning_spanClustered_card_le_large (F := F) hb hρ0 hρ1 hL_ge
    refine ⟨max N_sharp N_poly, fun n hn hnN τ ⟨A₀, hA₀, hA₀_sc⟩ ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlow := card_typeClassFinset_ge hn hqR (isFeasibleType_iff.mpr ⟨A₀,
      mem_typeClassFinset.mp hA₀⟩)
    have hcard_le : ((typeClassFinset n hn τ).card : ℝ) ≤
      (q : ℝ) ^ (((b : ℝ) * Real.qaryEntropyBase q ρ - 6) * (n : ℝ)) :=
      (Nat.cast_le.mpr (hperm_sc hn hA₀ hA₀_sc)).trans
        (hsharp n (le_trans (le_max_left _ _) hnN))
    have hcomb := hlow.trans hcard_le
    rw [show Fintype.card (Fin b → F) = q ^ b by simp [Fintype.card_pi, q]] at hcomb
    have hn1_eq : (((n + 1 : ℝ) ^ (q ^ b))⁻¹) =
      (q : ℝ) ^ (-((q : ℝ) ^ b * Real.logb (q : ℝ) ((n : ℝ) + 1))) := by
      rw [Real.rpow_neg hq_pos.le, mul_comm, Real.rpow_mul hq_pos.le,
        Real.rpow_logb hq_pos hqR.ne' (by positivity), ← Nat.cast_pow, Real.rpow_natCast]
    rw [hn1_eq, ← Real.rpow_add hq_pos] at hcomb
    have hexp := (Real.rpow_le_rpow_left_iff hqR).mp hcomb
    have hpoly_n := hpoly n (le_trans (le_max_right _ _) hnN)
    have hH_le : pmfEntropyBase q τ ≤ (b : ℝ) * Real.qaryEntropyBase q ρ - 5 :=
      (mul_le_mul_iff_right₀ hn_pos).mp (by linarith)
    have hpos_term : 0 ≤ (b : ℝ) * (5 * (2 * ghkConst q ρ) / (L : ℝ)) := by
      have : 0 ≤ ghkConst q ρ := (ghkConst_pos Fintype.card_pos ρ).le
      positivity
    linarith
  · push Not at hL_ge
    refine ⟨max N_gen N_poly, fun n hn hnN τ ⟨A₀, hA₀, hA₀_sc⟩ ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlow := card_typeClassFinset_ge hn hqR (isFeasibleType_iff.mpr ⟨A₀,
      mem_typeClassFinset.mp hA₀⟩)
    have hcard_le : ((typeClassFinset n hn τ).card : ℝ) ≤
      (q : ℝ) ^ (((b : ℝ) * Real.qaryEntropyBase q ρ + 1) * (n : ℝ)) :=
      (Nat.cast_le.mpr (hperm_sc hn hA₀ hA₀_sc)).trans
        (hgen n (le_trans (le_max_left _ _) hnN))
    have hcomb := hlow.trans hcard_le
    rw [show Fintype.card (Fin b → F) = q ^ b by simp [Fintype.card_pi, q]] at hcomb
    have hn1_eq : (((n + 1 : ℝ) ^ (q ^ b))⁻¹) =
      (q : ℝ) ^ (-((q : ℝ) ^ b * Real.logb (q : ℝ) ((n : ℝ) + 1))) := by
      rw [Real.rpow_neg hq_pos.le, mul_comm, Real.rpow_mul hq_pos.le,
        Real.rpow_logb hq_pos hqR.ne' (by positivity), ← Nat.cast_pow, Real.rpow_natCast]
    rw [hn1_eq, ← Real.rpow_add hq_pos] at hcomb
    have hexp := (Real.rpow_le_rpow_left_iff hqR).mp hcomb
    have hpoly_n := hpoly n (le_trans (le_max_right _ _) hnN)
    have hH_le : pmfEntropyBase q τ ≤ (b : ℝ) * Real.qaryEntropyBase q ρ + 2 :=
      (mul_le_mul_iff_right₀ hn_pos).mp (by linarith)
    have h5 : (5 : ℝ) ≤ (b : ℝ) * (5 * (2 * ghkConst q ρ) / (L : ℝ)) := by
      have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
      rw [show (b : ℝ) * (5 * (2 * ghkConst q ρ) / (L : ℝ)) =
        5 * (2 * ghkConst q ρ * (b : ℝ)) / (L : ℝ) by ring,
        le_div_iff₀ hL_pos]
      linarith
    linarith

end GHKEntropyBound

end PaperLib.InformationTheory.Coding
