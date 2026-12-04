module

public import PaperLib.Geometry.Discrete.PolynomialPartitionCore.RuledSurfaceLines

import PaperLib.Geometry.Discrete.PolynomialPartitionCore.SurfaceLineBezout
import PaperLib.Geometry.RealAlgebraic.MilnorThom
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Surface Incidence Decomposition and Partition-Cell Bounds

Develops reusable 3D line-incidence decomposition infrastructure in
`PlanarIncidence.PolynomialPartitionCore` under standard Lean axioms:
1. Affine line geometry helpers (`exists_point_dir_of_finrank_one`, `eq_of_two_mem_finrank_one`,
   `card_intersectionPoints_le_sq`, `dual_kst_finset_le`, `card_pts_le_of_line_inter_le`).
2. Smooth-surface incidence bounds across planes, quadrics (`card_quadric_richPoints_le`), and
   higher-degree ruled surfaces (`exists_smooth_high_deg_decomposition`,
   `card_smooth_nonbad_richPoints_le`).
3. Cell-partition bounds for point partitioning (`regime_large_k_cells_le`) and line partitioning
   (`regime_small_k_cells_le`).
-/

public section

namespace PaperLib.PlanarIncidence.PolynomialPartitionCore

open Finset Filter Set
open _root_.MvPolynomial (eval totalDegree pderiv)
open AffineSubspace (vsub_left_mem_direction_iff_mem)

/-! ### 1. Affine Line Geometry and Dual KST Helpers -/

/-- Any `1`-dimensional affine subspace `ℓ ⊆ ℝ^d` admits a basepoint `x ∈ ℓ` and nonzero
direction vector `v` parametrizing `ℓ`. -/
theorem exists_point_dir_of_finrank_one {d : ℕ} {ℓ : AffineSubspace ℝ (Fin d → ℝ)}
    (hd : Module.finrank ℝ ℓ.direction = 1) : ∃ x v : Fin d → ℝ, x ∈ ℓ ∧ v ∈ ℓ.direction ∧
      v ≠ 0 ∧ ∀ y : Fin d → ℝ, y ∈ ℓ ↔ ∃ t : ℝ, y = fun i ↦ x i + t * v i := by
  obtain ⟨x, hx⟩ : (ℓ : Set (Fin d → ℝ)).Nonempty := by_contra fun h ↦ by
    rw [Set.not_nonempty_iff_eq_empty, AffineSubspace.coe_eq_bot_iff] at h
    rw [h, AffineSubspace.direction_bot, finrank_bot] at hd; omega
  obtain ⟨v, hv0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (hd ▸ zero_lt_one)
  have hdir : ℝ ∙ v.1 = ℓ.direction :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v.2))
      ((finrank_span_singleton (Subtype.coe_ne_coe.mpr hv0)).trans hd.symm)
  refine ⟨x, v.1, hx, v.2, Subtype.coe_ne_coe.mpr hv0, fun y ↦ ?_⟩
  have hmem : x -ᵥ y ∈ ℓ.direction ↔ x -ᵥ y ∈ ℝ ∙ v.1 := by rw [hdir]
  rw [← vsub_left_mem_direction_iff_mem hx, hmem, Submodule.mem_span_singleton]
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨-t, funext fun i ↦ ?_⟩, fun ⟨t, ht⟩ ↦ ⟨-t, funext fun i ↦ ?_⟩⟩ <;>
    (have hi := congrFun ht i; simp only [vsub_eq_sub, Pi.smul_apply, smul_eq_mul,
      Pi.sub_apply] at hi ⊢; linarith)

/-- Two affine lines sharing two distinct points `x ≠ y` are equal. -/
theorem eq_of_two_mem_finrank_one {d : ℕ} {ℓ₁ ℓ₂ : AffineSubspace ℝ (Fin d → ℝ)}
    (h₁ : Module.finrank ℝ ℓ₁.direction = 1) (h₂ : Module.finrank ℝ ℓ₂.direction = 1)
    {x y : Fin d → ℝ} (hxy : x ≠ y) (hx₁ : x ∈ ℓ₁) (hy₁ : y ∈ ℓ₁)
    (hx₂ : x ∈ ℓ₂) (hy₂ : y ∈ ℓ₂) : ℓ₁ = ℓ₂ := by
  have hdir_span : Module.finrank ℝ
      (line[ℝ, x, y] : AffineSubspace ℝ (Fin d → ℝ)).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair_rev,
      finrank_span_singleton (vsub_ne_zero.mpr (Ne.symm hxy))]
  have eq_of (ℓ : AffineSubspace ℝ (Fin d → ℝ)) (hd : Module.finrank ℝ ℓ.direction = 1)
      (hx : x ∈ ℓ) (hy : y ∈ ℓ) : (line[ℝ, x, y] : AffineSubspace ℝ (Fin d → ℝ)) = ℓ :=
    AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
      (Submodule.eq_of_le_of_finrank_le
        (AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem hx hy))
        (by rw [hd, hdir_span]))
      ⟨x, left_mem_affineSpan_pair ℝ x y⟩ (affineSpan_pair_le_of_mem_of_mem hx hy)
  exact (eq_of ℓ₁ h₁ hx₁ hy₁).symm.trans (eq_of ℓ₂ h₂ hx₂ hy₂)

/-- The set of pairwise intersection points of `L` has cardinality at most `L.card ^ 2`. -/
theorem card_intersectionPoints_le_sq {L : Finset (AffineSubspace ℝ (Fin 3 → ℝ))}
    (hL : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1) :
    (intersectionPoints L).card ≤ L.card ^ 2 := by
  classical
  let pick : AffineSubspace ℝ (Fin 3 → ℝ) × AffineSubspace ℝ (Fin 3 → ℝ) →
      Finset (Fin 3 → ℝ) := fun p ↦
    if h : p.1 ≠ p.2 ∧ ((p.1 : Set (Fin 3 → ℝ)) ∩ p.2).Nonempty then {h.2.choose} else ∅
  have hsub : intersectionPoints L ⊆ L.offDiag.biUnion pick := by
    intro x hx
    have hdeg : 2 ≤ lineDegree L x := (mem_intersectionPoints_iff hL).mp hx
    rw [lineDegree_def] at hdeg
    obtain ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, hne⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (L.filter fun ℓ ↦ x ∈ ℓ).card)
    obtain ⟨hℓ₁L, hx₁⟩ := Finset.mem_filter.mp hℓ₁
    obtain ⟨hℓ₂L, hx₂⟩ := Finset.mem_filter.mp hℓ₂
    refine Finset.mem_biUnion.mpr ⟨(ℓ₁, ℓ₂), Finset.mem_offDiag.mpr ⟨hℓ₁L, hℓ₂L, hne⟩, ?_⟩
    have hcond : ℓ₁ ≠ ℓ₂ ∧ ((ℓ₁ : Set (Fin 3 → ℝ)) ∩ ℓ₂).Nonempty := ⟨hne, ⟨x, hx₁, hx₂⟩⟩
    dsimp only [pick]
    split_ifs
    · rw [Finset.mem_singleton]
      by_contra hxne
      exact hne (eq_of_two_mem_finrank_one (hL ℓ₁ hℓ₁L) (hL ℓ₂ hℓ₂L) hxne
        hx₁ hcond.2.choose_spec.1 hx₂ hcond.2.choose_spec.2)
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  have hterm : ∑ p ∈ L.offDiag, (pick p).card ≤ L.offDiag.card := by
    calc ∑ p ∈ L.offDiag, (pick p).card
        ≤ ∑ _p ∈ L.offDiag, 1 := Finset.sum_le_sum fun p _ ↦ by
          dsimp [pick]; split_ifs <;> simp
      _ = L.offDiag.card := by simp
  refine hterm.trans ?_
  rw [Finset.offDiag_card]
  exact (Nat.sub_le (L.card * L.card) L.card).trans_eq (sq L.card).symm

/-- Dual Kővári–Sós–Turán bound: if `k ≥ 2 √|L|` and every point of `S` lies on at least `k`
lines of `L`, then `|S| ≤ 2 |L| / k`. -/
theorem dual_kst_finset_le {L : Finset (AffineSubspace ℝ (Fin 3 → ℝ))}
    (hL : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1)
    {S : Finset (Fin 3 → ℝ)} {k : ℝ} (hk_pos : 0 < k)
    (hdeg : ∀ x ∈ S, k ≤ (lineDegree L x : ℝ))
    (hk_sq : 2 * Real.sqrt (L.card : ℝ) ≤ k) :
    (S.card : ℝ) ≤ 2 * (L.card : ℝ) / k := by
  classical
  let d : AffineSubspace ℝ (Fin 3 → ℝ) → ℕ := fun ℓ ↦ (S.filter fun x ↦ x ∈ ℓ).card
  have hsum_eq : ∑ ℓ ∈ L, d ℓ = ∑ x ∈ S, (L.filter fun ℓ ↦ x ∈ ℓ).card := by
    simp only [d, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
  have hI_lb : k * (S.card : ℝ) ≤ ((∑ ℓ ∈ L, d ℓ : ℕ) : ℝ) := by
    calc k * (S.card : ℝ) = ∑ _x ∈ S, k := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ S, ((L.filter fun ℓ ↦ x ∈ ℓ).card : ℝ) :=
          Finset.sum_le_sum fun x hx ↦ by
            have := hdeg x hx; rwa [lineDegree_def] at this
      _ = ((∑ x ∈ S, (L.filter fun ℓ ↦ x ∈ ℓ).card : ℕ) : ℝ) := by
          push_cast; rfl
      _ = ((∑ ℓ ∈ L, d ℓ : ℕ) : ℝ) := by rw [hsum_eq]
  let pickPair : AffineSubspace ℝ (Fin 3 → ℝ) → Finset ((Fin 3 → ℝ) × (Fin 3 → ℝ)) := fun ℓ ↦
    S.offDiag.filter fun xy ↦ xy.1 ∈ ℓ ∧ xy.2 ∈ ℓ
  have hdisj : (L : Set (AffineSubspace ℝ (Fin 3 → ℝ))).PairwiseDisjoint pickPair := by
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro xy h1 h2
    obtain ⟨hxy_off, hx1, hy1⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, hx2, hy2⟩ := Finset.mem_filter.mp h2
    exact hne (eq_of_two_mem_finrank_one (hL ℓ₁ hℓ₁) (hL ℓ₂ hℓ₂)
      (Finset.mem_offDiag.mp hxy_off).2.2 hx1 hy1 hx2 hy2)
  have hbi_sub : L.biUnion pickPair ⊆ S.offDiag :=
    Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _
  have hpair_sum : ∑ ℓ ∈ L, d ℓ * (d ℓ - 1) ≤ S.card * S.card := by
    have hcard_eq (ℓ : AffineSubspace ℝ (Fin 3 → ℝ)) : (pickPair ℓ).card = d ℓ * (d ℓ - 1) := by
      have heq : pickPair ℓ = (S.filter fun x ↦ x ∈ ℓ).offDiag := by
        ext xy
        simp only [pickPair, Finset.mem_filter, Finset.mem_offDiag]
        tauto
      rw [heq, Finset.offDiag_card, ← Nat.mul_sub_one]
    calc ∑ ℓ ∈ L, d ℓ * (d ℓ - 1) = ∑ ℓ ∈ L, (pickPair ℓ).card :=
          Finset.sum_congr rfl fun ℓ _ ↦ (hcard_eq ℓ).symm
      _ = (L.biUnion pickPair).card := (Finset.card_biUnion hdisj).symm
      _ ≤ S.offDiag.card := Finset.card_le_card hbi_sub
      _ ≤ S.card * S.card := by rw [Finset.offDiag_card]; exact Nat.sub_le _ _
  let I : ℝ := ((∑ ℓ ∈ L, d ℓ : ℕ) : ℝ)
  have hCS : I ^ 2 ≤ (L.card : ℝ) * ∑ ℓ ∈ L, (d ℓ : ℝ) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := L) (f := fun ℓ ↦ (d ℓ : ℝ))
    simpa [I] using this
  have hsq_eq : ∑ ℓ ∈ L, (d ℓ : ℝ) ^ 2 =
      ((∑ ℓ ∈ L, d ℓ * (d ℓ - 1) : ℕ) : ℝ) + I := by
    push_cast [I]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rcases d ℓ with _ | m
    · simp
    · simp only [Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one]; ring
  have hpair_r : ((∑ ℓ ∈ L, d ℓ * (d ℓ - 1) : ℕ) : ℝ) ≤ (S.card : ℝ) ^ 2 := by
    have : ((∑ ℓ ∈ L, d ℓ * (d ℓ - 1) : ℕ) : ℝ) ≤ ((S.card * S.card : ℕ) : ℝ) := by
      exact_mod_cast hpair_sum
    simpa [sq] using this
  have hI_sq : I ^ 2 ≤ (L.card : ℝ) * ((S.card : ℝ) ^ 2 + I) := by
    calc I ^ 2 ≤ (L.card : ℝ) * ∑ ℓ ∈ L, (d ℓ : ℝ) ^ 2 := hCS
      _ = (L.card : ℝ) * (((∑ ℓ ∈ L, d ℓ * (d ℓ - 1) : ℕ) : ℝ) + I) := by rw [hsq_eq]
      _ ≤ (L.card : ℝ) * ((S.card : ℝ) ^ 2 + I) := by gcongr
  by_cases hI2 : I ≤ 2 * (L.card : ℝ)
  · have hks : (S.card : ℝ) * k ≤ 2 * (L.card : ℝ) := by linarith
    exact (le_div_iff₀ hk_pos).mpr hks
  · have h2L_lt : 2 * (L.card : ℝ) < I := lt_of_not_ge hI2
    have hI_pos : 0 < I := lt_of_le_of_lt (by positivity) h2L_lt
    have hhalf : (L.card : ℝ) * I < (1 / 2 : ℝ) * I ^ 2 := by nlinarith
    have hlt_S : I ^ 2 < 2 * (L.card : ℝ) * (S.card : ℝ) ^ 2 := by nlinarith
    have h4L : 4 * (L.card : ℝ) ≤ k ^ 2 := by
      have hsq : (2 * Real.sqrt (L.card : ℝ)) ^ 2 ≤ k ^ 2 :=
        pow_le_pow_left₀ (by positivity) hk_sq 2
      have hrt : (Real.sqrt (L.card : ℝ)) ^ 2 = (L.card : ℝ) :=
        Real.sq_sqrt (Nat.cast_nonneg _)
      nlinarith
    have hks2 : (k * (S.card : ℝ)) ^ 2 ≤ I ^ 2 :=
      pow_le_pow_left₀ (by positivity) hI_lb 2
    have hbad : 4 * (L.card : ℝ) * (S.card : ℝ) ^ 2 ≤ k ^ 2 * (S.card : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right h4L (sq_nonneg _)
    nlinarith

/-- Double-counting bound: if every point of `S` has degree `≥ t ≥ 1` in `L'` and every line
in `L'` contains at most `B_line` points of `S`, then `|S| ≤ |L'| * B_line / t`. -/
theorem card_pts_le_of_line_inter_le
    (S : Finset (Fin 3 → ℝ)) (L' : Finset (AffineSubspace ℝ (Fin 3 → ℝ)))
    {t B_line : ℕ} (ht : 1 ≤ t) (hdeg : ∀ x ∈ S, t ≤ lineDegree L' x)
    (hline : ∀ ℓ ∈ L', ∀ [DecidablePred fun x : Fin 3 → ℝ ↦ x ∈ ℓ],
      (S.filter fun x ↦ x ∈ ℓ).card ≤ B_line) :
    (S.card : ℝ) ≤ (L'.card : ℝ) * (B_line : ℝ) / (t : ℝ) := by
  classical
  have h1 : t * S.card ≤ ∑ x ∈ S, (L'.filter fun ℓ ↦ x ∈ ℓ).card := by
    calc t * S.card = ∑ _x ∈ S, t := by simp [mul_comm]
      _ ≤ ∑ x ∈ S, (L'.filter fun ℓ ↦ x ∈ ℓ).card := Finset.sum_le_sum fun x hx ↦ by
          have := hdeg x hx; rwa [lineDegree_def] at this
  have hswap : ∑ x ∈ S, (L'.filter fun ℓ ↦ x ∈ ℓ).card =
      ∑ ℓ ∈ L', (S.filter fun x ↦ x ∈ ℓ).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  have h2 : ∑ ℓ ∈ L', (S.filter fun x ↦ x ∈ ℓ).card ≤ L'.card * B_line := by
    calc ∑ ℓ ∈ L', (S.filter fun x ↦ x ∈ ℓ).card
        ≤ ∑ _ℓ ∈ L', B_line := Finset.sum_le_sum fun ℓ hℓ ↦ hline ℓ hℓ
      _ = L'.card * B_line := by simp
  have hnat : S.card * t ≤ L'.card * B_line := by linarith
  have hreal : (S.card : ℝ) * (t : ℝ) ≤ (L'.card : ℝ) * (B_line : ℝ) := by
    exact_mod_cast hnat
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  exact (le_div_iff₀ ht_pos).mpr hreal

/-! ### 2. Smooth-Surface Rich-Point Bounds -/

private lemma sum_sq_le_sq_sum_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    omega

/-- At a smooth zero `x` of `∏ Q ∈ Fs, Q`, at most one factor in `Fs` vanishes at `x`. -/
theorem eq_of_eval_zero_of_smooth
    {Fs : Finset (MvPolynomial (Fin 3) ℝ)} (x : Fin 3 → ℝ)
    (hsmooth : ∃ i : Fin 3, eval x (pderiv i (∏ Q ∈ Fs, Q)) ≠ 0)
    {P₁ P₂ : MvPolynomial (Fin 3) ℝ} (hP₁ : P₁ ∈ Fs) (hP₂ : P₂ ∈ Fs)
    (hx₁ : eval x P₁ = 0) (hx₂ : eval x P₂ = 0) : P₁ = P₂ := by
  classical
  by_contra hne
  obtain ⟨i₀, hi₀⟩ := hsmooth
  have hprod : ∏ Q ∈ Fs, Q = P₁ * (P₂ * ∏ Q ∈ (Fs.erase P₁).erase P₂, Q) :=
    (Finset.mul_prod_erase Fs id hP₁).symm.trans (congrArg (P₁ * ·)
      (Finset.mul_prod_erase (Fs.erase P₁) id (Finset.mem_erase.mpr ⟨Ne.symm hne, hP₂⟩)).symm)
  apply hi₀
  rw [hprod, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul]
  simp only [map_add, map_mul, hx₁, hx₂, zero_mul, mul_zero, add_zero]

/-- Rich-point bound for lines lying on an irreducible quadric surface `{y | eval y P = 0}`
under the doubly-ruled constraint. -/
theorem card_quadric_richPoints_le
    {P : MvPolynomial (Fin 3) ℝ} (hP : Irreducible P) (hdeg : P.totalDegree = 2)
    {L L_P : Finset (AffineSubspace ℝ (Fin 3 → ℝ))} (hL_sub : L_P ⊆ L)
    (hL_lines : ∀ ℓ ∈ L_P, Module.finrank ℝ ℓ.direction = 1)
    (hL_zero : ∀ ℓ ∈ L_P, (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y P = 0})
    {M : ℕ}
    (hDR : ∀ (Q : MvPolynomial (Fin 3) ℝ), Irreducible Q → Q.totalDegree = 2 →
      (¬ ∃ v : Fin 3 → ℝ, v ≠ 0 ∧
        ∀ ℓ ∈ linesInZeroLocus Q, ℓ.direction = Submodule.span ℝ {v}) →
      (∃ ℱ₁ ℱ₂ : Set (AffineSubspace ℝ (Fin 3 → ℝ)),
        (∀ ℓ ∈ linesInZeroLocus Q, ℓ ∈ ℱ₁ ∨ ℓ ∈ ℱ₂) ∧
        (∀ ℓ ∈ ℱ₁, Module.finrank ℝ ℓ.direction = 1) ∧
        (∀ ℓ ∈ ℱ₂, Module.finrank ℝ ℓ.direction = 1) ∧
        (∀ ℓ₁ ∈ ℱ₁, ∀ ℓ₂ ∈ ℱ₁, ℓ₁ ≠ ℓ₂ → Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂) ∧
        (∀ ℓ₁ ∈ ℱ₂, ∀ ℓ₂ ∈ ℱ₂, ℓ₁ ≠ ℓ₂ → Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂)) →
      ∀ [DecidablePred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
        (ℓ : Set (Fin 3 → ℝ)) ⊆ {y : Fin 3 → ℝ | eval y Q = 0}],
      (L.filter fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
        (ℓ : Set (Fin 3 → ℝ)) ⊆ {y : Fin 3 → ℝ | eval y Q = 0}).card ≤ M)
    {k' : ℕ} (hk' : 2 ≤ k') :
    richPointCount L_P k' ≤ 1 + (if 3 ≤ k' then 0 else M * L_P.card) := by
  classical
  have hmemZ : ∀ ℓ ∈ L_P, ℓ ∈ linesInZeroLocus P := fun ℓ hℓ ↦
    (mem_linesInZeroLocus_iff P ℓ).mpr ⟨hL_lines ℓ hℓ, hL_zero ℓ hℓ⟩
  have hrc_par :
      (∃ v : Fin 3 → ℝ, v ≠ 0 ∧ ∀ ℓ ∈ linesInZeroLocus P, ℓ.direction = Submodule.span ℝ {v}) →
        richPointCount L_P k' = 0 := by
    rintro ⟨v, _, hdir⟩
    rw [richPointCount_def, Finset.card_eq_zero]; ext x
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro _ _ hdeg'
    rw [lineDegree_def] at hdeg'
    obtain ⟨ℓ₁, h₁, ℓ₂, h₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 <
      (L_P.filter fun ℓ ↦ x ∈ ℓ).card)
    obtain ⟨hℓ₁, hx₁⟩ := Finset.mem_filter.mp h₁
    obtain ⟨hℓ₂, hx₂⟩ := Finset.mem_filter.mp h₂
    have heq_dir : ℓ₁.direction = ℓ₂.direction :=
      (hdir ℓ₁ (hmemZ ℓ₁ hℓ₁)).trans (hdir ℓ₂ (hmemZ ℓ₂ hℓ₂)).symm
    apply hne; ext y
    rw [← vsub_left_mem_direction_iff_mem hx₁, ← vsub_left_mem_direction_iff_mem hx₂, heq_dir]
  rcases quadric_lines_classification hP hdeg with ⟨hfin, hnc⟩ | hpar |
      ⟨p₀, hp₀⟩ | ⟨ℱ₁, ℱ₂, hcov, hd1, hd2, hdj1, hdj2⟩
  · have hcard : L_P.card ≤ 1 := by
      rw [← Set.ncard_coe_finset]
      exact (Set.ncard_le_ncard hmemZ hfin).trans hnc
    have hrc0 : richPointCount L_P k' = 0 := by
      rw [richPointCount_def, Finset.card_eq_zero]; ext x
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ _ hdeg'
      rw [lineDegree_def] at hdeg'
      have := Finset.card_filter_le L_P (fun ℓ ↦ x ∈ ℓ); omega
    omega
  · have hrc0 : richPointCount L_P k' = 0 := hrc_par hpar
    omega
  · have hsub : (intersectionPoints L_P).filter (fun x ↦ 2 ≤ k' ∧ k' ≤ lineDegree L_P x) ⊆
        {p₀} := by
      intro x hx
      rw [Finset.mem_singleton]
      have hdegx := (Finset.mem_filter.mp hx).2.2
      rw [lineDegree_def] at hdegx
      obtain ⟨ℓ₁, h₁, ℓ₂, h₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 <
        (L_P.filter fun ℓ ↦ x ∈ ℓ).card)
      obtain ⟨hℓ₁, hx₁⟩ := Finset.mem_filter.mp h₁
      obtain ⟨hℓ₂, hx₂⟩ := Finset.mem_filter.mp h₂
      by_contra hxne
      exact hne (eq_of_two_mem_finrank_one (hL_lines ℓ₁ hℓ₁) (hL_lines ℓ₂ hℓ₂) hxne
        hx₁ (hp₀ ℓ₁ (hmemZ ℓ₁ hℓ₁)) hx₂ (hp₀ ℓ₂ (hmemZ ℓ₂ hℓ₂)))
    rw [richPointCount_def]
    exact (Finset.card_le_card hsub).trans (by simp)
  · by_cases hpar : ∃ v : Fin 3 → ℝ, v ≠ 0 ∧
        ∀ ℓ ∈ linesInZeroLocus P, ℓ.direction = Submodule.span ℝ {v}
    · have hrc0 : richPointCount L_P k' = 0 := hrc_par hpar
      omega
    · have hLP_M : L_P.card ≤ M := by
        have hsub : L_P ⊆ L.filter fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
            (ℓ : Set (Fin 3 → ℝ)) ⊆ {y : Fin 3 → ℝ | eval y P = 0} :=
          fun ℓ hℓ ↦ Finset.mem_filter.mpr ⟨hL_sub hℓ, hL_zero ℓ hℓ⟩
        have hM := hDR P hP hdeg hpar ⟨ℱ₁, ℱ₂, hcov, hd1, hd2, hdj1, hdj2⟩
        exact (Finset.card_le_card hsub).trans hM
      have hdeg_le2 (x : Fin 3 → ℝ) : lineDegree L_P x ≤ 2 := by
        rw [lineDegree_def]
        let Fx := L_P.filter fun ℓ ↦ x ∈ ℓ
        have hFx_cov : Fx ⊆ Fx.filter (· ∈ ℱ₁) ∪ Fx.filter (· ∈ ℱ₂) := fun ℓ hℓ ↦ by
          obtain ⟨hℓP, _⟩ := Finset.mem_filter.mp hℓ
          rcases hcov ℓ (hmemZ ℓ hℓP) with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hℓ, h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hℓ, h2⟩)
        have hF1 : (Fx.filter (· ∈ ℱ₁)).card ≤ 1 := by
          by_contra hgt
          obtain ⟨ℓ₁, h₁, ℓ₂, h₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 <
            (Fx.filter (· ∈ ℱ₁)).card)
          obtain ⟨h1Fx, h1F⟩ := Finset.mem_filter.mp h₁
          obtain ⟨h2Fx, h2F⟩ := Finset.mem_filter.mp h₂
          exact Set.not_disjoint_iff.mpr
            ⟨x, (Finset.mem_filter.mp h1Fx).2, (Finset.mem_filter.mp h2Fx).2⟩
            (hdj1 ℓ₁ h1F ℓ₂ h2F hne)
        have hF2 : (Fx.filter (· ∈ ℱ₂)).card ≤ 1 := by
          by_contra hgt
          obtain ⟨ℓ₁, h₁, ℓ₂, h₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 <
            (Fx.filter (· ∈ ℱ₂)).card)
          obtain ⟨h1Fx, h1F⟩ := Finset.mem_filter.mp h₁
          obtain ⟨h2Fx, h2F⟩ := Finset.mem_filter.mp h₂
          exact Set.not_disjoint_iff.mpr
            ⟨x, (Finset.mem_filter.mp h1Fx).2, (Finset.mem_filter.mp h2Fx).2⟩
            (hdj2 ℓ₁ h1F ℓ₂ h2F hne)
        exact (Finset.card_le_card hFx_cov).trans ((Finset.card_union_le _ _).trans (by omega))
      by_cases hk3 : 3 ≤ k'
      · have hrc0 : richPointCount L_P k' = 0 := by
          rw [richPointCount_def, Finset.card_eq_zero]; ext x
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro _ _ hk_le
          have := hdeg_le2 x; omega
        simp [hk3, hrc0]
      · have hrc_sq : richPointCount L_P k' ≤ L_P.card ^ 2 := by
          rw [richPointCount_def]
          exact (Finset.card_filter_le _ _).trans (card_intersectionPoints_le_sq hL_lines)
        have hsq_le : L_P.card ^ 2 ≤ M * L_P.card := by
          rw [sq]; exact Nat.mul_le_mul_right _ hLP_M
        simp only [hk3, ↓reduceIte]; omega

/-- Higher-degree two-line locus extraction across irreducible factors `P ∈ Fs` with `3 ≤ deg P`,
producing `L_two ⊆ L_sm` of cardinality at most `10 D²`. -/
theorem exists_smooth_high_deg_decomposition
    {D : ℕ} {Fs : Finset (MvPolynomial (Fin 3) ℝ)}
    (hFs_irr : ∀ P ∈ Fs, Irreducible P ∧ 1 ≤ P.totalDegree)
    (hdeg_sum : (∑ P ∈ Fs, P.totalDegree) ≤ D)
    {L_sm : Finset (AffineSubspace ℝ (Fin 3 → ℝ))}
    (hL_sm_lines : ∀ ℓ ∈ L_sm, Module.finrank ℝ ℓ.direction = 1)
    (L_P : MvPolynomial (Fin 3) ℝ → Finset (AffineSubspace ℝ (Fin 3 → ℝ)))
    (hL_P_sub : ∀ P ∈ Fs, L_P P ⊆ L_sm)
    (hL_P_zero : ∀ P ∈ Fs, ∀ ℓ ∈ L_P P, (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y P = 0}) :
    ∃ (L_two : Finset (AffineSubspace ℝ (Fin 3 → ℝ)))
      (R_of : MvPolynomial (Fin 3) ℝ → MvPolynomial (Fin 3) ℝ),
      L_two ⊆ L_sm ∧ L_two.card ≤ 10 * D ^ 2 ∧
      (∀ ℓ ∈ L_two, ∃ P ∈ Fs, 3 ≤ P.totalDegree ∧ ℓ ∈ L_P P) ∧
      ∀ P ∈ Fs, 3 ≤ P.totalDegree →
        (R_of P).totalDegree ≤ 10 * D ∧
        (∀ x : Fin 3 → ℝ, eval x P = 0 →
          (∃ i : Fin 3, eval x (pderiv i P) ≠ 0) →
          (∃ ℓ₁ ∈ linesInZeroLocus P, ∃ ℓ₂ ∈ linesInZeroLocus P,
            ℓ₁ ≠ ℓ₂ ∧ x ∈ ℓ₁ ∧ x ∈ ℓ₂) →
          eval x (R_of P) = 0) ∧
        (∀ ℓ ∈ L_P P, ℓ ∉ L_two → ¬ ((ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y (R_of P) = 0})) := by
  classical
  let Fs_hi := Fs.filter fun P ↦ 3 ≤ P.totalDegree
  have hex : ∀ P ∈ Fs_hi,
      ∃ R : MvPolynomial (Fin 3) ℝ, ¬ (P ∣ R) ∧ R.totalDegree ≤ 10 * P.totalDegree ∧
      (∀ x : Fin 3 → ℝ, eval x P = 0 →
        (∃ i : Fin 3, eval x (pderiv i P) ≠ 0) →
        (∃ ℓ₁ ∈ linesInZeroLocus P, ∃ ℓ₂ ∈ linesInZeroLocus P,
          ℓ₁ ≠ ℓ₂ ∧ x ∈ ℓ₁ ∧ x ∈ ℓ₂) →
        eval x R = 0) ∧
      {ℓ ∈ linesInZeroLocus P | (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y R = 0}}.Finite ∧
      {ℓ ∈ linesInZeroLocus P | (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y R = 0}}.ncard ≤
        10 * P.totalDegree ^ 2 := by
    intro P hP
    have hPm := Finset.mem_filter.mp hP
    obtain ⟨R, hndvd, hRdeg, hR_two, hfin, hnc, _⟩ :=
      ncard_linesInZeroLocus_twoLines_locus_le (hFs_irr P hPm.1).1 hPm.2
    exact ⟨R, hndvd, hRdeg, hR_two, hfin, hnc⟩
  choose R_raw hR_ndvd hR_deg hR_two hR_fin hR_nc using hex
  let R_of : MvPolynomial (Fin 3) ℝ → MvPolynomial (Fin 3) ℝ := fun P ↦
    if h : P ∈ Fs_hi then R_raw P h else 0
  let L_in : MvPolynomial (Fin 3) ℝ → Finset (AffineSubspace ℝ (Fin 3 → ℝ)) := fun P ↦
    (L_P P).filter fun ℓ ↦ (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y (R_of P) = 0}
  let L_two := Fs_hi.biUnion L_in
  have hL_two_sub : L_two ⊆ L_sm := Finset.biUnion_subset.mpr fun P hP ↦
    (Finset.filter_subset _ _).trans (hL_P_sub P (Finset.mem_filter.mp hP).1)
  have hL_in_card : ∀ P ∈ Fs_hi, (L_in P).card ≤ 10 * P.totalDegree ^ 2 := by
    intro P hP
    have hPm := (Finset.mem_filter.mp hP).1
    have hsub : ((L_in P : Finset (AffineSubspace ℝ (Fin 3 → ℝ))) :
        Set (AffineSubspace ℝ (Fin 3 → ℝ))) ⊆
        {ℓ ∈ linesInZeroLocus P | (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y (R_raw P hP) = 0}} := by
      intro ℓ hℓ
      obtain ⟨hℓP, hℓR⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hℓ)
      refine ⟨(mem_linesInZeroLocus_iff P ℓ).mpr
        ⟨hL_sm_lines ℓ (hL_P_sub P hPm hℓP), hL_P_zero P hPm ℓ hℓP⟩, ?_⟩
      simpa [R_of, hP] using hℓR
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard hsub (hR_fin P hP)).trans (hR_nc P hP)
  have hL_two_card : L_two.card ≤ 10 * D ^ 2 := by
    calc L_two.card ≤ ∑ P ∈ Fs_hi, (L_in P).card := Finset.card_biUnion_le
      _ ≤ ∑ P ∈ Fs_hi, 10 * P.totalDegree ^ 2 := Finset.sum_le_sum hL_in_card
      _ = 10 * ∑ P ∈ Fs_hi, P.totalDegree ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ 10 * (∑ P ∈ Fs_hi, P.totalDegree) ^ 2 :=
          Nat.mul_le_mul_left 10 (sum_sq_le_sq_sum_nat Fs_hi fun P ↦ P.totalDegree)
      _ ≤ 10 * D ^ 2 := by
          refine Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left ?_ 2)
          exact (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hdeg_sum
  have hL_two_ex : ∀ ℓ ∈ L_two, ∃ P ∈ Fs, 3 ≤ P.totalDegree ∧ ℓ ∈ L_P P := by
    intro ℓ hℓ
    obtain ⟨P, hPhi, hℓin⟩ := Finset.mem_biUnion.mp hℓ
    obtain ⟨hP, h3⟩ := Finset.mem_filter.mp hPhi
    exact ⟨P, hP, h3, (Finset.mem_filter.mp hℓin).1⟩
  refine ⟨L_two, R_of, hL_two_sub, hL_two_card, hL_two_ex, fun P hP hdeg3 ↦ ?_⟩
  have hPhi : P ∈ Fs_hi := Finset.mem_filter.mpr ⟨hP, hdeg3⟩
  have hPD : P.totalDegree ≤ D :=
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hP).trans hdeg_sum
  have hRd : (R_of P).totalDegree ≤ 10 * P.totalDegree := by
    simpa [R_of, hPhi] using hR_deg P hPhi
  refine ⟨by omega, fun x hx hxgrad htwo ↦ ?_, fun ℓ hℓP hℓ_n hsub ↦ ?_⟩
  · simpa [R_of, hPhi] using hR_two P hPhi x hx hxgrad htwo
  · exact hℓ_n (Finset.mem_biUnion.mpr ⟨P, hPhi, Finset.mem_filter.mpr ⟨hℓP, hsub⟩⟩)

/-- Combined smooth-point rich-point bound over all irreducible factors of `Q_sf` outside
`L_sing ∪ L_two`. -/
theorem card_smooth_nonbad_richPoints_le
    {C_ST : ℝ} (hC_ST_pos : 0 < C_ST)
    (hST : ∀ (H : AffineSubspace ℝ (Fin 3 → ℝ)), Module.finrank ℝ H.direction = 2 →
      ∀ (L_H : Finset (AffineSubspace ℝ (Fin 3 → ℝ))),
        (∀ ℓ ∈ L_H, Module.finrank ℝ ℓ.direction = 1 ∧ ℓ ≤ H) →
        ∀ k : ℕ, 2 ≤ k →
          (richPointCount L_H k : ℝ) ≤
            C_ST * ((L_H.card : ℝ) ^ 2 / (k : ℝ) ^ 3 + (L_H.card : ℝ) / (k : ℝ)))
    {D M k₂ : ℕ} (hk₂ : 2 ≤ k₂)
    {L L_good : Finset (AffineSubspace ℝ (Fin 3 → ℝ))}
    (hL_lines : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1)
    (hL_good_sub : L_good ⊆ L)
    (hplane : ∀ (H : AffineSubspace ℝ (Fin 3 → ℝ)), Module.finrank ℝ H.direction = 2 →
      ∀ [DecidablePred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦ ℓ ≤ H],
        (L.filter fun ℓ ↦ ℓ ≤ H).card ≤ M)
    (hDR : ∀ (Q : MvPolynomial (Fin 3) ℝ), Irreducible Q → Q.totalDegree = 2 →
      (¬ ∃ v : Fin 3 → ℝ, v ≠ 0 ∧
        ∀ ℓ ∈ linesInZeroLocus Q, ℓ.direction = Submodule.span ℝ {v}) →
      (∃ ℱ₁ ℱ₂ : Set (AffineSubspace ℝ (Fin 3 → ℝ)),
        (∀ ℓ ∈ linesInZeroLocus Q, ℓ ∈ ℱ₁ ∨ ℓ ∈ ℱ₂) ∧
        (∀ ℓ ∈ ℱ₁, Module.finrank ℝ ℓ.direction = 1) ∧
        (∀ ℓ ∈ ℱ₂, Module.finrank ℝ ℓ.direction = 1) ∧
        (∀ ℓ₁ ∈ ℱ₁, ∀ ℓ₂ ∈ ℱ₁, ℓ₁ ≠ ℓ₂ → Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂) ∧
        (∀ ℓ₁ ∈ ℱ₂, ∀ ℓ₂ ∈ ℱ₂, ℓ₁ ≠ ℓ₂ → Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂)) →
      ∀ [DecidablePred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
        (ℓ : Set (Fin 3 → ℝ)) ⊆ {y : Fin 3 → ℝ | eval y Q = 0}],
      (L.filter fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
        (ℓ : Set (Fin 3 → ℝ)) ⊆ {y : Fin 3 → ℝ | eval y Q = 0}).card ≤ M)
    {Fs : Finset (MvPolynomial (Fin 3) ℝ)}
    (hFs_irr : ∀ P ∈ Fs, Irreducible P ∧ 1 ≤ P.totalDegree)
    (hdeg_sum : (∑ P ∈ Fs, P.totalDegree) ≤ D)
    {Q_sf : MvPolynomial (Fin 3) ℝ} (hQ_prod : Q_sf = ∏ P ∈ Fs, P)
    (hL_good_alg : ∀ ℓ ∈ L_good, (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y Q_sf = 0})
    (hL_good_nsing : ∀ ℓ ∈ L_good,
      ¬ ((ℓ : Set (Fin 3 → ℝ)) ⊆
        {y | eval y Q_sf = 0 ∧ ∀ i : Fin 3, eval y (pderiv i Q_sf) = 0}))
    (R_of : MvPolynomial (Fin 3) ℝ → MvPolynomial (Fin 3) ℝ)
    (hR_two : ∀ P ∈ Fs, 3 ≤ P.totalDegree →
      ∀ x : Fin 3 → ℝ, eval x P = 0 → (∃ i : Fin 3, eval x (pderiv i P) ≠ 0) →
      (∃ ℓ₁ ∈ linesInZeroLocus P, ∃ ℓ₂ ∈ linesInZeroLocus P,
        ℓ₁ ≠ ℓ₂ ∧ x ∈ ℓ₁ ∧ x ∈ ℓ₂) →
      eval x (R_of P) = 0)
    (hR_out : ∀ P ∈ Fs, 3 ≤ P.totalDegree →
      (R_of P).totalDegree ≤ 10 * D ∧
      ∀ ℓ ∈ L_good, (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y P = 0} →
      ¬ ((ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y (R_of P) = 0}))
    {S_sm : Finset (Fin 3 → ℝ)}
    (hS_sm : ∀ x ∈ S_sm, eval x Q_sf = 0 ∧
      (∃ i : Fin 3, eval x (pderiv i Q_sf) ≠ 0) ∧ k₂ ≤ lineDegree L_good x) :
    (S_sm.card : ℝ) ≤
      C_ST * ((M : ℝ) * (L.card : ℝ) / (k₂ : ℝ) ^ 3 + (L.card : ℝ) / (k₂ : ℝ)) +
      (D : ℝ) + (if 3 ≤ k₂ then 0 else (M : ℝ) * (L.card : ℝ)) +
      10 * (L.card : ℝ) * (D : ℝ) / (k₂ : ℝ) := by
  classical
  have hsmooth_Qsf : ∀ x : Fin 3 → ℝ, eval x Q_sf = 0 →
      (∃ i : Fin 3, eval x (pderiv i Q_sf) ≠ 0) →
      ∃! P ∈ Fs, eval x P = 0 ∧ (∃ i : Fin 3, eval x (pderiv i P) ≠ 0) := by
    intro x hxQ ⟨i₀, hi₀⟩
    have hxQ' : eval x (∏ P ∈ Fs, P) = 0 := hQ_prod ▸ hxQ
    rw [map_prod, Finset.prod_eq_zero_iff] at hxQ'
    obtain ⟨P, hP_mem, hxP⟩ := hxQ'
    have hprod_P : Q_sf = P * ∏ P' ∈ Fs.erase P, P' :=
      hQ_prod.trans (Finset.mul_prod_erase Fs id hP_mem).symm
    have hpderiv_eq : pderiv i₀ Q_sf =
        pderiv i₀ P * (∏ P' ∈ Fs.erase P, P') + P * pderiv i₀ (∏ P' ∈ Fs.erase P, P') := by
      rw [hprod_P, MvPolynomial.pderiv_mul]
    have hx_deriv_P : eval x (pderiv i₀ P) ≠ 0 := fun h0 ↦ hi₀ <| by
      rw [hpderiv_eq, map_add, map_mul, map_mul, h0, hxP, zero_mul, zero_mul, add_zero]
    refine ⟨P, ⟨hP_mem, hxP, i₀, hx_deriv_P⟩, fun P' ⟨hP'_mem, hxP', _⟩ ↦ ?_⟩
    have hxgrad' : ∃ i : Fin 3, eval x (pderiv i (∏ Q ∈ Fs, Q)) ≠ 0 := ⟨i₀, hQ_prod ▸ hi₀⟩
    exact eq_of_eval_zero_of_smooth x hxgrad' hP'_mem hP_mem hxP' hxP
  have hfactor : ∀ ℓ : AffineSubspace ℝ (Fin 3 → ℝ), Module.finrank ℝ ℓ.direction = 1 →
      (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y Q_sf = 0} →
      ∃ P ∈ Fs, (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y P = 0} := by
    intro ℓ hℓ hsub
    by_contra! hnot
    have hfin_u : (⋃ P ∈ Fs, ((ℓ : Set (Fin 3 → ℝ)) ∩ {y | eval y P = 0})).Finite :=
      Fs.finite_toSet.biUnion fun P hP ↦ (ncard_line_inter_zeroLocus_le hℓ (hnot P hP)).1
    have hℓ_sub_u : (ℓ : Set (Fin 3 → ℝ)) ⊆
        ⋃ P ∈ Fs, ((ℓ : Set (Fin 3 → ℝ)) ∩ {y | eval y P = 0}) := by
      intro y hy
      have hyQ : eval y (∏ P ∈ Fs, P) = 0 := hQ_prod ▸ hsub hy
      rw [map_prod, Finset.prod_eq_zero_iff] at hyQ
      obtain ⟨P, hP, hyP⟩ := hyQ
      exact Set.mem_biUnion hP ⟨hy, hyP⟩
    have hℓ_fin : (ℓ : Set (Fin 3 → ℝ)).Finite := hfin_u.subset hℓ_sub_u
    obtain ⟨x, v, _, _, hv, hline⟩ := exists_point_dir_of_finrank_one hℓ
    have hinj : Function.Injective (fun t : ℝ ↦ fun i ↦ x i + t * v i) := fun t₁ t₂ h ↦ by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      have := congrFun h i
      have ht : (t₁ - t₂) * v i = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right hi)
    have himg : Set.Infinite (Set.range fun t : ℝ ↦ fun i ↦ x i + t * v i) :=
      Set.infinite_range_of_injective hinj
    exact himg (hℓ_fin.subset fun y ⟨t, ht⟩ ↦ ht ▸ (hline _).mpr ⟨t, rfl⟩)
  let L_P : MvPolynomial (Fin 3) ℝ → Finset (AffineSubspace ℝ (Fin 3 → ℝ)) := fun P ↦
    L_good.filter fun ℓ ↦ (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y P = 0}
  have hL_P_disj : (Fs : Set (MvPolynomial (Fin 3) ℝ)).PairwiseDisjoint L_P := by
    intro P₁ hP₁ P₂ hP₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ℓ hℓ₁ hℓ₂
    obtain ⟨hℓg, hℓZ₁⟩ := Finset.mem_filter.mp hℓ₁
    have hℓZ₂ := (Finset.mem_filter.mp hℓ₂).2
    have hns := hL_good_nsing ℓ hℓg
    simp only [Set.subset_def, Set.mem_ofPred_eq, not_forall] at hns
    obtain ⟨y, hyℓ, hnot⟩ := hns
    have hysmooth : ∃ i : Fin 3, eval y (pderiv i (∏ Q ∈ Fs, Q)) ≠ 0 := by
      rw [← hQ_prod]
      by_contra! hall
      exact hnot ⟨hL_good_alg ℓ hℓg hyℓ, hall⟩
    exact hne (eq_of_eval_zero_of_smooth y hysmooth hP₁ hP₂ (hℓZ₁ hyℓ) (hℓZ₂ hyℓ))
  have hL_P_sum : ∑ P ∈ Fs, (L_P P).card ≤ L.card := by
    calc ∑ P ∈ Fs, (L_P P).card
        = (Fs.biUnion L_P).card := (Finset.card_biUnion hL_P_disj).symm
      _ ≤ L_good.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦
          Finset.filter_subset _ _)
      _ ≤ L.card := Finset.card_le_card hL_good_sub
  let S_P : MvPolynomial (Fin 3) ℝ → Finset (Fin 3 → ℝ) := fun P ↦
    S_sm.filter fun x ↦ eval x P = 0
  have hS_cov : S_sm ⊆ Fs.biUnion S_P := fun x hx ↦ by
    obtain ⟨hxQ, hxgrad, _⟩ := hS_sm x hx
    obtain ⟨P, ⟨hP, hxP, _⟩, _⟩ := hsmooth_Qsf x hxQ hxgrad
    exact Finset.mem_biUnion.mpr ⟨P, hP, Finset.mem_filter.mpr ⟨hx, hxP⟩⟩
  have hS_card_le : S_sm.card ≤ ∑ P ∈ Fs, (S_P P).card :=
    (Finset.card_le_card hS_cov).trans Finset.card_biUnion_le
  have hk₂_pos : (0 : ℝ) < (k₂ : ℝ) := by exact_mod_cast (by omega : 0 < k₂)
  have hterm : ∀ P ∈ Fs, ((S_P P).card : ℝ) ≤
      C_ST * ((M : ℝ) * ((L_P P).card : ℝ) / (k₂ : ℝ) ^ 3 + ((L_P P).card : ℝ) / (k₂ : ℝ)) +
      1 + (if 3 ≤ k₂ then 0 else (M : ℝ) * ((L_P P).card : ℝ)) +
      10 * ((L_P P).card : ℝ) * (D : ℝ) / (k₂ : ℝ) := by
    intro P hP
    obtain ⟨hP_irr, hP_deg⟩ := hFs_irr P hP
    have hL_P_lines : ∀ ℓ ∈ L_P P, Module.finrank ℝ ℓ.direction = 1 :=
      fun ℓ hℓ ↦ hL_lines ℓ (hL_good_sub (Finset.mem_filter.mp hℓ).1)
    have hL_P_zero : ∀ ℓ ∈ L_P P, (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y P = 0} :=
      fun ℓ hℓ ↦ (Finset.mem_filter.mp hℓ).2
    have hS_deg : ∀ x ∈ S_P P, k₂ ≤ lineDegree (L_P P) x := by
      intro x hx
      obtain ⟨hxS, hxP⟩ := Finset.mem_filter.mp hx
      obtain ⟨_, hxgrad, hxdeg⟩ := hS_sm x hxS
      have hxgrad' : ∃ i : Fin 3, eval x (pderiv i (∏ Q ∈ Fs, Q)) ≠ 0 := by
        rwa [← hQ_prod]
      have hsub_f : L_good.filter (fun ℓ ↦ x ∈ ℓ) ⊆ (L_P P).filter (fun ℓ ↦ x ∈ ℓ) := by
        intro ℓ hℓ
        obtain ⟨hℓg, hxℓ⟩ := Finset.mem_filter.mp hℓ
        obtain ⟨P', hP', hℓZ'⟩ := hfactor ℓ (hL_lines ℓ (hL_good_sub hℓg)) (hL_good_alg ℓ hℓg)
        have heq : P' = P :=
          eq_of_eval_zero_of_smooth x hxgrad' hP' hP (hℓZ' hxℓ) hxP
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hℓg, heq ▸ hℓZ'⟩, hxℓ⟩
      rw [lineDegree_def] at hxdeg ⊢
      exact hxdeg.trans (Finset.card_le_card hsub_f)
    have hS_rich : (S_P P).card ≤ richPointCount (L_P P) k₂ := by
      rw [richPointCount_def]
      refine Finset.card_le_card fun x hx ↦ ?_
      have hxdeg := hS_deg x hx
      exact Finset.mem_filter.mpr
        ⟨(mem_intersectionPoints_iff hL_P_lines).mpr (hk₂.trans hxdeg), hk₂, hxdeg⟩
    have hterm_extra_nn :
        0 ≤ C_ST * ((M : ℝ) * ((L_P P).card : ℝ) / (k₂ : ℝ) ^ 3 +
          ((L_P P).card : ℝ) / (k₂ : ℝ)) ∧
        0 ≤ (1 : ℝ) + (if 3 ≤ k₂ then (0 : ℝ) else (M : ℝ) * ((L_P P).card : ℝ)) ∧
        0 ≤ 10 * ((L_P P).card : ℝ) * (D : ℝ) / (k₂ : ℝ) := by
      refine ⟨by positivity, ?_, by positivity⟩
      split_ifs <;> positivity
    rcases (by omega : P.totalDegree = 1 ∨ P.totalDegree = 2 ∨ 3 ≤ P.totalDegree) with
        h1 | h2 | h3
    · obtain ⟨H, hH_dim, hHZ⟩ := exists_plane_eq_zeroLocus_of_totalDegree_eq_one h1
      have hL_H : ∀ ℓ ∈ L_P P, Module.finrank ℝ ℓ.direction = 1 ∧ ℓ ≤ H := fun ℓ hℓ ↦
        ⟨hL_P_lines ℓ hℓ, fun y hy ↦ by
          change y ∈ (H : Set (Fin 3 → ℝ)); rw [hHZ]; exact hL_P_zero ℓ hℓ hy⟩
      have hLP_M : (L_P P).card ≤ M := by
        have hsub : L_P P ⊆ L.filter fun ℓ ↦ ℓ ≤ H := fun ℓ hℓ ↦
          Finset.mem_filter.mpr ⟨hL_good_sub (Finset.mem_filter.mp hℓ).1, (hL_H ℓ hℓ).2⟩
        exact (Finset.card_le_card hsub).trans (hplane H hH_dim)
      have hST_P := (Nat.cast_le.mpr hS_rich).trans (hST H hH_dim (L_P P) hL_H k₂ hk₂)
      have hLP_M_r : ((L_P P).card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hLP_M
      have hsq_le : ((L_P P).card : ℝ) ^ 2 / (k₂ : ℝ) ^ 3 ≤
          (M : ℝ) * ((L_P P).card : ℝ) / (k₂ : ℝ) ^ 3 := by
        rw [sq]; gcongr
      have h1_le : ((S_P P).card : ℝ) ≤ C_ST *
          ((M : ℝ) * ((L_P P).card : ℝ) / (k₂ : ℝ) ^ 3 + ((L_P P).card : ℝ) / (k₂ : ℝ)) :=
        hST_P.trans (mul_le_mul_of_nonneg_left (add_le_add hsq_le le_rfl) hC_ST_pos.le)
      linarith [hterm_extra_nn.2.1, hterm_extra_nn.2.2]
    · have hq := card_quadric_richPoints_le hP_irr h2
        ((Finset.filter_subset _ _).trans hL_good_sub) hL_P_lines hL_P_zero hDR hk₂
      have h1_le : ((S_P P).card : ℝ) ≤
          1 + (if 3 ≤ k₂ then (0 : ℝ) else (M : ℝ) * ((L_P P).card : ℝ)) := by
        have hcast : ((S_P P).card : ℝ) ≤
            ((1 + (if 3 ≤ k₂ then 0 else M * (L_P P).card) : ℕ) : ℝ) := by
          exact_mod_cast hS_rich.trans hq
        refine hcast.trans_eq ?_
        split_ifs <;> simp
      linarith [hterm_extra_nn.1, hterm_extra_nn.2.2]
    · have hSP_R : ∀ x ∈ S_P P, eval x (R_of P) = 0 := by
        intro x hx
        obtain ⟨hxS, hxP⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxQ, hxgrad, _⟩ := hS_sm x hxS
        obtain ⟨P₀, ⟨hP₀, hxP₀, hxgradP₀⟩, _⟩ := hsmooth_Qsf x hxQ hxgrad
        have hxgrad' : ∃ i : Fin 3, eval x (pderiv i (∏ Q ∈ Fs, Q)) ≠ 0 := by
          rwa [← hQ_prod]
        have heq : P₀ = P := eq_of_eval_zero_of_smooth x hxgrad' hP₀ hP hxP₀ hxP
        have hxgradP : ∃ i : Fin 3, eval x (pderiv i P) ≠ 0 := heq ▸ hxgradP₀
        have hxdeg := hS_deg x hx
        rw [lineDegree_def] at hxdeg
        obtain ⟨ℓ₁, h₁, ℓ₂, h₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 <
          ((L_P P).filter fun ℓ ↦ x ∈ ℓ).card)
        obtain ⟨hℓ₁, hx₁⟩ := Finset.mem_filter.mp h₁
        obtain ⟨hℓ₂, hx₂⟩ := Finset.mem_filter.mp h₂
        exact hR_two P hP h3 x hxP hxgradP
          ⟨ℓ₁, (mem_linesInZeroLocus_iff P ℓ₁).mpr ⟨hL_P_lines ℓ₁ hℓ₁, hL_P_zero ℓ₁ hℓ₁⟩,
           ℓ₂, (mem_linesInZeroLocus_iff P ℓ₂).mpr ⟨hL_P_lines ℓ₂ hℓ₂, hL_P_zero ℓ₂ hℓ₂⟩,
           hne, hx₁, hx₂⟩
      have hline_le : ∀ ℓ ∈ L_P P, ∀ [DecidablePred fun x : Fin 3 → ℝ ↦ x ∈ ℓ],
          ((S_P P).filter fun x ↦ x ∈ ℓ).card ≤ 10 * D := by
        intro ℓ hℓ _
        obtain ⟨hℓg, hℓZ⟩ := Finset.mem_filter.mp hℓ
        obtain ⟨hRdeg, hRnot⟩ := hR_out P hP h3
        exact (card_line_inter_finset_le (hL_P_lines ℓ hℓ) (hRnot ℓ hℓg hℓZ)
          (S_P P) hSP_R).trans hRdeg
      have hhi := card_pts_le_of_line_inter_le (S_P P) (L_P P) (by omega : 1 ≤ k₂) hS_deg hline_le
      have hhi' : ((S_P P).card : ℝ) ≤ 10 * ((L_P P).card : ℝ) * (D : ℝ) / (k₂ : ℝ) := by
        simpa [Nat.cast_mul, Nat.cast_ofNat, mul_assoc, mul_left_comm, mul_comm] using hhi
      linarith [hterm_extra_nn.1, hterm_extra_nn.2.1]
  have hFs_card : (Fs.card : ℝ) ≤ (D : ℝ) := by
    have hnat : Fs.card ≤ D := calc Fs.card = ∑ _P ∈ Fs, 1 := by simp
      _ ≤ ∑ P ∈ Fs, P.totalDegree := Finset.sum_le_sum fun P hP ↦ (hFs_irr P hP).2
      _ ≤ D := hdeg_sum
    exact_mod_cast hnat
  have hL_P_sum_r : ∑ P ∈ Fs, ((L_P P).card : ℝ) ≤ (L.card : ℝ) := by
    exact_mod_cast hL_P_sum
  let SL := ∑ P ∈ Fs, ((L_P P).card : ℝ)
  have hsum_id : ∑ P ∈ Fs, (C_ST * ((M : ℝ) * ((L_P P).card : ℝ) / (k₂ : ℝ) ^ 3 +
        ((L_P P).card : ℝ) / (k₂ : ℝ)) +
        1 + (if 3 ≤ k₂ then (0 : ℝ) else (M : ℝ) * ((L_P P).card : ℝ)) +
        10 * ((L_P P).card : ℝ) * (D : ℝ) / (k₂ : ℝ)) =
      C_ST * ((M : ℝ) * SL / (k₂ : ℝ) ^ 3 + SL / (k₂ : ℝ)) +
        (Fs.card : ℝ) + (if 3 ≤ k₂ then (0 : ℝ) else (M : ℝ) * SL) +
        10 * SL * (D : ℝ) / (k₂ : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hs1 : ∑ P ∈ Fs, C_ST * ((M : ℝ) * ((L_P P).card : ℝ) / (k₂ : ℝ) ^ 3 +
        ((L_P P).card : ℝ) / (k₂ : ℝ)) =
        C_ST * ((M : ℝ) * SL / (k₂ : ℝ) ^ 3 + SL / (k₂ : ℝ)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      congr 1; simp only [mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div, SL]
    have hs2 : ∑ _P ∈ Fs, (1 : ℝ) = (Fs.card : ℝ) := by simp
    have hs3 : ∑ P ∈ Fs, (if 3 ≤ k₂ then (0 : ℝ) else (M : ℝ) * ((L_P P).card : ℝ)) =
        if 3 ≤ k₂ then 0 else (M : ℝ) * SL := by
      split_ifs with h
      · simp
      · simp only [← Finset.mul_sum, SL]
    have hs4 : ∑ P ∈ Fs, 10 * ((L_P P).card : ℝ) * (D : ℝ) / (k₂ : ℝ) =
        10 * SL * (D : ℝ) / (k₂ : ℝ) := by
      simp only [← Finset.sum_div, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, SL]
    rw [hs1, hs2, hs3, hs4]
  calc (S_sm.card : ℝ) ≤ ∑ P ∈ Fs, ((S_P P).card : ℝ) := by exact_mod_cast hS_card_le
    _ ≤ ∑ P ∈ Fs, (C_ST * ((M : ℝ) * ((L_P P).card : ℝ) / (k₂ : ℝ) ^ 3 +
          ((L_P P).card : ℝ) / (k₂ : ℝ)) +
          1 + (if 3 ≤ k₂ then (0 : ℝ) else (M : ℝ) * ((L_P P).card : ℝ)) +
          10 * ((L_P P).card : ℝ) * (D : ℝ) / (k₂ : ℝ)) := Finset.sum_le_sum hterm
    _ = C_ST * ((M : ℝ) * SL / (k₂ : ℝ) ^ 3 + SL / (k₂ : ℝ)) +
          (Fs.card : ℝ) + (if 3 ≤ k₂ then (0 : ℝ) else (M : ℝ) * SL) +
          10 * SL * (D : ℝ) / (k₂ : ℝ) := hsum_id
    _ ≤ C_ST * ((M : ℝ) * (L.card : ℝ) / (k₂ : ℝ) ^ 3 + (L.card : ℝ) / (k₂ : ℝ)) +
          (D : ℝ) + (if 3 ≤ k₂ then 0 else (M : ℝ) * (L.card : ℝ)) +
          10 * (L.card : ℝ) * (D : ℝ) / (k₂ : ℝ) := by
        have hSL_le : SL ≤ (L.card : ℝ) := hL_P_sum_r
        have hSL_nn : 0 ≤ SL := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
        split_ifs <;> gcongr

/-! ### 3. Partition-Cell Incidence Bounds -/

private lemma regime_large_k_cells_le_aux
    {C₁_pt : ℝ} (hC₁ : 1 ≤ C₁_pt)
    {L : Finset (AffineSubspace ℝ (Fin 3 → ℝ))}
    (hL : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1)
    {k : ℕ} (hk : 2 ≤ k)
    {S_cells : Finset (Fin 3 → ℝ)} (hS : ∀ x ∈ S_cells, k ≤ lineDegree L x)
    {D : ℕ} (hD : 1 ≤ D) (hD_lb : 4 * Real.sqrt (C₁_pt * (L.card : ℝ)) / (k : ℝ) ≤ (D : ℝ))
    {Q : MvPolynomial (Fin 3) ℝ} (hQ_deg : Q.totalDegree ≤ D)
    (hS_Q : ∀ x ∈ S_cells, eval x Q ≠ 0)
    {B_pt : ℝ} (hB_nn : 0 ≤ B_pt)
    (hcell_pt : ∀ c : ConnectedComponents {y : Fin 3 → ℝ | eval y Q ≠ 0},
      let _ := Classical.decPred fun p : Fin 3 → ℝ ↦
        ∃ hp : eval p Q ≠ 0, ConnectedComponents.mk ⟨p, hp⟩ = c
      ((S_cells.filter fun p ↦ ∃ hp : eval p Q ≠ 0,
        ConnectedComponents.mk ⟨p, hp⟩ = c).card : ℝ) ≤ C₁_pt * B_pt / (D : ℝ) ^ 3) :
    (S_cells.card : ℝ) ≤ 4 * (D : ℝ) * (L.card : ℝ) / (k : ℝ) + (1 / 2 : ℝ) * B_pt := by
  classical
  let U := {y : Fin 3 → ℝ | eval y Q ≠ 0}
  have _ : Finite (ConnectedComponents U) :=
    PaperLib.MvPolynomial.finite_connectedComponents_eval_ne_zero Q
  let _ : Fintype (ConnectedComponents U) := Fintype.ofFinite (ConnectedComponents U)
  let S_c : ConnectedComponents U → Finset (Fin 3 → ℝ) := fun c ↦
    S_cells.filter fun p ↦ ∃ hp : eval p Q ≠ 0, ConnectedComponents.mk ⟨p, hp⟩ = c
  let L_c : ConnectedComponents U → Finset (AffineSubspace ℝ (Fin 3 → ℝ)) := fun c ↦
    L.filter fun ℓ ↦ ∃ y ∈ ℓ, ∃ hy : eval y Q ≠ 0, ConnectedComponents.mk ⟨y, hy⟩ = c
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (ConnectedComponents U)) S_c := by
    intro c₁ _ c₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact hne ((Finset.mem_filter.mp hp₁).2.choose_spec.symm.trans
      (Finset.mem_filter.mp hp₂).2.choose_spec)
  have hbi : (Finset.univ : Finset (ConnectedComponents U)).biUnion S_c = S_cells := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S_c, Finset.mem_filter]
    exact ⟨fun ⟨_, hpS, _⟩ ↦ hpS, fun hpS ↦
      ⟨ConnectedComponents.mk ⟨p, hS_Q p hpS⟩, hpS, hS_Q p hpS, rfl⟩⟩
  have hS_sum : (S_cells.card : ℝ) = ∑ c : ConnectedComponents U, ((S_c c).card : ℝ) := by
    have hnat : S_cells.card = ∑ c : ConnectedComponents U, (S_c c).card := by
      rw [← hbi, Finset.card_biUnion hdisj]
    exact_mod_cast hnat
  have hL_sum : ∑ c : ConnectedComponents U, ((L_c c).card : ℝ) ≤
      2 * (D : ℝ) * (L.card : ℝ) := by
    have hnat : ∑ c : ConnectedComponents U, (L_c c).card ≤ (D + 1) * L.card := by
      have hswap : ∑ c : ConnectedComponents U, (L_c c).card =
          ∑ ℓ ∈ L, (Finset.univ.filter fun c : ConnectedComponents U ↦
            ∃ y ∈ ℓ, ∃ hy : eval y Q ≠ 0, ConnectedComponents.mk ⟨y, hy⟩ = c).card := by
        simp only [L_c, Finset.card_eq_sum_ones, Finset.sum_filter]
        exact Finset.sum_comm
      rw [hswap]
      calc ∑ ℓ ∈ L, (Finset.univ.filter fun c : ConnectedComponents U ↦
              ∃ y ∈ ℓ, ∃ hy : eval y Q ≠ 0, ConnectedComponents.mk ⟨y, hy⟩ = c).card
          ≤ ∑ _ℓ ∈ L, (D + 1) := Finset.sum_le_sum fun ℓ hℓ ↦
              card_connectedComponents_hit_by_line_le hQ_deg (hL ℓ hℓ)
        _ = (D + 1) * L.card := by simp [mul_comm]
    have hreal : ∑ c : ConnectedComponents U, ((L_c c).card : ℝ) ≤
        ((D : ℝ) + 1) * (L.card : ℝ) := by
      exact_mod_cast hnat
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    nlinarith
  let C_light := (Finset.univ : Finset (ConnectedComponents U)).filter fun c ↦
    2 * Real.sqrt ((L_c c).card : ℝ) ≤ (k : ℝ)
  let C_heavy := (Finset.univ : Finset (ConnectedComponents U)) \ C_light
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlight : ∑ c ∈ C_light, ((S_c c).card : ℝ) ≤
      4 * (D : ℝ) * (L.card : ℝ) / (k : ℝ) := by
    have hcell (c : ConnectedComponents U) (hc : c ∈ C_light) :
        ((S_c c).card : ℝ) ≤ 2 * ((L_c c).card : ℝ) / (k : ℝ) := by
      refine dual_kst_finset_le (fun ℓ hℓ ↦ hL ℓ (Finset.mem_filter.mp hℓ).1) hk_pos
        (fun x hx ↦ ?_) (Finset.mem_filter.mp hc).2
      obtain ⟨hxS, hxQ, hxc⟩ := Finset.mem_filter.mp hx
      have hdeg := hS x hxS
      have hsub : L.filter (fun ℓ ↦ x ∈ ℓ) ⊆ (L_c c).filter (fun ℓ ↦ x ∈ ℓ) := fun ℓ hℓ ↦ by
        obtain ⟨hℓL, hxℓ⟩ := Finset.mem_filter.mp hℓ
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hℓL, x, hxℓ, hxQ, hxc⟩, hxℓ⟩
      rw [lineDegree_def] at hdeg ⊢
      exact_mod_cast hdeg.trans (Finset.card_le_card hsub)
    calc ∑ c ∈ C_light, ((S_c c).card : ℝ)
        ≤ ∑ c ∈ C_light, (2 * ((L_c c).card : ℝ) / (k : ℝ)) := Finset.sum_le_sum hcell
      _ ≤ ∑ c : ConnectedComponents U, (2 * ((L_c c).card : ℝ) / (k : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
      _ = 2 / (k : ℝ) * ∑ c : ConnectedComponents U, ((L_c c).card : ℝ) := by
          simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]; ring
      _ ≤ 2 / (k : ℝ) * (2 * (D : ℝ) * (L.card : ℝ)) := by gcongr
      _ = 4 * (D : ℝ) * (L.card : ℝ) / (k : ℝ) := by ring
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hDk_sq : 16 * C₁_pt * (L.card : ℝ) ≤ (D : ℝ) ^ 2 * (k : ℝ) ^ 2 := by
    have hmul : 4 * Real.sqrt (C₁_pt * (L.card : ℝ)) ≤ (D : ℝ) * (k : ℝ) :=
      (div_le_iff₀ hk_pos).mp hD_lb
    have hsq := pow_le_pow_left₀ (by positivity) hmul 2
    have hrt : (Real.sqrt (C₁_pt * (L.card : ℝ))) ^ 2 = C₁_pt * (L.card : ℝ) :=
      Real.sq_sqrt (by positivity)
    calc 16 * C₁_pt * (L.card : ℝ) = (4 * Real.sqrt (C₁_pt * (L.card : ℝ))) ^ 2 := by
          rw [mul_pow, hrt]; ring
      _ ≤ ((D : ℝ) * (k : ℝ)) ^ 2 := hsq
      _ = (D : ℝ) ^ 2 * (k : ℝ) ^ 2 := by ring
  have hheavy : ∑ c ∈ C_heavy, ((S_c c).card : ℝ) ≤ (1 / 2 : ℝ) * B_pt := by
    have hcell (c : ConnectedComponents U) (hc : c ∈ C_heavy) :
        ((S_c c).card : ℝ) ≤ (4 * C₁_pt * B_pt / ((D : ℝ) ^ 3 * (k : ℝ) ^ 2)) *
          ((L_c c).card : ℝ) := by
      have hgt : (k : ℝ) < 2 * Real.sqrt ((L_c c).card : ℝ) := by
        by_contra hle
        exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ c,
          le_of_not_gt hle⟩)
      have hsq : (k : ℝ) ^ 2 ≤ 4 * ((L_c c).card : ℝ) := by
        have h1 := pow_le_pow_left₀ hk_pos.le hgt.le 2
        have hrt : (Real.sqrt ((L_c c).card : ℝ)) ^ 2 = ((L_c c).card : ℝ) :=
          Real.sq_sqrt (Nat.cast_nonneg _)
        linarith [show (2 * Real.sqrt ((L_c c).card : ℝ)) ^ 2 =
          4 * (Real.sqrt ((L_c c).card : ℝ)) ^ 2 by ring]
      have h1_le : 1 ≤ 4 * ((L_c c).card : ℝ) / (k : ℝ) ^ 2 :=
        (one_le_div (pow_pos hk_pos 2)).mpr hsq
      have hpt : ((S_c c).card : ℝ) ≤ C₁_pt * B_pt / (D : ℝ) ^ 3 := by
        simpa [S_c] using hcell_pt c
      calc ((S_c c).card : ℝ) ≤ (C₁_pt * B_pt / (D : ℝ) ^ 3) * 1 := by linarith
        _ ≤ (C₁_pt * B_pt / (D : ℝ) ^ 3) * (4 * ((L_c c).card : ℝ) / (k : ℝ) ^ 2) := by
            exact mul_le_mul_of_nonneg_left h1_le (by positivity)
        _ = (4 * C₁_pt * B_pt / ((D : ℝ) ^ 3 * (k : ℝ) ^ 2)) * ((L_c c).card : ℝ) := by ring
    calc ∑ c ∈ C_heavy, ((S_c c).card : ℝ)
        ≤ ∑ c ∈ C_heavy, (4 * C₁_pt * B_pt / ((D : ℝ) ^ 3 * (k : ℝ) ^ 2)) *
            ((L_c c).card : ℝ) := Finset.sum_le_sum hcell
      _ ≤ ∑ c : ConnectedComponents U,
            (4 * C₁_pt * B_pt / ((D : ℝ) ^ 3 * (k : ℝ) ^ 2)) * ((L_c c).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset) fun _ _ _ ↦ by positivity
      _ = (4 * C₁_pt * B_pt / ((D : ℝ) ^ 3 * (k : ℝ) ^ 2)) *
            ∑ c : ConnectedComponents U, ((L_c c).card : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (4 * C₁_pt * B_pt / ((D : ℝ) ^ 3 * (k : ℝ) ^ 2)) *
            (2 * (D : ℝ) * (L.card : ℝ)) := by gcongr
      _ = (8 * C₁_pt * (L.card : ℝ) / ((D : ℝ) ^ 2 * (k : ℝ) ^ 2)) * B_pt := by
          field_simp; ring
      _ ≤ (1 / 2 : ℝ) * B_pt := by
          refine mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr ?_) hB_nn
          linarith
  have hsplit : ∑ c : ConnectedComponents U, ((S_c c).card : ℝ) =
      ∑ c ∈ C_light, ((S_c c).card : ℝ) + ∑ c ∈ C_heavy, ((S_c c).card : ℝ) := by
    have hsub_light : C_light ⊆ Finset.univ := Finset.filter_subset _ _
    rw [← Finset.sum_sdiff hsub_light, add_comm]
  linarith

/-- Cell bound for point polynomial partitioning in `ℝ³` (`k` large regime). -/
theorem regime_large_k_cells_le
    {C₁_pt : ℝ} (hC₁ : 1 ≤ C₁_pt)
    {L : Finset (AffineSubspace ℝ (Fin 3 → ℝ))}
    (hL : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1)
    {k : ℕ} (hk : 2 ≤ k)
    {S_cells : Finset (Fin 3 → ℝ)} (hS : ∀ x ∈ S_cells, k ≤ lineDegree L x)
    {D : ℕ} (hD : 1 ≤ D) (hD_lb : 4 * Real.sqrt (C₁_pt * (L.card : ℝ)) / (k : ℝ) ≤ (D : ℝ))
    {Q : MvPolynomial (Fin 3) ℝ} (hQ_deg : Q.totalDegree ≤ D)
    (hS_Q : ∀ x ∈ S_cells, eval x Q ≠ 0)
    (hcell_pt : ∀ c : ConnectedComponents {y : Fin 3 → ℝ | eval y Q ≠ 0},
      let _ := Classical.decPred fun p : Fin 3 → ℝ ↦
        ∃ hp : eval p Q ≠ 0, ConnectedComponents.mk ⟨p, hp⟩ = c
      ((S_cells.filter fun p ↦ ∃ hp : eval p Q ≠ 0,
        ConnectedComponents.mk ⟨p, hp⟩ = c).card : ℝ) ≤ C₁_pt * (S_cells.card : ℝ) / (D : ℝ) ^ 3) :
    (S_cells.card : ℝ) ≤ 8 * (D : ℝ) * (L.card : ℝ) / (k : ℝ) := by
  have h1 := regime_large_k_cells_le_aux hC₁ hL hk hS hD hD_lb hQ_deg hS_Q
    (Nat.cast_nonneg _) hcell_pt
  linarith [show 2 * (4 * (D : ℝ) * (L.card : ℝ) / (k : ℝ)) =
    8 * (D : ℝ) * (L.card : ℝ) / (k : ℝ) by ring]

/-- Cell bound for point polynomial partitioning in `ℝ³` when cell cardinalities are bounded
in terms of a superset `S ⊇ S_cells`. -/
theorem regime_large_k_cells_le_total
    {C₁_pt : ℝ} (hC₁ : 1 ≤ C₁_pt)
    {L : Finset (AffineSubspace ℝ (Fin 3 → ℝ))}
    (hL : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1)
    {k : ℕ} (hk : 2 ≤ k)
    {S S_cells : Finset (Fin 3 → ℝ)} (hS_sub : S_cells ⊆ S)
    (hS : ∀ x ∈ S_cells, k ≤ lineDegree L x)
    {D : ℕ} (hD : 1 ≤ D) (hD_lb : 4 * Real.sqrt (C₁_pt * (L.card : ℝ)) / (k : ℝ) ≤ (D : ℝ))
    {Q : MvPolynomial (Fin 3) ℝ} (hQ_deg : Q.totalDegree ≤ D)
    (hS_Q : ∀ x ∈ S_cells, eval x Q ≠ 0)
    (hcell_pt : ∀ c : ConnectedComponents {y : Fin 3 → ℝ | eval y Q ≠ 0},
      let _ := Classical.decPred fun p : Fin 3 → ℝ ↦
        ∃ hp : eval p Q ≠ 0, ConnectedComponents.mk ⟨p, hp⟩ = c
      ((S.filter fun p ↦ ∃ hp : eval p Q ≠ 0,
        ConnectedComponents.mk ⟨p, hp⟩ = c).card : ℝ) ≤ C₁_pt * (S.card : ℝ) / (D : ℝ) ^ 3) :
    (S_cells.card : ℝ) ≤ 4 * (D : ℝ) * (L.card : ℝ) / (k : ℝ) + (1 / 2 : ℝ) * (S.card : ℝ) := by
  refine regime_large_k_cells_le_aux hC₁ hL hk hS hD hD_lb hQ_deg hS_Q
    (Nat.cast_nonneg _) fun c ↦ ?_
  let _ := Classical.decPred fun p : Fin 3 → ℝ ↦
    ∃ hp : eval p Q ≠ 0, ConnectedComponents.mk ⟨p, hp⟩ = c
  have hle : ((S_cells.filter fun p ↦ ∃ hp : eval p Q ≠ 0,
      ConnectedComponents.mk ⟨p, hp⟩ = c).card : ℝ) ≤
      ((S.filter fun p ↦ ∃ hp : eval p Q ≠ 0,
        ConnectedComponents.mk ⟨p, hp⟩ = c).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hS_sub)
  exact hle.trans (hcell_pt c)

/-- Cell bound for line polynomial partitioning in `ℝ³` (`k` small regime). -/
theorem regime_small_k_cells_le
    {C₁_ln : ℝ}
    {L : Finset (AffineSubspace ℝ (Fin 3 → ℝ))}
    (hL : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1)
    {k : ℕ} (hk : 2 ≤ k)
    {S_cells : Finset (Fin 3 → ℝ)} (hS : ∀ x ∈ S_cells, k ≤ lineDegree L x)
    {D : ℕ} (hD : 1 ≤ D)
    {Q : MvPolynomial (Fin 3) ℝ} (hS_Q : ∀ x ∈ S_cells, eval x Q ≠ 0)
    (hcomp : Nat.card (ConnectedComponents {y : Fin 3 → ℝ | eval y Q ≠ 0}) ≤ 54 * D ^ 3)
    (hcell_ln : ∀ c : ConnectedComponents {y : Fin 3 → ℝ | eval y Q ≠ 0},
      let _ := Classical.decPred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
        ∃ y ∈ ℓ, ∃ hy : eval y Q ≠ 0, ConnectedComponents.mk ⟨y, hy⟩ = c
      ((L.filter fun ℓ ↦ ∃ y ∈ ℓ, ∃ hy : eval y Q ≠ 0,
        ConnectedComponents.mk ⟨y, hy⟩ = c).card : ℝ) ≤ C₁_ln * (L.card : ℝ) / (D : ℝ) ^ 2) :
    (S_cells.card : ℝ) ≤ 54 * C₁_ln ^ 2 * (L.card : ℝ) ^ 2 / (D : ℝ) := by
  classical
  let U := {y : Fin 3 → ℝ | eval y Q ≠ 0}
  have _ : Finite (ConnectedComponents U) :=
    PaperLib.MvPolynomial.finite_connectedComponents_eval_ne_zero Q
  let _ : Fintype (ConnectedComponents U) := Fintype.ofFinite (ConnectedComponents U)
  let S_c : ConnectedComponents U → Finset (Fin 3 → ℝ) := fun c ↦
    S_cells.filter fun p ↦ ∃ hp : eval p Q ≠ 0, ConnectedComponents.mk ⟨p, hp⟩ = c
  let L_c : ConnectedComponents U → Finset (AffineSubspace ℝ (Fin 3 → ℝ)) := fun c ↦
    L.filter fun ℓ ↦ ∃ y ∈ ℓ, ∃ hy : eval y Q ≠ 0, ConnectedComponents.mk ⟨y, hy⟩ = c
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (ConnectedComponents U)) S_c := by
    intro c₁ _ c₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact hne ((Finset.mem_filter.mp hp₁).2.choose_spec.symm.trans
      (Finset.mem_filter.mp hp₂).2.choose_spec)
  have hbi : (Finset.univ : Finset (ConnectedComponents U)).biUnion S_c = S_cells := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S_c, Finset.mem_filter]
    exact ⟨fun ⟨_, hpS, _⟩ ↦ hpS, fun hpS ↦
      ⟨ConnectedComponents.mk ⟨p, hS_Q p hpS⟩, hpS, hS_Q p hpS, rfl⟩⟩
  have hS_sum : (S_cells.card : ℝ) = ∑ c : ConnectedComponents U, ((S_c c).card : ℝ) := by
    have hnat : S_cells.card = ∑ c : ConnectedComponents U, (S_c c).card := by
      rw [← hbi, Finset.card_biUnion hdisj]
    exact_mod_cast hnat
  have hcell (c : ConnectedComponents U) :
      ((S_c c).card : ℝ) ≤ (C₁_ln * (L.card : ℝ) / (D : ℝ) ^ 2) ^ 2 := by
    have hsub : S_c c ⊆ intersectionPoints (L_c c) := fun x hx ↦ by
      obtain ⟨hxS, hxQ, hxc⟩ := Finset.mem_filter.mp hx
      have hdeg := hS x hxS
      have hsub_L : L.filter (fun ℓ ↦ x ∈ ℓ) ⊆ (L_c c).filter (fun ℓ ↦ x ∈ ℓ) := fun ℓ hℓ ↦ by
        obtain ⟨hℓL, hxℓ⟩ := Finset.mem_filter.mp hℓ
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hℓL, x, hxℓ, hxQ, hxc⟩, hxℓ⟩
      refine (mem_intersectionPoints_iff fun ℓ hℓ ↦ hL ℓ (Finset.mem_filter.mp hℓ).1).mpr ?_
      rw [lineDegree_def] at hdeg ⊢
      exact hk.trans (hdeg.trans (Finset.card_le_card hsub_L))
    have hcard_sq : ((S_c c).card : ℝ) ≤ ((L_c c).card : ℝ) ^ 2 := by
      exact_mod_cast (Finset.card_le_card hsub).trans
        (card_intersectionPoints_le_sq fun ℓ hℓ ↦ hL ℓ (Finset.mem_filter.mp hℓ).1)
    have hLc_bd : ((L_c c).card : ℝ) ≤ C₁_ln * (L.card : ℝ) / (D : ℝ) ^ 2 := by
      simpa [L_c] using hcell_ln c
    exact hcard_sq.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hLc_bd 2)
  have hFintype : ((Fintype.card (ConnectedComponents U) : ℕ) : ℝ) ≤ 54 * (D : ℝ) ^ 3 := by
    have hnat : Fintype.card (ConnectedComponents U) ≤ 54 * D ^ 3 := by
      rwa [← Nat.card_eq_fintype_card]
    exact_mod_cast hnat
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  calc (S_cells.card : ℝ) = ∑ c : ConnectedComponents U, ((S_c c).card : ℝ) := hS_sum
    _ ≤ ∑ _c : ConnectedComponents U, (C₁_ln * (L.card : ℝ) / (D : ℝ) ^ 2) ^ 2 :=
        Finset.sum_le_sum fun c _ ↦ hcell c
    _ = ((Fintype.card (ConnectedComponents U) : ℕ) : ℝ) *
          (C₁_ln * (L.card : ℝ) / (D : ℝ) ^ 2) ^ 2 := by
        simp [Finset.sum_const]
    _ ≤ (54 * (D : ℝ) ^ 3) * (C₁_ln * (L.card : ℝ) / (D : ℝ) ^ 2) ^ 2 := by gcongr
    _ = 54 * C₁_ln ^ 2 * (L.card : ℝ) ^ 2 / (D : ℝ) := by field_simp

/-! ### 4. Shared Line-Slice Helpers and Large-`k` Incidence Step -/

/-- For any finite sets `A B`, `|A| ≤ |B| + |A \ B|`. -/
theorem card_le_add_sdiff {α : Type*} [DecidableEq α] (A B : Finset α) :
    A.card ≤ B.card + (A \ B).card :=
  (Finset.card_le_card fun x hx ↦ if h : x ∈ B then Finset.mem_union_left _ h else
    Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)).trans (Finset.card_union_le _ _)

/-- Any line `ℓ` not contained in the singular locus of `Q_sf` (`deg Q_sf ≤ D`) meets any finite
subset `S_sing` of the singular locus in at most `D` points. -/
theorem card_singular_pts_inter_line_le {Q_sf : MvPolynomial (Fin 3) ℝ} {D : ℕ}
    (hQsf_deg : Q_sf.totalDegree ≤ D) {S_sing : Finset (Fin 3 → ℝ)}
    (hS_sing : ∀ x ∈ S_sing, eval x Q_sf = 0 ∧ ∀ i : Fin 3, eval x (pderiv i Q_sf) = 0)
    {ℓ : AffineSubspace ℝ (Fin 3 → ℝ)} (hℓ_dim : Module.finrank ℝ ℓ.direction = 1)
    (hns : ¬ ((ℓ : Set (Fin 3 → ℝ)) ⊆
      {y | eval y Q_sf = 0 ∧ ∀ i : Fin 3, eval y (pderiv i Q_sf) = 0}))
    [DecidablePred fun x : Fin 3 → ℝ ↦ x ∈ ℓ] :
    (S_sing.filter fun x ↦ x ∈ ℓ).card ≤ D := by
  by_cases hℓalg : (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y Q_sf = 0}
  · simp only [Set.subset_def, Set.mem_ofPred_eq, not_forall] at hns
    obtain ⟨y, hyℓ, hnot⟩ := hns
    have hex : ∃ i₀ : Fin 3, eval y (pderiv i₀ Q_sf) ≠ 0 := by
      by_contra! hall; exact hnot ⟨hℓalg hyℓ, hall⟩
    obtain ⟨i₀, hi₀⟩ := hex
    have hnot_i : ¬ ((ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y (pderiv i₀ Q_sf) = 0}) :=
      fun hsub ↦ hi₀ (hsub hyℓ)
    exact (card_line_inter_finset_le hℓ_dim hnot_i S_sing fun x hx ↦
      (hS_sing x hx).2 i₀).trans ((MvPolynomial.totalDegree_pderiv_le i₀ Q_sf).trans
        ((Nat.sub_le _ _).trans hQsf_deg))
  · exact (card_line_inter_finset_le hℓ_dim hℓalg S_sing fun x hx ↦
      (hS_sing x hx).1).trans hQsf_deg

end PaperLib.PlanarIncidence.PolynomialPartitionCore
