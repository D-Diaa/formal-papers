module

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.Biorthogonal

import PaperLib.Analysis.Infratype.BConvex
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Bounded Biorthogonal Systems in Infinite-Dimensional Normed Spaces

This module constructs bounded biorthogonal systems in infinite-dimensional normed vector spaces
over `ℝ` or `ℂ`, and establishes uniform dual-ball normalization of biorthogonal systems with a
bounded product of primal and dual norms.

Using Mazur's finite-codimensional `ε`-orthogonality theorem
(`PaperLib.Submodule.exists_isEpsOrthogonal_of_finiteDimensional`), every infinite-dimensional
normed space `E` over `RCLike 𝕜` admits a sequence of unit vectors `(x n)` and nested
finite-codimensional subspaces `(G n)` such that `G (n + 1)` is `(1 / 2) ^ (n + 3)`-orthogonal
to the finite span of `{x 0, ..., x n}`. The resulting partial sums satisfy `‖S_m‖ ≤ 2 * ‖S_N‖`
(`m ≤ N`), which yields linear independence of `(x n)` and the coordinate bound
`‖c k‖ ≤ 4 * ‖∑ i, c i • x i‖`. Extending the bounded coordinate functionals from `span {x n}` by
the analytic Hahn--Banach theorem (`exists_extension_norm_eq`) produces a `(1, 4)`-bounded
biorthogonal system `(x, f)`.

For any biorthogonal system `(x, f)` over `RCLike 𝕜` satisfying `‖x i‖ * ‖f i‖ ≤ C` with `0 ≤ C`,
symmetric scalar rescaling produces a `(C + 1, 1)`-bounded biorthogonal system `(x', f')` whose
primal vectors all have exact norm `C + 1` (and whose dual functionals lie in the closed unit ball).

## Main declarations

- `PaperLib.NormedSpace.exists_isBoundedBiorthogonal_of_not_finiteDimensional`: every
  infinite-dimensional normed space over `ℝ` or `ℂ` admits a `(1, 4)`-bounded biorthogonal
  sequence.
- `PaperLib.NormedSpace.IsBiorthogonal.exists_isBoundedBiorthogonal_unit_dual`: any biorthogonal
  system with `‖x i‖ * ‖f i‖ ≤ C` (`0 ≤ C`) rescales to a `(C + 1, 1)`-bounded biorthogonal system
  with `‖x' i‖ = C + 1`.
-/

public section

namespace PaperLib.NormedSpace

open _root_.NormedSpace
open PaperLib
open Finset
open scoped BigOperators

private lemma exists_unit_mem_of_finiteDimensional_quot
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hinf : ¬ FiniteDimensional 𝕜 E) (G : Submodule 𝕜 E) [FiniteDimensional 𝕜 (E ⧸ G)] :
    ∃ v ∈ G, ‖v‖ = 1 := by
  have hne : G ≠ ⊥ := fun hbot ↦ hinf (Submodule.quotEquivOfEqBot G hbot).finiteDimensional
  obtain ⟨w, hwG, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  refine ⟨((‖w‖ : 𝕜)⁻¹) • w, G.smul_mem _ hwG, ?_⟩
  rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hwnorm, inv_mul_cancel₀ hwnorm.ne']

private lemma exists_epsOrthogonal_unit_sequence
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hinf : ¬ FiniteDimensional 𝕜 E) :
    ∃ (x : ℕ → E) (G : ℕ → Submodule 𝕜 E),
      (∀ n, x n ∈ G n ∧ ‖x n‖ = 1) ∧
      ∀ n, Submodule.IsEpsOrthogonal (G (n + 1))
        (Submodule.span 𝕜 (Set.range fun i : Fin (n + 1) ↦ x i)) ((1 / 2 : ℝ) ^ (n + 3)) := by
  let State := Σ (G : Submodule 𝕜 E) (Y : Submodule 𝕜 E),
    PLift (FiniteDimensional 𝕜 (E ⧸ G) ∧ FiniteDimensional 𝕜 Y)
  let pickVec (st : State) : E :=
    have : FiniteDimensional 𝕜 (E ⧸ st.1) := st.2.2.down.1
    Classical.choose (exists_unit_mem_of_finiteDimensional_quot hinf st.1)
  have hpickVec (st : State) : pickVec st ∈ st.1 ∧ ‖pickVec st‖ = 1 :=
    have : FiniteDimensional 𝕜 (E ⧸ st.1) := st.2.2.down.1
    Classical.choose_spec (exists_unit_mem_of_finiteDimensional_quot hinf st.1)
  let step (n : ℕ) (st : State) : State := by
    have hY_fin : FiniteDimensional 𝕜 st.2.1 := st.2.2.down.2
    let Y' : Submodule 𝕜 E := st.2.1 ⊔ Submodule.span 𝕜 {pickVec st}
    have hY'_fin : FiniteDimensional 𝕜 Y' := inferInstance
    let hex := Submodule.exists_isEpsOrthogonal_of_finiteDimensional
      Y' st.1 (ε := (1 / 2 : ℝ) ^ (n + 3)) (by positivity)
    exact ⟨Classical.choose hex, Y', ⟨⟨(Classical.choose_spec hex).2.2.2.1 st.2.2.down.1, hY'_fin⟩⟩⟩
  let seq : ℕ → State := Nat.rec ⟨⊤, ⊥, ⟨⟨inferInstance, inferInstance⟩⟩⟩ step
  let G : ℕ → Submodule 𝕜 E := fun n ↦ (seq n).1
  let x : ℕ → E := fun n ↦ pickVec (seq n)
  have hY_eq : ∀ n, (seq n).2.1 = Submodule.span 𝕜 (Set.range fun i : Fin n ↦ x i) := by
    intro n
    induction n with
    | zero =>
      change (⊥ : Submodule 𝕜 E) = Submodule.span 𝕜 (Set.range fun i : Fin 0 ↦ x i)
      simp
    | succ n ih =>
      change (seq n).2.1 ⊔ Submodule.span 𝕜 {x n} =
        Submodule.span 𝕜 (Set.range fun i : Fin (n + 1) ↦ x i)
      rw [ih]
      refine le_antisymm (sup_le (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_))
        (Submodule.span_le.mpr ?_)
      · rintro _ ⟨i, rfl⟩
        exact ⟨i.castSucc, rfl⟩
      · rintro _ rfl
        exact Submodule.subset_span ⟨Fin.last n, rfl⟩
      · rintro _ ⟨i, rfl⟩
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · exact Submodule.mem_sup_right (Submodule.subset_span rfl)
        · exact Submodule.mem_sup_left (Submodule.subset_span ⟨j, rfl⟩)
  refine ⟨x, G, fun n ↦ hpickVec (seq n), fun n ↦ ?_⟩
  have hY_fin : FiniteDimensional 𝕜 (seq n).2.1 := (seq n).2.2.down.2
  have hY'_fin :
      FiniteDimensional 𝕜 (((seq n).2.1 ⊔ Submodule.span 𝕜 {x n} : Submodule 𝕜 E)) :=
    inferInstance
  have hmazur := Classical.choose_spec
    (Submodule.exists_isEpsOrthogonal_of_finiteDimensional
      ((seq n).2.1 ⊔ Submodule.span 𝕜 {x n}) (seq n).1 (ε := (1 / 2 : ℝ) ^ (n + 3))
      (by positivity))
  have hspan_eq : (seq n).2.1 ⊔ Submodule.span 𝕜 {x n} =
      Submodule.span 𝕜 (Set.range fun i : Fin (n + 1) ↦ x i) := hY_eq (n + 1)
  rw [← hspan_eq]
  exact hmazur.2.2.1

private lemma one_sub_sum_le_prod_one_sub {a : ℕ → ℝ} (s : Finset ℕ)
    (ha : ∀ j ∈ s, 0 ≤ a j ∧ a j ≤ 1) :
    1 - ∑ j ∈ s, a j ≤ ∏ j ∈ s, (1 - a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have ha_s : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1 := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have haj := ha j (Finset.mem_insert_self j s)
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i hi ↦ (ha_s i hi).1
    have h1j : 0 ≤ 1 - a j := sub_nonneg.mpr haj.2
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    calc
      1 - (a j + ∑ i ∈ s, a i)
          ≤ (1 - a j) * (1 - ∑ i ∈ s, a i) := by nlinarith [haj.1, hsum_nonneg]
      _ ≤ (1 - a j) * ∏ i ∈ s, (1 - a i) := mul_le_mul_of_nonneg_left (ih ha_s) h1j

private lemma sum_range_half_pow_add_three (n : ℕ) :
    ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ (j + 3) = 1 / 4 - 1 / 4 * (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma half_le_prod_Ico_one_sub (m N : ℕ) :
    (1 / 2 : ℝ) ≤ ∏ j ∈ Finset.Ico m N, (1 - (1 / 2 : ℝ) ^ (j + 3)) := by
  have ha : ∀ j ∈ Finset.Ico m N, 0 ≤ (1 / 2 : ℝ) ^ (j + 3) ∧ (1 / 2 : ℝ) ^ (j + 3) ≤ 1 :=
    fun j _ ↦ ⟨by positivity, pow_le_one₀ (by positivity) (by norm_num)⟩
  have hsum_le : ∑ j ∈ Finset.Ico m N, (1 / 2 : ℝ) ^ (j + 3) ≤ 1 / 4 := by
    calc
      ∑ j ∈ Finset.Ico m N, (1 / 2 : ℝ) ^ (j + 3)
          ≤ ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ (j + 3) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun _ _ _ ↦ by positivity)
            exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
      _ = 1 / 4 - 1 / 4 * (1 / 2 : ℝ) ^ N := sum_range_half_pow_add_three N
      _ ≤ 1 / 4 := by linarith [show (0 : ℝ) ≤ 1 / 4 * (1 / 2 : ℝ) ^ N by positivity]
  calc
    (1 / 2 : ℝ) ≤ 1 - 1 / 4 := by norm_num
    _ ≤ 1 - ∑ j ∈ Finset.Ico m N, (1 / 2 : ℝ) ^ (j + 3) := by linarith
    _ ≤ ∏ j ∈ Finset.Ico m N, (1 - (1 / 2 : ℝ) ^ (j + 3)) :=
        one_sub_sum_le_prod_one_sub (Finset.Ico m N) ha

private lemma partial_sum_mem_span {𝕜 E : Type*} [Semiring 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (x : ℕ → E) (c : ℕ → 𝕜) (n : ℕ) :
    ∑ i ∈ Finset.range n, c i • x i ∈
      Submodule.span 𝕜 (Set.range fun i : Fin n ↦ x i) := by
  refine Submodule.sum_mem _ fun i hi ↦ ?_
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, Finset.mem_range.mp hi⟩, rfl⟩)

private lemma prod_Ico_mul_partial_sum_le
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {x : ℕ → E} {G : ℕ → Submodule 𝕜 E}
    (hxG : ∀ n, x n ∈ G n)
    (hG_orth : ∀ n, Submodule.IsEpsOrthogonal (G (n + 1))
      (Submodule.span 𝕜 (Set.range fun i : Fin (n + 1) ↦ x i)) ((1 / 2 : ℝ) ^ (n + 3)))
    (c : ℕ → 𝕜) {m N : ℕ} (hmN : m ≤ N) :
    (∏ j ∈ Finset.Ico m N, (1 - (1 / 2 : ℝ) ^ (j + 3))) *
        ‖∑ i ∈ Finset.range (m + 1), c i • x i‖ ≤
      ‖∑ i ∈ Finset.range (N + 1), c i • x i‖ := by
  induction N, hmN using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    rw [Finset.prod_Ico_succ_top hmk, mul_assoc, mul_comm (1 - (1 / 2 : ℝ) ^ (k + 3)), ← mul_assoc]
    have hnonneg : 0 ≤ 1 - (1 / 2 : ℝ) ^ (k + 3) := by
      have hpow : (1 / 2 : ℝ) ^ (k + 3) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      linarith
    have hy : ∑ i ∈ Finset.range (k + 1), c i • x i ∈
        Submodule.span 𝕜 (Set.range fun i : Fin (k + 1) ↦ x i) :=
      partial_sum_mem_span x c (k + 1)
    have hz : c (k + 1) • x (k + 1) ∈ G (k + 1) :=
      (G (k + 1)).smul_mem (c (k + 1)) (hxG (k + 1))
    calc
      (∏ j ∈ Finset.Ico m k, (1 - (1 / 2 : ℝ) ^ (j + 3))) *
            ‖∑ i ∈ Finset.range (m + 1), c i • x i‖ *
          (1 - (1 / 2 : ℝ) ^ (k + 3))
          ≤ ‖∑ i ∈ Finset.range (k + 1), c i • x i‖ * (1 - (1 / 2 : ℝ) ^ (k + 3)) :=
            mul_le_mul_of_nonneg_right ih hnonneg
      _ = (1 - (1 / 2 : ℝ) ^ (k + 3)) * ‖∑ i ∈ Finset.range (k + 1), c i • x i‖ :=
            mul_comm _ _
      _ ≤ ‖∑ i ∈ Finset.range (k + 1), c i • x i + c (k + 1) • x (k + 1)‖ :=
            (Submodule.isEpsOrthogonal_iff.1 (hG_orth k)) hy hz
      _ = ‖∑ i ∈ Finset.range (k + 2), c i • x i‖ := by
            rw [← Finset.sum_range_succ]

private lemma partial_sum_norm_le_two_mul
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {x : ℕ → E} {G : ℕ → Submodule 𝕜 E}
    (hxG : ∀ n, x n ∈ G n)
    (hG_orth : ∀ n, Submodule.IsEpsOrthogonal (G (n + 1))
      (Submodule.span 𝕜 (Set.range fun i : Fin (n + 1) ↦ x i)) ((1 / 2 : ℝ) ^ (n + 3)))
    (c : ℕ → 𝕜) {m N : ℕ} (hmN : m ≤ N) :
    (1 / 2 : ℝ) * ‖∑ i ∈ Finset.range m, c i • x i‖ ≤ ‖∑ i ∈ Finset.range N, c i • x i‖ := by
  rcases m with _ | m
  · simp
  · rcases N with _ | N
    · omega
    · have hmN' : m ≤ N := Nat.succ_le_succ_iff.mp hmN
      calc
        (1 / 2 : ℝ) * ‖∑ i ∈ Finset.range (m + 1), c i • x i‖
            ≤ (∏ j ∈ Finset.Ico m N, (1 - (1 / 2 : ℝ) ^ (j + 3))) *
                ‖∑ i ∈ Finset.range (m + 1), c i • x i‖ :=
              mul_le_mul_of_nonneg_right (half_le_prod_Ico_one_sub m N) (norm_nonneg _)
        _ ≤ ‖∑ i ∈ Finset.range (N + 1), c i • x i‖ :=
              prod_Ico_mul_partial_sum_le hxG hG_orth c hmN'

private lemma coeff_norm_le_four_mul_norm_linearCombination
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {x : ℕ → E} {G : ℕ → Submodule 𝕜 E}
    (hxG : ∀ n, x n ∈ G n)
    (hx_norm : ∀ n, ‖x n‖ = 1)
    (hG_orth : ∀ n, Submodule.IsEpsOrthogonal (G (n + 1))
      (Submodule.span 𝕜 (Set.range fun i : Fin (n + 1) ↦ x i)) ((1 / 2 : ℝ) ^ (n + 3)))
    (c : ℕ →₀ 𝕜) (k : ℕ) :
    ‖c k‖ ≤ 4 * ‖Finsupp.linearCombination 𝕜 x c‖ := by
  let N : ℕ := max (k + 1) (c.support.sup id + 1)
  have hsub : c.support ⊆ Finset.range N := by
    intro i hi
    rw [Finset.mem_range]
    have hle : i ≤ c.support.sup id := Finset.le_sup (f := id) hi
    exact lt_of_le_of_lt hle (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
  have hlin : Finsupp.linearCombination 𝕜 x c = ∑ i ∈ Finset.range N, c i • x i := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_subset hsub fun i _ hi ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
  have hk_le : k ≤ N := le_trans (Nat.le_succ k) (le_max_left _ _)
  have hk1_le : k + 1 ≤ N := le_max_left _ _
  have hSk : ‖∑ i ∈ Finset.range k, c i • x i‖ ≤ 2 * ‖∑ i ∈ Finset.range N, c i • x i‖ := by
    linarith [partial_sum_norm_le_two_mul hxG hG_orth c hk_le]
  have hSk1 :
      ‖∑ i ∈ Finset.range (k + 1), c i • x i‖ ≤ 2 * ‖∑ i ∈ Finset.range N, c i • x i‖ := by
    linarith [partial_sum_norm_le_two_mul hxG hG_orth c hk1_le]
  have hdiff : c k • x k =
      ∑ i ∈ Finset.range (k + 1), c i • x i - ∑ i ∈ Finset.range k, c i • x i := by
    rw [Finset.sum_range_succ, add_sub_cancel_left]
  calc
    ‖c k‖ = ‖c k‖ * ‖x k‖ := by rw [hx_norm k, mul_one]
    _ = ‖c k • x k‖ := (norm_smul (c k) (x k)).symm
    _ = ‖∑ i ∈ Finset.range (k + 1), c i • x i - ∑ i ∈ Finset.range k, c i • x i‖ := by
        rw [hdiff]
    _ ≤ ‖∑ i ∈ Finset.range (k + 1), c i • x i‖ + ‖∑ i ∈ Finset.range k, c i • x i‖ :=
        norm_sub_le _ _
    _ ≤ 2 * ‖∑ i ∈ Finset.range N, c i • x i‖ + 2 * ‖∑ i ∈ Finset.range N, c i • x i‖ :=
        add_le_add hSk1 hSk
    _ = 4 * ‖Finsupp.linearCombination 𝕜 x c‖ := by rw [hlin]; ring

/-- Every infinite-dimensional normed space over `ℝ` or `ℂ` admits a `(1, 4)`-bounded
biorthogonal sequence `(x, f)` indexed by `ℕ`. -/
theorem exists_isBoundedBiorthogonal_of_not_finiteDimensional
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hinf : ¬ FiniteDimensional 𝕜 E) :
    ∃ (x : ℕ → E) (f : ℕ → StrongDual 𝕜 E), IsBoundedBiorthogonal 1 4 x f := by
  obtain ⟨x, G, hx_prop, hG_orth⟩ := exists_epsOrthogonal_unit_sequence hinf
  have hxG : ∀ n, x n ∈ G n := fun n ↦ (hx_prop n).1
  have hx_norm : ∀ n, ‖x n‖ = 1 := fun n ↦ (hx_prop n).2
  have hx_li : LinearIndependent 𝕜 x := by
    rw [linearIndependent_iff]
    intro c hc
    ext k
    have hnorm0 : ‖c k‖ ≤ 0 := by
      simpa [hc] using coeff_norm_le_four_mul_norm_linearCombination hxG hx_norm hG_orth c k
    exact norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg (c k)))
  let S : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range x)
  let b : Module.Basis ℕ 𝕜 S := Module.Basis.span hx_li
  let φ : ℕ → StrongDual 𝕜 S := fun k ↦ (b.coord k).mkContinuous 4 fun v ↦ by
    have hrepr : (v : E) = Finsupp.linearCombination 𝕜 x (b.repr v) := by
      have hv := congrArg (S.subtype) (b.linearCombination_repr v)
      rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at hv
      have hsum : (∑ a ∈ (b.repr v).support, S.subtype ((b.repr v) a • b a)) =
          Finsupp.linearCombination 𝕜 x (b.repr v) := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, show S.subtype (b k) = x k from Module.Basis.coe_span_apply hx_li k]
      exact hv.symm.trans hsum
    have hbound := coeff_norm_le_four_mul_norm_linearCombination hxG hx_norm hG_orth (b.repr v) k
    simpa [← hrepr, Module.Basis.coord_apply] using hbound
  have hex : ∀ k : ℕ, ∃ fk : StrongDual 𝕜 E,
      (∀ v : S, fk v = φ k v) ∧ ‖fk‖ = ‖φ k‖ :=
    fun k ↦ exists_extension_norm_eq S (φ k)
  choose f hf_ext hf_norm using hex
  refine ⟨x, f, isBoundedBiorthogonal_iff.2 ⟨isBiorthogonal_iff.2 ⟨fun k ↦ ?_, fun k n hkn ↦ ?_⟩,
      fun n ↦ (hx_norm n).le, fun k ↦ ?_⟩⟩
  · have hmem : x k ∈ S := Submodule.subset_span (Set.mem_range_self k)
    change f k (⟨x k, hmem⟩ : S) = 1
    rw [hf_ext k ⟨x k, hmem⟩]
    change b.coord k ⟨x k, hmem⟩ = 1
    rw [b.coord_apply]
    dsimp [b]
    rw [Module.Basis.span_repr_eq_single hx_li k, Finsupp.single_eq_same]
  · have hmem : x n ∈ S := Submodule.subset_span (Set.mem_range_self n)
    change f k (⟨x n, hmem⟩ : S) = 0
    rw [hf_ext k ⟨x n, hmem⟩]
    change b.coord k ⟨x n, hmem⟩ = 0
    rw [b.coord_apply]
    dsimp [b]
    rw [Module.Basis.span_repr_eq_single hx_li n, Finsupp.single_eq_of_ne hkn]
  · rw [hf_norm k]
    exact LinearMap.mkContinuous_norm_le (b.coord k) (by positivity) _

/-- Any continuous biorthogonal system `(x, f)` over `ℝ` or `ℂ` satisfying `‖x i‖ * ‖f i‖ ≤ C`
for some `0 ≤ C` admits a rescaling `(x', f')` that is `(C + 1, 1)`-bounded biorthogonal with
`‖x' i‖ = C + 1` for every index `i`. -/
theorem IsBiorthogonal.exists_isBoundedBiorthogonal_unit_dual
    {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {x : ι → E} {f : ι → StrongDual 𝕜 E} (h : IsBiorthogonal x f)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ i, ‖x i‖ * ‖f i‖ ≤ C) :
    ∃ (x' : ι → E) (f' : ι → StrongDual 𝕜 E),
      IsBoundedBiorthogonal (C + 1) 1 x' f' ∧ ∀ i, ‖x' i‖ = C + 1 := by
  have hC1 : 0 < C + 1 := by linarith
  let r : ι → ℝ := fun i ↦ ‖x i‖ / (C + 1)
  have hr_pos : ∀ i, 0 < r i := fun i ↦ div_pos (h.norm_pos_left i) hC1
  let c : ι → 𝕜 := fun i ↦ (r i : 𝕜)
  have hc : ∀ i, c i ≠ 0 := fun i ↦ RCLike.ofReal_ne_zero.mpr (hr_pos i).ne'
  let x' : ι → E := fun i ↦ (c i)⁻¹ • x i
  let f' : ι → StrongDual 𝕜 E := fun i ↦ c i • f i
  have hx'_norm : ∀ i, ‖x' i‖ = C + 1 := fun i ↦ by
    have hxi_pos : 0 < ‖x i‖ := h.norm_pos_left i
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos (hr_pos i)]
    change (‖x i‖ / (C + 1))⁻¹ * ‖x i‖ = C + 1
    rw [inv_div, div_mul_cancel₀ _ hxi_pos.ne']
  refine ⟨x', f', isBoundedBiorthogonal_iff.2
      ⟨h.smul_inv_left_smul_right hc, fun i ↦ (hx'_norm i).le, fun i ↦ ?_⟩, hx'_norm⟩
  rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (hr_pos i)]
  change (‖x i‖ / (C + 1)) * ‖f i‖ ≤ 1
  rw [div_mul_eq_mul_div, div_le_one hC1]
  linarith [hbound i]

end PaperLib.NormedSpace
