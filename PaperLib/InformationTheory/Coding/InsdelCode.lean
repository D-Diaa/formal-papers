module

public import PaperLib.InformationTheory.Coding.Insdel
public import PaperLib.InformationTheory.Coding.CyclicCode
public import PaperLib.InformationTheory.Coding.MinimalCode

import PaperLib.InformationTheory.Coding.SingletonBound
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.Field

/-!
# Insertion-Deletion Block Codes, Coordinate Restriction, and the Half-Singleton Bound

This module develops minimum and normalized relative insertion-deletion distances for fixed-length
block codes $C \subseteq (\mathrm{Fin}\,n \to \alpha)$, coordinate-restriction and contiguous-window
reduction lemmas on `List.ofFn`, and the Cheng–Guruswami–Haeupler–Li Half-Singleton upper bound and
asymptotic rate-$1/2$ barrier for linear codes over an arbitrary field $F$:

1. **Minimum and relative insertion-deletion distance (`Set.insdelMinDist`,
   `Set.relativeInsdelDist`)**: minimum pairwise `PaperLib.List.insdelDist` between distinct
   codewords in $C \subseteq (\mathrm{Fin}\,n \to \alpha)$ (with the subsingleton convention `0`),
   parity, bounds $2 \le d_{\mathrm{insdel}}(C) \le 2n$ for nontrivial $C$, equivalence with
   `Set.infsep` on `PaperLib.WithInsdelDist`, direct comparison
   `C.insdelMinDist ≤ 2 * C.hammingMinDist`, and normalization by $2n$.
2. **Coordinate restriction and contiguous-window support lemmas**: order-preserving puncturing
   inequalities `Combinatorics.Words.lcsLength_ofFn_comp_le` and
   `Combinatorics.Words.insdelDist_ofFn_le_add_two_mul_sub` along strictly monotone embeddings
   `Fin m → Fin n`, and contiguous-window agreement reduction
   `Combinatorics.Words.insdelDist_ofFn_le_of_eq_outside_Ico`.
3. **Linear insertion-deletion code bounds (`InformationTheory.Coding`)**: direct Singleton bound
   $d_{\mathrm{insdel}}(C) \le 2(n - k + 1)$, cyclic-shift intersection dimension
   $2k - n \le \dim_F(C \cap \tau(C))$, high-rate collapse ($n < 2k \implies
   d_{\mathrm{insdel}}(C) = 2$), the unconditional Half-Singleton bound
   $d_{\mathrm{insdel}}(C) \le \max\{2(n - 2k + 2), 2\}$, the contiguous-support subcode corollary,
   and the asymptotic rate-$1/2$ barrier ($\delta \le \max\{1 - 2R, 0\}$, $R + \delta \le 1$, and
   $R \ge 1/2 \implies \delta = 0$).
4. **Concrete binary witnesses**: `[3, 1, 3]_2` repetition code attains `insdelMinDist = 6`, while
   `[3, 2, 2]_2` single-parity-check code collapses to `insdelMinDist = 2`.

## Main declarations

* `Set.insdelMinDist`, `Set.insdelMinDist_def`, `Set.insdelMinDist_eq_zero_of_subsingleton`,
  `Set.insdelMinDist_le`, `Set.exists_insdelDist_eq_insdelMinDist`, `Set.le_insdelMinDist_iff`,
  `Set.insdelMinDist_pos_iff`, `Set.insdelMinDist_eq_zero_iff`,
  `Set.two_le_insdelMinDist_of_nontrivial`, `Set.even_insdelMinDist`,
  `Set.insdelMinDist_le_two_mul`, `Set.insdelMinDist_le_of_subset`, `Set.insdelMinDist_pair`,
  `Set.insdelMinDist_eq_infsep`, `Set.insdelMinDist_le_two_mul_hammingMinDist`,
  `Set.relativeInsdelDist`, `Set.relativeInsdelDist_nonneg`, `Set.relativeInsdelDist_le_one`.
* `Combinatorics.Words.lcsLength_ofFn_comp_le`,
  `Combinatorics.Words.insdelDist_ofFn_le_add_two_mul_sub`,
  `Combinatorics.Words.insdelDist_ofFn_le_of_eq_outside_Ico`.
* `InformationTheory.Coding.insdelMinDist_le_two_mul_sub_finrank_add_one`,
  `InformationTheory.Coding.finrank_div_add_relativeInsdelDist_le`,
  `InformationTheory.Coding.le_finrank_inf_cyclicShift`,
  `InformationTheory.Coding.exists_ne_zero_mem_and_cyclicShift_mem_of_lt_two_mul_finrank`,
  `InformationTheory.Coding.insdelMinDist_eq_two_of_lt_two_mul_finrank`,
  `InformationTheory.Coding.insdelMinDist_le_max_halfSingleton_int`,
  `InformationTheory.Coding.insdelMinDist_le_max_halfSingleton`,
  `InformationTheory.Coding.insdelMinDist_le_max_of_subcode_coordSupport_Ico`,
  `InformationTheory.Coding.insdelMinDist_le_max_of_subcode_coordSupport_Ico_nat`,
  `InformationTheory.Coding.relativeInsdelDist_limit_le_max`,
  `InformationTheory.Coding.rate_add_relativeInsdelDist_limit_le_one`,
  `InformationTheory.Coding.relativeInsdelDist_limit_eq_zero_of_half_le_rate`,
  `InformationTheory.Coding.not_rate_ge_half_and_pos_relativeInsdelDist`.
* `InformationTheory.Coding.insdelMinDist_repetitionCode_zmod_two_fin_three`,
  `InformationTheory.Coding.insdelMinDist_singleParityCheckCode_zmod_two_fin_three`.
-/

public section

open PaperLib (WithInsdelDist)
open PaperLib.List (insdelDist insdelDistReal insdelDistReal_def insdelDist_comm insdelDist_pos
  insdelDist_self insdelDist_append_le insdelDist_append_left
  lcsLength_le_lcsLength_of_sublist_left ofFn_comp_sublist insdelDist_ofFn
  even_insdelDist_ofFn two_le_insdelDist_ofFn_of_ne le_lcsLength_ofFn_of_strictMono
  insdelDist_ofFn_le_two_mul_hammingDist)

/-! ### Minimum and relative insertion-deletion distance of block codes -/

namespace Set

section InsdelMinDist

variable {α : Type*} {n : ℕ}

/-- The minimum insertion-deletion distance of a block code `C : Set (Fin n → α)`, defined as the
least `PaperLib.List.insdelDist` between distinct codewords in `C`, and `0` when `C` is
subsingleton. -/
noncomputable def insdelMinDist (C : Set (Fin n → α)) : ℕ :=
  let _ := Classical.decEq α
  sInf {d | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ insdelDist (List.ofFn x) (List.ofFn y) = d}

/-- Definitional expansion of `Set.insdelMinDist` for any `[DecidableEq α]` instance. -/
theorem insdelMinDist_def [DecidableEq α] (C : Set (Fin n → α)) :
    C.insdelMinDist =
      sInf {d | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ insdelDist (List.ofFn x) (List.ofFn y) = d} := by
  unfold insdelMinDist
  congr!

variable {C D : Set (Fin n → α)}

/-- A block code with at most one codeword has minimum insertion-deletion distance `0`. -/
theorem insdelMinDist_eq_zero_of_subsingleton (hC : C.Subsingleton) :
    C.insdelMinDist = 0 := by
  classical
  rw [insdelMinDist_def]
  exact Nat.sInf_eq_zero.2 <| .inr <| eq_empty_of_forall_notMem
    fun _ ⟨_, hx, _, hy, hxy, _⟩ ↦ hxy (hC hx hy)

/-- The empty code has minimum insertion-deletion distance `0`. -/
@[simp]
theorem insdelMinDist_empty : (∅ : Set (Fin n → α)).insdelMinDist = 0 :=
  insdelMinDist_eq_zero_of_subsingleton Set.subsingleton_empty

/-- A singleton code has minimum insertion-deletion distance `0`. -/
@[simp]
theorem insdelMinDist_singleton (x : Fin n → α) :
    ({x} : Set (Fin n → α)).insdelMinDist = 0 :=
  insdelMinDist_eq_zero_of_subsingleton Set.subsingleton_singleton

/-- The minimum insertion-deletion distance of `C` is at most the distance between any two distinct
codewords in `C`. -/
theorem insdelMinDist_le [DecidableEq α] {x y : Fin n → α} (hx : x ∈ C) (hy : y ∈ C)
    (hxy : x ≠ y) : C.insdelMinDist ≤ insdelDist (List.ofFn x) (List.ofFn y) := by
  rw [insdelMinDist_def]
  exact Nat.sInf_le ⟨x, hx, y, hy, hxy, rfl⟩

/-- Every code containing at least two distinct codewords attains its minimum insertion-deletion
distance at a pair of distinct codewords. -/
theorem exists_insdelDist_eq_insdelMinDist [DecidableEq α] (hC : C.Nontrivial) :
    ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ insdelDist (List.ofFn x) (List.ofFn y) = C.insdelMinDist := by
  rw [insdelMinDist_def]
  obtain ⟨x, hx, y, hy, hxy⟩ := hC
  exact Nat.sInf_mem
    (s := {d | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ insdelDist (List.ofFn x) (List.ofFn y) = d})
    ⟨_, x, hx, y, hy, hxy, rfl⟩

/-- Lower bounds on `C.insdelMinDist` for nontrivial `C` are equivalently universal lower bounds on
pairwise insertion-deletion distances between distinct codewords. -/
theorem le_insdelMinDist_iff [DecidableEq α] (hC : C.Nontrivial) {d : ℕ} :
    d ≤ C.insdelMinDist ↔
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ insdelDist (List.ofFn x) (List.ofFn y) := by
  refine ⟨fun hd x hx y hy hxy ↦ hd.trans (insdelMinDist_le hx hy hxy), fun hd ↦ ?_⟩
  obtain ⟨x, hx, y, hy, hxy, hdist⟩ := exists_insdelDist_eq_insdelMinDist hC
  exact hdist ▸ hd x hx y hy hxy

/-- Minimum insertion-deletion distance is strictly positive iff `C` contains two distinct words. -/
@[simp]
theorem insdelMinDist_pos_iff : 0 < C.insdelMinDist ↔ C.Nontrivial := by
  classical
  refine ⟨fun h ↦ not_subsingleton_iff.1 fun hC ↦ h.ne' (insdelMinDist_eq_zero_of_subsingleton hC),
    fun hC ↦ (le_insdelMinDist_iff hC).2 fun _ _ _ _ hxy ↦ ?_⟩
  exact insdelDist_pos.2 (List.ofFn_inj.not.2 hxy)

/-- Minimum insertion-deletion distance vanishes iff `C` has at most one codeword. -/
@[simp]
theorem insdelMinDist_eq_zero_iff : C.insdelMinDist = 0 ↔ C.Subsingleton := by
  simpa only [Nat.pos_iff_ne_zero, not_not, Set.not_nontrivial_iff] using
    (not_congr (insdelMinDist_pos_iff (C := C)))

/-- Any block code with at least two distinct codewords has minimum insertion-deletion distance at
least `2`. -/
theorem two_le_insdelMinDist_of_nontrivial (hC : C.Nontrivial) : 2 ≤ C.insdelMinDist := by
  classical
  exact (le_insdelMinDist_iff hC).2 fun _ _ _ _ hxy ↦ two_le_insdelDist_ofFn_of_ne hxy

/-- The minimum insertion-deletion distance of any fixed-length block code is always even. -/
theorem even_insdelMinDist (C : Set (Fin n → α)) : Even C.insdelMinDist := by
  rcases C.subsingleton_or_nontrivial with hs | hC
  · rw [insdelMinDist_eq_zero_of_subsingleton hs]
    exact Even.zero
  · classical
    obtain ⟨x, _, y, _, _, hdist⟩ := exists_insdelDist_eq_insdelMinDist hC
    rw [← hdist]
    exact even_insdelDist_ofFn x y

/-- The minimum insertion-deletion distance of a length-`n` block code never exceeds `2 * n`. -/
theorem insdelMinDist_le_two_mul : C.insdelMinDist ≤ 2 * n := by
  rcases C.subsingleton_or_nontrivial with hs | ⟨x, hx, y, hy, hxy⟩
  · exact (insdelMinDist_eq_zero_of_subsingleton hs).trans_le (Nat.zero_le _)
  · classical
    exact (insdelMinDist_le hx hy hxy).trans (by rw [insdelDist_ofFn]; omega)

/-- Inclusion of nontrivial block codes reverses minimum insertion-deletion distance. -/
theorem insdelMinDist_le_of_subset (hC : C.Nontrivial) (hCD : C ⊆ D) :
    D.insdelMinDist ≤ C.insdelMinDist := by
  classical
  obtain ⟨x, hx, y, hy, hxy, hdist⟩ := exists_insdelDist_eq_insdelMinDist hC
  exact hdist ▸ insdelMinDist_le (hCD hx) (hCD hy) hxy

/-- The minimum insertion-deletion distance of a two-element code `{x, y}` (`x ≠ y`) is the
insertion-deletion distance between `x` and `y`. -/
@[simp]
theorem insdelMinDist_pair [DecidableEq α] {x y : Fin n → α} (hxy : x ≠ y) :
    ({x, y} : Set (Fin n → α)).insdelMinDist = insdelDist (List.ofFn x) (List.ofFn y) := by
  have hnt : ({x, y} : Set (Fin n → α)).Nontrivial :=
    ⟨x, Set.mem_insert x {y}, y, Set.mem_insert_of_mem x rfl, hxy⟩
  refine le_antisymm (insdelMinDist_le (Set.mem_insert x {y}) (Set.mem_insert_of_mem x rfl) hxy) ?_
  rw [le_insdelMinDist_iff hnt]
  rintro a (rfl | rfl) b (rfl | rfl) hab
  · exact absurd rfl hab
  · exact le_rfl
  · rw [insdelDist_comm]
  · exact absurd rfl hab

/-- The natural-number minimum insertion-deletion distance equals the metric infimum separation
`Set.infsep` under the canonical embedding into `WithInsdelDist α`. -/
theorem insdelMinDist_eq_infsep [DecidableEq α] (C : Set (Fin n → α)) :
    (C.insdelMinDist : ℝ) =
      ((fun x ↦ WithInsdelDist.toWithInsdelDist (List.ofFn x)) '' C).infsep := by
  let f : (Fin n → α) → WithInsdelDist α := fun x ↦ WithInsdelDist.toWithInsdelDist (List.ofFn x)
  have hfinj : Function.Injective f := fun x y hxy ↦
    List.ofFn_inj.mp (WithInsdelDist.toWithInsdelDist_inj.mp hxy)
  rcases C.subsingleton_or_nontrivial with hs | hC
  · rw [insdelMinDist_eq_zero_of_subsingleton hs, Nat.cast_zero, (hs.image f).infsep_zero]
  · have himage := hC.image hfinj
    apply le_antisymm
    · apply himage.le_infsep
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      simp only [WithInsdelDist.dist_eq, f, WithInsdelDist.ofWithInsdelDist_toWithInsdelDist,
        insdelDistReal_def, Nat.cast_le]
      exact insdelMinDist_le hx hy (fun h ↦ hxy (congrArg f h))
    · obtain ⟨x, hx, y, hy, hxy, hdist⟩ := exists_insdelDist_eq_insdelMinDist hC
      have h := Set.infsep_le_dist_of_mem (Set.mem_image_of_mem f hx)
        (Set.mem_image_of_mem f hy) (hfinj.ne hxy)
      simpa only [WithInsdelDist.dist_eq, f, WithInsdelDist.ofWithInsdelDist_toWithInsdelDist,
        insdelDistReal_def, hdist] using h

/-- Direct Hamming comparison: `C.insdelMinDist ≤ 2 * C.hammingMinDist`. -/
theorem insdelMinDist_le_two_mul_hammingMinDist [DecidableEq α] (C : Set (Fin n → α)) :
    C.insdelMinDist ≤ 2 * C.hammingMinDist := by
  rcases C.subsingleton_or_nontrivial with hs | hC
  · rw [insdelMinDist_eq_zero_of_subsingleton hs]
    exact Nat.zero_le _
  · obtain ⟨x, hx, y, hy, hxy, hdist⟩ := Set.exists_hammingDist_eq_hammingMinDist hC
    have h1 := insdelMinDist_le hx hy hxy
    have h2 := insdelDist_ofFn_le_two_mul_hammingDist x y
    omega

/-- The normalized relative insertion-deletion distance `d_insdel(C) / (2n)` of a block code
`C : Set (Fin n → α)`, with the standard totalized convention `0` when `n = 0`. -/
noncomputable def relativeInsdelDist (C : Set (Fin n → α)) : ℝ :=
  if n = 0 then 0 else (C.insdelMinDist : ℝ) / (2 * (n : ℝ))

/-- Definitional unfolding of `Set.relativeInsdelDist`. -/
theorem relativeInsdelDist_def (C : Set (Fin n → α)) :
    C.relativeInsdelDist = if n = 0 then 0 else (C.insdelMinDist : ℝ) / (2 * (n : ℝ)) := by
  rfl

/-- Formula for `Set.relativeInsdelDist` at positive block length `n ≠ 0`. -/
theorem relativeInsdelDist_of_ne_zero (C : Set (Fin n → α)) (hn : n ≠ 0) :
    C.relativeInsdelDist = (C.insdelMinDist : ℝ) / (2 * (n : ℝ)) := by
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hn

/-- At block length `0`, the normalized relative insertion-deletion distance is `0`. -/
@[simp]
theorem relativeInsdelDist_zero (C : Set (Fin 0 → α)) : C.relativeInsdelDist = 0 := by
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- The normalized relative insertion-deletion distance is always nonnegative. -/
theorem relativeInsdelDist_nonneg (C : Set (Fin n → α)) : 0 ≤ C.relativeInsdelDist := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [relativeInsdelDist_of_ne_zero C hn]
    positivity

/-- The normalized relative insertion-deletion distance is always at most `1`. -/
theorem relativeInsdelDist_le_one (C : Set (Fin n → α)) : C.relativeInsdelDist ≤ 1 := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [relativeInsdelDist_of_ne_zero C hn]
    have hle : (C.insdelMinDist : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast insdelMinDist_le_two_mul (C := C)
    exact (div_le_one (by positivity)).mpr hle

end InsdelMinDist

end Set

/-! ### Coordinate restriction and contiguous-window support lemmas -/

namespace Combinatorics.Words

open List

section RestrictionAndWindow

variable {α : Type*} [DecidableEq α]

/-- Pulling back two `Fin n → α` tuples along a strictly monotone map `f : Fin m → Fin n` can
only decrease longest common subsequence length. -/
theorem lcsLength_ofFn_comp_le {m n : ℕ} {f : Fin m → Fin n} (hf : StrictMono f)
    (a b : Fin n → α) :
    lcsLength (ofFn (a ∘ f)) (ofFn (b ∘ f)) ≤ lcsLength (ofFn a) (ofFn b) := by
  have h1 : lcsLength (ofFn (a ∘ f)) (ofFn (b ∘ f)) ≤ lcsLength (ofFn a) (ofFn (b ∘ f)) :=
    lcsLength_le_lcsLength_of_sublist_left (ofFn_comp_sublist f hf a) _
  have h2 : lcsLength (ofFn a) (ofFn (b ∘ f)) ≤ lcsLength (ofFn a) (ofFn b) := by
    rw [lcsLength_comm (ofFn a) (ofFn (b ∘ f)), lcsLength_comm (ofFn a) (ofFn b)]
    exact lcsLength_le_lcsLength_of_sublist_left (ofFn_comp_sublist f hf b) _
  exact h1.trans h2

/-- Order-preserving puncturing bound: restricting `a, b : Fin n → α` along a strictly monotone
embedding `f : Fin m → Fin n` bounds `insdelDist (ofFn a) (ofFn b)` by
`insdelDist (ofFn (a ∘ f)) (ofFn (b ∘ f)) + 2 * (n - m)`. -/
theorem insdelDist_ofFn_le_add_two_mul_sub {m n : ℕ} {f : Fin m → Fin n} (hf : StrictMono f)
    (a b : Fin n → α) :
    insdelDist (ofFn a) (ofFn b) ≤
      insdelDist (ofFn (a ∘ f)) (ofFn (b ∘ f)) + 2 * (n - m) := by
  have hmn : m ≤ n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf.injective
  have hlcs := lcsLength_ofFn_comp_le hf a b
  have h1 := lcsLength_le_length_left (ofFn (a ∘ f)) (ofFn (b ∘ f))
  have h2 := lcsLength_le_length_left (ofFn a) (ofFn b)
  simp only [List.length_ofFn] at h1 h2
  rw [insdelDist_ofFn, insdelDist_ofFn]
  omega

/-- If `a, b : Fin n → α` agree outside the contiguous interval `[l, l + m)` (`l + m ≤ n`), then
their full insertion-deletion distance is bounded above by the insertion-deletion distance of
their restrictions to `[l, l + m)`. -/
theorem insdelDist_ofFn_le_of_eq_outside_Ico {l m n : ℕ} (hlm : l + m ≤ n)
    {a b : Fin n → α} (hab : ∀ i : Fin n, i.1 < l ∨ l + m ≤ i.1 → a i = b i) :
    insdelDist (ofFn a) (ofFn b) ≤
      insdelDist (ofFn fun j : Fin m ↦ a ⟨l + j.1, by omega⟩)
        (ofFn fun j : Fin m ↦ b ⟨l + j.1, by omega⟩) := by
  let p (x : Fin n → α) : Fin l → α := fun j ↦ x ⟨j.1, by omega⟩
  let w (x : Fin n → α) : Fin m → α := fun j ↦ x ⟨l + j.1, by omega⟩
  let s (x : Fin n → α) : Fin (n - (l + m)) → α := fun j ↦ x ⟨l + m + j.1, by omega⟩
  have hsplit (x : Fin n → α) : ofFn x = ofFn (p x) ++ (ofFn (w x) ++ ofFn (s x)) := by
    refine List.ext_getElem ?_ fun i hi1 _ ↦ ?_
    · simp only [List.length_append, List.length_ofFn]
      omega
    · simp only [List.length_ofFn] at hi1
      rw [List.getElem_ofFn]
      by_cases hil : i < l
      · rw [List.getElem_append_left (by simp [hil]), List.getElem_ofFn]
      · rw [List.getElem_append_right (by simp only [List.length_ofFn]; omega)]
        simp only [List.length_ofFn]
        by_cases him : i - l < m
        · rw [List.getElem_append_left (by simp [him]), List.getElem_ofFn]
          congr 1
          exact Fin.ext (by dsimp [w]; omega)
        · rw [List.getElem_append_right (by simp only [List.length_ofFn]; omega),
            List.getElem_ofFn]
          simp only [List.length_ofFn]
          congr 1
          exact Fin.ext (by dsimp [s]; omega)
  have hpa : p a = p b := funext fun j ↦ hab ⟨j.1, by omega⟩ (Or.inl j.2)
  have hsa : s a = s b := funext fun j ↦ hab ⟨l + m + j.1, by omega⟩ (Or.inr (Nat.le_add_right _ _))
  calc
    insdelDist (ofFn a) (ofFn b)
      = insdelDist (ofFn (p a) ++ (ofFn (w a) ++ ofFn (s a)))
          (ofFn (p a) ++ (ofFn (w b) ++ ofFn (s a))) := by
        rw [hsplit a, hsplit b, hpa, hsa]
    _ = insdelDist (ofFn (w a) ++ ofFn (s a)) (ofFn (w b) ++ ofFn (s a)) :=
        insdelDist_append_left _ _ _
    _ ≤ insdelDist (ofFn (w a)) (ofFn (w b)) + insdelDist (ofFn (s a)) (ofFn (s a)) :=
        insdelDist_append_le _ _ _ _
    _ = insdelDist (ofFn (w a)) (ofFn (w b)) := by simp

end RestrictionAndWindow

end Combinatorics.Words

/-! ### Linear insertion-deletion code bounds -/

namespace InformationTheory.Coding

open TauCeti Combinatorics.Words

section LinearInsdelBounds

variable {F : Type*} [Field F]

/-- **Direct Singleton bound for linear insertion-deletion codes**: if `1 ≤ Module.finrank F C`,
then `(C : Set (Fin n → F)).insdelMinDist ≤ 2 * (n - Module.finrank F C + 1)`. -/
theorem insdelMinDist_le_two_mul_sub_finrank_add_one {n : ℕ} {C : LinearCode F (Fin n)}
    (hC : 1 ≤ Module.finrank F C) :
    (C : Set (Fin n → F)).insdelMinDist ≤ 2 * (n - Module.finrank F C + 1) := by
  classical
  have hne : C ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hC
    omega
  have h1 := Set.insdelMinDist_le_two_mul_hammingMinDist (C : Set (Fin n → F))
  have h2 := finrank_add_hammingMinDist_le_card_add_one hne
  rw [Fintype.card_fin] at h2
  omega

/-- Finite-length rate-distance trade-off from the direct Singleton bound: for `1 ≤ n` and
`1 ≤ Module.finrank F C`, `(Module.finrank F C : ℝ) / n + C.relativeInsdelDist ≤ 1 + 1 / n`. -/
theorem finrank_div_add_relativeInsdelDist_le {n : ℕ} {C : LinearCode F (Fin n)}
    (hn : 1 ≤ n) (hC : 1 ≤ Module.finrank F C) :
    (Module.finrank F C : ℝ) / n + (C : Set (Fin n → F)).relativeInsdelDist ≤ 1 + 1 / (n : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  have hpos : (0 : ℝ) < n := by positivity
  have hle : Module.finrank F C ≤ n := by
    simpa only [Module.finrank_fin_fun] using Submodule.finrank_le C
  have hbound : ((C : Set (Fin n → F)).insdelMinDist : ℝ) ≤
      2 * ((n : ℝ) - (Module.finrank F C : ℝ) + 1) := by
    have hnat := insdelMinDist_le_two_mul_sub_finrank_add_one hC
    have hcast : ((n - Module.finrank F C + 1 : ℕ) : ℝ) =
        (n : ℝ) - (Module.finrank F C : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_one]
    have hreal : ((C : Set (Fin n → F)).insdelMinDist : ℝ) ≤
        2 * ((n - Module.finrank F C + 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  rw [Set.relativeInsdelDist_of_ne_zero _ hn0]
  have hdiv : ((C : Set (Fin n → F)).insdelMinDist : ℝ) / (2 * (n : ℝ)) ≤
      (2 * ((n : ℝ) - (Module.finrank F C : ℝ) + 1)) / (2 * (n : ℝ)) :=
    div_le_div_of_nonneg_right hbound (by positivity)
  have halg : (2 * ((n : ℝ) - (Module.finrank F C : ℝ) + 1)) / (2 * (n : ℝ)) =
      1 - (Module.finrank F C : ℝ) / n + 1 / (n : ℝ) := by
    field_simp
  linarith

/-- Cyclic-shift intersection lower bound: `2 * dim C - n ≤ dim (C ⊓ C.map (cyclicShift F n))`. -/
theorem le_finrank_inf_cyclicShift {n : ℕ} (C : LinearCode F (Fin n)) :
    2 * Module.finrank F C - n ≤ Module.finrank F ↥(C ⊓ C.map (cyclicShift F n)) := by
  have hmap : Module.finrank F (C.map (cyclicShift F n)) = Module.finrank F C := by
    rw [cyclicShift_def]
    exact LinearEquiv.finrank_map_eq (cyclicShiftEquiv F n) C
  have hgr := Submodule.finrank_sup_add_finrank_inf_eq C (C.map (cyclicShift F n))
  have hsup : Module.finrank F ↥(C ⊔ C.map (cyclicShift F n)) ≤ n := by
    simpa only [Module.finrank_fin_fun] using Submodule.finrank_le (C ⊔ C.map (cyclicShift F n))
  omega

/-- Whenever `n < 2 * Module.finrank F C`, there exists a nonzero codeword `x ∈ C` whose right
cyclic shift `cyclicShift F n x` also lies in `C`. -/
theorem exists_ne_zero_mem_and_cyclicShift_mem_of_lt_two_mul_finrank {n : ℕ}
    {C : LinearCode F (Fin n)} (h : n < 2 * Module.finrank F C) :
    ∃ x ∈ C, x ≠ 0 ∧ cyclicShift F n x ∈ C := by
  have hdim := le_finrank_inf_cyclicShift C
  have hpos : 0 < Module.finrank F ↥(C ⊓ C.map (cyclicShift F n)) := by omega
  have hne : C ⊓ C.map (cyclicShift F n) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hpos
    omega
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  rcases Submodule.mem_inf.mp hy with ⟨hyC, ⟨x, hxC, hxy⟩⟩
  refine ⟨x, hxC, ?_, hxy ▸ hyC⟩
  intro hx0
  exact hy0 (by rw [← hxy, hx0, map_zero])

/-- **High-rate collapse**: every linear code `C : LinearCode F (Fin n)` with
`n < 2 * Module.finrank F C` has minimum insertion-deletion distance `2`. -/
theorem insdelMinDist_eq_two_of_lt_two_mul_finrank {n : ℕ} {C : LinearCode F (Fin n)}
    (h : n < 2 * Module.finrank F C) :
    (C : Set (Fin n → F)).insdelMinDist = 2 := by
  have hk_le : Module.finrank F C ≤ n := by
    simpa only [Module.finrank_fin_fun] using Submodule.finrank_le C
  have hn_pos : 1 ≤ n := by omega
  let m : ℕ := n - 1
  have hm_eq : m + 1 = n := Nat.sub_add_cancel hn_pos
  let Ψ : (C × C) →ₗ[F] (Fin m → F) :=
    { toFun := fun p j ↦ (p.1 : Fin n → F) ⟨j.1 + 1, by omega⟩ - (p.2 : Fin n → F) ⟨j.1, by omega⟩
      map_add' := fun p q ↦ by ext j; simp; ring
      map_smul' := fun a p ↦ by ext j; simp; ring }
  have hrk := LinearMap.finrank_range_add_finrank_ker Ψ
  rw [Module.finrank_prod] at hrk
  have hrange : Module.finrank F (LinearMap.range Ψ) ≤ m := by
    simpa only [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range Ψ)
  have hker_dim : 2 ≤ Module.finrank F (LinearMap.ker Ψ) := by omega
  let diag : C →ₗ[F] (C × C) := LinearMap.inl F C C + LinearMap.inr F C C
  let D : Submodule F (C × C) := LinearMap.ker Ψ ⊓ LinearMap.range diag
  let ev₀ : D →ₗ[F] F :=
    { toFun := fun p ↦ (p.1.1 : Fin n → F) ⟨0, hn_pos⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hev₀_inj : Function.Injective ev₀ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    rcases Submodule.mem_inf.mp p.2 with ⟨hp_ker, ⟨z, hz⟩⟩
    have h12 : p.1.1 = p.1.2 := by
      have hz' := Prod.ext_iff.mp hz
      simp only [diag, LinearMap.add_apply, LinearMap.inl_apply, LinearMap.inr_apply,
        Prod.mk_add_mk, add_zero, zero_add] at hz'
      exact hz'.1.symm.trans hz'.2
    have hstep : ∀ j : Fin m,
        (p.1.1 : Fin n → F) ⟨j.1 + 1, by omega⟩ = (p.1.1 : Fin n → F) ⟨j.1, by omega⟩ := by
      intro j
      have hj := congrFun (LinearMap.mem_ker.mp hp_ker) j
      dsimp [Ψ] at hj
      rw [← h12] at hj
      exact sub_eq_zero.mp hj
    have hzero : ∀ i : ℕ, (hi : i < n) → (p.1.1 : Fin n → F) ⟨i, hi⟩ = 0 := by
      intro i
      induction i with
      | zero => intro _; exact hp
      | succ k ih =>
        intro hk
        rw [hstep ⟨k, by omega⟩]
        exact ih (by omega)
    have hp1 : p.1.1 = 0 := Subtype.ext (funext fun i ↦ hzero i.1 i.2)
    have hp2 : p.1.2 = 0 := h12.symm.trans hp1
    exact Subtype.ext (Prod.ext hp1 hp2)
  have hD_dim : Module.finrank F D ≤ 1 := by
    simpa only [Module.finrank_self] using LinearMap.finrank_le_finrank_of_injective hev₀_inj
  have hnot_le : ¬ LinearMap.ker Ψ ≤ LinearMap.range diag := by
    intro hle
    have hDeq : D = LinearMap.ker Ψ := inf_eq_left.mpr hle
    rw [hDeq] at hD_dim
    omega
  obtain ⟨p, hp_ker, hp_diag⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
  have hxy_ne : (p.1 : Fin n → F) ≠ (p.2 : Fin n → F) := by
    intro hval
    apply hp_diag
    refine ⟨p.1, Prod.ext ?_ ?_⟩
    · simp [diag]
    · simp [diag, Subtype.ext hval]
  have hnt : (C : Set (Fin n → F)).Nontrivial := ⟨p.1, p.1.2, p.2, p.2.2, hxy_ne⟩
  have h_lower : 2 ≤ (C : Set (Fin n → F)).insdelMinDist :=
    Set.two_le_insdelMinDist_of_nontrivial hnt
  classical
  let f : Fin m → Fin n := fun j ↦ ⟨j.1 + 1, by omega⟩
  let g : Fin m → Fin n := fun j ↦ ⟨j.1, by omega⟩
  have hf : StrictMono f := fun _ _ hab ↦ Nat.add_lt_add_right hab 1
  have hg : StrictMono g := fun _ _ hab ↦ hab
  have heq : ∀ j : Fin m, (p.1 : Fin n → F) (f j) = (p.2 : Fin n → F) (g j) := by
    intro j
    have hj := congrFun (LinearMap.mem_ker.mp hp_ker) j
    exact sub_eq_zero.mp hj
  have hlcs : m ≤ List.lcsLength (List.ofFn (p.1 : Fin n → F))
      (List.ofFn (p.2 : Fin n → F)) :=
    le_lcsLength_ofFn_of_strictMono f g hf hg heq
  have hdist : insdelDist (List.ofFn (p.1 : Fin n → F)) (List.ofFn (p.2 : Fin n → F)) ≤ 2 := by
    rw [insdelDist_ofFn]
    omega
  have h_upper : (C : Set (Fin n → F)).insdelMinDist ≤ 2 :=
    (Set.insdelMinDist_le p.1.2 p.2.2 hxy_ne).trans hdist
  omega

/-- **Half-Singleton bound (integer form)**: for every linear code `C : LinearCode F (Fin n)`
over any field `F`,
`((C : Set (Fin n → F)).insdelMinDist : ℤ) ≤ max (2 * (n - 2 * finrank F C + 2)) 2`. -/
theorem insdelMinDist_le_max_halfSingleton_int {n : ℕ} (C : LinearCode F (Fin n)) :
    ((C : Set (Fin n → F)).insdelMinDist : ℤ) ≤
      max (2 * ((n : ℤ) - 2 * (Module.finrank F C : ℤ) + 2)) 2 := by
  set k := Module.finrank F C
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  · have hbot : C = ⊥ := Submodule.finrank_eq_zero.mp hk0
    subst hbot
    rw [Submodule.bot_coe, Set.insdelMinDist_singleton, Nat.cast_zero]
    exact le_max_of_le_right (by norm_num)
  · rcases lt_or_ge n (2 * k) with hlt | hle
    · rw [insdelMinDist_eq_two_of_lt_two_mul_finrank hlt, Nat.cast_ofNat]
      exact le_max_right _ _
    · obtain ⟨I, hIfin, hI⟩ := exists_isInformationSet C
      have hIcard : I.ncard = k := hI.ncard_eq_finrank
      let I₀ : Finset (Fin n) := hIfin.toFinset
      have hI₀card : I₀.card = k := by
        rw [← Set.ncard_eq_toFinset_card I hIfin, hIcard]
      let m : ℕ := 2 * k - 1
      have hm_le : m ≤ Fintype.card (Fin n) := by
        rw [Fintype.card_fin]
        omega
      obtain ⟨S, hIS, hScard⟩ := Finset.exists_superset_card_eq (s := I₀) (n := m) (by omega) hm_le
      let e : Fin m ↪o Fin n := S.orderEmbOfFin hScard
      let φ : C →ₗ[F] (Fin m → F) :=
        { toFun := fun c j ↦ (c : Fin n → F) (e j)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hφ_inj : Function.Injective φ := by
        rw [injective_iff_map_eq_zero]
        intro c hc
        apply hI.ext
        rintro ⟨i, hiI⟩
        have hiS : i ∈ S := hIS (hIfin.mem_toFinset.mpr hiI)
        have hir : i ∈ Set.range e := by
          simpa only [e, Finset.range_orderEmbOfFin] using Finset.mem_coe.mpr hiS
        obtain ⟨j, rfl⟩ := hir
        exact congrFun hc j
      let C' : LinearCode F (Fin m) := LinearMap.range φ
      have hk' : Module.finrank F C' = k := LinearMap.finrank_range_of_inj hφ_inj
      have hm_lt : m < 2 * Module.finrank F C' := by rw [hk']; omega
      have hC'_dist : (C' : Set (Fin m → F)).insdelMinDist = 2 :=
        insdelMinDist_eq_two_of_lt_two_mul_finrank hm_lt
      classical
      have hC'_nt : (C' : Set (Fin m → F)).Nontrivial := by
        rw [← Set.insdelMinDist_pos_iff, hC'_dist]
        omega
      obtain ⟨a', ha', b', hb', hab', hdist'⟩ := Set.exists_insdelDist_eq_insdelMinDist hC'_nt
      obtain ⟨a, ha_eq⟩ := ha'
      obtain ⟨b, hb_eq⟩ := hb'
      have hab : (a : Fin n → F) ≠ (b : Fin n → F) := by
        intro heq
        apply hab'
        rw [← ha_eq, ← hb_eq, Subtype.ext heq]
      have hlcs' : List.lcsLength (List.ofFn a') (List.ofFn b') = m - 1 := by
        have hid := hdist'.trans hC'_dist
        rw [insdelDist_ofFn] at hid
        have hlcs_le := List.lcsLength_le_length_left (List.ofFn a') (List.ofFn b')
        simp only [List.length_ofFn] at hlcs_le
        omega
      have hlcs_le : m - 1 ≤ List.lcsLength (List.ofFn (a : Fin n → F))
          (List.ofFn (b : Fin n → F)) := by
        have hcomp := lcsLength_ofFn_comp_le e.strictMono (a : Fin n → F) (b : Fin n → F)
        have ha_comp : (a : Fin n → F) ∘ e = a' := by rw [← ha_eq]; rfl
        have hb_comp : (b : Fin n → F) ∘ e = b' := by rw [← hb_eq]; rfl
        rw [ha_comp, hb_comp, hlcs'] at hcomp
        exact hcomp
      have hdist_le : insdelDist (List.ofFn (a : Fin n → F))
          (List.ofFn (b : Fin n → F)) ≤ 2 * (n - 2 * k + 2) := by
        rw [insdelDist_ofFn]
        omega
      have hC_le : (C : Set (Fin n → F)).insdelMinDist ≤ 2 * (n - 2 * k + 2) :=
        (Set.insdelMinDist_le a.2 b.2 hab).trans hdist_le
      refine le_max_of_le_left ?_
      have hcast : ((n - 2 * k + 2 : ℕ) : ℤ) = (n : ℤ) - 2 * (k : ℤ) + 2 := by
        omega
      have hz : ((C : Set (Fin n → F)).insdelMinDist : ℤ) ≤ 2 * ((n - 2 * k + 2 : ℕ) : ℤ) := by
        exact_mod_cast hC_le
      linarith

/-- **Half-Singleton bound (natural-number form)**: for every linear code
`C : LinearCode F (Fin n)`,
`(C : Set (Fin n → F)).insdelMinDist ≤ max (2 * (n + 2 - 2 * Module.finrank F C)) 2`. -/
theorem insdelMinDist_le_max_halfSingleton {n : ℕ} (C : LinearCode F (Fin n)) :
    (C : Set (Fin n → F)).insdelMinDist ≤ max (2 * (n + 2 - 2 * Module.finrank F C)) 2 := by
  have hint := insdelMinDist_le_max_halfSingleton_int C
  omega

/-- **Contiguous-window subcode Half-Singleton bound (integer form)**: if `D ≤ C` has
`1 ≤ Module.finrank F D` and `D.coordSupport` lies inside `[l, l + m)` with `l + m ≤ n`, then
`((C : Set (Fin n → F)).insdelMinDist : ℤ) ≤ max (2 * (m - 2 * finrank F D + 2)) 2`. -/
theorem insdelMinDist_le_max_of_subcode_coordSupport_Ico {n l m : ℕ} {C D : LinearCode F (Fin n)}
    (hDC : D ≤ C) (hD : 1 ≤ Module.finrank F D) (hlm : l + m ≤ n)
    (hsupp : ∀ i ∈ D.coordSupport, l ≤ i.1 ∧ i.1 < l + m) :
    ((C : Set (Fin n → F)).insdelMinDist : ℤ) ≤
      max (2 * ((m : ℤ) - 2 * (Module.finrank F D : ℤ) + 2)) 2 := by
  let π : D →ₗ[F] (Fin m → F) :=
    { toFun := fun c j ↦ (c : Fin n → F) ⟨l + j.1, by omega⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hπ_inj : Function.Injective π := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    apply Subtype.ext
    ext i
    by_cases hi : l ≤ i.1 ∧ i.1 < l + m
    · have hj := congrFun hc ⟨i.1 - l, by omega⟩
      dsimp [π] at hj
      rwa [show (⟨l + (i.1 - l), _⟩ : Fin n) = i from Fin.ext (by dsimp; omega)] at hj
    · by_contra hne
      exact hi (hsupp i ((Submodule.mem_coordSupport_iff).mpr ⟨c, c.2, hne⟩))
  let D' : LinearCode F (Fin m) := LinearMap.range π
  have hD'_dim : Module.finrank F D' = Module.finrank F D := LinearMap.finrank_range_of_inj hπ_inj
  have hD'_ne : D' ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hD'_dim
    omega
  obtain ⟨a', ha', ha'0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD'_ne
  classical
  have hD'_nt : (D' : Set (Fin m → F)).Nontrivial := ⟨0, D'.zero_mem, a', ha', ha'0.symm⟩
  obtain ⟨u', hu', v', hv', huv', hdist'⟩ := Set.exists_insdelDist_eq_insdelMinDist hD'_nt
  obtain ⟨u, hu_eq⟩ := hu'
  obtain ⟨v, hv_eq⟩ := hv'
  have huv : (u : Fin n → F) ≠ (v : Fin n → F) := by
    intro heq
    apply huv'
    rw [← hu_eq, ← hv_eq, Subtype.ext heq]
  have hout : ∀ i : Fin n, i.1 < l ∨ l + m ≤ i.1 →
      (u : Fin n → F) i = (v : Fin n → F) i := by
    intro i hi
    have hi_not : i ∉ D.coordSupport := fun him ↦ by
      have hb := hsupp i him
      omega
    have hu0 : (u : Fin n → F) i = 0 := by
      by_contra hne
      exact hi_not ((Submodule.mem_coordSupport_iff).mpr ⟨u, u.2, hne⟩)
    have hv0 : (v : Fin n → F) i = 0 := by
      by_contra hne
      exact hi_not ((Submodule.mem_coordSupport_iff).mpr ⟨v, v.2, hne⟩)
    rw [hu0, hv0]
  have hwin := insdelDist_ofFn_le_of_eq_outside_Ico hlm hout
  have hu_π : (fun j : Fin m ↦ (u : Fin n → F) ⟨l + j.1, by omega⟩) = u' := by
    rw [← hu_eq]; rfl
  have hv_π : (fun j : Fin m ↦ (v : Fin n → F) ⟨l + j.1, by omega⟩) = v' := by
    rw [← hv_eq]; rfl
  rw [hu_π, hv_π, hdist'] at hwin
  have hC_le : (C : Set (Fin n → F)).insdelMinDist ≤ (D' : Set (Fin m → F)).insdelMinDist :=
    (Set.insdelMinDist_le (hDC u.2) (hDC v.2) huv).trans hwin
  have hhalf := insdelMinDist_le_max_halfSingleton_int D'
  rw [hD'_dim] at hhalf
  exact le_trans (by exact_mod_cast hC_le) hhalf

/-- **Contiguous-window subcode Half-Singleton bound (natural-number form)**: if `D ≤ C` has
`1 ≤ Module.finrank F D` and `D.coordSupport` lies inside `[l, l + m)` with `l + m ≤ n`, then
`(C : Set (Fin n → F)).insdelMinDist ≤ max (2 * (m + 2 - 2 * Module.finrank F D)) 2`. -/
theorem insdelMinDist_le_max_of_subcode_coordSupport_Ico_nat {n l m : ℕ}
    {C D : LinearCode F (Fin n)} (hDC : D ≤ C) (hD : 1 ≤ Module.finrank F D) (hlm : l + m ≤ n)
    (hsupp : ∀ i ∈ D.coordSupport, l ≤ i.1 ∧ i.1 < l + m) :
    (C : Set (Fin n → F)).insdelMinDist ≤ max (2 * (m + 2 - 2 * Module.finrank F D)) 2 := by
  have hint := insdelMinDist_le_max_of_subcode_coordSupport_Ico hDC hD hlm hsupp
  omega

end LinearInsdelBounds

/-! ### Asymptotic rate-$1/2$ barrier -/

section AsymptoticBarrier

variable {F : Type*} [Field F]

private lemma asymptotic_relativeInsdelDist_nonneg {n : ℕ → ℕ}
    {C : ∀ t, LinearCode F (Fin (n t))} {δ : ℝ}
    (hδ : Filter.Tendsto (fun t ↦ (C t : Set (Fin (n t) → F)).relativeInsdelDist)
      Filter.atTop (nhds δ)) :
    0 ≤ δ :=
  ge_of_tendsto hδ (Filter.Eventually.of_forall fun _ ↦ Set.relativeInsdelDist_nonneg _)

/-- **Asymptotic Half-Singleton bound**: if a sequence of linear codes
`C t : LinearCode F (Fin (n t))` with `n t → ∞` has asymptotic rate `R` and asymptotic relative
insertion-deletion distance `δ`, then `δ ≤ max (1 - 2 * R) 0`. -/
theorem relativeInsdelDist_limit_le_max {n : ℕ → ℕ} {C : ∀ t, LinearCode F (Fin (n t))} {R δ : ℝ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hR : Filter.Tendsto (fun t ↦ (Module.finrank F (C t) : ℝ) / (n t : ℝ))
      Filter.atTop (nhds R))
    (hδ : Filter.Tendsto (fun t ↦ (C t : Set (Fin (n t) → F)).relativeInsdelDist)
      Filter.atTop (nhds δ)) :
    δ ≤ max (1 - 2 * R) 0 := by
  have hnR : Filter.Tendsto (fun t ↦ (n t : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hinv : Filter.Tendsto (fun t ↦ (1 : ℝ) / (n t : ℝ)) Filter.atTop (nhds 0) :=
    Filter.Tendsto.div_atTop tendsto_const_nhds hnR
  have h2inv : Filter.Tendsto (fun t ↦ (2 : ℝ) / (n t : ℝ)) Filter.atTop (nhds 0) :=
    Filter.Tendsto.div_atTop tendsto_const_nhds hnR
  have hleft : Filter.Tendsto
      (fun t ↦ 1 - 2 * ((Module.finrank F (C t) : ℝ) / (n t : ℝ)) + 2 / (n t : ℝ))
      Filter.atTop (nhds (1 - 2 * R)) := by
    simpa only [add_zero] using
      (Filter.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ)))
        (Filter.Tendsto.const_mul 2 hR)).add h2inv
  have hrhs : Filter.Tendsto
      (fun t ↦ max (1 - 2 * ((Module.finrank F (C t) : ℝ) / (n t : ℝ)) + 2 / (n t : ℝ))
        (1 / (n t : ℝ)))
      Filter.atTop (nhds (max (1 - 2 * R) 0)) :=
    hleft.max hinv
  have hev : ∀ᶠ t in Filter.atTop,
      (C t : Set (Fin (n t) → F)).relativeInsdelDist ≤
        max (1 - 2 * ((Module.finrank F (C t) : ℝ) / (n t : ℝ)) + 2 / (n t : ℝ))
          (1 / (n t : ℝ)) := by
    filter_upwards [hn.eventually_ge_atTop 1] with t ht
    have hn0 : n t ≠ 0 := by omega
    have hnpos : (0 : ℝ) < n t := by exact_mod_cast ht
    have hhalf : ((C t : Set (Fin (n t) → F)).insdelMinDist : ℝ) ≤
        max (2 * ((n t : ℝ) - 2 * (Module.finrank F (C t) : ℝ) + 2)) 2 := by
      exact_mod_cast insdelMinDist_le_max_halfSingleton_int (C t)
    rw [Set.relativeInsdelDist_of_ne_zero _ hn0]
    have hdiv := div_le_div_of_nonneg_right hhalf (by positivity : (0 : ℝ) ≤ 2 * (n t : ℝ))
    rw [← max_div_div_right (by positivity : (0 : ℝ) ≤ 2 * (n t : ℝ))] at hdiv
    have h1 : (2 * ((n t : ℝ) - 2 * (Module.finrank F (C t) : ℝ) + 2)) / (2 * (n t : ℝ)) =
        1 - 2 * ((Module.finrank F (C t) : ℝ) / (n t : ℝ)) + 2 / (n t : ℝ) := by
      field_simp
    have h2 : (2 : ℝ) / (2 * (n t : ℝ)) = 1 / (n t : ℝ) := by
      field_simp
    rwa [h1, h2] at hdiv
  exact le_of_tendsto_of_tendsto hδ hrhs hev

/-- **Asymptotic rate-distance trade-off**: under the convergence hypotheses of
`relativeInsdelDist_limit_le_max`, the limiting rate and normalized relative insertion-deletion
distance satisfy `R + δ ≤ 1`. -/
theorem rate_add_relativeInsdelDist_limit_le_one {n : ℕ → ℕ}
    {C : ∀ t, LinearCode F (Fin (n t))} {R δ : ℝ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hR : Filter.Tendsto (fun t ↦ (Module.finrank F (C t) : ℝ) / (n t : ℝ))
      Filter.atTop (nhds R))
    (hδ : Filter.Tendsto (fun t ↦ (C t : Set (Fin (n t) → F)).relativeInsdelDist)
      Filter.atTop (nhds δ)) :
    R + δ ≤ 1 := by
  have hbound := relativeInsdelDist_limit_le_max hn hR hδ
  have hR0 : 0 ≤ R := ge_of_tendsto hR (Filter.Eventually.of_forall fun t ↦ by positivity)
  have hR1 : R ≤ 1 := by
    refine le_of_tendsto hR (Filter.Eventually.of_forall fun t ↦ ?_)
    by_cases hnt : n t = 0
    · simp [hnt]
    · have hle : (Module.finrank F (C t) : ℝ) ≤ (n t : ℝ) := by
        exact_mod_cast (by
          simpa only [Module.finrank_fin_fun] using Submodule.finrank_le (C t) :
          Module.finrank F (C t) ≤ n t)
      exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hnt)).mpr hle
  rcases max_choice (1 - 2 * R) 0 with hmax | hmax <;> linarith

/-- **Asymptotic rate-`1/2` collapse**: if `1 / 2 ≤ R`, then any convergent normalized relative
insertion-deletion distance `δ` must satisfy `δ = 0`. -/
theorem relativeInsdelDist_limit_eq_zero_of_half_le_rate {n : ℕ → ℕ}
    {C : ∀ t, LinearCode F (Fin (n t))} {R δ : ℝ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hR : Filter.Tendsto (fun t ↦ (Module.finrank F (C t) : ℝ) / (n t : ℝ))
      Filter.atTop (nhds R))
    (hδ : Filter.Tendsto (fun t ↦ (C t : Set (Fin (n t) → F)).relativeInsdelDist)
      Filter.atTop (nhds δ))
    (hR_half : 1 / 2 ≤ R) :
    δ = 0 := by
  have hle := relativeInsdelDist_limit_le_max hn hR hδ
  have hnn := asymptotic_relativeInsdelDist_nonneg hδ
  have hmax : max (1 - 2 * R) 0 = 0 := max_eq_right (by linarith)
  linarith

/-- **Asymptotic rate-`1/2` barrier**: no sequence of linear codes over any field `F` with
`n t → ∞` can achieve both limiting rate `1 / 2 ≤ R` and strictly positive limiting relative
insertion-deletion distance `0 < δ`. -/
theorem not_rate_ge_half_and_pos_relativeInsdelDist {n : ℕ → ℕ}
    {C : ∀ t, LinearCode F (Fin (n t))} {R δ : ℝ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hR : Filter.Tendsto (fun t ↦ (Module.finrank F (C t) : ℝ) / (n t : ℝ))
      Filter.atTop (nhds R))
    (hδ : Filter.Tendsto (fun t ↦ (C t : Set (Fin (n t) → F)).relativeInsdelDist)
      Filter.atTop (nhds δ)) :
    ¬ (1 / 2 ≤ R ∧ 0 < δ) := by
  rintro ⟨hR_half, hδ_pos⟩
  have h0 := relativeInsdelDist_limit_eq_zero_of_half_le_rate hn hR hδ hR_half
  linarith

end AsymptoticBarrier

/-! ### Concrete binary witnesses -/

section ConcreteWitnesses

/-- Concrete full-distance witness: the `[3, 1, 3]_2` binary repetition code attains minimum
insertion-deletion distance `6`, matching both the direct Singleton and Half-Singleton bounds. -/
theorem insdelMinDist_repetitionCode_zmod_two_fin_three :
    (repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)).insdelMinDist = 6 := by
  refine le_antisymm ?_ ?_
  · simpa using Set.insdelMinDist_le_two_mul (C := (repetitionCode (ZMod 2) (Fin 3) :
      Set (Fin 3 → ZMod 2)))
  · have hnt : (repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)).Nontrivial :=
      ⟨Function.const (Fin 3) 0, (mem_repetitionCode (ZMod 2) (Fin 3)).mpr ⟨0, rfl⟩,
        Function.const (Fin 3) 1, (mem_repetitionCode (ZMod 2) (Fin 3)).mpr ⟨1, rfl⟩,
        fun h ↦ zero_ne_one (congrFun h 0)⟩
    rw [Set.le_insdelMinDist_iff hnt]
    intro x hx y hy hxy
    obtain ⟨a, rfl⟩ := (mem_repetitionCode (ZMod 2) (Fin 3)).mp hx
    obtain ⟨b, rfl⟩ := (mem_repetitionCode (ZMod 2) (Fin 3)).mp hy
    have hab : a ≠ b := fun h ↦ hxy (h ▸ rfl)
    rw [insdelDist_ofFn]
    simp [List.ofFn_succ, hab]

/-- Concrete high-rate collapse witness: the `[3, 2, 2]_2` binary single-parity-check code
satisfies `3 < 2 * 2` and therefore collapses to minimum insertion-deletion distance `2`
(strictly below `2 * hammingMinDist = 4`). -/
theorem insdelMinDist_singleParityCheckCode_zmod_two_fin_three :
    (singleParityCheckCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)).insdelMinDist = 2 := by
  refine insdelMinDist_eq_two_of_lt_two_mul_finrank ?_
  rw [finrank_singleParityCheckCode, Fintype.card_fin]
  omega

end ConcreteWitnesses

end InformationTheory.Coding
