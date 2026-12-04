module

public import PaperLib.Order.Interval.BiorderDensity

import Mathlib.Analysis.Real.Cardinality

/-!
# Doignon--Ducamp--Falmagne--Nakamura Biorder Representation Theorem

This module proves the four-way equivalence (`List.TFAE`) characterizing real-valued numerical
representability of a biorder $r : A \to X \to \mathrm{Prop}$ (with respect to $<$) via Nakamura
countable joint density in $A \times X$, Doignon--Ducamp--Falmagne countable strict density in
$A \oplus X$, and $(0, 1)$-valued representations simultaneously representing both weak trace
preorders. From this equivalence we deduce automatic trace representation on quotient biorders,
invariance of representability under passing to `Order.quotientBiorder r`, sufficient conditions
from countable trace quotients or countable carriers, and concrete positive and negative
representation witnesses on `Fin 3 × Fin 2`, $[0, 1]$, $\mathbb{R} \times_{\mathrm{lex}}
\mathbb{R}$, and $(\mathbb{R}, \le)$. All results are proved under standard Lean axioms.

## Main declarations

- `Order.RepresentsBiorder.representsTotalPreorder_weakLeftTrace_quotientBiorder`,
  `Order.RepresentsBiorder.representsTotalPreorder_weakRightTrace_quotientBiorder`: automatic
  utility representation of the linearized weak traces on `Order.LeftTraceQuotient r` and
  `Order.RightTraceQuotient r` by any strict biorder representation of `Order.quotientBiorder r`.
- `Order.RepresentsBiorder.exists_countable_isJointlyDenseBiorder`,
  `Order.IsBiorder.exists_representsBiorder_Ioo_traces_of_isBiorderRepresentable`, and
  `Order.IsBiorder.exists_representsBiorder_Ioo_traces_of_exists_countable_isStrictlyDenseBiorder`
  (Cantor-series construction of $(0, 1)$-valued trace-compatible biorder representations from
  countable strict density and Nakamura countable joint density from any biorder representation).
- `Order.IsBiorder.isBiorderRepresentable_iff_exists_countable_isStrictlyDenseBiorder`,
  `Order.IsBiorder.isBiorderRepresentable_iff_exists_countable_isJointlyDenseBiorder`,
  `Order.IsBiorder.tfae_isBiorderRepresentable`: the Doignon--Ducamp--Falmagne--Nakamura four-way
  characterization of biorder representability.
- `Order.IsBiorder.isBiorderRepresentable_quotientBiorder_iff`,
  `Order.IsBiorder.isBiorderRepresentable_of_countable_leftQuotient`,
  `Order.IsBiorder.isBiorderRepresentable_of_countable_rightQuotient`,
  `Order.IsBiorder.isBiorderRepresentable_of_countable_left`,
  `Order.IsBiorder.isBiorderRepresentable_of_countable_right`: equivalence of representability
  with the quotient biorder and countability corollaries.
- `Order.exists_representsBiorder_Ioo_traces_finThreeTwoBiorder`,
  `Order.exists_continuous_representsBiorder_Ioo_traces_lt_Icc`,
  `Order.isContRepresentableBiorder_lt_Icc`, `Order.not_isBiorderRepresentable_lt_lex_real`,
  `Order.representsBiorderLe_le_id`, `Order.not_isBiorderRepresentable_le_real`: concrete finite
  and continuous $(0, 1)$-valued witnesses and non-representable biorder witnesses.
-/

public section

namespace Order

/-! ### Quotient traces and the Doignon--Ducamp--Falmagne--Nakamura theorem -/

section DoignonDucampFalmagneNakamura

variable {A X : Type*}

namespace RepresentsBiorder

/-- Every strict biorder representation of `Order.quotientBiorder r` automatically represents the
linearized weak left trace on `Order.LeftTraceQuotient r`. -/
theorem representsTotalPreorder_weakLeftTrace_quotientBiorder
    {r : A → X → Prop} {u : LeftTraceQuotient r → ℝ} {v : RightTraceQuotient r → ℝ}
    (h : RepresentsBiorder (quotientBiorder r) u v) :
    RepresentsTotalPreorder (weakLeftTrace (quotientBiorder r)) u := by
  rw [representsTotalPreorder_iff]
  intro qa qb
  refine ⟨fun hab ↦ ?_, fun hle ↦ ?_⟩
  · by_cases heq : qa = qb
    · exact heq ▸ le_rfl
    · have hnba : ¬ weakLeftTrace (quotientBiorder r) qb qa :=
        fun hba ↦ heq (weakLeftTrace_quotientBiorder_antisymm hab hba)
      exact (h.lt_of_leftTrace (not_weakLeftTrace_iff.mp hnba)).le
  · by_contra hnab
    exact not_le_of_gt (h.lt_of_leftTrace (not_weakLeftTrace_iff.mp hnab)) hle

/-- Every strict biorder representation of `Order.quotientBiorder r` automatically represents the
linearized weak right trace on `Order.RightTraceQuotient r`. -/
theorem representsTotalPreorder_weakRightTrace_quotientBiorder
    {r : A → X → Prop} {u : LeftTraceQuotient r → ℝ} {v : RightTraceQuotient r → ℝ}
    (h : RepresentsBiorder (quotientBiorder r) u v) :
    RepresentsTotalPreorder (weakRightTrace (quotientBiorder r)) v := by
  rw [representsTotalPreorder_iff]
  intro qx qy
  refine ⟨fun hxy ↦ ?_, fun hle ↦ ?_⟩
  · by_cases heq : qx = qy
    · exact heq ▸ le_rfl
    · have hnyx : ¬ weakRightTrace (quotientBiorder r) qy qx :=
        fun hyx ↦ heq (weakRightTrace_quotientBiorder_antisymm hxy hyx)
      exact (h.lt_of_rightTrace (not_weakRightTrace_iff.mp hnyx)).le
  · by_contra hnxy
    exact not_le_of_gt (h.lt_of_rightTrace (not_weakRightTrace_iff.mp hnxy)) hle

/-- **Nakamura Countable Joint Density from Representation**: every strict biorder representation
$(u, v)$ of $r$ induces countable subsets $A^* \subseteq A$ and $X^* \subseteq X$ that are jointly
dense for $r$. -/
theorem exists_countable_isJointlyDenseBiorder {r : A → X → Prop}
    {u : A → ℝ} {v : X → ℝ} (h : RepresentsBiorder r u v) :
    ∃ AStar : Set A, ∃ XStar : Set X,
      AStar.Countable ∧ XStar.Countable ∧ IsJointlyDenseBiorder r AStar XStar := by
  obtain ⟨AStar, hA_cnt, hA_left, _⟩ := exists_countable_bracket_of_real_map u
  obtain ⟨XStar, hX_cnt, _, hX_right⟩ := exists_countable_bracket_of_real_map v
  refine ⟨AStar, XStar, hA_cnt, hX_cnt, isJointlyDenseBiorder_iff.mpr fun a x hax ↦ ?_⟩
  have hlt : u a < v x := (h.rel_iff a x).mp hax
  obtain ⟨a', ha', huaa', hua'x⟩ := hA_left a (v x) hlt
  obtain ⟨x', hx', hua'x', hvx'x⟩ := hX_right (u a') x hua'x
  exact ⟨a', ha', x', hx', h.weakLeftTrace_of_le huaa',
    (h.rel_iff a' x').mpr hua'x', h.weakRightTrace_of_le hvx'x⟩

end RepresentsBiorder

private lemma exists_representsBiorder_of_range_strictlyDense {r : A → X → Prop}
    (hr : IsBiorder r) (m : ℕ → A ⊕ X) (hM_dense : IsStrictlyDenseBiorder r (Set.range m)) :
    ∃ u₀ : A → ℝ, ∃ v₀ : X → ℝ,
      RepresentsBiorder r u₀ v₀ ∧
        RepresentsTotalPreorder (weakLeftTrace r) u₀ ∧
        RepresentsTotalPreorder (weakRightTrace r) v₀ := by
  classical
  let wt : ℕ → ℝ := fun n ↦ 1 / 2 / 2 ^ n
  have hwt_pos : ∀ n : ℕ, 0 < wt n := fun n ↦ by positivity
  have hwt_sum : Summable wt := summable_geometric_two' 1
  let α : ℕ → A → ℝ := fun n a ↦
    Sum.elim (fun a₀ ↦ if leftTrace r a₀ a then wt n else 0)
      (fun x₀ ↦ if r a x₀ then 0 else wt n) (m n)
  let β : ℕ → X → ℝ := fun n x ↦
    Sum.elim (fun a₀ ↦ if r a₀ x then wt n else 0)
      (fun x₀ ↦ if rightTrace r x x₀ then 0 else wt n) (m n)
  have hα_nn (a : A) (n : ℕ) : 0 ≤ α n a := by
    cases hm : m n <;> simp only [α, hm, Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> positivity
  have hβ_nn (x : X) (n : ℕ) : 0 ≤ β n x := by
    cases hm : m n <;> simp only [β, hm, Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> positivity
  have hα_le (a : A) (n : ℕ) : α n a ≤ wt n := by
    cases hm : m n <;> simp only [α, hm, Sum.elim_inl, Sum.elim_inr] <;>
      split_ifs <;> linarith [hwt_pos n]
  have hβ_le (x : X) (n : ℕ) : β n x ≤ wt n := by
    cases hm : m n <;> simp only [β, hm, Sum.elim_inl, Sum.elim_inr] <;>
      split_ifs <;> linarith [hwt_pos n]
  have hsα (a : A) : Summable (fun n ↦ α n a) := .of_nonneg_of_le (hα_nn a) (hα_le a) hwt_sum
  have hsβ (x : X) : Summable (fun n ↦ β n x) := .of_nonneg_of_le (hβ_nn x) (hβ_le x) hwt_sum
  have hterm_pos {a : A} {x : X} (hax : r a x) (n : ℕ) : α n a ≤ β n x := by
    cases hm : m n with
    | inl a₀ =>
      simp only [α, β, hm, Sum.elim_inl]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact False.elim (h2 (r_of_weakLeftTrace_of_r (hr.weakLeftTrace_of_leftTrace h1) hax))
      · exact (hwt_pos n).le
      · exact le_rfl
    | inr x₀ =>
      simp only [α, β, hm, Sum.elim_inr]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact (hwt_pos n).le
      · exact False.elim (h1 (r_of_r_of_weakRightTrace hax (hr.weakRightTrace_of_rightTrace h2)))
      · exact le_rfl
  have hterm_neg {a : A} {x : X} (hnax : ¬ r a x) (n : ℕ) : β n x ≤ α n a := by
    cases hm : m n with
    | inl a₀ =>
      simp only [α, β, hm, Sum.elim_inl]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact False.elim (h2 (leftTrace_iff.mpr ⟨x, h1, hnax⟩))
      · exact (hwt_pos n).le
      · exact le_rfl
    | inr x₀ =>
      simp only [α, β, hm, Sum.elim_inr]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact (hwt_pos n).le
      · exact False.elim (h1 (rightTrace_iff.mpr ⟨a, hnax, h2⟩))
      · exact le_rfl
  let u₀ : A → ℝ := fun a ↦ ∑' n : ℕ, α n a
  let v₀ : X → ℝ := fun x ↦ ∑' n : ℕ, β n x
  have huv₀ : RepresentsBiorder r u₀ v₀ := by
    rw [representsBiorder_iff]
    intro a x
    refine ⟨fun hax ↦ ?_, fun hlt ↦ ?_⟩
    · obtain ⟨_, ⟨n, rfl⟩, hw⟩ := isStrictlyDenseBiorder_iff.mp hM_dense hax
      have hstrict : α n a < β n x := by
        rcases hw with ⟨x', hx', hax', hx'x⟩ | ⟨a', ha', haa', ha'x⟩
        · have hnr : ¬ rightTrace r x x' := weakRightTrace_iff.mp hx'x
          simp [α, β, hx', hax', hnr, hwt_pos n]
        · have hnl : ¬ leftTrace r a' a := weakLeftTrace_iff.mp haa'
          simp [α, β, ha', hnl, ha'x, hwt_pos n]
      exact Summable.tsum_lt_tsum_of_nonneg (i := n) (hα_nn a) (hterm_pos hax) hstrict (hsβ x)
    · by_contra hnax
      exact not_le_of_gt hlt ((hsβ x).tsum_le_tsum (hterm_neg hnax) (hsα a))
  have hu₀_trace : RepresentsTotalPreorder (weakLeftTrace r) u₀ := by
    rw [representsTotalPreorder_iff]
    intro a b
    refine ⟨fun hab ↦ (hsα a).tsum_le_tsum (fun n ↦ ?_) (hsα b), fun hle ↦ ?_⟩
    · cases hm : m n with
      | inl a₀ =>
        simp only [α, hm, Sum.elim_inl]
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact False.elim (h2 (leftTrace_of_leftTrace_of_weakLeftTrace h1 hab))
        · exact (hwt_pos n).le
        · exact le_rfl
      | inr x₀ =>
        simp only [α, hm, Sum.elim_inr]
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact (hwt_pos n).le
        · exact False.elim (h1 (r_of_weakLeftTrace_of_r hab h2))
        · exact le_rfl
    · by_contra hnab
      exact not_le_of_gt (huv₀.lt_of_leftTrace (not_weakLeftTrace_iff.mp hnab)) hle
  have hv₀_trace : RepresentsTotalPreorder (weakRightTrace r) v₀ := by
    rw [representsTotalPreorder_iff]
    intro x y
    refine ⟨fun hxy ↦ (hsβ x).tsum_le_tsum (fun n ↦ ?_) (hsβ y), fun hle ↦ ?_⟩
    · cases hm : m n with
      | inl a₀ =>
        simp only [β, hm, Sum.elim_inl]
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact False.elim (h2 (r_of_r_of_weakRightTrace h1 hxy))
        · exact (hwt_pos n).le
        · exact le_rfl
      | inr x₀ =>
        simp only [β, hm, Sum.elim_inr]
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact (hwt_pos n).le
        · exact False.elim (h1 (rightTrace_of_weakRightTrace_of_rightTrace hxy h2))
        · exact le_rfl
    · by_contra hnxy
      exact not_le_of_gt (huv₀.lt_of_rightTrace (not_weakRightTrace_iff.mp hnxy)) hle
  exact ⟨u₀, v₀, huv₀, hu₀_trace, hv₀_trace⟩

namespace IsBiorder

/-- **Cantor Series Biorder Representation**: any biorder admitting a countable strictly dense
subset $M \subseteq A \oplus X$ admits a $(0, 1)$-valued representation $(u, v)$ that
simultaneously represents `Order.weakLeftTrace r` and `Order.weakRightTrace r`. -/
theorem exists_representsBiorder_Ioo_traces_of_exists_countable_isStrictlyDenseBiorder
    {r : A → X → Prop} (hr : IsBiorder r)
    (hM : ∃ M : Set (A ⊕ X), M.Countable ∧ IsStrictlyDenseBiorder r M) :
    ∃ u : A → ℝ, ∃ v : X → ℝ,
      (∀ a, u a ∈ Set.Ioo (0 : ℝ) 1) ∧ (∀ x, v x ∈ Set.Ioo (0 : ℝ) 1) ∧
        RepresentsBiorder r u v ∧
        RepresentsTotalPreorder (weakLeftTrace r) u ∧
        RepresentsTotalPreorder (weakRightTrace r) v := by
  obtain ⟨M, hM_cnt, hM_dense⟩ := hM
  rcases M.eq_empty_or_nonempty with rfl | hM_ne
  · have hempty : ∀ a : A, ∀ x : X, ¬ r a x := by
      intro a x hax
      obtain ⟨m, hm, _⟩ := isStrictlyDenseBiorder_iff.mp hM_dense hax
      exact hm
    refine ⟨fun _ ↦ 1 / 2, fun _ ↦ 1 / 2, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
      representsBiorder_iff.mpr fun a x ↦ ?_,
      representsTotalPreorder_iff.mpr fun a b ↦ ?_,
      representsTotalPreorder_iff.mpr fun x y ↦ ?_⟩
    · simp [hempty a x]
    · exact ⟨fun _ ↦ le_rfl,
        fun _ ↦ weakLeftTrace_iff_forall.mpr fun z hbz ↦ (hempty b z hbz).elim⟩
    · exact ⟨fun _ ↦ le_rfl,
        fun _ ↦ weakRightTrace_iff_forall.mpr fun c hcx ↦ (hempty c x hcx).elim⟩
  · obtain ⟨m, rfl⟩ := hM_cnt.exists_eq_range hM_ne
    obtain ⟨u₀, v₀, huv₀, hu₀_tr, hv₀_tr⟩ :=
      exists_representsBiorder_of_range_strictlyDense hr m hM_dense
    exact ⟨unitOpenScale ∘ u₀, unitOpenScale ∘ v₀,
      fun a ↦ unitOpenScale_mem_Ioo (u₀ a), fun x ↦ unitOpenScale_mem_Ioo (v₀ x),
      huv₀.unitOpenScale_comp, hu₀_tr.unitOpenScale_comp, hv₀_tr.unitOpenScale_comp⟩

/-- Upgrading any biorder representation of $r$ to a $(0, 1)$-valued representation that
simultaneously represents `Order.weakLeftTrace r` and `Order.weakRightTrace r`. -/
theorem exists_representsBiorder_Ioo_traces_of_isBiorderRepresentable
    {r : A → X → Prop} (hr : IsBiorder r) (hrep : IsBiorderRepresentable r) :
    ∃ u : A → ℝ, ∃ v : X → ℝ,
      (∀ a, u a ∈ Set.Ioo (0 : ℝ) 1) ∧ (∀ x, v x ∈ Set.Ioo (0 : ℝ) 1) ∧
        RepresentsBiorder r u v ∧
        RepresentsTotalPreorder (weakLeftTrace r) u ∧
        RepresentsTotalPreorder (weakRightTrace r) v := by
  obtain ⟨_, _, huv⟩ := isBiorderRepresentable_iff.mp hrep
  obtain ⟨AStar, XStar, hA_cnt, hX_cnt, hjd⟩ := huv.exists_countable_isJointlyDenseBiorder
  exact hr.exists_representsBiorder_Ioo_traces_of_exists_countable_isStrictlyDenseBiorder
    ⟨Sum.inl '' AStar ∪ Sum.inr '' XStar, (hA_cnt.image _).union (hX_cnt.image _),
      hjd.isStrictlyDenseBiorder_union⟩

/-- **Doignon--Ducamp--Falmagne Biorder Representation Theorem**: a biorder $r$ is representable
(with respect to $<$) if and only if it admits a countable strictly dense subset
$M \subseteq A \oplus X$. -/
theorem isBiorderRepresentable_iff_exists_countable_isStrictlyDenseBiorder
    {r : A → X → Prop} (hr : IsBiorder r) :
    IsBiorderRepresentable r ↔
      ∃ M : Set (A ⊕ X), M.Countable ∧ IsStrictlyDenseBiorder r M := by
  rw [isBiorderRepresentable_iff]
  refine ⟨fun ⟨_, _, huv⟩ ↦ ?_, fun hM ↦ ?_⟩
  · obtain ⟨AStar, XStar, hA_cnt, hX_cnt, hjd⟩ := huv.exists_countable_isJointlyDenseBiorder
    exact ⟨Sum.inl '' AStar ∪ Sum.inr '' XStar, (hA_cnt.image _).union (hX_cnt.image _),
      hjd.isStrictlyDenseBiorder_union⟩
  · obtain ⟨u, v, _, _, huv, _, _⟩ :=
      hr.exists_representsBiorder_Ioo_traces_of_exists_countable_isStrictlyDenseBiorder hM
    exact ⟨u, v, huv⟩

/-- **Nakamura Biorder Representation Theorem**: a biorder $r$ is representable (with respect to
$<$) if and only if it admits countable jointly dense subsets $A^* \subseteq A$ and
$X^* \subseteq X$. -/
theorem isBiorderRepresentable_iff_exists_countable_isJointlyDenseBiorder
    {r : A → X → Prop} (hr : IsBiorder r) :
    IsBiorderRepresentable r ↔
      ∃ AStar : Set A, ∃ XStar : Set X,
        AStar.Countable ∧ XStar.Countable ∧ IsJointlyDenseBiorder r AStar XStar := by
  refine ⟨fun hrep ↦ ?_, fun ⟨AStar, XStar, hA_cnt, hX_cnt, hjd⟩ ↦
      (hr.isBiorderRepresentable_iff_exists_countable_isStrictlyDenseBiorder).mpr
        ⟨Sum.inl '' AStar ∪ Sum.inr '' XStar, (hA_cnt.image _).union (hX_cnt.image _),
          hjd.isStrictlyDenseBiorder_union⟩⟩
  obtain ⟨_, _, huv⟩ := isBiorderRepresentable_iff.mp hrep
  exact huv.exists_countable_isJointlyDenseBiorder

/-- **Doignon--Ducamp--Falmagne--Nakamura Four-Way Equivalence**: for any biorder $r$ from $A$ to
$X$, countable joint density, countable strict density, biorder representability, and
$(0, 1)$-valued trace-compatible biorder representability are equivalent. -/
theorem tfae_isBiorderRepresentable {r : A → X → Prop} (hr : IsBiorder r) :
    List.TFAE
      [∃ AStar : Set A, ∃ XStar : Set X,
          AStar.Countable ∧ XStar.Countable ∧ IsJointlyDenseBiorder r AStar XStar,
        ∃ M : Set (A ⊕ X), M.Countable ∧ IsStrictlyDenseBiorder r M,
        IsBiorderRepresentable r,
        ∃ u : A → ℝ, ∃ v : X → ℝ,
          (∀ a, u a ∈ Set.Ioo (0 : ℝ) 1) ∧ (∀ x, v x ∈ Set.Ioo (0 : ℝ) 1) ∧
            RepresentsBiorder r u v ∧
            RepresentsTotalPreorder (weakLeftTrace r) u ∧
            RepresentsTotalPreorder (weakRightTrace r) v] := by
  tfae_have 1 → 2 := fun ⟨AStar, XStar, hA_cnt, hX_cnt, hjd⟩ ↦
    ⟨Sum.inl '' AStar ∪ Sum.inr '' XStar, (hA_cnt.image _).union (hX_cnt.image _),
      hjd.isStrictlyDenseBiorder_union⟩
  tfae_have 2 → 4 :=
    hr.exists_representsBiorder_Ioo_traces_of_exists_countable_isStrictlyDenseBiorder
  tfae_have 4 → 3 := fun ⟨_, _, _, _, huv, _, _⟩ ↦ huv.isBiorderRepresentable
  tfae_have 3 → 1 := fun hrep ↦ by
    obtain ⟨_, _, huv⟩ := isBiorderRepresentable_iff.mp hrep
    exact huv.exists_countable_isJointlyDenseBiorder
  tfae_finish

/-- **Quotient Biorder Representability Equivalence**: a biorder $r$ is representable (with respect
to $<$) if and only if its quotient biorder `Order.quotientBiorder r` is representable. -/
theorem isBiorderRepresentable_quotientBiorder_iff {r : A → X → Prop}
    (hr : IsBiorder r) :
    IsBiorderRepresentable (Order.quotientBiorder r) ↔ IsBiorderRepresentable r := by
  refine ⟨fun hq ↦ ?_, fun hrep ↦ ?_⟩
  · obtain ⟨u, v, huv⟩ := isBiorderRepresentable_iff.mp hq
    exact isBiorderRepresentable_iff.mpr ⟨fun a ↦ u ⟦a⟧, fun x ↦ v ⟦x⟧,
      representsBiorder_iff.mpr fun a x ↦
        (quotientBiorder_mk r a x).symm.trans (huv.rel_iff ⟦a⟧ ⟦x⟧)⟩
  · obtain ⟨u, v, _, _, huv, hu_tr, hv_tr⟩ :=
      hr.exists_representsBiorder_Ioo_traces_of_isBiorderRepresentable hrep
    let uQ : LeftTraceQuotient r → ℝ := LeftTraceQuotient.lift u fun a b hab ↦
      hu_tr.indiff_iff.mp (leftTraceEquiv_iff.mp hab)
    let vQ : RightTraceQuotient r → ℝ := RightTraceQuotient.lift v fun x y hxy ↦
      hv_tr.indiff_iff.mp (rightTraceEquiv_iff.mp hxy)
    refine isBiorderRepresentable_iff.mpr ⟨uQ, vQ, representsBiorder_iff.mpr fun qa qx ↦ ?_⟩
    induction qa using Quotient.ind
    induction qx using Quotient.ind
    dsimp only [uQ, vQ]
    rw [LeftTraceQuotient.lift_mk, RightTraceQuotient.lift_mk, quotientBiorder_mk]
    exact huv.rel_iff _ _

/-- Every biorder whose left trace quotient $A / {\sim^*}$ is countable is representable. -/
theorem isBiorderRepresentable_of_countable_leftQuotient {r : A → X → Prop}
    [Countable (LeftTraceQuotient r)] (hr : IsBiorder r) : IsBiorderRepresentable r :=
  hr.isBiorderRepresentable_iff_exists_countable_isStrictlyDenseBiorder.mpr
    (exists_countable_isStrictlyDenseBiorder_of_countable_leftQuotient r)

/-- Every biorder whose right trace quotient $X / {\sim^{**}}$ is countable is representable. -/
theorem isBiorderRepresentable_of_countable_rightQuotient {r : A → X → Prop}
    [Countable (RightTraceQuotient r)] (hr : IsBiorder r) : IsBiorderRepresentable r :=
  hr.isBiorderRepresentable_iff_exists_countable_isStrictlyDenseBiorder.mpr
    (exists_countable_isStrictlyDenseBiorder_of_countable_rightQuotient r)

/-- Every biorder with a countable left domain $A$ is representable. -/
theorem isBiorderRepresentable_of_countable_left {r : A → X → Prop}
    [Countable A] (hr : IsBiorder r) : IsBiorderRepresentable r := by
  have : Countable (LeftTraceQuotient r) := Quotient.mk_surjective.countable
  exact hr.isBiorderRepresentable_of_countable_leftQuotient

/-- Every biorder with a countable right domain $X$ is representable. -/
theorem isBiorderRepresentable_of_countable_right {r : A → X → Prop}
    [Countable X] (hr : IsBiorder r) : IsBiorderRepresentable r := by
  have : Countable (RightTraceQuotient r) := Quotient.mk_surjective.countable
  exact hr.isBiorderRepresentable_of_countable_rightQuotient

end IsBiorder

end DoignonDucampFalmagneNakamura

/-! ### Concrete representation and non-representability witnesses -/

section RepresentationWitnesses

/-- Explicit $(0, 1)$-valued representation of `Order.finThreeTwoBiorder` (`Fin 3 → Fin 2 → Prop`)
simultaneously representing both weak traces (collapsing $1, 2 \in \mathrm{Fin}\,3$ to $3/4$). -/
theorem exists_representsBiorder_Ioo_traces_finThreeTwoBiorder :
    ∃ u : Fin 3 → ℝ, ∃ v : Fin 2 → ℝ,
      (∀ a, u a ∈ Set.Ioo (0 : ℝ) 1) ∧ (∀ x, v x ∈ Set.Ioo (0 : ℝ) 1) ∧
        RepresentsBiorder finThreeTwoBiorder u v ∧
        RepresentsTotalPreorder (weakLeftTrace finThreeTwoBiorder) u ∧
        RepresentsTotalPreorder (weakRightTrace finThreeTwoBiorder) v := by
  let u : Fin 3 → ℝ := fun a ↦ if a = 0 then 1 / 4 else 3 / 4
  let v : Fin 2 → ℝ := fun x ↦ if x = 0 then 1 / 2 else 7 / 8
  have hx_iff : ∀ x : Fin 2, x = 1 ↔ x ≠ 0 := by decide
  have huv : RepresentsBiorder finThreeTwoBiorder u v :=
    representsBiorder_iff.mpr fun a x ↦ by
      rw [finThreeTwoBiorder_iff, hx_iff]
      simp only [u, v]
      split_ifs with ha hx hx <;> norm_num [ha, hx]
  refine ⟨u, v, fun a ↦ by simp only [u]; split_ifs <;> norm_num,
    fun x ↦ by simp only [v]; split_ifs <;> norm_num, huv,
    representsTotalPreorder_iff.mpr fun a b ↦ ⟨fun hab ↦ ?_, huv.weakLeftTrace_of_le⟩,
    representsTotalPreorder_iff.mpr fun x y ↦ ⟨fun hxy ↦ ?_, huv.weakRightTrace_of_le⟩⟩
  · by_cases ha : a = 0
    · simp only [u, ha, ↓reduceIte]; split_ifs <;> norm_num
    · by_cases hb : b = 0
      · subst hb
        have h0 := r_of_weakLeftTrace_of_r (x := 0) hab
          (finThreeTwoBiorder_iff.mpr (Or.inl (rfl : (0 : Fin 3) = 0)))
        rcases finThreeTwoBiorder_iff.mp h0 with h | h
        · exact False.elim (ha h)
        · exact False.elim ((by decide : (0 : Fin 2) ≠ 1) h)
      · simp only [u, ha, hb, ↓reduceIte, le_rfl]
  · by_cases hx : x = 0
    · simp only [v, hx, ↓reduceIte]; split_ifs <;> norm_num
    · by_cases hy : y = 0
      · subst hy
        have hx1 : x = 1 := (hx_iff x).mpr hx
        subst hx1
        have h1 := r_of_r_of_weakRightTrace (a := 1)
          (finThreeTwoBiorder_iff.mpr (Or.inr (rfl : (1 : Fin 2) = 1))) hxy
        rcases finThreeTwoBiorder_iff.mp h1 with h | h
        · exact False.elim ((by decide : (1 : Fin 3) ≠ 0) h)
        · exact False.elim ((by decide : (0 : Fin 2) ≠ 1) h)
      · simp only [v, hx, hy, ↓reduceIte, le_rfl]

/-- `Order.finThreeTwoBiorder` is representable as a biorder. -/
theorem isBiorderRepresentable_finThreeTwoBiorder :
    IsBiorderRepresentable finThreeTwoBiorder := by
  obtain ⟨_, _, _, _, huv, _, _⟩ := exists_representsBiorder_Ioo_traces_finThreeTwoBiorder
  exact huv.isBiorderRepresentable

/-- On any linearly ordered type $\alpha$, `Order.weakLeftTrace` of strict inequality `(<)`
coincides with weak inequality `(≤)`. -/
@[simp, grind =] theorem weakLeftTrace_lt_iff_le {α : Type*} [LinearOrder α] {a b : α} :
    weakLeftTrace (· < · : α → α → Prop) a b ↔ a ≤ b := by
  rw [weakLeftTrace_iff_forall]
  exact ⟨fun h ↦ le_of_not_gt fun hba ↦ lt_irrefl a (h a hba),
    fun hab _ hbz ↦ lt_of_le_of_lt hab hbz⟩

/-- On any linearly ordered type $\alpha$, `Order.weakRightTrace` of strict inequality `(<)`
coincides with weak inequality `(≤)`. -/
@[simp, grind =] theorem weakRightTrace_lt_iff_le {α : Type*} [LinearOrder α] {x y : α} :
    weakRightTrace (· < · : α → α → Prop) x y ↔ x ≤ y := by
  rw [weakRightTrace_iff_forall]
  exact ⟨fun h ↦ le_of_not_gt fun hyx ↦ lt_irrefl y (h y hyx),
    fun hxy _ hcx ↦ lt_of_lt_of_le hcx hxy⟩

/-- On any preordered type $\alpha$, `Order.weakLeftTrace` of weak inequality `(≤)` coincides with
`(≤)`. -/
@[simp, grind =] theorem weakLeftTrace_le_iff_le {α : Type*} [Preorder α] {a b : α} :
    weakLeftTrace (· ≤ · : α → α → Prop) a b ↔ a ≤ b := by
  rw [weakLeftTrace_iff_forall]
  exact ⟨fun h ↦ h b le_rfl, fun hab _ hbz ↦ le_trans hab hbz⟩

/-- On any preordered type $\alpha$, `Order.weakRightTrace` of weak inequality `(≤)` coincides with
`(≤)`. -/
@[simp, grind =] theorem weakRightTrace_le_iff_le {α : Type*} [Preorder α] {x y : α} :
    weakRightTrace (· ≤ · : α → α → Prop) x y ↔ x ≤ y := by
  rw [weakRightTrace_iff_forall]
  exact ⟨fun h ↦ h x le_rfl, fun hxy _ hcx ↦ le_trans hcx hxy⟩

/-- Continuous $(0, 1)$-valued representation of strict inequality `(<)` on the closed unit
interval $[0, 1] \subseteq \mathbb{R}$ via $t \mapsto (1 + t) / 3$, simultaneously representing
both weak traces. -/
theorem exists_continuous_representsBiorder_Ioo_traces_lt_Icc :
    ∃ u : Set.Icc (0 : ℝ) 1 → ℝ, ∃ v : Set.Icc (0 : ℝ) 1 → ℝ,
      Continuous u ∧ Continuous v ∧
        (∀ a, u a ∈ Set.Ioo (0 : ℝ) 1) ∧ (∀ x, v x ∈ Set.Ioo (0 : ℝ) 1) ∧
        RepresentsBiorder (· < ·) u v ∧
        RepresentsTotalPreorder (weakLeftTrace (· < ·)) u ∧
        RepresentsTotalPreorder (weakRightTrace (· < ·)) v := by
  let f : Set.Icc (0 : ℝ) 1 → ℝ := fun t ↦ (1 + (t : ℝ)) / 3
  have hf_cont : Continuous f := (continuous_const.add continuous_subtype_val).div_const 3
  have hf_mem : ∀ t : Set.Icc (0 : ℝ) 1, f t ∈ Set.Ioo (0 : ℝ) 1 := fun t ↦ by
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    exact ⟨by dsimp [f]; linarith, by dsimp [f]; linarith⟩
  have hf_lt : ∀ a x : Set.Icc (0 : ℝ) 1, a < x ↔ f a < f x := fun a x ↦ by
    change (a : ℝ) < (x : ℝ) ↔ (1 + (a : ℝ)) / 3 < (1 + (x : ℝ)) / 3
    constructor <;> intro h <;> linarith
  have hf_le : ∀ a b : Set.Icc (0 : ℝ) 1, a ≤ b ↔ f a ≤ f b := fun a b ↦ by
    change (a : ℝ) ≤ (b : ℝ) ↔ (1 + (a : ℝ)) / 3 ≤ (1 + (b : ℝ)) / 3
    constructor <;> intro h <;> linarith
  refine ⟨f, f, hf_cont, hf_cont, hf_mem, hf_mem, representsBiorder_iff.mpr hf_lt,
    representsTotalPreorder_iff.mpr fun a b ↦ ?_,
    representsTotalPreorder_iff.mpr fun x y ↦ ?_⟩
  · rw [weakLeftTrace_lt_iff_le]; exact hf_le a b
  · rw [weakRightTrace_lt_iff_le]; exact hf_le x y

/-- Strict inequality `(<)` on $[0, 1] \subseteq \mathbb{R}$ is jointly continuously representable
as a biorder. -/
theorem isContRepresentableBiorder_lt_Icc :
    IsContRepresentableBiorder
      (· < · : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → Prop) := by
  obtain ⟨u, v, hu, hv, _, _, huv, _, _⟩ := exists_continuous_representsBiorder_Ioo_traces_lt_Icc
  exact isContRepresentableBiorder_iff.mpr ⟨u, v, hu, hv, huv⟩

/-- Non-representable biorder witness: strict inequality `(<)` on the lexicographic plane
$\mathbb{R} \times_{\mathrm{lex}} \mathbb{R}$ is a biorder that admits no numerical biorder
representation with respect to $<$. -/
theorem not_isBiorderRepresentable_lt_lex_real :
    ¬ IsBiorderRepresentable (· < · : ℝ ×ₗ ℝ → ℝ ×ₗ ℝ → Prop) := by
  intro hrep
  obtain ⟨u, _, _, _, _, hu_tr, _⟩ :=
    isBiorder_lt.exists_representsBiorder_Ioo_traces_of_isBiorderRepresentable hrep
  have hu_le : RepresentsTotalPreorder (· ≤ · : ℝ ×ₗ ℝ → ℝ ×ₗ ℝ → Prop) u := by
    rw [representsTotalPreorder_iff]
    intro a b
    simpa only [weakLeftTrace_lt_iff_le] using representsTotalPreorder_iff.mp hu_tr a b
  exact not_exists_representsTotalPreorder_lex_real ⟨u, hu_le⟩

/-- On $\mathbb{R}$, weak inequality `(≤)` is representable with respect to $\le$ via
$(\mathrm{id}, \mathrm{id})$. -/
theorem representsBiorderLe_le_id :
    RepresentsBiorderLe (· ≤ · : ℝ → ℝ → Prop) id id :=
  representsBiorderLe_iff.mpr fun _ _ ↦ Iff.rfl

/-- Separation between `Order.RepresentsBiorderLe` and `Order.IsBiorderRepresentable`: weak
inequality `(≤)` on $\mathbb{R}$ is a biorder representable with respect to $\le$ whose weak traces
are representable, yet `(≤)` on $\mathbb{R}$ is not representable with respect to $<$. -/
theorem not_isBiorderRepresentable_le_real :
    ¬ IsBiorderRepresentable (· ≤ · : ℝ → ℝ → Prop) := by
  intro hrep
  obtain ⟨u, v, huv⟩ := isBiorderRepresentable_iff.mp hrep
  choose q hq₁ hq₂ using fun t : ℝ ↦ exists_rat_btwn ((huv.rel_iff t t).mp le_rfl)
  have hinj : Function.Injective q := by
    intro s t hst
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hvsu : v s ≤ u t := not_lt.mp (mt (huv.rel_iff t s).mpr (not_le_of_gt hlt))
      have hbad : (q s : ℝ) < (q t : ℝ) := (hq₂ s).trans (lt_of_le_of_lt hvsu (hq₁ t))
      exact lt_irrefl (q s : ℝ) (hst ▸ hbad)
    · have hvtu : v t ≤ u s := not_lt.mp (mt (huv.rel_iff s t).mpr (not_le_of_gt hlt))
      have hbad : (q t : ℝ) < (q s : ℝ) := (hq₂ t).trans (lt_of_le_of_lt hvtu (hq₁ s))
      exact lt_irrefl (q s : ℝ) (hst ▸ hbad)
  have : Countable ℝ := Function.Injective.countable hinj
  exact Cardinal.not_countable_real Set.countable_univ

end RepresentationWitnesses

end Order
