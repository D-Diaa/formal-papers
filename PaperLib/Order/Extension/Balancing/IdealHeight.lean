module

public import PaperLib.Order.Extension.Balancing.Basic

import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith

/-!
# Kahn's Order-Ideal Average-Height Conjecture and Dual Cut Corollaries

This module defines Kahn's order-ideal average-height conjecture on finite partially ordered sets
(`PaperLib.Order.KahnIdealHeightConjecture`, recorded in Brightwell and Trotter (2002) and
addressed in the unrefereed preprint of Haqi (2026)) and derives its universe-polymorphic,
maximal-element, global-extremal, dual exterior-cut, and two-sided cut-boundary consequences under
standard Lean axioms, together with unconditional base and hypothesis-sharpness witnesses.

## Main declarations

- `PaperLib.Order.KahnIdealHeightConjecture`, `PaperLib.Order.kahnIdealHeightConjecture_def`,
  `PaperLib.Order.kahnIdealHeightConjecture_iff`: canonical `Prop` statement of Kahn's conjecture
  asserting that every nonempty lower set $I$ of a finite poset $P$ contains an element $x \in I$
  with $|I| - |\max(I)| + 1 \le h_P(x)$.
- `PaperLib.Order.exists_mem_sub_ncard_maximal_add_one_le_avgExtHeight`: universe-polymorphic
  ideal-height bound derived from `PaperLib.Order.KahnIdealHeightConjecture`.
- `PaperLib.Order.exists_maximal_sub_ncard_maximal_add_one_le_avgExtHeight`: strengthening the
  witness $x$ to a maximal element of $I$.
- `PaperLib.Order.exists_isMax_card_sub_ncard_isMax_add_one_le_avgExtHeight`: specializing
  $I = \top$ on a nonempty finite poset $P$ to obtain $x \in \max(P)$ with
  $|P| - |\max(P)| + 1 \le h_P(x)$.
- `PaperLib.Order.exists_minimal_compl_avgExtHeight_le_add_ncard_minimal_compl` and
  `PaperLib.Order.exists_notMem_avgExtHeight_le_add_ncard_minimal_compl`: dual exterior-cut bounds
  producing $y \in \min(P \setminus I)$ with $h_P(y) \le |I| + |\min(P \setminus I)|$.
- `PaperLib.Order.exists_isMin_avgExtHeight_le_ncard_isMin`: minimal-element bound
  $h_P(y) \le |\min(P)|$ on any nonempty finite poset $P$.
- `PaperLib.Order.exists_maximal_minimal_compl_gap_le_boundary`: two-sided cut-boundary height
  comparison across any nontrivial cut $(I, P \setminus I)$.
- `PaperLib.Order.exists_isMin_avgExtHeight_le_ncard_isMin_of_ncard_eq_one` and
  `PaperLib.Order.not_exists_mem_bot_sub_ncard_maximal_add_one_le_avgExtHeight`: unconditional
  theorems proved under standard Lean axioms (unique-minimum base case and nonemptiness
  sharpness).
-/

public section

namespace PaperLib.Order

/-! ### Private universe-reduction helper for finite posets -/

private lemma exists_type0_orderIso (P : Type*) [PartialOrder P] [Finite P] :
    ∃ (Q : Type) (_ : PartialOrder Q) (_ : Fintype Q), Nonempty (Q ≃o P) := by
  cases nonempty_fintype P
  let φ : Fin (Fintype.card P) ≃ P := (Fintype.equivFin P).symm
  let instPO : PartialOrder (Fin (Fintype.card P)) := PartialOrder.lift φ φ.injective
  refine ⟨Fin (Fintype.card P), instPO, inferInstance, ⟨?_⟩⟩
  exact @RelIso.mk (Fin (Fintype.card P)) P instPO.toLE.le (· ≤ ·) φ Iff.rfl

/-! ### Kahn's order-ideal average-height conjecture -/

/-- **Kahn's order-ideal average-height conjecture** (open conjecture recorded in G. R. Brightwell
and W. T. Trotter (2002), *Discrete Math.* **257**, 311–327; addressed in the unrefereed preprint
of A. Haqi (2026), *On the Gap of Finite Posets*, `arXiv:2608.12678`): for every finite partially
ordered set $P$ and every nonempty lower set (order ideal) $I$ of $P$, there exists $x \in I$ whose
1-indexed average linear-extension height satisfies $|I| - |\max(I)| + 1 \le h_P(x)$. -/
def KahnIdealHeightConjecture : Prop :=
  ∀ (P : Type) [PartialOrder P] [Fintype P] (I : LowerSet P),
    (I : Set P).Nonempty →
      ∃ x ∈ I,
        ((I : Set P).ncard : ℝ) - ({z : P | Maximal (· ∈ I) z}.ncard : ℝ) + 1 ≤
          avgExtHeight P x

/-- Definitional equality for `PaperLib.Order.KahnIdealHeightConjecture`. -/
theorem kahnIdealHeightConjecture_def :
    KahnIdealHeightConjecture =
      (∀ (P : Type) [PartialOrder P] [Fintype P] (I : LowerSet P),
        (I : Set P).Nonempty →
          ∃ x ∈ I,
            ((I : Set P).ncard : ℝ) - ({z : P | Maximal (· ∈ I) z}.ncard : ℝ) + 1 ≤
              avgExtHeight P x) := by rfl

/-- Unfolding equivalence for `PaperLib.Order.KahnIdealHeightConjecture`. -/
theorem kahnIdealHeightConjecture_iff :
    KahnIdealHeightConjecture ↔
      ∀ (P : Type) [PartialOrder P] [Fintype P] (I : LowerSet P),
        (I : Set P).Nonempty →
          ∃ x ∈ I,
            ((I : Set P).ncard : ℝ) - ({z : P | Maximal (· ∈ I) z}.ncard : ℝ) + 1 ≤
              avgExtHeight P x := by rfl

/-! ### Universe-polymorphic bound, maximal witnesses, global extrema, and dual exterior cuts -/

/-- Universe-polymorphic form of `PaperLib.Order.KahnIdealHeightConjecture`: for every nonempty
lower set $I$ of a finite partially ordered set $P$ in any universe, there exists $x \in I$ whose
1-indexed average linear-extension height satisfies $|I| - |\max(I)| + 1 \le h_P(x)$. -/
theorem exists_mem_sub_ncard_maximal_add_one_le_avgExtHeight
    (hconj : KahnIdealHeightConjecture)
    {P : Type*} [PartialOrder P] [Fintype P]
    (I : LowerSet P) (hI : (I : Set P).Nonempty) :
    ∃ x ∈ I,
      ((I : Set P).ncard : ℝ) - ({z : P | Maximal (· ∈ I) z}.ncard : ℝ) + 1 ≤
        avgExtHeight P x := by
  obtain ⟨Q, instPO, instFT, ⟨f⟩⟩ := exists_type0_orderIso P
  let _ : PartialOrder Q := instPO
  let _ : Fintype Q := instFT
  let IQ : LowerSet Q := ⟨f ⁻¹' (I : Set P), fun a b hab ha ↦ I.lower (f.le_iff_le.mpr hab) ha⟩
  have hIQ_img : f '' (IQ : Set Q) = (I : Set P) := f.toEquiv.image_preimage (I : Set P)
  have hIQ_ne : (IQ : Set Q).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hI
    exact ⟨f.symm x₀, by change f (f.symm x₀) ∈ I; simpa using hx₀⟩
  have hIQ_ncard : (IQ : Set Q).ncard = (I : Set P).ncard := by
    rw [← hIQ_img, Set.ncard_image_of_injective _ f.injective]
  have hmax_iff : ∀ q : Q, Maximal (· ∈ IQ) q ↔ Maximal (· ∈ I) (f q) := fun q ↦ by
    refine ⟨fun ⟨hq, hmax⟩ ↦ ⟨hq, fun y hy hqy ↦ ?_⟩, fun ⟨hq, hmax⟩ ↦ ⟨hq, fun r hr hqr ↦ ?_⟩⟩
    · have hy' : f.symm y ∈ IQ := by change f (f.symm y) ∈ I; simpa using hy
      have h1 : q ≤ f.symm y := f.le_iff_le.mp (by simpa using hqy)
      have h2 := hmax hy' h1
      simpa using f.le_iff_le.mpr h2
    · exact f.le_iff_le.mp (hmax hr (f.le_iff_le.mpr hqr))
  have hmax_img : f '' {q : Q | Maximal (· ∈ IQ) q} = {z : P | Maximal (· ∈ I) z} := by
    ext z
    refine ⟨fun ⟨q, hq, hqz⟩ ↦ hqz ▸ (hmax_iff q).mp hq,
      fun hz ↦ ⟨f.symm z, ?_, f.apply_symm_apply z⟩⟩
    exact (hmax_iff (f.symm z)).mpr (by simpa [f.apply_symm_apply] using hz)
  have hmax_ncard :
      {q : Q | Maximal (· ∈ IQ) q}.ncard = {z : P | Maximal (· ∈ I) z}.ncard := by
    rw [← hmax_img, Set.ncard_image_of_injective _ f.injective]
  obtain ⟨q, hqIQ, hleQ⟩ := hconj Q IQ hIQ_ne
  refine ⟨f q, hqIQ, ?_⟩
  have havg : avgExtHeight P (f q) = avgExtHeight Q q := OrderIso.avgExtHeight_eq f q
  rw [← hIQ_ncard, ← hmax_ncard, havg]
  exact hleQ

/-- Assuming `PaperLib.Order.KahnIdealHeightConjecture`, every nonempty lower set $I$ of a finite
poset $P$ contains a maximal element $x \in \max(I)$ satisfying
$|I| - |\max(I)| + 1 \le h_P(x)$. -/
theorem exists_maximal_sub_ncard_maximal_add_one_le_avgExtHeight
    (hconj : KahnIdealHeightConjecture)
    {P : Type*} [PartialOrder P] [Fintype P]
    (I : LowerSet P) (hI : (I : Set P).Nonempty) :
    ∃ x : P, Maximal (· ∈ I) x ∧
      ((I : Set P).ncard : ℝ) - ({z : P | Maximal (· ∈ I) z}.ncard : ℝ) + 1 ≤
        avgExtHeight P x := by
  obtain ⟨y, hyI, hle⟩ := exists_mem_sub_ncard_maximal_add_one_le_avgExtHeight hconj I hI
  obtain ⟨x, hyx, hxmax⟩ := (I : Set P).toFinite.exists_le_maximal hyI
  exact ⟨x, hxmax, hle.trans (avgExtHeight_le_of_le hyx)⟩

/-- Assuming `PaperLib.Order.KahnIdealHeightConjecture`, in every nonempty finite poset $P$, there
exists a maximal element $x$ (`IsMax x`) satisfying $|P| - |\max(P)| + 1 \le h_P(x)$. -/
theorem exists_isMax_card_sub_ncard_isMax_add_one_le_avgExtHeight
    (hconj : KahnIdealHeightConjecture)
    (P : Type*) [PartialOrder P] [Fintype P] [Nonempty P] :
    ∃ x : P, IsMax x ∧
      (Fintype.card P : ℝ) - ({z : P | IsMax z}.ncard : ℝ) + 1 ≤ avgExtHeight P x := by
  have htop : ((⊤ : LowerSet P) : Set P).Nonempty := by
    rw [LowerSet.coe_top]
    exact Set.univ_nonempty
  obtain ⟨x, hxmax, hle⟩ :=
    exists_maximal_sub_ncard_maximal_add_one_le_avgExtHeight hconj (⊤ : LowerSet P) htop
  have hmax_iff : ∀ z : P, Maximal (· ∈ (⊤ : LowerSet P)) z ↔ IsMax z := fun z ↦ by
    simp
  have hset : {z : P | Maximal (· ∈ (⊤ : LowerSet P)) z} = {z : P | IsMax z} :=
    Set.ext hmax_iff
  have hncard : ((⊤ : LowerSet P) : Set P).ncard = Fintype.card P := by
    rw [LowerSet.coe_top, Set.ncard_univ, Nat.card_eq_fintype_card]
  rw [hset, hncard] at hle
  exact ⟨x, (hmax_iff x).mp hxmax, hle⟩

/-- **Dual exterior-cut bound (minimal complement witness)**: assuming
`PaperLib.Order.KahnIdealHeightConjecture`, for every lower set $I$ of a finite poset $P$ whose
complement $(I : \mathrm{Set}\, P)^{\mathrm{c}}$ is nonempty, there exists a minimal element $y$ of
$(I : \mathrm{Set}\, P)^{\mathrm{c}}$ satisfying $h_P(y) \le |I| + |\min(P \setminus I)|$. -/
theorem exists_minimal_compl_avgExtHeight_le_add_ncard_minimal_compl
    (hconj : KahnIdealHeightConjecture)
    {P : Type*} [PartialOrder P] [Fintype P]
    (I : LowerSet P) (hcompl : ((I : Set P)ᶜ).Nonempty) :
    ∃ y : P, Minimal (· ∈ (I : Set P)ᶜ) y ∧
      avgExtHeight P y ≤
        ((I : Set P).ncard : ℝ) + ({w : P | Minimal (· ∈ (I : Set P)ᶜ) w}.ncard : ℝ) := by
  have hdual_ne : (complDualLowerSet I : Set Pᵒᵈ).Nonempty :=
    (complDualLowerSet_nonempty_iff I).mpr hcompl
  obtain ⟨z, hzmax, hle⟩ :=
    exists_maximal_sub_ncard_maximal_add_one_le_avgExtHeight hconj (complDualLowerSet I) hdual_ne
  obtain ⟨y, rfl⟩ := OrderDual.toDual.surjective z
  have hy_min : Minimal (· ∈ (I : Set P)ᶜ) y :=
    (maximal_mem_complDualLowerSet_iff I y).mp hzmax
  have hI_le : (I : Set P).ncard ≤ Fintype.card P := by
    calc
      (I : Set P).ncard ≤ (Set.univ : Set P).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
      _ = Fintype.card P := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  rw [ncard_complDualLowerSet I, Nat.cast_sub hI_le, ncard_maximal_complDualLowerSet I,
    avgExtHeight_orderDual P y] at hle
  exact ⟨y, hy_min, by linarith⟩

/-- **Dual exterior-cut bound (complement membership form)**: assuming
`PaperLib.Order.KahnIdealHeightConjecture`, for every lower set $I$ of a finite poset $P$ with
$(I : \mathrm{Set}\, P)^{\mathrm{c}}$ nonempty, there exists $y \notin I$ satisfying
$h_P(y) \le |I| + |\min(P \setminus I)|$. -/
theorem exists_notMem_avgExtHeight_le_add_ncard_minimal_compl
    (hconj : KahnIdealHeightConjecture)
    {P : Type*} [PartialOrder P] [Fintype P]
    (I : LowerSet P) (hcompl : ((I : Set P)ᶜ).Nonempty) :
    ∃ y ∉ I,
      avgExtHeight P y ≤
        ((I : Set P).ncard : ℝ) + ({w : P | Minimal (· ∈ (I : Set P)ᶜ) w}.ncard : ℝ) := by
  obtain ⟨y, hy_min, hle⟩ :=
    exists_minimal_compl_avgExtHeight_le_add_ncard_minimal_compl hconj I hcompl
  exact ⟨y, hy_min.prop, hle⟩

/-- Assuming `PaperLib.Order.KahnIdealHeightConjecture`, in every nonempty finite poset $P$, there
exists a minimal element $y$ (`IsMin y`) satisfying $h_P(y) \le |\min(P)|$. -/
theorem exists_isMin_avgExtHeight_le_ncard_isMin
    (hconj : KahnIdealHeightConjecture)
    (P : Type*) [PartialOrder P] [Fintype P] [Nonempty P] :
    ∃ y : P, IsMin y ∧ avgExtHeight P y ≤ ({w : P | IsMin w}.ncard : ℝ) := by
  have hcompl : (((⊥ : LowerSet P) : Set P)ᶜ).Nonempty := by
    rw [LowerSet.coe_bot, Set.compl_empty]
    exact Set.univ_nonempty
  obtain ⟨y, hy_min, hle⟩ :=
    exists_minimal_compl_avgExtHeight_le_add_ncard_minimal_compl hconj (⊥ : LowerSet P) hcompl
  have hmin_iff : ∀ w : P, Minimal (· ∈ (((⊥ : LowerSet P) : Set P)ᶜ)) w ↔ IsMin w := fun w ↦ by
    simp
  have hset : {w : P | Minimal (· ∈ (((⊥ : LowerSet P) : Set P)ᶜ)) w} = {w : P | IsMin w} :=
    Set.ext hmin_iff
  have hbot : ((⊥ : LowerSet P) : Set P).ncard = 0 := by simp
  rw [hset, hbot, Nat.cast_zero, zero_add] at hle
  exact ⟨y, (hmin_iff y).mp hy_min, hle⟩

/-- **Two-sided cut-boundary height comparison**: assuming
`PaperLib.Order.KahnIdealHeightConjecture`, for every nontrivial cut $(I, P \setminus I)$ of a
finite poset $P$ (`hI : (I : Set P).Nonempty`, `hcompl : ((I : Set P)ᶜ).Nonempty`), there exist
$x \in \max(I)$ and $y \in \min(P \setminus I)$ such that
$h_P(y) - h_P(x) \le |\max(I)| + |\min(P \setminus I)| - 1$. -/
theorem exists_maximal_minimal_compl_gap_le_boundary
    (hconj : KahnIdealHeightConjecture)
    {P : Type*} [PartialOrder P] [Fintype P]
    (I : LowerSet P) (hI : (I : Set P).Nonempty) (hcompl : ((I : Set P)ᶜ).Nonempty) :
    ∃ x y : P, Maximal (· ∈ I) x ∧ Minimal (· ∈ (I : Set P)ᶜ) y ∧
      avgExtHeight P y - avgExtHeight P x ≤
        ({z : P | Maximal (· ∈ I) z}.ncard : ℝ) +
          ({w : P | Minimal (· ∈ (I : Set P)ᶜ) w}.ncard : ℝ) - 1 := by
  obtain ⟨x, hxmax, hx⟩ := exists_maximal_sub_ncard_maximal_add_one_le_avgExtHeight hconj I hI
  obtain ⟨y, hymin, hy⟩ :=
    exists_minimal_compl_avgExtHeight_le_add_ncard_minimal_compl hconj I hcompl
  exact ⟨x, y, hxmax, hymin, by linarith⟩

/-! ### Unconditional base case and nonemptiness sharpness witness -/

/-- **Unconditional unique-minimum base case** (proved under standard Lean axioms): if a finite
poset $P$ has a unique minimal element (`{w : P | IsMin w}.ncard = 1`), then there exists a minimal
element $y$ with $h_P(y) = 1 \le |\min(P)|$. -/
theorem exists_isMin_avgExtHeight_le_ncard_isMin_of_ncard_eq_one
    {P : Type*} [PartialOrder P] [Fintype P]
    (hmin : {w : P | IsMin w}.ncard = 1) :
    ∃ y : P, IsMin y ∧ avgExtHeight P y ≤ ({w : P | IsMin w}.ncard : ℝ) := by
  obtain ⟨y₀, hy₀_eq⟩ := Set.ncard_eq_one.mp hmin
  have hy₀_min : IsMin y₀ := by
    have hmem : y₀ ∈ ({y₀} : Set P) := Set.mem_singleton y₀
    rwa [← hy₀_eq] at hmem
  have hy₀_le : ∀ x : P, y₀ ≤ x := fun x ↦ by
    obtain ⟨m, hmx, hm_max⟩ :=
      (Set.univ : Set Pᵒᵈ).toFinite.exists_le_maximal (Set.mem_univ (OrderDual.toDual x))
    have hm_isMin : OrderDual.ofDual m ∈ {w : P | IsMin w} := by simpa using hm_max
    rw [hy₀_eq, Set.mem_singleton_iff] at hm_isMin
    exact hm_isMin ▸ hmx
  refine ⟨y₀, hy₀_min, ?_⟩
  rw [avgExtHeight_eq_one_of_forall_le hy₀_le, hmin, Nat.cast_one]

/-- **Hypothesis-sharpness witness (`hI : (I : Set P).Nonempty`)**: when the nonemptiness
hypothesis on $I$ is omitted and $I = \bot$, no witness $x \in \bot$ can exist on any finite poset
$P$ (in particular on nonempty posets such as `Fin 1`). -/
theorem not_exists_mem_bot_sub_ncard_maximal_add_one_le_avgExtHeight
    (P : Type*) [PartialOrder P] [Fintype P] :
    ¬ ∃ x ∈ (⊥ : LowerSet P),
        (((⊥ : LowerSet P) : Set P).ncard : ℝ) -
          ({z : P | Maximal (· ∈ (⊥ : LowerSet P)) z}.ncard : ℝ) + 1 ≤ avgExtHeight P x := by
  rintro ⟨x, hx, _⟩
  exact hx

end PaperLib.Order
