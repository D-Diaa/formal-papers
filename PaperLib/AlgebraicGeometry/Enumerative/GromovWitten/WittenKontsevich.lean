module

public import PaperLib.AlgebraicGeometry.Enumerative.GromovWitten.VirtualDimension
public import Mathlib.Data.Multiset.Sort

import Mathlib.Tactic.Positivity

/-!
# Higher-Genus Witten--Kontsevich Descendant Correlators and the DVV Recursion

This module formalizes higher-genus gravitational $\psi$-class intersection numbers
$\langle \tau_{d_1} \cdots \tau_{d_n} \rangle_g \in \mathbb{Q}$ on the Deligne--Mumford moduli
stacks $\overline{\mathcal{M}}_{g,n}$ of stable pointed curves via the
Dijkgraaf--Verlinde--Verlinde (DVV) Virasoro recursion, following
(`\label{sec:ag-gw-witten-kontsevich}`).

1. **Recursive DVV construction and selection rules
   (`\label{def:ag-gw-witten-kontsevich-correlator}`)**:
   `PaperLib.AlgebraicGeometry.sortedSubmultiset`,
   `PaperLib.AlgebraicGeometry.wittenKontsevichPsi` on `Multiset ℕ`, and its finite-type wrapper
   `PaperLib.AlgebraicGeometry.wittenKontsevichPsiFun`, vanishing on unstable pairs
   (`2g + n ≤ 2`) and off the virtual-dimension hyperplane (`∑ d_i + 3 ≠ 3g + n`), with base
   normalizations `⟨τ_0^3⟩_0 = 1` and `⟨τ_1⟩_1 = 1 / 24`.
2. **String ($L_{-1}$), dilaton ($L_0$), and DVV Virasoro ($L_{m-1}$) equations
   (`\label{thm:ag-gw-dvv-string-dilaton}`)**:
   `wittenKontsevichPsi_cons_zero`, `wittenKontsevichPsi_cons_one`,
   `mul_wittenKontsevichPsi_cons_of_forall_le`, and `wittenKontsevichPsi_dvv_of_forall_le`,
   together with concrete evaluations in genera `0`, `1`, and `2` (`⟨τ_0 τ_2⟩_1 = 1 / 24`,
   `⟨τ_1^2⟩_1 = 1 / 24`, `⟨τ_0^2 τ_3⟩_1 = 1 / 24`, `⟨τ_4⟩_2 = 1 / 1152`,
   `⟨τ_2 τ_3⟩_2 = 29 / 5760`, `⟨τ_2^3⟩_2 = 7 / 240`).
3. **Permutation symmetry and genus-zero multinomial agreement
   (`\label{thm:ag-gw-dvv-string-dilaton}`)**:
   bijection invariance `wittenKontsevichPsiFun_comp_equiv`, indexed string and dilaton equations,
   exact agreement `wittenKontsevichPsiFun_zero_eq_genusZeroPsiCorrelator` with
   `PaperLib.AlgebraicGeometry.genusZeroPsiCorrelator`, and `[Nontrivial]` positive/negative
   witnesses.

## Main declarations

* `PaperLib.AlgebraicGeometry.sortedSubmultiset`,
  `PaperLib.AlgebraicGeometry.wittenKontsevichPsi`,
  `PaperLib.AlgebraicGeometry.wittenKontsevichPsiFun`
* `PaperLib.AlgebraicGeometry.wittenKontsevichPsi_of_unstable`,
  `PaperLib.AlgebraicGeometry.wittenKontsevichPsi_of_sum_ne`
* `PaperLib.AlgebraicGeometry.wittenKontsevichPsi_zero_three`,
  `PaperLib.AlgebraicGeometry.wittenKontsevichPsi_one_one`,
  `PaperLib.AlgebraicGeometry.wittenKontsevichPsi_one_zero_two`,
  `PaperLib.AlgebraicGeometry.wittenKontsevichPsi_one_one_one`,
  `PaperLib.AlgebraicGeometry.wittenKontsevichPsi_two_four`,
  `PaperLib.AlgebraicGeometry.wittenKontsevichPsi_two_two_three`,
  `PaperLib.AlgebraicGeometry.wittenKontsevichPsi_two_two_two`
* `PaperLib.AlgebraicGeometry.wittenKontsevichPsi_cons_zero`,
  `PaperLib.AlgebraicGeometry.wittenKontsevichPsi_cons_one`,
  `PaperLib.AlgebraicGeometry.mul_wittenKontsevichPsi_cons_of_forall_le`,
  `PaperLib.AlgebraicGeometry.wittenKontsevichPsi_dvv_of_forall_le`
* `PaperLib.AlgebraicGeometry.wittenKontsevichPsiFun_comp_equiv`,
  `PaperLib.AlgebraicGeometry.wittenKontsevichPsiFun_of_unstable`,
  `PaperLib.AlgebraicGeometry.wittenKontsevichPsiFun_of_sum_ne`,
  `PaperLib.AlgebraicGeometry.wittenKontsevichPsiFun_zero_eq_genusZeroPsiCorrelator`
-/

public section

open scoped Nat

namespace PaperLib.AlgebraicGeometry

/-! ### Canonical sorted submultisets for ordered marked-point bipartitions -/

/-- Canonical submultiset of `S : Multiset ℕ` indexed by a subset `T : Finset (Fin S.card)` of
positions in the non-decreasing list `S.sort (· ≤ ·)`, parameterizing the $2^{|S|}$ ordered
marked-point bipartitions `S|_T ⊔ S|_{Tᶜ} = S` in the DVV Virasoro recursion. -/
@[expose] def sortedSubmultiset (S : Multiset ℕ) (T : Finset (Fin S.card)) : Multiset ℕ :=
  T.val.map fun i ↦ (S.sort (· ≤ ·))[i.1]'(by rw [Multiset.length_sort]; exact i.2)

/-- Definitional unfolding of `sortedSubmultiset`. -/
lemma sortedSubmultiset_def (S : Multiset ℕ) (T : Finset (Fin S.card)) :
    sortedSubmultiset S T =
      T.val.map fun i ↦ (S.sort (· ≤ ·))[i.1]'(by rw [Multiset.length_sort]; exact i.2) := rfl

/-- The cardinality of `sortedSubmultiset S T` equals `T.card`. -/
@[simp, grind =]
theorem card_sortedSubmultiset (S : Multiset ℕ) (T : Finset (Fin S.card)) :
    (sortedSubmultiset S T).card = T.card := by simp [sortedSubmultiset_def]

/-- The empty index subset selects the empty submultiset `0`. -/
@[simp, grind =]
theorem sortedSubmultiset_empty (S : Multiset ℕ) : sortedSubmultiset S ∅ = 0 := by
  simp [sortedSubmultiset_def]

/-- Complementary index subsets `T` and `Tᶜ` partition the total sum of `S`. -/
theorem sum_sortedSubmultiset_add_compl (S : Multiset ℕ) (T : Finset (Fin S.card)) :
    (sortedSubmultiset S T).sum + (sortedSubmultiset S Tᶜ).sum = S.sum := by
  let l := S.sort (· ≤ ·)
  have hl_len : S.card = l.length := (Multiset.length_sort (· ≤ ·)).symm
  let f : Fin S.card → ℕ := fun i ↦ l[i.1]'(by omega)
  change (∑ i ∈ T, f i) + (∑ i ∈ Tᶜ, f i) = S.sum
  rw [Finset.sum_add_sum_compl]
  have hfn : ∑ i : Fin S.card, f i = ∑ j : Fin l.length, l[j.1] :=
    (finCongr hl_len).sum_comp (fun j : Fin l.length ↦ l[j.1])
  rw [hfn, ← List.sum_ofFn, List.ofFn_getElem]
  have hsort : Multiset.ofList l = S := S.sort_eq (· ≤ ·)
  simpa using congrArg Multiset.sum hsort

private lemma sortedSubmultiset_eq_replicate {S : Multiset ℕ} {v : ℕ}
    (hv : ∀ x ∈ S, x = v) (T : Finset (Fin S.card)) :
    sortedSubmultiset S T = Multiset.replicate T.card v := by
  rw [Multiset.eq_replicate]
  refine ⟨card_sortedSubmultiset S T, fun x hx ↦ ?_⟩
  rw [sortedSubmultiset_def] at hx
  rcases Multiset.mem_map.mp hx with ⟨i, -, rfl⟩
  exact hv _ ((Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))

/-! ### Recursive definition, selection rules, and base normalizations -/

/-- The **higher-genus Witten--Kontsevich gravitational descendant correlator**
`⟨τ_{d_1} ⋯ τ_{d_n}⟩_g ∈ ℚ` for genus `g : ℕ` and exponent multiset `d : Multiset ℕ`, defined by
well-founded recursion on `2 * g + d.card` via the stability and virtual-dimension selection rules,
the base normalizations `⟨τ_0^3⟩_0 = 1` and `⟨τ_1⟩_1 = 1 / 24`, the string ($L_{-1}$) and dilaton
($L_0$) equations, and the Dijkgraaf--Verlinde--Verlinde (DVV) Virasoro ($L_{m-1}$) recursion at
the minimum entry `m ≥ 2` of `d`. -/
@[expose] def wittenKontsevichPsi (g : ℕ) (d : Multiset ℕ) : ℚ :=
  if hstab : 2 * g + d.card ≤ 2 then 0
  else if hdim : d.sum + 3 ≠ 3 * g + d.card then 0
  else if g = 0 ∧ d = {0, 0, 0} then 1
  else if g = 1 ∧ d = {1} then 1 / 24
  else if h0 : 0 ∈ d then
    ((d.erase 0).attach.map fun ⟨k, hk⟩ ↦
      if 1 ≤ k then
        have h1 : ((d.erase 0).erase k).card + 1 = (d.erase 0).card :=
          Multiset.card_erase_add_one hk
        have h2 : (d.erase 0).card + 1 = d.card := Multiset.card_erase_add_one h0
        wittenKontsevichPsi g (((d.erase 0).erase k).cons (k - 1))
      else 0).sum
  else if h1 : 1 ∈ d then
    have h2 : (d.erase 1).card + 1 = d.card := Multiset.card_erase_add_one h1
    (2 * (g : ℚ) - 2 + ((d.erase 1).card : ℚ)) * wittenKontsevichPsi g (d.erase 1)
  else
    have hd_pos : 0 < d.card := by
      by_contra hcard0
      have hd0 : d = 0 := Multiset.card_eq_zero.mp (by omega)
      subst hd0; simp at hstab hdim; omega
    have hd_ne : d.toFinset.Nonempty :=
      Multiset.toFinset_nonempty.mpr (Multiset.card_pos.mp hd_pos)
    let m := d.toFinset.min' hd_ne
    have hm : m ∈ d := Multiset.mem_toFinset.mp (Finset.min'_mem d.toFinset hd_ne)
    have hScard : (d.erase m).card + 1 = d.card := Multiset.card_erase_add_one hm
    (((d.erase m).attach.map fun ⟨k, hk⟩ ↦
        have h1 : ((d.erase m).erase k).card + 1 = (d.erase m).card :=
          Multiset.card_erase_add_one hk
        (((2 * m + 2 * k - 1)‼ : ℚ) / ((2 * k - 1)‼ : ℚ)) *
          wittenKontsevichPsi g (((d.erase m).erase k).cons (m + k - 1))).sum +
      (1 / 2 : ℚ) * ∑ a ∈ Finset.range (m - 1),
        (((2 * a + 1)‼ : ℚ) * ((2 * (m - 2 - a) + 1)‼ : ℚ)) *
          ((if hg : 1 ≤ g then wittenKontsevichPsi (g - 1) (a ::ₘ (m - 2 - a) ::ₘ d.erase m)
            else 0) +
            ∑ g₁ ∈ (Finset.range (g + 1)).attach,
              ∑ T : Finset (Fin (d.erase m).card),
                if hsp : 3 ≤ 2 * g₁.1 + (T.card + 1) ∧
                    3 ≤ 2 * (g - g₁.1) + (Tᶜ.card + 1) then
                  have hTc : T.card + Tᶜ.card = (d.erase m).card := by
                    have hadd := Finset.card_add_card_compl T
                    rwa [Fintype.card_fin] at hadd
                  have hg1_lt : g₁.1 < g + 1 := Finset.mem_range.mp g₁.2
                  wittenKontsevichPsi g₁.1 (a ::ₘ sortedSubmultiset (d.erase m) T) *
                    wittenKontsevichPsi (g - g₁.1)
                      ((m - 2 - a) ::ₘ sortedSubmultiset (d.erase m) Tᶜ)
                else 0)) / ((2 * m + 1)‼ : ℚ)
termination_by 2 * g + d.card
decreasing_by
  all_goals
    try simp_all +zetaDelta only [Multiset.card_cons, card_sortedSubmultiset]
    omega

/-- **Unstable curve vanishing**: whenever `2 * g + d.card ≤ 2` (`2g - 2 + n ≤ 0`), the
Witten--Kontsevich descendant correlator vanishes. -/
@[simp, grind =]
theorem wittenKontsevichPsi_of_unstable {g : ℕ} {d : Multiset ℕ}
    (h : 2 * g + d.card ≤ 2) : wittenKontsevichPsi g d = 0 := by
  rw [wittenKontsevichPsi, dite_eq_left h]

/-- **Virtual-dimension selection rule**: outside the hyperplane `d.sum + 3 = 3 * g + d.card`
(`∑ d_i = 3g - 3 + n`), the Witten--Kontsevich descendant correlator vanishes. -/
@[simp, grind =]
theorem wittenKontsevichPsi_of_sum_ne {g : ℕ} {d : Multiset ℕ}
    (h : d.sum + 3 ≠ 3 * g + d.card) : wittenKontsevichPsi g d = 0 := by
  rw [wittenKontsevichPsi]; split_ifs <;> rfl

/-- With zero markings (`d = 0`), every Witten--Kontsevich descendant correlator vanishes. -/
@[simp, grind =]
theorem wittenKontsevichPsi_zero_right (g : ℕ) : wittenKontsevichPsi g 0 = 0 := by
  by_cases hg : g ≤ 1
  · exact wittenKontsevichPsi_of_unstable (by simp; omega)
  · exact wittenKontsevichPsi_of_sum_ne (by simp; omega)

/-- **Genus-zero three-point normalization**: `⟨τ_0^3⟩_0 = 1`. -/
@[simp, grind =]
theorem wittenKontsevichPsi_zero_three : wittenKontsevichPsi 0 (0 ::ₘ 0 ::ₘ {0}) = 1 := by
  rw [show (0 ::ₘ 0 ::ₘ {0} : Multiset ℕ) = {0, 0, 0} from rfl, wittenKontsevichPsi]
  norm_num

/-- **Genus-one one-point normalization**: `⟨τ_1⟩_1 = 1 / 24`. -/
@[simp, grind =]
theorem wittenKontsevichPsi_one_one : wittenKontsevichPsi 1 {1} = 1 / 24 := by
  rw [wittenKontsevichPsi]; simp

/-! ### Higher-genus string ($L_{-1}$) and dilaton ($L_0$) equations -/

private lemma sum_erase_cons_eq {S : Multiset ℕ} {k v : ℕ} (hk : k ∈ S) :
    ((S.erase k).cons v).sum = S.sum - k + v := by
  have hsum : k + (S.erase k).sum = S.sum := by
    simpa [Multiset.sum_cons] using congrArg Multiset.sum (Multiset.cons_erase hk)
  rw [Multiset.sum_cons]; omega

private lemma eq_replicate_zero_of_sum_eq_zero {d : Multiset ℕ} (hsum : d.sum = 0) :
    d = Multiset.replicate d.card 0 := by
  refine Multiset.eq_replicate.mpr ⟨rfl, fun x hx ↦ ?_⟩
  have hle : x ≤ d.sum := Multiset.le_sum_of_mem hx
  omega

/-- **Higher-genus string ($L_{-1}$ puncture) equation**: for any `g : ℕ` and `d : Multiset ℕ`
satisfying the stability condition `3 ≤ 2 * g + d.card`, inserting a `τ_0` marking equals the sum
over `k ∈ d` (with multiplicity) with `1 ≤ k` of the correlator obtained by decrementing `k` to
`k - 1`. -/
theorem wittenKontsevichPsi_cons_zero {g : ℕ} {d : Multiset ℕ} (h : 3 ≤ 2 * g + d.card) :
    wittenKontsevichPsi g (0 ::ₘ d) =
      (d.map fun k ↦
        if 1 ≤ k then wittenKontsevichPsi g ((d.erase k).cons (k - 1)) else 0).sum := by
  let f : ℕ → ℚ := fun k ↦
    if 1 ≤ k then wittenKontsevichPsi g ((d.erase k).cons (k - 1)) else 0
  change wittenKontsevichPsi g (0 ::ₘ d) = (d.map f).sum
  by_cases hdim : (0 ::ₘ d).sum + 3 = 3 * g + (0 ::ₘ d).card
  · have hstab : ¬ (2 * g + (0 ::ₘ d).card ≤ 2) := by simp only [Multiset.card_cons]; omega
    have hnot0 : ¬ (g = 0 ∧ (0 ::ₘ d : Multiset ℕ) = {0, 0, 0}) := by
      rintro ⟨rfl, heq⟩
      have hcard := congrArg Multiset.card heq
      simp only [Multiset.card_cons, Multiset.insert_eq_cons, Multiset.card_singleton] at hcard
      omega
    have hnot1 : ¬ (g = 1 ∧ (0 ::ₘ d : Multiset ℕ) = {1}) := by
      rintro ⟨-, heq⟩
      have hmem : (0 : ℕ) ∈ ({1} : Multiset ℕ) := heq ▸ Multiset.mem_cons_self 0 d
      simp at hmem
    have hmem0 : (0 : ℕ) ∈ (0 ::ₘ d) := Multiset.mem_cons_self 0 d
    rw [wittenKontsevichPsi, dite_eq_right hstab, dite_eq_right (not_not.mpr hdim),
      ite_eq_right hnot0, ite_eq_right hnot1, dite_eq_left hmem0]
    let f' : ℕ → ℚ := fun k ↦
      if 1 ≤ k then wittenKontsevichPsi g ((((0 ::ₘ d).erase 0).erase k).cons (k - 1)) else 0
    rw [Multiset.attach_map_val' ((0 ::ₘ d).erase 0) f']
    simp only [f', f, Multiset.erase_cons_head]
  · rw [wittenKontsevichPsi_of_sum_ne hdim]; symm
    rw [← Multiset.attach_map_val' d f]
    refine Multiset.sum_eq_zero fun x hx ↦ ?_
    rcases Multiset.mem_map.mp hx with ⟨⟨k, hk⟩, -, rfl⟩
    dsimp only [f]
    split_ifs with hk1
    · refine wittenKontsevichPsi_of_sum_ne ?_
      have hsumk := sum_erase_cons_eq hk (v := k - 1)
      have hcardk : ((d.erase k).cons (k - 1)).card = d.card := by
        rw [Multiset.card_cons, Multiset.card_erase_add_one hk]
      have hkle : k ≤ d.sum := Multiset.le_sum_of_mem hk
      simp only [Multiset.sum_cons, zero_add, Multiset.card_cons] at hdim
      omega
    · rfl

/-- Genus-one two-point evaluation `⟨τ_0 τ_2⟩_1 = 1 / 24`. -/
@[simp, grind =]
theorem wittenKontsevichPsi_one_zero_two : wittenKontsevichPsi 1 (0 ::ₘ {2}) = 1 / 24 := by
  rw [wittenKontsevichPsi_cons_zero (by simp)]
  simp [wittenKontsevichPsi_one_one]

/-- Genus-one two-point evaluation `⟨τ_2 τ_0⟩_1 = 1 / 24` (swapped order). -/
@[simp, grind =]
theorem wittenKontsevichPsi_one_two_zero : wittenKontsevichPsi 1 (2 ::ₘ {0}) = 1 / 24 := by
  rw [show (2 ::ₘ {0} : Multiset ℕ) = 0 ::ₘ {2} from Multiset.cons_swap 2 0 0,
    wittenKontsevichPsi_one_zero_two]

/-- Genus-one three-point evaluation `⟨τ_0^2 τ_3⟩_1 = 1 / 24`. -/
@[simp, grind =]
theorem wittenKontsevichPsi_one_zero_zero_three :
    wittenKontsevichPsi 1 (0 ::ₘ 0 ::ₘ {3}) = 1 / 24 := by
  rw [wittenKontsevichPsi_cons_zero (by simp)]
  simp

/-- **Higher-genus dilaton ($L_0$) equation**: for any `g : ℕ` and `d : Multiset ℕ` satisfying the
stability condition `3 ≤ 2 * g + d.card`, inserting a `τ_1` marking multiplies the correlator by
the Euler-characteristic factor `2 * g - 2 + d.card`. -/
theorem wittenKontsevichPsi_cons_one {g : ℕ} {d : Multiset ℕ} (h : 3 ≤ 2 * g + d.card) :
    wittenKontsevichPsi g (1 ::ₘ d) =
      (2 * (g : ℚ) - 2 + (d.card : ℚ)) * wittenKontsevichPsi g d := by
  suffices ∀ n : ℕ, ∀ d : Multiset ℕ, d.card = n → 3 ≤ 2 * g + d.card →
      wittenKontsevichPsi g (1 ::ₘ d) =
        (2 * (g : ℚ) - 2 + (d.card : ℚ)) * wittenKontsevichPsi g d from
    this d.card d rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro d hdn hstab_d
    by_cases hsel : d.sum + 3 = 3 * g + d.card
    · by_cases h0 : 0 ∈ d
      · let S := d.erase 0
        have hd_eq : 0 ::ₘ S = d := Multiset.cons_erase h0
        have hScard : S.card + 1 = d.card := Multiset.card_erase_add_one h0
        by_cases hSstab : 3 ≤ 2 * g + S.card
        · have hswap : 1 ::ₘ d = 0 ::ₘ (1 ::ₘ S) := by rw [← hd_eq, Multiset.cons_swap]
          let f₁ : ℕ → ℚ := fun k ↦
            if 1 ≤ k then wittenKontsevichPsi g (((1 ::ₘ S).erase k).cons (k - 1)) else 0
          let f₀ : ℕ → ℚ := fun k ↦
            if 1 ≤ k then wittenKontsevichPsi g ((S.erase k).cons (k - 1)) else 0
          rw [hswap, wittenKontsevichPsi_cons_zero (by simp; omega)]
          change ((1 ::ₘ S).map f₁).sum = _
          rw [Multiset.map_cons, Multiset.sum_cons]
          have hhead : f₁ 1 = wittenKontsevichPsi g d := by simp [f₁, hd_eq]
          have htail : S.map f₁ = S.map (fun k ↦ (2 * (g : ℚ) - 2 + (S.card : ℚ)) * f₀ k) := by
            rw [← Multiset.attach_map_val' S f₁,
              ← Multiset.attach_map_val' S (fun k ↦ (2 * (g : ℚ) - 2 + (S.card : ℚ)) * f₀ k)]
            refine Multiset.map_congr rfl fun ⟨k, hk⟩ _ ↦ ?_
            dsimp only [f₁, f₀]
            split_ifs with hk1
            · have her : (1 ::ₘ S).erase k = 1 ::ₘ S.erase k :=
                Multiset.erase_cons_tail_of_mem hk
              have hcons : ((1 ::ₘ S.erase k).cons (k - 1)) = 1 ::ₘ ((S.erase k).cons (k - 1)) :=
                Multiset.cons_swap (k - 1) 1 (S.erase k)
              have hkcard : ((S.erase k).cons (k - 1)).card = S.card := by
                rw [Multiset.card_cons, Multiset.card_erase_add_one hk]
              rw [her, hcons, ih S.card (by omega) _ hkcard (by omega), hkcard]
            · ring
          rw [hhead, htail, Multiset.sum_map_mul_left,
            show (S.map f₀).sum = wittenKontsevichPsi g (0 ::ₘ S) from
              (wittenKontsevichPsi_cons_zero hSstab).symm,
            hd_eq, ← hScard]
          push_cast; ring
        · have hg0 : g = 0 ∧ d.card = 3 := by
            by_cases hg1 : 1 ≤ g
            · have hg_eq : g = 1 := by omega
              have hSe : S = 0 := Multiset.card_eq_zero.mp (by omega)
              have hd0 : d = {0} := by rw [← hd_eq, hSe]; rfl
              subst hg_eq hd0; simp at hsel
            · exact ⟨by omega, by omega⟩
          rcases hg0 with ⟨rfl, hdcard3⟩
          have hd3 : d = {0, 0, 0} := by
            have hrep := eq_replicate_zero_of_sum_eq_zero (d := d) (by omega)
            rwa [hdcard3] at hrep
          subst hd3
          have h1000 : (1 ::ₘ ({0, 0, 0} : Multiset ℕ)) = 0 ::ₘ {1, 0, 0} :=
            Multiset.cons_swap 1 0 {0, 0}
          rw [h1000, wittenKontsevichPsi_cons_zero (by simp)]
          simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
            Multiset.erase_cons_head, Multiset.sum_cons, Multiset.sum_singleton,
            Multiset.card_cons, Multiset.card_singleton]
          norm_num
      · have hstab1 : ¬ (2 * g + (1 ::ₘ d).card ≤ 2) := by simp only [Multiset.card_cons]; omega
        have hdim1 : (1 ::ₘ d).sum + 3 = 3 * g + (1 ::ₘ d).card := by
          simp only [Multiset.sum_cons, Multiset.card_cons]; omega
        have hnot0 : ¬ (g = 0 ∧ (1 ::ₘ d : Multiset ℕ) = {0, 0, 0}) := by
          rintro ⟨-, heq⟩
          have hmem : (1 : ℕ) ∈ ({0, 0, 0} : Multiset ℕ) := heq ▸ Multiset.mem_cons_self 1 d
          simp at hmem
        have hnot1 : ¬ (g = 1 ∧ (1 ::ₘ d : Multiset ℕ) = {1}) := by
          rintro ⟨rfl, heq⟩
          have hcard := congrArg Multiset.card heq
          simp only [Multiset.card_cons, Multiset.card_singleton] at hcard; omega
        have hnot0' : (0 : ℕ) ∉ (1 ::ₘ d) := by simp [h0]
        rw [wittenKontsevichPsi, dite_eq_right hstab1, dite_eq_right (not_not.mpr hdim1),
          ite_eq_right hnot0, ite_eq_right hnot1, dite_eq_right hnot0',
          dite_eq_left (Multiset.mem_cons_self 1 d)]
        simp only [Multiset.erase_cons_head]
    · have hdim1 : (1 ::ₘ d).sum + 3 ≠ 3 * g + (1 ::ₘ d).card := by
        simp only [Multiset.sum_cons, Multiset.card_cons]; omega
      rw [wittenKontsevichPsi_of_sum_ne hdim1, wittenKontsevichPsi_of_sum_ne hsel, mul_zero]

/-- Genus-one two-point evaluation `⟨τ_1^2⟩_1 = 1 / 24`. -/
@[simp, grind =]
theorem wittenKontsevichPsi_one_one_one : wittenKontsevichPsi 1 (1 ::ₘ {1}) = 1 / 24 := by
  rw [wittenKontsevichPsi_cons_one (by simp)]
  norm_num [wittenKontsevichPsi_one_one]

/-! ### The DVV Virasoro ($L_{m-1}$) recursion and genus-two benchmark evaluations -/

private lemma min'_toFinset_cons_eq {m : ℕ} {S : Multiset ℕ} (hS : ∀ k ∈ S, m ≤ k)
    (hne : (m ::ₘ S).toFinset.Nonempty) :
    (m ::ₘ S).toFinset.min' hne = m := by
  refine le_antisymm
    (Finset.min'_le _ m (Multiset.mem_toFinset.mpr (Multiset.mem_cons_self m S))) ?_
  refine Finset.le_min' _ _ _ fun x hx ↦ ?_
  rcases Multiset.mem_cons.mp (Multiset.mem_toFinset.mp hx) with rfl | hxS
  · exact le_rfl
  · exact hS x hxS

/-- **Dijkgraaf--Verlinde--Verlinde (DVV) Virasoro ($L_{m-1}$) recursion (multiplicative form)**:
for any genus `g : ℕ`, minimum exponent `m ≥ 2`, and multiset `S : Multiset ℕ` with
`∀ k ∈ S, m ≤ k`, `(2m + 1)!! * ⟨τ_m τ_S⟩_g` equals the DVV merge, genus-reduction, and ordered
marked-point bipartition sum. -/
theorem mul_wittenKontsevichPsi_cons_of_forall_le (g : ℕ) {m : ℕ} {S : Multiset ℕ}
    (hm : 2 ≤ m) (hS : ∀ k ∈ S, m ≤ k) :
    ((2 * m + 1)‼ : ℚ) * wittenKontsevichPsi g (m ::ₘ S) =
      (S.map fun k ↦
        (((2 * m + 2 * k - 1)‼ : ℚ) / ((2 * k - 1)‼ : ℚ)) *
          wittenKontsevichPsi g ((S.erase k).cons (m + k - 1))).sum +
      (1 / 2 : ℚ) * ∑ a ∈ Finset.range (m - 1),
        (((2 * a + 1)‼ : ℚ) * ((2 * (m - 2 - a) + 1)‼ : ℚ)) *
          ((if 1 ≤ g then wittenKontsevichPsi (g - 1) (a ::ₘ (m - 2 - a) ::ₘ S) else 0) +
            ∑ g₁ ∈ Finset.range (g + 1),
              ∑ T : Finset (Fin S.card),
                wittenKontsevichPsi g₁ (a ::ₘ sortedSubmultiset S T) *
                wittenKontsevichPsi (g - g₁) ((m - 2 - a) ::ₘ sortedSubmultiset S Tᶜ)) := by
  let fMerge : ℕ → ℚ := fun k ↦
    (((2 * m + 2 * k - 1)‼ : ℚ) / ((2 * k - 1)‼ : ℚ)) *
      wittenKontsevichPsi g ((S.erase k).cons (m + k - 1))
  by_cases hstab : 2 * g + (m ::ₘ S).card ≤ 2
  · rw [wittenKontsevichPsi_of_unstable hstab, mul_zero]; symm
    have hg0 : g = 0 := by simp only [Multiset.card_cons] at hstab; omega
    have hSc1 : S.card ≤ 1 := by simp only [Multiset.card_cons] at hstab; omega
    have hmerge0 : (S.map fMerge).sum = 0 := by
      rw [← Multiset.attach_map_val' S fMerge]
      refine Multiset.sum_eq_zero fun x hx ↦ ?_
      rcases Multiset.mem_map.mp hx with ⟨⟨k, hk⟩, -, rfl⟩
      have hkcard : ((S.erase k).cons (m + k - 1)).card = S.card := by
        rw [Multiset.card_cons, Multiset.card_erase_add_one hk]
      dsimp only [fMerge]
      rw [wittenKontsevichPsi_of_unstable (by omega), mul_zero]
    have hquad0 :
        ∑ a ∈ Finset.range (m - 1),
          (((2 * a + 1)‼ : ℚ) * ((2 * (m - 2 - a) + 1)‼ : ℚ)) *
            ((if 1 ≤ g then wittenKontsevichPsi (g - 1) (a ::ₘ (m - 2 - a) ::ₘ S) else 0) +
              ∑ g₁ ∈ Finset.range (g + 1),
                ∑ T : Finset (Fin S.card),
                  wittenKontsevichPsi g₁ (a ::ₘ sortedSubmultiset S T) *
                  wittenKontsevichPsi (g - g₁) ((m - 2 - a) ::ₘ sortedSubmultiset S Tᶜ)) = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hg_if : (if 1 ≤ g then wittenKontsevichPsi (g - 1) (a ::ₘ (m - 2 - a) ::ₘ S) else 0) =
          0 := by simp [hg0]
      have hsp0 :
          ∑ g₁ ∈ Finset.range (g + 1),
            ∑ T : Finset (Fin S.card),
              wittenKontsevichPsi g₁ (a ::ₘ sortedSubmultiset S T) *
              wittenKontsevichPsi (g - g₁) ((m - 2 - a) ::ₘ sortedSubmultiset S Tᶜ) = 0 := by
        refine Finset.sum_eq_zero fun g₁ hg₁ ↦ Finset.sum_eq_zero fun T _ ↦ ?_
        have hg1_lt : g₁ < g + 1 := Finset.mem_range.mp hg₁
        have hg1_0 : g₁ = 0 := by omega
        have hTc : T.card + Tᶜ.card = S.card := by
          have hadd := Finset.card_add_card_compl T
          rwa [Fintype.card_fin] at hadd
        rw [hg1_0, wittenKontsevichPsi_of_unstable (by simp; omega), zero_mul]
      rw [hg_if, hsp0, add_zero, mul_zero]
    change (S.map fMerge).sum + (1 / 2 : ℚ) * _ = 0
    rw [hmerge0, hquad0, mul_zero, add_zero]
  · by_cases hdim : (m ::ₘ S).sum + 3 = 3 * g + (m ::ₘ S).card
    · have hnot000 : ¬ (g = 0 ∧ (m ::ₘ S : Multiset ℕ) = {0, 0, 0}) := by
        rintro ⟨-, heq⟩
        have hmem : m ∈ ({0, 0, 0} : Multiset ℕ) := heq ▸ Multiset.mem_cons_self m S
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
        omega
      have hnot1 : ¬ (g = 1 ∧ (m ::ₘ S : Multiset ℕ) = {1}) := by
        rintro ⟨-, heq⟩
        have hmem : m ∈ ({1} : Multiset ℕ) := heq ▸ Multiset.mem_cons_self m S
        simp only [Multiset.mem_singleton] at hmem; omega
      have hno0 : (0 : ℕ) ∉ (m ::ₘ S) := fun hmem ↦ by
        rcases Multiset.mem_cons.mp hmem with h0m | h0S
        · omega
        · exact absurd (hS 0 h0S) (by omega)
      have hno1 : (1 : ℕ) ∉ (m ::ₘ S) := fun hmem ↦ by
        rcases Multiset.mem_cons.mp hmem with h1m | h1S
        · omega
        · exact absurd (hS 1 h1S) (by omega)
      rw [wittenKontsevichPsi, dite_eq_right hstab, dite_eq_right (not_not.mpr hdim),
        ite_eq_right hnot000, ite_eq_right hnot1, dite_eq_right hno0, dite_eq_right hno1]
      dsimp only
      rw [min'_toFinset_cons_eq hS]
      have hdf_ne : ((2 * m + 1)‼ : ℚ) ≠ 0 := by positivity
      rw [mul_div_cancel₀ _ hdf_ne, show (m ::ₘ S).erase m = S from Multiset.erase_cons_head m S,
        Multiset.attach_map_val' S fMerge]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      congr 1; simp only [dite_eq_ite]; congr 1
      rw [Finset.sum_attach (Finset.range (g + 1)) (fun g₁ ↦
        ∑ T : Finset (Fin S.card),
          if 3 ≤ 2 * g₁ + (T.card + 1) ∧ 3 ≤ 2 * (g - g₁) + (Tᶜ.card + 1) then
            wittenKontsevichPsi g₁ (a ::ₘ sortedSubmultiset S T) *
              wittenKontsevichPsi (g - g₁) ((m - 2 - a) ::ₘ sortedSubmultiset S Tᶜ)
          else 0)]
      refine Finset.sum_congr rfl fun g₁ _ ↦ Finset.sum_congr rfl fun T _ ↦ ?_
      split_ifs with hsp
      · rfl
      · symm; push Not at hsp
        by_cases hleft : 3 ≤ 2 * g₁ + (T.card + 1)
        · have hr0 : wittenKontsevichPsi (g - g₁) ((m - 2 - a) ::ₘ sortedSubmultiset S Tᶜ) = 0 :=
            wittenKontsevichPsi_of_unstable (by simp; omega)
          rw [hr0, mul_zero]
        · rw [wittenKontsevichPsi_of_unstable (by simp; omega), zero_mul]
    · rw [wittenKontsevichPsi_of_sum_ne hdim, mul_zero]; symm
      have hmerge0 : (S.map fMerge).sum = 0 := by
        rw [← Multiset.attach_map_val' S fMerge]
        refine Multiset.sum_eq_zero fun x hx ↦ ?_
        rcases Multiset.mem_map.mp hx with ⟨⟨k, hk⟩, -, rfl⟩
        dsimp only [fMerge]
        have hsumk := sum_erase_cons_eq hk (v := m + k - 1)
        have hcardk : ((S.erase k).cons (m + k - 1)).card = S.card := by
          rw [Multiset.card_cons, Multiset.card_erase_add_one hk]
        have hkle : k ≤ S.sum := Multiset.le_sum_of_mem hk
        simp only [Multiset.sum_cons, Multiset.card_cons] at hdim
        rw [wittenKontsevichPsi_of_sum_ne (by omega), mul_zero]
      have hquad0 :
          ∑ a ∈ Finset.range (m - 1),
            (((2 * a + 1)‼ : ℚ) * ((2 * (m - 2 - a) + 1)‼ : ℚ)) *
              ((if 1 ≤ g then wittenKontsevichPsi (g - 1) (a ::ₘ (m - 2 - a) ::ₘ S) else 0) +
                ∑ g₁ ∈ Finset.range (g + 1),
                  ∑ T : Finset (Fin S.card),
                    wittenKontsevichPsi g₁ (a ::ₘ sortedSubmultiset S T) *
                    wittenKontsevichPsi (g - g₁) ((m - 2 - a) ::ₘ sortedSubmultiset S Tᶜ)) = 0 := by
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        have ha_lt : a < m - 1 := Finset.mem_range.mp ha
        simp only [Multiset.sum_cons, Multiset.card_cons] at hdim
        have hg_if :
            (if 1 ≤ g then wittenKontsevichPsi (g - 1) (a ::ₘ (m - 2 - a) ::ₘ S) else 0) = 0 := by
          split_ifs with hg1
          · exact wittenKontsevichPsi_of_sum_ne (by simp; omega)
          · rfl
        have hsp0 :
            ∑ g₁ ∈ Finset.range (g + 1),
              ∑ T : Finset (Fin S.card),
                wittenKontsevichPsi g₁ (a ::ₘ sortedSubmultiset S T) *
                wittenKontsevichPsi (g - g₁) ((m - 2 - a) ::ₘ sortedSubmultiset S Tᶜ) = 0 := by
          refine Finset.sum_eq_zero fun g₁ hg₁ ↦ Finset.sum_eq_zero fun T _ ↦ ?_
          have hg1_lt : g₁ < g + 1 := Finset.mem_range.mp hg₁
          have hTc : T.card + Tᶜ.card = S.card := by
            have hadd := Finset.card_add_card_compl T
            rwa [Fintype.card_fin] at hadd
          have hTs := sum_sortedSubmultiset_add_compl S T
          by_cases hL :
              (a ::ₘ sortedSubmultiset S T).sum + 3 =
                3 * g₁ + (a ::ₘ sortedSubmultiset S T).card
          · have hR :
                ((m - 2 - a) ::ₘ sortedSubmultiset S Tᶜ).sum + 3 ≠
                  3 * (g - g₁) + ((m - 2 - a) ::ₘ sortedSubmultiset S Tᶜ).card := by
              simp only [Multiset.sum_cons, Multiset.card_cons, card_sortedSubmultiset] at hL ⊢
              omega
            rw [wittenKontsevichPsi_of_sum_ne hR, mul_zero]
          · rw [wittenKontsevichPsi_of_sum_ne hL, zero_mul]
        rw [hg_if, hsp0, add_zero, mul_zero]
      change (S.map fMerge).sum + (1 / 2 : ℚ) * _ = 0
      rw [hmerge0, hquad0, mul_zero, add_zero]

/-- **DVV Virasoro ($L_{m-1}$) recursion (solved form)**: explicit formula for
`wittenKontsevichPsi g (m ::ₘ S)` when `2 ≤ m` and `∀ k ∈ S, m ≤ k`. -/
theorem wittenKontsevichPsi_dvv_of_forall_le (g : ℕ) {m : ℕ} {S : Multiset ℕ}
    (hm : 2 ≤ m) (hS : ∀ k ∈ S, m ≤ k) :
    wittenKontsevichPsi g (m ::ₘ S) =
      ((S.map fun k ↦
          (((2 * m + 2 * k - 1)‼ : ℚ) / ((2 * k - 1)‼ : ℚ)) *
            wittenKontsevichPsi g ((S.erase k).cons (m + k - 1))).sum +
        (1 / 2 : ℚ) * ∑ a ∈ Finset.range (m - 1),
          (((2 * a + 1)‼ : ℚ) * ((2 * (m - 2 - a) + 1)‼ : ℚ)) *
            ((if 1 ≤ g then wittenKontsevichPsi (g - 1) (a ::ₘ (m - 2 - a) ::ₘ S) else 0) +
              ∑ g₁ ∈ Finset.range (g + 1),
                ∑ T : Finset (Fin S.card),
                  wittenKontsevichPsi g₁ (a ::ₘ sortedSubmultiset S T) *
                  wittenKontsevichPsi (g - g₁) ((m - 2 - a) ::ₘ sortedSubmultiset S Tᶜ))) /
        ((2 * m + 1)‼ : ℚ) := by
  have hdf_ne : ((2 * m + 1)‼ : ℚ) ≠ 0 := by positivity
  rw [eq_div_iff hdf_ne, mul_comm, mul_wittenKontsevichPsi_cons_of_forall_le g hm hS]

/-- **Genus-two one-point evaluation**: `⟨τ_4⟩_2 = 1 / 1152`. -/
@[simp, grind =]
theorem wittenKontsevichPsi_two_four : wittenKontsevichPsi 2 {4} = 1 / 1152 := by
  rw [show ({4} : Multiset ℕ) = 4 ::ₘ 0 from rfl,
    wittenKontsevichPsi_dvv_of_forall_le 2 (by omega) (by simp)]
  have hsp :
      ∀ a g₁ : ℕ,
        (∑ T : Finset (Fin (0 : Multiset ℕ).card),
          wittenKontsevichPsi g₁ (a ::ₘ sortedSubmultiset 0 T) *
          wittenKontsevichPsi (2 - g₁) ((4 - 2 - a) ::ₘ sortedSubmultiset 0 Tᶜ)) =
        wittenKontsevichPsi g₁ {a} * wittenKontsevichPsi (2 - g₁) {4 - 2 - a} := by
    intro a g₁
    have : IsEmpty (Fin (0 : Multiset ℕ).card) := by change IsEmpty (Fin 0); infer_instance
    rw [Finset.univ_unique, Finset.sum_singleton,
      Subsingleton.elim (default : Finset (Fin (0 : Multiset ℕ).card)) ∅,
      Subsingleton.elim ((∅ : Finset (Fin (0 : Multiset ℕ).card))ᶜ) ∅,
      sortedSubmultiset_empty]
    rfl
  simp_rw [hsp]
  simp only [Multiset.map_zero, Multiset.sum_zero, zero_add, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, Nat.doubleFactorial]
  have h02 : wittenKontsevichPsi 1 (0 ::ₘ {2}) = 1 / 24 := wittenKontsevichPsi_one_zero_two
  have h11 : wittenKontsevichPsi 1 (1 ::ₘ {1}) = 1 / 24 := wittenKontsevichPsi_one_one_one
  have h20 : wittenKontsevichPsi 1 (2 ::ₘ {0}) = 1 / 24 := wittenKontsevichPsi_one_two_zero
  norm_num [h02, h11, h20, wittenKontsevichPsi_one_one, wittenKontsevichPsi_of_unstable,
    wittenKontsevichPsi_of_sum_ne]

/-- **Genus-two two-point evaluation**: `⟨τ_2 τ_3⟩_2 = 29 / 5760`. -/
@[simp, grind =]
theorem wittenKontsevichPsi_two_two_three : wittenKontsevichPsi 2 (2 ::ₘ {3}) = 29 / 5760 := by
  rw [wittenKontsevichPsi_dvv_of_forall_le 2 (by omega) (by simp)]
  have hsp0 :
      ∑ g₁ ∈ Finset.range (2 + 1),
        ∑ T : Finset (Fin ({3} : Multiset ℕ).card),
          wittenKontsevichPsi g₁ (0 ::ₘ sortedSubmultiset {3} T) *
          wittenKontsevichPsi (2 - g₁) ((2 - 2 - 0) ::ₘ sortedSubmultiset {3} Tᶜ) = 0 := by
    have hrep3 : ∀ T : Finset (Fin ({3} : Multiset ℕ).card),
        sortedSubmultiset {3} T = Multiset.replicate T.card 3 :=
      sortedSubmultiset_eq_replicate fun _ hx ↦ Multiset.mem_singleton.mp hx
    simp_rw [hrep3]
    refine Finset.sum_eq_zero fun g₁ hg₁ ↦ Finset.sum_eq_zero fun T _ ↦ ?_
    have hTle : T.card ≤ 1 := le_trans (Finset.card_le_univ T) (by decide)
    have hTcle : Tᶜ.card ≤ 1 := le_trans (Finset.card_le_univ Tᶜ) (by decide)
    have hg1_lt : g₁ < 3 := Finset.mem_range.mp hg₁
    rcases (by omega : g₁ = 0 ∨ g₁ = 1 ∨ g₁ = 2) with rfl | rfl | rfl
    · rw [wittenKontsevichPsi_of_unstable (by simp; omega), zero_mul]
    · rcases (by omega : T.card = 0 ∨ T.card = 1) with hTc0 | hTc1
      · rw [hTc0, wittenKontsevichPsi_of_sum_ne (by simp), zero_mul]
      · rw [hTc1, wittenKontsevichPsi_of_sum_ne (by simp), zero_mul]
    · have hr0 : wittenKontsevichPsi (2 - 2) ((2 - 2 - 0) ::ₘ Multiset.replicate Tᶜ.card 3) = 0 :=
        wittenKontsevichPsi_of_unstable (by simp; omega)
      rw [hr0, mul_zero]
  rw [show (2 - 1 : ℕ) = 1 from rfl, Finset.range_one, Finset.sum_singleton, hsp0, add_zero]
  simp only [Nat.sub_self, Multiset.map_singleton, Multiset.erase_singleton, Multiset.cons_zero,
    Multiset.sum_singleton, Nat.doubleFactorial]
  have h003 : wittenKontsevichPsi 1 (0 ::ₘ 0 ::ₘ {3}) = 1 / 24 :=
    wittenKontsevichPsi_one_zero_zero_three
  norm_num [wittenKontsevichPsi_two_four, h003]

private lemma wittenKontsevichPsi_one_zero_zero_two_two :
    wittenKontsevichPsi 1 {0, 0, 2, 2} = 1 / 6 := by
  have hv1 : wittenKontsevichPsi 1 {0, 1, 2} = 1 / 12 := by
    rw [show ({0, 1, 2} : Multiset ℕ) = 0 ::ₘ {1, 2} from rfl,
      wittenKontsevichPsi_cons_zero (by simp)]
    have her2 : ((1 ::ₘ {2} : Multiset ℕ).erase 2).cons 1 = 1 ::ₘ {1} := by decide
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.erase_cons_head, Multiset.sum_cons, Multiset.sum_singleton]
    change wittenKontsevichPsi 1 (0 ::ₘ {2}) +
      wittenKontsevichPsi 1 (((1 ::ₘ {2} : Multiset ℕ).erase 2).cons 1) = 1 / 12
    rw [her2, wittenKontsevichPsi_one_zero_two, wittenKontsevichPsi_one_one_one]; norm_num
  rw [show ({0, 0, 2, 2} : Multiset ℕ) = 0 ::ₘ {0, 2, 2} from rfl,
    wittenKontsevichPsi_cons_zero (by simp)]
  have h202 : ((0 ::ₘ 2 ::ₘ {2} : Multiset ℕ).erase 2).cons 1 = {0, 1, 2} := by decide
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton]
  change 0 + (wittenKontsevichPsi 1 (((0 ::ₘ 2 ::ₘ {2} : Multiset ℕ).erase 2).cons 1) +
    wittenKontsevichPsi 1 (((0 ::ₘ 2 ::ₘ {2} : Multiset ℕ).erase 2).cons 1)) = 1 / 6
  rw [h202, hv1]; norm_num

private lemma sum_univ_finset_fin_two (F : Finset (Fin 2) → ℚ) :
    ∑ T : Finset (Fin 2), F T = F ∅ + F {0} + F {1} + F {0, 1} := by
  rw [show (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  ring

/-- **Faber's genus-two three-point evaluation**: `⟨τ_2^3⟩_2 = 7 / 240`. -/
@[simp, grind =]
theorem wittenKontsevichPsi_two_two_two : wittenKontsevichPsi 2 (2 ::ₘ 2 ::ₘ {2}) = 7 / 240 := by
  rw [wittenKontsevichPsi_dvv_of_forall_le 2 (by omega) (by simp)]
  have h32 : wittenKontsevichPsi 2 (3 ::ₘ {2}) = 29 / 5760 := by
    have hsw : (3 ::ₘ {2} : Multiset ℕ) = 2 ::ₘ {3} := Multiset.cons_swap 3 2 0
    rw [hsw, wittenKontsevichPsi_two_two_three]
  have hsp :
      ∑ g₁ ∈ Finset.range (2 + 1),
        ∑ T : Finset (Fin (2 ::ₘ {2} : Multiset ℕ).card),
          wittenKontsevichPsi g₁ (0 ::ₘ sortedSubmultiset (2 ::ₘ {2}) T) *
          wittenKontsevichPsi (2 - g₁) ((2 - 2 - 0) ::ₘ sortedSubmultiset (2 ::ₘ {2}) Tᶜ) =
      1 / 288 := by
    have hrep2 : ∀ T : Finset (Fin (2 ::ₘ {2} : Multiset ℕ).card),
        sortedSubmultiset (2 ::ₘ {2}) T = Multiset.replicate T.card 2 :=
      sortedSubmultiset_eq_replicate fun _ hx ↦ by simpa using hx
    have hc2 : ∀ T : Finset (Fin (2 ::ₘ {2} : Multiset ℕ).card), Tᶜ.card = 2 - T.card := fun T ↦ by
      rw [Finset.card_compl]; rfl
    simp_rw [hrep2, hc2]
    change ∑ g₁ ∈ Finset.range 3,
      ∑ T : Finset (Fin 2),
        wittenKontsevichPsi g₁ (0 ::ₘ Multiset.replicate T.card 2) *
        wittenKontsevichPsi (2 - g₁) (0 ::ₘ Multiset.replicate (2 - T.card) 2) = 1 / 288
    simp_rw [sum_univ_finset_fin_two]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have h02 : wittenKontsevichPsi 1 (0 ::ₘ {2}) = 1 / 24 := wittenKontsevichPsi_one_zero_two
    have hcard01 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
    simp only [Finset.card_empty, Finset.card_singleton, hcard01, Multiset.replicate_zero,
      Multiset.replicate_succ]
    norm_num [h02, wittenKontsevichPsi_of_unstable, wittenKontsevichPsi_of_sum_ne]
  rw [show (2 - 1 : ℕ) = 1 from rfl, Finset.range_one, Finset.sum_singleton, hsp]
  have hmerge :
      ((2 ::ₘ {2} : Multiset ℕ).map fun k ↦
        (((2 * 2 + 2 * k - 1)‼ : ℚ) / ((2 * k - 1)‼ : ℚ)) *
          wittenKontsevichPsi 2 (((2 ::ₘ {2} : Multiset ℕ).erase k).cons (2 + k - 1))).sum =
      2030 / 5760 := by
    simp only [Multiset.map_cons, Multiset.map_singleton,
      Multiset.erase_cons_head, Multiset.sum_cons, Multiset.sum_singleton, Nat.doubleFactorial]
    norm_num [h32]
  have h0022 : wittenKontsevichPsi 1 (0 ::ₘ (2 - 2 - 0) ::ₘ (2 ::ₘ {2})) = 1 / 6 :=
    wittenKontsevichPsi_one_zero_zero_two_two
  rw [hmerge, h0022]
  norm_num [Nat.doubleFactorial]

/-! ### Finite-type indexed wrapper, permutation symmetry, and genus-zero agreement -/

/-- Finite-type indexed **Witten--Kontsevich gravitational descendant correlator**
`⟨∏_{i ∈ I} τ_{d(i)}⟩_g ∈ ℚ`, defined by evaluating `wittenKontsevichPsi g` on the multiset
`Finset.univ.val.map d`. -/
@[expose] def wittenKontsevichPsiFun {I : Type*} [Fintype I] (g : ℕ) (d : I → ℕ) : ℚ :=
  wittenKontsevichPsi g (Finset.univ.val.map d)

/-- Definitional unfolding of `wittenKontsevichPsiFun`. -/
lemma wittenKontsevichPsiFun_def {I : Type*} [Fintype I] (g : ℕ) (d : I → ℕ) :
    wittenKontsevichPsiFun g d = wittenKontsevichPsi g (Finset.univ.val.map d) := rfl

/-- **Unstable curve vanishing for indexed correlators**: when `2 * g + Fintype.card I ≤ 2`,
`wittenKontsevichPsiFun g k = 0`. -/
@[simp, grind =]
theorem wittenKontsevichPsiFun_of_unstable {I : Type*} [Fintype I] {g : ℕ}
    (h : 2 * g + Fintype.card I ≤ 2) (k : I → ℕ) : wittenKontsevichPsiFun g k = 0 := by
  rw [wittenKontsevichPsiFun_def]
  exact wittenKontsevichPsi_of_unstable (by simpa using h)

/-- **Virtual-dimension selection rule for indexed correlators**: outside the hyperplane
`∑ i, k i + 3 = 3 * g + Fintype.card I`, `wittenKontsevichPsiFun g k = 0`. -/
@[simp, grind =]
theorem wittenKontsevichPsiFun_of_sum_ne {I : Type*} [Fintype I] {g : ℕ} {k : I → ℕ}
    (h : ∑ i, k i + 3 ≠ 3 * g + Fintype.card I) : wittenKontsevichPsiFun g k = 0 := by
  rw [wittenKontsevichPsiFun_def]
  exact wittenKontsevichPsi_of_sum_ne (by simpa using h)

/-- **Bijection / permutation invariance**: reindexing the markings along any equivalence
`e : J ≃ I` preserves `wittenKontsevichPsiFun g`. -/
@[simp, grind =]
theorem wittenKontsevichPsiFun_comp_equiv {I J : Type*} [Fintype I] [Fintype J]
    (g : ℕ) (e : J ≃ I) (k : I → ℕ) :
    wittenKontsevichPsiFun g (k ∘ e) = wittenKontsevichPsiFun g k := by
  rw [wittenKontsevichPsiFun_def, wittenKontsevichPsiFun_def]
  congr 1; rw [← Multiset.map_map]; congr 1
  have hval := congrArg Finset.val (Finset.map_univ_equiv e)
  rwa [Finset.map_val, Equiv.coe_toEmbedding] at hval

private lemma map_univ_option_elim {I : Type*} [Fintype I] (v : ℕ) (k : I → ℕ) :
    (Finset.univ : Finset (Option I)).val.map (fun x ↦ Option.elim x v k) =
      v ::ₘ (Finset.univ : Finset I).val.map k := by
  change (Finset.insertNone Finset.univ).val.map (fun x ↦ Option.elim x v k) = _
  simp [Finset.insertNone, Function.comp_def]

/-- **Indexed higher-genus string ($L_{-1}$) equation**: for `3 ≤ 2 * g + Fintype.card I`,
inserting a `τ_0` marking (`none ↦ 0`) equals the sum over `j ∈ I` with `1 ≤ k j` of the
correlator with `k j` decremented by `1`. -/
theorem wittenKontsevichPsiFun_string {I : Type*} [Fintype I] [DecidableEq I] {g : ℕ}
    (hI : 3 ≤ 2 * g + Fintype.card I) (k : I → ℕ) :
    wittenKontsevichPsiFun g (fun x : Option I ↦ Option.elim x 0 k) =
      ∑ j ∈ Finset.univ.filter (fun j ↦ 1 ≤ k j),
        wittenKontsevichPsiFun g (Function.update k j (k j - 1)) := by
  rw [wittenKontsevichPsiFun_def, map_univ_option_elim,
    wittenKontsevichPsi_cons_zero (by simpa using hI), Multiset.map_map]
  change (∑ j : I,
      if 1 ≤ k j then
        wittenKontsevichPsi g (((Finset.univ.val.map k).erase (k j)).cons (k j - 1))
      else 0) = _
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hj1
  · rw [wittenKontsevichPsiFun_def]; congr 1
    have huniv_split : j ::ₘ (Finset.univ.val.erase j) = (Finset.univ : Finset I).val :=
      Multiset.cons_erase (Finset.mem_univ j)
    have hnotmem : j ∉ (Finset.univ : Finset I).val.erase j := by
      have hnd : (Finset.univ : Finset I).val.Nodup := Finset.univ.nodup
      rw [← huniv_split, Multiset.nodup_cons] at hnd; exact hnd.1
    rw [← huniv_split, Multiset.map_cons, Multiset.erase_cons_head, Multiset.map_cons,
      Function.update_self]
    congr 1
    refine Multiset.map_congr rfl fun i hi ↦ ?_
    have hij : i ≠ j := fun h ↦ hnotmem (h ▸ hi)
    exact (Function.update_of_ne hij (k j - 1) k).symm
  · rfl

/-- `Fin (n + 1)` formulation of the higher-genus string equation via `Fin.cons 0 k`. -/
theorem wittenKontsevichPsiFun_fin_cons_zero {g n : ℕ} (h : 3 ≤ 2 * g + n) (k : Fin n → ℕ) :
    wittenKontsevichPsiFun g (Fin.cons 0 k) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ k j),
        wittenKontsevichPsiFun g (Function.update k j (k j - 1)) := by
  have hcomp : (Fin.cons 0 k) ∘ (finSuccEquiv n).symm =
      fun x : Option (Fin n) ↦ Option.elim x 0 k := by ext x; cases x <;> simp
  rw [← wittenKontsevichPsiFun_comp_equiv g (finSuccEquiv n).symm (Fin.cons 0 k), hcomp,
    wittenKontsevichPsiFun_string (by simp [h]) k]

/-- **Indexed higher-genus dilaton ($L_0$) equation**: for `3 ≤ 2 * g + Fintype.card I`, inserting
a `τ_1` marking (`none ↦ 1`) multiplies the correlator by `2 * g - 2 + Fintype.card I`. -/
theorem wittenKontsevichPsiFun_dilaton {I : Type*} [Fintype I] {g : ℕ}
    (hI : 3 ≤ 2 * g + Fintype.card I) (k : I → ℕ) :
    wittenKontsevichPsiFun g (fun x : Option I ↦ Option.elim x 1 k) =
      (2 * (g : ℚ) - 2 + (Fintype.card I : ℚ)) * wittenKontsevichPsiFun g k := by
  rw [wittenKontsevichPsiFun_def, wittenKontsevichPsiFun_def, map_univ_option_elim,
    wittenKontsevichPsi_cons_one (by simpa using hI)]
  simp

/-- `Fin (n + 1)` formulation of the higher-genus dilaton equation via `Fin.cons 1 k`. -/
theorem wittenKontsevichPsiFun_fin_cons_one {g n : ℕ} (h : 3 ≤ 2 * g + n) (k : Fin n → ℕ) :
    wittenKontsevichPsiFun g (Fin.cons 1 k) =
      (2 * (g : ℚ) - 2 + (n : ℚ)) * wittenKontsevichPsiFun g k := by
  have hcomp : (Fin.cons 1 k) ∘ (finSuccEquiv n).symm =
      fun x : Option (Fin n) ↦ Option.elim x 1 k := by ext x; cases x <;> simp
  rw [← wittenKontsevichPsiFun_comp_equiv g (finSuccEquiv n).symm (Fin.cons 1 k), hcomp,
    wittenKontsevichPsiFun_dilaton (by simp [h]) k, Fintype.card_fin]

/-- **Exact genus-zero multinomial agreement**: for every finite index type `I` and exponent tuple
`k : I → ℕ`, the genus-zero Witten--Kontsevich descendant correlator `wittenKontsevichPsiFun 0 k`
equals `(genusZeroPsiCorrelator k : ℚ)`. -/
@[simp, grind =]
theorem wittenKontsevichPsiFun_zero_eq_genusZeroPsiCorrelator {I : Type*} [Fintype I]
    (k : I → ℕ) :
    wittenKontsevichPsiFun 0 k = (genusZeroPsiCorrelator k : ℚ) := by
  classical
  by_cases hI : 3 ≤ Fintype.card I
  · refine eq_cast_genusZeroPsiCorrelator_of_string
      (F := fun {J} _ _ kJ ↦ wittenKontsevichPsiFun 0 kJ)
      (fun kJ _ hsum ↦ wittenKontsevichPsiFun_of_sum_ne (by simpa using hsum))
      (fun {J} _ _ hcard3 ↦ ?_)
      (fun e kJ _ ↦ wittenKontsevichPsiFun_comp_equiv 0 e kJ)
      (fun kJ hcardJ ↦ wittenKontsevichPsiFun_string (by omega) kJ)
      hI k
    rw [wittenKontsevichPsiFun_def]
    have hrep : (Finset.univ : Finset J).val.map (0 : J → ℕ) = 0 ::ₘ 0 ::ₘ {0} := by
      have hcard : ((Finset.univ : Finset J).val.map (0 : J → ℕ)).card = 3 := by simp [hcard3]
      have hsum : ((Finset.univ : Finset J).val.map (0 : J → ℕ)).sum = 0 := by simp
      have hrep0 := eq_replicate_zero_of_sum_eq_zero hsum
      rwa [hcard] at hrep0
    rw [hrep, wittenKontsevichPsi_zero_three]
  · rw [wittenKontsevichPsiFun_of_unstable (by omega),
      genusZeroPsiCorrelator_of_card_lt_three (by omega), Nat.cast_zero]

/-- **Non-vacuity and separation witness for higher-genus Witten--Kontsevich correlators**: on the
`[Nontrivial]` index types `Fin 2` and `Fin 3`, higher-genus correlators simultaneously realize
strictly positive non-integral rational intersection numbers (`29 / 5760` and `7 / 240` in
`ℚ \ ℤ`) along the virtual-dimension hyperplane and `0` off the hyperplane. -/
private theorem exists_wittenKontsevichPsi_witness :
    (∃ k : Fin 2 → ℕ, wittenKontsevichPsiFun 2 k = 29 / 5760 ∧ wittenKontsevichPsiFun 2 k ≠ 0) ∧
    (∃ k : Fin 3 → ℕ, wittenKontsevichPsiFun 2 k = 7 / 240) ∧
    (∃ k : Fin 2 → ℕ, wittenKontsevichPsiFun 2 k = 0) := by
  have hm23 : (Finset.univ : Finset (Fin 2)).val.map (![2, 3] : Fin 2 → ℕ) = 2 ::ₘ {3} := by
    decide
  have hm222 :
      (Finset.univ : Finset (Fin 3)).val.map (![2, 2, 2] : Fin 3 → ℕ) = 2 ::ₘ 2 ::ₘ {2} := by
    decide
  refine ⟨⟨![2, 3], ?_, ?_⟩, ⟨![2, 2, 2], ?_⟩, ⟨![2, 2], ?_⟩⟩
  · rw [wittenKontsevichPsiFun_def, hm23, wittenKontsevichPsi_two_two_three]
  · rw [wittenKontsevichPsiFun_def, hm23, wittenKontsevichPsi_two_two_three]; norm_num
  · rw [wittenKontsevichPsiFun_def, hm222, wittenKontsevichPsi_two_two_two]
  · exact wittenKontsevichPsiFun_of_sum_ne (by decide)

end PaperLib.AlgebraicGeometry
