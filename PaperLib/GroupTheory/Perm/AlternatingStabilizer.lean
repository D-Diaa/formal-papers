module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import PaperLib.GroupTheory.Subgroup.Depth
public import PaperLib.InformationTheory.Coding.HomomorphismCode

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stabilizers, Large Subgroups, and Depth in Alternating and Symmetric Groups

This module provides canonical carriers and elementary (axiom-free) structural theorems for
pointwise and setwise stabilizers in alternating and symmetric groups:

- Canonical carriers `pointwiseStabAlt Δ`, `setwiseStabAlt Δ`, `alternatingGroupOfSubset s`,
  `setwiseStabPerm s`, and Babai's large-alternating-action event `generatesAltOnLargeSubset`;
- Exact index formulas for `pointwiseStabAlt Δ` and `setwiseStabAlt Δ`;
- Elementary lower bound `[A_n : K] ≥ n` for proper subgroups `K < A_n` (`n ≥ 5`), giving
  `Λ_{A_n, H} ≤ 1 / n`, and conjugation-by-transposition lower bound
  `Λ_{A_n, A_n} ≥ 1 / choose n 2` (`n ≥ 4`);
- Proof that `generatesAltOnLargeSubset k π σ` (`5 ≤ n - k`, `2 k < n`) implies
  `alternatingGroupOfSubset s ≤ ⟨π, σ⟩` for the large invariant subset `s`;
- Orbit-enlargement theorem: if `A_s ≤ M ≤ S_n` with `5 ≤ |s|` and `n < 2 |s|`, and `t` is the
  `M`-orbit of an element of `s`, then `A_t ≤ M`;
- Exact subgroup-depth bounds `depth_{A_n}(A_{n-1}) = 1` and `depth_{S_n}(A_{n-1}) = 2`, plus
  sharpness witnesses (`A_n` blowup constructions at `λ = 1/n` and `λ = 1/choose n 2`).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.GroupTheory.pointwiseStabAlt`: pointwise stabilizer `(A_n)_{(Δ)}`.
- `PaperLib.GroupTheory.setwiseStabAlt`: setwise stabilizer `(A_n)_{Δ}`.
- `PaperLib.GroupTheory.alternatingGroupOfSubset`: the embedded subgroup `A_s ≤ Perm α`.
- `PaperLib.GroupTheory.setwiseStabPerm`: the setwise stabilizer `(S_n)_{s} ≤ Perm α`.
- `PaperLib.GroupTheory.generatesAltOnLargeSubset`: event `E(n, k)` that `⟨π, σ⟩` acts as `A_r`
  or `S_r` on an invariant subset of size `r ≥ n - k`.

## Main results

- `PaperLib.GroupTheory.index_pointwiseStabAlt`: `[(A_n) : (A_n)_{(Δ)}] = n.descFactorial |Δ|`.
- `PaperLib.GroupTheory.index_setwiseStabAlt`: `[(A_n) : (A_n)_{Δ}] = n.choose |Δ|`.
- `PaperLib.GroupTheory.card_le_index_of_ne_top_alternating`: `[A_n : K] ≥ n` for `K < A_n`
  (`n ≥ 5`).
- `PaperLib.GroupTheory.homMaxAgreement_alternating_le_inv_card`: `Λ_{A_n, H} ≤ 1 / n` (`n ≥ 5`).
- `PaperLib.GroupTheory.inv_choose_two_le_homMaxAgreement_alternating`:
  `1 / choose n 2 ≤ Λ_{A_n, A_n}` (`n ≥ 4`).
- `PaperLib.GroupTheory.alternatingGroupOfSubset_le_of_generatesAltOnLargeSubset`:
  `E(n, k)` implies `A_s ≤ ⟨π, σ⟩` (`5 ≤ n - k`, `2 k < n`).
- `PaperLib.GroupTheory.alternatingGroupOfSubset_le_orbit`: orbit-enlargement theorem `A_t ≤ M`.

## References

- J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163,
  Springer, 1996.
- L. Babai, T. J. F. Black, and A. Wuu, "List-decoding homomorphism codes with arbitrary
  codomains", arXiv:1806.02969, 2018.
-/

public section

namespace PaperLib.GroupTheory

open Equiv PaperLib.Coding

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Canonical Stabilizer and Subset-Alternating Carriers -/

/-- Pointwise stabilizer `(A_n)_{(Δ)}` of a finite subset `Δ ⊆ α` inside `alternatingGroup α`,
defined canonically as the range of `alternatingGroup.ofSubtype Δᶜ`. -/
@[expose]
def pointwiseStabAlt (Δ : Finset α) : Subgroup (alternatingGroup α) :=
  (alternatingGroup.ofSubtype Δᶜ).range

theorem mem_pointwiseStabAlt_iff {Δ : Finset α} {g : alternatingGroup α} :
    g ∈ pointwiseStabAlt Δ ↔ ∀ x ∈ Δ, (g : Perm α) x = x := by
  rw [pointwiseStabAlt, alternatingGroup.mem_range_ofSubtype_iff]
  constructor
  · intro h x hx
    by_contra hne
    have hmem : x ∈ (g : Perm α).support := Perm.mem_support.mpr hne
    exact Finset.mem_compl.mp (h hmem) hx
  · intro h x hx
    rw [Finset.mem_compl]
    intro hxΔ
    exact Perm.mem_support.mp hx (h x hxΔ)

/-- Setwise stabilizer `(A_n)_{Δ}` of a finite subset `Δ ⊆ α` inside `alternatingGroup α`. -/
@[expose]
def setwiseStabAlt (Δ : Finset α) : Subgroup (alternatingGroup α) where
  carrier := {g : alternatingGroup α | ∀ x ∈ Δ, (g : Perm α) x ∈ Δ}
  one_mem' := fun x hx => by simpa using hx
  mul_mem' := fun {a b} ha hb x hx => ha _ (hb x hx)
  inv_mem' := by
    intro a ha
    have hinj : Function.Injective (fun x : Δ => (⟨(a : Perm α) x.1, ha x.1 x.2⟩ : Δ)) :=
      fun x y h => Subtype.ext ((a : Perm α).injective (congrArg Subtype.val h))
    have hsurj : Function.Surjective (fun x : Δ => (⟨(a : Perm α) x.1, ha x.1 x.2⟩ : Δ)) :=
      Finite.injective_iff_surjective.mp hinj
    intro x hx
    obtain ⟨y, hy⟩ := hsurj ⟨x, hx⟩
    have hy' : (a : Perm α) y.1 = x := congrArg Subtype.val hy
    have hinv : (a⁻¹ : alternatingGroup α).1 x = y.1 := by
      rw [← hy']
      exact (a : Perm α).symm_apply_apply y.1
    rw [hinv]
    exact y.2

theorem mem_setwiseStabAlt_iff {Δ : Finset α} {g : alternatingGroup α} :
    g ∈ setwiseStabAlt Δ ↔ ∀ x ∈ Δ, (g : Perm α) x ∈ Δ :=
  Iff.rfl

theorem pointwiseStabAlt_le_setwiseStabAlt (Δ : Finset α) :
    pointwiseStabAlt Δ ≤ setwiseStabAlt Δ := by
  intro g hg x hx
  rwa [mem_pointwiseStabAlt_iff.mp hg x hx]

/-- The embedded alternating group `A_s ≤ Perm α` acting on `s` and fixing `sᶜ` pointwise. -/
@[expose]
def alternatingGroupOfSubset (s : Finset α) : Subgroup (Perm α) :=
  (alternatingGroup s).map (Perm.ofSubtype : Perm s →* Perm α)

theorem mem_alternatingGroupOfSubset_iff {s : Finset α} {g : Perm α} :
    g ∈ alternatingGroupOfSubset s ↔ g ∈ alternatingGroup α ∧ g.support ⊆ s := by
  rw [alternatingGroupOfSubset, alternatingGroup.map_ofSubtype]
  simp only [Subgroup.mem_inf, MonoidHom.mem_range, and_comm]
  constructor
  · rintro ⟨hg, ⟨σ, rfl⟩⟩
    refine ⟨hg, ?_⟩
    intro x hx
    by_contra hxs
    exact Perm.mem_support.mp hx (Perm.ofSubtype_apply_of_not_mem σ hxs)
  · rintro ⟨hg, hsupp⟩
    refine ⟨hg, ?_⟩
    have hmem : ∀ x, g x ∈ s ↔ x ∈ s := by
      intro x
      constructor
      · intro hgx
        by_contra hx
        have : g x = x := by
          by_contra hne
          exact hx (hsupp (Perm.mem_support.mpr hne))
        exact hx (this ▸ hgx)
      · intro hx
        by_contra hgx
        have hne : g x ≠ x := fun heq => hgx (by rwa [heq])
        have hne' : g (g x) ≠ g x := fun heq => hne (g.injective heq)
        exact hgx (hsupp (Perm.mem_support.mpr hne'))
    exact ⟨Perm.subtypePerm g hmem, by
      ext x
      by_cases hx : x ∈ s
      · simp [Perm.ofSubtype_apply_of_mem _ hx, Perm.subtypePerm_apply]
      · rw [Perm.ofSubtype_apply_of_not_mem _ hx]
        by_contra hne
        exact hx (hsupp (Perm.mem_support.mpr (Ne.symm hne)))⟩

/-- Setwise stabilizer `(S_n)_{s}` of a finite subset `s ⊆ α` inside `Perm α`. -/
@[expose]
def setwiseStabPerm (s : Finset α) : Subgroup (Perm α) where
  carrier := {g : Perm α | ∀ x ∈ s, g x ∈ s}
  one_mem' := fun x hx => hx
  mul_mem' := fun {a b} ha hb x hx => ha _ (hb x hx)
  inv_mem' := by
    intro a ha
    have hinj : Function.Injective (fun x : s => (⟨a x.1, ha x.1 x.2⟩ : s)) :=
      fun x y h => Subtype.ext (a.injective (congrArg Subtype.val h))
    have hsurj : Function.Surjective (fun x : s => (⟨a x.1, ha x.1 x.2⟩ : s)) :=
      Finite.injective_iff_surjective.mp hinj
    intro x hx
    obtain ⟨y, hy⟩ := hsurj ⟨x, hx⟩
    have hy' : a y.1 = x := congrArg Subtype.val hy
    rw [← hy']
    change a.symm (a y.1) ∈ s
    rw [Equiv.symm_apply_apply]
    exact y.2

omit [DecidableEq α] in
theorem mem_setwiseStabPerm_iff {s : Finset α} {g : Perm α} :
    g ∈ setwiseStabPerm s ↔ ∀ x ∈ s, g x ∈ s :=
  Iff.rfl

omit [DecidableEq α] in
theorem mem_setwiseStabPerm_iff_compl {s : Finset α} {g : Perm α} :
    g ∈ setwiseStabPerm s ↔ ∀ x, g x ∈ s ↔ x ∈ s := by
  constructor
  · intro hg x
    refine ⟨fun hgx => ?_, hg x⟩
    have hinv := (setwiseStabPerm s).inv_mem hg
    have := hinv (g x) hgx
    simpa using this
  · exact fun h x hx => (h x).mpr hx

/-- Restriction homomorphism `setwiseStabPerm s →* Perm s`. -/
@[expose]
def restrictPermHom (s : Finset α) : setwiseStabPerm s →* Perm s where
  toFun g := Perm.subtypePerm g.1 (mem_setwiseStabPerm_iff_compl.mp g.2)
  map_one' := by ext x; simp [Perm.subtypePerm_apply]
  map_mul' := fun a b => by ext x; rfl

omit [DecidableEq α] in
theorem restrictPermHom_apply (s : Finset α) (g : setwiseStabPerm s) (x : s) :
    (restrictPermHom s g x : α) = g.1 x.1 :=
  rfl

/-- Restriction homomorphism `setwiseStabPerm s →* Perm (sᶜ : Finset α)`. -/
@[expose]
def restrictComplPermHom (s : Finset α) : setwiseStabPerm s →* Perm (sᶜ : Finset α) where
  toFun g := Perm.subtypePerm g.1 (fun x => by
    simp only [Finset.mem_compl]
    exact (mem_setwiseStabPerm_iff_compl.mp g.2 x).not)
  map_one' := by ext x; simp [Perm.subtypePerm_apply]
  map_mul' := fun a b => by ext x; rfl

theorem restrictComplPermHom_apply (s : Finset α) (g : setwiseStabPerm s) (x : (sᶜ : Finset α)) :
    (restrictComplPermHom s g x : α) = g.1 x.1 :=
  rfl

@[simp]
theorem pointwiseStabAlt_empty : pointwiseStabAlt (∅ : Finset α) = ⊤ := by
  rw [eq_top_iff]; intro g _; rw [mem_pointwiseStabAlt_iff]
  intro x hx; exact (Finset.notMem_empty x hx).elim

@[simp]
theorem setwiseStabAlt_empty : setwiseStabAlt (∅ : Finset α) = ⊤ := by
  rw [eq_top_iff]; intro g _; rw [mem_setwiseStabAlt_iff]
  intro x hx; exact (Finset.notMem_empty x hx).elim

omit [DecidableEq α] in
@[simp]
theorem setwiseStabPerm_empty : setwiseStabPerm (∅ : Finset α) = ⊤ := by
  rw [eq_top_iff]; intro g _; rw [mem_setwiseStabPerm_iff]
  intro x hx; exact (Finset.notMem_empty x hx).elim

omit [Fintype α] in
@[simp]
theorem alternatingGroupOfSubset_empty [Finite α] :
    alternatingGroupOfSubset (∅ : Finset α) = ⊥ := by
  cases nonempty_fintype α
  rw [eq_bot_iff]; intro g hg; rw [Subgroup.mem_bot]
  have hsupp := (mem_alternatingGroupOfSubset_iff.mp hg).2
  ext x; by_contra hne
  exact Finset.notMem_empty x (hsupp (Perm.mem_support.mpr hne))

@[simp]
theorem alternatingGroupOfSubset_univ :
    alternatingGroupOfSubset (Finset.univ : Finset α) = alternatingGroup α := by
  ext g; rw [mem_alternatingGroupOfSubset_iff]
  exact and_iff_left (Finset.subset_univ _)

/-- Product isomorphism `setwiseStabPerm s ≃* Perm s × Perm (sᶜ : Finset α)`. -/
@[expose]
def setwiseStabPermEquivProd (s : Finset α) :
    setwiseStabPerm s ≃* Perm s × Perm (sᶜ : Finset α) where
  toFun g := (restrictPermHom s g, restrictComplPermHom s g)
  invFun p :=
    ⟨Perm.ofSubtype p.1 * Perm.ofSubtype p.2, by
      intro x hx
      have hx' : x ∉ (sᶜ : Finset α) := by simpa using hx
      simp only [Perm.mul_apply, Perm.ofSubtype_apply_of_not_mem p.2 hx',
        Perm.ofSubtype_apply_of_mem p.1 hx]
      exact (p.1 ⟨x, hx⟩).2⟩
  left_inv g := by
    apply Subtype.ext
    ext x
    by_cases hx : x ∈ s
    · have hx' : x ∉ (sᶜ : Finset α) := by simpa using hx
      simp [restrictPermHom, restrictComplPermHom, Perm.mul_apply,
        Perm.ofSubtype_apply_of_not_mem _ hx', Perm.ofSubtype_apply_of_mem _ hx]
    · have hx' : x ∈ (sᶜ : Finset α) := Finset.mem_compl.mpr hx
      have hgx : g.1 x ∉ s := fun h => hx ((mem_setwiseStabPerm_iff_compl.mp g.2 x).mp h)
      simp [restrictPermHom, restrictComplPermHom, Perm.mul_apply,
        Perm.ofSubtype_apply_of_mem _ hx', Perm.ofSubtype_apply_of_not_mem _ hgx]
  right_inv p := by
    apply Prod.ext
    · ext ⟨x, hx⟩
      have hx' : x ∉ (sᶜ : Finset α) := by simpa using hx
      simp [restrictPermHom, Perm.mul_apply, Perm.ofSubtype_apply_of_not_mem _ hx',
        Perm.ofSubtype_apply_of_mem _ hx]
    · ext ⟨x, hx⟩
      have hx' : x ∉ s := Finset.mem_compl.mp hx
      have hp2x : (p.2 ⟨x, hx⟩ : α) ∉ s := Finset.mem_compl.mp (p.2 ⟨x, hx⟩).2
      simp [restrictComplPermHom, Perm.mul_apply, Perm.ofSubtype_apply_of_mem _ hx,
        Perm.ofSubtype_apply_of_not_mem _ hp2x]
  map_mul' a b := by
    apply Prod.ext <;> simp [map_mul]

/-- A subgroup `K ≤ Perm α` acts with `A_s` (i.e., as `A_s` or `S_s`) on an invariant subset
`s ⊆ α` if `K ≤ setwiseStabPerm s` and the restriction `K →* Perm s` has image containing
`alternatingGroup s`. -/
@[expose]
def actsWithAltOn (K : Subgroup (Perm α)) (s : Finset α) : Prop :=
  ∃ h : K ≤ setwiseStabPerm s,
    alternatingGroup s ≤ ((restrictPermHom s).comp (Subgroup.inclusion h)).range

/-- Babai's event `E(n, k)` (Theorem 1.5 of Babai 1989): the subgroup `K = ⟨π, σ⟩` leaves invariant
some subset `s` of size `r ≥ |α| - k` and acts on `s` as `A_s` or `S_s`. -/
@[expose]
def generatesAltOnLargeSubset (k : ℕ) (π σ : Perm α) : Prop :=
  ∃ s : Finset α, Fintype.card α - k ≤ s.card ∧
    actsWithAltOn (Subgroup.closure ({π, σ} : Set (Perm α))) s

/-! ### Index Formulas and Minimum Proper Index in `A_n` -/

theorem card_pointwiseStabAlt (Δ : Finset α) (hcompl : 2 ≤ (Δᶜ : Finset α).card) :
    Nat.card (pointwiseStabAlt Δ) = ((Δᶜ : Finset α).card).factorial / 2 := by
  have : Nontrivial (Δᶜ : Finset α) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_coe]; omega)
  have e : alternatingGroup (Δᶜ : Finset α) ≃* pointwiseStabAlt Δ :=
    MulEquiv.ofBijective ((alternatingGroup.ofSubtype Δᶜ).rangeRestrict)
      ⟨fun x y h => alternatingGroup.ofSubtype_injective (congrArg Subtype.val h),
        fun ⟨_, x, rfl⟩ => ⟨x, rfl⟩⟩
  rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, card_alternatingGroup,
    Fintype.card_coe]

/-- Exact index formula `[(A_n) : (A_n)_{(Δ)}] = n.descFactorial |Δ|` when `|Δᶜ| ≥ 2`. -/
theorem index_pointwiseStabAlt (Δ : Finset α) (hcompl : 2 ≤ (Δᶜ : Finset α).card) :
    (pointwiseStabAlt Δ).index = (Fintype.card α).descFactorial Δ.card := by
  have hcardΔ : Δ.card + (Δᶜ : Finset α).card = Fintype.card α := Finset.card_add_card_compl Δ
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hmul := Subgroup.index_mul_card (pointwiseStabAlt Δ)
  rw [Nat.card_eq_fintype_card (α := alternatingGroup α), card_alternatingGroup,
    card_pointwiseStabAlt Δ hcompl] at hmul
  have hdvd1 : 2 ∣ (Fintype.card α).factorial :=
    Nat.dvd_factorial (by norm_num) (by omega)
  have hdvd2 : 2 ∣ ((Δᶜ : Finset α).card).factorial :=
    Nat.dvd_factorial (by norm_num) (by omega)
  have hmul2 : (pointwiseStabAlt Δ).index * ((Δᶜ : Finset α).card).factorial =
      (Fintype.card α).factorial := by
    have h := congrArg (· * 2) hmul
    simp only [mul_assoc] at h
    rw [Nat.div_mul_cancel hdvd2, Nat.div_mul_cancel hdvd1] at h
    exact h
  have hdesc : (Fintype.card α).descFactorial Δ.card * ((Δᶜ : Finset α).card).factorial =
      (Fintype.card α).factorial := by
    have hsub : (Δᶜ : Finset α).card = Fintype.card α - Δ.card := by omega
    rw [hsub]
    have hgen : ∀ (n k : ℕ), k ≤ n → n.descFactorial k * (n - k).factorial = n.factorial := by
      intro n k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [Nat.descFactorial_succ]
        have hstep : (n - k).factorial = (n - k) * (n - (k + 1)).factorial := by
          have : n - k = (n - (k + 1)) + 1 := by omega
          rw [this, Nat.factorial_succ]
        calc (n - k) * n.descFactorial k * (n - (k + 1)).factorial
            = n.descFactorial k * ((n - k) * (n - (k + 1)).factorial) := by ring
          _ = n.descFactorial k * (n - k).factorial := by rw [← hstep]
          _ = n.factorial := ih (by omega)
    exact hgen (Fintype.card α) Δ.card (by omega)
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) (hmul2.trans hdesc.symm)

/-- Exact index formula `[(A_n) : (A_n)_{Δ}] = n.choose |Δ|` when `|Δ| ≥ 2` and `|Δᶜ| ≥ 2`. -/
theorem index_setwiseStabAlt (Δ : Finset α) (hΔ : 2 ≤ Δ.card)
    (hcompl : 2 ≤ (Δᶜ : Finset α).card) :
    (setwiseStabAlt Δ).index = (Fintype.card α).choose Δ.card := by
  have hcardΔ : Δ.card + (Δᶜ : Finset α).card = Fintype.card α := Finset.card_add_card_compl Δ
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nontrivial Δ := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe]; omega)
  -- `setwiseStabAlt Δ` is isomorphic to the kernel of `sign * sign` on `Perm Δ × Perm Δᶜ`, which
  -- has index `2` in `Perm Δ × Perm Δᶜ`, hence cardinality `|Δ|! * |Δᶜ|! / 2`.
  let emb : setwiseStabAlt Δ →* setwiseStabPerm Δ :=
    { toFun := fun g => ⟨g.1.1, g.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let φ : setwiseStabPerm Δ →* ℤˣ :=
    { toFun := fun g => Perm.sign g.1
      map_one' := map_one _
      map_mul' := fun a b => map_mul _ a.1 b.1 }
  have hφ_surj : Function.Surjective φ := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < Δ.card)
      refine ⟨⟨swap a b, fun x hx => ?_⟩, ?_⟩
      · by_cases hxa : x = a
        · rw [hxa, swap_apply_left]; exact hb
        · by_cases hxb : x = b
          · rw [hxb, swap_apply_right]; exact ha
          · rw [swap_apply_of_ne_of_ne hxa hxb]; exact hx
      · exact Perm.sign_swap hab
  have hcard_alt : Nat.card (setwiseStabAlt Δ) =
      (Δ.card.factorial * ((Δᶜ : Finset α).card).factorial) / 2 := by
    classical
    have he : setwiseStabAlt Δ ≃* φ.ker :=
      MulEquiv.ofBijective (emb.codRestrict φ.ker fun g => Perm.mem_alternatingGroup.mp g.1.2)
        ⟨fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : φ.ker => z.1.1) h)),
          fun ⟨g, hg⟩ => ⟨⟨⟨g.1, Perm.mem_alternatingGroup.mpr hg⟩, g.2⟩, rfl⟩⟩
    have hmul := Subgroup.index_mul_card φ.ker
    have hidx2 : φ.ker.index = 2 := by
      have e2 := QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj
      have hcard_u : Nat.card ℤˣ = 2 := by
        rw [Nat.card_eq_fintype_card]; decide
      exact (Nat.card_congr e2.toEquiv).trans hcard_u
    rw [hidx2, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hmul
    have hcard_perm : Fintype.card (setwiseStabPerm Δ) =
        Δ.card.factorial * ((Δᶜ : Finset α).card).factorial := by
      rw [Fintype.card_congr (setwiseStabPermEquivProd Δ).toEquiv, Fintype.card_prod,
        Fintype.card_perm, Fintype.card_perm, Fintype.card_coe, Fintype.card_coe]
    rw [Nat.card_congr he.toEquiv, Nat.card_eq_fintype_card]
    omega
  have hmul := Subgroup.index_mul_card (setwiseStabAlt Δ)
  rw [Nat.card_eq_fintype_card (α := alternatingGroup α), card_alternatingGroup, hcard_alt] at hmul
  have hdvd1 : 2 ∣ (Fintype.card α).factorial := Nat.dvd_factorial (by norm_num) (by omega)
  have hdvd2 : 2 ∣ Δ.card.factorial * ((Δᶜ : Finset α).card).factorial :=
    (Nat.dvd_factorial (by norm_num) (by omega)).mul_right _
  have hmul2 : (setwiseStabAlt Δ).index * (Δ.card.factorial * ((Δᶜ : Finset α).card).factorial) =
      (Fintype.card α).factorial := by
    have h := congrArg (· * 2) hmul
    simp only [mul_assoc] at h
    rw [Nat.div_mul_cancel hdvd2, Nat.div_mul_cancel hdvd1] at h
    exact h
  have hchoose : (Fintype.card α).choose Δ.card *
      (Δ.card.factorial * ((Δᶜ : Finset α).card).factorial) = (Fintype.card α).factorial := by
    have hsub : (Δᶜ : Finset α).card = Fintype.card α - Δ.card := by omega
    rw [hsub, ← mul_assoc]
    exact Nat.choose_mul_factorial_mul_factorial (by omega)
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
    (hmul2.trans hchoose.symm)

/-- Elementary index lower bound: for `5 ≤ |α|`, every proper subgroup `K < alternatingGroup α`
has `[A_α : K] ≥ |α|`. -/
theorem card_le_index_of_ne_top_alternating (h5 : 5 ≤ Fintype.card α)
    {K : Subgroup (alternatingGroup α)} (hK : K ≠ ⊤) :
    Fintype.card α ≤ K.index := by
  have : IsSimpleGroup (alternatingGroup α) :=
    alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card]; exact h5)
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let actHom : alternatingGroup α →* Perm (alternatingGroup α ⧸ K) :=
    MulAction.toPermHom (alternatingGroup α) (alternatingGroup α ⧸ K)
  have hker_ne_top : actHom.ker ≠ ⊤ := by
    intro htop
    have h1 : ∀ g : alternatingGroup α, g ∈ K := fun g => by
      let u : alternatingGroup α ⧸ K := ((1 : alternatingGroup α) : alternatingGroup α ⧸ K)
      have hfix : actHom g u = u := by
        have := MonoidHom.mem_ker.mp (htop ▸ trivial : g ∈ actHom.ker)
        exact DFunLike.congr_fun this u
      have hfix' : ((g * 1 : alternatingGroup α) : alternatingGroup α ⧸ K) =
          ((1 : alternatingGroup α) : alternatingGroup α ⧸ K) := hfix
      rw [mul_one] at hfix'
      have hinv_mem : g⁻¹ ∈ K := by simpa using QuotientGroup.eq.mp hfix'
      simpa using K.inv_mem hinv_mem
    exact hK (eq_top_iff.mpr fun g _ => h1 g)
  have hker_bot : actHom.ker = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal actHom.ker).resolve_right hker_ne_top
  have hinj : Function.Injective actHom := (MonoidHom.ker_eq_bot_iff actHom).mp hker_bot
  have hdvd : Nat.card (alternatingGroup α) ∣ Nat.card (Perm (alternatingGroup α ⧸ K)) := by
    have h := Subgroup.card_subgroup_dvd_card actHom.range
    have e := Equiv.ofBijective (fun g => (⟨actHom g, g, rfl⟩ : actHom.range))
      ⟨fun x y h => hinj (congrArg Subtype.val h), fun ⟨_, x, rfl⟩ => ⟨x, rfl⟩⟩
    rwa [← Nat.card_congr e] at h
  rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Nat.card_perm] at hdvd
  change (Fintype.card α).factorial / 2 ∣ K.index.factorial at hdvd
  by_contra hlt
  push Not at hlt
  have hle : K.index ≤ Fintype.card α - 1 := by omega
  have hdvd2 : K.index.factorial ∣ (Fintype.card α - 1).factorial :=
    Nat.factorial_dvd_factorial hle
  have hdvd3 : (Fintype.card α).factorial / 2 ∣ (Fintype.card α - 1).factorial := hdvd.trans hdvd2
  have hfact : (Fintype.card α).factorial = Fintype.card α * (Fintype.card α - 1).factorial := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 1 ≤ Fintype.card α by omega)
    rw [hm, Nat.add_sub_cancel_left, add_comm, Nat.factorial_succ]
  have hdvd4 : (Fintype.card α).factorial ∣ 2 * (Fintype.card α - 1).factorial := by
    have h2 : 2 ∣ (Fintype.card α).factorial := Nat.dvd_factorial (by norm_num) (by omega)
    obtain ⟨t, ht⟩ := hdvd3
    refine ⟨t, ?_⟩
    calc
      2 * (Fintype.card α - 1).factorial = 2 * ((Fintype.card α).factorial / 2 * t) := by rw [ht]
      _ = (2 * ((Fintype.card α).factorial / 2)) * t := by ring
      _ = (Fintype.card α).factorial * t := by rw [Nat.mul_div_cancel' h2]
  have hle4 : (Fintype.card α).factorial ≤ 2 * (Fintype.card α - 1).factorial :=
    Nat.le_of_dvd (Nat.mul_pos (by norm_num) (Nat.factorial_pos _)) hdvd4
  rw [hfact] at hle4
  have hpos : 0 < (Fintype.card α - 1).factorial := Nat.factorial_pos _
  nlinarith

/-- For `5 ≤ |α|` and any group `H`, `Λ_{A_α, H} ≤ 1 / |α|`. -/
theorem homMaxAgreement_alternating_le_inv_card (h5 : 5 ≤ Fintype.card α)
    (H : Type*) [Group H] :
    homMaxAgreement (alternatingGroup α) H ≤ 1 / (Fintype.card α : ℝ) := by
  rw [← codeMaxAgreement_homCode_eq]
  refine csSup_le (Set.insert_nonempty 0 _) ?_
  rintro r (rfl | ⟨_, ⟨φ, rfl⟩, _, ⟨ψ, rfl⟩, hne, rfl⟩)
  · positivity
  · have hne' : φ ≠ ψ := fun h => hne (by rw [h])
    obtain ⟨K, hK, hagr⟩ := homMaxAgreement_le_max_proper_subgroup_density φ ψ hne'
    rw [hagr, density_subgroup]
    have hidx := card_le_index_of_ne_top_alternating h5 hK
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hidx)

/-- Conjugation by a transposition shows `1 / choose |α| 2 ≤ Λ_{A_α, A_α}` for `|α| ≥ 4`. -/
theorem inv_choose_two_le_homMaxAgreement_alternating (h4 : 4 ≤ Fintype.card α) :
    1 / ((Fintype.card α).choose 2 : ℝ) ≤
      homMaxAgreement (alternatingGroup α) (alternatingGroup α) := by
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card α)
  let τ : Perm α := swap a b
  let Δ : Finset α := {a, b}
  have hΔ2 : Δ.card = 2 := Finset.card_pair hab
  have hcompl2 : 2 ≤ (Δᶜ : Finset α).card := by
    have := Finset.card_add_card_compl Δ; omega
  let conjτ : alternatingGroup α →* alternatingGroup α :=
    { toFun := fun g => ⟨τ * g.1 * τ, by
        rw [Perm.mem_alternatingGroup, map_mul, map_mul, Perm.mem_alternatingGroup.mp g.2,
          mul_one, ← map_mul, swap_mul_self, map_one]⟩
      map_one' := by apply Subtype.ext; simp [τ]
      map_mul' := fun x y => by
        apply Subtype.ext
        change τ * (x.1 * y.1) * τ = (τ * x.1 * τ) * (τ * y.1 * τ)
        have hτ : τ * τ = 1 := swap_mul_self a b
        calc
          τ * (x.1 * y.1) * τ = τ * x.1 * 1 * y.1 * τ := by group
          _ = τ * x.1 * (τ * τ) * y.1 * τ := by rw [hτ]
          _ = (τ * x.1 * τ) * (τ * y.1 * τ) := by group }
  have heq_stab : equalizerSubgroup conjτ (MonoidHom.id (alternatingGroup α)) =
      setwiseStabAlt Δ := by
    ext g
    simp only [mem_equalizerSubgroup_iff, MonoidHom.id_apply, mem_setwiseStabAlt_iff]
    constructor
    · intro h x hx
      have hcomm : τ * g.1 = g.1 * τ := by
        have h1 : τ * g.1 * τ = g.1 := congrArg Subtype.val h
        calc
          τ * g.1 = (τ * g.1 * τ) * τ := by rw [mul_assoc, swap_mul_self, mul_one]
          _ = g.1 * τ := by rw [h1]
      have hτx : τ x ∈ Δ := by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · rw [swap_apply_left]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        · rw [Finset.mem_singleton.mp hx', swap_apply_right]; exact Finset.mem_insert_self a _
      have hne_gτ : g.1 (τ x) ≠ g.1 x := fun heq => by
        have := g.1.injective heq
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · rw [swap_apply_left] at this; exact hab this.symm
        · rw [Finset.mem_singleton.mp hx', swap_apply_right] at this; exact hab this
      have hswap : τ (g.1 x) = g.1 (τ x) := by
        change (τ * g.1) x = (g.1 * τ) x
        rw [hcomm]
      have hne : τ (g.1 x) ≠ g.1 x := hswap.symm ▸ hne_gτ
      by_contra hnot
      have h1 : g.1 x ≠ a := fun heq => hnot (heq ▸ Finset.mem_insert_self a _)
      have h2 : g.1 x ≠ b := fun heq =>
        hnot (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      exact hne (swap_apply_of_ne_of_ne h1 h2)
    · intro hstab
      apply Subtype.ext
      change τ * g.1 * τ = g.1
      ext x
      simp only [Perm.mul_apply]
      by_cases hxa : x = a
      · rw [hxa, swap_apply_left]
        rcases Finset.mem_insert.mp
            (hstab b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))) with hgb | hgb
        · rw [hgb, swap_apply_left]
          rcases Finset.mem_insert.mp (hstab a (Finset.mem_insert_self a _)) with hga | hga
          · exfalso; exact hab (g.1.injective (hga.trans hgb.symm))
          · exact (Finset.mem_singleton.mp hga).symm
        · rw [Finset.mem_singleton.mp hgb, swap_apply_right]
          rcases Finset.mem_insert.mp (hstab a (Finset.mem_insert_self a _)) with hga | hga
          · exact hga.symm
          · exfalso
            exact hab (g.1.injective ((Finset.mem_singleton.mp hga).trans
              (Finset.mem_singleton.mp hgb).symm))
      · by_cases hxb : x = b
        · rw [hxb, swap_apply_right]
          rcases Finset.mem_insert.mp (hstab a (Finset.mem_insert_self a _)) with hga | hga
          · rw [hga, swap_apply_left]
            rcases Finset.mem_insert.mp
                (hstab b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))) with hgb | hgb
            · exfalso; exact hab (g.1.injective (hga.trans hgb.symm))
            · exact (Finset.mem_singleton.mp hgb).symm
          · rw [Finset.mem_singleton.mp hga, swap_apply_right]
            rcases Finset.mem_insert.mp
                (hstab b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))) with hgb | hgb
            · exact hgb.symm
            · exfalso
              exact hab (g.1.injective ((Finset.mem_singleton.mp hga).trans
                (Finset.mem_singleton.mp hgb).symm))
        · rw [swap_apply_of_ne_of_ne hxa hxb]
          have hgx_ne_a : g.1 x ≠ a := fun h => by
            have := (mem_setwiseStabAlt_iff.mp ((setwiseStabAlt Δ).inv_mem hstab)) a
              (Finset.mem_insert_self a _)
            have hx_eq : x = (g⁻¹ : alternatingGroup α).1 a := by
              change x = g.1.symm a; rw [← h, Equiv.symm_apply_apply]
            rw [← hx_eq] at this
            rcases Finset.mem_insert.mp this with rfl | h'
            · exact hxa rfl
            · exact hxb (Finset.mem_singleton.mp h')
          have hgx_ne_b : g.1 x ≠ b := fun h => by
            have := (mem_setwiseStabAlt_iff.mp ((setwiseStabAlt Δ).inv_mem hstab)) b
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
            have hx_eq : x = (g⁻¹ : alternatingGroup α).1 b := by
              change x = g.1.symm b; rw [← h, Equiv.symm_apply_apply]
            rw [← hx_eq] at this
            rcases Finset.mem_insert.mp this with rfl | h'
            · exact hxa rfl
            · exact hxb (Finset.mem_singleton.mp h')
          exact swap_apply_of_ne_of_ne hgx_ne_a hgx_ne_b
  have hne : (conjτ : alternatingGroup α → alternatingGroup α) ≠ MonoidHom.id _ := by
    intro hEq
    have htop : setwiseStabAlt Δ = ⊤ := by
      rw [← heq_stab, eq_top_iff]
      intro g _
      exact (mem_equalizerSubgroup_iff _ _ g).mpr (congrFun hEq g)
    have hidx := index_setwiseStabAlt Δ (by omega) hcompl2
    rw [htop, Subgroup.index_top, hΔ2] at hidx
    have hch : 2 ≤ (Fintype.card α).choose 2 := by
      have : 6 ≤ (Fintype.card α).choose 2 := by
        calc
          6 = Nat.choose 4 2 := by decide
          _ ≤ (Fintype.card α).choose 2 := Nat.choose_le_choose 2 h4
      omega
    omega
  rw [← codeMaxAgreement_homCode_eq]
  have hagr : agreement (conjτ : alternatingGroup α → alternatingGroup α) (MonoidHom.id _) =
      1 / ((Fintype.card α).choose 2 : ℝ) := by
    rw [agreement_eq_density_equalizer, ← coe_equalizerSubgroup, heq_stab, density_subgroup,
      index_setwiseStabAlt Δ (by omega) hcompl2, hΔ2]
  rw [← hagr]
  exact agreement_le_codeMaxAgreement ⟨conjτ, rfl⟩ ⟨MonoidHom.id _, rfl⟩ hne

/-! ### Large-Action Lemma (`E(n, k)` Implies `A_s ≤ K`) -/

/-- If `K ≤ Perm α` acts with `A_s` on an invariant subset `s` of size `r ≥ 5` with `2 * r > |α|`,
then `alternatingGroupOfSubset s ≤ K` (fixing `sᶜ` pointwise). -/
theorem alternatingGroupOfSubset_le_of_actsWithAltOn {K : Subgroup (Perm α)} {s : Finset α}
    (h5 : 5 ≤ s.card) (hlarge : Fintype.card α < 2 * s.card) (hact : actsWithAltOn K s) :
    alternatingGroupOfSubset s ≤ K := by
  classical
  obtain ⟨hK_stab, hAlt_le⟩ := hact
  let ρ : K →* Perm s := (restrictPermHom s).comp (Subgroup.inclusion hK_stab)
  let ρ' : K →* Perm (sᶜ : Finset α) := (restrictComplPermHom s).comp (Subgroup.inclusion hK_stab)
  let N : Subgroup K := ρ'.ker
  let L : Subgroup (alternatingGroup s) := (N.map ρ).subgroupOf (alternatingGroup s)
  have hL_norm : L.Normal := by
    refine ⟨fun x hx g => ?_⟩
    obtain ⟨k, hkN, hkx⟩ := hx
    obtain ⟨k', hk'⟩ := hAlt_le g.2
    refine ⟨k' * k * k'⁻¹, ?_, ?_⟩
    · have : N.Normal := inferInstance
      exact this.conj_mem k hkN k'
    · simp only [map_mul, map_inv, hkx]
      change ρ k' * (alternatingGroup s).subtype x * (ρ k')⁻¹ =
        (alternatingGroup s).subtype g * (alternatingGroup s).subtype x *
          ((alternatingGroup s).subtype g)⁻¹
      rw [show ρ k' = (alternatingGroup s).subtype g from hk']
  have hL_ne_bot : L ≠ ⊥ := by
    intro hbot
    -- Construct an injection `alternatingGroup s → K ⧸ N`.
    have hex : ∀ a : alternatingGroup s, ∃ k : K, ρ k = a.1 := fun a => hAlt_le a.2
    let f : alternatingGroup s → K ⧸ N := fun a => QuotientGroup.mk' N (hex a).choose
    have hf_inj : Function.Injective f := by
      intro a₁ a₂ hEq
      have hmem : (hex a₁).choose⁻¹ * (hex a₂).choose ∈ N :=
        QuotientGroup.eq.mp hEq
      have hmap : ρ ((hex a₁).choose⁻¹ * (hex a₂).choose) ∈ N.map ρ :=
        ⟨_, hmem, rfl⟩
      have hval : (a₁⁻¹ * a₂ : alternatingGroup s).1 = ρ ((hex a₁).choose⁻¹ * (hex a₂).choose) := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv,
          (hex a₁).choose_spec, (hex a₂).choose_spec]
      have hmemL : a₁⁻¹ * a₂ ∈ L := by
        change (a₁⁻¹ * a₂ : alternatingGroup s).1 ∈ N.map ρ
        rwa [hval]
      rw [hbot, Subgroup.mem_bot] at hmemL
      exact inv_mul_eq_one.mp hmemL
    have hcard_le : Fintype.card (alternatingGroup s) ≤ Fintype.card (K ⧸ N) :=
      Fintype.card_le_of_injective f hf_inj
    have eKN : (K ⧸ N) ≃* ρ'.range := QuotientGroup.quotientKerEquivRange ρ'
    have hKN_le : Fintype.card (K ⧸ N) ≤ Fintype.card (Perm (sᶜ : Finset α)) := by
      rw [Fintype.card_congr eKN.toEquiv]
      exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have hle := hcard_le.trans hKN_le
    have : Nontrivial s := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe]; omega)
    rw [card_alternatingGroup, Fintype.card_perm, Fintype.card_coe, Fintype.card_coe] at hle
    have hsc : (sᶜ : Finset α).card ≤ s.card - 1 := by
      have := Finset.card_add_card_compl s; omega
    have hfact_le : ((sᶜ : Finset α).card).factorial ≤ (s.card - 1).factorial :=
      Nat.factorial_le hsc
    have hfact_s : s.card.factorial = s.card * (s.card - 1).factorial := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 1 ≤ s.card by omega)
      rw [hm, Nat.add_sub_cancel_left, add_comm, Nat.factorial_succ]
    have h2 : 2 ∣ s.card.factorial := Nat.dvd_factorial (by norm_num) (by omega)
    have hmul : s.card.factorial ≤ 2 * (s.card - 1).factorial := by
      have := hle.trans hfact_le
      omega
    rw [hfact_s] at hmul
    have hpos : 0 < (s.card - 1).factorial := Nat.factorial_pos _
    nlinarith
  have : IsSimpleGroup (alternatingGroup s) :=
    alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card, Fintype.card_coe]; exact h5)
  have hL_top : L = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal L).resolve_left hL_ne_bot
  rintro _ ⟨σ, hσ, rfl⟩
  have hmemL : (⟨σ, hσ⟩ : alternatingGroup s) ∈ L := hL_top ▸ trivial
  obtain ⟨k, hkN, hkσ⟩ := hmemL
  have heq : k.1 = Perm.ofSubtype σ := by
    ext x
    by_cases hx : x ∈ s
    · rw [Perm.ofSubtype_apply_of_mem σ hx]
      have := congrArg (fun p : Perm s => (p ⟨x, hx⟩ : α)) hkσ
      simpa [ρ, restrictPermHom, Perm.subtypePerm_apply] using this
    · rw [Perm.ofSubtype_apply_of_not_mem σ hx]
      have hx' : x ∈ (sᶜ : Finset α) := Finset.mem_compl.mpr hx
      have hfix : ρ' k = 1 := MonoidHom.mem_ker.mp hkN
      have := congrArg (fun p : Perm (sᶜ : Finset α) => (p ⟨x, hx'⟩ : α)) hfix
      simpa [ρ', restrictComplPermHom, Perm.subtypePerm_apply] using this
  rw [← heq]
  exact k.2

/-- Consequence of `alternatingGroupOfSubset_le_of_actsWithAltOn` for Babai's event `E(n, k)`. -/
theorem alternatingGroupOfSubset_le_of_generatesAltOnLargeSubset {k : ℕ} {π σ : Perm α}
    (h5 : 5 ≤ Fintype.card α - k) (h2k : 2 * k < Fintype.card α)
    (hE : generatesAltOnLargeSubset k π σ) :
    ∃ s : Finset α, Fintype.card α - k ≤ s.card ∧
      alternatingGroupOfSubset s ≤ Subgroup.closure ({π, σ} : Set (Perm α)) := by
  obtain ⟨s, hs, hact⟩ := hE
  exact ⟨s, hs, alternatingGroupOfSubset_le_of_actsWithAltOn (by omega) (by omega) hact⟩

/-! ### Orbit-Enlargement Theorem -/

private lemma perm_conj_swap {β : Type*} [DecidableEq β] (g : Perm β) (a b : β) :
    g * swap a b * g⁻¹ = swap (g a) (g b) := by
  ext x
  by_cases h1 : x = g a
  · subst h1
    simp [Perm.mul_apply, Equiv.symm_apply_apply, swap_apply_left]
  · by_cases h2 : x = g b
    · subst h2
      simp [Perm.mul_apply, Equiv.symm_apply_apply, swap_apply_right]
    · have h1' : g.symm x ≠ a := fun h => h1 (by rw [← h, g.apply_symm_apply])
      have h2' : g.symm x ≠ b := fun h => h2 (by rw [← h, g.apply_symm_apply])
      change g (swap a b (g.symm x)) = swap (g a) (g b) x
      rw [swap_apply_of_ne_of_ne h1' h2', g.apply_symm_apply, swap_apply_of_ne_of_ne h1 h2]

private lemma swap_three_cycle_rot {β : Type*} [DecidableEq β] {x y z : β}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    swap x z * swap x y = swap y x * swap y z := by
  ext w
  simp only [Perm.mul_apply]
  by_cases h1 : w = x
  · rw [h1, swap_apply_left, swap_apply_of_ne_of_ne hxy.symm hyz,
      swap_apply_of_ne_of_ne hxy hxz, swap_apply_right]
  · by_cases h2 : w = y
    · rw [h2, swap_apply_right, swap_apply_left, swap_apply_left,
        swap_apply_of_ne_of_ne hyz.symm hxz.symm]
    · by_cases h3 : w = z
      · rw [h3, swap_apply_of_ne_of_ne hxz.symm hyz.symm, swap_apply_right,
          swap_apply_right, swap_apply_left]
      · rw [swap_apply_of_ne_of_ne h1 h2, swap_apply_of_ne_of_ne h1 h3,
          swap_apply_of_ne_of_ne h2 h3, swap_apply_of_ne_of_ne h2 h1]

private lemma swap_mul_swap_mem_alternating {a b c d : α} (hab : a ≠ b) (hcd : c ≠ d) :
    swap a b * swap c d ∈ alternatingGroup α := by
  rw [Perm.mem_alternatingGroup, map_mul, Perm.sign_swap hab, Perm.sign_swap hcd]; decide

private lemma swap_mul_swap_support_subset {a b c : α} {s : Finset α}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) :
    (swap a c * swap a b).support ⊆ s := by
  intro w hw
  by_contra hws
  have hwa : w ≠ a := fun h => hws (h ▸ ha)
  have hwb : w ≠ b := fun h => hws (h ▸ hb)
  have hwc : w ≠ c := fun h => hws (h ▸ hc)
  exact Perm.mem_support.mp hw (by
    simp [Perm.mul_apply, swap_apply_of_ne_of_ne hwa hwb, swap_apply_of_ne_of_ne hwa hwc])

omit [Fintype α] in
/-- Helper: in `alternatingGroup s` with `4 ≤ s.card`, any ordered pair of distinct elements can be
mapped to any other ordered pair of distinct elements. -/
private theorem exists_even_perm_sending_pair {s : Finset α} (h4 : 4 ≤ s.card)
    {a b a' b' : s} (hab : a ≠ b) (ha'b' : a' ≠ b') :
    ∃ g : alternatingGroup s, (g : Perm s) a = a' ∧ (g : Perm s) b = b' := by
  let τ₁ : Perm s := swap a a'
  let b₁ : s := τ₁ b
  have hb₁ : b₁ ≠ a' := by
    intro h
    have : τ₁ b = τ₁ a := h.trans (swap_apply_left a a').symm
    exact hab (τ₁.injective this).symm
  let τ₂ : Perm s := swap b₁ b'
  let σ : Perm s := τ₂ * τ₁
  have hσa : σ a = a' := by
    simp only [σ, Perm.mul_apply, τ₁, swap_apply_left, τ₂]
    exact swap_apply_of_ne_of_ne hb₁.symm ha'b'
  have hσb : σ b = b' := by
    simp only [σ, Perm.mul_apply, τ₂, b₁, swap_apply_left]
  by_cases hsign : Perm.sign σ = 1
  · exact ⟨⟨σ, Perm.mem_alternatingGroup.mpr hsign⟩, hσa, hσb⟩
  · have hsign' : Perm.sign σ = -1 :=
      (Int.units_eq_one_or (Perm.sign σ)).resolve_left hsign
    have hcard_rest : 2 ≤ (Finset.univ.erase a' |>.erase b' : Finset s).card := by
      have h1 : (Finset.univ.erase a' : Finset s).card = s.card - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_coe]
      have hmem : b' ∈ (Finset.univ.erase a' : Finset s) :=
        Finset.mem_erase.mpr ⟨ha'b'.symm, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem hmem, h1]
      omega
    obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.mp (by omega : 1 <
      (Finset.univ.erase a' |>.erase b' : Finset s).card)
    have hca' : c ≠ a' := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
    have hcb' : c ≠ b' := (Finset.mem_erase.mp hc).1
    have hda' : d ≠ a' := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
    have hdb' : d ≠ b' := (Finset.mem_erase.mp hd).1
    refine ⟨⟨swap c d * σ, ?_⟩, ?_, ?_⟩
    · rw [Perm.mem_alternatingGroup, map_mul, Perm.sign_swap hcd, hsign']
      decide
    · simp only [Perm.mul_apply, hσa, swap_apply_of_ne_of_ne hca'.symm hda'.symm]
    · simp only [Perm.mul_apply, hσb, swap_apply_of_ne_of_ne hcb'.symm hdb'.symm]

omit [Fintype α] in
/-- Helper: if `M ≤ Perm α` contains every `3`-cycle `swap a c * swap a b` with distinct
`a, b, c ∈ s`, then `alternatingGroupOfSubset s ≤ M`. -/
private theorem alternatingGroupOfSubset_le_of_three_cycles {M : Subgroup (Perm α)} {s : Finset α}
    (h3 : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a ≠ b → a ≠ c → b ≠ c → swap a c * swap a b ∈ M) :
    alternatingGroupOfSubset s ≤ M := by
  rw [alternatingGroupOfSubset, ← Perm.closure_three_cycles_eq_alternating, MonoidHom.map_closure,
    Subgroup.closure_le]
  rintro _ ⟨σ, hσ, rfl⟩
  -- `σ` is a 3-cycle on `s`, so `Perm.ofSubtype σ` is a 3-cycle on `α` with support `⊆ s`.
  obtain ⟨a, ha⟩ : ∃ a : s, σ a ≠ a := by
    by_contra h
    push Not at h
    have h1 : σ = 1 := by ext x; simpa using h x
    rw [h1] at hσ
    exact hσ.ne_one rfl
  let b := σ a
  let c := σ b
  have hba : b ≠ a := ha
  have hcb : c ≠ b := fun h => hba (σ.injective h)
  have hca : c ≠ a := by
    intro h
    -- If `σ (σ a) = a`, then `σ` swaps `a` and `b`, contradicting `IsThreeCycle σ`.
    have hord := hσ.orderOf
    have h3a : (σ ^ 3) a = a := by rw [← hord, pow_orderOf_eq_one]; rfl
    have h2a : (σ ^ 2) a = a := by simpa [sq, Perm.mul_apply, b, c] using h
    have h1a : σ a = a := by
      have : (σ ^ 3) a = σ ((σ ^ 2) a) := by simp [pow_succ', Perm.mul_apply]
      rw [h3a, h2a] at this
      exact this.symm
    exact ha h1a
  have hsupp : σ.support = {a, b, c} := by
    have hcard : σ.support.card = 3 := hσ.card_support
    have hsub : ({a, b, c} : Finset s) ⊆ σ.support := by
      intro x hx
      rw [Perm.mem_support]
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ha
      · rcases Finset.mem_insert.mp hx' with rfl | hx''
        · exact hcb
        · rw [Finset.mem_singleton.mp hx'']
          intro hc_fix
          have hord := hσ.orderOf
          have h3b : (σ ^ 3) a = a := by rw [← hord, pow_orderOf_eq_one]; rfl
          have h3' : (σ ^ 3) a = c := by simp [pow_succ, Perm.mul_apply, b, c, hc_fix]
          exact hca (h3'.symm.trans h3b)
    have hcard3 : ({a, b, c} : Finset s).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hcb.symm]
      · simp [hba.symm, hca.symm]
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hσ_eq : σ = swap a c * swap a b := by
    ext x
    by_cases hxa : x = a
    · subst hxa; simp [Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hba hcb.symm, b]
    · by_cases hxb : x = b
      · subst hxb; simp [Perm.mul_apply, swap_apply_right, swap_apply_left, c]
      · by_cases hxc : x = c
        · subst hxc
          have h3a : (σ ^ 3) a = a := by rw [← hσ.orderOf, pow_orderOf_eq_one]; rfl
          have hσc : σ c = a := by simpa [pow_succ, sq, Perm.mul_apply, b, c] using h3a
          rw [hσc, Perm.mul_apply, swap_apply_of_ne_of_ne hca hcb, swap_apply_right]
        · have hxnot : x ∉ σ.support := by rw [hsupp]; simp [hxa, hxb, hxc]
          rw [Perm.notMem_support.mp hxnot, Perm.mul_apply,
            swap_apply_of_ne_of_ne hxa hxb, swap_apply_of_ne_of_ne hxa hxc]
  have hofSub : Perm.ofSubtype σ = swap (a : α) (c : α) * swap (a : α) (b : α) := by
    rw [hσ_eq, map_mul]
    ext x
    have h1 : ∀ (u v : s) (z : α) (hz : z ∈ s),
        (swap u v ⟨z, hz⟩ : α) = swap (u : α) (v : α) z := by
      intro u v z hz
      by_cases hzu : z = u
      · subst hzu; simp [swap_apply_left]
      · by_cases hzv : z = v
        · subst hzv; simp [swap_apply_right]
        · have h1' : (⟨z, hz⟩ : s) ≠ u := fun h => hzu (congrArg Subtype.val h)
          have h2' : (⟨z, hz⟩ : s) ≠ v := fun h => hzv (congrArg Subtype.val h)
          rw [swap_apply_of_ne_of_ne h1' h2', swap_apply_of_ne_of_ne hzu hzv]
    by_cases hxs : x ∈ s
    · simp only [Perm.mul_apply]
      rw [Perm.ofSubtype_apply_of_mem (swap a b) hxs, h1 a b x hxs]
      have hxs2 : swap (a : α) (b : α) x ∈ s := by
        rw [← h1 a b x hxs]; exact (swap a b ⟨x, hxs⟩).2
      rw [Perm.ofSubtype_apply_of_mem (swap a c) hxs2, h1 a c _ hxs2]
    · simp only [Perm.mul_apply, Perm.ofSubtype_apply_of_not_mem _ hxs]
      have hxa : x ≠ a := fun h => hxs (h ▸ a.2)
      have hxb : x ≠ b := fun h => hxs (h ▸ b.2)
      have hxc : x ≠ c := fun h => hxs (h ▸ c.2)
      rw [swap_apply_of_ne_of_ne hxa hxb, swap_apply_of_ne_of_ne hxa hxc]
  rw [hofSub]
  exact h3 a.1 a.2 b.1 b.2 c.1 c.2 (fun h => hba (Subtype.ext h.symm))
    (fun h => hca (Subtype.ext h.symm)) (fun h => hcb (Subtype.ext h.symm))

omit [Fintype α] in
/-- Helper: enlarging `A_s ≤ M` by a single point `y ∉ s` given one `3`-cycle `(a, b, y)` in `M`. -/
private theorem alternatingGroupOfSubset_insert {M : Subgroup (Perm α)} {s : Finset α}
    (h4 : 4 ≤ s.card) (hAs : alternatingGroupOfSubset s ≤ M) {y a b : α} (hy : y ∉ s)
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (hcyc : swap a y * swap a b ∈ M) :
    alternatingGroupOfSubset (insert y s) ≤ M := by
  refine alternatingGroupOfSubset_le_of_three_cycles fun u hu v hv w hw huv huw hvw => ?_
  have hgen : ∀ a' ∈ s, ∀ b' ∈ s, a' ≠ b' → swap a' y * swap a' b' ∈ M := by
    intro a' ha' b' hb' ha'b'
    obtain ⟨g, hga, hgb⟩ := exists_even_perm_sending_pair h4
      (show (⟨a, ha⟩ : s) ≠ ⟨b, hb⟩ from fun h => hab (congrArg Subtype.val h))
      (show (⟨a', ha'⟩ : s) ≠ ⟨b', hb'⟩ from fun h => ha'b' (congrArg Subtype.val h))
    let gα : Perm α := Perm.ofSubtype g.1
    have hgα : gα ∈ M := hAs ⟨g.1, g.2, rfl⟩
    have hgα_a : gα a = a' := by
      simp only [gα, Perm.ofSubtype_apply_of_mem _ ha]
      exact congrArg Subtype.val hga
    have hgα_b : gα b = b' := by
      simp only [gα, Perm.ofSubtype_apply_of_mem _ hb]
      exact congrArg Subtype.val hgb
    have hgα_y : gα y = y := Perm.ofSubtype_apply_of_not_mem g.1 hy
    have hconj : gα * (swap a y * swap a b) * gα⁻¹ = swap a' y * swap a' b' := by
      rw [show gα * (swap a y * swap a b) * gα⁻¹ =
        (gα * swap a y * gα⁻¹) * (gα * swap a b * gα⁻¹) by group,
        perm_conj_swap, perm_conj_swap, hgα_a, hgα_b, hgα_y]
    rw [← hconj]
    exact M.mul_mem (M.mul_mem hgα hcyc) (M.inv_mem hgα)
  by_cases huy : u = y
  · rw [huy]
    have hv' : v ∈ s := (Finset.mem_insert.mp hv).resolve_left (huy ▸ huv.symm)
    have hw' : w ∈ s := (Finset.mem_insert.mp hw).resolve_left (huy ▸ huw.symm)
    have hyv : y ≠ v := huy ▸ huv
    have hyw : y ≠ w := huy ▸ huw
    have hrew : swap y w * swap y v = swap v y * swap v w :=
      swap_three_cycle_rot hyv hyw hvw
    rw [hrew]
    exact hgen v hv' w hw' hvw
  · have hu' : u ∈ s := (Finset.mem_insert.mp hu).resolve_left huy
    by_cases hvy : v = y
    · rw [hvy]
      have hw' : w ∈ s := (Finset.mem_insert.mp hw).resolve_left (hvy ▸ hvw.symm)
      have hinv : swap u w * swap u y = (swap u y * swap u w)⁻¹ := by
        simp [mul_inv_rev, swap_inv]
      rw [hinv]
      exact M.inv_mem (hgen u hu' w hw' huw)
    · have hv' : v ∈ s := (Finset.mem_insert.mp hv).resolve_left hvy
      by_cases hwy : w = y
      · rw [hwy]
        exact hgen u hu' v hv' huv
      · have hw' : w ∈ s := (Finset.mem_insert.mp hw).resolve_left hwy
        let u' : s := ⟨u, hu'⟩
        let v' : s := ⟨v, hv'⟩
        let w' : s := ⟨w, hw'⟩
        have huv' : u' ≠ v' := fun h => huv (congrArg Subtype.val h)
        have huw' : u' ≠ w' := fun h => huw (congrArg Subtype.val h)
        have hmemA : swap u w * swap u v ∈ alternatingGroupOfSubset s := by
          refine ⟨swap u' w' * swap u' v', ?_, ?_⟩
          · rw [SetLike.mem_coe, Perm.mem_alternatingGroup, map_mul, Perm.sign_swap huw',
              Perm.sign_swap huv']
            decide
          · rw [map_mul]
            ext x
            have h1 : ∀ (p q : s) (z : α) (hz : z ∈ s),
                (swap p q ⟨z, hz⟩ : α) = swap (p : α) (q : α) z := by
              intro p q z hz
              by_cases hzp : z = p
              · subst hzp; simp [swap_apply_left]
              · by_cases hzq : z = q
                · subst hzq; simp [swap_apply_right]
                · have hp' : (⟨z, hz⟩ : s) ≠ p := fun h => hzp (congrArg Subtype.val h)
                  have hq' : (⟨z, hz⟩ : s) ≠ q := fun h => hzq (congrArg Subtype.val h)
                  rw [swap_apply_of_ne_of_ne hp' hq', swap_apply_of_ne_of_ne hzp hzq]
            by_cases hxs : x ∈ s
            · simp only [Perm.mul_apply]
              rw [Perm.ofSubtype_apply_of_mem (swap u' v') hxs, h1 u' v' x hxs]
              have hxs2 : swap u v x ∈ s := by
                rw [← h1 u' v' x hxs]; exact (swap u' v' ⟨x, hxs⟩).2
              rw [Perm.ofSubtype_apply_of_mem (swap u' w') hxs2, h1 u' w' _ hxs2]
            · simp only [Perm.mul_apply, Perm.ofSubtype_apply_of_not_mem _ hxs]
              have hxu : x ≠ u := fun h => hxs (h ▸ hu')
              have hxv : x ≠ v := fun h => hxs (h ▸ hv')
              have hxw : x ≠ w := fun h => hxs (h ▸ hw')
              rw [swap_apply_of_ne_of_ne hxu hxv, swap_apply_of_ne_of_ne hxu hxw]
        exact hAs hmemA

/-- Orbit-enlargement theorem: if `A_s ≤ M ≤ Perm α` with `5 ≤ |s|` and `|α| < 2 * |s|`, and `t` is
the `M`-orbit of an element `x₀ ∈ s`, then `A_t ≤ M`. -/
theorem alternatingGroupOfSubset_le_orbit {M : Subgroup (Perm α)} {s : Finset α}
    (h5 : 5 ≤ s.card) (hlarge : Fintype.card α < 2 * s.card) (hAs : alternatingGroupOfSubset s ≤ M)
    {x₀ : α} (hx₀ : x₀ ∈ s) [DecidablePred fun y => ∃ g ∈ M, g x₀ = y] :
    alternatingGroupOfSubset (Finset.univ.filter fun y => ∃ g ∈ M, g x₀ = y) ≤ M := by
  classical
  let t : Finset α := Finset.univ.filter fun y => ∃ g ∈ M, g x₀ = y
  have hst : s ⊆ t := by
    intro y hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_cases hyx : y = x₀
    · exact ⟨1, M.one_mem, hyx.symm⟩
    · obtain ⟨z, hz, hzx, hzy⟩ : ∃ z ∈ s, z ≠ x₀ ∧ z ≠ y := by
        obtain ⟨z, hz⟩ := Finset.one_lt_card.mp (by
          have : 3 ≤ (s.erase x₀ |>.erase y).card := by
            have h1 := Finset.card_erase_of_mem hx₀
            have h2 := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyx, hy⟩)
            omega
          omega : 1 < (s.erase x₀ |>.erase y).card)
        exact ⟨z, (Finset.mem_erase.mp (Finset.mem_erase.mp hz.1).2).2,
          (Finset.mem_erase.mp (Finset.mem_erase.mp hz.1).2).1, (Finset.mem_erase.mp hz.1).1⟩
      refine ⟨swap x₀ z * swap x₀ y, hAs ?_, ?_⟩
      · rw [mem_alternatingGroupOfSubset_iff]
        exact ⟨swap_mul_swap_mem_alternating hzx.symm (Ne.symm hyx),
          swap_mul_swap_support_subset hx₀ hy hz⟩
      · simp [Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hyx hzy.symm]
  -- Induction on `(t \ s).card`.
  suffices ∀ (k : ℕ) (s' : Finset α), (t \ s').card = k → s' ⊆ t → 5 ≤ s'.card →
      Fintype.card α < 2 * s'.card → alternatingGroupOfSubset s' ≤ M → x₀ ∈ s' →
      alternatingGroupOfSubset t ≤ M from
    this (t \ s).card s rfl hst h5 hlarge hAs hx₀
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s' hk hs't hs'5 hs'large hAs' hx₀'
    by_cases hEq : s' = t
    · exact hEq ▸ hAs'
    · have hne_diff : (t \ s').Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro hts'; exact hEq (Finset.Subset.antisymm hs't hts')
      let L : Subgroup (Perm α) :=
        Subgroup.closure {c : Perm α | c ∈ M ∧ c.IsThreeCycle ∧ c.support ⊆ t}
      have hLM : L ≤ M := by
        rw [Subgroup.closure_le]
        exact fun c hc => hc.1
      have hAs'_L : alternatingGroupOfSubset s' ≤ L := by
        refine alternatingGroupOfSubset_le_of_three_cycles fun a ha b hb c hc hab hac hbc => ?_
        have hmemM : swap a c * swap a b ∈ M := by
          apply hAs'
          rw [mem_alternatingGroupOfSubset_iff]
          exact ⟨swap_mul_swap_mem_alternating hac hab,
            swap_mul_swap_support_subset ha hb hc⟩
        refine Subgroup.subset_closure
          ⟨hmemM, Perm.isThreeCycle_swap_mul_swap_same hac hab hbc.symm,
          swap_mul_swap_support_subset (hs't ha) (hs't hb) (hs't hc)⟩
      -- `M` normalizes `L`: conjugating a 3-cycle in `M` supported in `t` gives one in `t`.
      have hM_norm_L : ∀ m ∈ M, ∀ l ∈ L, m * l * m⁻¹ ∈ L := by
        intro m hm l hl
        induction hl using Subgroup.closure_induction with
        | mem c hc =>
          refine Subgroup.subset_closure ⟨M.mul_mem (M.mul_mem hm hc.1) (M.inv_mem hm),
            ?_, ?_⟩
          · -- Conjugation preserves `IsThreeCycle`!
            change (m * c * m⁻¹).cycleType = {3}
            exact Perm.cycleType_conj.trans hc.2.1
          · intro w hw
            have hmw : m⁻¹ w ∈ c.support := by
              rw [Perm.mem_support] at hw ⊢
              intro hfix
              apply hw
              simp only [Perm.coe_mul, Perm.coe_inv, Function.comp_apply]
              exact congrArg m hfix ▸ m.apply_symm_apply w
            have hmemt : m⁻¹ w ∈ t := hc.2.2 hmw
            obtain ⟨g, hg, hgx⟩ := (Finset.mem_filter.mp hmemt).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, m * g, M.mul_mem hm hg, ?_⟩
            simp [Perm.mul_apply, hgx]
        | one => simp [L.one_mem]
        | mul u v _ _ ihu ihv =>
          have hrew : m * (u * v) * m⁻¹ = (m * u * m⁻¹) * (m * v * m⁻¹) := by group
          rw [hrew]; exact L.mul_mem ihu ihv
        | inv u _ ihu =>
          have hrew : m * u⁻¹ * m⁻¹ = (m * u * m⁻¹)⁻¹ := by group
          rw [hrew]; exact L.inv_mem ihu
      -- `L`-orbit `u` of `x₀` equals `t` (else `2 * |s'| ≤ |t| ≤ |α| < 2 * |s'|`).
      let u : Finset α := Finset.univ.filter fun y => ∃ l ∈ L, l x₀ = y
      have hs'u : s' ⊆ u := by
        intro y hy
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_cases hyx : y = x₀
        · exact ⟨1, L.one_mem, hyx.symm⟩
        · obtain ⟨z, hz, hzx, hzy⟩ : ∃ z ∈ s', z ≠ x₀ ∧ z ≠ y := by
            obtain ⟨z, hz⟩ := Finset.one_lt_card.mp (by
              have h1 := Finset.card_erase_of_mem hx₀'
              have h2 := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyx, hy⟩)
              omega : 1 < (s'.erase x₀ |>.erase y).card)
            exact ⟨z, (Finset.mem_erase.mp (Finset.mem_erase.mp hz.1).2).2,
              (Finset.mem_erase.mp (Finset.mem_erase.mp hz.1).2).1, (Finset.mem_erase.mp hz.1).1⟩
          refine ⟨swap x₀ z * swap x₀ y, hAs'_L ?_, ?_⟩
          · rw [mem_alternatingGroupOfSubset_iff]
            exact ⟨swap_mul_swap_mem_alternating hzx.symm (Ne.symm hyx),
              swap_mul_swap_support_subset hx₀' hy hz⟩
          · simp [Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hyx hzy.symm]
      have hut : u ⊆ t := by
        intro y hy
        obtain ⟨l, hl, rfl⟩ := (Finset.mem_filter.mp hy).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hLM hl, rfl⟩
      have hu_eq_t : u = t := by
        by_contra hne_u
        obtain ⟨z, hzt, hzu⟩ := Finset.not_subset.mp (fun h => hne_u (Finset.Subset.antisymm hut h))
        obtain ⟨m, hm, hmx⟩ := (Finset.mem_filter.mp hzt).2
        let u' : Finset α := u.image m
        have hu't : u' ⊆ t := by
          intro w hw
          obtain ⟨y, hyu, rfl⟩ := Finset.mem_image.mp hw
          obtain ⟨l, hl, rfl⟩ := (Finset.mem_filter.mp hyu).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, m * l, M.mul_mem hm (hLM hl), rfl⟩
        have hdisj : Disjoint u u' := by
          rw [Finset.disjoint_left]
          intro w hwu hwu'
          obtain ⟨l₁, hl₁, hl₁x⟩ := (Finset.mem_filter.mp hwu).2
          obtain ⟨y, hyu, rfl⟩ := Finset.mem_image.mp hwu'
          obtain ⟨l₂, hl₂, rfl⟩ := (Finset.mem_filter.mp hyu).2
          -- `m (l₂ x₀) = l₁ x₀` with `m x₀ = z`, so `(m * l₂⁻¹ * m⁻¹) (l₁ x₀) = z`, hence `z ∈ u`!
          have hl' : m * l₂⁻¹ * m⁻¹ ∈ L := hM_norm_L m hm l₂⁻¹ (L.inv_mem hl₂)
          have hmem_z : z ∈ u := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (m * l₂⁻¹ * m⁻¹) * l₁,
              L.mul_mem hl' hl₁, ?_⟩
            have h1 : m⁻¹ (l₁ x₀) = l₂ x₀ := by
              rw [hl₁x]
              exact m.symm_apply_apply (l₂ x₀)
            simp only [Perm.mul_apply, h1]
            change m (l₂.symm (l₂ x₀)) = z
            rw [Equiv.symm_apply_apply, hmx]
          exact hzu hmem_z
        have hcard_le : u.card + u'.card ≤ t.card := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_card (Finset.union_subset hut hu't)
        have hu'card : u'.card = u.card := Finset.card_image_of_injective u m.injective
        have hsc : s'.card ≤ u.card := Finset.card_le_card hs'u
        have htc : t.card ≤ Fintype.card α := Finset.card_le_univ t
        omega
      -- Since `s' ⊂ t = u`, some generator `c` of `L` maps some `a ∈ s'` outside `s'`.
      have hex_gen :
          ∃ c : Perm α, (c ∈ M ∧ c.IsThreeCycle ∧ c.support ⊆ t) ∧ ∃ a ∈ s', c a ∉ s' := by
        by_contra hall
        push Not at hall
        have hL_stab : ∀ l ∈ L, ∀ a ∈ s', l a ∈ s' := by
          intro l hl
          induction hl using Subgroup.closure_induction with
          | mem c hc => exact fun a ha => hall c hc a ha
          | one => exact fun a ha => ha
          | mul u v _ _ ihu ihv => exact fun a ha => ihu _ (ihv a ha)
          | inv u _ ihu =>
            intro a ha
            have hinj : Function.Injective (fun x : s' => (⟨u x.1, ihu x.1 x.2⟩ : s')) :=
              fun x y h => Subtype.ext (u.injective (congrArg Subtype.val h))
            obtain ⟨x, hx⟩ := Finite.injective_iff_surjective.mp hinj ⟨a, ha⟩
            have hx' : u x.1 = a := congrArg Subtype.val hx
            rw [← hx']
            change u.symm (u x.1) ∈ s'
            rw [Equiv.symm_apply_apply]
            exact x.2
        have hus' : u ⊆ s' := by
          intro y hy
          obtain ⟨l, hl, rfl⟩ := (Finset.mem_filter.mp hy).2
          exact hL_stab l hl x₀ hx₀'
        exact hEq (Finset.Subset.antisymm hs't (hu_eq_t ▸ hus'))
      obtain ⟨c, ⟨hcM, hc3, hcsupp⟩, a, ha, hca⟩ := hex_gen
      let y := c a
      have hy_not : y ∉ s' := hca
      have hy_t : y ∈ t := by
        have hy_supp : y ∈ c.support := by
          rw [Perm.mem_support]
          intro hfix
          have hya : y = a := c.injective hfix
          exact hy_not (by rw [hya]; exact ha)
        exact hcsupp hy_supp
      -- Build a 3-cycle `(b', d', y)` in `M` with `b', d' ∈ s'`.
      have h3_in_M : ∃ b' ∈ s', ∃ d' ∈ s', b' ≠ d' ∧ swap b' y * swap b' d' ∈ M := by
        have hca_ne_a : y ≠ a := fun h => hy_not (by rw [h]; exact ha)
        have hcca_ne_y : c y ≠ y := fun h => hca_ne_a (c.injective h)
        have hcca_ne_a : c y ≠ a := by
          intro h
          have h3a : (c ^ 3) a = a := by rw [← hc3.orderOf, pow_orderOf_eq_one]; rfl
          have h2a : c (c a) = a := h
          have h1a : c a = a := by
            have : (c ^ 3) a = c (c (c a)) := by simp [pow_succ, Perm.mul_apply]
            rw [h3a, h2a] at this
            exact this.symm
          exact hca_ne_a h1a
        by_cases hcy : c y ∈ s'
        · -- `|c.support ∩ s'| = 2`: `c⁻¹` is the 3-cycle `swap a y * swap a (c y)`!
          refine ⟨a, ha, c y, hcy, hcca_ne_a.symm, ?_⟩
          set z := c y with hz_def
          have hc_eq : c = swap a z * swap a y := by
            have h3a : (c ^ 3) a = a := by rw [← hc3.orderOf, pow_orderOf_eq_one]; rfl
            have hccy : c z = a := by simpa [pow_succ, sq, Perm.mul_apply, y, hz_def] using h3a
            have hsupp_eq : c.support = {a, y, z} := by
              have hsub : ({a, y, z} : Finset α) ⊆ c.support := by
                intro w hw
                rw [Perm.mem_support]
                rcases Finset.mem_insert.mp hw with rfl | hw'
                · exact hca_ne_a
                · rcases Finset.mem_insert.mp hw' with rfl | hw''
                  · exact hcca_ne_y
                  · rw [Finset.mem_singleton.mp hw'']; rw [hccy]; exact hcca_ne_a.symm
              have hcard3 : ({a, y, z} : Finset α).card = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                  Finset.card_singleton]
                · simp [hcca_ne_y.symm]
                · simp [hca_ne_a.symm, hcca_ne_a.symm]
              exact (Finset.eq_of_subset_of_card_le hsub (by rw [hc3.card_support]; omega)).symm
            ext w
            by_cases h1 : w = a
            · rw [h1, Perm.mul_apply, swap_apply_left,
                swap_apply_of_ne_of_ne hca_ne_a hcca_ne_y.symm]
            · by_cases h2 : w = y
              · rw [h2, Perm.mul_apply, swap_apply_right, swap_apply_left]
              · by_cases h3 : w = z
                · rw [h3, hccy, Perm.mul_apply,
                    swap_apply_of_ne_of_ne hcca_ne_a hcca_ne_y, swap_apply_right]
                · have hwnot : w ∉ c.support := by rw [hsupp_eq]; simp [h1, h2, h3]
                  rw [Perm.notMem_support.mp hwnot, Perm.mul_apply,
                    swap_apply_of_ne_of_ne h1 h2, swap_apply_of_ne_of_ne h1 h3]
          have hcinv : c⁻¹ = swap a y * swap a z := by
            rw [hc_eq, mul_inv_rev, swap_inv, swap_inv]
          rw [← hcinv]
          exact M.inv_mem hcM
        · -- `|c.support ∩ s'| = 1`: conjugate `(a, b, d)` in `A_{s'}` by `c`.
          have hcard_rest : 2 ≤ (s'.erase a).card := by
            rw [Finset.card_erase_of_mem ha]; omega
          obtain ⟨b, hb_er, d, hd_er, hbd⟩ :=
            Finset.one_lt_card.mp (by omega : 1 < (s'.erase a).card)
          have hba : b ≠ a := (Finset.mem_erase.mp hb_er).1
          have hb : b ∈ s' := (Finset.mem_erase.mp hb_er).2
          have hda : d ≠ a := (Finset.mem_erase.mp hd_er).1
          have hd : d ∈ s' := (Finset.mem_erase.mp hd_er).2
          have hsupp_eq : c.support = {a, y, c y} := by
            have h3a : (c ^ 3) a = a := by rw [← hc3.orderOf, pow_orderOf_eq_one]; rfl
            have hccy : c (c y) = a := by simpa [pow_succ, sq, Perm.mul_apply, y] using h3a
            have hsub : ({a, y, c y} : Finset α) ⊆ c.support := by
              intro w hw
              rw [Perm.mem_support]
              rcases Finset.mem_insert.mp hw with rfl | hw'
              · exact hca_ne_a
              · rcases Finset.mem_insert.mp hw' with rfl | hw''
                · exact hcca_ne_y
                · rw [Finset.mem_singleton.mp hw'']; rw [hccy]; exact hcca_ne_a.symm
            have hcard3 : ({a, y, c y} : Finset α).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                Finset.card_singleton]
              · simp [hcca_ne_y.symm]
              · simp [hca_ne_a.symm, hcca_ne_a.symm]
            exact (Finset.eq_of_subset_of_card_le hsub (by rw [hc3.card_support]; omega)).symm
          have hby : b ≠ y := fun h => hy_not (h ▸ hb)
          have hbcy : b ≠ c y := fun h => hcy (h ▸ hb)
          have hdy : d ≠ y := fun h => hy_not (h ▸ hd)
          have hdcy : d ≠ c y := fun h => hcy (h ▸ hd)
          have hcb : c b = b := Perm.notMem_support.mp (by rw [hsupp_eq]; simp [hba, hby, hbcy])
          have hcd : c d = d := Perm.notMem_support.mp (by rw [hsupp_eq]; simp [hda, hdy, hdcy])
          let τ : Perm α := swap a d * swap a b
          have hτM : τ ∈ M := by
            apply hAs'
            rw [mem_alternatingGroupOfSubset_iff]
            exact ⟨swap_mul_swap_mem_alternating hda.symm hba.symm,
              swap_mul_swap_support_subset ha hb hd⟩
          have hconj : c * τ * c⁻¹ = swap b y * swap b d := by
            have hrew : c * (swap a d * swap a b) * c⁻¹ =
                (c * swap a d * c⁻¹) * (c * swap a b * c⁻¹) := by group
            rw [hrew, perm_conj_swap, perm_conj_swap, hcb, hcd]
            change swap y d * swap y b = swap b y * swap b d
            have hyb : y ≠ b := fun h => hy_not (h ▸ hb)
            have hyd : y ≠ d := fun h => hy_not (h ▸ hd)
            exact swap_three_cycle_rot hyb hyd hbd
          refine ⟨b, hb, d, hd, hbd, ?_⟩
          rw [← hconj]
          exact M.mul_mem (M.mul_mem hcM hτM) (M.inv_mem hcM)
      obtain ⟨b', hb', d', hd', hb'd', hcyc'⟩ := h3_in_M
      have hA_ins : alternatingGroupOfSubset (insert y s') ≤ M :=
        alternatingGroupOfSubset_insert (by omega) hAs' hy_not hb' hd' hb'd' hcyc'
      have hlt_diff : (t \ insert y s').card < k := by
        rw [← hk]
        have hsub : t \ insert y s' ⊂ t \ s' := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset_sdiff (Finset.Subset.refl t)
            (Finset.subset_insert y s'), ?_⟩
          intro hEq'
          have hmem : y ∈ t \ s' := Finset.mem_sdiff.mpr ⟨hy_t, hy_not⟩
          rw [← hEq'] at hmem
          exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_insert_self y s')
        exact Finset.card_lt_card hsub
      have hcard_ins : (insert y s').card = s'.card + 1 := Finset.card_insert_of_notMem hy_not
      exact ih _ hlt_diff (insert y s') rfl (Finset.insert_subset hy_t hs't) (by omega)
        (by omega) hA_ins (Finset.mem_insert_of_mem hx₀')

end PaperLib.GroupTheory

