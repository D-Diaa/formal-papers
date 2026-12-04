module

public import PaperLib.Combinatorics.Derangements.Excedance
public import PaperLib.Combinatorics.SymmetricFunction.QuasisymmetricFunction.Basic
public import PaperLib.Order.Extension.LinearExtension
public import Mathlib.Data.Fintype.Perm

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-!
# Reverse $(P, \omega)$-Partitions, Fundamental Quasisymmetric Expansion, and Cover Invariance

This module develops Stanley's theory of reverse $(P, \omega)$-partitions for a poset $P$
equipped with an integer labeling $\omega : P \to \mathbb{Z}$, the fundamental quasisymmetric
expansion of the generating series $K_{P, \omega} \in R[\![x_1, x_2, \dots]\!]$ when $P$ is
finite, linear independence of Gessel's fundamental series $L_{I, n}$, and cover-order invariance
of the descent generating function over linear extensions.

## Main declarations

- **Reverse $(P, \omega)$-partitions**: `PaperLib.Order.IsReversePPartition`,
  `PaperLib.Order.isReversePPartition_def`, `PaperLib.Order.isReversePPartition_iff`,
  `PaperLib.Order.IsReversePPartition.le_of_le`, `PaperLib.Order.IsReversePPartition.lt_of_lt`,
  `PaperLib.Order.IsReversePPartition.le_of_covBy`,
  `PaperLib.Order.IsReversePPartition.lt_of_covBy`,
  `PaperLib.Order.isReversePPartition_iff_covBy`,
  `PaperLib.Order.isReversePPartition_congr_of_covBy`,
  `PaperLib.Order.isReversePPartition_const_iff`.
- **Linear extensions and sequence descents**: `PaperLib.Order.linExtFinset`,
  `PaperLib.Order.linExtFinset_def`, `PaperLib.Order.mem_linExtFinset_iff`,
  `PaperLib.Order.linExtFinset_card`, `PaperLib.Order.funDescentSet`,
  `PaperLib.Order.funDescentSet_def`, `PaperLib.Order.mem_funDescentSet_iff`,
  `PaperLib.Order.funDescentSet_zero`, `PaperLib.Order.funDescentSet_one`,
  `PaperLib.Order.funDescentSet_perm_succ`, `PaperLib.Order.mem_funDescentSet_perm_iff`,
  `PaperLib.Order.card_funDescentSet_perm`.
- **Generating series and fundamental expansion**:
  `PaperLib.Order.summableFamily_reversePPartition`, `PaperLib.Order.reversePPartitionGenFun`,
  `PaperLib.Order.reversePPartitionGenFun_def`,
  `PaperLib.Order.reversePPartitionGenFun_congr_of_covBy`,
  `PaperLib.Order.reversePPartitionGenFun_eq_sum_fundamentalQSymSeries`.
- **Linear independence of fundamental series**: `PaperLib.MvPowerSeries.minSeqOfDescentSet`,
  `PaperLib.MvPowerSeries.minSeqOfDescentSet_def`,
  `PaperLib.MvPowerSeries.minSeqOfDescentSet_apply`,
  `PaperLib.MvPowerSeries.monotone_minSeqOfDescentSet`,
  `PaperLib.MvPowerSeries.descentCompatiblePSeq_minSeqOfDescentSet_iff`,
  `PaperLib.MvPowerSeries.coeff_minSeqOfDescentSet_fundamentalQSymSeries`,
  `PaperLib.MvPowerSeries.sum_fundamentalQSymSeries_eq_iff_card_filter_eq`,
  `PaperLib.MvPowerSeries.sum_fundamentalQSymSeries_eq_iff`,
  `PaperLib.MvPowerSeries.sum_prod_eq_of_sum_fundamentalQSymSeries_eq`.
- **Cover-order invariance**:
  `PaperLib.Order.card_filter_funDescentSet_eq_of_covBy_iff`,
  `PaperLib.Order.sum_descent_genFun_eq_of_covBy_iff`.
-/

public section

namespace PaperLib.Order

open _root_.Order

section ReversePPartition

/-- A function `f : P → ℕ+` on a partially ordered set `P` equipped with a labeling `ω : P → ℤ`
is a **reverse `(P, ω)`-partition** if it is weakly order-preserving (`a ≤ b → f a ≤ f b`) and
strictly order-preserving on comparable pairs whose labels invert
(`a < b → ω b < ω a → f a < f b`). -/
def IsReversePPartition {P : Type*} [PartialOrder P] (ω : P → ℤ) (f : P → ℕ+) : Prop :=
  (∀ ⦃a b : P⦄, a ≤ b → f a ≤ f b) ∧ (∀ ⦃a b : P⦄, a < b → ω b < ω a → f a < f b)

/-- Definitional characterization of `PaperLib.Order.IsReversePPartition`. -/
theorem isReversePPartition_def {P : Type*} [PartialOrder P] (ω : P → ℤ) (f : P → ℕ+) :
    IsReversePPartition ω f =
      ((∀ ⦃a b : P⦄, a ≤ b → f a ≤ f b) ∧ (∀ ⦃a b : P⦄, a < b → ω b < ω a → f a < f b)) := by
  rfl

/-- Characterization of `PaperLib.Order.IsReversePPartition` in terms of global order
relations. -/
@[grind =]
theorem isReversePPartition_iff {P : Type*} [PartialOrder P] {ω : P → ℤ} {f : P → ℕ+} :
    IsReversePPartition ω f ↔
      (∀ ⦃a b : P⦄, a ≤ b → f a ≤ f b) ∧ (∀ ⦃a b : P⦄, a < b → ω b < ω a → f a < f b) :=
  Iff.rfl

/-- A reverse `(P, ω)`-partition is weakly monotone on all comparable pairs. -/
theorem IsReversePPartition.le_of_le {P : Type*} [PartialOrder P] {ω : P → ℤ} {f : P → ℕ+}
    (hf : IsReversePPartition ω f) {a b : P} (hab : a ≤ b) : f a ≤ f b :=
  hf.1 hab

/-- A reverse `(P, ω)`-partition is strictly increasing on every comparable pair `a < b` whose
labels invert (`ω b < ω a`). -/
theorem IsReversePPartition.lt_of_lt {P : Type*} [PartialOrder P] {ω : P → ℤ} {f : P → ℕ+}
    (hf : IsReversePPartition ω f) {a b : P} (hab : a < b) (hω : ω b < ω a) : f a < f b :=
  hf.2 hab hω

/-- A reverse `(P, ω)`-partition satisfies `f a ≤ f b` along every cover edge `a ⋖ b`. -/
theorem IsReversePPartition.le_of_covBy {P : Type*} [PartialOrder P] {ω : P → ℤ} {f : P → ℕ+}
    (hf : IsReversePPartition ω f) {a b : P} (hab : a ⋖ b) : f a ≤ f b :=
  hf.1 hab.le

/-- A reverse `(P, ω)`-partition satisfies `f a < f b` along every descent cover edge `a ⋖ b`
with `ω b < ω a`. -/
theorem IsReversePPartition.lt_of_covBy {P : Type*} [PartialOrder P] {ω : P → ℤ} {f : P → ℕ+}
    (hf : IsReversePPartition ω f) {a b : P} (hab : a ⋖ b) (hω : ω b < ω a) : f a < f b :=
  hf.2 hab.lt hω

private theorem reversePPartition_interval_ind {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableRel (· < · : P → P → Prop)] [DecidableRel (· ≤ · : P → P → Prop)]
    {ω : P → ℤ} {f : P → ℕ+}
    (hle : ∀ ⦃a b : P⦄, a ⋖ b → f a ≤ f b)
    (hlt : ∀ ⦃a b : P⦄, a ⋖ b → ω b < ω a → f a < f b) :
    ∀ (N : ℕ) (a b : P), a < b →
      (Finset.univ.filter fun y : P ↦ a < y ∧ y ≤ b).card = N →
      f a ≤ f b ∧ (ω b < ω a → f a < f b) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro a b hab hN
    let S : Finset P := Finset.univ.filter fun y : P ↦ a < y ∧ y ≤ b
    have hbS : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab, le_rfl⟩
    obtain ⟨c, hcS, hcmin⟩ := (S : Set P).toFinite.exists_minimal ⟨b, hbS⟩
    have hcS' := Finset.mem_filter.mp hcS
    have hac : a < c := hcS'.2.1
    have hcb : c ≤ b := hcS'.2.2
    have hac_cov : a ⋖ c := by
      refine ⟨hac, fun z haz hzc ↦ ?_⟩
      have hzS : z ∈ (S : Set P) := by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S]
        exact ⟨haz, hzc.le.trans hcb⟩
      exact hzc.not_ge (hcmin hzS hzc.le)
    have hfa_le : f a ≤ f c := hle hac_cov
    rcases hcb.eq_or_lt with rfl | hcb_lt
    · exact ⟨hfa_le, fun hω ↦ hlt hac_cov hω⟩
    · let S' : Finset P := Finset.univ.filter fun y : P ↦ c < y ∧ y ≤ b
      have hssub : S' ⊂ S := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun y hy ↦ ?_, fun h ↦ ?_⟩
        · have hy' := Finset.mem_filter.mp hy
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hac.trans hy'.2.1, hy'.2.2⟩
        · have hcS' : c ∈ S' := h ▸ hcS
          simp [S'] at hcS'
      have hlt_card : S'.card < N := hN ▸ Finset.card_lt_card hssub
      obtain ⟨hfc_le, hfc_lt⟩ := ih S'.card hlt_card c b hcb_lt rfl
      refine ⟨hfa_le.trans hfc_le, fun hω ↦ ?_⟩
      rcases lt_or_ge (ω c) (ω a) with hca | hac_le
      · exact lt_of_lt_of_le (hlt hac_cov hca) hfc_le
      · exact lt_of_le_of_lt hfa_le (hfc_lt (lt_of_lt_of_le hω hac_le))

/-- On a finite poset `P`, `PaperLib.Order.IsReversePPartition ω f` holds if and only if
`f` satisfies the cover-edge conditions `a ⋖ b → f a ≤ f b` and
`a ⋖ b → ω b < ω a → f a < f b`. -/
theorem isReversePPartition_iff_covBy {P : Type*} [PartialOrder P] [Finite P]
    (ω : P → ℤ) (f : P → ℕ+) :
    IsReversePPartition ω f ↔
      (∀ ⦃a b : P⦄, a ⋖ b → f a ≤ f b) ∧
      (∀ ⦃a b : P⦄, a ⋖ b → ω b < ω a → f a < f b) := by
  refine ⟨fun hf ↦ ⟨fun _ _ hab ↦ hf.le_of_covBy hab, fun _ _ hab hω ↦ hf.lt_of_covBy hab hω⟩, ?_⟩
  rintro ⟨hle, hlt⟩
  classical
  cases nonempty_fintype P
  refine ⟨fun a b hab ↦ ?_, fun a b hab hω ↦ ?_⟩
  · rcases hab.eq_or_lt with rfl | hlt_ab
    · exact le_rfl
    · exact (reversePPartition_interval_ind hle hlt _ a b hlt_ab rfl).1
  · exact (reversePPartition_interval_ind hle hlt _ a b hab rfl).2 hω

/-- Two labelings `ω` and `ω'` on a finite poset `P` that induce the same descent orientation
along cover edges define the exact same reverse partitions. -/
theorem isReversePPartition_congr_of_covBy {P : Type*} [PartialOrder P] [Finite P]
    {ω ω' : P → ℤ} (hcov : ∀ ⦃a b : P⦄, a ⋖ b → (ω b < ω a ↔ ω' b < ω' a)) (f : P → ℕ+) :
    IsReversePPartition ω f ↔ IsReversePPartition ω' f := by
  simp only [isReversePPartition_iff_covBy]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, fun a b hab hω ↦ h2 hab ?_⟩
  · exact (hcov hab).mpr hω
  · exact (hcov hab).mp hω

/-- A constant map `fun _ ↦ c` is a reverse `(P, ω)`-partition if and only if `ω` is monotone
(that is, `(P, ω)` is naturally labeled). -/
theorem isReversePPartition_const_iff {P : Type*} [PartialOrder P] (ω : P → ℤ) (c : ℕ+) :
    IsReversePPartition ω (fun _ ↦ c) ↔ Monotone ω := by
  rw [isReversePPartition_iff]
  refine ⟨fun ⟨_, hlt⟩ a b hab ↦ ?_, fun hω ↦ ⟨fun _ _ _ ↦ le_rfl, fun _ _ hab hlt ↦ ?_⟩⟩
  · rcases hab.eq_or_lt with rfl | hlt_ab
    · exact le_rfl
    · by_contra hnot
      exact lt_irrefl c (hlt hlt_ab (lt_of_not_ge hnot))
  · exact False.elim (hlt.not_ge (hω hab.le))

end ReversePPartition

section LinearExtensionsAndDescents

/-- The finite set of all linear extensions `σ : Fin (Fintype.card P) ≃ P` of a finite poset
`P`. -/
noncomputable def linExtFinset (P : Type*) [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] :
    Finset (Fin (Fintype.card P) ≃ P) :=
  Finset.univ.filter Equiv.IsLinearExtension

/-- Definitional characterization of `PaperLib.Order.linExtFinset`. -/
theorem linExtFinset_def (P : Type*) [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] :
    linExtFinset P = Finset.univ.filter Equiv.IsLinearExtension := by
  rfl

/-- Membership in `PaperLib.Order.linExtFinset P` holds if and only if `σ.IsLinearExtension`. -/
@[simp, grind =]
theorem mem_linExtFinset_iff {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] (σ : Fin (Fintype.card P) ≃ P) :
    σ ∈ linExtFinset P ↔ σ.IsLinearExtension := by
  simp [linExtFinset_def]

/-- The cardinality of `PaperLib.Order.linExtFinset P` equals `Order.linearExtensionCount P`. -/
theorem linExtFinset_card (P : Type*) [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] :
    (linExtFinset P).card = linearExtensionCount P := by
  have hcard : (linExtFinset P).card = Nat.card ↥(linExtFinset P) := by
    rw [← Fintype.card_coe, Nat.card_eq_fintype_card]
  rw [linearExtensionCount_eq_natCard, hcard]
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun σ ↦ mem_linExtFinset_iff σ)

/-- The descent set of a sequence `f : Fin n → α` into a linear order `α`, consisting of all
indices `j : Fin (n - 1)` such that `f (j + 1) < f j`. -/
def funDescentSet {n : ℕ} {α : Type*} [LinearOrder α] (f : Fin n → α) :
    Finset (Fin (n - 1)) :=
  Finset.univ.filter fun j ↦ f ⟨j.1 + 1, by omega⟩ < f ⟨j.1, by omega⟩

/-- Definitional characterization of `PaperLib.Order.funDescentSet`. -/
theorem funDescentSet_def {n : ℕ} {α : Type*} [LinearOrder α] (f : Fin n → α) :
    funDescentSet f = Finset.univ.filter fun j ↦ f ⟨j.1 + 1, by omega⟩ < f ⟨j.1, by omega⟩ := by
  rfl

/-- Membership in `PaperLib.Order.funDescentSet f` holds iff `f (j + 1) < f j`. -/
@[simp, grind =]
theorem mem_funDescentSet_iff {n : ℕ} {α : Type*} [LinearOrder α] (f : Fin n → α)
    (j : Fin (n - 1)) :
    j ∈ funDescentSet f ↔ f ⟨j.1 + 1, by omega⟩ < f ⟨j.1, by omega⟩ := by
  simp [funDescentSet_def]

/-- Every sequence of length `0` has empty descent set. -/
@[simp]
theorem funDescentSet_zero {α : Type*} [LinearOrder α] (f : Fin 0 → α) :
    funDescentSet f = ∅ := by
  have : IsEmpty (Fin (0 - 1)) := inferInstanceAs (IsEmpty (Fin 0))
  exact Finset.eq_empty_of_isEmpty _

/-- Every sequence of length `1` has empty descent set. -/
@[simp]
theorem funDescentSet_one {α : Type*} [LinearOrder α] (f : Fin 1 → α) :
    funDescentSet f = ∅ := by
  have : IsEmpty (Fin (1 - 1)) := inferInstanceAs (IsEmpty (Fin 0))
  exact Finset.eq_empty_of_isEmpty _

/-- For a permutation `σ : Equiv.Perm (Fin (n + 1))`, mapping `PaperLib.Order.funDescentSet σ`
along `Fin.castSuccEmb` recovers `Equiv.Perm.descentSet σ`. -/
theorem funDescentSet_perm_succ {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    (funDescentSet (σ : Fin (n + 1) → Fin (n + 1))).map Fin.castSuccEmb = σ.descentSet := by
  rw [Equiv.Perm.descentSet_succ_eq_map, funDescentSet_def]
  rfl

/-- Membership in `PaperLib.Order.funDescentSet (σ : Fin n → Fin n)` coincides with membership of
the embedded index in `Equiv.Perm.descentSet σ`. -/
theorem mem_funDescentSet_perm_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin (n - 1)) :
    j ∈ funDescentSet (σ : Fin n → Fin n) ↔ ⟨j.1, by omega⟩ ∈ σ.descentSet := by
  have hj : j.1 + 1 < n := by have := j.isLt; omega
  rw [mem_funDescentSet_iff, Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff]
  exact ⟨fun h ↦ ⟨hj, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- The cardinality of `PaperLib.Order.funDescentSet (σ : Fin n → Fin n)` equals
`σ.descentCount`. -/
theorem card_funDescentSet_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (funDescentSet (σ : Fin n → Fin n)).card = σ.descentCount := by
  rcases n with _ | m
  · simp
  · rw [Equiv.Perm.descentCount_def, ← funDescentSet_perm_succ σ, Finset.card_map]

end LinearExtensionsAndDescents

section GeneratingFunction

/-- The monomial family defining the reverse `(P, ω)`-partition generating series is locally
finite (`PaperLib.MvPowerSeries.SummableFamily`). -/
theorem summableFamily_reversePPartition (R : Type*) [CommSemiring R]
    (P : Type*) [PartialOrder P] [Fintype P] (ω : P → ℤ) :
    MvPowerSeries.SummableFamily
      (fun f : {f : P → ℕ+ // IsReversePPartition ω f} ↦
        ∏ x : P, (MvPowerSeries.X (f.1 x) : MvPowerSeries ℕ+ R)) := by
  simpa using MvPowerSeries.summableFamily_smul_prod_X (R := R) (V := P)
    Subtype.val Subtype.val_injective (fun _ ↦ (1 : R))

/-- The generating series `K_{P, ω}` of reverse `(P, ω)`-partitions in `MvPowerSeries ℕ+ R`. -/
noncomputable def reversePPartitionGenFun (R : Type*) [CommSemiring R]
    (P : Type*) [PartialOrder P] [Fintype P] (ω : P → ℤ) : MvPowerSeries ℕ+ R :=
  MvPowerSeries.lsum fun f : {f : P → ℕ+ // IsReversePPartition ω f} ↦
    ∏ x : P, MvPowerSeries.X (f.1 x)

/-- Definitional characterization of `PaperLib.Order.reversePPartitionGenFun`. -/
theorem reversePPartitionGenFun_def (R : Type*) [CommSemiring R]
    (P : Type*) [PartialOrder P] [Fintype P] (ω : P → ℤ) :
    reversePPartitionGenFun R P ω =
      MvPowerSeries.lsum fun f : {f : P → ℕ+ // IsReversePPartition ω f} ↦
        ∏ x : P, MvPowerSeries.X (f.1 x) := by
  rfl

/-- Two labelings `ω` and `ω'` on `P` that agree in descent orientation on all cover edges have
equal reverse `(P, ω)`-partition generating series. -/
theorem reversePPartitionGenFun_congr_of_covBy (R : Type*) [CommSemiring R]
    (P : Type*) [PartialOrder P] [Fintype P] {ω ω' : P → ℤ}
    (hcov : ∀ ⦃a b : P⦄, a ⋖ b → (ω b < ω a ↔ ω' b < ω' a)) :
    reversePPartitionGenFun R P ω = reversePPartitionGenFun R P ω' := by
  rw [reversePPartitionGenFun_def, reversePPartitionGenFun_def]
  let e : {f : P → ℕ+ // IsReversePPartition ω f} ≃
      {f : P → ℕ+ // IsReversePPartition ω' f} :=
    Equiv.subtypeEquiv (Equiv.refl _) fun f ↦ isReversePPartition_congr_of_covBy hcov f
  let F : {f : P → ℕ+ // IsReversePPartition ω' f} → MvPowerSeries ℕ+ R :=
    fun f ↦ ∏ x : P, MvPowerSeries.X (f.1 x)
  exact MvPowerSeries.lsum_equiv e F

private noncomputable def sortKey {P : Type*} [Fintype P] (f : P → ℕ+) (ω : P → ℤ)
    (e₀ : Fin (Fintype.card P) ≃ P) (r : Fin (Fintype.card P)) : ℕ+ ×ₗ ℤ :=
  toLex (f (e₀ r), ω (e₀ r))

private theorem sortKey_injective {P : Type*} [Fintype P] (f : P → ℕ+) {ω : P → ℤ}
    (hω : Function.Injective ω) (e₀ : Fin (Fintype.card P) ≃ P) :
    Function.Injective (sortKey f ω e₀) := by
  intro r₁ r₂ h
  have h1 : (f (e₀ r₁), ω (e₀ r₁)) = (f (e₀ r₂), ω (e₀ r₂)) := by
    simpa [sortKey] using h
  exact e₀.injective (hω (congrArg Prod.snd h1))

private noncomputable def sortLinearExt {P : Type*} [Fintype P] (f : P → ℕ+) (ω : P → ℤ) :
    Fin (Fintype.card P) ≃ P :=
  let e₀ := (Fintype.equivFin P).symm
  (Tuple.sort (sortKey f ω e₀)).trans e₀

private theorem strictMono_lex_sortLinearExt {P : Type*} [Fintype P] (f : P → ℕ+)
    {ω : P → ℤ} (hω : Function.Injective ω) :
    StrictMono (fun k : Fin (Fintype.card P) ↦
      toLex (f (sortLinearExt f ω k), ω (sortLinearExt f ω k))) := by
  let e₀ := (Fintype.equivFin P).symm
  have hmono : Monotone ((sortKey f ω e₀) ∘ Tuple.sort (sortKey f ω e₀)) :=
    Tuple.monotone_sort (sortKey f ω e₀)
  have hinj : Function.Injective ((sortKey f ω e₀) ∘ Tuple.sort (sortKey f ω e₀)) :=
    (sortKey_injective f hω e₀).comp (Tuple.sort _).injective
  exact hmono.strictMono_of_injective hinj

private theorem isLinearExtension_sortLinearExt {P : Type*} [PartialOrder P] [Fintype P]
    {ω : P → ℤ} (hω : Function.Injective ω) {f : P → ℕ+} (hf : IsReversePPartition ω f) :
    (sortLinearExt f ω).IsLinearExtension := by
  rw [Equiv.isLinearExtension_iff_lt]
  obtain ⟨hle, hlt⟩ := isReversePPartition_iff.mp hf
  have hsm := strictMono_lex_sortLinearExt f hω
  intro i j hij
  by_contra hnot
  rcases eq_or_lt_of_le (not_lt.mp hnot) with rfl | hji
  · exact hij.ne rfl
  · have hlex := hsm hji
    rw [Prod.Lex.toLex_lt_toLex] at hlex
    have hfle : f (sortLinearExt f ω i) ≤ f (sortLinearExt f ω j) := hle hij.le
    rcases hlex with hflt | ⟨heq, hωlt⟩
    · exact hflt.not_ge hfle
    · exact (hlt hij hωlt).ne heq.symm

private theorem descentCompatiblePSeq_sortLinearExt {P : Type*} [Fintype P]
    (f : P → ℕ+) {ω : P → ℤ} (hω : Function.Injective ω) :
    MvPowerSeries.DescentCompatiblePSeq (Fintype.card P)
      (funDescentSet (ω ∘ sortLinearExt f ω)) (f ∘ sortLinearExt f ω) := by
  rw [MvPowerSeries.descentCompatiblePSeq_iff]
  have hsm := strictMono_lex_sortLinearExt f hω
  refine ⟨fun a b hab ↦ ?_, fun p hp ↦ ?_⟩
  · rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hlex := hsm hlt
      rw [Prod.Lex.toLex_lt_toLex] at hlex
      rcases hlex with hflt | ⟨heq, _⟩
      · exact hflt.le
      · exact heq.le
  · rw [mem_funDescentSet_iff] at hp
    have hlt_idx : (⟨p.1, by omega⟩ : Fin (Fintype.card P)) < ⟨p.1 + 1, by omega⟩ := by
      simp [Fin.lt_def]
    have hlex := hsm hlt_idx
    rw [Prod.Lex.toLex_lt_toLex] at hlex
    rcases hlex with hflt | ⟨_, hωlt⟩
    · exact hflt
    · exact False.elim (lt_asymm hp hωlt)

private theorem exists_descent_of_lt_apply {n : ℕ} {φ : Fin n → ℤ} {u v : Fin n}
    (huv : u < v) (hφ : φ v < φ u) :
    ∃ p : Fin (n - 1), u.1 ≤ p.1 ∧ p.1 + 1 ≤ v.1 ∧
      φ ⟨p.1 + 1, by omega⟩ < φ ⟨p.1, by omega⟩ := by
  have hu : u.1 < n := u.isLt
  have hv : v.1 < n := v.isLt
  have huv_nat : u.1 < v.1 := huv
  by_contra hno
  push Not at hno
  have hmono : ∀ d : ℕ, ∀ (hd : u.1 + d ≤ v.1), φ u ≤ φ ⟨u.1 + d, by omega⟩ := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 : φ u ≤ φ ⟨u.1 + d, by omega⟩ := ih (by omega)
      have h2 := hno ⟨u.1 + d, by omega⟩ (Nat.le_add_right u.1 d) hd
      exact h1.trans h2
  have hv_le := hmono (v.1 - u.1) (by omega)
  have heqv : (⟨u.1 + (v.1 - u.1), by omega⟩ : Fin n) = v :=
    Fin.ext (Nat.add_sub_of_le huv.le)
  rw [heqv] at hv_le
  exact hφ.not_ge hv_le

private theorem isReversePPartition_of_sigma_descent {P : Type*} [PartialOrder P] [Fintype P]
    {ω : P → ℤ} {σ : Fin (Fintype.card P) ≃ P} (hσ : σ.IsLinearExtension)
    {i : Fin (Fintype.card P) → ℕ+}
    (hi : MvPowerSeries.DescentCompatiblePSeq (Fintype.card P) (funDescentSet (ω ∘ σ)) i) :
    IsReversePPartition ω (fun x ↦ i (σ.symm x)) := by
  rw [isReversePPartition_iff]
  rw [MvPowerSeries.descentCompatiblePSeq_iff] at hi
  refine ⟨fun a b hab ↦ hi.1 (hσ.symm_le_of_le hab), fun a b hab hω ↦ ?_⟩
  have huv : σ.symm a < σ.symm b := hσ.symm_lt_of_lt hab
  have hω' : (ω ∘ σ) (σ.symm b) < (ω ∘ σ) (σ.symm a) := by simpa using hω
  obtain ⟨p, hpu, hpv, hdesc⟩ := exists_descent_of_lt_apply huv hω'
  have hp_mem : p ∈ funDescentSet (ω ∘ σ) := (mem_funDescentSet_iff _ p).mpr hdesc
  have hp_lt := hi.2 p hp_mem
  have hle1 : i (σ.symm a) ≤ i ⟨p.1, by omega⟩ := hi.1 (Fin.le_def.mpr hpu)
  have hle2 : i ⟨p.1 + 1, by omega⟩ ≤ i (σ.symm b) := hi.1 (Fin.le_def.mpr hpv)
  exact lt_of_le_of_lt hle1 (lt_of_lt_of_le hp_lt hle2)

private theorem strictMono_lex_of_descent {n : ℕ} {P : Type*} (ω : P → ℤ)
    (hω : Function.Injective ω) (σ : Fin n ≃ P) (i : Fin n → ℕ+)
    (hi : MvPowerSeries.DescentCompatiblePSeq n (funDescentSet (ω ∘ σ)) i) :
    StrictMono (fun k : Fin n ↦ toLex (i k, ω (σ k))) := by
  rw [MvPowerSeries.descentCompatiblePSeq_iff] at hi
  intro a b hab
  rw [Prod.Lex.toLex_lt_toLex]
  rcases eq_or_lt_of_le (hi.1 hab.le) with heq | hlt
  · refine Or.inr ⟨heq, ?_⟩
    by_contra hnot
    have hle : ω (σ b) ≤ ω (σ a) := not_lt.mp hnot
    have hne : ω (σ b) ≠ ω (σ a) := fun h ↦ hab.ne (σ.injective (hω h)).symm
    have hlt_ω : ω (σ b) < ω (σ a) := lt_of_le_of_ne hle hne
    obtain ⟨p, hpa, hpb, hdesc⟩ := exists_descent_of_lt_apply (φ := ω ∘ σ) hab hlt_ω
    have hp_mem : p ∈ funDescentSet (ω ∘ σ) := (mem_funDescentSet_iff _ p).mpr hdesc
    have hlt_p := hi.2 p hp_mem
    have hle1 : i a ≤ i ⟨p.1, by omega⟩ := hi.1 (Fin.le_def.mpr hpa)
    have hle2 : i ⟨p.1 + 1, by omega⟩ ≤ i b := hi.1 (Fin.le_def.mpr hpb)
    exact (lt_of_le_of_lt hle1 (lt_of_lt_of_le hlt_p hle2)).ne heq
  · exact Or.inl hlt

private noncomputable def reversePPartitionEquiv (P : Type*) [PartialOrder P] [Fintype P]
    [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)]
    (ω : P → ℤ) (hω : Function.Injective ω) :
    {f : P → ℕ+ // IsReversePPartition ω f} ≃
      Σ σ : ↥(linExtFinset P),
        {i : Fin (Fintype.card P) → ℕ+ //
          MvPowerSeries.DescentCompatiblePSeq (Fintype.card P) (funDescentSet (ω ∘ σ.1)) i} where
  toFun f :=
    ⟨⟨sortLinearExt f.1 ω, (mem_linExtFinset_iff _).mpr (isLinearExtension_sortLinearExt hω f.2)⟩,
      ⟨f.1 ∘ sortLinearExt f.1 ω, descentCompatiblePSeq_sortLinearExt f.1 hω⟩⟩
  invFun p :=
    ⟨fun x ↦ p.2.1 (p.1.1.symm x),
      isReversePPartition_of_sigma_descent ((mem_linExtFinset_iff p.1.1).mp p.1.2) p.2.2⟩
  left_inv f := by
    ext x
    simp
  right_inv p := by
    rcases p with ⟨⟨σ, hσ⟩, ⟨i, hi⟩⟩
    let g : P → ℕ+ := fun x ↦ i (σ.symm x)
    have hσ_ext : σ.IsLinearExtension := (mem_linExtFinset_iff σ).mp hσ
    have hg : IsReversePPartition ω g := isReversePPartition_of_sigma_descent hσ_ext hi
    let σ' : Fin (Fintype.card P) ≃ P := sortLinearExt g ω
    let π : Equiv.Perm (Fin (Fintype.card P)) := σ'.trans σ.symm
    have hsm_g : StrictMono (fun k ↦ toLex (g (σ' k), ω (σ' k))) :=
      strictMono_lex_sortLinearExt g hω
    have hsm_i : StrictMono (fun k ↦ toLex (i k, ω (σ k))) :=
      strictMono_lex_of_descent ω hω σ i hi
    have hπ_sm : StrictMono π := by
      intro a b hab
      apply hsm_i.lt_iff_lt.mp
      have hcomp : ∀ k, toLex (i (π k), ω (σ (π k))) = toLex (g (σ' k), ω (σ' k)) := fun k ↦ by
        simp [π, g]
      rw [hcomp a, hcomp b]
      exact hsm_g hab
    have hπ_one : π = 1 := (Equiv.Perm.monotone_iff π).mp hπ_sm.monotone
    have hσ_eq : σ' = σ := by
      ext k
      have hk := congrArg (fun e : Equiv.Perm (Fin (Fintype.card P)) ↦ σ (e k)) hπ_one
      simpa [π] using hk
    have hsub : (⟨σ', (mem_linExtFinset_iff σ').mpr (isLinearExtension_sortLinearExt hω hg)⟩ :
        ↥(linExtFinset P)) = ⟨σ, hσ⟩ := Subtype.ext hσ_eq
    dsimp only
    refine Sigma.ext hsub ?_
    refine (Subtype.heq_iff_coe_eq ?_).mpr ?_
    · intro j
      change MvPowerSeries.DescentCompatiblePSeq (Fintype.card P) (funDescentSet (ω ∘ σ')) j ↔
        MvPowerSeries.DescentCompatiblePSeq (Fintype.card P) (funDescentSet (ω ∘ σ)) j
      rw [hσ_eq]
    · funext k
      change g (σ' k) = i k
      simp [g, hσ_eq]

/-- **Fundamental quasisymmetric expansion of reverse `(P, ω)`-partitions**: when `ω : P → ℤ` is
injective on a finite poset `P`, the generating series `K_{P, ω}` equals the sum of Gessel's
fundamental quasisymmetric series `L_{\mathrm{Des}(\omega \circ \sigma), |P|}` over all linear
extensions `σ ∈ linExtFinset P`. -/
theorem reversePPartitionGenFun_eq_sum_fundamentalQSymSeries (R : Type*) [CommSemiring R]
    (P : Type*) [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] {ω : P → ℤ} (hω : Function.Injective ω) :
    reversePPartitionGenFun R P ω =
      ∑ σ ∈ linExtFinset P,
        MvPowerSeries.fundamentalQSymSeries R (Fintype.card P) (funDescentSet (ω ∘ σ)) := by
  let e := reversePPartitionEquiv P ω hω
  let H : (Σ σ : ↥(linExtFinset P),
      {i : Fin (Fintype.card P) → ℕ+ //
        MvPowerSeries.DescentCompatiblePSeq (Fintype.card P) (funDescentSet (ω ∘ σ.1)) i}) →
      MvPowerSeries ℕ+ R :=
    fun p ↦ ∏ k : Fin (Fintype.card P), MvPowerSeries.X (p.2.1 k)
  have hcomp : ∀ f : {f : P → ℕ+ // IsReversePPartition ω f},
      H (e f) = ∏ x : P, (MvPowerSeries.X (f.1 x) : MvPowerSeries ℕ+ R) := fun f ↦ by
    dsimp [H, e, reversePPartitionEquiv]
    exact Equiv.prod_comp (sortLinearExt f.1 ω)
      fun x ↦ (MvPowerSeries.X (f.1 x) : MvPowerSeries ℕ+ R)
  have hsum_comp : MvPowerSeries.SummableFamily (H ∘ e) := by
    have hfun : (H ∘ e) = fun f : {f : P → ℕ+ // IsReversePPartition ω f} ↦
        ∏ x : P, (MvPowerSeries.X (f.1 x) : MvPowerSeries ℕ+ R) := funext hcomp
    rw [hfun]
    exact summableFamily_reversePPartition R P ω
  have hH : MvPowerSeries.SummableFamily H := (MvPowerSeries.summableFamily_equiv e).mp hsum_comp
  symm
  rw [← Finset.sum_coe_sort (linExtFinset P)]
  rw [← MvPowerSeries.lsum_fintype (fun σ : ↥(linExtFinset P) ↦
    MvPowerSeries.fundamentalQSymSeries R (Fintype.card P) (funDescentSet (ω ∘ σ.1)))]
  simp_rw [MvPowerSeries.fundamentalQSymSeries_def]
  rw [← MvPowerSeries.lsum_sigma hH, ← MvPowerSeries.lsum_equiv e H, reversePPartitionGenFun_def]
  congr 1
  exact funext hcomp

end GeneratingFunction

end PaperLib.Order

namespace PaperLib.MvPowerSeries

open _root_.MvPowerSeries

section DescentSetSeparation

/-- The minimal positive-integer sequence of length `n` compatible with a descent set
`I : Finset (Fin (n - 1))`, whose `k`-th entry equals `1 + #{j ∈ I | j < k}`. -/
def minSeqOfDescentSet {n : ℕ} (I : Finset (Fin (n - 1))) (k : Fin n) : ℕ+ :=
  ⟨1 + (I.filter fun j ↦ j.1 < k.1).card, Nat.add_pos_left Nat.one_pos _⟩

/-- Definitional characterization of `PaperLib.MvPowerSeries.minSeqOfDescentSet`. -/
theorem minSeqOfDescentSet_def {n : ℕ} (I : Finset (Fin (n - 1))) :
    minSeqOfDescentSet I =
      fun k : Fin n ↦
        ⟨1 + (I.filter fun j ↦ j.1 < k.1).card, Nat.add_pos_left Nat.one_pos _⟩ := by
  rfl

/-- Entrywise evaluation of `PaperLib.MvPowerSeries.minSeqOfDescentSet`. -/
@[simp, grind =]
theorem minSeqOfDescentSet_apply {n : ℕ} (I : Finset (Fin (n - 1))) (k : Fin n) :
    minSeqOfDescentSet I k =
      ⟨1 + (I.filter fun j ↦ j.1 < k.1).card, Nat.add_pos_left Nat.one_pos _⟩ := by
  rfl

/-- `PaperLib.MvPowerSeries.minSeqOfDescentSet I` is weakly monotone. -/
theorem monotone_minSeqOfDescentSet {n : ℕ} (I : Finset (Fin (n - 1))) :
    Monotone (minSeqOfDescentSet I) := by
  intro a b hab
  change (1 + (I.filter fun j ↦ j.1 < a.1).card) ≤ 1 + (I.filter fun j ↦ j.1 < b.1).card
  refine Nat.add_le_add_left (Finset.card_le_card fun j hj ↦ ?_) 1
  rw [Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, lt_of_lt_of_le hj.2 hab⟩

private theorem minSeqOfDescentSet_succ_val {n : ℕ} (J : Finset (Fin (n - 1)))
    (p : Fin (n - 1)) :
    (minSeqOfDescentSet J ⟨p.1 + 1, by omega⟩ : ℕ) =
      (minSeqOfDescentSet J ⟨p.1, by omega⟩ : ℕ) + if p ∈ J then 1 else 0 := by
  simp only [minSeqOfDescentSet_apply, PNat.mk_coe]
  by_cases hp : p ∈ J
  · rw [ite_eq_left hp]
    have hset : (J.filter fun j ↦ j.1 < p.1 + 1) =
        insert p (J.filter fun j ↦ j.1 < p.1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · intro ⟨hjJ, hlt⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h | h
        · exact Or.inr ⟨hjJ, h⟩
        · exact Or.inl (Fin.ext h)
      · rintro (rfl | ⟨hjJ, hlt⟩)
        · exact ⟨hp, Nat.lt_succ_self _⟩
        · exact ⟨hjJ, Nat.lt_succ_of_lt hlt⟩
    rw [hset, Finset.card_insert_of_notMem (by simp)]
    omega
  · rw [ite_eq_right hp]
    have hset : (J.filter fun j ↦ j.1 < p.1 + 1) = J.filter fun j ↦ j.1 < p.1 := by
      ext j
      simp only [Finset.mem_filter]
      refine ⟨fun ⟨hjJ, hlt⟩ ↦ ⟨hjJ, ?_⟩, fun ⟨hjJ, hlt⟩ ↦ ⟨hjJ, Nat.lt_succ_of_lt hlt⟩⟩
      exact lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) fun h ↦ hp (Fin.ext h ▸ hjJ)
    rw [hset, add_zero]

/-- `PaperLib.MvPowerSeries.minSeqOfDescentSet J` is `I`-descent-compatible iff `I ⊆ J`. -/
theorem descentCompatiblePSeq_minSeqOfDescentSet_iff {n : ℕ}
    (I J : Finset (Fin (n - 1))) :
    DescentCompatiblePSeq n I (minSeqOfDescentSet J) ↔ I ⊆ J := by
  rw [descentCompatiblePSeq_iff]
  refine ⟨fun ⟨_, hstep⟩ p hpI ↦ ?_, fun hsub ↦ ⟨monotone_minSeqOfDescentSet J, fun p hpI ↦ ?_⟩⟩
  · have hlt : (minSeqOfDescentSet J ⟨p.1, by omega⟩ : ℕ) <
        (minSeqOfDescentSet J ⟨p.1 + 1, by omega⟩ : ℕ) := hstep p hpI
    rw [minSeqOfDescentSet_succ_val] at hlt
    by_contra hpJ
    rw [ite_eq_right hpJ, add_zero] at hlt
    exact lt_irrefl _ hlt
  · change (minSeqOfDescentSet J ⟨p.1, by omega⟩ : ℕ) <
        (minSeqOfDescentSet J ⟨p.1 + 1, by omega⟩ : ℕ)
    rw [minSeqOfDescentSet_succ_val, ite_eq_left (hsub hpI)]
    exact Nat.lt_succ_self _

private theorem eq_of_monotone_of_pnatSeqWeight_eq {n : ℕ} {f g : Fin n → ℕ+}
    (hf : Monotone f) (hg : Monotone g) (hw : pnatSeqWeight f = pnatSeqWeight g) : f = g := by
  have hcount : ∀ (h : Fin n → ℕ+) (v : ℕ+),
      (Finset.univ.filter fun k : Fin n ↦ h k ≤ v).card =
        ∑ w ∈ (Finset.range (v : ℕ)).image Nat.succPNat, pnatSeqWeight h w := by
    intro h v
    let T : Finset ℕ+ := (Finset.range (v : ℕ)).image Nat.succPNat
    have hmem : ∀ w : ℕ+, w ∈ T ↔ w ≤ v := by
      intro w
      simp only [T, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨m, hm, rfl⟩
        change m + 1 ≤ (v : ℕ)
        omega
      · intro hw
        have hpos : 0 < (w : ℕ) := w.pos
        have hle : (w : ℕ) ≤ (v : ℕ) := hw
        refine ⟨(w : ℕ) - 1, by omega, PNat.eq ?_⟩
        simp only [Nat.succPNat_coe]
        omega
    rw [Finset.card_eq_sum_card_fiberwise (f := h) (t := T)
      fun k hk ↦ (hmem (h k)).mpr (Finset.mem_filter.mp hk).2]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [pnatSeqWeight_apply]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h1 ↦ h1.2, fun h2 ↦ ⟨h2 ▸ (hmem w).mp hw, h2⟩⟩
  have hle_iff : ∀ (k : Fin n) (v : ℕ+), f k ≤ v ↔ g k ≤ v := fun k v ↦ by
    rw [← Tuple.lt_card_le_iff_apply_le_of_monotone hf,
      ← Tuple.lt_card_le_iff_apply_le_of_monotone hg, hcount f v, hcount g v, hw]
  funext k
  exact le_antisymm ((hle_iff k (g k)).mpr le_rfl) ((hle_iff k (f k)).mp le_rfl)

/-- Evaluating `fundamentalQSymSeries R n I` at the monomial weight of
`minSeqOfDescentSet J` yields `1` if `I ⊆ J` and `0` otherwise. -/
theorem coeff_minSeqOfDescentSet_fundamentalQSymSeries (R : Type*) [CommSemiring R] (n : ℕ)
    (I J : Finset (Fin (n - 1))) :
    coeff (pnatSeqWeight (minSeqOfDescentSet J)) (fundamentalQSymSeries R n I) =
      if I ⊆ J then 1 else 0 := by
  rw [coeff_fundamentalQSymSeries]
  by_cases hIJ : I ⊆ J
  · rw [ite_eq_left hIJ]
    let x₀ : { i : Fin n → ℕ+ // DescentCompatiblePSeq n I i } :=
      ⟨minSeqOfDescentSet J, (descentCompatiblePSeq_minSeqOfDescentSet_iff I J).mpr hIJ⟩
    have hset : { i : { i : Fin n → ℕ+ // DescentCompatiblePSeq n I i } |
        pnatSeqWeight i.1 = pnatSeqWeight (minSeqOfDescentSet J) } = {x₀} := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun hw ↦ Subtype.ext ?_, fun hi ↦ hi ▸ rfl⟩
      exact eq_of_monotone_of_pnatSeqWeight_eq i.2.1 (monotone_minSeqOfDescentSet J) hw
    rw [hset, Set.ncard_singleton, Nat.cast_one]
  · rw [ite_eq_right hIJ]
    have hset : { i : { i : Fin n → ℕ+ // DescentCompatiblePSeq n I i } |
        pnatSeqWeight i.1 = pnatSeqWeight (minSeqOfDescentSet J) } = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro i hw
      have heq : i.1 = minSeqOfDescentSet J :=
        eq_of_monotone_of_pnatSeqWeight_eq i.2.1 (monotone_minSeqOfDescentSet J) hw
      have hd : DescentCompatiblePSeq n I (minSeqOfDescentSet J) := heq ▸ i.2
      exact hIJ ((descentCompatiblePSeq_minSeqOfDescentSet_iff I J).mp hd)
    rw [hset, Set.ncard_empty, Nat.cast_zero]

private theorem card_filter_eq_of_sum_fundamentalQSymSeries_eq {ι₁ ι₂ : Type*} {n : ℕ}
    {R : Type*} [CommSemiring R] [CharZero R]
    {A : Finset ι₁} {B : Finset ι₂}
    {D₁ : ι₁ → Finset (Fin (n - 1))} {D₂ : ι₂ → Finset (Fin (n - 1))}
    (heq : (∑ a ∈ A, fundamentalQSymSeries R n (D₁ a)) =
      ∑ b ∈ B, fundamentalQSymSeries R n (D₂ b)) :
    ∀ J : Finset (Fin (n - 1)),
      (A.filter fun a ↦ D₁ a = J).card = (B.filter fun b ↦ D₂ b = J).card := by
  have hsub : ∀ J : Finset (Fin (n - 1)),
      (A.filter fun a ↦ D₁ a ⊆ J).card = (B.filter fun b ↦ D₂ b ⊆ J).card := by
    intro J
    have hc := congrArg (coeff (pnatSeqWeight (minSeqOfDescentSet J))) heq
    simp only [map_sum, coeff_minSeqOfDescentSet_fundamentalQSymSeries, Finset.sum_boole] at hc
    exact Nat.cast_injective hc
  have hind : ∀ k : ℕ, ∀ J : Finset (Fin (n - 1)), J.card = k →
      (A.filter fun a ↦ D₁ a = J).card = (B.filter fun b ↦ D₂ b = J).card := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro J hJ
      have hpartA : (A.filter fun a ↦ D₁ a ⊆ J).card =
          ∑ I ∈ J.powerset, (A.filter fun a ↦ D₁ a = I).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := D₁) (t := J.powerset)
          fun a ha ↦ Finset.mem_powerset.mpr (Finset.mem_filter.mp ha).2]
        refine Finset.sum_congr rfl fun I hI ↦ ?_
        congr 1; ext a
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨ha, _⟩, haI⟩ ↦ ⟨ha, haI⟩,
          fun ⟨ha, haI⟩ ↦ ⟨⟨ha, haI ▸ Finset.mem_powerset.mp hI⟩, haI⟩⟩
      have hpartB : (B.filter fun b ↦ D₂ b ⊆ J).card =
          ∑ I ∈ J.powerset, (B.filter fun b ↦ D₂ b = I).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := D₂) (t := J.powerset)
          fun b hb ↦ Finset.mem_powerset.mpr (Finset.mem_filter.mp hb).2]
        refine Finset.sum_congr rfl fun I hI ↦ ?_
        congr 1; ext b
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨hb, _⟩, hbI⟩ ↦ ⟨hb, hbI⟩,
          fun ⟨hb, hbI⟩ ↦ ⟨⟨hb, hbI ▸ Finset.mem_powerset.mp hI⟩, hbI⟩⟩
      have hsplitA : ∑ I ∈ J.powerset, (A.filter fun a ↦ D₁ a = I).card =
          (A.filter fun a ↦ D₁ a = J).card +
            ∑ I ∈ J.powerset.erase J, (A.filter fun a ↦ D₁ a = I).card := by
        rw [← Finset.add_sum_erase J.powerset _ (Finset.mem_powerset.mpr Finset.Subset.rfl)]
      have hsplitB : ∑ I ∈ J.powerset, (B.filter fun b ↦ D₂ b = I).card =
          (B.filter fun b ↦ D₂ b = J).card +
            ∑ I ∈ J.powerset.erase J, (B.filter fun b ↦ D₂ b = I).card := by
        rw [← Finset.add_sum_erase J.powerset _ (Finset.mem_powerset.mpr Finset.Subset.rfl)]
      have htail : (∑ I ∈ J.powerset.erase J, (A.filter fun a ↦ D₁ a = I).card) =
          ∑ I ∈ J.powerset.erase J, (B.filter fun b ↦ D₂ b = I).card := by
        refine Finset.sum_congr rfl fun I hI ↦ ?_
        have hssub : I ⊂ J := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.mem_powerset.mp (Finset.mem_erase.mp hI).2, (Finset.mem_erase.mp hI).1⟩
        exact ih I.card (hJ ▸ Finset.card_lt_card hssub) I rfl
      have htot := hsub J
      rw [hpartA, hpartB, hsplitA, hsplitB, htail] at htot
      omega
  exact fun J ↦ hind J.card J rfl

/-- Over any characteristic-zero commutative semiring `R` (in particular `ℤ`), two finite sums
of Gessel's fundamental series `fundamentalQSymSeries R n (D₁ a)` and
`fundamentalQSymSeries R n (D₂ b)` are equal if and only if each descent subset `I` occurs with
the same multiplicity in both sums. -/
theorem sum_fundamentalQSymSeries_eq_iff_card_filter_eq {ι₁ ι₂ : Type*} {n : ℕ}
    (R : Type*) [CommSemiring R] [CharZero R]
    (A : Finset ι₁) (B : Finset ι₂)
    (D₁ : ι₁ → Finset (Fin (n - 1))) (D₂ : ι₂ → Finset (Fin (n - 1))) :
    (∑ a ∈ A, fundamentalQSymSeries R n (D₁ a)) = ∑ b ∈ B, fundamentalQSymSeries R n (D₂ b) ↔
      ∀ I : Finset (Fin (n - 1)),
        (A.filter fun a ↦ D₁ a = I).card = (B.filter fun b ↦ D₂ b = I).card := by
  classical
  refine ⟨fun h ↦ card_filter_eq_of_sum_fundamentalQSymSeries_eq h, fun hcard ↦ ?_⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s := A) (t := Finset.univ)
      (fun a _ ↦ Finset.mem_univ (D₁ a)),
    ← Finset.sum_fiberwise_of_maps_to (s := B) (t := Finset.univ)
      (fun b _ ↦ Finset.mem_univ (D₂ b))]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hL : (∑ a ∈ A with D₁ a = I, fundamentalQSymSeries R n (D₁ a)) =
      (A.filter fun a ↦ D₁ a = I).card • fundamentalQSymSeries R n I := by
    rw [Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2],
      Finset.sum_const]
  have hR : (∑ b ∈ B with D₂ b = I, fundamentalQSymSeries R n (D₂ b)) =
      (B.filter fun b ↦ D₂ b = I).card • fundamentalQSymSeries R n I := by
    rw [Finset.sum_congr rfl fun b hb ↦ by rw [(Finset.mem_filter.mp hb).2],
      Finset.sum_const]
  rw [hL, hR, hcard I]

/-- Single-domain specialization of
`PaperLib.MvPowerSeries.sum_fundamentalQSymSeries_eq_iff_card_filter_eq`. -/
theorem sum_fundamentalQSymSeries_eq_iff {ι : Type*} {n : ℕ}
    (R : Type*) [CommSemiring R] [CharZero R]
    (A B : Finset ι) (D : ι → Finset (Fin (n - 1))) :
    (∑ a ∈ A, fundamentalQSymSeries R n (D a)) = ∑ b ∈ B, fundamentalQSymSeries R n (D b) ↔
      ∀ I : Finset (Fin (n - 1)),
        (A.filter fun a ↦ D a = I).card = (B.filter fun b ↦ D b = I).card :=
  sum_fundamentalQSymSeries_eq_iff_card_filter_eq R A B D D

/-- If two finite families have equal sums of fundamental quasisymmetric series over a
characteristic-zero commutative semiring `R` (such as `ℤ`), then their descent-monomial
generating functions `∑ ∏ j ∈ D, t j` agree over every commutative semiring `S`. -/
theorem sum_prod_eq_of_sum_fundamentalQSymSeries_eq {ι₁ ι₂ : Type*} {n : ℕ}
    {R : Type*} [CommSemiring R] [CharZero R]
    {A : Finset ι₁} {B : Finset ι₂}
    {D₁ : ι₁ → Finset (Fin (n - 1))} {D₂ : ι₂ → Finset (Fin (n - 1))}
    (h : (∑ a ∈ A, fundamentalQSymSeries R n (D₁ a)) =
      ∑ b ∈ B, fundamentalQSymSeries R n (D₂ b))
    (S : Type*) [CommSemiring S] (t : Fin (n - 1) → S) :
    (∑ a ∈ A, ∏ j ∈ D₁ a, t j) = ∑ b ∈ B, ∏ j ∈ D₂ b, t j := by
  classical
  have hcard := (sum_fundamentalQSymSeries_eq_iff_card_filter_eq R A B D₁ D₂).mp h
  rw [← Finset.sum_fiberwise_of_maps_to (s := A) (t := Finset.univ)
      (fun a _ ↦ Finset.mem_univ (D₁ a)),
    ← Finset.sum_fiberwise_of_maps_to (s := B) (t := Finset.univ)
      (fun b _ ↦ Finset.mem_univ (D₂ b))]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hL : (∑ a ∈ A with D₁ a = I, ∏ j ∈ D₁ a, t j) =
      (A.filter fun a ↦ D₁ a = I).card • ∏ j ∈ I, t j := by
    rw [Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2],
      Finset.sum_const]
  have hR : (∑ b ∈ B with D₂ b = I, ∏ j ∈ D₂ b, t j) =
      (B.filter fun b ↦ D₂ b = I).card • ∏ j ∈ I, t j := by
    rw [Finset.sum_congr rfl fun b hb ↦ by rw [(Finset.mem_filter.mp hb).2],
      Finset.sum_const]
  rw [hL, hR, hcard I]

end DescentSetSeparation

end PaperLib.MvPowerSeries

namespace PaperLib.Order

open _root_.Order

section CoverOrderInvariance

private theorem covBy_gt_iff_of_lt_iff {P : Type*} [PartialOrder P] {ω ω' : P → ℤ}
    (hω : Function.Injective ω) (hω' : Function.Injective ω')
    (hcov : ∀ a b : P, a ⋖ b → (ω a < ω b ↔ ω' a < ω' b)) :
    ∀ ⦃a b : P⦄, a ⋖ b → (ω b < ω a ↔ ω' b < ω' a) := by
  intro a b hab
  have hne : ω a ≠ ω b := fun h ↦ hab.ne (hω h)
  have hne' : ω' a ≠ ω' b := fun h ↦ hab.ne (hω' h)
  rw [lt_iff_not_ge, lt_iff_not_ge, le_iff_lt_or_eq, le_iff_lt_or_eq]
  simp [hne, hne', hcov a b hab]

private lemma sum_fundamentalQSymSeries_linExt_congr_of_covBy {P : Type*} [PartialOrder P]
    [Fintype P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)]
    {ω ω' : P → ℤ} (hω : Function.Injective ω) (hω' : Function.Injective ω')
    (hcov : ∀ a b : P, a ⋖ b → (ω a < ω b ↔ ω' a < ω' b)) :
    (∑ σ ∈ linExtFinset P,
        MvPowerSeries.fundamentalQSymSeries ℤ (Fintype.card P) (funDescentSet (ω ∘ σ))) =
      ∑ σ ∈ linExtFinset P,
        MvPowerSeries.fundamentalQSymSeries ℤ (Fintype.card P) (funDescentSet (ω' ∘ σ)) := by
  rw [← reversePPartitionGenFun_eq_sum_fundamentalQSymSeries ℤ P hω,
    ← reversePPartitionGenFun_eq_sum_fundamentalQSymSeries ℤ P hω']
  exact reversePPartitionGenFun_congr_of_covBy ℤ P (covBy_gt_iff_of_lt_iff hω hω' hcov)

/-- **Cover-order invariance of the descent-set distribution**: if two injective labelings
`ω ω' : P → ℤ` on a finite poset `P` induce the same orientation on every cover edge `a ⋖ b`,
then every descent subset `I` occurs equally often among linear extensions `σ ∈ linExtFinset P`
for `ω ∘ σ` and for `ω' ∘ σ`. -/
theorem card_filter_funDescentSet_eq_of_covBy_iff {P : Type*} [PartialOrder P]
    [Fintype P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)] {ω ω' : P → ℤ}
    (hω : Function.Injective ω) (hω' : Function.Injective ω')
    (hcov : ∀ a b : P, a ⋖ b → (ω a < ω b ↔ ω' a < ω' b))
    (I : Finset (Fin (Fintype.card P - 1))) :
    ((linExtFinset P).filter fun σ : Fin (Fintype.card P) ≃ P ↦
        funDescentSet (ω ∘ σ) = I).card =
      ((linExtFinset P).filter fun σ : Fin (Fintype.card P) ≃ P ↦
        funDescentSet (ω' ∘ σ) = I).card := by
  have hgen := sum_fundamentalQSymSeries_linExt_congr_of_covBy hω hω' hcov
  exact (MvPowerSeries.sum_fundamentalQSymSeries_eq_iff_card_filter_eq ℤ
    (linExtFinset P) (linExtFinset P)
    (fun σ : Fin (Fintype.card P) ≃ P ↦ funDescentSet (ω ∘ σ))
    (fun σ : Fin (Fintype.card P) ≃ P ↦ funDescentSet (ω' ∘ σ))).mp hgen I

/-- **Cover-order invariance of the descent generating function**: if two injective labelings
`ω ω' : P → ℤ` on a finite poset `P` satisfy `ω a < ω b ↔ ω' a < ω' b` on every cover edge
`a ⋖ b`, then for any commutative semiring `R` and any weights `t : Fin (Fintype.card P - 1) → R`,
`∑ σ ∈ linExtFinset P, ∏ j ∈ funDescentSet (ω ∘ σ), t j` is invariant under replacing `ω` with
`ω'`. -/
theorem sum_descent_genFun_eq_of_covBy_iff {P : Type*} [PartialOrder P]
    [Fintype P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)] {ω ω' : P → ℤ}
    (hω : Function.Injective ω) (hω' : Function.Injective ω')
    (hcov : ∀ a b : P, a ⋖ b → (ω a < ω b ↔ ω' a < ω' b))
    (R : Type*) [CommSemiring R] (t : Fin (Fintype.card P - 1) → R) :
    (∑ σ ∈ linExtFinset P, ∏ j ∈ funDescentSet (ω ∘ σ), t j) =
      ∑ σ ∈ linExtFinset P, ∏ j ∈ funDescentSet (ω' ∘ σ), t j := by
  have hgen := sum_fundamentalQSymSeries_linExt_congr_of_covBy hω hω' hcov
  exact MvPowerSeries.sum_prod_eq_of_sum_fundamentalQSymSeries_eq hgen R t

end CoverOrderInvariance

section Witnesses

private theorem finTwoProd_covBy_iff (a b : Fin 2 × Fin 2) :
    a ⋖ b ↔ (a.1 ≤ b.1 ∧ a.2 ≤ b.2) ∧ ¬ (b.1 ≤ a.1 ∧ b.2 ≤ a.2) ∧
      ∀ c ∈ (Finset.univ : Finset (Fin 2 × Fin 2)),
        ((a.1 ≤ c.1 ∧ a.2 ≤ c.2) ∧ ¬ (c.1 ≤ a.1 ∧ c.2 ≤ a.2)) →
        ¬ ((c.1 ≤ b.1 ∧ c.2 ≤ b.2) ∧ ¬ (b.1 ≤ c.1 ∧ b.2 ≤ c.2)) := by
  simp only [CovBy, lt_iff_le_not_ge, Prod.le_def]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, fun c _ hc ↦ h3 hc⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, fun c hc ↦ h3 c (Finset.mem_univ c) hc⟩⟩

-- Non-vacuity witness on the diamond poset `Fin 2 × Fin 2`.
example :
    IsReversePPartition
      (fun x : Fin 2 × Fin 2 ↦
        if x.1 = 0 then (if x.2 = 0 then (0 : ℤ) else 2) else (if x.2 = 0 then 3 else 1))
      (fun x : Fin 2 × Fin 2 ↦ if x = (1, 1) then (2 : ℕ+) else 1) := by
  rw [isReversePPartition_iff_covBy]
  refine ⟨fun a b hab ↦ ?_, fun a b hab hω ↦ ?_⟩
  · fin_cases a <;> fin_cases b <;>
      simp only [finTwoProd_covBy_iff] at hab <;> revert hab <;> decide
  · fin_cases a <;> fin_cases b <;>
      simp only [finTwoProd_covBy_iff] at hab <;> revert hab hω <;> decide

-- Negative witness on `Fin 2 × Fin 2`: constant `1` fails when a descent cover edge exists.
example :
    ¬ IsReversePPartition
      (fun x : Fin 2 × Fin 2 ↦
        if x.1 = 0 then (if x.2 = 0 then (0 : ℤ) else 2) else (if x.2 = 0 then 3 else 1))
      (fun _ : Fin 2 × Fin 2 ↦ (1 : ℕ+)) := by
  intro h
  have hcov : ((0, 1) : Fin 2 × Fin 2) ⋖ (1, 1) :=
    (finTwoProd_covBy_iff _ _).mpr (by decide)
  exact lt_irrefl (1 : ℕ+) (h.lt_of_covBy hcov (by decide))

-- Non-vacuity check on `ℚ`: non-monotone functions fail `IsReversePPartition` on dense posets.
example :
    ¬ IsReversePPartition (fun _ : ℚ ↦ (0 : ℤ)) (fun x : ℚ ↦ if x ≤ 0 then (2 : ℕ+) else 1) := by
  intro h
  have hle := h.le_of_le (zero_le_one' ℚ)
  norm_num at hle

-- Non-vacuity check on `ℚ`: reversing labeling rejects constant maps even without cover edges.
example :
    ¬ IsReversePPartition (fun x : ℚ ↦ if x ≤ 0 then (1 : ℤ) else 0) (fun _ : ℚ ↦ (1 : ℕ+)) := by
  intro h
  have hlt := h.lt_of_lt (zero_lt_one' ℚ) (by norm_num)
  exact lt_irrefl (1 : ℕ+) hlt

-- Non-vacuity instance of `PaperLib.Order.sum_descent_genFun_eq_of_covBy_iff` on `Fin 2 × Fin 2`.
example (R : Type*) [CommSemiring R]
    (t : Fin (Fintype.card (Fin 2 × Fin 2) - 1) → R) :
    (∑ σ ∈ linExtFinset (Fin 2 × Fin 2),
      ∏ j ∈ funDescentSet ((fun x : Fin 2 × Fin 2 ↦
        if x.1 = 0 then (if x.2 = 0 then (0 : ℤ) else 2)
        else (if x.2 = 0 then 3 else 1)) ∘ σ), t j) =
      ∑ σ ∈ linExtFinset (Fin 2 × Fin 2),
        ∏ j ∈ funDescentSet ((fun x : Fin 2 × Fin 2 ↦
          if x.1 = 0 then (if x.2 = 0 then (0 : ℤ) else 3)
          else (if x.2 = 0 then 2 else 1)) ∘ σ), t j := by
  refine sum_descent_genFun_eq_of_covBy_iff ?_ ?_ ?_ R t
  · intro a b h; fin_cases a <;> fin_cases b <;> simp_all
  · intro a b h; fin_cases a <;> fin_cases b <;> simp_all
  · intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp only [finTwoProd_covBy_iff] at hab <;> revert hab <;> decide

end Witnesses

end PaperLib.Order

end
