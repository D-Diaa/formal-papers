module

public import PaperLib.GroupTheory.SemidirectProduct.MonoidSetoidAction
public import PaperLib.Order.Partition.Join
public import PaperLib.Probability.Exchangeability.FiniteEPPF
public import Mathlib.Order.Grade
public import TauCeti.Order.Partition.Finpartition

/-!
# Integer Partition Refinement Order, Set-Partition Enumeration, and Unit-Part Padding

Bridges `Finpartition.toUnivSetoid` (`PaperLib.GroupTheory.MonoidSemidirect.SetoidAction`),
the partition join lattice (`PaperLib.Order.Partition.Join`), and `PaperLib.Finpartition.perm` /
`PaperLib.Finpartition.toNatPartition` (`PaperLib.Probability.Exchangeability.FiniteEPPF`), and
develops the integer partition refinement poset `Nat.Partition.Refinement`, cover characterization,
set-partition count identities, and unit-part padding order isomorphisms:

1. **Finpartition bridges**: injectivity, lattice preservation (`⊥`, `⊤`, `⊓`, `⊔`, `Finset.sup`),
   and permutation equivariance for `Finpartition.toUnivSetoid` and `PaperLib.Finpartition.perm`,
   together with `PaperLib.Finpartition.toNatPartition` bridges and
   `Nat.Partition.canonicalFinpartition`.
2. **Integer partition refinement order**: set-partition refinement criteria
   `Nat.Partition.isCoarser_of_finpartition_le` and
   `Nat.Partition.isCoarser_iff_exists_finpartition`, strict part-count monotonicity
   `Nat.Partition.card_parts_lt_of_strict_isCoarser`, part merging
   `Nat.Partition.isCoarser_merge`, cover characterization `Nat.Partition.covBy_refinement_iff`,
   and the bundled graded bounded finite poset `Nat.Partition.Refinement`.
3. **Set-partition count formula**: `Nat.Partition.setPartitionCount_eq_card_subtype`,
   `Nat.Partition.setPartitionCount_mul_prod_eq_factorial`, and
   `Nat.Partition.setPartitionCount_eq_factorial_div`.
4. **Padding by unit parts**: `Nat.Partition.padOnes`,
   `Nat.Partition.exists_eq_padOnes_of_isCoarser`, and
   `Nat.Partition.Refinement.padOnesIccOrderIso`.
5. **Concrete witnesses**: benchmark chains and set-partition counts on `Fin 4` and `k = 4`.

## Main declarations

- `Finpartition.toUnivSetoid_injective`, `Finpartition.toUnivSetoid_sup`,
  `Finpartition.toUnivSetoid_finset_sup`, `Finpartition.toUnivSetoid_perm`,
  `Finpartition.perm_le_iff`, `Finpartition.perm_sup`, `Finpartition.perm_finset_sup`,
  `Nat.Partition.canonicalFinpartition`, `Nat.Partition.toNatPartition_canonicalFinpartition`.
- `Nat.Partition.isCoarser_of_finpartition_le`, `Nat.Partition.isCoarser_iff_exists_finpartition`,
  `Nat.Partition.card_parts_lt_of_strict_isCoarser`, `Nat.Partition.isCoarser_merge`,
  `Nat.Partition.covBy_refinement_iff`, `Nat.Partition.Refinement`,
  `Nat.Partition.Refinement.covBy_iff`.
- `Nat.Partition.setPartitionCount_eq_card_subtype`,
  `Nat.Partition.setPartitionCount_mul_prod_eq_factorial`,
  `Nat.Partition.setPartitionCount_eq_factorial_div`.
- `Nat.Partition.padOnes`, `Nat.Partition.exists_eq_padOnes_of_isCoarser`,
  `Nat.Partition.Refinement.padOnesIccOrderIso`.
- `Nat.Partition.nontrivial_finpartition_fin_four`,
  `Nat.Partition.partition_refinement_witnesses_four`.
-/

public section

open Finset
open scoped Nat

/-! ### 1. Bridges for `Finpartition.toUnivSetoid`, `Finpartition.perm`, and `toNatPartition` -/

namespace Finpartition

section UnivSetoidAndPerm

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `Finpartition.toUnivSetoid` is injective. -/
theorem toUnivSetoid_injective :
    Function.Injective (toUnivSetoid : Finpartition (univ : Finset α) → Setoid α) :=
  Setoid.finpartitionOrderIso.symm.injective

/-- Two finite partitions of `univ : Finset α` have equal `toUnivSetoid` iff they are equal. -/
@[simp] theorem toUnivSetoid_inj {P Q : Finpartition (univ : Finset α)} :
    P.toUnivSetoid = Q.toUnivSetoid ↔ P = Q :=
  toUnivSetoid_injective.eq_iff

/-- `Finpartition.toUnivSetoid` sends `⊥` to `⊥`. -/
@[simp] theorem toUnivSetoid_bot : (⊥ : Finpartition (univ : Finset α)).toUnivSetoid = ⊥ := by
  rw [← Setoid.finpartitionOrderIso_symm_apply]
  exact map_bot _

/-- `Finpartition.toUnivSetoid` sends `⊤` to `⊤`. -/
@[simp] theorem toUnivSetoid_top : (⊤ : Finpartition (univ : Finset α)).toUnivSetoid = ⊤ := by
  rw [← Setoid.finpartitionOrderIso_symm_apply]
  exact map_top _

/-- `Finpartition.toUnivSetoid` preserves binary meets. -/
@[simp] theorem toUnivSetoid_inf (P Q : Finpartition (univ : Finset α)) :
    (P ⊓ Q).toUnivSetoid = P.toUnivSetoid ⊓ Q.toUnivSetoid := by
  rw [← Setoid.finpartitionOrderIso_symm_apply, ← Setoid.finpartitionOrderIso_symm_apply,
    ← Setoid.finpartitionOrderIso_symm_apply]
  exact map_inf _ P Q

/-- `Finpartition.toUnivSetoid` preserves binary joins. -/
@[simp, grind =] theorem toUnivSetoid_sup (P Q : Finpartition (univ : Finset α)) :
    (P ⊔ Q).toUnivSetoid = P.toUnivSetoid ⊔ Q.toUnivSetoid := by
  rw [← Setoid.finpartitionOrderIso_symm_apply, ← Setoid.finpartitionOrderIso_symm_apply,
    ← Setoid.finpartitionOrderIso_symm_apply]
  exact map_sup _ P Q

/-- `Finpartition.toUnivSetoid` preserves finite `Finset.sup` joins. -/
@[simp, grind =] theorem toUnivSetoid_finset_sup {ι : Type*} (S : Finset ι)
    (f : ι → Finpartition (univ : Finset α)) :
    (S.sup f).toUnivSetoid = S.sup fun i ↦ (f i).toUnivSetoid := by
  rw [← Setoid.finpartitionOrderIso_symm_apply, map_finset_sup]
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  exact Setoid.finpartitionOrderIso_symm_apply (f i)

/-- `PaperLib.Finpartition.perm` corresponds under `toUnivSetoid` to `Setoid.comap ⇑(σ⁻¹)`. -/
@[simp] theorem toUnivSetoid_perm (σ : Equiv.Perm α) (P : Finpartition (univ : Finset α)) :
    (PaperLib.Finpartition.perm σ P).toUnivSetoid = P.toUnivSetoid.comap ⇑(σ⁻¹) := by
  ext x y
  rw [toUnivSetoid_rel_iff_mem_part, Setoid.comap_rel, toUnivSetoid_rel_iff_mem_part,
    PaperLib.Finpartition.mem_part_perm_iff]
  rfl

private lemma toUnivSetoid_perm_eq_setoidOrderIso (σ : Equiv.Perm α)
    (P : Finpartition (univ : Finset α)) :
    (PaperLib.Finpartition.perm σ P).toUnivSetoid = σ.setoidOrderIso P.toUnivSetoid :=
  toUnivSetoid_perm σ P

/-- Permutation action `PaperLib.Finpartition.perm` preserves and reflects the refinement order. -/
@[simp] theorem perm_le_iff {P Q : Finpartition (univ : Finset α)} (σ : Equiv.Perm α) :
    PaperLib.Finpartition.perm σ P ≤ PaperLib.Finpartition.perm σ Q ↔ P ≤ Q := by
  rw [← toUnivSetoid_le_toUnivSetoid_iff, toUnivSetoid_perm_eq_setoidOrderIso,
    toUnivSetoid_perm_eq_setoidOrderIso, σ.setoidOrderIso.le_iff_le,
    toUnivSetoid_le_toUnivSetoid_iff]

/-- `PaperLib.Finpartition.perm` distributes over binary joins `⊔`. -/
theorem perm_sup (σ : Equiv.Perm α) (P Q : Finpartition (univ : Finset α)) :
    PaperLib.Finpartition.perm σ (P ⊔ Q) =
      PaperLib.Finpartition.perm σ P ⊔ PaperLib.Finpartition.perm σ Q := by
  apply toUnivSetoid_injective
  rw [toUnivSetoid_perm_eq_setoidOrderIso, toUnivSetoid_sup, σ.setoidOrderIso.map_sup,
    ← toUnivSetoid_perm_eq_setoidOrderIso, ← toUnivSetoid_perm_eq_setoidOrderIso, toUnivSetoid_sup]

/-- `PaperLib.Finpartition.perm` distributes over `Finset.sup`. -/
theorem perm_finset_sup {ι : Type*} (σ : Equiv.Perm α) (S : Finset ι)
    (f : ι → Finpartition (univ : Finset α)) :
    PaperLib.Finpartition.perm σ (S.sup f) = S.sup fun i ↦ PaperLib.Finpartition.perm σ (f i) := by
  apply toUnivSetoid_injective
  rw [toUnivSetoid_perm_eq_setoidOrderIso, toUnivSetoid_finset_sup,
    map_finset_sup σ.setoidOrderIso S fun i ↦ (f i).toUnivSetoid, toUnivSetoid_finset_sup]
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  exact (toUnivSetoid_perm_eq_setoidOrderIso σ (f i)).symm

/-- `PaperLib.Finpartition.perm` fixes the discrete partition `⊥`. -/
@[simp] theorem perm_bot (σ : Equiv.Perm α) :
    PaperLib.Finpartition.perm σ (⊥ : Finpartition (univ : Finset α)) = ⊥ := by
  apply toUnivSetoid_injective
  rw [toUnivSetoid_perm_eq_setoidOrderIso, toUnivSetoid_bot, σ.setoidOrderIso.map_bot]

/-- `PaperLib.Finpartition.perm` fixes the indiscrete partition `⊤`. -/
@[simp] theorem perm_top (σ : Equiv.Perm α) :
    PaperLib.Finpartition.perm σ (⊤ : Finpartition (univ : Finset α)) = ⊤ := by
  apply toUnivSetoid_injective
  rw [toUnivSetoid_perm_eq_setoidOrderIso, toUnivSetoid_top, σ.setoidOrderIso.map_top]

end UnivSetoidAndPerm

section ToNatPartitionBridge

/-- The cluster-size partition of `⊥ : Finpartition (univ : Finset (Fin k))` is `1^k`. -/
@[simp] theorem toNatPartition_bot (k : ℕ) :
    PaperLib.Finpartition.toNatPartition (⊥ : Finpartition (univ : Finset (Fin k))) =
      TauCeti.Nat.Partition.ones k := by
  apply Nat.Partition.ext
  rw [PaperLib.Finpartition.parts_toNatPartition, parts_bot, Finset.map_val, Multiset.map_map,
    TauCeti.Nat.Partition.ones_parts]
  have h1 : (Finset.card ∘
      (⟨fun x : Fin k ↦ ({x} : Finset (Fin k)), Finset.singleton_injective⟩ :
        Fin k ↪ Finset (Fin k))) = fun _ ↦ 1 :=
    funext fun _ ↦ Finset.card_singleton _
  rw [h1, Multiset.map_const', Finset.card_val, Finset.card_univ, Fintype.card_fin]

/-- The cluster-size partition of `⊤ : Finpartition (univ : Finset (Fin k))` is `indiscrete k`. -/
@[simp] theorem toNatPartition_top (k : ℕ) :
    PaperLib.Finpartition.toNatPartition (⊤ : Finpartition (univ : Finset (Fin k))) =
      Nat.Partition.indiscrete k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Subsingleton.elim _ _
  · have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    apply Nat.Partition.ext
    rw [PaperLib.Finpartition.parts_toNatPartition,
      parts_top (univ_nonempty (α := Fin k)).ne_empty, Nat.Partition.indiscrete_parts hk.ne']
    simp

/-- Identifying `PaperLib.Finpartition.toNatPartition (Setoid.finpartitionOrderIso r)` with
`r.finBlockPartition`. -/
theorem toNatPartition_finpartitionOrderIso {k : ℕ} (r : Setoid (Fin k)) :
    PaperLib.Finpartition.toNatPartition (Setoid.finpartitionOrderIso r) =
      r.finBlockPartition := by
  apply Nat.Partition.ext
  rw [PaperLib.Finpartition.parts_toNatPartition, Setoid.parts_finBlockPartition]

/-- Identifying `P.toUnivSetoid.finBlockPartition` with `PaperLib.Finpartition.toNatPartition P`. -/
theorem finBlockPartition_toUnivSetoid {k : ℕ} (P : Finpartition (univ : Finset (Fin k))) :
    P.toUnivSetoid.finBlockPartition = PaperLib.Finpartition.toNatPartition P := by
  rw [← toNatPartition_finpartitionOrderIso, Setoid.finpartitionOrderIso_toUnivSetoid]

/-- A set partition of `Fin k` with block-size shape `1^k` must be `⊥`. -/
theorem eq_bot_of_toNatPartition_eq_ones {k : ℕ} {P : Finpartition (univ : Finset (Fin k))}
    (h : PaperLib.Finpartition.toNatPartition P = TauCeti.Nat.Partition.ones k) : P = ⊥ := by
  rw [← Setoid.finpartitionOrderIso_toUnivSetoid P,
    Setoid.finBlockPartition_eq_ones_iff.mp (P.finBlockPartition_toUnivSetoid.trans h),
    Setoid.finpartitionOrderIso_bot]

end ToNatPartitionBridge

end Finpartition

namespace Nat.Partition

/-- Canonical finite set partition of `univ : Finset (Fin k)` realizing `μ : Nat.Partition k`. -/
@[expose] noncomputable def canonicalFinpartition {k : ℕ} (μ : Nat.Partition k) :
    Finpartition (univ : Finset (Fin k)) :=
  Setoid.finpartitionOrderIso μ.canonicalSetoid

/-- The block-size shape of `μ.canonicalFinpartition` equals `μ`. -/
@[simp, grind =] theorem toNatPartition_canonicalFinpartition {k : ℕ} (μ : Nat.Partition k) :
    PaperLib.Finpartition.toNatPartition μ.canonicalFinpartition = μ := by
  rw [canonicalFinpartition, Finpartition.toNatPartition_finpartitionOrderIso,
    finBlockPartition_canonicalSetoid]

private lemma count_map_eq_card_filter {γ δ : Type*} [DecidableEq δ]
    (s : Multiset γ) (f : γ → δ) (d : δ) :
    (s.map f).count d = (s.filter fun x ↦ f x = d).card := by
  rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
  congr 2; ext x; exact eq_comm

/-! ### 2. Integer partition refinement order (`Refinement`) -/

section IsCoarser

private lemma join_map_singleton (s : Multiset ℕ) :
    (s.map (fun a ↦ ({a} : Multiset ℕ))).join = s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a t ih => simp [ih]

/-- Coarsening a finite set partition (`P ≤ Q`) induces
`(PaperLib.Finpartition.toNatPartition Q).IsCoarser (PaperLib.Finpartition.toNatPartition P)`. -/
theorem isCoarser_of_finpartition_le {k : ℕ} {P Q : Finpartition (univ : Finset (Fin k))}
    (hPQ : P ≤ Q) :
    (PaperLib.Finpartition.toNatPartition Q).IsCoarser
      (PaperLib.Finpartition.toNatPartition P) := by
  have hle : P.toUnivSetoid ≤ Q.toUnivSetoid :=
    Finpartition.toUnivSetoid_le_toUnivSetoid_iff.mpr hPQ
  have hc := Setoid.isCoarser_finBlockPartition_of_le hle
  rwa [Finpartition.finBlockPartition_toUnivSetoid,
    Finpartition.finBlockPartition_toUnivSetoid] at hc

/-- `μ.IsCoarser lam` iff there exist `P ≤ Q` in `Finpartition univ` with shapes `lam`, `μ`. -/
theorem isCoarser_iff_exists_finpartition {k : ℕ} {μ lam : Nat.Partition k} :
    μ.IsCoarser lam ↔
      ∃ P Q : Finpartition (univ : Finset (Fin k)),
        P ≤ Q ∧ PaperLib.Finpartition.toNatPartition P = lam ∧
          PaperLib.Finpartition.toNatPartition Q = μ := by
  rw [isCoarser_iff_exists_setoid_le]
  constructor
  · rintro ⟨d, e, hle, hd, he⟩
    refine ⟨Setoid.finpartitionOrderIso d, Setoid.finpartitionOrderIso e,
      Setoid.finpartitionOrderIso.monotone hle, ?_, ?_⟩
    · rw [Finpartition.toNatPartition_finpartitionOrderIso, hd]
    · rw [Finpartition.toNatPartition_finpartitionOrderIso, he]
  · rintro ⟨P, Q, hPQ, hP, hQ⟩
    exact ⟨P.toUnivSetoid, Q.toUnivSetoid,
      Finpartition.toUnivSetoid_le_toUnivSetoid_iff.mpr hPQ,
      by rw [Finpartition.finBlockPartition_toUnivSetoid, hP],
      by rw [Finpartition.finBlockPartition_toUnivSetoid, hQ]⟩

/-- Strictly coarser partitions have strictly fewer parts. -/
theorem card_parts_lt_of_strict_isCoarser {k : ℕ} {μ lam : Nat.Partition k}
    (h : μ.IsCoarser lam) (hne : μ ≠ lam) : μ.parts.card < lam.parts.card :=
  lt_of_le_of_ne h.card_parts_le fun hc ↦ hne ((isCoarser_iff_eq_of_card_parts_eq hc).mp h)

/-- Merging two parts `a, b` of `lam` into `a + b` produces a coarser partition `μ`. -/
theorem isCoarser_merge {k : ℕ} {μ lam : Nat.Partition k} {a b : ℕ} {rest : Multiset ℕ}
    (hlam : lam.parts = a ::ₘ b ::ₘ rest) (hμ : μ.parts = (a + b) ::ₘ rest) :
    μ.IsCoarser lam := by
  refine ⟨{a, b} ::ₘ rest.map (fun x ↦ ({x} : Multiset ℕ)), ?_, ?_, ?_⟩
  · intro c hc; rw [Multiset.mem_cons] at hc
    rcases hc with rfl | hc
    · simp
    · obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hc; exact Multiset.singleton_ne_zero x
  · rw [Multiset.join_cons, join_map_singleton, hlam]; simp [Multiset.insert_eq_cons]
  · simp [hμ, Multiset.map_map]

private lemma join_eq_map_sum_of_card_one (B : Multiset (Multiset ℕ))
    (h1 : ∀ b ∈ B, b.card = 1) : B.join = B.map Multiset.sum := by
  induction B using Multiset.induction_on with
  | empty => simp
  | @cons b s ih =>
    obtain ⟨x, rfl⟩ := Multiset.card_eq_one.mp (h1 b (Multiset.mem_cons_self _ _))
    simp [ih fun c hc ↦ h1 c (Multiset.mem_cons_of_mem hc)]

/-- Cover characterization in the refinement order: `μ` is covered by `lam` iff `μ` is obtained
from `lam` by merging two parts `a` and `b` into `a + b`. -/
theorem covBy_refinement_iff {k : ℕ} {μ lam : Nat.Partition k} :
    (μ.IsCoarser lam ∧ μ ≠ lam ∧
        ∀ ν : Nat.Partition k, μ.IsCoarser ν → ν.IsCoarser lam → ν = μ ∨ ν = lam) ↔
      ∃ a b rest, lam.parts = a ::ₘ b ::ₘ rest ∧ μ.parts = (a + b) ::ₘ rest := by
  constructor
  · rintro ⟨hμlam, hne, hcov⟩; obtain ⟨B, hBne, hBjoin, hBsum⟩ := hμlam
    have hex : ∃ b₀ ∈ B, 2 ≤ b₀.card := by
      by_contra hle; push Not at hle
      have hcard1 : ∀ b ∈ B, b.card = 1 := fun b hb ↦
        le_antisymm (Nat.lt_succ_iff.mp (hle b hb)) (Multiset.card_pos.mpr (hBne b hb))
      exact hne (Nat.Partition.ext
        (hBsum.symm.trans ((join_eq_map_sum_of_card_one B hcard1).symm.trans hBjoin)))
    obtain ⟨b₀, hb₀B, hb₀2⟩ := hex
    let a := (Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < b₀.card)).choose
    have ha_mem : a ∈ b₀ :=
      (Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < b₀.card)).choose_spec
    obtain ⟨r₁, hr₁⟩ := Multiset.exists_cons_of_mem ha_mem
    have hr₁_pos : 0 < r₁.card := by
      have := congrArg Multiset.card hr₁; simp only [Multiset.card_cons] at this; omega
    let b := (Multiset.card_pos_iff_exists_mem.mp hr₁_pos).choose
    have hb_mem : b ∈ r₁ := (Multiset.card_pos_iff_exists_mem.mp hr₁_pos).choose_spec
    obtain ⟨rest₀, hr₂⟩ := Multiset.exists_cons_of_mem hb_mem
    have hb₀_eq : b₀ = a ::ₘ b ::ₘ rest₀ := hr₁.trans (congrArg (a ::ₘ ·) hr₂)
    let rest' : Multiset ℕ := rest₀ + (B.erase b₀).join
    have hlam_eq : lam.parts = a ::ₘ b ::ₘ rest' := by
      rw [← hBjoin, ← Multiset.cons_erase hb₀B, Multiset.join_cons]; nth_rw 1 [hb₀_eq]
      simp [rest', Multiset.cons_add]
    have ha_pos : 0 < a := lam.parts_pos (hlam_eq ▸ Multiset.mem_cons_self _ _)
    let z : Nat.Partition k :=
      { parts := (a + b) ::ₘ rest'
        parts_pos := fun {d} hd ↦ by
          rw [Multiset.mem_cons] at hd; rcases hd with rfl | hd
          · omega
          · exact lam.parts_pos (hlam_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hd))
        parts_sum := by
          have := congrArg Multiset.sum hlam_eq; rw [lam.parts_sum] at this
          simpa [Multiset.sum_cons, add_assoc] using this.symm }
    have hμ_z : μ.IsCoarser z := by
      refine ⟨((a + b) ::ₘ rest₀) ::ₘ B.erase b₀, ?_, by simp [z, rest', Multiset.cons_add], ?_⟩
      · intro c hc; rw [Multiset.mem_cons] at hc
        rcases hc with rfl | hc
        · simp
        · exact hBne c (Multiset.mem_of_mem_erase hc)
      · have hBcons := congrArg (Multiset.map Multiset.sum) (Multiset.cons_erase hb₀B)
        rw [Multiset.map_cons, hBsum] at hBcons; nth_rw 1 [hb₀_eq] at hBcons
        simpa [Multiset.sum_cons, add_assoc] using hBcons
    rcases hcov z hμ_z (isCoarser_merge hlam_eq rfl) with hzx | hzl
    · exact ⟨a, b, rest', hlam_eq, by rw [← hzx]⟩
    · exfalso
      have hcard := congrArg Multiset.card ((congrArg parts hzl).trans hlam_eq)
      simp [z] at hcard
  · rintro ⟨a, b, rest, hlam, hμ⟩
    refine ⟨isCoarser_merge hlam hμ, fun heq ↦ ?_, fun ν hμν hνlam ↦ ?_⟩
    · have hcard := congrArg Multiset.card ((congrArg parts heq).trans hlam)
      rw [hμ] at hcard; simp at hcard
    · by_contra hnot; push Not at hnot
      have h1 := card_parts_lt_of_strict_isCoarser hμν hnot.1.symm
      have h2 := card_parts_lt_of_strict_isCoarser hνlam hnot.2
      have hc₁ : lam.parts.card = rest.card + 2 := by rw [hlam]; simp
      have hc₂ : μ.parts.card = rest.card + 1 := by rw [hμ]; simp
      omega

/-- Bundled integer partition refinement poset on `Nat.Partition k`: `x ≤ y` iff `x.toPartition`
is coarser than `y.toPartition`, with `⊥ = indiscrete k` and `⊤ = ones k`. -/
@[ext]
structure Refinement (k : ℕ) where
  /-- Underlying integer partition of `k`. -/
  toPartition : Nat.Partition k
  deriving DecidableEq

namespace Refinement

/-- Partial order on `Nat.Partition.Refinement k`:
`x ≤ y ↔ x.toPartition.IsCoarser y.toPartition`. -/
instance instPartialOrder (k : ℕ) : PartialOrder (Refinement k) where
  le x y := x.toPartition.IsCoarser y.toPartition
  le_refl x := IsCoarser.refl x.toPartition
  le_trans _ _ _ h₁ h₂ := IsCoarser.trans h₁ h₂
  le_antisymm _ _ h₁ h₂ := Refinement.ext (IsCoarser.antisymm h₁ h₂)

/-- Definitional characterization of `≤` on `Nat.Partition.Refinement k`. -/
theorem le_def {k : ℕ} {x y : Refinement k} :
    x ≤ y ↔ x.toPartition.IsCoarser y.toPartition := Iff.rfl

/-- Characterization of `<` on `Nat.Partition.Refinement k`. -/
theorem lt_def {k : ℕ} {x y : Refinement k} :
    x < y ↔ x.toPartition.IsCoarser y.toPartition ∧ x ≠ y := lt_iff_le_and_ne

/-- Bounded order on `Nat.Partition.Refinement k` with `⊥ = indiscrete k` and `⊤ = ones k`. -/
instance instBoundedOrder (k : ℕ) : BoundedOrder (Refinement k) where
  top := ⟨TauCeti.Nat.Partition.ones k⟩
  le_top x := isCoarser_ones x.toPartition
  bot := ⟨indiscrete k⟩
  bot_le x := indiscrete_isCoarser x.toPartition

/-- Underlying integer partition of `⊥ : Refinement k`. -/
@[simp] theorem bot_toPartition (k : ℕ) : (⊥ : Refinement k).toPartition = indiscrete k := rfl

/-- Underlying integer partition of `⊤ : Refinement k`. -/
@[simp] theorem top_toPartition (k : ℕ) :
    (⊤ : Refinement k).toPartition = TauCeti.Nat.Partition.ones k := rfl

/-- Canonical equivalence `Refinement k ≃ Nat.Partition k`. -/
def equivPartition (k : ℕ) : Refinement k ≃ Nat.Partition k where
  toFun := Refinement.toPartition; invFun := Refinement.mk; left_inv _ := rfl; right_inv _ := rfl

/-- `Fintype` instance on `Nat.Partition.Refinement k`. -/
instance instFintype (k : ℕ) : Fintype (Refinement k) :=
  Fintype.ofEquiv (Nat.Partition k) (equivPartition k).symm

/-- Classical decidability of `≤` on `Nat.Partition.Refinement k`. -/
noncomputable instance instDecidableLE (k : ℕ) : DecidableLE (Refinement k) := Classical.decRel _

/-- Classical decidability of `<` on `Nat.Partition.Refinement k`. -/
noncomputable instance instDecidableLT (k : ℕ) : DecidableLT (Refinement k) :=
  decidableLTOfDecidableLE

/-- Finite locally-finite-order structure on `Nat.Partition.Refinement k`. -/
noncomputable instance instLocallyFiniteOrder (k : ℕ) : LocallyFiniteOrder (Refinement k) :=
  Fintype.toLocallyFiniteOrder

/-- Covering characterization on `Nat.Partition.Refinement k`:
`x ⋖ y` iff `x` merges two parts of `y`. -/
theorem covBy_iff {k : ℕ} {x y : Refinement k} :
    x ⋖ y ↔ ∃ a b rest, y.toPartition.parts = a ::ₘ b ::ₘ rest ∧
      x.toPartition.parts = (a + b) ::ₘ rest := by
  refine Iff.trans ?_ covBy_refinement_iff
  constructor
  · intro hcov
    refine ⟨hcov.le, fun heq ↦ hcov.lt.ne (Refinement.ext heq), fun ν h₁ h₂ ↦ ?_⟩
    by_contra hnot; push Not at hnot
    exact hcov.2 (lt_of_le_of_ne h₁ fun h ↦ hnot.1 (congrArg Refinement.toPartition h.symm))
      (lt_of_le_of_ne h₂ fun h ↦ hnot.2 (congrArg Refinement.toPartition h))
  · rintro ⟨hxy, hne, hmid⟩
    refine ⟨lt_of_le_of_ne hxy fun h ↦ hne (congrArg Refinement.toPartition h), fun z hxz hzy ↦ ?_⟩
    rcases hmid z.toPartition hxz.le hzy.le with h | h
    · exact hxz.ne (Refinement.ext h.symm)
    · exact hzy.ne (Refinement.ext h)

/-- Part-count form of covering on `Refinement k`. -/
theorem covBy_iff_card_parts {k : ℕ} {x y : Refinement k} :
    x ⋖ y ↔ x ≤ y ∧ y.toPartition.parts.card = x.toPartition.parts.card + 1 := by
  constructor
  · intro hcov
    obtain ⟨a, b, rest, hy, hx⟩ := covBy_iff.mp hcov
    exact ⟨hcov.le, by rw [hy, hx]; simp⟩
  · rintro ⟨hxy, hcard⟩
    refine ⟨lt_of_le_of_ne hxy fun h ↦ by subst h; omega, fun z hxz hzy ↦ ?_⟩
    have h1 := card_parts_lt_of_strict_isCoarser hxz.le (fun h ↦ hxz.ne (Refinement.ext h))
    have h2 := card_parts_lt_of_strict_isCoarser hzy.le (fun h ↦ hzy.ne (Refinement.ext h))
    omega

private lemma one_le_card_parts_of_pos {k : ℕ} (hk : 0 < k) (μ : Nat.Partition k) :
    1 ≤ μ.parts.card := by
  rw [Nat.succ_le_iff, Multiset.card_pos]
  intro h0; have hs := μ.parts_sum; rw [h0, Multiset.sum_zero] at hs; omega

/-- `ℕ`-graded order on `Nat.Partition.Refinement k` with grade `x.toPartition.parts.card - 1`. -/
instance instGradeMinOrderNat (k : ℕ) : GradeMinOrder ℕ (Refinement k) where
  grade x := x.toPartition.parts.card - 1
  grade_strictMono x y hxy := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact absurd (Refinement.ext (Subsingleton.elim x.toPartition y.toPartition)) hxy.ne
    · exact Nat.sub_lt_sub_right (one_le_card_parts_of_pos hk x.toPartition)
        (card_parts_lt_of_strict_isCoarser hxy.le (fun h ↦ hxy.ne (Refinement.ext h)))
  covBy_grade x y hcov := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact absurd (Refinement.ext (Subsingleton.elim x.toPartition y.toPartition)) hcov.lt.ne
    · have hx := one_le_card_parts_of_pos hk x.toPartition
      obtain ⟨_, hcard⟩ := covBy_iff_card_parts.mp hcov
      rw [Nat.covBy_iff_add_one_eq]; omega
  isMin_grade x hx := by
    rw [hx.eq_bot, bot_toPartition]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [partition_zero_parts, Multiset.card_zero, Nat.zero_sub]; exact isMin_bot
    · simp only [indiscrete_parts hk.ne', Multiset.card_singleton, Nat.sub_self]; exact isMin_bot

/-- Grade function on `Nat.Partition.Refinement k`. -/
@[simp] theorem grade_eq (k : ℕ) (x : Refinement k) :
    grade ℕ x = x.toPartition.parts.card - 1 := rfl

/-- Dual `ℕ`-grading on `(Refinement k)ᵒᵈ` given by
`k - (OrderDual.ofDual x).toPartition.parts.card`. -/
@[instance_reducible]
def dualGradeOrder (k : ℕ) : GradeOrder ℕ (Refinement k)ᵒᵈ where
  grade x := k - (OrderDual.ofDual x).toPartition.parts.card
  grade_strictMono x y hxy := by
    have hlt : OrderDual.ofDual y < OrderDual.ofDual x := hxy
    have hcard := card_parts_lt_of_strict_isCoarser hlt.le (fun h ↦ hlt.ne (Refinement.ext h))
    exact Nat.sub_lt_sub_left (hcard.trans_le (OrderDual.ofDual x).toPartition.card_parts_le) hcard
  covBy_grade x y hcov := by
    obtain ⟨_, hcard⟩ := covBy_iff_card_parts.mp
      (⟨hcov.lt, fun _ hc₁ hc₂ ↦ hcov.2 hc₂ hc₁⟩ : OrderDual.ofDual y ⋖ OrderDual.ofDual x)
    have hle := (OrderDual.ofDual x).toPartition.card_parts_le
    rw [Nat.covBy_iff_add_one_eq]; rw [hcard] at hle ⊢; omega

end Refinement

end IsCoarser

/-! ### 3. Set-partition count formula (`setPartitionCount`) -/

section SetPartitionCount

/-- `PaperLib.Nat.Partition.setPartitionCount` equals the cardinality of the fiber subtype
`{P : Finpartition (univ : Finset (Fin k)) // PaperLib.Finpartition.toNatPartition P = μ}`. -/
theorem setPartitionCount_eq_card_subtype {k : ℕ} (μ : Nat.Partition k) :
    PaperLib.Nat.Partition.setPartitionCount μ =
      Fintype.card
        {P : Finpartition (univ : Finset (Fin k)) //
          PaperLib.Finpartition.toNatPartition P = μ} := by
  rw [Fintype.card_subtype, PaperLib.Finpartition.card_filter_toNatPartition_eq]

/-- Product-of-factorials identity for the number of set partitions of shape `μ`. -/
theorem setPartitionCount_mul_prod_eq_factorial {k : ℕ} (μ : Nat.Partition k) :
    PaperLib.Nat.Partition.setPartitionCount μ *
        (∏ i ∈ Finset.Icc 1 k, (μ.parts.count i)! * (i !)^(μ.parts.count i)) = k ! := by
  have hmul := PaperLib.Nat.Partition.setPartitionCount_mul_partMultiplicity μ
  rw [PaperLib.Nat.Partition.partMultiplicity_eq_prod_Icc μ] at hmul
  simpa only [mul_comm (_ !)] using hmul

/-- Exact division formula for `PaperLib.Nat.Partition.setPartitionCount`. -/
theorem setPartitionCount_eq_factorial_div {k : ℕ} (μ : Nat.Partition k) :
    PaperLib.Nat.Partition.setPartitionCount μ =
      k ! / ∏ i ∈ Finset.Icc 1 k, (μ.parts.count i)! * (i !)^(μ.parts.count i) := by
  rw [PaperLib.Nat.Partition.setPartitionCount_def,
    PaperLib.Nat.Partition.partMultiplicity_eq_prod_Icc μ]
  congr 1; exact Finset.prod_congr rfl fun i _ ↦ mul_comm _ _

end SetPartitionCount

/-! ### 4. Padding by unit parts (`padOnes` and `padOnesIccOrderIso`) -/

section PadOnes

private lemma join_replicate_singleton (r : ℕ) :
    (Multiset.replicate r ({1} : Multiset ℕ)).join = Multiset.replicate r 1 := by
  induction r with | zero => simp | succ n ih => simp [Multiset.replicate_succ, ih]

private lemma count_singleton_one_of_isCoarser {k : ℕ} {μ lam : Nat.Partition k}
    {B : Multiset (Multiset ℕ)} (hBne : ∀ b ∈ B, b ≠ 0) (hBjoin : B.join = lam.parts)
    (hBsum : B.map Multiset.sum = μ.parts) : B.count {1} = μ.parts.count 1 := by
  have hinj : ∀ b ∈ B, b.sum = 1 → b = {1} := fun b hb hsum ↦ by
    obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (Multiset.card_pos.mpr (hBne b hb))
    have hx_pos := lam.parts_pos (hBjoin ▸ Multiset.mem_join.mpr ⟨b, hb, hx⟩)
    have hx_le := Multiset.le_sum_of_mem hx
    have hx1 : x = 1 := by omega
    subst hx1; obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hx
    have ht0 : t = 0 := by
      have hs := congrArg Multiset.sum ht; rw [hsum, Multiset.sum_cons] at hs
      exact Multiset.eq_zero_of_forall_notMem fun y hy ↦ by
        have := lam.parts_pos (hBjoin ▸ Multiset.mem_join.mpr
          ⟨b, hb, ht ▸ Multiset.mem_cons_of_mem hy⟩)
        have := Multiset.le_sum_of_mem hy; omega
    rw [ht, ht0]; rfl
  rw [← hBsum, count_map_eq_card_filter,
    Multiset.filter_congr fun b hb ↦ ⟨fun h ↦ (hinj b hb h).symm, fun h1 ↦ by simp [← h1]⟩,
    ← Multiset.count_eq_card_filter_eq]

/-- Pad an integer partition `μ : Nat.Partition k` with `r` parts equal to `1`. -/
@[expose] def padOnes {k : ℕ} (r : ℕ) (μ : Nat.Partition k) : Nat.Partition (k + r) where
  parts := μ.parts + Multiset.replicate r 1
  parts_pos hi := (Multiset.mem_add.mp hi).elim μ.parts_pos fun h ↦ by
    rw [Multiset.eq_of_mem_replicate h]; exact Nat.one_pos
  parts_sum := by rw [Multiset.sum_add, μ.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_one]

/-- The parts of `μ.padOnes r` are `μ.parts + Multiset.replicate r 1`. -/
@[simp, grind =] theorem padOnes_parts {k : ℕ} (r : ℕ) (μ : Nat.Partition k) :
    (μ.padOnes r).parts = μ.parts + Multiset.replicate r 1 := rfl

/-- Padding by `0` ones is the identity. -/
@[simp] theorem padOnes_zero {k : ℕ} (μ : Nat.Partition k) : μ.padOnes 0 = μ := by ext; simp

/-- Padding by `r` ones preserves `Nat.Partition.IsCoarser`. -/
theorem isCoarser_padOnes {k : ℕ} (r : ℕ) {μ lam : Nat.Partition k} (h : μ.IsCoarser lam) :
    (μ.padOnes r).IsCoarser (lam.padOnes r) := by
  obtain ⟨B, hBne, hBjoin, hBsum⟩ := h
  refine ⟨B + Multiset.replicate r ({1} : Multiset ℕ), fun b hb ↦
    (Multiset.mem_add.mp hb).elim (hBne b) fun h ↦ by
      rw [Multiset.eq_of_mem_replicate h]; exact Multiset.singleton_ne_zero 1,
    by rw [Multiset.join_add, hBjoin, padOnes_parts, join_replicate_singleton],
    by simp [Multiset.map_add, hBsum]⟩

private lemma count_one_le_of_isCoarser {k : ℕ} {μ lam : Nat.Partition k}
    (h : μ.IsCoarser lam) : μ.parts.count 1 ≤ lam.parts.count 1 := by
  obtain ⟨B, hBne, hBjoin, hBsum⟩ := h
  have hc := count_singleton_one_of_isCoarser hBne hBjoin hBsum
  have hrep_le : Multiset.replicate (B.count {1}) ({1} : Multiset ℕ) ≤ B :=
    Multiset.le_iff_count.mpr fun b ↦ by
      by_cases hb : {1} = b
      · subst hb; simp
      · simp [Multiset.count_replicate, hb]
  obtain ⟨U, hU⟩ := Multiset.le_iff_exists_add.mp hrep_le
  have hjoin_le : (Multiset.replicate (B.count {1}) ({1} : Multiset ℕ)).join ≤ B.join := by
    conv_rhs => rw [hU]
    rw [Multiset.join_add]; exact Multiset.le_add_right _ _
  rw [join_replicate_singleton, hBjoin] at hjoin_le
  simpa [hc] using Multiset.count_le_of_le 1 hjoin_le

/-- Padding by `r` ones reflects and preserves `Nat.Partition.IsCoarser`. -/
theorem isCoarser_padOnes_iff {k : ℕ} (r : ℕ) {μ lam : Nat.Partition k} :
    (μ.padOnes r).IsCoarser (lam.padOnes r) ↔ μ.IsCoarser lam := by
  refine ⟨fun h ↦ ?_, isCoarser_padOnes r⟩
  obtain ⟨B, hBne, hBjoin, hBsum⟩ := h
  have h1 : r ≤ B.count {1} := by
    rw [count_singleton_one_of_isCoarser hBne hBjoin hBsum, padOnes_parts, Multiset.count_add,
      Multiset.count_replicate_self]
    exact Nat.le_add_left _ _
  have hsub : Multiset.replicate r ({1} : Multiset ℕ) ≤ B :=
    Multiset.le_iff_count.mpr fun b ↦ by
      by_cases hb : {1} = b
      · subst hb; simpa using h1
      · simp [Multiset.count_replicate, hb]
  have hB_eq : B = (B - Multiset.replicate r {1}) + Multiset.replicate r {1} :=
    (Multiset.sub_add_cancel hsub).symm
  refine ⟨B - Multiset.replicate r {1},
    fun b hb ↦ hBne b (Multiset.mem_of_le (Multiset.sub_le_self B _) hb), ?_, ?_⟩
  · have hj := congrArg Multiset.join hB_eq
    rw [hBjoin, Multiset.join_add, padOnes_parts, join_replicate_singleton] at hj
    exact add_right_cancel hj.symm
  · have hs := congrArg (Multiset.map Multiset.sum) hB_eq
    rw [hBsum, Multiset.map_add, padOnes_parts] at hs
    simp only [Multiset.map_replicate, Multiset.sum_singleton] at hs
    exact add_right_cancel hs.symm

/-- Every partition `ν'` between `bot.padOnes r` and `top.padOnes r` (when `1 ∉ bot.parts`)
is of the form `ν.padOnes r` with `bot.IsCoarser ν` and `ν.IsCoarser top`. -/
theorem exists_eq_padOnes_of_isCoarser {k r : ℕ} {bot top : Nat.Partition k}
    {ν' : Nat.Partition (k + r)} (hbot1 : 1 ∉ bot.parts)
    (hbot : (bot.padOnes r).IsCoarser ν') (htop : ν'.IsCoarser (top.padOnes r)) :
    ∃ ν : Nat.Partition k, ν' = ν.padOnes r ∧ bot.IsCoarser ν ∧ ν.IsCoarser top := by
  have hcount : r ≤ ν'.parts.count 1 := by
    have hc := count_one_le_of_isCoarser hbot
    rwa [padOnes_parts, Multiset.count_add, Multiset.count_eq_zero.mpr hbot1,
      Multiset.count_replicate_self, zero_add] at hc
  have hrep_le : Multiset.replicate r 1 ≤ ν'.parts :=
    Multiset.le_iff_count.mpr fun a ↦ by
      by_cases ha : 1 = a
      · subst ha; simpa using hcount
      · simp [Multiset.count_replicate, ha]
  let ν : Nat.Partition k :=
    { parts := ν'.parts - Multiset.replicate r 1
      parts_pos := fun ha ↦ ν'.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha)
      parts_sum := by
        have hs := congrArg Multiset.sum (Multiset.sub_add_cancel hrep_le)
        rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, ν'.parts_sum] at hs
        omega }
  have hν' : ν' = ν.padOnes r :=
    Nat.Partition.ext (by rw [padOnes_parts]; exact (Multiset.sub_add_cancel hrep_le).symm)
  exact ⟨ν, hν', (isCoarser_padOnes_iff r).mp (hν' ▸ hbot),
    (isCoarser_padOnes_iff r).mp (hν' ▸ htop)⟩

namespace Refinement

/-- Order isomorphism between `[bot, top]` in `Refinement k` and
`[bot.padOnes r, top.padOnes r]` in `Refinement (k + r)` when `1 ∉ bot.toPartition.parts`. -/
noncomputable def padOnesIccOrderIso {k : ℕ} (r : ℕ) {bot top : Refinement k}
    (hbot : 1 ∉ bot.toPartition.parts) :
    Set.Icc bot top ≃o
      Set.Icc (Refinement.mk (bot.toPartition.padOnes r))
        (Refinement.mk (top.toPartition.padOnes r)) where
  toFun x := ⟨⟨x.1.toPartition.padOnes r⟩, isCoarser_padOnes r x.2.1, isCoarser_padOnes r x.2.2⟩
  invFun y :=
    let h := exists_eq_padOnes_of_isCoarser hbot y.2.1 y.2.2
    ⟨⟨h.choose⟩, h.choose_spec.2.1, h.choose_spec.2.2⟩
  left_inv x := Subtype.ext (Refinement.ext (by
    let h := exists_eq_padOnes_of_isCoarser hbot (isCoarser_padOnes r x.2.1)
      (isCoarser_padOnes r x.2.2)
    have hparts := congrArg Nat.Partition.parts h.choose_spec.1
    rw [padOnes_parts, padOnes_parts] at hparts
    exact Nat.Partition.ext (add_right_cancel hparts).symm))
  right_inv y := Subtype.ext (Refinement.ext
    (exists_eq_padOnes_of_isCoarser hbot y.2.1 y.2.2).choose_spec.1.symm)
  map_rel_iff' := isCoarser_padOnes_iff r

end Refinement

end PadOnes

/-! ### 5. Concrete witnesses on `Fin 4` and `k = 4` -/

section Witnesses

/-- Non-vacuity witness showing `Finpartition (univ : Finset (Fin 4))` is nontrivial. -/
theorem nontrivial_finpartition_fin_four : Nontrivial (Finpartition (univ : Finset (Fin 4))) :=
  ⟨⟨⊥, ⊤, fun h ↦ by
    have := congrArg (fun P : Finpartition (univ : Finset (Fin 4)) ↦ #P.parts) h
    rw [Finpartition.card_bot, Finpartition.parts_top (Finset.univ_nonempty (α := Fin 4)).ne_empty,
      Finset.card_singleton] at this
    simp at this⟩⟩

/-- Benchmark witness on `k = 4`: `(4) < (2,2) < (2,1,1) < (1,1,1,1)`,
`setPartitionCount (2,2) = 3`, and `setPartitionCount (2,1,1) = 6`. -/
theorem partition_refinement_witnesses_four :
    let p4 : Refinement 4 := ⟨indiscrete 4⟩
    let p22 : Refinement 4 := ⟨ofSums 4 {2, 2} rfl⟩
    let p211 : Refinement 4 := ⟨ofSums 4 {2, 1, 1} rfl⟩
    let p1111 : Refinement 4 := ⟨TauCeti.Nat.Partition.ones 4⟩
    p4 < p22 ∧ p22 < p211 ∧ p211 < p1111 ∧
      PaperLib.Nat.Partition.setPartitionCount p22.toPartition = 3 ∧
      PaperLib.Nat.Partition.setPartitionCount p211.toPartition = 6 := by
  let p4 : Refinement 4 := ⟨indiscrete 4⟩
  let p22 : Refinement 4 := ⟨ofSums 4 {2, 2} rfl⟩
  let p211 : Refinement 4 := ⟨ofSums 4 {2, 1, 1} rfl⟩
  let p1111 : Refinement 4 := ⟨TauCeti.Nat.Partition.ones 4⟩
  have hp22 : p22.toPartition.parts = {2, 2} := by simp [p22, Multiset.filter_eq_self]
  have hp211 : p211.toPartition.parts = {2, 1, 1} := by simp [p211, Multiset.filter_eq_self]
  have h1 : p4 < p22 := lt_of_le_of_ne (indiscrete_isCoarser _) fun h ↦ by
    have hc := congrArg (fun x : Refinement 4 ↦ x.toPartition.parts.card) h
    simp [p4, indiscrete_parts, hp22] at hc
  have h2 : p22 < p211 := by
    refine lt_of_le_of_ne (isCoarser_merge (a := 1) (b := 1) (rest := {2}) ?_ ?_) fun h ↦ by
      have hc := congrArg (fun x : Refinement 4 ↦ x.toPartition.parts.card) h
      simp [hp22, hp211] at hc
    · rw [hp211]; simp only [Multiset.insert_eq_cons]
      rw [Multiset.cons_swap 2 1 {1}]
      exact congrArg (1 ::ₘ ·) (Multiset.cons_swap 2 1 0)
    · rw [hp22]; simp [Multiset.insert_eq_cons]
  have h3 : p211 < p1111 := lt_of_le_of_ne (isCoarser_ones _) fun h ↦ by
    have hc := congrArg (fun x : Refinement 4 ↦ x.toPartition.parts.card) h
    simp [hp211, p1111, TauCeti.Nat.Partition.ones_parts] at hc
  have hcnt22 : PaperLib.Nat.Partition.setPartitionCount p22.toPartition = 3 := by
    have hmul := setPartitionCount_mul_prod_eq_factorial p22.toPartition
    have hprod : (∏ i ∈ Finset.Icc 1 4,
        (p22.toPartition.parts.count i)! * (i !)^(p22.toPartition.parts.count i)) = 8 := by
      rw [hp22, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
      simp [Finset.prod_insert, Nat.factorial]
    rw [hprod, show 4 ! = 24 by decide] at hmul; omega
  have hcnt211 : PaperLib.Nat.Partition.setPartitionCount p211.toPartition = 6 := by
    have hmul := setPartitionCount_mul_prod_eq_factorial p211.toPartition
    have hprod : (∏ i ∈ Finset.Icc 1 4,
        (p211.toPartition.parts.count i)! * (i !)^(p211.toPartition.parts.count i)) = 4 := by
      rw [hp211, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
      simp [Finset.prod_insert, Nat.factorial]
    rw [hprod, show 4 ! = 24 by decide] at hmul; omega
  exact ⟨h1, h2, h3, hcnt22, hcnt211⟩

end Witnesses

end Nat.Partition
