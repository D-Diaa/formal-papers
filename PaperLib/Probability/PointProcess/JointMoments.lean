module

public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Mecke
import TauCeti.Order.Partition.Finpartition

/-!
# Higher-Order Partition-Sum Joint Moments of Poisson Random Measures

This module establishes the combinatorial block-insertion recurrence for finite set partitions
(`Finpartition (insert a s)`) and develops Södergren's partition-sum joint moment calculus for
Poisson random measures (`TauCeti.Probability.IsPoissonRandomMeasure`) with arbitrary sigma-finite
intensities across general measurable state spaces, without finite-total-intensity or topological
restrictions.

## Main declarations

- `Finpartition.insertSubset`, `Finpartition.restrictInsertPart`, `Finpartition.insertEquiv`,
  `Finpartition.sum_finpartition_insert`, `Finpartition.sum_prod_parts_insert`: canonical bijection
  and sum-splitting formulas for partitions of `insert a s` (`a ∉ s`).
- `ProbabilityTheory.ennrealPartitionMomentSum`, `ProbabilityTheory.partitionMomentSum`,
  `ProbabilityTheory.intervalPartitionMomentSum`: `ℝ≥0∞`-valued, real Bochner, and ordered-interval
  partition-sum joint moment functionals on `Fin k` with `k = 0, 1, 2` specializations.
- `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_prod_lintegral_finset`,
  `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_prod_lintegral`: unconditional `ℝ≥0∞`
  partition-sum joint moment formulas over finite index sets `s : Finset ι` and `Fin k`.
- `TauCeti.Probability.IsPoissonRandomMeasure.integrable_prod_integral`,
  `TauCeti.Probability.IsPoissonRandomMeasure.integral_prod_integral`,
  `TauCeti.Probability.IsPoissonRandomMeasure.integral_pow_integral`,
  `TauCeti.Probability.IsPoissonRandomMeasure.integral_prod_measureReal`: signed Bochner `k`-fold,
  single-observable `k`-th power, and set-count joint moment formulas.
- `TauCeti.Probability.IsPoissonRandomMeasure.integral_prod_measureReal_Icc`,
  `TauCeti.Probability.IsPoissonRandomMeasure.integral_prod_measureReal_Icc_of_nonneg_zero`,
  `TauCeti.Probability.integral_cube_measureReal_Icc_zero_one_poissonLaw`,
  `TauCeti.Probability.integral_sub_one_cube_measureReal_Icc_zero_one_poissonLaw_pos`: ordered
  half-line interval reduction and positive third-moment skewness witness on `ℝ`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Finset NNReal

/-! ### Block-insertion bijection and sum recurrence on `Finpartition (insert a s)` -/

namespace Finpartition

section InsertRecurrence

variable {α : Type*} [DecidableEq α] {s : Finset α} {a : α}

private lemma copy_heq_self {u v : Finset α} (P : Finpartition u) (h : u = v) : P.copy h ≍ P := by
  subst h; rfl

/-- When `a ∉ s`, the residual set `s \ t` is disjoint from the adjoined block `insert a t`. -/
theorem disjoint_sdiff_insert {t : Finset α} (ha : a ∉ s) : Disjoint (s \ t) (insert a t) :=
  Finset.disjoint_insert_right.2 ⟨fun h ↦ ha (Finset.sdiff_subset h), Finset.sdiff_disjoint⟩

/-- For `t ⊆ s`, the union of `s \ t` and `insert a t` recovers `insert a s`. -/
theorem sup_sdiff_insert {t : Finset α} (ht : t ⊆ s) : (s \ t) ⊔ insert a t = insert a s :=
  (Finset.union_insert a (s \ t) t).trans (congrArg (insert a) (Finset.sdiff_union_of_subset ht))

/-- Adjoins the block `insert a t` (`a ∉ s`, `t ⊆ s`) to a partition `Q` of `s \ t`. -/
def insertSubset (ha : a ∉ s) {t : Finset α} (ht : t ⊆ s)
    (Q : Finpartition (s \ t)) : Finpartition (insert a s) :=
  Q.extend (Finset.insert_ne_empty a t) (disjoint_sdiff_insert ha) (sup_sdiff_insert ht)

/-- Definitional formula for `Finpartition.insertSubset` via `Finpartition.extend`. -/
theorem insertSubset_def (ha : a ∉ s) {t : Finset α} (ht : t ⊆ s) (Q : Finpartition (s \ t)) :
    insertSubset ha ht Q = Q.extend (Finset.insert_ne_empty a t) (disjoint_sdiff_insert ha)
      (sup_sdiff_insert ht) := (rfl)

/-- The blocks of `insertSubset ha ht Q` are `insert a t` together with the blocks of `Q`. -/
@[simp, grind =]
theorem insertSubset_parts (ha : a ∉ s) {t : Finset α} (ht : t ⊆ s) (Q : Finpartition (s \ t)) :
    (insertSubset ha ht Q).parts = insert (insert a t) Q.parts :=
  Q.extend_parts _ _ _

/-- When `a ∉ s`, the block `insert a t` never belongs to a partition of `s \ t`. -/
theorem insert_notMem_parts_sdiff (ha : a ∉ s) {t : Finset α} (Q : Finpartition (s \ t)) :
    insert a t ∉ Q.parts :=
  fun h ↦ ha (Finset.sdiff_subset (Q.le h (Finset.mem_insert_self a t)))

/-- Adding the block `insert a t` increases the block count by `1`. -/
@[grind =]
theorem card_parts_insertSubset (ha : a ∉ s) {t : Finset α} (ht : t ⊆ s)
    (Q : Finpartition (s \ t)) : #(insertSubset ha ht Q).parts = #Q.parts + 1 :=
  card_extend Q (insert a t) (insert a s)

/-- The block containing `a` in `insertSubset ha ht Q` is `insert a t`. -/
@[simp, grind =]
theorem part_insertSubset_self (ha : a ∉ s) {t : Finset α} (ht : t ⊆ s)
    (Q : Finpartition (s \ t)) : (insertSubset ha ht Q).part a = insert a t :=
  part_eq_of_mem _ (by rw [insertSubset_parts]; exact Finset.mem_insert_self _ _)
    (Finset.mem_insert_self a t)

/-- Removing `a` from the block of `a` in `insertSubset ha ht Q` recovers `t`. -/
@[grind =]
theorem part_insertSubset_sdiff_singleton (ha : a ∉ s) {t : Finset α} (ht : t ⊆ s)
    (Q : Finpartition (s \ t)) : (insertSubset ha ht Q).part a \ {a} = t := by
  rw [part_insertSubset_self]; ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨hx, hxa⟩ ↦ hx.resolve_left hxa,
    fun hxt ↦ ⟨Or.inr hxt, fun hxa ↦ ha (ht (hxa ▸ hxt))⟩⟩

/-- For any partition `P` of `insert a s`, removing `a` from `P.part a` leaves a subset of `s`. -/
theorem part_sdiff_singleton_subset (P : Finpartition (insert a s)) : P.part a \ {a} ⊆ s :=
  fun _ hx ↦ (Finset.mem_insert.1 (P.part_subset a (Finset.mem_sdiff.1 hx).1)).resolve_left
    (Finset.notMem_singleton.1 (Finset.mem_sdiff.1 hx).2)

/-- Reinserting `a` into `P.part a \ {a}` recovers `P.part a`. -/
theorem insert_part_sdiff_singleton (P : Finpartition (insert a s)) :
    insert a (P.part a \ {a}) = P.part a := by
  have haP : a ∈ P.part a := P.mem_part (Finset.mem_insert_self a s)
  ext x; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
  exact ⟨by rintro (rfl | ⟨hx, _⟩); exacts [haP, hx],
    fun hx ↦ if hxa : x = a then Or.inl hxa else Or.inr ⟨hx, hxa⟩⟩

/-- Residual partition of `s \ (P.part a \ {a})` after deleting the block of `a`. -/
def restrictInsertPart (P : Finpartition (insert a s)) : Finpartition (s \ (P.part a \ {a})) :=
  P.restrict (Finset.sdiff_subset.trans (Finset.subset_insert a s))

/-- Definitional formula for `Finpartition.restrictInsertPart` via `Finpartition.restrict`. -/
theorem restrictInsertPart_def (P : Finpartition (insert a s)) :
    restrictInsertPart P =
      P.restrict (Finset.sdiff_subset.trans (Finset.subset_insert a s)) := (rfl)

/-- When `a ∉ s`, deleting the block of `a` via `restrictInsertPart P` erases `P.part a` from
`P.parts`. -/
@[simp, grind =]
theorem restrictInsertPart_parts (ha : a ∉ s) (P : Finpartition (insert a s)) :
    (restrictInsertPart P).parts = P.parts.erase (P.part a) := by
  have haP : a ∈ P.part a := P.mem_part (Finset.mem_insert_self a s)
  have hPa_mem : P.part a ∈ P.parts := P.part_mem.2 (Finset.mem_insert_self a s)
  have hDst : ∀ {D : Finset α}, D ∈ P.parts → D ≠ P.part a → D ⊆ s \ (P.part a \ {a}) :=
    fun hD hDne x hxD ↦ by
      have hxnot : x ∉ P.part a := Finset.disjoint_left.1 (P.disjoint hD hPa_mem hDne) hxD
      exact Finset.mem_sdiff.2
        ⟨(Finset.mem_insert.1 (P.le hD hxD)).resolve_left (fun h ↦ hxnot (h ▸ haP)),
          fun h ↦ hxnot (Finset.mem_sdiff.1 h).1⟩
  ext B; simp only [restrictInsertPart_def, parts_restrict, Finset.mem_erase, Finset.mem_image,
    Finset.bot_eq_empty]
  refine ⟨?_, fun ⟨hBne, hB⟩ ↦ ⟨P.ne_empty hB, B, hB, Finset.inter_eq_left.2 (hDst hB hBne)⟩⟩
  rintro ⟨hBne, D, hD, rfl⟩
  rcases eq_or_ne D (P.part a) with rfl | hDne
  · refine absurd (Finset.eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_) hBne
    obtain ⟨hxP, hxsdiff⟩ := Finset.mem_inter.1 hx
    obtain ⟨hxs, hxnot⟩ := Finset.mem_sdiff.1 hxsdiff
    exact hxnot (Finset.mem_sdiff.2 ⟨hxP, Finset.mem_singleton.not.2 fun hxa ↦ ha (hxa ▸ hxs)⟩)
  · change D ∩ (s \ (P.part a \ {a})) ≠ P.part a ∧ D ∩ (s \ (P.part a \ {a})) ∈ P.parts
    rw [Finset.inter_eq_left.2 (hDst hD hDne)]; exact ⟨hDne, hD⟩

/-- Canonical bijection between partitions `P` of `insert a s` (`a ∉ s`) and dependent pairs
`(S, Q)` consisting of a companion subset `S ∈ s.powerset` (`S = P.part a \ {a}`) and a partition
`Q` of `s \ S`. -/
def insertEquiv (ha : a ∉ s) :
    Finpartition (insert a s) ≃ Σ S : s.powerset, Finpartition (s \ S.1) where
  toFun P := ⟨⟨P.part a \ {a}, Finset.mem_powerset.2 (part_sdiff_singleton_subset P)⟩,
    restrictInsertPart P⟩
  invFun q := insertSubset ha (Finset.mem_powerset.1 q.1.2) q.2
  left_inv P := by
    ext B; simp only [insertSubset_parts, restrictInsertPart_parts ha, insert_part_sdiff_singleton,
      Finset.insert_erase (P.part_mem.2 (Finset.mem_insert_self a s))]
  right_inv := by
    rintro ⟨⟨S, hS⟩, Q⟩
    have hSt : S ⊆ s := Finset.mem_powerset.1 hS
    have hS_eq : (insertSubset ha hSt Q).part a \ {a} = S :=
      part_insertSubset_sdiff_singleton ha hSt Q
    refine Sigma.ext (Subtype.ext hS_eq) ?_
    have hcopy :
        (restrictInsertPart (insertSubset ha hSt Q)).copy (congrArg (s \ ·) hS_eq) = Q := by
      ext B; simp only [copy_parts, restrictInsertPart_parts ha, part_insertSubset_self,
        insertSubset_parts, Finset.erase_insert (insert_notMem_parts_sdiff ha Q)]
    exact (copy_heq_self (restrictInsertPart (insertSubset ha hSt Q))
      (congrArg (s \ ·) hS_eq)).symm.trans (heq_of_eq hcopy)

/-- Forward evaluation formula for `Finpartition.insertEquiv`. -/
@[simp, grind =]
theorem insertEquiv_apply (ha : a ∉ s) (P : Finpartition (insert a s)) :
    insertEquiv ha P = ⟨⟨P.part a \ {a}, Finset.mem_powerset.2 (part_sdiff_singleton_subset P)⟩,
      restrictInsertPart P⟩ := (rfl)

/-- Inverse evaluation formula for `Finpartition.insertEquiv`. -/
@[simp, grind =]
theorem insertEquiv_symm_apply (ha : a ∉ s) (q : Σ S : s.powerset, Finpartition (s \ S.1)) :
    (insertEquiv ha).symm q = insertSubset ha (Finset.mem_powerset.1 q.1.2) q.2 := (rfl)

/-- Splitting a sum over `Finpartition (insert a s)` (`a ∉ s`) by `S = P.part a \ {a}`. -/
theorem sum_finpartition_insert {M : Type*} [AddCommMonoid M] (ha : a ∉ s)
    (F : Finpartition (insert a s) → M) : ∑ P : Finpartition (insert a s), F P =
      ∑ S ∈ s.powerset.attach,
        ∑ Q : Finpartition (s \ S.1), F (insertSubset ha (Finset.mem_powerset.1 S.2) Q) := by
  rw [← Equiv.sum_comp (insertEquiv ha).symm]; simp only [insertEquiv_symm_apply]
  exact Fintype.sum_sigma' (fun S Q ↦ F (insertSubset ha (Finset.mem_powerset.1 S.2) Q))

/-- Multiplicative block-weight recursion over `Finpartition (insert a s)` (`a ∉ s`). -/
theorem sum_prod_parts_insert {R : Type*} [CommSemiring R] (ha : a ∉ s) (w : Finset α → R) :
    ∑ P : Finpartition (insert a s), (∏ B ∈ P.parts, w B) =
      ∑ S ∈ s.powerset, ∑ Q : Finpartition (s \ S), w (insert a S) * ∏ B ∈ Q.parts, w B := by
  rw [sum_finpartition_insert ha, ← Finset.sum_attach s.powerset]
  refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun Q _ ↦ ?_
  rw [insertSubset_parts, Finset.prod_insert (insert_notMem_parts_sdiff ha Q)]

/-- Bell-type cardinality recurrence for `Finpartition (insert a s)` (`a ∉ s`). -/
theorem card_finpartition_insert (ha : a ∉ s) : Fintype.card (Finpartition (insert a s)) =
    ∑ S ∈ s.powerset, Fintype.card (Finpartition (s \ S)) := by
  have h := sum_finpartition_insert (M := ℕ) ha (fun _ ↦ 1)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
  exact h.trans (Finset.sum_attach s.powerset fun S ↦ Fintype.card (Finpartition (s \ S)))

private lemma card_finpartition_eq_one_of_card_le_one {t : Finset α} (ht : #t ≤ 1) :
    Fintype.card (Finpartition t) = 1 := by
  rcases t.eq_empty_or_nonempty with rfl | hne
  · change Fintype.card (Finpartition (⊥ : Finset α)) = 1; exact Fintype.card_unique
  · have : Unique (Finpartition t) :=
      { default := ⊤
        uniq := fun P ↦ (card_parts_eq_one_iff hne.ne_empty).1 <|
          le_antisymm (P.card_parts_le_card.trans ht)
            (Nat.succ_le_of_lt (Finset.card_pos.2 (P.parts_nonempty hne.ne_empty))) }
    exact Fintype.card_unique

private lemma card_finpartition_eq_two_of_card_eq_two {t : Finset α} (ht : #t = 2) :
    Fintype.card (Finpartition t) = 2 := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 ht
  have huniv : (Finset.univ : Finset (Finpartition ({x, y} : Finset α))) = {⊥, ⊤} := by
    ext P; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact eq_bot_or_eq_top_of_pair P
  rw [← Finset.card_univ, huniv, Finset.card_pair]; intro h
  have hcard : #(⊥ : Finpartition ({x, y} : Finset α)).parts = 2 := by
    rw [card_bot, Finset.card_pair hxy]
  rw [h, parts_top (Finset.insert_ne_empty x {y}), Finset.card_singleton] at hcard; omega

private lemma biUnion_inter_part_of_mem_pi_powerset {B : Finset α} (P : Finpartition s)
    (hB : B ∈ P.parts) {p : ∀ D ∈ P.parts, Finset α} (hp : p ∈ P.parts.pi fun D ↦ D.powerset) :
    (P.parts.attach.biUnion fun D ↦ p D.1 D.2) ∩ B = p B hB := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
  refine ⟨fun ⟨⟨D, hD, hxD⟩, hxB⟩ ↦ ?_,
    fun hx ↦ ⟨⟨B, hB, hx⟩, Finset.mem_powerset.1 (Finset.mem_pi.1 hp B hB) hx⟩⟩
  obtain rfl : D = B :=
    P.eq_of_mem_parts hD hB (Finset.mem_powerset.1 (Finset.mem_pi.1 hp D hD) hxD) hxB
  exact hxD

private lemma sum_powerset_prod_parts {R : Type*} [CommSemiring R]
    (P : Finpartition s) (g : Finset α → Finset α → R) :
    ∑ T ∈ s.powerset, (∏ B ∈ P.parts, g B (T ∩ B)) =
      ∏ B ∈ P.parts, ∑ U ∈ B.powerset, g B U := by
  rw [Finset.prod_sum P.parts (fun B ↦ B.powerset) g]; symm
  refine Finset.sum_bij (fun p _ ↦ P.parts.attach.biUnion fun B ↦ p B.1 B.2) ?_ ?_ ?_ ?_
  · exact fun p hp ↦ Finset.mem_powerset.2 <| Finset.biUnion_subset.2 fun B _ ↦
      (Finset.mem_powerset.1 (Finset.mem_pi.1 hp B.1 B.2)).trans (P.le B.2)
  · intro p₁ hp₁ p₂ hp₂ heq; ext B hB
    rw [← biUnion_inter_part_of_mem_pi_powerset P hB hp₁,
      ← biUnion_inter_part_of_mem_pi_powerset P hB hp₂, heq]
  · intro T hT
    refine ⟨fun B _ ↦ T ∩ B, Finset.mem_pi.2 fun B _ ↦
      Finset.mem_powerset.2 Finset.inter_subset_right, ?_⟩
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_inter]
    refine ⟨fun ⟨_, _, hxT, _⟩ ↦ hxT, fun hxT ↦ ?_⟩
    obtain ⟨B, hB, hxB⟩ := P.exists_mem (Finset.mem_powerset.1 hT hxT); exact ⟨B, hB, hxT, hxB⟩
  · intro p hp; rw [← Finset.prod_attach P.parts]
    exact Finset.prod_congr rfl fun B _ ↦
      congrArg (g B.1) (biUnion_inter_part_of_mem_pi_powerset P B.2 hp).symm

end InsertRecurrence

section SmallFin

/-- The three-element index set `Fin 3` admits exactly `5` set partitions. -/
theorem card_finpartition_fin_three :
    Fintype.card (Finpartition (Finset.univ : Finset (Fin 3))) = 5 := by
  rw [(by decide : (Finset.univ : Finset (Fin 3)) = insert 0 {1, 2}),
    card_finpartition_insert (by decide),
    (by decide : ({1, 2} : Finset (Fin 3)).powerset = {∅, {1}, {2}, {1, 2}}),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    card_finpartition_eq_two_of_card_eq_two (by decide),
    card_finpartition_eq_one_of_card_le_one (by decide),
    card_finpartition_eq_one_of_card_le_one (by decide),
    card_finpartition_eq_one_of_card_le_one (by decide)]; omega

private lemma univ_fin_one :
    (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 1)))) = {⊤} := by
  ext P; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
  exact (card_parts_eq_one_iff (by decide)).1 <|
    le_antisymm (P.card_parts_le_card.trans_eq (by decide))
      (Nat.succ_le_of_lt (Finset.card_pos.2 (P.parts_nonempty (by decide))))

private lemma univ_fin_two :
    (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 2)))) = {⊥, ⊤} := by
  have hpair : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  ext P; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  rcases eq_bot_or_eq_top_of_pair (P.copy hpair) with hbot | htop
  · left; ext B; simpa [hpair] using congrArg (B ∈ ·.parts) hbot
  · right; ext B
    have htop' : (⊤ : Finpartition ({0, 1} : Finset (Fin 2))).parts = {{0, 1}} :=
      parts_top (by decide)
    have htop2 : (⊤ : Finpartition (Finset.univ : Finset (Fin 2))).parts = {Finset.univ} :=
      parts_top (by decide)
    simpa [htop', htop2, hpair] using congrArg (B ∈ ·.parts) htop

private lemma bot_ne_top_fin_two : (⊥ : Finpartition (Finset.univ : Finset (Fin 2))) ≠ ⊤ := by
  intro h
  have hcard : #(⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts = 2 := by
    rw [card_bot]; decide
  rw [h, parts_top (by decide), Finset.card_singleton] at hcard; omega

end SmallFin

end Finpartition

/-! ### Partition-sum joint moment functionals (`\label{def:pp-partition-moment-sum}`) -/

namespace ProbabilityTheory

section PartitionMomentDefs

variable {X : Type*} [MeasurableSpace X]

/-- Extended nonnegative `k`-fold partition-sum joint moment functional. -/
def ennrealPartitionMomentSum {k : ℕ} (Λ : Measure X) (f : Fin k → X → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ P : Finpartition (Finset.univ : Finset (Fin k)), ∏ B ∈ P.parts, ∫⁻ x, (∏ i ∈ B, f i x) ∂Λ

/-- Defining equation for `ProbabilityTheory.ennrealPartitionMomentSum`. -/
theorem ennrealPartitionMomentSum_def {k : ℕ} (Λ : Measure X) (f : Fin k → X → ℝ≥0∞) :
    ennrealPartitionMomentSum Λ f = ∑ P : Finpartition (Finset.univ : Finset (Fin k)),
      ∏ B ∈ P.parts, ∫⁻ x, (∏ i ∈ B, f i x) ∂Λ := (rfl)

/-- At `k = 0`, `ennrealPartitionMomentSum Λ f = 1`. -/
theorem ennrealPartitionMomentSum_zero (Λ : Measure X) (f : Fin 0 → X → ℝ≥0∞) :
    ennrealPartitionMomentSum Λ f = 1 := by
  have : Unique (Finpartition (Finset.univ : Finset (Fin 0))) := by
    change Unique (Finpartition (⊥ : Finset (Fin 0))); infer_instance
  rw [ennrealPartitionMomentSum_def, Fintype.sum_unique,
    Finpartition.parts_eq_empty_iff.2 (rfl : (Finset.univ : Finset (Fin 0)) = ⊥), Finset.prod_empty]

/-- At `k = 1`, `ennrealPartitionMomentSum Λ f` reduces to `∫⁻ x, f 0 x ∂Λ`. -/
theorem ennrealPartitionMomentSum_one (Λ : Measure X) (f : Fin 1 → X → ℝ≥0∞) :
    ennrealPartitionMomentSum Λ f = ∫⁻ x, f 0 x ∂Λ := by
  rw [ennrealPartitionMomentSum_def, Finpartition.univ_fin_one, Finset.sum_singleton,
    Finpartition.parts_top (by decide), Finset.prod_singleton]; simp

/-- At `k = 2`, `ennrealPartitionMomentSum` expands into product and coalesced integrals. -/
theorem ennrealPartitionMomentSum_two (Λ : Measure X) (f : Fin 2 → X → ℝ≥0∞) :
    ennrealPartitionMomentSum Λ f =
      (∫⁻ x, f 0 x ∂Λ) * (∫⁻ x, f 1 x ∂Λ) + ∫⁻ x, f 0 x * f 1 x ∂Λ := by
  have hbot : (⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts = {{0}, {1}} := by decide
  have huniv2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [ennrealPartitionMomentSum_def, Finpartition.univ_fin_two,
    Finset.sum_pair Finpartition.bot_ne_top_fin_two, hbot,
    Finset.prod_pair (by decide), Finpartition.parts_top (by decide), Finset.prod_singleton]
  simp [huniv2]

/-- Real Bochner `k`-fold partition-sum joint moment functional. -/
def partitionMomentSum {k : ℕ} (Λ : Measure X) (f : Fin k → X → ℝ) : ℝ :=
  ∑ P : Finpartition (Finset.univ : Finset (Fin k)), ∏ B ∈ P.parts, ∫ x, (∏ i ∈ B, f i x) ∂Λ

/-- Defining equation for `ProbabilityTheory.partitionMomentSum`. -/
theorem partitionMomentSum_def {k : ℕ} (Λ : Measure X) (f : Fin k → X → ℝ) :
    partitionMomentSum Λ f = ∑ P : Finpartition (Finset.univ : Finset (Fin k)),
      ∏ B ∈ P.parts, ∫ x, (∏ i ∈ B, f i x) ∂Λ := (rfl)

/-- At `k = 0`, `partitionMomentSum Λ f = 1`. -/
theorem partitionMomentSum_zero (Λ : Measure X) (f : Fin 0 → X → ℝ) :
    partitionMomentSum Λ f = 1 := by
  have : Unique (Finpartition (Finset.univ : Finset (Fin 0))) := by
    change Unique (Finpartition (⊥ : Finset (Fin 0))); infer_instance
  rw [partitionMomentSum_def, Fintype.sum_unique,
    Finpartition.parts_eq_empty_iff.2 (rfl : (Finset.univ : Finset (Fin 0)) = ⊥), Finset.prod_empty]

/-- At `k = 1`, `partitionMomentSum Λ f` reduces to `∫ x, f 0 x ∂Λ`. -/
theorem partitionMomentSum_one (Λ : Measure X) (f : Fin 1 → X → ℝ) :
    partitionMomentSum Λ f = ∫ x, f 0 x ∂Λ := by
  rw [partitionMomentSum_def, Finpartition.univ_fin_one, Finset.sum_singleton,
    Finpartition.parts_top (by decide), Finset.prod_singleton]; simp

/-- At `k = 2`, `partitionMomentSum` expands into product and coalesced integrals. -/
theorem partitionMomentSum_two (Λ : Measure X) (f : Fin 2 → X → ℝ) :
    partitionMomentSum Λ f = (∫ x, f 0 x ∂Λ) * (∫ x, f 1 x ∂Λ) + ∫ x, f 0 x * f 1 x ∂Λ := by
  have hbot : (⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts = {{0}, {1}} := by decide
  have huniv2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [partitionMomentSum_def, Finpartition.univ_fin_two,
    Finset.sum_pair Finpartition.bot_ne_top_fin_two, hbot,
    Finset.prod_pair (by decide), Finpartition.parts_top (by decide), Finset.prod_singleton]
  simp [huniv2]

end PartitionMomentDefs

section IntervalPartitionMomentDefs

/-- Ordered-interval partition-sum moment functional on `Fin k`. -/
def intervalPartitionMomentSum {k : ℕ} (r : ℝ) (V : Fin k → ℝ) : ℝ :=
  ∑ P : Finpartition (Finset.univ : Finset (Fin k)),
    r ^ #P.parts * ∏ B ∈ P.parts.attach, V (B.1.min' (P.nonempty_of_mem_parts B.2))

/-- Defining equation for `ProbabilityTheory.intervalPartitionMomentSum`. -/
theorem intervalPartitionMomentSum_def {k : ℕ} (r : ℝ) (V : Fin k → ℝ) :
    intervalPartitionMomentSum r V = ∑ P : Finpartition (Finset.univ : Finset (Fin k)),
      r ^ #P.parts * ∏ B ∈ P.parts.attach, V (B.1.min' (P.nonempty_of_mem_parts B.2)) := (rfl)

private lemma prod_parts_attach_min' {k : ℕ} (P : Finpartition (Finset.univ : Finset (Fin k)))
    (V : Fin k → ℝ) :
    (∏ B ∈ P.parts.attach, V (B.1.min' (P.nonempty_of_mem_parts B.2))) =
      ∏ B ∈ P.parts, if h : B.Nonempty then V (B.min' h) else 1 := by
  rw [← Finset.prod_attach P.parts]
  exact Finset.prod_congr rfl fun B _ ↦ by simp [P.nonempty_of_mem_parts B.2]

/-- At `k = 0`, `intervalPartitionMomentSum r V = 1`. -/
theorem intervalPartitionMomentSum_zero (r : ℝ) (V : Fin 0 → ℝ) :
    intervalPartitionMomentSum r V = 1 := by
  have : Unique (Finpartition (Finset.univ : Finset (Fin 0))) := by
    change Unique (Finpartition (⊥ : Finset (Fin 0))); infer_instance
  rw [intervalPartitionMomentSum_def, Fintype.sum_unique, prod_parts_attach_min',
    Finpartition.parts_eq_empty_iff.2 (rfl : (Finset.univ : Finset (Fin 0)) = ⊥)]; simp

/-- At `k = 1`, `intervalPartitionMomentSum r V = r * V 0`. -/
theorem intervalPartitionMomentSum_one (r : ℝ) (V : Fin 1 → ℝ) :
    intervalPartitionMomentSum r V = r * V 0 := by
  have htop : (⊤ : Finpartition (Finset.univ : Finset (Fin 1))).parts = {{0}} := by
    rw [Finpartition.parts_top (by decide)]; decide
  rw [intervalPartitionMomentSum_def, Finpartition.univ_fin_one, Finset.sum_singleton,
    prod_parts_attach_min', htop, Finset.card_singleton, pow_one, Finset.prod_singleton]; simp

/-- At `k = 2`, `intervalPartitionMomentSum r V = r ^ 2 * (V 0 * V 1) + r * V 0`. -/
theorem intervalPartitionMomentSum_two (r : ℝ) (V : Fin 2 → ℝ) :
    intervalPartitionMomentSum r V = r ^ 2 * (V 0 * V 1) + r * V 0 := by
  have hbot : (⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts = {{0}, {1}} := by decide
  have htop : (⊤ : Finpartition (Finset.univ : Finset (Fin 2))).parts = {{0, 1}} := by
    rw [Finpartition.parts_top (by decide)]; decide
  have hmin01 : ({0, 1} : Finset (Fin 2)).min' (by decide) = 0 := by decide
  rw [intervalPartitionMomentSum_def, Finpartition.univ_fin_two,
    Finset.sum_pair Finpartition.bot_ne_top_fin_two]; congr 1
  · rw [prod_parts_attach_min', hbot, Finset.card_pair (by decide), Finset.prod_pair (by decide)]
    simp
  · rw [prod_parts_attach_min', htop, Finset.card_singleton, pow_one, Finset.prod_singleton]
    simp [hmin01]

/-- For monotone `V`, `V (B.min' ...)` in `intervalPartitionMomentSum` equals `B.inf' ... V`. -/
theorem intervalPartitionMomentSum_eq_sum_inf'_of_monotone {k : ℕ} (r : ℝ) {V : Fin k → ℝ}
    (hV : Monotone V) : intervalPartitionMomentSum r V =
      ∑ P : Finpartition (Finset.univ : Finset (Fin k)),
        r ^ #P.parts * ∏ B ∈ P.parts.attach, B.1.inf' (P.nonempty_of_mem_parts B.2) V := by
  rw [intervalPartitionMomentSum_def]
  refine Finset.sum_congr rfl fun P _ ↦ congrArg (r ^ #P.parts * ·) <|
    Finset.prod_congr rfl fun B _ ↦ ?_
  have hB := P.nonempty_of_mem_parts B.2
  refine le_antisymm ?_ (Finset.inf'_le V (Finset.min'_mem B.1 hB))
  rw [Finset.le_inf'_iff]; exact fun i hi ↦ hV (Finset.min'_le B.1 i hi)

end IntervalPartitionMomentDefs

end ProbabilityTheory

/-! ### Södergren–Bell joint moment formulas (`\label{thm:pp-sodergren-joint-moment}`) -/

namespace TauCeti.Probability

section NonnegJointMoments

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}

/-- **Unconditional nonnegative finite-index joint moment formula** over `s : Finset ι`. -/
theorem IsPoissonRandomMeasure.lintegral_prod_lintegral_finset [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → X → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ ω, (∏ i ∈ s, ∫⁻ x, f i x ∂N ω) ∂P =
      ∑ π : Finpartition s, ∏ B ∈ π.parts, ∫⁻ x, (∏ i ∈ B, f i x) ∂Λ := by
  let := hp.isProbabilityMeasure
  induction s using Finset.strongInduction with
  | H u ih =>
    rcases u.eq_empty_or_nonempty with rfl | ⟨b, hb_mem⟩
    · have : Unique (Finpartition (∅ : Finset ι)) := Finset.bot_eq_empty ▸ inferInstance
      simp [Finpartition.parts_eq_empty_iff.2 (rfl : (∅ : Finset ι) = ⊥)]
    · set s := u.erase b with hs_def
      have hb : b ∉ s := Finset.notMem_erase b u
      have hu : insert b s = u := Finset.insert_erase hb_mem
      rw [← hu] at hf ⊢
      have hfb : Measurable (f b) := hf b (Finset.mem_insert_self b s)
      have hfs : ∀ i ∈ s, Measurable (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      let g : X × Measure X → ℝ≥0∞ := fun q ↦ f b q.1 * ∏ i ∈ s, ∫⁻ x, f i x ∂q.2
      have hg : Measurable g := (hfb.comp measurable_fst).mul <|
        Finset.measurable_prod s fun i hi ↦ (Measure.measurable_lintegral (hfs i hi)).comp
          measurable_snd
      have hlhs (ω : Ω) : (∏ i ∈ insert b s, ∫⁻ x, f i x ∂N ω) = ∫⁻ y, g (y, N ω) ∂N ω := by
        rw [Finset.prod_insert hb, ← lintegral_mul_const _ hfb]
      simp_rw [hlhs]; rw [hp.lintegral_mecke hg]
      have hm_prod (T : Finset ι) (hT : T ⊆ s) :
          Measurable fun ω : Ω ↦ ∏ i ∈ T, ∫⁻ x, f i x ∂N ω :=
        Finset.measurable_prod T fun i hi ↦
          (Measure.measurable_lintegral (hfs i (hT hi))).comp hp.measurable
      have hm_term (y : X) (S : Finset ι) :
          Measurable fun ω : Ω ↦ (∏ i ∈ S, f i y) * ∏ i ∈ s \ S, ∫⁻ x, f i x ∂N ω :=
        (hm_prod (s \ S) Finset.sdiff_subset).const_mul _
      have hssub (S : Finset ι) : s \ S ⊂ u :=
        Finset.sdiff_subset.trans_ssubset (hs_def ▸ Finset.erase_ssubset hb_mem)
      have hinner (y : X) : (∫⁻ ω, g (y, N ω + Measure.dirac y) ∂P) =
          f b y * ∑ S ∈ s.powerset, (∏ i ∈ S, f i y) *
            ∑ Q : Finpartition (s \ S), ∏ B ∈ Q.parts, ∫⁻ x, (∏ i ∈ B, f i x) ∂Λ := by
        have hdir (ω : Ω) : g (y, N ω + Measure.dirac y) =
            f b y * ∑ S ∈ s.powerset, (∏ i ∈ S, f i y) * ∏ i ∈ s \ S, ∫⁻ x, f i x ∂N ω := by
          dsimp only [g]; congr 1
          have hadd : ∀ i ∈ s, ∫⁻ x, f i x ∂(N ω + Measure.dirac y) =
              f i y + ∫⁻ x, f i x ∂N ω := fun i hi ↦ by
            rw [lintegral_add_measure, lintegral_dirac' y (hfs i hi), add_comm]
          rw [Finset.prod_congr rfl hadd, Finset.prod_add]
        simp_rw [hdir]
        rw [lintegral_const_mul _ (Finset.measurable_sum s.powerset fun S _ ↦ hm_term y S),
          lintegral_finsetSum s.powerset fun S _ ↦ hm_term y S]
        congr 1; refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [lintegral_const_mul _ (hm_prod (s \ S) Finset.sdiff_subset),
          ih (s \ S) (hssub S) (fun i hi ↦ hfs i (Finset.sdiff_subset hi))]
      simp_rw [hinner]
      have hmul_sum (y : X) :
          f b y * (∑ S ∈ s.powerset, (∏ i ∈ S, f i y) *
              ∑ Q : Finpartition (s \ S), ∏ B ∈ Q.parts, ∫⁻ x, (∏ i ∈ B, f i x) ∂Λ) =
            ∑ S ∈ s.powerset, (∏ i ∈ insert b S, f i y) *
              ∑ Q : Finpartition (s \ S), ∏ B ∈ Q.parts, ∫⁻ x, (∏ i ∈ B, f i x) ∂Λ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S hS ↦ ?_
        rw [← mul_assoc, Finset.prod_insert (fun h ↦ hb (Finset.mem_powerset.1 hS h))]
      simp_rw [hmul_sum]
      have hm_x (S : Finset ι) (hS : S ∈ s.powerset) :
          Measurable fun y : X ↦ ∏ i ∈ insert b S, f i y :=
        Finset.measurable_prod (insert b S) fun i hi ↦ by
          rcases Finset.mem_insert.1 hi with rfl | hiS
          · exact hfb
          · exact hfs i (Finset.mem_powerset.1 hS hiS)
      rw [lintegral_finsetSum s.powerset fun S hS ↦ (hm_x S hS).mul_const _,
        Finpartition.sum_prod_parts_insert hb]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [lintegral_mul_const _ (hm_x S hS), Finset.mul_sum]

/-- **Södergren's unconditional nonnegative `k`-fold joint moment formula.** -/
theorem IsPoissonRandomMeasure.lintegral_prod_lintegral [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {k : ℕ} {f : Fin k → X → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ ω, (∏ i : Fin k, ∫⁻ x, f i x ∂N ω) ∂P = ennrealPartitionMomentSum Λ f :=
  hp.lintegral_prod_lintegral_finset Finset.univ (fun i _ ↦ hf i)

/-- Nonnegative `k`-th moment of a single Poisson linear functional `∫⁻ x, f x ∂N ω`. -/
theorem IsPoissonRandomMeasure.lintegral_pow_lintegral [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {f : X → ℝ≥0∞} (hf : Measurable f) (k : ℕ) :
    ∫⁻ ω, (∫⁻ x, f x ∂N ω) ^ k ∂P =
      ∑ P : Finpartition (Finset.univ : Finset (Fin k)), ∏ B ∈ P.parts, ∫⁻ x, f x ^ #B ∂Λ := by
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ennrealPartitionMomentSum_def] using
    hp.lintegral_prod_lintegral (k := k) (f := fun _ ↦ f) (fun _ ↦ hf)

end NonnegJointMoments

section SignedJointMoments

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}

private lemma lintegral_ofReal_prod_eq {ι : Type*} {B : Finset ι}
    {u : ι → X → ℝ} (hu0 : ∀ i ∈ B, ∀ x, 0 ≤ u i x)
    (hint : Integrable (fun x ↦ ∏ i ∈ B, u i x) Λ) :
    ∫⁻ x, (∏ i ∈ B, ENNReal.ofReal (u i x)) ∂Λ = ENNReal.ofReal (∫ x, (∏ i ∈ B, u i x) ∂Λ) := by
  have hprod_eq (x : X) :
      (∏ i ∈ B, ENNReal.ofReal (u i x)) = ENNReal.ofReal (∏ i ∈ B, u i x) :=
    (ENNReal.ofReal_prod_of_nonneg fun i hi ↦ hu0 i hi x).symm
  simp_rw [hprod_eq]
  exact (ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun x ↦ Finset.prod_nonneg fun i hi ↦ hu0 i hi x)).symm

private lemma integrable_and_integral_prod_nonneg [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {u : ι → X → ℝ} (hu : ∀ i ∈ s, Measurable (u i)) (hu0 : ∀ i ∈ s, ∀ x, 0 ≤ u i x)
    (huint : ∀ B ⊆ s, B.Nonempty → Integrable (fun x ↦ ∏ i ∈ B, u i x) Λ) :
    Integrable (fun ω ↦ ∏ i ∈ s, ∫ x, u i x ∂N ω) P ∧
      ∫ ω, (∏ i ∈ s, ∫ x, u i x ∂N ω) ∂P =
        ∑ π : Finpartition s, ∏ B ∈ π.parts, ∫ x, (∏ i ∈ B, u i x) ∂Λ := by
  let := hp.isProbabilityMeasure
  let F : Ω → ℝ≥0∞ := fun ω ↦ ∏ i ∈ s, ∫⁻ x, ENNReal.ofReal (u i x) ∂N ω
  have hF_m : Measurable F := Finset.measurable_prod s fun i hi ↦
    (Measure.measurable_lintegral (hu i hi).ennreal_ofReal).comp hp.measurable
  have hF_lint : ∫⁻ ω, F ω ∂P =
      ∑ π : Finpartition s, ∏ B ∈ π.parts, ENNReal.ofReal (∫ x, (∏ i ∈ B, u i x) ∂Λ) := by
    dsimp [F]; rw [hp.lintegral_prod_lintegral_finset s (fun i hi ↦ (hu i hi).ennreal_ofReal)]
    exact Finset.sum_congr rfl fun π _ ↦ Finset.prod_congr rfl fun B hB ↦
      lintegral_ofReal_prod_eq (fun i hi ↦ hu0 i (π.le hB hi))
        (huint B (π.le hB) (π.nonempty_of_mem_parts hB))
  have hF_lt : ∫⁻ ω, F ω ∂P < ∞ :=
    hF_lint ▸ ENNReal.sum_lt_top.2 fun _ _ ↦ ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top
  have hae_int : ∀ᵐ ω ∂P, ∀ i ∈ s, Integrable (u i) (N ω) := by
    rw [eventually_all_finset]; intro i hi
    exact hp.ae_integrable (hu i hi)
      (by simpa using huint {i} (Finset.singleton_subset_iff.2 hi) (Finset.singleton_nonempty i))
  have hae_eq : (fun ω ↦ ∏ i ∈ s, ∫ x, u i x ∂N ω) =ᵐ[P] fun ω ↦ (F ω).toReal := by
    filter_upwards [hae_int] with ω _
    dsimp only [F]; rw [ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i hi ↦
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hu0 i hi)) (hu i hi).aestronglyMeasurable
  refine ⟨(integrable_toReal_of_lintegral_ne_top hF_m.aemeasurable hF_lt.ne).congr hae_eq.symm, ?_⟩
  rw [integral_congr_ae hae_eq,
    integral_toReal hF_m.aemeasurable (MeasureTheory.ae_lt_top hF_m hF_lt.ne),
    hF_lint, ENNReal.toReal_sum fun _ _ ↦ (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top).ne]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun B hB ↦ ENNReal.toReal_ofReal <|
    integral_nonneg fun x ↦ Finset.prod_nonneg fun i hi ↦ hu0 i (π.le hB hi) x

private lemma prod_sub_pos_neg_eq {ι : Type*} [DecidableEq ι] (B : Finset ι) (p q : ι → ℝ) :
    (∏ i ∈ B, (p i - q i)) =
      ∑ U ∈ B.powerset, (-1 : ℝ) ^ #U * ∏ i ∈ B, (if i ∉ U then p i else q i) := by
  rw [Finset.prod_sub]; refine Finset.sum_congr rfl fun U hU ↦ ?_
  rw [mul_assoc, ← Finset.prod_sdiff (Finset.mem_powerset.1 hU)]; congr 1; congr 1
  · exact Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_sdiff.1 hi).2]
  · exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]

private lemma integrable_and_integral_prod_signed [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Measurable (f i))
    (hint : ∀ B ⊆ s, B.Nonempty → Integrable (fun x ↦ ∏ i ∈ B, f i x) Λ) :
    Integrable (fun ω ↦ ∏ i ∈ s, ∫ x, f i x ∂N ω) P ∧
      ∫ ω, (∏ i ∈ s, ∫ x, f i x ∂N ω) ∂P =
        ∑ π : Finpartition s, ∏ B ∈ π.parts, ∫ x, (∏ i ∈ B, f i x) ∂Λ := by
  let u (b : Bool) (i : ι) (x : X) : ℝ := cond b (max (f i x) 0) (max (-f i x) 0)
  have hu_m (b : Bool) {i : ι} (hi : i ∈ s) : Measurable (u b i) := by
    cases b; exacts [(hf i hi).neg.max measurable_const, (hf i hi).max measurable_const]
  have hu0 (b : Bool) (i : ι) (x : X) : 0 ≤ u b i x := by cases b <;> exact le_max_right _ _
  have hu_le (b : Bool) (i : ι) (x : X) : ‖u b i x‖ ≤ ‖f i x‖ := by
    cases b <;> simp only [u, Bool.cond_true, Bool.cond_false,
      Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs, max_le_iff, abs_nonneg, and_true]
    exacts [neg_le_abs _, le_abs_self _]
  have hu_int (ε : ι → Bool) {B : Finset ι} (hBs : B ⊆ s) (hBne : B.Nonempty) :
      Integrable (fun x ↦ ∏ i ∈ B, u (ε i) i x) Λ := by
    refine (hint B hBs hBne).norm.mono'
      (Finset.measurable_prod B fun i hi ↦ hu_m (ε i) (hBs hi)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    change ‖∏ i ∈ B, u (ε i) i x‖ ≤ ‖∏ i ∈ B, f i x‖
    rw [norm_prod, norm_prod]; gcongr with i; exact hu_le (ε i) i x
  let term (T : Finset ι) (ω : Ω) : ℝ :=
    (-1 : ℝ) ^ #T * ∏ i ∈ s, ∫ x, u (decide (i ∉ T)) i x ∂N ω
  have hterm (T : Finset ι) : Integrable (term T) P ∧ ∫ ω, term T ω ∂P = (-1 : ℝ) ^ #T *
      ∑ π : Finpartition s, ∏ B ∈ π.parts, ∫ x, (∏ i ∈ B, u (decide (i ∉ T)) i x) ∂Λ := by
    have hbase := integrable_and_integral_prod_nonneg hp s (u := fun i ↦ u (decide (i ∉ T)) i)
      (fun i hi ↦ hu_m _ hi) (fun i _ ↦ hu0 _ i) (fun _ hBs hBne ↦ hu_int _ hBs hBne)
    exact ⟨hbase.1.const_mul _, by dsimp [term]; rw [integral_const_mul, hbase.2]⟩
  have hae_int : ∀ᵐ ω ∂P, ∀ i ∈ s, Integrable (u true i) (N ω) ∧ Integrable (u false i) (N ω) := by
    rw [eventually_all_finset]; intro i hi
    have hi_int : Integrable (f i) Λ :=
      by simpa using hint {i} (Finset.singleton_subset_iff.2 hi) (Finset.singleton_nonempty i)
    exact (hp.ae_integrable (hu_m true hi) hi_int.pos_part).and
      (hp.ae_integrable (hu_m false hi) hi_int.neg_part)
  have hae_expand :
      (fun ω ↦ ∏ i ∈ s, ∫ x, f i x ∂N ω) =ᵐ[P] fun ω ↦ ∑ T ∈ s.powerset, term T ω := by
    filter_upwards [hae_int] with ω hω
    have hsub : ∀ i ∈ s, ∫ x, f i x ∂N ω =
        (∫ x, u true i x ∂N ω) - ∫ x, u false i x ∂N ω := fun i hi ↦ by
      rw [← integral_sub (hω i hi).1 (hω i hi).2]; congr 1 with x
      exact (max_zero_sub_max_neg_zero_eq_self (f i x)).symm
    rw [Finset.prod_congr rfl hsub, prod_sub_pos_neg_eq]
    exact Finset.sum_congr rfl fun T _ ↦ congrArg ((-1 : ℝ) ^ #T * ·) <|
      Finset.prod_congr rfl fun i _ ↦ by by_cases h : i ∉ T <;> simp [u, h]
  refine ⟨(integrable_finsetSum s.powerset fun T _ ↦ (hterm T).1).congr hae_expand.symm, ?_⟩
  rw [integral_congr_ae hae_expand, integral_finsetSum s.powerset fun T _ ↦ (hterm T).1]
  have hsum_eq : (∑ T ∈ s.powerset, ∫ ω, term T ω ∂P) =
      ∑ T ∈ s.powerset, ∑ π : Finpartition s,
        (-1 : ℝ) ^ #T * ∏ B ∈ π.parts, ∫ x, (∏ i ∈ B, u (decide (i ∉ T)) i x) ∂Λ :=
    Finset.sum_congr rfl fun T _ ↦ by rw [(hterm T).2, Finset.mul_sum]
  rw [hsum_eq, Finset.sum_comm]; refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hT_factor : ∀ T ∈ s.powerset,
      (-1 : ℝ) ^ #T * (∏ B ∈ π.parts, ∫ x, (∏ i ∈ B, u (decide (i ∉ T)) i x) ∂Λ) =
        ∏ B ∈ π.parts, ((-1 : ℝ) ^ #(T ∩ B) *
          ∫ x, (∏ i ∈ B, u (decide (i ∉ T ∩ B)) i x) ∂Λ) := fun T hT ↦ by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      π.sum_card_inter_parts (Finset.mem_powerset.1 hT)]
    congr 1; refine Finset.prod_congr rfl fun B _ ↦ ?_
    congr 1 with x; exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]
  rw [Finset.sum_congr rfl hT_factor, Finpartition.sum_powerset_prod_parts π
    (fun B U ↦ (-1 : ℝ) ^ #U * ∫ x, (∏ i ∈ B, u (decide (i ∉ U)) i x) ∂Λ)]
  refine Finset.prod_congr rfl fun B hB ↦ ?_
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum B.powerset
    fun U _ ↦ (hu_int _ (π.le hB) (π.nonempty_of_mem_parts hB)).const_mul _]
  congr 1 with x
  have hsub_x : ∀ i ∈ B, f i x = u true i x - u false i x :=
    fun i _ ↦ (max_zero_sub_max_neg_zero_eq_self (f i x)).symm
  rw [Finset.prod_congr rfl hsub_x, prod_sub_pos_neg_eq]
  exact Finset.sum_congr rfl fun U _ ↦ congrArg ((-1 : ℝ) ^ #U * ·) <|
    Finset.prod_congr rfl fun i _ ↦ by by_cases h : i ∉ U <;> simp [u, h]

/-- `L¹(P)` integrability of `∏ i ∈ s, ∫ x, f i x ∂N ω` under nonempty block `L¹(Λ)` bounds. -/
theorem IsPoissonRandomMeasure.integrable_prod_integral_finset [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {ι : Type*} (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Measurable (f i))
    (hint : ∀ B ⊆ s, B.Nonempty → Integrable (fun x ↦ ∏ i ∈ B, f i x) Λ) :
    Integrable (fun ω ↦ ∏ i ∈ s, ∫ x, f i x ∂N ω) P := by
  classical exact (integrable_and_integral_prod_signed hp s hf hint).1

/-- **Signed Bochner finite-index joint moment formula** over `s : Finset ι`. -/
theorem IsPoissonRandomMeasure.integral_prod_integral_finset [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Measurable (f i))
    (hint : ∀ B ⊆ s, B.Nonempty → Integrable (fun x ↦ ∏ i ∈ B, f i x) Λ) :
    ∫ ω, (∏ i ∈ s, ∫ x, f i x ∂N ω) ∂P =
      ∑ π : Finpartition s, ∏ B ∈ π.parts, ∫ x, (∏ i ∈ B, f i x) ∂Λ :=
  (integrable_and_integral_prod_signed hp s hf hint).2

/-- `L¹(P)` integrability of `∏ i : Fin k, ∫ x, f i x ∂N ω` under block `L¹(Λ)` bounds. -/
theorem IsPoissonRandomMeasure.integrable_prod_integral [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {k : ℕ} {f : Fin k → X → ℝ}
    (hf : ∀ i, Measurable (f i))
    (hint : ∀ B : Finset (Fin k), B.Nonempty → Integrable (fun x ↦ ∏ i ∈ B, f i x) Λ) :
    Integrable (fun ω ↦ ∏ i : Fin k, ∫ x, f i x ∂N ω) P :=
  hp.integrable_prod_integral_finset Finset.univ (fun i _ ↦ hf i) (fun B _ ↦ hint B)

/-- **Södergren's signed Bochner `k`-fold joint moment formula** under sigma-finite intensity. -/
theorem IsPoissonRandomMeasure.integral_prod_integral [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {k : ℕ} {f : Fin k → X → ℝ}
    (hf : ∀ i, Measurable (f i))
    (hint : ∀ B : Finset (Fin k), B.Nonempty → Integrable (fun x ↦ ∏ i ∈ B, f i x) Λ) :
    ∫ ω, (∏ i : Fin k, ∫ x, f i x ∂N ω) ∂P = partitionMomentSum Λ f :=
  hp.integral_prod_integral_finset Finset.univ (fun i _ ↦ hf i) (fun B _ ↦ hint B)

/-- `L¹(P)` integrability of `(∫ x, f x ∂N ω) ^ k` when `f ^ m ∈ L¹(Λ)` for `1 ≤ m ≤ k`. -/
theorem IsPoissonRandomMeasure.integrable_pow_integral [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {f : X → ℝ} (hf : Measurable f) {k : ℕ}
    (hint : ∀ m : ℕ, 1 ≤ m → m ≤ k → Integrable (fun x ↦ f x ^ m) Λ) :
    Integrable (fun ω ↦ (∫ x, f x ∂N ω) ^ k) P := by
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    hp.integrable_prod_integral (k := k) (f := fun _ ↦ f) (fun _ ↦ hf) fun B hB ↦ by
      simpa only [Finset.prod_const] using hint #B (Nat.succ_le_of_lt (Finset.card_pos.2 hB))
        ((Finset.card_le_univ B).trans_eq (Fintype.card_fin k))

/-- **Single-observable `k`-th moment formula** for signed Poisson linear functionals. -/
theorem IsPoissonRandomMeasure.integral_pow_integral [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {f : X → ℝ} (hf : Measurable f) {k : ℕ}
    (hint : ∀ m : ℕ, 1 ≤ m → m ≤ k → Integrable (fun x ↦ f x ^ m) Λ) :
    ∫ ω, (∫ x, f x ∂N ω) ^ k ∂P =
      ∑ P : Finpartition (Finset.univ : Finset (Fin k)), ∏ B ∈ P.parts, ∫ x, f x ^ #B ∂Λ := by
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, partitionMomentSum_def] using
    hp.integral_prod_integral (k := k) (f := fun _ ↦ f) (fun _ ↦ hf) fun B hB ↦ by
      simpa only [Finset.prod_const] using hint #B (Nat.succ_le_of_lt (Finset.card_pos.2 hB))
        ((Finset.card_le_univ B).trans_eq (Fintype.card_fin k))

private lemma integrable_prod_indicator_one {k : ℕ} {A : Fin k → Set X}
    (hA : ∀ i, MeasurableSet (A i)) (hfin : ∀ i, Λ (A i) < ∞)
    (B : Finset (Fin k)) (hB : B.Nonempty) :
    Integrable (fun x ↦ ∏ i ∈ B, (A i).indicator (1 : X → ℝ) x) Λ := by
  obtain ⟨i₀, hi₀⟩ := hB
  have hmeas : MeasurableSet (⋂ i ∈ B, A i) :=
    MeasurableSet.biInter B.countable_toSet fun i _ ↦ hA i
  have hlt : Λ (⋂ i ∈ B, A i) < ∞ := (measure_mono (biInter_subset_of_mem hi₀)).trans_lt (hfin i₀)
  simp_rw [prod_indicator_const_apply, one_pow]
  exact (integrableOn_const (hs := hlt.ne) (hC := by simp)).integrable_indicator hmeas

/-- `L¹(P)` integrability of finite-intensity set-count products `∏ i : Fin k, (N ω).real (A i)`. -/
theorem IsPoissonRandomMeasure.integrable_prod_measureReal [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {k : ℕ} {A : Fin k → Set X}
    (hA : ∀ i, MeasurableSet (A i)) (hfin : ∀ i, Λ (A i) < ∞) :
    Integrable (fun ω ↦ ∏ i : Fin k, (N ω).real (A i)) P := by
  simp_rw [fun i : Fin k ↦ fun ω : Ω ↦ (integral_indicator_one (μ := N ω) (hA i)).symm]
  exact hp.integrable_prod_integral (fun i ↦ measurable_one.indicator (hA i))
    (integrable_prod_indicator_one hA hfin)

/-- **Joint moment formula for finite-intensity set counts** `∏ i : Fin k, (N ω).real (A i)`. -/
theorem IsPoissonRandomMeasure.integral_prod_measureReal [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {k : ℕ} {A : Fin k → Set X}
    (hA : ∀ i, MeasurableSet (A i)) (hfin : ∀ i, Λ (A i) < ∞) :
    ∫ ω, (∏ i : Fin k, (N ω).real (A i)) ∂P =
      ∑ P : Finpartition (Finset.univ : Finset (Fin k)), ∏ B ∈ P.parts, Λ.real (⋂ i ∈ B, A i) := by
  simp_rw [fun i : Fin k ↦ fun ω : Ω ↦ (integral_indicator_one (μ := N ω) (hA i)).symm]
  rw [hp.integral_prod_integral (fun i ↦ measurable_one.indicator (hA i))
    (integrable_prod_indicator_one hA hfin), partitionMomentSum_def]
  refine Finset.sum_congr rfl fun P _ ↦ Finset.prod_congr rfl fun B _ ↦ ?_
  simp_rw [prod_indicator_const_apply, one_pow]
  exact integral_indicator_one (MeasurableSet.biInter B.countable_toSet fun i _ ↦ hA i)

end SignedJointMoments

/-! ### Ordered half-line interval reduction and third-moment skewness witness on `ℝ` -/

section OrderedIntervalsAndSkewness

private lemma sigmaFinite_ofReal_smul_restrict_Ici (r : ℝ) :
    SigmaFinite (ENNReal.ofReal r • (volume : Measure ℝ).restrict (Ici 0)) := by
  have heq : ENNReal.ofReal r • (volume : Measure ℝ).restrict (Ici 0) =
      (ENNReal.ofReal r).toNNReal • (volume : Measure ℝ).restrict (Ici 0) := by
    ext s _; simp [ENNReal.coe_toNNReal ENNReal.ofReal_ne_top]
  rw [heq]; infer_instance

private lemma measure_ofReal_smul_restrict_Ici_Icc (r v : ℝ) :
    (ENNReal.ofReal r • (volume : Measure ℝ).restrict (Ici 0)) (Icc 0 v) =
      ENNReal.ofReal r * ENNReal.ofReal v := by
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Icc,
    inter_eq_self_of_subset_left Icc_subset_Ici_self, Real.volume_Icc, sub_zero]

private lemma measureReal_ofReal_smul_restrict_Ici_Icc {r v : ℝ} (hr : 0 ≤ r) (hv : 0 ≤ v) :
    (ENNReal.ofReal r • (volume : Measure ℝ).restrict (Ici 0)).real (Icc 0 v) = r * v := by
  rw [measureReal_def, measure_ofReal_smul_restrict_Ici_Icc r v, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal hv]

private lemma biInter_Icc_eq_min' {k : ℕ} {V : Fin k → ℝ} (hV : Monotone V)
    {B : Finset (Fin k)} (hB : B.Nonempty) :
    (⋂ i ∈ B, Icc (0 : ℝ) (V i)) = Icc 0 (V (B.min' hB)) := by
  ext x; simp only [mem_iInter, mem_Icc]
  exact ⟨fun h ↦ h (B.min' hB) (B.min'_mem hB),
    fun ⟨hx0, hxmin⟩ i hi ↦ ⟨hx0, hxmin.trans (hV (B.min'_le i hi))⟩⟩

/-- **Ordered half-line interval joint moment reduction** on `[0, ∞)` at rate `r ≥ 0`. -/
theorem IsPoissonRandomMeasure.integral_prod_measureReal_Icc
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure ℝ}
    {r : ℝ} (hr : 0 ≤ r) {k : ℕ} {V : Fin k → ℝ} (hV0 : ∀ i, 0 ≤ V i) (hV : Monotone V)
    (hp : IsPoissonRandomMeasure P N (ENNReal.ofReal r • (volume : Measure ℝ).restrict (Ici 0))) :
    ∫ ω, (∏ i : Fin k, (N ω).real (Icc 0 (V i))) ∂P = intervalPartitionMomentSum r V := by
  let := sigmaFinite_ofReal_smul_restrict_Ici r
  have hfin (i : Fin k) :
      (ENNReal.ofReal r • (volume : Measure ℝ).restrict (Ici 0)) (Icc 0 (V i)) < ∞ := by
    rw [measure_ofReal_smul_restrict_Ici_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  rw [hp.integral_prod_measureReal (fun _ ↦ measurableSet_Icc) hfin,
    intervalPartitionMomentSum_def]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [← Finset.prod_attach π.parts]
  have hparts : ∀ B ∈ π.parts.attach,
      (ENNReal.ofReal r • (volume : Measure ℝ).restrict (Ici 0)).real (⋂ i ∈ B.1, Icc 0 (V i)) =
        r * V (B.1.min' (π.nonempty_of_mem_parts B.2)) := fun B _ ↦ by
    have hB := π.nonempty_of_mem_parts B.2
    rw [biInter_Icc_eq_min' hV hB, measureReal_ofReal_smul_restrict_Ici_Icc hr (hV0 _)]
  rw [Finset.prod_congr rfl hparts, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_attach]

/-- Ordered half-line interval reduction for `[NeZero k]` under `0 ≤ V 0` and `Monotone V`. -/
theorem IsPoissonRandomMeasure.integral_prod_measureReal_Icc_of_nonneg_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure ℝ}
    {r : ℝ} (hr : 0 ≤ r) {k : ℕ} [NeZero k] {V : Fin k → ℝ} (hV0 : 0 ≤ V 0) (hV : Monotone V)
    (hp : IsPoissonRandomMeasure P N (ENNReal.ofReal r • (volume : Measure ℝ).restrict (Ici 0))) :
    ∫ ω, (∏ i : Fin k, (N ω).real (Icc 0 (V i))) ∂P = intervalPartitionMomentSum r V :=
  hp.integral_prod_measureReal_Icc hr (fun i ↦ hV0.trans (hV (Fin.zero_le i))) hV

/-- Under unit-rate half-line `poissonLaw`, the third raw moment of `μ.real [0, 1]` equals `5`. -/
theorem integral_cube_measureReal_Icc_zero_one_poissonLaw :
    ∫ μ : Measure ℝ, (μ.real (Icc (0 : ℝ) 1)) ^ 3
      ∂((volume : Measure ℝ).restrict (Ici 0)).poissonLaw = 5 := by
  have hp : IsPoissonRandomMeasure (((volume : Measure ℝ).restrict (Ici 0)).poissonLaw) id
      (ENNReal.ofReal 1 • (volume : Measure ℝ).restrict (Ici 0)) := by
    simpa only [ENNReal.ofReal_one, one_smul] using
      isPoissonRandomMeasure_poissonLaw ((volume : Measure ℝ).restrict (Ici 0))
  have hmom := hp.integral_prod_measureReal_Icc_of_nonneg_zero (r := 1) zero_le_one (k := 3)
    (V := fun _ : Fin 3 ↦ (1 : ℝ)) zero_le_one monotone_const
  simpa [intervalPartitionMomentSum_def, Finpartition.card_finpartition_fin_three] using hmom

/-- Under unit-rate half-line `poissonLaw`, `∫ μ, (μ.real [0, 1] - 1) ^ 3` equals `1`. -/
theorem integral_sub_one_cube_measureReal_Icc_zero_one_poissonLaw :
    ∫ μ : Measure ℝ, (μ.real (Icc (0 : ℝ) 1) - 1) ^ 3
      ∂((volume : Measure ℝ).restrict (Ici 0)).poissonLaw = 1 := by
  let Λ : Measure ℝ := (volume : Measure ℝ).restrict (Ici 0)
  let P : Measure (Measure ℝ) := Λ.poissonLaw
  have hp : IsPoissonRandomMeasure P id Λ := isPoissonRandomMeasure_poissonLaw Λ
  let := hp.isProbabilityMeasure
  have hp1 : IsPoissonRandomMeasure P id (ENNReal.ofReal 1 • Λ) := by
    simpa only [ENNReal.ofReal_one, one_smul] using hp
  have hfin : Λ (Icc (0 : ℝ) 1) < ∞ := by
    rw [Measure.restrict_apply measurableSet_Icc,
      inter_eq_self_of_subset_left Icc_subset_Ici_self, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  let Xc : Measure ℝ → ℝ := fun μ ↦ μ.real (Icc (0 : ℝ) 1)
  have hX_pow (m : ℕ) : Integrable (fun μ ↦ Xc μ ^ m) P := by
    simpa only [Xc, id_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      hp.integrable_prod_measureReal (k := m) (A := fun _ ↦ Icc 0 1)
        (fun _ ↦ measurableSet_Icc) (fun _ ↦ hfin)
  have hX1 : Integrable Xc P := by simpa only [pow_one] using hX_pow 1
  have hm1 : ∫ μ, Xc μ ∂P = 1 := by
    have h := hp1.integral_prod_measureReal_Icc_of_nonneg_zero zero_le_one (k := 1)
      (V := fun _ : Fin 1 ↦ (1 : ℝ)) zero_le_one monotone_const
    rw [intervalPartitionMomentSum_one, mul_one] at h
    simpa only [Xc, id_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton] using h
  have hm2 : ∫ μ, Xc μ ^ 2 ∂P = 2 := by
    have h := hp1.integral_prod_measureReal_Icc_of_nonneg_zero zero_le_one (k := 2)
      (V := fun _ : Fin 2 ↦ (1 : ℝ)) zero_le_one monotone_const
    rw [intervalPartitionMomentSum_two] at h; norm_num at h
    simpa only [Xc, id_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  have hi1 : Integrable (fun μ ↦ Xc μ ^ 3 - 3 * Xc μ ^ 2) P :=
    (hX_pow 3).sub ((hX_pow 2).const_mul 3)
  have hi2 : Integrable (fun μ ↦ Xc μ ^ 3 - 3 * Xc μ ^ 2 + 3 * Xc μ) P :=
    hi1.add (hX1.const_mul 3)
  simp_rw [show ∀ μ : Measure ℝ, (μ.real (Icc (0 : ℝ) 1) - 1) ^ 3 =
      ((Xc μ ^ 3 - 3 * Xc μ ^ 2) + 3 * Xc μ) - 1 from fun _ ↦ by ring]
  change ∫ μ, (((Xc μ ^ 3 - 3 * Xc μ ^ 2) + 3 * Xc μ) - 1) ∂P = 1
  rw [integral_sub hi2 (integrable_const 1), integral_add hi1 (hX1.const_mul 3),
    integral_sub (hX_pow 3) ((hX_pow 2).const_mul 3), integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul,
    integral_cube_measureReal_Icc_zero_one_poissonLaw, hm2, hm1]; norm_num

/-- Positive skewness witness on `ℝ`: `E[(N([0, 1]) - 1)³] > 0` under unit-rate Poisson law. -/
theorem integral_sub_one_cube_measureReal_Icc_zero_one_poissonLaw_pos :
    0 < ∫ μ : Measure ℝ, (μ.real (Icc (0 : ℝ) 1) - 1) ^ 3
      ∂((volume : Measure ℝ).restrict (Ici 0)).poissonLaw := by
  rw [integral_sub_one_cube_measureReal_Icc_zero_one_poissonLaw]; exact zero_lt_one

end OrderedIntervalsAndSkewness

end TauCeti.Probability
