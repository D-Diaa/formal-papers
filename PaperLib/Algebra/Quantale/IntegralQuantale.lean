module

public import Mathlib.Algebra.Order.Monoid.Unbundled.TypeTags
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Data.Fintype.Order
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Topology.Sets.Opens

import Mathlib.Order.Zorn
import Mathlib.Tactic.TFAE

/-!
# Commutative Integral Quantales and Quantale Modules

Order-theoretic foundation for commutative integral quantales and quantale modules over complete
join-semilattices without requiring a bottom element (`⊥`). All infinitary joins use nonempty
subsets (`s.Nonempty`) or nonempty index types (`[Nonempty ι]`).

## Main declarations

- **Complete semilattices**: `Order.CompleteSemilattice`,
  `Order.sSup_le_iff_of_nonempty`, `Order.isLUB_sSup_of_nonempty`, `Order.sSup_eq_of_isLUB`,
  `Order.sSup_le_sSup_of_nonempty`, `Order.sSup_singleton`, `Order.sSup_pair`,
  `Order.sSup_insert_of_nonempty`, `Order.le_iSup_of_nonempty`, `Order.iSup_le_of_nonempty`,
  `Order.iSup_le_iff_of_nonempty`, `Order.sSup_union_of_nonempty`,
  `Order.sSup_biUnion_of_nonempty`, `Order.sSup_iUnion_of_nonempty`.
- **Compactness, algebraicity, Noetherianity**: `Order.IsCompactSemilatticeElement`,
  `Order.IsCompactSemilatticeElement.sup`, `Order.IsCompactSemilattice`,
  `Order.IsAlgebraicSemilattice`, `Order.IsAlgebraicSemilattice.sSup_le_eq`,
  `Order.IsNoetherianSemilattice`, `Order.exists_finset_sup'_isLUB_of_wellFoundedGT`,
  `Order.IsNoetherianSemilattice.toCompleteSemilattice`, `Order.isNoetherianSemilattice_tfae`,
  `Order.isCompactSemilatticeElement_iff_isCompactElement`,
  `Order.isAlgebraicSemilattice_iff_isCompactlyGenerated`.
- **Prequantales, quantales, modules**: `Order.Prequantale`, `Order.IntegralQuantale`,
  `Order.IntegralQuantale.instLattice`, `Order.mul_le_mul_of_le`, `Order.pow_le_self`,
  `Order.pow_anti`, `Order.sSup_mul_distrib`, `Order.isIdempotent_iff_mul_eq_inf`,
  `Order.comaximal_mul`, `Order.comaximal_pow`, `Order.comaximal_finset_pow`,
  `Order.sup_pow_add_le`, `Order.sup'_pow_eq_top`, `Order.QuantalePremodule`,
  `Order.QuantaleModule`, `Order.QuantaleModule.self`, `Order.QuantaleHom`,
  `Order.QuantaleModuleHom`, `Order.QuantaleModule.comap`.
- **Spectra and witnesses**: `Order.IsPrimeElement`, `Order.IsMaximalElement`,
  `Order.exists_isMaximalElement_le`, `Order.IsReducedQuantale`, `Order.IsPrecoherentQuantale`,
  `Order.IsCoherentQuantale`, `Order.IsPrecoherentModule`, and instances for
  `TopologicalSpace.Opens`, `Ideal`, `Submodule`, `Bool`, and `Multiplicative ℕᵒᵈ`.
-/

@[expose] public section

open Set

namespace Order

/-! ### Complete Join-Semilattices -/

/-- A complete join-semilattice without a required bottom element. -/
class CompleteSemilattice (L : Type*) extends SemilatticeSup L, SupSet L where
  /-- Every member of a subset is bounded above by its supremum. -/
  le_sSup_of_mem : ∀ {s : Set L} {a : L}, a ∈ s → a ≤ sSup s
  /-- The supremum of a nonempty subset is bounded above by any common upper bound. -/
  sSup_le_of_nonempty : ∀ {s : Set L} {a : L}, s.Nonempty → (∀ b ∈ s, b ≤ a) → sSup s ≤ a

export CompleteSemilattice (le_sSup_of_mem sSup_le_of_nonempty)

/-- Every `CompleteLattice` is an `Order.CompleteSemilattice`. -/
instance (priority := 100) CompleteLattice.toCompleteSemilattice (L : Type*) [CompleteLattice L] :
    CompleteSemilattice L where
  le_sSup_of_mem ha := le_sSup ha; sSup_le_of_nonempty _ h := sSup_le h

section CompleteSemilatticeAPI
variable {L : Type*} [CompleteSemilattice L]

/-- For a nonempty subset `s`, `sSup s ≤ a` iff every element of `s` lies below `a`. -/
theorem sSup_le_iff_of_nonempty {s : Set L} {a : L} (hs : s.Nonempty) :
    sSup s ≤ a ↔ ∀ b ∈ s, b ≤ a :=
  ⟨fun h _ hb ↦ (le_sSup_of_mem hb).trans h, fun h ↦ sSup_le_of_nonempty hs h⟩

/-- The supremum `sSup s` of a nonempty subset `s` is a least upper bound of `s`. -/
theorem isLUB_sSup_of_nonempty {s : Set L} (hs : s.Nonempty) : IsLUB s (sSup s) :=
  ⟨fun _ ha ↦ le_sSup_of_mem ha, fun _ h ↦ sSup_le_of_nonempty hs h⟩

/-- Any least upper bound of a nonempty subset `s` equals `sSup s`. -/
theorem sSup_eq_of_isLUB {s : Set L} {a : L} (hs : s.Nonempty) (h : IsLUB s a) : sSup s = a :=
  (isLUB_sSup_of_nonempty hs).unique h

/-- Monotonicity of `sSup` on nonempty subsets. -/
theorem sSup_le_sSup_of_nonempty {s t : Set L} (hs : s.Nonempty) (hst : s ⊆ t) :
    sSup s ≤ sSup t := sSup_le_of_nonempty hs fun _ hb ↦ le_sSup_of_mem (hst hb)

/-- The supremum of a singleton `{a}` is `a`. -/
@[simp, grind =] theorem sSup_singleton (a : L) : sSup ({a} : Set L) = a :=
  le_antisymm (sSup_le_of_nonempty (singleton_nonempty a) fun _ hb ↦ (mem_singleton_iff.mp hb).le)
    (le_sSup_of_mem (mem_singleton a))

/-- The supremum of a pair `{a, b}` is `a ⊔ b`. -/
@[simp, grind =] theorem sSup_pair (a b : L) : sSup ({a, b} : Set L) = a ⊔ b :=
  le_antisymm (sSup_le_of_nonempty (insert_nonempty a {b}) (by rintro x (rfl | rfl) <;> simp))
    (sup_le (le_sSup_of_mem (mem_insert a {b})) (le_sSup_of_mem (mem_insert_of_mem a rfl)))

/-- Inserting `a` into a nonempty subset `s` yields join `a ⊔ sSup s`. -/
theorem sSup_insert_of_nonempty (a : L) {s : Set L} (hs : s.Nonempty) :
    sSup (insert a s) = a ⊔ sSup s :=
  le_antisymm (sSup_le_of_nonempty (insert_nonempty a s) (by
      rintro x (rfl | hx) <;> [exact le_sup_left; exact le_sup_of_le_right (le_sSup_of_mem hx)]))
    (sup_le (le_sSup_of_mem (mem_insert a s)) (sSup_le_sSup_of_nonempty hs (subset_insert a s)))

/-- Every value of an indexed family is bounded above by its indexed supremum. -/
theorem le_iSup_of_nonempty {ι : Sort*} (f : ι → L) (i : ι) : f i ≤ ⨆ j, f j :=
  le_sSup_of_mem ⟨i, rfl⟩

/-- The indexed supremum of a nonempty family is bounded above by any common upper bound. -/
theorem iSup_le_of_nonempty {ι : Sort*} [Nonempty ι] {f : ι → L} {a : L} (h : ∀ i, f i ≤ a) :
    (⨆ i, f i) ≤ a := sSup_le_of_nonempty (range_nonempty f) (by rintro _ ⟨i, rfl⟩; exact h i)

/-- Characterization of upper bounds of a nonempty indexed supremum. -/
@[simp] theorem iSup_le_iff_of_nonempty {ι : Sort*} [Nonempty ι] {f : ι → L} {a : L} :
    (⨆ i, f i) ≤ a ↔ ∀ i, f i ≤ a :=
  ⟨fun h i ↦ (le_iSup_of_nonempty f i).trans h, iSup_le_of_nonempty⟩

/-- Join of a union of two nonempty subsets. -/
theorem sSup_union_of_nonempty {s t : Set L} (hs : s.Nonempty) (ht : t.Nonempty) :
    sSup (s ∪ t) = sSup s ⊔ sSup t :=
  le_antisymm (sSup_le_of_nonempty hs.inl (by
      rintro x (hx | hx)
      · exact le_sup_of_le_left (le_sSup_of_mem hx)
      · exact le_sup_of_le_right (le_sSup_of_mem hx)))
    (sup_le (sSup_le_sSup_of_nonempty hs subset_union_left)
      (sSup_le_sSup_of_nonempty ht subset_union_right))

/-- Associativity of nonempty suprema over a nonempty family of nonempty sets. -/
theorem sSup_biUnion_of_nonempty {α : Type*} {s : Set α} {f : α → Set L}
    (hs : s.Nonempty) (hf : ∀ a ∈ s, (f a).Nonempty) :
    sSup (⋃ a ∈ s, f a) = sSup ((fun a ↦ sSup (f a)) '' s) := by
  obtain ⟨a₀, ha₀⟩ := hs; obtain ⟨x₀, hx₀⟩ := hf a₀ ha₀
  refine le_antisymm (sSup_le_of_nonempty ⟨x₀, mem_biUnion ha₀ hx₀⟩ ?_)
    (sSup_le_of_nonempty ⟨_, ⟨a₀, ha₀, rfl⟩⟩ fun _ ⟨a, ha, h⟩ ↦
      h ▸ sSup_le_sSup_of_nonempty (hf a ha) (subset_biUnion_of_mem ha))
  rintro x hx; rw [mem_iUnion₂] at hx; obtain ⟨a, ha, hxa⟩ := hx
  exact (le_sSup_of_mem hxa).trans (le_sSup_of_mem ⟨a, ha, rfl⟩)

/-- Indexed associativity of suprema over a nonempty index type of nonempty sets. -/
theorem sSup_iUnion_of_nonempty {ι : Sort*} [Nonempty ι] {f : ι → Set L}
    (hf : ∀ i, (f i).Nonempty) : sSup (⋃ i, f i) = ⨆ i, sSup (f i) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›; obtain ⟨x₀, hx₀⟩ := hf i₀
  refine le_antisymm (sSup_le_of_nonempty ⟨x₀, mem_iUnion.mpr ⟨i₀, hx₀⟩⟩ ?_)
    (iSup_le_of_nonempty fun i ↦ sSup_le_sSup_of_nonempty (hf i) (subset_iUnion f i))
  rintro x hx; obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
  exact (le_sSup_of_mem hxi).trans (le_iSup_of_nonempty (fun j ↦ sSup (f j)) i)
end CompleteSemilatticeAPI

/-! ### Compactness, Algebraicity, and Noetherian Semilattices -/

/-- An element `k` of a complete semilattice is *compact* if whenever `k ≤ sSup s` for nonempty
`s`, some nonempty finite subset `t ⊆ s` has join bounding `k` above. -/
def IsCompactSemilatticeElement {L : Type*} [CompleteSemilattice L] (k : L) : Prop :=
  ∀ ⦃s : Set L⦄, s.Nonempty → k ≤ sSup s →
    ∃ (t : Finset L) (ht : t.Nonempty), (t : Set L) ⊆ s ∧ k ≤ t.sup' ht id

/-- Definitional unfolding equation for `Order.IsCompactSemilatticeElement`. -/
theorem isCompactSemilatticeElement_def {L : Type*} [CompleteSemilattice L] (k : L) :
    IsCompactSemilatticeElement k = (∀ ⦃s : Set L⦄, s.Nonempty → k ≤ sSup s →
      ∃ (t : Finset L) (ht : t.Nonempty), (t : Set L) ⊆ s ∧ k ≤ t.sup' ht id) := rfl

/-- Logical unfolding characterization of `Order.IsCompactSemilatticeElement`. -/
@[simp, grind =] theorem isCompactSemilatticeElement_iff {L : Type*} [CompleteSemilattice L]
    {k : L} : IsCompactSemilatticeElement k ↔ ∀ ⦃s : Set L⦄, s.Nonempty → k ≤ sSup s →
      ∃ (t : Finset L) (ht : t.Nonempty), (t : Set L) ⊆ s ∧ k ≤ t.sup' ht id := Iff.rfl

/-- Binary joins of compact elements in a complete semilattice are compact. -/
theorem IsCompactSemilatticeElement.sup {L : Type*} [CompleteSemilattice L] {a b : L}
    (ha : IsCompactSemilatticeElement a) (hb : IsCompactSemilatticeElement b) :
    IsCompactSemilatticeElement (a ⊔ b) := by
  classical
  intro s hs hab
  obtain ⟨ta, hta, htas, ha_le⟩ := ha hs (le_sup_left.trans hab)
  obtain ⟨tb, htb, htbs, hb_le⟩ := hb hs (le_sup_right.trans hab)
  refine ⟨ta ∪ tb, hta.mono Finset.subset_union_left,
    by simpa [Finset.coe_union] using union_subset htas htbs, sup_le ?_ ?_⟩
  · exact ha_le.trans (Finset.sup'_mono (f := id) Finset.subset_union_left hta)
  · exact hb_le.trans (Finset.sup'_mono (f := id) Finset.subset_union_right htb)

/-- A complete semilattice `L` with top element `⊤` is *compact* if `⊤` is a compact element. -/
class IsCompactSemilattice (L : Type*) [CompleteSemilattice L] [OrderTop L] : Prop where
  /-- The top element `⊤` is compact in `L`. -/
  isCompactSemilatticeElement_top : IsCompactSemilatticeElement (⊤ : L)

/-- Logical unfolding characterization of `Order.IsCompactSemilattice`. -/
@[simp, grind =] theorem isCompactSemilattice_iff (L : Type*) [CompleteSemilattice L]
    [OrderTop L] : IsCompactSemilattice L ↔ IsCompactSemilatticeElement (⊤ : L) :=
  ⟨fun h ↦ h.isCompactSemilatticeElement_top, fun h ↦ ⟨h⟩⟩

/-- A complete semilattice `L` is *algebraic* if every element is a nonempty join of compact
elements. -/
class IsAlgebraicSemilattice (L : Type*) [CompleteSemilattice L] : Prop where
  /-- Every element is the join of a nonempty set of compact elements. -/
  exists_sSup_eq :
    ∀ a : L, ∃ s : Set L, s.Nonempty ∧ (∀ x ∈ s, IsCompactSemilatticeElement x) ∧ sSup s = a

/-- Logical unfolding characterization of `Order.IsAlgebraicSemilattice`. -/
@[simp, grind =] theorem isAlgebraicSemilattice_iff (L : Type*) [CompleteSemilattice L] :
    IsAlgebraicSemilattice L ↔ ∀ a : L, ∃ s : Set L,
      s.Nonempty ∧ (∀ x ∈ s, IsCompactSemilatticeElement x) ∧ sSup s = a :=
  ⟨fun h ↦ h.exists_sSup_eq, fun h ↦ ⟨h⟩⟩

/-- In an algebraic complete semilattice, the set of compact elements below `a` is nonempty and
has join `a`. -/
theorem IsAlgebraicSemilattice.sSup_le_eq {L : Type*} [CompleteSemilattice L]
    [IsAlgebraicSemilattice L] (a : L) :
    {c : L | IsCompactSemilatticeElement c ∧ c ≤ a}.Nonempty ∧
      sSup {c : L | IsCompactSemilatticeElement c ∧ c ≤ a} = a := by
  obtain ⟨s, ⟨x₀, hx₀⟩, hc, rfl⟩ := IsAlgebraicSemilattice.exists_sSup_eq a
  have hsub : s ⊆ {c : L | IsCompactSemilatticeElement c ∧ c ≤ sSup s} :=
    fun x hx ↦ ⟨hc x hx, le_sSup_of_mem hx⟩
  have hne : {c : L | IsCompactSemilatticeElement c ∧ c ≤ sSup s}.Nonempty := ⟨x₀, hsub hx₀⟩
  exact ⟨hne, le_antisymm (sSup_le_of_nonempty hne fun _ h ↦ h.2)
    (sSup_le_sSup_of_nonempty ⟨x₀, hx₀⟩ hsub)⟩

/-- A join-semilattice `L` is *Noetherian* if it satisfies the ascending chain condition. -/
class IsNoetherianSemilattice (L : Type*) [SemilatticeSup L] : Prop where
  /-- The strict order `>` is well-founded. -/
  out : WellFoundedGT L

/-- Every Noetherian join-semilattice satisfies `WellFoundedGT`. -/
instance (priority := 100) IsNoetherianSemilattice.toWellFoundedGT
    (L : Type*) [SemilatticeSup L] [h : IsNoetherianSemilattice L] : WellFoundedGT L := h.out

/-- Logical unfolding characterization of `Order.IsNoetherianSemilattice`. -/
@[simp, grind =] theorem isNoetherianSemilattice_iff (L : Type*) [SemilatticeSup L] :
    IsNoetherianSemilattice L ↔ WellFoundedGT L := ⟨fun h ↦ h.out, fun h ↦ ⟨h⟩⟩

/-- In a Noetherian join-semilattice, every nonempty subset has a nonempty finite subset whose join
is a least upper bound. -/
theorem exists_finset_sup'_isLUB_of_wellFoundedGT {L : Type*} [SemilatticeSup L] [WellFoundedGT L]
    {s : Set L} (hs : s.Nonempty) :
    ∃ (t : Finset L) (ht : t.Nonempty), (t : Set L) ⊆ s ∧ IsLUB s (t.sup' ht id) := by
  classical
  obtain ⟨a, ha⟩ := hs
  obtain ⟨m, ⟨t, ht, hts, rfl⟩, hmax⟩ := wellFounded_gt.has_min
    {x : L | ∃ (t : Finset L) (ht : t.Nonempty), (t : Set L) ⊆ s ∧ x = t.sup' ht id}
    ⟨a, {a}, Finset.singleton_nonempty a, by simp [ha], rfl⟩
  refine ⟨t, ht, hts, fun y hy ↦ ?_, fun u hu ↦ Finset.sup'_le ht id fun z hz ↦ hu (hts hz)⟩
  rw [eq_of_le_of_not_lt (Finset.sup'_mono (f := id) (Finset.subset_insert y t) ht)
    (hmax _ ⟨insert y t, Finset.insert_nonempty y t, by simpa using insert_subset_iff.mpr ⟨hy, hts⟩,
      rfl⟩)]
  exact Finset.le_sup' id (Finset.mem_insert_self y t)

/-- Every nonempty Noetherian join-semilattice forms a complete semilattice. -/
@[instance_reducible] noncomputable def IsNoetherianSemilattice.toCompleteSemilattice
    (L : Type*) [SemilatticeSup L] [Nonempty L] [IsNoetherianSemilattice L] :
    CompleteSemilattice L := by
  classical
  let h := @exists_finset_sup'_isLUB_of_wellFoundedGT L _ _
  exact
    { sSup := fun s ↦ if hs : s.Nonempty then (h hs).choose.sup' (h hs).choose_spec.choose id
        else Classical.arbitrary L,
      le_sSup_of_mem := fun {s a} ha ↦ by
        have hs : s.Nonempty := ⟨a, ha⟩; simp only [hs, ↓reduceDIte]
        exact (h hs).choose_spec.choose_spec.2.1 ha,
      sSup_le_of_nonempty := fun {s a} hs hle ↦ by
        simp only [hs, ↓reduceDIte]; exact (h hs).choose_spec.choose_spec.2.2 hle }

private lemma supClosed_finsetSup'_mem {L : Type*} [SemilatticeSup L] {s : Set L}
    (hsc : SupClosed s) {t : Finset L} (ht : t.Nonempty) (hts : (t : Set L) ⊆ s) :
    t.sup' ht id ∈ s :=
  Finset.sup'_induction ht id (fun _ hx _ hy ↦ hsc hx hy) fun _ hz ↦ hts hz

/-- Equivalence of Noetherianity, nonempty finite-join attainment, nonempty sup-closedness,
and universal element compactness in a complete semilattice. -/
theorem isNoetherianSemilattice_tfae (L : Type*) [CompleteSemilattice L] :
    List.TFAE [IsNoetherianSemilattice L, ∀ s : Set L, s.Nonempty →
      ∃ (t : Finset L) (ht : t.Nonempty), (t : Set L) ⊆ s ∧ sSup s = t.sup' ht id,
      ∀ s : Set L, s.Nonempty → SupClosed s → sSup s ∈ s,
      ∀ k : L, IsCompactSemilatticeElement k] := by
  tfae_have 1 → 2 := fun h1 s hs ↦ by
    let _ := h1; obtain ⟨t, ht, hts, hlub⟩ := exists_finset_sup'_isLUB_of_wellFoundedGT hs
    exact ⟨t, ht, hts, sSup_eq_of_isLUB hs hlub⟩
  tfae_have 2 → 3 := fun hfin s hs hsc ↦
    let ⟨t, ht, hts, heq⟩ := hfin s hs; heq ▸ supClosed_finsetSup'_mem hsc ht hts
  tfae_have 3 → 1 := fun hsc ↦ by
    rw [isNoetherianSemilattice_iff, wellFoundedGT_iff_monotone_chain_condition']; intro a
    obtain ⟨n, hn⟩ := hsc (range a) (range_nonempty a) (by
      rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩; rcases le_total m n with h | h <;>
        [exact ⟨n, (sup_eq_right.mpr (a.monotone h)).symm⟩;
         exact ⟨m, (sup_eq_left.mpr (a.monotone h)).symm⟩])
    exact ⟨n, fun m _ ↦ not_lt_of_ge (hn ▸ le_sSup_of_mem ⟨m, rfl⟩)⟩
  tfae_have 2 → 4 := fun hfin k s hs hk ↦
    let ⟨t, ht, hts, heq⟩ := hfin s hs; ⟨t, ht, hts, hk.trans_eq heq⟩
  tfae_have 4 → 2 := fun hcomp s hs ↦
    let ⟨t, ht, hts, hle⟩ := hcomp (sSup s) hs le_rfl
    ⟨t, ht, hts, le_antisymm hle (Finset.sup'_le ht id fun x hx ↦ le_sSup_of_mem (hts hx))⟩
  tfae_finish

/-- Every element of a Noetherian complete semilattice is compact. -/
theorem IsNoetherianSemilattice.isCompactSemilatticeElement {L : Type*} [CompleteSemilattice L]
    [IsNoetherianSemilattice L] (k : L) : IsCompactSemilatticeElement k :=
  fun _ hs hk ↦ let ⟨t, ht, hts, hlub⟩ := exists_finset_sup'_isLUB_of_wellFoundedGT hs
    ⟨t, ht, hts, hk.trans_eq (sSup_eq_of_isLUB hs hlub)⟩

/-- Every Noetherian complete semilattice is algebraic. -/
instance (priority := 100) IsNoetherianSemilattice.isAlgebraicSemilattice
    (L : Type*) [CompleteSemilattice L] [IsNoetherianSemilattice L] :
    IsAlgebraicSemilattice L :=
  ⟨fun a ↦ ⟨{a}, singleton_nonempty a, fun _ hx ↦ (mem_singleton_iff.mp hx) ▸
    IsNoetherianSemilattice.isCompactSemilatticeElement a, sSup_singleton a⟩⟩

/-- Every Noetherian complete semilattice with top is compact. -/
instance (priority := 100) IsNoetherianSemilattice.isCompactSemilattice
    (L : Type*) [CompleteSemilattice L] [OrderTop L] [IsNoetherianSemilattice L] :
    IsCompactSemilattice L :=
  ⟨IsNoetherianSemilattice.isCompactSemilatticeElement (⊤ : L)⟩

/-- In a complete lattice, `Order.IsCompactSemilatticeElement` agrees with `IsCompactElement`. -/
theorem isCompactSemilatticeElement_iff_isCompactElement {L : Type*} [CompleteLattice L] {k : L} :
    IsCompactSemilatticeElement k ↔ IsCompactElement k := by
  rw [isCompactElement_iff_exists_le_sSup_of_le_sSup]
  refine ⟨fun hk s hle ↦ ?_, fun hk s hs hle ↦ ?_⟩
  · rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨∅, Finset.coe_empty.subset, by simpa using hle⟩
    · obtain ⟨t, ht, hts, hkt⟩ := hk hs hle; exact ⟨t, hts, hkt.trans_eq (Finset.sup'_eq_sup ht id)⟩
  · obtain ⟨t, hts, hkt⟩ := hk s hle; rcases t.eq_empty_or_nonempty with rfl | ht
    · obtain ⟨a, ha⟩ := hs
      exact ⟨{a}, Finset.singleton_nonempty a, by simp [ha], by simpa using hkt.trans bot_le⟩
    · exact ⟨t, ht, hts, hkt.trans_eq (Finset.sup'_eq_sup ht id).symm⟩

/-- In a complete lattice, `Order.IsAlgebraicSemilattice` agrees with `IsCompactlyGenerated`. -/
theorem isAlgebraicSemilattice_iff_isCompactlyGenerated (L : Type*) [CompleteLattice L] :
    IsAlgebraicSemilattice L ↔ IsCompactlyGenerated L := by
  refine ⟨fun h ↦ ⟨fun a ↦ ?_⟩, fun h ↦ ⟨fun a ↦ ?_⟩⟩
  · obtain ⟨s, _, hc, hs⟩ := h.exists_sSup_eq a
    exact ⟨s, fun x hx ↦ isCompactSemilatticeElement_iff_isCompactElement.mp (hc x hx),
      hs ▸ isLUB_sSup s⟩
  · obtain ⟨s, hc, hl⟩ := h.exists_isLUB a
    refine ⟨insert ⊥ s, insert_nonempty ⊥ s, ?_, by rw [sSup_insert, bot_sup_eq, hl.sSup_eq]⟩
    rintro x (rfl | hx)
    · exact isCompactSemilatticeElement_iff_isCompactElement.mpr IsCompactElement.bot
    · exact isCompactSemilatticeElement_iff_isCompactElement.mpr (hc x hx)

/-! ### Prequantales and Commutative Integral Quantales -/

/-- A commutative integral prequantale: a join-semilattice with top and commutative monoid with
`1 = ⊤` distributing over binary joins. -/
class Prequantale (Q : Type*) extends SemilatticeSup Q, CommMonoid Q, OrderTop Q where
  /-- The multiplicative identity equals the top element. -/
  one_eq_top : (1 : Q) = ⊤
  /-- Multiplication distributes over binary joins. -/
  mul_sup_distrib : ∀ a b c : Q, a * (b ⊔ c) = a * b ⊔ a * c

/-- A commutative integral quantale without a required bottom element: a complete join-semilattice
and commutative monoid with `1 = ⊤` distributing over nonempty joins. -/
class IntegralQuantale (Q : Type*) extends CompleteSemilattice Q, CommMonoid Q, OrderTop Q where
  /-- The multiplicative identity equals the top element. -/
  one_eq_top : (1 : Q) = ⊤
  /-- Multiplication distributes over nonempty suprema. -/
  mul_sSup_distrib : ∀ (a : Q) {s : Set Q}, s.Nonempty → a * sSup s = sSup ((fun b ↦ a * b) '' s)

/-- Every `Order.IntegralQuantale` is an `Order.Prequantale`. -/
instance (priority := 100) IntegralQuantale.toPrequantale (Q : Type*) [IntegralQuantale Q] :
    Prequantale Q where
  one_eq_top := IntegralQuantale.one_eq_top
  mul_sup_distrib a b c := by
    have h := IntegralQuantale.mul_sSup_distrib a (insert_nonempty b {c})
    simpa [sSup_pair, image_pair] using h

section PrequantaleAPI
variable {Q : Type*} [Prequantale Q]

/-- In a prequantale, `1 = ⊤`. -/
@[simp, grind =] theorem one_eq_top : (1 : Q) = ⊤ := Prequantale.one_eq_top

/-- In a prequantale, `a * ⊤ = a`. -/
@[simp, grind =] theorem mul_top (a : Q) : a * ⊤ = a := by rw [← one_eq_top, mul_one]

/-- In a prequantale, `⊤ * a = a`. -/
@[simp, grind =] theorem top_mul (a : Q) : ⊤ * a = a := by rw [← one_eq_top, one_mul]

/-- Right distributivity of multiplication over binary joins in a prequantale. -/
theorem sup_mul_distrib (a b c : Q) : (a ⊔ b) * c = a * c ⊔ b * c := by
  rw [mul_comm, Prequantale.mul_sup_distrib, mul_comm c a, mul_comm c b]

/-- Bimonotonicity of multiplication in a prequantale. -/
theorem mul_le_mul_of_le {a b c d : Q} (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d :=
  (by rw [← sup_eq_right.mpr hab, sup_mul_distrib]; exact le_sup_left : a * c ≤ b * c).trans
    (by rw [← sup_eq_right.mpr hcd, Prequantale.mul_sup_distrib]; exact le_sup_left)

/-- In a prequantale, `a * b ≤ a`. -/
theorem mul_le_left (a b : Q) : a * b ≤ a := (mul_le_mul_of_le le_rfl le_top).trans_eq (mul_top a)

/-- In a prequantale, `a * b ≤ b`. -/
theorem mul_le_right (a b : Q) : a * b ≤ b := (mul_le_mul_of_le le_top le_rfl).trans_eq (top_mul b)

/-- Positive powers of `a` lie below `a`. -/
theorem pow_le_self (a : Q) {n : ℕ} (hn : 0 < n) : a ^ n ≤ a := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k => rw [pow_succ]; exact mul_le_right _ _

/-- Powers are antitone in the exponent: if `m ≤ n`, then `a ^ n ≤ a ^ m`. -/
theorem pow_anti (a : Q) {m n : ℕ} (h : m ≤ n) : a ^ n ≤ a ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h; rw [pow_add]; exact mul_le_left _ _

/-- Comaximality is preserved under multiplication: `a ⊔ b = ⊤ → a ⊔ c = ⊤ → a ⊔ b * c = ⊤`. -/
theorem comaximal_mul {a b c : Q} (hab : a ⊔ b = ⊤) (hac : a ⊔ c = ⊤) : a ⊔ b * c = ⊤ :=
  top_unique <| (by rw [hab, hac, top_mul] : (⊤ : Q) = (a ⊔ b) * (a ⊔ c)).trans_le <| by
    rw [sup_mul_distrib, Prequantale.mul_sup_distrib, Prequantale.mul_sup_distrib]
    exact sup_le (sup_le (le_sup_of_le_left (mul_le_left _ _))
      (le_sup_of_le_left (mul_le_left _ _)))
      (sup_le (le_sup_of_le_left (mul_le_right _ _)) le_sup_right)

/-- Comaximality is preserved under arbitrary natural-number powers. -/
theorem comaximal_pow {a b : Q} (hab : a ⊔ b = ⊤) (m n : ℕ) : a ^ m ⊔ b ^ n = ⊤ := by
  have h1 : ∀ k : ℕ, a ⊔ b ^ k = ⊤ := fun k ↦ Nat.rec (by simp)
    (fun k ih ↦ by rw [pow_succ]; exact comaximal_mul ih hab) k
  have h2 : ∀ k : ℕ, b ^ n ⊔ a ^ k = ⊤ := fun k ↦ Nat.rec (by simp)
    (fun k ih ↦ by rw [pow_succ]; exact comaximal_mul ih (sup_comm a (b ^ n) ▸ h1 n)) k
  exact sup_comm (b ^ n) (a ^ m) ▸ h2 m

/-- If `a` is comaximal with every `b i` (`i ∈ s`), then `a ⊔ ∏ i ∈ s, b i ^ k i = ⊤`. -/
theorem comaximal_finset_pow {ι : Type*} (s : Finset ι) {a : Q} {b : ι → Q}
    (h : ∀ i ∈ s, a ⊔ b i = ⊤) (k : ι → ℕ) : a ⊔ ∏ i ∈ s, b i ^ k i = ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact comaximal_mul (by simpa using comaximal_pow (h i (Finset.mem_insert_self i s)) 1 (k i))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- In a prequantale, `(a ⊔ b) ^ (m + n) ≤ a ^ m ⊔ b ^ n`. -/
theorem sup_pow_add_le (a b : Q) (m n : ℕ) : (a ⊔ b) ^ (m + n) ≤ a ^ m ⊔ b ^ n := by
  induction hd : m + n generalizing m n with
  | zero => obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hd; simp
  | succ d ih =>
    cases m with | zero => simp | succ m' => cases n with | zero => simp | succ n' =>
      rw [pow_succ, Prequantale.mul_sup_distrib]
      exact sup_le
        ((mul_le_mul_of_le (ih m' (n' + 1) (by omega)) le_rfl).trans
          (by rw [sup_mul_distrib, ← pow_succ]; exact sup_le_sup_left (mul_le_left _ _) _))
        ((mul_le_mul_of_le (ih (m' + 1) n' (by omega)) le_rfl).trans
          (by rw [sup_mul_distrib, ← pow_succ]; exact sup_le_sup_right (mul_le_left _ _) _))

/-- If `s.sup' hs f = ⊤`, then `s.sup' hs (fun i ↦ f i ^ k i) = ⊤`. -/
theorem sup'_pow_eq_top {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → Q)
    (hf : s.sup' hs f = ⊤) (k : ι → ℕ) : s.sup' hs (fun i ↦ f i ^ k i) = ⊤ := by
  classical
  suffices h : (s.sup' hs f) ^ (∑ i ∈ s, k i) ≤ s.sup' hs (fun i ↦ f i ^ k i) from
    top_unique (by rwa [hf, ← one_eq_top, one_pow, one_eq_top] at h)
  clear hf
  induction s using Finset.induction_on with
  | empty => exact absurd rfl hs.ne_empty
  | insert i s hi ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simp
    · rw [Finset.sup'_insert hs' f, Finset.sum_insert hi, Finset.sup'_insert hs' _]
      exact (sup_pow_add_le _ _ _ _).trans (sup_le_sup_left (ih hs') _)
end PrequantaleAPI

/-- Every commutative integral quantale carries a lattice structure with binary meet
`a ⊓ b = sSup {x | x ≤ a ∧ x ≤ b}`. -/
noncomputable instance (priority := 50) IntegralQuantale.instLattice
    (Q : Type*) [IntegralQuantale Q] : Lattice Q :=
  { inf := fun a b ↦ sSup {x : Q | x ≤ a ∧ x ≤ b},
    inf_le_left := fun a b ↦
      sSup_le_of_nonempty ⟨a * b, mul_le_left a b, mul_le_right a b⟩ fun _ h ↦ h.1,
    inf_le_right := fun a b ↦
      sSup_le_of_nonempty ⟨a * b, mul_le_left a b, mul_le_right a b⟩ fun _ h ↦ h.2,
    le_inf := fun _ _ _ hca hcb ↦ le_sSup_of_mem ⟨hca, hcb⟩ }

section IntegralQuantaleAPI
variable {Q : Type*} [IntegralQuantale Q]

/-- Right distributivity of multiplication over nonempty suprema in an integral quantale. -/
theorem sSup_mul_distrib {s : Set Q} (a : Q) (hs : s.Nonempty) :
    sSup s * a = sSup ((fun b ↦ b * a) '' s) := by
  rw [mul_comm, IntegralQuantale.mul_sSup_distrib a hs]; congr 1; ext x; simp [mul_comm]

/-- Left distributivity of multiplication over nonempty indexed suprema. -/
theorem mul_iSup_distrib {ι : Sort*} [Nonempty ι] (a : Q) (f : ι → Q) :
    a * (⨆ i, f i) = ⨆ i, a * f i := by
  rw [iSup, IntegralQuantale.mul_sSup_distrib a (range_nonempty f), iSup, ← range_comp]; rfl

/-- Right distributivity of multiplication over nonempty indexed suprema. -/
theorem iSup_mul_distrib {ι : Sort*} [Nonempty ι] (f : ι → Q) (a : Q) :
    (⨆ i, f i) * a = ⨆ i, f i * a := by simp_rw [mul_comm _ a]; exact mul_iSup_distrib a f

/-- An integral quantale has idempotent multiplication iff multiplication coincides with meet. -/
theorem isIdempotent_iff_mul_eq_inf : (∀ a : Q, a * a = a) ↔ ∀ a b : Q, a * b = a ⊓ b :=
  ⟨fun hidem a b ↦ le_antisymm (le_inf (mul_le_left a b) (mul_le_right a b))
    ((hidem (a ⊓ b)).symm.trans_le (mul_le_mul_of_le inf_le_left inf_le_right)),
   fun hmul a ↦ by rw [hmul a a, inf_idem]⟩
end IntegralQuantaleAPI

/-! ### Quantale Premodules and Quantale Modules -/

/-- A left premodule over a commutative integral prequantale `Q`. -/
class QuantalePremodule (Q M : Type*) [Prequantale Q] [SemilatticeSup M] extends SMul Q M where
  /-- Scalar action is compatible with quantale multiplication. -/
  mul_smul : ∀ (a b : Q) (m : M), (a * b) • m = a • (b • m)
  /-- The multiplicative identity acts trivially. -/
  one_smul : ∀ m : M, (1 : Q) • m = m
  /-- Scalar action distributes over binary joins in the scalar argument. -/
  sup_smul : ∀ (a b : Q) (m : M), (a ⊔ b) • m = a • m ⊔ b • m
  /-- Scalar action distributes over binary joins in the module argument. -/
  smul_sup : ∀ (a : Q) (m n : M), a • (m ⊔ n) = a • m ⊔ a • n

/-- A left module over a commutative integral quantale `Q`. -/
class QuantaleModule (Q M : Type*) [IntegralQuantale Q] [CompleteSemilattice M] extends
    SMul Q M where
  /-- Scalar action is compatible with quantale multiplication. -/
  mul_smul : ∀ (a b : Q) (m : M), (a * b) • m = a • (b • m)
  /-- The multiplicative identity acts trivially. -/
  one_smul : ∀ m : M, (1 : Q) • m = m
  /-- Scalar action distributes over nonempty suprema in the scalar argument. -/
  sSup_smul : ∀ (m : M) {s : Set Q}, s.Nonempty → sSup s • m = sSup ((fun a ↦ a • m) '' s)
  /-- Scalar action distributes over nonempty suprema in the module argument. -/
  smul_sSup : ∀ (a : Q) {s : Set M}, s.Nonempty → a • sSup s = sSup ((fun m ↦ a • m) '' s)

/-- Every `Order.QuantaleModule` is an `Order.QuantalePremodule`. -/
instance (priority := 100) QuantaleModule.toQuantalePremodule
    (Q M : Type*) [IntegralQuantale Q] [CompleteSemilattice M] [QuantaleModule Q M] :
    QuantalePremodule Q M :=
  { mul_smul := QuantaleModule.mul_smul, one_smul := QuantaleModule.one_smul,
    sup_smul := fun a b m ↦ by
      simpa [sSup_pair, image_pair] using QuantaleModule.sSup_smul m (insert_nonempty a {b}),
    smul_sup := fun a m n ↦ by
      simpa [sSup_pair, image_pair] using QuantaleModule.smul_sSup a (insert_nonempty m {n}) }

section QuantalePremoduleAPI
variable {Q M : Type*} [Prequantale Q] [SemilatticeSup M] [QuantalePremodule Q M]

/-- In a quantale premodule, the top element acts as the identity. -/
@[simp, grind =] theorem top_smul (m : M) : (⊤ : Q) • m = m := by
  rw [← one_eq_top, QuantalePremodule.one_smul]

/-- Bimonotonicity of the scalar action in a quantale premodule. -/
theorem smul_le_smul_of_le {a b : Q} {m n : M} (hab : a ≤ b) (hmn : m ≤ n) : a • m ≤ b • n :=
  (by rw [← sup_eq_right.mpr hab, QuantalePremodule.sup_smul]; exact le_sup_left :
      a • m ≤ b • m).trans
    (by rw [← sup_eq_right.mpr hmn, QuantalePremodule.smul_sup]; exact le_sup_left)

/-- In a quantale premodule, `a • m ≤ m`. -/
theorem smul_le_self (a : Q) (m : M) : a • m ≤ m :=
  (smul_le_smul_of_le le_top le_rfl).trans_eq (top_smul m)
end QuantalePremoduleAPI

section QuantaleModuleAPI
variable {Q M : Type*} [IntegralQuantale Q] [CompleteSemilattice M] [QuantaleModule Q M]

/-- Scalar action distributes over nonempty indexed suprema in the scalar argument. -/
theorem iSup_smul {ι : Sort*} [Nonempty ι] (f : ι → Q) (m : M) :
    (⨆ i, f i) • m = ⨆ i, f i • m := by
  rw [iSup, QuantaleModule.sSup_smul m (range_nonempty f), iSup, ← range_comp]; rfl

/-- Scalar action distributes over nonempty indexed suprema in the module argument. -/
theorem smul_iSup {ι : Sort*} [Nonempty ι] (a : Q) (g : ι → M) :
    a • (⨆ i, g i) = ⨆ i, a • g i := by
  rw [iSup, QuantaleModule.smul_sSup a (range_nonempty g), iSup, ← range_comp]; rfl
end QuantaleModuleAPI

/-- Every commutative integral quantale `Q` is a left quantale module over itself via `*`. -/
@[instance_reducible] def QuantaleModule.self (Q : Type*) [IntegralQuantale Q] :
    QuantaleModule Q Q where
  smul a b := a * b; mul_smul := mul_assoc; one_smul := one_mul
  sSup_smul := fun m _ hs ↦ sSup_mul_distrib m hs
  smul_sSup := fun a _ hs ↦ IntegralQuantale.mul_sSup_distrib a hs

/-! ### Morphisms and Restriction of Scalars -/

/-- A homomorphism of commutative integral quantales, preserving `1`, `*`, and nonempty `sSup`. -/
structure QuantaleHom (Q P : Type*) [IntegralQuantale Q] [IntegralQuantale P] where
  /-- The underlying map between quantales. -/
  toFun : Q → P
  /-- Preservation of `1`. -/
  map_one' : toFun 1 = 1
  /-- Preservation of binary multiplication. -/
  map_mul' : ∀ a b : Q, toFun (a * b) = toFun a * toFun b
  /-- Preservation of nonempty suprema. -/
  map_sSup' : ∀ {s : Set Q}, s.Nonempty → toFun (sSup s) = sSup (toFun '' s)

namespace QuantaleHom
instance instFunLike {Q P : Type*} [IntegralQuantale Q] [IntegralQuantale P] :
    FunLike (QuantaleHom Q P) Q P where
  coe := toFun; coe_injective f g h := by cases f; cases g; congr

/-- Identity quantale homomorphism on `Q`. -/
protected def id (Q : Type*) [IntegralQuantale Q] : QuantaleHom Q Q where
  toFun a := a; map_one' := rfl; map_mul' _ _ := rfl; map_sSup' _ := by rw [image_id']

variable {Q P R : Type*} [IntegralQuantale Q] [IntegralQuantale P] [IntegralQuantale R]

/-- Pointwise evaluation of `QuantaleHom.id`. -/
@[simp, grind =] theorem id_apply (a : Q) : QuantaleHom.id Q a = a := rfl

/-- Extensionality for quantale homomorphisms. -/
@[ext] theorem ext {f g : QuantaleHom Q P} (h : ∀ a : Q, f a = g a) : f = g := DFunLike.ext f g h

/-- Coercion of a `QuantaleHom` constructor to its underlying function. -/
@[simp, grind =] theorem coe_mk (f : Q → P) (h1 : f 1 = 1) (hmul : ∀ a b, f (a * b) = f a * f b)
    (hsSup : ∀ {s : Set Q}, s.Nonempty → f (sSup s) = sSup (f '' s)) :
    ((⟨f, h1, hmul, hsSup⟩ : QuantaleHom Q P) : Q → P) = f := rfl

/-- Coercion of a `QuantaleHom` agrees with `toFun`. -/
@[simp, grind =] theorem toFun_eq_coe (f : QuantaleHom Q P) : f.toFun = f := rfl

/-- A quantale homomorphism preserves `1`. -/
theorem map_one (f : QuantaleHom Q P) : f 1 = 1 := f.map_one'

/-- A quantale homomorphism preserves `⊤`. -/
@[simp, grind =] theorem map_top (f : QuantaleHom Q P) : f ⊤ = ⊤ := by
  rw [← one_eq_top, f.map_one, one_eq_top]

/-- A quantale homomorphism preserves binary multiplication. -/
@[simp, grind =] theorem map_mul (f : QuantaleHom Q P) (a b : Q) : f (a * b) = f a * f b :=
  f.map_mul' a b

/-- A quantale homomorphism preserves binary joins. -/
@[simp, grind =] theorem map_sup (f : QuantaleHom Q P) (a b : Q) : f (a ⊔ b) = f a ⊔ f b := by
  have h := f.map_sSup' (insert_nonempty a {b}); rwa [sSup_pair, image_pair, sSup_pair] at h

/-- A quantale homomorphism preserves natural-number powers. -/
@[simp, grind =] theorem map_pow (f : QuantaleHom Q P) (a : Q) (n : ℕ) : f (a ^ n) = f a ^ n := by
  induction n with | zero => simp | succ n ih => rw [pow_succ, pow_succ, f.map_mul, ih]

/-- A quantale homomorphism preserves nonempty suprema. -/
theorem map_sSup (f : QuantaleHom Q P) {s : Set Q} (hs : s.Nonempty) :
    f (sSup s) = sSup (f '' s) := f.map_sSup' hs

/-- A quantale homomorphism preserves nonempty indexed suprema. -/
theorem map_iSup (f : QuantaleHom Q P) {ι : Sort*} [Nonempty ι] (g : ι → Q) :
    f (⨆ i, g i) = ⨆ i, f (g i) := by
  rw [iSup, f.map_sSup (range_nonempty g), iSup, ← range_comp]; rfl

/-- Every quantale homomorphism is monotone. -/
theorem monotone (f : QuantaleHom Q P) : Monotone f := fun a b hab ↦
  (le_sup_left : f a ≤ f a ⊔ f b).trans_eq (by rw [← f.map_sup, sup_eq_right.mpr hab])

/-- Composition of quantale homomorphisms. -/
def comp (g : QuantaleHom P R) (f : QuantaleHom Q P) : QuantaleHom Q R :=
  { toFun := fun a ↦ g (f a), map_one' := by simp, map_mul' := fun a b ↦ by simp,
    map_sSup' := fun hs ↦ by rw [f.map_sSup hs, g.map_sSup (hs.image f), image_image] }

/-- Pointwise evaluation of `QuantaleHom.comp`. -/
@[simp, grind =] theorem comp_apply (g : QuantaleHom P R) (f : QuantaleHom Q P) (a : Q) :
    g.comp f a = g (f a) := rfl
end QuantaleHom

/-- A homomorphism of left `Q`-quantale modules, preserving nonempty suprema and the `Q`-action. -/
structure QuantaleModuleHom (Q M N : Type*) [IntegralQuantale Q] [CompleteSemilattice M]
    [CompleteSemilattice N] [QuantaleModule Q M] [QuantaleModule Q N] where
  /-- The underlying map between quantale modules. -/
  toFun : M → N
  /-- Preservation of nonempty suprema. -/
  map_sSup' : ∀ {s : Set M}, s.Nonempty → toFun (sSup s) = sSup (toFun '' s)
  /-- Equivariance with respect to the `Q`-action. -/
  map_smul' : ∀ (a : Q) (m : M), toFun (a • m) = a • toFun m

namespace QuantaleModuleHom
instance instFunLike {Q M N : Type*} [IntegralQuantale Q] [CompleteSemilattice M]
    [CompleteSemilattice N] [QuantaleModule Q M] [QuantaleModule Q N] :
    FunLike (QuantaleModuleHom Q M N) M N where
  coe := toFun; coe_injective f g h := by cases f; cases g; congr

/-- Identity quantale module homomorphism on `M`. -/
protected def id (Q M : Type*) [IntegralQuantale Q] [CompleteSemilattice M]
    [QuantaleModule Q M] : QuantaleModuleHom Q M M :=
  { toFun := fun m ↦ m, map_sSup' := fun _ ↦ by rw [image_id'], map_smul' := fun _ _ ↦ rfl }
variable {Q M N K : Type*} [IntegralQuantale Q] [CompleteSemilattice M] [CompleteSemilattice N]
  [CompleteSemilattice K] [QuantaleModule Q M] [QuantaleModule Q N] [QuantaleModule Q K]
/-- Pointwise evaluation of `QuantaleModuleHom.id`. -/
@[simp, grind =] theorem id_apply (m : M) : QuantaleModuleHom.id Q M m = m := rfl

/-- Extensionality for quantale module homomorphisms. -/
@[ext] theorem ext {f g : QuantaleModuleHom Q M N} (h : ∀ m : M, f m = g m) : f = g :=
  DFunLike.ext f g h

/-- Coercion of a `QuantaleModuleHom` constructor to its underlying function. -/
@[simp, grind =] theorem coe_mk (f : M → N)
    (hsSup : ∀ {s : Set M}, s.Nonempty → f (sSup s) = sSup (f '' s))
    (hsmul : ∀ (a : Q) (m : M), f (a • m) = a • f m) :
    ((⟨f, hsSup, hsmul⟩ : QuantaleModuleHom Q M N) : M → N) = f := rfl

/-- Coercion of a `QuantaleModuleHom` agrees with `toFun`. -/
@[simp, grind =] theorem toFun_eq_coe (f : QuantaleModuleHom Q M N) : f.toFun = f := rfl

/-- A quantale module homomorphism is `Q`-equivariant. -/
@[simp, grind =] theorem map_smul (f : QuantaleModuleHom Q M N) (a : Q) (m : M) :
    f (a • m) = a • f m := f.map_smul' a m

/-- A quantale module homomorphism preserves binary joins. -/
@[simp, grind =] theorem map_sup (f : QuantaleModuleHom Q M N) (m n : M) :
    f (m ⊔ n) = f m ⊔ f n := by
  have h := f.map_sSup' (insert_nonempty m {n}); rwa [sSup_pair, image_pair, sSup_pair] at h

/-- A quantale module homomorphism preserves nonempty suprema. -/
theorem map_sSup (f : QuantaleModuleHom Q M N) {s : Set M} (hs : s.Nonempty) :
    f (sSup s) = sSup (f '' s) := f.map_sSup' hs

/-- A quantale module homomorphism preserves nonempty indexed suprema. -/
theorem map_iSup (f : QuantaleModuleHom Q M N) {ι : Sort*} [Nonempty ι] (g : ι → M) :
    f (⨆ i, g i) = ⨆ i, f (g i) := by
  rw [iSup, f.map_sSup (range_nonempty g), iSup, ← range_comp]; rfl

/-- Every quantale module homomorphism is monotone. -/
theorem monotone (f : QuantaleModuleHom Q M N) : Monotone f := fun m n hmn ↦
  (le_sup_left : f m ≤ f m ⊔ f n).trans_eq (by rw [← f.map_sup, sup_eq_right.mpr hmn])

/-- Composition of quantale module homomorphisms. -/
def comp (g : QuantaleModuleHom Q N K) (f : QuantaleModuleHom Q M N) :
    QuantaleModuleHom Q M K :=
  { toFun := fun m ↦ g (f m), map_smul' := fun a m ↦ by simp,
    map_sSup' := fun hs ↦ by rw [f.map_sSup hs, g.map_sSup (hs.image f), image_image] }

/-- Pointwise evaluation of `QuantaleModuleHom.comp`. -/
@[simp, grind =] theorem comp_apply (g : QuantaleModuleHom Q N K) (f : QuantaleModuleHom Q M N)
    (m : M) : g.comp f m = g (f m) := rfl
end QuantaleModuleHom

/-- Restriction of scalars along `f : QuantaleHom Q P`, equipping `M` with `a • m := f a • m`. -/
@[instance_reducible]
def QuantaleModule.comap {Q P : Type*} [IntegralQuantale Q] [IntegralQuantale P]
    (f : QuantaleHom Q P) (M : Type*) [CompleteSemilattice M] [QuantaleModule P M] :
    QuantaleModule Q M :=
  { smul := fun a m ↦ f a • m,
    mul_smul := fun a b m ↦ by change f (a * b) • m = f a • (f b • m); rw [f.map_mul, mul_smul],
    one_smul := fun m ↦ by change f 1 • m = m; rw [f.map_one, one_smul],
    sSup_smul := fun m s hs ↦ by
      change f (sSup s) • m = sSup ((fun a ↦ f a • m) '' s)
      rw [f.map_sSup hs, QuantaleModule.sSup_smul m (hs.image f), image_image],
    smul_sSup := fun a _ hs ↦ QuantaleModule.smul_sSup (f a) hs }

/-- Evaluation of the scalar action in `Order.QuantaleModule.comap`. -/
theorem QuantaleModule.comap_smul {Q P : Type*} [IntegralQuantale Q] [IntegralQuantale P]
    (f : QuantaleHom Q P) (M : Type*) [CompleteSemilattice M] [QuantaleModule P M]
    (a : Q) (m : M) : (@QuantaleModule.comap Q P _ _ f M _ _).smul a m = f a • m := rfl

/-! ### Spectral and Coherence Properties -/

/-- An element `p` is *prime* if `p ≠ ⊤` and `a * b ≤ p` implies `a ≤ p ∨ b ≤ p`. -/
def IsPrimeElement {Q : Type*} [LE Q] [Mul Q] [Top Q] (p : Q) : Prop :=
  p ≠ ⊤ ∧ ∀ ⦃a b : Q⦄, a * b ≤ p → a ≤ p ∨ b ≤ p

/-- Definitional unfolding equation for `Order.IsPrimeElement`. -/
theorem isPrimeElement_def {Q : Type*} [LE Q] [Mul Q] [Top Q] (p : Q) :
    IsPrimeElement p = (p ≠ ⊤ ∧ ∀ ⦃a b : Q⦄, a * b ≤ p → a ≤ p ∨ b ≤ p) := rfl

/-- Logical unfolding characterization of `Order.IsPrimeElement`. -/
@[simp, grind =] theorem isPrimeElement_iff {Q : Type*} [LE Q] [Mul Q] [Top Q] {p : Q} :
    IsPrimeElement p ↔ p ≠ ⊤ ∧ ∀ ⦃a b : Q⦄, a * b ≤ p → a ≤ p ∨ b ≤ p := Iff.rfl

/-- An element `m` is *maximal* if `m ≠ ⊤` and no element lies strictly between `m` and `⊤`. -/
def IsMaximalElement {Q : Type*} [PartialOrder Q] [OrderTop Q] (m : Q) : Prop := IsCoatom m

/-- Definitional unfolding equation for `Order.IsMaximalElement`. -/
theorem isMaximalElement_def {Q : Type*} [PartialOrder Q] [OrderTop Q] (m : Q) :
    IsMaximalElement m = IsCoatom m := rfl

/-- Logical unfolding characterization of `Order.IsMaximalElement`. -/
@[simp, grind =] theorem isMaximalElement_iff {Q : Type*} [PartialOrder Q] [OrderTop Q] {m : Q} :
    IsMaximalElement m ↔ m ≠ ⊤ ∧ ∀ ⦃x : Q⦄, m < x → x = ⊤ := Iff.rfl

/-- Equivalence between `Order.IsMaximalElement` and `IsCoatom`. -/
theorem isMaximalElement_iff_isCoatom {Q : Type*} [PartialOrder Q] [OrderTop Q] {m : Q} :
    IsMaximalElement m ↔ IsCoatom m := Iff.rfl

/-- If `m` is maximal and `x` is not below `m`, then `x ⊔ m = ⊤`. -/
theorem IsMaximalElement.sup_eq_top_of_not_le {Q : Type*} [SemilatticeSup Q] [OrderTop Q]
    {m x : Q} (hm : IsMaximalElement m) (hx : ¬ x ≤ m) : x ⊔ m = ⊤ :=
  (isMaximalElement_iff_isCoatom.mp hm).2 (x ⊔ m)
    (lt_of_le_of_ne le_sup_right fun heq ↦ hx (le_sup_left.trans_eq heq.symm))

/-- Every maximal element in a prequantale is prime. -/
theorem IsMaximalElement.isPrimeElement {Q : Type*} [Prequantale Q] {m : Q}
    (hm : IsMaximalElement m) : IsPrimeElement m := by
  refine ⟨hm.1, fun a b hab ↦ ?_⟩; by_contra! h
  exact hm.1 <| (sup_eq_left.mpr hab).symm.trans <| comaximal_mul
    (sup_comm a m ▸ hm.sup_eq_top_of_not_le h.1) (sup_comm b m ▸ hm.sup_eq_top_of_not_le h.2)

/-- Krull's maximal element theorem for integral quantales with compact top. -/
theorem exists_isMaximalElement_le {Q : Type*} [IntegralQuantale Q]
    (htop : IsCompactSemilatticeElement (⊤ : Q)) {a : Q} (ha : a ≠ ⊤) :
    ∃ m : Q, IsMaximalElement m ∧ a ≤ m := by
  classical
  obtain ⟨m, hmS, hmax⟩ := zorn_le₀ {x : Q | a ≤ x ∧ x ≠ ⊤} fun C hCS hC ↦ by
    rcases C.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
    · exact ⟨a, ⟨le_rfl, ha⟩, fun _ hx ↦ False.elim hx⟩
    · refine ⟨sSup C, ⟨(hCS hc).1.trans (le_sSup_of_mem hc), fun htop_eq ↦ ?_⟩,
        fun _ hx ↦ le_sSup_of_mem hx⟩
      obtain ⟨t, ht, htC, hle⟩ := htop ⟨c, hc⟩ htop_eq.symm.le
      exact absurd (top_unique hle) (hCS (Finset.sup'_induction ht id
        (fun x hx y hy ↦ by
          rcases hC.total hx hy with h | h <;> [rwa [sup_eq_right.mpr h]; rwa [sup_eq_left.mpr h]])
        fun z hz ↦ htC hz)).2
  exact ⟨m, ⟨hmS.2, fun x hmx ↦
    by_contra fun hx ↦ hmx.not_ge (hmax ⟨hmS.1.trans hmx.le, hx⟩ hmx.le)⟩, hmS.1⟩

/-- A prequantale `Q` is *reduced* if no non-bottom element has a bottom power. -/
class IsReducedQuantale (Q : Type*) [Prequantale Q] : Prop where
  /-- Any element with a bottom positive power is itself a bottom element. -/
  eq_bot_of_pow_isBot : ∀ ⦃a : Q⦄ ⦃n : ℕ⦄, 0 < n → IsBot (a ^ n) → IsBot a

/-- Logical unfolding characterization of `Order.IsReducedQuantale`. -/
@[simp, grind =] theorem isReducedQuantale_iff (Q : Type*) [Prequantale Q] :
    IsReducedQuantale Q ↔ ∀ ⦃a : Q⦄ ⦃n : ℕ⦄, 0 < n → IsBot (a ^ n) → IsBot a :=
  ⟨fun h ↦ h.eq_bot_of_pow_isBot, fun h ↦ ⟨h⟩⟩

/-- A prequantale is reduced if and only if `IsBot (a * a)` implies `IsBot a`. -/
theorem isReducedQuantale_iff_sq (Q : Type*) [Prequantale Q] :
    IsReducedQuantale Q ↔ ∀ ⦃a : Q⦄, IsBot (a * a) → IsBot a := by
  rw [isReducedQuantale_iff]
  refine ⟨fun h a ha ↦ h Nat.zero_lt_two (by simpa [sq] using ha), fun h a n _ han ↦ ?_⟩
  have hpow : ∀ k : ℕ, IsBot (a ^ (2 ^ k)) → IsBot a := fun k ↦ Nat.rec (by simp)
    (fun k ih hk ↦ ih (h (by simpa [pow_succ, pow_mul, sq] using hk))) k
  exact hpow n fun c ↦ (pow_anti a Nat.lt_two_pow_self.le).trans (han c)

/-- In the presence of `⊥`, `Order.IsReducedQuantale` is equivalent to `a ^ n = ⊥ → a = ⊥`. -/
theorem isReducedQuantale_iff_pow_eq_bot (Q : Type*) [Prequantale Q] [OrderBot Q] :
    IsReducedQuantale Q ↔ ∀ ⦃a : Q⦄ ⦃n : ℕ⦄, 0 < n → a ^ n = ⊥ → a = ⊥ := by
  simp only [isReducedQuantale_iff, isBot_iff_eq_bot]

/-- A commutative integral quantale `Q` is *precoherent* if it is algebraic and binary products of
compact elements are compact. -/
class IsPrecoherentQuantale (Q : Type*) [IntegralQuantale Q] : Prop extends
    IsAlgebraicSemilattice Q where
  /-- Binary products of compact elements are compact. -/
  isCompactSemilatticeElement_mul :
    ∀ ⦃a b : Q⦄, IsCompactSemilatticeElement a → IsCompactSemilatticeElement b →
      IsCompactSemilatticeElement (a * b)

/-- Logical unfolding characterization of `Order.IsPrecoherentQuantale`. -/
@[simp, grind =] theorem isPrecoherentQuantale_iff (Q : Type*) [IntegralQuantale Q] :
    IsPrecoherentQuantale Q ↔ IsAlgebraicSemilattice Q ∧
      ∀ ⦃a b : Q⦄, IsCompactSemilatticeElement a → IsCompactSemilatticeElement b →
        IsCompactSemilatticeElement (a * b) :=
  ⟨fun h ↦ ⟨h.toIsAlgebraicSemilattice, h.isCompactSemilatticeElement_mul⟩,
    fun ⟨h1, h2⟩ ↦ @IsPrecoherentQuantale.mk Q _ h1 h2⟩

/-- In a precoherent integral quantale, positive powers of a compact element are compact. -/
theorem isCompactSemilatticeElement_pow_pos {Q : Type*} [IntegralQuantale Q]
    [IsPrecoherentQuantale Q] {a : Q} (ha : IsCompactSemilatticeElement a) :
    ∀ {n : ℕ}, 0 < n → IsCompactSemilatticeElement (a ^ n)
  | 0, hn => absurd hn (Nat.lt_irrefl 0)
  | 1, _ => by simpa using ha
  | n + 2, _ => by
    rw [pow_succ]
    exact IsPrecoherentQuantale.isCompactSemilatticeElement_mul
      (isCompactSemilatticeElement_pow_pos ha (Nat.succ_pos n)) ha

/-- A commutative integral quantale `Q` is *coherent* if it is both precoherent and compact. -/
class IsCoherentQuantale (Q : Type*) [IntegralQuantale Q] : Prop extends
    IsPrecoherentQuantale Q, IsCompactSemilattice Q

/-- Logical unfolding characterization of `Order.IsCoherentQuantale`. -/
@[simp, grind =] theorem isCoherentQuantale_iff (Q : Type*) [IntegralQuantale Q] :
    IsCoherentQuantale Q ↔ IsPrecoherentQuantale Q ∧ IsCompactSemilattice Q :=
  ⟨fun h ↦ ⟨h.toIsPrecoherentQuantale, h.toIsCompactSemilattice⟩,
    fun ⟨h1, h2⟩ ↦ @IsCoherentQuantale.mk Q _ h1 h2⟩

/-- In a coherent integral quantale, all natural-number powers of a compact element are compact. -/
theorem isCompactSemilatticeElement_pow {Q : Type*} [IntegralQuantale Q] [IsCoherentQuantale Q]
    {a : Q} (ha : IsCompactSemilatticeElement a) : ∀ n : ℕ, IsCompactSemilatticeElement (a ^ n)
  | 0 => by rw [pow_zero, one_eq_top]; exact IsCompactSemilattice.isCompactSemilatticeElement_top
  | n + 1 => isCompactSemilatticeElement_pow_pos ha (Nat.succ_pos n)

/-- Every Noetherian integral quantale is coherent. -/
instance (priority := 100) IsNoetherianSemilattice.isCoherentQuantale
    (Q : Type*) [IntegralQuantale Q] [IsNoetherianSemilattice Q] : IsCoherentQuantale Q where
  exists_sSup_eq := (IsNoetherianSemilattice.isAlgebraicSemilattice Q).exists_sSup_eq
  isCompactSemilatticeElement_top := IsNoetherianSemilattice.isCompactSemilatticeElement ⊤
  isCompactSemilatticeElement_mul _ _ _ _ := IsNoetherianSemilattice.isCompactSemilatticeElement _

/-- A quantale module `M` over `Q` is *precoherent* if `M` is algebraic and `a • m` is compact
whenever `a ∈ Q` and `m ∈ M` are compact. -/
class IsPrecoherentModule (Q M : Type*) [IntegralQuantale Q] [CompleteSemilattice M]
    [QuantaleModule Q M] : Prop extends IsAlgebraicSemilattice M where
  /-- Scalar products of compact elements are compact. -/
  isCompactSemilatticeElement_smul :
    ∀ ⦃a : Q⦄ ⦃m : M⦄, IsCompactSemilatticeElement a → IsCompactSemilatticeElement m →
      IsCompactSemilatticeElement (a • m)

/-- Logical unfolding characterization of `Order.IsPrecoherentModule`. -/
@[simp, grind =] theorem isPrecoherentModule_iff (Q M : Type*) [IntegralQuantale Q]
    [CompleteSemilattice M] [QuantaleModule Q M] :
    IsPrecoherentModule Q M ↔ IsAlgebraicSemilattice M ∧ ∀ ⦃a : Q⦄ ⦃m : M⦄,
      IsCompactSemilatticeElement a → IsCompactSemilatticeElement m →
        IsCompactSemilatticeElement (a • m) :=
  ⟨fun h ↦ ⟨h.toIsAlgebraicSemilattice, h.isCompactSemilatticeElement_smul⟩,
    fun ⟨h1, h2⟩ ↦ @IsPrecoherentModule.mk Q M _ _ _ h1 h2⟩

/-- Any precoherent integral quantale is a precoherent quantale module over itself. -/
theorem IsPrecoherentQuantale.isPrecoherentModule_self (Q : Type*) [IntegralQuantale Q]
    [IsPrecoherentQuantale Q] : @IsPrecoherentModule Q Q _ _ (QuantaleModule.self Q) :=
  @IsPrecoherentModule.mk Q Q _ _ (QuantaleModule.self Q) inferInstance fun _ _ ha hb ↦
    IsPrecoherentQuantale.isCompactSemilatticeElement_mul ha hb

/-- Every Noetherian quantale module is precoherent. -/
instance (priority := 100) IsNoetherianSemilattice.isPrecoherentModule
    (Q M : Type*) [IntegralQuantale Q] [CompleteSemilattice M] [QuantaleModule Q M]
    [IsNoetherianSemilattice M] : IsPrecoherentModule Q M where
  exists_sSup_eq := (IsNoetherianSemilattice.isAlgebraicSemilattice M).exists_sSup_eq
  isCompactSemilatticeElement_smul _ _ _ _ :=
    IsNoetherianSemilattice.isCompactSemilatticeElement _

/-! ### Canonical Instances and Concrete Nontrivial Witnesses -/

section OpensInstance
/-- Canonical commutative integral quantale structure on `TopologicalSpace.Opens X` with binary
intersection `⊓` as multiplication and `⊤` as identity. -/
instance (priority := 100) instIntegralQuantaleOpens (X : Type*) [TopologicalSpace X] :
    IntegralQuantale (TopologicalSpace.Opens X) where
  mul := (· ⊓ ·); one := ⊤; mul_assoc := inf_assoc; one_mul := top_inf_eq
  mul_one := inf_top_eq; mul_comm := inf_comm
  one_eq_top := rfl
  mul_sSup_distrib U s _ := by
    change U ⊓ sSup s = sSup ((fun V ↦ U ⊓ V) '' s); ext x; simp

/-- Multiplication in `TopologicalSpace.Opens X` is binary intersection `⊓`. -/
@[simp, grind =] theorem opens_mul_eq_inf {X : Type*} [TopologicalSpace X]
    (U V : TopologicalSpace.Opens X) : U * V = U ⊓ V := rfl

/-- Canonical quantale module structure on `TopologicalSpace.Opens X` over itself. -/
instance (priority := 100) instQuantaleModuleOpens (X : Type*) [TopologicalSpace X] :
    QuantaleModule (TopologicalSpace.Opens X) (TopologicalSpace.Opens X) :=
  QuantaleModule.self (TopologicalSpace.Opens X)

/-- Scalar multiplication in `TopologicalSpace.Opens X` is binary intersection `⊓`. -/
@[simp, grind =] theorem opens_smul_eq_inf {X : Type*} [TopologicalSpace X]
    (U V : TopologicalSpace.Opens X) : U • V = U ⊓ V := rfl
end OpensInstance

section IdealAndSubmoduleInstances
/-- Canonical commutative integral quantale structure on `Ideal R` for a commutative semiring. -/
instance (priority := 100) instIntegralQuantaleIdeal (R : Type*) [CommSemiring R] :
    IntegralQuantale (Ideal R) where
  toCommMonoid := inferInstance; one_eq_top := Ideal.one_eq_top
  mul_sSup_distrib I s _ := by rw [sSup_eq_iSup', Ideal.mul_iSup, sSup_image']

private lemma submodule_fg_smul {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {I : Ideal R} {N : Submodule R M} (hI : I.FG) (hN : N.FG) : (I • N).FG := by
  obtain ⟨s, rfl⟩ := hI; obtain ⟨t, rfl⟩ := hN
  rw [Submodule.span_smul_span]; exact Submodule.fg_span (s.finite_toSet.smul t.finite_toSet)

private lemma submodule_exists_sSup_eq {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (N : Submodule R M) : ∃ s : Set (Submodule R M),
    s.Nonempty ∧ (∀ K ∈ s, IsCompactSemilatticeElement K) ∧ sSup s = N := by
  refine ⟨insert ⊥ ((fun x : M ↦ Submodule.span R {x}) '' (N : Set M)),
    insert_nonempty ⊥ _, ?_, ?_⟩
  · rintro K (rfl | ⟨x, _, rfl⟩)
    · exact isCompactSemilatticeElement_iff_isCompactElement.mpr IsCompactElement.bot
    · exact isCompactSemilatticeElement_iff_isCompactElement.mpr
        ((Submodule.fg_iff_compact _).mp (Submodule.fg_span_singleton x))
  · rw [sSup_insert, bot_sup_eq]
    refine le_antisymm (sSup_le ?_) fun x hx ↦ ?_
    · rintro _ ⟨x, hx, rfl⟩; exact Submodule.span_le.mpr (singleton_subset_iff.mpr hx)
    · have hmem : Submodule.span R {x} ∈ (fun y : M ↦ Submodule.span R {y}) '' (N : Set M) :=
        ⟨x, hx, rfl⟩
      exact (le_sSup hmem) (Submodule.subset_span rfl)

/-- For any commutative semiring `R`, `Ideal R` is a coherent commutative integral quantale. -/
instance (priority := 100) instIsCoherentQuantaleIdeal (R : Type*) [CommSemiring R] :
    IsCoherentQuantale (Ideal R) where
  exists_sSup_eq := submodule_exists_sSup_eq
  isCompactSemilatticeElement_top := isCompactSemilatticeElement_iff_isCompactElement.mpr
    ((Submodule.fg_iff_compact _).mp (Ideal.fg_top R))
  isCompactSemilatticeElement_mul := @fun I J hI hJ ↦ by
    rw [isCompactSemilatticeElement_iff_isCompactElement, ← Submodule.fg_iff_compact] at hI hJ ⊢
    exact submodule_fg_smul hI hJ

/-- In `Ideal R`, `Order.IsPrimeElement` coincides with `Ideal.IsPrime`. -/
theorem isPrimeElement_ideal_iff {R : Type*} [CommSemiring R] {P : Ideal R} :
    IsPrimeElement P ↔ P.IsPrime := by
  rw [isPrimeElement_iff, Ideal.isPrime_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x y hxy ↦ ?_, fun h I J hIJ ↦ ?_⟩
  · have hmul : Ideal.span ({x} : Set R) * Ideal.span ({y} : Set R) ≤ P := by
      rw [Ideal.span_mul_span, singleton_mul_singleton, Ideal.span_le, singleton_subset_iff]
      exact hxy
    exact (h hmul).imp (fun hx ↦ hx (Ideal.subset_span rfl)) (fun hy ↦ hy (Ideal.subset_span rfl))
  · by_contra! hnot
    obtain ⟨x, hxI, hxP⟩ := IsConcreteLE.not_le_iff_exists.mp hnot.1
    obtain ⟨y, hyJ, hyP⟩ := IsConcreteLE.not_le_iff_exists.mp hnot.2
    exact (h (hIJ (Ideal.mul_mem_mul hxI hyJ))).elim hxP hyP

/-- Canonical quantale module structure on `Submodule R M` over `Ideal R`. -/
instance (priority := 100) instQuantaleModuleSubmodule (R M : Type*) [CommSemiring R]
    [AddCommMonoid M] [Module R M] : QuantaleModule (Ideal R) (Submodule R M) :=
  { mul_smul := Submodule.mul_smul,
    one_smul := fun N ↦ by rw [Ideal.one_eq_top, Submodule.top_smul],
    sSup_smul := fun N _ _ ↦ by rw [sSup_eq_iSup', Submodule.iSup_smul, sSup_image'],
    smul_sSup := fun I _ _ ↦ by rw [sSup_eq_iSup', Submodule.smul_iSup, sSup_image'] }

/-- For any commutative semiring `R` and `R`-module `M`, `Submodule R M` is an algebraic
complete semilattice. -/
instance (priority := 100) instIsAlgebraicSemilatticeSubmodule (R M : Type*) [CommSemiring R]
    [AddCommMonoid M] [Module R M] : IsAlgebraicSemilattice (Submodule R M) :=
  ⟨submodule_exists_sSup_eq⟩

/-- For any commutative semiring `R` and `R`-module `M`, `Submodule R M` is a precoherent
quantale module over `Ideal R`. -/
instance (priority := 100) instIsPrecoherentModuleSubmodule (R M : Type*) [CommSemiring R]
    [AddCommMonoid M] [Module R M] : IsPrecoherentModule (Ideal R) (Submodule R M) where
  exists_sSup_eq := submodule_exists_sSup_eq
  isCompactSemilatticeElement_smul := @fun I N hI hN ↦ by
    rw [isCompactSemilatticeElement_iff_isCompactElement, ← Submodule.fg_iff_compact] at hI hN ⊢
    exact submodule_fg_smul hI hN
end IdealAndSubmoduleInstances

section ConcreteWitnesses
/-- Canonical commutative integral quantale structure on `Bool` (`1 = ⊤ = true`, `* = &&`). -/
noncomputable instance (priority := 100) instIntegralQuantaleBool : IntegralQuantale Bool where
  one_eq_top := rfl
  mul_sSup_distrib a s hs := by
    obtain ⟨b, hb⟩ := hs; cases a
    · have hsub : (fun b : Bool ↦ false * b) '' s = {false} :=
        eq_singleton_iff_unique_mem.mpr ⟨⟨b, hb, rfl⟩, by rintro _ ⟨_, _, rfl⟩; rfl⟩
      change false * sSup s = sSup ((fun b : Bool ↦ false * b) '' s)
      rw [hsub, sSup_singleton]; rfl
    · change true * sSup s = sSup ((fun b : Bool ↦ true * b) '' s); simp [Bool.mul_eq_and]

/-- `Bool` is a Noetherian join-semilattice. -/
instance (priority := 100) instIsNoetherianSemilatticeBool : IsNoetherianSemilattice Bool :=
  ⟨Finite.wellFounded_of_trans_of_irrefl _⟩

/-- `Bool` is a coherent commutative integral quantale. -/
noncomputable instance (priority := 100) instIsCoherentQuantaleBool : IsCoherentQuantale Bool :=
  IsNoetherianSemilattice.isCoherentQuantale Bool

/-- `Bool` is a reduced prequantale. -/
instance (priority := 100) instIsReducedQuantaleBool : IsReducedQuantale Bool where
  eq_bot_of_pow_isBot {a n} _ han := by
    cases a; · exact isBot_bot
    change IsBot ((1 : Bool) ^ n) at han; rw [one_pow] at han; exact absurd (han false) (by decide)

/-- In `Bool`, `false` is a prime element. -/
theorem isPrimeElement_bool_false : IsPrimeElement (false : Bool) := by
  refine ⟨by decide, fun a b hab ↦ ?_⟩; cases a <;> cases b <;> simp_all [Bool.mul_eq_and]

/-- In `Bool`, `true` is not a prime element. -/
theorem not_isPrimeElement_bool_true : ¬ IsPrimeElement (true : Bool) := fun h ↦ h.1 rfl

local notation "ZNonpos" => Multiplicative ℕᵒᵈ
local notation "zNonpos(" n ")" => Multiplicative.ofAdd (OrderDual.toDual (n : ℕ))
private lemma zNonpos_le_iff (a b : ZNonpos) :
    a ≤ b ↔ OrderDual.ofDual b.toAdd ≤ OrderDual.ofDual a.toAdd := Iff.rfl

/-- `Multiplicative ℕᵒᵈ` (representing `ℤ≤0`) is a complete semilattice without `⊥`. -/
noncomputable instance (priority := 100) instCompleteSemilatticeMultiplicativeNatDual :
    CompleteSemilattice ZNonpos :=
  { sSup := fun s ↦ zNonpos(sInf ((fun x : ZNonpos ↦ OrderDual.ofDual x.toAdd) '' s)),
    le_sSup_of_mem := fun {s a} ha ↦ by rw [zNonpos_le_iff]; exact Nat.sInf_le ⟨a, ha, rfl⟩,
    sSup_le_of_nonempty := fun {s a} hs h ↦ by
      rw [zNonpos_le_iff]; refine le_csInf (hs.image _) ?_
      rintro _ ⟨b, hb, rfl⟩; exact (zNonpos_le_iff b a).mp (h b hb) }

/-- `Multiplicative ℕᵒᵈ` (representing `ℤ≤0` under `+`, `max`, `0 = ⊤`) is an integral quantale. -/
noncomputable instance (priority := 100) instIntegralQuantaleMultiplicativeNatDual :
    IntegralQuantale ZNonpos where
  one_eq_top := rfl
  mul_sSup_distrib a s hs := by
    obtain ⟨x, hx, hxeq⟩ := Nat.sInf_mem (hs.image fun y : ZNonpos ↦ OrderDual.ofDual y.toAdd)
    have hmem : sSup s ∈ s := by
      have heq : sSup s = x := Multiplicative.toAdd.injective (OrderDual.ofDual.injective hxeq.symm)
      rwa [heq]
    refine le_antisymm (le_sSup_of_mem ⟨sSup s, hmem, rfl⟩) (sSup_le_of_nonempty (hs.image _) ?_)
    rintro _ ⟨b, hb, rfl⟩; rw [zNonpos_le_iff]
    exact Nat.add_le_add_left ((zNonpos_le_iff b (sSup s)).mp (le_sSup_of_mem hb)) _

/-- `Multiplicative ℕᵒᵈ` is a Noetherian join-semilattice (`WellFoundedGT`). -/
instance (priority := 100) instIsNoetherianSemilatticeMultiplicativeNatDual :
    IsNoetherianSemilattice ZNonpos := ⟨Nat.lt_wfRel.wf⟩

/-- `Multiplicative ℕᵒᵈ` is a coherent commutative integral quantale. -/
noncomputable instance (priority := 100) instIsCoherentQuantaleMultiplicativeNatDual :
    IsCoherentQuantale ZNonpos := IsNoetherianSemilattice.isCoherentQuantale ZNonpos

/-- `Multiplicative ℕᵒᵈ` is a reduced prequantale. -/
instance (priority := 100) instIsReducedQuantaleMultiplicativeNatDual :
    IsReducedQuantale ZNonpos where
  eq_bot_of_pow_isBot {a n} _ han := by
    let m : ℕ := OrderDual.ofDual (a ^ n).toAdd
    exact absurd ((zNonpos_le_iff (a ^ n) zNonpos(m + 1)).mp (han _)) (Nat.not_succ_le_self m)

/-- `Multiplicative ℕᵒᵈ` is nontrivial. -/
theorem nontrivial_multiplicative_nat_dual : Nontrivial ZNonpos :=
  ⟨⟨zNonpos(0), zNonpos(1), by decide⟩⟩

/-- `Multiplicative ℕᵒᵈ` (representing `ℤ≤0`) has no bottom element. -/
theorem not_exists_isBot_multiplicative_nat_dual : ¬ ∃ b : ZNonpos, IsBot b := by
  rintro ⟨b, hb⟩; let n : ℕ := OrderDual.ofDual b.toAdd
  exact Nat.not_succ_le_self n ((zNonpos_le_iff b zNonpos(n + 1)).mp (hb _))

/-- Multiplication on `Multiplicative ℕᵒᵈ` is not idempotent. -/
theorem not_idempotent_multiplicative_nat_dual : ¬ (∀ a : ZNonpos, a * a = a) := fun h ↦
  Nat.succ_ne_self 1 (congrArg (fun x : ZNonpos ↦ OrderDual.ofDual x.toAdd) (h zNonpos(1)))

/-- In `Multiplicative ℕᵒᵈ` (corresponding to `-1 ∈ ℤ≤0`), `1` is a prime element. -/
theorem isPrimeElement_multiplicative_nat_dual_one : IsPrimeElement zNonpos(1) := by
  refine ⟨by decide, fun a b hab ↦ ?_⟩
  change 1 ≤ OrderDual.ofDual a.toAdd + OrderDual.ofDual b.toAdd at hab
  change 1 ≤ OrderDual.ofDual a.toAdd ∨ 1 ≤ OrderDual.ofDual b.toAdd; omega

/-- In `Multiplicative ℕᵒᵈ` (corresponding to `-2 ∈ ℤ≤0`), `2` is not a prime element. -/
theorem not_isPrimeElement_multiplicative_nat_dual_two : ¬ IsPrimeElement zNonpos(2) := fun h ↦ by
  rcases h.2 (le_rfl : zNonpos(1) * zNonpos(1) ≤ zNonpos(2)) with h1 | h1 <;>
    exact absurd h1 (by decide)
end ConcreteWitnesses

end Order
