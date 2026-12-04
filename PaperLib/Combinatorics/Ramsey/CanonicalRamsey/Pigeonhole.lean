module

public import Mathlib.Order.Lattice.Nat

import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.Card

/-!
# The Canonical Pigeonhole Principle and One-Uniform Canonical Ramsey Numbers

This module develops the one-uniform foundation of canonical Ramsey theory: monochromatic
(constant), rainbow (injective), and canonical finite subsets under colorings into arbitrary
palettes without `DecidableEq` or finiteness restrictions on the ambient vertex or color types,
together with the canonical pigeonhole extraction theorem and the exact evaluation
$\mathrm{ER}_1(m) = (m - 1)^2 + 1$ for every $m \ge 1$.

## Main declarations

- `PaperLib.Finset.IsMonoSetOn`: a finite subset `M : Finset α` is monochromatic (constant) under a
  coloring `Δ : α → β`.
- `PaperLib.Finset.IsRainbowSetOn`: a finite subset `M : Finset α` is rainbow (injective) under a
  coloring `Δ : α → β`.
- `PaperLib.Finset.IsCanonicalSetOn`: a finite subset `M : Finset α` is canonical under
  `Δ : α → β`, i.e., either monochromatic or rainbow.
- `PaperLib.Finset.exists_isCanonicalSetOn_of_card_ge`,
  `PaperLib.Finset.exists_isCanonicalSetOn_of_lt_card`: canonical pigeonhole extraction of an
  `m`-element monochromatic or rainbow subset from any finite set `S` of cardinality at least
  `(m - 1) ^ 2 + 1` (or strictly above `(m - 1) ^ 2`).
- `PaperLib.Nat.IsErdosRadoOne`: the one-uniform canonical Ramsey predicate at host size `n` and
  target size `m`.
- `PaperLib.Nat.erdosRadoOne`: the one-uniform canonical Ramsey number $\mathrm{ER}_1(m)$, defined
  as the infimum `sInf {n : ℕ | PaperLib.Nat.IsErdosRadoOne n m}`.
- `PaperLib.Nat.not_isErdosRadoOne_sq_pred`: sharpness construction on `(m - 1) ^ 2` elements via
  the quotient block coloring `i ↦ i.val / (m - 1)`.
- `PaperLib.Nat.erdosRadoOne_eq`, `PaperLib.Nat.isLeast_erdosRadoOne`,
  `PaperLib.Nat.isLeast_pos_erdosRadoOne`, `PaperLib.Nat.erdosRadoOne_le_iff`: exact evaluation
  $\mathrm{ER}_1(m) = (m - 1)^2 + 1$ and threshold characterizations for $m \ge 1$.

## References

- P. Erdős and R. Rado, *A Combinatorial Theorem*, J. London Math. Soc. **25** (1950), 249–255,
  doi:10.1112/jlms/s1-25.4.249.
- H. Lefmann and V. Rödl, *On Erdős–Rado numbers*, Combinatorica **15** (1995), 85–104,
  doi:10.1007/BF01294461.
- R. L. Graham, B. L. Rothschild, and J. H. Spencer, *Ramsey Theory*, 2nd ed., Wiley, 1990,
  ISBN 0-471-50046-1.
-/

public section

namespace PaperLib.Finset

open _root_.Finset

/-! ### 1. Monochromatic Finite Subsets -/

section Mono

/-- A finite subset `M : Finset α` is monochromatic (constant) under a coloring `Δ : α → β` if
every pair of elements in `M` receives the same color under `Δ`. -/
def IsMonoSetOn {α β : Type*} (Δ : α → β) (M : Finset α) : Prop :=
  ∀ ⦃x : α⦄, x ∈ M → ∀ ⦃y : α⦄, y ∈ M → Δ x = Δ y

/-- Definitional equality for `PaperLib.Finset.IsMonoSetOn`. -/
lemma isMonoSetOn_def {α β : Type*} (Δ : α → β) (M : Finset α) :
    IsMonoSetOn Δ M = (∀ ⦃x : α⦄, x ∈ M → ∀ ⦃y : α⦄, y ∈ M → Δ x = Δ y) := by rfl

@[grind =]
lemma isMonoSetOn_iff {α β : Type*} {Δ : α → β} {M : Finset α} :
    IsMonoSetOn Δ M ↔ ∀ ⦃x : α⦄, x ∈ M → ∀ ⦃y : α⦄, y ∈ M → Δ x = Δ y := Iff.rfl

/-- The empty finset is vacuously monochromatic under every coloring. -/
theorem isMonoSetOn_empty {α β : Type*} (Δ : α → β) : IsMonoSetOn Δ (∅ : Finset α) := by
  simp [isMonoSetOn_iff]

/-- Every singleton finset is monochromatic under every coloring. -/
theorem isMonoSetOn_singleton {α β : Type*} (Δ : α → β) (x : α) :
    IsMonoSetOn Δ ({x} : Finset α) := by
  simp [isMonoSetOn_iff]

/-- Downward subset closure of `PaperLib.Finset.IsMonoSetOn`. -/
theorem IsMonoSetOn.subset {α β : Type*} {Δ : α → β} {M N : Finset α}
    (hM : IsMonoSetOn Δ M) (hNM : N ⊆ M) : IsMonoSetOn Δ N :=
  fun _ hx _ hy ↦ hM (hNM hx) (hNM hy)

/-- A nonempty finset `M` is monochromatic under `Δ` if and only if `Δ` takes a single constant
value across all elements of `M`. -/
theorem isMonoSetOn_iff_exists_const {α β : Type*} {Δ : α → β} {M : Finset α}
    (hM : M.Nonempty) : IsMonoSetOn Δ M ↔ ∃ c : β, ∀ x ∈ M, Δ x = c := by
  constructor
  · intro h
    obtain ⟨x₀, hx₀⟩ := hM
    exact ⟨Δ x₀, fun x hx ↦ h hx hx₀⟩
  · rintro ⟨c, hc⟩ x hx y hy
    exact (hc x hx).trans (hc y hy).symm

/-- Pushforward of `PaperLib.Finset.IsMonoSetOn` along an embedding `f : α' ↪ α`: if `M` is
monochromatic under `Δ ∘ f`, then `M.map f` is monochromatic under `Δ`. -/
theorem IsMonoSetOn.map {α' α β : Type*} {Δ : α → β} {M : Finset α'} {f : α' ↪ α}
    (hM : IsMonoSetOn (Δ ∘ f) M) : IsMonoSetOn Δ (M.map f) := by
  intro x hx y hy
  obtain ⟨x', hx', rfl⟩ := mem_map.mp hx
  obtain ⟨y', hy', rfl⟩ := mem_map.mp hy
  exact hM hx' hy'

/-- Pullback of `PaperLib.Finset.IsMonoSetOn` along an embedding `f : α' ↪ α`: if `M.map f` is
monochromatic under `Δ`, then `M` is monochromatic under `Δ ∘ f`. -/
theorem IsMonoSetOn.of_map {α' α β : Type*} {Δ : α → β} {M : Finset α'} {f : α' ↪ α}
    (hM : IsMonoSetOn Δ (M.map f)) : IsMonoSetOn (Δ ∘ f) M :=
  fun _ hx _ hy ↦ hM (mem_map_of_mem f hx) (mem_map_of_mem f hy)

/-- Equivalence between monochromaticity of `M.map f` under `Δ` and monochromaticity of `M` under
the pulled-back coloring `Δ ∘ f`. -/
theorem isMonoSetOn_map_iff {α' α β : Type*} {Δ : α → β} {M : Finset α'} {f : α' ↪ α} :
    IsMonoSetOn Δ (M.map f) ↔ IsMonoSetOn (Δ ∘ f) M :=
  ⟨IsMonoSetOn.of_map, IsMonoSetOn.map⟩

/-- Post-composing a coloring `Δ` with any map `g : β → γ` preserves monochromaticity. -/
theorem IsMonoSetOn.comp_left {α β γ : Type*} {Δ : α → β} {M : Finset α}
    (hM : IsMonoSetOn Δ M) (g : β → γ) : IsMonoSetOn (g ∘ Δ) M :=
  fun _ hx _ hy ↦ congrArg g (hM hx hy)

/-- If `g : β → γ` is injective on the image `Δ '' (M : Set α)`, then `g ∘ Δ` and `Δ` have the
same monochromaticity on `M`. -/
theorem isMonoSetOn_comp_iff {α β γ : Type*} {Δ : α → β} {g : β → γ} {M : Finset α}
    (hg : Set.InjOn g (Δ '' (M : Set α))) : IsMonoSetOn (g ∘ Δ) M ↔ IsMonoSetOn Δ M :=
  ⟨fun h _ hx _ hy ↦ hg ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩ (h hx hy), fun h ↦ h.comp_left g⟩

end Mono

/-! ### 2. Rainbow Finite Subsets -/

section Rainbow

/-- A finite subset `M : Finset α` is rainbow under a coloring `Δ : α → β` if `Δ` is injective on
`M`, i.e., distinct elements of `M` receive distinct colors. -/
def IsRainbowSetOn {α β : Type*} (Δ : α → β) (M : Finset α) : Prop :=
  ∀ ⦃x : α⦄, x ∈ M → ∀ ⦃y : α⦄, y ∈ M → Δ x = Δ y → x = y

/-- Definitional equality for `PaperLib.Finset.IsRainbowSetOn`. -/
lemma isRainbowSetOn_def {α β : Type*} (Δ : α → β) (M : Finset α) :
    IsRainbowSetOn Δ M = (∀ ⦃x : α⦄, x ∈ M → ∀ ⦃y : α⦄, y ∈ M → Δ x = Δ y → x = y) := by rfl

@[grind =]
lemma isRainbowSetOn_iff {α β : Type*} {Δ : α → β} {M : Finset α} :
    IsRainbowSetOn Δ M ↔ ∀ ⦃x : α⦄, x ∈ M → ∀ ⦃y : α⦄, y ∈ M → Δ x = Δ y → x = y := Iff.rfl

/-- Rainbowness of `M : Finset α` under `Δ` is equivalent to `Set.InjOn Δ (M : Set α)`. -/
theorem isRainbowSetOn_iff_injOn {α β : Type*} {Δ : α → β} {M : Finset α} :
    IsRainbowSetOn Δ M ↔ Set.InjOn Δ (M : Set α) := Iff.rfl

/-- The empty finset is vacuously rainbow under every coloring. -/
theorem isRainbowSetOn_empty {α β : Type*} (Δ : α → β) : IsRainbowSetOn Δ (∅ : Finset α) := by
  simp [isRainbowSetOn_iff]

/-- Every singleton finset is rainbow under every coloring. -/
theorem isRainbowSetOn_singleton {α β : Type*} (Δ : α → β) (x : α) :
    IsRainbowSetOn Δ ({x} : Finset α) := by
  simp [isRainbowSetOn_iff]

/-- Downward subset closure of `PaperLib.Finset.IsRainbowSetOn`. -/
theorem IsRainbowSetOn.subset {α β : Type*} {Δ : α → β} {M N : Finset α}
    (hM : IsRainbowSetOn Δ M) (hNM : N ⊆ M) : IsRainbowSetOn Δ N :=
  fun _ hx _ hy hxy ↦ hM (hNM hx) (hNM hy) hxy

/-- On a rainbow finset `M`, the color image `M.image Δ` has the same cardinality as `M`. -/
theorem IsRainbowSetOn.card_image_eq {α β : Type*} [DecidableEq β] {Δ : α → β} {M : Finset α}
    (hM : IsRainbowSetOn Δ M) : (M.image Δ).card = M.card :=
  card_image_of_injOn (isRainbowSetOn_iff_injOn.mp hM)

/-- Equivalence between `(M.image Δ).card = M.card` and `PaperLib.Finset.IsRainbowSetOn Δ M`. -/
theorem isRainbowSetOn_iff_card_image_eq {α β : Type*} [DecidableEq β] {Δ : α → β}
    {M : Finset α} : IsRainbowSetOn Δ M ↔ (M.image Δ).card = M.card :=
  isRainbowSetOn_iff_injOn.trans card_image_iff.symm

/-- Pushforward of `PaperLib.Finset.IsRainbowSetOn` along an embedding `f : α' ↪ α`: if `M` is
rainbow under `Δ ∘ f`, then `M.map f` is rainbow under `Δ`. -/
theorem IsRainbowSetOn.map {α' α β : Type*} {Δ : α → β} {M : Finset α'} {f : α' ↪ α}
    (hM : IsRainbowSetOn (Δ ∘ f) M) : IsRainbowSetOn Δ (M.map f) := by
  intro x hx y hy hxy
  obtain ⟨x', hx', rfl⟩ := mem_map.mp hx
  obtain ⟨y', hy', rfl⟩ := mem_map.mp hy
  exact congrArg f (hM hx' hy' hxy)

/-- Pullback of `PaperLib.Finset.IsRainbowSetOn` along an embedding `f : α' ↪ α`: if `M.map f` is
rainbow under `Δ`, then `M` is rainbow under `Δ ∘ f`. -/
theorem IsRainbowSetOn.of_map {α' α β : Type*} {Δ : α → β} {M : Finset α'} {f : α' ↪ α}
    (hM : IsRainbowSetOn Δ (M.map f)) : IsRainbowSetOn (Δ ∘ f) M :=
  fun _ hx _ hy hxy ↦ f.injective (hM (mem_map_of_mem f hx) (mem_map_of_mem f hy) hxy)

/-- Equivalence between rainbowness of `M.map f` under `Δ` and rainbowness of `M` under the
pulled-back coloring `Δ ∘ f`. -/
theorem isRainbowSetOn_map_iff {α' α β : Type*} {Δ : α → β} {M : Finset α'} {f : α' ↪ α} :
    IsRainbowSetOn Δ (M.map f) ↔ IsRainbowSetOn (Δ ∘ f) M :=
  ⟨IsRainbowSetOn.of_map, IsRainbowSetOn.map⟩

/-- If `g : β → γ` is injective on `Δ '' (M : Set α)`, then `g ∘ Δ` and `Δ` have the same
rainbowness on `M`. -/
theorem isRainbowSetOn_comp_iff {α β γ : Type*} {Δ : α → β} {g : β → γ} {M : Finset α}
    (hg : Set.InjOn g (Δ '' (M : Set α))) : IsRainbowSetOn (g ∘ Δ) M ↔ IsRainbowSetOn Δ M :=
  ⟨fun h _ hx _ hy hxy ↦ h hx hy (congrArg g hxy),
    fun h _ hx _ hy hgxy ↦ h hx hy (hg ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩ hgxy)⟩

end Rainbow

/-! ### 3. Canonical One-Uniform Subsets and Pigeonhole Extraction -/

section Canonical

/-- A finite subset `M : Finset α` is canonical under a coloring `Δ : α → β` if `M` is either
monochromatic under `Δ` or rainbow under `Δ`. -/
def IsCanonicalSetOn {α β : Type*} (Δ : α → β) (M : Finset α) : Prop :=
  IsMonoSetOn Δ M ∨ IsRainbowSetOn Δ M

/-- Definitional equality for `PaperLib.Finset.IsCanonicalSetOn`. -/
lemma isCanonicalSetOn_def {α β : Type*} (Δ : α → β) (M : Finset α) :
    IsCanonicalSetOn Δ M = (IsMonoSetOn Δ M ∨ IsRainbowSetOn Δ M) := by rfl

@[simp, grind =]
lemma isCanonicalSetOn_iff {α β : Type*} {Δ : α → β} {M : Finset α} :
    IsCanonicalSetOn Δ M ↔ IsMonoSetOn Δ M ∨ IsRainbowSetOn Δ M := Iff.rfl

/-- The empty finset is canonical under every coloring. -/
theorem isCanonicalSetOn_empty {α β : Type*} (Δ : α → β) :
    IsCanonicalSetOn Δ (∅ : Finset α) :=
  Or.inl (isMonoSetOn_empty Δ)

/-- Every singleton finset is canonical under every coloring. -/
theorem isCanonicalSetOn_singleton {α β : Type*} (Δ : α → β) (x : α) :
    IsCanonicalSetOn Δ ({x} : Finset α) :=
  Or.inl (isMonoSetOn_singleton Δ x)

/-- Downward subset closure of `PaperLib.Finset.IsCanonicalSetOn`. -/
theorem IsCanonicalSetOn.subset {α β : Type*} {Δ : α → β} {M N : Finset α}
    (hM : IsCanonicalSetOn Δ M) (hNM : N ⊆ M) : IsCanonicalSetOn Δ N :=
  hM.elim (fun h ↦ Or.inl (h.subset hNM)) (fun h ↦ Or.inr (h.subset hNM))

/-- Pushforward of `PaperLib.Finset.IsCanonicalSetOn` along an embedding `f : α' ↪ α`. -/
theorem IsCanonicalSetOn.map {α' α β : Type*} {Δ : α → β} {M : Finset α'} {f : α' ↪ α}
    (hM : IsCanonicalSetOn (Δ ∘ f) M) : IsCanonicalSetOn Δ (M.map f) :=
  hM.elim (fun h ↦ Or.inl h.map) (fun h ↦ Or.inr h.map)

/-- Pullback of `PaperLib.Finset.IsCanonicalSetOn` along an embedding `f : α' ↪ α`. -/
theorem IsCanonicalSetOn.of_map {α' α β : Type*} {Δ : α → β} {M : Finset α'} {f : α' ↪ α}
    (hM : IsCanonicalSetOn Δ (M.map f)) : IsCanonicalSetOn (Δ ∘ f) M :=
  hM.elim (fun h ↦ Or.inl h.of_map) (fun h ↦ Or.inr h.of_map)

/-- Equivalence between canonicity of `M.map f` under `Δ` and canonicity of `M` under `Δ ∘ f`. -/
theorem isCanonicalSetOn_map_iff {α' α β : Type*} {Δ : α → β} {M : Finset α'} {f : α' ↪ α} :
    IsCanonicalSetOn Δ (M.map f) ↔ IsCanonicalSetOn (Δ ∘ f) M :=
  ⟨IsCanonicalSetOn.of_map, IsCanonicalSetOn.map⟩

/-- If `g : β → γ` is injective on `Δ '' (M : Set α)`, then `g ∘ Δ` and `Δ` have the same
canonical subsets on `M`. -/
theorem isCanonicalSetOn_comp_iff {α β γ : Type*} {Δ : α → β} {g : β → γ} {M : Finset α}
    (hg : Set.InjOn g (Δ '' (M : Set α))) :
    IsCanonicalSetOn (g ∘ Δ) M ↔ IsCanonicalSetOn Δ M :=
  or_congr (isMonoSetOn_comp_iff hg) (isRainbowSetOn_comp_iff hg)

/-- Every finset of cardinality at most `1` is canonical under every coloring. -/
theorem isCanonicalSetOn_of_card_le_one {α β : Type*} {Δ : α → β} {M : Finset α}
    (hM : M.card ≤ 1) : IsCanonicalSetOn Δ M :=
  Or.inl fun _ hx _ hy ↦ congrArg Δ (card_le_one.mp hM _ hx _ hy)

/-- Canonical pigeonhole principle: for every `m ≥ 1`, every finite set `S : Finset α` with
`(m - 1) ^ 2 + 1 ≤ S.card`, and every coloring `Δ : α → β` into an arbitrary type `β`, there
exists an `m`-element subset `M ⊆ S` that is either monochromatic or rainbow under `Δ`. -/
theorem exists_isCanonicalSetOn_of_card_ge {α β : Type*} {S : Finset α} {m : ℕ}
    (hm : 1 ≤ m) (hS : (m - 1) ^ 2 + 1 ≤ S.card) (Δ : α → β) :
    ∃ M ⊆ S, M.card = m ∧ IsCanonicalSetOn Δ M := by
  classical
  by_cases himg : m ≤ (S.image Δ).card
  · obtain ⟨B, hBS, hBcard⟩ := exists_subset_card_eq himg
    have hmem : ∀ b ∈ B, ∃ x ∈ S, Δ x = b := fun b hb ↦ mem_image.mp (hBS hb)
    let g : {b : β // b ∈ B} → α := fun b ↦ Classical.choose (hmem b.1 b.2)
    have hgS : ∀ b : {b : β // b ∈ B}, g b ∈ S :=
      fun b ↦ (Classical.choose_spec (hmem b.1 b.2)).1
    have hgΔ : ∀ b : {b : β // b ∈ B}, Δ (g b) = b.1 :=
      fun b ↦ (Classical.choose_spec (hmem b.1 b.2)).2
    have hginj : Function.Injective g := fun b₁ b₂ h ↦
      Subtype.ext ((hgΔ b₁).symm.trans ((congrArg Δ h).trans (hgΔ b₂)))
    let M : Finset α := B.attach.map ⟨g, hginj⟩
    refine ⟨M, ?_, ?_, Or.inr ?_⟩
    · intro x hx
      obtain ⟨b, _, rfl⟩ := mem_map.mp hx
      exact hgS b
    · simp only [M, card_map, card_attach, hBcard]
    · intro x hx y hy hxy
      obtain ⟨b₁, _, rfl⟩ := mem_map.mp hx
      obtain ⟨b₂, _, rfl⟩ := mem_map.mp hy
      have hb : b₁ = b₂ := Subtype.ext ((hgΔ b₁).symm.trans (hxy.trans (hgΔ b₂)))
      exact congrArg g hb
  · have hmul : (S.image Δ).card * (m - 1) < S.card := by
      have himg' : (S.image Δ).card ≤ m - 1 := by omega
      have hle : (S.image Δ).card * (m - 1) ≤ (m - 1) ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul_right (m - 1) himg'
      omega
    obtain ⟨b, _, hfib⟩ :=
      exists_lt_card_fiber_of_mul_lt_card_of_maps_to (fun x hx ↦ mem_image_of_mem Δ hx) hmul
    have hfib' : m ≤ (S.filter (fun x ↦ Δ x = b)).card := by omega
    obtain ⟨M, hMS, hMcard⟩ := exists_subset_card_eq hfib'
    refine ⟨M, hMS.trans (filter_subset _ S), hMcard, Or.inl fun x hx y hy ↦ ?_⟩
    exact (mem_filter.mp (hMS hx)).2.trans (mem_filter.mp (hMS hy)).2.symm

/-- Strict-inequality form of the canonical pigeonhole principle: for every `m : ℕ`, every finite
set `S : Finset α` with `(m - 1) ^ 2 < S.card`, and every coloring `Δ : α → β`, there exists an
`m`-element canonical subset `M ⊆ S`. -/
theorem exists_isCanonicalSetOn_of_lt_card {α β : Type*} {S : Finset α} {m : ℕ}
    (hS : (m - 1) ^ 2 < S.card) (Δ : α → β) :
    ∃ M ⊆ S, M.card = m ∧ IsCanonicalSetOn Δ M := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨∅, empty_subset S, card_empty, isCanonicalSetOn_empty Δ⟩
  · exact exists_isCanonicalSetOn_of_card_ge hm (by omega) Δ

end Canonical

end PaperLib.Finset

namespace PaperLib.Nat

open _root_.Nat

/-! ### 4. The One-Uniform Canonical Ramsey Predicate and Exact Threshold -/

/-- One-uniform canonical Ramsey predicate: `PaperLib.Nat.IsErdosRadoOne n m` holds if every
`ℕ`-valued coloring `Δ : Fin n → ℕ` admits an `m`-element subset `M : Finset (Fin n)` that is
canonical (monochromatic or rainbow) under `Δ`. -/
def IsErdosRadoOne (n m : ℕ) : Prop :=
  ∀ Δ : Fin n → ℕ, ∃ M : Finset (Fin n), M.card = m ∧ PaperLib.Finset.IsCanonicalSetOn Δ M

/-- Definitional equality for `PaperLib.Nat.IsErdosRadoOne`. -/
lemma isErdosRadoOne_def (n m : ℕ) :
    IsErdosRadoOne n m =
      (∀ Δ : Fin n → ℕ,
        ∃ M : Finset (Fin n), M.card = m ∧ PaperLib.Finset.IsCanonicalSetOn Δ M) := by
  rfl

@[grind =]
lemma isErdosRadoOne_iff {n m : ℕ} :
    IsErdosRadoOne n m ↔
      ∀ Δ : Fin n → ℕ,
        ∃ M : Finset (Fin n), M.card = m ∧ PaperLib.Finset.IsCanonicalSetOn Δ M := Iff.rfl

/-- Upward monotonicity of `PaperLib.Nat.IsErdosRadoOne` in the host size `n`. -/
theorem IsErdosRadoOne.mono_left {n n' m : ℕ} (h : IsErdosRadoOne n m) (hnn' : n ≤ n') :
    IsErdosRadoOne n' m := by
  intro Δ
  let f : Fin n ↪ Fin n' := Fin.castLEEmb hnn'
  obtain ⟨M, hcard, hcan⟩ := h (Δ ∘ f)
  exact ⟨M.map f, (_root_.Finset.card_map f).trans hcard, hcan.map⟩

/-- Palette polymorphism for `PaperLib.Nat.IsErdosRadoOne`: testing `ℕ`-valued colorings on
`Fin n` is equivalent to testing colorings into any type `β : Type u`, because the image of
`Fin n` is finite and embeds injectively into `ℕ`. -/
theorem isErdosRadoOne_iff_forall_type.{u} {n m : ℕ} :
    IsErdosRadoOne n m ↔
      ∀ (β : Type u) (Δ : Fin n → β),
        ∃ M : Finset (Fin n), M.card = m ∧ PaperLib.Finset.IsCanonicalSetOn Δ M := by
  constructor
  · intro h β Δ
    classical
    let I : Finset β := _root_.Finset.univ.image Δ
    let e := Fintype.equivFin {b : β // b ∈ I}
    let Δ' : Fin n → ℕ :=
      fun i ↦ (e ⟨Δ i, _root_.Finset.mem_image_of_mem Δ (_root_.Finset.mem_univ i)⟩).val
    have hEq : ∀ i j : Fin n, Δ' i = Δ' j ↔ Δ i = Δ j := fun i j ↦ by
      simp only [Δ', Fin.val_inj, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq]
    obtain ⟨M, hcard, hcan⟩ := h Δ'
    refine ⟨M, hcard, ?_⟩
    rcases hcan with hmono | hrain
    · exact Or.inl fun i hi j hj ↦ (hEq i j).mp (hmono hi hj)
    · exact Or.inr fun i hi j hj hij ↦ hrain hi hj ((hEq i j).mpr hij)
  · intro h Δ
    obtain ⟨M, hcard, hcan⟩ := h (ULift.{u} ℕ) (ULift.up ∘ Δ)
    have hinj : Set.InjOn (ULift.up : ℕ → ULift.{u} ℕ) (Δ '' (M : Set (Fin n))) :=
      fun _ _ _ _ hxy ↦ ULift.up_injective hxy
    exact ⟨M, hcard, (PaperLib.Finset.isCanonicalSetOn_comp_iff hinj).mp hcan⟩

/-- Interval formulation of `PaperLib.Nat.IsErdosRadoOne` on `[n] = Finset.Icc 1 n`. -/
theorem isErdosRadoOne_iff_icc {n m : ℕ} :
    IsErdosRadoOne n m ↔
      ∀ Δ : ℕ → ℕ,
        ∃ M ⊆ _root_.Finset.Icc 1 n, M.card = m ∧ PaperLib.Finset.IsCanonicalSetOn Δ M := by
  let f : Fin n ↪ ℕ := ⟨fun i ↦ i.val + 1, fun i j hij ↦ by
    dsimp only at hij
    exact Fin.ext (by omega)⟩
  have hf_apply : ∀ i : Fin n, f i = i.val + 1 := fun _ ↦ rfl
  have hf_mem : ∀ i : Fin n, f i ∈ _root_.Finset.Icc 1 n := fun i ↦ by
    rw [hf_apply, _root_.Finset.mem_Icc]
    omega
  constructor
  · intro h Δ
    obtain ⟨M, hcard, hcan⟩ := h (Δ ∘ f)
    refine ⟨M.map f, ?_, (_root_.Finset.card_map f).trans hcard, hcan.map⟩
    intro k hk
    obtain ⟨i, _, rfl⟩ := _root_.Finset.mem_map.mp hk
    exact hf_mem i
  · intro h Δ
    let Δ' : ℕ → ℕ := fun k ↦ if hk : 1 ≤ k ∧ k ≤ n then Δ ⟨k - 1, by omega⟩ else 0
    have hcomp : Δ' ∘ f = Δ := by
      funext i
      have hi : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ n := by omega
      change (if hk : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ n then Δ ⟨i.val + 1 - 1, _⟩ else 0) = Δ i
      simp only [hi, and_self, ↓reduceDIte, _root_.Nat.add_sub_cancel, Fin.eta]
    obtain ⟨M', hM'sub, hM'card, hM'can⟩ := h Δ'
    let M : Finset (Fin n) := _root_.Finset.univ.filter (fun i ↦ f i ∈ M')
    have hmap : M.map f = M' := by
      ext k
      simp only [M, _root_.Finset.mem_map, _root_.Finset.mem_filter,
        _root_.Finset.mem_univ, true_and]
      refine ⟨fun ⟨_, hi, hik⟩ ↦ hik ▸ hi, fun hk ↦ ?_⟩
      have hkIcc : 1 ≤ k ∧ k ≤ n := _root_.Finset.mem_Icc.mp (hM'sub hk)
      have hfk : f ⟨k - 1, by omega⟩ = k := by
        change (k - 1) + 1 = k
        omega
      exact ⟨⟨k - 1, by omega⟩, hfk.symm ▸ hk, hfk⟩
    have hcard : M.card = m := by
      rw [← _root_.Finset.card_map f, hmap, hM'card]
    have hcan : PaperLib.Finset.IsCanonicalSetOn Δ M := by
      rw [← hcomp]
      exact (hmap ▸ hM'can).of_map
    exact ⟨M, hcard, hcan⟩

/-- At target size `0`, every host size `n` trivially satisfies
`PaperLib.Nat.IsErdosRadoOne n 0`. -/
theorem isErdosRadoOne_zero_right (n : ℕ) : IsErdosRadoOne n 0 :=
  fun Δ ↦ ⟨∅, _root_.Finset.card_empty, PaperLib.Finset.isCanonicalSetOn_empty Δ⟩

/-- Sufficiency at `(m - 1) ^ 2 + 1`: every coloring of `Fin ((m - 1) ^ 2 + 1)` admits an
`m`-element canonical subset. -/
theorem isErdosRadoOne_sq_pred_succ (m : ℕ) : IsErdosRadoOne ((m - 1) ^ 2 + 1) m := by
  intro Δ
  have hlt : (m - 1) ^ 2 < (_root_.Finset.univ : Finset (Fin ((m - 1) ^ 2 + 1))).card := by
    simp only [_root_.Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨M, _, hcard, hcan⟩ := PaperLib.Finset.exists_isCanonicalSetOn_of_lt_card hlt Δ
  exact ⟨M, hcard, hcan⟩

/-- Sharpness at `(m - 1) ^ 2`: for every `m ≥ 1`, partitioning `Fin ((m - 1) ^ 2)` into `m - 1`
blocks of size `m - 1` via `i ↦ i.val / (m - 1)` avoids both monochromatic and rainbow subsets of
cardinality `m`. -/
theorem not_isErdosRadoOne_sq_pred {m : ℕ} (hm : 1 ≤ m) : ¬ IsErdosRadoOne ((m - 1) ^ 2) m := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · change ¬ IsErdosRadoOne 0 1
    intro h
    obtain ⟨M, hcard, _⟩ := h (fun _ ↦ 0)
    have hM : M = ∅ := _root_.Finset.eq_empty_of_isEmpty M
    rw [hM, _root_.Finset.card_empty] at hcard
    omega
  · intro h
    let k : ℕ := m - 1
    have hk : 1 ≤ k := by omega
    let Δ : Fin (k ^ 2) → ℕ := fun i ↦ i.val / k
    obtain ⟨M, hcard, hcan⟩ := h Δ
    have hcard_k : M.card = k + 1 := by omega
    rcases hcan with hmono | hrain
    · have hne : M.Nonempty := _root_.Finset.card_pos.mp (by omega)
      obtain ⟨q, hq⟩ := (PaperLib.Finset.isMonoSetOn_iff_exists_const hne).mp hmono
      let r : Fin (k ^ 2) → ℕ := fun i ↦ i.val % k
      have hinj : Set.InjOn r (M : Set (Fin (k ^ 2))) := by
        intro i hi j hj hij
        have hqi : i.val / k = q := hq i hi
        have hqj : j.val / k = q := hq j hj
        apply Fin.ext
        have hdi := _root_.Nat.div_add_mod i.val k
        have hdj := _root_.Nat.div_add_mod j.val k
        have hri : i.val % k = j.val % k := hij
        rw [hqi] at hdi
        rw [hqj, ← hri] at hdj
        exact hdi.symm.trans hdj
      have hsub : M.image r ⊆ _root_.Finset.range k := by
        intro x hx
        obtain ⟨i, _, rfl⟩ := _root_.Finset.mem_image.mp hx
        exact _root_.Finset.mem_range.mpr (_root_.Nat.mod_lt i.val hk)
      have hle : M.card ≤ k := by
        calc M.card
          _ = (M.image r).card := (_root_.Finset.card_image_of_injOn hinj).symm
          _ ≤ (_root_.Finset.range k).card := _root_.Finset.card_le_card hsub
          _ = k := _root_.Finset.card_range k
      omega
    · have hsub : M.image Δ ⊆ _root_.Finset.range k := by
        intro x hx
        obtain ⟨i, _, rfl⟩ := _root_.Finset.mem_image.mp hx
        have hilt : i.val < k * k := by
          simpa only [sq] using i.isLt
        exact _root_.Finset.mem_range.mpr (_root_.Nat.div_lt_of_lt_mul hilt)
      have hle : M.card ≤ k := by
        calc M.card
          _ = (M.image Δ).card := hrain.card_image_eq.symm
          _ ≤ (_root_.Finset.range k).card := _root_.Finset.card_le_card hsub
          _ = k := _root_.Finset.card_range k
      omega

/-- The one-uniform canonical Ramsey number $\mathrm{ER}_1(m)$, defined as the least natural
number `n` satisfying `PaperLib.Nat.IsErdosRadoOne n m`. -/
noncomputable def erdosRadoOne (m : ℕ) : ℕ :=
  sInf {n : ℕ | IsErdosRadoOne n m}

/-- Definitional equality for `PaperLib.Nat.erdosRadoOne`. -/
lemma erdosRadoOne_def (m : ℕ) : erdosRadoOne m = sInf {n : ℕ | IsErdosRadoOne n m} := by rfl

/-- Degenerate evaluation at `m = 0`: `PaperLib.Nat.erdosRadoOne 0 = 0`. -/
@[simp]
theorem erdosRadoOne_zero : erdosRadoOne 0 = 0 :=
  _root_.Nat.sInf_eq_zero.mpr (Or.inl (isErdosRadoOne_zero_right 0))

/-- Exact evaluation of the one-uniform canonical Ramsey number: for every `m ≥ 1`,
`PaperLib.Nat.erdosRadoOne m = (m - 1) ^ 2 + 1`. -/
theorem erdosRadoOne_eq {m : ℕ} (hm : 1 ≤ m) : erdosRadoOne m = (m - 1) ^ 2 + 1 := by
  have hup : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ →
      k₁ ∈ {n : ℕ | IsErdosRadoOne n m} → k₂ ∈ {n : ℕ | IsErdosRadoOne n m} :=
    fun _ _ hk h₁ ↦ h₁.mono_left hk
  rw [erdosRadoOne_def, _root_.Nat.sInf_upward_closed_eq_succ_iff hup ((m - 1) ^ 2)]
  exact ⟨isErdosRadoOne_sq_pred_succ m, not_isErdosRadoOne_sq_pred hm⟩

/-- Base evaluation at `m = 1`: `PaperLib.Nat.erdosRadoOne 1 = 1`. -/
@[simp]
theorem erdosRadoOne_one : erdosRadoOne 1 = 1 := by
  simpa using erdosRadoOne_eq le_rfl

/-- `(m - 1) ^ 2 + 1` is the least natural number `n` satisfying
`PaperLib.Nat.IsErdosRadoOne n m` for every `m ≥ 1`. -/
theorem isLeast_erdosRadoOne {m : ℕ} (hm : 1 ≤ m) :
    IsLeast {n : ℕ | IsErdosRadoOne n m} ((m - 1) ^ 2 + 1) := by
  refine ⟨isErdosRadoOne_sq_pred_succ m, fun n hn ↦ ?_⟩
  have hle : erdosRadoOne m ≤ n := _root_.Nat.sInf_le hn
  rwa [erdosRadoOne_eq hm] at hle

/-- `(m - 1) ^ 2 + 1` is the least positive integer `n ≥ 1` satisfying
`PaperLib.Nat.IsErdosRadoOne n m` for every `m ≥ 1`. -/
theorem isLeast_pos_erdosRadoOne {m : ℕ} (hm : 1 ≤ m) :
    IsLeast {n : ℕ | 1 ≤ n ∧ IsErdosRadoOne n m} ((m - 1) ^ 2 + 1) :=
  ⟨⟨by omega, isErdosRadoOne_sq_pred_succ m⟩, fun _ hn ↦ (isLeast_erdosRadoOne hm).2 hn.2⟩

/-- Threshold characterization: for `m ≥ 1`, `PaperLib.Nat.erdosRadoOne m ≤ n` holds if and only
if `PaperLib.Nat.IsErdosRadoOne n m` holds. -/
theorem erdosRadoOne_le_iff {n m : ℕ} (hm : 1 ≤ m) :
    erdosRadoOne m ≤ n ↔ IsErdosRadoOne n m := by
  rw [erdosRadoOne_eq hm]
  exact ⟨(isErdosRadoOne_sq_pred_succ m).mono_left, fun hn ↦ (isLeast_erdosRadoOne hm).2 hn⟩

end PaperLib.Nat
