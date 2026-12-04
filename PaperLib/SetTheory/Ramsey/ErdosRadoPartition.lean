module

public import PaperLib.SetTheory.Cardinal.ErdosRado
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.PiLex
public import Mathlib.SetTheory.Cardinal.Continuum

import PaperLib.Combinatorics.HalesJewett.ShelahVariableWord.ShelahHalesJewett
import PaperLib.SetTheory.Ultrafilter.EllisIdempotentHindman
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Map
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Cofinality.Basic
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.SetTheory.Ordinal.FundamentalSequence
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.Compactness.Compact

/-!
# Erdős–Rado Stepping-Up, Sierpiński Coloring, Erdős–Dushnik–Miller, and Carlson–Simpson

This module develops four central pillars of infinite and finite-word Ramsey theory over standard
Lean axioms:

1. **End-homogeneous ramification stepping-up and transfinite Erdős–Rado** (`IsEndHomogeneous`,
   `erdosRadoTheorem_bethRPlus_monochromaticSucc`): formalizes end-homogeneity on linear orders,
   the ramification-tree extraction and contraction bridge, and the full transfinite Erdős–Rado
   partition theorem `(\beth_r(\kappa))^+ \to (\kappa^+)^{r+1}_\kappa` together with pair,
   countable, and continuum specializations.
2. **Sharpness via Sierpiński's explicit coloring** (`sierpinskiColoring`,
   `sierpinskiColoring_continuumPairs_noUncountMono`): compares a well-ordering with lexicographic
   order `Pi.Lex` on `α → Bool`, establishes the transfinite no-`StrictMono` / no-`StrictAnti`
   theorem into `Lex (β.ToType → Bool)` for `β.card ≤ κ`, and deduces `2^κ ↛ (κ⁺)²_2` and
   `𝔠 ↛ (ℵ₁)²_2`.
3. **Erdős–Dushnik–Miller theorem** (`PairAsymmArrow`, `erdosDushnikMiller_infinite`): proves
   `κ → (κ, ω)²` for all infinite cardinals `κ`, handling regular cardinals by transfinite
   neighborhood avoidance and singular cardinals by well-founded recursion along a cofinal
   sequence of regular cardinals.
4. **Carlson–Simpson infinite variable-word Hales–Jewett theorem** (`VariableWord`,
   `carlsonSimpson_dualRamsey_variableWordHales`): uses finite Hales–Jewett, compactness in
   `Ultrafilter (VariableWord A)`, and the Ellis–Numakura idempotent lemma to construct an infinite
   sequence of variable words with monochromatic strictly increasing concatenations.
-/

namespace PaperLib.SetTheory.Ramsey

public section

open Function Order Ordinal Set
open scoped Cardinal

universe u

/-! ## Section 1: Ramification End-Homogeneity, Stepping-Up, and Full Transfinite Erdős–Rado -/

section EndHomogeneity

variable {X Y Θ : Type*}

/-- A subset `H : Set X` of a linear order `X` is end-homogeneous for a coloring
`c : {s : Finset X // s.card = r + 1} → Θ` if for every `r`-element subset `s ⊆ H`, the color of
`insert y s` is independent of `y ∈ H` strictly above `s`. -/
@[expose] def IsEndHomogeneous [LinearOrder X] (r : ℕ)
    (c : {s : Finset X // s.card = r + 1} → Θ) (H : Set X) : Prop :=
  ∀ (s : Finset X) (hs : s.card = r), (s : Set X) ⊆ H →
    ∀ y₁ ∈ H, ∀ y₂ ∈ H,
      ∀ (hy₁ : ∀ x ∈ s, x < y₁) (hy₂ : ∀ x ∈ s, x < y₂),
        c ⟨insert y₁ s, by
          rw [Finset.card_insert_of_notMem (fun h ↦ (hy₁ y₁ h).false), hs]⟩ =
        c ⟨insert y₂ s, by
          rw [Finset.card_insert_of_notMem (fun h ↦ (hy₂ y₂ h).false), hs]⟩

/-- Definitional unfolding of `IsEndHomogeneous`. -/
theorem isEndHomogeneous_def [LinearOrder X] (r : ℕ)
    (c : {s : Finset X // s.card = r + 1} → Θ) (H : Set X) :
    IsEndHomogeneous r c H = ∀ (s : Finset X) (hs : s.card = r), (s : Set X) ⊆ H →
      ∀ y₁ ∈ H, ∀ y₂ ∈ H, ∀ (hy₁ : ∀ x ∈ s, x < y₁) (hy₂ : ∀ x ∈ s, x < y₂),
        c ⟨insert y₁ s, by rw [Finset.card_insert_of_notMem (fun h ↦ (hy₁ y₁ h).false), hs]⟩ =
        c ⟨insert y₂ s, by rw [Finset.card_insert_of_notMem (fun h ↦ (hy₂ y₂ h).false), hs]⟩ :=
  rfl

/-- Characterization of `IsEndHomogeneous`. -/
@[grind =]
theorem isEndHomogeneous_iff [LinearOrder X] {r : ℕ}
    {c : {s : Finset X // s.card = r + 1} → Θ} {H : Set X} :
    IsEndHomogeneous r c H ↔ ∀ (s : Finset X) (hs : s.card = r), (s : Set X) ⊆ H →
      ∀ y₁ ∈ H, ∀ y₂ ∈ H, ∀ (hy₁ : ∀ x ∈ s, x < y₁) (hy₂ : ∀ x ∈ s, x < y₂),
        c ⟨insert y₁ s, by rw [Finset.card_insert_of_notMem (fun h ↦ (hy₁ y₁ h).false), hs]⟩ =
        c ⟨insert y₂ s, by rw [Finset.card_insert_of_notMem (fun h ↦ (hy₂ y₂ h).false), hs]⟩ :=
  Iff.rfl

/-- End-homogeneity is downward closed under subset inclusion. -/
@[gcongr]
theorem IsEndHomogeneous.mono [LinearOrder X] {r : ℕ}
    {c : {s : Finset X // s.card = r + 1} → Θ} {H H' : Set X}
    (hH' : H' ⊆ H) (hH : IsEndHomogeneous r c H) : IsEndHomogeneous r c H' :=
  fun s hs hsH' y₁ hy₁ y₂ hy₂ hy₁lt hy₂lt ↦
    hH s hs (hsH'.trans hH') y₁ (hH' hy₁) y₂ (hH' hy₂) hy₁lt hy₂lt

/-- Monochromaticity implies end-homogeneity for every `(r + 1)`-coloring on a linear order. -/
theorem isEndHomogeneous_of_isMonochromatic [LinearOrder X] {r : ℕ}
    {c : {s : Finset X // s.card = r + 1} → Θ} {H : Set X}
    (hH : Set.IsMonochromatic (r + 1) c H) : IsEndHomogeneous r c H := by
  obtain ⟨col, hcol⟩ := Set.isMonochromatic_iff.mp hH
  intro s hs hsH y₁ hy₁ y₂ hy₂ hy₁lt hy₂lt
  have h1 := hcol ⟨insert y₁ s, by
      rw [Finset.card_insert_of_notMem (fun h ↦ (hy₁lt y₁ h).false), hs]⟩
    (by rw [Finset.coe_insert]; exact Set.insert_subset_iff.mpr ⟨hy₁, hsH⟩)
  have h2 := hcol ⟨insert y₂ s, by
      rw [Finset.card_insert_of_notMem (fun h ↦ (hy₂lt y₂ h).false), hs]⟩
    (by rw [Finset.coe_insert]; exact Set.insert_subset_iff.mpr ⟨hy₂, hsH⟩)
  exact h1.trans h2.symm

/-- For `1`-element subsets (`r = 0`), end-homogeneity on a nonempty set is monochromaticity. -/
theorem isEndHomogeneous_zero_iff_isMonochromatic [LinearOrder X]
    {c : {s : Finset X // s.card = 1} → Θ} {H : Set X} (hHne : H.Nonempty) :
    IsEndHomogeneous 0 c H ↔ Set.IsMonochromatic 1 c H := by
  refine ⟨fun hEnd ↦ ?_, isEndHomogeneous_of_isMonochromatic⟩
  obtain ⟨y₀, hy₀⟩ := hHne
  refine Set.isMonochromatic_iff.mpr ⟨c ⟨{y₀}, Finset.card_singleton y₀⟩, fun s hs ↦ ?_⟩
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp s.2
  rw [show s = ⟨insert y ∅, by simp⟩ from Subtype.ext (by simp [hy]),
    show (⟨{y₀}, Finset.card_singleton y₀⟩ : {s : Finset X // s.card = 1}) =
      ⟨insert y₀ ∅, by simp⟩ from Subtype.ext (by simp)]
  exact hEnd ∅ Finset.card_empty (by simp) y (hs (hy ▸ Finset.mem_singleton_self y))
    y₀ hy₀ (by simp) (by simp)

/-- Concrete positive witness on `ℕ`: `{x, y} ↦ min x y` is `1`-end-homogeneous on `Set.univ`
yet not monochromatic. -/
theorem exists_nontrivial_nat_isEndHomogeneous :
    ∃ (c : {s : Finset ℕ // s.card = 2} → ℕ),
      IsEndHomogeneous 1 c Set.univ ∧ ¬ Set.IsMonochromatic 2 c Set.univ := by
  classical
  let c : {s : Finset ℕ // s.card = 2} → ℕ := fun s ↦ s.1.min' (Finset.card_pos.mp (by omega))
  refine ⟨c, ?_, fun hMono ↦ ?_⟩
  · intro s hs _ y₁ _ y₂ _ hy₁ hy₂
    have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
    have hmin : ∀ (y : ℕ) (hy : ∀ x ∈ s, x < y),
        c ⟨insert y s, by rw [Finset.card_insert_of_notMem (fun h ↦ (hy y h).false), hs]⟩ =
        s.min' hsne := fun y hy ↦ le_antisymm
      (Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.min'_mem s hsne)))
      (Finset.le_min' _ _ _ fun z hz ↦ (Finset.mem_insert.mp hz).elim
        (fun h ↦ h ▸ (hy _ (Finset.min'_mem s hsne)).le) (Finset.min'_le s z))
    exact (hmin y₁ hy₁).trans (hmin y₂ hy₂).symm
  · obtain ⟨col, hcol⟩ := Set.isMonochromatic_iff.mp hMono
    have h01 : c ⟨{0, 1}, by decide⟩ = col := hcol _ (Set.subset_univ _)
    have h23 : c ⟨{2, 3}, by decide⟩ = col := hcol _ (Set.subset_univ _)
    have hm01 : c ⟨{0, 1}, by decide⟩ = 0 := by simp [c]
    have hm23 : c ⟨{2, 3}, by decide⟩ = 2 := by simp [c]
    omega

/-- Concrete negative witness on `ℕ`: parity coloring fails end-homogeneity on `Set.univ`. -/
theorem exists_nontrivial_nat_not_isEndHomogeneous :
    ∃ (c : {s : Finset ℕ // s.card = 2} → Fin 2), ¬ IsEndHomogeneous 1 c Set.univ := by
  let c : {s : Finset ℕ // s.card = 2} → Fin 2 := fun s ↦
    ⟨(s.1.sum id) % 2, Nat.mod_lt _ (by decide)⟩
  refine ⟨c, fun hEnd ↦ ?_⟩
  have h := hEnd {0} (Finset.card_singleton 0) (Set.subset_univ _) 1 trivial 2 trivial
    (by simp) (by simp)
  have h1 : c ⟨insert 1 {0}, by decide⟩ = 1 := Fin.ext (by decide)
  have h2 : c ⟨insert 2 {0}, by decide⟩ = 0 := Fin.ext (by decide)
  exact absurd (h1.symm.trans (h.trans h2)) (by decide)

/-- **End-Homogeneous Contraction Lemma**: if `H : Set X` is end-homogeneous for an
`(r + 2)`-coloring `c` and has no maximum element, then there is a contracted `(r + 1)`-coloring
`c'` on `H` such that every `c'`-monochromatic subset `K : Set H` lifts to a `c`-monochromatic
subset `Subtype.val '' K` of `X`. -/
theorem endHomogeneous_stepDown_monochromatic [LinearOrder X] {r : ℕ}
    {c : {s : Finset X // s.card = r + 2} → Θ} {H : Set X}
    (hEnd : IsEndHomogeneous (r + 1) c H) (hNoMax : ∀ x ∈ H, ∃ y ∈ H, x < y) :
    ∃ c' : {s : Finset H // s.card = r + 1} → Θ,
      ∀ K : Set H, Set.IsMonochromatic (r + 1) c' K →
        Set.IsMonochromatic (r + 2) c (Subtype.val '' K) := by
  classical
  have hAbove : ∀ s : {s : Finset H // s.card = r + 1},
      ∃ y ∈ H, ∀ x ∈ s.1.map (Function.Embedding.subtype _), x < y := fun s ↦ by
    let sX := s.1.map (Function.Embedding.subtype _)
    have hsX_ne : sX.Nonempty := Finset.card_pos.mp (by rw [Finset.card_map, s.2]; omega)
    obtain ⟨mH, -, hmH⟩ := Finset.mem_map.mp (Finset.max'_mem sX hsX_ne)
    obtain ⟨y, hyH, hmy⟩ := hNoMax mH.1 mH.2
    exact ⟨y, hyH, fun x hx ↦ lt_of_le_of_lt (Finset.le_max' sX x hx) (hmH ▸ hmy)⟩
  let c' : {s : Finset H // s.card = r + 1} → Θ := fun s ↦
    let hy := (hAbove s).choose_spec
    c ⟨insert (hAbove s).choose (s.1.map (Function.Embedding.subtype _)), by
      rw [Finset.card_insert_of_notMem (fun h ↦ (hy.2 _ h).false), Finset.card_map, s.2]⟩
  refine ⟨c', fun K hK ↦ ?_⟩
  obtain ⟨col, hcol⟩ := Set.isMonochromatic_iff.mp hK
  refine Set.isMonochromatic_iff.mpr ⟨col, fun t ht ↦ ?_⟩
  have ht_ne : t.1.Nonempty := Finset.card_pos.mp (by rw [t.2]; omega)
  let y := t.1.max' ht_ne
  have hy_mem : y ∈ t.1 := Finset.max'_mem t.1 ht_ne
  obtain ⟨yK, -, hyK_val⟩ := ht hy_mem
  let t₀ := t.1.erase y
  have ht₀_card : t₀.card = r + 1 := by rw [Finset.card_erase_of_mem hy_mem, t.2]; omega
  have ht₀_sub_img : (t₀ : Set X) ⊆ Subtype.val '' K := fun _ hx ↦ ht (Finset.erase_subset y t.1 hx)
  choose g hgK hgv using fun x : t₀ ↦ ht₀_sub_img x.2
  have hg_inj : Injective g := fun x₁ x₂ h ↦ Subtype.ext (by rw [← hgv x₁, ← hgv x₂, h])
  let s : Finset H := t₀.attach.map ⟨g, hg_inj⟩
  have hs_card : s.card = r + 1 := by rw [Finset.card_map, Finset.card_attach, ht₀_card]
  have hs_map : s.map (Function.Embedding.subtype _) = t₀ := by
    ext x; simp only [s, Finset.mem_map, Finset.mem_attach, true_and, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨_, ⟨z, rfl⟩, hzx⟩ ↦ by change (g z).1 = x at hzx; rw [← hzx, hgv z]; exact z.2,
      fun hx ↦ ⟨g ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, hgv ⟨x, hx⟩⟩⟩
  have hs_subK : (s : Set H) ⊆ K := fun a ha ↦ by
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha); exact hgK x
  have hs_subH : (t₀ : Set X) ⊆ H := fun x hx ↦ by
    obtain ⟨a, -, ha⟩ := ht₀_sub_img hx; exact ha ▸ a.2
  have hlt_y : ∀ x ∈ t₀, x < y := fun x hx ↦
    lt_of_le_of_ne (Finset.le_max' t.1 x (Finset.erase_subset y t.1 hx)) (Finset.ne_of_mem_erase hx)
  have hy' := (hAbove ⟨s, hs_card⟩).choose_spec
  have h1 := hEnd t₀ ht₀_card hs_subH y (hyK_val ▸ yK.2)
    (hAbove ⟨s, hs_card⟩).choose hy'.1 hlt_y (by simpa [hs_map] using hy'.2)
  have ht_eq' : t = ⟨insert y t₀, by
      rw [Finset.card_insert_of_notMem (fun h ↦ (hlt_y y h).false), ht₀_card]⟩ :=
    Subtype.ext (Finset.insert_erase hy_mem).symm
  have hEq : c t = c' ⟨s, hs_card⟩ := by
    rw [ht_eq', h1]; dsimp only [c']; congr 1; exact Subtype.ext (by simp [hs_map])
  exact hEq ▸ hcol ⟨s, hs_card⟩ hs_subK

/-- **Transfinite Stepping-Up Bridge**: given an infinite-order end-homogeneous subset `H` of size
`μ` and `CardPartitionArrow μ lam (r + 1) θ`, one extracts a `c`-monochromatic subset of size
`lam`. -/
theorem cardPartitionArrow_of_isEndHomogeneous {μ lam θ : Cardinal.{u}} {r : ℕ}
    {X Θ : Type u} [LinearOrder X] (hΘ : #Θ = θ)
    {c : {s : Finset X // s.card = r + 2} → Θ} {H : Set X} (hH : #H = μ)
    (hEnd : IsEndHomogeneous (r + 1) c H) (hNoMax : ∀ x ∈ H, ∃ y ∈ H, x < y)
    (hArrow : Cardinal.CardPartitionArrow μ lam (r + 1) θ) :
    ∃ K : Set X, K ⊆ H ∧ #K = lam ∧ Set.IsMonochromatic (r + 2) c K := by
  obtain ⟨c', hc'⟩ := endHomogeneous_stepDown_monochromatic hEnd hNoMax
  obtain ⟨K₀, hK₀_card, hK₀_mono⟩ := hArrow H hH Θ hΘ c'
  refine ⟨Subtype.val '' K₀, Subtype.coe_image_subset H K₀, ?_, hc' K₀ hK₀_mono⟩
  rw [Cardinal.mk_image_eq Subtype.val_injective, hK₀_card]

/-- **Erdős–Rado Stepping-Up Theorem**: stepping up from `(μ⁺) → (θ⁺)^{r+1}_θ` to
`(2^μ)⁺ → (θ⁺)^{r+2}_θ` for `ℵ₀ ≤ θ ≤ μ`, complementing `cardPartitionArrow_of_isEndHomogeneous`. -/
theorem erdosRado_steppingUp_cardPartitionArrow {θ μ : Cardinal.{u}} {r : ℕ}
    (hθ : ℵ₀ ≤ θ) (hθμ : θ ≤ μ)
    (ih : Cardinal.CardPartitionArrow (Order.succ μ) (Order.succ θ) (r + 1) θ) :
    Cardinal.CardPartitionArrow (Order.succ (2 ^ μ)) (Order.succ θ) (r + 2) θ :=
  Cardinal.cardPartitionArrow_two_pow_succ hθ hθμ ih

/-- **Full Transfinite Erdős–Rado Partition Theorem**: for every infinite cardinal `κ` and every
`r : ℕ`, `(ℶ_r(κ))⁺ → (κ⁺)^{r+1}_κ`. -/
theorem erdosRadoTheorem_bethRPlus_monochromaticSucc {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (r : ℕ) :
    Cardinal.CardPartitionArrow (Order.succ (Cardinal.bethFrom κ r)) (Order.succ κ) (r + 1) κ :=
  Cardinal.cardPartitionArrow_bethFrom_succ hκ r

/-- **Pair Case of Erdős–Rado**: `(2^κ)⁺ → (κ⁺)²_κ` for every infinite cardinal `κ`. -/
theorem erdosRado_twoPowSucc_pair {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    Cardinal.CardPartitionArrow (Order.succ (2 ^ κ)) (Order.succ κ) 2 κ := by
  have h := erdosRadoTheorem_bethRPlus_monochromaticSucc hκ 1
  rw [show ((1 : ℕ) : Ordinal.{u}) = 0 + 1 from by simp,
    Cardinal.bethFrom_add_one, Cardinal.bethFrom_zero] at h
  exact h

/-- **Countable-Color Erdős–Rado Specialization**: `(ℶ_r)⁺ → (ℵ₁)^{r+1}_{ℵ₀}` for every `r : ℕ`. -/
theorem erdosRado_bethRPlus_alephOne (r : ℕ) :
    Cardinal.CardPartitionArrow (Order.succ (ℶ_ (r : Ordinal.{u}))) ℵ₁ (r + 1) ℵ₀ := by
  rw [← Cardinal.bethFrom_aleph0, ← Cardinal.succ_aleph0]
  exact erdosRadoTheorem_bethRPlus_monochromaticSucc (le_rfl : (ℵ₀ : Cardinal.{u}) ≤ ℵ₀) r

/-- **Continuum-Plus Pair Case of Erdős–Rado**: `𝔠⁺ → (ℵ₁)²_{ℵ₀}`. -/
theorem erdosRado_continuumSucc_pair :
    Cardinal.CardPartitionArrow.{u} (Order.succ 𝔠) ℵ₁ 2 ℵ₀ := by
  rw [← Cardinal.two_power_aleph0, ← Cardinal.succ_aleph0]
  exact erdosRado_twoPowSucc_pair (le_rfl : (ℵ₀ : Cardinal.{u}) ≤ ℵ₀)

/-- **Finite-Color Continuum-Plus Erdős–Rado Corollary**: `𝔠⁺ → (ℵ₁)²_k` for every positive `k`. -/
theorem erdosRado_continuumSucc_pair_fin {k : ℕ} (hk : 1 ≤ k) :
    Cardinal.PartitionArrow.{u} (Order.succ 𝔠) ℵ₁ 2 k := by
  rw [← Cardinal.cardPartitionArrow_natCast_iff]
  exact erdosRado_continuumSucc_pair.{u}.mono_colors (by exact_mod_cast hk)
    (Cardinal.natCast_le_aleph0)

end EndHomogeneity

/-! ## Section 2: Sharpness via Sierpiński's Explicit Coloring `2^κ ↛ (κ⁺)²_2` -/

section SierpinskiColoring

/-- **Sierpiński's Explicit Coloring**: given a linearly ordered index type `α` and a linear
ordering `lo` on `α → Bool`, color a 2-element subset `s = {f, g}` with `0` if `lo` and the
lexicographic order `Lex (α → Bool)` agree on `s`, and `1` if they disagree. -/
@[expose] noncomputable def sierpinskiColoring {α : Type*} [LinearOrder α]
    (lo : LinearOrder (α → Bool)) (s : {s : Finset (α → Bool) // s.card = 2}) : Fin 2 :=
  @ite _ (∀ f ∈ s.1, ∀ g ∈ s.1, lo.lt f g → toLex f < toLex g) (Classical.propDecidable _) 0 1

/-- Definitional unfolding of `sierpinskiColoring`. -/
theorem sierpinskiColoring_def {α : Type*} [LinearOrder α]
    (lo : LinearOrder (α → Bool)) :
    sierpinskiColoring lo = fun s ↦
      @ite _ (∀ f ∈ s.1, ∀ g ∈ s.1, lo.lt f g → toLex f < toLex g)
        (Classical.propDecidable _) 0 1 := rfl

/-- Characterization of color `0` under `sierpinskiColoring`. -/
@[grind =]
theorem sierpinskiColoring_eq_zero_iff {α : Type*} [LinearOrder α]
    (lo : LinearOrder (α → Bool)) (s : {s : Finset (α → Bool) // s.card = 2}) :
    sierpinskiColoring lo s = 0 ↔ ∀ f ∈ s.1, ∀ g ∈ s.1, lo.lt f g → toLex f < toLex g := by
  unfold sierpinskiColoring; split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- Characterization of color `1` under `sierpinskiColoring`. -/
@[grind =]
theorem sierpinskiColoring_eq_one_iff {α : Type*} [LinearOrder α]
    (lo : LinearOrder (α → Bool)) (s : {s : Finset (α → Bool) // s.card = 2}) :
    sierpinskiColoring lo s = 1 ↔ ¬ ∀ f ∈ s.1, ∀ g ∈ s.1, lo.lt f g → toLex f < toLex g := by
  unfold sierpinskiColoring; split_ifs with h
  · exact iff_of_false (by decide) (not_not.mpr h)
  · exact iff_of_true rfl h

/-- Explicit pair evaluation for `sierpinskiColoring` at color `0`. -/
theorem sierpinskiColoring_pair_eq_zero_iff {α : Type*} [LinearOrder α]
    [DecidableEq (α → Bool)] (lo : LinearOrder (α → Bool)) {f g : α → Bool} (hfg : lo.lt f g) :
    sierpinskiColoring lo ⟨{f, g}, Finset.card_pair (@ne_of_lt _ lo.toPreorder _ _ hfg)⟩ = 0 ↔
      toLex f < toLex g := by
  rw [sierpinskiColoring_eq_zero_iff]
  refine ⟨fun h ↦ h f (by simp) g (by simp) hfg, fun hlex x hx y hy hxy ↦ ?_⟩
  rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
  · exact (@lt_irrefl _ lo.toPreorder _ hxy).elim
  · rw [Finset.mem_singleton.mp hy']; exact hlex
  · rw [Finset.mem_singleton.mp hx'] at hxy; exact (@lt_asymm _ lo.toPreorder _ _ hfg hxy).elim
  · rw [Finset.mem_singleton.mp hx', Finset.mem_singleton.mp hy'] at hxy
    exact (@lt_irrefl _ lo.toPreorder _ hxy).elim

/-- Explicit pair evaluation for `sierpinskiColoring` at color `1`. -/
theorem sierpinskiColoring_pair_eq_one_iff {α : Type*} [LinearOrder α] [WellFoundedLT α]
    [DecidableEq (α → Bool)] (lo : LinearOrder (α → Bool)) {f g : α → Bool} (hfg : lo.lt f g) :
    sierpinskiColoring lo ⟨{f, g}, Finset.card_pair (@ne_of_lt _ lo.toPreorder _ _ hfg)⟩ = 1 ↔
      toLex g < toLex f := by
  have hne : f ≠ g := @ne_of_lt _ lo.toPreorder _ _ hfg
  rw [sierpinskiColoring_eq_one_iff,
    ← sierpinskiColoring_eq_zero_iff lo ⟨{f, g}, Finset.card_pair hne⟩,
    sierpinskiColoring_pair_eq_zero_iff lo hfg]
  exact ⟨fun hnot ↦ lt_of_le_of_ne (not_lt.mp hnot) fun h ↦ hne (toLex.injective h.symm),
    fun hgt hlt ↦ lt_asymm hgt hlt⟩

/-- Color-0 homogeneous sets for `sierpinskiColoring lo` map strictly monotonically into `Lex`. -/
theorem sierpinskiColoring_monochromatic_zero_strictMono {α : Type*} [LinearOrder α]
    (lo : LinearOrder (α → Bool)) {H : Set (α → Bool)}
    (hH : ∀ s : {s : Finset (α → Bool) // s.card = 2},
      (s.1 : Set (α → Bool)) ⊆ H → sierpinskiColoring lo s = 0)
    {f g : α → Bool} (hf : f ∈ H) (hg : g ∈ H) (hfg : lo.lt f g) : toLex f < toLex g := by
  classical
  rw [← sierpinskiColoring_pair_eq_zero_iff lo hfg]
  exact hH _ (by simp [Set.insert_subset_iff, hf, hg])

/-- Color-1 homogeneous sets for `sierpinskiColoring lo` map strictly antitonically into `Lex`. -/
theorem sierpinskiColoring_monochromatic_one_strictAnti {α : Type*} [LinearOrder α]
    [WellFoundedLT α] (lo : LinearOrder (α → Bool)) {H : Set (α → Bool)}
    (hH : ∀ s : {s : Finset (α → Bool) // s.card = 2},
      (s.1 : Set (α → Bool)) ⊆ H → sierpinskiColoring lo s = 1)
    {f g : α → Bool} (hf : f ∈ H) (hg : g ∈ H) (hfg : lo.lt f g) : toLex g < toLex f := by
  classical
  rw [← sierpinskiColoring_pair_eq_one_iff lo hfg]
  exact hH _ (by simp [Set.insert_subset_iff, hf, hg])

/-- Concrete witness on `Fin 2 → Bool` separating color `0` and color `1` pairs. -/
private theorem sierpinskiColoring_finTwo_witness :
    ∃ (lo : LinearOrder (Fin 2 → Bool)) (x₀ x₁ x₂ : Fin 2 → Bool)
      (h01 : lo.lt x₀ x₁) (h12 : lo.lt x₁ x₂),
      sierpinskiColoring lo
        ⟨{x₀, x₁}, Finset.card_pair (@ne_of_lt _ lo.toPreorder _ _ h01)⟩ = 0 ∧
      sierpinskiColoring lo
        ⟨{x₁, x₂}, Finset.card_pair (@ne_of_lt _ lo.toPreorder _ _ h12)⟩ = 1 := by
  let enc : (Fin 2 → Bool) ≃ Fin 4 :=
    { toFun := fun x ↦ ⟨(if x 1 then 2 else 0) + (if x 0 then 1 else 0),
        by cases x 0 <;> cases x 1 <;> decide⟩
      invFun := fun n i ↦ if i = 0 then decide (n.1 % 2 = 1) else decide (n.1 / 2 = 1)
      left_inv := fun x ↦ by
        funext i; cases hx0 : x 0 <;> cases hx1 : x 1 <;> fin_cases i <;> simp [hx0, hx1]
      right_inv := fun n ↦ by fin_cases n <;> decide }
  let lo := LinearOrder.lift' enc enc.injective
  let x₀ : Fin 2 → Bool := fun _ ↦ false
  let x₁ : Fin 2 → Bool := fun i ↦ if i = 0 then true else false
  let x₂ : Fin 2 → Bool := fun i ↦ if i = 0 then false else true
  have h01 : lo.lt x₀ x₁ := by decide
  have h12 : lo.lt x₁ x₂ := by decide
  refine ⟨lo, x₀, x₁, x₂, h01, h12, ?_, ?_⟩
  · rw [sierpinskiColoring_pair_eq_zero_iff lo h01]
    exact ⟨0, fun j hj ↦ (Fin.not_lt_zero _ hj).elim, by decide⟩
  · rw [sierpinskiColoring_pair_eq_one_iff lo h12]
    exact ⟨0, fun j hj ↦ (Fin.not_lt_zero _ hj).elim, by decide⟩

/-- **Transfinite Lexicographic Obstruction**: for any infinite cardinal `κ : Cardinal.{u}` and
any ordinal `β : Ordinal.{u}` with `β.card ≤ κ`, there is no strictly monotone map from
`(Order.succ κ).ord.ToType` into `Lex (β.ToType → Bool)`. -/
theorem noStrictMono_toType_succ_piLex_bool {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    ∀ (β : Ordinal.{u}), β.card ≤ κ →
      ¬ ∃ F : (Order.succ κ).ord.ToType → Lex (β.ToType → Bool), StrictMono F := by
  intro β
  refine WellFounded.induction
    (C := fun β : Ordinal.{u} ↦ β.card ≤ κ →
      ¬ ∃ F : (Order.succ κ).ord.ToType → Lex (β.ToType → Bool), StrictMono F)
    wellFounded_lt β fun β ih hβ ⟨F, hF⟩ ↦ ?_
  let I : Type u := (Order.succ κ).ord.ToType
  have hI_card : #I = Order.succ κ := by simp [I]
  have hlim : Order.IsSuccLimit (Order.succ κ).ord :=
    Cardinal.isSuccLimit_ord (hκ.trans (Order.le_succ κ))
  have hNotMax : ∀ i : I, ¬ IsMax i := fun i hi ↦ by
    let o := Ordinal.ToType.mk.symm i
    have hlt : i < Ordinal.ToType.mk ⟨o.1 + 1, hlim.add_one_lt o.2⟩ := by
      rw [← Ordinal.ToType.mk.apply_symm_apply i]
      exact Ordinal.ToType.mk.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr (Order.lt_succ o.1))
    exact not_lt_of_ge (hi hlt.le) hlt
  have hDiff : ∀ i : I, ∃ α : β.ToType,
      (∀ δ < α, ofLex (F i) δ = ofLex (F (Order.succ i)) δ) ∧
        ofLex (F i) α < ofLex (F (Order.succ i)) α :=
    fun i ↦ hF (Order.lt_succ_of_not_isMax (hNotMax i))
  let αFun : I → β.ToType := fun i ↦ (hDiff i).choose
  have hα_eq : ∀ i δ, δ < αFun i → ofLex (F i) δ = ofLex (F (Order.succ i)) δ :=
    fun i ↦ (hDiff i).choose_spec.1
  have hα_lt : ∀ i, ofLex (F i) (αFun i) < ofLex (F (Order.succ i)) (αFun i) :=
    fun i ↦ (hDiff i).choose_spec.2
  have hcof : #(β.ToType) < (#I).ord.cof := by
    rw [hI_card, (Cardinal.isRegular_succ hκ).cof_ord, Cardinal.mk_toType]
    exact hβ.trans_lt (Order.lt_succ κ)
  obtain ⟨α₀, hS⟩ := Cardinal.infinite_pigeonhole αFun (hI_card ▸ hκ.trans (Order.le_succ κ)) hcof
  have htype_le : Ordinal.type (· < · : I → I → Prop) ≤
      Ordinal.type (· < · : (αFun ⁻¹' {α₀}) → _ → Prop) := by
    rw [Ordinal.type_toType, Cardinal.ord_le]; simpa using (hS.trans hI_card).ge
  obtain ⟨emb⟩ := Ordinal.type_le_iff'.mp htype_le
  let e : I → I := fun i ↦ (emb i).1
  have he_mem : ∀ i : I, αFun (e i) = α₀ := fun i ↦ (emb i).2
  let γ : Ordinal.{u} := Ordinal.typein (· < · : β.ToType → β.ToType → Prop) α₀
  have hγ_lt : γ < β := by
    simpa [Ordinal.type_toType] using Ordinal.typein_lt_type (· < · : β.ToType → β.ToType → Prop) α₀
  let isoIio : γ.ToType ≃o Iio α₀ :=
    (Ordinal.ToType.mk.symm).trans
      ((Set.orderIsoOfEq (Set.Iio γ) _ (congrArg Set.Iio (Ordinal.type_Iio_lt α₀).symm)).trans
        (OrderIso.ofRelIsoLT (Ordinal.enum (· < · : Iio α₀ → Iio α₀ → Prop))))
  let G : I → Lex (γ.ToType → Bool) := fun i ↦ toLex fun t ↦ ofLex (F (e i)) (isoIio t).1
  have hG_strict : StrictMono G := fun i j hij ↦ by
    have hF_le : F (Order.succ (e i)) ≤ F (e j) :=
      hF.monotone (Order.succ_le_of_lt (emb.map_rel_iff.mpr hij))
    by_contra hnot
    rcases eq_or_lt_of_le (not_lt.mp hnot) with hG_eq | ⟨t₀, ht₀_eq, ht₀_lt⟩
    · refine not_lt_of_ge hF_le ⟨α₀, fun δ hδα₀ ↦ ?_, ?_⟩
      · have ht : (isoIio (isoIio.symm ⟨δ, hδα₀⟩)).1 = δ :=
          congrArg Subtype.val (isoIio.apply_symm_apply ⟨δ, hδα₀⟩)
        have h1 : ofLex (F (e j)) δ = ofLex (F (e i)) δ := by
          simpa [G, ht] using congrFun (congrArg ofLex hG_eq) (isoIio.symm ⟨δ, hδα₀⟩)
        exact h1.trans (hα_eq (e i) δ (he_mem i ▸ hδα₀))
      · have hbi := Bool.lt_iff.mp (he_mem i ▸ hα_lt (e i))
        have hbj := (Bool.lt_iff.mp (he_mem j ▸ hα_lt (e j))).1
        change ofLex (F (e j)) α₀ < ofLex (F (Order.succ (e i))) α₀
        rw [hbj, hbi.2]; exact Bool.false_lt_true
    · let δ₀ : β.ToType := (isoIio t₀).1
      refine not_lt_of_ge hF_le ⟨δ₀, fun δ hδδ₀ ↦ ?_, ?_⟩
      · have hδα₀ : δ < α₀ := hδδ₀.trans (isoIio t₀).2
        have ht_lt : isoIio.symm ⟨δ, hδα₀⟩ < t₀ := by
          rw [← isoIio.lt_iff_lt, isoIio.apply_symm_apply]; exact hδδ₀
        have ht : (isoIio (isoIio.symm ⟨δ, hδα₀⟩)).1 = δ :=
          congrArg Subtype.val (isoIio.apply_symm_apply ⟨δ, hδα₀⟩)
        have h1 : ofLex (F (e j)) δ = ofLex (F (e i)) δ := by
          simpa [G, ht] using ht₀_eq _ ht_lt
        exact h1.trans (hα_eq (e i) δ (he_mem i ▸ hδα₀))
      · change ofLex (F (e j)) δ₀ < ofLex (F (Order.succ (e i))) δ₀
        rw [← hα_eq (e i) δ₀ (he_mem i ▸ (isoIio t₀).2)]; exact ht₀_lt
  exact ih γ hγ_lt ((Ordinal.card_le_card hγ_lt.le).trans hβ) ⟨G, hG_strict⟩

/-- **Transfinite Lexicographic Antitone Obstruction**: for any infinite cardinal `κ : Cardinal.{u}`
and any ordinal `β : Ordinal.{u}` with `β.card ≤ κ`, there is no strictly antitone map from
`(Order.succ κ).ord.ToType` into `Lex (β.ToType → Bool)`. -/
theorem noStrictAnti_toType_succ_piLex_bool {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (β : Ordinal.{u}) (hβ : β.card ≤ κ) :
    ¬ ∃ F : (Order.succ κ).ord.ToType → Lex (β.ToType → Bool), StrictAnti F := by
  rintro ⟨F, hF⟩
  let flip : Lex (β.ToType → Bool) → Lex (β.ToType → Bool) := fun f ↦ toLex fun b ↦ !(ofLex f b)
  have hflip_anti : StrictAnti flip := fun _ _ ⟨α, hα_eq, hα_lt⟩ ↦
    ⟨α, fun γ hγ ↦ by simp [flip, hα_eq γ hγ], by
      have hxy := Bool.lt_iff.mp hα_lt; simp [flip, hxy.1, hxy.2]⟩
  exact noStrictMono_toType_succ_piLex_bool hκ β hβ ⟨flip ∘ F, hflip_anti.comp hF⟩

/-- **Sierpiński's Negative Partition Theorem**: `2^κ ↛ (κ⁺)²_2` for every infinite cardinal
`κ : Cardinal.{u}`. -/
theorem sierpinskiColoring_twoPow_noSuccMono {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    ¬ Cardinal.PartitionArrow (2 ^ κ) (Order.succ κ) 2 2 := by
  intro hArrow
  rw [Cardinal.partitionArrow_iff] at hArrow
  let β : Ordinal.{u} := κ.ord
  have hX_card : #(β.ToType → Bool) = 2 ^ κ := by simp [β, Cardinal.mk_pi, Cardinal.prod_const]
  have hwf : IsWellOrder (β.ToType → Bool) WellOrderingRel := inferInstance
  let lo : LinearOrder (β.ToType → Bool) := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨H, hHcard, hHmono⟩ := hArrow (β.ToType → Bool) hX_card (sierpinskiColoring lo)
  obtain ⟨col, hcol⟩ := Set.isMonochromatic_iff.mp hHmono
  let rH : H → H → Prop := fun a b ↦ lo.lt a.1 b.1
  let _ : IsStrictOrder H rH :=
    { irrefl := fun _ h ↦ @lt_irrefl _ lo.toPreorder _ h
      trans := fun _ _ _ h1 h2 ↦ @lt_trans _ lo.toPreorder _ _ _ h1 h2 }
  let _ : Std.Trichotomous rH := ⟨fun _ _ h1 h2 ↦ Subtype.ext
    (((@lt_trichotomy _ lo _ _).resolve_left h1).resolve_right h2)⟩
  have hwfH : IsWellOrder H rH := { wf := InvImage.wf Subtype.val hwf.wf }
  have htype_le : Ordinal.type (· < · : (Order.succ κ).ord.ToType → _ → Prop) ≤
      Ordinal.type rH := by rw [Ordinal.type_toType, Cardinal.ord_le]; simpa using hHcard.ge
  obtain ⟨emb⟩ := @Ordinal.type_le_iff' _ _ _ rH _ hwfH |>.mp htype_le
  let F : (Order.succ κ).ord.ToType → Lex (β.ToType → Bool) := fun i ↦ toLex (emb i).1
  have hF_emb : ∀ {i j}, i < j → lo.lt (emb i).1 (emb j).1 := fun hij ↦ emb.map_rel_iff.mpr hij
  fin_cases col
  · exact noStrictMono_toType_succ_piLex_bool hκ β (by simp [β]) ⟨F, fun _ _ hij ↦
      sierpinskiColoring_monochromatic_zero_strictMono lo hcol (emb _).2 (emb _).2 (hF_emb hij)⟩
  · exact noStrictAnti_toType_succ_piLex_bool hκ β (by simp [β]) ⟨F, fun _ _ hij ↦
      sierpinskiColoring_monochromatic_one_strictAnti lo hcol (emb _).2 (emb _).2 (hF_emb hij)⟩

/-- **CardPartitionArrow Form of Sierpiński's Sharpness Theorem**: `2^κ ↛ (κ⁺)²_2`. -/
theorem sierpinskiColoring_twoPow_noSuccMono_card {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    ¬ Cardinal.CardPartitionArrow (2 ^ κ) (Order.succ κ) 2 2 := by
  rw [show (2 : Cardinal.{u}) = ((2 : ℕ) : Cardinal.{u}) from by simp,
    Cardinal.cardPartitionArrow_natCast_iff]
  exact sierpinskiColoring_twoPow_noSuccMono hκ

/-- **Sierpiński's Continuum Pair Sharpness Theorem**: `𝔠 ↛ (ℵ₁)²_2`. -/
theorem sierpinskiColoring_continuumPairs_noUncountMono :
    ¬ Cardinal.PartitionArrow.{u} 𝔠 ℵ₁ 2 2 := by
  rw [← Cardinal.two_power_aleph0, ← Cardinal.succ_aleph0]
  exact sierpinskiColoring_twoPow_noSuccMono (le_rfl : (ℵ₀ : Cardinal.{u}) ≤ ℵ₀)

/-- **CardPartitionArrow Continuum Pair Sharpness**: `𝔠 ↛ (ℵ₁)²_2`. -/
theorem sierpinskiColoring_continuumPairs_noUncountMono_card :
    ¬ Cardinal.CardPartitionArrow.{u} 𝔠 ℵ₁ 2 2 := by
  rw [show (2 : Cardinal.{u}) = ((2 : ℕ) : Cardinal.{u}) from by simp,
    Cardinal.cardPartitionArrow_natCast_iff]
  exact sierpinskiColoring_continuumPairs_noUncountMono.{u}

end SierpinskiColoring

/-! ## Section 3: Erdős–Dushnik–Miller Theorem `κ → (κ, ω)²` -/

section ErdosDushnikMiller

/-- **Asymmetric Pair Partition Arrow (`κ → (lam, μ)²`)**: every 2-coloring of 2-element subsets of
a `κ`-sized type admits either a color-0 homogeneous subset of size `lam` or a color-1 homogeneous
subset of size `μ`. -/
@[expose] def PairAsymmArrow (κ lam μ : Cardinal.{u}) : Prop :=
  ∀ (X : Type u), #X = κ → ∀ c : {s : Finset X // s.card = 2} → Fin 2,
    (∃ H : Set X, #H = lam ∧
      ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ H → c s = 0) ∨
    (∃ H : Set X, #H = μ ∧
      ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ H → c s = 1)

/-- Definitional unfolding of `PairAsymmArrow`. -/
theorem pairAsymmArrow_def (κ lam μ : Cardinal.{u}) :
    PairAsymmArrow κ lam μ = ∀ (X : Type u), #X = κ → ∀ c : {s : Finset X // s.card = 2} → Fin 2,
      (∃ H : Set X, #H = lam ∧ ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ H → c s = 0) ∨
      (∃ H : Set X, #H = μ ∧ ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ H → c s = 1) :=
  rfl

/-- Characterization of `PairAsymmArrow`. -/
@[grind =]
theorem pairAsymmArrow_iff {κ lam μ : Cardinal.{u}} :
    PairAsymmArrow κ lam μ ↔ ∀ (X : Type u), #X = κ → ∀ c : {s : Finset X // s.card = 2} → Fin 2,
      (∃ H : Set X, #H = lam ∧ ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ H → c s = 0) ∨
      (∃ H : Set X, #H = μ ∧ ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ H → c s = 1) :=
  Iff.rfl

private lemma pairHomogeneous_image_embedding {X Y : Type u}
    (e : Y ↪ X) {c : {s : Finset X // s.card = 2} → Fin 2} {col : Fin 2} {H : Set Y}
    (hH : ∀ s : {s : Finset Y // s.card = 2}, (s.1 : Set Y) ⊆ H →
      c ⟨s.1.map e, by rw [Finset.card_map, s.2]⟩ = col) :
    ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ e '' H → c s = col := by
  classical
  intro s hs
  choose g hgH hge using fun x : s.1 ↦ hs x.2
  have hg_inj : Injective g := fun x₁ x₂ hEq ↦ Subtype.ext (by rw [← hge x₁, ← hge x₂, hEq])
  let t : Finset Y := s.1.attach.map ⟨g, hg_inj⟩
  have ht_map : t.map e = s.1 := by
    ext x; simp only [t, Finset.mem_map, Finset.mem_attach, true_and, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨_, ⟨y, rfl⟩, hy⟩ ↦ by rw [← hy, hge y]; exact y.2,
      fun hx ↦ ⟨g ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, hge ⟨x, hx⟩⟩⟩
  have ht_card : t.card = 2 := by rw [← Finset.card_map e, ht_map, s.2]
  have ht_sub : (t : Set Y) ⊆ H := fun _ hy ↦ by
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy); exact hgH x
  rw [show s = ⟨t.map e, by rw [Finset.card_map, ht_card]⟩ from Subtype.ext ht_map.symm]
  exact hH ⟨t, ht_card⟩ ht_sub

/-- Source monotonicity of `PairAsymmArrow`. -/
theorem PairAsymmArrow.mono_left {κ κ' lam μ : Cardinal.{u}} (hκ : κ ≤ κ')
    (h : PairAsymmArrow κ lam μ) : PairAsymmArrow κ' lam μ := fun X' hX' c ↦ by
  obtain ⟨Y, hY⟩ := Cardinal.le_mk_iff_exists_set.mp (hκ.trans_eq hX'.symm)
  let e : Y ↪ X' := Function.Embedding.subtype _
  rcases h Y hY (fun s ↦ c ⟨s.1.map e, by rw [Finset.card_map, s.2]⟩) with
    ⟨H, hHcard, hH⟩ | ⟨H, hHcard, hH⟩
  · exact Or.inl ⟨e '' H, (Cardinal.mk_image_eq e.injective).trans hHcard,
      pairHomogeneous_image_embedding e hH⟩
  · exact Or.inr ⟨e '' H, (Cardinal.mk_image_eq e.injective).trans hHcard,
      pairHomogeneous_image_embedding e hH⟩

/-- Target monotonicity in the first (color-0) component of `PairAsymmArrow`. -/
theorem PairAsymmArrow.mono_right_left {κ lam lam' μ : Cardinal.{u}} (hlam : lam' ≤ lam)
    (h : PairAsymmArrow κ lam μ) : PairAsymmArrow κ lam' μ := fun X hX c ↦ by
  rcases h X hX c with ⟨H, hHcard, hH⟩ | ⟨H, hHcard, hH⟩
  · obtain ⟨H', hH'H, hH'card⟩ := Cardinal.le_mk_iff_exists_subset.mp (hlam.trans_eq hHcard.symm)
    exact Or.inl ⟨H', hH'card, fun s hs ↦ hH s (hs.trans hH'H)⟩
  · exact Or.inr ⟨H, hHcard, hH⟩

/-- Target monotonicity in the second (color-1) component of `PairAsymmArrow`. -/
theorem PairAsymmArrow.mono_right_right {κ lam μ μ' : Cardinal.{u}} (hμ : μ' ≤ μ)
    (h : PairAsymmArrow κ lam μ) : PairAsymmArrow κ lam μ' := fun X hX c ↦ by
  rcases h X hX c with ⟨H, hHcard, hH⟩ | ⟨H, hHcard, hH⟩
  · exact Or.inl ⟨H, hHcard, hH⟩
  · obtain ⟨H', hH'H, hH'card⟩ := Cardinal.le_mk_iff_exists_subset.mp (hμ.trans_eq hHcard.symm)
    exact Or.inr ⟨H', hH'card, fun s hs ↦ hH s (hs.trans hH'H)⟩

/-- Color symmetry of `PairAsymmArrow`: `κ → (lam, μ)²` iff `κ → (μ, lam)²`. -/
theorem pairAsymmArrow_symm_iff (κ lam μ : Cardinal.{u}) :
    PairAsymmArrow κ lam μ ↔ PairAsymmArrow κ μ lam := by
  have flip : ∀ {κ₁ lam₁ μ₁ : Cardinal.{u}},
      PairAsymmArrow κ₁ lam₁ μ₁ → PairAsymmArrow κ₁ μ₁ lam₁ := fun h X hX c ↦ by
    rcases h X hX (fun s ↦ if c s = 0 then 1 else 0) with ⟨H, hHcard, hH⟩ | ⟨H, hHcard, hH⟩
    · refine Or.inr ⟨H, hHcard, fun s hs ↦ ?_⟩
      have h0 := hH s hs; split_ifs at h0 with hc
      · exact absurd h0 (by decide)
      · exact Fin.ext (by have := (c s).isLt; omega)
    · refine Or.inl ⟨H, hHcard, fun s hs ↦ ?_⟩
      have h1 := hH s hs; split_ifs at h1 with hc
      · exact hc
      · exact absurd h1 (by decide)
  exact ⟨flip, flip⟩

/-- Symmetric `PartitionArrow κ lam 2 2` implies `PairAsymmArrow κ lam lam`. -/
theorem PairAsymmArrow.of_partitionArrow {κ lam : Cardinal.{u}}
    (h : Cardinal.PartitionArrow κ lam 2 2) : PairAsymmArrow κ lam lam := fun X hX c ↦ by
  rw [Cardinal.partitionArrow_iff] at h
  obtain ⟨H, hHcard, hHmono⟩ := h X hX c
  obtain ⟨col, hcol⟩ := Set.isMonochromatic_iff.mp hHmono
  fin_cases col
  · exact Or.inl ⟨H, hHcard, hcol⟩
  · exact Or.inr ⟨H, hHcard, hcol⟩

/-- Concrete positive witness: `PairAsymmArrow 2 2 2` holds on any 2-element set. -/
theorem pairAsymmArrow_two_two_two : PairAsymmArrow.{u} 2 2 2 := fun X hX c ↦ by
  have _ : Finite X := Cardinal.lt_aleph0_iff_finite.mp (hX ▸ by simp)
  have _ : Fintype X := Fintype.ofFinite X
  have hXcard : Fintype.card X = 2 := by rw [Cardinal.mk_fintype] at hX; exact_mod_cast hX
  let s : {s : Finset X // s.card = 2} := ⟨Finset.univ, by rw [Finset.card_univ, hXcard]⟩
  have huniq : ∀ t : {s : Finset X // s.card = 2}, t = s :=
    fun t ↦ Subtype.ext (Finset.eq_univ_of_card t.1 (by rw [t.2, hXcard]))
  by_cases h0 : c s = 0
  · exact Or.inl ⟨Set.univ, by rw [Cardinal.mk_univ, hX], fun t _ ↦ (huniq t) ▸ h0⟩
  · exact Or.inr ⟨Set.univ, by rw [Cardinal.mk_univ, hX], fun t _ ↦ by
      rw [huniq t]; exact Fin.ext (by have := (c s).isLt; omega)⟩

/-- Concrete negative witness via the pentagon `C₅`: `5 ↛ (3, 3)²`. -/
theorem not_pairAsymmArrow_five_three_three : ¬ PairAsymmArrow.{u} 5 3 3 := by
  intro h
  let X := ULift.{u} (Fin 5)
  let adj5 : Fin 5 → Fin 5 → Prop := fun a b ↦ (a.1 + 1) % 5 = b.1 ∨ (b.1 + 1) % 5 = a.1
  let c : {s : Finset X // s.card = 2} → Fin 2 := fun s ↦
    @ite _ (∃ a ∈ s.1, ∃ b ∈ s.1, adj5 a.down b.down) (Classical.propDecidable _) 0 1
  have hc0 : ∀ {x y : X} (hxy : x ≠ y), c ⟨{x, y}, Finset.card_pair hxy⟩ = 0 →
      adj5 x.down y.down := fun hxy hc ↦ by
    classical
    dsimp only [c] at hc; split_ifs at hc with hex
    · obtain ⟨a, ha, b, hb, hab⟩ := hex
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact False.elim (by rcases hab with h1 | h1 <;> omega)
      · rcases Finset.mem_singleton.mp hb' with rfl; exact hab
      · rcases Finset.mem_singleton.mp ha' with rfl; exact hab.symm
      · rcases Finset.mem_singleton.mp ha' with rfl; rcases Finset.mem_singleton.mp hb' with rfl
        exact False.elim (by rcases hab with h1 | h1 <;> omega)
    · exact absurd hc (by decide)
  have hc1 : ∀ {x y : X} (hxy : x ≠ y), c ⟨{x, y}, Finset.card_pair hxy⟩ = 1 →
      ¬ adj5 x.down y.down := fun hxy hc ha ↦ by
    classical
    dsimp only [c] at hc; split_ifs at hc with hex
    · exact absurd hc (by decide)
    · exact hex ⟨_, by simp, _, by simp, ha⟩
  have mkThree : ∀ {H : Set X}, #H = 3 → ∃ f : Fin 3 → X, Injective f ∧ ∀ i, f i ∈ H := fun hH ↦ by
    obtain ⟨e⟩ := Cardinal.eq.mp (by rw [hH]; simp : #_ = #(ULift.{u} (Fin 3)))
    exact ⟨fun i ↦ (e.symm (ULift.up i)).1,
      fun _ _ hEq ↦ ULift.up.inj (e.symm.injective (Subtype.ext hEq)),
      fun i ↦ (e.symm (ULift.up i)).2⟩
  have hTri0 : ∀ a b c : Fin 5, a ≠ b → b ≠ c → a ≠ c → ¬ (adj5 a b ∧ adj5 b c ∧ adj5 a c) := by
    decide
  have hTri1 : ∀ a b c : Fin 5, a ≠ b → b ≠ c → a ≠ c → adj5 a b ∨ adj5 b c ∨ adj5 a c := by
    decide
  rcases h X (by simp [X]) c with ⟨H, hHcard, hH⟩ | ⟨H, hHcard, hH⟩ <;>
    obtain ⟨f, hf_inj, hf_mem⟩ := mkThree hHcard <;>
    have h01 : f 0 ≠ f 1 := hf_inj.ne (by decide) <;>
    have h12 : f 1 ≠ f 2 := hf_inj.ne (by decide) <;>
    have h02 : f 0 ≠ f 2 := hf_inj.ne (by decide)
  · exact hTri0 _ _ _ (fun h ↦ h01 (ULift.down_injective h))
      (fun h ↦ h12 (ULift.down_injective h)) (fun h ↦ h02 (ULift.down_injective h))
      ⟨hc0 h01 (hH _ (by simp [Set.insert_subset_iff, hf_mem 0, hf_mem 1])),
       hc0 h12 (hH _ (by simp [Set.insert_subset_iff, hf_mem 1, hf_mem 2])),
       hc0 h02 (hH _ (by simp [Set.insert_subset_iff, hf_mem 0, hf_mem 2]))⟩
  · rcases hTri1 _ _ _ (fun h ↦ h01 (ULift.down_injective h))
        (fun h ↦ h12 (ULift.down_injective h)) (fun h ↦ h02 (ULift.down_injective h)) with
        ha | ha | ha
    · exact hc1 h01 (hH _ (by simp [Set.insert_subset_iff, hf_mem 0, hf_mem 1])) ha
    · exact hc1 h12 (hH _ (by simp [Set.insert_subset_iff, hf_mem 1, hf_mem 2])) ha
    · exact hc1 h02 (hH _ (by simp [Set.insert_subset_iff, hf_mem 0, hf_mem 2])) ha

private lemma card_eq_two_exists {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.card = 2) :
    ∃ a b : α, a ≠ b ∧ s = {a, b} := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem ha, hs])
  refine ⟨a, b, fun hab ↦ ?_, by rw [← Finset.insert_erase ha, hb]⟩
  subst hab; exact Finset.notMem_erase a s (hb ▸ Finset.mem_singleton_self a)

private noncomputable def colorOneNbhd {X : Type u} [DecidableEq X]
    (c : {s : Finset X // s.card = 2} → Fin 2) (S : Set X) (x : X) : Set X :=
  {y ∈ S | ∃ h : y ≠ x, c ⟨{x, y}, Finset.card_pair h.symm⟩ = 1}

private lemma colorOne_of_notMem_nbhd {X : Type u} [DecidableEq X]
    {c : {s : Finset X // s.card = 2} → Fin 2} {S : Set X} {x y : X}
    (hyS : y ∈ S) (hxy : y ≠ x) (hnot : y ∉ colorOneNbhd c S x) :
    c ⟨{x, y}, Finset.card_pair hxy.symm⟩ = 0 := by
  have hc1 : c ⟨{x, y}, Finset.card_pair hxy.symm⟩ ≠ 1 := fun h1 ↦ hnot ⟨hyS, hxy, h1⟩
  exact Fin.ext (by have := (c ⟨{x, y}, Finset.card_pair hxy.symm⟩).isLt; omega)

private lemma extract_infinite_colorOne_clique {X : Type u} [DecidableEq X] {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hX : #X = κ) (c : {s : Finset X // s.card = 2} → Fin 2)
    (hstep : ∀ S : Set X, #S = κ → ∃ x ∈ S, κ ≤ #(colorOneNbhd c S x)) :
    ∃ H : Set X, #H = ℵ₀ ∧
      ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ H → c s = 1 := by
  have _ : Nonempty X := Cardinal.mk_ne_zero_iff.mp (hX ▸ (Cardinal.aleph0_pos.trans_le hκ).ne')
  have stepChoice : ∀ S : {S : Set X // #S = κ},
      ∃ x ∈ S.1, ∃ S' : Set X, S' ⊆ colorOneNbhd c S.1 x ∧ #S' = κ := fun S ↦ by
    obtain ⟨x, hxS, hxcard⟩ := hstep S.1 S.2
    obtain ⟨S', hS'sub, hS'card⟩ := Cardinal.le_mk_iff_exists_subset.mp hxcard
    exact ⟨x, hxS, S', hS'sub, hS'card⟩
  let nextState : {S : Set X // #S = κ} → X × {S : Set X // #S = κ} := fun S ↦
    let h := stepChoice S; (h.choose, ⟨h.choose_spec.2.choose, h.choose_spec.2.choose_spec.2⟩)
  let Sseq : ℕ → {S : Set X // #S = κ} :=
    Nat.rec ⟨Set.univ, by rw [Cardinal.mk_univ, hX]⟩ (fun _ st ↦ (nextState st).2)
  let xSeq : ℕ → X := fun n ↦ (nextState (Sseq n)).1
  have hS_sub : ∀ {n m : ℕ}, n ≤ m → (Sseq m).1 ⊆ (Sseq n).1 := fun hnm ↦ by
    induction hnm with
    | refl => exact Set.Subset.rfl
    | step _ ih =>
      exact (((stepChoice (Sseq _)).choose_spec.2.choose_spec.1).trans fun _ h ↦ h.1).trans ih
  have hx_in_nbhd : ∀ {n m : ℕ}, n < m → xSeq m ∈ colorOneNbhd c (Sseq n).1 (xSeq n) :=
    fun hnm ↦ (stepChoice (Sseq _)).choose_spec.2.choose_spec.1
      (hS_sub (Nat.succ_le_of_lt hnm) (stepChoice (Sseq _)).choose_spec.1)
  have hx_inj : Injective xSeq := fun n m hnm ↦ by
    rcases lt_trichotomy n m with hlt | rfl | hgt
    · exact False.elim ((hx_in_nbhd hlt).2.1 hnm.symm)
    · rfl
    · exact False.elim ((hx_in_nbhd hgt).2.1 hnm)
  refine ⟨Set.range xSeq, ?_, fun s hs ↦ ?_⟩
  · have hrange : Set.range xSeq = Set.range (fun n : ULift.{u} ℕ ↦ xSeq n.down) := by
      ext y; simp only [Set.mem_range, ULift.exists]
    rw [hrange, Cardinal.mk_range_eq _ fun _ _ h ↦ ULift.ext (hx_inj h)]; simp
  · obtain ⟨a, b, hab, hsab⟩ := card_eq_two_exists s.2
    obtain ⟨n, rfl⟩ := hs (hsab ▸ Finset.mem_insert_self _ _)
    obtain ⟨m, rfl⟩ := hs (hsab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hEq : s = ⟨{xSeq n, xSeq m}, Finset.card_pair hab⟩ := Subtype.ext hsab
    rcases lt_or_gt_of_ne (fun h ↦ hab (congrArg xSeq h)) with hlt | hgt
    · obtain ⟨-, _, hc1⟩ := hx_in_nbhd hlt; rw [hEq]; exact hc1
    · obtain ⟨-, _, hc1⟩ := hx_in_nbhd hgt
      rw [hEq, show (⟨{xSeq n, xSeq m}, Finset.card_pair hab⟩ : {r : Finset X // r.card = 2}) =
        ⟨{xSeq m, xSeq n}, Finset.card_pair hab.symm⟩ from Subtype.ext (Finset.pair_comm _ _)]
      exact hc1

private noncomputable def edmRegStep {X : Type u} [DecidableEq X] {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (c : {s : Finset X // s.card = 2} → Fin 2)
    (S : Set X) (hS : #S = κ ∧ ∀ x ∈ S, #(colorOneNbhd c S x) < κ)
    (α : κ.ord.ToType) (prev : Iio α → S) :
    {y : S // y.1 ∉ ⋃ β : Iio α, ({(prev β).1} ∪ colorOneNbhd c S (prev β).1)} := by
  classical
  have hIio : #(Iio α) < κ := (Cardinal.mk_Iio_lt α (by simp)).trans_eq (by simp)
  have hU_lt : #(⋃ β : Iio α, ({(prev β).1} ∪ colorOneNbhd c S (prev β).1)) < κ := by
    rw [Cardinal.card_iUnion_lt_iff_forall_of_isRegular hκ hIio]
    refine fun β ↦ (Cardinal.mk_union_le _ _).trans_lt
      (Cardinal.add_lt_of_lt hκ.aleph0_le ?_ (hS.2 _ (prev β).2))
    rw [Cardinal.mk_singleton]; exact Cardinal.one_lt_aleph0.trans_le hκ.aleph0_le
  have hex : ∃ y ∈ S, y ∉ ⋃ β : Iio α, ({(prev β).1} ∪ colorOneNbhd c S (prev β).1) := by
    by_contra hnone; push Not at hnone
    have hle := Cardinal.mk_le_mk_of_subset hnone; rw [hS.1] at hle
    exact not_lt_of_ge hle hU_lt
  exact ⟨⟨hex.choose, hex.choose_spec.1⟩, hex.choose_spec.2⟩

/-- **Erdős–Dushnik–Miller Theorem (Regular Case)**: if `κ` is a regular cardinal, then
`κ → (κ, ω)²`. -/
theorem erdosDushnikMiller_of_isRegular {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    PairAsymmArrow κ κ ℵ₀ := by
  classical
  intro X hX c
  by_cases hAll : ∀ S : Set X, #S = κ → ∃ x ∈ S, κ ≤ #(colorOneNbhd c S x)
  · exact Or.inr (extract_infinite_colorOne_clique hκ.aleph0_le hX c hAll)
  · push Not at hAll; obtain ⟨S, hScard, hSlt⟩ := hAll
    let step := edmRegStep hκ c S ⟨hScard, hSlt⟩
    let seq : κ.ord.ToType → S := WellFoundedLT.fix fun α rec ↦ (step α fun β ↦ rec β.1 β.2).1
    have hseq_not : ∀ α, (seq α).1 ∉ ⋃ β : Iio α, ({(seq β.1).1} ∪
        colorOneNbhd c S (seq β.1).1) := fun α ↦ by
      rw [show seq α = (step α fun β ↦ seq β.1).1 from WellFoundedLT.fix_eq _ α]
      exact (step α fun β ↦ seq β.1).2
    have hseq_inj : Injective (fun α ↦ (seq α).1) := fun α₁ α₂ hEq ↦ by
      rcases lt_trichotomy α₁ α₂ with hlt | rfl | hgt
      · exact False.elim (hseq_not α₂ (Set.mem_iUnion.mpr ⟨⟨α₁, hlt⟩, Or.inl hEq.symm⟩))
      · rfl
      · exact False.elim (hseq_not α₁ (Set.mem_iUnion.mpr ⟨⟨α₂, hgt⟩, Or.inl hEq⟩))
    refine Or.inl ⟨Set.range (fun α ↦ (seq α).1), ?_, fun s hs ↦ ?_⟩
    · rw [Cardinal.mk_range_eq _ hseq_inj]; simp
    · obtain ⟨a, b, hab, hsab⟩ := card_eq_two_exists s.2
      obtain ⟨α, rfl⟩ := hs (hsab ▸ Finset.mem_insert_self _ _)
      obtain ⟨β, rfl⟩ := hs (hsab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hαβ : α ≠ β := fun h ↦ hab (congrArg (fun x : κ.ord.ToType ↦ (seq x).1) h)
      rw [show s = ⟨{(seq α).1, (seq β).1}, Finset.card_pair hab⟩ from Subtype.ext hsab]
      rcases lt_or_gt_of_ne hαβ with hlt | hgt
      · exact colorOne_of_notMem_nbhd (seq β).2 hab.symm
          (fun hm ↦ hseq_not β (Set.mem_iUnion.mpr ⟨⟨α, hlt⟩, Or.inr hm⟩))
      · have h0 := colorOne_of_notMem_nbhd (seq α).2 hab
          (fun hm ↦ hseq_not α (Set.mem_iUnion.mpr ⟨⟨β, hgt⟩, Or.inr hm⟩))
        rw [show (⟨{(seq α).1, (seq β).1}, Finset.card_pair hab⟩ : {r : Finset X // r.card = 2}) =
          ⟨{(seq β).1, (seq α).1},
            Finset.card_pair hab.symm⟩ from Subtype.ext (Finset.pair_comm _ _)]
        exact h0

private def EdmGood {X : Type u} [DecidableEq X] {κ : Cardinal.{u}}
    (c : {s : Finset X // s.card = 2} → Fin 2) (S' : Set X)
    (κFun : κ.ord.cof.ord.ToType → Cardinal.{u})
    (α : κ.ord.cof.ord.ToType) (H : Set X) : Prop :=
  H ⊆ S' ∧ #H = κFun α ∧ (∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ H → c s = 0) ∧
    ∃ γ : κ.ord.cof.ord.ToType, ∀ x ∈ H, #(colorOneNbhd c S' x) < κFun γ

private noncomputable def edmSingStep {X : Type u} [DecidableEq X] {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hcf_lt : κ.ord.cof < κ) (c : {s : Finset X // s.card = 2} → Fin 2)
    (S' : Set X) (hS' : #S' = κ ∧ ∀ x ∈ S', #(colorOneNbhd c S' x) < κ)
    (h1 : ¬ ∃ H : Set X, #H = ℵ₀ ∧
      ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ H → c s = 1)
    (κFun : κ.ord.cof.ord.ToType → Cardinal.{u})
    (hκFun : (∀ α, (κFun α).IsRegular) ∧ (∀ α, κFun α < κ) ∧ (∀ μ < κ, ∃ α, μ < κFun α))
    (α : κ.ord.cof.ord.ToType) (prev : ∀ β : Iio α, {H : Set X // EdmGood c S' κFun β.1 H}) :
    {H : Set X // EdmGood c S' κFun α H ∧
      ∀ β : Iio α, Disjoint H ((prev β).1 ∪ ⋃ x ∈ (prev β).1, colorOneNbhd c S' x)} := by
  classical
  let I : Type u := κ.ord.cof.ord.ToType
  have hI_card : #I = κ.ord.cof := by simp [I]
  let B : Iio α → Set X := fun β ↦ (prev β).1 ∪ ⋃ x ∈ (prev β).1, colorOneNbhd c S' x
  let Bad : Set X := ⋃ β : Iio α, B β
  have hB_lt : ∀ β : Iio α, #(B β) < κ := fun β ↦ by
    obtain ⟨_, hHcard, -, ⟨γ, hγ⟩⟩ := (prev β).2
    let M : Cardinal.{u} := κFun β.1 ⊔ κFun γ
    have hM_inf : ℵ₀ ≤ M := (hκFun.1 β.1).aleph0_le.trans le_sup_left
    have hU_le : #(⋃ x ∈ (prev β).1, colorOneNbhd c S' x) ≤ M * M :=
      (Cardinal.mk_biUnion_le (fun x ↦ colorOneNbhd c S' x) (prev β).1).trans
        (mul_le_mul' (hHcard.le.trans le_sup_left)
          (ciSup_le' fun x ↦ (hγ x.1 x.2).le.trans le_sup_right))
    have hB_le : #(B β) ≤ M + M * M :=
      (Cardinal.mk_union_le _ _).trans (add_le_add (hHcard.le.trans le_sup_left) hU_le)
    rw [Cardinal.mul_eq_self hM_inf, Cardinal.add_eq_self hM_inf] at hB_le
    exact hB_le.trans_lt (sup_lt_iff.mpr ⟨hκFun.2.1 β.1, hκFun.2.1 γ⟩)
  have hIio_lt : #(Iio α) < κ.ord.cof := (Cardinal.mk_Iio_lt α (by simp)).trans_eq hI_card
  have hBad_lt : #Bad < κ := by
    have hsum : #Bad ≤ #(Iio α) * (⨆ β : Iio α, #(B β)) :=
      Cardinal.mk_iUnion_le_sum_mk.trans ((Cardinal.sum_le_sum _ (fun _ ↦ ⨆ β : Iio α, #(B β))
        fun β ↦ le_ciSup Cardinal.bddAbove_of_small β).trans (by simp))
    exact hsum.trans_lt (Cardinal.mul_lt_of_lt hκ (hIio_lt.trans hcf_lt)
      (Cardinal.iSup_lt_of_lt_cof_ord hIio_lt hB_lt))
  let R : Set X := S' \ Bad
  have hR_card : #R = κ := by
    apply le_antisymm ((Cardinal.mk_le_mk_of_subset Set.sdiff_subset).trans_eq hS'.1)
    by_contra! hRlt
    have hcov : S' ⊆ R ∪ Bad := fun x hx ↦ if hxB : x ∈ Bad then Or.inr hxB else Or.inl ⟨hx, hxB⟩
    exact not_lt_of_ge ((hS'.1 ▸ Cardinal.mk_le_mk_of_subset hcov).trans
      (Cardinal.mk_union_le _ _)) (Cardinal.add_lt_of_lt hκ hRlt hBad_lt)
  have hexγ : ∃ γ : I, κFun α ≤ #{x ∈ R | #(colorOneNbhd c S' x) < κFun γ} := by
    by_contra hnone; push Not at hnone
    have hcovR : R ⊆ ⋃ γ : I, {x ∈ R | #(colorOneNbhd c S' x) < κFun γ} := fun x hxR ↦ by
      obtain ⟨γ, hγ⟩ := hκFun.2.2 _ (hS'.2 x hxR.1); exact Set.mem_iUnion.mpr ⟨γ, hxR, hγ⟩
    have hR_le : #R ≤ κ.ord.cof * κFun α := (Cardinal.mk_le_mk_of_subset hcovR).trans
      (Cardinal.mk_iUnion_le_sum_mk.trans
        ((Cardinal.sum_le_sum _ (fun _ ↦ κFun α) fun γ ↦ (hnone γ).le).trans (by simp [hI_card])))
    exact not_lt_of_ge (hR_card ▸ hR_le) (Cardinal.mul_lt_of_lt hκ hcf_lt (hκFun.2.1 α))
  let γ : I := hexγ.choose
  have hT_ex := Cardinal.le_mk_iff_exists_subset.mp hexγ.choose_spec
  let T : Set X := hT_ex.choose
  have hTsub : T ⊆ {x ∈ R | #(colorOneNbhd c S' x) < κFun γ} := hT_ex.choose_spec.1
  let emb : T ↪ X := Function.Embedding.subtype _
  have h0_exists : ∃ H : Set X, EdmGood c S' κFun α H ∧ ∀ β : Iio α, Disjoint H (B β) := by
    rcases erdosDushnikMiller_of_isRegular (hκFun.1 α) T hT_ex.choose_spec.2
        (fun s ↦ c ⟨s.1.map emb, by rw [Finset.card_map, s.2]⟩) with
        ⟨H₀, hH₀card, hH₀⟩ | ⟨H₁, hH₁card, hH₁⟩
    · refine ⟨emb '' H₀, ⟨(Subtype.coe_image_subset T H₀).trans (hTsub.trans fun _ h ↦ h.1.1),
        ?_, pairHomogeneous_image_embedding emb hH₀, γ, fun x hx ↦ ?_⟩, fun β ↦ ?_⟩
      · rw [Cardinal.mk_image_eq emb.injective, hH₀card]
      · obtain ⟨t, -, rfl⟩ := hx; exact (hTsub t.2).2
      · rw [Set.disjoint_left]; intro x hxH hxB; obtain ⟨t, -, rfl⟩ := hxH
        exact (hTsub t.2).1.2 (Set.mem_iUnion.mpr ⟨β, hxB⟩)
    · exact False.elim (h1 ⟨emb '' H₁, (Cardinal.mk_image_eq emb.injective).trans hH₁card,
        pairHomogeneous_image_embedding emb hH₁⟩)
  exact ⟨h0_exists.choose, h0_exists.choose_spec⟩

/-- **Erdős–Dushnik–Miller Theorem (General Infinite Cardinals)**: for every infinite cardinal
`κ : Cardinal.{u}`, `κ → (κ, ω)²`. -/
theorem erdosDushnikMiller_infinite {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    PairAsymmArrow κ κ ℵ₀ := by
  rcases Cardinal.isRegular_or_isSingular hκ with hreg | hsing
  · exact erdosDushnikMiller_of_isRegular hreg
  · classical
    intro X hX c
    by_cases h1 : ∃ H : Set X, #H = ℵ₀ ∧
        ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ H → c s = 1
    · exact Or.inr h1
    · have hNotAll : ¬ ∀ S : Set X, #S = κ → ∃ x ∈ S, κ ≤ #(colorOneNbhd c S x) :=
        fun hAll ↦ h1 (extract_infinite_colorOne_clique hκ hX c hAll)
      push Not at hNotAll; obtain ⟨S', hS'card, hS'lt⟩ := hNotAll
      let I : Type u := κ.ord.cof.ord.ToType
      have hcf_lt : κ.ord.cof < κ := hsing.cof_ord_lt
      have hcf_inf : ℵ₀ ≤ κ.ord.cof :=
        (Cardinal.isRegular_cof (Cardinal.isSuccLimit_ord hκ)).aleph0_le
      obtain ⟨fSeq, hfSeq⟩ := Ordinal.exists_isFundamentalSeq (o := κ.ord) rfl
      let ξ : I → Ordinal.{u} := fun α ↦ (fSeq ⟨(Ordinal.ToType.mk.symm α).1, by simp⟩).1
      let κFun : I → Cardinal.{u} := fun α ↦ Order.succ ((ξ α).card ⊔ ℵ₀)
      have hκFun : (∀ α : I, (κFun α).IsRegular) ∧ (∀ α : I, κFun α < κ) ∧
          (∀ μ < κ, ∃ α : I, μ < κFun α) :=
        ⟨fun _ ↦ Cardinal.isRegular_succ le_sup_right,
         fun α ↦ hsing.isSuccLimit.succ_lt
           (sup_lt_iff.mpr ⟨Cardinal.lt_ord.mp (fSeq ⟨_, by simp⟩).2, hcf_inf.trans_lt hcf_lt⟩),
         fun μ hμ ↦ by
           obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hfSeq.isCofinal_range ⟨μ.ord, Cardinal.ord_lt_ord.mpr hμ⟩
           let α : I := Ordinal.ToType.mk ⟨i.1, by simp⟩
           refine ⟨α, lt_of_le_of_lt ((?_ : μ ≤ (ξ α).card).trans le_sup_left) (Order.lt_succ _)⟩
           rw [show ξ α = (fSeq i).1 by simp only [ξ, α, Ordinal.ToType.mk.symm_apply_apply],
             ← Cardinal.card_ord μ]
           exact Ordinal.card_le_card hi⟩
      let step := edmSingStep hκ hcf_lt c S' ⟨hS'card, hS'lt⟩ h1 κFun hκFun
      let recData : ∀ α : I, {H : Set X // EdmGood c S' κFun α H} :=
        WellFoundedLT.fix fun α rec ↦ let s := step α fun β ↦ rec β.1 β.2; ⟨s.1, s.2.1⟩
      have hdisj : ∀ {β α : I}, β < α →
          Disjoint (recData α).1 ((recData β).1 ∪ ⋃ x ∈ (recData β).1, colorOneNbhd c S' x) :=
        fun {β α} hβα ↦ by
          have hfix : recData α = ⟨(step α fun γ ↦ recData γ.1).1,
              (step α fun γ ↦ recData γ.1).2.1⟩ := WellFoundedLT.fix_eq _ α
          rw [show (recData α).1 = (step α fun γ ↦ recData γ.1).1
            from congrArg Subtype.val hfix]
          exact (step α fun γ ↦ recData γ.1).2.2 ⟨β, hβα⟩
      let H : Set X := ⋃ α : I, (recData α).1
      refine Or.inl ⟨H, le_antisymm (hX ▸ Cardinal.mk_set_le H) ?_, fun s hs ↦ ?_⟩
      · by_contra! hlt
        obtain ⟨α, hα⟩ := hκFun.2.2 (#H) hlt
        exact not_lt_of_ge ((recData α).2.2.1 ▸
          Cardinal.mk_le_mk_of_subset (Set.subset_iUnion (fun i ↦ (recData i).1) α)) hα
      · obtain ⟨x, y, hxy, hsxy⟩ := card_eq_two_exists s.2
        obtain ⟨α, hxα⟩ := Set.mem_iUnion.mp (hs (hsxy ▸ Finset.mem_insert_self _ _))
        obtain ⟨β, hyβ⟩ := Set.mem_iUnion.mp
          (hs (hsxy ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        rw [show s = ⟨{x, y}, Finset.card_pair hxy⟩ from Subtype.ext hsxy]
        rcases lt_trichotomy α β with hlt | rfl | hgt
        · exact colorOne_of_notMem_nbhd ((recData β).2.1 hyβ) hxy.symm
            (fun hm ↦ Set.disjoint_left.mp (hdisj hlt) hyβ (Or.inr (Set.mem_biUnion hxα hm)))
        · exact (recData α).2.2.2.1 ⟨{x, y}, Finset.card_pair hxy⟩
            (by simp [Set.insert_subset_iff, hxα, hyβ])
        · have h0 := colorOne_of_notMem_nbhd ((recData α).2.1 hxα) hxy
            (fun hm ↦ Set.disjoint_left.mp (hdisj hgt) hxα (Or.inr (Set.mem_biUnion hyβ hm)))
          rw [show (⟨{x, y}, Finset.card_pair hxy⟩ : {r : Finset X // r.card = 2}) =
            ⟨{y, x}, Finset.card_pair hxy.symm⟩ from Subtype.ext (Finset.pair_comm _ _)]
          exact h0

/-- **Singular Specialization of Erdős–Dushnik–Miller**: `ℵ_ω → (ℵ_ω, ω)²`. -/
theorem erdosDushnikMiller_alephOmega :
    PairAsymmArrow.{u} (ℵ_ Ordinal.omega0) (ℵ_ Ordinal.omega0) ℵ₀ :=
  erdosDushnikMiller_infinite (Cardinal.aleph0_le_aleph _)

end ErdosDushnikMiller

/-! ## Section 4: Carlson–Simpson Infinite Variable-Word Hales–Jewett Theorem -/

section CarlsonSimpson

open PaperLib.SetTheory.Ultrafilter (ellisNumakura_compactSubsemigroup_idempotent
  ultrafilterRightSemigroupMul ultrafilterRightSemigroupMul_def mem_ultrafilterRightSemigroupMul_iff
  ultrafilterRightSemigroupMul_assoc continuous_ultrafilterRightSemigroupMul_left
  map_ultrafilterRightSemigroupMul continuous_ultrafilter_map)
open PaperLib.SetTheory.NashWilliamsEllentuckHJ (halesJewett_monochromaticLine
  lineWildcards_nonempty mem_lineWildcards_iff)

/-- A variable word over `A`: a finite word over `Option A` containing a wildcard `none`. -/
@[ext] structure VariableWord (A : Type*) where
  /-- Underlying list of letters (`some a`) and wildcards (`none`). -/
  val : List (Option A)
  /-- Witness that the variable word contains at least one wildcard. -/
  hasWildcard : none ∈ val

/-- Every variable word is nonempty since it contains `none`. -/
theorem VariableWord.nonempty {A : Type*} (v : VariableWord A) : v.val ≠ [] := fun h ↦ by
  have := v.hasWildcard; rw [h] at this; simp at this

/-- Single-wildcard variable word `[none]` over `A`. -/
@[expose] def VariableWord.singleWildcard (A : Type*) : VariableWord A := ⟨[none], by simp⟩

/-- Concatenation of two variable words. -/
@[expose] def VariableWord.append {A : Type*} (v w : VariableWord A) : VariableWord A :=
  ⟨v.val ++ w.val, List.mem_append.mpr (Or.inl v.hasWildcard)⟩

@[simp] theorem VariableWord.append_val {A : Type*} (v w : VariableWord A) :
    (v.append w).val = v.val ++ w.val := rfl

/-- Scoped semigroup structure on `VariableWord A` given by concatenation. -/
scoped instance instVariableWordSemigroup {A : Type*} : Semigroup (VariableWord A) where
  mul := VariableWord.append
  mul_assoc u v w := VariableWord.ext (List.append_assoc u.val v.val w.val)

@[simp] theorem VariableWord.mul_eq_append {A : Type*} (v w : VariableWord A) :
    v * w = v.append w := rfl

/-- Evaluate a variable word `v` at `a : A` by substituting `a` for every wildcard `none`. -/
@[expose] def evalVariableWord {A : Type*} (a : A) (v : VariableWord A) : List A :=
  v.val.map fun o ↦ o.getD a

theorem evalVariableWord_def {A : Type*} (a : A) (v : VariableWord A) :
    evalVariableWord a v = v.val.map fun o ↦ o.getD a := rfl

@[simp] theorem evalVariableWord_singleWildcard {A : Type*} (a : A) :
    evalVariableWord a (VariableWord.singleWildcard A) = [a] := rfl

@[simp] theorem evalVariableWord_append {A : Type*} (a : A) (v w : VariableWord A) :
    evalVariableWord a (v.append w) = evalVariableWord a v ++ evalVariableWord a w := by
  simp [evalVariableWord, VariableWord.append]

theorem evalVariableWord_mul {A : Type*} (a : A) (v w : VariableWord A) :
    evalVariableWord a (v * w) = evalVariableWord a v ++ evalVariableWord a w :=
  evalVariableWord_append a v w

/-- Ordered finite instantiation of `v : ℕ → VariableWord A` along `idx : Fin k → ℕ` and
`a : Fin k → A`. -/
@[expose] def evalWordSeq {A : Type*} (v : ℕ → VariableWord A) {k : ℕ}
    (idx : Fin k → ℕ) (a : Fin k → A) : List A :=
  (List.ofFn fun j : Fin k ↦ evalVariableWord (a j) (v (idx j))).flatten

theorem evalWordSeq_def {A : Type*} (v : ℕ → VariableWord A) {k : ℕ}
    (idx : Fin k → ℕ) (a : Fin k → A) :
    evalWordSeq v idx a =
      (List.ofFn fun j : Fin k ↦ evalVariableWord (a j) (v (idx j))).flatten := rfl

@[simp] theorem evalWordSeq_zero {A : Type*} (v : ℕ → VariableWord A)
    (idx : Fin 0 → ℕ) (a : Fin 0 → A) : evalWordSeq v idx a = [] := by simp [evalWordSeq]

@[simp] theorem evalWordSeq_one {A : Type*} (v : ℕ → VariableWord A) (i : ℕ) (a : A) :
    evalWordSeq v (fun _ : Fin 1 ↦ i) (fun _ : Fin 1 ↦ a) = evalVariableWord a (v i) := by
  simp [evalWordSeq]

theorem evalWordSeq_snoc {A : Type*} (v : ℕ → VariableWord A) {k : ℕ}
    (idx : Fin (k + 1) → ℕ) (a : Fin (k + 1) → A) :
    evalWordSeq v idx a = evalWordSeq v (Fin.init idx) (Fin.init a) ++
      evalVariableWord (a (Fin.last k)) (v (idx (Fin.last k))) := by
  simp only [evalWordSeq, List.ofFn_succ', List.concat_eq_append, List.flatten_concat]; rfl

/-- Right-concatenation product on `Ultrafilter (List A)`. -/
@[expose] def ultrafilterListConcat {A : Type*} (p q : Ultrafilter (List A)) :
    Ultrafilter (List A) := p.bind fun x ↦ q.map (x ++ ·)

theorem ultrafilterListConcat_def {A : Type*} (p q : Ultrafilter (List A)) :
    ultrafilterListConcat p q = p.bind fun x ↦ q.map (x ++ ·) := rfl

/-- Concrete witness for `VariableWord Bool`. -/
private theorem variableWord_bool_witness :
    ∃ (v : ℕ → VariableWord Bool),
      evalVariableWord false (v 0) ≠ evalVariableWord true (v 0) ∧
      evalWordSeq v (fun j : Fin 2 ↦ j.1) (fun j : Fin 2 ↦ decide (j = 0)) =
        [false, true, false] := by
  let v₀ : VariableWord Bool := ⟨[some false, none], by simp⟩
  let v : ℕ → VariableWord Bool := fun n ↦ if n = 0 then v₀ else VariableWord.singleWildcard Bool
  refine ⟨v, by simp [v, v₀, evalVariableWord], ?_⟩
  simp only [evalWordSeq, List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil,
    List.append_nil, v, v₀, evalVariableWord, VariableWord.singleWildcard]
  decide

private lemma mem_ultrafilterListConcat_iff {A : Type*} (p q : Ultrafilter (List A))
    (S : Set (List A)) :
    S ∈ ultrafilterListConcat p q ↔ {x : List A | {y : List A | x ++ y ∈ S} ∈ q} ∈ p := by
  rw [ultrafilterListConcat, ← Ultrafilter.mem_coe]
  change S ∈ (↑p : Filter (List A)).bind (fun x ↦ ↑(q.map (x ++ ·))) ↔ _
  rw [Filter.mem_bind']; simp only [Ultrafilter.mem_coe, Ultrafilter.mem_map]; rfl

private structure WordWrap (A : Type*) where val : List A

private local instance instWordWrapSemigroup {A : Type*} : Semigroup (WordWrap A) where
  mul x y := ⟨x.val ++ y.val⟩
  mul_assoc x y z := congrArg WordWrap.mk (List.append_assoc x.val y.val z.val)

private def evalWrap {A : Type*} (a : A) (v : VariableWord A) : WordWrap A :=
  ⟨evalVariableWord a v⟩

private lemma evalWrap_mul {A : Type*} (a : A) (v w : VariableWord A) :
    evalWrap a (v * w) = evalWrap a v * evalWrap a w :=
  congrArg WordWrap.mk (evalVariableWord_mul a v w)

private def balancedSet (A : Type*) : Set (Ultrafilter (VariableWord A)) :=
  {q | ∀ a b : A, q.map (evalVariableWord a) = q.map (evalVariableWord b)}

private lemma balancedSet_isClosed (A : Type*) : IsClosed (balancedSet A) := by
  rw [show balancedSet A = ⋂ (a : A) (b : A),
      {q : Ultrafilter (VariableWord A) | q.map (evalVariableWord a) = q.map (evalVariableWord b)}
    from by ext q; simp [balancedSet]]
  exact isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
    isClosed_eq (continuous_ultrafilter_map (evalVariableWord a))
      (continuous_ultrafilter_map (evalVariableWord b))

private lemma balancedSet_mul {A : Type*} {q₁ q₂ : Ultrafilter (VariableWord A)}
    (hq₁ : q₁ ∈ balancedSet A) (hq₂ : q₂ ∈ balancedSet A) :
    ultrafilterRightSemigroupMul q₁ q₂ ∈ balancedSet A := fun a b ↦ by
  have hwrap : ∀ (q : Ultrafilter (VariableWord A)) (x : A),
      q.map (evalWrap x) = (q.map (evalVariableWord x)).map WordWrap.mk :=
    fun _ _ ↦ Ultrafilter.coe_injective rfl
  have hm := congrArg (Ultrafilter.map WordWrap.val) (by
    rw [map_ultrafilterRightSemigroupMul (evalWrap a) (evalWrap_mul a),
      map_ultrafilterRightSemigroupMul (evalWrap b) (evalWrap_mul b),
      hwrap q₁ a, hwrap q₂ a, hwrap q₁ b, hwrap q₂ b, hq₁ a b, hq₂ a b] :
    (ultrafilterRightSemigroupMul q₁ q₂).map (evalWrap a) =
      (ultrafilterRightSemigroupMul q₁ q₂).map (evalWrap b))
  have hcomp : ∀ x : A, ((ultrafilterRightSemigroupMul q₁ q₂).map (evalWrap x)).map WordWrap.val =
      (ultrafilterRightSemigroupMul q₁ q₂).map (evalVariableWord x) :=
    fun _ ↦ Ultrafilter.coe_injective Filter.map_map
  rwa [hcomp a, hcomp b] at hm

private lemma balancedSet_nonempty (A : Type*) [Finite A] :
    (balancedSet A).Nonempty := by
  let F : Set (List A) → Set (Ultrafilter (VariableWord A)) := fun S ↦
    (⋂ a : A, {q | evalVariableWord a ⁻¹' S ∈ q}) ∪ (⋂ a : A, {q | evalVariableWord a ⁻¹' Sᶜ ∈ q})
  have hF_closed : ∀ S : Set (List A), IsClosed (F S) := fun S ↦
    (isClosed_iInter fun _ ↦ ultrafilter_isClosed_basic _).union
      (isClosed_iInter fun _ ↦ ultrafilter_isClosed_basic _)
  have hF_sub : (⋂ S : Set (List A), F S) ⊆ balancedSet A := fun q hq a b ↦
    Ultrafilter.ext fun S ↦ by
      rcases Set.mem_iInter.mp hq S with hIn | hOut
      · simp only [Ultrafilter.mem_map]
        exact iff_of_true (Set.mem_iInter.mp hIn a) (Set.mem_iInter.mp hIn b)
      · simp only [Ultrafilter.mem_map]
        exact iff_of_false (Ultrafilter.compl_mem_iff_notMem.mp (Set.mem_iInter.mp hOut a))
          (Ultrafilter.compl_mem_iff_notMem.mp (Set.mem_iInter.mp hOut b))
  suffices hne : (⋂ S : Set (List A), F S).Nonempty from hne.mono hF_sub
  by_contra hEmpty; classical
  rw [Set.not_nonempty_iff_eq_empty] at hEmpty
  obtain ⟨u, hdisj⟩ := IsCompact.elim_finite_subfamily_closed isCompact_univ F hF_closed
    (Set.disjoint_iff_inter_eq_empty.mpr (by rw [Set.univ_inter, hEmpty]))
  obtain ⟨N, hHJ⟩ := halesJewett_monochromaticLine A (u → Bool)
  obtain ⟨l, col, hcol⟩ := hHJ (fun f (S : u) ↦ decide (List.ofFn f ∈ S.1))
  obtain ⟨i₀, hi₀⟩ := lineWildcards_nonempty l
  rw [mem_lineWildcards_iff] at hi₀
  let v : VariableWord A := ⟨List.ofFn l.idxFun, (List.mem_ofFn' _ _).mpr ⟨i₀, hi₀⟩⟩
  have heval : ∀ a : A, evalVariableWord a v = List.ofFn (l a) := fun a ↦ by
    rw [evalVariableWord, ← List.ofFn_comp']
    exact congrArg List.ofFn (funext fun i ↦ (Combinatorics.Line.coe_apply l a i).symm)
  refine Set.disjoint_left.mp hdisj (Set.mem_univ (pure v)) (Set.mem_iInter₂.mpr fun S hS ↦ ?_)
  by_cases hc : col ⟨S, hS⟩ = true
  · refine Or.inl (Set.mem_iInter.mpr fun a ↦ Ultrafilter.mem_pure.mpr ?_)
    have ha := congrFun (hcol a) ⟨S, hS⟩; rw [hc] at ha; simpa [heval a] using of_decide_eq_true ha
  · refine Or.inr (Set.mem_iInter.mpr fun a ↦ Ultrafilter.mem_pure.mpr ?_)
    have ha := congrFun (hcol a) ⟨S, hS⟩; rw [Bool.eq_false_iff.mpr hc] at ha
    simpa [heval a] using of_decide_eq_false ha

/-- **Balanced Idempotent Ultrafilter Theorem**: for any finite alphabet `A`, the closed
subsemigroup `E = {q : Ultrafilter (VariableWord A) | ∀ a b : A, q.map (evalVariableWord a) =
q.map (evalVariableWord b)}` contains an idempotent `q`, whose common projection
`p = q.map (evalVariableWord a₀)` is an idempotent in `Ultrafilter (List A)`. -/
theorem carlsonSimpson_exists_balanced_idempotent (A : Type*) [Finite A] :
    ∃ q : Ultrafilter (VariableWord A),
      (∀ a b : A, q.map (evalVariableWord a) = q.map (evalVariableWord b)) ∧
      q.bind (fun v ↦ q.map (v.append ·)) = q ∧
      ∀ a₀ : A, let p := q.map (evalVariableWord a₀)
        ultrafilterListConcat p p = p ∧ ∀ a : A, q.map (evalVariableWord a) = p := by
  obtain ⟨q, hqE, hqIdem⟩ := ellisNumakura_compactSubsemigroup_idempotent
    ultrafilterRightSemigroupMul ultrafilterRightSemigroupMul_assoc
    continuous_ultrafilterRightSemigroupMul_left
    (balancedSet_nonempty A) (balancedSet_isClosed A).isCompact
    (fun _ h₁ _ h₂ ↦ balancedSet_mul h₁ h₂)
  refine ⟨q, hqE, ?_, fun a₀ ↦ ⟨?_, fun a ↦ hqE a a₀⟩⟩
  · rw [ultrafilterRightSemigroupMul_def] at hqIdem; exact hqIdem
  · have hwrap := map_ultrafilterRightSemigroupMul (evalWrap a₀) (evalWrap_mul a₀) q q
    rw [hqIdem] at hwrap
    refine Ultrafilter.ext fun S ↦ ?_
    have hL : S ∈ ultrafilterListConcat (q.map (evalVariableWord a₀))
        (q.map (evalVariableWord a₀)) ↔
        {u : VariableWord A | {v : VariableWord A |
          evalVariableWord a₀ u ++ evalVariableWord a₀ v ∈ S} ∈ q} ∈ q := by
      simp only [mem_ultrafilterListConcat_iff, Ultrafilter.mem_map]; rfl
    have hR : WordWrap.val ⁻¹' S ∈ ultrafilterRightSemigroupMul
        (q.map (evalWrap a₀)) (q.map (evalWrap a₀)) ↔
        {u : VariableWord A | {v : VariableWord A |
          evalVariableWord a₀ u ++ evalVariableWord a₀ v ∈ S} ∈ q} ∈ q := by
      simp only [mem_ultrafilterRightSemigroupMul_iff, Ultrafilter.mem_map]; rfl
    rw [hL, ← hR, ← hwrap, Ultrafilter.mem_map]; rfl

private def addWordShell {A : Type*} [Fintype A] [DecidableEq A] (v : VariableWord A)
    (S : Finset (List A)) : Finset (List A) :=
  S ∪ (Finset.univ.image fun a : A ↦ evalVariableWord a v) ∪
    S.biUnion fun w ↦ Finset.univ.image fun a : A ↦ w ++ evalVariableWord a v

private noncomputable def csStep {A : Type*} [Fintype A] [DecidableEq A]
    (q : Ultrafilter (VariableWord A)) (p : Ultrafilter (List A))
    (hp_idem : ultrafilterListConcat p p = p) (hq_proj : ∀ a : A, q.map (evalVariableWord a) = p)
    (X₀ : Set (List A)) (hX₀ : X₀ ∈ p) (S : Finset (List A))
    (hS : ∀ w ∈ S, w ∈ X₀ ∧ {u : List A | w ++ u ∈ X₀} ∈ p) :
    Σ' v : VariableWord A, ∀ w ∈ addWordShell v S, w ∈ X₀ ∧ {u : List A | w ++ u ∈ X₀} ∈ p := by
  let X : Set (List A) := X₀ ∩ ⋂ w ∈ S, {u : List A | w ++ u ∈ X₀}
  have hX_mem : X ∈ p :=
    Filter.inter_mem hX₀ ((Filter.biInter_finset_mem S).mpr fun w hw ↦ (hS w hw).2)
  have hX_prod : {z : List A | {u : List A | z ++ u ∈ X} ∈ p} ∈ p :=
    (mem_ultrafilterListConcat_iff p p X).mp (hp_idem.symm ▸ hX_mem)
  have hq_mem : (⋂ a : A, evalVariableWord a ⁻¹'
      (X ∩ {z : List A | {u : List A | z ++ u ∈ X} ∈ p})) ∈ q :=
    Filter.iInter_mem.mpr fun a ↦ by
      rw [Ultrafilter.mem_coe, ← Ultrafilter.mem_map, hq_proj a]
      exact Filter.inter_mem hX_mem hX_prod
  have hex : ∃ v : VariableWord A,
      ∀ a : A, evalVariableWord a v ∈ X ∩ {z : List A | {u : List A | z ++ u ∈ X} ∈ p} := by
    obtain ⟨v, hv⟩ := q.nonempty_of_mem hq_mem; exact ⟨v, fun a ↦ Set.mem_iInter.mp hv a⟩
  refine ⟨hex.choose, fun w hw ↦ ?_⟩
  have hv := hex.choose_spec
  simp only [addWordShell, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_biUnion] at hw
  rcases hw with (hwS | ⟨a, rfl⟩) | ⟨w₀, hw₀, a, rfl⟩
  · exact hS w hwS
  · exact ⟨(hv a).1.1, Filter.mem_of_superset (hv a).2 fun _ hu ↦ hu.1⟩
  · refine ⟨(Set.mem_iInter₂.mp (hv a).1.2 w₀ hw₀ : _),
      Filter.mem_of_superset (hv a).2 fun u hu ↦ ?_⟩
    simpa [List.append_assoc] using (Set.mem_iInter₂.mp hu.2 w₀ hw₀ : w₀ ++ _ ∈ X₀)

private lemma evalWordSeq_mem_shell {A : Type*} [Fintype A] [DecidableEq A]
    (v : ℕ → VariableWord A) (Sseq : ℕ → Finset (List A))
    (hstep : ∀ n, Sseq (n + 1) = addWordShell (v n) (Sseq n)) :
    ∀ {k n : ℕ}, 0 < k → ∀ (idx : Fin k → ℕ), StrictMono idx → (∀ j, idx j < n) →
      ∀ (a : Fin k → A), evalWordSeq v idx a ∈ Sseq n := by
  have hmono : ∀ {m n : ℕ}, m ≤ n → Sseq m ⊆ Sseq n := fun hmn ↦ by
    induction hmn with
    | refl => exact Finset.Subset.rfl
    | step _ ih =>
      intro w hw; rw [hstep _]; simp only [addWordShell, Finset.mem_union]
      exact Or.inl (Or.inl (ih hw))
  intro k; induction k with
  | zero => intro _ hk; omega
  | succ k ih =>
    intro n _ idx hidx hbound a; cases k with
    | zero =>
      refine hmono (hbound 0) ?_; rw [hstep (idx 0)]
      simp only [addWordShell, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      rw [show idx = fun _ ↦ idx 0 from funext fun i ↦ congrArg idx (Fin.eq_zero i),
        show a = fun _ ↦ a 0 from funext fun i ↦ congrArg a (Fin.eq_zero i), evalWordSeq_one]
      exact Or.inl (Or.inr ⟨a 0, rfl⟩)
    | succ m =>
      have hw₀ := ih (Nat.succ_pos m) (Fin.init idx) (fun _ _ h ↦ hidx h)
        (fun j ↦ hidx (Fin.castSucc_lt_last j)) (Fin.init a)
      refine hmono (hbound (Fin.last (m + 1))) ?_
      rw [hstep (idx (Fin.last (m + 1))), evalWordSeq_snoc]
      simp only [addWordShell, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_univ, true_and]
      exact Or.inr ⟨_, hw₀, a (Fin.last (m + 1)), rfl⟩

/-- **Carlson–Simpson Infinite Variable-Word Hales–Jewett Theorem**: for every finite coloring
`c : List A → C` of finite words over a finite alphabet `A`, there exist a color `col : C` and
an infinite sequence `v : ℕ → VariableWord A` of variable words such that every nonempty strictly
increasing finite instantiation `evalWordSeq v idx a` receives color `col`. -/
theorem carlsonSimpson_dualRamsey_variableWordHales {A C : Type*} [Finite A] [Finite C]
    (c : List A → C) :
    ∃ (col : C) (v : ℕ → VariableWord A),
      ∀ (k : ℕ), 0 < k → ∀ (idx : Fin k → ℕ), StrictMono idx →
        ∀ (a : Fin k → A), c (evalWordSeq v idx a) = col := by
  by_cases hA : Nonempty A
  · classical
    let _ : Fintype A := Fintype.ofFinite A
    obtain ⟨q, -, -, hq⟩ := carlsonSimpson_exists_balanced_idempotent A
    obtain ⟨hp_idem, hq_proj⟩ := hq (Classical.arbitrary A)
    let p : Ultrafilter (List A) := q.map (evalVariableWord (Classical.arbitrary A))
    obtain ⟨col, hcol_eq⟩ := Ultrafilter.eq_pure_of_finite (p.map c)
    have hX₀ : c ⁻¹' {col} ∈ p := by
      rw [← Ultrafilter.mem_map, hcol_eq, Ultrafilter.mem_pure]; rfl
    let State := {S : Finset (List A) //
      ∀ w ∈ S, w ∈ c ⁻¹' {col} ∧ {u : List A | w ++ u ∈ c ⁻¹' {col}} ∈ p}
    let Sseq : ℕ → State := Nat.rec ⟨∅, by simp⟩ fun _ st ↦
      let step := csStep q p hp_idem hq_proj (c ⁻¹' {col}) hX₀ st.1 st.2
      ⟨addWordShell step.1 st.1, step.2⟩
    let v : ℕ → VariableWord A := fun n ↦
      (csStep q p hp_idem hq_proj (c ⁻¹' {col}) hX₀ (Sseq n).1 (Sseq n).2).1
    refine ⟨col, v, fun k hk idx hidx a ↦ ?_⟩
    cases k with
    | zero => omega
    | succ m =>
      exact ((Sseq (idx (Fin.last m) + 1)).2 _
        (evalWordSeq_mem_shell v (fun n ↦ (Sseq n).1) (fun _ ↦ rfl) hk idx hidx
          (fun j ↦ Nat.lt_succ_of_le (hidx.monotone (Fin.le_last j))) a)).1
  · let _ : IsEmpty A := not_nonempty_iff.mp hA
    exact ⟨c [], fun _ ↦ VariableWord.singleWildcard A,
      fun k hk _ _ a ↦ False.elim (IsEmpty.false (a ⟨0, hk⟩))⟩

/-- Finite-subsequence specialization of Carlson–Simpson. -/
theorem carlsonSimpson_variableWord_finiteSubsequence {A C : Type*} [Finite A] [Finite C]
    (m : ℕ) (c : List A → C) :
    ∃ (col : C) (v : Fin m → VariableWord A),
      ∀ (k : ℕ), 0 < k → ∀ (idx : Fin k → Fin m), StrictMono idx →
        ∀ (a : Fin k → A),
          c (List.ofFn fun j : Fin k ↦ evalVariableWord (a j) (v (idx j))).flatten = col := by
  obtain ⟨col, v, hv⟩ := carlsonSimpson_dualRamsey_variableWordHales c
  exact ⟨col, fun i ↦ v i.1, fun k hk idx hidx a ↦
    hv k hk (fun j ↦ (idx j).1) (Fin.val_strictMono.comp hidx) a⟩

/-- Unbounded monochromatic variable-word corollary: every finite coloring of `List A` admits
arbitrarily long single variable words all of whose instantiations receive the same color. -/
theorem carlsonSimpson_variableWord_monochromaticLine {A C : Type*} [Finite A] [Finite C]
    (c : List A → C) :
    ∃ col : C, ∀ n : ℕ, ∃ v : VariableWord A,
      n ≤ v.val.length ∧ ∀ a : A, c (evalVariableWord a v) = col := by
  obtain ⟨col, v, hv⟩ := carlsonSimpson_dualRamsey_variableWordHales c
  let wSeq : ℕ → VariableWord A := Nat.rec (v 0) fun n acc ↦ acc.append (v (n + 1))
  have hw_len : ∀ m : ℕ, m + 1 ≤ (wSeq m).val.length := fun m ↦ by
    induction m with
    | zero => exact List.length_pos_of_ne_nil (v 0).nonempty
    | succ m ih =>
      have h1 : 1 ≤ (v (m + 1)).val.length := List.length_pos_of_ne_nil (v (m + 1)).nonempty
      change m + 1 + 1 ≤ ((wSeq m).append (v (m + 1))).val.length
      rw [VariableWord.append_val, List.length_append]; omega
  have hw_eval : ∀ (m : ℕ) (a : A), evalVariableWord a (wSeq m) =
      evalWordSeq v (fun j : Fin (m + 1) ↦ j.1) (fun _ ↦ a) := fun m a ↦ by
    induction m with
    | zero => exact (evalWordSeq_one v 0 a).symm
    | succ m ih =>
      change evalVariableWord a ((wSeq m).append (v (m + 1))) = _
      rw [evalVariableWord_append, ih]
      exact (evalWordSeq_snoc v (fun j : Fin (m + 2) ↦ j.1) (fun _ ↦ a)).symm
  refine ⟨col, fun n ↦ ?_⟩
  cases n with
  | zero => exact ⟨wSeq 0, Nat.zero_le _, fun a ↦ by
      rw [hw_eval 0 a]; exact hv 1 Nat.one_pos _ Fin.val_strictMono _⟩
  | succ m => exact ⟨wSeq m, hw_len m, fun a ↦ by
      rw [hw_eval m a]; exact hv (m + 1) (Nat.succ_pos m) _ Fin.val_strictMono _⟩

/-- Concrete witness applying `carlsonSimpson_dualRamsey_variableWordHales` to length parity. -/
private theorem carlsonSimpson_finTwo_witness :
    ∃ (col : Fin 2) (v : ℕ → VariableWord Bool),
      ∀ (k : ℕ), 0 < k → ∀ (idx : Fin k → ℕ), StrictMono idx →
        ∀ (a : Fin k → Bool),
          (⟨(evalWordSeq v idx a).length % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = col :=
  carlsonSimpson_dualRamsey_variableWordHales
    (fun w : List Bool ↦ (⟨w.length % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2))

end CarlsonSimpson

end

end PaperLib.SetTheory.Ramsey
