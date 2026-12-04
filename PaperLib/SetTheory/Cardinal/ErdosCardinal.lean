module

public import PaperLib.SetTheory.Cardinal.ClubFilter
public import PaperLib.SetTheory.Cardinal.KurepaTree
public import PaperLib.SetTheory.Cardinal.PartitionCalculus
public import PaperLib.SetTheory.Cardinal.PolarizedPartition
public import PaperLib.SetTheory.Cardinal.WeakPower

import PaperLib.SetTheory.Ordinal.PartitionCalculus
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Erdős Cardinals, Weakly Compact Cardinals, and Ineffable Cardinals

This module develops (in Lean with standard axioms) the combinatorial definitions and fundamental
properties of Erdős cardinals, $\omega_1$-Erdős cardinals, weakly compact cardinals, and
ineffable cardinals:

1. **Erdős and $\omega_1$-Erdős cardinals**:
   `Cardinal.IsErdos κ lam` ($\kappa \longrightarrow (\lambda)^{<\omega}_2$: every $2$-coloring
   of finite subsets of `κ.ord.ToType` admits a subset $U$ of order type `lam.ord` that is
   monochromatic on $[U]^n$ for every $n \in \mathbb{N}$), its specialization
   `Cardinal.IsOmegaOneErdos lam` ($\lambda \longrightarrow (\omega_1)^{<\omega}_2$), monotonicity,
   the lower bound $\aleph_1 \le \lambda$, and the continuum bound $2^{\aleph_0} < \kappa$ whenever
   $\kappa \longrightarrow (\lambda)^{<\omega}_2$ for uncountable $\lambda$.
2. **Weakly compact and ineffable cardinals**:
   `Cardinal.IsWeaklyCompact κ` (strongly inaccessible cardinals satisfying the tree property:
   every $\kappa$-tree has a $\kappa$-cofinal branch) and `Cardinal.IsIneffable κ` (regular
   uncountable cardinals $\kappa$ such that every $\kappa$-sequence of subsets $A_\alpha \subseteq
   \mathrm{Iio}(\alpha)$ is guessed coherently on a stationary set), together with regularity of
   ineffable cardinals.
3. **Sharpness and negative witnesses**:
   non-existence of $\omega_1$-Erdős, weakly compact, and ineffable cardinals at $\aleph_0$ and
   $\aleph_1$, and failure of $\kappa \longrightarrow (\kappa^+)^{<\omega}_2$.

## Main declarations

- `Cardinal.IsErdos`, `Cardinal.isErdos_def`, `Cardinal.isErdos_iff`,
  `Cardinal.IsErdos.mono_left`, `Cardinal.IsErdos.mono_right`, `Cardinal.IsErdos.le`,
  `Cardinal.IsErdos.partitionArrow`, `Cardinal.IsErdos.two_power_aleph0_lt`.
- `Cardinal.IsOmegaOneErdos`, `Cardinal.isOmegaOneErdos_def`, `Cardinal.isOmegaOneErdos_iff`,
  `Cardinal.IsOmegaOneErdos.isErdos`, `Cardinal.IsOmegaOneErdos.aleph_one_le`,
  `Cardinal.IsOmegaOneErdos.aleph0_lt`, `Cardinal.IsOmegaOneErdos.two_power_aleph0_lt`.
- `Cardinal.not_isErdos_self_succ`, `Cardinal.not_isOmegaOneErdos_aleph0`,
  `Cardinal.not_isOmegaOneErdos_aleph_one`.
- `Cardinal.IsWeaklyCompact`, `Cardinal.isWeaklyCompact_def`, `Cardinal.isWeaklyCompact_iff`,
  `Cardinal.IsWeaklyCompact.isInaccessible`, `Cardinal.IsWeaklyCompact.isWeaklyInaccessible`,
  `Cardinal.IsWeaklyCompact.exists_isCofinalBranch`, `Cardinal.not_isWeaklyCompact_aleph0`,
  `Cardinal.not_isWeaklyCompact_aleph_one`.
- `Cardinal.IsIneffable`, `Cardinal.isIneffable_def`, `Cardinal.isIneffable_iff`,
  `Cardinal.IsIneffable.isRegular`, `Cardinal.not_isIneffable_aleph0`,
  `Cardinal.not_isIneffable_aleph_one`.
-/

@[expose] public section

open Function Set
open scoped Cardinal Ordinal

universe u

private def finMin {α : Type*} [LinearOrder α] (s : Finset α) (h : 1 ≤ s.card) : α :=
  s.min' (Finset.card_pos.mp (by omega))

private lemma card_erase_finMin {α : Type*} [LinearOrder α] (s : Finset α) (h : 1 ≤ s.card) :
    (s.erase (finMin s h)).card = s.card - 1 :=
  Finset.card_erase_of_mem (Finset.min'_mem s _)

private def finSecond {α : Type*} [LinearOrder α] (s : Finset α) (h : 2 ≤ s.card) : α :=
  (s.erase (finMin s (by omega))).min'
    (Finset.card_pos.mp (by have := card_erase_finMin s (by omega); omega))

private lemma card_erase_finSecond {α : Type*} [LinearOrder α] (s : Finset α) (h : 2 ≤ s.card) :
    ((s.erase (finMin s (by omega))).erase (finSecond s h)).card = s.card - 2 := by
  have h1 := card_erase_finMin s (by omega)
  have h2 := Finset.card_erase_of_mem (Finset.min'_mem (s.erase (finMin s (by omega)))
    (Finset.card_pos.mp (by omega)))
  unfold finSecond
  rw [h2, h1]
  omega

private def finThird {α : Type*} [LinearOrder α] (s : Finset α) (h : 3 ≤ s.card) : α :=
  ((s.erase (finMin s (by omega))).erase (finSecond s (by omega))).min'
    (Finset.card_pos.mp (by have := card_erase_finSecond s (by omega); omega))

private lemma finMin_lt_finSecond {α : Type*} [LinearOrder α] (s : Finset α) (h : 2 ≤ s.card) :
    finMin s (by omega) < finSecond s h := by
  have hmem := Finset.min'_mem (s.erase (finMin s (by omega)))
    (Finset.card_pos.mp (by have := card_erase_finMin s (by omega); omega))
  obtain ⟨hne, hmem_s⟩ := Finset.mem_erase.mp hmem
  exact lt_of_le_of_ne (Finset.min'_le s _ hmem_s) (Ne.symm hne)

private lemma finMin_pair_of_lt {α : Type*} [LinearOrder α] {a b : α} (hab : a < b) :
    finMin ({a, b} : Finset α) (by rw [Finset.card_pair hab.ne]; omega) = a := by
  refine le_antisymm (Finset.min'_le _ a (by simp)) (Finset.le_min' _ _ _ fun x hx ↦ ?_)
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact le_rfl
  · rw [Finset.mem_singleton.mp hx]; exact hab.le

private lemma finSecond_pair_of_lt {α : Type*} [LinearOrder α] {a b : α} (hab : a < b) :
    finSecond ({a, b} : Finset α) (by rw [Finset.card_pair hab.ne]) = b := by
  have h1 := finMin_pair_of_lt hab
  have her : ({a, b} : Finset α).erase a = {b} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hne, h⟩ ↦ h.resolve_left hne, fun hx ↦ ?_⟩
    subst hx
    exact ⟨hab.ne', Or.inr rfl⟩
  simp only [finSecond, h1, her, Finset.min'_singleton]

private lemma finMin_triple_of_lt {α : Type*} [LinearOrder α] {a b d : α}
    (hab : a < b) (hbd : b < d) :
    finMin ({a, b, d} : Finset α) (by
      simp [Finset.card_insert_of_notMem, Finset.card_pair hbd.ne, hab.ne,
        (hab.trans hbd).ne]) = a := by
  refine le_antisymm (Finset.min'_le _ a (by simp)) (Finset.le_min' _ _ _ fun x hx ↦ ?_)
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact le_rfl
  · rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hab.le
    · rw [Finset.mem_singleton.mp hx]; exact (hab.trans hbd).le

private lemma finSecond_triple_of_lt {α : Type*} [LinearOrder α] {a b d : α}
    (hab : a < b) (hbd : b < d) :
    finSecond ({a, b, d} : Finset α) (by
      simp [Finset.card_insert_of_notMem, Finset.card_pair hbd.ne, hab.ne,
        (hab.trans hbd).ne]) = b := by
  have h1 := finMin_triple_of_lt hab hbd
  have had : a < d := hab.trans hbd
  have her : ({a, b, d} : Finset α).erase a = {b, d} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hne, h⟩ ↦ h.resolve_left hne, fun hx ↦ ?_⟩
    rcases hx with rfl | rfl
    · exact ⟨hab.ne', Or.inr (Or.inl rfl)⟩
    · exact ⟨had.ne', Or.inr (Or.inr rfl)⟩
  simp only [finSecond, h1, her]
  exact finMin_pair_of_lt hbd

private lemma finThird_triple_of_lt {α : Type*} [LinearOrder α] {a b d : α}
    (hab : a < b) (hbd : b < d) :
    finThird ({a, b, d} : Finset α) (by
      simp [Finset.card_insert_of_notMem, Finset.card_pair hbd.ne, hab.ne,
        (hab.trans hbd).ne]) = d := by
  have h1 := finMin_triple_of_lt hab hbd
  have h2 := finSecond_triple_of_lt hab hbd
  have had : a < d := hab.trans hbd
  have her1 : ({a, b, d} : Finset α).erase a = {b, d} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hne, h⟩ ↦ h.resolve_left hne, fun hx ↦ ?_⟩
    rcases hx with rfl | rfl
    · exact ⟨hab.ne', Or.inr (Or.inl rfl)⟩
    · exact ⟨had.ne', Or.inr (Or.inr rfl)⟩
  have her2 : ({b, d} : Finset α).erase b = {d} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hne, h⟩ ↦ h.resolve_left hne, fun hx ↦ ?_⟩
    subst hx
    exact ⟨hbd.ne', Or.inr rfl⟩
  simp only [finThird, h1, h2, her1, her2, Finset.min'_singleton]

private lemma finMin_image_strictMono {α : Type*} [LinearOrder α] {u : ℕ → α}
    (hu : StrictMono u) {N : ℕ} (hN : 1 ≤ N) :
    finMin ((Finset.range N).image u)
      (by rw [Finset.card_image_of_injective _ hu.injective, Finset.card_range]; omega) = u 0 := by
  refine le_antisymm
    (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hN, rfl⟩))
    (Finset.le_min' _ _ _ fun x hx ↦ ?_)
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
  exact hu.monotone (Nat.zero_le k)

private lemma finSecond_image_strictMono {α : Type*} [LinearOrder α] {u : ℕ → α}
    (hu : StrictMono u) {N : ℕ} (hN : 2 ≤ N) :
    finSecond ((Finset.range N).image u)
      (by rw [Finset.card_image_of_injective _ hu.injective, Finset.card_range]; omega) = u 1 := by
  have h1 := finMin_image_strictMono hu (by omega : 1 ≤ N)
  simp only [finSecond, h1]
  refine le_antisymm
    (Finset.min'_le _ _ (Finset.mem_erase.mpr ⟨(hu zero_lt_one).ne',
      Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr hN, rfl⟩⟩))
    (Finset.le_min' _ _ _ fun x hx ↦ ?_)
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hx
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hmem
  have hk0 : k ≠ 0 := fun h0 ↦ hne (h0 ▸ rfl)
  exact hu.monotone (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0))

private lemma finThird_image_strictMono {α : Type*} [LinearOrder α] {u : ℕ → α}
    (hu : StrictMono u) {N : ℕ} (hN : 3 ≤ N) :
    finThird ((Finset.range N).image u)
      (by rw [Finset.card_image_of_injective _ hu.injective, Finset.card_range]; omega) = u 2 := by
  have h1 := finMin_image_strictMono hu (by omega : 1 ≤ N)
  have h2 := finSecond_image_strictMono hu (by omega : 2 ≤ N)
  simp only [finThird, h1, h2]
  refine le_antisymm
    (Finset.min'_le _ _ (Finset.mem_erase.mpr ⟨(hu one_lt_two).ne',
      Finset.mem_erase.mpr ⟨(hu zero_lt_two).ne',
        Finset.mem_image.mpr ⟨2, Finset.mem_range.mpr hN, rfl⟩⟩⟩))
    (Finset.le_min' _ _ _ fun x hx ↦ ?_)
  obtain ⟨hne1, hx1⟩ := Finset.mem_erase.mp hx
  obtain ⟨hne0, hmem⟩ := Finset.mem_erase.mp hx1
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hmem
  have hk0 : k ≠ 0 := fun h0 ↦ hne0 (h0 ▸ rfl)
  have hk1 : k ≠ 1 := fun h1 ↦ hne1 (h1 ▸ rfl)
  exact hu.monotone (by omega)

namespace Cardinal

/-! ### 1. Erdős Cardinals and $\omega_1$-Erdős Cardinals -/

section ErdosCardinals

/-- The Erdős partition relation $\kappa \longrightarrow (\lambda)^{<\omega}_2$: every
$2$-coloring `c : Finset κ.ord.ToType → Bool` admits a subset `U : Set κ.ord.ToType` of order type
`typeLT U = lam.ord` such that for every `n : ℕ`, `c` is constant on the `n`-element subsets of
`U`. -/
def IsErdos (κ lam : Cardinal.{u}) : Prop :=
  ∀ c : Finset κ.ord.ToType → Bool, ∃ U : Set κ.ord.ToType,
    typeLT U = lam.ord ∧
    ∀ n : ℕ, ∃ i : Bool, ∀ s : Finset κ.ord.ToType,
      (s : Set κ.ord.ToType) ⊆ U → s.card = n → c s = i

theorem isErdos_def (κ lam : Cardinal.{u}) :
    IsErdos κ lam =
      (∀ c : Finset κ.ord.ToType → Bool, ∃ U : Set κ.ord.ToType,
        typeLT U = lam.ord ∧
        ∀ n : ℕ, ∃ i : Bool, ∀ s : Finset κ.ord.ToType,
          (s : Set κ.ord.ToType) ⊆ U → s.card = n → c s = i) := rfl

@[simp, grind =]
theorem isErdos_iff {κ lam : Cardinal.{u}} :
    IsErdos κ lam ↔
      ∀ c : Finset κ.ord.ToType → Bool, ∃ U : Set κ.ord.ToType,
        typeLT U = lam.ord ∧
        ∀ n : ℕ, ∃ i : Bool, ∀ s : Finset κ.ord.ToType,
          (s : Set κ.ord.ToType) ⊆ U → s.card = n → c s = i := Iff.rfl

/-- Left monotonicity of `Cardinal.IsErdos`: if `κ ≤ κ'` and $\kappa \longrightarrow
(\lambda)^{<\omega}_2$, then $\kappa' \longrightarrow (\lambda)^{<\omega}_2$. -/
theorem IsErdos.mono_left {κ κ' lam : Cardinal.{u}} (hκ : κ ≤ κ') (h : IsErdos κ lam) :
    IsErdos κ' lam := by
  intro c'
  let e : κ.ord.ToType ↪o κ'.ord.ToType := Ordinal.toTypeOrderEmbedding (ord_le_ord.mpr hκ)
  obtain ⟨U, hU_tp, hU_hom⟩ := h fun s ↦ c' (s.map e.toEmbedding)
  refine ⟨e '' U, (Ordinal.typeLT_image_orderEmbedding e U).trans hU_tp, fun n ↦ ?_⟩
  obtain ⟨i, hi⟩ := hU_hom n
  refine ⟨i, fun s' hs'_sub hs'_card ↦ ?_⟩
  have hex : ∀ x : s', ∃ a ∈ U, e a = x.1 := fun x ↦ hs'_sub x.2
  choose aOf haOf_mem haOf_eq using hex
  let s : Finset κ.ord.ToType := s'.attach.image aOf
  have hs_map : s.map e.toEmbedding = s' := by
    ext x
    simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, s, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists]
    refine ⟨?_, fun hx ↦ ⟨aOf ⟨x, hx⟩, ⟨x, hx, rfl⟩, haOf_eq ⟨x, hx⟩⟩⟩
    rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact (haOf_eq ⟨y, hy⟩) ▸ hy
  have hs_card : s.card = n := by
    rw [← Finset.card_map e.toEmbedding, hs_map, hs'_card]
  have hs_sub : (s : Set κ.ord.ToType) ⊆ U := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact haOf_mem x
  rw [← hs_map]
  exact hi s hs_sub hs_card

/-- Right monotonicity of `Cardinal.IsErdos`: if `lam' ≤ lam` and $\kappa \longrightarrow
(\lambda)^{<\omega}_2$, then $\kappa \longrightarrow (\lambda')^{<\omega}_2$. -/
theorem IsErdos.mono_right {κ lam lam' : Cardinal.{u}} (hlam : lam' ≤ lam) (h : IsErdos κ lam) :
    IsErdos κ lam' := by
  intro c
  obtain ⟨U, hU_tp, hU_hom⟩ := h c
  obtain ⟨U', hU'_sub, hU'_tp⟩ :=
    Ordinal.exists_subset_typeLT_eq_of_le (hU_tp ▸ ord_le_ord.mpr hlam)
  exact ⟨U', hU'_tp, fun n ↦ let ⟨i, hi⟩ := hU_hom n; ⟨i, fun s hs ↦ hi s (hs.trans hU'_sub)⟩⟩

/-- If $\kappa \longrightarrow (\lambda)^{<\omega}_2$, then $\lambda \le \kappa$. -/
theorem IsErdos.le {κ lam : Cardinal.{u}} (h : IsErdos κ lam) : lam ≤ κ := by
  obtain ⟨U, hU_tp, -⟩ := h fun _ ↦ true
  have hord : lam.ord ≤ κ.ord := hU_tp ▸ Ordinal.typeLT_le_of_subset_toType U
  exact ord_le_ord.mp hord

/-- For every `n : ℕ`, $\kappa \longrightarrow (\lambda)^{<\omega}_2$ implies the finite-exponent
$2$-color partition relation $\kappa \longrightarrow (\lambda)^n_2$. -/
theorem IsErdos.partitionArrow {κ lam : Cardinal.{u}} (h : IsErdos κ lam) (n : ℕ) :
    Cardinal.PartitionArrow κ lam n 2 := by
  rw [Cardinal.partitionArrow_iff]
  intro X hX c
  obtain ⟨e⟩ := Cardinal.eq.mp (hX.trans (mk_ord_toType κ).symm)
  let c' : Finset κ.ord.ToType → Bool := fun s ↦
    if hs : s.card = n then
      decide (c ⟨s.map e.symm.toEmbedding, by simpa using hs⟩ = 1)
    else false
  obtain ⟨U, hU_tp, hU_hom⟩ := h c'
  obtain ⟨i, hi⟩ := hU_hom n
  refine ⟨e.symm '' U, ?_, Set.isMonochromatic_iff.mpr ⟨if i then 1 else 0, fun s hs_sub ↦ ?_⟩⟩
  · rw [Cardinal.mk_image_eq e.symm.injective]
    have hcard := congrArg Ordinal.card hU_tp
    rw [Ordinal.card_type, Cardinal.card_ord] at hcard
    exact hcard
  · let s' : Finset κ.ord.ToType := s.1.map e.toEmbedding
    have hs'_sub : (s' : Set κ.ord.ToType) ⊆ U := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
      obtain ⟨u, huU, hux⟩ := hs_sub hx
      simpa [← hux] using huU
    have hs'_card : s'.card = n := by simpa [s'] using s.2
    have hmap : s'.map e.symm.toEmbedding = s.1 := by
      ext x; simp [s']
    have hcs' := hi s' hs'_sub hs'_card
    simp only [c', hs'_card, ↓reduceDIte] at hcs'
    have hval : c ⟨s'.map e.symm.toEmbedding, by simpa using hs'_card⟩ = c s :=
      congrArg c (Subtype.ext hmap)
    rw [hval] at hcs'
    cases i <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
      decide_eq_false_iff_not] at hcs' ⊢
    · exact Fin.ext (by omega)
    · exact hcs'

/-- No cardinal $\kappa$ satisfies $\kappa \longrightarrow (\kappa^+)^{<\omega}_2$. -/
theorem not_isErdos_self_succ (κ : Cardinal.{u}) : ¬ IsErdos κ (Order.succ κ) :=
  fun h ↦ (Order.lt_succ κ).not_ge h.le

/-- A cardinal $\lambda$ is *$\omega_1$-Erdős* if $\lambda \longrightarrow (\omega_1)^{<\omega}_2$.
-/
def IsOmegaOneErdos (lam : Cardinal.{u}) : Prop :=
  IsErdos lam (Cardinal.aleph 1)

theorem isOmegaOneErdos_def (lam : Cardinal.{u}) :
    IsOmegaOneErdos lam = IsErdos lam (Cardinal.aleph 1) := rfl

@[simp, grind =]
theorem isOmegaOneErdos_iff {lam : Cardinal.{u}} :
    IsOmegaOneErdos lam ↔ IsErdos lam (Cardinal.aleph 1) := Iff.rfl

/-- Unfolding `Cardinal.IsOmegaOneErdos lam` to `Cardinal.IsErdos lam (Cardinal.aleph 1)`. -/
theorem IsOmegaOneErdos.isErdos {lam : Cardinal.{u}} (h : IsOmegaOneErdos lam) :
    IsErdos lam (Cardinal.aleph 1) := h

/-- Every $\omega_1$-Erdős cardinal satisfies $\aleph_1 \le \lambda$. -/
theorem IsOmegaOneErdos.aleph_one_le {lam : Cardinal.{u}} (h : IsOmegaOneErdos lam) :
    Cardinal.aleph 1 ≤ lam :=
  h.isErdos.le

/-- Every $\omega_1$-Erdős cardinal is uncountable ($\aleph_0 < \lambda$). -/
theorem IsOmegaOneErdos.aleph0_lt {lam : Cardinal.{u}} (h : IsOmegaOneErdos lam) :
    ℵ₀ < lam :=
  aleph0_lt_aleph_one.trans_le h.aleph_one_le

/-- Sharpness witness: $\aleph_0$ is not $\omega_1$-Erdős. -/
theorem not_isOmegaOneErdos_aleph0 : ¬ IsOmegaOneErdos (ℵ₀ : Cardinal.{u}) :=
  fun h ↦ h.aleph0_lt.false

/-- Whenever $\kappa \longrightarrow (\lambda)^{<\omega}_2$ holds for an uncountable cardinal
$\lambda$, the continuum satisfies $2^{\aleph_0} < \kappa$. -/
theorem IsErdos.two_power_aleph0_lt {κ lam : Cardinal.{u}} (hlam : ℵ₀ < lam) (hκ : IsErdos κ lam) :
    (2 : Cardinal.{u}) ^ ℵ₀ < κ := by
  by_contra! hle
  have hmk : #κ.ord.ToType ≤ #(ULift.{u} ℕ → Bool) := by
    have h1 : #(ULift.{u} ℕ → Bool) = (2 : Cardinal.{u}) ^ ℵ₀ := by
      rw [mk_arrow, mk_bool, mk_uLift, mk_nat, lift_aleph0]
      norm_num
    rwa [mk_ord_toType, h1]
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hmk
  classical
  have hex_diff : ∀ {x y : κ.ord.ToType}, x ≠ y → ∃ k : ℕ, e x ⟨k⟩ ≠ e y ⟨k⟩ := by
    intro x y hxy
    by_contra! hall
    exact hxy (e.injective (funext fun ⟨k⟩ ↦ hall k))
  let splitIdx (x y : κ.ord.ToType) : ℕ :=
    if h : x ≠ y then Nat.find (hex_diff h) else 0
  have hsplit_spec : ∀ {x y : κ.ord.ToType}, x ≠ y →
      e x ⟨splitIdx x y⟩ ≠ e y ⟨splitIdx x y⟩ ∧
      ∀ k < splitIdx x y, e x ⟨k⟩ = e y ⟨k⟩ := fun {x y} hxy ↦ by
    dsimp only [splitIdx]
    rw [dite_eq_left]
    · exact ⟨Nat.find_spec (hex_diff hxy), fun k hk ↦ not_not.mp (Nat.find_min (hex_diff hxy) hk)⟩
    · intro hnot
      exact absurd hnot hxy
  have hsplit_eq_gt : ∀ {x y z : κ.ord.ToType}, x ≠ y → y ≠ z → x ≠ z →
      splitIdx x y = splitIdx y z → splitIdx x y < splitIdx x z := by
    intro x y z hxy hyz hxz hEq
    obtain ⟨h1_ne, h1_eq⟩ := hsplit_spec hxy
    obtain ⟨h2_ne, h2_eq⟩ := hsplit_spec hyz
    obtain ⟨h3_ne, _⟩ := hsplit_spec hxz
    rw [hEq] at h1_ne
    have hagree : ∀ k ≤ splitIdx y z, e x ⟨k⟩ = e z ⟨k⟩ := by
      intro k hk
      rcases lt_or_eq_of_le hk with hlt | rfl
      · exact (h1_eq k (hEq ▸ hlt)).trans (h2_eq k hlt)
      · cases hx : e x ⟨splitIdx y z⟩ <;> cases hy : e y ⟨splitIdx y z⟩ <;>
          cases hz : e z ⟨splitIdx y z⟩ <;> simp_all
    by_contra! hle_xz
    exact h3_ne (hagree (splitIdx x z) (hEq ▸ hle_xz))
  let c : Finset κ.ord.ToType → Bool := fun s ↦
    if hs : 3 ≤ s.card then
      let x := finMin s (by omega)
      let y := finSecond s (by omega)
      let z := finThird s hs
      if splitIdx x y < splitIdx y z then
        if s.card = 3 then true else decide (s.card ≤ splitIdx x y)
      else false
    else false
  obtain ⟨U, hU_tp, hU_hom⟩ := hκ c
  have hω_lt : Ordinal.omega0 < Ordinal.type (α := U) LT.lt := by
    change Ordinal.omega0 < typeLT U
    rw [hU_tp, ← Cardinal.ord_aleph0, Cardinal.ord_lt_ord]
    exact hlam
  let uSub : ℕ → U := fun k ↦
    Ordinal.enum (α := U) LT.lt ⟨(k : Ordinal.{u}),
      Set.mem_Iio.mpr ((Ordinal.natCast_lt_omega0 k).trans hω_lt)⟩
  let u : ℕ → κ.ord.ToType := fun k ↦ (uSub k).1
  have hu_mem : ∀ k : ℕ, u k ∈ U := fun k ↦ (uSub k).2
  have hu_strict : StrictMono u := fun j k hjk ↦ by
    dsimp only [u, uSub]
    rw [Subtype.coe_lt_coe]
    exact (Ordinal.enum_lt_enum (r := (· < ·))).mpr
      (Subtype.mk_lt_mk.mpr (Nat.cast_lt.mpr hjk))
  have htriple_card : ∀ a b d : ℕ, a < b → b < d →
      ({u a, u b, u d} : Finset κ.ord.ToType).card = 3 := fun a b d hab hbd ↦ by
    rw [Finset.card_insert_of_notMem, Finset.card_pair (hu_strict hbd).ne]
    simp [(hu_strict hab).ne, (hu_strict (hab.trans hbd)).ne]
  have htriple_eq : ∀ a b d : ℕ, a < b → b < d →
      c {u a, u b, u d} = decide (splitIdx (u a) (u b) < splitIdx (u b) (u d)) := by
    intro a b d hab hbd
    have hcard := htriple_card a b d hab hbd
    have hx := finMin_triple_of_lt (hu_strict hab) (hu_strict hbd)
    have hy := finSecond_triple_of_lt (hu_strict hab) (hu_strict hbd)
    have hz := finThird_triple_of_lt (hu_strict hab) (hu_strict hbd)
    have h3 : 3 ≤ ({u a, u b, u d} : Finset κ.ord.ToType).card := by omega
    dsimp only [c]
    rw [dite_eq_left]
    · rw [hx, hy, hz, hcard]
      split_ifs <;> simp_all
    · exact h3
  have hsub_triple : ∀ a b d : ℕ,
      (({u a, u b, u d} : Finset κ.ord.ToType) : Set κ.ord.ToType) ⊆ U :=
    fun a b d x hx ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact hu_mem a
      · exact hu_mem b
      · exact hu_mem d
  obtain ⟨i₃, hi₃⟩ := hU_hom 3
  have hstep_inc : ∀ k : ℕ, splitIdx (u k) (u (k + 1)) < splitIdx (u (k + 1)) (u (k + 2)) := by
    cases i₃
    · have hle_step : ∀ k : ℕ,
          splitIdx (u (k + 1)) (u (k + 2)) ≤ splitIdx (u k) (u (k + 1)) := by
        intro k
        have hcol := hi₃ {u k, u (k + 1), u (k + 2)} (hsub_triple k (k + 1) (k + 2))
          (htriple_card k (k + 1) (k + 2) (by omega) (by omega))
        rw [htriple_eq k (k + 1) (k + 2) (by omega) (by omega), decide_eq_false_iff_not] at hcol
        exact not_lt.mp hcol
      exfalso
      have hex_triple_eq : ∀ (v a : ℕ), splitIdx (u a) (u (a + 1)) ≤ v →
          ∃ K : ℕ, splitIdx (u (K + 1)) (u (K + 2)) = splitIdx (u K) (u (K + 1)) ∧
            splitIdx (u (K + 2)) (u (K + 3)) = splitIdx (u (K + 1)) (u (K + 2)) := by
        intro v
        induction v with
        | zero =>
          intro a ha
          have h1 : splitIdx (u (a + 1)) (u (a + 2)) ≤ splitIdx (u a) (u (a + 1)) := hle_step a
          have h2 : splitIdx (u (a + 2)) (u (a + 3)) ≤ splitIdx (u (a + 1)) (u (a + 2)) := by
            simpa [Nat.add_assoc] using hle_step (a + 1)
          exact ⟨a, by omega, by omega⟩
        | succ v ih =>
          intro a ha
          by_cases h1 : splitIdx (u (a + 1)) (u (a + 2)) = splitIdx (u a) (u (a + 1))
          · by_cases h2 : splitIdx (u (a + 2)) (u (a + 3)) = splitIdx (u (a + 1)) (u (a + 2))
            · exact ⟨a, h1, h2⟩
            · have hstep2 : splitIdx (u (a + 2)) (u (a + 3)) ≤
                  splitIdx (u (a + 1)) (u (a + 2)) := by
                simpa [Nat.add_assoc] using hle_step (a + 1)
              have hlt2 : splitIdx (u (a + 2)) (u (a + 3)) ≤ v := by omega
              exact ih (a + 2) hlt2
          · have hstep1 : splitIdx (u (a + 1)) (u (a + 2)) ≤ splitIdx (u a) (u (a + 1)) :=
              hle_step a
            have hlt1 : splitIdx (u (a + 1)) (u (a + 2)) ≤ v := by omega
            exact ih (a + 1) hlt1
      obtain ⟨K, hK1, hK2⟩ := hex_triple_eq (splitIdx (u 0) (u 1)) 0 le_rfl
      have hK_gt : splitIdx (u (K + 1)) (u (K + 2)) < splitIdx (u (K + 1)) (u (K + 3)) :=
        hsplit_eq_gt (hu_strict (by omega : K + 1 < K + 2)).ne
          (hu_strict (by omega : K + 2 < K + 3)).ne
          (hu_strict (by omega : K + 1 < K + 3)).ne hK2.symm
      have hcol_jump := hi₃ {u K, u (K + 1), u (K + 3)} (hsub_triple K (K + 1) (K + 3))
        (htriple_card K (K + 1) (K + 3) (by omega) (by omega))
      rw [htriple_eq K (K + 1) (K + 3) (by omega) (by omega), decide_eq_false_iff_not] at hcol_jump
      exact hcol_jump (hK1 ▸ hK_gt)
    · intro k
      have hcol := hi₃ {u k, u (k + 1), u (k + 2)} (hsub_triple k (k + 1) (k + 2))
        (htriple_card k (k + 1) (k + 2) (by omega) (by omega))
      rw [htriple_eq k (k + 1) (k + 2) (by omega) (by omega), decide_eq_true_eq] at hcol
      exact hcol
  have hstep_strict : StrictMono (fun k ↦ splitIdx (u k) (u (k + 1))) :=
    strictMono_nat_of_lt_succ hstep_inc
  let N : ℕ := max 4 (splitIdx (u 0) (u 1) + 1)
  have hN4 : 4 ≤ N := le_max_left _ _
  obtain ⟨iN, hiN⟩ := hU_hom N
  let S₀ : Finset κ.ord.ToType := (Finset.range N).image u
  let uShift : ℕ → κ.ord.ToType := fun k ↦ u (N + k)
  have huShift_strict : StrictMono uShift := fun _ _ hjk ↦ hu_strict (by omega)
  let S₁ : Finset κ.ord.ToType := (Finset.range N).image uShift
  have hS₀_card : S₀.card = N := by
    rw [Finset.card_image_of_injective _ hu_strict.injective, Finset.card_range]
  have hS₁_card : S₁.card = N := by
    rw [Finset.card_image_of_injective _ huShift_strict.injective, Finset.card_range]
  have hS₀_sub : (S₀ : Set κ.ord.ToType) ⊆ U := by
    intro x hx; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx); exact hu_mem k
  have hS₁_sub : (S₁ : Set κ.ord.ToType) ⊆ U := by
    intro x hx; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx); exact hu_mem _
  have hc₀ : c S₀ = false := by
    have h3 : 3 ≤ S₀.card := by omega
    have hx := finMin_image_strictMono hu_strict (by omega : 1 ≤ N)
    have hy := finSecond_image_strictMono hu_strict (by omega : 2 ≤ N)
    have hz := finThird_image_strictMono hu_strict (by omega : 3 ≤ N)
    dsimp only [c]
    rw [dite_eq_left]
    · rw [hx, hy, hz, hS₀_card]
      split_ifs <;> simp_all <;> omega
    · exact h3
  have hc₁ : c S₁ = true := by
    have h3 : 3 ≤ S₁.card := by omega
    have hx : finMin S₁ (by omega) = u N := by
      simpa [uShift] using finMin_image_strictMono huShift_strict (by omega : 1 ≤ N)
    have hy : finSecond S₁ (by omega) = u (N + 1) := by
      simpa [uShift] using finSecond_image_strictMono huShift_strict (by omega : 2 ≤ N)
    have hz : finThird S₁ h3 = u (N + 2) := by
      simpa [uShift] using finThird_image_strictMono huShift_strict (by omega : 3 ≤ N)
    have hlt1 : splitIdx (u N) (u (N + 1)) < splitIdx (u (N + 1)) (u (N + 2)) := by
      simpa using hstep_inc N
    dsimp only [c]
    rw [dite_eq_left]
    · rw [hx, hy, hz, hS₁_card]
      split_ifs <;> simp_all only [decide_eq_true_eq, ge_iff_le]
      exact hstep_strict.id_le N
    · exact h3
  have h01 := (hiN S₀ hS₀_sub hS₀_card).trans (hiN S₁ hS₁_sub hS₁_card).symm
  rw [hc₀, hc₁] at h01
  exact Bool.false_ne_true h01

/-- Every $\omega_1$-Erdős cardinal $\lambda$ satisfies $2^{\aleph_0} < \lambda$. -/
theorem IsOmegaOneErdos.two_power_aleph0_lt {lam : Cardinal.{u}} (h : IsOmegaOneErdos lam) :
    (2 : Cardinal.{u}) ^ ℵ₀ < lam :=
  h.isErdos.two_power_aleph0_lt aleph0_lt_aleph_one

/-- Sharpness witness: $\aleph_1$ is not $\omega_1$-Erdős (by Cantor's inequality
$\aleph_1 \le 2^{\aleph_0}$ and `IsOmegaOneErdos.two_power_aleph0_lt`). -/
theorem not_isOmegaOneErdos_aleph_one : ¬ IsOmegaOneErdos (Cardinal.aleph.{u} 1) := by
  intro h
  have hle : Cardinal.aleph.{u} 1 ≤ (2 : Cardinal.{u}) ^ ℵ₀ := by
    rw [← succ_aleph0]
    exact Order.succ_le_of_lt (Cardinal.cantor ℵ₀)
  exact h.two_power_aleph0_lt.not_ge hle

end ErdosCardinals

/-! ### 2. Weakly Compact and Ineffable Cardinals -/

section WeaklyCompactAndIneffable

/-- A cardinal $\kappa$ is *weakly compact* if it is strongly inaccessible
(`Cardinal.IsInaccessible`) and satisfies the tree property: every $\kappa$-tree `T : Type u`
whose levels all have cardinality strictly less than $\kappa$ admits a $\kappa$-cofinal branch
(`Order.IsCofinalBranch`). -/
def IsWeaklyCompact (κ : Cardinal.{u}) : Prop :=
  κ.IsInaccessible ∧
  ∀ (T : Type u) [PartialOrder T] (h : Order.IsKappaTree κ T),
    (∀ α < κ.ord, #(Order.treeLevel h.isSetTheoreticTree α) < κ) →
    ∃ b : Set T, Order.IsCofinalBranch h.isSetTheoreticTree κ b

theorem isWeaklyCompact_def (κ : Cardinal.{u}) :
    IsWeaklyCompact κ =
      (κ.IsInaccessible ∧
        ∀ (T : Type u) [PartialOrder T] (h : Order.IsKappaTree κ T),
          (∀ α < κ.ord, #(Order.treeLevel h.isSetTheoreticTree α) < κ) →
          ∃ b : Set T, Order.IsCofinalBranch h.isSetTheoreticTree κ b) := rfl

@[simp, grind =]
theorem isWeaklyCompact_iff {κ : Cardinal.{u}} :
    IsWeaklyCompact κ ↔
      κ.IsInaccessible ∧
      ∀ (T : Type u) [PartialOrder T] (h : Order.IsKappaTree κ T),
        (∀ α < κ.ord, #(Order.treeLevel h.isSetTheoreticTree α) < κ) →
        ∃ b : Set T, Order.IsCofinalBranch h.isSetTheoreticTree κ b := Iff.rfl

/-- Every weakly compact cardinal is strongly inaccessible. -/
theorem IsWeaklyCompact.isInaccessible {κ : Cardinal.{u}} (h : IsWeaklyCompact κ) :
    κ.IsInaccessible := h.1

/-- Every weakly compact cardinal is weakly inaccessible. -/
theorem IsWeaklyCompact.isWeaklyInaccessible {κ : Cardinal.{u}} (h : IsWeaklyCompact κ) :
    κ.IsWeaklyInaccessible := h.1.isWeaklyInaccessible

/-- Every $\kappa$-tree over a weakly compact cardinal $\kappa$ whose levels all have cardinality
strictly less than $\kappa$ admits a $\kappa$-cofinal branch. -/
theorem IsWeaklyCompact.exists_isCofinalBranch {κ : Cardinal.{u}} (h : IsWeaklyCompact κ)
    {T : Type u} [PartialOrder T] (hT : Order.IsKappaTree κ T)
    (hlev : ∀ α < κ.ord, #(Order.treeLevel hT.isSetTheoreticTree α) < κ) :
    ∃ b : Set T, Order.IsCofinalBranch hT.isSetTheoreticTree κ b :=
  h.2 T hT hlev

/-- Sharpness witness: $\aleph_0$ is not weakly compact. -/
theorem not_isWeaklyCompact_aleph0 : ¬ IsWeaklyCompact (ℵ₀ : Cardinal.{u}) :=
  fun h ↦ not_isWeaklyInaccessible_aleph0 h.isWeaklyInaccessible

/-- Sharpness witness: $\aleph_1$ is not weakly compact. -/
theorem not_isWeaklyCompact_aleph_one : ¬ IsWeaklyCompact (Cardinal.aleph.{u} 1) :=
  fun h ↦ (not_isWeaklyInaccessible_succ ℵ₀) (succ_aleph0 ▸ h.isWeaklyInaccessible)

/-- A cardinal $\kappa$ is *ineffable* if $\kappa$ is regular and uncountable (`ℵ₀ < κ`,
`κ.IsRegular`) and every sequence `A : κ.ord.ToType → Set κ.ord.ToType` with `A α ⊆ Set.Iio α`
admits a stationary set `S : Set κ.ord.ToType` and a subset `B : Set κ.ord.ToType` such that
`B ∩ Set.Iio α = A α` for all `α ∈ S`. -/
def IsIneffable (κ : Cardinal.{u}) : Prop :=
  ℵ₀ < κ ∧ κ.IsRegular ∧
  ∀ A : κ.ord.ToType → Set κ.ord.ToType, (∀ α : κ.ord.ToType, A α ⊆ Set.Iio α) →
    ∃ (S B : Set κ.ord.ToType), IsStationary S ∧ ∀ α ∈ S, B ∩ Set.Iio α = A α

theorem isIneffable_def (κ : Cardinal.{u}) :
    IsIneffable κ =
      (ℵ₀ < κ ∧ κ.IsRegular ∧
        ∀ A : κ.ord.ToType → Set κ.ord.ToType, (∀ α : κ.ord.ToType, A α ⊆ Set.Iio α) →
          ∃ (S B : Set κ.ord.ToType), IsStationary S ∧ ∀ α ∈ S, B ∩ Set.Iio α = A α) := rfl

@[simp, grind =]
theorem isIneffable_iff {κ : Cardinal.{u}} :
    IsIneffable κ ↔
      ℵ₀ < κ ∧ κ.IsRegular ∧
      ∀ A : κ.ord.ToType → Set κ.ord.ToType, (∀ α : κ.ord.ToType, A α ⊆ Set.Iio α) →
        ∃ (S B : Set κ.ord.ToType), IsStationary S ∧ ∀ α ∈ S, B ∩ Set.Iio α = A α := Iff.rfl

/-- Every ineffable cardinal is regular. -/
theorem IsIneffable.isRegular {κ : Cardinal.{u}} (h : IsIneffable κ) : κ.IsRegular := h.2.1

/-- Sharpness witness: $\aleph_0$ is not ineffable. -/
theorem not_isIneffable_aleph0 : ¬ IsIneffable (ℵ₀ : Cardinal.{u}) :=
  fun h ↦ h.1.false

/-- Sharpness witness: $\aleph_1$ is not ineffable (diagonalizing against cofinal $\omega$-sequences
at limit ordinals). -/
theorem not_isIneffable_aleph_one : ¬ IsIneffable (Cardinal.aleph.{u} 1) := by
  intro h
  classical
  let Ω₁ := (Cardinal.aleph.{u} 1).ord.ToType
  have : IsRegularCardinalOrder Ω₁ :=
    ⟨by rw [Ordinal.type_toType, Ordinal.cof_toType, isRegular_aleph_one.cof_ord]⟩
  have hcof : ℵ₀ < Order.cof Ω₁ := by
    rw [Ordinal.cof_toType, isRegular_aleph_one.cof_ord]
    exact aleph0_lt_aleph_one
  have : Nonempty Ω₁ := Order.cof_ne_zero_iff.mp (aleph0_pos.trans hcof).ne'
  let := WellFoundedLT.toOrderBot Ω₁
  let := WellFoundedLT.conditionallyCompleteLinearOrderBot Ω₁
  have : NoMaxOrder Ω₁ :=
    (noTopOrder_iff_noMaxOrder Ω₁).mp (Order.one_lt_cof_iff.mp (one_lt_aleph0.trans hcof))
  have hlim_cof : ∀ α : Ω₁, Order.IsLimitElement α → α ∈ cofOmegaSet (Cardinal.aleph.{u} 1) := by
    intro α hlim
    obtain ⟨⟨x₀, hx₀⟩, hdens⟩ := Order.isLimitElement_iff.mp hlim
    let step : Set.Iio α → Set.Iio α := fun x ↦
      ⟨(hdens x.1 x.2).choose, (hdens x.1 x.2).choose_spec.2⟩
    have hstep_gt : ∀ x : Set.Iio α, x < step x := fun x ↦ (hdens x.1 x.2).choose_spec.1
    have hcnt : Countable (Set.Iio α) := by
      refine Cardinal.mk_le_aleph0_iff.mp ?_
      have hc : #(Set.Iio α) = (Ordinal.typein (α := Ω₁) LT.lt α).card :=
        (Ordinal.card_typein (r := LT.lt) α).symm
      rw [hc]
      exact Order.le_of_lt_succ <| by
        rw [Cardinal.succ_aleph0]
        exact Cardinal.lt_ord.mp (Ordinal.typein_lt_self α)
    obtain ⟨g, hg⟩ := exists_injective_nat (Set.Iio α)
    let invG : ℕ → Set.Iio α := fun n ↦
      if hn : ∃ x : Set.Iio α, g x = n then hn.choose else ⟨x₀, hx₀⟩
    let s : ℕ → Set.Iio α := fun n ↦
      Nat.rec ⟨x₀, hx₀⟩ (fun k prev ↦ step (max prev (invG k))) n
    have hs_strict : StrictMono s := strictMono_nat_of_lt_succ fun k ↦
      (le_max_left _ _).trans_lt (hstep_gt _)
    have hs_cof : ∀ x : Set.Iio α, ∃ k : ℕ, x ≤ s k := fun x ↦ by
      have hex : ∃ y : Set.Iio α, g y = g x := ⟨x, rfl⟩
      have hinv : invG (g x) = x := by
        simp only [invG, hex, ↓reduceDIte]
        exact hg hex.choose_spec
      refine ⟨g x + 1, ?_⟩
      change x ≤ step (max (s (g x)) (invG (g x)))
      rw [hinv]
      exact (le_max_right (s (g x)) x).trans (hstep_gt _).le
    refine mem_cofOmegaSet_iff.mpr ⟨fun n ↦ (s n).1, fun _ _ hij ↦ hs_strict hij,
      ⟨?_, fun b hb ↦ ?_⟩⟩
    · rintro _ ⟨n, rfl⟩; exact (s n).2.le
    · by_contra! hlt
      obtain ⟨k, hk⟩ := hs_cof ⟨b, hlt⟩
      have hlt_succ : b < (s (k + 1)).1 :=
        (Subtype.coe_le_coe.mpr hk).trans_lt (hs_strict (Nat.lt_succ_self k))
      exact hlt_succ.not_ge (hb ⟨k + 1, rfl⟩)
  choose f hf_strict hf_lub using fun (α : Ω₁) (hα : α ∈ cofOmegaSet (Cardinal.aleph.{u} 1)) ↦
    mem_cofOmegaSet_iff.mp hα
  let A : Ω₁ → Set Ω₁ := fun α ↦
    if hα : α ∈ cofOmegaSet (Cardinal.aleph.{u} 1) then Set.range (f α hα) else ∅
  obtain ⟨S, B, hS, hSB⟩ := h.2.2 A fun α ↦ by
    dsimp only [A]; split_ifs with hα
    · rintro _ ⟨n, rfl⟩
      exact (hf_strict α hα (Nat.lt_succ_self n)).trans_le ((hf_lub α hα).1 ⟨n + 1, rfl⟩)
    · exact Set.empty_subset _
  let C : Set Ω₁ := {α : Ω₁ | Order.IsLimitElement α}
  have hC_club : IsClub C := by
    refine ⟨?_, ?_⟩
    · rw [dirSupClosed_iff_of_linearOrder]
      intro D hDC hDne α hα
      obtain ⟨d₀, hd₀⟩ := hDne
      obtain ⟨⟨x₀, hx₀⟩, _⟩ := Order.isLimitElement_iff.mp (hDC hd₀)
      refine Order.isLimitElement_iff.mpr ⟨⟨x₀, hx₀.trans_le (hα.1 hd₀)⟩, fun y hyα ↦ ?_⟩
      by_cases hαD : α ∈ D
      · exact (Order.isLimitElement_iff.mp (hDC hαD)).2 y hyα
      · obtain ⟨d, hdD, hyd⟩ : ∃ d ∈ D, y < d := by
          by_contra! hall; exact hyα.not_ge (hα.2 hall)
        have hd_lt : d < α := lt_of_le_of_ne (hα.1 hdD) fun hEq ↦ hαD (hEq ▸ hdD)
        exact ⟨d, hyd, hd_lt⟩
    · intro w
      let seq : ℕ → Ω₁ := fun n ↦ Nat.rec w (fun _ y ↦ Order.succ y) n
      have hseq_strict : StrictMono seq := strictMono_nat_of_lt_succ fun n ↦ Order.lt_succ _
      have hnot_cof : ¬ IsCofinal (Set.range seq) := fun hcf ↦
        (Order.cof_le hcf).not_gt
          (hcof.trans_le' (by simpa using Cardinal.mk_range_le_lift (f := seq)))
      let α : Ω₁ := sSup (Set.range seq)
      have hlub : IsLUB (Set.range seq) α :=
        isLUB_csSup (Set.range_nonempty seq) (BddAbove.of_not_isCofinal hnot_cof)
      refine ⟨α, Order.isLimitElement_iff.mpr
        ⟨⟨seq 0, (hseq_strict zero_lt_one).trans_le (hlub.1 ⟨1, rfl⟩)⟩, fun y hyα ↦ ?_⟩,
        hlub.1 ⟨0, rfl⟩⟩
      obtain ⟨_, ⟨n, rfl⟩, hyn, _⟩ := hlub.exists_between hyα
      exact ⟨seq (n + 1), hyn.trans (hseq_strict (Nat.lt_succ_self n)),
        (hseq_strict (Nat.lt_succ_self (n + 1))).trans_le (hlub.1 ⟨n + 2, rfl⟩)⟩
  obtain ⟨α, hαS, hαC⟩ := hS hC_club
  obtain ⟨β, hβS, hαβ⟩ := hS ⟨DirSupClosed.Ioi α, IsCofinal.Ioi α⟩
  have hα_cof : α ∈ cofOmegaSet (Cardinal.aleph.{u} 1) := hlim_cof α hαC
  have hAα_inf : (A α).Infinite := by
    simp only [A, hα_cof, ↓reduceDIte]
    exact Set.infinite_range_of_injective (hf_strict α hα_cof).injective
  have hAα_eq : A α = A β ∩ Set.Iio α := by
    rw [← hSB α hαS, ← hSB β hβS]
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iio]
    exact ⟨fun ⟨hxB, hxα⟩ ↦ ⟨⟨hxB, hxα.trans hαβ⟩, hxα⟩, fun ⟨⟨hxB, _⟩, hxα⟩ ↦ ⟨hxB, hxα⟩⟩
  have hAα_fin : (A α).Finite := by
    rw [hAα_eq]
    dsimp only [A]
    split_ifs with hβ_cof
    · have hex_n : ∃ n : ℕ, α < f β hβ_cof n := by
        by_contra! hall
        have hub : α ∈ upperBounds (Set.range (f β hβ_cof)) := by
          rintro _ ⟨n, rfl⟩
          exact hall n
        exact hαβ.not_ge ((hf_lub β hβ_cof).2 hub)
      let N := Nat.find hex_n
      have hN : α < f β hβ_cof N := Nat.find_spec hex_n
      have hsub : Set.range (f β hβ_cof) ∩ Set.Iio α ⊆ (Finset.range N).image (f β hβ_cof) := by
        rintro _ ⟨⟨n, rfl⟩, hnα⟩
        simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
        refine ⟨n, ?_, rfl⟩
        by_contra! hge
        exact hnα.not_ge (hN.le.trans ((hf_strict β hβ_cof).monotone hge))
      exact (Finset.finite_toSet _).subset hsub
    · simp
  exact hAα_inf hAα_fin

end WeaklyCompactAndIneffable

end Cardinal
