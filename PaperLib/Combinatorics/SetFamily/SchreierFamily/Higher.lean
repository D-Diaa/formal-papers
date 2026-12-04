module

public import PaperLib.Combinatorics.SetFamily.SchreierFamily.Basic
import Mathlib.Data.Finset.Sort

/-!
# Higher Schreier Families of Finite Order

This module develops the finite-order Alspach--Argyros hierarchy of higher Schreier families
$\mathcal{S}_n$ ($n \in \mathbb{N}$) of finite subsets of positive integers:

1. **Recursive definition** (`PaperLib.Finset.IsSchreierOrder`):
   $\mathcal{S}_0 = \{\{i\} : 1 \le i\}$, and $F \in \mathcal{S}_{n+1}$ if and only if $F$ is a
   non-empty successive union $\bigcup_{j < d} B_j$ ($d \ge 1$) of sets $B_j \in \mathcal{S}_n$
   satisfying $d \le \min B_0$.
2. **Low-order characterizations**:
   $\mathcal{S}_1$ coincides with the classical Schreier family `PaperLib.Finset.IsSchreier`, and
   $\mathcal{S}_2$ coincides with the second Schreier family `PaperLib.Finset.IsSchreierConv`
   (proved by re-slicing sorted unions of minimum-ordered disjoint Schreier blocks into
   successive blocks).
3. **Basic and regularity properties**:
   non-emptiness, automatic positivity $1 \le x$, upward monotonicity $\mathcal{S}_m \subseteq
   \mathcal{S}_n$ ($m \le n$), hereditary closure under non-empty subsets, spreading closure under
   upward-shifting injections (proved by order-isomorphic re-indexing and pigeonhole), and
   separation witnesses such as $\{2, 3, 4\} \in \mathcal{S}_2 \setminus \mathcal{S}_1$ and
   $\{1, 2, 3\} \notin \mathcal{S}_n$.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

All public declarations live in `namespace PaperLib.Finset`.

## Main definitions

- `PaperLib.Finset.IsSchreierOrder`: recursive definition of the higher Schreier family
  $\mathcal{S}_n$ of order $n \in \mathbb{N}$.

## Main results

- `PaperLib.Finset.isSchreierOrder_zero_iff`, `PaperLib.Finset.isSchreierOrder_succ_iff`,
  `PaperLib.Finset.isSchreierOrder_succ_of_isSuccessiveFamily`: characterizations and constructor
  for higher Schreier families $\mathcal{S}_n$.
- `PaperLib.Finset.isSchreierOrder_one_iff`,
  `PaperLib.Finset.isSchreierOrder_two_iff_isSchreierConv`: identifications
  $\mathcal{S}_1 = \mathcal{S}$ and $\mathcal{S}_2 = \mathcal{S}_{\mathrm{conv}}$.
- `PaperLib.Finset.IsSchreierOrder.nonempty`, `PaperLib.Finset.IsSchreierOrder.one_le_of_mem`,
  `PaperLib.Finset.IsSchreierOrder.pos_of_mem`, `PaperLib.Finset.IsSchreierOrder.zero_notMem`,
  `PaperLib.Finset.not_isSchreierOrder_empty`, `PaperLib.Finset.isSchreierOrder_singleton_iff`,
  `PaperLib.Finset.IsSchreierOrder.succ`, `PaperLib.Finset.IsSchreierOrder.mono`: structural
  invariants, singletons, and order monotonicity.
- `PaperLib.Finset.IsSchreierOrder.subset`,
  `PaperLib.Finset.IsSchreierOrder.image_of_injOn_of_le`,
  `PaperLib.Finset.IsSchreierOrder.eq_singleton_one_of_one_mem`: hereditary and spreading
  regularity and rigidity at $1$.
- `PaperLib.Finset.isSchreierOrder_one_singleton_one`,
  `PaperLib.Finset.isSchreierOrder_two_three_four`,
  `PaperLib.Finset.not_isSchreierOrder_one_two_three_four`,
  `PaperLib.Finset.not_isSchreierOrder_one_two_three`: canonical membership and separation
  witnesses.

## References

- S. A. Argyros, S. Mercourakis, and A. Tsarpalias (1998), *Convex unconditionality and
  summability of weakly null sequences*, Israel Journal of Mathematics **107**, 157–193,
  `doi:10.1007/bf02764008`.
- S. A. Argyros and A. Tolias (2004), *Methods in the theory of hereditarily indecomposable
  Banach spaces*, Memoirs of the American Mathematical Society **170** (806),
  `doi:10.1090/memo/0806`.
- S. A. Argyros and S. Todorcevic (2005), *Ramsey Methods in Analysis*, Birkhäuser,
  `doi:10.1007/3-7643-7360-1`.
- V. Farmaki and S. Negrepontis (2007), *Schreier sets in Ramsey theory*, Transactions of the
  American Mathematical Society, `doi:10.1090/s0002-9947-07-04323-1`.
- S. Jukna (2011), *Extremal Combinatorics*, Springer, `doi:10.1007/978-3-642-17364-6`.

## Tags

combinatorics, set families, Schreier family, higher Schreier families
-/

public section

open _root_.Finset
open scoped Function

namespace PaperLib.Finset

/-! ### 1. Recursive definition and structural invariants -/

section DefinitionAndBasics

/-- A finite subset `F : Finset ℕ` belongs to the higher Schreier family `𝒮_n` of order `n`
(`IsSchreierOrder n F`), defined recursively by `𝒮_0 = {{i} : 1 ≤ i}` and `F ∈ 𝒮_{n+1}` iff
`F` is a successive union `⋃ j : Fin d, B j` (`1 ≤ d`) of sets `B j ∈ 𝒮_n` with
`d ≤ min (B 0)`. -/
def IsSchreierOrder : ℕ → Finset ℕ → Prop
  | 0, F => ∃ i : ℕ, 1 ≤ i ∧ F = {i}
  | n + 1, F =>
    ∃ (d : ℕ) (B : Fin d → Finset ℕ) (hd : 1 ≤ d),
      IsSuccessiveFamily d B ∧
      (∀ j, IsSchreierOrder n (B j)) ∧
      (∃ h0 : (B ⟨0, hd⟩).Nonempty, d ≤ (B ⟨0, hd⟩).min' h0) ∧
      Finset.univ.biUnion B = F

/-- Characterization of order-`0` Schreier sets: singletons `{i}` with `1 ≤ i`. -/
@[grind =]
theorem isSchreierOrder_zero_iff {F : Finset ℕ} :
    IsSchreierOrder 0 F ↔ ∃ i : ℕ, 1 ≤ i ∧ F = {i} := Iff.rfl

/-- Characterization of order-`(n + 1)` Schreier sets as admissible successive unions of
order-`n` Schreier sets. -/
theorem isSchreierOrder_succ_iff {n : ℕ} {F : Finset ℕ} :
    IsSchreierOrder (n + 1) F ↔
      ∃ (d : ℕ) (B : Fin d → Finset ℕ) (hd : 1 ≤ d),
        IsSuccessiveFamily d B ∧
        (∀ j, IsSchreierOrder n (B j)) ∧
        (∃ h0 : (B ⟨0, hd⟩).Nonempty, d ≤ (B ⟨0, hd⟩).min' h0) ∧
        Finset.univ.biUnion B = F := Iff.rfl

/-- Every higher Schreier set of any order `n` is non-empty. -/
theorem IsSchreierOrder.nonempty {n : ℕ} {F : Finset ℕ} (hF : IsSchreierOrder n F) :
    F.Nonempty := by
  cases n with
  | zero =>
    obtain ⟨i, _, rfl⟩ := isSchreierOrder_zero_iff.mp hF
    exact singleton_nonempty i
  | succ n =>
    obtain ⟨d, B, hd, _, _, ⟨h0, _⟩, rfl⟩ := isSchreierOrder_succ_iff.mp hF
    obtain ⟨x, hx⟩ := h0
    exact ⟨x, mem_biUnion.mpr ⟨⟨0, hd⟩, mem_univ _, hx⟩⟩

/-- Every element of a higher Schreier set is at least `1`. -/
theorem IsSchreierOrder.one_le_of_mem {n : ℕ} {F : Finset ℕ} (hF : IsSchreierOrder n F)
    {x : ℕ} (hx : x ∈ F) : 1 ≤ x := by
  induction n generalizing F with
  | zero =>
    obtain ⟨i, hi, rfl⟩ := isSchreierOrder_zero_iff.mp hF
    exact (mem_singleton.mp hx) ▸ hi
  | succ n ih =>
    obtain ⟨d, B, _, _, hB, _, rfl⟩ := isSchreierOrder_succ_iff.mp hF
    obtain ⟨j, _, hxj⟩ := mem_biUnion.mp hx
    exact ih (hB j) hxj

/-- Every element of a higher Schreier set is strictly positive. -/
theorem IsSchreierOrder.pos_of_mem {n : ℕ} {F : Finset ℕ} (hF : IsSchreierOrder n F)
    {x : ℕ} (hx : x ∈ F) : 0 < x :=
  hF.one_le_of_mem hx

/-- Zero never belongs to a higher Schreier set. -/
theorem IsSchreierOrder.zero_notMem {n : ℕ} {F : Finset ℕ} (hF : IsSchreierOrder n F) :
    0 ∉ F :=
  fun h0 ↦ Nat.not_lt_zero 0 (hF.pos_of_mem h0)

/-- The empty finset does not belong to `𝒮_n` for any `n : ℕ`. -/
@[simp]
theorem not_isSchreierOrder_empty (n : ℕ) : ¬ IsSchreierOrder n ∅ :=
  fun h ↦ not_nonempty_empty h.nonempty

/-- Constructor for `IsSchreierOrder (n + 1)` from a successive family `B : Fin d → Finset ℕ` of
order-`n` Schreier sets satisfying `1 ≤ d` and `d ≤ (B ⟨0, hd⟩).min'`. -/
theorem isSchreierOrder_succ_of_isSuccessiveFamily {n d : ℕ} {B : Fin d → Finset ℕ}
    (hd : 1 ≤ d) (hsucc : IsSuccessiveFamily d B) (hB : ∀ j, IsSchreierOrder n (B j))
    (hmin : d ≤ (B ⟨0, hd⟩).min' (hB ⟨0, hd⟩).nonempty) :
    IsSchreierOrder (n + 1) (Finset.univ.biUnion B) :=
  ⟨d, B, hd, hsucc, hB, ⟨(hB ⟨0, hd⟩).nonempty, hmin⟩, rfl⟩

/-- Order-step inclusion `𝒮_n ⊆ 𝒮_{n+1}`: every order-`n` Schreier set is an order-`(n + 1)`
Schreier set. -/
theorem IsSchreierOrder.succ {n : ℕ} {F : Finset ℕ} (hF : IsSchreierOrder n F) :
    IsSchreierOrder (n + 1) F := by
  have h1 : 1 ≤ (1 : ℕ) := le_rfl
  have hsucc : IsSuccessiveFamily 1 (fun _ ↦ F) :=
    isSuccessiveFamily_iff.mpr fun i j hij ↦ absurd (Subsingleton.elim i j) hij.ne
  have hmin : 1 ≤ F.min' hF.nonempty := hF.one_le_of_mem (min'_mem F hF.nonempty)
  have hU : (univ.biUnion fun _ : Fin 1 ↦ F) = F := by ext; simp
  exact hU ▸ isSchreierOrder_succ_of_isSuccessiveFamily h1 hsucc (fun _ ↦ hF) hmin

/-- Upward monotonicity of higher Schreier families: if `m ≤ n`, then `𝒮_m ⊆ 𝒮_n`. -/
theorem IsSchreierOrder.mono {m n : ℕ} {F : Finset ℕ} (hmn : m ≤ n)
    (hF : IsSchreierOrder m F) : IsSchreierOrder n F := by
  induction hmn with
  | refl => exact hF
  | step _ ih => exact ih.succ

/-- A singleton `{k}` belongs to `𝒮_n` if and only if `1 ≤ k`. -/
@[simp, grind =]
theorem isSchreierOrder_singleton_iff {n k : ℕ} : IsSchreierOrder n {k} ↔ 1 ≤ k := by
  refine ⟨fun h ↦ h.one_le_of_mem (mem_singleton_self k), fun hk ↦ ?_⟩
  induction n with
  | zero => exact ⟨k, hk, rfl⟩
  | succ _ ih => exact ih.succ

end DefinitionAndBasics

/-! ### 2. Identifications with `IsSchreier` and `IsSchreierConv` -/

section LowOrderEquivalences

/-- Order-`1` Schreier sets coincide with classical Schreier sets:
`IsSchreierOrder 1 F ↔ IsSchreier F`. -/
theorem isSchreierOrder_one_iff {F : Finset ℕ} : IsSchreierOrder 1 F ↔ IsSchreier F := by
  constructor
  · rintro ⟨d, B, hd, hsucc, hB0, ⟨h0, hle⟩, rfl⟩
    have hcard_each : ∀ j : Fin d, (B j).card = 1 := fun j ↦ by
      obtain ⟨i, _, hi⟩ := isSchreierOrder_zero_iff.mp (hB0 j)
      rw [hi, card_singleton]
    have hcard : (univ.biUnion B).card = d := by
      rw [card_biUnion_of_isSuccessiveFamily hsucc univ]
      simp [hcard_each]
    refine isSchreier_iff_forall.mpr ⟨⟨(B ⟨0, hd⟩).min' h0,
      mem_biUnion.mpr ⟨⟨0, hd⟩, mem_univ _, min'_mem _ h0⟩⟩, fun x hx ↦ ?_⟩
    rw [hcard]
    obtain ⟨j, _, hxj⟩ := mem_biUnion.mp hx
    refine hle.trans ?_
    by_cases hj : (j : ℕ) = 0
    · have hj_eq : j = ⟨0, hd⟩ := Fin.ext hj
      exact min'_le (B ⟨0, hd⟩) x (hj_eq ▸ hxj)
    · have hlt : (⟨0, hd⟩ : Fin d) < j := Fin.lt_def.mpr (by dsimp; omega)
      exact (hsucc hlt _ (min'_mem _ h0) x hxj).le
  · intro hF
    let d := F.card
    have hd : 1 ≤ d := hF.nonempty.card_pos
    let e := F.orderEmbOfFin (rfl : F.card = d)
    let B : Fin d → Finset ℕ := fun j ↦ {e j}
    have hsucc : IsSuccessiveFamily d B :=
      isSuccessiveFamily_iff.mpr fun i j hij ↦
        isSuccessivePair_singleton_left.mpr fun y hy ↦ (mem_singleton.mp hy) ▸ e.strictMono hij
    have hB0 : ∀ j, IsSchreierOrder 0 (B j) := fun j ↦
      ⟨e j, hF.one_le_of_mem (orderEmbOfFin_mem F rfl j), rfl⟩
    have hmin : d ≤ (B ⟨0, hd⟩).min' (hB0 ⟨0, hd⟩).nonempty :=
      le_min' _ _ _ fun y hy ↦ by
        rw [show B ⟨0, hd⟩ = {e ⟨0, hd⟩} from rfl, mem_singleton] at hy
        rw [hy, orderEmbOfFin_zero (rfl : F.card = d) hd]
        exact hF.card_le_min'
    have hU : univ.biUnion B = F := by
      ext x
      simp only [mem_biUnion, mem_univ, true_and, B, mem_singleton]
      refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ orderEmbOfFin_mem F rfl j, fun hx ↦ ?_⟩
      have hx' : x ∈ univ.image e := by rw [image_orderEmbOfFin_univ]; exact hx
      obtain ⟨j, _, hj⟩ := mem_image.mp hx'
      exact ⟨j, hj.symm⟩
    exact hU ▸ isSchreierOrder_succ_of_isSuccessiveFamily hd hsucc hB0 hmin

/-- Order-`2` Schreier sets coincide with the second Schreier family
`PaperLib.Finset.IsSchreierConv`. -/
theorem isSchreierOrder_two_iff_isSchreierConv {F : Finset ℕ} :
    IsSchreierOrder 2 F ↔ IsSchreierConv F := by
  constructor
  · rintro ⟨d, B, hd, hsucc, hB1, ⟨h0, hle⟩, rfl⟩
    have hS : ∀ j, IsSchreier (B j) := fun j ↦ isSchreierOrder_one_iff.mp (hB1 j)
    let m : Fin d → ℕ := fun j ↦ (B j).min' (hS j).nonempty
    have hm_mono : StrictMono m := fun i j hij ↦
      hsucc hij (m i) (min'_mem _ (hS i).nonempty) (m j) (min'_mem _ (hS j).nonempty)
    have hM_card : (univ.image m).card = d := by
      rw [card_image_of_injective _ hm_mono.injective, card_fin]
    have hM_S : IsSchreier (univ.image m) := by
      refine isSchreier_iff_forall.mpr ⟨⟨m ⟨0, hd⟩, mem_image_of_mem m (mem_univ _)⟩,
        fun y hy ↦ ?_⟩
      obtain ⟨j, _, rfl⟩ := mem_image.mp hy
      rw [hM_card]
      exact hle.trans (hm_mono.monotone (Fin.le_def.mpr (Nat.zero_le (j : ℕ))))
    exact isSchreierConv_def.mpr ⟨d, B, hS, hsucc.pairwise_disjoint, rfl, hM_S⟩
  · intro hF
    obtain ⟨l, E, hS, hdisj, hU, hM⟩ := isSchreierConv_def.mp hF
    let m : Fin l → ℕ := fun i ↦ (E i).min' (hS i).nonempty
    have hm_inj : Function.Injective m := fun i j hij ↦ by
      by_contra hne
      have hmem : m i ∈ E j := by rw [hij]; exact min'_mem _ (hS j).nonempty
      exact disjoint_left.mp (hdisj hne) (min'_mem _ (hS i).nonempty) hmem
    let M : Finset ℕ := univ.image m
    have hM_card : M.card = l := by
      rw [card_image_of_injective _ hm_inj, card_fin]
    have hl : 1 ≤ l := hM_card ▸ hM.nonempty.card_pos
    let g : Fin l → M := fun i ↦ ⟨m i, mem_image_of_mem m (mem_univ i)⟩
    have hg_bij : Function.Bijective g :=
      ⟨fun i j h ↦ hm_inj (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        obtain ⟨i, _, hi⟩ := mem_image.mp hy
        exact ⟨i, Subtype.ext hi⟩⟩
    let π : Fin l ≃ Fin l :=
      (M.orderIsoOfFin hM_card).toEquiv.trans (Equiv.ofBijective g hg_bij).symm
    let E' : Fin l → Finset ℕ := fun k ↦ E (π k)
    have hS' : ∀ k, IsSchreier (E' k) := fun k ↦ hS (π k)
    have hm' : ∀ k, (E' k).min' (hS' k).nonempty = M.orderEmbOfFin hM_card k := fun k ↦ by
      have happly := (Equiv.ofBijective g hg_bij).apply_symm_apply (M.orderIsoOfFin hM_card k)
      exact (congrArg Subtype.val happly : _)
    have hm'_mono : StrictMono fun k ↦ (E' k).min' (hS' k).nonempty := fun i j hij ↦ by
      dsimp only
      rw [hm' i, hm' j]
      exact (M.orderEmbOfFin hM_card).strictMono hij
    have hdisj' : Pairwise (Disjoint on E') := fun i j hij ↦ hdisj (π.injective.ne hij)
    have hU' : univ.biUnion E' = F := by
      rw [← hU]
      ext x
      simp only [mem_biUnion, mem_univ, true_and, E']
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨π k, hk⟩, fun ⟨i, hi⟩ ↦ ⟨π.symm i, by simpa using hi⟩⟩
    have hl_min : l ≤ (E' ⟨0, hl⟩).min' (hS' ⟨0, hl⟩).nonempty := by
      have h0_eq : M.orderEmbOfFin hM_card ⟨0, hl⟩ = M.min' (by
          rw [← card_pos, hM_card]; exact hl) := orderEmbOfFin_zero hM_card hl
      rw [hm', h0_eq]
      exact (le_of_eq hM_card.symm).trans hM.card_le_min'
    let N : ℕ := ∑ i : Fin l, (E' i).card
    have hF_card : F.card = N := by
      rw [← hU', card_biUnion (hdisj'.set_pairwise _)]
    let eF : Fin N ↪o ℕ := F.orderEmbOfFin hF_card
    let p : Fin l → ℕ := fun j ↦ ∑ i ∈ univ.filter (· < j), (E' i).card
    have hp_add : ∀ j : Fin l, p j + (E' j).card = ∑ i ∈ univ.filter (· ≤ j), (E' i).card := by
      intro j
      have hfil : univ.filter (· ≤ j) = insert j (univ.filter (· < j)) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_insert]
        exact ⟨fun h ↦ (lt_or_eq_of_le h).elim Or.inr fun eq ↦ Or.inl eq,
          fun h ↦ h.elim (fun eq ↦ eq ▸ le_rfl) le_of_lt⟩
      rw [hfil, sum_insert (by simp), add_comm]
    have hp_add_le : ∀ j : Fin l, p j + (E' j).card ≤ N := fun j ↦ by
      rw [hp_add j]
      dsimp [N]
      have hsub : univ.filter (· ≤ j) ⊆ univ := subset_univ _
      rw [← Finset.sum_sdiff hsub]
      exact Nat.le_add_left _ _
    have hp_step : ∀ {j₁ j₂ : Fin l}, j₁ < j₂ → p j₁ + (E' j₁).card ≤ p j₂ := fun {j₁ j₂} hij ↦ by
      rw [hp_add j₁]
      dsimp [p]
      have hsub : univ.filter (· ≤ j₁) ⊆ univ.filter (· < j₂) := fun i hi ↦ mem_filter.mpr
        ⟨mem_univ i, lt_of_le_of_lt (mem_filter.mp hi).2 hij⟩
      rw [← Finset.sum_sdiff hsub]
      exact Nat.le_add_left _ _
    let J : Fin l → Finset (Fin N) :=
      fun j ↦ univ.filter fun k ↦ p j ≤ (k : ℕ) ∧ (k : ℕ) < p j + (E' j).card
    let B : Fin l → Finset ℕ := fun j ↦ (J j).image eF
    have hJ_card : ∀ j : Fin l, (J j).card = (E' j).card := fun j ↦ by
      let φ : Fin (E' j).card → Fin N := fun r ↦
        ⟨p j + (r : ℕ), by have := hp_add_le j; have := r.isLt; omega⟩
      have hφ_inj : Function.Injective φ := fun a b hab ↦
        Fin.ext (by have := congrArg Fin.val hab; dsimp [φ] at this; omega)
      have hJ_eq : J j = univ.image φ := by
        ext k
        simp only [J, mem_filter, mem_univ, true_and, mem_image]
        refine ⟨fun ⟨hlo, hhi⟩ ↦ ⟨⟨(k : ℕ) - p j, by omega⟩, Fin.ext (by dsimp [φ]; omega)⟩,
          fun ⟨r, hr⟩ ↦ ?_⟩
        rw [← hr]
        have := r.isLt
        dsimp [φ]
        omega
      rw [hJ_eq, card_image_of_injective _ hφ_inj, card_fin]
    have hB_card : ∀ j : Fin l, (B j).card = (E' j).card := fun j ↦ by
      rw [card_image_of_injective _ eF.injective, hJ_card]
    have hB_ne : ∀ j : Fin l, (B j).Nonempty := fun j ↦
      card_pos.mp ((hB_card j).symm ▸ (hS' j).nonempty.card_pos)
    have hJ_biUnion : univ.biUnion J = univ := by
      ext k
      simp only [mem_biUnion, mem_univ, true_and, iff_true]
      let A : Finset (Fin l) := univ.filter fun j ↦ (k : ℕ) < p j + (E' j).card
      have hA_ne : A.Nonempty := by
        let last : Fin l := ⟨l - 1, by omega⟩
        refine ⟨last, mem_filter.mpr ⟨mem_univ last, ?_⟩⟩
        have hlast_eq : univ.filter (· ≤ last) = univ := by
          ext i
          simp only [mem_filter, mem_univ, true_and, iff_true, Fin.le_def, last]
          have := i.isLt
          omega
        have hN_eq : p last + (E' last).card = N := by rw [hp_add, hlast_eq]
        rw [hN_eq]
        exact k.isLt
      let j₀ := A.min' hA_ne
      refine ⟨j₀, mem_filter.mpr ⟨mem_univ k, ?_, (mem_filter.mp (A.min'_mem hA_ne)).2⟩⟩
      by_cases hj0 : (j₀ : ℕ) = 0
      · have hemp : univ.filter (· < j₀) = ∅ := by
          ext i
          simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, Fin.lt_def]
          omega
        simp [p, hemp]
      · let jp : Fin l := ⟨(j₀ : ℕ) - 1, by omega⟩
        have hjp_lt : jp < j₀ := Fin.lt_def.mpr (by dsimp [jp]; omega)
        have hjp_notMem : jp ∉ A := fun h ↦ lt_irrefl jp (lt_of_lt_of_le hjp_lt (A.min'_le jp h))
        have hle_k : p jp + (E' jp).card ≤ (k : ℕ) := by
          simp only [A, mem_filter, mem_univ, true_and, not_lt] at hjp_notMem
          exact hjp_notMem
        have hfil_eq : univ.filter (· < j₀) = univ.filter (· ≤ jp) := by
          ext i
          simp only [mem_filter, mem_univ, true_and, Fin.lt_def, Fin.le_def, jp]
          omega
        simpa only [p, hfil_eq, ← hp_add jp] using hle_k
    have hB_biUnion : univ.biUnion B = F := by
      have h1 : univ.biUnion B = (univ.biUnion J).image eF := by
        ext y; simp only [B, mem_biUnion, mem_univ, true_and, mem_image]; tauto
      rw [h1, hJ_biUnion, image_orderEmbOfFin_univ]
    have hB_succ : IsSuccessiveFamily l B := isSuccessiveFamily_iff.mpr fun j₁ j₂ hij x hx y hy ↦ by
      obtain ⟨k₁, hk₁, rfl⟩ := mem_image.mp hx
      obtain ⟨k₂, hk₂, rfl⟩ := mem_image.mp hy
      have h1 := (mem_filter.mp hk₁).2.2
      have h2 := (mem_filter.mp hk₂).2.1
      have hstep := hp_step hij
      exact eF.strictMono (Fin.lt_def.mpr (by omega))
    have hB_min0 : l ≤ (B ⟨0, hl⟩).min' (hB_ne ⟨0, hl⟩) := by
      refine le_min' _ _ _ fun y hy ↦ ?_
      have hyF : y ∈ F := by
        rw [← hB_biUnion]
        exact mem_biUnion.mpr ⟨⟨0, hl⟩, mem_univ _, hy⟩
      rw [← hU'] at hyF
      obtain ⟨i, _, hyi⟩ := mem_biUnion.mp hyF
      have hle_i : (⟨0, hl⟩ : Fin l) ≤ i := Fin.le_def.mpr (Nat.zero_le (i : ℕ))
      exact hl_min.trans ((hm'_mono.monotone hle_i).trans (min'_le _ y hyi))
    have hB_S : ∀ j : Fin l, IsSchreier (B j) := fun j ↦ by
      refine ⟨hB_ne j, ?_⟩
      rw [hB_card j]
      refine (hS' j).card_le_min'.trans ?_
      let m_j := (E' j).min' (hS' j).nonempty
      let k₀ : Fin N := ⟨p j, by have := hp_add_le j; have := (hS' j).nonempty.card_pos; omega⟩
      have hk₀_J : k₀ ∈ J j := mem_filter.mpr ⟨mem_univ k₀, by
        have := (hS' j).nonempty.card_pos
        dsimp [k₀]; omega⟩
      have hm_le_k₀ : m_j ≤ eF k₀ := by
        by_contra hlt
        rw [not_le] at hlt
        let S₁ : Finset (Fin N) := univ.filter fun k ↦ (k : ℕ) ≤ p j
        have hS₁_card : S₁.card = p j + 1 := by
          let ψ : Fin (p j + 1) → Fin N := fun r ↦
            ⟨(r : ℕ), by have := hp_add_le j; have := (hS' j).nonempty.card_pos; omega⟩
          have hψ_inj : Function.Injective ψ := fun a b hab ↦
            Fin.ext (by have := congrArg Fin.val hab; exact this)
          have hS₁_eq : S₁ = univ.image ψ := by
            ext k
            simp only [S₁, mem_filter, mem_univ, true_and, mem_image]
            refine ⟨fun hk ↦ ⟨⟨(k : ℕ), by omega⟩, Fin.ext rfl⟩, fun ⟨r, hr⟩ ↦ ?_⟩
            rw [← hr]
            have := r.isLt
            dsimp [ψ]
            omega
          rw [hS₁_eq, card_image_of_injective _ hψ_inj, card_fin]
        have hsub : S₁.image eF ⊆ (univ.filter (· < j)).biUnion E' := by
          intro x hx
          obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
          have hkx : eF k ≤ eF k₀ := eF.monotone (Fin.le_def.mpr (mem_filter.mp hk).2)
          have hxF : eF k ∈ F := orderEmbOfFin_mem F hF_card k
          rw [← hU'] at hxF
          obtain ⟨i, _, hxi⟩ := mem_biUnion.mp hxF
          refine mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, ?_⟩, hxi⟩
          by_contra hnot
          rw [not_lt] at hnot
          have hle_x : m_j ≤ eF k := (hm'_mono.monotone hnot).trans (min'_le _ _ hxi)
          exact (lt_of_le_of_lt hle_x (hkx.trans_lt hlt)).false
        have hcard_le : (S₁.image eF).card ≤ p j :=
          (card_le_card hsub).trans card_biUnion_le
        rw [card_image_of_injective _ eF.injective, hS₁_card] at hcard_le
        omega
      refine hm_le_k₀.trans (le_min' _ _ _ fun y hy ↦ ?_)
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
      exact eF.monotone (Fin.le_def.mpr (mem_filter.mp hk).2.1)
    exact hB_biUnion ▸ isSchreierOrder_succ_of_isSuccessiveFamily hl hB_succ
      (fun j ↦ isSchreierOrder_one_iff.mpr (hB_S j)) hB_min0

end LowOrderEquivalences

/-! ### 3. Hereditary, spreading, and rigidity properties -/

section RegularityAndWitnesses

/-- Hereditary property of higher Schreier families: every non-empty subset of an order-`n`
Schreier set is an order-`n` Schreier set. -/
theorem IsSchreierOrder.subset {n : ℕ} {G F : Finset ℕ} (hF : IsSchreierOrder n F)
    (hGF : G ⊆ F) (hG : G.Nonempty) : IsSchreierOrder n G := by
  induction n generalizing F G with
  | zero =>
    obtain ⟨i, hi, rfl⟩ := isSchreierOrder_zero_iff.mp hF
    obtain ⟨x, hx⟩ := hG
    have hxi : x = i := mem_singleton.mp (hGF hx)
    have hG_eq : G = {i} := eq_singleton_iff_unique_mem.mpr
      ⟨hxi ▸ hx, fun y hy ↦ mem_singleton.mp (hGF hy)⟩
    exact hG_eq ▸ ⟨i, hi, rfl⟩
  | succ n ih =>
    obtain ⟨d, B, hd, hsucc, hB, ⟨h0, hmin⟩, rfl⟩ := isSchreierOrder_succ_iff.mp hF
    let I : Finset (Fin d) := univ.filter fun j ↦ (G ∩ B j).Nonempty
    have hI_ne : I.Nonempty := by
      obtain ⟨x, hx⟩ := hG
      obtain ⟨j, _, hxj⟩ := mem_biUnion.mp (hGF hx)
      exact ⟨j, mem_filter.mpr ⟨mem_univ j, ⟨x, mem_inter.mpr ⟨hx, hxj⟩⟩⟩⟩
    let d' := I.card
    have hd' : 1 ≤ d' := hI_ne.card_pos
    have hd'_le : d' ≤ d := (card_filter_le univ _).trans (by rw [card_fin])
    let e : Fin d' ↪o Fin d := I.orderEmbOfFin rfl
    let B' : Fin d' → Finset ℕ := fun k ↦ G ∩ B (e k)
    have hsucc' : IsSuccessiveFamily d' B' :=
      isSuccessiveFamily_iff.mpr fun k₁ k₂ hk ↦
        (hsucc (e.strictMono hk)).mono_left inter_subset_right |>.mono_right inter_subset_right
    have hB' : ∀ k, IsSchreierOrder n (B' k) := fun k ↦ by
      have hk_mem : e k ∈ I := orderEmbOfFin_mem I rfl k
      exact ih (hB (e k)) inter_subset_right (mem_filter.mp hk_mem).2
    have hmin' : d' ≤ (B' ⟨0, hd'⟩).min' (hB' ⟨0, hd'⟩).nonempty := by
      refine hd'_le.trans (hmin.trans (le_min' _ _ _ fun y hy ↦ ?_))
      have h0_le : (⟨0, hd⟩ : Fin d) ≤ e ⟨0, hd'⟩ := Fin.le_def.mpr (Nat.zero_le _)
      rcases eq_or_lt_of_le h0_le with heq | hlt
      · exact min'_le _ y (heq ▸ inter_subset_right hy)
      · exact (hsucc hlt _ (min'_mem _ h0) y (inter_subset_right hy)).le
    have hU' : univ.biUnion B' = G := by
      ext x
      simp only [mem_biUnion, mem_univ, true_and, B', mem_inter]
      refine ⟨fun ⟨k, hxG, _⟩ ↦ hxG, fun hxG ↦ ?_⟩
      obtain ⟨j, _, hxj⟩ := mem_biUnion.mp (hGF hxG)
      have hjI : j ∈ I := mem_filter.mpr ⟨mem_univ j, ⟨x, mem_inter.mpr ⟨hxG, hxj⟩⟩⟩
      have hj_img : j ∈ univ.image e := by rw [image_orderEmbOfFin_univ]; exact hjI
      obtain ⟨k, _, rfl⟩ := mem_image.mp hj_img
      exact ⟨k, hxG, hxj⟩
    exact hU' ▸ isSchreierOrder_succ_of_isSuccessiveFamily hd' hsucc' hB' hmin'

private lemma isSchreierOrder_image_of_strictMonoOn_of_le {n : ℕ} {F : Finset ℕ}
    (hF : IsSchreierOrder n F) {g : ℕ → ℕ} (hmono : StrictMonoOn g F)
    (hle : ∀ x ∈ F, x ≤ g x) : IsSchreierOrder n (F.image g) := by
  induction n generalizing F with
  | zero =>
    obtain ⟨i, hi, rfl⟩ := isSchreierOrder_zero_iff.mp hF
    rw [image_singleton]
    exact isSchreierOrder_zero_iff.mpr ⟨g i, hi.trans (hle i (mem_singleton_self i)), rfl⟩
  | succ n ih =>
    obtain ⟨d, B, hd, hsucc, hB, ⟨h0, hmin⟩, rfl⟩ := isSchreierOrder_succ_iff.mp hF
    let B' : Fin d → Finset ℕ := fun j ↦ (B j).image g
    have hsucc' : IsSuccessiveFamily d B' := isSuccessiveFamily_iff.mpr fun i j hij u hu v hv ↦ by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
      exact hmono (mem_coe.mpr (mem_biUnion.mpr ⟨i, mem_univ i, hx⟩))
        (mem_coe.mpr (mem_biUnion.mpr ⟨j, mem_univ j, hy⟩)) (hsucc hij x hx y hy)
    have hB' : ∀ j, IsSchreierOrder n (B' j) := fun j ↦ by
      have hsub : B j ⊆ univ.biUnion B := subset_biUnion_of_mem B (mem_univ j)
      exact ih (hB j)
        (fun a ha b hb hab ↦ hmono (coe_subset.mpr hsub ha) (coe_subset.mpr hsub hb) hab)
        fun x hx ↦ hle x (hsub hx)
    have hmin' : d ≤ (B' ⟨0, hd⟩).min' (hB' ⟨0, hd⟩).nonempty := by
      refine le_min' _ _ _ fun y hy ↦ ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      have hxF : x ∈ univ.biUnion B := mem_biUnion.mpr ⟨⟨0, hd⟩, mem_univ _, hx⟩
      exact (hmin.trans (min'_le _ x hx)).trans (hle x hxF)
    have hU' : univ.biUnion B' = (univ.biUnion B).image g := by
      ext y; simp only [B', mem_biUnion, mem_univ, true_and, mem_image]; tauto
    exact hU' ▸ isSchreierOrder_succ_of_isSuccessiveFamily hd hsucc' hB' hmin'

/-- Spreading property of higher Schreier families: if `f : ℕ → ℕ` is injective on `F` and
satisfies `x ≤ f x` for all `x ∈ F`, then `F.image f` belongs to `𝒮_n` whenever `F` does. -/
theorem IsSchreierOrder.image_of_injOn_of_le {n : ℕ} {F : Finset ℕ} (hF : IsSchreierOrder n F)
    {f : ℕ → ℕ} (hinj : Set.InjOn f F) (hle : ∀ x ∈ F, x ≤ f x) :
    IsSchreierOrder n (F.image f) := by
  classical
  let e₁ := F.orderEmbOfFin rfl
  let e₂ := (F.image f).orderEmbOfFin (card_image_of_injOn hinj)
  let iso₁ := F.orderIsoOfFin rfl
  let g : ℕ → ℕ := fun x ↦ if hx : x ∈ F then e₂ (iso₁.symm ⟨x, hx⟩) else x
  have hg_mono : StrictMonoOn g F := fun x hx y hy hxy ↦ by
    have hx' : x ∈ F := mem_coe.mp hx
    have hy' : y ∈ F := mem_coe.mp hy
    dsimp only [g]
    split_ifs
    exact e₂.strictMono (iso₁.symm.strictMono (Subtype.mk_lt_mk.mpr hxy))
  have hg_le : ∀ x ∈ F, x ≤ g x := fun x hx ↦ by
    dsimp only [g]
    split_ifs
    let k := iso₁.symm ⟨x, hx⟩
    have hxk : x = e₁ k := (congrArg Subtype.val (iso₁.apply_symm_apply ⟨x, hx⟩)).symm
    change x ≤ e₂ k
    rw [hxk]
    by_contra hlt
    rw [not_le] at hlt
    let T : Finset (Fin F.card) := univ.filter fun i ↦ k ≤ i
    let T_lt : Finset (Fin F.card) := univ.filter fun j ↦ k < j
    have hT_eq : T = insert k T_lt := by
      ext i
      simp only [T, T_lt, mem_filter, mem_univ, true_and, mem_insert]
      exact ⟨fun h ↦ (lt_or_eq_of_le h).elim Or.inr fun eq ↦ Or.inl eq.symm,
        fun h ↦ h.elim (fun eq ↦ eq ▸ le_rfl) le_of_lt⟩
    have hT_card : T.card = T_lt.card + 1 := by
      rw [hT_eq, card_insert_of_notMem (by simp [T_lt])]
    let S : Finset ℕ := T.image e₁
    have hS_sub : S ⊆ F := fun y hy ↦ by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hy
      exact orderEmbOfFin_mem F rfl i
    have hS_card : S.card = T.card := card_image_of_injective _ e₁.injective
    have hSf_card : (S.image f).card = T_lt.card + 1 := by
      rw [card_image_of_injOn (hinj.mono hS_sub), hS_card, hT_card]
    have hSf_sub : S.image f ⊆ T_lt.image e₂ := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      have hi_mem : e₁ i ∈ F := orderEmbOfFin_mem F rfl i
      have hlt_z : e₂ k < f (e₁ i) :=
        hlt.trans_le ((e₁.monotone (mem_filter.mp hi).2).trans (hle _ hi_mem))
      have hz_img : f (e₁ i) ∈ univ.image e₂ := by
        rw [image_orderEmbOfFin_univ]
        exact mem_image_of_mem f hi_mem
      obtain ⟨j, _, hj⟩ := mem_image.mp hz_img
      rw [← hj] at hlt_z ⊢
      exact mem_image_of_mem e₂ (mem_filter.mpr ⟨mem_univ j, e₂.lt_iff_lt.mp hlt_z⟩)
    have hle_lt : (S.image f).card ≤ T_lt.card :=
      (card_le_card hSf_sub).trans card_image_le
    omega
  have hg_img : F.image g = F.image f := by
    ext z
    simp only [mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      dsimp only [g]
      split_ifs
      exact mem_image.mp (orderEmbOfFin_mem (F.image f) (card_image_of_injOn hinj) _)
    · intro hz
      have hz' : z ∈ univ.image e₂ := by
        rw [image_orderEmbOfFin_univ]
        exact mem_image.mpr hz
      obtain ⟨k, _, hzk⟩ := mem_image.mp hz'
      let x := e₁ k
      have hxF : x ∈ F := orderEmbOfFin_mem F rfl k
      refine ⟨x, hxF, ?_⟩
      dsimp only [g]
      split_ifs
      have hk_eq : iso₁.symm ⟨x, hxF⟩ = k := by
        apply iso₁.injective
        ext
        exact congrArg Subtype.val (iso₁.apply_symm_apply ⟨x, hxF⟩)
      rw [hk_eq, hzk]
  rw [← hg_img]
  exact isSchreierOrder_image_of_strictMonoOn_of_le hF hg_mono hg_le

/-- Every classical Schreier set belongs to `𝒮_n` whenever `1 ≤ n`. -/
theorem IsSchreier.isSchreierOrder {n : ℕ} (hn : 1 ≤ n) {F : Finset ℕ} (hF : IsSchreier F) :
    IsSchreierOrder n F :=
  (isSchreierOrder_one_iff.mpr hF).mono hn

/-- Every set in `𝒮_2` belongs to `IsSchreierConv`. -/
theorem IsSchreierOrder.isSchreierConv {F : Finset ℕ} (hF : IsSchreierOrder 2 F) :
    IsSchreierConv F :=
  isSchreierOrder_two_iff_isSchreierConv.mp hF

/-- Every set in `IsSchreierConv` belongs to `𝒮_n` whenever `2 ≤ n`. -/
theorem IsSchreierConv.isSchreierOrder {n : ℕ} (hn : 2 ≤ n) {F : Finset ℕ}
    (hF : IsSchreierConv F) : IsSchreierOrder n F :=
  (isSchreierOrder_two_iff_isSchreierConv.mpr hF).mono hn

/-- Hereditary property of `IsSchreierConv`: every non-empty subset of a set in `𝒮_2` belongs
to `𝒮_2`. -/
theorem IsSchreierConv.subset {G F : Finset ℕ} (hF : IsSchreierConv F) (hGF : G ⊆ F)
    (hG : G.Nonempty) : IsSchreierConv G :=
  isSchreierOrder_two_iff_isSchreierConv.mp
    ((isSchreierOrder_two_iff_isSchreierConv.mpr hF).subset hGF hG)

/-- Spreading property of `IsSchreierConv`: upward-shifting injections preserve `IsSchreierConv`. -/
theorem IsSchreierConv.image_of_injOn_of_le {F : Finset ℕ} (hF : IsSchreierConv F) {f : ℕ → ℕ}
    (hinj : Set.InjOn f F) (hle : ∀ x ∈ F, x ≤ f x) : IsSchreierConv (F.image f) :=
  isSchreierOrder_two_iff_isSchreierConv.mp
    ((isSchreierOrder_two_iff_isSchreierConv.mpr hF).image_of_injOn_of_le hinj hle)

/-- Rigidity at `1`: the unique higher Schreier set of any order containing `1` is `{1}`. -/
theorem IsSchreierOrder.eq_singleton_one_of_one_mem {n : ℕ} {F : Finset ℕ}
    (hF : IsSchreierOrder n F) (h1 : 1 ∈ F) : F = {1} := by
  induction n generalizing F with
  | zero =>
    obtain ⟨i, _, rfl⟩ := isSchreierOrder_zero_iff.mp hF
    rw [mem_singleton.mp h1]
  | succ n ih =>
    obtain ⟨d, B, hd, hsucc, hB, ⟨h0, hmin⟩, rfl⟩ := isSchreierOrder_succ_iff.mp hF
    obtain ⟨j, _, hj1⟩ := mem_biUnion.mp h1
    have hj0 : j = ⟨0, hd⟩ := by
      by_contra hne
      have hlt : (⟨0, hd⟩ : Fin d) < j :=
        Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h0j ↦ hne (Fin.ext h0j))
      have hlt1 := hsucc hlt _ (min'_mem _ h0) 1 hj1
      omega
    have hmin_le : (B ⟨0, hd⟩).min' h0 ≤ 1 := min'_le _ 1 (hj0 ▸ hj1)
    have hd1 : d = 1 := by omega
    have hU : univ.biUnion B = B ⟨0, hd⟩ := by
      ext x
      simp only [mem_biUnion, mem_univ, true_and]
      refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hx ↦ ⟨⟨0, hd⟩, hx⟩⟩
      have hk0 : k = ⟨0, hd⟩ := Fin.ext (by have := k.isLt; dsimp; omega)
      exact hk0 ▸ hk
    rw [hU]
    exact ih (hB ⟨0, hd⟩) (hj0 ▸ hj1)

/-- Concrete witness `{1} ∈ 𝒮_1`. -/
theorem isSchreierOrder_one_singleton_one : IsSchreierOrder 1 {1} :=
  isSchreierOrder_singleton_iff.mpr le_rfl

/-- Concrete separation witness `{2, 3, 4} ∈ 𝒮_2`. -/
theorem isSchreierOrder_two_three_four : IsSchreierOrder 2 {2, 3, 4} :=
  isSchreierOrder_two_iff_isSchreierConv.mpr isSchreierConv_two_three_four

/-- Negative witness `{2, 3, 4} ∉ 𝒮_1`, showing `𝒮_1 ⊂ 𝒮_2` is strict. -/
theorem not_isSchreierOrder_one_two_three_four : ¬ IsSchreierOrder 1 {2, 3, 4} :=
  fun h ↦ not_isSchreier_two_three_four (isSchreierOrder_one_iff.mp h)

/-- Negative witness `{1, 2, 3} ∉ 𝒮_n` for all `n : ℕ`. -/
theorem not_isSchreierOrder_one_two_three (n : ℕ) : ¬ IsSchreierOrder n {1, 2, 3} := fun h ↦ by
  have heq := h.eq_singleton_one_of_one_mem (by simp)
  have h2 : (2 : ℕ) ∈ ({1} : Finset ℕ) := heq ▸ by simp
  simp at h2

end RegularityAndWitnesses

end PaperLib.Finset
