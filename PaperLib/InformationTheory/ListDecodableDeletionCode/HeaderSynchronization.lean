module

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import PaperLib.InformationTheory.ListDecodableDeletionCode.Basic
public import PaperLib.InformationTheory.ListDecodableDeletionCode.GreedyPacking
public import PaperLib.InformationTheory.ListDecodableDeletionCode.ListRecovery
public import PaperLib.InformationTheory.ListDecodableDeletionCode.RunDecomposition

import Mathlib.Data.Fintype.Order
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modulo-Header Synchronization for High-Noise Deletion Codes

This file develops the concatenated synchronization scheme via periodic coordinate headers modulo
`D` for worst-case adversarial deletions approaching fraction `1`:

* `TauCeti.headerConcatWord` and `TauCeti.headerConcatFinset`: tags every inner symbol of the `i`-th
  concatenated block with the modulo-`D` block header `i mod D ∈ Fin D`.
* `TauCeti.blockCodeRate_headerConcatFinset`: rate identity relating the header-tagged concatenated
  code to its outer code rate, inner symbol capacity, and header alphabet overhead.
* `TauCeti.headerConcatCandidates` and `TauCeti.headerConcatDecode`: partitions a received word into
  maximal constant-header runs, retains runs of length in `[⌈(ε / 2) * m⌉₊, m]`, strips headers to
  decode inner codewords into `(index, value)` pairs, prunes index conflicts via
  `TauCeti.pruneIndexPairs`, and decodes the resulting erased/corrupted word via
  `TauCeti.rsDecodeErrorsErasures`.
* `TauCeti.headerConcatDecode_eq_some`: proves exact unique recovery from up to a `1 - ε` fraction
  of worst-case deletions whenever `D ≥ ⌈8 / ε⌉₊`, the inner code corrects a `1 - ε / 2` fraction
  of deletions, and the outer Reed–Solomon code has dimension `k ≤ ⌊(ε / 2) * n⌋₊`.
* `TauCeti.exists_highNoise_headerConcat_fracDeletionCode`: combines Reed–Solomon outer codes over a
  finite field `F` of size `q` with greedy inner `(1 - ε / 2)`-deletion codes over `Fin k`
  (`k = ⌈512 / ε ^ 3⌉₊`) to obtain `(1 - ε)`-deletion-correcting codes over `Fin D × Fin k` of
  alphabet size `O(1 / ε ^ 4)` and rate `Ω(ε ^ 2)`.
-/

@[expose] public section

open scoped List

namespace TauCeti

/-! ### Modulo-`D` Header-Tagged Concatenation and Rate Identity -/

/-- Tags every symbol of the `i`-th inner word `w i : Fin m → α` with the modulo-`D` block header
`⟨i.1 % D, _⟩ : Fin D`, concatenating all `n` blocks into a word of length `n * m`. -/
def headerConcatWord {α : Type*} {D n m : ℕ} (hD : 1 ≤ D) (w : Fin n → Fin m → α) :
    Fin (n * m) → Fin D × α :=
  concatWord fun i : Fin n ↦ fun j : Fin m ↦ (⟨i.1 % D, Nat.mod_lt i.1 hD⟩, w i j)

/-- Definitional unfolding of `TauCeti.headerConcatWord`. -/
theorem headerConcatWord_def {α : Type*} {D n m : ℕ} (hD : 1 ≤ D) (w : Fin n → Fin m → α) :
    headerConcatWord hD w =
      concatWord fun i : Fin n ↦ fun j : Fin m ↦ (⟨i.1 % D, Nat.mod_lt i.1 hD⟩, w i j) := rfl

/-- Evaluation of `headerConcatWord` at block `i : Fin n` and inner offset `j : Fin m`. -/
@[simp, grind =]
theorem headerConcatWord_mul_add {α : Type*} {D n m : ℕ} (hD : 1 ≤ D)
    (w : Fin n → Fin m → α) (i : Fin n) (j : Fin m) :
    headerConcatWord hD w ⟨i.1 * m + j.1, by nlinarith [i.2, j.2]⟩ =
      (⟨i.1 % D, Nat.mod_lt i.1 hD⟩, w i j) := by
  rw [headerConcatWord_def, concatWord_mul_add]

/-- At any flat coordinate `idx : Fin (n * m)` (when `1 ≤ m`), `headerConcatWord` carries header
`(idx.1 / m) % D` and payload `w (idx.1 / m) (idx.1 % m)`. -/
theorem headerConcatWord_apply {α : Type*} {D n m : ℕ} (hD : 1 ≤ D) (hm : 1 ≤ m)
    (w : Fin n → Fin m → α) (idx : Fin (n * m)) :
    headerConcatWord hD w idx =
      (⟨(idx.1 / m) % D, Nat.mod_lt _ hD⟩,
        w ⟨idx.1 / m, Nat.div_lt_of_lt_mul (by linarith [idx.2])⟩
          ⟨idx.1 % m, Nat.mod_lt _ hm⟩) := by
  have heq : idx = ⟨(idx.1 / m) * m + idx.1 % m, by
      rw [Nat.div_add_mod']; exact idx.2⟩ := Fin.ext (Nat.div_add_mod' idx.1 m).symm
  conv_lhs => rw [heq]
  exact headerConcatWord_mul_add hD w
    ⟨idx.1 / m, Nat.div_lt_of_lt_mul (by linarith [idx.2])⟩
    ⟨idx.1 % m, Nat.mod_lt _ hm⟩

/-- Finite header-tagged concatenated code built from a finite outer code `Cout` and an inner
index-value encoder `Ein : Fin n × β → Fin m → α`. -/
def headerConcatFinset {α β : Type*} [DecidableEq α] {D n m : ℕ} (hD : 1 ≤ D)
    (Cout : Finset (Fin n → β)) (Ein : Fin n × β → Fin m → α) :
    Finset (Fin (n * m) → Fin D × α) :=
  Cout.image fun c ↦ headerConcatWord hD fun i ↦ Ein (i, c i)

/-- Definitional unfolding of `TauCeti.headerConcatFinset`. -/
theorem headerConcatFinset_def {α β : Type*} [DecidableEq α] {D n m : ℕ} (hD : 1 ≤ D)
    (Cout : Finset (Fin n → β)) (Ein : Fin n × β → Fin m → α) :
    headerConcatFinset hD Cout Ein =
      Cout.image fun c ↦ headerConcatWord hD fun i ↦ Ein (i, c i) := rfl

/-- When `Ein` is injective, the encoding map
`c ↦ headerConcatWord hD (fun i ↦ Ein (i, c i))`
is injective, so `headerConcatFinset` preserves the cardinality of `Cout`. -/
theorem card_headerConcatFinset_eq {α β : Type*} [DecidableEq α] {D n m : ℕ} (hD : 1 ≤ D)
    (Cout : Finset (Fin n → β)) {Ein : Fin n × β → Fin m → α}
    (hEin : Function.Injective Ein) :
    (headerConcatFinset hD Cout Ein).card = Cout.card := by
  rw [headerConcatFinset_def, Finset.card_image_of_injective]
  intro c₁ c₂ heq
  funext i
  have hEin_eq : Ein (i, c₁ i) = Ein (i, c₂ i) := by
    funext j
    have hj := congrFun heq ⟨i.1 * m + j.1, by nlinarith [i.2, j.2]⟩
    dsimp at hj
    rw [headerConcatWord_mul_add, headerConcatWord_mul_add] at hj
    exact (Prod.mk.inj hj).2
  exact (Prod.mk.inj (hEin hEin_eq)).2

/-- **Header-Tagged Concatenated Rate Identity**: for `1 ≤ D` and injective `Ein`,
`blockCodeRate (headerConcatFinset hD Cout Ein)` equals
`Real.logb 2 Cout.card / ((n * m : ℝ) * Real.logb 2 (D * Fintype.card α))`. -/
theorem blockCodeRate_headerConcatFinset {α β : Type*} [Fintype α] [DecidableEq α]
    {D n m : ℕ} (hD : 1 ≤ D) (Cout : Finset (Fin n → β))
    {Ein : Fin n × β → Fin m → α} (hEin : Function.Injective Ein) :
    blockCodeRate (headerConcatFinset hD Cout Ein) =
      Real.logb 2 (Cout.card : ℝ) /
        (((n * m : ℕ) : ℝ) * Real.logb 2 ((D * Fintype.card α : ℕ) : ℝ)) := by
  rw [blockCodeRate_def, card_headerConcatFinset_eq hD Cout hEin, Fintype.card_prod,
    Fintype.card_fin]

/-! ### Header-Run Splitting, Conflict Pruning, and Reed–Solomon Decoding -/

/-- Candidate `(index, value)` set extracted from a received word `y : List (Fin D × α)`:
retains every maximal constant-header run `r ∈ runsByKey Prod.fst y` whose length lies in
`[ℓ_min, m]`, strips headers via `r.map Prod.snd`, and collects `(i, v)` whenever `Ein (i, v)` is
uniquely recovered by `finsetDecodeDeletion` on `Finset.univ.image Ein`. -/
noncomputable def headerConcatCandidates {α β : Type*} [DecidableEq α] [Fintype β]
    {D n m : ℕ} (ℓ_min : ℕ) (Ein : Fin n × β → Fin m → α)
    (y : List (Fin D × α)) : Set (Fin n × β) :=
  {p : Fin n × β |
    ∃ r ∈ runsByKey Prod.fst y,
      ℓ_min ≤ r.length ∧ r.length ≤ m ∧
      finsetDecodeDeletion (Finset.univ.image Ein) (r.map Prod.snd) = some (Ein p)}

/-- Definitional unfolding of `TauCeti.headerConcatCandidates`. -/
theorem headerConcatCandidates_def {α β : Type*} [DecidableEq α] [Fintype β]
    {D n m : ℕ} (ℓ_min : ℕ) (Ein : Fin n × β → Fin m → α)
    (y : List (Fin D × α)) :
    headerConcatCandidates ℓ_min Ein y =
      {p : Fin n × β |
        ∃ r ∈ runsByKey Prod.fst y,
          ℓ_min ≤ r.length ∧ r.length ≤ m ∧
          finsetDecodeDeletion (Finset.univ.image Ein) (r.map Prod.snd) = some (Ein p)} := rfl

/-- Full two-stage modulo-header + Reed–Solomon decoder: extracts candidate `(index, value)` pairs
via `headerConcatCandidates`, removes index conflicts via `pruneIndexPairs`, and applies unique
Reed–Solomon errors-and-erasures decoding `rsDecodeErrorsErasures α_loc k`. -/
noncomputable def headerConcatDecode {α F : Type*} [DecidableEq α] [Field F] [Fintype F]
    {D n m : ℕ} (α_loc : Fin n → F) (k ℓ_min : ℕ)
    (Ein : Fin n × F → Fin m → α) (y : List (Fin D × α)) : Option (Fin n → F) :=
  rsDecodeErrorsErasures α_loc k (pruneIndexPairs (headerConcatCandidates ℓ_min Ein y))

/-- Definitional unfolding of `TauCeti.headerConcatDecode`. -/
theorem headerConcatDecode_def {α F : Type*} [DecidableEq α] [Field F] [Fintype F]
    {D n m : ℕ} (α_loc : Fin n → F) (k ℓ_min : ℕ)
    (Ein : Fin n × F → Fin m → α) (y : List (Fin D × α)) :
    headerConcatDecode α_loc k ℓ_min Ein y =
      rsDecodeErrorsErasures α_loc k
        (pruneIndexPairs (headerConcatCandidates ℓ_min Ein y)) := rfl

/-! ### Exact Disjoint Run-Interval Accounting for Header Synchronization -/

private lemma chain_rel_of_lt {γ : Type*} {R : γ → γ → Prop} {rs : List γ}
    (hch : List.IsChain R rs) :
    ∀ {k : ℕ} (hk : k + 1 < rs.length), R rs[k] rs[k + 1] := by
  induction rs with
  | nil => intro k hk; simp at hk
  | cons r₁ rs ih =>
    cases rs with
    | nil => intro k hk; simp at hk
    | cons r₂ rs' =>
      rcases List.isChain_cons_cons.mp hch with ⟨h01, htail⟩
      intro k hk
      cases k with
      | zero => exact h01
      | succ k' => exact ih htail (Nat.lt_of_succ_lt_succ hk)

private lemma strict_step_trans {R : ℕ} {imin imax : Fin R → ℕ}
    (hle : ∀ r : Fin R, imin r ≤ imax r)
    (hstep : ∀ (k : ℕ) (hk : k + 1 < R),
      imax ⟨k, Nat.lt_of_succ_lt hk⟩ < imin ⟨k + 1, hk⟩) :
    ∀ {r₁ r₂ : Fin R}, r₁ < r₂ → imax r₁ < imin r₂ := by
  intro ⟨a, ha⟩ ⟨b, hb⟩ hab
  have hlt : a < b := hab
  obtain ⟨d, rfl⟩ : ∃ d, b = a + (d + 1) := ⟨b - a - 1, by omega⟩
  induction d with
  | zero => exact hstep a hb
  | succ d ih =>
    have ha_d : a + (d + 1) < R := by omega
    have h1 := ih ha_d (Fin.mk_lt_mk.mpr (by omega))
    have h2 := hle ⟨a + (d + 1), ha_d⟩
    have h3 := hstep (a + (d + 1)) hb
    have h4 : imax ⟨a + (d + 1), ha_d⟩ < imin ⟨a + (d + 1 + 1), hb⟩ := by
      simpa [Nat.add_assoc] using h3
    omega

private lemma count_mod_eq_in_Icc {D a k : ℕ} (hD : 1 ≤ D) :
    ((Finset.Icc a (a + k * D)).filter fun i ↦ i % D = a % D).card = k + 1 := by
  induction k with
  | zero => simp [Finset.filter_singleton]
  | succ k ih =>
    have hsplit : Finset.Icc a (a + (k + 1) * D) =
        Finset.Icc a (a + k * D) ∪ Finset.Ioc (a + k * D) (a + (k + 1) * D) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      have : (k + 1) * D = k * D + D := Nat.add_one_mul k D
      omega
    have hdisj : Disjoint (Finset.Icc a (a + k * D))
        (Finset.Ioc (a + k * D) (a + (k + 1) * D)) :=
      Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      ih]
    have hsingle : ((Finset.Ioc (a + k * D) (a + (k + 1) * D)).filter
        fun i ↦ i % D = a % D) = {a + (k + 1) * D} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hlo, hhi⟩, hmod⟩
        have htop_mod : (a + (k + 1) * D) % D = a % D := Nat.add_mul_mod_self_right a (k + 1) D
        by_contra hne
        have hdiff_lt : (a + (k + 1) * D) - i < D := by
          have : (k + 1) * D = k * D + D := Nat.add_one_mul k D; omega
        have hdiff_pos : 0 < (a + (k + 1) * D) - i := by omega
        have hdvd : D ∣ (a + (k + 1) * D) - i := by
          have hm : i ≡ a + (k + 1) * D [MOD D] := hmod.trans htop_mod.symm
          exact (Nat.modEq_iff_dvd' hhi).mp hm
        exact Nat.not_lt_of_ge (Nat.le_of_dvd hdiff_pos hdvd) hdiff_lt
      · rintro rfl
        exact ⟨⟨by have := Nat.add_one_mul k D; omega, le_rfl⟩,
          Nat.add_mul_mod_self_right a (k + 1) D⟩
    rw [hsingle, Finset.card_singleton]

private lemma merged_run_deletion_cost {D k : ℕ} {ε m_r : ℝ}
    (hk : 1 ≤ k) (hε0 : 0 < ε) (hD_ge : 8 / ε ≤ (D : ℝ)) (hm_nn : 0 ≤ m_r) :
    ((k * D + 2 : ℕ) : ℝ) * (1 - ε / 2) * m_r ≤ ((k * D : ℕ) : ℝ) * m_r ∧
    ((k * D + 1 : ℕ) : ℝ) * (1 - ε / 2) * m_r ≤ ((k * (D - 1) : ℕ) : ℝ) * m_r := by
  have hD1 : 1 ≤ D := by
    have hpos : (0 : ℝ) < D := lt_of_lt_of_le (div_pos (by norm_num) hε0) hD_ge
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp hpos)
  have hDe : 8 ≤ (D : ℝ) * ε := (div_le_iff₀ hε0).mp hD_ge
  have hk_r : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkDe : (k : ℝ) * 8 ≤ (k : ℝ) * ((D : ℝ) * ε) :=
    mul_le_mul_of_nonneg_left hDe (Nat.cast_nonneg k)
  constructor
  · refine mul_le_mul_of_nonneg_right ?_ hm_nn
    push_cast
    nlinarith
  · refine mul_le_mul_of_nonneg_right ?_ hm_nn
    rw [Nat.cast_mul, Nat.cast_sub hD1]
    push_cast
    nlinarith

private lemma sublist_snd_of_single_block {α : Type*} {D n m : ℕ} (hD : 1 ≤ D) (hm : 1 ≤ m)
    (w : Fin n → Fin m → α) {y : List (Fin D × α)} {φ : Fin y.length → Fin (n * m)}
    (hφ_mono : StrictMono φ) (hy_eq : y = List.ofFn (fun t ↦ headerConcatWord hD w (φ t)))
    {a len : ℕ} (hlen : a + len ≤ y.length) {i : Fin n}
    (hblk : ∀ s : Fin len, (φ ⟨a + s.1, by omega⟩).1 / m = i.1) :
    ((y.drop a).take len).map Prod.snd <+ List.ofFn (w i) := by
  let ψ : Fin len → Fin m := fun s ↦ ⟨(φ ⟨a + s.1, by omega⟩).1 % m, Nat.mod_lt _ hm⟩
  have hψ_mono : StrictMono ψ := by
    intro s₁ s₂ hs
    have hlt : (φ ⟨a + s₁.1, by omega⟩).1 < (φ ⟨a + s₂.1, by omega⟩).1 :=
      hφ_mono (Fin.mk_lt_mk.mpr (by omega))
    have heq₁ := (Nat.div_add_mod' (φ ⟨a + s₁.1, by omega⟩).1 m).symm
    have heq₂ := (Nat.div_add_mod' (φ ⟨a + s₂.1, by omega⟩).1 m).symm
    rw [hblk s₁] at heq₁; rw [hblk s₂] at heq₂
    change (φ ⟨a + s₁.1, _⟩).1 % m < (φ ⟨a + s₂.1, _⟩).1 % m
    omega
  have hslice_eq : ((y.drop a).take len).map Prod.snd =
      List.ofFn (fun s : Fin len ↦ w i (ψ s)) := by
    refine List.ext_getElem ?_ fun s hs₁ hs₂ ↦ ?_
    · simp [Nat.min_eq_left (by omega : len ≤ y.length - a)]
    · simp only [List.length_ofFn] at hs₂
      simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
      rw [getElem_of_eq_ofFn hy_eq (a + s) (by omega), headerConcatWord_apply hD hm]
      simp only [ψ]
      congr 1
      exact Fin.ext (hblk ⟨s, hs₂⟩)
  rw [hslice_eq]
  exact ofFn_comp_strictMono_sublist (w i) hψ_mono

private def blkFinset {n : ℕ} (m : ℕ) (S_blk : Finset (Fin n)) : Finset (Fin (n * m)) :=
  Finset.univ.filter fun idx : Fin (n * m) ↦
    ⟨idx.1 / m, Nat.div_lt_of_lt_mul (by linarith [idx.2])⟩ ∈ S_blk

private lemma card_blkFinset {n m : ℕ} (hm : 1 ≤ m) (S_blk : Finset (Fin n)) :
    (blkFinset m S_blk).card = S_blk.card * m := by
  let embPair : Fin n × Fin m ↪ Fin (n * m) :=
    ⟨fun p ↦ ⟨p.1.1 * m + p.2.1, by nlinarith [p.1.2, p.2.2]⟩, fun p₁ p₂ h ↦ by
      have hv : p₁.1.1 * m + p₁.2.1 = p₂.1.1 * m + p₂.2.1 := congrArg Fin.val h
      have hdiv : p₁.1.1 = p₂.1.1 := by
        have h1 : (p₁.1.1 * m + p₁.2.1) / m = p₁.1.1 := by
          rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_zero_iff.mpr (Or.inr p₁.2.2), add_zero]
        have h2 : (p₂.1.1 * m + p₂.2.1) / m = p₂.1.1 := by
          rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_zero_iff.mpr (Or.inr p₂.2.2), add_zero]
        rw [← h1, hv, h2]
      rw [hdiv] at hv
      exact Prod.ext (Fin.ext hdiv) (Fin.ext (by omega))⟩
  have hbij : blkFinset m S_blk = (S_blk ×ˢ (Finset.univ : Finset (Fin m))).map embPair := by
    ext idx
    simp only [blkFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_product, Prod.exists, embPair]
    refine ⟨fun hmem ↦ ⟨⟨idx.1 / m, _⟩, ⟨idx.1 % m, Nat.mod_lt _ hm⟩, ⟨hmem, trivial⟩,
      Fin.ext (Nat.div_add_mod' idx.1 m)⟩, ?_⟩
    rintro ⟨i, j, ⟨hi, _⟩, heq⟩
    have hval : idx.1 = i.1 * m + j.1 := congrArg Fin.val heq.symm
    have hdiv : idx.1 / m = i.1 := by
      rw [hval, mul_comm, Nat.mul_add_div hm, Nat.div_eq_zero_iff.mpr (Or.inr j.2), add_zero]
    convert hi using 1; exact Fin.ext hdiv
  rw [hbij, Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin]

private lemma phi_div_le_of_le {N T m : ℕ} {φ : Fin T → Fin N} (hφ : StrictMono φ)
    {t₁ t₂ : ℕ} (ht₁ : t₁ < T) (ht₂ : t₂ < T) (hle : t₁ ≤ t₂) :
    (φ ⟨t₁, ht₁⟩).1 / m ≤ (φ ⟨t₂, ht₂⟩).1 / m := by
  refine Nat.div_le_div_right ?_
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact (hφ (Fin.mk_lt_mk.mpr hlt)).le

private noncomputable def spurRunFinset {α β : Type*} [DecidableEq α] [Fintype β]
    {D n m : ℕ} (ℓ_min : ℕ) (Ein : Fin n × β → Fin m → α) (c : Fin n → β)
    (rs : List (List (Fin D × α))) : Finset (Fin rs.length) := by
  classical
  exact Finset.univ.filter fun r : Fin rs.length ↦
    ℓ_min ≤ rs[r.1].length ∧ rs[r.1].length ≤ m ∧
    ∃ p : Fin n × β,
      finsetDecodeDeletion (Finset.univ.image Ein) (rs[r.1].map Prod.snd) = some (Ein p) ∧
      p.2 ≠ c p.1

private lemma ncard_spurious_le_card_spurRunFinset {α β : Type*} [DecidableEq α] [Fintype β]
    {D n m : ℕ} (ℓ_min : ℕ) {Ein : Fin n × β → Fin m → α}
    (hEin : Function.Injective Ein) (c : Fin n → β) (y : List (Fin D × α)) :
    let L := headerConcatCandidates ℓ_min Ein y
    Set.ncard {p ∈ L | p.2 ≠ c p.1} ≤
      (spurRunFinset ℓ_min Ein c (runsByKey Prod.fst y)).card := by
  classical
  set rs := runsByKey Prod.fst y
  set SpurRun := spurRunFinset ℓ_min Ein c rs
  let decP (r : Fin rs.length) : Option (Fin n × β) :=
    @dite _ (∃ p : Fin n × β,
      finsetDecodeDeletion (Finset.univ.image Ein) (rs[r.1].map Prod.snd) = some (Ein p))
      (Classical.propDecidable _) (fun h ↦ some h.choose) (fun _ ↦ none)
  let SpurImg : Finset (Fin n × β) := SpurRun.biUnion fun r ↦
    match decP r with
    | some p => {p}
    | none => ∅
  have hsub : {p ∈ headerConcatCandidates ℓ_min Ein y | p.2 ≠ c p.1} ⊆
      (SpurImg : Set (Fin n × β)) := by
    rintro p ⟨⟨r_list, hr_mem, hlo, hhi, hdec⟩, hne⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr_mem
    let r : Fin rs.length := ⟨k, hk⟩
    have hex : ∃ p' : Fin n × β,
        finsetDecodeDeletion (Finset.univ.image Ein) (rs[r.1].map Prod.snd) = some (Ein p') :=
      ⟨p, hdec⟩
    have hp_eq : hex.choose = p := by
      have hspec := hex.choose_spec
      exact hEin (Option.some.inj (hspec.symm.trans hdec))
    have hr_spur : r ∈ SpurRun :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ r, hlo, hhi, p, hdec, hne⟩
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨r, hr_spur, ?_⟩
    have hdecP : decP r = some p := by
      dsimp [decP]
      rw [dite_eq_left_of_eq_true (eq_true hex), hp_eq]
    rw [hdecP]; exact Finset.mem_singleton_self p
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine Finset.card_biUnion_le.trans ?_
  have hle1 : (∑ r ∈ SpurRun,
      (match decP r with | some p => ({p} : Finset _) | none => ∅).card) ≤
      ∑ _ ∈ SpurRun, 1 := Finset.sum_le_sum fun r _ ↦ by cases decP r <;> simp
  simpa using hle1

private lemma single_run_deletion_bound {α β : Type*} [DecidableEq α] [Fintype β]
    {D n m : ℕ} (hD : 1 ≤ D) (hm : 1 ≤ m) {ε : ℝ} (hε1 : ε < 1)
    {Ein : Fin n × β → Fin m → α} (hEin : Function.Injective Ein)
    (hCin : IsFracDeletionCode (1 - ε / 2)
      ((Finset.univ.image Ein : Finset (Fin m → α)) : Set (Fin m → α)))
    (c : Fin n → β) {y : List (Fin D × α)} {φ : Fin y.length → Fin (n * m)}
    (hφ_mono : StrictMono φ)
    (hy_eq : y = List.ofFn (fun t ↦ headerConcatWord hD (fun i ↦ Ein (i, c i)) (φ t)))
    (MissFin : Finset (Fin n))
    (hMiss_def : ∀ i : Fin n,
      i ∈ MissFin ↔ (i, c i) ∉ headerConcatCandidates ⌈(ε / 2) * (m : ℝ)⌉₊ Ein y)
    (r : Fin (runsByKey Prod.fst y).length)
    (I_r : Finset (Fin n)) (i₀ : Fin n) (hI_eq : I_r = {i₀})
    (hblk : ∀ s : Fin (runsByKey Prod.fst y)[r.1].length,
      (φ ⟨((runsByKey Prod.fst y).take r.1).flatten.length + s.1, by
        have := prefix_flatten_add_le (runsByKey Prod.fst y) r.1 r.2
        rw [flatten_runsByKey] at this; omega⟩).1 / m = i₀.1)
    (del_r : ℕ) (hdel_eq : del_r = m - (runsByKey Prod.fst y)[r.1].length) :
    (((MissFin ∩ I_r).card +
      (if r ∈ spurRunFinset ⌈(ε / 2) * (m : ℝ)⌉₊ Ein c (runsByKey Prod.fst y)
        then 1 else 0) : ℕ) : ℝ) * (1 - ε / 2) * (m : ℝ) ≤ (del_r : ℝ) := by
  classical
  let rs := runsByKey Prod.fst y
  let ℓ_min : ℕ := ⌈(ε / 2) * (m : ℝ)⌉₊
  let SpurRun := spurRunFinset ℓ_min Ein c rs
  have ha_end : (rs.take r.1).flatten.length + rs[r.1].length ≤ y.length := by
    have hp := prefix_flatten_add_le rs r.1 r.2
    rwa [flatten_runsByKey] at hp
  have hsub_wi : rs[r.1].map Prod.snd <+ List.ofFn (Ein (i₀, c i₀)) := by
    have hsl := slice_eq_getElem_runsByKey rs r.1 r.2
    rw [flatten_runsByKey] at hsl
    rw [← hsl]
    exact sublist_snd_of_single_block hD hm (fun i ↦ Ein (i, c i)) hφ_mono hy_eq ha_end hblk
  have hlen_le_m : rs[r.1].length ≤ m := by
    have hl := hsub_wi.length_le; simpa using hl
  by_cases hge_min : ℓ_min ≤ rs[r.1].length
  · have hout_mem : rs[r.1].map Prod.snd ∈
        fracDeletionOutputs (1 - ε / 2) (Ein (i₀, c i₀)) := by
      rw [mem_fracDeletionOutputs_iff]
      refine ⟨hsub_wi, ?_⟩
      have h1 : (1 - (1 - ε / 2)) * (m : ℝ) ≤ (ℓ_min : ℝ) := by
        rw [show 1 - (1 - ε / 2) = ε / 2 by ring]; exact Nat.le_ceil _
      have h2 : (ℓ_min : ℝ) ≤ (rs[r.1].length : ℝ) := by exact_mod_cast hge_min
      simpa using h1.trans h2
    have hdec_ok : finsetDecodeDeletion (Finset.univ.image Ein) (rs[r.1].map Prod.snd) =
        some (Ein (i₀, c i₀)) :=
      finsetDecodeDeletion_eq_some hCin
        (Finset.mem_image.mpr ⟨(i₀, c i₀), Finset.mem_univ _, rfl⟩) hout_mem
    have hi₀_L : (i₀, c i₀) ∈ headerConcatCandidates ℓ_min Ein y :=
      ⟨rs[r.1], List.getElem_mem r.2, hge_min, hlen_le_m, hdec_ok⟩
    have hMiss0 : (MissFin ∩ I_r).card = 0 := by
      rw [hI_eq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi
      rcases Finset.mem_inter.mp hi with ⟨hM, hS⟩
      rw [Finset.mem_singleton.mp hS] at hM
      exact (hMiss_def i₀).mp hM hi₀_L
    have hSpur0 : r ∉ SpurRun := fun hsr ↦ by
      rcases (Finset.mem_filter.mp hsr).2.2.2 with ⟨p, hp_dec, hp_ne⟩
      rw [hdec_ok] at hp_dec
      rcases Prod.mk.inj (hEin (Option.some.inj hp_dec)) with ⟨rfl, hval⟩
      exact hp_ne hval.symm
    change (((MissFin ∩ I_r).card + (if r ∈ SpurRun then 1 else 0) : ℕ) : ℝ) *
      (1 - ε / 2) * (m : ℝ) ≤ (del_r : ℝ)
    rw [hMiss0, ite_eq_right_iff.mpr fun h ↦ absurd h hSpur0]; simp
  · have hSpur0 : r ∉ SpurRun := fun hsr ↦ hge_min (Finset.mem_filter.mp hsr).2.1
    have hMiss_le1 : (MissFin ∩ I_r).card ≤ 1 := by
      rw [hI_eq]; exact (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
    change (((MissFin ∩ I_r).card + (if r ∈ SpurRun then 1 else 0) : ℕ) : ℝ) *
      (1 - ε / 2) * (m : ℝ) ≤ (del_r : ℝ)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hSpur0, add_zero]
    have hlt_min : rs[r.1].length < ℓ_min := not_le.mp hge_min
    have hlen_lt_r : (rs[r.1].length : ℝ) < (ε / 2) * (m : ℝ) := by
      by_contra hge; push Not at hge
      exact not_le_of_gt hlt_min (Nat.ceil_le.mpr hge)
    have hdel_ge : (1 - ε / 2) * (m : ℝ) ≤ (del_r : ℝ) := by
      rw [hdel_eq, Nat.cast_sub hlen_le_m]; linarith
    have hle_c : ((MissFin ∩ I_r).card : ℝ) ≤ 1 := by exact_mod_cast hMiss_le1
    have h1m_nn : 0 ≤ (1 - ε / 2) * (m : ℝ) := by nlinarith
    nlinarith

private lemma merged_run_deletion_bound {α β : Type*} [DecidableEq α] [Fintype β]
    {D n m : ℕ} (hD : 1 ≤ D) (hm : 1 ≤ m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hD_ge : 8 / ε ≤ (D : ℝ))
    (Ein : Fin n × β → Fin m → α) (c : Fin n → β)
    (rs : List (List (Fin D × α))) (r : Fin rs.length)
    (imin_r imax_r : ℕ) (hmerged : imin_r < imax_r) (himax_lt : imax_r < n)
    (hmod_eq : imax_r % D = imin_r % D)
    (I_r : Finset (Fin n))
    (hI_def : I_r = Finset.univ.filter fun i : Fin n ↦ imin_r ≤ i.1 ∧ i.1 ≤ imax_r)
    (S_surv : Finset (Fin (n * m)))
    (hsurv_card : (S_surv ∩ blkFinset m I_r).card = rs[r.1].length)
    (hsurv_mod : S_surv ∩ blkFinset m I_r ⊆
      blkFinset m (I_r.filter fun i ↦ i.1 % D = imin_r % D))
    (MissFin : Finset (Fin n)) (ℓ_min : ℕ) :
    (((MissFin ∩ I_r).card +
      (if r ∈ spurRunFinset ℓ_min Ein c rs then 1 else 0) : ℕ) : ℝ) *
      (1 - ε / 2) * (m : ℝ) ≤ ((blkFinset m I_r \ S_surv).card : ℝ) := by
  classical
  set SpurRun := spurRunFinset ℓ_min Ein c rs
  have hdvd : D ∣ imax_r - imin_r := (Nat.modEq_iff_dvd' hmerged.le).mp hmod_eq.symm
  rcases hdvd with ⟨k_m, hk_eq⟩
  have hk_pos : 1 ≤ k_m := by
    by_contra h0; simp only [not_le, Nat.lt_one_iff] at h0
    rw [h0, mul_zero] at hk_eq; omega
  have hIcard : I_r.card = k_m * D + 1 := by
    rw [hI_def, fin_filter_Icc_card hmerged.le himax_lt, hk_eq, mul_comm D k_m]
  have hMiss_le : (MissFin ∩ I_r).card ≤ k_m * D + 1 :=
    (Finset.card_le_card Finset.inter_subset_right).trans_eq hIcard
  have hdel_eq : (blkFinset m I_r \ S_surv).card =
      I_r.card * m - (S_surv ∩ blkFinset m I_r).card := by
    rw [Finset.card_sdiff, Finset.inter_comm, card_blkFinset hm]
  rcases merged_run_deletion_cost hk_pos hε0 hD_ge (Nat.cast_nonneg m) with ⟨hc_le_m, hc_gt_m⟩
  by_cases hlen_m : rs[r.1].length ≤ m
  · have hdel_ge_nat : k_m * D * m ≤ (blkFinset m I_r \ S_surv).card := by
      rw [hdel_eq, hIcard, hsurv_card]
      have : (k_m * D + 1) * m = k_m * D * m + m := by ring
      omega
    have htot_le : (MissFin ∩ I_r).card + (if r ∈ SpurRun then 1 else 0) ≤ k_m * D + 2 := by
      split_ifs <;> omega
    calc
      (((MissFin ∩ I_r).card + (if r ∈ SpurRun then 1 else 0) : ℕ) : ℝ) *
          (1 - ε / 2) * (m : ℝ)
        ≤ ((k_m * D + 2 : ℕ) : ℝ) * (1 - ε / 2) * (m : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by exact_mod_cast htot_le) (by linarith))
            (by positivity)
      _ ≤ ((k_m * D : ℕ) : ℝ) * (m : ℝ) := hc_le_m
      _ ≤ ((blkFinset m I_r \ S_surv).card : ℝ) := by exact_mod_cast hdel_ge_nat
  · have hSpur0 : r ∉ SpurRun := fun hsr ↦ hlen_m (Finset.mem_filter.mp hsr).2.2.1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hSpur0, add_zero]
    have hmod_card : (I_r.filter fun i ↦ i.1 % D = imin_r % D).card = k_m + 1 := by
      let S_nat := (Finset.Icc imin_r (imin_r + k_m * D)).filter fun v ↦ v % D = imin_r % D
      have htop : imin_r + k_m * D = imax_r := by rw [mul_comm]; omega
      have hbij : (I_r.filter fun i ↦ i.1 % D = imin_r % D) =
          S_nat.attach.image (fun x ↦ ⟨x.1, by
            have hv := (Finset.mem_Icc.mp (Finset.mem_filter.mp x.2).1).2
            exact lt_of_le_of_lt (htop ▸ hv) himax_lt⟩) := by
        ext i
        simp only [Finset.mem_filter, hI_def, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, S_nat, Finset.mem_Icc, htop]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨i.1, ⟨h1, h2⟩, Fin.ext rfl⟩,
          fun ⟨v, ⟨h1, h2⟩, heq⟩ ↦ heq ▸ ⟨h1, h2⟩⟩
      rw [hbij, Finset.card_image_of_injective _ (fun x₁ x₂ h ↦ Subtype.ext (Fin.mk.inj h)),
        Finset.card_attach, count_mod_eq_in_Icc hD]
    have hsurv_le : (S_surv ∩ blkFinset m I_r).card ≤ (k_m + 1) * m :=
      (Finset.card_le_card hsurv_mod).trans_eq
        ((card_blkFinset hm _).trans (congrArg (· * m) hmod_card))
    have hdel_ge_nat : k_m * (D - 1) * m ≤ (blkFinset m I_r \ S_surv).card := by
      rw [hdel_eq, hIcard]
      have hsub_eq : (k_m * D + 1) * m - (k_m + 1) * m = k_m * (D - 1) * m := by
        have hle : (k_m + 1) * m ≤ (k_m * D + 1) * m :=
          Nat.mul_le_mul_right m (by nlinarith)
        zify [hD, hle]; ring
      omega
    calc
      ((MissFin ∩ I_r).card : ℝ) * (1 - ε / 2) * (m : ℝ)
        ≤ ((k_m * D + 1 : ℕ) : ℝ) * (1 - ε / 2) * (m : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hMiss_le) (by linarith))
            (by positivity)
      _ ≤ ((k_m * (D - 1) : ℕ) : ℝ) * (m : ℝ) := hc_gt_m
      _ ≤ ((blkFinset m I_r \ S_surv).card : ℝ) := by exact_mod_cast hdel_ge_nat

private lemma header_runs_strict_partition {α : Type*} {D n m : ℕ} (hD : 1 ≤ D) (hm : 1 ≤ m)
    (w : Fin n → Fin m → α) {y : List (Fin D × α)} {φ : Fin y.length → Fin (n * m)}
    (hφ_mono : StrictMono φ) (hy_eq : y = List.ofFn (fun t ↦ headerConcatWord hD w (φ t))) :
    ∃ (imin imax : Fin (runsByKey Prod.fst y).length → ℕ),
      (∀ r, imin r ≤ imax r) ∧
      (∀ r, imax r < n) ∧
      (∀ r, imax r % D = imin r % D) ∧
      (∀ (r : Fin (runsByKey Prod.fst y).length) (j : ℕ)
        (hj : j < (runsByKey Prod.fst y)[r.1].length),
        ((φ ⟨((runsByKey Prod.fst y).take r.1).flatten.length + j, by
          have hp := prefix_flatten_add_le (runsByKey Prod.fst y) r.1 r.2
          rw [flatten_runsByKey] at hp; omega⟩).1 / m) % D = imin r % D) ∧
      (∀ (r : Fin (runsByKey Prod.fst y).length)
        (s : Fin (runsByKey Prod.fst y)[r.1].length),
        imin r ≤ (φ ⟨((runsByKey Prod.fst y).take r.1).flatten.length + s.1, by
          have hp := prefix_flatten_add_le (runsByKey Prod.fst y) r.1 r.2
          rw [flatten_runsByKey] at hp; omega⟩).1 / m ∧
        (φ ⟨((runsByKey Prod.fst y).take r.1).flatten.length + s.1, by
          have hp := prefix_flatten_add_le (runsByKey Prod.fst y) r.1 r.2
          rw [flatten_runsByKey] at hp; omega⟩).1 / m ≤ imax r) ∧
      (∀ {r₁ r₂ : Fin (runsByKey Prod.fst y).length}, r₁ < r₂ → imax r₁ < imin r₂) ∧
      (∀ r : Fin (runsByKey Prod.fst y).length,
        ((Finset.univ.image φ) ∩ blkFinset m
          (Finset.univ.filter fun i : Fin n ↦ imin r ≤ i.1 ∧ i.1 ≤ imax r)) =
          (Finset.univ.filter fun t : Fin y.length ↦
            ((runsByKey Prod.fst y).take r.1).flatten.length ≤ t.1 ∧
            t.1 ≤ ((runsByKey Prod.fst y).take r.1).flatten.length +
              (runsByKey Prod.fst y)[r.1].length - 1).image φ) := by
  let rs := runsByKey Prod.fst y
  let R := rs.length
  have hflat : rs.flatten = y := flatten_runsByKey Prod.fst y
  have hlen_pos : ∀ r : Fin R, 1 ≤ rs[r.1].length := fun r ↦
    List.length_pos_iff.mpr (ne_nil_of_mem_runsByKey Prod.fst (List.getElem_mem r.2))
  have ha_end_le : ∀ r : Fin R, (rs.take r.1).flatten.length + rs[r.1].length ≤ y.length :=
    fun r ↦ by have hp := prefix_flatten_add_le rs r.1 r.2; rwa [hflat] at hp
  have hab_le : ∀ r : Fin R,
      (rs.take r.1).flatten.length ≤ (rs.take r.1).flatten.length + rs[r.1].length - 1 :=
    fun r ↦ by have := hlen_pos r; omega
  have hb_lt : ∀ r : Fin R,
      (rs.take r.1).flatten.length + rs[r.1].length - 1 < y.length := fun r ↦ by
    have := hlen_pos r; have := ha_end_le r; omega
  let imin (r : Fin R) : ℕ :=
    (φ ⟨(rs.take r.1).flatten.length, lt_of_le_of_lt (hab_le r) (hb_lt r)⟩).1 / m
  let imax (r : Fin R) : ℕ :=
    (φ ⟨(rs.take r.1).flatten.length + rs[r.1].length - 1, hb_lt r⟩).1 / m
  have himin_le_imax : ∀ r : Fin R, imin r ≤ imax r := fun r ↦
    phi_div_le_of_le hφ_mono _ _ (hab_le r)
  have himax_lt_n : ∀ r : Fin R, imax r < n := fun r ↦
    Nat.div_lt_of_lt_mul (by linarith [(φ ⟨_, hb_lt r⟩).2])
  have hy_hdr : ∀ (t : ℕ) (ht : t < y.length),
      (y[t]'ht).1 = ⟨((φ ⟨t, ht⟩).1 / m) % D, Nat.mod_lt _ hD⟩ := fun t ht ↦ by
    rw [getElem_of_eq_ofFn hy_eq t ht, headerConcatWord_apply hD hm]
  have hrun_hdr_eq : ∀ (r : Fin R) (j : ℕ) (hj : j < rs[r.1].length),
      ((φ ⟨(rs.take r.1).flatten.length + j, by have := ha_end_le r; omega⟩).1 / m) % D =
        imin r % D := fun r j hj ↦ by
    have hget_j : rs[r.1][j] =
        y[(rs.take r.1).flatten.length + j]'(by have := ha_end_le r; omega) := by
      have hf := flatten_getElem_add rs r.1 r.2 j hj (by rw [hflat]; have := ha_end_le r; omega)
      symm; simpa [hflat] using hf
    have h0_lt : (rs.take r.1).flatten.length + 0 < y.length := by
      have := ha_end_le r; have := hlen_pos r; omega
    have hget_0 : rs[r.1][0]'(hlen_pos r) =
        y[(rs.take r.1).flatten.length + 0]'h0_lt := by
      have hf := flatten_getElem_add rs r.1 r.2 0 (hlen_pos r) (by rwa [hflat])
      symm; simpa [hflat] using hf
    have h1 := key_eq_of_mem_runsByKey Prod.fst (List.getElem_mem r.2)
      (List.getElem_mem hj) (List.getElem_mem (hlen_pos r))
    rw [hget_j, hget_0, hy_hdr, hy_hdr] at h1
    simpa [imin] using congrArg Fin.val h1
  have hstep : ∀ (k : ℕ) (hk : k + 1 < R),
      imax ⟨k, Nat.lt_of_succ_lt hk⟩ < imin ⟨k + 1, hk⟩ := fun k hk ↦ by
    let r₁ : Fin R := ⟨k, Nat.lt_of_succ_lt hk⟩
    let r₂ : Fin R := ⟨k + 1, hk⟩
    have hp := prefix_flatten_succ_eq rs k r₁.2
    have hl₁ : 1 ≤ rs[k].length := hlen_pos r₁
    have hl₂ : 1 ≤ rs[k + 1].length := hlen_pos r₂
    have ha₁ : (rs.take k).flatten.length + rs[k].length ≤ y.length := ha_end_le r₁
    have ha₂_le : (rs.take (k + 1)).flatten.length + rs[k + 1].length ≤ y.length := ha_end_le r₂
    have ha₂ : (rs.take (k + 1)).flatten.length =
        (rs.take k).flatten.length + rs[k].length - 1 + 1 := by omega
    have hle_div : imax r₁ ≤ imin r₂ := by
      dsimp only [imax, imin, r₁, r₂]
      exact phi_div_le_of_le hφ_mono _ _ (by omega)
    have hch := chain_rel_of_lt (isChain_runsByKey Prod.fst y) hk
    have hne_hdr := hch (rs[k][rs[k].length - 1]'(Nat.sub_lt hl₁ zero_lt_one))
      (List.getElem_mem _) (rs[k + 1][0]'hl₂) (List.getElem_mem _)
    have hg1 : rs[k][rs[k].length - 1]'(Nat.sub_lt hl₁ zero_lt_one) =
        y[(rs.take k).flatten.length + rs[k].length - 1]'(hb_lt r₁) := by
      have hf := flatten_getElem_add rs k r₁.2 (rs[k].length - 1)
        (Nat.sub_lt hl₁ zero_lt_one) (by rw [hflat]; omega)
      simp only [hflat] at hf
      convert hf.symm using 2
      omega
    have hg2 : rs[k + 1][0]'hl₂ =
        y[(rs.take (k + 1)).flatten.length]'(lt_of_le_of_lt (hab_le r₂) (hb_lt r₂)) := by
      have hf := flatten_getElem_add rs (k + 1) r₂.2 0 hl₂ (by rw [hflat]; omega)
      symm; simpa [hflat] using hf
    rw [hg1, hg2, hy_hdr, hy_hdr] at hne_hdr
    by_contra hnot_lt
    have heq_div : imax r₁ = imin r₂ := by
      dsimp only [r₁, r₂] at hle_div ⊢; omega
    exact hne_hdr (Fin.ext (congrArg (· % D) heq_div))
  have hstrict : ∀ {r₁ r₂ : Fin R}, r₁ < r₂ → imax r₁ < imin r₂ :=
    strict_step_trans himin_le_imax hstep
  have himax_mod : ∀ r : Fin R, imax r % D = imin r % D := fun r ↦ by
    have hj := hrun_hdr_eq r (rs[r.1].length - 1) (Nat.sub_lt (hlen_pos r) zero_lt_one)
    have hidx : (rs.take r.1).flatten.length + (rs[r.1].length - 1) =
        (rs.take r.1).flatten.length + rs[r.1].length - 1 := by
      have := hlen_pos r; omega
    have heq_fin : (⟨(rs.take r.1).flatten.length + (rs[r.1].length - 1),
        by have := ha_end_le r; have := hlen_pos r; omega⟩ : Fin y.length) =
        ⟨(rs.take r.1).flatten.length + rs[r.1].length - 1, hb_lt r⟩ := Fin.ext hidx
    rw [heq_fin] at hj
    exact hj
  refine ⟨imin, imax, himin_le_imax, himax_lt_n, himax_mod, hrun_hdr_eq,
    fun r s ↦ ⟨?_, ?_⟩, hstrict, ?_⟩
  · exact phi_div_le_of_le hφ_mono _ _ (Nat.le_add_right _ s.1)
  · exact phi_div_le_of_le hφ_mono _ _ (by have hs := s.2; dsimp only [rs] at *; omega)
  · intro r; ext idx
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
      blkFinset, Finset.mem_filter]
    refine ⟨?_, fun ⟨t, ⟨ha', hb'⟩, hidx⟩ ↦ hidx ▸
      ⟨⟨t, rfl⟩, phi_div_le_of_le hφ_mono _ _ ha', phi_div_le_of_le hφ_mono _ _ hb'⟩⟩
    rintro ⟨⟨t, rfl⟩, hlo, hhi⟩
    rcases cover_runsByKey_index Prod.fst y t with ⟨r', ha', hb'⟩
    have h1 : imin r' ≤ (φ t).1 / m :=
      phi_div_le_of_le (m := m) hφ_mono (lt_of_le_of_lt ha' t.2) t.2 ha'
    have h2 : (φ t).1 / m ≤ imax r' :=
      phi_div_le_of_le (m := m) hφ_mono t.2 (hb_lt r') hb'
    have hr_eq : r' = r := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd (hlo.trans h2) (not_le_of_gt (hstrict hlt))
      · exact absurd (h1.trans hhi) (not_le_of_gt (hstrict hgt))
    subst hr_eq; exact ⟨t, ⟨ha', hb'⟩, rfl⟩

private lemma disjoint_del_sum_le {n m T R : ℕ} {φ : Fin T → Fin (n * m)}
    (hφ_inj : Function.Injective φ) (Irun : Fin R → Finset (Fin n))
    (hIrun_disj : Pairwise fun r₁ r₂ : Fin R ↦ Disjoint (Irun r₁) (Irun r₂)) :
    (blkFinset m (Finset.univ \ Finset.univ.biUnion Irun) \ Finset.univ.image φ).card +
      (∑ r : Fin R, (blkFinset m (Irun r) \ Finset.univ.image φ).card) ≤ n * m - T := by
  let Uncov := Finset.univ \ Finset.univ.biUnion Irun
  let S_surv := Finset.univ.image φ
  change (blkFinset m Uncov \ S_surv).card +
    (∑ r : Fin R, (blkFinset m (Irun r) \ S_surv).card) ≤ n * m - T
  have hdisj_all : Disjoint (blkFinset m Uncov \ S_surv)
      (Finset.univ.biUnion fun r : Fin R ↦ blkFinset m (Irun r) \ S_surv) := by
    rw [Finset.disjoint_left]; intro idx h1 h2
    rcases Finset.mem_biUnion.mp h2 with ⟨r, _, hr2⟩
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2).2
      (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr2).1).2⟩)
  rw [← Finset.card_biUnion]
  · rw [← Finset.card_union_of_disjoint hdisj_all]
    have hsub_c : (blkFinset m Uncov \ S_surv) ∪
        (Finset.univ.biUnion fun r : Fin R ↦ blkFinset m (Irun r) \ S_surv) ⊆
        Finset.univ \ S_surv := fun idx hidx ↦ by
      rcases Finset.mem_union.mp hidx with h1 | h2
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp h1).2⟩
      · rcases Finset.mem_biUnion.mp h2 with ⟨r, _, hr2⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hr2).2⟩
    refine (Finset.card_le_card hsub_c).trans_eq ?_
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fin]
  · intro r₁ _ r₂ _ hne; refine Finset.disjoint_left.mpr fun idx h1 h2 ↦ ?_
    exact Finset.disjoint_left.mp (hIrun_disj hne)
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2

private lemma partition_finset_card {ι κ : Type*} [DecidableEq ι] [Fintype ι] [Fintype κ]
    (M : Finset ι) (Irun : κ → Finset ι)
    (hdisj : Pairwise fun r₁ r₂ : κ ↦ Disjoint (Irun r₁) (Irun r₂)) :
    M.card = (M ∩ (Finset.univ \ Finset.univ.biUnion Irun)).card +
      ∑ r : κ, (M ∩ Irun r).card := by
  have h1 : M = (M ∩ (Finset.univ \ Finset.univ.biUnion Irun)) ∪
      (M ∩ Finset.univ.biUnion Irun) := by
    rw [← Finset.inter_union_distrib_left,
      Finset.sdiff_union_of_subset (Finset.subset_univ _), Finset.inter_univ]
  conv_lhs => rw [h1]
  rw [Finset.card_union_of_disjoint
    (Finset.sdiff_disjoint.mono Finset.inter_subset_right Finset.inter_subset_right),
    Finset.inter_biUnion, Finset.card_biUnion (fun r₁ _ r₂ _ hne ↦
      (hdisj hne).mono Finset.inter_subset_right Finset.inter_subset_right)]

private lemma filter_Icc_eq_singleton {n a b : ℕ} (ha : a < n) (hab : a = b) :
    (Finset.univ.filter fun i : Fin n ↦ a ≤ i.1 ∧ i.1 ≤ b) = {⟨a, ha⟩} := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  refine ⟨fun ⟨h1, h2⟩ ↦ Fin.ext (le_antisymm (h2.trans hab.symm.le) h1), fun h ↦ ?_⟩
  rw [h]
  exact ⟨le_rfl, hab.le⟩

/-- **Header-Synchronization Missed-Plus-Spurious Accounting Bound**: if `D ≥ 8 / ε`, `0 < ε < 1`,
`1 ≤ m`, `Ein` is injective onto a `(1 - ε / 2)`-deletion code, and `y` is obtained from
`headerConcatWord hD (fun i ↦ Ein (i, c i))` by deleting at most a `1 - ε` fraction of symbols,
then `Missed + Spurious` for `L = headerConcatCandidates ⌈(ε / 2) * m⌉₊ Ein y` satisfies
`((|Missed| + |Spurious|) : ℝ) * (1 - ε / 2) * m ≤ (1 - ε) * (n * m)`. -/
theorem missed_add_spurious_headerConcatCandidates_le {α β : Type*} [DecidableEq α] [Fintype β]
    {D n m : ℕ} (hD : 1 ≤ D) (hm : 1 ≤ m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hD_ge : 8 / ε ≤ (D : ℝ))
    {Ein : Fin n × β → Fin m → α} (hEin : Function.Injective Ein)
    (hCin : IsFracDeletionCode (1 - ε / 2)
      ((Finset.univ.image Ein : Finset (Fin m → α)) : Set (Fin m → α)))
    (c : Fin n → β) {y : List (Fin D × α)}
    (hy : y ∈ fracDeletionOutputs (1 - ε) (headerConcatWord hD fun i ↦ Ein (i, c i))) :
    let L := headerConcatCandidates ⌈(ε / 2) * (m : ℝ)⌉₊ Ein y
    ((Set.ncard {i : Fin n | (i, c i) ∉ L} +
        Set.ncard {p ∈ L | p.2 ≠ c p.1} : ℕ) : ℝ) *
      (1 - ε / 2) * (m : ℝ) ≤ (1 - ε) * ((n * m : ℕ) : ℝ) := by
  classical
  rcases mem_fracDeletionOutputs_iff.mp hy with ⟨hy_sub, hy_len⟩
  obtain ⟨φ, hφ_mono, hy_eq⟩ := exists_strictMono_of_sublist_ofFn hy_sub
  obtain ⟨imin, imax, himin_le_imax, himax_lt_n, himax_mod, hrun_hdr_eq, hblk_in, hstrict,
      hsurv_in_Irun⟩ :=
    header_runs_strict_partition hD hm (fun i ↦ Ein (i, c i)) hφ_mono hy_eq
  let ℓ_min : ℕ := ⌈(ε / 2) * (m : ℝ)⌉₊
  let L := headerConcatCandidates ℓ_min Ein y
  let rs := runsByKey Prod.fst y
  let R := rs.length
  have hlen_pos : ∀ r : Fin R, 1 ≤ rs[r.1].length := fun r ↦
    List.length_pos_iff.mpr (ne_nil_of_mem_runsByKey Prod.fst (List.getElem_mem r.2))
  have ha_end_le : ∀ r : Fin R, (rs.take r.1).flatten.length + rs[r.1].length ≤ y.length :=
    fun r ↦ by have hp := prefix_flatten_add_le rs r.1 r.2; rwa [flatten_runsByKey] at hp
  have hab_le : ∀ r : Fin R,
      (rs.take r.1).flatten.length ≤ (rs.take r.1).flatten.length + rs[r.1].length - 1 :=
    fun r ↦ by have := hlen_pos r; omega
  have hb_lt : ∀ r : Fin R,
      (rs.take r.1).flatten.length + rs[r.1].length - 1 < y.length := fun r ↦ by
    have := hlen_pos r; have := ha_end_le r; omega
  let Irun (r : Fin R) : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n ↦ imin r ≤ i.1 ∧ i.1 ≤ imax r
  have hIrun_disj : Pairwise fun r₁ r₂ : Fin R ↦ Disjoint (Irun r₁) (Irun r₂) := by
    intro r₁ r₂ hne; refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
    rcases Finset.mem_filter.mp hi₁ with ⟨_, hlo₁, hhi₁⟩
    rcases Finset.mem_filter.mp hi₂ with ⟨_, hlo₂, hhi₂⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt <;>
      [have := hstrict hlt; have := hstrict hgt] <;> omega
  let S_surv : Finset (Fin (n * m)) := Finset.univ.image φ
  have hsurv_Irun_card : ∀ r : Fin R, (S_surv ∩ blkFinset m (Irun r)).card = rs[r.1].length :=
    fun r ↦ by
      change (Finset.univ.image φ ∩ blkFinset m (Irun r)).card = rs[r.1].length
      rw [hsurv_in_Irun r, Finset.card_image_of_injective _ hφ_mono.injective,
        fin_filter_Icc_card (hab_le r) (hb_lt r)]
      have := hlen_pos r; omega
  let Uncov : Finset (Fin n) := Finset.univ \ Finset.univ.biUnion Irun
  let MissFin : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i, c i) ∉ L
  let SpurRun := spurRunFinset ℓ_min Ein c rs
  have hrun_bound : ∀ r : Fin R,
      (((MissFin ∩ Irun r).card + (if r ∈ SpurRun then 1 else 0) : ℕ) : ℝ) *
        (1 - ε / 2) * (m : ℝ) ≤ ((blkFinset m (Irun r) \ S_surv).card : ℝ) := by
    intro r
    rcases eq_or_lt_of_le (himin_le_imax r) with hsingle | hmerged
    · have hi₀_lt : imin r < n := lt_of_le_of_lt (himin_le_imax r) (himax_lt_n r)
      have hI_eq : Irun r = {⟨imin r, hi₀_lt⟩} := filter_Icc_eq_singleton hi₀_lt hsingle
      refine single_run_deletion_bound hD hm hε1 hEin hCin c hφ_mono hy_eq MissFin
        (fun i ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i)))
        r (Irun r) ⟨imin r, hi₀_lt⟩ hI_eq (fun s ↦ ?_) _ ?_
      · rcases hblk_in r s with ⟨h1, h2⟩; exact le_antisymm (h2.trans hsingle.symm.le) h1
      · rw [Finset.card_sdiff, hsurv_Irun_card r, card_blkFinset hm,
          hI_eq, Finset.card_singleton, one_mul]
    · refine merged_run_deletion_bound hD hm hε0 hε1 hD_ge Ein c rs r (imin r) (imax r)
        hmerged (himax_lt_n r) (himax_mod r) (Irun r) rfl S_surv (hsurv_Irun_card r) ?_
        MissFin ℓ_min
      intro idx hidx
      change idx ∈ Finset.univ.image φ ∩ blkFinset m (Irun r) at hidx
      rw [hsurv_in_Irun r] at hidx
      rcases Finset.mem_image.mp hidx with ⟨t, ht_f, rfl⟩
      rcases Finset.mem_filter.mp ht_f with ⟨_, ha_t, hb_t⟩
      have hj_lt : t.1 - (rs.take r.1).flatten.length < rs[r.1].length := by
        have := hlen_pos r; dsimp only [rs] at *; omega
      have hmod_j := hrun_hdr_eq r (t.1 - (rs.take r.1).flatten.length) hj_lt
      rcases hblk_in r ⟨t.1 - (rs.take r.1).flatten.length, hj_lt⟩ with ⟨hlo_j, hhi_j⟩
      have heq_t :
          (φ ⟨((runsByKey Prod.fst y).take r.1).flatten.length +
            (t.1 - (rs.take r.1).flatten.length),
            by have := t.2; dsimp only [rs] at *; omega⟩).1 / m =
          (φ t).1 / m := congrArg (fun k ↦ (φ k).1 / m) (Fin.ext (by dsimp only [rs] at *; omega))
      rw [heq_t] at hmod_j hlo_j hhi_j
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo_j, hhi_j⟩, hmod_j⟩⟩
  have huncov_bound : ((MissFin ∩ Uncov).card : ℝ) * (1 - ε / 2) * (m : ℝ) ≤
      ((blkFinset m Uncov \ S_surv).card : ℝ) := by
    have hdisj_u : Disjoint (blkFinset m Uncov) S_surv := by
      rw [Finset.disjoint_right]; intro idx hS hB
      rcases Finset.mem_image.mp hS with ⟨t, _, rfl⟩
      rcases cover_runsByKey_index Prod.fst y t with ⟨r, ha', hb'⟩
      have hj_lt : t.1 - (rs.take r.1).flatten.length < rs[r.1].length := by
        have := hlen_pos r; dsimp only [rs] at *; omega
      rcases hblk_in r ⟨t.1 - (rs.take r.1).flatten.length, hj_lt⟩ with ⟨hlo_j, hhi_j⟩
      have heq_t :
          (φ ⟨((runsByKey Prod.fst y).take r.1).flatten.length +
            (t.1 - (rs.take r.1).flatten.length),
            by have := t.2; dsimp only [rs] at *; omega⟩).1 / m =
          (φ t).1 / m := congrArg (fun k ↦ (φ k).1 / m) (Fin.ext (by dsimp only [rs] at *; omega))
      rw [heq_t] at hlo_j hhi_j
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hB).2).2
        (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo_j, hhi_j⟩⟩)
    rw [Finset.sdiff_eq_self_of_disjoint hdisj_u, card_blkFinset hm, Nat.cast_mul]
    have hle_u : (MissFin ∩ Uncov).card ≤ Uncov.card :=
      Finset.card_le_card Finset.inter_subset_right
    calc
      ((MissFin ∩ Uncov).card : ℝ) * (1 - ε / 2) * (m : ℝ)
        ≤ (Uncov.card : ℝ) * 1 * (m : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (Nat.cast_le.mpr hle_u) (by linarith) (by linarith) (Nat.cast_nonneg _))
            (Nat.cast_nonneg _)
      _ = (Uncov.card : ℝ) * (m : ℝ) := by ring
  have hdel_sum_le := disjoint_del_sum_le hφ_mono.injective Irun hIrun_disj
  have hMiss_ncard : Set.ncard {i : Fin n | (i, c i) ∉ L} = MissFin.card := by
    have hcoe : ({i : Fin n | (i, c i) ∉ L} : Set (Fin n)) = (MissFin : Set (Fin n)) := by
      ext i; simp [MissFin]
    rw [hcoe, Set.ncard_coe_finset]
  have htotal_lhs : (Set.ncard {i : Fin n | (i, c i) ∉ L} +
      Set.ncard {p ∈ L | p.2 ≠ c p.1}) ≤
      (MissFin ∩ Uncov).card +
        ∑ r : Fin R, ((MissFin ∩ Irun r).card + (if r ∈ SpurRun then 1 else 0)) := by
    have hSpur : Set.ncard {p ∈ L | p.2 ≠ c p.1} ≤ SpurRun.card :=
      ncard_spurious_le_card_spurRunFinset ℓ_min hEin c y
    have hSpurSum : SpurRun.card = ∑ r : Fin R, (if r ∈ SpurRun then 1 else 0) := by
      simp [SpurRun]
    rw [hMiss_ncard, partition_finset_card MissFin Irun hIrun_disj,
      Finset.sum_add_distrib, ← hSpurSum]
    change (MissFin ∩ Uncov).card + ∑ r : Fin R, (MissFin ∩ Irun r).card +
        Set.ncard {p ∈ L | p.2 ≠ c p.1} ≤
      (MissFin ∩ Uncov).card + (∑ r : Fin R, (MissFin ∩ Irun r).card + SpurRun.card)
    omega
  have hsum_runs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin R))) fun r _ ↦ hrun_bound r
  simp only [← Finset.sum_mul] at hsum_runs
  have hdel_real_le : ((n * m - y.length : ℕ) : ℝ) ≤ (1 - ε) * ((n * m : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by simpa using hy_sub.length_le)]
    linarith
  calc
    ((Set.ncard {i : Fin n | (i, c i) ∉ L} +
        Set.ncard {p ∈ L | p.2 ≠ c p.1} : ℕ) : ℝ) * (1 - ε / 2) * (m : ℝ)
      ≤ (((MissFin ∩ Uncov).card +
          ∑ r : Fin R, ((MissFin ∩ Irun r).card + (if r ∈ SpurRun then 1 else 0)) : ℕ) : ℝ) *
          (1 - ε / 2) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by exact_mod_cast htotal_lhs) (by linarith))
          (by positivity)
    _ = ((MissFin ∩ Uncov).card : ℝ) * (1 - ε / 2) * (m : ℝ) +
          (∑ r : Fin R, (((MissFin ∩ Irun r).card + (if r ∈ SpurRun then 1 else 0) : ℕ) : ℝ)) *
            (1 - ε / 2) * (m : ℝ) := by push_cast; ring
    _ ≤ ((blkFinset m Uncov \ S_surv).card : ℝ) +
          (∑ r : Fin R, ((blkFinset m (Irun r) \ S_surv).card : ℝ)) :=
          add_le_add huncov_bound hsum_runs
    _ = (((blkFinset m Uncov \ S_surv).card +
          ∑ r : Fin R, (blkFinset m (Irun r) \ S_surv).card : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ((n * m - y.length : ℕ) : ℝ) := by exact_mod_cast hdel_sum_le
    _ ≤ (1 - ε) * ((n * m : ℕ) : ℝ) := hdel_real_le

/-- **Unique Decoding of Modulo-Header Concatenated Codes**: when `0 < ε < 1`, `8 / ε ≤ D`,
`1 ≤ n`, `1 ≤ m`, `k ≤ (ε / 2) * n`, `α_loc : Fin n → F` is injective, and `Ein` embeds `Fin n × F`
injectively into a `(1 - ε / 2)`-deletion code, `headerConcatDecode` uniquely recovers `some c`
from every received word `y` suffering at most a `1 - ε` fraction of deletions! -/
theorem headerConcatDecode_eq_some {α F : Type*} [DecidableEq α] [Field F] [Fintype F]
    {D n m k : ℕ} (hD : 1 ≤ D) (hn : 1 ≤ n) (hm : 1 ≤ m)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hD_ge : 8 / ε ≤ (D : ℝ))
    {α_loc : Fin n → F} (hα : Function.Injective α_loc)
    (hk_le : (k : ℝ) ≤ (ε / 2) * (n : ℝ))
    {Ein : Fin n × F → Fin m → α} (hEin : Function.Injective Ein)
    (hCin : IsFracDeletionCode (1 - ε / 2)
      ((Finset.univ.image Ein : Finset (Fin m → α)) : Set (Fin m → α)))
    {c : Fin n → F} (hc : c ∈ reedSolomonCode α_loc k) {y : List (Fin D × α)}
    (hy : y ∈ fracDeletionOutputs (1 - ε) (headerConcatWord hD fun i ↦ Ein (i, c i))) :
    headerConcatDecode α_loc k ⌈(ε / 2) * (m : ℝ)⌉₊ Ein y = some c := by
  set L := headerConcatCandidates ⌈(ε / 2) * (m : ℝ)⌉₊ Ein y
  have hms := missed_add_spurious_headerConcatCandidates_le hD hm hε0 hε1 hD_ge hEin hCin c hy
  dsimp only at hms
  have hm_pos : (0 : ℝ) < m := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have h1e2_pos : 0 < 1 - ε / 2 := by linarith
  have hgap : (1 - ε) * ((n * m : ℕ) : ℝ) < (1 - ε / 2) ^ 2 * (n : ℝ) * (m : ℝ) := by
    push_cast
    have hsq : 1 - ε < (1 - ε / 2) ^ 2 := by nlinarith [sq_pos_of_pos hε0]
    nlinarith [mul_lt_mul_of_pos_right hsq (mul_pos hn_pos hm_pos)]
  have hlt_n : ((Set.ncard {i : Fin n | (i, c i) ∉ L} +
      Set.ncard {p ∈ L | p.2 ≠ c p.1} : ℕ) : ℝ) < (1 - ε / 2) * (n : ℝ) := by
    have hlt_mul := lt_of_le_of_lt hms hgap
    have hpos_f : 0 < (1 - ε / 2) * (m : ℝ) := mul_pos h1e2_pos hm_pos
    nlinarith
  have hsum_lt_n : ((Set.ncard {i : Fin n | (i, c i) ∉ L} +
      Set.ncard {p ∈ L | p.2 ≠ c p.1} + k : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) := by
    have h1 : ((Set.ncard {i : Fin n | (i, c i) ∉ L} +
        Set.ncard {p ∈ L | p.2 ≠ c p.1} : ℕ) : ℝ) + (k : ℝ) < (n : ℝ) := by linarith
    push_cast at h1 ⊢; linarith
  have hsum_le_n : Set.ncard {i : Fin n | (i, c i) ∉ L} +
      Set.ncard {p ∈ L | p.2 ≠ c p.1} + k ≤ n := by
    have hlt_succ : Set.ncard {i : Fin n | (i, c i) ∉ L} +
        Set.ncard {p ∈ L | p.2 ≠ c p.1} + k < n + 1 := by exact_mod_cast hsum_lt_n
    omega
  have her_le := erasureCount_add_two_mul_errorCount_pruneIndexPairs_le (Set.toFinite L) c
  rw [headerConcatDecode_def]
  refine rsDecodeErrorsErasures_eq_some_of_mem hα hc ?_
  rw [Fintype.card_fin]
  dsimp only [L] at her_le hsum_le_n
  omega

/-- Modulo-header concatenated Reed–Solomon codes form `(1 - ε)`-fractional deletion codes. -/
theorem isFracDeletionCode_headerConcatFinset {α F : Type*} [DecidableEq α] [Field F] [Fintype F]
    {D n m k : ℕ} (hD : 1 ≤ D) (hn : 1 ≤ n) (hm : 1 ≤ m)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hD_ge : 8 / ε ≤ (D : ℝ))
    {α_loc : Fin n → F} (hα : Function.Injective α_loc)
    (hk_le : (k : ℝ) ≤ (ε / 2) * (n : ℝ))
    {Ein : Fin n × F → Fin m → α} (hEin : Function.Injective Ein)
    (hCin : IsFracDeletionCode (1 - ε / 2)
      ((Finset.univ.image Ein : Finset (Fin m → α)) : Set (Fin m → α)))
    (Cout : Finset (Fin n → F))
    (hCout : ∀ c ∈ Cout, c ∈ reedSolomonCode α_loc k) :
    IsFracDeletionCode (1 - ε)
      ((headerConcatFinset hD Cout Ein : Finset (Fin (n * m) → Fin D × α)) :
        Set (Fin (n * m) → Fin D × α)) := by
  classical
  rw [isFracDeletionCode_def]
  intro u₁ hu₁ u₂ hu₂ hne
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hu₁) with ⟨c₁, hc₁, rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hu₂) with ⟨c₂, hc₂, rfl⟩
  have hd₁ := headerConcatDecode_eq_some hD hn hm hε0 hε1 hD_ge hα hk_le hEin hCin
    (hCout c₁ hc₁) hy₁
  have hd₂ := headerConcatDecode_eq_some hD hn hm hε0 hε1 hD_ge hα hk_le hEin hCin
    (hCout c₂ hc₂) hy₂
  rw [hd₁] at hd₂
  exact hne (congrArg (fun c ↦ headerConcatWord hD fun i ↦ Ein (i, c i)) (Option.some.inj hd₂))

/-! ### End-to-End High-Noise `(1 - ε)`-Deletion Code Construction -/

private lemma exists_inner_highNoise_ein (F : Type*) [Fintype F] {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hq_ge : (⌈512 / ε ^ 3⌉₊ : ℝ) ≤ (Fintype.card F : ℝ)) :
    ∃ Ein : Fin (Fintype.card F) × F →
        Fin ⌈12 * Real.logb (⌈512 / ε ^ 3⌉₊ : ℝ) (Fintype.card F : ℝ) / ε⌉₊ →
        Fin ⌈512 / ε ^ 3⌉₊,
      1 ≤ ⌈12 * Real.logb (⌈512 / ε ^ 3⌉₊ : ℝ) (Fintype.card F : ℝ) / ε⌉₊ ∧
      Function.Injective Ein ∧
      IsFracDeletionCode (1 - ε / 2)
        ((Finset.univ.image Ein :
          Finset (Fin ⌈12 * Real.logb (⌈512 / ε ^ 3⌉₊ : ℝ) (Fintype.card F : ℝ) / ε⌉₊ →
            Fin ⌈512 / ε ^ 3⌉₊)) :
          Set (Fin ⌈12 * Real.logb (⌈512 / ε ^ 3⌉₊ : ℝ) (Fintype.card F : ℝ) / ε⌉₊ →
            Fin ⌈512 / ε ^ 3⌉₊)) := by
  classical
  set k_in : ℕ := ⌈512 / ε ^ 3⌉₊
  set q : ℕ := Fintype.card F
  set m : ℕ := ⌈12 * Real.logb (k_in : ℝ) (q : ℝ) / ε⌉₊
  have hk_ge512 : 512 ≤ k_in := by
    have h1 : (512 : ℝ) ≤ 512 / ε ^ 3 :=
      le_div_self (by norm_num) (by positivity) (by nlinarith [sq_nonneg ε])
    exact (Nat.ceil_mono h1).trans_eq' (by norm_num)
  have _ : NeZero k_in := ⟨by omega⟩
  have hk_gt1 : (1 : ℝ) < k_in := by
    have : (512 : ℝ) ≤ k_in := by exact_mod_cast hk_ge512
    linarith
  have hlogk_pos : 0 < Real.logb 2 (k_in : ℝ) :=
    Real.logb_pos (by norm_num) hk_gt1
  have hlogkq_ge1 : 1 ≤ Real.logb (k_in : ℝ) (q : ℝ) :=
    (Real.le_logb_iff_rpow_le hk_gt1 (lt_of_lt_of_le (by linarith) hq_ge)).mpr
      (by simpa using hq_ge)
  have hm : 1 ≤ m := Nat.ceil_pos.mpr (div_pos (by linarith) hε0)
  have hk_in_bound : 64 / (ε / 2) ^ (2 / (1 - (1 / 3 : ℝ))) ≤ (Fintype.card (Fin k_in) : ℝ) := by
    rw [Fintype.card_fin, show (2 : ℝ) / (1 - 1 / 3) = (3 : ℕ) by norm_num, Real.rpow_natCast,
      show 64 / (ε / 2) ^ 3 = 512 / ε ^ 3 by field_simp [hε0.ne']; ring]
    exact Nat.le_ceil _
  obtain ⟨hCin_ne, hCin_del, hCin_rate⟩ := exists_highNoise_fracDeletionCode_rate
    (α := Fin k_in) hm (ε := ε / 2) (θ := 1 / 3) (by linarith) (by linarith) le_rfl hk_in_bound
  set Cin := greedyFracDeletionCode ⌈(1 - (1 - ε / 2)) * (m : ℝ)⌉₊
    (Finset.univ : Finset (Fin m → Fin k_in))
  have hq2_le_Cin : Fintype.card (Fin q × F) ≤ Cin.card := by
    rw [Fintype.card_prod, Fintype.card_fin]
    have hm_ge : 12 * Real.logb (k_in : ℝ) (q : ℝ) / ε ≤ (m : ℝ) := Nat.le_ceil _
    have hlog_conv : Real.logb (k_in : ℝ) (q : ℝ) * Real.logb 2 (k_in : ℝ) =
        Real.logb 2 (q : ℝ) := by
      rw [Real.logb, Real.logb, Real.logb]
      have hlk_ne : Real.log (k_in : ℝ) ≠ 0 := (Real.log_pos hk_gt1).ne'
      have hl2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp [hlk_ne, hl2_ne]
    have hlogCin : 2 * Real.logb 2 (q : ℝ) ≤ Real.logb 2 (Cin.card : ℝ) := by
      rw [blockCodeRate_def, Fintype.card_fin] at hCin_rate
      have hden : 0 < (m : ℝ) * Real.logb 2 (k_in : ℝ) := mul_pos (by positivity) hlogk_pos
      have hm1 := (le_div_iff₀ hden).mp hCin_rate
      have hm2 : 2 * Real.logb 2 (q : ℝ) ≤
          (ε / 2 * (1 / 3)) * ((m : ℝ) * Real.logb 2 (k_in : ℝ)) := by
        calc
          2 * Real.logb 2 (q : ℝ)
            = (ε / 6) * (12 * Real.logb (k_in : ℝ) (q : ℝ) / ε) * Real.logb 2 (k_in : ℝ) := by
              rw [← hlog_conv]; field_simp [hε0.ne']; ring
          _ ≤ (ε / 2 * (1 / 3)) * ((m : ℝ) * Real.logb 2 (k_in : ℝ)) := by
              rw [show ε / 2 * (1 / 3) = ε / 6 by ring, mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hm_ge hlogk_pos.le) (by positivity)
      exact hm2.trans hm1
    have hCin_pos : (0 : ℝ) < Cin.card := Nat.cast_pos.mpr hCin_ne.card_pos
    have hq_pos : (0 : ℝ) < q := lt_of_lt_of_le (by linarith) hq_ge
    have hqq_pos : (0 : ℝ) < (q * q : ℕ) := by rw [Nat.cast_mul]; positivity
    have hpow_le : ((q * q : ℕ) : ℝ) ≤ (Cin.card : ℝ) := by
      rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hqq_pos,
        ← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hCin_pos]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      rw [Nat.cast_mul, Real.logb_mul hq_pos.ne' hq_pos.ne']
      linarith
    exact_mod_cast hpow_le
  have hcard_coe : Fintype.card (Fin q × F) ≤ Fintype.card Cin := by rwa [Fintype.card_coe]
  let embCin (p : Fin q × F) : Cin :=
    (Fintype.equivFin Cin).symm (Fin.castLE hcard_coe (Fintype.equivFin (Fin q × F) p))
  have hemb_inj : Function.Injective embCin :=
    (Fintype.equivFin Cin).symm.injective.comp
      ((Fin.strictMono_castLE hcard_coe).injective.comp (Fintype.equivFin (Fin q × F)).injective)
  refine ⟨fun p ↦ (embCin p).1, hm, fun p₁ p₂ h ↦ hemb_inj (Subtype.ext h), ?_⟩
  refine hCin_del.subset (Finset.coe_subset.mpr fun u hu ↦ ?_)
  rcases Finset.mem_image.mp hu with ⟨p, _, rfl⟩
  exact (embCin p).2

/-- **High-Noise Modulo-Header Deletion Code Theorem**: for every `0 < ε < 1 / 2` and every finite
field `F` of cardinality `q ≥ ⌈512 / ε ^ 3⌉₊`, setting `D = ⌈8 / ε⌉₊`, `k_in = ⌈512 / ε ^ 3⌉₊`, and
`m = ⌈12 * log_{k_in} q / ε⌉₊` yields a non-empty `(1 - ε)`-fractional deletion code over the
polynomial alphabet `Fin D × Fin k_in` (of size `D * k_in ≤ ⌈9216 / ε ^ 4⌉₊`) of block length
`q * m` and rate at least `ε ^ 2 / 128`, equipped with exact unique decoding via
`headerConcatDecode`. -/
theorem exists_highNoise_headerConcat_fracDeletionCode (F : Type*) [Field F] [Fintype F]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hq_ge : (⌈512 / ε ^ 3⌉₊ : ℝ) ≤ (Fintype.card F : ℝ)) :
    let D := ⌈8 / ε⌉₊
    let k_in := ⌈512 / ε ^ 3⌉₊
    let q := Fintype.card F
    let m := ⌈12 * Real.logb (k_in : ℝ) (q : ℝ) / ε⌉₊
    ∃ (hD : 1 ≤ D) (α_loc : Fin q → F)
      (Ein : Fin q × F → Fin m → Fin k_in) (Cout : Finset (Fin q → F)),
      let C := headerConcatFinset hD Cout Ein
      Function.Injective α_loc ∧
      (Cout : Set (Fin q → F)) ⊆ reedSolomonCode α_loc ⌊(ε / 2) * (q : ℝ)⌋₊ ∧
      C.Nonempty ∧
      D * k_in ≤ ⌈9216 / ε ^ 4⌉₊ ∧
      IsFracDeletionCode (1 - ε) (C : Set (Fin (q * m) → Fin D × Fin k_in)) ∧
      ε ^ 2 / 128 ≤ blockCodeRate C ∧
      ∀ c ∈ Cout, ∀ y ∈ fracDeletionOutputs (1 - ε) (headerConcatWord hD fun i ↦ Ein (i, c i)),
        headerConcatDecode α_loc ⌊(ε / 2) * (q : ℝ)⌋₊ ⌈(ε / 2) * (m : ℝ)⌉₊ Ein y = some c := by
  classical
  set D : ℕ := ⌈8 / ε⌉₊
  set k_in : ℕ := ⌈512 / ε ^ 3⌉₊
  set q : ℕ := Fintype.card F
  set m : ℕ := ⌈12 * Real.logb (k_in : ℝ) (q : ℝ) / ε⌉₊
  have hD : 1 ≤ D := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨Ein, hm, hEin_inj, hEin_del⟩ := exists_inner_highNoise_ein F hε0 hε1 hq_ge
  have hk_ge512 : 512 ≤ k_in := by
    have h1 : (512 : ℝ) ≤ 512 / ε ^ 3 :=
      le_div_self (by norm_num) (by positivity) (by nlinarith [sq_nonneg ε])
    exact (Nat.ceil_mono h1).trans_eq' (by norm_num)
  have hq_ge4 : 4 / ε ≤ (q : ℝ) := by
    refine le_trans ?_ ((Nat.le_ceil _).trans hq_ge)
    rw [div_le_div_iff₀ hε0 (by positivity)]
    nlinarith [sq_nonneg ε]
  have hq_pos_nat : 1 ≤ q := by
    have : (512 : ℝ) ≤ q := (by exact_mod_cast hk_ge512 : (512 : ℝ) ≤ k_in).trans hq_ge
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp (show (0 : ℝ) < q by linarith))
  let α_loc : Fin q → F := (Fintype.equivFin F).symm
  have hα_inj : Function.Injective α_loc := (Fintype.equivFin F).symm.injective
  set n' : ℕ := ⌊(ε / 2) * (q : ℝ)⌋₊
  have hn'_le_q : n' ≤ q := Nat.floor_le_of_le (by nlinarith)
  let _ : Fintype (Polynomial.degreeLT F n') :=
    Fintype.ofEquiv (Fin n' → F) (Polynomial.degreeLTEquiv F n').symm.toEquiv
  let rsMap := grsEvalLinearMap α_loc 1 n'
  have hrs_inj : Function.Injective rsMap :=
    injective_grsEvalLinearMap hα_inj 1 (by simpa [Fintype.card_fin] using hn'_le_q)
  let Cout : Finset (Fin q → F) := Finset.univ.image rsMap
  have hCout_card : Cout.card = q ^ n' := by
    rw [Finset.card_image_of_injective _ hrs_inj, Finset.card_univ,
      Fintype.card_congr (Polynomial.degreeLTEquiv F n').toEquiv,
      Fintype.card_fun, Fintype.card_fin]
  have hCout_mem : ∀ c ∈ Cout, c ∈ reedSolomonCode α_loc n' := fun c hc ↦ by
    rcases Finset.mem_image.mp hc with ⟨f, _, rfl⟩
    rw [reedSolomonCode_def, grsCode_def]; exact LinearMap.mem_range_self _ f
  have halph_le : D * k_in ≤ ⌈9216 / ε ^ 4⌉₊ := by
    have hD_ub : (D : ℝ) ≤ 9 / ε := by
      have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ 8 / ε)
      have h2 : 1 ≤ 1 / ε := (one_le_div hε0).mpr (by linarith)
      linarith [show 8 / ε + 1 / ε = 9 / ε by ring]
    have hk_ub : (k_in : ℝ) ≤ 513 / ε ^ 3 := by
      have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ 512 / ε ^ 3)
      have h2 : 1 ≤ 1 / ε ^ 3 :=
        (one_le_div (by positivity : 0 < ε ^ 3)).mpr (by nlinarith [sq_nonneg ε])
      linarith [show 512 / ε ^ 3 + 1 / ε ^ 3 = 513 / ε ^ 3 by ring]
    have hmul_ub : ((D * k_in : ℕ) : ℝ) ≤ 9216 / ε ^ 4 := by
      rw [Nat.cast_mul]
      calc
        (D : ℝ) * (k_in : ℝ) ≤ (9 / ε) * (513 / ε ^ 3) :=
          mul_le_mul hD_ub hk_ub (by positivity) (by positivity)
        _ = 4617 / ε ^ 4 := by field_simp [hε0.ne']; ring
        _ ≤ 9216 / ε ^ 4 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    exact_mod_cast hmul_ub.trans (Nat.le_ceil _)
  have hrate_ge : ε ^ 2 / 128 ≤ blockCodeRate (headerConcatFinset hD Cout Ein) := by
    rw [blockCodeRate_headerConcatFinset hD Cout hEin_inj, hCout_card, Fintype.card_fin]
    have hq_gt1 : (1 : ℝ) < q := by
      have : (512 : ℝ) ≤ q := (by exact_mod_cast hk_ge512 : (512 : ℝ) ≤ k_in).trans hq_ge
      linarith
    have hk_gt1 : (1 : ℝ) < k_in := by
      have : (512 : ℝ) ≤ k_in := by exact_mod_cast hk_ge512
      linarith
    have hlog_qn' : Real.logb 2 ((q ^ n' : ℕ) : ℝ) = (n' : ℝ) * Real.logb 2 (q : ℝ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, Real.logb_rpow_eq_mul_logb_of_pos (by linarith)]
    have hn'_ge : (ε / 4) * (q : ℝ) ≤ (n' : ℝ) := by
      have hfl : (ε / 2) * (q : ℝ) - 1 < (n' : ℝ) := Nat.sub_one_lt_floor _
      have h1 : 1 ≤ (ε / 4) * (q : ℝ) := by
        have := mul_le_mul_of_nonneg_left hq_ge4 (by positivity : 0 ≤ ε / 4)
        have heq : (ε / 4) * (4 / ε) = 1 := by field_simp [hε0.ne']
        linarith
      linarith
    have hlogkq_ge1 : 1 ≤ Real.logb (k_in : ℝ) (q : ℝ) :=
      (Real.le_logb_iff_rpow_le hk_gt1 (by linarith)).mpr (by simpa using hq_ge)
    have hm_ub : (m : ℝ) ≤ 16 * Real.logb (k_in : ℝ) (q : ℝ) / ε := by
      have h1 : (m : ℝ) < 12 * Real.logb (k_in : ℝ) (q : ℝ) / ε + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h2 : 1 ≤ 4 * Real.logb (k_in : ℝ) (q : ℝ) / ε := (one_le_div hε0).mpr (by linarith)
      linarith [show 12 * Real.logb (k_in : ℝ) (q : ℝ) / ε +
        4 * Real.logb (k_in : ℝ) (q : ℝ) / ε =
        16 * Real.logb (k_in : ℝ) (q : ℝ) / ε by ring]
    have hD_le_k : D ≤ k_in := Nat.ceil_mono (by
      rw [div_le_div_iff₀ hε0 (by positivity)]; nlinarith [sq_nonneg ε])
    have hlog_Dk_le : Real.logb 2 ((D * k_in : ℕ) : ℝ) ≤ 2 * Real.logb 2 (k_in : ℝ) := by
      have hDk_le_pow : ((D * k_in : ℕ) : ℝ) ≤ (k_in : ℝ) ^ (2 : ℕ) := by
        rw [Nat.cast_mul, sq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD_le_k) (by linarith)
      have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hDk_le_pow
      rwa [← Real.rpow_natCast, Real.logb_rpow_eq_mul_logb_of_pos (by linarith),
        Nat.cast_ofNat] at hle
    have hlog_conv : Real.logb (k_in : ℝ) (q : ℝ) * Real.logb 2 (k_in : ℝ) =
        Real.logb 2 (q : ℝ) := by
      rw [Real.logb, Real.logb, Real.logb]
      have hlk_ne : Real.log (k_in : ℝ) ≠ 0 := (Real.log_pos hk_gt1).ne'
      have hl2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp [hlk_ne, hl2_ne]
    have hden_ub : ((q * m : ℕ) : ℝ) * Real.logb 2 ((D * k_in : ℕ) : ℝ) ≤
        (32 / ε) * (q : ℝ) * Real.logb 2 (q : ℝ) := by
      rw [Nat.cast_mul]
      calc
        (q : ℝ) * (m : ℝ) * Real.logb 2 ((D * k_in : ℕ) : ℝ)
          ≤ (q : ℝ) * (16 * Real.logb (k_in : ℝ) (q : ℝ) / ε) * (2 * Real.logb 2 (k_in : ℝ)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hm_ub (by linarith)) hlog_Dk_le
              ?_ (by positivity)
            exact Real.logb_nonneg (by norm_num) (by
              have hpos_dk : 1 ≤ D * k_in := Nat.mul_pos hD (by omega)
              exact_mod_cast hpos_dk)
        _ = (32 / ε) * (q : ℝ) * (Real.logb (k_in : ℝ) (q : ℝ) * Real.logb 2 (k_in : ℝ)) := by ring
        _ = (32 / ε) * (q : ℝ) * Real.logb 2 (q : ℝ) := by rw [hlog_conv]
    have hden_pos : 0 < ((q * m : ℕ) : ℝ) * Real.logb 2 ((D * k_in : ℕ) : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (Nat.mul_pos hq_pos_nat hm))
        (Real.logb_pos (by norm_num) (by
          have hgt_dk : 1 < D * k_in := by nlinarith
          exact_mod_cast hgt_dk))
    have hlogq_pos : 0 < Real.logb 2 (q : ℝ) := Real.logb_pos (by norm_num) hq_gt1
    rw [hlog_qn', le_div_iff₀ hden_pos]
    calc
      ε ^ 2 / 128 * (((q * m : ℕ) : ℝ) * Real.logb 2 ((D * k_in : ℕ) : ℝ))
        ≤ ε ^ 2 / 128 * ((32 / ε) * (q : ℝ) * Real.logb 2 (q : ℝ)) :=
          mul_le_mul_of_nonneg_left hden_ub (by positivity)
      _ = ((ε / 4) * (q : ℝ)) * Real.logb 2 (q : ℝ) := by field_simp [hε0.ne']; ring
      _ ≤ (n' : ℝ) * Real.logb 2 (q : ℝ) := mul_le_mul_of_nonneg_right hn'_ge hlogq_pos.le
  have hC_ne : (headerConcatFinset hD Cout Ein).Nonempty := by
    refine Finset.Nonempty.image ?_ _
    rw [← Finset.card_pos, hCout_card]
    exact Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
  refine ⟨hD, α_loc, Ein, Cout, hα_inj, fun c hc ↦ hCout_mem c (Finset.mem_coe.mp hc),
    hC_ne, halph_le, ?_, hrate_ge, ?_⟩
  · exact isFracDeletionCode_headerConcatFinset hD hq_pos_nat hm hε0 (by linarith)
      (Nat.le_ceil _) hα_inj (Nat.floor_le (by positivity)) hEin_inj hEin_del Cout hCout_mem
  · intro c hc y hy
    exact headerConcatDecode_eq_some hD hq_pos_nat hm hε0 (by linarith)
      (Nat.le_ceil _) hα_inj (Nat.floor_le (by positivity)) hEin_inj hEin_del (hCout_mem c hc) hy

end TauCeti
