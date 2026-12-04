module

public import PaperLib.NumberTheory.IntegralLattice.LatticeCovering.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum

/-!
# Minimal Lattice Coverings of $\mathbb{Z}^2$

This module defines finite lattice coverings and minimal lattice coverings of $\mathbb{Z}^2$,
proves structural properties of minimal coverings (incomparability, irreducibility, properness of
all components when length $\ge 2$, prime-index rigidity, subcovering rigidity, and
witness-generator minimality), and establishes the existence of a minimal subcovering inside any
finite lattice covering.

## Main declarations

* `NumberTheory.LatticeCovering.IsLatticeCovering`: predicate stating that a finite family of
  finite-index subgroups of $\mathbb{Z}^2$ covers $\mathbb{Z}^2$.
* `NumberTheory.LatticeCovering.IsMinimalLatticeCovering`: predicate stating that no lattice in
  the covering can be replaced by a strictly smaller finite-index sublattice while preserving the
  covering property.
* `NumberTheory.LatticeCovering.eq_of_le_of_prime_index`: if a prime-index sublattice is
  contained in a proper sublattice of $\mathbb{Z}^2$, the two coincide.
* `NumberTheory.LatticeCovering.eq_of_le_of_isMinimalLatticeCovering`: a componentwise sublattice
  covering of a minimal lattice covering must coincide with it on every index.
* `NumberTheory.LatticeCovering.exists_minimalLatticeCovering`: every lattice covering of
  $\mathbb{Z}^2$ of length $k$ contains a minimal lattice covering of length $1 \le k' \le k$.
-/

@[expose] public section

namespace NumberTheory.LatticeCovering

open Matrix

/-- A finite family `(L i)_{i ∈ s}` of subgroups of $\mathbb{Z}^2$ is a lattice covering if each
`L i` has finite index in $\mathbb{Z}^2$ and every element of $\mathbb{Z}^2$ lies in `L i` for
some `i ∈ s`. -/
def IsLatticeCovering {ι : Type*} (s : Finset ι)
    (L : ι → AddSubgroup (Fin 2 → ℤ)) : Prop :=
  (∀ i ∈ s, (L i).FiniteIndex) ∧ ∀ x : Fin 2 → ℤ, ∃ i ∈ s, x ∈ L i

/-- A lattice covering `(L i)_{i ∈ s}` is minimal if no `L i` (`i ∈ s`) can be replaced by a
strictly smaller finite-index subgroup `M < L i` while still covering $\mathbb{Z}^2$. -/
def IsMinimalLatticeCovering {ι : Type*} (s : Finset ι)
    (L : ι → AddSubgroup (Fin 2 → ℤ)) : Prop :=
  IsLatticeCovering s L ∧
    ∀ i ∈ s, ∀ M : AddSubgroup (Fin 2 → ℤ), M.FiniteIndex → M < L i →
      ∀ L' : ι → AddSubgroup (Fin 2 → ℤ),
        L' i = M → (∀ j ∈ s, j ≠ i → L' j = L j) → ¬ IsLatticeCovering s L'

@[simp]
theorem isLatticeCovering_iff {ι : Type*} (s : Finset ι)
    (L : ι → AddSubgroup (Fin 2 → ℤ)) :
    IsLatticeCovering s L ↔
      (∀ i ∈ s, (L i).FiniteIndex) ∧ ∀ x : Fin 2 → ℤ, ∃ i ∈ s, x ∈ L i :=
  Iff.rfl

theorem IsLatticeCovering.finiteIndex {ι : Type*} {s : Finset ι}
    {L : ι → AddSubgroup (Fin 2 → ℤ)} (h : IsLatticeCovering s L) {i : ι} (hi : i ∈ s) :
    (L i).FiniteIndex :=
  h.1 i hi

theorem IsLatticeCovering.exists_mem {ι : Type*} {s : Finset ι}
    {L : ι → AddSubgroup (Fin 2 → ℤ)} (h : IsLatticeCovering s L) (x : Fin 2 → ℤ) :
    ∃ i ∈ s, x ∈ L i :=
  h.2 x

theorem IsLatticeCovering.nonempty {ι : Type*} {s : Finset ι}
    {L : ι → AddSubgroup (Fin 2 → ℤ)} (h : IsLatticeCovering s L) :
    s.Nonempty := by
  obtain ⟨i, hi, _⟩ := h.exists_mem 0
  exact ⟨i, hi⟩

theorem IsLatticeCovering.mono {ι : Type*} {s : Finset ι}
    {L L' : ι → AddSubgroup (Fin 2 → ℤ)} (h : IsLatticeCovering s L)
    (hfin : ∀ i ∈ s, (L' i).FiniteIndex) (hle : ∀ i ∈ s, L i ≤ L' i) :
    IsLatticeCovering s L' := by
  refine ⟨hfin, fun x ↦ ?_⟩
  obtain ⟨i, hi, hx⟩ := h.exists_mem x
  exact ⟨i, hi, hle i hi hx⟩

theorem IsLatticeCovering.equiv {ι ι' : Type*} {s : Finset ι} {s' : Finset ι'}
    {L : ι → AddSubgroup (Fin 2 → ℤ)} {L' : ι' → AddSubgroup (Fin 2 → ℤ)}
    (e : ι ≃ ι') (hs : s.map e.toEmbedding = s') (hL : ∀ i, L' (e i) = L i)
    (h : IsLatticeCovering s L) :
    IsLatticeCovering s' L' := by
  subst hs
  refine ⟨fun i' hi' ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hi'
    dsimp only [Equiv.coe_toEmbedding]
    rw [hL i]
    exact h.finiteIndex hi
  · obtain ⟨i, hi, hx⟩ := h.exists_mem x
    refine ⟨e i, Finset.mem_map_of_mem e.toEmbedding hi, ?_⟩
    rw [hL i]
    exact hx

theorem IsMinimalLatticeCovering.equiv {ι ι' : Type*} {s : Finset ι} {s' : Finset ι'}
    {L : ι → AddSubgroup (Fin 2 → ℤ)} {L' : ι' → AddSubgroup (Fin 2 → ℤ)}
    (e : ι ≃ ι') (hs : s.map e.toEmbedding = s') (hL : ∀ i, L' (e i) = L i)
    (h : IsMinimalLatticeCovering s L) :
    IsMinimalLatticeCovering s' L' := by
  subst hs
  refine ⟨h.1.equiv e rfl hL, fun i' hi' M hMfin hMlt K' hK'i hK'j hcov ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hi'
  dsimp only [Equiv.coe_toEmbedding] at hMlt hK'i hK'j
  rw [hL i] at hMlt
  refine h.2 i hi M hMfin hMlt (fun j ↦ K' (e j)) hK'i (fun j hj hji ↦ ?_) ?_
  · rw [hK'j (e j) (Finset.mem_map_of_mem e.toEmbedding hj) (e.injective.ne hji), hL j]
  · refine hcov.equiv e.symm ?_ (fun j' ↦ ?_)
    · ext j
      simp
    · simp

private lemma exists_strict_lt_finiteIndex (L : AddSubgroup (Fin 2 → ℤ)) [L.FiniteIndex] :
    ∃ M : AddSubgroup (Fin 2 → ℤ), M.FiniteIndex ∧ M < L := by
  obtain ⟨a, b, c, d, rfl, hidx⟩ := exists_spanCols_of_finiteIndex L
  have hdet : a * d - b * c ≠ 0 := by
    intro h0
    have hne : (spanCols a b c d).index ≠ 0 := AddSubgroup.FiniteIndex.index_ne_zero
    rw [← hidx, h0, Int.natAbs_zero] at hne
    exact hne rfl
  have hdet2 : (2 * a) * (2 * d) - (2 * b) * (2 * c) ≠ 0 := by
    have : (2 * a) * (2 * d) - (2 * b) * (2 * c) = 4 * (a * d - b * c) := by ring
    rw [this]
    exact mul_ne_zero (by norm_num) hdet
  refine ⟨spanCols (2 * a) (2 * b) (2 * c) (2 * d), finiteIndex_spanCols hdet2, ?_⟩
  rw [lt_iff_le_and_ne]
  refine ⟨?_, ?_⟩
  · intro v hv
    rw [mem_spanCols_iff] at hv ⊢
    rcases hv with ⟨x, y, rfl⟩
    refine ⟨2 * x, 2 * y, ?_⟩
    ext i
    fin_cases i <;> simp <;> ring
  · intro heq
    have h1 := index_spanCols hdet
    have h2 := index_spanCols hdet2
    rw [heq, h1] at h2
    have hmul : ((2 * a) * (2 * d) - (2 * b) * (2 * c)).natAbs =
        4 * (a * d - b * c).natAbs := by
      have : (2 * a) * (2 * d) - (2 * b) * (2 * c) = (4 : ℤ) * (a * d - b * c) := by ring
      rw [this, Int.natAbs_mul]
      norm_num
    rw [hmul] at h2
    have hpos : 0 < (a * d - b * c).natAbs := Int.natAbs_pos.mpr hdet
    omega

/-- In a minimal lattice covering, no component lattice is contained in another. -/
theorem IsMinimalLatticeCovering.not_le {ι : Type*} {s : Finset ι}
    {L : ι → AddSubgroup (Fin 2 → ℤ)} (h : IsMinimalLatticeCovering s L)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    ¬ (L i ≤ L j) := by
  classical
  intro hle
  have hfin_i : (L i).FiniteIndex := h.1.finiteIndex hi
  obtain ⟨M, hMfin, hMlt⟩ := @exists_strict_lt_finiteIndex (L i) hfin_i
  refine h.2 i hi M hMfin hMlt (Function.update L i M) (Function.update_self i M L)
    (fun k _ hki ↦ Function.update_of_ne hki M L) ⟨fun k hk ↦ ?_, fun x ↦ ?_⟩
  · by_cases hki : k = i
    · subst hki; simpa using hMfin
    · simpa [Function.update_of_ne hki] using h.1.finiteIndex hk
  · obtain ⟨k, hk, hx⟩ := h.1.exists_mem x
    by_cases hki : k = i
    · subst hki
      exact ⟨j, hj, by rw [Function.update_of_ne hij.symm]; exact hle hx⟩
    · exact ⟨k, hk, by rwa [Function.update_of_ne hki]⟩

/-- In a minimal lattice covering, removing any component breaks the covering property. -/
theorem IsMinimalLatticeCovering.not_covering_erase {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {L : ι → AddSubgroup (Fin 2 → ℤ)} (h : IsMinimalLatticeCovering s L)
    {i : ι} (hi : i ∈ s) :
    ¬ IsLatticeCovering (s.erase i) L := by
  intro hcov
  have hfin_i : (L i).FiniteIndex := h.1.finiteIndex hi
  obtain ⟨M, hMfin, hMlt⟩ := @exists_strict_lt_finiteIndex (L i) hfin_i
  refine h.2 i hi M hMfin hMlt (Function.update L i M) (Function.update_self i M L)
    (fun k _ hki ↦ Function.update_of_ne hki M L) ⟨fun k hk ↦ ?_, fun x ↦ ?_⟩
  · by_cases hki : k = i
    · subst hki; simpa using hMfin
    · simpa [Function.update_of_ne hki] using h.1.finiteIndex hk
  · obtain ⟨k, hk, hx⟩ := hcov.exists_mem x
    obtain ⟨hki, hks⟩ := Finset.mem_erase.mp hk
    exact ⟨k, hks, by rwa [Function.update_of_ne hki]⟩

/-- In a minimal lattice covering with at least two components, every component is a proper
sublattice of $\mathbb{Z}^2$. -/
theorem IsMinimalLatticeCovering.ne_top_of_one_lt_card {ι : Type*} {s : Finset ι}
    {L : ι → AddSubgroup (Fin 2 → ℤ)} (h : IsMinimalLatticeCovering s L)
    (hs : 1 < s.card) {i : ι} (hi : i ∈ s) :
    L i ≠ ⊤ := by
  intro htop
  obtain ⟨j, hj, hij⟩ := Finset.exists_mem_ne hs i
  exact h.not_le hj hi hij (htop ▸ le_top)

/-- If a sublattice $M$ of $\mathbb{Z}^2$ has prime index and $M \le L$ with $L \neq \top$, then
$M = L$. -/
theorem eq_of_le_of_prime_index {M L : AddSubgroup (Fin 2 → ℤ)}
    (hML : M ≤ L) (hp : Nat.Prime M.index) (hL : L ≠ ⊤) :
    M = L := by
  have hdvd : L.index ∣ M.index := AddSubgroup.index_dvd_of_le hML
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | heq
  · exact absurd (AddSubgroup.index_eq_one.mp h1) hL
  · let q : (Fin 2 → ℤ) ⧸ M →+ (Fin 2 → ℤ) ⧸ L :=
      QuotientAddGroup.lift M (QuotientAddGroup.mk' L)
        (fun x hx ↦ (QuotientAddGroup.eq_zero_iff x).mpr (hML hx))
    have hsurj : Function.Surjective q := fun y ↦
      QuotientAddGroup.induction_on y fun x ↦ ⟨QuotientAddGroup.mk x, rfl⟩
    have hfinM : Finite ((Fin 2 → ℤ) ⧸ M) :=
      Nat.finite_of_card_ne_zero (by rw [← AddSubgroup.index_eq_card]; exact hp.ne_zero)
    have hfinL : Finite ((Fin 2 → ℤ) ⧸ L) :=
      Nat.finite_of_card_ne_zero (by rw [← AddSubgroup.index_eq_card, heq]; exact hp.ne_zero)
    let _ := Fintype.ofFinite ((Fin 2 → ℤ) ⧸ M)
    let _ := Fintype.ofFinite ((Fin 2 → ℤ) ⧸ L)
    have hcard : Fintype.card ((Fin 2 → ℤ) ⧸ M) = Fintype.card ((Fin 2 → ℤ) ⧸ L) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        ← AddSubgroup.index_eq_card, ← AddSubgroup.index_eq_card, heq]
    have hinj : Function.Injective q :=
      (Fintype.bijective_iff_surjective_and_card q).mpr ⟨hsurj, hcard⟩ |>.1
    refine le_antisymm hML fun x hx ↦ ?_
    have hqx : q (QuotientAddGroup.mk x) = q 0 := by
      change (QuotientAddGroup.mk x : (Fin 2 → ℤ) ⧸ L) = 0
      exact (QuotientAddGroup.eq_zero_iff x).mpr hx
    exact (QuotientAddGroup.eq_zero_iff x).mp (hinj hqx)

/-- If `L` is a minimal lattice covering of $\mathbb{Z}^2$ and `M` is another lattice covering with
`M i ≤ L i` for every `i ∈ s`, then `M i = L i` for all `i ∈ s`. -/
theorem eq_of_le_of_isMinimalLatticeCovering {ι : Type*} {s : Finset ι}
    {L M : ι → AddSubgroup (Fin 2 → ℤ)}
    (hL : IsMinimalLatticeCovering s L) (hM : IsLatticeCovering s M)
    (hle : ∀ i ∈ s, M i ≤ L i) :
    ∀ i ∈ s, M i = L i := by
  classical
  intro i hi
  by_contra hne
  have hlt : M i < L i := lt_of_le_of_ne (hle i hi) hne
  refine hL.2 i hi (M i) (hM.finiteIndex hi) hlt (Function.update L i (M i))
    (Function.update_self i (M i) L) (fun j _ hj ↦ Function.update_of_ne hj (M i) L) ?_
  refine hM.mono (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · by_cases hji : j = i
    · subst hji; simpa using hM.finiteIndex hj
    · simpa [Function.update_of_ne hji] using hL.1.finiteIndex hj
  · by_cases hji : j = i
    · subst hji; simp
    · rw [Function.update_of_ne hji]
      exact hle j hj

/-- Criterion for a lattice covering to be minimal: if every `L i` (`i ∈ s`) is generated by
elements of `L i` that lie outside all `L j` (`j ∈ s \ {i}`), then the covering is minimal. -/
theorem isMinimalLatticeCovering_of_closure_diff {ι : Type*} {s : Finset ι}
    {L : ι → AddSubgroup (Fin 2 → ℤ)} (hcov : IsLatticeCovering s L)
    (hgen : ∀ i ∈ s,
      L i ≤ AddSubgroup.closure {x : Fin 2 → ℤ | x ∈ L i ∧ ∀ j ∈ s, j ≠ i → x ∉ L j}) :
    IsMinimalLatticeCovering s L := by
  refine ⟨hcov, fun i hi M _ hMlt L' hL'i hL'j hcov' ↦ ?_⟩
  have hsub : {x : Fin 2 → ℤ | x ∈ L i ∧ ∀ j ∈ s, j ≠ i → x ∉ L j} ⊆ (M : Set (Fin 2 → ℤ)) := by
    rintro x ⟨_, hxout⟩
    obtain ⟨j, hj, hxj⟩ := hcov'.exists_mem x
    by_cases hji : j = i
    · subst hji
      rwa [← hL'i]
    · rw [hL'j j hj hji] at hxj
      exact absurd hxj (hxout j hj hji)
  have hle : L i ≤ M := (hgen i hi).trans ((AddSubgroup.closure_le M).mpr hsub)
  exact hMlt.not_ge hle

/-! ### Existence of a minimal subcovering -/

private lemma exists_irreducible_subcovering {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (L : ι → AddSubgroup (Fin 2 → ℤ)) (h : IsLatticeCovering s L) :
    ∃ t ⊆ s, IsLatticeCovering t L ∧ ∀ i ∈ t, ¬ IsLatticeCovering (t.erase i) L := by
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hmin : ∀ i ∈ s, ¬ IsLatticeCovering (s.erase i) L
    · exact ⟨s, Finset.Subset.rfl, h, hmin⟩
    · push Not at hmin
      obtain ⟨i, hi, hcov_erase⟩ := hmin
      obtain ⟨t, hts, hcov_t, hmin_t⟩ := ih (s.erase i) (Finset.erase_ssubset hi) hcov_erase
      exact ⟨t, hts.trans (Finset.erase_subset i s), hcov_t, hmin_t⟩

private lemma finiteIndex_closure_diff {ι : Type*} [DecidableEq ι] (t : Finset ι)
    (M : ι → AddSubgroup (Fin 2 → ℤ)) (hcov : IsLatticeCovering t M)
    (i : ι) (hirr : ¬ IsLatticeCovering (t.erase i) M) :
    (AddSubgroup.closure {x : Fin 2 → ℤ | ∀ j ∈ t, j ≠ i → x ∉ M j}).FiniteIndex := by
  have hx0 : ∃ x₀ : Fin 2 → ℤ, ∀ j ∈ t, j ≠ i → x₀ ∉ M j := by
    by_contra hnot
    push Not at hnot
    refine hirr ⟨fun j hj ↦ hcov.finiteIndex (Finset.mem_of_mem_erase hj), fun x ↦ ?_⟩
    obtain ⟨j, hj, hji, hxj⟩ := hnot x
    exact ⟨j, Finset.mem_erase.mpr ⟨hji, hj⟩, hxj⟩
  obtain ⟨x₀, hx₀⟩ := hx0
  let K : AddSubgroup (Fin 2 → ℤ) := ⨅ j : {j // j ∈ t.erase i}, M j.1
  have hKfin : K.FiniteIndex := by
    refine AddSubgroup.finiteIndex_iInf fun j ↦ ?_
    exact hcov.finiteIndex (Finset.mem_of_mem_erase j.2)
  let m : ℕ := K.index
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hKfin.index_ne_zero
  have hm_mem : ∀ z : Fin 2 → ℤ, (m : ℤ) • z ∈ K := by
    intro z
    have hq : (m : ℤ) • (QuotientAddGroup.mk z : (Fin 2 → ℤ) ⧸ K) = 0 := by
      have : Finite ((Fin 2 → ℤ) ⧸ K) := AddSubgroup.finite_quotient_of_finiteIndex
      simp [m, AddSubgroup.index_eq_card]
    rwa [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff] at hq
  let N := AddSubgroup.closure {x : Fin 2 → ℤ | ∀ j ∈ t, j ≠ i → x ∉ M j}
  have hx₀N : x₀ ∈ N := AddSubgroup.subset_closure hx₀
  have hle : spanCols (m : ℤ) 0 0 (m : ℤ) ≤ N := by
    intro v hv
    rw [mem_spanCols_iff] at hv
    rcases hv with ⟨a, b, rfl⟩
    let z : Fin 2 → ℤ := ![a, b]
    have hv_eq : a • ![((m : ℤ)), 0] + b • ![0, (m : ℤ)] = (m : ℤ) • z := by
      ext r
      fin_cases r <;> simp [z] <;> ring
    rw [hv_eq]
    have hshift : x₀ + (m : ℤ) • z ∈ N := by
      refine AddSubgroup.subset_closure fun j hj hji hmem ↦ ?_
      have hmK : (m : ℤ) • z ∈ K := hm_mem z
      have hmM : (m : ℤ) • z ∈ M j :=
        AddSubgroup.mem_iInf.mp hmK ⟨j, Finset.mem_erase.mpr ⟨hji, hj⟩⟩
      exact hx₀ j hj hji (by simpa using (M j).sub_mem hmem hmM)
    simpa using N.sub_mem hshift hx₀N
  have hdet : (m : ℤ) * (m : ℤ) - 0 * 0 ≠ 0 := by
    have hm_ne : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm_pos.ne'
    simpa using mul_ne_zero hm_ne hm_ne
  have hfinSpan : (spanCols (m : ℤ) 0 0 (m : ℤ)).FiniteIndex := finiteIndex_spanCols hdet
  exact ⟨ne_zero_of_dvd_ne_zero hfinSpan.index_ne_zero (AddSubgroup.index_dvd_of_le hle)⟩

private lemma exists_minimal_on_subset {ι : Type*} [DecidableEq ι] (t s : Finset ι) (hst : s ⊆ t)
    (L : ι → AddSubgroup (Fin 2 → ℤ)) (hcov : IsLatticeCovering t L)
    (hirr : ∀ i ∈ t, ¬ IsLatticeCovering (t.erase i) L) :
    ∃ M : ι → AddSubgroup (Fin 2 → ℤ),
      IsLatticeCovering t M ∧ (∀ i ∈ t, M i ≤ L i) ∧
        (∀ i ∈ s, ∀ N : AddSubgroup (Fin 2 → ℤ), N.FiniteIndex → N < M i →
          ∀ M' : ι → AddSubgroup (Fin 2 → ℤ),
            M' i = N → (∀ j ∈ t, j ≠ i → M' j = M j) → ¬ IsLatticeCovering t M') := by
  induction s using Finset.induction with
  | empty =>
    exact ⟨L, hcov, fun _ _ ↦ le_rfl, fun i hi ↦ by simp at hi⟩
  | @insert i s hi_not_mem ih =>
    have hit : i ∈ t := hst (Finset.mem_insert_self i s)
    have hst' : s ⊆ t := (Finset.subset_insert i s).trans hst
    obtain ⟨M, hMcov, hMle, hMmin⟩ := ih hst'
    let U : Set (Fin 2 → ℤ) := {x : Fin 2 → ℤ | ∀ j ∈ t, j ≠ i → x ∉ M j}
    let Nᵢ : AddSubgroup (Fin 2 → ℤ) := AddSubgroup.closure U
    have hU_sub : U ⊆ (M i : Set (Fin 2 → ℤ)) := by
      intro x hxU
      obtain ⟨j, hj, hxj⟩ := hMcov.exists_mem x
      by_cases hji : j = i
      · subst hji; exact hxj
      · exact absurd hxj (hxU j hj hji)
    have hNle : Nᵢ ≤ M i := (AddSubgroup.closure_le (M i)).mpr hU_sub
    have hirrM : ¬ IsLatticeCovering (t.erase i) M := by
      intro hcov_er
      refine hirr i hit ⟨fun j hj ↦ hcov.finiteIndex (Finset.mem_of_mem_erase hj), fun x ↦ ?_⟩
      obtain ⟨j, hj, hxj⟩ := hcov_er.exists_mem x
      exact ⟨j, hj, hMle j (Finset.mem_of_mem_erase hj) hxj⟩
    have hNfin : Nᵢ.FiniteIndex := finiteIndex_closure_diff t M hMcov i hirrM
    let M' := Function.update M i Nᵢ
    have hM'cov : IsLatticeCovering t M' := by
      refine ⟨fun j hj ↦ ?_, fun x ↦ ?_⟩
      · by_cases hji : j = i
        · subst hji; simpa [M'] using hNfin
        · simpa [M', Function.update_of_ne hji] using hMcov.finiteIndex hj
      · by_cases hxU : x ∈ U
        · exact ⟨i, hit, by simpa [M'] using AddSubgroup.subset_closure hxU⟩
        · simp only [U, Set.mem_ofPred_eq, not_forall, not_not] at hxU
          obtain ⟨j, hj, hji, hxj⟩ := hxU
          exact ⟨j, hj, by simpa [M', Function.update_of_ne hji] using hxj⟩
    refine ⟨M', hM'cov, fun j hj ↦ ?_, fun j hj N hNfin' hNlt K' hK'j hK'k hcov'' ↦ ?_⟩
    · by_cases hji : j = i
      · subst hji; simpa [M'] using hNle.trans (hMle j hit)
      · simpa [M', Function.update_of_ne hji] using hMle j hj
    · rcases Finset.mem_insert.mp hj with rfl | hjs
      · have hsubN : U ⊆ (N : Set (Fin 2 → ℤ)) := by
          intro x hxU
          obtain ⟨k, hk, hxk⟩ := hcov''.exists_mem x
          by_cases hki : k = j
          · subst hki
            rwa [← hK'j]
          · rw [hK'k k hk hki] at hxk
            have hxk' : x ∈ M k := by
              simpa [M', Function.update_of_ne hki] using hxk
            exact absurd hxk' (hxU k hk hki)
        have hleN : Nᵢ ≤ N := (AddSubgroup.closure_le N).mpr hsubN
        have hMi : M' j = Nᵢ := by simp [M']
        rw [hMi] at hNlt
        exact hNlt.not_ge hleN
      · have hji : j ≠ i := fun h0 ↦ hi_not_mem (h0 ▸ hjs)
        have hNlt' : N < M j := by
          simpa [M', Function.update_of_ne hji] using hNlt
        refine hMmin j hjs N hNfin' hNlt' (Function.update M j N)
          (Function.update_self j N M) (fun k _ hkj ↦ Function.update_of_ne hkj N M) ?_
        refine hcov''.mono (fun k hk ↦ ?_) (fun k hk ↦ ?_)
        · by_cases hkj : k = j
          · subst hkj; simpa using hNfin'
          · simpa [Function.update_of_ne hkj] using hMcov.finiteIndex hk
        · by_cases hkj : k = j
          · subst hkj
            rw [hK'j, Function.update_self]
          · rw [hK'k k hk hkj, Function.update_of_ne hkj]
            by_cases hki : k = i
            · subst hki
              simpa [M'] using hNle
            · simp [M', Function.update_of_ne hki]

private lemma isMinimalLatticeCovering_of_bijOn {ι ι' : Type*} {s : Finset ι} {s' : Finset ι'}
    {L : ι → AddSubgroup (Fin 2 → ℤ)} (φ : ι' → ι)
    (hbij : Set.BijOn φ (s' : Set ι') (s : Set ι))
    (h : IsMinimalLatticeCovering s L) :
    IsMinimalLatticeCovering s' (fun i' ↦ L (φ i')) := by
  classical
  refine ⟨⟨fun i' hi' ↦ h.1.finiteIndex (hbij.mapsTo hi'), fun x ↦ ?_⟩,
    fun i' hi' M hMfin hMlt K' hK'i hK'j hcov ↦ ?_⟩
  · obtain ⟨i, hi, hx⟩ := h.1.exists_mem x
    obtain ⟨i', hi', rfl⟩ := hbij.surjOn hi
    exact ⟨i', hi', hx⟩
  · have hi : φ i' ∈ s := hbij.mapsTo hi'
    let M' : ι → AddSubgroup (Fin 2 → ℤ) := fun j ↦
      if hj : ∃ k' ∈ s', φ k' = j then K' hj.choose else L j
    have hM'phi : M' (φ i') = M := by
      dsimp only [M']
      split_ifs with hex
      · have hk' : hex.choose = i' :=
          hbij.injOn hex.choose_spec.1 hi' hex.choose_spec.2
        rw [hk', hK'i]
      · exact absurd ⟨i', hi', rfl⟩ hex
    have hM'ne : ∀ j ∈ s, j ≠ φ i' → M' j = L j := by
      intro j _ hne
      dsimp only [M']
      split_ifs with hex
      · have hk'ne : hex.choose ≠ i' := fun h0 ↦ hne (hex.choose_spec.2.symm.trans (congrArg φ h0))
        exact (hK'j hex.choose hex.choose_spec.1 hk'ne).trans (congrArg L hex.choose_spec.2)
      · rfl
    refine h.2 (φ i') hi M hMfin hMlt M' hM'phi hM'ne ⟨fun j hj ↦ ?_, fun x ↦ ?_⟩
    · by_cases hjeq : j = φ i'
      · subst hjeq; simpa [hM'phi] using hMfin
      · rw [hM'ne j hj hjeq]; exact h.1.finiteIndex hj
    · obtain ⟨k', hk', hxk⟩ := hcov.exists_mem x
      refine ⟨φ k', hbij.mapsTo hk', ?_⟩
      dsimp only [M']
      split_ifs with hex
      · have hm' : hex.choose = k' :=
          hbij.injOn hex.choose_spec.1 hk' hex.choose_spec.2
        rwa [hm']
      · exact absurd ⟨k', hk', rfl⟩ hex

/-- **Existence of a minimal subcovering.** Given any lattice covering `(L i)_{i ∈ s}` of
$\mathbb{Z}^2$, there exist an integer $1 \le k' \le \#s$, an injection $\phi : \mathrm{Fin}\ k'
\to \iota$ with range contained in `s`, and a minimal lattice covering `(L' r)_{r ∈ Fin k'}` such
that `L' r ≤ L (φ r)` for all `r`. -/
theorem exists_minimalLatticeCovering {ι : Type*} {s : Finset ι}
    {L : ι → AddSubgroup (Fin 2 → ℤ)} (h : IsLatticeCovering s L) :
    ∃ (k' : ℕ) (φ : Fin k' → ι) (L' : Fin k' → AddSubgroup (Fin 2 → ℤ)),
      1 ≤ k' ∧ k' ≤ s.card ∧ Function.Injective φ ∧ (∀ r, φ r ∈ s) ∧
      IsMinimalLatticeCovering Finset.univ L' ∧ ∀ r, L' r ≤ L (φ r) := by
  classical
  obtain ⟨t, hts, hcov_t, hirr⟩ := exists_irreducible_subcovering s L h
  obtain ⟨M, hMcov, hMle, hMmin⟩ := exists_minimal_on_subset t t Finset.Subset.rfl L hcov_t hirr
  let e : Fin t.card ≃ t := (Finset.equivFin t).symm
  let φ : Fin t.card → ι := fun r ↦ (e r).1
  have hinj : Function.Injective φ := Subtype.coe_injective.comp e.injective
  have hbij : Set.BijOn φ (Finset.univ : Finset (Fin t.card)) (t : Set ι) := by
    refine ⟨fun r _ ↦ (e r).2, fun r₁ _ r₂ _ h12 ↦ hinj h12, fun x hx ↦ ?_⟩
    exact ⟨e.symm ⟨x, hx⟩, Finset.mem_univ _, by simp [φ]⟩
  refine ⟨t.card, φ, fun r ↦ M (φ r), ?_, ?_, hinj, ?_, ?_, ?_⟩
  · exact Finset.card_pos.mpr hcov_t.nonempty
  · exact Finset.card_le_card hts
  · exact fun r ↦ hts (e r).2
  · exact isMinimalLatticeCovering_of_bijOn φ hbij ⟨hMcov, hMmin⟩
  · exact fun r ↦ hMle (e r).1 (e r).2

end NumberTheory.LatticeCovering
