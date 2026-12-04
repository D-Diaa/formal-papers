module

public import PaperLib.Combinatorics.CentralSet.CentralSetsTheorem

/-!
# Partition Regularity, Arithmetic Progressions, and Separations for C Sets

This module develops the principal combinatorial consequences of the algebraic characterization of
combinatorial $C$ sets and separates $C$ sets strictly from both $J$ sets and IP-sets, building on
`PaperLib.Combinatorics.CentralSet.CentralSetsTheorem`:

1. **Finite partition regularity (`Semigroup.IsCSet`, `AddSemigroup.IsCommCSet`)**: binary unions,
   indexed `Finset` unions, finite `Set` unions, and finite-coloring invariance.
2. **Infinite IP-configurations**: `Semigroup.IsCSet.exists_FP` and
   `AddSemigroup.IsCommCSet.exists_FS`.
3. **Arbitrarily long arithmetic progressions in `(ℕ+, +)`**:
   `AddSemigroup.exists_arithmeticProgression_of_isJSet_pnat` and
   `AddSemigroup.IsCommCSet.exists_arithmeticProgression_pnat`.
4. **Strict separations between IP-sets, $J$ sets, and $C$ sets**:
   - `AddSemigroup.powThreeSumsPNat` belongs to an additive idempotent ultrafilter on `ℕ+` yet
     contains no 3-term arithmetic progression (`AddSemigroup.not_three_ap_powThreeSums_pnat`), so
     it is neither a $J$ set nor a $C$ set.
   - `{ n : ℕ+ | Odd (n : ℕ) }` is a combinatorial $J$ set in `(ℕ+, +)`
     (`AddSemigroup.isJSet_odd_pnat`) that fails `AddSemigroup.IsCommCSet`
     (`AddSemigroup.not_isCommCSet_odd_pnat`).

## Main declarations

- `Semigroup.IsCSet.mem_or_mem_of_union`, `Semigroup.isCSet_union_iff`,
  `Semigroup.IsCSet.biUnion_finset`, `Semigroup.IsCSet.sUnion_finite`,
  `Semigroup.IsCSet.exists_isCSet_inter_of_finite_partition`: finite partition regularity of
  combinatorial $C$ sets.
- `AddSemigroup.IsCommCSet.mem_or_mem_of_union`, `AddSemigroup.isCommCSet_union_iff`,
  `AddSemigroup.IsCommCSet.biUnion_finset`, `AddSemigroup.IsCommCSet.sUnion_finite`,
  `AddSemigroup.IsCommCSet.exists_isCommCSet_inter_of_finite_partition`: finite partition
  regularity of `AddSemigroup.IsCommCSet`.
- `Semigroup.IsCSet.exists_FP`, `AddSemigroup.IsCommCSet.exists_FS`: infinite Hindman
  configurations in $C$ sets.
- `AddSemigroup.exists_arithmeticProgression_of_isJSet_pnat`,
  `AddSemigroup.IsCommCSet.exists_arithmeticProgression_pnat`: arbitrarily long arithmetic
  progressions in $(\mathbb{N}^+, +)$.
- `AddSemigroup.powThreeSumsPNat`, `AddSemigroup.powThreeSumsPNat_def`,
  `AddSemigroup.mem_powThreeSumsPNat_iff`, `AddSemigroup.exists_isIdempotent_add_powThreeSums_pnat`,
  `AddSemigroup.not_three_ap_powThreeSums_pnat`, `AddSemigroup.not_isJSet_powThreeSums_pnat`,
  `AddSemigroup.not_isCommCSet_powThreeSums_pnat`, `AddSemigroup.isJSet_odd_pnat`,
  `AddSemigroup.not_isCommCSet_odd_pnat`: strict separation witnesses.
-/

public section

open scoped PaperLib.UltrafilterSemigroup

/-! ### 1. Partition Regularity and Infinite IP-Configurations -/

namespace Semigroup

/-- Finite partition regularity of $C$ sets: if `A₁ ∪ A₂` is a $C$ set, then `A₁` or `A₂` is a
$C$ set. -/
theorem IsCSet.mem_or_mem_of_union {S : Type*} [Semigroup S] {A₁ A₂ : Set S}
    (h : IsCSet (A₁ ∪ A₂)) : IsCSet A₁ ∨ IsCSet A₂ := by
  by_cases hne : Nonempty S
  · obtain ⟨p, hpJ, hp_idem, hmem⟩ :=
      isCSet_iff_exists_isIdempotentElem_mem_jSetUltrafilters.mp h
    exact (Ultrafilter.union_mem_iff.mp hmem).elim
      (fun h₁ ↦ Or.inl (isCSet_iff_exists_isIdempotentElem_mem_jSetUltrafilters.mpr
        ⟨p, hpJ, hp_idem, h₁⟩))
      (fun h₂ ↦ Or.inr (isCSet_iff_exists_isIdempotentElem_mem_jSetUltrafilters.mpr
        ⟨p, hpJ, hp_idem, h₂⟩))
  · exact Or.inl ((isCSet_univ (S := S)).mono fun x _ ↦ (hne ⟨x⟩).elim)

/-- A binary union `A₁ ∪ A₂` is a $C$ set if and only if `A₁` is a $C$ set or `A₂` is a
$C$ set. -/
theorem isCSet_union_iff {S : Type*} [Semigroup S] {A₁ A₂ : Set S} :
    IsCSet (A₁ ∪ A₂) ↔ IsCSet A₁ ∨ IsCSet A₂ :=
  ⟨IsCSet.mem_or_mem_of_union,
    fun h ↦ h.elim (fun h₁ ↦ h₁.mono Set.subset_union_left)
      (fun h₂ ↦ h₂.mono Set.subset_union_right)⟩

/-- In a nonempty semigroup `S`, if a finite indexed union `⋃ i ∈ s, A i` is a $C$ set, then some
`A i` (`i ∈ s`) is a $C$ set. -/
theorem IsCSet.biUnion_finset {S : Type*} [Semigroup S] [Nonempty S] {ι : Type*}
    (s : Finset ι) (A : ι → Set S) (hU : IsCSet (⋃ i ∈ s, A i)) :
    ∃ i ∈ s, IsCSet (A i) := by
  obtain ⟨p, hpJ, hp_idem, hmem⟩ :=
    isCSet_iff_exists_isIdempotentElem_mem_jSetUltrafilters.mp hU
  obtain ⟨i, his, hip⟩ := (Ultrafilter.finite_biUnion_mem_iff s.finite_toSet).mp hmem
  exact ⟨i, his,
    isCSet_iff_exists_isIdempotentElem_mem_jSetUltrafilters.mpr ⟨p, hpJ, hp_idem, hip⟩⟩

/-- In a nonempty semigroup `S`, if the union of a finite family `𝒜` of subsets is a $C$ set,
then some `A ∈ 𝒜` is a $C$ set. -/
theorem IsCSet.sUnion_finite {S : Type*} [Semigroup S] [Nonempty S] {𝒜 : Set (Set S)}
    (h𝒜 : 𝒜.Finite) (hU : IsCSet (⋃₀ 𝒜)) : ∃ A ∈ 𝒜, IsCSet A := by
  obtain ⟨p, hpJ, hp_idem, hmem⟩ :=
    isCSet_iff_exists_isIdempotentElem_mem_jSetUltrafilters.mp hU
  obtain ⟨A, hA𝒜, hAp⟩ := (Ultrafilter.finite_sUnion_mem_iff h𝒜).mp hmem
  exact ⟨A, hA𝒜,
    isCSet_iff_exists_isIdempotentElem_mem_jSetUltrafilters.mpr ⟨p, hpJ, hp_idem, hAp⟩⟩

/-- Partition regularity of $C$ sets under finite colorings of a nonempty semigroup `S`. -/
theorem IsCSet.exists_isCSet_inter_of_finite_partition {S : Type*} [Semigroup S] [Nonempty S]
    {A : Set S} (hA : IsCSet A) {ι : Type*} [Finite ι] (f : S → ι) :
    ∃ i : ι, IsCSet (A ∩ { x : S | f x = i }) := by
  have hcov : A ⊆ ⋃₀ Set.range fun i : ι ↦ A ∩ { x : S | f x = i } :=
    fun x hx ↦ ⟨A ∩ { y : S | f y = f x }, ⟨f x, rfl⟩, hx, rfl⟩
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := IsCSet.sUnion_finite (Set.finite_range _) (hA.mono hcov)
  exact ⟨i, hi⟩

/-- Every $C$ set in a nonempty semigroup `S` contains an infinite FP-set (`Hindman.FP`). -/
theorem IsCSet.exists_FP {S : Type*} [Semigroup S] [Nonempty S] {A : Set S} (hA : IsCSet A) :
    ∃ a : Stream' S, ∀ m, Hindman.FP a m → m ∈ A :=
  let ⟨p, _, hp_idem, hAp⟩ := isCSet_iff_exists_isIdempotentElem_mem_jSetUltrafilters.mp hA
  Hindman.exists_FP_of_large p hp_idem.eq A hAp

end Semigroup

namespace AddSemigroup

/-- Finite partition regularity of `AddSemigroup.IsCommCSet` under binary unions. -/
theorem IsCommCSet.mem_or_mem_of_union {S : Type*} [AddCommSemigroup S] {A₁ A₂ : Set S}
    (h : IsCommCSet (A₁ ∪ A₂)) : IsCommCSet A₁ ∨ IsCommCSet A₂ := by
  rw [isCommCSet_iff_isCSet] at h
  have hpre : Multiplicative.toAdd ⁻¹' (A₁ ∪ A₂) =
      (Multiplicative.toAdd ⁻¹' A₁) ∪ (Multiplicative.toAdd ⁻¹' A₂) := rfl
  exact (Semigroup.IsCSet.mem_or_mem_of_union (hpre ▸ h)).imp
    isCommCSet_iff_isCSet.mpr isCommCSet_iff_isCSet.mpr

/-- A binary union `A₁ ∪ A₂` satisfies `IsCommCSet` if and only if `A₁` or `A₂` satisfies
`IsCommCSet`. -/
theorem isCommCSet_union_iff {S : Type*} [AddCommSemigroup S] {A₁ A₂ : Set S} :
    IsCommCSet (A₁ ∪ A₂) ↔ IsCommCSet A₁ ∨ IsCommCSet A₂ :=
  ⟨IsCommCSet.mem_or_mem_of_union,
    fun h ↦ h.elim (fun h₁ ↦ h₁.mono Set.subset_union_left)
      (fun h₂ ↦ h₂.mono Set.subset_union_right)⟩

/-- In a nonempty commutative additive semigroup `S`, if `⋃ i ∈ s, A i` satisfies `IsCommCSet`,
then some `A i` (`i ∈ s`) satisfies `IsCommCSet`. -/
theorem IsCommCSet.biUnion_finset {S : Type*} [AddCommSemigroup S] [Nonempty S] {ι : Type*}
    (s : Finset ι) (A : ι → Set S) (hU : IsCommCSet (⋃ i ∈ s, A i)) :
    ∃ i ∈ s, IsCommCSet (A i) := by
  have _ : Nonempty (Multiplicative S) := ‹Nonempty S›.map Multiplicative.ofAdd
  rw [isCommCSet_iff_isCSet] at hU
  have hpre : Multiplicative.toAdd ⁻¹' (⋃ i ∈ s, A i) =
      ⋃ i ∈ s, (Multiplicative.toAdd ⁻¹' A i) := by ext x; simp
  obtain ⟨i, his, hi⟩ :=
    Semigroup.IsCSet.biUnion_finset s (fun i ↦ Multiplicative.toAdd ⁻¹' A i) (hpre ▸ hU)
  exact ⟨i, his, isCommCSet_iff_isCSet.mpr hi⟩

/-- In a nonempty commutative additive semigroup `S`, if a finite union `⋃₀ 𝒜` satisfies
`IsCommCSet`, then some `A ∈ 𝒜` satisfies `IsCommCSet`. -/
theorem IsCommCSet.sUnion_finite {S : Type*} [AddCommSemigroup S] [Nonempty S]
    {𝒜 : Set (Set S)} (h𝒜 : 𝒜.Finite) (hU : IsCommCSet (⋃₀ 𝒜)) :
    ∃ A ∈ 𝒜, IsCommCSet A := by
  have _ : Nonempty (Multiplicative S) := ‹Nonempty S›.map Multiplicative.ofAdd
  rw [isCommCSet_iff_isCSet] at hU
  have hpre : Multiplicative.toAdd ⁻¹' ⋃₀ 𝒜 = ⋃₀ ((Set.preimage Multiplicative.toAdd) '' 𝒜) := by
    ext x; simp
  obtain ⟨_, ⟨A, hA𝒜, rfl⟩, hA⟩ :=
    Semigroup.IsCSet.sUnion_finite (h𝒜.image _) (hpre ▸ hU)
  exact ⟨A, hA𝒜, isCommCSet_iff_isCSet.mpr hA⟩

/-- Partition regularity of `AddSemigroup.IsCommCSet` under finite colorings. -/
theorem IsCommCSet.exists_isCommCSet_inter_of_finite_partition {S : Type*} [AddCommSemigroup S]
    [Nonempty S] {A : Set S} (hA : IsCommCSet A) {ι : Type*} [Finite ι] (f : S → ι) :
    ∃ i : ι, IsCommCSet (A ∩ { x : S | f x = i }) := by
  have hcov : A ⊆ ⋃₀ Set.range fun i : ι ↦ A ∩ { x : S | f x = i } :=
    fun x hx ↦ ⟨A ∩ { y : S | f y = f x }, ⟨f x, rfl⟩, hx, rfl⟩
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := IsCommCSet.sUnion_finite (Set.finite_range _) (hA.mono hcov)
  exact ⟨i, hi⟩

/-- Every `AddSemigroup.IsCommCSet` in a nonempty commutative additive semigroup `S` contains an
infinite FS-set (`Hindman.FS`). -/
theorem IsCommCSet.exists_FS {S : Type*} [AddCommSemigroup S] [Nonempty S] {A : Set S}
    (hA : IsCommCSet A) : ∃ a : Stream' S, ∀ m, Hindman.FS a m → m ∈ A :=
  let ⟨p, hp_idem, _, hAp⟩ := isCommCSet_iff_exists_isIdempotent_add_jSet.mp hA
  Hindman.exists_FS_of_large p hp_idem A hAp

/-! ### 2. Arithmetic Progressions and Strict Separation Witnesses on `(ℕ+, +)` -/

/-- Every $J$ set in `(ℕ+, +)` contains arbitrarily long arithmetic progressions
`{ c + r * d | 1 ≤ r ≤ L }`. -/
theorem exists_arithmeticProgression_of_isJSet_pnat {B : Set ℕ+}
    (hB : Semigroup.IsJSet (Multiplicative.toAdd ⁻¹' B : Set (Multiplicative ℕ+))) (L : ℕ+) :
    ∃ c d : ℕ+, ∀ r : ℕ+, r ≤ L → c + r * d ∈ B := by
  classical
  let fconst : ℕ+ → (ℕ+ → Multiplicative ℕ+) := fun r _ ↦ Multiplicative.ofAdd r
  let F : Semigroup.NonemptyFinset (ℕ+ → Multiplicative ℕ+) :=
    ⟨(Finset.Icc (1 : ℕ) (L : ℕ)).image
      (fun r ↦ if hr : 0 < r then fconst ⟨r, hr⟩ else fconst 1), ?_⟩
  · obtain ⟨m, a, t, hF⟩ := Semigroup.isJSet_iff.mp hB F
    let hlen : ((m + 1 : ℕ+) : ℕ) = (m : ℕ) + 1 := PNat.add_coe m 1
    let c : ℕ+ := finSum (m + 1) (fun i ↦ (a (i.cast hlen)).toAdd)
    refine ⟨c, m, fun r hr ↦ ?_⟩
    have hr1 : 1 ≤ (r : ℕ) := r.pos
    have hrL : (r : ℕ) ≤ (L : ℕ) := hr
    have hfr : fconst r ∈ (F : Finset (ℕ+ → Multiplicative ℕ+)) := by
      refine Finset.mem_image.mpr ⟨(r : ℕ), Finset.mem_Icc.mpr ⟨hr1, hrL⟩, ?_⟩
      exact dite_eq_left r.pos
    have hmem := hF (fconst r) hfr
    rw [Set.mem_preimage, Semigroup.toAdd_combinatorialWord] at hmem
    have hsum : t.toNonemptyFinset.sum (fun x ↦ (fconst r x).toAdd) = r * m := by
      rw [← finSum_increasingTuple t (fun x ↦ (fconst r x).toAdd)]
      apply PNat.coe_injective
      have hfin : ∀ n : ℕ+, ((finSum n (fun _ : Fin (n : ℕ) ↦ r) : ℕ+) : ℕ) =
          (n : ℕ) * (r : ℕ) := by
        intro n
        induction n using PNat.recOn with
        | one => rw [finSum_one, PNat.one_coe, one_mul]
        | succ n ih =>
          rw [finSum_succ, PNat.add_coe, ih, PNat.add_coe, PNat.one_coe, add_mul, one_mul,
            add_comm (r : ℕ)]
      exact (hfin m).trans ((mul_comm _ _).trans (PNat.mul_coe r m).symm)
    simpa [c, hsum] using hmem
  · exact (Finset.nonempty_Icc.mpr L.pos).image _

/-- Every `AddSemigroup.IsCommCSet` in `(ℕ+, +)` contains arbitrarily long arithmetic
progressions. -/
theorem IsCommCSet.exists_arithmeticProgression_pnat {A : Set ℕ+} (hA : IsCommCSet A)
    (L : ℕ+) : ∃ c d : ℕ+, ∀ r : ℕ+, r ≤ L → c + r * d ∈ A :=
  exists_arithmeticProgression_of_isJSet_pnat (isCommCSet_iff_isCSet.mp hA).isJSet L

/-- Finite sums of distinct powers of `3` in `ℕ+`: `powThreeSumsPNat`. -/
def powThreeSumsPNat : Set ℕ+ :=
  { x : ℕ+ | ∃ F : Finset ℕ, F.Nonempty ∧ (x : ℕ) = ∑ n ∈ F, 3 ^ n }

theorem powThreeSumsPNat_def :
    powThreeSumsPNat =
      { x : ℕ+ | ∃ F : Finset ℕ, F.Nonempty ∧ (x : ℕ) = ∑ n ∈ F, 3 ^ n } := by rfl

@[simp]
theorem mem_powThreeSumsPNat_iff {x : ℕ+} :
    x ∈ powThreeSumsPNat ↔ ∃ F : Finset ℕ, F.Nonempty ∧ (x : ℕ) = ∑ n ∈ F, 3 ^ n := by rfl

/-- `powThreeSumsPNat` belongs to an additive idempotent ultrafilter on `ℕ+`. -/
theorem exists_isIdempotent_add_powThreeSums_pnat :
    ∃ p : Ultrafilter ℕ+, p + p = p ∧ powThreeSumsPNat ∈ p := by
  let a : Stream' ℕ+ := fun n ↦ ⟨3 ^ n, pow_pos (by decide : 0 < 3) n⟩
  obtain ⟨p, hp_idem, hpFS⟩ := Hindman.exists_idempotent_ultrafilter_le_FS a
  refine ⟨p, hp_idem, Filter.mem_of_superset hpFS fun x hx ↦ ?_⟩
  have hfs_sub : ∀ (b : Stream' ℕ+) {y : ℕ+}, Hindman.FS b y →
      ∃ F : Finset ℕ, F.Nonempty ∧ (y : ℕ) = ∑ n ∈ F, (b n : ℕ) := by
    intro b y hy
    induction hy with
    | head b => exact ⟨{0}, Finset.singleton_nonempty 0, by rw [Finset.sum_singleton]; rfl⟩
    | of_tail b m h ih =>
      obtain ⟨F, hFne, hFm⟩ := ih
      refine ⟨F.image (· + 1), hFne.image _, ?_⟩
      rw [hFm, Finset.sum_image (fun _ _ _ _ hij ↦ Nat.succ_injective hij)]
      rfl
    | cons b m h ih =>
      obtain ⟨F, hFne, hFm⟩ := ih
      have h0 : 0 ∉ F.image (· + 1) := by simp
      refine ⟨insert 0 (F.image (· + 1)), Finset.insert_nonempty _ _, ?_⟩
      rw [PNat.add_coe, hFm, Finset.sum_insert h0,
        Finset.sum_image (fun _ _ _ _ hij ↦ Nat.succ_injective hij)]
      rfl
  obtain ⟨F, hFne, hFx⟩ := hfs_sub a hx
  exact ⟨F, hFne, by simpa [a] using hFx⟩

private lemma two_mul_sum_pow3_lt {s : Finset ℕ} {k : ℕ} (hk : ∀ n ∈ s, n < k) :
    2 * ∑ n ∈ s, 3 ^ n ≤ 3 ^ k - 1 := by
  induction k generalizing s with
  | zero =>
    have hs : s = ∅ := Finset.eq_empty_of_forall_notMem fun n hn ↦ by have := hk n hn; omega
    subst hs; simp
  | succ k ih =>
    have hksub : ∑ n ∈ s, 3 ^ n ≤ ∑ n ∈ s.erase k, 3 ^ n + 3 ^ k := by
      by_cases hmem : k ∈ s
      · rw [← Finset.add_sum_erase s _ hmem]; omega
      · rw [Finset.erase_eq_of_notMem hmem]; exact Nat.le_add_right _ _
    have hs' : ∀ n ∈ s.erase k, n < k := fun n hn ↦ by
      have h1 := hk n (Finset.mem_of_mem_erase hn)
      have h2 := Finset.ne_of_mem_erase hn
      omega
    have hlt := ih hs'
    have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
    have hposk : 1 ≤ 3 ^ k := pow_pos (by decide : 0 < 3) k
    omega

private lemma twice_sum_pow3_div_mod3 (F : Finset ℕ) (k : ℕ) :
    (2 * ∑ n ∈ F, 3 ^ n) / 3 ^ k % 3 = if k ∈ F then 2 else 0 := by
  classical
  let sLow := F.filter (· < k)
  let sHigh := F.filter (k < ·)
  have hhigh : ∑ n ∈ sHigh, 3 ^ n = 3 ^ (k + 1) * ∑ n ∈ sHigh, 3 ^ (n - (k + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hlt : k + 1 ≤ n := (Finset.mem_filter.mp hn).2
    rw [← pow_add]; congr 1; omega
  have hlow_2le : 2 * ∑ n ∈ sLow, 3 ^ n ≤ 3 ^ k - 1 :=
    two_mul_sum_pow3_lt fun n hn ↦ (Finset.mem_filter.mp hn).2
  have hlow_2lt : 2 * ∑ n ∈ sLow, 3 ^ n < 3 ^ k := by
    have hposk : 1 ≤ 3 ^ k := pow_pos (by decide : 0 < 3) k
    omega
  have hdisj : Disjoint sLow sHigh := Finset.disjoint_filter.mpr fun n _ h1 h2 ↦ by omega
  by_cases hk : k ∈ F
  · have hEq : F = insert k sLow ∪ sHigh := by
      ext n; simp only [sLow, sHigh, Finset.mem_union, Finset.mem_insert, Finset.mem_filter]
      exact ⟨fun hn ↦ by
        rcases Nat.lt_trichotomy n k with h | rfl | h
        · exact Or.inl (Or.inr ⟨hn, h⟩)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨hn, h⟩, by
        rintro ((rfl | ⟨hn, _⟩) | ⟨hn, _⟩)
        · exact hk
        · exact hn
        · exact hn⟩
    have hkLow : k ∉ sLow := fun h ↦ (Finset.mem_filter.mp h).2.false
    have hkHigh : k ∉ sHigh := fun h ↦ (Finset.mem_filter.mp h).2.false
    have hdisj' : Disjoint (insert k sLow) sHigh := by
      rw [Finset.disjoint_insert_left]; exact ⟨hkHigh, hdisj⟩
    have hsum : 2 * ∑ n ∈ F, 3 ^ n =
        (2 * ∑ n ∈ sLow, 3 ^ n) + 3 ^ k * (2 + 3 * (2 * ∑ n ∈ sHigh, 3 ^ (n - (k + 1)))) := by
      conv_lhs => rw [hEq, Finset.sum_union hdisj', Finset.sum_insert hkLow, hhigh]
      rw [pow_succ']
      ring
    rw [hsum, Nat.add_mul_div_left _ _ (pow_pos (by decide : 0 < 3) k),
      Nat.div_eq_of_lt hlow_2lt, zero_add, Nat.add_mul_mod_self_left, ite_eq_left hk]
  · have hEq : F = sLow ∪ sHigh := by
      ext n; simp only [sLow, sHigh, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hn ↦ by
        rcases Nat.lt_trichotomy n k with h | rfl | h
        · exact Or.inl ⟨hn, h⟩
        · exact absurd hn hk
        · exact Or.inr ⟨hn, h⟩, fun h ↦ h.elim And.left And.left⟩
    have hsum : 2 * ∑ n ∈ F, 3 ^ n =
        (2 * ∑ n ∈ sLow, 3 ^ n) + 3 ^ k * (3 * (2 * ∑ n ∈ sHigh, 3 ^ (n - (k + 1)))) := by
      conv_lhs => rw [hEq, Finset.sum_union hdisj, hhigh]
      rw [pow_succ']
      ring
    rw [hsum, Nat.add_mul_div_left _ _ (pow_pos (by decide : 0 < 3) k),
      Nat.div_eq_of_lt hlow_2lt, zero_add, Nat.mul_mod_right, ite_eq_right hk]

private lemma sum_pow3_add_sum_pow3_div_mod3 {F₁ F₃ : Finset ℕ} {k : ℕ}
    (hk1 : ∀ n ∈ F₁, k < n → (n ∈ F₃)) (hk3 : ∀ n ∈ F₃, k < n → (n ∈ F₁))
    (hxk : k ∈ F₁) (hzk : k ∉ F₃) :
    (∑ n ∈ F₁, 3 ^ n + ∑ n ∈ F₃, 3 ^ n) / 3 ^ k % 3 = 1 := by
  classical
  let sLow1 := F₁.filter (· < k)
  let sLow3 := F₃.filter (· < k)
  let sHigh := F₁.filter (k < ·)
  have hsHigh_eq : F₃.filter (k < ·) = sHigh := by
    ext n; simp only [sHigh, Finset.mem_filter]
    exact ⟨fun ⟨hn3, hn⟩ ↦ ⟨hk3 n hn3 hn, hn⟩, fun ⟨hn1, hn⟩ ↦ ⟨hk1 n hn1 hn, hn⟩⟩
  have hsum1 : ∑ n ∈ F₁, 3 ^ n = (∑ n ∈ sLow1, 3 ^ n) + 3 ^ k + ∑ n ∈ sHigh, 3 ^ n := by
    have hEq : F₁ = insert k sLow1 ∪ sHigh := by
      ext n; simp only [sLow1, sHigh, Finset.mem_union, Finset.mem_insert, Finset.mem_filter]
      exact ⟨fun hn ↦ by
        rcases Nat.lt_trichotomy n k with h | rfl | h
        · exact Or.inl (Or.inr ⟨hn, h⟩)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨hn, h⟩, by
        rintro ((rfl | ⟨hn, _⟩) | ⟨hn, _⟩)
        · exact hxk
        · exact hn
        · exact hn⟩
    have hkL : k ∉ sLow1 := fun h ↦ (Finset.mem_filter.mp h).2.false
    have hkH : k ∉ sHigh := fun h ↦ (Finset.mem_filter.mp h).2.false
    have hd : Disjoint (insert k sLow1) sHigh := by
      rw [Finset.disjoint_insert_left]
      exact ⟨hkH, Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega⟩
    conv_lhs => rw [hEq, Finset.sum_union hd, Finset.sum_insert hkL]
    ring
  have hsum3 : ∑ n ∈ F₃, 3 ^ n = (∑ n ∈ sLow3, 3 ^ n) + ∑ n ∈ sHigh, 3 ^ n := by
    have hEq : F₃ = sLow3 ∪ sHigh := by
      ext n; simp only [sLow3, sHigh, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hn ↦ by
        rcases Nat.lt_trichotomy n k with h | rfl | h
        · exact Or.inl ⟨hn, h⟩
        · exact absurd hn hzk
        · exact Or.inr ⟨hk3 n hn h, h⟩, fun h ↦ by
        rcases h with ⟨hn, _⟩ | ⟨hn, h⟩
        · exact hn
        · exact hk1 n hn h⟩
    have hd : Disjoint sLow3 sHigh := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      have hlt1 : _ < k := (Finset.mem_filter.mp h1).2
      have hlt2 : k < _ := (Finset.mem_filter.mp h2).2
      omega
    conv_lhs => rw [hEq, Finset.sum_union hd]
  have hhigh : ∑ n ∈ sHigh, 3 ^ n = 3 ^ (k + 1) * ∑ n ∈ sHigh, 3 ^ (n - (k + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hlt : k + 1 ≤ n := (Finset.mem_filter.mp hn).2
    rw [← pow_add]; congr 1; omega
  have hlow_le : ∑ n ∈ sLow1, 3 ^ n + ∑ n ∈ sLow3, 3 ^ n < 3 ^ k := by
    have h1 := two_mul_sum_pow3_lt (s := sLow1) (k := k) fun n hn ↦ (Finset.mem_filter.mp hn).2
    have h3 := two_mul_sum_pow3_lt (s := sLow3) (k := k) fun n hn ↦ (Finset.mem_filter.mp hn).2
    have hposk : 1 ≤ 3 ^ k := pow_pos (by decide : 0 < 3) k
    omega
  have htot : ∑ n ∈ F₁, 3 ^ n + ∑ n ∈ F₃, 3 ^ n =
      (∑ n ∈ sLow1, 3 ^ n + ∑ n ∈ sLow3, 3 ^ n) +
        3 ^ k * (1 + 3 * (2 * ∑ n ∈ sHigh, 3 ^ (n - (k + 1)))) := by
    rw [hsum1, hsum3, hhigh, pow_succ']
    ring
  rw [htot, Nat.add_mul_div_left _ _ (pow_pos (by decide : 0 < 3) k),
    Nat.div_eq_of_lt hlow_le, zero_add, Nat.add_mul_mod_self_left]

/-- `powThreeSumsPNat` contains no nontrivial 3-term arithmetic progression `x, x + d, x + 2*d`. -/
theorem not_three_ap_powThreeSums_pnat :
    ¬ ∃ x d : ℕ+, x ∈ powThreeSumsPNat ∧ x + d ∈ powThreeSumsPNat ∧
      x + (d + d) ∈ powThreeSumsPNat := by
  classical
  rintro ⟨x, d, ⟨F₁, hF₁, hx⟩, ⟨F₂, hF₂, hy⟩, ⟨F₃, hF₃, hz⟩⟩
  have hxz_lt : (x : ℕ) < ((x + (d + d) : ℕ+) : ℕ) := by
    rw [PNat.add_coe]; exact Nat.lt_add_of_pos_right (d + d).pos
  have hFne : F₁ ≠ F₃ := fun h ↦ hxz_lt.ne (by rw [hx, hz, h])
  have hsymm_ne : ((F₁ \ F₃) ∪ (F₃ \ F₁)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    apply hFne
    ext n
    have h1 := Finset.notMem_empty n
    rw [← hemp, Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff] at h1
    tauto
  let k : ℕ := ((F₁ \ F₃) ∪ (F₃ \ F₁)).max' hsymm_ne
  have hk_mem : k ∈ (F₁ \ F₃) ∪ (F₃ \ F₁) := Finset.max'_mem _ hsymm_ne
  have hk1 : ∀ n ∈ F₁, k < n → n ∈ F₃ := fun n hn1 hkn ↦ by
    by_contra hn3
    have hle : n ≤ k :=
      Finset.le_max' _ _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hn1, hn3⟩))
    omega
  have hk3 : ∀ n ∈ F₃, k < n → n ∈ F₁ := fun n hn3 hkn ↦ by
    by_contra hn1
    have hle : n ≤ k :=
      Finset.le_max' _ _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hn3, hn1⟩))
    omega
  have h2y : (x : ℕ) + ((x + (d + d) : ℕ+) : ℕ) = 2 * ((x + d : ℕ+) : ℕ) := by
    simp only [PNat.add_coe]; omega
  have hlhs : ((x : ℕ) + ((x + (d + d) : ℕ+) : ℕ)) / 3 ^ k % 3 = 1 := by
    rw [hx, hz]
    rcases Finset.mem_union.mp hk_mem with h13 | h31
    · exact sum_pow3_add_sum_pow3_div_mod3 hk1 hk3
        (Finset.mem_sdiff.mp h13).1 (Finset.mem_sdiff.mp h13).2
    · rw [add_comm]
      exact sum_pow3_add_sum_pow3_div_mod3 hk3 hk1
        (Finset.mem_sdiff.mp h31).1 (Finset.mem_sdiff.mp h31).2
  have hrhs : (2 * ((x + d : ℕ+) : ℕ)) / 3 ^ k % 3 = if k ∈ F₂ then 2 else 0 := by
    rw [hy]; exact twice_sum_pow3_div_mod3 F₂ k
  rw [h2y, hrhs] at hlhs
  split_ifs at hlhs; exact absurd hlhs (by decide)

/-- `powThreeSumsPNat` is not a $J$ set in `(ℕ+, +)`. -/
theorem not_isJSet_powThreeSums_pnat :
    ¬ Semigroup.IsJSet (Multiplicative.toAdd ⁻¹' powThreeSumsPNat : Set (Multiplicative ℕ+)) := by
  intro hJ
  obtain ⟨c, d, hap⟩ := exists_arithmeticProgression_of_isJSet_pnat hJ 3
  apply not_three_ap_powThreeSums_pnat
  refine ⟨c + d, d, ?_, ?_, ?_⟩
  · convert hap 1 (by decide) using 1
    apply PNat.coe_injective; simp [PNat.add_coe]
  · convert hap 2 (by decide) using 1
    apply PNat.coe_injective; simp [PNat.add_coe, PNat.mul_coe]; omega
  · convert hap 3 (by decide) using 1
    apply PNat.coe_injective; simp [PNat.add_coe, PNat.mul_coe]; omega

/-- `powThreeSumsPNat` does not satisfy `AddSemigroup.IsCommCSet`. -/
theorem not_isCommCSet_powThreeSums_pnat : ¬ IsCommCSet powThreeSumsPNat :=
  fun h ↦ not_isJSet_powThreeSums_pnat (isCommCSet_iff_isCSet.mp h).isJSet

private lemma finProd_two {S : Type*} [Semigroup S] (g : Fin ((2 : ℕ+) : ℕ) → S) :
    Semigroup.finProd 2 g = g 0 * g 1 := by
  have h2 : (2 : ℕ+) = (1 : ℕ+) + (1 : ℕ+) := rfl
  have hcongr : Semigroup.finProd 2 g =
      Semigroup.finProd (1 + 1) (fun i ↦ g (i.cast (congrArg PNat.val h2.symm))) :=
    Semigroup.finProd_congr h2 (fun _ ↦ rfl)
  rw [hcongr, Semigroup.finProd_succ, Semigroup.finProd_one]
  rfl

private lemma finSum_two {S : Type*} [AddSemigroup S] (g : Fin ((2 : ℕ+) : ℕ) → S) :
    finSum 2 g = g 0 + g 1 := by
  have h2 : (2 : ℕ+) = (1 : ℕ+) + (1 : ℕ+) := rfl
  have hcongr : finSum 2 g =
      finSum (1 + 1) (fun i ↦ g (i.cast (congrArg PNat.val h2.symm))) :=
    finSum_congr h2 (fun _ ↦ rfl)
  rw [hcongr, finSum_succ, finSum_one]
  rfl

private lemma finSum_three_const (x : ℕ+) :
    finSum (2 + 1) (fun _ : Fin ((2 + 1 : ℕ+) : ℕ) ↦ x) = x + (x + x) := by
  rw [finSum_succ, finSum_two]

/-- The odd positive integers form a $J$ set in `(ℕ+, +)`. -/
theorem isJSet_odd_pnat :
    Semigroup.IsJSet
      (Multiplicative.toAdd ⁻¹' { n : ℕ+ | Odd (n : ℕ) } : Set (Multiplicative ℕ+)) := by
  classical
  refine Semigroup.isJSet_iff.mpr fun F ↦ ?_
  let k : ℕ := (F : Finset (ℕ+ → Multiplicative ℕ+)).card
  let color : ℕ+ →
      ({ f : ℕ+ → Multiplicative ℕ+ // f ∈ (F : Finset (ℕ+ → Multiplicative ℕ+)) } → Bool) :=
    fun n f ↦ decide (Even ((f.1 n).toAdd : ℕ))
  obtain ⟨i, j, hij, hcol⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun m : Fin (2 ^ k + 1) ↦ color ⟨(m : ℕ) + 1, Nat.succ_pos _⟩) (by
      rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
      exact Nat.lt_succ_self _)
  have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
  let p₁ : ℕ+ := ⟨min (i : ℕ) (j : ℕ) + 1, Nat.succ_pos _⟩
  let p₂ : ℕ+ := ⟨max (i : ℕ) (j : ℕ) + 1, Nat.succ_pos _⟩
  have hp_lt : p₁ < p₂ := by
    change (min (i : ℕ) (j : ℕ) + 1 : ℕ) < max (i : ℕ) (j : ℕ) + 1
    omega
  let t : Semigroup.IncreasingTuple 2 :=
    ⟨fun u ↦ if (u : ℕ) = 0 then p₁ else p₂, fun u v huv ↦ by
      fin_cases u <;> fin_cases v
      · exact absurd rfl huv.ne
      · exact hp_lt
      · exact absurd huv (by decide)
      · exact absurd rfl huv.ne⟩
  refine ⟨2, fun _ ↦ Multiplicative.ofAdd 1, t, fun f hf ↦ ?_⟩
  rw [Set.mem_preimage, Semigroup.toAdd_combinatorialWord]
  have hcolf := congrFun hcol ⟨f, hf⟩
  have heven_diff :
      Even (((f p₁).toAdd : ℕ) + ((f p₂).toAdd : ℕ)) := by
    have hpar : decide (Even ((f p₁).toAdd : ℕ)) = decide (Even ((f p₂).toAdd : ℕ)) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hp1' : p₁ = ⟨(i : ℕ) + 1, Nat.succ_pos _⟩ :=
          PNat.coe_injective (by simp [p₁, hlt.le])
        have hp2' : p₂ = ⟨(j : ℕ) + 1, Nat.succ_pos _⟩ :=
          PNat.coe_injective (by simp [p₂, hlt.le])
        rw [hp1', hp2']; exact hcolf
      · have hp1' : p₁ = ⟨(j : ℕ) + 1, Nat.succ_pos _⟩ :=
          PNat.coe_injective (by simp [p₁, hgt.le])
        have hp2' : p₂ = ⟨(i : ℕ) + 1, Nat.succ_pos _⟩ :=
          PNat.coe_injective (by simp [p₂, hgt.le])
        rw [hp1', hp2']; exact hcolf.symm
    rcases Nat.even_or_odd ((f p₁).toAdd : ℕ) with h1 | h1 <;>
      rcases Nat.even_or_odd ((f p₂).toAdd : ℕ) with h2 | h2
    · exact h1.add h2
    · simp only [h1, Nat.not_even_iff_odd.mpr h2, decide_true, decide_false] at hpar
      cases hpar
    · simp only [h2, Nat.not_even_iff_odd.mpr h1, decide_true, decide_false] at hpar
      cases hpar
    · exact h1.add_odd h2
  have hsum_t : (t.toNonemptyFinset.sum fun x ↦ (f x).toAdd) = (f p₁).toAdd + (f p₂).toAdd := by
    rw [← finSum_increasingTuple t (fun x ↦ (f x).toAdd), finSum_two]
    rfl
  have hsum_a : finSum (2 + 1) (fun _ : Fin ((2 + 1 : ℕ+) : ℕ) ↦
      (Multiplicative.ofAdd (1 : ℕ+)).toAdd) = 3 := by
    rw [finSum_three_const]; rfl
  rw [hsum_t]
  change Odd ((finSum (2 + 1) (fun _ : Fin ((2 + 1 : ℕ+) : ℕ) ↦
    (Multiplicative.ofAdd (1 : ℕ+)).toAdd) + ((f p₁).toAdd + (f p₂).toAdd) : ℕ+) : ℕ)
  rw [hsum_a, PNat.add_coe]
  exact (by decide : Odd 3).add_even heven_diff

/-- The odd positive integers do not satisfy `AddSemigroup.IsCommCSet` in `(ℕ+, +)`. -/
theorem not_isCommCSet_odd_pnat : ¬ IsCommCSet { n : ℕ+ | Odd (n : ℕ) } := by
  classical
  intro hC
  obtain ⟨m, α, τ, hord, hprod⟩ := Semigroup.isCSet_iff.mp (isCommCSet_iff_isCSet.mp hC)
  let f₁ : ℕ+ → Multiplicative ℕ+ := fun _ ↦ Multiplicative.ofAdd 1
  let f₂ : ℕ+ → Multiplicative ℕ+ := fun _ ↦ Multiplicative.ofAdd 2
  let G₁ : Semigroup.NonemptyFinset (ℕ+ → Multiplicative ℕ+) :=
    Semigroup.NonemptyFinset.singleton f₁
  let G₂ : Semigroup.NonemptyFinset (ℕ+ → Multiplicative ℕ+) := G₁.insert f₂
  have h12 : (G₁ : Finset (ℕ+ → Multiplicative ℕ+)) ⊂ (G₂ : Finset (ℕ+ → Multiplicative ℕ+)) := by
    refine Finset.ssubset_insert ?_
    intro hmem
    rw [Semigroup.NonemptyFinset.coe_singleton, Finset.mem_singleton] at hmem
    have hval := congrArg (fun g ↦ (g 1).toAdd) hmem
    simp [f₁, f₂] at hval
  have hf1_G2 : f₁ ∈ (G₂ : Finset (ℕ+ → Multiplicative ℕ+)) :=
    Semigroup.NonemptyFinset.mem_coe.mpr
      (Semigroup.NonemptyFinset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self f₁)))
  have hstrict1 : StrictMono (fun _ : Fin ((1 : ℕ+) : ℕ) ↦
      (G₁ : Finset (ℕ+ → Multiplicative ℕ+))) := fun i j hij ↦ by
    exfalso; have := i.isLt.trans_eq PNat.one_coe
    have := j.isLt.trans_eq PNat.one_coe; have : (i : ℕ) < (j : ℕ) := hij; omega
  have hstrict2 : StrictMono (fun _ : Fin ((1 : ℕ+) : ℕ) ↦
      (G₂ : Finset (ℕ+ → Multiplicative ℕ+))) := fun i j hij ↦ by
    exfalso; have := i.isLt.trans_eq PNat.one_coe
    have := j.isLt.trans_eq PNat.one_coe; have : (i : ℕ) < (j : ℕ) := hij; omega
  have ho1 : Odd ((Semigroup.combinatorialWord (m G₁) (α G₁) (τ G₁) f₁).toAdd : ℕ) := by
    have h := hprod 1 (fun _ ↦ G₁) hstrict1 (fun _ ↦ f₁) (fun _ ↦ Finset.mem_singleton_self f₁)
    rwa [Semigroup.finProd_one] at h
  have ho2 : Odd ((Semigroup.combinatorialWord (m G₂) (α G₂) (τ G₂) f₁).toAdd : ℕ) := by
    have h := hprod 1 (fun _ ↦ G₂) hstrict2 (fun _ ↦ f₁) (fun _ ↦ hf1_G2)
    rwa [Semigroup.finProd_one] at h
  have ho12 : Odd ((Semigroup.combinatorialWord (m G₁) (α G₁) (τ G₁) f₁ *
      Semigroup.combinatorialWord (m G₂) (α G₂) (τ G₂) f₁).toAdd : ℕ) := by
    let Gpair : Fin ((2 : ℕ+) : ℕ) → Semigroup.NonemptyFinset (ℕ+ → Multiplicative ℕ+) :=
      fun i ↦ if (i : ℕ) = 0 then G₁ else G₂
    have hstrict12 : StrictMono (fun i ↦ (Gpair i : Finset (ℕ+ → Multiplicative ℕ+))) :=
      fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij.ne
        · simpa [Gpair] using h12
        · exact absurd hij (by decide)
        · exact absurd rfl hij.ne
    have h := hprod 2 Gpair hstrict12 (fun _ ↦ f₁) fun i ↦ by
      fin_cases i
      · exact Finset.mem_singleton_self f₁
      · exact hf1_G2
    have hpair_eq : Semigroup.finProd 2 (fun i ↦
          Semigroup.combinatorialWord (m (Gpair i)) (α (Gpair i)) (τ (Gpair i)) f₁) =
        Semigroup.combinatorialWord (m G₁) (α G₁) (τ G₁) f₁ *
          Semigroup.combinatorialWord (m G₂) (α G₂) (τ G₂) f₁ := by
      rw [finProd_two]
      rfl
    change Odd ((Semigroup.finProd 2 fun i ↦
      Semigroup.combinatorialWord (m (Gpair i)) (α (Gpair i)) (τ (Gpair i)) f₁).toAdd : ℕ) at h
    rwa [hpair_eq] at h
  rw [toAdd_mul, PNat.add_coe] at ho12
  exact (Nat.not_odd_iff_even.mpr (ho1.add_odd ho2)) ho12

end AddSemigroup

end
