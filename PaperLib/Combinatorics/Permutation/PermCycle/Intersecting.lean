module

public import PaperLib.Combinatorics.Permutation.PermCycle.Basic
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.Combinatorics.Permutation.PermCycle.StirlingBounds

/-!
# The Ku–Wong Erdős–Ko–Rado Theorem for Permutations with Fixed Number of Cycles

This module establishes the Ku–Wong Erdős–Ko–Rado theorem for uniform shells
`PaperLib.Equiv.Perm.permsWithCycles α k` of permutations with a fixed number `k` of concrete
cycles, together with fixed-point star attainment and an explicit small-`n` counterexample
demonstrating that an upper threshold on `Fintype.card α` is indispensable.

For `2 ≤ k` and `k ^ 3 ≤ Fintype.card α`, every cycle-intersecting family
`𝒜 ⊆ PaperLib.Equiv.Perm.permsWithCycles α k` satisfies
`#𝒜 ≤ (Fintype.card α - 1).stirlingFirst (k - 1)`: star subfamilies are bounded directly by
prescribed single-cycle Stirling enumeration and column monotonicity, while non-star subfamilies
are covered by `k ^ 2` pairwise codegree slices and controlled via the transposition-splitting
diagonal ratio `PaperLib.Nat.sub_two_mul_stirlingFirst_sub_two_le`. Combining this upper bound
with fixed-point `1`-cycle stars evaluates
`PaperLib.Equiv.Perm.permMatchingExtremal n k 1 = (n - 1).stirlingFirst (k - 1)` for all
`2 ≤ k` and `k ^ 3 ≤ n`. At `(n, k, s) = (5, 4, 1)`, pigeonhole on fixed points shows that the
entire shell `PaperLib.Equiv.Perm.permsWithCycles (Fin 5) 4` is cycle-intersecting of cardinality
`10`, strictly exceeding the star bound `(5 - 1).stirlingFirst (4 - 1) = 6`.

## Main declarations

- `PaperLib.Equiv.Perm.isCycleIntersecting_filter_mem_concreteCycles`,
  `PaperLib.Equiv.Perm.card_permsWithCycles_singleton_mem`: cycle-intersection of prescribed-cycle
  stars and Stirling cardinality of fixed-point `1`-cycle stars.
- `PaperLib.Equiv.Perm.card_le_stirlingFirst_of_isCycleIntersecting`: Ku–Wong Erdős–Ko–Rado upper
  bound `#𝒜 ≤ (Fintype.card α - 1).stirlingFirst (k - 1)` for `2 ≤ k` and
  `k ^ 3 ≤ Fintype.card α`.
- `PaperLib.Equiv.Perm.exists_isBigO_cube_card_le_stirlingFirst_of_isCycleIntersecting`: asymptotic
  `O(k ^ 3)` threshold formulation of the Ku–Wong Erdős–Ko–Rado theorem.
- `PaperLib.Equiv.Perm.permMatchingExtremal_one_right`: exact evaluation
  `permMatchingExtremal n k 1 = (n - 1).stirlingFirst (k - 1)` for `2 ≤ k` and `k ^ 3 ≤ n`.
- `PaperLib.Equiv.Perm.isCycleIntersecting_permsWithCycles_of_card_eq_five`,
  `PaperLib.Equiv.Perm.isCycleIntersecting_permsWithCycles_five_four`,
  `PaperLib.Equiv.Perm.permMatchingNum_permsWithCycles_four_of_card_eq_five`,
  `PaperLib.Equiv.Perm.permMatchingExtremal_five_four_one`: small-`n` failure of the star bound at
  `(n, k, s) = (5, 4, 1)`, where `permMatchingExtremal 5 4 1 = 10 > 6`.

## References

- M. Bóna, *Combinatorics of Permutations*, CRC Press, 2022, DOI `10.1201/9780429274107`.
- R. Arratia, A. D. Barbour, and S. Tavaré, *Logarithmic Combinatorial Structures: A Probabilistic
  Approach*, EMS Monographs in Mathematics, EMS Press, 2003, DOI `10.4171/000`.
- C. Y. Ku and K. B. Wong, *An Erdős-Ko-Rado Theorem for Permutations with Fixed Number of
  Cycles*, The Electronic Journal of Combinatorics (2014), DOI `10.37236/4071`.
- P. J. Cameron and C. Y. Ku, *Intersecting families of permutations*, European Journal of
  Combinatorics (2003), DOI `10.1016/s0195-6698(03)00078-7`.
- D. Ellis, E. Friedgut, and H. Pilpel, *Intersecting families of permutations*, Journal of the
  American Mathematical Society (2011), DOI `10.1090/s0894-0347-2011-00690-5`.
-/

public section

open scoped Asymptotics Finset

namespace PaperLib.Equiv.Perm

open _root_.Equiv.Perm

/-! ### Fixed-Point Stars and the Ku–Wong Erdős–Ko–Rado Theorem -/

section KuWongEKR

/-- For any concrete cycle `b : ConcreteCycle α`, the star `{π ∈ 𝒜 | b ∈ concreteCycles π}` inside
any finite permutation family `𝒜` is cycle-intersecting. -/
theorem isCycleIntersecting_filter_mem_concreteCycles {α : Type*} [Fintype α] [DecidableEq α]
    (𝒜 : Finset (Equiv.Perm α)) (b : ConcreteCycle α) :
    IsCycleIntersecting {π ∈ 𝒜 | b ∈ concreteCycles π} :=
  isCycleIntersecting_iff.mpr fun _ h₁ _ h₂ ↦ ⟨b, Finset.mem_inter.mpr
    ⟨(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩⟩

/-- For `1 ≤ k` and any point `x₀ : α`, the fixed-point `1`-cycle star in `permsWithCycles α k`
centered at `x₀` has cardinality `(Fintype.card α - 1).stirlingFirst (k - 1)`. -/
theorem card_permsWithCycles_singleton_mem {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 1 ≤ k) (x₀ : α) :
    #{π ∈ permsWithCycles α k | ConcreteCycle.singleton x₀ ∈ concreteCycles π} =
      (Fintype.card α - 1).stirlingFirst (k - 1) := by
  rw [card_permsWithCycles_mem hk, ConcreteCycle.support_singleton, Finset.card_singleton]

/-- **Ku–Wong Erdős–Ko–Rado Theorem for Fixed-Cycle Permutations**: for `2 ≤ k` and
`k ^ 3 ≤ Fintype.card α`, every cycle-intersecting family `𝒜 ⊆ permsWithCycles α k` has
cardinality at most `(Fintype.card α - 1).stirlingFirst (k - 1)`. -/
theorem card_le_stirlingFirst_of_isCycleIntersecting {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (hk : 2 ≤ k) (hn : k ^ 3 ≤ Fintype.card α) {𝒜 : Finset (Equiv.Perm α)}
    (h𝒜 : 𝒜 ⊆ permsWithCycles α k) (hint : IsCycleIntersecting 𝒜) :
    #𝒜 ≤ (Fintype.card α - 1).stirlingFirst (k - 1) := by
  rcases 𝒜.eq_empty_or_nonempty with rfl | ⟨π₁, hπ₁⟩
  · simp
  have hπ₁_card : #(concreteCycles π₁) = k :=
    mem_permsWithCycles_iff_card_concreteCycles.mp (h𝒜 hπ₁)
  have hcover :
      𝒜 ⊆ (concreteCycles π₁).biUnion (fun c ↦ {π ∈ 𝒜 | c ∈ concreteCycles π}) := by
    intro π hπ
    obtain ⟨c, hc⟩ := isCycleIntersecting_iff.mp hint π hπ π₁ hπ₁
    obtain ⟨hcπ, hcπ₁⟩ := Finset.mem_inter.mp hc
    exact Finset.mem_biUnion.mpr ⟨c, hcπ₁, Finset.mem_filter.mpr ⟨hπ, hcπ⟩⟩
  by_cases hstar : ∃ c ∈ concreteCycles π₁, ∀ σ ∈ 𝒜, c ∈ concreteCycles σ
  · obtain ⟨c, _, hc_all⟩ := hstar
    have hsub : 𝒜 ⊆ {π ∈ permsWithCycles α k | c ∈ concreteCycles π} :=
      fun σ hσ ↦ Finset.mem_filter.mpr ⟨h𝒜 hσ, hc_all σ hσ⟩
    calc
      #𝒜 ≤ #{π ∈ permsWithCycles α k | c ∈ concreteCycles π} := Finset.card_le_card hsub
      _ = (Fintype.card α - #c.support).stirlingFirst (k - 1) :=
        card_permsWithCycles_mem (by omega) c
      _ ≤ (Fintype.card α - 1).stirlingFirst (k - 1) :=
        PaperLib.Nat.stirlingFirst_mono_left (by omega)
          (Nat.sub_le_sub_left c.one_le_card_support (Fintype.card α))
  · push Not at hstar
    have hsub_slice {c : ConcreteCycle α} {σ : Equiv.Perm α} (hσ𝒜 : σ ∈ 𝒜) :
        {π ∈ 𝒜 | c ∈ concreteCycles π} ⊆ (concreteCycles σ).biUnion
          (fun d ↦
            {τ ∈ permsWithCycles α k | c ∈ concreteCycles τ ∧ d ∈ concreteCycles τ}) := by
      intro π hπ
      obtain ⟨hπ𝒜, hcπ⟩ := Finset.mem_filter.mp hπ
      obtain ⟨d, hd⟩ := isCycleIntersecting_iff.mp hint π hπ𝒜 σ hσ𝒜
      obtain ⟨hdπ, hdσ⟩ := Finset.mem_inter.mp hd
      exact Finset.mem_biUnion.mpr ⟨d, hdσ, Finset.mem_filter.mpr ⟨h𝒜 hπ𝒜, hcπ, hdπ⟩⟩
    rcases eq_or_lt_of_le hk with rfl | hk3
    · have hslice : ∀ c ∈ concreteCycles π₁, #{π ∈ 𝒜 | c ∈ concreteCycles π} ≤ 2 := by
        intro c hc
        obtain ⟨σ, hσ𝒜, hcσ⟩ := hstar c hc
        have hσ_card : #(concreteCycles σ) = 2 :=
          mem_permsWithCycles_iff_card_concreteCycles.mp (h𝒜 hσ𝒜)
        calc
          #{π ∈ 𝒜 | c ∈ concreteCycles π}
              ≤ #((concreteCycles σ).biUnion (fun d ↦
                  {τ ∈ permsWithCycles α 2 |
                    c ∈ concreteCycles τ ∧ d ∈ concreteCycles τ})) :=
            Finset.card_le_card (hsub_slice hσ𝒜)
          _ ≤ ∑ d ∈ concreteCycles σ,
                #{τ ∈ permsWithCycles α 2 | c ∈ concreteCycles τ ∧ d ∈ concreteCycles τ} :=
            Finset.card_biUnion_le
          _ ≤ ∑ _d ∈ concreteCycles σ, 1 := Finset.sum_le_sum fun d hd ↦
            card_permsWithCycles_two_mem_pair_le_one (fun hEq ↦ hcσ (hEq ▸ hd))
          _ = 2 := by simp [hσ_card]
      have h𝒜4 : #𝒜 ≤ 4 := by
        calc
          #𝒜 ≤ #((concreteCycles π₁).biUnion (fun c ↦ {π ∈ 𝒜 | c ∈ concreteCycles π})) :=
            Finset.card_le_card hcover
          _ ≤ ∑ c ∈ concreteCycles π₁, #{π ∈ 𝒜 | c ∈ concreteCycles π} :=
            Finset.card_biUnion_le
          _ ≤ ∑ _c ∈ concreteCycles π₁, 2 := Finset.sum_le_sum hslice
          _ = 4 := by simp [hπ₁_card]
      have : 8 ≤ Fintype.card α := by simpa using hn
      have hst1 : (Fintype.card α - 1).stirlingFirst (2 - 1) =
          (Fintype.card α - 2).factorial := by
        simpa [Nat.sub_sub] using
          Nat.stirlingFirst_one_right_of_pos (n := Fintype.card α - 1) (by omega)
      have hfac : 6 ≤ (Fintype.card α - 2).factorial :=
        (show (3 : ℕ).factorial = 6 from rfl) ▸
          Nat.factorial_le (by omega : 3 ≤ Fintype.card α - 2)
      omega
    · have hslice : ∀ c ∈ concreteCycles π₁,
          #{π ∈ 𝒜 | c ∈ concreteCycles π} ≤
            k * (Fintype.card α - 2).stirlingFirst (k - 2) := by
        intro c hc
        obtain ⟨σ, hσ𝒜, hcσ⟩ := hstar c hc
        have hσ_card : #(concreteCycles σ) = k :=
          mem_permsWithCycles_iff_card_concreteCycles.mp (h𝒜 hσ𝒜)
        calc
          #{π ∈ 𝒜 | c ∈ concreteCycles π}
              ≤ #((concreteCycles σ).biUnion (fun d ↦
                  {τ ∈ permsWithCycles α k |
                    c ∈ concreteCycles τ ∧ d ∈ concreteCycles τ})) :=
            Finset.card_le_card (hsub_slice hσ𝒜)
          _ ≤ ∑ d ∈ concreteCycles σ,
                #{τ ∈ permsWithCycles α k | c ∈ concreteCycles τ ∧ d ∈ concreteCycles τ} :=
            Finset.card_biUnion_le
          _ ≤ ∑ _d ∈ concreteCycles σ, (Fintype.card α - 2).stirlingFirst (k - 2) :=
            Finset.sum_le_sum fun d hd ↦
              card_permsWithCycles_mem_pair_le hk3 (fun hEq ↦ hcσ (hEq ▸ hd))
          _ = k * (Fintype.card α - 2).stirlingFirst (k - 2) := by simp [hσ_card]
      have h𝒜_sq : #𝒜 ≤ k ^ 2 * (Fintype.card α - 2).stirlingFirst (k - 2) := by
        calc
          #𝒜 ≤ #((concreteCycles π₁).biUnion (fun c ↦ {π ∈ 𝒜 | c ∈ concreteCycles π})) :=
            Finset.card_le_card hcover
          _ ≤ ∑ c ∈ concreteCycles π₁, #{π ∈ 𝒜 | c ∈ concreteCycles π} :=
            Finset.card_biUnion_le
          _ ≤ ∑ _c ∈ concreteCycles π₁, k * (Fintype.card α - 2).stirlingFirst (k - 2) :=
            Finset.sum_le_sum hslice
          _ = k ^ 2 * (Fintype.card α - 2).stirlingFirst (k - 2) := by
            rw [Finset.sum_const, hπ₁_card, smul_eq_mul, ← mul_assoc, ← sq]
      have hk_cube : k ^ 2 * (k - 2) ≤ Fintype.card α - 2 := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ k from hk3)
        have hsum : (j + 3) ^ 2 * (j + 3 - 2) + 2 ≤ (j + 3) ^ 3 := by
          simp only [show j + 3 - 2 = j + 1 by omega]
          nlinarith
        omega
      have hmul : (k - 2) * #𝒜 ≤ (k - 2) * (Fintype.card α - 1).stirlingFirst (k - 1) := by
        calc
          (k - 2) * #𝒜
              ≤ (k - 2) * (k ^ 2 * (Fintype.card α - 2).stirlingFirst (k - 2)) :=
            Nat.mul_le_mul_left (k - 2) h𝒜_sq
          _ = (k ^ 2 * (k - 2)) * (Fintype.card α - 2).stirlingFirst (k - 2) := by ring
          _ ≤ (Fintype.card α - 2) * (Fintype.card α - 2).stirlingFirst (k - 2) :=
            Nat.mul_le_mul_right _ hk_cube
          _ ≤ (k - 2) * (Fintype.card α - 1).stirlingFirst (k - 1) :=
            PaperLib.Nat.sub_two_mul_stirlingFirst_sub_two_le hk3
      exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-- Asymptotic `O(k ^ 3)` threshold form of the Ku–Wong Erdős–Ko–Rado theorem: there exists a
threshold `n₀ : ℕ → ℕ` with `n₀(k) = O(k ^ 3)` as `k → ∞` such that for all `2 ≤ k`, `n₀ k ≤ n`,
and every cycle-intersecting family `𝒜 ⊆ permsWithCycles (Fin n) k`,
`#𝒜 ≤ (n - 1).stirlingFirst (k - 1)`. -/
theorem exists_isBigO_cube_card_le_stirlingFirst_of_isCycleIntersecting :
    ∃ n₀ : ℕ → ℕ, (fun k ↦ (n₀ k : ℝ)) =O[Filter.atTop] (fun k : ℕ ↦ (k : ℝ) ^ 3) ∧
      ∀ ⦃n k : ℕ⦄, 2 ≤ k → n₀ k ≤ n → ∀ 𝒜 : Finset (Equiv.Perm (Fin n)),
        𝒜 ⊆ permsWithCycles (Fin n) k → IsCycleIntersecting 𝒜 →
        #𝒜 ≤ (n - 1).stirlingFirst (k - 1) := by
  refine ⟨fun k ↦ k ^ 3,
    Asymptotics.IsBigO.of_bound' (Filter.Eventually.of_forall fun k ↦ by simp),
    fun n k hk hn 𝒜 h𝒜 hint ↦ ?_⟩
  simpa only [Fintype.card_fin] using
    card_le_stirlingFirst_of_isCycleIntersecting hk (by simpa only [Fintype.card_fin] using hn)
      h𝒜 hint

/-- Exact `s = 1` evaluation of `permMatchingExtremal`: for all `2 ≤ k` and `k ^ 3 ≤ n`,
`permMatchingExtremal n k 1 = (n - 1).stirlingFirst (k - 1)`. -/
theorem permMatchingExtremal_one_right {n k : ℕ} (hk : 2 ≤ k) (hn : k ^ 3 ≤ n) :
    permMatchingExtremal n k 1 = (n - 1).stirlingFirst (k - 1) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨𝒜, h𝒜, hm, hcard⟩ := exists_eq_permMatchingExtremal n k 1
    have hint : IsCycleIntersecting 𝒜 :=
      isCycleIntersecting_of_permMatchingNum_le_one (by omega) h𝒜 hm
    have hle := card_le_stirlingFirst_of_isCycleIntersecting hk
      (by simpa only [Fintype.card_fin] using hn) h𝒜 hint
    simpa only [← hcard, Fintype.card_fin] using hle
  · have hn_pos : 0 < n := by
      have hk8 : 8 ≤ k ^ 3 := Nat.pow_le_pow_left hk 3
      omega
    let x₀ : Fin n := ⟨0, hn_pos⟩
    let 𝒜₀ : Finset (Equiv.Perm (Fin n)) :=
      {π ∈ permsWithCycles (Fin n) k | ConcreteCycle.singleton x₀ ∈ concreteCycles π}
    have h𝒜₀ : 𝒜₀ ⊆ permsWithCycles (Fin n) k := Finset.filter_subset _ _
    have hm₀ : permMatchingNum 𝒜₀ ≤ 1 :=
      (permMatchingNum_le_one_iff_isCycleIntersecting (by omega) h𝒜₀).mpr
        (isCycleIntersecting_filter_mem_concreteCycles _ _)
    have hcard₀ : #𝒜₀ = (n - 1).stirlingFirst (k - 1) := by
      simpa only [𝒜₀, Fintype.card_fin] using card_permsWithCycles_singleton_mem (by omega) x₀
    exact hcard₀ ▸ card_le_permMatchingExtremal_fin h𝒜₀ hm₀

end KuWongEKR

/-! ### Small-`n` Failure of the Star Bound at `(n, k, s) = (5, 4, 1)` -/

section SharpnessFiveFour

private lemma three_le_card_fixedPoints_of_mem_permsWithCycles_four {α : Type*} [Fintype α]
    [DecidableEq α] (hn : Fintype.card α = 5) {π : Equiv.Perm α}
    (hπ : π ∈ permsWithCycles α 4) :
    3 ≤ #{x : α | π x = x} := by
  let S₁ : Finset (ConcreteCycle α) := {b ∈ concreteCycles π | #b.support = 1}
  let S₂ : Finset (ConcreteCycle α) := {b ∈ concreteCycles π | #b.support ≠ 1}
  have hcard_tot : #S₁ + #S₂ = 4 := by
    simpa only [S₁, S₂, mem_permsWithCycles_iff_card_concreteCycles.mp hπ] using
      Finset.card_filter_add_card_filter_not (s := concreteCycles π) (p := fun b ↦ #b.support = 1)
  have hsum_tot : (∑ b ∈ S₁, #b.support) + (∑ b ∈ S₂, #b.support) = 5 := by
    have h := Finset.sum_filter_add_sum_filter_not (s := concreteCycles π)
      (p := fun b ↦ #b.support = 1) (f := fun b ↦ #b.support)
    simpa only [S₁, S₂, sum_card_support_concreteCycles, hn] using h
  have hsum₁ : ∑ b ∈ S₁, #b.support = #S₁ := by
    calc
      ∑ b ∈ S₁, #b.support = ∑ _b ∈ S₁, 1 :=
        Finset.sum_congr rfl fun b hb ↦ (Finset.mem_filter.mp hb).2
      _ = #S₁ := by simp
  have hsum₂ : 2 * #S₂ ≤ ∑ b ∈ S₂, #b.support := by
    calc
      2 * #S₂ = ∑ _b ∈ S₂, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ b ∈ S₂, #b.support := Finset.sum_le_sum fun b hb ↦ by
        have h1 := b.one_le_card_support
        have hne := (Finset.mem_filter.mp hb).2
        omega
  have hS₁_ge : 3 ≤ #S₁ := by omega
  have hS₁_eq : S₁ = ({x : α | π x = x} : Finset α).image ConcreteCycle.singleton := by
    ext b
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      ConcreteCycle.card_support_eq_one_iff]
    constructor
    · rintro ⟨hb, x, rfl⟩
      exact ⟨x, singleton_mem_concreteCycles_iff.mp hb, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨singleton_mem_concreteCycles_iff.mpr hx, x, rfl⟩
  have hinj : Function.Injective (ConcreteCycle.singleton (α := α)) :=
    fun _ _ h ↦ ConcreteCycle.singleton.inj h
  rwa [hS₁_eq, Finset.card_image_of_injective _ hinj] at hS₁_ge

/-- On any finite ground set `α` of cardinality `5`, the entire `4`-cycle shell
`permsWithCycles α 4` is cycle-intersecting: every permutation in `permsWithCycles α 4` fixes at
least `3` points, so any two share a fixed-point `1`-cycle by pigeonhole. -/
theorem isCycleIntersecting_permsWithCycles_of_card_eq_five {α : Type*} [Fintype α] [DecidableEq α]
    (hn : Fintype.card α = 5) :
    IsCycleIntersecting (permsWithCycles α 4) := by
  refine isCycleIntersecting_iff.mpr fun π₁ hπ₁ π₂ hπ₂ ↦ ?_
  let F₁ : Finset α := {x : α | π₁ x = x}
  let F₂ : Finset α := {x : α | π₂ x = x}
  have h₁ : 3 ≤ #F₁ := three_le_card_fixedPoints_of_mem_permsWithCycles_four hn hπ₁
  have h₂ : 3 ≤ #F₂ := three_le_card_fixedPoints_of_mem_permsWithCycles_four hn hπ₂
  have hunion : #(F₁ ∪ F₂) ≤ 5 := (Finset.card_le_univ (F₁ ∪ F₂)).trans_eq hn
  have hinter_card : 1 ≤ #(F₁ ∩ F₂) := by
    have h := Finset.card_union_add_card_inter F₁ F₂
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hinter_card
  obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
  exact ⟨ConcreteCycle.singleton x, Finset.mem_inter.mpr
    ⟨singleton_mem_concreteCycles_iff.mpr (Finset.mem_filter.mp hx₁).2,
     singleton_mem_concreteCycles_iff.mpr (Finset.mem_filter.mp hx₂).2⟩⟩

/-- The entire `4`-cycle shell `permsWithCycles (Fin 5) 4` is cycle-intersecting. -/
theorem isCycleIntersecting_permsWithCycles_five_four :
    IsCycleIntersecting (permsWithCycles (Fin 5) 4) :=
  isCycleIntersecting_permsWithCycles_of_card_eq_five (Fintype.card_fin 5)

/-- On any finite ground set `α` of cardinality `5`, the `4`-cycle shell `permsWithCycles α 4` has
permutation matching number `1` and cardinality `10`. -/
theorem permMatchingNum_permsWithCycles_four_of_card_eq_five {α : Type*} [Fintype α] [DecidableEq α]
    (hn : Fintype.card α = 5) :
    permMatchingNum (permsWithCycles α 4) = 1 ∧ #(permsWithCycles α 4) = 10 := by
  have hcard : #(permsWithCycles α 4) = 10 := by
    rw [card_permsWithCycles, hn]
    simpa using PaperLib.Nat.stirlingFirst_succ_self_eq_mul_div_two 4
  have hle : permMatchingNum (permsWithCycles α 4) ≤ 1 :=
    (permMatchingNum_le_one_iff_isCycleIntersecting (by omega) Finset.Subset.rfl).mpr
      (isCycleIntersecting_permsWithCycles_of_card_eq_five hn)
  have hne : permsWithCycles α 4 ≠ ∅ := (Finset.card_pos.mp (by omega)).ne_empty
  have hpos : 0 < permMatchingNum (permsWithCycles α 4) :=
    Nat.pos_of_ne_zero (permMatchingNum_eq_zero_iff.not.mpr hne)
  exact ⟨by omega, hcard⟩

/-- Small-`n` failure of the `1`-cycle star bound at `(n, k, s) = (5, 4, 1)`:
`permMatchingExtremal 5 4 1 = 10`, strictly exceeding `(5 - 1).stirlingFirst (4 - 1) = 6`. -/
theorem permMatchingExtremal_five_four_one :
    permMatchingExtremal 5 4 1 = 10 ∧ (5 - 1).stirlingFirst (4 - 1) = 6 := by
  have hs54 : Nat.stirlingFirst 5 4 = 10 := by
    simpa using PaperLib.Nat.stirlingFirst_succ_self_eq_mul_div_two 4
  have hs43 : (5 - 1).stirlingFirst (4 - 1) = 6 := by
    simpa using PaperLib.Nat.stirlingFirst_succ_self_eq_mul_div_two 3
  have hupper : permMatchingExtremal 5 4 1 ≤ 10 :=
    (permMatchingExtremal_le_stirlingFirst 5 4 1).trans_eq hs54
  obtain ⟨hm, hcard⟩ := permMatchingNum_permsWithCycles_four_of_card_eq_five (Fintype.card_fin 5)
  have hlower : 10 ≤ permMatchingExtremal 5 4 1 :=
    hcard ▸ card_le_permMatchingExtremal_fin Finset.Subset.rfl hm.le
  exact ⟨le_antisymm hupper hlower, hs43⟩

end SharpnessFiveFour

end PaperLib.Equiv.Perm
