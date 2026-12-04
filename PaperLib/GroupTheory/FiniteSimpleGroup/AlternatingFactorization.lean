module

public import PaperLib.GroupTheory.FiniteSimpleGroup.DegreeSixCase
public import PaperLib.GroupTheory.FiniteSimpleGroup.DegreeSevenCase
public import PaperLib.GroupTheory.FiniteSimpleGroup.DegreeEightCase
public import PaperLib.GroupTheory.FiniteSimpleGroup.DegreeNineTen
public import PaperLib.GroupTheory.FiniteSimpleGroup.MidDegreePerm
public import PaperLib.GroupTheory.FiniteSimpleGroup.TwoPrimes
public import PaperLib.GroupTheory.Index.NormalCore

/-!
# Liebeck–Praeger–Saxl Alternating Factorization Theorem (Solvable-Left Reduction)

This file completes the proof of the Liebeck–Praeger–Saxl alternating factorization theorem for
factorizations `G = H K` of `A_n ≤ G ≤ S_n` (`n ≥ 6`) when the left factor `H` is solvable and
neither factor contains `A_n`.

## Main declarations

- `Equiv.Perm.lps_alternating_deg_ge_sixteen`: handles all degrees `n ≥ 16` uniformly via the
  two-prime existence theorem (`exists_two_primes_lps` for `n ≥ 17`, and `(11, 13)` for `n = 16`),
  solvable homogeneity (`k_le_of_isSolvable_isKHomogeneous`), and Jordan's prime-cycle theorem.
- `Equiv.Perm.lps_alternating_factorization_solvable_left`: dispatches all degrees `n ≥ 6` by
  combining the degree-specific modules (`n = 6, …, 15`) with `n ≥ 16`.
- `Equiv.Perm.not_alternatingGroup_le_of_normalCore_eq_bot`: a subgroup whose `G`-normal core is
  trivial cannot contain `A_n` (`n ≥ 6`).
-/

@[expose] public section

namespace Equiv.Perm

section AlternatingFactorization

/-- Degrees `n ≥ 16` of the Liebeck–Praeger–Saxl alternating factorization theorem: every
factorization `G = H K` of `A_n ≤ G ≤ S_n` with `H` solvable and `¬ A_n ≤ K` yields a
`k`-homogeneous / `A_{n-k}`-containing subfactor pair (`1 ≤ k ≤ 5`). -/
theorem lps_alternating_deg_ge_sixteen {n : ℕ} (hn : 16 ≤ n)
    {G H K : Subgroup (Perm (Fin n))} (hAG : alternatingGroup (Fin n) ≤ G)
    (hHG : H ≤ G) (hKG : K ≤ G)
    (hFact : (H.subgroupOf G).IsFactorization (K.subgroupOf G))
    (hnoK : ¬ alternatingGroup (Fin n) ≤ K)
    (hSolv : Group.IsSolvable H) :
    HasHomogeneousSubfactorPair n H K := by
  classical
  have hprimes : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ n < 2 * p₁ ∧ p₁ < p₂ ∧ p₂ + 3 ≤ n ∧
      p₁ + 4 ≤ n ∧
      ((∃ q m : ℕ, q.Prime ∧ 1 ≤ m ∧ n = q ^ m) → p₁ + 5 ≤ n) ∧
      ((∃ m : ℕ, 3 ≤ m ∧ m ≠ 4 ∧ n = 2 ^ m) → p₁ + 6 ≤ n) := by
    by_cases h17 : 17 ≤ n
    · exact exists_two_primes_lps h17
    · have hn16 : n = 16 := by omega
      subst hn16
      refine ⟨11, 13, by decide, by decide, by decide, by decide, by decide, by decide,
        fun _ ↦ by decide, ?_⟩
      rintro ⟨m, hm3, hm4, h16⟩
      exfalso
      have hcases : m ≤ 3 ∨ 5 ≤ m := by omega
      rcases hcases with hle3 | hge5
      · have hle : 2 ^ m ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hle3
        omega
      · have hge : 2 ^ 5 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hge5
        omega
  obtain ⟨p₁, p₂, hp₁, hp₂, hgt, hlt, hp₂3, hp₁4, hpow, h2pow⟩ := hprimes
  have hp₁_or : p₁ ∣ Nat.card H ∨ p₁ ∣ Nat.card K :=
    prime_dvd_card_or_of_factorization (by omega) hAG hHG hKG hFact hp₁ (by omega)
  have hp₂_or : p₂ ∣ Nat.card H ∨ p₂ ∣ Nat.card K :=
    prime_dvd_card_or_of_factorization (by omega) hAG hHG hKG hFact hp₂ (by omega)
  rcases hp₁_or with hp₁H | hp₁K
  · -- Case 1: `p₁ ∣ |H|`: `H` is intransitive, so `K` is transitive and `p₂ ∣ |K|` → Jordan
    exfalso
    obtain ⟨ΔH, hΔHstab, _, _, hcases⟩ :=
      solvable_orbit_of_prime_gt_half hSolv hp₁ (by omega) (by rw [Fintype.card_fin]; exact hgt)
        hp₁H
    have hΔH_bounds : 0 < ΔH.card ∧ ΔH.card < n := by
      rcases hcases with ⟨heq, _⟩ | ⟨_, _, heq1, heq2, _⟩
      · exact ⟨by rw [heq]; exact hp₁.pos, by omega⟩
      · exact ⟨by omega, by omega⟩
    have hKtr : MulAction.IsPretransitive K (Fin n) :=
      isPretransitive_of_stabilizes_of_factorization (by omega) hAG
        (Subgroup.isFactorization_comm.mp hFact) hΔH_bounds.1 hΔH_bounds.2 hΔHstab
    have hno_p₂H : ¬ p₂ ∣ Nat.card H := fun h2 ↦
      not_dvd_two_primes_gt_half_of_isSolvable hSolv hp₁ hp₂ (by omega) hlt
        (by rw [Fintype.card_fin]; exact hgt) ⟨hp₁H, h2⟩
    have hp₂K : p₂ ∣ Nat.card K := hp₂_or.resolve_left hno_p₂H
    have hKprim : MulAction.IsPreprimitive K (Fin n) :=
      isPreprimitive_of_prime_dvd_card_gt_half hp₂ (by rw [Fintype.card_fin]; omega) hp₂K
    exact hnoK (alternatingGroup_le_of_isPreprimitive_of_prime_gt_half_le_sub_three hKprim hp₂
      (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega) hp₂K)
  · -- Case 2: `p₁ ∣ |K|`
    by_cases hKtr : MulAction.IsPretransitive K (Fin n)
    · exfalso
      have hKprim : MulAction.IsPreprimitive K (Fin n) :=
        isPreprimitive_of_prime_dvd_card_gt_half hp₁ (by rw [Fintype.card_fin]; exact hgt) hp₁K
      exact hnoK (alternatingGroup_le_of_isPreprimitive_of_prime_gt_half_le_sub_three hKprim hp₁
        (by rw [Fintype.card_fin]; exact hgt) (by rw [Fintype.card_fin]; omega) hp₁K)
    · obtain ⟨Δ, hΔstab, hΔp₁, hΔprim, hp₁Δ⟩ :=
        exists_orbit_primitive_of_prime_dvd_card_gt_half hp₁ (by rw [Fintype.card_fin]; exact hgt)
          hp₁K
      have hΔlt : Δ.card < n := by
        by_contra hge
        have heq : Δ = Finset.univ := Finset.eq_univ_of_card Δ (by
          have := Finset.card_le_univ Δ; rw [Fintype.card_fin] at this ⊢; omega)
        apply hKtr; constructor; intro x y
        obtain ⟨⟨_, g, rfl⟩, hg⟩ := hΔprim.toIsPretransitive.exists_smul_eq
          ⟨x, heq ▸ Finset.mem_univ x⟩ ⟨y, heq ▸ Finset.mem_univ y⟩
        exact ⟨g, congrArg Subtype.val hg⟩
      have hSc_eq : Δᶜ.card = n - Δ.card := by rw [Finset.card_compl, Fintype.card_fin]
      have hSc_pos : 1 ≤ Δᶜ.card := by omega
      have h2Sc : 2 * Δᶜ.card ≤ n := by omega
      have hHhom : ∀ s t : Finset (Fin n), s.card = Δᶜ.card → t.card = Δᶜ.card →
          ∃ σ ∈ H, s.image σ = t :=
        isKHomogeneous_of_stabilizes_of_factorization (by omega) hAG hFact rfl fun σ hσ ↦
          image_eq_self_of_mem_finsetStab ((mem_finsetStab_iff Δᶜ σ).mpr
            (fun x ↦ by simp [hΔstab σ hσ x]))
      obtain ⟨hSc_le3, hSc2_imp, hSc3_imp⟩ :=
        k_le_of_isSolvable_isKHomogeneous hSolv (by rw [Fintype.card_fin]; exact h2Sc) hHhom
      have hp₁3_Δ : p₁ + 3 ≤ Δ.card := by
        have hSc_cases : Δᶜ.card = 1 ∨ Δᶜ.card = 2 ∨ Δᶜ.card = 3 := by
          clear hSc2_imp hSc3_imp hpow h2pow; omega
        rcases hSc_cases with h1 | h2 | h3
        · clear hSc2_imp hSc3_imp hpow h2pow; omega
        · have h5 : p₁ + 5 ≤ n := hpow (by
            simpa [Fintype.card_fin] using hSc2_imp (by rw [h2]))
          clear hSc2_imp hSc3_imp hpow h2pow; omega
        · have h6 : p₁ + 6 ≤ n := h2pow (by
            simpa [Fintype.card_fin] using hSc3_imp h3)
          clear hSc2_imp hSc3_imp hpow h2pow; omega
      clear hSc2_imp hSc3_imp hpow h2pow
      have hAΔ : alternatingGroup Δ ≤ (restrictStabHom Δ K hΔstab).range :=
        alternatingGroup_le_of_isPreprimitive_of_prime_gt_half_le_sub_three hΔprim hp₁
          (by rw [Fintype.card_coe]; omega) (by rw [Fintype.card_coe]; exact hp₁3_Δ) hp₁Δ
      exact hasHomogeneousSubfactorPair_of_orbit_restrict_ge_right (by omega) hAG hFact
        hΔstab hSc_pos (by omega) (by omega) (by omega) hAΔ

/-- Full solvable-left classification for factorizations `G = H K` of `A_n ≤ G ≤ S_n` (`n ≥ 6`)
where neither factor contains `A_n` and `H` is solvable. -/
theorem lps_alternating_factorization_solvable_left {n : ℕ} (hn : 6 ≤ n)
    {G H K : Subgroup (Perm (Fin n))} (hAG : alternatingGroup (Fin n) ≤ G)
    (hHG : H ≤ G) (hKG : K ≤ G)
    (hFact : (H.subgroupOf G).IsFactorization (K.subgroupOf G))
    (hnoH : ¬ alternatingGroup (Fin n) ≤ H)
    (hnoK : ¬ alternatingGroup (Fin n) ≤ K)
    (hSolv : Group.IsSolvable H) :
    HasHomogeneousSubfactorPair n H K ∨
    (n = 6 ∧ MulAction.IsPretransitive H (Fin n) ∧ MulAction.IsPretransitive K (Fin n) ∧
      Nat.card ↥(H ⊓ G ⊓ alternatingGroup (Fin n)) ∣ 36 ∧
      Nonempty (↥(K ⊓ alternatingGroup (Fin n)) ≃* alternatingGroup (Fin 5))) ∨
    (n = 8 ∧ 15 ∣ Nat.card H ∧
      Nonempty (K ≃* ((Fin 3 → ZMod 2) ≃ᵃ[ZMod 2] (Fin 3 → ZMod 2)))) := by
  by_cases h16 : 16 ≤ n
  · exact Or.inl (lps_alternating_deg_ge_sixteen h16 hAG hHG hKG hFact hnoK hSolv)
  · have hle15 : n ≤ 15 := by omega
    interval_cases n
    · rcases lps_alternating_deg_six hAG hHG hKG hFact hnoK hSolv with
        h1 | ⟨hHt, hKt, h36, hA5⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨rfl, hHt, hKt, h36, hA5⟩)
    · exact Or.inl (lps_alternating_deg_seven hAG hHG hKG hFact hnoH hnoK hSolv)
    · rcases lps_alternating_deg_eight hAG hHG hKG hFact hnoH hnoK hSolv with
        h1 | ⟨h15, hAGL⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inr ⟨rfl, h15, hAGL⟩)
    · exact Or.inl (lps_alternating_deg_nine hAG hHG hKG hFact hnoH hnoK hSolv)
    · exact Or.inl (lps_alternating_deg_ten hAG hHG hKG hFact hnoK hSolv)
    · exact Or.inl (lps_alternating_deg_eleven hAG hHG hKG hFact hnoK hSolv)
    · exact Or.inl (lps_alternating_deg_twelve hAG hHG hKG hFact hnoK hSolv)
    · exact Or.inl (lps_alternating_deg_thirteen hAG hHG hKG hFact hnoK hSolv)
    · exact Or.inl (lps_alternating_deg_fourteen hAG hHG hKG hFact hnoK hSolv)
    · exact Or.inl (lps_alternating_deg_fifteen hAG hHG hKG hFact hnoK hSolv)

/-- For `n ≥ 6` and `alternatingGroup (Fin n) ≤ G`, a subgroup `A` whose `G`-normal core is `⊥`
cannot contain `alternatingGroup (Fin n)`. -/
theorem not_alternatingGroup_le_of_normalCore_eq_bot {n : ℕ} (hn : 6 ≤ n)
    {G A : Subgroup (Perm (Fin n))} (hAG : alternatingGroup (Fin n) ≤ G)
    (hcore : (A.subgroupOf G).normalCore = ⊥) : ¬ alternatingGroup (Fin n) ≤ A := by
  intro hA
  have hN_norm : ((alternatingGroup (Fin n)).subgroupOf G).Normal :=
    ⟨fun x hx g ↦ (inferInstance : (alternatingGroup (Fin n)).Normal).conj_mem x.1 hx g.1⟩
  have hle : (alternatingGroup (Fin n)).subgroupOf G ≤ ⊥ :=
    hcore ▸ Subgroup.normal_le_normalCore.mpr (fun _ hx ↦ hA hx)
  have hsub : Subsingleton (alternatingGroup (Fin n)) := ⟨fun x y ↦ by
    have hx : x.1 = 1 :=
      congrArg Subtype.val (Subgroup.mem_bot.mp (hle (x := ⟨x.1, hAG x.2⟩) x.2))
    have hy : y.1 = 1 :=
      congrArg Subtype.val (Subgroup.mem_bot.mp (hle (x := ⟨y.1, hAG y.2⟩) y.2))
    exact Subtype.ext (hx.trans hy.symm)⟩
  have hcard1 : Nat.card (alternatingGroup (Fin n)) = 1 := Nat.card_unique
  have hcard := card_alternatingGroup_fin (by omega : 2 ≤ n)
  have hfac : (6 : ℕ).factorial ≤ n.factorial := Nat.factorial_le hn
  rw [hcard1] at hcard; rw [show (6 : ℕ).factorial = 720 by decide] at hfac; omega

end AlternatingFactorization

end Equiv.Perm
