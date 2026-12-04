module

public import PaperLib.InformationTheory.Coding.RankModulation.CodeBounds
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Spearman's Footrule, Reflection Distance, and the Diaconis–Graham Inequality

This module defines Spearman's footrule distance $D(\sigma_1, \sigma_2)$ and Cayley's reflection
distance $T(\sigma_1, \sigma_2)$ on `Equiv.Perm (Fin n)`, characterizes $T$ as the minimum length
of an arbitrary transposition factorization, and proves the Diaconis–Graham sandwich inequalities
$$d_\tau(\sigma_1, \sigma_2) + T(\sigma_1, \sigma_2) \le D(\sigma_1, \sigma_2) \le
  2\,d_\tau(\sigma_1, \sigma_2)$$
together with code-transfer lemmas between Kendall space and footrule space.

## Main definitions

* `PaperLib.Equiv.Perm.footruleDist`: Spearman's footrule distance $D(\sigma_1, \sigma_2)$.
* `PaperLib.Equiv.Perm.reflectionDist`: Cayley's reflection distance $T(\sigma_1, \sigma_2)$.
* `PaperLib.Equiv.Perm.IsFootruleCode`: permutation codes with minimum footrule distance $d$.

## Main results

* `PaperLib.Equiv.Perm.isLeast_reflectionDist_swap_factors`: minimum transposition factorization
  length characterization of $T(\sigma_1, \sigma_2)$.
* `PaperLib.Equiv.Perm.footruleDist_le_two_mul_kendallDist`,
  `PaperLib.Equiv.Perm.kendallDist_add_reflectionDist_le_footruleDist`,
  `PaperLib.Equiv.Perm.kendallDist_le_footruleDist`,
  `PaperLib.Equiv.Perm.half_footruleDist_le_kendallDist_and_le`: the Diaconis–Graham sandwich
  inequalities relating $d_\tau$, $T$, and $D$.
* `PaperLib.Equiv.Perm.IsKendallCode.isFootruleCode`,
  `PaperLib.Equiv.Perm.IsFootruleCode.isKendallCode_div_two`: code-transfer lemmas between Kendall
  space and footrule space.

## References

* P. Diaconis and R. L. Graham, *Spearman's Footrule as a Measure of Disarray*, J. R. Stat. Soc.
  Ser. B **39** (1977), 262–268, DOI: `10.1111/j.2517-6161.1977.tb01624.x`.
* P. Diaconis, *Group Representations in Probability and Statistics*, Institute of Mathematical
  Statistics Lecture Notes — Monograph Series, Vol. 11, 1988, DOI: `10.1214/lnms/1215467407`.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge University Press, 1997,
  DOI: `10.1017/cbo9780511805967`.
-/

public section

namespace PaperLib.Equiv.Perm

open TauCeti
open _root_.Equiv _root_.Equiv.Perm

section FootruleAndReflection

variable {n : ℕ}

/-- Spearman's footrule distance
$D(\sigma_1, \sigma_2) = \sum_{i=0}^{n-1} |\sigma_1(i) - \sigma_2(i)|$ on `Equiv.Perm (Fin n)`. -/
@[expose]
def footruleDist (σ₁ σ₂ : Perm (Fin n)) : ℕ :=
  ∑ i : Fin n, ((σ₁ i : ℤ) - (σ₂ i : ℤ)).natAbs

/-- Unfolding equation for `footruleDist`. -/
theorem footruleDist_def (σ₁ σ₂ : Perm (Fin n)) :
    footruleDist σ₁ σ₂ = ∑ i : Fin n, ((σ₁ i : ℤ) - (σ₂ i : ℤ)).natAbs := rfl

@[simp, grind =]
theorem footruleDist_self (σ : Perm (Fin n)) : footruleDist σ σ = 0 := by
  simp [footruleDist]

/-- Symmetry of `footruleDist`. -/
theorem footruleDist_comm (σ₁ σ₂ : Perm (Fin n)) :
    footruleDist σ₁ σ₂ = footruleDist σ₂ σ₁ := by
  rw [footruleDist_def, footruleDist_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Int.natAbs_neg, neg_sub]

/-- `footruleDist` vanishes if and only if the two permutations are equal. -/
@[simp, grind =]
theorem footruleDist_eq_zero_iff {σ₁ σ₂ : Perm (Fin n)} :
    footruleDist σ₁ σ₂ = 0 ↔ σ₁ = σ₂ := by
  rw [footruleDist_def, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    ext i
    have hi := h i (Finset.mem_univ i)
    omega
  · rintro rfl _ _
    simp

/-- Triangle inequality for `footruleDist`. -/
theorem footruleDist_triangle (σ₁ σ₂ σ₃ : Perm (Fin n)) :
    footruleDist σ₁ σ₃ ≤ footruleDist σ₁ σ₂ + footruleDist σ₂ σ₃ := by
  rw [footruleDist_def, footruleDist_def, footruleDist_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h := Int.natAbs_add_le ((σ₁ i : ℤ) - (σ₂ i : ℤ)) ((σ₂ i : ℤ) - (σ₃ i : ℤ))
  simpa only [sub_add_sub_cancel] using h

@[simp, grind =]
theorem footruleDist_mul_right (σ₁ σ₂ τ : Perm (Fin n)) :
    footruleDist (σ₁ * τ) (σ₂ * τ) = footruleDist σ₁ σ₂ := by
  rw [footruleDist_def, footruleDist_def]
  exact Equiv.sum_comp τ fun i : Fin n ↦ ((σ₁ i : ℤ) - (σ₂ i : ℤ)).natAbs

/-- The reflection (Cayley) distance $T(\sigma_1, \sigma_2) = n - c(\sigma_2 \sigma_1^{-1})$, equal
to the minimum number of arbitrary transpositions needed to change $\sigma_1$ into $\sigma_2$. -/
noncomputable def reflectionDist (σ₁ σ₂ : Perm (Fin n)) : ℕ :=
  n - orbitCount (σ₂ * σ₁⁻¹)

/-- Unfolding equation for `reflectionDist`. -/
theorem reflectionDist_def (σ₁ σ₂ : Perm (Fin n)) :
    reflectionDist σ₁ σ₂ = n - orbitCount (σ₂ * σ₁⁻¹) := by
  unfold reflectionDist
  rfl

@[simp, grind =]
theorem reflectionDist_self (σ : Perm (Fin n)) : reflectionDist σ σ = 0 := by
  simp [reflectionDist]

@[simp, grind =]
theorem reflectionDist_mul_right (σ₁ σ₂ τ : Perm (Fin n)) :
    reflectionDist (σ₁ * τ) (σ₂ * τ) = reflectionDist σ₁ σ₂ := by
  rw [reflectionDist_def, reflectionDist_def, mul_inv_rev, mul_assoc,
    ← mul_assoc τ τ⁻¹ σ₁⁻¹, mul_inv_cancel, one_mul]

/-- Symmetry of `reflectionDist`. -/
theorem reflectionDist_comm (σ₁ σ₂ : Perm (Fin n)) :
    reflectionDist σ₁ σ₂ = reflectionDist σ₂ σ₁ := by
  have hinv : (σ₁ * σ₂⁻¹) = (σ₂ * σ₁⁻¹)⁻¹ := by group
  rw [reflectionDist_def, reflectionDist_def, hinv, orbitCount_inv]

/-- Triangle inequality for `reflectionDist`. -/
theorem reflectionDist_triangle (σ₁ σ₂ σ₃ : Perm (Fin n)) :
    reflectionDist σ₁ σ₃ ≤ reflectionDist σ₁ σ₂ + reflectionDist σ₂ σ₃ := by
  have hmul : (σ₃ * σ₁⁻¹) * (σ₁ * σ₂⁻¹) = σ₃ * σ₂⁻¹ := by group
  have hinv : σ₁ * σ₂⁻¹ = (σ₂ * σ₁⁻¹)⁻¹ := by group
  have horb := orbitCount_mul_add_orbitCount_le_orbitCount_add_card (σ₃ * σ₁⁻¹) (σ₁ * σ₂⁻¹)
  have hle₁ : orbitCount (σ₂ * σ₁⁻¹) ≤ n := by
    simpa [Nat.card_eq_fintype_card] using (σ₂ * σ₁⁻¹).orbitCount_le_card
  have hle₂ : orbitCount (σ₃ * σ₂⁻¹) ≤ n := by
    simpa [Nat.card_eq_fintype_card] using (σ₃ * σ₂⁻¹).orbitCount_le_card
  have hle₃ : orbitCount (σ₃ * σ₁⁻¹) ≤ n := by
    simpa [Nat.card_eq_fintype_card] using (σ₃ * σ₁⁻¹).orbitCount_le_card
  rw [hmul, hinv, orbitCount_inv, Nat.card_eq_fintype_card, Fintype.card_fin] at horb
  rw [reflectionDist_def, reflectionDist_def, reflectionDist_def]
  omega

/-- The reflection distance $T(\sigma_1, \sigma_2)$ is the least length of a list of transpositions
whose product transforms $\sigma_1$ into $\sigma_2$. -/
theorem isLeast_reflectionDist_swap_factors (σ₁ σ₂ : Perm (Fin n)) :
    IsLeast {m : ℕ | ∃ L : List (Perm (Fin n)),
      (∀ g ∈ L, g.IsSwap) ∧ L.prod * σ₁ = σ₂ ∧ L.length = m} (reflectionDist σ₁ σ₂) := by
  have hl := (σ₂ * σ₁⁻¹).isLeast_card_sub_orbitCount
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, ← reflectionDist_def] at hl
  have hset : {m : ℕ | ∃ L : List (Perm (Fin n)),
        (∀ g ∈ L, g.IsSwap) ∧ L.prod * σ₁ = σ₂ ∧ L.length = m} =
      {m : ℕ | ∃ L : List (Perm (Fin n)),
        (∀ g ∈ L, g.IsSwap) ∧ L.prod = σ₂ * σ₁⁻¹ ∧ L.length = m} := by
    ext m
    refine exists_congr fun L ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
    exact ⟨fun h ↦ by rw [← h, mul_assoc, mul_inv_cancel, mul_one],
      fun h ↦ by rw [h, mul_assoc, inv_mul_cancel, mul_one]⟩
  rwa [hset]

private lemma footruleDist_one_le_two_mul_kendallDist_one (σ : Perm (Fin n)) :
    footruleDist (1 : Perm (Fin n)) σ ≤ 2 * kendallDist (1 : Perm (Fin n)) σ := by
  let invSet : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1
  have hinv_eq : kendallDist (1 : Perm (Fin n)) σ = invSet.card := by
    simp [kendallDist_def, invSet]
  have hcard_lt : ∀ a : Fin n, (Finset.univ.filter fun x : Fin n ↦ x < a).card = (a : ℕ) :=
    fun a ↦ by
      have himg : ((Finset.univ.filter fun x : Fin n ↦ x < a).image Fin.val) =
          Finset.range a.val := by
        ext m
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range, Fin.lt_def]
        exact ⟨fun ⟨s, hs, hm⟩ ↦ by omega,
          fun hm ↦ ⟨⟨m, lt_trans hm a.isLt⟩, hm, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
  have hterm : ∀ i : Fin n, (((1 : Perm (Fin n)) i : ℤ) - (σ i : ℤ)).natAbs ≤
      (invSet.filter fun p ↦ p.1 = i).card + (invSet.filter fun p ↦ p.2 = i).card := by
    intro i
    simp only [Perm.one_apply]
    rcases lt_trichotomy (σ i) i with hlt | heq | hgt
    · have habs : ((i : ℤ) - (σ i : ℤ)).natAbs = (i : ℕ) - (σ i : ℕ) := by
        have : (σ i : ℕ) < (i : ℕ) := hlt; omega
      rw [habs]
      let A := Finset.univ.filter fun j : Fin n ↦ j < i
      let B := A.filter fun j : Fin n ↦ σ j < σ i
      let C := A.filter fun j : Fin n ↦ ¬ σ j < σ i
      have hpart := Finset.card_filter_add_card_filter_not (s := A) (fun j : Fin n ↦ σ j < σ i)
      have hA : A.card = (i : ℕ) := hcard_lt i
      have hB : B.card ≤ (σ i : ℕ) := by
        have hinj : (B.image σ).card = B.card := Finset.card_image_of_injective B σ.injective
        have hsub : B.image σ ⊆ Finset.univ.filter fun v : Fin n ↦ v < σ i := by
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
        rw [← hinj, ← hcard_lt (σ i)]
        exact Finset.card_le_card hsub
      have hC_sub : C.card ≤ (invSet.filter fun p ↦ p.2 = i).card := by
        refine Finset.card_le_card_of_injOn (fun j ↦ (j, i)) ?_ (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)
        intro j hj
        rcases Finset.mem_filter.mp hj with ⟨hjA, hnot⟩
        have hji : j < i := (Finset.mem_filter.mp hjA).2
        have hgt_σ : σ i < σ j :=
          lt_of_le_of_ne (not_lt.mp hnot) (σ.injective.ne (ne_of_lt hji)).symm
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji, hgt_σ⟩, rfl⟩
      dsimp only [B, C] at hB hC_sub
      omega
    · rw [heq]; simp
    · have habs : ((i : ℤ) - (σ i : ℤ)).natAbs = (σ i : ℕ) - (i : ℕ) := by
        have : (i : ℕ) < (σ i : ℕ) := hgt; omega
      rw [habs]
      let V := Finset.univ.filter fun v : Fin n ↦ v < σ i
      let B := V.filter fun v : Fin n ↦ σ⁻¹ v < i
      let C := V.filter fun v : Fin n ↦ ¬ σ⁻¹ v < i
      have hpart := Finset.card_filter_add_card_filter_not (s := V) (fun v : Fin n ↦ σ⁻¹ v < i)
      have hV : V.card = (σ i : ℕ) := hcard_lt (σ i)
      have hB : B.card ≤ (i : ℕ) := by
        have hinj : (B.image (⇑(σ⁻¹))).card = B.card :=
          Finset.card_image_of_injective B σ⁻¹.injective
        have hsub : B.image (⇑(σ⁻¹)) ⊆ Finset.univ.filter fun j : Fin n ↦ j < i := by
          intro j hj
          rcases Finset.mem_image.mp hj with ⟨v, hv, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
        rw [← hinj, ← hcard_lt i]
        exact Finset.card_le_card hsub
      have hC_sub : C.card ≤ (invSet.filter fun p ↦ p.1 = i).card := by
        refine Finset.card_le_card_of_injOn (fun v ↦ (i, σ⁻¹ v)) ?_
          (fun _ _ _ _ h ↦ σ⁻¹.injective (Prod.mk.inj h).2)
        intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvV, hnot⟩
        have hv_lt : v < σ i := (Finset.mem_filter.mp hvV).2
        have hij_ne : σ⁻¹ v ≠ i := fun h ↦ (ne_of_lt hv_lt) (by simpa using congrArg σ h)
        have hij_lt : i < σ⁻¹ v := lt_of_le_of_ne (not_lt.mp hnot) hij_ne.symm
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij_lt, ?_⟩, rfl⟩
        simpa using hv_lt
      dsimp only [B, C] at hB hC_sub
      omega
  rw [footruleDist_def, hinv_eq]
  have hsum1 : (∑ i : Fin n, (invSet.filter fun p ↦ p.1 = i).card) = invSet.card := by
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]; simp
  have hsum2 : (∑ i : Fin n, (invSet.filter fun p ↦ p.2 = i).card) = invSet.card := by
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]; simp
  calc ∑ i : Fin n, (((1 : Perm (Fin n)) i : ℤ) - (σ i : ℤ)).natAbs
      ≤ ∑ i : Fin n, ((invSet.filter fun p ↦ p.1 = i).card +
          (invSet.filter fun p ↦ p.2 = i).card) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = invSet.card + invSet.card := by rw [Finset.sum_add_distrib, hsum1, hsum2]
    _ = 2 * invSet.card := (two_mul _).symm

/-- Diaconis–Graham lower bound: $D(\sigma_1, \sigma_2) \le 2 d_\tau(\sigma_1, \sigma_2)$ for all
$\sigma_1, \sigma_2 \in \mathfrak{S}_n$. -/
theorem footruleDist_le_two_mul_kendallDist (σ₁ σ₂ : Perm (Fin n)) :
    footruleDist σ₁ σ₂ ≤ 2 * kendallDist σ₁ σ₂ := by
  have h1 := footruleDist_mul_right σ₁ σ₂ σ₁⁻¹
  have h2 := kendallDist_mul_right σ₁ σ₂ σ₁⁻¹
  rw [mul_inv_cancel] at h1 h2
  rw [← h1, ← h2]
  exact footruleDist_one_le_two_mul_kendallDist_one (σ₂ * σ₁⁻¹)

private lemma touchFiber_sum_le {n : ℕ} (σ : Perm (Fin n)) (i : Fin n)
    (hfix_lt : ∀ k : Fin n, k < i → σ k = k)
    (hi_lt_a : i < σ i) (hi_lt_j : i < σ⁻¹ i) :
    let a := σ i
    let j := σ⁻¹ i
    let σ' := σ * Equiv.swap i j
    let M := Finset.univ.filter fun k : Fin n ↦ i < k ∧ k < j ∧ σ k < a
    let U := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2
    let P_touch := U.filter fun p ↦ p ≠ (i, j) ∧ (p.1 = i ∨ p.1 = j ∨ p.2 = i ∨ p.2 = j)
    let K := Finset.univ.filter fun k : Fin n ↦ k ≠ i ∧ k ≠ j
    let fib (k : Fin n) : Finset (Fin n × Fin n) := P_touch.filter fun p ↦ p.1 = k ∨ p.2 = k
    ∀ k ∈ K,
      (∑ p ∈ fib k, if σ p.2 < σ p.1 then 1 else 0) ≤
        (∑ p ∈ fib k, if σ' p.2 < σ' p.1 then 1 else 0) + (if k ∈ M then 2 else 0) := by
  intro a j σ' M U P_touch K fib k hk
  have hσi_ne : σ i ≠ i := ne_of_gt hi_lt_a
  have hσj : σ j = i := by simp [j]
  have hσ'_i : σ' i = i := by simp [σ', Equiv.swap_apply_left, hσj]
  have hσ'_j : σ' j = a := by simp [σ', Equiv.swap_apply_right, a]
  have hσ'_other : ∀ k : Fin n, k ≠ i → k ≠ j → σ' k = σ k := fun k hki hkj ↦ by
    simp [σ', Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hk_gt_i : ∀ k : Fin n, i < k → k ≠ j → i < σ k := fun k hik hkj ↦ by
    rcases lt_trichotomy (σ k) i with hlt | heq | hgt
    · exact (lt_asymm hik (σ.injective (hfix_lt (σ k) hlt) ▸ hlt)).elim
    · exact (hkj (σ.injective (heq.trans hσj.symm))).elim
    · exact hgt
  rcases (Finset.mem_filter.mp hk).2 with ⟨hki, hkj⟩
  rcases lt_or_gt_of_ne hki with hlt_i | hgt_i
  · have hlt_j : k < j := lt_trans hlt_i hi_lt_j
    have hfib_eq : fib k = {(k, i), (k, j)} := by
      ext ⟨u, v⟩
      simp only [fib, P_touch, U, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨huv, _, ht⟩, rfl | rfl⟩
        · rcases ht with rfl | rfl | rfl | rfl
          · exact (hki rfl).elim
          · exact (hkj rfl).elim
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · rcases ht with rfl | rfl | rfl | rfl
          · exact (lt_asymm hlt_i huv).elim
          · exact (lt_asymm hlt_j huv).elim
          · exact (hki rfl).elim
          · exact (hkj rfl).elim
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨hlt_i, fun h ↦ hki (Prod.mk.inj h).1,
            Or.inr (Or.inr (Or.inl rfl))⟩, Or.inl rfl⟩
        · exact ⟨⟨hlt_j, fun h ↦ hki (Prod.mk.inj h).1,
            Or.inr (Or.inr (Or.inr rfl))⟩, Or.inl rfl⟩
    have hp_ne : ((k, i) : Fin n × Fin n) ≠ (k, j) :=
      fun h ↦ ne_of_lt hi_lt_j (Prod.mk.inj h).2
    rw [hfib_eq, Finset.sum_pair hp_ne, Finset.sum_pair hp_ne]
    have hσk : σ k = k := hfix_lt k hlt_i
    have hσ'k : σ' k = k := (hσ'_other k hki hkj).trans hσk
    simp [hσk, hσ'k, hσj, hσ'_i, hσ'_j, a, not_lt_of_gt (lt_trans hlt_i hi_lt_a),
      not_lt_of_gt hlt_i]
  · rcases lt_or_gt_of_ne hkj with hlt_j | hgt_j
    · have hfib_eq : fib k = {(i, k), (k, j)} := by
        ext ⟨u, v⟩
        simp only [fib, P_touch, U, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨huv, _, ht⟩, rfl | rfl⟩
          · rcases ht with rfl | rfl | rfl | rfl
            · exact (hki rfl).elim
            · exact (hkj rfl).elim
            · exact (lt_asymm hgt_i huv).elim
            · exact Or.inr ⟨rfl, rfl⟩
          · rcases ht with rfl | rfl | rfl | rfl
            · exact Or.inl ⟨rfl, rfl⟩
            · exact (lt_asymm hlt_j huv).elim
            · exact (hki rfl).elim
            · exact (hkj rfl).elim
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨hgt_i, fun h ↦ hkj (Prod.mk.inj h).2, Or.inl rfl⟩, Or.inr rfl⟩
          · exact ⟨⟨hlt_j, fun h ↦ hki (Prod.mk.inj h).1,
              Or.inr (Or.inr (Or.inr rfl))⟩, Or.inl rfl⟩
      have hp_ne : ((i, k) : Fin n × Fin n) ≠ (k, j) :=
        fun h ↦ hki (Prod.mk.inj h).1.symm
      rw [hfib_eq, Finset.sum_pair hp_ne, Finset.sum_pair hp_ne]
      have hσ'k : σ' k = σ k := hσ'_other k hki hkj
      have hik_σ : i < σ k := hk_gt_i k hgt_i hkj
      have hne_a : σ k ≠ a := σ.injective.ne hki
      by_cases hka : σ k < a
      · have hkM : k ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt_i, hlt_j, hka⟩
        simp [hσ'k, hσj, hσ'_i, hσ'_j, a, hka, hik_σ, hkM, not_lt_of_gt hik_σ,
          not_lt_of_gt hka]
      · have hkM : k ∉ M := fun hm ↦ hka (Finset.mem_filter.mp hm).2.2.2
        have ha_lt : a < σ k := lt_of_le_of_ne (not_lt.mp hka) hne_a.symm
        simp [hσ'k, hσj, hσ'_i, hσ'_j, a, hka, hik_σ, hkM, ha_lt, not_lt_of_gt hik_σ]
    · have hfib_eq : fib k = {(i, k), (j, k)} := by
        ext ⟨u, v⟩
        simp only [fib, P_touch, U, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨huv, _, ht⟩, rfl | rfl⟩
          · rcases ht with rfl | rfl | rfl | rfl
            · exact (hki rfl).elim
            · exact (hkj rfl).elim
            · exact (lt_asymm hgt_i huv).elim
            · exact (lt_asymm hgt_j huv).elim
          · rcases ht with rfl | rfl | rfl | rfl
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact (hki rfl).elim
            · exact (hkj rfl).elim
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨hgt_i, fun h ↦ hkj (Prod.mk.inj h).2, Or.inl rfl⟩, Or.inr rfl⟩
          · exact ⟨⟨hgt_j, fun h ↦ (ne_of_lt hi_lt_j) (Prod.mk.inj h).1.symm,
              Or.inr (Or.inl rfl)⟩, Or.inr rfl⟩
      have hp_ne : ((i, k) : Fin n × Fin n) ≠ (j, k) :=
        fun h ↦ ne_of_lt hi_lt_j (Prod.mk.inj h).1
      rw [hfib_eq, Finset.sum_pair hp_ne, Finset.sum_pair hp_ne]
      have hσ'k : σ' k = σ k := hσ'_other k hki hkj
      simp only [hσ'k, hσj, hσ'_i, hσ'_j, a]
      omega

private lemma kendallDist_step_le_of_min_moved {n : ℕ} (σ : Perm (Fin n)) (i : Fin n)
    (hfix_lt : ∀ k : Fin n, k < i → σ k = k)
    (hi_lt_a : i < σ i) (hi_lt_j : i < σ⁻¹ i) :
    kendallDist (1 : Perm (Fin n)) σ ≤
      kendallDist (1 : Perm (Fin n)) (σ * Equiv.swap i (σ⁻¹ i)) + 1 +
        2 * (Finset.univ.filter fun k : Fin n ↦ i < k ∧ k < σ⁻¹ i ∧ σ k < σ i).card := by
  set a := σ i
  set j := σ⁻¹ i
  set σ' := σ * Equiv.swap i j
  set M := Finset.univ.filter fun k : Fin n ↦ i < k ∧ k < j ∧ σ k < a
  have hσj : σ j = i := by simp [j]
  have hσ'_i : σ' i = i := by simp [σ', Equiv.swap_apply_left, hσj]
  have hσ'_j : σ' j = a := by simp [σ', Equiv.swap_apply_right, a]
  have hσ'_other : ∀ k : Fin n, k ≠ i → k ≠ j → σ' k = σ k := fun k hki hkj ↦ by
    simp [σ', Equiv.swap_apply_of_ne_of_ne hki hkj]
  let U := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2
  have hkd : ∀ τ : Perm (Fin n), kendallDist (1 : Perm (Fin n)) τ =
      ∑ p ∈ U, (if τ p.2 < τ p.1 then 1 else 0) := fun τ ↦ by
    rw [kendallDist_def, inv_one, mul_one, Finset.card_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ⟨u, v⟩ _ ↦ ?_
    by_cases huv : u < v <;> simp [huv]
  rw [hkd σ, hkd σ']
  let P₀ := U.filter fun p ↦ p.1 ≠ i ∧ p.1 ≠ j ∧ p.2 ≠ i ∧ p.2 ≠ j
  let P_pair : Finset (Fin n × Fin n) := {(i, j)}
  let P_touch := U.filter fun p ↦ p ≠ (i, j) ∧ (p.1 = i ∨ p.1 = j ∨ p.2 = i ∨ p.2 = j)
  have hpartU : U = P₀ ∪ (P_pair ∪ P_touch) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, U, P₀, P_pair,
      P_touch, Finset.mem_univ, true_and]
    constructor
    · intro huv
      by_cases h0 : u ≠ i ∧ u ≠ j ∧ v ≠ i ∧ v ≠ j
      · exact Or.inl ⟨huv, h0⟩
      · right
        by_cases hp : (u, v) = (i, j)
        · exact Or.inl hp
        · exact Or.inr ⟨huv, hp, by tauto⟩
    · rintro (⟨huv, _⟩ | hp | ⟨huv, _⟩)
      · exact huv
      · cases hp; exact hi_lt_j
      · exact huv
  have hdisj1 : _root_.Disjoint P₀ (P_pair ∪ P_touch) := by
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ h0 h12
    rcases (Finset.mem_filter.mp h0).2 with ⟨h1, h2, h3, h4⟩
    rcases Finset.mem_union.mp h12 with hp | ht
    · cases Finset.mem_singleton.mp hp; exact h1 rfl
    · rcases (Finset.mem_filter.mp ht).2.2 with rfl | rfl | rfl | rfl <;> tauto
  have hdisj2 : _root_.Disjoint P_pair P_touch := by
    rw [Finset.disjoint_left]
    intro p hp ht
    rw [Finset.mem_singleton.mp hp] at ht
    exact (Finset.mem_filter.mp ht).2.1 rfl
  have hsumU : ∀ f : Fin n × Fin n → ℕ,
      (∑ p ∈ U, f p) = (∑ p ∈ P₀, f p) + f (i, j) + (∑ p ∈ P_touch, f p) := fun f ↦ by
    rw [hpartU, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton,
      add_assoc]
  rw [hsumU, hsumU]
  have hP₀ : (∑ p ∈ P₀, if σ p.2 < σ p.1 then 1 else 0) =
      ∑ p ∈ P₀, if σ' p.2 < σ' p.1 then 1 else 0 := by
    refine Finset.sum_congr rfl fun ⟨u, v⟩ hp ↦ ?_
    rcases (Finset.mem_filter.mp hp).2 with ⟨hu1, hu2, hv1, hv2⟩
    rw [hσ'_other u hu1 hu2, hσ'_other v hv1 hv2]
  have hPij_σ : (if σ j < σ i then 1 else 0) = 1 := by simp [hσj, a, hi_lt_a]
  have hPij_σ' : (if σ' j < σ' i then 1 else 0) = 0 := by
    rw [hσ'_i, hσ'_j, ite_eq_right_iff]
    exact fun hlt ↦ (lt_asymm hi_lt_a hlt).elim
  let K := Finset.univ.filter fun k : Fin n ↦ k ≠ i ∧ k ≠ j
  let fib (k : Fin n) : Finset (Fin n × Fin n) :=
    P_touch.filter fun p ↦ p.1 = k ∨ p.2 = k
  have hPtouch_fib : ∀ f : Fin n × Fin n → ℕ,
      (∑ p ∈ P_touch, f p) = ∑ k ∈ K, ∑ p ∈ fib k, f p := fun f ↦ by
    have hbiU : P_touch = K.biUnion fib := by
      ext ⟨u, v⟩
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, K, fib,
        P_touch, U]
      constructor
      · rintro ⟨huv, hne_ij, htouch⟩
        rcases htouch with rfl | rfl | rfl | rfl
        · refine ⟨v, ⟨(ne_of_lt huv).symm, fun hvj ↦ hne_ij (by subst hvj; rfl)⟩,
            ⟨huv, hne_ij, Or.inl rfl⟩, Or.inr rfl⟩
        · refine ⟨v, ⟨fun hvi ↦ lt_asymm hi_lt_j (hvi ▸ huv), (ne_of_lt huv).symm⟩,
            ⟨huv, hne_ij, Or.inr (Or.inl rfl)⟩, Or.inr rfl⟩
        · refine ⟨u, ⟨ne_of_lt huv, fun huj ↦ lt_asymm hi_lt_j (huj ▸ huv)⟩,
            ⟨huv, hne_ij, Or.inr (Or.inr (Or.inl rfl))⟩, Or.inl rfl⟩
        · refine ⟨u, ⟨fun hui ↦ hne_ij (by subst hui; rfl), ne_of_lt huv⟩,
            ⟨huv, hne_ij, Or.inr (Or.inr (Or.inr rfl))⟩, Or.inl rfl⟩
      · rintro ⟨_, _, hp, _⟩; exact hp
    rw [hbiU, Finset.sum_biUnion]
    intro k₁ hk₁ k₂ hk₂ hne
    change _root_.Disjoint (fib k₁) (fib k₂)
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ h₁ h₂
    rcases (Finset.mem_filter.mp hk₁).2 with ⟨hk₁i, hk₁j⟩
    rcases (Finset.mem_filter.mp hk₂).2 with ⟨hk₂i, hk₂j⟩
    rcases (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2.2 with
        rfl | rfl | rfl | rfl <;>
      rcases (Finset.mem_filter.mp h₁).2 with h1a | h1b <;>
      rcases (Finset.mem_filter.mp h₂).2 with h2a | h2b <;>
      subst_vars <;> tauto
  rw [hPtouch_fib, hPtouch_fib]
  have hfib_step : ∀ k ∈ K,
      (∑ p ∈ fib k, if σ p.2 < σ p.1 then 1 else 0) ≤
        (∑ p ∈ fib k, if σ' p.2 < σ' p.1 then 1 else 0) + (if k ∈ M then 2 else 0) :=
    touchFiber_sum_le σ i hfix_lt hi_lt_a hi_lt_j
  have hsum_M : (∑ k ∈ K, if k ∈ M then 2 else 0) = 2 * M.card := by
    have hsubM : M ⊆ K := fun k hk ↦ by
      rcases (Finset.mem_filter.mp hk).2 with ⟨hik, hkj, _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ne_of_lt hik).symm, ne_of_lt hkj⟩
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsubM,
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_touch := Finset.sum_le_sum hfib_step
  rw [Finset.sum_add_distrib, hsum_M] at hsum_touch
  rw [hP₀, hPij_σ, hPij_σ']
  omega

private lemma kendallDist_one_add_reflectionDist_one_le_footruleDist_one :
    ∀ (m : ℕ) (σ : Perm (Fin n)), reflectionDist (1 : Perm (Fin n)) σ = m →
      kendallDist (1 : Perm (Fin n)) σ + reflectionDist (1 : Perm (Fin n)) σ ≤
        footruleDist (1 : Perm (Fin n)) σ
  | 0, σ, hm => by
      have horb_le : orbitCount σ ≤ n := by
        simpa [Nat.card_eq_fintype_card] using σ.orbitCount_le_card
      rw [reflectionDist_def, inv_one, mul_one] at hm
      have horb_eq : orbitCount σ = n := by omega
      have hσ1 : σ = 1 := by
        obtain ⟨L, _, hprod, hlen⟩ := σ.exists_isSwap_list_prod_eq_and_orbitCount_add_length_eq_card
        rw [Nat.card_eq_fintype_card, Fintype.card_fin, horb_eq] at hlen
        have hnil : L = [] := List.length_eq_zero_iff.mp (by omega)
        rw [← hprod, hnil, List.prod_nil]
      subst hσ1
      simp
  | m + 1, σ, hm => by
      have hne1 : σ ≠ 1 := by rintro rfl; simp at hm
      let S := Finset.univ.filter fun k : Fin n ↦ σ k ≠ k
      have hS : S.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply hne1
        refine Perm.ext fun k ↦ ?_
        have hk : k ∉ S := by simp [hempty]
        simpa [S] using hk
      let i := S.min' hS
      have hσi_ne : σ i ≠ i := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
      have hfix_lt : ∀ k : Fin n, k < i → σ k = k := fun k hk ↦ by
        by_contra hne
        exact not_le_of_gt hk (Finset.min'_le S k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
      have hi_lt_a : i < σ i := by
        rcases lt_trichotomy (σ i) i with hlt | heq | hgt
        · exact (hσi_ne (σ.injective (hfix_lt (σ i) hlt))).elim
        · exact (hσi_ne heq).elim
        · exact hgt
      let a := σ i
      let j := σ⁻¹ i
      have hσj : σ j = i := by simp [j]
      have hi_lt_j : i < j := by
        rcases lt_trichotomy j i with hlt | heq | hgt
        · have := hfix_lt j hlt; rw [hσj] at this; exact (ne_of_lt hlt this.symm).elim
        · rw [heq] at hσj; exact (hσi_ne hσj).elim
        · exact hgt
      let σ' := σ * Equiv.swap i j
      have hcycle : σ.SameCycle i j := ⟨-1, by simp [j]⟩
      have horb' : orbitCount σ' = orbitCount σ + 1 :=
        orbitCount_mul_swap_of_sameCycle (ne_of_lt hi_lt_j) hcycle
      have hrefl' : reflectionDist (1 : Perm (Fin n)) σ' = m := by
        rw [reflectionDist_def, inv_one, mul_one] at hm ⊢; rw [horb']; omega
      have ih := kendallDist_one_add_reflectionDist_one_le_footruleDist_one m σ' hrefl'
      have hσ'_i : σ' i = i := by simp [σ', Equiv.swap_apply_left, hσj]
      have hσ'_j : σ' j = a := by simp [σ', Equiv.swap_apply_right, a]
      have hσ'_other : ∀ k : Fin n, k ≠ i → k ≠ j → σ' k = σ k := fun k hki hkj ↦ by
        simp [σ', Equiv.swap_apply_of_ne_of_ne hki hkj]
      have hD_diff : footruleDist (1 : Perm (Fin n)) σ =
          footruleDist (1 : Perm (Fin n)) σ' +
            2 * min ((a : ℕ) - (i : ℕ)) ((j : ℕ) - (i : ℕ)) := by
        rw [footruleDist_def, footruleDist_def]
        have hpair : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_sdiff hpair, ← Finset.sum_sdiff (s₁ := {i, j}) hpair]
        have hsdiff_eq :
            (∑ k ∈ Finset.univ \ {i, j}, (((1 : Perm (Fin n)) k : ℤ) - (σ k : ℤ)).natAbs) =
            ∑ k ∈ Finset.univ \ {i, j}, (((1 : Perm (Fin n)) k : ℤ) - (σ' k : ℤ)).natAbs := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk' := (Finset.mem_sdiff.mp hk).2
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk'
          rw [hσ'_other k hk'.1 hk'.2]
        rw [hsdiff_eq, Finset.sum_pair (ne_of_lt hi_lt_j), Finset.sum_pair (ne_of_lt hi_lt_j)]
        simp only [Perm.one_apply, hσ'_i, hσ'_j, hσj]
        have : (i : ℕ) < (a : ℕ) := hi_lt_a
        have : (i : ℕ) < (j : ℕ) := hi_lt_j
        omega
      let M := Finset.univ.filter fun k : Fin n ↦ i < k ∧ k < j ∧ σ k < a
      have hk_gt_i : ∀ k : Fin n, i < k → k ≠ j → i < σ k := fun k hik hkj ↦ by
        rcases lt_trichotomy (σ k) i with hlt | heq | hgt
        · exact (lt_asymm hik (σ.injective (hfix_lt (σ k) hlt) ▸ hlt)).elim
        · exact (hkj (σ.injective (heq.trans hσj.symm))).elim
        · exact hgt
      have hM_lt_j : M.card + 1 ≤ (j : ℕ) - (i : ℕ) := by
        have hbij : M.card ≤ (Finset.Ioo (i : ℕ) (j : ℕ)).card := by
          refine Finset.card_le_card_of_injOn (fun k : Fin n ↦ (k : ℕ)) ?_
            (fun _ _ _ _ h ↦ Fin.ext h)
          intro k hk
          rcases (Finset.mem_filter.mp hk).2 with ⟨hik, hkj, _⟩
          exact Finset.mem_Ioo.mpr ⟨hik, hkj⟩
        rw [Nat.card_Ioo] at hbij
        have : (i : ℕ) < (j : ℕ) := hi_lt_j
        omega
      have hM_lt_a : M.card + 1 ≤ (a : ℕ) - (i : ℕ) := by
        have hbij : M.card ≤ (Finset.Ioo (i : ℕ) (a : ℕ)).card := by
          refine Finset.card_le_card_of_injOn (fun k : Fin n ↦ (σ k : ℕ)) ?_
            (fun _ _ _ _ h ↦ σ.injective (Fin.ext h))
          intro k hk
          rcases (Finset.mem_filter.mp hk).2 with ⟨hik, hkj, hka⟩
          exact Finset.mem_Ioo.mpr ⟨hk_gt_i k hik (ne_of_lt hkj), hka⟩
        rw [Nat.card_Ioo] at hbij
        have : (i : ℕ) < (a : ℕ) := hi_lt_a
        omega
      have hinv_le : kendallDist (1 : Perm (Fin n)) σ ≤
          kendallDist (1 : Perm (Fin n)) σ' + 1 + 2 * M.card :=
        kendallDist_step_le_of_min_moved σ i hfix_lt hi_lt_a hi_lt_j
      have hmin_ge : M.card + 1 ≤ min ((a : ℕ) - (i : ℕ)) ((j : ℕ) - (i : ℕ)) :=
        le_min hM_lt_a hM_lt_j
      rw [hrefl'] at ih
      rw [hm, hD_diff]
      omega

/-- Strong Diaconis–Graham upper bound:
$d_\tau(\sigma_1, \sigma_2) + T(\sigma_1, \sigma_2) \le D(\sigma_1, \sigma_2)$ for all
$\sigma_1, \sigma_2 \in \mathfrak{S}_n$. -/
theorem kendallDist_add_reflectionDist_le_footruleDist (σ₁ σ₂ : Perm (Fin n)) :
    kendallDist σ₁ σ₂ + reflectionDist σ₁ σ₂ ≤ footruleDist σ₁ σ₂ := by
  have h1 := kendallDist_mul_right σ₁ σ₂ σ₁⁻¹
  have h2 := reflectionDist_mul_right σ₁ σ₂ σ₁⁻¹
  have h3 := footruleDist_mul_right σ₁ σ₂ σ₁⁻¹
  rw [mul_inv_cancel] at h1 h2 h3
  rw [← h1, ← h2, ← h3]
  exact kendallDist_one_add_reflectionDist_one_le_footruleDist_one _ (σ₂ * σ₁⁻¹) rfl

/-- Diaconis–Graham upper bound: $d_\tau(\sigma_1, \sigma_2) \le D(\sigma_1, \sigma_2)$ for all
$\sigma_1, \sigma_2 \in \mathfrak{S}_n$. -/
theorem kendallDist_le_footruleDist (σ₁ σ₂ : Perm (Fin n)) :
    kendallDist σ₁ σ₂ ≤ footruleDist σ₁ σ₂ :=
  le_trans (Nat.le_add_right _ _) (kendallDist_add_reflectionDist_le_footruleDist σ₁ σ₂)

/-- Real-valued two-sided Diaconis–Graham sandwich:
$\frac{1}{2} D(\sigma_1, \sigma_2) \le d_\tau(\sigma_1, \sigma_2) \le D(\sigma_1, \sigma_2)$. -/
theorem half_footruleDist_le_kendallDist_and_le (σ₁ σ₂ : Perm (Fin n)) :
    (footruleDist σ₁ σ₂ : ℝ) / 2 ≤ (kendallDist σ₁ σ₂ : ℝ) ∧
      (kendallDist σ₁ σ₂ : ℝ) ≤ (footruleDist σ₁ σ₂ : ℝ) := by
  refine ⟨?_, by exact_mod_cast kendallDist_le_footruleDist σ₁ σ₂⟩
  have h := footruleDist_le_two_mul_kendallDist σ₁ σ₂
  have hr : (footruleDist σ₁ σ₂ : ℝ) ≤ 2 * (kendallDist σ₁ σ₂ : ℝ) := by exact_mod_cast h
  linarith

/-- Positive and negative `[Nontrivial]` witnesses for the Diaconis–Graham inequality on
`Perm (Fin 4)`: equality holds at `Equiv.swap 0 3` ($5 + 1 = 6$), while strict inequality holds at
`Equiv.swap 0 2 * Equiv.swap 1 3` ($4 + 2 < 8$). -/
private theorem diaconisGraham_witnesses_fin_four :
    (∃ σ₁ σ₂ : Perm (Fin 4), σ₁ ≠ σ₂ ∧
      kendallDist σ₁ σ₂ + reflectionDist σ₁ σ₂ = footruleDist σ₁ σ₂) ∧
      (∃ σ₁ σ₂ : Perm (Fin 4),
        kendallDist σ₁ σ₂ + reflectionDist σ₁ σ₂ < footruleDist σ₁ σ₂) := by
  refine ⟨⟨1, Equiv.swap 0 3, by decide, ?_⟩, ⟨1, Equiv.swap 0 2 * Equiv.swap 1 3, ?_⟩⟩
  · have horb : orbitCount (Equiv.swap 0 3 : Perm (Fin 4)) = 3 := by
      have h := orbitCount_swap_add_one (α := Fin 4) (a := 0) (b := 3) (by decide)
      rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h; omega
    have hrefl : reflectionDist (1 : Perm (Fin 4)) (Equiv.swap 0 3) = 1 := by
      simp [reflectionDist, horb]
    have hkd : kendallDist (1 : Perm (Fin 4)) (Equiv.swap 0 3) = 5 := by decide
    have hfd : footruleDist (1 : Perm (Fin 4)) (Equiv.swap 0 3) = 6 := by decide
    omega
  · have hnot : ¬ (Equiv.swap 1 3 : Perm (Fin 4)).SameCycle 0 2 := by
      rintro ⟨z, hz⟩
      have hfix : ∀ m : ℤ, ((Equiv.swap 1 3 : Perm (Fin 4)) ^ m) 0 = 0 := fun m ↦ by
        induction m using Int.induction_on with
        | zero => rfl
        | succ k ih =>
          have hs0 : (Equiv.swap 1 3 : Perm (Fin 4)) 0 = 0 := by decide
          rw [zpow_add, zpow_one, Perm.mul_apply, hs0, ih]
        | pred k ih =>
          have hs0 : (Equiv.swap 1 3 : Perm (Fin 4))⁻¹ 0 = 0 := by decide
          rw [zpow_sub, zpow_one, Perm.mul_apply, hs0, ih]
      rw [hfix z] at hz
      exact absurd hz (by decide)
    have horb1 : orbitCount (Equiv.swap 1 3 : Perm (Fin 4)) = 3 := by
      have h := orbitCount_swap_add_one (α := Fin 4) (a := 1) (b := 3) (by decide)
      rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h; omega
    have horb2 : orbitCount (Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4)) = 2 := by
      have h := orbitCount_swap_mul_add_one_of_not_sameCycle hnot
      omega
    have hrefl :
        reflectionDist (1 : Perm (Fin 4)) (Equiv.swap 0 2 * Equiv.swap 1 3) = 2 := by
      simp [reflectionDist, horb2]
    have hkd : kendallDist (1 : Perm (Fin 4)) (Equiv.swap 0 2 * Equiv.swap 1 3) = 4 := by
      decide
    have hfd : footruleDist (1 : Perm (Fin 4)) (Equiv.swap 0 2 * Equiv.swap 1 3) = 8 := by
      decide
    omega

/-- A subset $C \subseteq \mathfrak{S}_n$ is a footrule permutation code of minimum distance $d$ if
every pair of distinct permutations in $C$ has footrule distance at least $d$. -/
@[expose]
def IsFootruleCode (d : ℕ) (C : Finset (Perm (Fin n))) : Prop :=
  (C : Set (Perm (Fin n))).Pairwise fun σ τ ↦ d ≤ footruleDist σ τ

/-- Explicit definition of `IsFootruleCode`. -/
theorem isFootruleCode_def (d : ℕ) (C : Finset (Perm (Fin n))) :
    IsFootruleCode d C = (C : Set (Perm (Fin n))).Pairwise fun σ τ ↦ d ≤ footruleDist σ τ := rfl

@[grind =]
theorem isFootruleCode_iff {d : ℕ} {C : Finset (Perm (Fin n))} :
    IsFootruleCode d C ↔ ∀ σ ∈ C, ∀ τ ∈ C, σ ≠ τ → d ≤ footruleDist σ τ := Iff.rfl

/-- Every Kendall code of minimum distance $d$ is also a footrule code of minimum distance $d$. -/
theorem IsKendallCode.isFootruleCode {d : ℕ} {C : Finset (Perm (Fin n))} (hC : IsKendallCode d C) :
    IsFootruleCode d C :=
  fun σ hσ τ hτ hne ↦ le_trans (hC hσ hτ hne) (kendallDist_le_footruleDist σ τ)

/-- Every footrule code of minimum distance $m$ is a Kendall code of minimum distance
$\lceil m / 2 \rceil = (m + 1) / 2$. -/
theorem IsFootruleCode.isKendallCode_div_two {m : ℕ} {C : Finset (Perm (Fin n))}
    (hC : IsFootruleCode m C) : IsKendallCode ((m + 1) / 2) C := by
  intro σ hσ τ hτ hne
  have hm := hC hσ hτ hne
  have h2 := footruleDist_le_two_mul_kendallDist σ τ
  omega

end FootruleAndReflection

end PaperLib.Equiv.Perm
