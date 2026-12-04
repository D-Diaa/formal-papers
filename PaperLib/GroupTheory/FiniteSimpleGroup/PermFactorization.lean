module

public import PaperLib.GroupTheory.FiniteSimpleGroup.DegreeSix
public import PaperLib.GroupTheory.FiniteSimpleGroup.PermSupport
public import PaperLib.GroupTheory.FiniteSimpleGroup.SolvableHomogeneous

import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Sylow
import TauCeti.GroupTheory.Perm.Jordan

/-!
# Shared Permutation-Factorization Helpers for Alternating Groups

This module develops shared permutation-factorization infrastructure used across the low-degree,
mid-degree, and large-degree cases of the Liebeck–Praeger–Saxl alternating factorization theorem,
including the homogeneous subfactor pair construction, transitivity transfer, Jordan prime-cycle
criteria, and stabilizer order bounds.

## Main declarations

- `Equiv.Perm.HasHomogeneousSubfactorPair`, `Equiv.Perm.HasHomogeneousSubfactorPair.symm`:
  unfolded form of the homogeneous subfactor pair case of `IsLPSAlternatingFactorizationCase`.
- `Equiv.Perm.hasHomogeneousSubfactorPair_of_fixer_right`,
  `Equiv.Perm.hasHomogeneousSubfactorPair_of_fixer_left`,
  `Equiv.Perm.hasHomogeneousSubfactorPair_of_restrict_ge_right`: constructing the homogeneous
  subfactor pair case from a setwise stabilizer containing the alternating fixer or restricting to
  at least $A_\Delta$.
- `Equiv.Perm.hasHomogeneousSubfactorPair_of_card_compl_le_two_right`,
  `Equiv.Perm.hasHomogeneousSubfactorPair_of_card_compl_le_two_left`: automatic homogeneous
  subfactor pair case when $|S^c| \le 2$ (e.g. $n = 6$, $|S| \in \{4, 5\}$).
- `Equiv.Perm.exists_stabilizes_of_not_isPretransitive`,
  `Equiv.Perm.isPretransitive_of_stabilizes_of_factorization`,
  `Equiv.Perm.isPretransitive_of_not_isPretransitive_of_factorization`: if one factor is
  intransitive, the other is transitive.
- `Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_prime_gt_half_le_sub_three`,
  `Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_sq_prime_le_sub_three`: Jordan's
  prime-cycle theorem packaged for order divisibility.
- `Equiv.Perm.card_inf_alternating_eq_or_two_mul`,
  `Equiv.Perm.card_dvd_card_restrict_mul_compl`,
  `Equiv.Perm.card_dvd_card_restrict_mul_factorial_compl`,
  `Equiv.Perm.card_alternatingGroup_fin`,
  `Equiv.Perm.half_factorial_dvd_mul_card_of_factorization`,
  `Equiv.Perm.card_dvd_prime_mul_pred_of_isPretransitive_of_isSolvable`: alternating-subgroup
  index, setwise stabilizer, and prime-degree solvable order bounds.
-/

@[expose] public section

namespace Equiv.Perm

section PermFactorizationCore

/-- Unfolded form of the homogeneous subfactor pair case of `IsLPSAlternatingFactorizationCase`:
there exist `1 ≤ k ≤ 5` and `π : Perm (Fin n)` such that `(H, K)` or `(K, H)` forms a
`k`-homogeneous / `A_{n-k}`-containing pair. -/
def HasHomogeneousSubfactorPair (n : ℕ) (H K : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (k : ℕ) (π : Perm (Fin n)), 1 ≤ k ∧ k ≤ 5 ∧
    (((∀ s t : Finset (Fin n), s.card = k → t.card = k → ∃ σ ∈ H, s.image σ = t) ∧
      (∀ σ : Perm (Fin n), σ ∈ alternatingGroup (Fin n) → (∀ i : Fin n, i.val < k → σ i = i) →
        σ ∈ K.map (MulAut.conj π).toMonoidHom) ∧
      (∀ σ ∈ K.map (MulAut.conj π).toMonoidHom, ∀ i : Fin n, i.val < k ↔ (σ i).val < k)) ∨
     ((∀ s t : Finset (Fin n), s.card = k → t.card = k → ∃ σ ∈ K, s.image σ = t) ∧
      (∀ σ : Perm (Fin n), σ ∈ alternatingGroup (Fin n) → (∀ i : Fin n, i.val < k → σ i = i) →
        σ ∈ H.map (MulAut.conj π).toMonoidHom) ∧
      (∀ σ ∈ H.map (MulAut.conj π).toMonoidHom, ∀ i : Fin n, i.val < k ↔ (σ i).val < k)))

/-- Symmetry of `HasHomogeneousSubfactorPair` in the two subgroup factors `H` and `K`. -/
theorem HasHomogeneousSubfactorPair.symm {n : ℕ} {H K : Subgroup (Perm (Fin n))}
    (h : HasHomogeneousSubfactorPair n H K) : HasHomogeneousSubfactorPair n K H := by
  obtain ⟨k, π, hk1, hk5, hpair⟩ := h
  exact ⟨k, π, hk1, hk5, hpair.symm⟩

/-- Construct `HasHomogeneousSubfactorPair n H K` when `K` stabilizes a `k`-subset `S`
(`1 ≤ k ≤ 5`) and contains every even permutation fixing `S` pointwise. -/
theorem hasHomogeneousSubfactorPair_of_fixer_right {n : ℕ} (hn : 3 ≤ n)
    {G H K : Subgroup (Perm (Fin n))} (hAG : alternatingGroup (Fin n) ≤ G)
    (hFact : (H.subgroupOf G).IsFactorization (K.subgroupOf G))
    {S : Finset (Fin n)} (hS1 : 1 ≤ S.card) (hS5 : S.card ≤ 5)
    (hKstab : ∀ σ ∈ K, ∀ x : Fin n, x ∈ S ↔ σ x ∈ S)
    (hKfix : ∀ σ ∈ alternatingGroup (Fin n), (∀ x ∈ S, σ x = x) → σ ∈ K) :
    HasHomogeneousSubfactorPair n H K := by
  have hKimg : ∀ σ ∈ K, S.image σ = S := fun σ hσ ↦
    image_eq_self_of_mem_finsetStab ((mem_finsetStab_iff S σ).mpr (hKstab σ hσ))
  have hHhom := isKHomogeneous_of_stabilizes_of_factorization hn hAG hFact rfl hKimg
  obtain ⟨π, hπ⟩ := exists_perm_image_eq_initial S rfl
  refine ⟨S.card, π, hS1, hS5, Or.inl ⟨hHhom, ?_, ?_⟩⟩
  · intro σ hσA hσfix
    let τ : Perm (Fin n) := π⁻¹ * σ * π
    have hτA : τ ∈ alternatingGroup (Fin n) := by
      rw [mem_alternatingGroup] at hσA ⊢
      simp [τ, map_mul, hσA]
    have hτfix : ∀ x ∈ S, τ x = x := fun x hx ↦ by
      have hlt : (π x).val < S.card := (hπ x).mp hx
      change π⁻¹ (σ (π x)) = x
      rw [hσfix (π x) hlt, Perm.inv_def, Equiv.symm_apply_apply]
    have hτK : τ ∈ K := hKfix τ hτA hτfix
    refine ⟨τ, hτK, ?_⟩
    change π * (π⁻¹ * σ * π) * π⁻¹ = σ
    group
  · rintro _ ⟨τ, hτK, rfl⟩ i
    change i.val < S.card ↔ (π (τ (π⁻¹ i))).val < S.card
    have h1 : i.val < S.card ↔ π⁻¹ i ∈ S := by
      have h := hπ (π⁻¹ i)
      rw [Perm.inv_def, Equiv.apply_symm_apply] at h
      exact h.symm
    exact h1.trans ((hKstab τ hτK (π⁻¹ i)).trans (hπ (τ (π⁻¹ i))))

/-- Symmetric version of `hasHomogeneousSubfactorPair_of_fixer_right` for `H`. -/
theorem hasHomogeneousSubfactorPair_of_fixer_left {n : ℕ} (hn : 3 ≤ n)
    {G H K : Subgroup (Perm (Fin n))} (hAG : alternatingGroup (Fin n) ≤ G)
    (hFact : (H.subgroupOf G).IsFactorization (K.subgroupOf G))
    {S : Finset (Fin n)} (hS1 : 1 ≤ S.card) (hS5 : S.card ≤ 5)
    (hHstab : ∀ σ ∈ H, ∀ x : Fin n, x ∈ S ↔ σ x ∈ S)
    (hHfix : ∀ σ ∈ alternatingGroup (Fin n), (∀ x ∈ S, σ x = x) → σ ∈ H) :
    HasHomogeneousSubfactorPair n H K :=
  (hasHomogeneousSubfactorPair_of_fixer_right hn hAG
    (Subgroup.isFactorization_comm.mp hFact) hS1 hS5 hHstab hHfix).symm

/-- Construct `HasHomogeneousSubfactorPair n H K` when `K` stabilizes `S` (`1 ≤ |S| ≤ 5`,
`|Sᶜ| ≥ 5`, `|S| < |Sᶜ|`) and `alternatingGroup Sᶜ ≤ (restrictStabHom Sᶜ K _).range`. -/
theorem hasHomogeneousSubfactorPair_of_restrict_ge_right {n : ℕ} (hn : 3 ≤ n)
    {G H K : Subgroup (Perm (Fin n))} (hAG : alternatingGroup (Fin n) ≤ G)
    (hFact : (H.subgroupOf G).IsFactorization (K.subgroupOf G))
    {S : Finset (Fin n)} (hS1 : 1 ≤ S.card) (hS5 : S.card ≤ 5)
    (hKstab : ∀ σ ∈ K, ∀ x : Fin n, x ∈ S ↔ σ x ∈ S)
    (hd : 5 ≤ Sᶜ.card) (hkd : S.card < Sᶜ.card)
    (hA : alternatingGroup ↥(Sᶜ) ≤
      (restrictStabHom Sᶜ K (fun g hg x ↦ by simp [hKstab g hg x])).range) :
    HasHomogeneousSubfactorPair n H K :=
  hasHomogeneousSubfactorPair_of_fixer_right hn hAG hFact hS1 hS5 hKstab
    (alternating_fixer_le_of_restrict_ge hKstab hd hkd hA)

/-- Automatic `HasHomogeneousSubfactorPair n H K` when `K` stabilizes `S` with `1 ≤ |S| ≤ 5`
and `|Sᶜ| ≤ 2`: any even permutation fixing `S` pointwise has support `⊆ Sᶜ` of size `≤ 2`, hence
is `1 ∈ K`. -/
theorem hasHomogeneousSubfactorPair_of_card_compl_le_two_right {n : ℕ} (hn : 3 ≤ n)
    {G H K : Subgroup (Perm (Fin n))} (hAG : alternatingGroup (Fin n) ≤ G)
    (hFact : (H.subgroupOf G).IsFactorization (K.subgroupOf G))
    {S : Finset (Fin n)} (hS1 : 1 ≤ S.card) (hS5 : S.card ≤ 5)
    (hSc : Sᶜ.card ≤ 2)
    (hKstab : ∀ σ ∈ K, ∀ x : Fin n, x ∈ S ↔ σ x ∈ S) :
    HasHomogeneousSubfactorPair n H K := by
  refine hasHomogeneousSubfactorPair_of_fixer_right hn hAG hFact hS1 hS5 hKstab ?_
  intro σ hσA hσfix
  have hsub : σ.support ⊆ Sᶜ := fun x hx ↦
    Finset.mem_compl.mpr fun hxS ↦ (Perm.mem_support.mp hx) (hσfix x hxS)
  have h1 : σ = 1 :=
    eq_one_of_mem_alternatingGroup_of_card_support_le_two hσA ((Finset.card_le_card hsub).trans hSc)
  exact h1 ▸ K.one_mem

/-- Symmetric version of `hasHomogeneousSubfactorPair_of_card_compl_le_two_right` for `H`. -/
theorem hasHomogeneousSubfactorPair_of_card_compl_le_two_left {n : ℕ} (hn : 3 ≤ n)
    {G H K : Subgroup (Perm (Fin n))} (hAG : alternatingGroup (Fin n) ≤ G)
    (hFact : (H.subgroupOf G).IsFactorization (K.subgroupOf G))
    {S : Finset (Fin n)} (hS1 : 1 ≤ S.card) (hS5 : S.card ≤ 5)
    (hSc : Sᶜ.card ≤ 2)
    (hHstab : ∀ σ ∈ H, ∀ x : Fin n, x ∈ S ↔ σ x ∈ S) :
    HasHomogeneousSubfactorPair n H K :=
  (hasHomogeneousSubfactorPair_of_card_compl_le_two_right hn hAG
    (Subgroup.isFactorization_comm.mp hFact) hS1 hS5 hSc hHstab).symm

/-- If `K` is intransitive on `Fin n`, then `K` stabilizes some nonempty proper subset
`S : Finset (Fin n)` with `1 ≤ S.card` and `S.card < n`. -/
theorem exists_stabilizes_of_not_isPretransitive {n : ℕ}
    {K : Subgroup (Perm (Fin n))} (hntr : ¬ MulAction.IsPretransitive K (Fin n)) :
    ∃ S : Finset (Fin n), 1 ≤ S.card ∧ S.card < n ∧
      ∀ σ ∈ K, ∀ x : Fin n, x ∈ S ↔ σ x ∈ S := by
  classical
  have hex : ∃ x : Fin n, MulAction.orbit K x ≠ _root_.Set.univ := by
    by_contra hall; push Not at hall
    apply hntr; constructor; intro x y
    have hy : y ∈ MulAction.orbit K x := (hall x) ▸ Set.mem_univ y
    exact hy
  obtain ⟨x, hx⟩ := hex
  let S : Finset (Fin n) := (MulAction.orbit K x).toFinset
  refine ⟨S, ?_, ?_, ?_⟩
  · exact Finset.card_pos.mpr ⟨x, Set.mem_toFinset.mpr (MulAction.mem_orbit_self x)⟩
  · by_contra hge
    have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
    have heq : S.card = Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
    have huniv : S = Finset.univ := Finset.eq_univ_of_card S heq
    apply hx; ext y; simp only [Set.mem_univ, iff_true]
    exact Set.mem_toFinset.mp (by change y ∈ S; rw [huniv]; exact Finset.mem_univ y)
  · intro σ hσ y
    simp only [S, Set.mem_toFinset]
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨⟨σ, hσ⟩ * a, rfl⟩
    · rintro ⟨a, ha⟩
      refine ⟨⟨σ, hσ⟩⁻¹ * a, ?_⟩
      change a.1 x = σ y at ha
      change σ⁻¹ (a.1 x) = y
      rw [ha, Perm.inv_def, Equiv.symm_apply_apply]

/-- If `G = H K` with `A_n ≤ G` (`3 ≤ n`) and `K` stabilizes a nontrivial proper subset `S`,
then `H` is transitive on `Fin n`. -/
theorem isPretransitive_of_stabilizes_of_factorization {n : ℕ} (hn : 3 ≤ n)
    {G H K : Subgroup (Perm (Fin n))} (hAG : alternatingGroup (Fin n) ≤ G)
    (hFact : (H.subgroupOf G).IsFactorization (K.subgroupOf G))
    {S : Finset (Fin n)} (hS1 : 1 ≤ S.card) (hSn : S.card < n)
    (hKstab : ∀ σ ∈ K, ∀ x : Fin n, x ∈ S ↔ σ x ∈ S) :
    MulAction.IsPretransitive H (Fin n) := by
  have h1hom : ∀ s t : Finset (Fin n), s.card = 1 → t.card = 1 → ∃ σ ∈ H, s.image σ = t := by
    by_cases hhalf : 2 * S.card ≤ n
    · have hKimg : ∀ σ ∈ K, S.image σ = S := fun σ hσ ↦
        image_eq_self_of_mem_finsetStab ((mem_finsetStab_iff S σ).mpr (hKstab σ hσ))
      have hHhom := isKHomogeneous_of_stabilizes_of_factorization hn hAG hFact rfl hKimg
      exact isKHomogeneous_of_le (k := 1) (m := S.card) hS1
        (by rw [Fintype.card_fin]; exact hhalf) hHhom
    · have hSc_card : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
      have hKstabC : ∀ σ ∈ K, ∀ x : Fin n, x ∈ Sᶜ ↔ σ x ∈ Sᶜ := fun σ hσ x ↦ by
        simp [hKstab σ hσ x]
      have hKimgC : ∀ σ ∈ K, Sᶜ.image σ = Sᶜ := fun σ hσ ↦
        image_eq_self_of_mem_finsetStab ((mem_finsetStab_iff Sᶜ σ).mpr (hKstabC σ hσ))
      have hHhomC := isKHomogeneous_of_stabilizes_of_factorization hn hAG hFact rfl hKimgC
      exact isKHomogeneous_of_le (k := 1) (m := Sᶜ.card) (by omega)
        (by rw [Fintype.card_fin]; omega) hHhomC
  constructor; intro x y
  obtain ⟨σ, hσ, himg⟩ := h1hom {x} {y} (Finset.card_singleton x) (Finset.card_singleton y)
  rw [Finset.image_singleton, Finset.singleton_inj] at himg
  exact ⟨⟨σ, hσ⟩, himg⟩

/-- In any factorization `G = H K` with `A_n ≤ G` (`3 ≤ n`), if `K` is intransitive, then
`H` is transitive. -/
theorem isPretransitive_of_not_isPretransitive_of_factorization {n : ℕ} (hn : 3 ≤ n)
    {G H K : Subgroup (Perm (Fin n))} (hAG : alternatingGroup (Fin n) ≤ G)
    (hFact : (H.subgroupOf G).IsFactorization (K.subgroupOf G))
    (hntr : ¬ MulAction.IsPretransitive K (Fin n)) :
    MulAction.IsPretransitive H (Fin n) := by
  obtain ⟨S, hS1, hSn, hKstab⟩ := exists_stabilizes_of_not_isPretransitive hntr
  exact isPretransitive_of_stabilizes_of_factorization hn hAG hFact hS1 hSn hKstab

/-- Jordan's prime-cycle theorem for `p > |α|/2` and `p + 3 ≤ |α|`: a primitive subgroup `H`
with `p ∣ |H|` contains `alternatingGroup α`. -/
theorem alternatingGroup_le_of_isPreprimitive_of_prime_gt_half_le_sub_three
    {α : Type*} [Fintype α] [DecidableEq α]
    {H : Subgroup (Perm α)} (hprim : MulAction.IsPreprimitive H α)
    {p : ℕ} (hp : p.Prime) (hgt : Fintype.card α < 2 * p)
    (hle : p + 3 ≤ Fintype.card α) (hdvd : p ∣ Nat.card H) :
    alternatingGroup α ≤ H := by
  obtain ⟨σ, hσH, hσcyc, hσcard⟩ := exists_isCycle_of_prime_dvd_card_gt_half hp hgt hdvd
  exact TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem hprim hp
    (by rwa [Nat.card_eq_fintype_card]) hσcyc hσcard hσH

/-- Jordan's prime-cycle theorem for `p^2 ∣ |H|` with odd prime `p`, `p + 3 ≤ |α| < 3 * p`:
a primitive subgroup `H` contains `alternatingGroup α`. -/
theorem alternatingGroup_le_of_isPreprimitive_of_sq_prime_le_sub_three
    {α : Type*} [Fintype α] [DecidableEq α]
    {H : Subgroup (Perm α)} (hprim : MulAction.IsPreprimitive H α)
    {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hlt : Fintype.card α < 3 * p)
    (hle : p + 3 ≤ Fintype.card α) (hdvd : p * p ∣ Nat.card H) :
    alternatingGroup α ≤ H := by
  obtain ⟨σ, hσH, hσcyc, hσcard⟩ :=
    exists_isCycle_of_sq_prime_dvd_card hp hp2 hlt (by rwa [sq])
  exact TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem hprim hp
    (by rwa [Nat.card_eq_fintype_card]) hσcyc hσcard hσH

/-- For any subgroup `H ≤ Perm α`, either `H ≤ alternatingGroup α` (so `|H ⊓ A| = |H|`) or
`2 * |H ⊓ A| = |H|`. -/
theorem card_inf_alternating_eq_or_two_mul {α : Type*} [Fintype α] [DecidableEq α]
    (H : Subgroup (Perm α)) :
    (H ≤ alternatingGroup α ∧ Nat.card ↥(H ⊓ alternatingGroup α) = Nat.card H) ∨
    (¬ H ≤ alternatingGroup α ∧ 2 * Nat.card ↥(H ⊓ alternatingGroup α) = Nat.card H) := by
  by_cases hle : H ≤ alternatingGroup α
  · left
    refine ⟨hle, ?_⟩
    rw [inf_eq_left.mpr hle]
  · right
    refine ⟨hle, ?_⟩
    let φ : H →* ℤˣ := Perm.sign.comp H.subtype
    have hker : φ.ker = (H ⊓ alternatingGroup α).subgroupOf H := by
      ext ⟨g, hg⟩
      change Perm.sign g = 1 ↔ g ∈ H ∧ g ∈ alternatingGroup α
      rw [mem_alternatingGroup]
      exact ⟨fun h ↦ ⟨hg, h⟩, fun h ↦ h.2⟩
    have hker_card : Nat.card φ.ker = Nat.card ↥(H ⊓ alternatingGroup α) := by
      rw [hker]
      exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
    have hsurj : Function.Surjective φ := by
      have hex : ∃ g ∈ H, Perm.sign g = -1 := by
        by_contra hall; push Not at hall
        apply hle; intro g hg
        rw [mem_alternatingGroup]
        rcases Int.units_eq_one_or (Perm.sign g) with h | h
        · exact h
        · exact absurd h (hall g hg)
      obtain ⟨g, hgH, hg⟩ := hex
      intro u
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact ⟨1, map_one φ⟩
      · exact ⟨⟨g, hgH⟩, hg⟩
    have hmul := Subgroup.card_mul_index φ.ker
    have hcard_units : Nat.card ℤˣ = 2 := by
      let e : ℤˣ ≃ Bool :=
        { toFun := fun u ↦ u == (1 : ℤˣ)
          invFun := fun b ↦ if b then 1 else -1
          left_inv := fun u ↦ by rcases Int.units_eq_one_or u with rfl | rfl <;> decide
          right_inv := fun b ↦ by cases b <;> decide }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide
    have hidx : φ.ker.index = 2 := by
      rw [Subgroup.index_eq_card,
        Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv, hcard_units]
    rw [hker_card, hidx] at hmul
    linarith

/-- If `H ≤ Perm α` stabilizes `S : Finset α`, then `|H| ∣ |H|_S| * |H|_{Sᶜ}|`. -/
theorem card_dvd_card_restrict_mul_compl {α : Type*} [Fintype α] [DecidableEq α]
    {H : Subgroup (Perm α)} {S : Finset α}
    (hstab : ∀ g ∈ H, ∀ x, x ∈ S ↔ g x ∈ S) :
    Nat.card H ∣
      Nat.card (restrictStabHom S H hstab).range *
      Nat.card (restrictStabHom Sᶜ H (fun g hg x ↦ by simp [hstab g hg x])).range := by
  let φS := restrictStabHom S H hstab
  let φC := restrictStabHom Sᶜ H (fun g hg x ↦ by simp [hstab g hg x])
  let ψ : H →* φS.range × φC.range := φS.rangeRestrict.prod φC.rangeRestrict
  have hinj : Function.Injective ψ := fun a b hab ↦ by
    apply Subtype.ext; apply Equiv.ext; intro x
    by_cases hx : x ∈ S
    · exact congrArg Subtype.val
        (congrArg (fun p : φS.range × φC.range ↦ p.1.1 ⟨x, hx⟩) hab)
    · exact congrArg Subtype.val
        (congrArg (fun p : φS.range × φC.range ↦ p.2.1 ⟨x, Finset.mem_compl.mpr hx⟩) hab)
  have hd := Subgroup.card_dvd_of_injective ψ hinj
  rwa [Nat.card_prod] at hd

/-- If `H ≤ Perm α` stabilizes `S : Finset α`, then `|H| ∣ |H|_S| * (|Sᶜ|)!`. -/
theorem card_dvd_card_restrict_mul_factorial_compl {α : Type*} [Fintype α] [DecidableEq α]
    {H : Subgroup (Perm α)} {S : Finset α}
    (hstab : ∀ g ∈ H, ∀ x, x ∈ S ↔ g x ∈ S) :
    Nat.card H ∣ Nat.card (restrictStabHom S H hstab).range * Sᶜ.card.factorial := by
  have hd1 := card_dvd_card_restrict_mul_compl hstab
  have hd2 : Nat.card (restrictStabHom Sᶜ H (fun g hg x ↦ by simp [hstab g hg x])).range ∣
      Sᶜ.card.factorial := by
    have h := Subgroup.card_subgroup_dvd_card
      (restrictStabHom Sᶜ H (fun g hg x ↦ by simp [hstab g hg x])).range
    rw [Nat.card_perm, Nat.card_eq_fintype_card (α := ↥(Sᶜ)), Fintype.card_coe] at h
    exact h
  exact hd1.trans (Nat.mul_dvd_mul_left _ hd2)

/-- `Nat.card (alternatingGroup (Fin n)) = n.factorial / 2` for `2 ≤ n`. -/
theorem card_alternatingGroup_fin {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (alternatingGroup (Fin n)) = n.factorial / 2 := by
  have : Nontrivial (Fin n) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  have h1 : 2 * Nat.card (alternatingGroup (Fin n)) = n.factorial := by
    have h2 : (alternatingGroup (Fin n)).index = 2 := alternatingGroup.index_eq_two
    have hmul := Subgroup.card_mul_index (alternatingGroup (Fin n))
    rw [h2, Nat.card_perm, Nat.card_fin] at hmul
    linarith
  omega

/-- If `n ≥ 2`, `A_n ≤ G ≤ S_n`, and `G = H K`, then `(n! / 2) ∣ |H| * |K|`. -/
theorem half_factorial_dvd_mul_card_of_factorization {n : ℕ} (hn : 2 ≤ n)
    {G H K : Subgroup (Perm (Fin n))} (hAG : alternatingGroup (Fin n) ≤ G)
    (hHG : H ≤ G) (hKG : K ≤ G)
    (hFact : (H.subgroupOf G).IsFactorization (K.subgroupOf G)) :
    n.factorial / 2 ∣ Nat.card H * Nat.card K := by
  rw [← card_alternatingGroup_fin hn]
  exact (Subgroup.card_dvd_of_le hAG).trans
    (card_dvd_mul_card_of_factorization hHG hKG hFact)

/-- Order of a transitive solvable group of prime degree `p` divides `p * (p - 1)`. -/
theorem card_dvd_prime_mul_pred_of_isPretransitive_of_isSolvable
    {α : Type*} [Fintype α]
    {H : Subgroup (Perm α)} (htr : MulAction.IsPretransitive H α)
    (hSolv : Group.IsSolvable H) {p : ℕ} (hp : p.Prime) (hcard : Fintype.card α = p) :
    Nat.card H ∣ p * (p - 1) := by
  classical
  have : MulAction.IsPretransitive H α := htr
  let x₀ : α := (Fintype.equivFinOfCardEq hcard).symm ⟨0, hp.pos⟩
  have hp_dvd : p ∣ Nat.card H := by
    have hmul := Subgroup.card_mul_index (MulAction.stabilizer H x₀)
    have hidx : (MulAction.stabilizer H x₀).index = p := by
      rw [Subgroup.index_eq_card,
        ← Nat.card_congr (MulAction.orbitEquivQuotientStabilizer H x₀),
        MulAction.orbit_eq_univ, Nat.card_coe_set_eq, Set.ncard_univ,
        Nat.card_eq_fintype_card, hcard]
    rw [hidx] at hmul
    exact ⟨_, hmul.symm.trans (mul_comm _ _)⟩
  have : MulAction.IsPreprimitive H α :=
    isPreprimitive_of_prime_dvd_card_gt_half hp (by rw [hcard]; have := hp.pos; omega) hp_dvd
  obtain ⟨q, m, hq, hm, hcard_qm, hd⟩ :=
    card_dvd_agl_of_isPreprimitive_of_isSolvable (H := H) (by rw [hcard]; exact hp.two_le) hSolv
  have hqm : q ^ m = p := hcard_qm.symm.trans hcard
  have hq_eq : q = p := by
    have hd1 : q ∣ p := hqm ▸ dvd_pow_self q (by omega)
    exact (hp.eq_one_or_self_of_dvd q hd1).resolve_left hq.ne_one
  have hm_eq : m = 1 := by
    subst hq_eq
    by_contra hm1
    have hge2 : 2 ≤ m := by omega
    have hle : q ^ 2 ≤ q ^ m := Nat.pow_le_pow_right hq.pos hge2
    have hgt : q < q ^ 2 := by nlinarith [hq.two_le]
    omega
  subst hq_eq; subst hm_eq
  simpa using hd

end PermFactorizationCore

end Equiv.Perm
