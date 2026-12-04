module

public import PaperLib.RingTheory.DifferenceRing.Polynomial
public import PaperLib.RingTheory.DifferenceRing.WellMixed

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# The Ritt–Raudenbush Basis Theorem

This module proves the characteristic-free **Ritt–Raudenbush Basis Theorem** and ascending chain
condition for perfect difference ideals in multivariable difference polynomial rings
`MvPolynomial (ι × ℕ) K` (and their difference quotients) over an arbitrary difference field
`(K, σ)` (`[Field K]`, `σ : K →+* K`, without any characteristic-zero or inversiveness assumption):

- **Perfect annihilators and zero-divisor shift invariance**
  (`Ideal.mul_apply_eq_zero_iff_of_isPerfectDifference_bot`,
  `Ideal.mul_iterate_eq_zero_iff_of_isPerfectDifference_bot`,
  `Ideal.isPerfectDifference_annihilator`,
  `Ideal.isPerfectDifference_annihilator_span_singleton`,
  `Ideal.eq_zero_of_mul_eq_zero_of_mem_perfectClosure`,
  `Ideal.mul_eq_zero_of_pow_prod_iterate_mul_eq_zero`):
  whenever `(⊥ : Ideal S).IsPerfectDifference τ`, zero products are invariant under arbitrary
  iterates of `τ` (`x * (τ^[k]) y = 0 ↔ x * y = 0`), every ideal annihilator `I.annihilator` is a
  perfect `τ`-difference ideal, and `e * x = 0` together with `x ∈ Ideal.perfectClosure τ {e}`
  forces `x = 0`.
- **Abstract equivalence between finite perfect bases, ACC, and surjective transfer**
  (`Ideal.exists_perfectDifference_chain_stabilizes_of_exists_finset`,
  `Ideal.wellFoundedGT_isPerfectDifference_iff`,
  `Ideal.exists_finset_perfectClosure_eq_of_surjective`,
  `Ideal.wellFoundedGT_isPerfectDifference_of_surjective`):
  in any commutative semiring `(R, σ)`, every perfect `σ`-difference ideal admits a finite perfect
  basis if and only if `{P : Ideal R // P.IsPerfectDifference σ}` satisfies `WellFoundedGT`, and
  both properties descend along surjective intertwined ring homomorphisms.
- **Characteristic-free Ritt–Raudenbush Basis Theorem and ACC**
  (`MvPolynomial.exists_finset_perfectClosure_eq`,
  `MvPolynomial.wellFoundedGT_perfectDifference`,
  `MvPolynomial.instWellFoundedGTPerfectDifference`,
  `MvPolynomial.exists_perfectDifference_chain_stabilizes`,
  `Ideal.Quotient.exists_finset_perfectClosure_eq`,
  `Ideal.Quotient.wellFoundedGT_perfectDifference`,
  `Ideal.Quotient.instWellFoundedGTPerfectDifference`,
  `Ideal.Quotient.exists_perfectDifference_chain_stabilizes`):
  for any field `K`, ring endomorphism `σ : K →+* K`, and finite index type `[Finite ι]`, every
  perfect difference ideal of `MvPolynomial (ι × ℕ) K` (and of any difference quotient
  `MvPolynomial (ι × ℕ) K ⧸ I`) equals `Ideal.perfectClosure _ E` for a finite subset `E`, and
  every ascending chain of perfect difference ideals stabilizes.
- **Sharpness and positive-characteristic witnesses**
  (`MvPolynomial.span_range_jet_zmod_two_perfect_basis_not_fg`,
  `MvPolynomial.mem_perfectClosure_frob_sum_zmod_two`,
  `MvPolynomial.isPerfectDifference_span_range_X_nat_rat`,
  `MvPolynomial.perfectClosure_finset_ne_span_range_X_nat_rat`,
  `MvPolynomial.not_wellFoundedGT_perfectDifference_nat_rat`):
  in positive characteristic (`ZMod 2`), the jet augmentation ideal
  `(X (0, m) | m : ℕ) ⊆ MvPolynomial (Fin 1 × ℕ) (ZMod 2)` fails ordinary finite generation
  (`¬ P.FG`) yet equals `perfectClosure _ {X (0, 0)}`; conversely, for infinitely many difference
  variables (`ι = ℕ`), the prime perfect augmentation ideal `(X (i, j) | i, j : ℕ)` in
  `MvPolynomial (ℕ × ℕ) ℚ` admits no finite perfect basis, demonstrating sharpness of `[Finite ι]`.

## Main declarations

- `Ideal.mul_iterate_eq_zero_iff_of_isPerfectDifference_bot`,
  `Ideal.isPerfectDifference_annihilator`, `Ideal.isPerfectDifference_annihilator_span_singleton`,
  `Ideal.eq_zero_of_mul_eq_zero_of_mem_perfectClosure`: perfect annihilator criterion.
- `Ideal.wellFoundedGT_isPerfectDifference_iff`,
  `Ideal.exists_finset_perfectClosure_eq_of_surjective`: equivalence between finite perfect bases
  and ACC on perfect difference ideals, plus surjective transfer.
- `MvPolynomial.exists_finset_perfectClosure_eq`, `MvPolynomial.wellFoundedGT_perfectDifference`,
  `MvPolynomial.exists_perfectDifference_chain_stabilizes`: characteristic-free Ritt–Raudenbush
  Basis Theorem and ACC on `MvPolynomial (ι × ℕ) K`.
- `Ideal.Quotient.exists_finset_perfectClosure_eq`,
  `Ideal.Quotient.wellFoundedGT_perfectDifference`,
  `Ideal.Quotient.exists_perfectDifference_chain_stabilizes`: Ritt–Raudenbush theorem on difference
  quotient algebras.
- `MvPolynomial.span_range_jet_zmod_two_perfect_basis_not_fg`,
  `MvPolynomial.perfectClosure_finset_ne_span_range_X_nat_rat`,
  `MvPolynomial.not_wellFoundedGT_perfectDifference_nat_rat`: characteristic-`2` non-Noetherian
  witness and infinite-variable counterexample.
-/

public section

/-! ### Perfect annihilator criterion -/

namespace Ideal

section PerfectAnnihilators

variable {S : Type*} [CommSemiring S]

/-- In a commutative semiring $S$ whose zero ideal $\bot$ is a perfect $\tau$-difference ideal,
$x \tau(y) = 0$ if and only if $x y = 0$. -/
theorem mul_apply_eq_zero_iff_of_isPerfectDifference_bot {τ : S →+* S}
    (hbot : (⊥ : Ideal S).IsPerfectDifference τ) {x y : S} :
    x * τ y = 0 ↔ x * y = 0 := by
  have hwm : τ.IsWellMixedDifference := isWellMixedDifference_bot_iff.mp hbot.isWellMixedDifference
  refine ⟨fun h ↦ ?_, fun h ↦ hwm.mul_apply_eq_zero h⟩
  rw [← Ideal.mem_bot]
  refine hbot.mem_of_mul_iterate_mem (n := 1) ?_
  rw [Ideal.mem_bot, Function.iterate_one, map_mul]
  calc
    (x * y) * (τ x * τ y) = (x * τ y) * (y * τ x) := by ring
    _ = 0 := by rw [h, zero_mul]

/-- In a commutative semiring $S$ with $(\bot : \mathrm{Ideal}\,S)$ perfect $\tau$-difference,
$x \tau^k(y) = 0 \iff x y = 0$ for every $k \in \mathbb{N}$. -/
theorem mul_iterate_eq_zero_iff_of_isPerfectDifference_bot {τ : S →+* S}
    (hbot : (⊥ : Ideal S).IsPerfectDifference τ) {x y : S} (k : ℕ) :
    x * (τ^[k]) y = 0 ↔ x * y = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', mul_apply_eq_zero_iff_of_isPerfectDifference_bot hbot, ih]

/-- In a commutative semiring $S$ with $(\bot : \mathrm{Ideal}\,S)$ perfect $\tau$-difference,
$\tau^m(x) \tau^n(y) = 0 \iff x y = 0$ for all $m, n \in \mathbb{N}$. -/
theorem iterate_mul_iterate_eq_zero_iff_of_isPerfectDifference_bot {τ : S →+* S}
    (hbot : (⊥ : Ideal S).IsPerfectDifference τ) {x y : S} (m n : ℕ) :
    (τ^[m]) x * (τ^[n]) y = 0 ↔ x * y = 0 := by
  rw [mul_iterate_eq_zero_iff_of_isPerfectDifference_bot hbot, mul_comm,
    mul_iterate_eq_zero_iff_of_isPerfectDifference_bot hbot, mul_comm]

/-- In a commutative semiring $S$ whose zero ideal $\bot$ is a perfect $\tau$-difference ideal, the
annihilator `I.annihilator` of every ideal $I \subseteq S$ is a perfect $\tau$-difference ideal. -/
theorem isPerfectDifference_annihilator {τ : S →+* S}
    (hbot : (⊥ : Ideal S).IsPerfectDifference τ) (I : Ideal S) :
    I.annihilator.IsPerfectDifference τ := by
  have hred : IsReduced S := ⟨fun x hx ↦ Ideal.mem_bot.mp (hbot.isRadical hx)⟩
  have hwm_endo : τ.IsWellMixedDifference :=
    isWellMixedDifference_bot_iff.mp hbot.isWellMixedDifference
  have hwm : I.annihilator.IsWellMixedDifference τ := hwm_endo.isWellMixedDifference_annihilator I
  rw [isPerfectDifference_iff_isRadical_and_isWellMixed_and_isReflexive]
  refine ⟨isRadical_annihilator I, hwm, ?_⟩
  rw [isReflexiveDifference_iff]
  intro r
  refine ⟨fun hr ↦ hwm.isDifference hr, fun hτr ↦ ?_⟩
  rw [Submodule.mem_annihilator] at hτr ⊢
  intro y hy
  have hyτr : y * τ r = 0 := by rw [mul_comm]; simpa only [smul_eq_mul] using hτr y hy
  have hyr : y * r = 0 := (mul_apply_eq_zero_iff_of_isPerfectDifference_bot hbot).mp hyτr
  simpa only [smul_eq_mul, mul_comm] using hyr

/-- In a commutative semiring $S$ whose zero ideal $\bot$ is a perfect $\tau$-difference ideal, the
principal annihilator `(Ideal.span {y}).annihilator` is a perfect $\tau$-difference ideal for every
$y \in S$. -/
theorem isPerfectDifference_annihilator_span_singleton {τ : S →+* S}
    (hbot : (⊥ : Ideal S).IsPerfectDifference τ) (y : S) :
    (Ideal.span ({y} : Set S)).annihilator.IsPerfectDifference τ :=
  isPerfectDifference_annihilator hbot (Ideal.span {y})

/-- Perfect annihilator vanishing criterion: if $(\bot : \mathrm{Ideal}\,S)$ is a perfect
$\tau$-difference ideal, $e x = 0$, and $x \in \mathrm{perfectClosure}\,\tau\,\{e\}$, then
$x = 0$. -/
theorem eq_zero_of_mul_eq_zero_of_mem_perfectClosure {τ : S →+* S}
    (hbot : (⊥ : Ideal S).IsPerfectDifference τ) {e x : S} (hex : e * x = 0)
    (hx : x ∈ perfectClosure τ {e}) : x = 0 := by
  have hle : perfectClosure τ {e} ≤ (Ideal.span ({x} : Set S)).annihilator := by
    rw [perfectClosure_le_iff (isPerfectDifference_annihilator_span_singleton hbot x),
      Set.singleton_subset_iff, SetLike.mem_coe, mem_annihilator_span_singleton_iff]
    exact hex
  have hxx : x ^ 2 ∈ (⊥ : Ideal S) := by
    rw [Ideal.mem_bot, sq]
    exact mem_annihilator_span_singleton_iff.mp (hle hx)
  exact Ideal.mem_bot.mp (hbot.isRadical ⟨2, hxx⟩)

/-- If $(\bot : \mathrm{Ideal}\,S)$ is a perfect $\tau$-difference ideal and
$(\prod_{k=0}^{M} \tau^k(y))^s \cdot x = 0$, then $y x = 0$. -/
theorem mul_eq_zero_of_pow_prod_iterate_mul_eq_zero {τ : S →+* S}
    (hbot : (⊥ : Ideal S).IsPerfectDifference τ) {y x : S} {M s : ℕ}
    (h : (∏ k ∈ Finset.range (M + 1), (τ^[k]) y) ^ s * x = 0) :
    y * x = 0 := by
  let Q := (Ideal.span ({x} : Set S)).annihilator
  have hQ : Q.IsPerfectDifference τ := isPerfectDifference_annihilator_span_singleton hbot x
  have hpow : (∏ k ∈ Finset.range (M + 1), (τ^[k]) y) ^ s ∈ Q :=
    mem_annihilator_span_singleton_iff.mpr h
  have hprod : (∏ i : Fin (M + 1), (τ^[i.val]) y) ∈ Q := by
    rw [Fin.prod_univ_eq_prod_range (fun k ↦ (τ^[k]) y) (M + 1)]
    exact hQ.isRadical ⟨s, hpow⟩
  exact mem_annihilator_span_singleton_iff.mp ((isPerfectDifference_iff.mp hQ).2 M Fin.val hprod)

end PerfectAnnihilators

/-! ### Finite perfect bases, ACC equivalence, and surjective transfer -/

section FinitePerfectBasisSemiring

variable {R : Type*} [CommSemiring R]

private lemma exists_index_finset_subset_chain (P : ℕ →o Ideal R) (E : Finset R)
    (hE : (E : Set R) ⊆ ((⨆ k : ℕ, P k : Ideal R) : Set R)) :
    ∃ N : ℕ, (E : Set R) ⊆ P N := by
  classical
  induction E using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert x E hx ih =>
    have hx_mem : x ∈ (⨆ k : ℕ, P k : Ideal R) := hE (Finset.mem_insert_self x E)
    have hE_sub : (E : Set R) ⊆ ((⨆ k : ℕ, P k : Ideal R) : Set R) :=
      (Finset.coe_subset.mpr (Finset.subset_insert x E)).trans hE
    obtain ⟨N₁, hN₁⟩ := (Submodule.mem_iSup_of_directed P P.monotone.directed_le).mp hx_mem
    obtain ⟨N₂, hN₂⟩ := ih hE_sub
    refine ⟨max N₁ N₂, ?_⟩
    rw [Finset.coe_insert, Set.insert_subset_iff]
    exact ⟨P.monotone (le_max_left N₁ N₂) hN₁, hN₂.trans (P.monotone (le_max_right N₁ N₂))⟩

/-- In any commutative semiring $(R, \sigma)$ in which every perfect $\sigma$-difference ideal
admits a finite perfect basis, every ascending chain of perfect $\sigma$-difference ideals
stabilizes. -/
theorem exists_perfectDifference_chain_stabilizes_of_exists_finset {σ : R →+* R}
    (hfin : ∀ I : Ideal R, I.IsPerfectDifference σ →
      ∃ E : Finset R, (E : Set R) ⊆ I ∧ I = perfectClosure σ (E : Set R))
    (P : ℕ →o Ideal R) (hP : ∀ k : ℕ, (P k).IsPerfectDifference σ) :
    ∃ N : ℕ, ∀ m ≥ N, P m = P N := by
  let Q : Ideal R := ⨆ k : ℕ, P k
  have hQ : Q.IsPerfectDifference σ :=
    IsPerfectDifference.iSup_of_directed P.monotone.directed_le hP
  obtain ⟨E, hEQ, hQ_eq⟩ := hfin Q hQ
  obtain ⟨N, hEN⟩ := exists_index_finset_subset_chain P E hEQ
  have hQ_le : Q ≤ P N := by rw [hQ_eq, perfectClosure_le_iff (hP N)]; exact hEN
  exact ⟨N, fun m hm ↦ le_antisymm ((le_iSup P m).trans hQ_le) (P.monotone hm)⟩

/-- Equivalence between the ascending chain condition (`WellFoundedGT`) on perfect
$\sigma$-difference ideals and the existence of finite perfect bases for all perfect
$\sigma$-difference ideals. -/
theorem wellFoundedGT_isPerfectDifference_iff {σ : R →+* R} :
    WellFoundedGT {P : Ideal R // P.IsPerfectDifference σ} ↔
      ∀ P : Ideal R, P.IsPerfectDifference σ →
        ∃ E : Finset R, (E : Set R) ⊆ P ∧ P = perfectClosure σ (E : Set R) := by
  rw [wellFoundedGT_iff_monotone_chain_condition]
  refine ⟨fun hacc P hP ↦ ?_, fun hfin a ↦ ?_⟩
  · have hwf : WellFoundedGT {Q : Ideal R // Q.IsPerfectDifference σ} :=
      wellFoundedGT_iff_monotone_chain_condition.mpr hacc
    let 𝒮 : Set {Q : Ideal R // Q.IsPerfectDifference σ} :=
      {Q | ∃ E : Finset R, (E : Set R) ⊆ P ∧ Q.1 = perfectClosure σ (E : Set R)}
    have hne : 𝒮.Nonempty :=
      ⟨⟨perfectClosure σ ((∅ : Finset R) : Set R), isPerfectDifference_perfectClosure σ _⟩,
        ∅, by simp, rfl⟩
    obtain ⟨Q₀, ⟨E, hEP, hQ₀⟩, hmax⟩ := hwf.has_min 𝒮 hne
    refine ⟨E, hEP, le_antisymm ?_ ?_⟩
    · intro x hx
      classical
      let E' : Finset R := insert x E
      have hE'P : (E' : Set R) ⊆ P := by
        rw [Finset.coe_insert, Set.insert_subset_iff]; exact ⟨hx, hEP⟩
      let Q' : {Q : Ideal R // Q.IsPerfectDifference σ} :=
        ⟨perfectClosure σ (E' : Set R), isPerfectDifference_perfectClosure σ _⟩
      have hle : Q₀ ≤ Q' := by
        change Q₀.1 ≤ Q'.1; rw [hQ₀]
        exact perfectClosure_mono σ (by rw [Finset.coe_insert]; exact Set.subset_insert x _)
      have heq : Q₀ = Q' := eq_of_le_of_not_lt hle (hmax Q' ⟨E', hE'P, rfl⟩)
      rw [← hQ₀, congrArg Subtype.val heq]
      exact subset_perfectClosure σ (E' : Set R) (Finset.mem_insert_self x E)
    · rw [perfectClosure_le_iff hP]; exact hEP
  · let P : ℕ →o Ideal R := { toFun := fun k ↦ (a k).1, monotone' := fun _ _ h ↦ a.monotone h }
    obtain ⟨N, hN⟩ := exists_perfectDifference_chain_stabilizes_of_exists_finset hfin P
      fun k ↦ (a k).2
    exact ⟨N, fun m hm ↦ Subtype.ext (hN m hm).symm⟩

end FinitePerfectBasisSemiring

section FinitePerfectBasisSurjective

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Surjective transfer of finite perfect bases: if $\varphi : R \to S$ is a surjective ring
homomorphism satisfying $\varphi \circ \sigma = \tau \circ \varphi$, and every perfect
$\sigma$-difference ideal of $R$ admits a finite perfect basis, then every perfect
$\tau$-difference ideal of $S$ admits a finite perfect basis. -/
theorem exists_finset_perfectClosure_eq_of_surjective {σ : R →+* R} {τ : S →+* S} {φ : R →+* S}
    (hsurj : Function.Surjective φ) (hφ : φ.comp σ = τ.comp φ)
    (hfin : ∀ P : Ideal R, P.IsPerfectDifference σ →
      ∃ F : Finset R, (F : Set R) ⊆ P ∧ P = perfectClosure σ (F : Set R))
    {Q : Ideal S} (hQ : Q.IsPerfectDifference τ) :
    ∃ E : Finset S, (E : Set S) ⊆ Q ∧ Q = perfectClosure τ (E : Set S) := by
  classical
  have hcomap_perf : (Q.comap φ).IsPerfectDifference σ := hQ.comap hφ
  obtain ⟨F, hFQ, hF_eq⟩ := hfin (Q.comap φ) hcomap_perf
  let E : Finset S := F.image φ
  have hE_coe : (E : Set S) = φ '' (F : Set R) := Finset.coe_image
  refine ⟨E, ?_, ?_⟩
  · rw [hE_coe]; rintro _ ⟨x, hx, rfl⟩; exact hFQ hx
  · have hcomap_eq : (perfectClosure τ (E : Set S)).comap φ = Q.comap φ := by
      rw [hE_coe, comap_perfectClosure_of_surjective hsurj hφ]
      refine le_antisymm ?_ ?_
      · rw [perfectClosure_le_iff hcomap_perf]
        refine Set.union_subset hFQ fun x hx ↦ ?_
        rw [SetLike.mem_coe, Ideal.mem_comap, RingHom.mem_ker.mp hx]
        exact Q.zero_mem
      · rw [hF_eq]; exact perfectClosure_mono σ Set.subset_union_left
    ext y
    obtain ⟨x, rfl⟩ := hsurj y
    exact SetLike.ext_iff.mp hcomap_eq.symm x

/-- Surjective transfer of the ascending chain condition (`WellFoundedGT`) on perfect difference
ideals along a surjective intertwined homomorphism $\varphi : R \to S$. -/
theorem wellFoundedGT_isPerfectDifference_of_surjective {σ : R →+* R} {τ : S →+* S} {φ : R →+* S}
    (hsurj : Function.Surjective φ) (hφ : φ.comp σ = τ.comp φ)
    (hwf : WellFoundedGT {P : Ideal R // P.IsPerfectDifference σ}) :
    WellFoundedGT {Q : Ideal S // Q.IsPerfectDifference τ} := by
  rw [wellFoundedGT_isPerfectDifference_iff] at hwf ⊢
  exact fun Q hQ ↦ exists_finset_perfectClosure_eq_of_surjective hsurj hφ hwf hQ

end FinitePerfectBasisSurjective

end Ideal

/-! ### Jet rankings, initials, autoreduced sets, and Ritt–Raudenbush proof engine -/

namespace MvPolynomial

section RittEngine

variable {n : ℕ} {K : Type*} [Field K]

private noncomputable def coeffVar (v : Fin n × ℕ) (D : ℕ)
    (f : MvPolynomial (Fin n × ℕ) K) : MvPolynomial (Fin n × ℕ) K :=
  ∑ μ ∈ f.support with μ v = D, monomial (μ.erase v) (f.coeff μ)

private lemma erase_add_single_of_eq {μ : (Fin n × ℕ) →₀ ℕ} {v : Fin n × ℕ} {D : ℕ}
    (hμ : μ v = D) : μ.erase v + Finsupp.single v D = μ := by
  ext w; by_cases hw : w = v
  · subst hw; simp [hμ]
  · simp [hw]

private lemma coeff_coeffVar (v : Fin n × ℕ) (D : ℕ) (f : MvPolynomial (Fin n × ℕ) K)
    (ν : (Fin n × ℕ) →₀ ℕ) :
    (coeffVar v D f).coeff ν = if ν v = 0 then f.coeff (ν + Finsupp.single v D) else 0 := by
  classical
  rw [coeffVar, coeff_sum]
  simp only [coeff_monomial]
  split_ifs with hν
  · by_cases hmem : ν + Finsupp.single v D ∈ f.support
    · rw [Finset.sum_eq_single (ν + Finsupp.single v D)]
      · have herase : (ν + Finsupp.single v D).erase v = ν := by
          ext w; by_cases hw : w = v
          · subst hw; simp [hν]
          · simp [hw]
        simp [herase]
      · intro μ hμ hne
        rw [Finset.mem_filter] at hμ
        have hne' : μ.erase v ≠ ν := fun heq ↦ hne (by rw [← heq, erase_add_single_of_eq hμ.2])
        simp [hne']
      · intro hnot; exact False.elim (hnot (Finset.mem_filter.mpr ⟨hmem, by simp [hν]⟩))
    · rw [notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun μ hμ ↦ ?_
      rw [Finset.mem_filter] at hμ
      have hne' : μ.erase v ≠ ν := fun heq ↦ hmem (by
        rw [← heq, erase_add_single_of_eq hμ.2]; exact hμ.1)
      simp [hne']
  · refine Finset.sum_eq_zero fun μ _ ↦ ?_
    have hne : μ.erase v ≠ ν := fun heq ↦ hν (by rw [← heq, Finsupp.erase_same])
    simp [hne]

private lemma degreeOf_coeffVar_self (v : Fin n × ℕ) (D : ℕ) (f : MvPolynomial (Fin n × ℕ) K) :
    (coeffVar v D f).degreeOf v = 0 := by
  refine Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun ν hν ↦ ?_)
  rw [mem_support_iff, coeff_coeffVar] at hν
  by_cases hv : ν v = 0
  · omega
  · simp [hv] at hν

private lemma degreeOf_coeffVar_le (v w : Fin n × ℕ) (D : ℕ) (f : MvPolynomial (Fin n × ℕ) K) :
    (coeffVar v D f).degreeOf w ≤ f.degreeOf w := by
  by_cases hw : w = v
  · subst hw; rw [degreeOf_coeffVar_self]; exact Nat.zero_le _
  · refine degreeOf_le_iff.mpr fun ν hν ↦ ?_
    rw [mem_support_iff, coeff_coeffVar] at hν
    by_cases hv : ν v = 0
    · simp only [hv, ↓reduceIte] at hν
      simpa [Finsupp.add_apply, hw] using le_degreeOf_of_mem_support w (mem_support_iff.mpr hν)
    · simp [hv] at hν

private lemma coeffVar_ne_zero (v : Fin n × ℕ) {f : MvPolynomial (Fin n × ℕ) K} (hf : f ≠ 0) :
    coeffVar v (f.degreeOf v) f ≠ 0 := by
  obtain ⟨μ, hμ_mem, hμ_sup⟩ :=
    Finset.exists_mem_eq_sup f.support (support_nonempty.mpr hf) (fun m ↦ m v)
  rw [← degreeOf_eq_sup v f] at hμ_sup
  intro h0
  have hc := congrArg (fun p ↦ p.coeff (μ.erase v)) h0
  rw [coeff_coeffVar, erase_add_single_of_eq hμ_sup.symm] at hc
  simp only [Finsupp.erase_same, ↓reduceIte, AddMonoidAlgebra.coeff_zero] at hc
  exact (mem_support_iff.mp hμ_mem) hc

private lemma coeffVar_mul_X_pow (v : Fin n × ℕ) (D : ℕ) (f : MvPolynomial (Fin n × ℕ) K) :
    coeffVar v D f * X v ^ D = ∑ μ ∈ f.support with μ v = D, monomial μ (f.coeff μ) := by
  rw [coeffVar, X_pow_eq_monomial, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  rw [Finset.mem_filter] at hμ
  rw [monomial_mul_monomial, mul_one, erase_add_single_of_eq hμ.2]

private lemma coeff_sub_coeffVar_mul_X_pow (v : Fin n × ℕ) (D : ℕ)
    (f : MvPolynomial (Fin n × ℕ) K) (μ : (Fin n × ℕ) →₀ ℕ) :
    (f - coeffVar v D f * X v ^ D).coeff μ = if μ v = D then 0 else f.coeff μ := by
  classical
  rw [coeff_sub, coeffVar_mul_X_pow, coeff_sum]
  simp only [coeff_monomial]
  split_ifs with hD
  · by_cases hmem : μ ∈ f.support
    · rw [Finset.sum_eq_single μ (fun ν _ hne ↦ by simp [hne])
        (fun hnot ↦ False.elim (hnot (Finset.mem_filter.mpr ⟨hmem, hD⟩)))]
      simp
    · rw [notMem_support_iff.mp hmem, sub_eq_zero]
      refine (Finset.sum_eq_zero fun ν hν ↦ ?_).symm
      have hne : ν ≠ μ := fun heq ↦ hmem (heq ▸ (Finset.mem_filter.mp hν).1)
      simp [hne]
  · rw [Finset.sum_eq_zero, sub_zero]
    intro ν hν
    have hne : ν ≠ μ := fun heq ↦ hD (heq ▸ (Finset.mem_filter.mp hν).2)
    simp [hne]

private lemma degreeOf_sub_coeffVar_le (v w : Fin n × ℕ) (D : ℕ)
    (f : MvPolynomial (Fin n × ℕ) K) :
    (f - coeffVar v D f * X v ^ D).degreeOf w ≤ f.degreeOf w := by
  refine degreeOf_le_iff.mpr fun μ hμ ↦ ?_
  rw [mem_support_iff, coeff_sub_coeffVar_mul_X_pow] at hμ
  by_cases hD : μ v = D
  · simp [hD] at hμ
  · simp only [hD, ↓reduceIte] at hμ
    exact le_degreeOf_of_mem_support w (mem_support_iff.mpr hμ)

private lemma degreeOf_sub_coeffVar_lt (v : Fin n × ℕ) {f : MvPolynomial (Fin n × ℕ) K}
    (hpos : 0 < f.degreeOf v) :
    (f - coeffVar v (f.degreeOf v) f * X v ^ (f.degreeOf v)).degreeOf v < f.degreeOf v := by
  rw [degreeOf_lt_iff hpos]
  intro μ hμ
  rw [mem_support_iff, coeff_sub_coeffVar_mul_X_pow] at hμ
  by_cases hD : μ v = f.degreeOf v
  · simp [hD] at hμ
  · simp only [hD, ↓reduceIte] at hμ
    exact lt_of_le_of_ne (le_degreeOf_of_mem_support v (mem_support_iff.mpr hμ)) hD

private abbrev NonconstPoly (m : ℕ) (F : Type*) [Field F] : Type _ :=
  {f : MvPolynomial (Fin m × ℕ) F // f.vars.Nonempty}

private lemma nonconstPoly_ne_zero (a : NonconstPoly n K) : a.1 ≠ 0 := by
  intro h0; rcases a.2 with ⟨v, hv⟩; rw [h0, vars_0] at hv; exact Finset.notMem_empty v hv

private noncomputable def leader (a : NonconstPoly n K) : Fin n × ℕ :=
  ofLex ((a.1.vars.map toLex.toEmbedding).max' a.2.map)

private noncomputable def leadDeg (a : NonconstPoly n K) : ℕ := a.1.degreeOf (leader a)

private noncomputable def init (a : NonconstPoly n K) : MvPolynomial (Fin n × ℕ) K :=
  coeffVar (leader a) (leadDeg a) a.1

private lemma leader_mem_vars (a : NonconstPoly n K) : leader a ∈ a.1.vars := by
  have hmem := Finset.max'_mem (a.1.vars.map toLex.toEmbedding) a.2.map
  rcases Finset.mem_map.mp hmem with ⟨w, hw, heq⟩
  have hlw : w = leader a := by
    simpa only [leader, Equiv.coe_toEmbedding, ofLex_toLex] using congrArg ofLex heq
  rwa [← hlw]

private lemma leadDeg_pos (a : NonconstPoly n K) : 0 < leadDeg a :=
  Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp (leader_mem_vars a))

private lemma toLex_le_leader_of_mem_vars (a : NonconstPoly n K) {w : Fin n × ℕ}
    (hw : w ∈ a.1.vars) : (toLex w : Fin n ×ₗ ℕ) ≤ toLex (leader a) := by
  have hmem : (toLex w : Fin n ×ₗ ℕ) ∈ a.1.vars.map toLex.toEmbedding :=
    Finset.mem_map.mpr ⟨w, hw, rfl⟩
  simpa only [leader, toLex_ofLex] using Finset.le_max' _ _ hmem

private lemma degreeOf_eq_zero_of_leader_lt (a : NonconstPoly n K) {w : Fin n × ℕ}
    (hw : (toLex (leader a) : Fin n ×ₗ ℕ) < toLex w) : a.1.degreeOf w = 0 := by
  by_contra hne
  exact not_lt_of_ge (toLex_le_leader_of_mem_vars a (mem_vars_iff_degreeOf_ne_zero.mpr hne)) hw

private lemma leader_eq_of_pos_of_forall_gt (a : NonconstPoly n K) {v : Fin n × ℕ}
    (hpos : 0 < a.1.degreeOf v)
    (hgt : ∀ w : Fin n × ℕ, (toLex v : Fin n ×ₗ ℕ) < toLex w → a.1.degreeOf w = 0) :
    leader a = v := by
  have hv_le : (toLex v : Fin n ×ₗ ℕ) ≤ toLex (leader a) :=
    toLex_le_leader_of_mem_vars a (mem_vars_iff_degreeOf_ne_zero.mpr hpos.ne')
  have hle_v : (toLex (leader a) : Fin n ×ₗ ℕ) ≤ toLex v := by
    by_contra! hlt; exact (leadDeg_pos a).ne' (hgt (leader a) hlt)
  exact toLex.injective (le_antisymm hle_v hv_le)

private lemma init_ne_zero (a : NonconstPoly n K) : init a ≠ 0 :=
  coeffVar_ne_zero (leader a) (nonconstPoly_ne_zero a)

private lemma degreeOf_leader_init (a : NonconstPoly n K) : (init a).degreeOf (leader a) = 0 :=
  degreeOf_coeffVar_self (leader a) (leadDeg a) a.1

private lemma degreeOf_init_le (a : NonconstPoly n K) (w : Fin n × ℕ) :
    (init a).degreeOf w ≤ a.1.degreeOf w :=
  degreeOf_coeffVar_le (leader a) w (leadDeg a) a.1

private lemma leader_init_lt (a : NonconstPoly n K) (hinit : (init a).vars.Nonempty) :
    (toLex (leader ⟨init a, hinit⟩) : Fin n ×ₗ ℕ) < toLex (leader a) := by
  let b : NonconstPoly n K := ⟨init a, hinit⟩
  have hb_pos : 0 < (init a).degreeOf (leader b) := leadDeg_pos b
  have ha_pos : a.1.degreeOf (leader b) ≠ 0 := (hb_pos.trans_le (degreeOf_init_le a (leader b))).ne'
  have hle : (toLex (leader b) : Fin n ×ₗ ℕ) ≤ toLex (leader a) :=
    toLex_le_leader_of_mem_vars a (mem_vars_iff_degreeOf_ne_zero.mpr ha_pos)
  exact lt_of_le_of_ne hle fun heq ↦ hb_pos.ne' (toLex.injective heq ▸ degreeOf_leader_init a)

/-! #### Shift equivariance of leaders, leading degrees, and initials -/

private lemma injective_jetSucc : Function.Injective (Prod.map (id : Fin n → Fin n) Nat.succ) :=
  Function.Injective.prodMap Function.injective_id Nat.succ_injective

private lemma degreeOf_differenceEndo_succ (σ : K →+* K) (f : MvPolynomial (Fin n × ℕ) K)
    (i : Fin n) (m : ℕ) :
    (differenceEndo (Fin n) σ f).degreeOf (i, m + 1) = f.degreeOf (i, m) := by
  rw [differenceEndo_eq_rename_comp_map, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom]
  change (rename (Prod.map id Nat.succ) (MvPolynomial.map σ f)).degreeOf
      (Prod.map id Nat.succ (i, m)) = f.degreeOf (i, m)
  rw [degreeOf_rename_of_injective injective_jetSucc]
  simp only [degreeOf_def, degrees_map_of_injective f σ.injective]

private lemma degreeOf_differenceEndo_zero (σ : K →+* K) (f : MvPolynomial (Fin n × ℕ) K)
    (i : Fin n) : (differenceEndo (Fin n) σ f).degreeOf (i, 0) = 0 := by
  refine Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun d hd ↦ ?_)
  by_contra! hpos
  exact (mem_support_iff.mp hd) (coeff_differenceEndo_eq_zero_of_pos σ f hpos)

private lemma vars_nonempty_differenceEndo (σ : K →+* K) {f : MvPolynomial (Fin n × ℕ) K}
    (hf : f.vars.Nonempty) : (differenceEndo (Fin n) σ f).vars.Nonempty := by
  rcases hf with ⟨⟨i, m⟩, hm⟩
  refine ⟨(i, m + 1), mem_vars_iff_degreeOf_ne_zero.mpr ?_⟩
  rw [degreeOf_differenceEndo_succ σ]; exact mem_vars_iff_degreeOf_ne_zero.mp hm

private lemma mapDomain_erase_jetSucc (μ : (Fin n × ℕ) →₀ ℕ) (v : Fin n × ℕ) :
    (μ.mapDomain (Prod.map id Nat.succ)).erase (Prod.map id Nat.succ v) =
      (μ.erase v).mapDomain (Prod.map id Nat.succ) := by
  ext w
  by_cases hw_eq : w = Prod.map id Nat.succ v
  · rw [hw_eq, Finsupp.erase_same,
      Finsupp.mapDomain_apply_of_injective injective_jetSucc (μ.erase v) v, Finsupp.erase_same]
  · rw [Finsupp.erase_ne hw_eq]
    rcases w with ⟨j, _ | r⟩
    · have hnot : (j, 0) ∉ Set.range (Prod.map (id : Fin n → Fin n) Nat.succ) := by
        rintro ⟨⟨_, _⟩, h⟩; simp at h
      rw [Finsupp.mapDomain_of_notMem_range μ (j, 0) hnot,
        Finsupp.mapDomain_of_notMem_range (μ.erase v) (j, 0) hnot]
    · change (μ.mapDomain (Prod.map id Nat.succ)) (Prod.map id Nat.succ (j, r)) =
        ((μ.erase v).mapDomain (Prod.map id Nat.succ)) (Prod.map id Nat.succ (j, r))
      have hne : (j, r) ≠ v := fun h ↦ hw_eq (congrArg (Prod.map id Nat.succ) h)
      rw [Finsupp.mapDomain_apply_of_injective injective_jetSucc μ (j, r),
        Finsupp.mapDomain_apply_of_injective injective_jetSucc (μ.erase v) (j, r),
        Finsupp.erase_ne hne]

private lemma coeffVar_differenceEndo (σ : K →+* K) (v : Fin n × ℕ) (D : ℕ)
    (f : MvPolynomial (Fin n × ℕ) K) :
    coeffVar (v.1, v.2 + 1) D (differenceEndo (Fin n) σ f) =
      differenceEndo (Fin n) σ (coeffVar v D f) := by
  have hsupp : (differenceEndo (Fin n) σ f).support =
      f.support.image (Finsupp.mapDomain (Prod.map id Nat.succ)) := by
    rw [differenceEndo_eq_rename_comp_map, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, support_rename_of_injective injective_jetSucc,
      support_map_of_injective f σ.injective]
  change coeffVar (Prod.map id Nat.succ v) D (differenceEndo (Fin n) σ f) =
    differenceEndo (Fin n) σ (coeffVar v D f)
  rw [coeffVar, coeffVar, map_sum, hsupp, Finset.filter_image, Finset.sum_image]
  · refine Finset.sum_congr (Finset.filter_congr fun μ _ ↦ ?_) fun μ _ ↦ ?_
    · rw [Finsupp.mapDomain_apply_of_injective injective_jetSucc μ v]
    · rw [differenceEndo_monomial, coeff_differenceEndo_mapDomain, mapDomain_erase_jetSucc]
  · intro μ₁ _ μ₂ _ heq
    exact Finsupp.mapDomain_injective injective_jetSucc heq

private noncomputable def shiftNonconst (σ : K →+* K) (a : NonconstPoly n K) : NonconstPoly n K :=
  ⟨differenceEndo (Fin n) σ a.1, vars_nonempty_differenceEndo σ a.2⟩

private lemma leader_shiftNonconst (σ : K →+* K) (a : NonconstPoly n K) :
    leader (shiftNonconst σ a) = ((leader a).1, (leader a).2 + 1) := by
  refine leader_eq_of_pos_of_forall_gt (shiftNonconst σ a) ?_ fun w hw ↦ ?_
  · change 0 < (differenceEndo (Fin n) σ a.1).degreeOf ((leader a).1, (leader a).2 + 1)
    rw [degreeOf_differenceEndo_succ σ]; exact leadDeg_pos a
  · change (differenceEndo (Fin n) σ a.1).degreeOf w = 0
    rcases w with ⟨j, _ | r⟩
    · exact degreeOf_differenceEndo_zero σ a.1 j
    · rw [degreeOf_differenceEndo_succ σ]
      refine degreeOf_eq_zero_of_leader_lt a ?_
      rw [Prod.Lex.toLex_lt_toLex] at hw ⊢
      exact hw.imp id fun ⟨hij, hmr⟩ ↦ ⟨hij, Nat.lt_of_succ_lt_succ hmr⟩

private lemma leadDeg_shiftNonconst (σ : K →+* K) (a : NonconstPoly n K) :
    leadDeg (shiftNonconst σ a) = leadDeg a := by
  change (differenceEndo (Fin n) σ a.1).degreeOf (leader (shiftNonconst σ a)) = leadDeg a
  rw [leader_shiftNonconst σ a, degreeOf_differenceEndo_succ σ]; rfl

private lemma init_shiftNonconst (σ : K →+* K) (a : NonconstPoly n K) :
    init (shiftNonconst σ a) = differenceEndo (Fin n) σ (init a) := by
  change coeffVar (leader (shiftNonconst σ a)) (leadDeg (shiftNonconst σ a))
    (differenceEndo (Fin n) σ a.1) = differenceEndo (Fin n) σ (init a)
  rw [leader_shiftNonconst σ a, leadDeg_shiftNonconst σ a, coeffVar_differenceEndo σ]; rfl

private lemma vars_nonempty_differenceEndo_iterate (σ : K →+* K) (k : ℕ)
    {f : MvPolynomial (Fin n × ℕ) K} (hf : f.vars.Nonempty) :
    (((differenceEndo (Fin n) σ)^[k]) f).vars.Nonempty := by
  induction k generalizing f with
  | zero => exact hf
  | succ k ih => exact ih (vars_nonempty_differenceEndo σ hf)

private lemma leader_differenceEndo_iterate (σ : K →+* K) (k : ℕ) (a : NonconstPoly n K) :
    leader ⟨((differenceEndo (Fin n) σ)^[k]) a.1,
        vars_nonempty_differenceEndo_iterate σ k a.2⟩ =
      ((leader a).1, (leader a).2 + k) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    have h := ih (shiftNonconst σ a)
    rw [leader_shiftNonconst σ a, Nat.add_assoc, Nat.one_add] at h
    exact h

private lemma leadDeg_differenceEndo_iterate (σ : K →+* K) (k : ℕ) (a : NonconstPoly n K) :
    leadDeg ⟨((differenceEndo (Fin n) σ)^[k]) a.1,
        vars_nonempty_differenceEndo_iterate σ k a.2⟩ =
      leadDeg a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => exact (ih (shiftNonconst σ a)).trans (leadDeg_shiftNonconst σ a)

private lemma init_differenceEndo_iterate (σ : K →+* K) (k : ℕ) (a : NonconstPoly n K) :
    init ⟨((differenceEndo (Fin n) σ)^[k]) a.1,
        vars_nonempty_differenceEndo_iterate σ k a.2⟩ =
      ((differenceEndo (Fin n) σ)^[k]) (init a) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    exact (ih (shiftNonconst σ a)).trans (congrArg ((differenceEndo (Fin n) σ)^[k])
      (init_shiftNonconst σ a))

/-! #### Characteristic / Δ-autoreduced finite subsets via Dickson's lemma -/

private def IsDeltaReduced (A : Finset (NonconstPoly n K))
    (g : MvPolynomial (Fin n × ℕ) K) : Prop :=
  ∀ a ∈ A, ∀ k : ℕ, g.degreeOf ((leader a).1, (leader a).2 + k) < leadDeg a

private lemma isDeltaReduced_of_degreeOf_le {A : Finset (NonconstPoly n K)}
    {f g : MvPolynomial (Fin n × ℕ) K} (hf : IsDeltaReduced A f)
    (hle : ∀ w, g.degreeOf w ≤ f.degreeOf w) : IsDeltaReduced A g :=
  fun a ha k ↦ (hle _).trans_lt (hf a ha k)

private noncomputable def polyRank (a : NonconstPoly n K) : (Fin n ×ₗ ℕ) ×ₗ ℕ :=
  toLex (toLex (leader a), leadDeg a)

private lemma vars_nonempty_of_mem_ne_top {P : Ideal (MvPolynomial (Fin n × ℕ) K)} (hP : P ≠ ⊤)
    {g : MvPolynomial (Fin n × ℕ) K} (hgP : g ∈ P) (hg0 : g ≠ 0) :
    g.vars.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  let c : K := g.coeff 0
  have hgC : g = C c := vars_eq_empty_iff_eq_C.mp hemp
  have hc0 : c ≠ 0 := fun hc ↦ hg0 (by rw [hgC, hc, map_zero])
  have hone : (1 : MvPolynomial (Fin n × ℕ) K) ∈ P := by
    have hmul : C c⁻¹ * g ∈ P := P.mul_mem_left _ hgP
    rw [hgC, ← map_mul, inv_mul_cancel₀ hc0, map_one] at hmul
    exact hmul
  exact hP ((Ideal.eq_top_iff_one P).mpr hone)

private def UnreducedIn (P : Ideal (MvPolynomial (Fin n × ℕ) K))
    (A : Finset (NonconstPoly n K)) : Set (NonconstPoly n K) :=
  {x : NonconstPoly n K | x.1 ∈ P ∧ IsDeltaReduced A x.1}

private lemma init_notMem_of_argminOn {P : Ideal (MvPolynomial (Fin n × ℕ) K)} (hP : P ≠ ⊤)
    {A : Finset (NonconstPoly n K)} (hs : (UnreducedIn P A).Nonempty) :
    init (Function.argminOn polyRank (UnreducedIn P A) hs) ∉ P := by
  let x₀ := Function.argminOn polyRank (UnreducedIn P A) hs
  have hx₀_mem : x₀ ∈ UnreducedIn P A := Function.argminOn_mem polyRank (UnreducedIn P A) hs
  intro hinitP
  have hvars : (init x₀).vars.Nonempty := vars_nonempty_of_mem_ne_top hP hinitP (init_ne_zero x₀)
  let y : NonconstPoly n K := ⟨init x₀, hvars⟩
  have hy_mem : y ∈ UnreducedIn P A :=
    ⟨hinitP, isDeltaReduced_of_degreeOf_le hx₀_mem.2 (degreeOf_init_le x₀)⟩
  have hle : polyRank x₀ ≤ polyRank y := Function.argminOn_le polyRank (UnreducedIn P A) hy_mem
  have hlt : polyRank y < polyRank x₀ := by
    rw [polyRank, polyRank, Prod.Lex.toLex_lt_toLex]; exact Or.inl (leader_init_lt x₀ hvars)
  exact not_lt_of_ge hle hlt

private noncomputable def greedyAutoreduced (P : Ideal (MvPolynomial (Fin n × ℕ) K)) :
    ℕ → Finset (NonconstPoly n K)
  | 0 => ∅
  | t + 1 => by
    classical
    exact if hs : (UnreducedIn P (greedyAutoreduced P t)).Nonempty then
      insert (Function.argminOn polyRank (UnreducedIn P (greedyAutoreduced P t)) hs)
        (greedyAutoreduced P t)
    else greedyAutoreduced P t

private lemma greedyAutoreduced_mono (P : Ideal (MvPolynomial (Fin n × ℕ) K)) :
    Monotone (greedyAutoreduced P) := by
  classical
  refine monotone_nat_of_le_succ fun t ↦ ?_
  rw [greedyAutoreduced]; split_ifs
  · exact Finset.subset_insert _ _
  · exact Finset.Subset.refl _

private lemma greedyAutoreduced_mem_and_init_notMem {P : Ideal (MvPolynomial (Fin n × ℕ) K)}
    (hP : P ≠ ⊤) (t : ℕ) :
    ∀ a ∈ greedyAutoreduced P t, a.1 ∈ P ∧ init a ∉ P := by
  induction t with
  | zero => simp [greedyAutoreduced]
  | succ t ih =>
    classical
    intro a ha; rw [greedyAutoreduced] at ha; split_ifs at ha with hs
    · rcases Finset.mem_insert.mp ha with rfl | hat
      · exact ⟨(Function.argminOn_mem polyRank (UnreducedIn P (greedyAutoreduced P t)) hs).1,
          init_notMem_of_argminOn hP hs⟩
      · exact ih a hat
    · exact ih a ha

private lemma exists_characteristic_finset {P : Ideal (MvPolynomial (Fin n × ℕ) K)} (hP : P ≠ ⊤) :
    ∃ A : Finset (NonconstPoly n K),
      (∀ a ∈ A, a.1 ∈ P) ∧ (∀ a ∈ A, init a ∉ P) ∧ (∀ g ∈ P, IsDeltaReduced A g → g = 0) := by
  have hterm : ∃ t : ℕ, ¬ (UnreducedIn P (greedyAutoreduced P t)).Nonempty := by
    by_contra! hall
    let a : ℕ → NonconstPoly n K := fun t ↦
      Function.argminOn polyRank (UnreducedIn P (greedyAutoreduced P t)) (hall t)
    have ha_mem_next : ∀ t : ℕ, a t ∈ greedyAutoreduced P (t + 1) := fun t ↦ by
      classical
      rw [greedyAutoreduced]
      simp only [hall t, ↓reduceDIte]
      exact Finset.mem_insert_self _ _
    have ha_red : ∀ t : ℕ, IsDeltaReduced (greedyAutoreduced P t) (a t).1 := fun t ↦
      (Function.argminOn_mem polyRank (UnreducedIn P (greedyAutoreduced P t)) (hall t)).2
    have hwqo : WellQuasiOrdered (fun x y : Fin n × (ℕ × ℕ) ↦ x.1 = y.1 ∧ x.2 ≤ y.2) :=
      (Finite.wellQuasiOrdered (@Eq (Fin n))).prod (wellQuasiOrdered_le (α := ℕ × ℕ))
    obtain ⟨s, t, hst, h1, h2⟩ := hwqo fun t ↦
      ((leader (a t)).1, ((leader (a t)).2, leadDeg (a t)))
    have has_in_t : a s ∈ greedyAutoreduced P t :=
      greedyAutoreduced_mono P (Nat.succ_le_of_lt hst) (ha_mem_next s)
    let k : ℕ := (leader (a t)).2 - (leader (a s)).2
    have hshift : ((leader (a s)).1, (leader (a s)).2 + k) = leader (a t) :=
      Prod.ext h1 (Nat.add_sub_of_le h2.1)
    have hlt : leadDeg (a t) < leadDeg (a s) := by
      have h := ha_red t (a s) has_in_t k; rwa [hshift] at h
    exact not_lt_of_ge h2.2 hlt
  obtain ⟨t, ht⟩ := hterm
  refine ⟨greedyAutoreduced P t,
    fun a ha ↦ (greedyAutoreduced_mem_and_init_notMem hP t a ha).1,
    fun a ha ↦ (greedyAutoreduced_mem_and_init_notMem hP t a ha).2,
    fun g hgP hred ↦ ?_⟩
  by_contra hg0
  exact ht ⟨⟨g, vars_nonempty_of_mem_ne_top hP hgP hg0⟩, hgP, hred⟩

/-! #### Single-variable and multivariable pseudo-reduction -/

private lemma degreeOf_mul3_le (w : Fin n × ℕ) (x y z : MvPolynomial (Fin n × ℕ) K) :
    (x * y * z).degreeOf w ≤ x.degreeOf w + y.degreeOf w + z.degreeOf w :=
  (degreeOf_mul_le w _ _).trans (Nat.add_le_add_right (degreeOf_mul_le w _ _) _)

private lemma exists_one_step_reduce (b : NonconstPoly n K) {g : MvPolynomial (Fin n × ℕ) K}
    (hge : leadDeg b ≤ g.degreeOf (leader b)) :
    ∃ g' : MvPolynomial (Fin n × ℕ) K,
      init b * g - g' ∈ Ideal.span {b.1} ∧ g'.degreeOf (leader b) < g.degreeOf (leader b) ∧
        ∀ w : Fin n × ℕ, (toLex (leader b) : Fin n ×ₗ ℕ) < toLex w →
          g'.degreeOf w ≤ g.degreeOf w := by
  have hd_pos : 0 < leadDeg b := leadDeg_pos b
  have hD_pos : 0 < g.degreeOf (leader b) := hd_pos.trans_le hge
  let c := coeffVar (leader b) (g.degreeOf (leader b)) g
  let rg := g - c * X (leader b) ^ (g.degreeOf (leader b))
  let rb := b.1 - init b * X (leader b) ^ (leadDeg b)
  let xpow : MvPolynomial (Fin n × ℕ) K := X (leader b) ^ (g.degreeOf (leader b) - leadDeg b)
  let g' := init b * g - c * xpow * b.1
  have hg'_eq : g' = init b * rg - c * xpow * rb := by
    have hpow : xpow * X (leader b) ^ (leadDeg b) = X (leader b) ^ (g.degreeOf (leader b)) := by
      rw [← pow_add, Nat.sub_add_cancel hge]
    calc
      g' = init b * (rg + c * X (leader b) ^ (g.degreeOf (leader b))) -
          c * xpow * (rb + init b * X (leader b) ^ (leadDeg b)) := by simp [g', rg, rb]
      _ = init b * rg - c * xpow * rb +
          c * init b * (X (leader b) ^ (g.degreeOf (leader b)) -
            (xpow * X (leader b) ^ (leadDeg b))) := by ring
      _ = init b * rg - c * xpow * rb := by rw [hpow, sub_self, mul_zero, add_zero]
  refine ⟨g', ?_, ?_, ?_⟩
  · have hsub : init b * g - g' = (c * xpow) * b.1 := by simp [g']
    exact hsub ▸ Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · rw [hg'_eq]
    refine (degreeOf_sub_le (leader b) _ _).trans_lt (max_lt ?_ ?_)
    · refine (degreeOf_mul_le (leader b) (init b) rg).trans_lt ?_
      rw [degreeOf_leader_init b, zero_add]; exact degreeOf_sub_coeffVar_lt (leader b) hD_pos
    · have hc_v : c.degreeOf (leader b) = 0 := degreeOf_coeffVar_self (leader b) _ g
      have hrb_v : rb.degreeOf (leader b) < leadDeg b := degreeOf_sub_coeffVar_lt (leader b) hd_pos
      have hx_v : xpow.degreeOf (leader b) = g.degreeOf (leader b) - leadDeg b :=
        degreeOf_X_self_pow _ _
      have hstep := degreeOf_mul3_le (leader b) c xpow rb
      omega
  · intro w hw
    have hbw : b.1.degreeOf w = 0 := degreeOf_eq_zero_of_leader_lt b hw
    have hibw : (init b).degreeOf w = 0 :=
      Nat.eq_zero_of_le_zero ((degreeOf_init_le b w).trans hbw.le)
    have hrbw : rb.degreeOf w = 0 :=
      Nat.eq_zero_of_le_zero ((degreeOf_sub_coeffVar_le (leader b) w (leadDeg b) b.1).trans hbw.le)
    have hXw : xpow.degreeOf w = 0 :=
      degreeOf_X_pow_of_ne _ fun heq ↦ hw.ne (congrArg toLex heq.symm)
    rw [hg'_eq]
    refine (degreeOf_sub_le w _ _).trans (max_le ?_ ?_)
    · exact (degreeOf_mul_le w (init b) rg).trans
        (by rw [hibw, zero_add]; exact degreeOf_sub_coeffVar_le (leader b) w _ g)
    · exact (degreeOf_mul3_le w c xpow rb).trans
        (by rw [hXw, hrbw, add_zero, add_zero]; exact degreeOf_coeffVar_le (leader b) w _ g)

private lemma exists_pow_init_mul_sub_mem_span (b : NonconstPoly n K)
    (g : MvPolynomial (Fin n × ℕ) K) :
    ∃ (e : ℕ) (g₁ : MvPolynomial (Fin n × ℕ) K),
      (init b) ^ e * g - g₁ ∈ Ideal.span {b.1} ∧ g₁.degreeOf (leader b) < leadDeg b ∧
        ∀ w : Fin n × ℕ, (toLex (leader b) : Fin n ×ₗ ℕ) < toLex w →
          g₁.degreeOf w ≤ g.degreeOf w := by
  let P_goal (g₀ : MvPolynomial (Fin n × ℕ) K) : Prop :=
    ∃ (e : ℕ) (g₁ : MvPolynomial (Fin n × ℕ) K),
      (init b) ^ e * g₀ - g₁ ∈ Ideal.span {b.1} ∧ g₁.degreeOf (leader b) < leadDeg b ∧
        ∀ w : Fin n × ℕ, (toLex (leader b) : Fin n ×ₗ ℕ) < toLex w → g₁.degreeOf w ≤ g₀.degreeOf w
  suffices ∀ D : ℕ, ∀ g₀ : MvPolynomial (Fin n × ℕ) K, g₀.degreeOf (leader b) ≤ D → P_goal g₀ from
    this (g.degreeOf (leader b)) g le_rfl
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ih =>
    intro g₀ hgD
    by_cases hlt : g₀.degreeOf (leader b) < leadDeg b
    · exact ⟨0, g₀, by simp, hlt, fun _ _ ↦ le_rfl⟩
    · obtain ⟨g', hg'_mem, hg'_lt, hg'_le⟩ := exists_one_step_reduce b (not_lt.mp hlt)
      obtain ⟨e', g₁, hg₁_mem, hg₁_lt, hg₁_le⟩ :=
        ih (g'.degreeOf (leader b)) (hg'_lt.trans_le hgD) g' le_rfl
      refine ⟨e' + 1, g₁, ?_, hg₁_lt, fun w hw ↦ (hg₁_le w hw).trans (hg'_le w hw)⟩
      have heq : (init b) ^ (e' + 1) * g₀ - g₁ =
          (init b) ^ e' * (init b * g₀ - g') + ((init b) ^ e' * g' - g₁) := by ring
      exact heq ▸ Ideal.add_mem _ (Ideal.mul_mem_left _ _ hg'_mem) hg₁_mem

private noncomputable def unreducedVars (A : Finset (NonconstPoly n K))
    (g : MvPolynomial (Fin n × ℕ) K) : Finset (Fin n ×ₗ ℕ) := by
  classical
  exact (g.vars.map toLex.toEmbedding).filter fun u ↦
    ∃ a ∈ A, ∃ k : ℕ, ((leader a).1, (leader a).2 + k) = ofLex u ∧ leadDeg a ≤ g.degreeOf (ofLex u)

private lemma mem_unreducedVars_iff (A : Finset (NonconstPoly n K))
    (g : MvPolynomial (Fin n × ℕ) K) (u : Fin n ×ₗ ℕ) :
    u ∈ unreducedVars A g ↔
      ∃ a ∈ A, ∃ k : ℕ,
        ((leader a).1, (leader a).2 + k) = ofLex u ∧ leadDeg a ≤ g.degreeOf (ofLex u) := by
  classical
  rw [unreducedVars, Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun ⟨a, ha, k, hk, hdeg⟩ ↦ ⟨?_, a, ha, k, hk, hdeg⟩⟩
  rw [Finset.mem_map]
  exact ⟨ofLex u, mem_vars_iff_degreeOf_ne_zero.mpr ((leadDeg_pos a).trans_le hdeg).ne',
    toLex_ofLex u⟩

private lemma unreducedVars_eq_empty_iff (A : Finset (NonconstPoly n K))
    (g : MvPolynomial (Fin n × ℕ) K) :
    unreducedVars A g = ∅ ↔ IsDeltaReduced A g := by
  rw [Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun h a ha k ↦ ?_, fun h u hu ↦ ?_⟩
  · by_contra! hge
    exact h (toLex ((leader a).1, (leader a).2 + k))
      ((mem_unreducedVars_iff A g _).mpr ⟨a, ha, k, rfl, hge⟩)
  · obtain ⟨a, ha, k, hk, hge⟩ := (mem_unreducedVars_iff A g u).mp hu
    exact not_lt_of_ge (hk ▸ hge) (h a ha k)

private lemma exists_dvd_pow_prod_iterate_mul_sub_mem_differenceSpan
    (σ : K →+* K) (A : Finset (NonconstPoly n K)) (g : MvPolynomial (Fin n × ℕ) K) :
    ∃ (M s : ℕ) (u r : MvPolynomial (Fin n × ℕ) K),
      u ∣ (∏ m ∈ Finset.range (M + 1),
          ((differenceEndo (Fin n) σ)^[m]) (∏ a ∈ A, init a)) ^ s ∧
        IsDeltaReduced A r ∧
        u * g - r ∈
          Ideal.differenceSpan (differenceEndo (Fin n) σ) ((·.1) '' (A : Set (NonconstPoly n K))) :=
  by
  let σ_R := differenceEndo (Fin n) σ
  let I_prod : MvPolynomial (Fin n × ℕ) K := ∏ a ∈ A, init a
  let A_set : Set (MvPolynomial (Fin n × ℕ) K) := (·.1) '' (A : Set (NonconstPoly n K))
  let J₀ := Ideal.differenceSpan σ_R A_set
  suffices ∀ m : WithBot (Fin n ×ₗ ℕ), ∀ g : MvPolynomial (Fin n × ℕ) K,
      (unreducedVars A g).max = m →
      ∃ (M s : ℕ) (u r : MvPolynomial (Fin n × ℕ) K),
        u ∣ (∏ j ∈ Finset.range (M + 1), (σ_R^[j]) I_prod) ^ s ∧
          IsDeltaReduced A r ∧ u * g - r ∈ J₀ from
    this (unreducedVars A g).max g rfl
  intro m
  induction m using WellFoundedLT.induction with
  | ind m ih =>
    intro g hmax
    cases m with
    | bot =>
      exact ⟨0, 0, 1, g, by simp,
        (unreducedVars_eq_empty_iff A g).mp (Finset.max_eq_bot.mp hmax), by simp⟩
    | coe u₀ =>
      obtain ⟨a₀, ha₀, k₀, hk₀, _⟩ :=
        (mem_unreducedVars_iff A g u₀).mp (Finset.mem_of_max hmax)
      let v : Fin n × ℕ := ofLex u₀
      let S_v : Set (NonconstPoly n K × ℕ) :=
        {p | p.1 ∈ A ∧ ((leader p.1).1, (leader p.1).2 + p.2) = v}
      have hSv : S_v.Nonempty := ⟨(a₀, k₀), ha₀, hk₀⟩
      let p := Function.argminOn (fun q : NonconstPoly n K × ℕ ↦ leadDeg q.1) S_v hSv
      have hp_mem : p ∈ S_v :=
        Function.argminOn_mem (fun q : NonconstPoly n K × ℕ ↦ leadDeg q.1) S_v hSv
      let a := p.1
      let k := p.2
      let b : NonconstPoly n K :=
        ⟨(σ_R^[k]) a.1, vars_nonempty_differenceEndo_iterate σ k a.2⟩
      have hb_lead : leader b = v := (leader_differenceEndo_iterate σ k a).trans hp_mem.2
      have hb_deg : leadDeg b = leadDeg a := leadDeg_differenceEndo_iterate σ k a
      have hb_init : init b = (σ_R^[k]) (init a) := init_differenceEndo_iterate σ k a
      obtain ⟨e, g₁, hg₁_span, hg₁_lt, hg₁_le⟩ := exists_pow_init_mul_sub_mem_span b g
      have ha_set : a.1 ∈ A_set := ⟨a, hp_mem.1, rfl⟩
      have hb_in_J₀ : b.1 ∈ J₀ := Ideal.iterate_mem_differenceSpan σ_R ha_set k
      have hg₁_J₀ : (init b) ^ e * g - g₁ ∈ J₀ :=
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hb_in_J₀)) hg₁_span
      have hmax_lt : (unreducedVars A g₁).max < (u₀ : WithBot (Fin n ×ₗ ℕ)) := by
        cases hmax₁ : (unreducedVars A g₁).max with
        | bot => exact WithBot.bot_lt_coe u₀
        | coe u₁ =>
          rw [WithBot.coe_lt_coe]
          obtain ⟨a', ha', k', hk', hge'⟩ :=
            (mem_unreducedVars_iff A g₁ u₁).mp (Finset.mem_of_max hmax₁)
          rcases lt_trichotomy u₁ u₀ with hlt | rfl | hgt
          · exact hlt
          · have hp'_mem : (a', k') ∈ S_v := ⟨ha', hk'⟩
            have hmin : leadDeg a ≤ leadDeg a' :=
              Function.argminOn_le (fun q : NonconstPoly n K × ℕ ↦ leadDeg q.1) S_v hp'_mem
            rw [hb_lead, hb_deg] at hg₁_lt
            exact False.elim (not_lt_of_ge (hmin.trans hge') hg₁_lt)
          · have hgt_v : (toLex (leader b) : Fin n ×ₗ ℕ) < toLex (ofLex u₁) := by
              simpa only [hb_lead, v, toLex_ofLex] using hgt
            have hu₁_in_g : u₁ ∈ unreducedVars A g :=
              (mem_unreducedVars_iff A g u₁).mpr
                ⟨a', ha', k', hk', hge'.trans (hg₁_le (ofLex u₁) hgt_v)⟩
            have hle : (u₁ : WithBot (Fin n ×ₗ ℕ)) ≤ u₀ := hmax ▸ Finset.le_max hu₁_in_g
            exact False.elim (not_lt_of_ge (WithBot.coe_le_coe.mp hle) hgt)
      obtain ⟨M₁, s₁, u₁, r, hu₁_dvd, hr_red, hr_J₀⟩ :=
        ih (unreducedVars A g₁).max hmax_lt g₁ rfl
      refine ⟨max k M₁, s₁ + e, u₁ * (init b) ^ e, r, ?_, hr_red, ?_⟩
      · rw [pow_add]
        refine mul_dvd_mul ?_ ?_
        · exact hu₁_dvd.trans (pow_dvd_pow_of_dvd
            (Finset.prod_dvd_prod_of_subset _ _ _
              (Finset.range_mono (Nat.succ_le_succ (le_max_right k M₁)))) s₁)
        · refine pow_dvd_pow_of_dvd ?_ e
          have hinit_dvd_I : init a ∣ I_prod := by
            classical exact Finset.dvd_prod_of_mem init hp_mem.1
          have hshift_dvd : init b ∣ (σ_R^[k]) I_prod := by
            rw [hb_init]; exact (σ_R ^ k).map_dvd hinit_dvd_I
          exact hshift_dvd.trans (Finset.dvd_prod_of_mem (fun j ↦ (σ_R^[j]) I_prod)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_left k M₁))))
      · have heq : (u₁ * (init b) ^ e) * g - r =
            u₁ * ((init b) ^ e * g - g₁) + (u₁ * g₁ - r) := by ring
        rw [heq]
        exact J₀.add_mem (J₀.mul_mem_left u₁ hg₁_J₀) hr_J₀

/-! #### Maximal counterexample primality and concluding Ritt–Raudenbush proof -/

private def HasFinitePerfectBasis {R : Type*} [CommSemiring R] (σ : R →+* R) (I : Ideal R) :
    Prop :=
  ∃ E : Finset R, (E : Set R) ⊆ I ∧ I = Ideal.perfectClosure σ (E : Set R)

private lemma exists_mem_chain_finset_subset {R : Type*} [CommSemiring R] {c : Set (Ideal R)}
    (hc_ne : c.Nonempty) (hdir : DirectedOn (· ≤ ·) c) {E : Finset R}
    (hE : (E : Set R) ⊆ ((sSup c : Ideal R) : Set R)) :
    ∃ I ∈ c, (E : Set R) ⊆ I := by
  classical
  induction E using Finset.induction with
  | empty => obtain ⟨I, hI⟩ := hc_ne; exact ⟨I, hI, by simp⟩
  | insert x E hx ih =>
    have hx_mem : x ∈ (sSup c : Ideal R) := hE (Finset.mem_insert_self x E)
    have hE_sub : (E : Set R) ⊆ ((sSup c : Ideal R) : Set R) :=
      (Finset.coe_subset.mpr (Finset.subset_insert x E)).trans hE
    obtain ⟨I₁, hI₁, hxI₁⟩ := (Submodule.mem_sSup_of_directed hc_ne hdir).mp hx_mem
    obtain ⟨I₂, hI₂, hEI₂⟩ := ih hE_sub
    obtain ⟨I₃, hI₃, h13, h23⟩ := hdir I₁ hI₁ I₂ hI₂
    refine ⟨I₃, hI₃, ?_⟩
    rw [Finset.coe_insert, Set.insert_subset_iff]
    exact ⟨h13 hxI₁, hEI₂.trans h23⟩

private lemma exists_finset_subset_of_finset_subset_perfectClosure {R : Type*} [CommSemiring R]
    (σ : R →+* R) {U : Set R} {F₀ : Finset R} (hF₀ : (F₀ : Set R) ⊆ Ideal.perfectClosure σ U) :
    ∃ G : Finset R, (G : Set R) ⊆ U ∧ (F₀ : Set R) ⊆ Ideal.perfectClosure σ (G : Set R) := by
  classical
  induction F₀ using Finset.induction with
  | empty => exact ⟨∅, by simp, by simp⟩
  | insert x F₀ hx ih =>
    have hxU : x ∈ Ideal.perfectClosure σ U := hF₀ (Finset.mem_insert_self x F₀)
    have hF₀U : (F₀ : Set R) ⊆ Ideal.perfectClosure σ U :=
      (Finset.coe_subset.mpr (Finset.subset_insert x F₀)).trans hF₀
    obtain ⟨G₁, hG₁U, hxG₁⟩ := Ideal.mem_perfectClosure_iff_exists_finset.mp hxU
    obtain ⟨G₂, hG₂U, hF₀G₂⟩ := ih hF₀U
    refine ⟨G₁ ∪ G₂, ?_, ?_⟩
    · rw [Finset.coe_union]; exact Set.union_subset hG₁U hG₂U
    · rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨Ideal.perfectClosure_mono σ
          (by rw [Finset.coe_union]; exact Set.subset_union_left) hxG₁,
        hF₀G₂.trans (Ideal.perfectClosure_mono σ
          (by rw [Finset.coe_union]; exact Set.subset_union_right))⟩

private lemma hasFinitePerfectBasis_adjoin_of_maximal {R : Type*} [CommRing R] {σ : R →+* R}
    {P : Ideal R}
    (hmax : Maximal (fun I : Ideal R ↦ I.IsPerfectDifference σ ∧ ¬ HasFinitePerfectBasis σ I) P)
    {x : R} (hx : x ∉ P) :
    HasFinitePerfectBasis σ (Ideal.perfectClosure σ ((P : Set R) ∪ {x})) := by
  by_contra hnot
  have hle : Ideal.perfectClosure σ ((P : Set R) ∪ {x}) ≤ P :=
    hmax.le_of_ge ⟨Ideal.isPerfectDifference_perfectClosure σ _, hnot⟩
      (Set.subset_union_left.trans (Ideal.subset_perfectClosure σ _))
  exact hx (hle (Ideal.subset_perfectClosure σ _ (Or.inr rfl)))

private lemma isPrime_of_maximal_not_hasFinitePerfectBasis {R : Type*} [CommRing R] {σ : R →+* R}
    {P : Ideal R}
    (hmax : Maximal (fun I : Ideal R ↦ I.IsPerfectDifference σ ∧ ¬ HasFinitePerfectBasis σ I) P) :
    P.IsPrime := by
  rcases hmax.prop with ⟨hP_perf, hP_not⟩
  rw [Ideal.isPrime_iff]
  refine ⟨fun htop ↦ hP_not ?_, fun {u v} huv ↦ ?_⟩
  · refine ⟨{1}, by simp [htop], ?_⟩
    rw [htop, Finset.coe_singleton]
    exact ((Ideal.eq_top_iff_one _).mpr
      (Ideal.subset_perfectClosure σ ({(1 : R)} : Set R) rfl)).symm
  · by_contra! hnot
    rcases hnot with ⟨hu, hv⟩
    obtain ⟨G, _, hG_eq⟩ := hasFinitePerfectBasis_adjoin_of_maximal hmax hu
    obtain ⟨H, _, hH_eq⟩ := hasFinitePerfectBasis_adjoin_of_maximal hmax hv
    have hinf_eq : Ideal.perfectClosure σ ((P : Set R) ∪ {u}) ⊓
        Ideal.perfectClosure σ ((P : Set R) ∪ {v}) = P := by
      refine le_antisymm ?_ (le_inf (Set.subset_union_left.trans (Ideal.subset_perfectClosure σ _))
        (Set.subset_union_left.trans (Ideal.subset_perfectClosure σ _)))
      rw [Ideal.perfectClosure_inf_eq_image2_mul, Ideal.perfectClosure_le_iff hP_perf]
      rintro _ ⟨x, hx | hxu, y, hy | hyv, rfl⟩
      · exact P.mul_mem_right y hx
      · exact P.mul_mem_right y hx
      · exact P.mul_mem_left x hy
      · rw [Set.mem_singleton_iff.mp hxu, Set.mem_singleton_iff.mp hyv]; exact huv
    classical
    let GH : Finset R := (G ×ˢ H).image fun p ↦ p.1 * p.2
    have hGH_coe : (GH : Set R) = Set.image2 (· * ·) (G : Set R) (H : Set R) := by
      ext z; simp [GH]
    have hP_eq : P = Ideal.perfectClosure σ (GH : Set R) := by
      rw [← hinf_eq, hG_eq, hH_eq, Ideal.perfectClosure_inf_eq_image2_mul, hGH_coe]
    exact hP_not ⟨GH, hP_eq ▸ Ideal.subset_perfectClosure σ _, hP_eq⟩

private lemma exists_finset_perfectClosure_eq_fin (n : ℕ) (σ : K →+* K)
    {P₀ : Ideal (MvPolynomial (Fin n × ℕ) K)}
    (hP₀ : P₀.IsPerfectDifference (differenceEndo (Fin n) σ)) :
    HasFinitePerfectBasis (differenceEndo (Fin n) σ) P₀ := by
  let σ_R := differenceEndo (Fin n) σ
  by_contra hnot₀
  let ℬ : Set (Ideal (MvPolynomial (Fin n × ℕ) K)) :=
    {I | I.IsPerfectDifference σ_R ∧ ¬ HasFinitePerfectBasis σ_R I}
  have hchain : ∀ c ⊆ ℬ, IsChain (· ≤ ·) c → ∃ ub ∈ ℬ, ∀ I ∈ c, I ≤ ub := by
    intro c hcB hch
    rcases c.eq_empty_or_nonempty with rfl | hc_ne
    · exact ⟨P₀, ⟨hP₀, hnot₀⟩, by simp⟩
    · refine ⟨sSup c, ⟨?_, ?_⟩, fun I hI ↦ le_sSup hI⟩
      · exact Ideal.IsPerfectDifference.sSup_of_directedOn hc_ne hch.directedOn
          fun I hI ↦ (hcB hI).1
      · rintro ⟨E, hE_sub, hE_eq⟩
        obtain ⟨I, hIc, hEI⟩ := exists_mem_chain_finset_subset hc_ne hch.directedOn hE_sub
        have hsup_le : sSup c ≤ I := by
          rw [hE_eq, Ideal.perfectClosure_le_iff (hcB hIc).1]; exact hEI
        have hI_eq : I = Ideal.perfectClosure σ_R (E : Set _) :=
          le_antisymm ((le_sSup hIc).trans_eq hE_eq) (hE_eq ▸ hsup_le)
        exact (hcB hIc).2 ⟨E, hEI, hI_eq⟩
  obtain ⟨P, hP_max⟩ := zorn_le₀ ℬ hchain
  rcases hP_max.prop with ⟨hP_perf, hP_not⟩
  have hP_prime : P.IsPrime := isPrime_of_maximal_not_hasFinitePerfectBasis hP_max
  obtain ⟨A, hA_P, hA_init, hA_red⟩ := exists_characteristic_finset hP_prime.ne_top
  let I_prod : MvPolynomial (Fin n × ℕ) K := ∏ a ∈ A, init a
  have hI_notMem : I_prod ∉ P := P.primeCompl.prod_mem fun a ha ↦ hA_init a ha
  obtain ⟨F₀, hF₀_sub, hF₀_eq⟩ := hasFinitePerfectBasis_adjoin_of_maximal hP_max hI_notMem
  obtain ⟨G, hG_sub, hF₀_G⟩ := exists_finset_subset_of_finset_subset_perfectClosure σ_R hF₀_sub
  classical
  let H : Finset (MvPolynomial (Fin n × ℕ) K) := G.erase I_prod
  have hH_P : (H : Set (MvPolynomial (Fin n × ℕ) K)) ⊆ P := by
    intro x hx; rw [Finset.mem_coe, Finset.mem_erase] at hx
    exact (hG_sub hx.2).resolve_right hx.1
  have hG_HI : (G : Set _) ⊆ (H : Set _) ∪ {I_prod} := fun x hx ↦
    if hxI : x = I_prod then Or.inr hxI else Or.inl (Finset.mem_erase.mpr ⟨hxI, hx⟩)
  have hP_le_HI : P ≤ Ideal.perfectClosure σ_R ((H : Set _) ∪ {I_prod}) := by
    calc
      P ≤ Ideal.perfectClosure σ_R ((P : Set _) ∪ {I_prod}) :=
          Set.subset_union_left.trans (Ideal.subset_perfectClosure σ_R _)
      _ = Ideal.perfectClosure σ_R (F₀ : Set _) := hF₀_eq
      _ ≤ Ideal.perfectClosure σ_R (G : Set _) :=
          (Ideal.perfectClosure_le_iff (Ideal.isPerfectDifference_perfectClosure σ_R _)).mpr hF₀_G
      _ ≤ Ideal.perfectClosure σ_R ((H : Set _) ∪ {I_prod}) :=
          Ideal.perfectClosure_mono σ_R hG_HI
  let E : Finset (MvPolynomial (Fin n × ℕ) K) := A.image Subtype.val ∪ H
  have hE_P : (E : Set (MvPolynomial (Fin n × ℕ) K)) ⊆ P := by
    rw [Finset.coe_union, Finset.coe_image]
    refine Set.union_subset ?_ hH_P
    rintro _ ⟨a, ha, rfl⟩; exact hA_P a ha
  let J := Ideal.perfectClosure σ_R (E : Set _)
  have hJ_perf : J.IsPerfectDifference σ_R := Ideal.isPerfectDifference_perfectClosure σ_R _
  have hJ_le_P : J ≤ P := (Ideal.perfectClosure_le_iff hP_perf).mpr hE_P
  have hJ₀_le_J : Ideal.differenceSpan σ_R ((·.1) '' (A : Set (NonconstPoly n K))) ≤ J := by
    rw [Ideal.differenceSpan_le_iff hJ_perf.isDifference]
    rintro _ ⟨a, ha, rfl⟩
    exact Ideal.subset_perfectClosure σ_R (E : Set _)
      (Finset.mem_union_left H (Finset.mem_image_of_mem Subtype.val ha))
  have hP_le_J : P ≤ J := by
    intro g hgP
    obtain ⟨M, s, u, r, hu_dvd, hr_red, hur_mem⟩ :=
      exists_dvd_pow_prod_iterate_mul_sub_mem_differenceSpan σ A g
    have hur_P : u * g - r ∈ P := hJ_le_P (hJ₀_le_J hur_mem)
    have hr_P : r ∈ P := by
      simpa only [sub_sub_cancel] using P.sub_mem (P.mul_mem_left u hgP) hur_P
    have hr0 : r = 0 := hA_red r hr_P hr_red
    have hug_J : u * g ∈ J := by simpa only [hr0, sub_zero] using hJ₀_le_J hur_mem
    obtain ⟨c, hc⟩ := hu_dvd
    have hpow_J : (∏ m ∈ Finset.range (M + 1), (σ_R^[m]) I_prod) ^ s * g ∈ J := by
      rw [hc, mul_right_comm]; exact J.mul_mem_right c hug_J
    let τ := Ideal.Quotient.differenceEndo σ_R hJ_perf.isDifference
    have hbot : (⊥ : Ideal (MvPolynomial (Fin n × ℕ) K ⧸ J)).IsPerfectDifference τ :=
      (Ideal.Quotient.isPerfectDifference_bot_differenceEndo_iff hJ_perf.isDifference).mpr hJ_perf
    let qI := Ideal.Quotient.mk J I_prod
    let qg := Ideal.Quotient.mk J g
    have hpow_zero : (∏ m ∈ Finset.range (M + 1), (τ^[m]) qI) ^ s * qg = 0 := by
      have hmk : Ideal.Quotient.mk J
          ((∏ m ∈ Finset.range (M + 1), (σ_R^[m]) I_prod) ^ s * g) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hpow_J
      simpa only [map_mul, map_pow, map_prod, Ideal.Quotient.differenceEndo_iterate_mk,
        qI, qg, τ] using hmk
    have hmul_zero : qI * qg = 0 :=
      Ideal.mul_eq_zero_of_pow_prod_iterate_mul_eq_zero hbot hpow_zero
    have hg_mem_closure : qg ∈ Ideal.perfectClosure τ {qI} := by
      have hcomap := Ideal.Quotient.comap_perfectClosure_mk hJ_perf.isDifference
        ({I_prod} : Set (MvPolynomial (Fin n × ℕ) K))
      rw [Set.image_singleton] at hcomap
      change g ∈ (Ideal.perfectClosure τ {qI}).comap (Ideal.Quotient.mk J)
      rw [hcomap]
      refine Ideal.perfectClosure_mono σ_R ?_ (hP_le_HI hgP)
      rintro x (hxH | rfl)
      · exact Or.inr (Ideal.subset_perfectClosure σ_R (E : Set _) (Finset.mem_union_right _ hxH))
      · exact Or.inl rfl
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      (Ideal.eq_zero_of_mul_eq_zero_of_mem_perfectClosure hbot hmul_zero hg_mem_closure)
  exact hP_not ⟨E, hE_P, le_antisymm hP_le_J hJ_le_P⟩

end RittEngine

/-! ### The Ritt–Raudenbush Basis Theorem and Ascending Chain Condition -/

section RittRaudenbush

variable {K ι : Type*} [Field K] [Finite ι]

/-- **The Ritt–Raudenbush Basis Theorem** (characteristic-free): over any difference field
$(K, \sigma)$ (`[Field K]`, `σ : K →+* K`) and any finite index type `[Finite ι]`, every perfect
difference ideal $P$ of `MvPolynomial (ι × ℕ) K` admits a finite subset $E \subseteq P$ such that
$P = \mathrm{perfectClosure}\,(\mathrm{differenceEndo}\,\iota\,\sigma)\,E$. -/
theorem exists_finset_perfectClosure_eq (σ : K →+* K)
    {P : Ideal (MvPolynomial (ι × ℕ) K)}
    (hP : P.IsPerfectDifference (differenceEndo ι σ)) :
    ∃ E : Finset (MvPolynomial (ι × ℕ) K),
      (E : Set (MvPolynomial (ι × ℕ) K)) ⊆ P ∧
        P = Ideal.perfectClosure (differenceEndo ι σ) (E : Set (MvPolynomial (ι × ℕ) K)) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let φ : MvPolynomial (Fin n × ℕ) K →+* MvPolynomial (ι × ℕ) K :=
    (renameEquiv K (Equiv.prodCongr e.symm (Equiv.refl ℕ))).toRingHom
  have hsurj : Function.Surjective φ :=
    (renameEquiv K (Equiv.prodCongr e.symm (Equiv.refl ℕ))).surjective
  have hcomp : φ.comp (differenceEndo (Fin n) σ) = (differenceEndo ι σ).comp φ :=
    MvPolynomial.ringHom_ext (fun r ↦ by simp [φ]) fun ⟨i, m⟩ ↦ by simp [φ]
  exact Ideal.exists_finset_perfectClosure_eq_of_surjective hsurj hcomp
    (fun _ hQ ↦ exists_finset_perfectClosure_eq_fin n σ hQ) hP

/-- Ascending chain condition (`WellFoundedGT`) for perfect difference ideals of
`MvPolynomial (ι × ℕ) K` over any difference field $(K, \sigma)$ and finite index type
`[Finite ι]`. -/
theorem wellFoundedGT_perfectDifference (σ : K →+* K) :
    WellFoundedGT
      {P : Ideal (MvPolynomial (ι × ℕ) K) // P.IsPerfectDifference (differenceEndo ι σ)} :=
  Ideal.wellFoundedGT_isPerfectDifference_iff.mpr fun _ hP ↦
    exists_finset_perfectClosure_eq σ hP

/-- Typeclass instance for `WellFoundedGT` on perfect difference ideals of
`MvPolynomial (ι × ℕ) K` when `[Field K]` and `[Finite ι]`. -/
instance instWellFoundedGTPerfectDifference (σ : K →+* K) :
    WellFoundedGT
      {P : Ideal (MvPolynomial (ι × ℕ) K) // P.IsPerfectDifference (differenceEndo ι σ)} :=
  wellFoundedGT_perfectDifference σ

/-- Every ascending chain of perfect difference ideals in `MvPolynomial (ι × ℕ) K` (`[Field K]`,
`[Finite ι]`) stabilizes at a finite index. -/
theorem exists_perfectDifference_chain_stabilizes (σ : K →+* K)
    (P : ℕ →o Ideal (MvPolynomial (ι × ℕ) K))
    (hP : ∀ k : ℕ, (P k).IsPerfectDifference (differenceEndo ι σ)) :
    ∃ N : ℕ, ∀ m ≥ N, P m = P N :=
  Ideal.exists_perfectDifference_chain_stabilizes_of_exists_finset
    (fun _ hI ↦ exists_finset_perfectClosure_eq σ hI) P hP

end RittRaudenbush

end MvPolynomial

/-! ### Quotient transfer for finitely generated difference algebras -/

namespace Ideal.Quotient

section QuotientRittRaudenbush

variable {K ι : Type*} [Field K] [Finite ι]

/-- **Quotient Ritt–Raudenbush Basis Theorem**: for any difference ideal $I$ of
`MvPolynomial (ι × ℕ) K` (`[Field K]`, `[Finite ι]`), every perfect difference ideal $Q$ of the
difference quotient `MvPolynomial (ι × ℕ) K ⧸ I` admits a finite perfect basis. -/
theorem exists_finset_perfectClosure_eq {σ : K →+* K}
    {I : Ideal (MvPolynomial (ι × ℕ) K)}
    (hI : I.IsDifference (MvPolynomial.differenceEndo ι σ))
    {Q : Ideal (MvPolynomial (ι × ℕ) K ⧸ I)}
    (hQ : Q.IsPerfectDifference (differenceEndo (MvPolynomial.differenceEndo ι σ) hI)) :
    ∃ E : Finset (MvPolynomial (ι × ℕ) K ⧸ I),
      (E : Set (MvPolynomial (ι × ℕ) K ⧸ I)) ⊆ Q ∧
        Q = Ideal.perfectClosure (differenceEndo (MvPolynomial.differenceEndo ι σ) hI)
          (E : Set (MvPolynomial (ι × ℕ) K ⧸ I)) :=
  Ideal.exists_finset_perfectClosure_eq_of_surjective Ideal.Quotient.mk_surjective
    (differenceEndo_comp_mk (MvPolynomial.differenceEndo ι σ) hI).symm
    (fun _ hP ↦ MvPolynomial.exists_finset_perfectClosure_eq σ hP) hQ

/-- Ascending chain condition (`WellFoundedGT`) for perfect difference ideals of any difference
quotient `MvPolynomial (ι × ℕ) K ⧸ I` (`[Field K]`, `[Finite ι]`). -/
theorem wellFoundedGT_perfectDifference {σ : K →+* K}
    {I : Ideal (MvPolynomial (ι × ℕ) K)}
    (hI : I.IsDifference (MvPolynomial.differenceEndo ι σ)) :
    WellFoundedGT {Q : Ideal (MvPolynomial (ι × ℕ) K ⧸ I) //
      Q.IsPerfectDifference (differenceEndo (MvPolynomial.differenceEndo ι σ) hI)} :=
  Ideal.wellFoundedGT_isPerfectDifference_of_surjective Ideal.Quotient.mk_surjective
    (differenceEndo_comp_mk (MvPolynomial.differenceEndo ι σ) hI).symm
    (MvPolynomial.wellFoundedGT_perfectDifference σ)

/-- Typeclass instance for `WellFoundedGT` on perfect difference ideals of a difference quotient
`MvPolynomial (ι × ℕ) K ⧸ I` (`[Field K]`, `[Finite ι]`). -/
instance instWellFoundedGTPerfectDifference {σ : K →+* K}
    {I : Ideal (MvPolynomial (ι × ℕ) K)}
    (hI : I.IsDifference (MvPolynomial.differenceEndo ι σ)) :
    WellFoundedGT {Q : Ideal (MvPolynomial (ι × ℕ) K ⧸ I) //
      Q.IsPerfectDifference (differenceEndo (MvPolynomial.differenceEndo ι σ) hI)} :=
  wellFoundedGT_perfectDifference hI

/-- Every ascending chain of perfect difference ideals in a difference quotient
`MvPolynomial (ι × ℕ) K ⧸ I` (`[Field K]`, `[Finite ι]`) stabilizes. -/
theorem exists_perfectDifference_chain_stabilizes {σ : K →+* K}
    {I : Ideal (MvPolynomial (ι × ℕ) K)}
    (hI : I.IsDifference (MvPolynomial.differenceEndo ι σ))
    (Q : ℕ →o Ideal (MvPolynomial (ι × ℕ) K ⧸ I))
    (hQ : ∀ k : ℕ, (Q k).IsPerfectDifference
      (differenceEndo (MvPolynomial.differenceEndo ι σ) hI)) :
    ∃ N : ℕ, ∀ m ≥ N, Q m = Q N :=
  Ideal.exists_perfectDifference_chain_stabilizes_of_exists_finset
    (fun _ hJ ↦ exists_finset_perfectClosure_eq hI hJ) Q hQ

end QuotientRittRaudenbush

end Ideal.Quotient

/-! ### Sharpness and positive-characteristic witnesses -/

namespace MvPolynomial

section Witnesses

private lemma differenceEval₂Hom_zero_eq_constantCoeff {R ι : Type*} [CommRing R] (σ : R →+* R) :
    differenceEval₂Hom σ (RingHom.id R) (0 : ι → R) = constantCoeff :=
  MvPolynomial.ringHom_ext (fun r ↦ by simp) fun ⟨i, m⟩ ↦ by simp [iterate_map_zero]

private lemma vanishingDifferenceIdeal_zero_eq_span_range_X {R ι : Type*} [CommRing R]
    (σ : R →+* R) :
    vanishingDifferenceIdeal σ (RingHom.id R) (0 : ι → R) =
      Ideal.span (Set.range (X : ι × ℕ → MvPolynomial (ι × ℕ) R)) := by
  refine le_antisymm ?_ ?_
  · intro f hf
    rw [mem_vanishingDifferenceIdeal_iff, differenceEval₂Hom_zero_eq_constantCoeff,
      constantCoeff_eq] at hf
    rw [f.as_sum]
    refine Ideal.sum_mem _ fun d hd ↦ ?_
    have hd0 : d ≠ 0 := fun h0 ↦ (mem_support_iff.mp hd) (h0 ▸ hf)
    obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.mpr hd0
    have hp1 : 1 ≤ d p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    have hd_eq : Finsupp.single p 1 + (d - Finsupp.single p 1) = d := by
      ext q; by_cases hqp : q = p
      · subst hqp; simp; omega
      · simp [hqp]
    have hmon : monomial d (f.coeff d) = X p * monomial (d - Finsupp.single p 1) (f.coeff d) := by
      rw [X, monomial_mul_monomial, one_mul, hd_eq]
    rw [hmon]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨p, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨⟨i, m⟩, rfl⟩
    rw [SetLike.mem_coe, mem_vanishingDifferenceIdeal_iff,
      differenceEval₂Hom_zero_eq_constantCoeff, constantCoeff_X]

private lemma eval₂Hom_eq_zero_of_vars_zero {R S σ₀ : Type*} [CommRing R] [CommRing S]
    (c : R →+* S) (y : σ₀ → S) {f : MvPolynomial σ₀ R} (hf0 : f.coeff 0 = 0)
    (hvars : ∀ p ∈ f.vars, y p = 0) :
    eval₂Hom c y f = 0 := by
  rw [f.as_sum, map_sum]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  have hd0 : d ≠ 0 := fun h0 ↦ (mem_support_iff.mp hd) (h0 ▸ hf0)
  obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.mpr hd0
  have hyp : y p = 0 := hvars p (support_subset_vars_of_mem_support hd hp)
  have hpos : d p ≠ 0 := Finsupp.mem_support_iff.mp hp
  rw [eval₂Hom_monomial, Finsupp.prod]
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hp (by rw [hyp, zero_pow hpos]))

private lemma range_jet_fin_one_eq_range_X (R : Type*) [CommSemiring R] :
    Set.range (fun m : ℕ ↦ (X (0, m) : MvPolynomial (Fin 1 × ℕ) R)) =
      Set.range (X : Fin 1 × ℕ → MvPolynomial (Fin 1 × ℕ) R) := by
  ext f
  simp only [Set.mem_range, Prod.exists]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨0, m, hm⟩, fun ⟨i, m, hm⟩ ↦ ⟨m, Subsingleton.elim (0 : Fin 1) i ▸ hm⟩⟩

/-- Over any field $K$ and endomorphism $\sigma : K \to K$, the jet augmentation ideal
$(X_{0, m} \mid m \in \mathbb{N}) \subseteq K\{X_0\}$ is a perfect difference ideal. -/
theorem isPerfectDifference_span_range_jet_fin_one {K : Type*} [Field K] (σ : K →+* K) :
    (Ideal.span (Set.range fun m : ℕ ↦
      (X (0, m) : MvPolynomial (Fin 1 × ℕ) K))).IsPerfectDifference
      (differenceEndo (Fin 1) σ) := by
  rw [range_jet_fin_one_eq_range_X, ← vanishingDifferenceIdeal_zero_eq_span_range_X σ]
  exact isPerfectDifference_vanishingDifferenceIdeal (f := RingHom.id K) (by ext; simp)
    σ.injective 0

/-- Over any field $K$ and endomorphism $\sigma : K \to K$, the jet augmentation ideal
$(X_{0, m} \mid m \in \mathbb{N}) \subseteq K\{X_0\}$ equals the principal perfect difference
closure of `diffX K 0 = X (0, 0)`. -/
theorem span_range_jet_fin_one_eq_perfectClosure_diffX {K : Type*} [Field K] (σ : K →+* K) :
    Ideal.span (Set.range fun m : ℕ ↦ (X (0, m) : MvPolynomial (Fin 1 × ℕ) K)) =
      Ideal.perfectClosure (differenceEndo (Fin 1) σ) {diffX K (0 : Fin 1)} := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le]
    rintro _ ⟨m, rfl⟩
    change X (0, m) ∈ Ideal.perfectClosure (differenceEndo (Fin 1) σ) {diffX K (0 : Fin 1)}
    rw [← differenceEndo_iterate_diffX (Fin 1) σ m 0]
    exact (Ideal.isDifference_perfectClosure _ _).iterate_mem
      (Ideal.subset_perfectClosure _ _ rfl) m
  · rw [Ideal.perfectClosure_le_iff (isPerfectDifference_span_range_jet_fin_one σ),
      Set.singleton_subset_iff, SetLike.mem_coe, diffX_def]
    exact Ideal.subset_span ⟨0, rfl⟩

/-- Over any field $K$, the jet augmentation ideal
$(X_{0, m} \mid m \in \mathbb{N}) \subseteq \mathrm{MvPolynomial}\,(\mathrm{Fin}\,1 \times
\mathbb{N})\,K$ is not finitely generated as an ordinary ideal (`¬ P.FG`). -/
theorem not_fg_span_range_jet_fin_one (K : Type*) [Field K] :
    ¬ (Ideal.span (Set.range fun m : ℕ ↦ (X (0, m) : MvPolynomial (Fin 1 × ℕ) K))).FG := by
  rintro ⟨S, hS⟩
  let M : ℕ := (S.biUnion fun f ↦ f.vars.image Prod.snd).sup id + 1
  let ev : MvPolynomial (Fin 1 × ℕ) K →+* Polynomial K :=
    eval₂Hom Polynomial.C fun p ↦ if p.2 = M then Polynomial.X else 0
  have hS_ker : (S : Set (MvPolynomial (Fin 1 × ℕ) K)) ⊆ RingHom.ker ev := by
    intro f hf
    have hfP : f ∈ vanishingDifferenceIdeal (RingHom.id K) (RingHom.id K) (0 : Fin 1 → K) := by
      rw [vanishingDifferenceIdeal_zero_eq_span_range_X, ← range_jet_fin_one_eq_range_X, ← hS]
      exact Ideal.subset_span hf
    rw [mem_vanishingDifferenceIdeal_iff, differenceEval₂Hom_zero_eq_constantCoeff,
      constantCoeff_eq] at hfP
    rw [SetLike.mem_coe, RingHom.mem_ker]
    refine eval₂Hom_eq_zero_of_vars_zero _ _ hfP fun p hp ↦ ?_
    have hlt : p.2 < M := Nat.lt_succ_of_le (Finset.le_sup (f := id)
      (Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_image_of_mem Prod.snd hp⟩))
    simp [hlt.ne]
  have hXM_mem : (X (0, M) : MvPolynomial (Fin 1 × ℕ) K) ∈ RingHom.ker ev := by
    refine (Ideal.span_le.mpr hS_ker) ?_; rw [hS]; exact Ideal.subset_span ⟨M, rfl⟩
  rw [RingHom.mem_ker] at hXM_mem
  have hevX : ev (X (0, M)) = Polynomial.X := by simp [ev]
  exact Polynomial.X_ne_zero (hevX ▸ hXM_mem)

/-- Positive-characteristic witness on `MvPolynomial (Fin 1 × ℕ) (ZMod 2)`: the jet augmentation
ideal $(X_{0, m} \mid m \in \mathbb{N})$ over $\mathbb{F}_2$ is a perfect difference ideal with
single-element perfect basis $\{X_{0, 0}\}$, yet is not finitely generated as an ordinary ideal. -/
theorem span_range_jet_zmod_two_perfect_basis_not_fg :
    (Ideal.span (Set.range fun m : ℕ ↦
        (X (0, m) : MvPolynomial (Fin 1 × ℕ) (ZMod 2)))).IsPerfectDifference
        (differenceEndo (Fin 1) (RingHom.id (ZMod 2))) ∧
      Ideal.span (Set.range fun m : ℕ ↦
        (X (0, m) : MvPolynomial (Fin 1 × ℕ) (ZMod 2))) =
        Ideal.perfectClosure (differenceEndo (Fin 1) (RingHom.id (ZMod 2)))
          {(X (0, 0) : MvPolynomial (Fin 1 × ℕ) (ZMod 2))} ∧
      ¬ (Ideal.span (Set.range fun m : ℕ ↦
        (X (0, m) : MvPolynomial (Fin 1 × ℕ) (ZMod 2)))).FG := by
  have hx : (X (0, 0) : MvPolynomial (Fin 1 × ℕ) (ZMod 2)) = diffX (ZMod 2) (0 : Fin 1) :=
    (diffX_def (ZMod 2) (0 : Fin 1)).symm
  rw [hx]
  exact ⟨isPerfectDifference_span_range_jet_fin_one (RingHom.id (ZMod 2)),
    span_range_jet_fin_one_eq_perfectClosure_diffX (RingHom.id (ZMod 2)),
    not_fg_span_range_jet_fin_one (ZMod 2)⟩

/-- Positive-characteristic Frobenius radicality witness on `MvPolynomial (Fin 1 × ℕ) (ZMod 2)`:
$X_{0, 0} + X_{0, 1}$ belongs to the perfect difference closure of
$\{X_{0, 0}^2 + X_{0, 1}^2\}$ because $(X_{0, 0} + X_{0, 1})^2 = X_{0, 0}^2 + X_{0, 1}^2$ in
characteristic $2$. -/
theorem mem_perfectClosure_frob_sum_zmod_two :
    (X (0, 0) + X (0, 1) : MvPolynomial (Fin 1 × ℕ) (ZMod 2)) ∈
      Ideal.perfectClosure (differenceEndo (Fin 1) (RingHom.id (ZMod 2)))
        {(X (0, 0) ^ 2 + X (0, 1) ^ 2 : MvPolynomial (Fin 1 × ℕ) (ZMod 2))} := by
  refine Ideal.isRadical_perfectClosure _ _ ⟨2, ?_⟩
  have htwo : (2 : MvPolynomial (Fin 1 × ℕ) (ZMod 2)) = 0 := by
    have h2 : (2 : ZMod 2) = 0 := rfl
    simpa only [map_ofNat, map_zero] using congrArg (C (σ := Fin 1 × ℕ)) h2
  have hsq : ((X (0, 0) + X (0, 1) : MvPolynomial (Fin 1 × ℕ) (ZMod 2)) ^ 2) =
      X (0, 0) ^ 2 + X (0, 1) ^ 2 := by
    calc
      (X (0, 0) + X (0, 1) : MvPolynomial (Fin 1 × ℕ) (ZMod 2)) ^ 2
          = X (0, 0) ^ 2 + X (0, 1) ^ 2 + 2 * (X (0, 0) * X (0, 1)) := by ring
      _ = X (0, 0) ^ 2 + X (0, 1) ^ 2 := by rw [htwo, zero_mul, add_zero]
  rw [hsq]; exact Ideal.subset_perfectClosure _ _ rfl

/-- In `MvPolynomial (ℕ × ℕ) ℚ`, the ideal spanned by all jet indeterminates
$\{X_{i, j} \mid i, j \in \mathbb{N}\}$ is a prime ideal. -/
theorem isPrime_span_range_X_nat_rat :
    (Ideal.span (Set.range (X : ℕ × ℕ → MvPolynomial (ℕ × ℕ) ℚ))).IsPrime := by
  rw [← vanishingDifferenceIdeal_zero_eq_span_range_X (RingHom.id ℚ)]
  exact isPrime_vanishingDifferenceIdeal (RingHom.id ℚ) (RingHom.id ℚ) 0

/-- In `MvPolynomial (ℕ × ℕ) ℚ`, the ideal spanned by all jet indeterminates
$\{X_{i, j} \mid i, j \in \mathbb{N}\}$ is a perfect difference ideal under
`differenceEndo ℕ (RingHom.id ℚ)`. -/
theorem isPerfectDifference_span_range_X_nat_rat :
    (Ideal.span (Set.range (X : ℕ × ℕ → MvPolynomial (ℕ × ℕ) ℚ))).IsPerfectDifference
      (differenceEndo ℕ (RingHom.id ℚ)) := by
  rw [← vanishingDifferenceIdeal_zero_eq_span_range_X (RingHom.id ℚ)]
  exact isPerfectDifference_vanishingDifferenceIdeal (f := RingHom.id ℚ) rfl
    Function.injective_id 0

/-- **Sharpness of `[Finite ι]` in the Ritt–Raudenbush Basis Theorem**: in
`MvPolynomial (ℕ × ℕ) ℚ`, the prime perfect difference ideal spanned by
$\{X_{i, j} \mid i, j \in \mathbb{N}\}$ admits no finite perfect basis. -/
theorem perfectClosure_finset_ne_span_range_X_nat_rat
    (E : Finset (MvPolynomial (ℕ × ℕ) ℚ)) :
    Ideal.perfectClosure (differenceEndo ℕ (RingHom.id ℚ))
        (E : Set (MvPolynomial (ℕ × ℕ) ℚ)) ≠
      Ideal.span (Set.range (X : ℕ × ℕ → MvPolynomial (ℕ × ℕ) ℚ)) := by
  let σ_ℕ := differenceEndo ℕ (RingHom.id ℚ)
  intro heq
  let M : ℕ := (E.biUnion fun f ↦ f.vars.image Prod.fst).sup id + 1
  let x : ℕ → ℚ := fun i ↦ if i = M then 1 else 0
  let Q := vanishingDifferenceIdeal (RingHom.id ℚ) (RingHom.id ℚ) x
  have hQ_perf : Q.IsPerfectDifference σ_ℕ :=
    isPerfectDifference_vanishingDifferenceIdeal (f := RingHom.id ℚ) rfl Function.injective_id x
  have hE_Q : (E : Set (MvPolynomial (ℕ × ℕ) ℚ)) ⊆ Q := by
    intro f hf
    have hfP : f ∈ vanishingDifferenceIdeal (RingHom.id ℚ) (RingHom.id ℚ) (0 : ℕ → ℚ) := by
      rw [vanishingDifferenceIdeal_zero_eq_span_range_X, ← heq]
      exact Ideal.subset_perfectClosure σ_ℕ (E : Set _) hf
    rw [mem_vanishingDifferenceIdeal_iff, differenceEval₂Hom_zero_eq_constantCoeff,
      constantCoeff_eq] at hfP
    rw [SetLike.mem_coe, mem_vanishingDifferenceIdeal_iff, differenceEval₂Hom_def]
    refine eval₂Hom_eq_zero_of_vars_zero _ _ hfP fun p hp ↦ ?_
    have hlt : p.1 < M := Nat.lt_succ_of_le (Finset.le_sup (f := id)
      (Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_image_of_mem Prod.fst hp⟩))
    simp [x, hlt.ne]
  have hP_le_Q : Ideal.span (Set.range (X : ℕ × ℕ → MvPolynomial (ℕ × ℕ) ℚ)) ≤ Q := by
    rw [← heq, Ideal.perfectClosure_le_iff hQ_perf]; exact hE_Q
  have hXM_Q : (X (M, 0) : MvPolynomial (ℕ × ℕ) ℚ) ∈ Q :=
    hP_le_Q (Ideal.subset_span ⟨(M, 0), rfl⟩)
  rw [mem_vanishingDifferenceIdeal_iff, differenceEval₂Hom_X] at hXM_Q
  simp [x] at hXM_Q

/-- Failure of `WellFoundedGT` on perfect difference ideals of `MvPolynomial (ℕ × ℕ) ℚ`, showing
that `[Finite ι]` is also necessary for the ascending chain condition on perfect difference
ideals. -/
theorem not_wellFoundedGT_perfectDifference_nat_rat :
    ¬ WellFoundedGT {P : Ideal (MvPolynomial (ℕ × ℕ) ℚ) //
      P.IsPerfectDifference (differenceEndo ℕ (RingHom.id ℚ))} := by
  rw [Ideal.wellFoundedGT_isPerfectDifference_iff]
  intro hfin
  obtain ⟨E, _, hE⟩ := hfin _ isPerfectDifference_span_range_X_nat_rat
  exact perfectClosure_finset_ne_span_range_X_nat_rat E hE.symm
end Witnesses
end MvPolynomial
