module

public import PaperLib.Combinatorics.IntegerTiling.SlabBasis
public import PaperLib.Combinatorics.IntegerTiling.Tijdeman

import PaperLib.RingTheory.RootsOfUnity.VanishingSum
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.Ring

/-!
# Periodic Integer Tilings: General Subgroup Reduction and Slab Reduction

This module develops two structural reduction principles for cyclic tilings
$A \oplus B = \mathbb{Z}/M\mathbb{Z}$ and establishes the Coven–Meyerowitz `(T2)` property under
each reduction:

1. **General subgroup reduction**: if $A \subseteq p\mathbb{Z}/M\mathbb{Z}$ for a prime $p \mid M$
   and $\gcd(|A|, |B| / p)$ has at most two distinct prime factors (in particular, if $M$ has at
   most three prime factors and $p^2 \nmid |B|$), then both $A$ and $B$ satisfy `(T2)`.
2. **Subtile equivalence**: for a prime $p \mid M$ and $A \oplus B = \mathbb{Z}/M\mathbb{Z}$,
   injectivity of reduction modulo $M / p$ on $B$ together with
   $\Pi_p(t + A) \oplus \pi(B) = \mathbb{Z}/(M/p)\mathbb{Z}$ for all $t \in \mathbb{Z}/M\mathbb{Z}$
   is equivalent to requiring that for every $d$ with $p^{v_p(M)} \mid d \mid M$, either
   $\Phi_d(X) \mid A(X)$ or $\Phi_{d / p^\alpha}(X) \mid B(X)$ for all $1 \le \alpha \le v_p(M)$
   (and either condition automatically forces $\Phi_{p^{v_p(M)}}(X) \mid A(X)$).
3. **Slab reduction**: whenever the subtile equivalence condition holds and
   $\gcd(|A| / p, |B|)$ has at most two prime factors (in particular, when $M$ has at most three
   prime factors and $p^2 \nmid |A|$, or when $A$ is $M$-fibered in $p$), both $A$ and $B$ satisfy
   `(T2)`.

## Main declarations

* `ZMod.IsTiling.satisfiesT2_of_subset_grid_of_card_primeFactors_gcd_div_le_two`,
  `ZMod.IsTiling.satisfiesT2_of_subset_grid_right_of_card_primeFactors_gcd_div_le_two`,
  `ZMod.IsTiling.satisfiesT2_of_subset_grid_of_not_sq_dvd_card`,
  `ZMod.IsTiling.satisfiesT2_of_subset_grid_right_of_not_sq_dvd_card`: general subgroup reduction
  for `(T2)` and its specialization to $p \parallel |B|$ ($p \parallel |A|$) for periods with at
  most three prime factors.
* `ZMod.IsTiling.slabProj_vadd_isTiling_of_forall_cyclotomic_dvd`,
  `ZMod.IsTiling.cyclotomic_pow_factorization_dvd_of_forall_cyclotomic_dvd`,
  `ZMod.IsTiling.cyclotomic_pow_factorization_dvd_of_forall_slabProj_vadd_isTiling`,
  `ZMod.IsTiling.forall_cyclotomic_dvd_of_forall_slabProj_vadd_isTiling`,
  `ZMod.IsTiling.forall_slabProj_vadd_isTiling_iff`: forward, converse, and equivalence theorems
  for slab-projected subtilings $\Pi_p(t + A) \oplus \pi(B) = \mathbb{Z}/(M/p)\mathbb{Z}$.
* `ZMod.IsTiling.satisfiesT2_of_slab_reduction_of_card_primeFactors_gcd_le_two`,
  `ZMod.IsTiling.satisfiesT2_of_slab_reduction_of_not_sq_dvd_card`,
  `ZMod.IsTopFibered.cyclotomic_dvd_setMaskPoly`,
  `ZMod.IsTiling.satisfiesT2_of_isTopFibered_of_card_primeFactors_gcd_div_le_two`,
  `ZMod.IsTiling.satisfiesT2_of_isTopFibered_right_of_card_primeFactors_gcd_div_le_two`,
  `ZMod.IsTiling.satisfiesT2_of_isTopFibered_of_not_sq_dvd_card`,
  `ZMod.IsTiling.satisfiesT2_of_isTopFibered_right_of_not_sq_dvd_card`: slab reduction for `(T2)`
  and its specializations to $p \parallel |A|$ and top-fibered tiles.
* `ZMod.exists_slabProj_vadd_isTiling_witness_zmod_twelve`,
  `ZMod.exists_not_slabProj_vadd_isTiling_of_not_cyclotomic_zmod_twelve`,
  `ZMod.exists_subgroup_and_slab_reduction_witness_zmod_sixty`: concrete `[Nontrivial]`
  non-vacuity and sharpness witnesses on $\mathbb{Z}/12\mathbb{Z}$ and $\mathbb{Z}/60\mathbb{Z}$.
-/

@[expose] public section

namespace ZMod

open Polynomial
open scoped Pointwise

private lemma neZero_div_of_dvd {M p : ℕ} [NeZero M] (hp : p.Prime) (hpM : p ∣ M) :
    NeZero (M / p) :=
  ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hpM) hp.pos).ne'⟩

private lemma div_prime_eq_pow_sub_one_mul_primeCofactor {M p : ℕ} [NeZero M] (hp : p.Prime)
    (hpM : p ∣ M) : M / p = p ^ (M.factorization p - 1) * primeCofactor M p := by
  have hn : 1 ≤ M.factorization p := (hp.dvd_iff_one_le_factorization (NeZero.ne M)).mp hpM
  have hmul : p * (p ^ (M.factorization p - 1) * primeCofactor M p) = p * (M / p) := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn, pow_factorization_mul_primeCofactor,
      Nat.mul_div_cancel' hpM]
  exact (Nat.eq_of_mul_eq_mul_left hp.pos hmul).symm

private lemma cyclotomic_dvd_setMaskPoly_vadd_iff_of_one_le {M : ℕ} [NeZero M] (t : ZMod M)
    (A : Finset (ZMod M)) {s : ℕ} (hsM : s ∣ M) (hs1 : 1 ≤ s) :
    Polynomial.cyclotomic s ℤ ∣ setMaskPoly (t +ᵥ A) ↔
      Polynomial.cyclotomic s ℤ ∣ setMaskPoly A := by
  rcases eq_or_lt_of_le hs1 with rfl | hs_gt
  · have h1 : ∀ S : Finset (ZMod M), Polynomial.cyclotomic 1 ℤ ∣ setMaskPoly S ↔ S = ∅ :=
      fun S ↦ ⟨fun ⟨Q, hQ⟩ ↦ by
        have hev := congrArg (eval 1) hQ
        rw [eval_one_setMaskPoly, eval_mul, cyclotomic_one] at hev; norm_num at hev; exact hev,
        fun h ↦ by simp [h]⟩
    rw [h1, h1, ← Finset.card_eq_zero, ← Finset.card_eq_zero, Finset.card_vadd_finset]
  · exact cyclotomic_dvd_setMaskPoly_vadd_iff t A hsM hs_gt

private lemma X_pow_sub_one_dvd_of_forall_cyclotomic_dvd {N : ℕ} (hN : 0 < N) {P : Polynomial ℤ}
    (hcyc : ∀ d ∈ N.divisors, Polynomial.cyclotomic d ℤ ∣ P) :
    (X ^ N - 1 : Polynomial ℤ) ∣ P := by
  classical
  let F : Polynomial ℤ := X ^ N - 1
  have hF_monic : F.Monic := Polynomial.monic_X_pow_sub_C 1 hN.ne'
  have hF_deg : F.natDegree = N := by
    simpa [F] using Polynomial.natDegree_X_pow_sub_C (n := N) (1 : ℤ)
  have hF_ne1 : F ≠ 1 := fun h1 ↦ by
    have := congrArg Polynomial.natDegree h1; rw [hF_deg, Polynomial.natDegree_one] at this; lia
  let R : Polynomial ℤ := P %ₘ F
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hF_monic]; by_contra hR0
  have hR_deg := hF_deg ▸ Polynomial.natDegree_modByMonic_lt P hF_monic hF_ne1
  let RC : Polynomial ℂ := R.map (algebraMap ℤ ℂ)
  have hRC0 : RC ≠ 0 := fun h ↦ hR0 <|
    Polynomial.map_injective (algebraMap ℤ ℂ) Int.cast_injective (by simpa [RC] using h)
  have hRC_deg : RC.natDegree < N := Polynomial.natDegree_map_le.trans_lt hR_deg
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / ↑N)
  have hζ : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hN.ne'
  let S : Finset ℂ := (Finset.range N).image fun k ↦ ζ ^ k
  have hS_card : S.card = N := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    exact fun j hj k hk heq ↦ hζ.pow_inj (Finset.mem_range.mp hj) (Finset.mem_range.mp hk) heq
  have hS_roots : S ⊆ RC.roots.toFinset := fun μ hμ ↦ by
    rcases Finset.mem_image.mp hμ with ⟨k, _, rfl⟩
    have hμ_pow : (ζ ^ k) ^ N = 1 := by
      rw [← pow_mul, mul_comm k N, pow_mul, hζ.pow_eq_one, one_pow]
    have hd_dvd : orderOf (ζ ^ k) ∣ N := orderOf_dvd_of_pow_eq_one hμ_pow
    have haeval_P := ((IsPrimitiveRoot.orderOf (ζ ^ k)).aeval_eq_zero_iff_cyclotomic_int_dvd
      (Nat.pos_of_dvd_of_pos hd_dvd hN).ne' P).mpr
      (hcyc _ (Nat.mem_divisors.mpr ⟨hd_dvd, hN.ne'⟩))
    have haeval_R : Polynomial.aeval (ζ ^ k) R = 0 := by
      have hdiv := congrArg (Polynomial.aeval (ζ ^ k)) (Polynomial.modByMonic_add_div P F)
      have haeval_F : Polynomial.aeval (ζ ^ k) F = 0 := by simp [F, hμ_pow]
      rwa [map_add, map_mul, haeval_F, zero_mul, add_zero, haeval_P] at hdiv
    rwa [Multiset.mem_toFinset, Polynomial.mem_roots hRC0, Polynomial.IsRoot,
      Polynomial.eval_map_algebraMap]
  have hcard_le : N ≤ RC.natDegree := hS_card ▸
    (Finset.card_le_card hS_roots).trans ((Multiset.toFinset_card_le _).trans RC.card_roots')
  lia

private lemma inducedWeight_setWeight_of_injOn {M N : ℕ} [NeZero M] (hNM : N ∣ M)
    {B : Finset (ZMod M)} (hinj : Set.InjOn (ZMod.castHom hNM (ZMod N)) B) :
    inducedWeight N (setWeight B) = setWeight (B.image (ZMod.castHom hNM (ZMod N))) := by
  ext y; rw [inducedWeight_eq_sum_castHom hNM, setWeight_apply]
  by_cases hy : y ∈ B.image (ZMod.castHom hNM (ZMod N))
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    rw [Finset.sum_eq_single b]
    · simp [setWeight_apply, hb]
    · intro x hx_mem hxb; by_cases hx : x ∈ B
      · exact absurd (hinj hx hb (Finset.mem_filter.mp hx_mem).2) hxb
      · simp [setWeight_apply, hx]
    · exact fun h ↦ False.elim (h (Finset.mem_filter.mpr ⟨Finset.mem_univ b, rfl⟩))
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy]
    exact Finset.sum_eq_zero fun x hx ↦ by
      have hx_not : x ∉ B := fun h ↦
        hy (Finset.mem_image.mpr ⟨x, h, (Finset.mem_filter.mp hx).2⟩)
      simp [setWeight_apply, hx_not]

private lemma cyclotomic_dvd_setMaskPoly_image_iff {M N d : ℕ} [NeZero M] [NeZero N] (hNM : N ∣ M)
    (hdN : d ∣ N) {B : Finset (ZMod M)} (hinj : Set.InjOn (ZMod.castHom hNM (ZMod N)) B) :
    Polynomial.cyclotomic d ℤ ∣ setMaskPoly (B.image (ZMod.castHom hNM (ZMod N))) ↔
      Polynomial.cyclotomic d ℤ ∣ setMaskPoly B := by
  rw [setMaskPoly_eq_maskPoly, setMaskPoly_eq_maskPoly, ← inducedWeight_setWeight_of_injOn hNM hinj]
  exact cyclotomic_dvd_maskPoly_inducedWeight_iff hNM hdN _

private lemma isPrimePow_dvd_div_prime_of_ne {M p s : ℕ} [NeZero M] (hp : p.Prime)
    (hpM : p ∣ M) (hsM : s ∣ M) (hsP : IsPrimePow s) (hne : s ≠ p ^ M.factorization p) :
    s ∣ M / p := by
  obtain ⟨q, α, hq, hα, rfl⟩ := (isPrimePow_nat_iff s).mp hsP
  by_cases hqp : q = p
  · subst hqp
    have hlt : α < M.factorization q := lt_of_le_of_ne
      ((hq.pow_dvd_iff_le_factorization (NeZero.ne M)).mp hsM) fun heq ↦ hne (heq ▸ rfl)
    rw [div_prime_eq_pow_sub_one_mul_primeCofactor hq hpM]
    exact dvd_mul_of_dvd_left (pow_dvd_pow q (by lia)) _
  · exact (((Nat.coprime_primes hq hp).mpr hqp).pow_left α).dvd_of_dvd_mul_right
      (by rwa [Nat.div_mul_cancel hpM])

private lemma isPrimePow_dvd_primeCofactor_of_coprime {M p s : ℕ} (hsM : s ∣ M)
    (hcop : s.Coprime (p ^ M.factorization p)) : s ∣ M / p ^ M.factorization p :=
  hcop.dvd_of_dvd_mul_left (by rwa [Nat.mul_div_cancel' (Nat.ordProj_dvd M p)])

section GeneralSubgroupReduction

/-- **General Subgroup Reduction**: if $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ ($M \ne 0$) with
$A \subseteq p\mathbb{Z}/M\mathbb{Z}$ for a prime $p \mid M$ and $\gcd(|A|, |B| / p)$ has at
most two distinct prime factors, then both $A$ and $B$ satisfy condition `(T2)`. -/
theorem IsTiling.satisfiesT2_of_subset_grid_of_card_primeFactors_gcd_div_le_two {M : ℕ} [NeZero M]
    {A B : Finset (ZMod M)} (h : IsTiling A B) {p : ℕ} (hp : p.Prime) (hpM : p ∣ M)
    (hA : A ⊆ grid 0 p) (hgcd : (Nat.gcd A.card (B.card / p)).primeFactors.card ≤ 2) :
    SatisfiesT2 A ∧ SatisfiesT2 B := by
  have : NeZero (M / p) := neZero_div_of_dvd hp hpM
  have hcardA := card_subgroupContract_of_subset_grid hp hpM hA
  have hT2 : ∀ ν < p, SatisfiesT2 (subgroupContract p A) ∧ SatisfiesT2 (cosetSlice p ν B) :=
    fun ν hν ↦
      (h.cosetSlice_of_subset_grid hp hpM hA hν).satisfiesT2_of_card_primeFactors_gcd_le_two
        (by rwa [hcardA, h.card_cosetSlice_of_subset_grid hp hpM hA hν])
  exact h.satisfiesT2_of_subgroupContract_and_cosetSlice hp hpM hA (hT2 0 hp.pos).1
    fun ν hν ↦ (hT2 ν hν).2

/-- Symmetric right-hand form of general subgroup reduction: if
$A \oplus B = \mathbb{Z}/M\mathbb{Z}$ ($M \ne 0$) with $B \subseteq p\mathbb{Z}/M\mathbb{Z}$
for a prime $p \mid M$ and $\gcd(|A| / p, |B|)$ has at most two distinct prime factors, then both
$A$ and $B$ satisfy condition `(T2)`. -/
theorem IsTiling.satisfiesT2_of_subset_grid_right_of_card_primeFactors_gcd_div_le_two {M : ℕ}
    [NeZero M] {A B : Finset (ZMod M)} (h : IsTiling A B) {p : ℕ} (hp : p.Prime) (hpM : p ∣ M)
    (hB : B ⊆ grid 0 p) (hgcd : (Nat.gcd (A.card / p) B.card).primeFactors.card ≤ 2) :
    SatisfiesT2 A ∧ SatisfiesT2 B :=
  (h.symm.satisfiesT2_of_subset_grid_of_card_primeFactors_gcd_div_le_two hp hpM hB
    (by rwa [Nat.gcd_comm])).symm

/-- **Three-Prime Subgroup Reduction Specialization**: if $M \ne 0$ has at most three distinct
prime factors, $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ with $A \subseteq p\mathbb{Z}/M\mathbb{Z}$
for a prime $p \mid M$, and $p^2 \nmid |B|$ (so $p \parallel |B|$), then both $A$ and $B$ satisfy
condition `(T2)`. -/
theorem IsTiling.satisfiesT2_of_subset_grid_of_not_sq_dvd_card {M : ℕ} [NeZero M]
    (hM : M.primeFactors.card ≤ 3) {A B : Finset (ZMod M)} (h : IsTiling A B) {p : ℕ}
    (hp : p.Prime) (hpM : p ∣ M) (hA : A ⊆ grid 0 p) (hp2 : ¬ p ^ 2 ∣ B.card) :
    SatisfiesT2 A ∧ SatisfiesT2 B := by
  have : NeZero (M / p) := neZero_div_of_dvd hp hpM
  have hmul : A.card * (B.card / p) = M / p := by
    rw [← card_subgroupContract_of_subset_grid hp hpM hA,
      ← h.card_cosetSlice_of_subset_grid hp hpM hA hp.pos,
      (h.cosetSlice_of_subset_grid hp hpM hA hp.pos).card_mul_card]
  have hpB_eq : p * (B.card / p) = B.card := Nat.eq_of_mul_eq_mul_left h.nonempty_left.card_pos <|
    by rw [mul_left_comm, hmul, Nat.mul_div_cancel' hpM, h.card_mul_card]
  have hnp_div : ¬ p ∣ B.card / p := fun hd ↦ hp2 <| by
    rw [sq, ← hpB_eq]; exact Nat.mul_dvd_mul_left p hd
  have hsub : (Nat.gcd A.card (B.card / p)).primeFactors ⊆ M.primeFactors.erase p := fun q hq ↦
    Finset.mem_erase.mpr ⟨fun hqp ↦ hnp_div
      ((Nat.dvd_of_mem_primeFactors (hqp ▸ hq)).trans (Nat.gcd_dvd_right _ _)),
      Nat.primeFactors_mono ((Nat.gcd_dvd_left _ _).trans ⟨B.card, h.card_mul_card.symm⟩)
        (NeZero.ne M) hq⟩
  have hgcd : (Nat.gcd A.card (B.card / p)).primeFactors.card ≤ 2 := by
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Nat.mem_primeFactors.mpr ⟨hp, hpM, NeZero.ne M⟩)] at hle; lia
  exact h.satisfiesT2_of_subset_grid_of_card_primeFactors_gcd_div_le_two hp hpM hA hgcd

/-- Symmetric right-hand form of the three-prime subgroup reduction specialization: if $M \ne 0$
has at most three distinct prime factors, $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ with
$B \subseteq p\mathbb{Z}/M\mathbb{Z}$ for a prime $p \mid M$, and $p^2 \nmid |A|$, then both $A$
and $B$ satisfy condition `(T2)`. -/
theorem IsTiling.satisfiesT2_of_subset_grid_right_of_not_sq_dvd_card {M : ℕ} [NeZero M]
    (hM : M.primeFactors.card ≤ 3) {A B : Finset (ZMod M)} (h : IsTiling A B) {p : ℕ}
    (hp : p.Prime) (hpM : p ∣ M) (hB : B ⊆ grid 0 p) (hp2 : ¬ p ^ 2 ∣ A.card) :
    SatisfiesT2 A ∧ SatisfiesT2 B :=
  (h.symm.satisfiesT2_of_subset_grid_of_not_sq_dvd_card hM hp hpM hB hp2).symm

end GeneralSubgroupReduction

section SubtileEquivalence

/-- **Subtile Equivalence (Forward Direction)**: let $A \oplus B = \mathbb{Z}/M\mathbb{Z}$
($M \ne 0$), let $p \mid M$ be prime, and assume $\Phi_{p^{v_p(M)}}(X) \mid A(X)$. If for every
divisor $d$ with $p^{v_p(M)} \mid d \mid M$ either $\Phi_d(X) \mid A(X)$ or
$\Phi_{d / p^\alpha}(X) \mid B(X)$ for all $1 \le \alpha \le v_p(M)$, then the canonical projection
$\pi : \mathbb{Z}/M\mathbb{Z} \to \mathbb{Z}/(M/p)\mathbb{Z}$ is injective on $B$ and
$\Pi_p(t + A) \oplus \pi(B) = \mathbb{Z}/(M/p)\mathbb{Z}$ for every $t \in \mathbb{Z}/M\mathbb{Z}$.
-/
theorem IsTiling.slabProj_vadd_isTiling_of_forall_cyclotomic_dvd {M : ℕ} [NeZero M]
    {A B : Finset (ZMod M)} (h : IsTiling A B) {p : ℕ} (hp : p.Prime) (hpM : p ∣ M)
    (hpn : Polynomial.cyclotomic (p ^ M.factorization p) ℤ ∣ setMaskPoly A)
    (hdvd : ∀ d, p ^ M.factorization p ∣ d → d ∣ M →
      Polynomial.cyclotomic d ℤ ∣ setMaskPoly A ∨
        ∀ α ∈ Finset.Icc 1 (M.factorization p),
          Polynomial.cyclotomic (d / p ^ α) ℤ ∣ setMaskPoly B) :
    Set.InjOn (ZMod.castHom (Nat.div_dvd_of_dvd hpM) (ZMod (M / p))) B ∧
      ∀ t : ZMod M,
        IsTiling (slabProj p (t +ᵥ A))
          (B.image (ZMod.castHom (Nat.div_dvd_of_dvd hpM) (ZMod (M / p)))) := by
  have hNM : M / p ∣ M := Nat.div_dvd_of_dvd hpM
  have : NeZero (M / p) := neZero_div_of_dvd hp hpM
  have hMp_pos : 0 < M / p := NeZero.pos (M / p)
  let π := ZMod.castHom hNM (ZMod (M / p))
  let wB : ZMod (M / p) → ℤ := inducedWeight (M / p) (setWeight B)
  have hcard_proj : ∀ t : ZMod M, (slabProj p (t +ᵥ A)).card = A.card / p := fun t ↦ by
    have hp_t := (cyclotomic_dvd_setMaskPoly_vadd_iff_of_one_le t A (Nat.ordProj_dvd M p)
      (Nat.one_le_pow _ _ hp.pos)).mpr hpn
    rw [(card_slabProj_of_cyclotomic_dvd hp hpM hp_t).2, Finset.card_vadd_finset]
  have hp_dvd_A : p ∣ A.card := (card_slabProj_of_cyclotomic_dvd hp hpM hpn).1
  have hconv : ∀ t : ZMod M,
      weightConv (setWeight (slabProj p (t +ᵥ A))) wB = fun _ ↦ 1 := fun t ↦ by
    let P : Polynomial ℤ :=
      maskPoly (setWeight (slabProj p (t +ᵥ A))) * maskPoly wB -
        ∑ j ∈ Finset.range (M / p), Polynomial.X ^ j
    have hcyc_all : ∀ s ∈ (M / p).divisors, Polynomial.cyclotomic s ℤ ∣ P := fun s hs ↦ by
      have hsM_div : s ∣ M / p := Nat.dvd_of_mem_divisors hs
      have hs_pos : 0 < s := Nat.pos_of_mem_divisors hs
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hs_pos) with rfl | hs1
      · rw [Polynomial.cyclotomic_one, ← Polynomial.C_1, Polynomial.dvd_iff_isRoot,
          Polynomial.IsRoot]
        have hev_A : (maskPoly (setWeight (slabProj p (t +ᵥ A)))).eval 1 =
            ((A.card / p : ℕ) : ℤ) := by
          rw [← setMaskPoly_eq_maskPoly, eval_one_setMaskPoly, hcard_proj t]
        have hev_wB : (maskPoly wB).eval 1 = (B.card : ℤ) := by
          rw [eval_one_maskPoly]; dsimp only [wB]; rw [sum_inducedWeight]; simp [setWeight_apply]
        have hmul_div : (A.card / p) * B.card = M / p := Nat.eq_of_mul_eq_mul_left hp.pos <| by
          rw [← mul_assoc, Nat.mul_div_cancel' hp_dvd_A, h.card_mul_card, Nat.mul_div_cancel' hpM]
        simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_finsetSum,
          Polynomial.eval_pow, Polynomial.eval_X, one_pow, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, mul_one, hev_A, hev_wB]
        rw [← Nat.cast_mul, hmul_div, sub_self]
      · refine dvd_sub ?_ (Polynomial.cyclotomic_dvd_geom_sum_of_dvd ℤ hsM_div hs1.ne')
        let β : ℕ := s.factorization p
        let u : ℕ := s / p ^ β
        have hs_decomp : s = p ^ β * u := (Nat.mul_div_cancel' (Nat.ordProj_dvd s p)).symm
        have hM_div_eq := div_prime_eq_pow_sub_one_mul_primeCofactor hp hpM
        have hβ_lt : β < M.factorization p := by
          have hn : 1 ≤ M.factorization p := (hp.dvd_iff_one_le_factorization (NeZero.ne M)).mp hpM
          have hle := (Nat.factorization_le_iff_dvd hs_pos.ne' hMp_pos.ne').mpr hsM_div p
          rw [hM_div_eq, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero)
            (primeCofactor_pos M p).ne', Finsupp.add_apply, hp.factorization_pow,
            Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd
            (not_dvd_primeCofactor hp), add_zero] at hle
          change β ≤ M.factorization p - 1 at hle; lia
        have hu_pos : 1 ≤ u :=
          Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (Nat.ordProj_dvd s p)) hs_pos
        have hu_dvd : u ∣ M / p ^ M.factorization p := by
          have hcop := Nat.coprime_comm.mpr
            (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hs_pos.ne'))
          have hu_div_s := (Nat.div_dvd_of_dvd (Nat.ordProj_dvd s p)).trans hsM_div
          rw [hM_div_eq] at hu_div_s
          simpa [primeCofactor_def] using (hcop.pow_right _).dvd_of_dvd_mul_left hu_div_s
        have hu_dvd_M : p ^ M.factorization p * u ∣ M := by
          conv_rhs => rw [← pow_factorization_mul_primeCofactor M p, primeCofactor_def]
          exact mul_dvd_mul_left _ hu_dvd
        have hdvd_s : Polynomial.cyclotomic (p ^ β * u) ℤ ∣ setMaskPoly (slabProj p (t +ᵥ A)) ∨
            Polynomial.cyclotomic (p ^ β * u) ℤ ∣ maskPoly wB := by
          rcases hdvd (p ^ M.factorization p * u) (dvd_mul_right _ _) hu_dvd_M with hA_div | hB_all
          · by_cases hsA : Polynomial.cyclotomic s ℤ ∣ setMaskPoly A
            · exact Or.inl (cyclotomic_dvd_setMaskPoly_slabProj_of_cyclotomic_dvd hp hpM hu_dvd
                hu_pos hβ_lt hA_div (hs_decomp ▸ hsA) t)
            · have hsB := (h.cyclotomic_dvd_or (hsM_div.trans hNM) hs1.ne').resolve_left hsA
              rw [setMaskPoly_eq_maskPoly] at hsB
              exact Or.inr
                (hs_decomp ▸ (cyclotomic_dvd_maskPoly_inducedWeight_iff hNM hsM_div _).mpr hsB)
          · let α : ℕ := M.factorization p - β
            have hB_s := hB_all α (Finset.mem_Icc.mpr ⟨by lia, Nat.sub_le _ _⟩)
            have hdiv_eq : p ^ M.factorization p * u / p ^ α = p ^ β * u := by
              rw [show p ^ M.factorization p = p ^ α * p ^ β by
                rw [← pow_add, Nat.sub_add_cancel hβ_lt.le], mul_assoc,
                Nat.mul_div_cancel_left _ (pow_pos hp.pos α)]
            rw [hdiv_eq, ← hs_decomp, setMaskPoly_eq_maskPoly] at hB_s
            exact Or.inr
              (hs_decomp ▸ (cyclotomic_dvd_maskPoly_inducedWeight_iff hNM hsM_div _).mpr hB_s)
        rw [← setMaskPoly_eq_maskPoly, hs_decomp]
        exact hdvd_s.elim (fun hL ↦ dvd_mul_of_dvd_left hL _) (fun hR ↦ dvd_mul_of_dvd_right hR _)
    have hX_dvd_P := X_pow_sub_one_dvd_of_forall_cyclotomic_dvd hMp_pos hcyc_all
    have hconv_sub := X_pow_sub_one_dvd_maskPoly_mul_sub_weightConv
      (setWeight (slabProj p (t +ᵥ A))) wB
    have hdiff : (X ^ (M / p) - 1 : Polynomial ℤ) ∣
        maskPoly (weightConv (setWeight (slabProj p (t +ᵥ A))) wB - fun _ ↦ 1) := by
      have h1 : (∑ j ∈ Finset.range (M / p), (Polynomial.X : Polynomial ℤ) ^ j) =
          maskPoly (fun _ : ZMod (M / p) ↦ (1 : ℤ)) := by
        rw [← setMaskPoly_univ, setMaskPoly_eq_maskPoly]
        exact congrArg maskPoly (by ext x; simp [setWeight_apply])
      rw [maskPoly_sub, ← h1]; simpa [P] using dvd_sub hX_dvd_P hconv_sub
    by_contra hne
    have hmp0 : maskPoly (weightConv (setWeight (slabProj p (t +ᵥ A))) wB - fun _ ↦ 1) ≠ 0 :=
      fun h0 ↦ hne (sub_eq_zero.mp (maskPoly_eq_zero_iff.mp h0))
    have hdeg_lt := natDegree_maskPoly_lt hmp0
    have hdeg_le := Polynomial.natDegree_le_of_dvd hdiff hmp0
    rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C] at hdeg_le; lia
  have hinj : Set.InjOn π B := fun b₁ hb₁ b₂ hb₂ hπ ↦ by
    by_contra hne; obtain ⟨a, ha⟩ := h.nonempty_left
    have h0_mem : (0 : ZMod (M / p)) ∈ slabProj p ((-a) +ᵥ A) := by
      rw [slabProj_eq_image_castHom hNM, Finset.mem_image]
      refine ⟨0, mem_slabRestrict_iff.mpr ⟨?_, by rw [arrayCoord_zero]; exact pow_pos hp.pos _⟩,
        map_zero _⟩
      simpa [vadd_eq_add] using Finset.vadd_mem_vadd_finset (a := -a) ha
    let y : ZMod (M / p) := π b₁
    have hsub : ({b₁, b₂} : Finset (ZMod M)) ⊆
        Finset.univ.filter fun x : ZMod M ↦ π x = y := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · rw [Finset.mem_singleton.mp hx2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ.symm⟩
    have hw_ge2 : (2 : ℤ) ≤ wB y := by
      dsimp only [wB]; rw [inducedWeight_eq_sum_castHom hNM]
      have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg (f := setWeight B) hsub fun x _ _ ↦ by
        rw [setWeight_apply]; split_ifs <;> norm_num
      have hpair : ∑ x ∈ ({b₁, b₂} : Finset (ZMod M)), setWeight B x = 2 := by
        rw [Finset.sum_pair hne, setWeight_apply, setWeight_apply,
          ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_coe.mp hb₁) h,
          ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_coe.mp hb₂) h]
        norm_num
      rwa [hpair] at hsum_le
    have hconv_y := congrFun (hconv (-a)) y; rw [weightConv_apply] at hconv_y
    have hnonneg : ∀ z : ZMod (M / p), 0 ≤ setWeight (slabProj p ((-a) +ᵥ A)) (y - z) * wB z :=
      fun z ↦ mul_nonneg (by rw [setWeight_apply]; split_ifs <;> norm_num) (by
        dsimp only [wB]; rw [inducedWeight_eq_sum_castHom hNM]
        exact Finset.sum_nonneg fun x _ ↦ by rw [setWeight_apply]; split_ifs <;> norm_num)
    have hterm_le := Finset.single_le_sum
      (f := fun z ↦ setWeight (slabProj p ((-a) +ᵥ A)) (y - z) * wB z)
      (fun z _ ↦ hnonneg z) (Finset.mem_univ y)
    rw [sub_self, setWeight_apply, ite_eq_left_iff.mpr fun h ↦ absurd h0_mem h, one_mul,
      hconv_y] at hterm_le
    lia
  refine ⟨hinj, fun t ↦ ?_⟩
  rw [isTiling_iff_weightConv_setWeight, ← inducedWeight_setWeight_of_injOn hNM hinj]
  exact hconv t

/-- The `∀ d` cyclotomic divisibility condition of subtile equivalence automatically forces
$\Phi_{p^{v_p(M)}}(X) \mid A(X)$. -/
theorem IsTiling.cyclotomic_pow_factorization_dvd_of_forall_cyclotomic_dvd {M : ℕ} [NeZero M]
    {A B : Finset (ZMod M)} (h : IsTiling A B) {p : ℕ} (hp : p.Prime) (hpM : p ∣ M)
    (hdvd : ∀ d, p ^ M.factorization p ∣ d → d ∣ M →
      Polynomial.cyclotomic d ℤ ∣ setMaskPoly A ∨
        ∀ α ∈ Finset.Icc 1 (M.factorization p),
          Polynomial.cyclotomic (d / p ^ α) ℤ ∣ setMaskPoly B) :
    Polynomial.cyclotomic (p ^ M.factorization p) ℤ ∣ setMaskPoly A := by
  have hn : 1 ≤ M.factorization p := (hp.dvd_iff_one_le_factorization (NeZero.ne M)).mp hpM
  refine (hdvd (p ^ M.factorization p) dvd_rfl (Nat.ordProj_dvd M p)).resolve_right fun hB ↦ ?_
  have h1 := hB (M.factorization p) (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
  rw [Nat.div_self (pow_pos hp.pos _)] at h1
  rcases h1 with ⟨Q, hQ⟩; have hev := congrArg (eval 1) hQ
  rw [eval_one_setMaskPoly, eval_mul, cyclotomic_one] at hev; norm_num at hev
  exact h.nonempty_right.ne_empty hev

/-- For any cyclic tiling $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ ($M \ne 0$) and prime $p \mid M$,
if $\pi : \mathbb{Z}/M\mathbb{Z} \to \mathbb{Z}/(M/p)\mathbb{Z}$ is injective on $B$ and
$\Pi_p(t + A) \oplus \pi(B) = \mathbb{Z}/(M/p)\mathbb{Z}$ for every $t \in \mathbb{Z}/M\mathbb{Z}$,
then necessarily $\Phi_{p^{v_p(M)}}(X) \mid A(X)$. -/
theorem IsTiling.cyclotomic_pow_factorization_dvd_of_forall_slabProj_vadd_isTiling {M : ℕ}
    [NeZero M] {A B : Finset (ZMod M)} (h : IsTiling A B) {p : ℕ} (hp : p.Prime) (hpM : p ∣ M)
    (hinj : Set.InjOn (ZMod.castHom (Nat.div_dvd_of_dvd hpM) (ZMod (M / p))) B)
    (htil : ∀ t : ZMod M,
      IsTiling (slabProj p (t +ᵥ A))
        (B.image (ZMod.castHom (Nat.div_dvd_of_dvd hpM) (ZMod (M / p))))) :
    Polynomial.cyclotomic (p ^ M.factorization p) ℤ ∣ setMaskPoly A := by
  classical
  have : NeZero (M / p) := neZero_div_of_dvd hp hpM
  have hn : 1 ≤ M.factorization p := (hp.dvd_iff_one_le_factorization (NeZero.ne M)).mp hpM
  set m := M.factorization p - 1
  have hm_succ : m + 1 = M.factorization p := Nat.sub_add_cancel hn
  have hpm_pos : 0 < p ^ m := pow_pos hp.pos m
  have hpn_pos : 0 < p ^ M.factorization p := pow_pos hp.pos _
  have : NeZero (p ^ M.factorization p) := ⟨hpn_pos.ne'⟩
  have hpm_lt_pn : p ^ m < p ^ M.factorization p := Nat.pow_lt_pow_right hp.one_lt (by lia)
  have hcard_res : ∀ t : ZMod M, p * (slabRestrict p (t +ᵥ A)).card = A.card := fun t ↦ by
    have hmul : (slabRestrict p (t +ᵥ A)).card * B.card = M / p := by
      rw [← card_slabProj hp hpM (t +ᵥ A), ← Finset.card_image_of_injOn hinj]
      exact (htil t).card_mul_card
    exact Nat.eq_of_mul_eq_mul_right h.nonempty_right.card_pos <| by
      rw [mul_assoc, hmul, Nat.mul_div_cancel' hpM, h.card_mul_card]
  let S : ℕ → Finset (ZMod M) := fun k ↦
    A.filter fun a ↦ (arrayCoordMod M p a - (k : ZMod (p ^ M.factorization p))).val < p ^ m
  have hS_card : ∀ k : ℕ, p * (S k).card = A.card := fun k ↦ by
    let t : ZMod M := -((k : ZMod M) * (primeCofactor M p : ZMod M))
    rw [← hcard_res t]; congr 1
    refine Finset.card_bij (fun a _ ↦ a + t) (fun a ha ↦ mem_slabRestrict_iff.mpr ⟨by
      simpa [vadd_eq_add, add_comm] using Finset.vadd_mem_vadd_finset (a := t)
        (Finset.mem_filter.mp ha).1, by
      rw [arrayCoord_def, map_add, map_neg, ← sub_eq_add_neg,
        arrayCoordMod_natCast_mul_primeCofactor_self]
      exact (Finset.mem_filter.mp ha).2⟩) (fun _ _ _ _ heq ↦ add_right_cancel heq) fun b hb ↦ ?_
    rcases mem_slabRestrict_iff.mp hb with ⟨hbv, hb_lt⟩
    rcases Finset.mem_vadd_finset.mp hbv with ⟨a, haA, rfl⟩
    refine ⟨a, Finset.mem_filter.mpr ⟨haA, ?_⟩, by rw [vadd_eq_add, add_comm]⟩
    rwa [vadd_eq_add, add_comm, arrayCoord_def, map_add, map_neg, ← sub_eq_add_neg,
      arrayCoordMod_natCast_mul_primeCofactor_self] at hb_lt
  let f : ZMod (p ^ M.factorization p) → ℕ :=
    fun u ↦ (A.filter fun a ↦ arrayCoordMod M p a = u).card
  have hf_shift : ∀ u : ZMod (p ^ M.factorization p),
      f u = f (u + (p ^ m : ZMod (p ^ M.factorization p))) := fun u ↦ by
    let k := u.val
    have hS_eq : (S k).card = (S (k + 1)).card :=
      Nat.eq_of_mul_eq_mul_left hp.pos ((hS_card k).trans (hS_card (k + 1)).symm)
    have hsdiff : (S k \ S (k + 1)).card = (S (k + 1) \ S k).card := by
      have h1 := Finset.card_sdiff_add_card_inter (S k) (S (k + 1))
      have h2 := Finset.card_sdiff_add_card_inter (S (k + 1)) (S k)
      rw [Finset.inter_comm, ← hS_eq] at h2; lia
    have hval_sub1 : ∀ {v : ZMod (p ^ M.factorization p)},
        1 ≤ v.val → (v - 1).val = v.val - 1 := fun {v} hv1 ↦ by
      conv_lhs => rw [← ZMod.natCast_zmod_val v]
      rw [← Nat.cast_one, ← Nat.cast_sub hv1,
        ZMod.val_natCast_of_lt (by have := v.val_lt; lia)]
    have hsub0 : ∀ v : ZMod (p ^ M.factorization p),
        (v.val < p ^ m ∧ ¬ (v - 1).val < p ^ m) ↔ v = 0 := fun v ↦ by
      refine ⟨fun ⟨hv, hvn⟩ ↦ ?_, fun h0 ↦ ?_⟩
      · by_contra hv0
        have hv1 : 1 ≤ v.val :=
          Nat.pos_of_ne_zero fun e ↦ hv0 (ZMod.val_injective _ (by simpa using e))
        rw [hval_sub1 hv1] at hvn; lia
      · subst h0; simp only [ZMod.val_zero, hpm_pos, zero_sub, true_and, not_lt]
        have hm1 : (-1 : ZMod (p ^ M.factorization p)).val = p ^ M.factorization p - 1 := by
          rw [show (-1 : ZMod (p ^ M.factorization p)) =
            ((p ^ M.factorization p - 1 : ℕ) : ZMod (p ^ M.factorization p)) by
              rw [neg_eq_iff_add_eq_zero, ← Nat.cast_one, ← Nat.cast_add,
                Nat.add_sub_cancel' hpn_pos, ZMod.natCast_self],
            ZMod.val_natCast_of_lt (by lia)]
        rw [hm1]; exact Nat.le_sub_one_of_lt hpm_lt_pn
    have hsubm : ∀ v : ZMod (p ^ M.factorization p),
        (¬ v.val < p ^ m ∧ (v - 1).val < p ^ m) ↔ v = (p ^ m : ZMod (p ^ M.factorization p)) :=
      fun v ↦ ⟨fun ⟨hvn, hv1⟩ ↦ by
        rw [hval_sub1 (hpm_pos.trans_le (not_lt.mp hvn))] at hv1
        rw [← ZMod.natCast_zmod_val v, show v.val = p ^ m by lia, Nat.cast_pow], fun hm ↦ by
        subst hm
        have h1 : ((p ^ m : ZMod (p ^ M.factorization p))).val = p ^ m := by
          rw [← Nat.cast_pow, ZMod.val_natCast_of_lt hpm_lt_pn]
        have h2 : (((p ^ m : ZMod (p ^ M.factorization p)) - 1)).val = p ^ m - 1 := by
          rw [← Nat.cast_pow, ← Nat.cast_one, ← Nat.cast_sub hpm_pos,
            ZMod.val_natCast_of_lt (by lia)]
        rw [h1, h2]; exact ⟨not_lt.mpr le_rfl, by lia⟩⟩
    have hL : S k \ S (k + 1) = A.filter fun a ↦ arrayCoordMod M p a = u := by
      ext a; simp only [Finset.mem_sdiff, S, k, Finset.mem_filter, Nat.cast_add, Nat.cast_one,
        ZMod.natCast_zmod_val u]
      rw [show arrayCoordMod M p a - (u + 1) = (arrayCoordMod M p a - u) - 1 by ring]
      refine ⟨fun ⟨⟨ha, h1⟩, h2⟩ ↦ ⟨ha, sub_eq_zero.mp ((hsub0 _).mp ⟨h1, fun h ↦ h2 ⟨ha, h⟩⟩)⟩,
        fun ⟨ha, he⟩ ↦ ?_⟩
      have h12 := (hsub0 (arrayCoordMod M p a - u)).mpr (sub_eq_zero.mpr he)
      exact ⟨⟨ha, h12.1⟩, fun hc ↦ h12.2 hc.2⟩
    have hR : S (k + 1) \ S k =
        A.filter fun a ↦ arrayCoordMod M p a = u + (p ^ m : ZMod (p ^ M.factorization p)) := by
      ext a; simp only [Finset.mem_sdiff, S, k, Finset.mem_filter, Nat.cast_add, Nat.cast_one,
        ZMod.natCast_zmod_val u]
      rw [show arrayCoordMod M p a - (u + 1) = (arrayCoordMod M p a - u) - 1 by ring]
      refine ⟨fun ⟨⟨ha, h1⟩, h2⟩ ↦ ⟨ha, eq_add_of_sub_eq' ((hsubm _).mp ⟨fun h ↦ h2 ⟨ha, h⟩, h1⟩)⟩,
        fun ⟨ha, he⟩ ↦ ?_⟩
      have h12 := (hsubm (arrayCoordMod M p a - u)).mpr (sub_eq_iff_eq_add'.mpr he)
      exact ⟨⟨ha, h12.2⟩, fun hc ↦ h12.1 hc.2⟩
    rwa [hL, hR] at hsdiff
  have hf_k : ∀ u (k : ℕ), f (u + (k : ZMod (p ^ M.factorization p)) * p ^ m) = f u :=
    fun u k ↦ by induction k with
      | zero => simp
      | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, ← hf_shift, ih]
  rw [cyclotomic_prime_pow_dvd_setMaskPoly_iff hp hn (Nat.ordProj_dvd M p) A]
  intro x
  have hm_le : m ≤ M.factorization p := Nat.sub_le _ 1
  have hpart : A ∩ plane p m x = (Finset.range p).biUnion fun k ↦
      A.filter fun a ↦ arrayCoordMod M p a =
        arrayCoordMod M p x + (k : ZMod (p ^ M.factorization p)) * p ^ m := by
    ext a
    simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
      mem_plane_iff_arrayCoord_modEq hp hm_le]
    refine ⟨fun ⟨haA, hmod⟩ ↦ ?_, fun ⟨k, _, haA, heq⟩ ↦ ⟨haA, ?_⟩⟩
    · have hsub_mod : arrayCoord (a - x) p ≡ 0 [MOD p ^ m] :=
        Nat.ModEq.add_right_cancel' (arrayCoord x p) <| by
          simpa only [zero_add] using
            ((arrayCoord_sub_mod a x p).of_dvd (pow_dvd_pow p hm_le)).trans hmod
      let k := arrayCoord (a - x) p / p ^ m
      have hk_lt : k < p := Nat.div_lt_of_lt_mul (by
        rw [mul_comm, ← pow_succ', hm_succ]; exact arrayCoord_lt _ p)
      refine ⟨k, hk_lt, haA, ?_⟩
      rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hsub_mod),
        natCast_arrayCoord, ← map_add, add_sub_cancel]
    · have hmod : arrayCoord a p ≡ arrayCoord x p + k * p ^ m [MOD p ^ M.factorization p] := by
        rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
          natCast_arrayCoord, natCast_arrayCoord, heq]
      exact (hmod.of_dvd (pow_dvd_pow p hm_le)).trans (by
        rw [Nat.ModEq, Nat.add_mul_mod_self_right])
  have hdisj : Set.PairwiseDisjoint (Finset.range p : Set ℕ) fun k ↦
      A.filter fun a ↦ arrayCoordMod M p a =
        arrayCoordMod M p x + (k : ZMod (p ^ M.factorization p)) * p ^ m := by
    intro k₁ hk₁ k₂ hk₂ hne; rw [Function.onFun, Finset.disjoint_left]
    intro a ha₁ ha₂
    have heq := add_left_cancel
      ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)
    rw [← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul] at heq
    have hk_lt : ∀ {j : ℕ}, j ∈ Finset.range p → j * p ^ m < p ^ M.factorization p := fun hj ↦
      (Nat.mul_lt_mul_right hpm_pos).mpr (Finset.mem_range.mp hj) |>.trans_eq
        (by rw [← pow_succ', hm_succ])
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hk_lt hk₁), ZMod.val_natCast_of_lt (hk_lt hk₂)] at hval
    exact hne (Nat.eq_of_mul_eq_mul_right hpm_pos hval)
  have hplane_eq : A ∩ plane p (M.factorization p) x =
      A.filter fun a ↦ arrayCoordMod M p a = arrayCoordMod M p x := by
    ext a
    simp only [Finset.mem_inter, Finset.mem_filter, mem_plane_iff_arrayCoord_modEq hp le_rfl,
      Nat.ModEq, Nat.mod_eq_of_lt (arrayCoord_lt a p), Nat.mod_eq_of_lt (arrayCoord_lt x p),
      arrayCoord_eq_iff_arrayCoordMod_eq]
  change p * (A ∩ plane p (M.factorization p) x).card = (A ∩ plane p m x).card
  rw [hpart, Finset.card_biUnion hdisj, hplane_eq]
  change p * f (arrayCoordMod M p x) =
    ∑ k ∈ Finset.range p, f (arrayCoordMod M p x + (k : ZMod (p ^ M.factorization p)) * p ^ m)
  rw [Finset.sum_congr rfl fun k _ ↦ hf_k (arrayCoordMod M p x) k,
    Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- **Subtile Equivalence (Converse Direction)**: let $A \oplus B = \mathbb{Z}/M\mathbb{Z}$
($M \ne 0$) and let $p \mid M$ be prime. If
$\pi : \mathbb{Z}/M\mathbb{Z} \to \mathbb{Z}/(M/p)\mathbb{Z}$ is injective on $B$ and
$\Pi_p(t + A) \oplus \pi(B) = \mathbb{Z}/(M/p)\mathbb{Z}$ for every $t \in \mathbb{Z}/M\mathbb{Z}$,
then for every $d$ with $p^{v_p(M)} \mid d \mid M$, either $\Phi_d(X) \mid A(X)$ or
$\Phi_{d / p^\alpha}(X) \mid B(X)$ for all $1 \le \alpha \le v_p(M)$. -/
theorem IsTiling.forall_cyclotomic_dvd_of_forall_slabProj_vadd_isTiling {M : ℕ} [NeZero M]
    {A B : Finset (ZMod M)} (h : IsTiling A B) {p : ℕ} (hp : p.Prime) (hpM : p ∣ M)
    (hinj : Set.InjOn (ZMod.castHom (Nat.div_dvd_of_dvd hpM) (ZMod (M / p))) B)
    (htil : ∀ t : ZMod M,
      IsTiling (slabProj p (t +ᵥ A))
        (B.image (ZMod.castHom (Nat.div_dvd_of_dvd hpM) (ZMod (M / p))))) :
    ∀ d, p ^ M.factorization p ∣ d → d ∣ M →
      Polynomial.cyclotomic d ℤ ∣ setMaskPoly A ∨
        ∀ α ∈ Finset.Icc 1 (M.factorization p),
          Polynomial.cyclotomic (d / p ^ α) ℤ ∣ setMaskPoly B := by
  have hNM : M / p ∣ M := Nat.div_dvd_of_dvd hpM
  have : NeZero (M / p) := neZero_div_of_dvd hp hpM
  have hpn := h.cyclotomic_pow_factorization_dvd_of_forall_slabProj_vadd_isTiling hp hpM hinj htil
  intro d hpnd hdM
  let r := d / p ^ M.factorization p
  have hd_eq : p ^ M.factorization p * r = d := Nat.mul_div_cancel' hpnd
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdM (NeZero.pos M)
  have hr_pos : 1 ≤ r := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hpnd) hd_pos
  have hr_dvd : r ∣ M / p ^ M.factorization p := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) <|
    by rwa [hd_eq, Nat.mul_div_cancel' (Nat.ordProj_dvd M p)]
  rcases eq_or_lt_of_le hr_pos with hr1 | hr_gt1
  · left; rwa [← hd_eq, ← hr1, mul_one]
  · by_cases hB_all : ∀ α ∈ Finset.Icc 1 (M.factorization p),
        Polynomial.cyclotomic (d / p ^ α) ℤ ∣ setMaskPoly B
    · exact Or.inr hB_all
    · left; push Not at hB_all; rcases hB_all with ⟨α, hα, hnotB⟩
      rcases Finset.mem_Icc.mp hα with ⟨hα1, hαn⟩
      let β := M.factorization p - α
      have hβ_lt : β < M.factorization p := by lia
      have hs_eq : d / p ^ α = p ^ β * r := by
        rw [← hd_eq, show p ^ M.factorization p = p ^ α * p ^ β by
          rw [← pow_add, Nat.add_sub_cancel' hαn], mul_assoc,
          Nat.mul_div_cancel_left _ (pow_pos hp.pos α)]
      have hs_dvd : p ^ β * r ∣ M / p := by
        rw [div_prime_eq_pow_sub_one_mul_primeCofactor hp hpM, primeCofactor_def]
        exact mul_dvd_mul (pow_dvd_pow p (by lia)) hr_dvd
      have hs_ne1 : p ^ β * r ≠ 1 := by
        have hle : r ≤ p ^ β * r := Nat.le_mul_of_pos_left r (pow_pos hp.pos β); lia
      rw [hs_eq] at hnotB
      have hnotB' : ¬ Polynomial.cyclotomic (p ^ β * r) ℤ ∣
          setMaskPoly (B.image (ZMod.castHom hNM (ZMod (M / p)))) := by
        rwa [cyclotomic_dvd_setMaskPoly_image_iff hNM hs_dvd hinj]
      rw [← hd_eq]
      exact cyclotomic_mul_pow_factorization_dvd_of_forall_slabProj hp hpM hr_dvd hr_pos hβ_lt
        fun t ↦ ((htil t).cyclotomic_dvd_or hs_dvd hs_ne1).resolve_right hnotB'

/-- **Subtile Equivalence (`iff` form)**: under $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ ($M \ne 0$)
and $p \mid M$ prime, the all-translates subtile property
`Set.InjOn π B ∧ ∀ t, IsTiling (slabProj p (t +ᵥ A)) (B.image π)` holds if and only if every
$d$ with $p^{v_p(M)} \mid d \mid M$ satisfies $\Phi_d(X) \mid A(X)$ or
$\Phi_{d / p^\alpha}(X) \mid B(X)$ for all $1 \le \alpha \le v_p(M)$. -/
theorem IsTiling.forall_slabProj_vadd_isTiling_iff {M : ℕ} [NeZero M] {A B : Finset (ZMod M)}
    (h : IsTiling A B) {p : ℕ} (hp : p.Prime) (hpM : p ∣ M) :
    (Set.InjOn (ZMod.castHom (Nat.div_dvd_of_dvd hpM) (ZMod (M / p))) B ∧
      ∀ t : ZMod M,
        IsTiling (slabProj p (t +ᵥ A))
          (B.image (ZMod.castHom (Nat.div_dvd_of_dvd hpM) (ZMod (M / p))))) ↔
    (∀ d, p ^ M.factorization p ∣ d → d ∣ M →
      Polynomial.cyclotomic d ℤ ∣ setMaskPoly A ∨
        ∀ α ∈ Finset.Icc 1 (M.factorization p),
          Polynomial.cyclotomic (d / p ^ α) ℤ ∣ setMaskPoly B) :=
  ⟨fun ⟨hinj, htil⟩ ↦ h.forall_cyclotomic_dvd_of_forall_slabProj_vadd_isTiling hp hpM hinj htil,
    fun hdvd ↦ h.slabProj_vadd_isTiling_of_forall_cyclotomic_dvd hp hpM
      (h.cyclotomic_pow_factorization_dvd_of_forall_cyclotomic_dvd hp hpM hdvd) hdvd⟩

end SubtileEquivalence

section SlabReduction

/-- **Slab Reduction for `(T2)`**: if $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ ($M \ne 0$),
$p \mid M$ is prime, $\Phi_{p^{v_p(M)}}(X) \mid A(X)$, the subtile divisibility dichotomy holds for
all $p^{v_p(M)} \mid d \mid M$, and $\gcd(|A| / p, |B|)$ has at most two distinct prime factors,
then both $A$ and $B$ satisfy condition `(T2)`. -/
theorem IsTiling.satisfiesT2_of_slab_reduction_of_card_primeFactors_gcd_le_two {M : ℕ} [NeZero M]
    {A B : Finset (ZMod M)} (h : IsTiling A B) {p : ℕ} (hp : p.Prime) (hpM : p ∣ M)
    (hpn : Polynomial.cyclotomic (p ^ M.factorization p) ℤ ∣ setMaskPoly A)
    (hdvd : ∀ d, p ^ M.factorization p ∣ d → d ∣ M →
      Polynomial.cyclotomic d ℤ ∣ setMaskPoly A ∨
        ∀ α ∈ Finset.Icc 1 (M.factorization p),
          Polynomial.cyclotomic (d / p ^ α) ℤ ∣ setMaskPoly B)
    (hgcd : (Nat.gcd (A.card / p) B.card).primeFactors.card ≤ 2) :
    SatisfiesT2 A ∧ SatisfiesT2 B := by
  have hNM : M / p ∣ M := Nat.div_dvd_of_dvd hpM
  have : NeZero (M / p) := neZero_div_of_dvd hp hpM
  have hn : 1 ≤ M.factorization p := (hp.dvd_iff_one_le_factorization (NeZero.ne M)).mp hpM
  let π := ZMod.castHom hNM (ZMod (M / p))
  let B' := B.image π
  obtain ⟨hinj, htil⟩ := h.slabProj_vadd_isTiling_of_forall_cyclotomic_dvd hp hpM hpn hdvd
  have hT2_proj : ∀ t : ZMod M, SatisfiesT2 (slabProj p (t +ᵥ A)) ∧ SatisfiesT2 B' := fun t ↦ by
    have hpn_t := (cyclotomic_dvd_setMaskPoly_vadd_iff_of_one_le t A (Nat.ordProj_dvd M p)
      (Nat.one_le_pow _ _ hp.pos)).mpr hpn
    have hcard_proj : (slabProj p (t +ᵥ A)).card = A.card / p := by
      rw [(card_slabProj_of_cyclotomic_dvd hp hpM hpn_t).2, Finset.card_vadd_finset]
    exact (htil t).satisfiesT2_of_card_primeFactors_gcd_le_two
      (by rwa [hcard_proj, Finset.card_image_of_injOn hinj])
  have hpn_memA : p ^ M.factorization p ∈ primePowCyclotomicDivisors A :=
    mem_primePowCyclotomicDivisors_iff.mpr
      ⟨Nat.ordProj_dvd M p, hp.isPrimePow.pow (by lia), hpn⟩
  have hT2_B : SatisfiesT2 B := by
    rw [satisfiesT2_iff]; intro S hS hcop hne
    have hs_div : ∀ s ∈ S, s ∣ M / p := fun s hs ↦ by
      rcases mem_primePowCyclotomicDivisors_iff.mp (hS hs) with ⟨hsM, hsP, _⟩
      exact isPrimePow_dvd_div_prime_of_ne hp hpM hsM hsP fun heq ↦
        Finset.disjoint_left.mp h.disjoint_primePowCyclotomicDivisors hpn_memA (heq ▸ hS hs)
    have hS' : S ⊆ primePowCyclotomicDivisors B' := fun s hs ↦ by
      rcases mem_primePowCyclotomicDivisors_iff.mp (hS hs) with ⟨_, hsP, hcyc⟩
      exact mem_primePowCyclotomicDivisors_iff.mpr ⟨hs_div s hs, hsP,
        (cyclotomic_dvd_setMaskPoly_image_iff hNM (hs_div s hs) hinj).mpr hcyc⟩
    exact (cyclotomic_dvd_setMaskPoly_image_iff hNM
      (prod_dvd_of_pairwise_coprime hcop hs_div) hinj).mp
      (satisfiesT2_iff.mp (hT2_proj 0).2 S hS' hcop hne)
  have hmem_proj : ∀ {s : ℕ}, s ∈ primePowCyclotomicDivisors A → s ≠ p ^ M.factorization p →
      s ∣ M / p ∧ ∀ t : ZMod M, s ∈ primePowCyclotomicDivisors (slabProj p (t +ᵥ A)) := by
    intro s hsA hne
    rcases mem_primePowCyclotomicDivisors_iff.mp hsA with ⟨hsM, hsP, hs_cyc⟩
    have hs_div := isPrimePow_dvd_div_prime_of_ne hp hpM hsM hsP hne
    refine ⟨hs_div, fun t ↦ mem_primePowCyclotomicDivisors_iff.mpr ⟨hs_div, hsP, ?_⟩⟩
    obtain ⟨q, α, hq, hα, rfl⟩ := (isPrimePow_nat_iff s).mp hsP
    by_cases hqp : q = p
    · subst hqp
      have hlt : α < M.factorization q := lt_of_le_of_ne
        ((hq.pow_dvd_iff_le_factorization (NeZero.ne M)).mp hsM) fun heq ↦ hne (heq ▸ rfl)
      simpa using cyclotomic_dvd_setMaskPoly_slabProj_of_cyclotomic_dvd hq hpM (one_dvd _)
        le_rfl hlt (by simpa using hpn) (by simpa using hs_cyc) t
    · have hs_cof : q ^ α ∣ M / p ^ M.factorization p :=
        isPrimePow_dvd_primeCofactor_of_coprime hsM (((Nat.coprime_primes hq hp).mpr hqp).pow _ _)
      have hpn_s_dvd : p ^ M.factorization p * q ^ α ∣ M := by
        conv_rhs => rw [← pow_factorization_mul_primeCofactor M p, primeCofactor_def]
        exact mul_dvd_mul_left _ hs_cof
      have hpn_s_cyc := (hdvd _ (dvd_mul_right _ _) hpn_s_dvd).resolve_right fun hB_all ↦ by
        have hB_s := hB_all (M.factorization p) (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
        rw [Nat.mul_div_cancel_left _ (pow_pos hp.pos _)] at hB_s
        exact Finset.disjoint_left.mp h.disjoint_primePowCyclotomicDivisors hsA
          (mem_primePowCyclotomicDivisors_iff.mpr ⟨hsM, hsP, hB_s⟩)
      simpa using cyclotomic_dvd_setMaskPoly_slabProj_of_cyclotomic_dvd hp hpM hs_cof
        hsP.one_lt.le (Nat.pos_of_ne_zero (by lia)) hpn_s_cyc (by simpa using hs_cyc) t
  have hT2_A : SatisfiesT2 A := by
    rw [satisfiesT2_iff]; intro S hS hcop hne
    by_cases hp_mem : p ^ M.factorization p ∈ S
    · let S' := S.erase (p ^ M.factorization p)
      by_cases hS'_ne : S'.Nonempty
      · let r := ∏ s ∈ S', s
        have hprod_eq := Finset.mul_prod_erase S (fun s ↦ s) hp_mem
        have hr_pos : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun s hs ↦
          (mem_primePowCyclotomicDivisors_iff.mp (hS (Finset.mem_of_mem_erase hs))).2.1.ne_zero)
        have hr_cof : r ∣ M / p ^ M.factorization p :=
          prod_dvd_of_pairwise_coprime (hcop.mono (Finset.erase_subset _ _)) fun s hs ↦
            isPrimePow_dvd_primeCofactor_of_coprime
              (mem_primePowCyclotomicDivisors_iff.mp (hS (Finset.mem_of_mem_erase hs))).1
              (hcop (Finset.mem_of_mem_erase hs) hp_mem (Finset.mem_erase.mp hs).1)
        have hproj_r : ∀ t : ZMod M,
            Polynomial.cyclotomic (p ^ 0 * r) ℤ ∣ setMaskPoly (slabProj p (t +ᵥ A)) := fun t ↦ by
          rw [pow_zero, one_mul]
          exact satisfiesT2_iff.mp (hT2_proj t).1 S' (fun s hs ↦
            (hmem_proj (hS (Finset.mem_of_mem_erase hs)) (Finset.mem_erase.mp hs).1).2 t)
            (hcop.mono (Finset.erase_subset _ _)) hS'_ne
        rw [← hprod_eq]
        exact cyclotomic_mul_pow_factorization_dvd_of_forall_slabProj hp hpM hr_cof hr_pos hn
          hproj_r
      · rw [Finset.not_nonempty_iff_eq_empty] at hS'_ne
        have hprod_eq : ∏ s ∈ S, s = p ^ M.factorization p := by
          dsimp only [S'] at hS'_ne
          rw [← Finset.mul_prod_erase S (fun s ↦ s) hp_mem, hS'_ne, Finset.prod_empty, mul_one]
        rwa [hprod_eq]
    · have hprod_div : (∏ s ∈ S, s) ∣ M / p := prod_dvd_of_pairwise_coprime hcop fun s hs ↦
        (hmem_proj (hS hs) fun heq ↦ hp_mem (heq ▸ hs)).1
      have hprod_pos : 1 ≤ ∏ s ∈ S, s := Nat.one_le_iff_ne_zero.mpr
        (Finset.prod_ne_zero_iff.mpr fun s hs ↦
          (mem_primePowCyclotomicDivisors_iff.mp (hS hs)).2.1.ne_zero)
      refine cyclotomic_dvd_setMaskPoly_of_forall_slabProj hp hpM hprod_div hprod_pos A fun k _ ↦ ?_
      exact satisfiesT2_iff.mp (hT2_proj _).1 S
        (fun s hs ↦ (hmem_proj (hS hs) fun heq ↦ hp_mem (heq ▸ hs)).2 _) hcop hne
  exact ⟨hT2_A, hT2_B⟩

/-- **Three-Prime Slab Reduction Specialization**: if $M \ne 0$ has at most three distinct prime
factors, $A \oplus B = \mathbb{Z}/M\mathbb{Z}$, $p \mid M$ is prime,
$\Phi_{p^{v_p(M)}}(X) \mid A(X)$, the subtile divisibility dichotomy holds, and $p^2 \nmid |A|$
(so $p \parallel |A|$), then both $A$ and $B$ satisfy condition `(T2)`. -/
theorem IsTiling.satisfiesT2_of_slab_reduction_of_not_sq_dvd_card {M : ℕ} [NeZero M]
    (hM : M.primeFactors.card ≤ 3) {A B : Finset (ZMod M)} (h : IsTiling A B) {p : ℕ}
    (hp : p.Prime) (hpM : p ∣ M)
    (hpn : Polynomial.cyclotomic (p ^ M.factorization p) ℤ ∣ setMaskPoly A)
    (hdvd : ∀ d, p ^ M.factorization p ∣ d → d ∣ M →
      Polynomial.cyclotomic d ℤ ∣ setMaskPoly A ∨
        ∀ α ∈ Finset.Icc 1 (M.factorization p),
          Polynomial.cyclotomic (d / p ^ α) ℤ ∣ setMaskPoly B)
    (hp2 : ¬ p ^ 2 ∣ A.card) : SatisfiesT2 A ∧ SatisfiesT2 B := by
  have hpA : p ∣ A.card := (card_slabProj_of_cyclotomic_dvd hp hpM hpn).1
  have hnp_div : ¬ p ∣ A.card / p := fun hd ↦ hp2 <| by
    rw [sq, ← Nat.mul_div_cancel' hpA]; exact Nat.mul_dvd_mul_left p hd
  have hsub : (Nat.gcd (A.card / p) B.card).primeFactors ⊆ M.primeFactors.erase p := fun q hq ↦
    Finset.mem_erase.mpr ⟨fun hqp ↦ hnp_div
      ((Nat.dvd_of_mem_primeFactors (hqp ▸ hq)).trans (Nat.gcd_dvd_left _ _)),
      Nat.primeFactors_mono ((Nat.gcd_dvd_right _ _).trans ⟨A.card, by
        rw [mul_comm, h.card_mul_card]⟩) (NeZero.ne M) hq⟩
  have hgcd : (Nat.gcd (A.card / p) B.card).primeFactors.card ≤ 2 := by
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Nat.mem_primeFactors.mpr ⟨hp, hpM, NeZero.ne M⟩)] at hle; lia
  exact h.satisfiesT2_of_slab_reduction_of_card_primeFactors_gcd_le_two hp hpM hpn hdvd hgcd

/-- If $A \subseteq \mathbb{Z}/M\mathbb{Z}$ ($M \ne 0$) is $M$-fibered in a prime $p \mid M$,
then $\Phi_d(X) \mid A(X)$ in $\mathbb{Z}[X]$ for every divisor $d$ satisfying
$p^{v_p(M)} \mid d \mid M$. -/
theorem IsTopFibered.cyclotomic_dvd_setMaskPoly {M : ℕ} [NeZero M] {p : ℕ} (hp : p.Prime)
    (hpM : p ∣ M) {A : Finset (ZMod M)} (hA : IsTopFibered p A) {d : ℕ}
    (hpnd : p ^ M.factorization p ∣ d) (hdM : d ∣ M) :
    Polynomial.cyclotomic d ℤ ∣ setMaskPoly A := by
  have : NeZero (M / p) := neZero_div_of_dvd hp hpM
  have hn : 1 ≤ M.factorization p := (hp.dvd_iff_one_le_factorization (NeZero.ne M)).mp hpM
  have hgrid_vadd : ∀ y : ZMod M, (((M / p : ℕ) : ZMod M) * y) +ᵥ A = A := fun y ↦ by
    ext x; simp only [Finset.mem_vadd_finset, vadd_eq_add]
    refine ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ isTopFibered_iff.mp hA a ha (mem_grid_iff.mpr ⟨y, by ring⟩),
      fun hx ↦ ⟨x - ((M / p : ℕ) : ZMod M) * y,
        isTopFibered_iff.mp hA x hx (mem_grid_iff.mpr ⟨-y, by ring⟩), by ring⟩⟩
  have hcong : (X ^ M - 1 : Polynomial ℤ) ∣
      (∑ k ∈ Finset.range p, (Polynomial.X : Polynomial ℤ) ^ (k * (M / p))) *
          setMaskPoly (slabRestrict p A) - setMaskPoly A := by
    rw [setMaskPoly_eq_sum_slabSlice hp A, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k hk ↦ ?_
    rw [slabSlice_eq_vadd_slabRestrict hp hpM (Finset.mem_range.mp hk) A]
    have hneg : -((k * (M / p) : ℕ) : ZMod M) = ((M / p : ℕ) : ZMod M) * (-(k : ZMod M)) := by
      push_cast; ring
    rw [hneg, hgrid_vadd]
    have hk_lt : k * (M / p) < M :=
      (Nat.mul_lt_mul_right (NeZero.pos (M / p))).mpr (Finset.mem_range.mp hk) |>.trans_eq
        (Nat.mul_div_cancel' hpM)
    have h1 := X_pow_sub_one_dvd_X_pow_mul_setMaskPoly_sub_vadd ((k * (M / p) : ℕ) : ZMod M)
      (slabRestrict p A)
    rwa [ZMod.val_natCast_of_lt hk_lt] at h1
  have hcyc_XM : Polynomial.cyclotomic d ℤ ∣ (X ^ M - 1 : Polynomial ℤ) := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one (NeZero.pos M) ℤ]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨hdM, NeZero.ne M⟩)
  have hcyc_sum : Polynomial.cyclotomic d ℤ ∣
      ∑ k ∈ Finset.range p, (Polynomial.X : Polynomial ℤ) ^ (k * (M / p)) := by
    have hMp_eq : M / p = primeCofactor M p * p ^ (M.factorization p - 1) := by
      rw [div_prime_eq_pow_sub_one_mul_primeCofactor hp hpM, mul_comm]
    simp_rw [hMp_eq]
    rw [cyclotomic_dvd_sum_X_pow_mul_iff hp hn (primeCofactor_pos M p)
      (coprime_primeCofactor_prime hp) (Nat.pos_of_dvd_of_pos hdM (NeZero.pos M))]
    refine ⟨d / p ^ M.factorization p, ?_, (Nat.div_mul_cancel hpnd).symm⟩
    exact Nat.dvd_of_mul_dvd_mul_right (pow_pos hp.pos _) <| by
      rwa [Nat.div_mul_cancel hpnd, primeCofactor_mul_pow_factorization]
  simpa using dvd_sub (dvd_mul_of_dvd_left hcyc_sum (setMaskPoly (slabRestrict p A)))
    (hcyc_XM.trans hcong)

/-- **Top-Fibered Slab Reduction**: if $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ ($M \ne 0$) where
$A$ is $M$-fibered in a prime $p \mid M$ and $\gcd(|A| / p, |B|)$ has at most two distinct prime
factors, then both $A$ and $B$ satisfy condition `(T2)`. -/
theorem IsTiling.satisfiesT2_of_isTopFibered_of_card_primeFactors_gcd_div_le_two {M : ℕ} [NeZero M]
    {A B : Finset (ZMod M)} (h : IsTiling A B) {p : ℕ} (hp : p.Prime) (hpM : p ∣ M)
    (hA : IsTopFibered p A) (hgcd : (Nat.gcd (A.card / p) B.card).primeFactors.card ≤ 2) :
    SatisfiesT2 A ∧ SatisfiesT2 B :=
  h.satisfiesT2_of_slab_reduction_of_card_primeFactors_gcd_le_two hp hpM
    (hA.cyclotomic_dvd_setMaskPoly hp hpM dvd_rfl (Nat.ordProj_dvd M p))
    (fun _ hpnd hdM ↦ Or.inl (hA.cyclotomic_dvd_setMaskPoly hp hpM hpnd hdM)) hgcd

/-- Symmetric right-hand form of top-fibered slab reduction. -/
theorem IsTiling.satisfiesT2_of_isTopFibered_right_of_card_primeFactors_gcd_div_le_two {M : ℕ}
    [NeZero M] {A B : Finset (ZMod M)} (h : IsTiling A B) {p : ℕ} (hp : p.Prime) (hpM : p ∣ M)
    (hB : IsTopFibered p B) (hgcd : (Nat.gcd A.card (B.card / p)).primeFactors.card ≤ 2) :
    SatisfiesT2 A ∧ SatisfiesT2 B :=
  (h.symm.satisfiesT2_of_isTopFibered_of_card_primeFactors_gcd_div_le_two hp hpM hB
    (by rwa [Nat.gcd_comm])).symm

/-- **Three-Prime Top-Fibered Specialization**: if $M \ne 0$ has at most three distinct prime
factors, $A \oplus B = \mathbb{Z}/M\mathbb{Z}$, $A$ is $M$-fibered in a prime $p \mid M$, and
$p^2 \nmid |A|$ (so $p \parallel |A|$), then both $A$ and $B$ satisfy condition `(T2)`. -/
theorem IsTiling.satisfiesT2_of_isTopFibered_of_not_sq_dvd_card {M : ℕ} [NeZero M]
    (hM : M.primeFactors.card ≤ 3) {A B : Finset (ZMod M)} (h : IsTiling A B) {p : ℕ}
    (hp : p.Prime) (hpM : p ∣ M) (hA : IsTopFibered p A) (hp2 : ¬ p ^ 2 ∣ A.card) :
    SatisfiesT2 A ∧ SatisfiesT2 B :=
  h.satisfiesT2_of_slab_reduction_of_not_sq_dvd_card hM hp hpM
    (hA.cyclotomic_dvd_setMaskPoly hp hpM dvd_rfl (Nat.ordProj_dvd M p))
    (fun _ hpnd hdM ↦ Or.inl (hA.cyclotomic_dvd_setMaskPoly hp hpM hpnd hdM)) hp2

/-- Symmetric right-hand form of the three-prime top-fibered specialization. -/
theorem IsTiling.satisfiesT2_of_isTopFibered_right_of_not_sq_dvd_card {M : ℕ} [NeZero M]
    (hM : M.primeFactors.card ≤ 3) {A B : Finset (ZMod M)} (h : IsTiling A B) {p : ℕ}
    (hp : p.Prime) (hpM : p ∣ M) (hB : IsTopFibered p B) (hp2 : ¬ p ^ 2 ∣ B.card) :
    SatisfiesT2 A ∧ SatisfiesT2 B :=
  (h.symm.satisfiesT2_of_isTopFibered_of_not_sq_dvd_card hM hp hpM hB hp2).symm

end SlabReduction

section Witnesses

private lemma cyclotomic_three_eq : Polynomial.cyclotomic 3 ℤ = X ^ 2 + X + 1 := by
  rw [Polynomial.cyclotomic_prime ℤ 3, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]; ring

private lemma cyclotomic_four_eq : Polynomial.cyclotomic 4 ℤ = X ^ 2 + 1 := by
  have h := Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (n := 1) Nat.prime_two
  norm_num [Finset.sum_range_succ] at h; rw [h]; ring

private lemma cyclotomic_six_eq : Polynomial.cyclotomic 6 ℤ = X ^ 2 - X + 1 := by
  symm; rw [Polynomial.eq_cyclotomic_iff (by decide : 0 < 6)]
  rw [show Nat.properDivisors 6 = {1, 2, 3} by decide, Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton, Polynomial.cyclotomic_one,
    Polynomial.cyclotomic_two, Polynomial.cyclotomic_three]; ring

private lemma cyclotomic_twelve_eq : Polynomial.cyclotomic 12 ℤ = X ^ 4 - X ^ 2 + 1 := by
  have h := Polynomial.cyclotomic_comp_X_pow_of_dvd Nat.prime_two (by decide : 2 ∣ 6) ℤ
  rw [show (2 * 6 : ℕ) = 12 by decide, cyclotomic_six_eq] at h
  rw [← h, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.one_comp]; ring

private lemma setMaskPoly_insert_of_notMem {M : ℕ} {a : ZMod M} {s : Finset (ZMod M)}
    (h : a ∉ s) : setMaskPoly (insert a s) = X ^ a.val + setMaskPoly s := by
  rw [setMaskPoly_def, Finset.sum_insert h, setMaskPoly_def]

private lemma factorization_twelve_two : (12 : ℕ).factorization 2 = 2 := by
  change (2 ^ 2 * 3 : ℕ).factorization 2 = 2
  rw [Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Nat.prime_three.factorization]; simp

private lemma arrayCoord_zmod_twelve_two (a : ZMod 12) : arrayCoord a 2 = (3 * a.val) % 4 := by
  have hpow : (12 : ℕ).factorization 2 = 2 := factorization_twelve_two
  have hMp : primeCofactor 12 2 = 3 := by rw [primeCofactor_def, hpow]; rfl
  have hmod := (arrayCoord_mul_primeCofactor_modEq a 2).mul_right 3
  rw [hMp, hpow, Nat.ModEq, show (2 ^ 2 : ℕ) = 4 by decide] at hmod
  have ha4 : arrayCoord a 2 < 4 := by simpa [hpow] using arrayCoord_lt a 2
  have h9 : (arrayCoord a 2 * 3 * 3) % 4 = arrayCoord a 2 := by
    rw [show arrayCoord a 2 * 3 * 3 = arrayCoord a 2 + 4 * (2 * arrayCoord a 2) by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha4]
  rw [← h9, hmod, mul_comm]

private lemma not_subset_grid_zero_of_mem {M : ℕ} [NeZero M] (D : ℕ) (hD : D ∣ M)
    {C : Finset (ZMod M)} {x : ZMod M} (hx : x ∈ C) (hmod : x.val % D ≠ 0) :
    ¬ C ⊆ grid 0 D := fun h ↦ by
  have hm := (mem_grid_iff_mod_eq hD).mp (h hx); rw [val_zero, Nat.zero_mod] at hm; exact hmod hm

private lemma isTiling_of_card_mul_of_image_add_eq_univ {M : ℕ} [NeZero M] {A B : Finset (ZMod M)}
    (hcard : A.card * B.card = M)
    (himg : (A ×ˢ B).image (fun p ↦ p.1 + p.2) = Finset.univ) : IsTiling A B := by
  rw [isTiling_iff_isComplement]
  change Function.Bijective (fun p : ↥(A : Set (ZMod M)) × ↥(B : Set (ZMod M)) ↦ p.1.1 + p.2.1)
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨fun x ↦ ?_, by simp [hcard]⟩
  rcases Finset.mem_image.mp (himg ▸ Finset.mem_univ x) with ⟨⟨a, b⟩, hab, hsum⟩
  rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
  exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hsum⟩

private lemma isTiling_of_card_mul_of_forall_exists {M : ℕ} [NeZero M] {A B : Finset (ZMod M)}
    (hcard : A.card * B.card = M) (hsurj : ∀ x : ZMod M, ∃ a ∈ A, ∃ b ∈ B, a + b = x) :
    IsTiling A B := by
  rw [isTiling_iff_isComplement]
  change Function.Bijective (fun p : ↥(A : Set (ZMod M)) × ↥(B : Set (ZMod M)) ↦ p.1.1 + p.2.1)
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨fun x ↦ ?_, by simp [hcard]⟩
  rcases hsurj x with ⟨a, ha, b, hb, hsum⟩
  exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hsum⟩

/-- Concrete `[Nontrivial]` non-vacuity witness for subtile equivalence on
$\mathbb{Z}/12\mathbb{Z}$ ($p = 2$, $M/2 = 6$): $A = \{0, 2, 3, 5\}$ and $B = \{0, 4, 8\}$ satisfy
$A \oplus B = \mathbb{Z}/12\mathbb{Z}$, $\Phi_4 \mid A$, and both equivalent conditions of
`IsTiling.forall_slabProj_vadd_isTiling_iff`, even though neither
$A \subseteq 2\mathbb{Z}/12\mathbb{Z}$ nor `IsTopFibered 2 A` holds (and $\Phi_{12} \nmid A$). -/
theorem exists_slabProj_vadd_isTiling_witness_zmod_twelve :
    ∃ A B : Finset (ZMod 12),
      IsTiling A B ∧ ¬ A ⊆ grid 0 2 ∧ ¬ IsTopFibered 2 A ∧
      Polynomial.cyclotomic (2 ^ (12 : ℕ).factorization 2) ℤ ∣ setMaskPoly A ∧
      ¬ Polynomial.cyclotomic 12 ℤ ∣ setMaskPoly A ∧
      Set.InjOn (ZMod.castHom (⟨2, rfl⟩ : 6 ∣ 12) (ZMod 6)) B ∧
      ∀ t : ZMod 12,
        IsTiling (slabProj 2 (t +ᵥ A))
          (B.image (ZMod.castHom (⟨2, rfl⟩ : 6 ∣ 12) (ZMod 6))) := by
  let A : Finset (ZMod 12) := {0, 2, 3, 5}
  let B : Finset (ZMod 12) := {0, 4, 8}
  have htil := isTiling_of_card_mul_of_image_add_eq_univ (A := A) (B := B) (by decide) (by decide)
  have hnot_grid :=
    not_subset_grid_zero_of_mem 2 ⟨6, rfl⟩ (by decide : (3 : ZMod 12) ∈ A) (by decide)
  have hnot_fib : ¬ IsTopFibered 2 A := fun hf ↦
    absurd (isTopFibered_iff.mp hf 0 (by decide : (0 : ZMod 12) ∈ A)
      (mem_grid_iff.mpr ⟨1, by decide⟩ : (6 : ZMod 12) ∈ grid (0 : ZMod 12) 6)) (by decide)
  have hpolyA : setMaskPoly A = 1 + X ^ 2 + X ^ 3 + X ^ 5 := by
    dsimp only [A]; repeat rw [setMaskPoly_insert_of_notMem (by decide)]
    rw [setMaskPoly_singleton, show (0 : ZMod 12).val = 0 by decide,
      show (2 : ZMod 12).val = 2 by decide, show (3 : ZMod 12).val = 3 by decide,
      show (5 : ZMod 12).val = 5 by decide]; ring
  have hpolyB : setMaskPoly B = 1 + X ^ 4 + X ^ 8 := by
    dsimp only [B]; repeat rw [setMaskPoly_insert_of_notMem (by decide)]
    rw [setMaskPoly_singleton, show (0 : ZMod 12).val = 0 by decide,
      show (4 : ZMod 12).val = 4 by decide, show (8 : ZMod 12).val = 8 by decide]; ring
  have hcyc4 : Polynomial.cyclotomic (2 ^ (12 : ℕ).factorization 2) ℤ ∣ setMaskPoly A := by
    rw [factorization_twelve_two]; refine ⟨1 + X ^ 3, ?_⟩
    rw [show (2 ^ 2 : ℕ) = 4 by decide, cyclotomic_four_eq, hpolyA]; ring
  have hnot12 : ¬ Polynomial.cyclotomic 12 ℤ ∣ setMaskPoly A := fun ⟨Q, hQ⟩ ↦ by
    have hev := congrArg (eval 2) hQ
    rw [hpolyA, eval_mul, cyclotomic_twelve_eq] at hev; norm_num at hev
    exact absurd (dvd_of_mul_right_eq _ hev.symm) (by decide)
  have hcyc3 : Polynomial.cyclotomic 3 ℤ ∣ setMaskPoly B := by
    refine ⟨(X ^ 2 - X + 1) * (X ^ 4 - X ^ 2 + 1), ?_⟩; rw [cyclotomic_three_eq, hpolyB]; ring
  have hcyc6 : Polynomial.cyclotomic 6 ℤ ∣ setMaskPoly B := by
    refine ⟨(X ^ 2 + X + 1) * (X ^ 4 - X ^ 2 + 1), ?_⟩; rw [cyclotomic_six_eq, hpolyB]; ring
  have hdvd : ∀ d, 2 ^ (12 : ℕ).factorization 2 ∣ d → d ∣ 12 →
      Polynomial.cyclotomic d ℤ ∣ setMaskPoly A ∨
        ∀ α ∈ Finset.Icc 1 ((12 : ℕ).factorization 2),
          Polynomial.cyclotomic (d / 2 ^ α) ℤ ∣ setMaskPoly B := by
    rw [factorization_twelve_two]; intro d hd4 hd12
    have hd_cases : d = 4 ∨ d = 12 := by
      have hle : d ≤ 12 := Nat.le_of_dvd (by decide) hd12; interval_cases d <;> simp_all
    rcases hd_cases with rfl | rfl
    · exact Or.inl (by simpa [factorization_twelve_two] using hcyc4)
    · refine Or.inr fun α hα ↦ ?_
      rcases Finset.mem_Icc.mp hα with ⟨_, _⟩
      interval_cases α <;> [simpa using hcyc6; simpa using hcyc3]
  have hsub :=
    htil.slabProj_vadd_isTiling_of_forall_cyclotomic_dvd Nat.prime_two ⟨6, rfl⟩ hcyc4 hdvd
  exact ⟨A, B, htil, hnot_grid, hnot_fib, hcyc4, hnot12, hsub.1, hsub.2⟩

/-- Sharpness witness on $\mathbb{Z}/12\mathbb{Z}$ ($p = 2$) showing that the hypothesis
$\Phi_{p^{v_p(M)}}(X) \mid A(X)$ cannot be dropped in
`IsTiling.slabProj_vadd_isTiling_of_forall_cyclotomic_dvd`: $A = \{0, 1, 4, 5, 8, 9\}$ and
$B = \{0, 2\}$ tile $\mathbb{Z}/12\mathbb{Z}$, satisfy $\Phi_{12}(X) \mid A(X)$, and $\pi$ is
injective on $B$, yet $\Phi_4(X) \nmid A(X)$ and $\Pi_2(1 + A) = \emptyset$ fails to tile
$\mathbb{Z}/6\mathbb{Z}$ with $\pi(B)$. -/
theorem exists_not_slabProj_vadd_isTiling_of_not_cyclotomic_zmod_twelve :
    ∃ A B : Finset (ZMod 12),
      IsTiling A B ∧ Polynomial.cyclotomic 12 ℤ ∣ setMaskPoly A ∧
      ¬ Polynomial.cyclotomic (2 ^ (12 : ℕ).factorization 2) ℤ ∣ setMaskPoly A ∧
      Set.InjOn (ZMod.castHom (⟨2, rfl⟩ : 6 ∣ 12) (ZMod 6)) B ∧
      ¬ IsTiling (slabProj 2 ((1 : ZMod 12) +ᵥ A))
        (B.image (ZMod.castHom (⟨2, rfl⟩ : 6 ∣ 12) (ZMod 6))) := by
  let A : Finset (ZMod 12) := {0, 1, 4, 5, 8, 9}
  let B : Finset (ZMod 12) := {0, 2}
  have htil := isTiling_of_card_mul_of_image_add_eq_univ (A := A) (B := B) (by decide) (by decide)
  have hpolyA : setMaskPoly A = 1 + X + X ^ 4 + X ^ 5 + X ^ 8 + X ^ 9 := by
    dsimp only [A]; repeat rw [setMaskPoly_insert_of_notMem (by decide)]
    rw [setMaskPoly_singleton, show (0 : ZMod 12).val = 0 by decide,
      show (1 : ZMod 12).val = 1 by decide, show (4 : ZMod 12).val = 4 by decide,
      show (5 : ZMod 12).val = 5 by decide, show (8 : ZMod 12).val = 8 by decide,
      show (9 : ZMod 12).val = 9 by decide]; ring
  have hcyc12 : Polynomial.cyclotomic 12 ℤ ∣ setMaskPoly A := by
    refine ⟨(1 + X) * (1 + X + X ^ 2) * (1 - X + X ^ 2), ?_⟩
    rw [cyclotomic_twelve_eq, hpolyA]; ring
  have hnot4 : ¬ Polynomial.cyclotomic (2 ^ (12 : ℕ).factorization 2) ℤ ∣ setMaskPoly A := by
    rw [factorization_twelve_two]; rintro ⟨Q, hQ⟩
    have hev := congrArg (eval 2) hQ
    rw [show (2 ^ 2 : ℕ) = 4 by decide, hpolyA, eval_mul, cyclotomic_four_eq] at hev
    norm_num at hev
    exact absurd (dvd_of_mul_right_eq _ hev.symm) (by decide)
  have hinj : Set.InjOn (ZMod.castHom (⟨2, rfl⟩ : 6 ∣ 12) (ZMod 6)) B := by
    intro b₁ hb₁ b₂ hb₂ heq
    rcases (by simpa [B] using hb₁ : b₁ = 0 ∨ b₁ = 2) with rfl | rfl <;>
      rcases (by simpa [B] using hb₂ : b₂ = 0 ∨ b₂ = 2) with rfl | rfl <;>
      first | rfl | exact absurd heq (by decide)
  have hres_empty : slabRestrict 2 ((1 : ZMod 12) +ᵥ A) = ∅ := by
    rw [show (1 : ZMod 12) +ᵥ A = {1, 2, 5, 6, 9, 10} by decide]
    ext a; rw [mem_slabRestrict_iff, arrayCoord_zmod_twelve_two, factorization_twelve_two]
    revert a; decide
  have hnot_proj : ¬ IsTiling (slabProj 2 ((1 : ZMod 12) +ᵥ A))
      (B.image (ZMod.castHom (⟨2, rfl⟩ : 6 ∣ 12) (ZMod 6))) := by
    rw [slabProj_def, hres_empty, Finset.image_empty]
    exact not_isTiling_empty_left _
  exact ⟨A, B, htil, hcyc12, hnot4, hinj, hnot_proj⟩

/-- Concrete `[Nontrivial]` three-prime witness on $\mathbb{Z}/60\mathbb{Z}$
($60 = 2^2 \cdot 3 \cdot 5$) exercising both three-prime subgroup reduction and three-prime
top-fibered slab reduction:
1. $A_1 = \{0, 2, 20, 22, 40, 42\} \subseteq 2\mathbb{Z}/60\mathbb{Z}$ tiles with
   $B_1 = \{0, 1, 4, 5, 8, 9, 12, 13, 16, 17\}$ ($2^2 \nmid |B_1|$), yielding `(T2)` for both;
2. $A_2 = \{0, 5, 10, 30, 35, 40\}$ is $60$-fibered in $p = 2$ ($2^2 \nmid |A_2|$) and tiles with
   $B_2 = \{0, 1, 2, 3, 4, 15, 16, 17, 18, 19\}$ even though
   $A_2 \not\subseteq 2\mathbb{Z}/60\mathbb{Z}$, yielding `(T2)` for both. -/
theorem exists_subgroup_and_slab_reduction_witness_zmod_sixty :
    ∃ A₁ B₁ A₂ B₂ : Finset (ZMod 60),
      (60 : ℕ).primeFactors.card = 3 ∧
      IsTiling A₁ B₁ ∧ A₁ ⊆ grid 0 2 ∧ ¬ 2 ^ 2 ∣ B₁.card ∧ SatisfiesT2 A₁ ∧ SatisfiesT2 B₁ ∧
      IsTiling A₂ B₂ ∧ ¬ A₂ ⊆ grid 0 2 ∧ IsTopFibered 2 A₂ ∧ ¬ 2 ^ 2 ∣ A₂.card ∧
        SatisfiesT2 A₂ ∧ SatisfiesT2 B₂ := by
  let A₁ : Finset (ZMod 60) := {0, 2, 20, 22, 40, 42}
  let B₁ : Finset (ZMod 60) := {0, 1, 4, 5, 8, 9, 12, 13, 16, 17}
  let A₂ : Finset (ZMod 60) := {0, 5, 10, 30, 35, 40}
  let B₂ : Finset (ZMod 60) := {0, 1, 2, 3, 4, 15, 16, 17, 18, 19}
  have hp5 : Nat.Prime 5 := by decide
  have hpf60 : (60 : ℕ).primeFactors = {2, 3, 5} := by
    rw [show (60 : ℕ) = 2 ^ 2 * (3 * 5) from rfl,
      Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_pow_succ, Nat.Prime.primeFactors Nat.prime_two,
      Nat.Prime.primeFactors Nat.prime_three, Nat.Prime.primeFactors hp5]; decide
  have hpf60_card : (60 : ℕ).primeFactors.card = 3 := by rw [hpf60]; decide
  have htil₁ : IsTiling A₁ B₁ := isTiling_of_card_mul_of_forall_exists (by decide) fun x ↦ by
    have hx : x.val < 60 := x.val_lt
    set q := x.val / 20
    set r := x.val % 20
    set s := r / 4
    set t := r % 4
    set u := t / 2
    set v := t % 2
    have hq : q < 3 := by omega
    have hs : s < 5 := by omega
    have hu : u < 2 := by omega
    have hv : v < 2 := by omega
    refine ⟨((20 * q + 2 * u : ℕ) : ZMod 60), by interval_cases q <;> interval_cases u <;> decide,
      ((4 * s + v : ℕ) : ZMod 60), by interval_cases s <;> interval_cases v <;> decide, ?_⟩
    rw [← Nat.cast_add, show 20 * q + 2 * u + (4 * s + v) = x.val by omega, ZMod.natCast_zmod_val]
  have hA₁_grid : A₁ ⊆ grid 0 2 := fun x hx ↦ by
    rw [mem_grid_iff_mod_eq (⟨30, rfl⟩ : (2 : ℕ) ∣ 60), val_zero, Nat.zero_mod]
    revert x hx; decide
  have hB₁_ndvd : ¬ 2 ^ 2 ∣ B₁.card := by decide
  have hT2₁ := htil₁.satisfiesT2_of_subset_grid_of_not_sq_dvd_card hpf60_card.le Nat.prime_two
    ⟨30, rfl⟩ hA₁_grid hB₁_ndvd
  have htil₂ : IsTiling A₂ B₂ := isTiling_of_card_mul_of_forall_exists (by decide) fun x ↦ by
    have hx : x.val < 60 := x.val_lt
    set q := x.val / 30
    set r := x.val % 30
    set s := r / 15
    set t := r % 15
    set u := t / 5
    set v := t % 5
    have hq : q < 2 := by omega
    have hs : s < 2 := by omega
    have hu : u < 3 := by omega
    have hv : v < 5 := by omega
    refine ⟨((30 * q + 5 * u : ℕ) : ZMod 60), by interval_cases q <;> interval_cases u <;> decide,
      ((15 * s + v : ℕ) : ZMod 60), by interval_cases s <;> interval_cases v <;> decide, ?_⟩
    rw [← Nat.cast_add, show 30 * q + 5 * u + (15 * s + v) = x.val by omega, ZMod.natCast_zmod_val]
  have hA₂_not_grid :=
    not_subset_grid_zero_of_mem 2 ⟨30, rfl⟩ (by decide : (5 : ZMod 60) ∈ A₂) (by decide)
  have hA₂_fib : IsTopFibered 2 A₂ := by
    rw [isTopFibered_iff]; intro x hx y hy
    rw [← vadd_stdFiber_eq_grid Nat.prime_two ⟨30, rfl⟩ x, Finset.mem_vadd_finset] at hy
    rcases hy with ⟨z, hz, rfl⟩; rcases mem_stdFiber_iff.mp hz with ⟨k, hk, rfl⟩
    interval_cases k <;> revert x hx <;> decide
  have hA₂_ndvd : ¬ 2 ^ 2 ∣ A₂.card := by decide
  have hT2₂ := htil₂.satisfiesT2_of_isTopFibered_of_not_sq_dvd_card hpf60_card.le Nat.prime_two
    ⟨30, rfl⟩ hA₂_fib hA₂_ndvd
  exact ⟨A₁, B₁, A₂, B₂, hpf60_card, htil₁, hA₁_grid, hB₁_ndvd, hT2₁.1, hT2₁.2,
    htil₂, hA₂_not_grid, hA₂_fib, hA₂_ndvd, hT2₂.1, hT2₂.2⟩

end Witnesses

end ZMod
