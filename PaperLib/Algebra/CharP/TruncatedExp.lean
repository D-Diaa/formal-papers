module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Derivation.Basic
public import PaperLib.Algebra.CharP.MultilinearAlg

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Truncated Exponential, Characteristic-`p` Divided-Power Logarithm, and Euler Derivations

This module develops the truncated exponential `Γ(f)`, divided powers `f^{[k]}`, characteristic-`p`
divided-power logarithm `charPLog p Q`, and Euler derivations `E_i`, `E_S` on the multilinear
quotient algebra `PaperLib.MultilinearAlg R V`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.MultilinearAlg.gamma`: the monomial-product truncated exponential
  `Γ(f) = ∏_{∅ ≠ S ⊆ V} (1 + f_S x_S)`.
* `PaperLib.MultilinearAlg.disjointPartitions`, `PaperLib.MultilinearAlg.dividedPow`: the `k`-th
  divided power `Q^{[k]}` defined over any commutative ring `R`.
* `PaperLib.MultilinearAlg.truncExpPoly`, `PaperLib.MultilinearAlg.truncLogPoly`: the truncated
  rational exponential and logarithm polynomials.
* `PaperLib.MultilinearAlg.dividedPowLog`: the universal integral divided-power logarithm
  `∑_{k=1}^{|V|} (-1)^{k-1} (k-1)! Q^{[k]}`.
* `PaperLib.MultilinearAlg.charPLog`: the characteristic-`p` degree-bounded truncated logarithm
  `∑_{k=1}^p (-1)^{k-1} (k-1)! Q^{[k]}`.
* `PaperLib.MultilinearAlg.eulerDerivFun`, `PaperLib.MultilinearAlg.eulerDeriv`,
  `PaperLib.MultilinearAlg.eulerSubset`: coordinate Euler derivations `E_i = x_i ∂/∂x_i` and
  subset operators `E_S = ∏_{i ∈ S} E_i`.

## Main results

* `PaperLib.MultilinearAlg.gamma_zero`, `PaperLib.MultilinearAlg.gamma_add`,
  `PaperLib.MultilinearAlg.gamma_neg_mul`: homomorphism properties of `Γ`.
* `PaperLib.MultilinearAlg.factorial_nsmul_dividedPow`,
  `PaperLib.MultilinearAlg.gamma_eq_sum_dividedPow`: `k! • Q^{[k]} = Q^k` and
  `Γ(Q) = ∑_{k=0}^{|V|} Q^{[k]}`.
* `PaperLib.MultilinearAlg.gamma_dividedPowLog`: universal integral logarithm identity
  `Γ(dividedPowLog Q) = 1 + Q`.
* `PaperLib.MultilinearAlg.exists_charP_truncatedExp_log`: over a field `K` of prime
  characteristic `p`, every `1 + Q` with `Q ∈ maximalIdeal K V` admits `R ∈ maximalIdeal K V`
  with `1 + Q = Γ(R)` and `deg R ≤ p * deg Q`.
* `PaperLib.MultilinearAlg.eulerDeriv_gamma`,
  `PaperLib.MultilinearAlg.exists_eulerSubset_gamma_eq_mul_gamma`: `E_i(Γ(f)) = E_i(f) * Γ(f)`
  and `E_S(Γ(f)) = H * Γ(f)` with `deg H ≤ deg f * |S|`.

## References

* P. Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*,
  Springer (2000), doi:10.1007/978-3-662-04179-6.
* P. Bürgisser, M. Clausen, and M. A. Shokrollahi, *Algebraic Complexity Theory*,
  Springer (1997), ISBN 978-3-540-60582-9.
* D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*,
  Springer (1995), doi:10.1007/978-1-4612-5350-1.
* S. Lang, *Algebra*, 3rd ed., Springer (2002), doi:10.1007/978-1-4613-0041-0.
-/

public section

namespace PaperLib

namespace MultilinearAlg

open scoped BigOperators

section TruncatedExp

variable {R : Type*} {V : Type*} [CommRing R] [DecidableEq V]

/-! ### Truncated Exponential `Γ(f)` and Divided Powers `f^{[k]}` -/

/-- The truncated (monomial-product) exponential on `MultilinearAlg R V`:
`Γ(f) = ∏_{∅ ≠ S ⊆ V} (1 + f_S x_S)`.
In characteristic `0`, this agrees with `exp(f)` on the maximal ideal; in arbitrary
characteristic it remains a group homomorphism `(maximalIdeal, +) → (1 + maximalIdeal, *)`. -/
@[expose]
def gamma [Fintype V] (f : MultilinearAlg R V) : MultilinearAlg R V :=
  ∏ S ∈ (Finset.univ : Finset (Finset V)).erase ∅, (1 + monomial S (f.coeff S))

/-- The truncated exponential of `0` is `1`. -/
@[simp] theorem gamma_zero [Fintype V] : gamma (0 : MultilinearAlg R V) = 1 := by
  simp [gamma, monomial_zero]

/-- Multiplicativity of the truncated exponential: `Γ(f + g) = Γ(f) * Γ(g)`. -/
theorem gamma_add [Fintype V] (f g : MultilinearAlg R V) :
    gamma (f + g) = gamma f * gamma g := by
  simp only [gamma, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun S hS ↦ ?_
  have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS)
  have hmul : monomial S (f.coeff S) * monomial S (g.coeff S) = 0 :=
    monomial_sq_of_nonempty hne (f.coeff S) (g.coeff S)
  have hadd : monomial S ((f + g).coeff S) = monomial S (f.coeff S) + monomial S (g.coeff S) := by
    ext T
    simp only [add_coeff, monomial_coeff]
    split_ifs <;> simp
  rw [hadd]
  calc
    1 + (monomial S (f.coeff S) + monomial S (g.coeff S))
      = 1 + monomial S (f.coeff S) + monomial S (g.coeff S) + 0 := by ring
    _ = 1 + monomial S (f.coeff S) + monomial S (g.coeff S) +
        monomial S (f.coeff S) * monomial S (g.coeff S) := by rw [hmul]
    _ = (1 + monomial S (f.coeff S)) * (1 + monomial S (g.coeff S)) := by ring

/-- `Γ(-f)` is the multiplicative inverse of `Γ(f)`. -/
@[simp] theorem gamma_neg_mul [Fintype V] (f : MultilinearAlg R V) :
    gamma (-f) * gamma f = 1 := by
  rw [← gamma_add, neg_add_cancel, gamma_zero]

/-- The constant term of `Γ(f)` is `1`. -/
@[simp] theorem constantTerm_gamma [Fintype V] (f : MultilinearAlg R V) :
    (gamma f).coeff ∅ = 1 := by
  rw [← constantTerm_apply, gamma, map_prod]
  refine Finset.prod_eq_one fun S hS ↦ ?_
  have hne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
  simp [constantTerm_apply, hne.symm]

/-- Base change commutes with `gamma`: `map φ (gamma f) = gamma (map φ f)`. -/
theorem map_gamma [Fintype V] {S : Type*} [CommRing S] (φ : R →+* S)
    (f : MultilinearAlg R V) :
    map φ (gamma f) = gamma (map φ f) := by
  simp only [gamma, map_prod, map_add, map_one, map_monomial, map_coeff]

/-- The set of `k`-element families of pairwise-disjoint nonempty subsets whose union is `T`. -/
@[expose]
def disjointPartitions (T : Finset V) (k : ℕ) : Finset (Finset (Finset V)) :=
  (T.powerset.erase ∅).powersetCard k |>.filter fun F ↦
    (∀ S₁ ∈ F, ∀ S₂ ∈ F, S₁ ≠ S₂ → Disjoint S₁ S₂) ∧ F.biUnion id = T

/-- The `k`-th divided power `Q^{[k]}` of an element `Q : MultilinearAlg R V`, defined
combinatorially by summing products over unordered `k`-block set partitions of each subset `T`.
It satisfies `k! • Q^{[k]} = Q^k` on the maximal ideal and is defined over any ring `R`. -/
@[expose]
def dividedPow (Q : MultilinearAlg R V) (k : ℕ) : MultilinearAlg R V :=
  ⟨fun T ↦ ∑ F ∈ disjointPartitions T k, ∏ S ∈ F, Q.coeff S⟩

/-- The `T`-coefficient of `dividedPow Q k` is the sum of products over `disjointPartitions T k`.
-/
@[simp] theorem dividedPow_coeff (Q : MultilinearAlg R V) (k : ℕ) (T : Finset V) :
    (dividedPow Q k).coeff T = ∑ F ∈ disjointPartitions T k, ∏ S ∈ F, Q.coeff S := rfl

/-- The `0`-th divided power of any element is `1`. -/
@[simp] theorem dividedPow_zero (Q : MultilinearAlg R V) : dividedPow Q 0 = 1 := by
  ext T
  simp only [dividedPow_coeff, one_coeff, disjointPartitions, Finset.powersetCard_zero,
    Finset.sum_filter, Finset.sum_singleton]
  by_cases hT : T = ∅
  · subst hT
    simp
  · simp [hT, Ne.symm hT]

/-- For `Q` with zero constant term, `dividedPow Q 1 = Q`. -/
theorem dividedPow_one {Q : MultilinearAlg R V} (hQ : Q.coeff ∅ = 0) :
    dividedPow Q 1 = Q := by
  ext T
  simp only [dividedPow_coeff]
  by_cases hT : T = ∅
  · subst hT
    rw [hQ]
    have hdp : disjointPartitions (∅ : Finset V) 1 = ∅ := by
      simp [disjointPartitions]
    rw [hdp, Finset.sum_empty]
  · have hdp : disjointPartitions T 1 = {{T}} := by
      ext F
      simp only [disjointPartitions, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hcard⟩, _, hbi⟩
        obtain ⟨S, rfl⟩ := Finset.card_eq_one.mp hcard
        simp only [Finset.singleton_biUnion, id_eq] at hbi
        rw [hbi]
      · rintro rfl
        refine ⟨⟨?_, Finset.card_singleton T⟩, ?_, by simp⟩
        · intro S hS
          rw [Finset.mem_singleton.mp hS]
          exact Finset.mem_erase.mpr ⟨hT, Finset.mem_powerset_self T⟩
        · intro S₁ h₁ S₂ h₂ hne
          rw [Finset.mem_singleton.mp h₁, Finset.mem_singleton.mp h₂] at hne
          exact absurd rfl hne
    rw [hdp, Finset.sum_singleton, Finset.prod_singleton]

/-- Over a finite variable set `V`, `dividedPow Q k = 0` for all `k > Fintype.card V`. -/
theorem dividedPow_eq_zero_of_card_lt [Fintype V] (Q : MultilinearAlg R V)
    {k : ℕ} (hk : Fintype.card V < k) : dividedPow Q k = 0 := by
  ext T
  simp only [dividedPow_coeff, zero_coeff]
  refine Finset.sum_eq_zero fun F hF ↦ ?_
  exfalso
  simp only [disjointPartitions, Finset.mem_filter, Finset.mem_powersetCard] at hF
  obtain ⟨⟨hFsub, hFcard⟩, hdisj, hunion⟩ := hF
  have hcard_le : k ≤ T.card := by
    calc k = F.card := hFcard.symm
      _ = ∑ _S ∈ F, 1 := by simp
      _ ≤ ∑ S ∈ F, S.card := by
        refine Finset.sum_le_sum fun S hS ↦ ?_
        have hSmem := hFsub hS
        rw [Finset.mem_erase] at hSmem
        exact Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hSmem.1)
      _ = (F.biUnion id).card := (Finset.card_biUnion hdisj).symm
      _ = T.card := by rw [hunion]
  have hTle : T.card ≤ Fintype.card V := Finset.card_le_univ T
  omega

/-- For `k ≥ 1`, `dividedPow Q k` has zero constant term. -/
theorem dividedPow_coeff_empty (Q : MultilinearAlg R V) {k : ℕ} (hk : 1 ≤ k) :
    (dividedPow Q k).coeff ∅ = 0 := by
  rw [dividedPow_coeff]
  refine Finset.sum_eq_zero fun F hF ↦ ?_
  simp only [disjointPartitions, Finset.mem_filter, Finset.mem_powersetCard,
    Finset.powerset_empty, Finset.erase_singleton, Finset.subset_empty] at hF
  rcases hF with ⟨⟨rfl, hcard⟩, _⟩
  simp at hcard
  omega

/-- Degree bound for divided powers: `deg (dividedPow Q k) ≤ k * deg Q`. -/
theorem deg_dividedPow_le [Fintype V] (Q : MultilinearAlg R V) (k : ℕ) :
    deg (dividedPow Q k) ≤ k * deg Q := by
  rw [deg_le_iff]
  intro T hT
  rw [dividedPow_coeff]
  refine Finset.sum_eq_zero fun F hF ↦ ?_
  simp only [disjointPartitions, Finset.mem_filter, Finset.mem_powersetCard] at hF
  rcases hF with ⟨⟨_, hcard⟩, _, hunion⟩
  have hS : ∃ S ∈ F, deg Q < S.card := by
    by_contra h
    push Not at h
    have hle : T.card ≤ k * deg Q := by
      calc T.card = (F.biUnion id).card := by rw [hunion]
        _ ≤ ∑ S ∈ F, S.card := Finset.card_biUnion_le
        _ ≤ ∑ _S ∈ F, deg Q := Finset.sum_le_sum h
        _ = k * deg Q := by simp [hcard]
    omega
  rcases hS with ⟨S, hSF, hSdeg⟩
  exact Finset.prod_eq_zero hSF (coeff_eq_zero_of_deg_lt hSdeg)

/-- Base change commutes with `dividedPow`: `map φ (dividedPow Q k) = dividedPow (map φ Q) k`. -/
theorem map_dividedPow {S : Type*} [CommRing S] (φ : R →+* S)
    (Q : MultilinearAlg R V) (k : ℕ) :
    map φ (dividedPow Q k) = dividedPow (map φ Q) k := by
  ext T
  simp [map_coeff, dividedPow_coeff, map_sum, map_prod]

/-- Fundamental divided-power identity on the maximal ideal: `k! • Q^{[k]} = Q ^ k`. -/
theorem factorial_nsmul_dividedPow {Q : MultilinearAlg R V} (hQ : Q.coeff ∅ = 0) (k : ℕ) :
    k.factorial • dividedPow Q k = Q ^ k := by
  have hnsmul : ∀ (n : ℕ) (f : MultilinearAlg R V) (S : Finset V),
      (n • f).coeff S = n • f.coeff S := by
    intro n f S
    induction n with
    | zero => simp
    | succ n ih => rw [add_smul, one_smul, add_coeff, ih, add_smul, one_smul]
  have hstep : ∀ k : ℕ, (k + 1) • dividedPow Q (k + 1) = dividedPow Q k * Q := by
    intro k
    ext T
    rw [hnsmul, dividedPow_coeff, mul_coeff, Finset.smul_sum]
    have hLHS : ∑ F ∈ disjointPartitions T (k + 1), (k + 1) • ∏ U ∈ F, Q.coeff U =
        ∑ x ∈ (disjointPartitions T (k + 1)).sigma id, ∏ U ∈ x.1, Q.coeff U := by
      rw [← Finset.sum_sigma' (t := id) (f := fun F _ ↦ ∏ U ∈ F, Q.coeff U)]
      refine Finset.sum_congr rfl fun F hF ↦ ?_
      have hcard : F.card = k + 1 :=
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hF).1).2
      rw [Finset.sum_const, id_eq, hcard]
    have hRHS : ∑ A ∈ T.powerset, (dividedPow Q k).coeff A * Q.coeff (T \ A) =
        ∑ y ∈ (T.powerset.erase T).sigma (fun A ↦ disjointPartitions A k),
          (∏ U ∈ y.2, Q.coeff U) * Q.coeff (T \ y.1) := by
      rw [← Finset.sum_sigma' (f := fun A F ↦ (∏ U ∈ F, Q.coeff U) * Q.coeff (T \ A))]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_powerset.mpr (Finset.Subset.refl T))]
      simp only [Finset.sdiff_self, hQ, mul_zero, add_zero, dividedPow_coeff, Finset.sum_mul]
    rw [hLHS, hRHS]
    refine Finset.sum_bij (fun x _ ↦ ⟨T \ x.2, x.1.erase x.2⟩) ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hF, hS⟩
      simp only [id_eq] at hS
      rcases Finset.mem_filter.mp hF with ⟨hFpow, hFdisj, hFunion⟩
      rcases Finset.mem_powersetCard.mp hFpow with ⟨hFsub, hFcard⟩
      rcases Finset.mem_erase.mp (hFsub hS) with ⟨hSne, hSsub⟩
      rw [Finset.mem_powerset] at hSsub
      refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
      · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_powerset.mpr Finset.sdiff_subset⟩
        intro hEq
        obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
        have hvT : v ∈ T := hSsub hv
        rw [← hEq] at hvT
        exact (Finset.mem_sdiff.mp hvT).2 hv
      · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_, ?_⟩
        · intro U hU
          rcases Finset.mem_erase.mp hU with ⟨hUne, hUin⟩
          rcases Finset.mem_erase.mp (hFsub hUin) with ⟨hUempty, hUsub⟩
          refine Finset.mem_erase.mpr ⟨hUempty, Finset.mem_powerset.mpr ?_⟩
          intro v hv
          exact Finset.mem_sdiff.mpr
            ⟨Finset.mem_powerset.mp hUsub hv,
             Finset.disjoint_left.mp (hFdisj U hUin x.2 hS hUne) hv⟩
        · rw [Finset.card_erase_of_mem hS, hFcard]
          omega
        · intro U₁ hU₁ U₂ hU₂ hne
          exact hFdisj U₁ (Finset.mem_of_mem_erase hU₁) U₂ (Finset.mem_of_mem_erase hU₂) hne
        · ext v
          simp only [Finset.mem_biUnion, id_eq, Finset.mem_erase, Finset.mem_sdiff]
          constructor
          · rintro ⟨U, ⟨hUne, hUin⟩, hv⟩
            refine ⟨?_, Finset.disjoint_left.mp (hFdisj U hUin x.2 hS hUne) hv⟩
            rw [← hFunion]
            exact Finset.mem_biUnion.mpr ⟨U, hUin, hv⟩
          · rintro ⟨hvT, hvS⟩
            rw [← hFunion] at hvT
            rcases Finset.mem_biUnion.mp hvT with ⟨U, hUin, hvU⟩
            refine ⟨U, ⟨?_, hUin⟩, hvU⟩
            intro hEq
            subst hEq
            exact hvS hvU
    · rintro ⟨F₁, S₁⟩ hx₁ ⟨F₂, S₂⟩ hx₂ hEq
      rcases Finset.mem_sigma.mp hx₁ with ⟨hF₁, hS₁⟩
      rcases Finset.mem_sigma.mp hx₂ with ⟨hF₂, hS₂⟩
      simp only [id_eq] at hS₁ hS₂
      have hS₁sub : S₁ ⊆ T := Finset.mem_powerset.mp
        (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hF₁).1).1 hS₁)).2
      have hS₂sub : S₂ ⊆ T := Finset.mem_powerset.mp
        (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hF₂).1).1 hS₂)).2
      have h1 : T \ S₁ = T \ S₂ := congrArg Sigma.fst hEq
      have hS : S₁ = S₂ := by
        rw [← Finset.sdiff_sdiff_eq_self hS₁sub, ← Finset.sdiff_sdiff_eq_self hS₂sub, h1]
      subst hS
      have h2 : F₁.erase S₁ = F₂.erase S₁ := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
      have hF : F₁ = F₂ := by
        rw [← Finset.insert_erase hS₁, ← Finset.insert_erase hS₂, h2]
      subst hF
      rfl
    · rintro ⟨A, G⟩ hy
      rcases Finset.mem_sigma.mp hy with ⟨hA, hG⟩
      dsimp only at hA hG
      rcases Finset.mem_erase.mp hA with ⟨hAne, hAsub⟩
      rw [Finset.mem_powerset] at hAsub
      rcases Finset.mem_filter.mp hG with ⟨hGpow, hGdisj, hGunion⟩
      rcases Finset.mem_powersetCard.mp hGpow with ⟨hGsub, hGcard⟩
      set S := T \ A
      have hSne : S ≠ ∅ := by
        intro hEmpty
        apply hAne
        exact Finset.Subset.antisymm hAsub (Finset.sdiff_eq_empty_iff_subset.mp hEmpty)
      have hSnotG : S ∉ G := by
        intro hSin
        obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
        have hvA : v ∈ A := by
          rw [← hGunion]
          exact Finset.mem_biUnion.mpr ⟨S, hSin, hv⟩
        exact (Finset.mem_sdiff.mp hv).2 hvA
      refine ⟨⟨insert S G, S⟩, ?_, ?_⟩
      · refine Finset.mem_sigma.mpr ⟨?_, Finset.mem_insert_self S G⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_, ?_⟩
        · intro U hU
          rcases Finset.mem_insert.mp hU with rfl | hUG
          · exact Finset.mem_erase.mpr ⟨hSne, Finset.mem_powerset.mpr Finset.sdiff_subset⟩
          · rcases Finset.mem_erase.mp (hGsub hUG) with ⟨hUne, hUsub⟩
            exact Finset.mem_erase.mpr ⟨hUne, Finset.mem_powerset.mpr
              (Finset.Subset.trans (Finset.mem_powerset.mp hUsub) hAsub)⟩
        · rw [Finset.card_insert_of_notMem hSnotG, hGcard]
        · intro U₁ hU₁ U₂ hU₂ hne
          rcases Finset.mem_insert.mp hU₁ with rfl | hU₁G <;>
          rcases Finset.mem_insert.mp hU₂ with rfl | hU₂G
          · exact absurd rfl hne
          · have hU₂sub : U₂ ⊆ A :=
              Finset.mem_powerset.mp (Finset.mem_erase.mp (hGsub hU₂G)).2
            exact Finset.disjoint_left.mpr fun v hvS hvU₂ ↦
              (Finset.mem_sdiff.mp hvS).2 (hU₂sub hvU₂)
          · have hU₁sub : U₁ ⊆ A :=
              Finset.mem_powerset.mp (Finset.mem_erase.mp (hGsub hU₁G)).2
            exact Finset.disjoint_left.mpr fun v hvU₁ hvS ↦
              (Finset.mem_sdiff.mp hvS).2 (hU₁sub hvU₁)
          · exact hGdisj U₁ hU₁G U₂ hU₂G hne
        · rw [Finset.biUnion_insert, id_eq, hGunion, Finset.sdiff_union_of_subset hAsub]
      · simp only [S, Finset.sdiff_sdiff_eq_self hAsub, Finset.erase_insert hSnotG]
    · rintro ⟨F, S⟩ hx
      rcases Finset.mem_sigma.mp hx with ⟨hF, hS⟩
      simp only [id_eq] at hS
      have hSsub : S ⊆ T := Finset.mem_powerset.mp
        (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hF).1).1 hS)).2
      rw [Finset.sdiff_sdiff_eq_self hSsub, mul_comm, Finset.mul_prod_erase _ _ hS]
  induction k with
  | zero => simp [dividedPow_zero]
  | succ k ih =>
    rw [Nat.factorial_succ, mul_comm (k + 1), mul_smul, hstep, ← smul_mul_assoc, ih, pow_succ]

/-- Expansion of `Γ(Q)` as the finite sum of divided powers `∑_{k=0}^{|V|} Q^{[k]}`. -/
theorem gamma_eq_sum_dividedPow [Fintype V] (Q : MultilinearAlg R V) :
    gamma Q = ∑ k ∈ Finset.range (Fintype.card V + 1), dividedPow Q k := by
  have hprod : ∀ F : Finset (Finset V),
      ∏ S ∈ F, monomial S (Q.coeff S) =
        if ∀ S₁ ∈ F, ∀ S₂ ∈ F, S₁ ≠ S₂ → Disjoint S₁ S₂ then
          monomial (F.biUnion id) (∏ S ∈ F, Q.coeff S)
        else 0 := by
    intro F
    induction F using Finset.induction_on with
    | empty => simp [monomial_empty]
    | insert S F hSF ih =>
      rw [Finset.prod_insert hSF, ih]
      split_ifs with hF hSF_disj hSF_disj
      · rw [monomial_mul_monomial_of_disjoint]
        · simp [Finset.biUnion_insert, Finset.prod_insert hSF]
        · rw [Finset.disjoint_biUnion_right]
          intro S₂ hS₂
          exact hSF_disj S (Finset.mem_insert_self S F) S₂ (Finset.mem_insert_of_mem hS₂)
            (fun h ↦ hSF (h ▸ hS₂))
      · rw [monomial_mul_monomial_of_not_disjoint]
        intro hdisj
        rw [Finset.disjoint_biUnion_right] at hdisj
        apply hSF_disj
        intro S₁ hS₁ S₂ hS₂ hne
        rcases Finset.mem_insert.mp hS₁ with rfl | hS₁'
        · rcases Finset.mem_insert.mp hS₂ with rfl | hS₂'
          · exact absurd rfl hne
          · exact hdisj S₂ hS₂'
        · rcases Finset.mem_insert.mp hS₂ with rfl | hS₂'
          · exact (hdisj S₁ hS₁').symm
          · exact hF S₁ hS₁' S₂ hS₂' hne
      · exfalso
        apply hF
        intro S₁ hS₁ S₂ hS₂ hne
        exact hSF_disj S₁ (Finset.mem_insert_of_mem hS₁) S₂ (Finset.mem_insert_of_mem hS₂) hne
      · simp
  ext T
  simp only [gamma, Finset.prod_one_add, sum_coeff, dividedPow_coeff]
  have hlhs : ∀ F : Finset (Finset V),
      (∏ S ∈ F, monomial S (Q.coeff S)).coeff T =
        if (∀ S₁ ∈ F, ∀ S₂ ∈ F, S₁ ≠ S₂ → Disjoint S₁ S₂) ∧ F.biUnion id = T then
          ∏ S ∈ F, Q.coeff S
        else 0 := by
    intro F
    rw [hprod F]
    split_ifs with h1 h2 h2
    · simp [h2.2]
    · simp only [monomial_coeff]
      rw [ite_eq_right]
      intro hT
      exact h2 ⟨h1, hT.symm⟩
    · exact absurd h2.1 h1
    · simp
  simp_rw [hlhs]
  rw [← Finset.sum_filter, ← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext F
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      disjointPartitions, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hF_sub, hdisj, hunion⟩
      refine ⟨F.card, ?_, ⟨?_, rfl⟩, hdisj, hunion⟩
      · have hpd : (F : Set (Finset V)).PairwiseDisjoint id :=
          fun S₁ hS₁ S₂ hS₂ hne ↦ hdisj S₁ hS₁ S₂ hS₂ hne
        have hcard : F.card ≤ T.card := by
          rw [← hunion, Finset.card_biUnion hpd]
          calc F.card = ∑ _S ∈ F, 1 := by simp
            _ ≤ ∑ S ∈ F, (id S).card := Finset.sum_le_sum fun S hS ↦ by
                have hne : S ≠ ∅ := (Finset.mem_erase.mp (hF_sub hS)).1
                exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
        have hT : T.card ≤ Fintype.card V := Finset.card_le_univ T
        omega
      · intro S hS
        rw [Finset.mem_erase, Finset.mem_powerset]
        refine ⟨(Finset.mem_erase.mp (hF_sub hS)).1, ?_⟩
        rw [← hunion]
        exact Finset.subset_biUnion_of_mem id hS
    · rintro ⟨k, _, ⟨hF_sub, _⟩, hdisj, hunion⟩
      refine ⟨?_, hdisj, hunion⟩
      intro S hS
      rw [Finset.mem_erase]
      exact ⟨(Finset.mem_erase.mp (hF_sub hS)).1, Finset.mem_univ S⟩
  · intro k₁ _ k₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro F hF₁ hF₂
    simp only [disjointPartitions, Finset.mem_filter, Finset.mem_powersetCard] at hF₁ hF₂
    exact hne (hF₁.1.2.symm.trans hF₂.1.2)

end TruncatedExp

/-! ### Characteristic-`p` Degree-Bounded Divided-Power Logarithm -/

section CharPLog

/-- The truncated exponential polynomial `∑_{j=0}^N X^j / j!` over `ℚ`. -/
noncomputable def truncExpPoly (N : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range (N + 1), Polynomial.C ((j.factorial : ℚ)⁻¹) * Polynomial.X ^ j

/-- Unfolding formula for `truncExpPoly N`. -/
theorem truncExpPoly_def (N : ℕ) :
    truncExpPoly N =
      ∑ j ∈ Finset.range (N + 1), Polynomial.C ((j.factorial : ℚ)⁻¹) * Polynomial.X ^ j := by
  rfl

/-- The truncated logarithm polynomial `∑_{k=1}^N (-1)^{k-1} X^k / k` over `ℚ`. -/
noncomputable def truncLogPoly (N : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.Icc 1 N,
    Polynomial.C (((-1 : ℚ) ^ (k - 1)) * (k : ℚ)⁻¹) * Polynomial.X ^ k

/-- Unfolding formula for `truncLogPoly N`. -/
theorem truncLogPoly_def (N : ℕ) :
    truncLogPoly N =
      ∑ k ∈ Finset.Icc 1 N,
        Polynomial.C (((-1 : ℚ) ^ (k - 1)) * (k : ℚ)⁻¹) * Polynomial.X ^ k := by
  rfl

/-- Derivative identity for the truncated exponential polynomial `truncExpPoly N`. -/
theorem derivative_truncExpPoly (N : ℕ) :
    Polynomial.derivative (truncExpPoly N) =
      truncExpPoly N - Polynomial.C ((N.factorial : ℚ)⁻¹) * Polynomial.X ^ N := by
  rw [truncExpPoly_def, map_sum, Finset.sum_range_succ', Finset.sum_range_succ,
    add_sub_cancel_right]
  simp only [pow_zero, mul_one, Polynomial.derivative_C, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Nat.add_sub_cancel,
    ← mul_assoc, ← Polynomial.C_mul]
  congr 2
  rw [Nat.factorial_succ, Nat.cast_mul]
  have h1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  have h2 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp

/-- Differential equation `(1 + X) * (truncLogPoly N)' = 1 - (-X)^N`. -/
theorem one_add_X_mul_derivative_truncLogPoly (N : ℕ) :
    (1 + Polynomial.X) * Polynomial.derivative (truncLogPoly N) =
      1 - (-Polynomial.X) ^ N := by
  induction N with
  | zero => simp [truncLogPoly_def]
  | succ n ih =>
    have hsplit : truncLogPoly (n + 1) = truncLogPoly n +
        Polynomial.C (((-1 : ℚ) ^ n) * ((n + 1 : ℕ) : ℚ)⁻¹) * Polynomial.X ^ (n + 1) := by
      simp only [truncLogPoly_def]
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
      simp
    have hderiv : Polynomial.derivative
        (Polynomial.C (((-1 : ℚ) ^ n) * ((n + 1 : ℕ) : ℚ)⁻¹) * Polynomial.X ^ (n + 1)) =
        (-Polynomial.X) ^ n := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.derivative_X_pow, Nat.add_sub_cancel, ← mul_assoc, ← map_mul]
      have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      rw [mul_assoc, inv_mul_cancel₀ hne, mul_one, map_pow, map_neg, map_one, ← mul_pow,
        neg_one_mul]
    rw [hsplit, map_add, mul_add, ih, hderiv]
    ring

/-- The coefficients of `(truncExpPoly N).comp (truncLogPoly N)` up to degree `N` match `1 + X`.
-/
theorem coeff_truncExpPoly_comp_truncLogPoly (N : ℕ) :
    ∀ n ≤ N,
      ((truncExpPoly N).comp (truncLogPoly N)).coeff n =
        if n = 0 ∨ n = 1 then 1 else 0 := by
  set E := truncExpPoly N
  set L := truncLogPoly N
  set P := E.comp L
  have hderiv : (1 + Polynomial.X) * Polynomial.derivative P =
      P - P * (-Polynomial.X) ^ N -
        Polynomial.C ((N.factorial : ℚ)⁻¹) * L ^ N * (1 - (-Polynomial.X) ^ N) := by
    have h1 : Polynomial.derivative P =
        Polynomial.derivative L * (Polynomial.derivative E).comp L :=
      Polynomial.derivative_comp E L
    have h2 : (Polynomial.derivative E).comp L =
        P - Polynomial.C ((N.factorial : ℚ)⁻¹) * L ^ N := by
      rw [derivative_truncExpPoly N, Polynomial.sub_comp, Polynomial.mul_comp,
        Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    calc (1 + Polynomial.X) * Polynomial.derivative P
        = (Polynomial.derivative E).comp L * ((1 + Polynomial.X) * Polynomial.derivative L) := by
          rw [h1]; ring
      _ = (P - Polynomial.C ((N.factorial : ℚ)⁻¹) * L ^ N) * (1 - (-Polynomial.X) ^ N) := by
          rw [h2, one_add_X_mul_derivative_truncLogPoly N]
      _ = P - P * (-Polynomial.X) ^ N -
            Polynomial.C ((N.factorial : ℚ)⁻¹) * L ^ N * (1 - (-Polynomial.X) ^ N) := by
          ring
  have hXL : Polynomial.X ∣ L := by
    rw [show L = truncLogPoly N from rfl, truncLogPoly_def]
    refine Finset.dvd_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  have hXLN : Polynomial.X ^ N ∣ L ^ N := pow_dvd_pow_of_dvd hXL N
  have hXnegN : (Polynomial.X : Polynomial ℚ) ^ N ∣ (-Polynomial.X) ^ N :=
    pow_dvd_pow_of_dvd (dvd_neg.mpr dvd_rfl) N
  have hcoeff_dvd : ∀ q : Polynomial ℚ, Polynomial.X ^ N ∣ q → ∀ m < N, q.coeff m = 0 := by
    rintro q ⟨r, rfl⟩ m hm
    rw [Polynomial.coeff_X_pow_mul', ite_eq_right (by omega)]
  have hrec : ∀ m < N, ((1 + Polynomial.X) * Polynomial.derivative P).coeff m = P.coeff m := by
    intro m hm
    rw [hderiv, Polynomial.coeff_sub, Polynomial.coeff_sub,
      hcoeff_dvd _ (dvd_mul_of_dvd_right hXnegN P) m hm,
      hcoeff_dvd _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hXLN _) _) m hm,
      sub_zero, sub_zero]
  have hP0 : P.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
    have hL0 : L.eval 0 = 0 := by
      rcases hXL with ⟨r, hr⟩
      rw [hr, Polynomial.eval_mul, Polynomial.eval_X, zero_mul]
    rw [hL0]
    change Polynomial.evalRingHom 0 E = 1
    simp only [E, truncExpPoly_def, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      rw [zero_pow hj, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ N)) h
  intro n hn
  induction n with
  | zero => simpa using hP0
  | succ m ih =>
    have hstep := hrec m (by omega)
    rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_derivative] at hstep
    cases m with
    | zero =>
      simp only [Polynomial.coeff_X_mul_zero, add_zero, Nat.cast_zero, zero_add, mul_one] at hstep
      simpa [hP0] using hstep
    | succ k =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative] at hstep
      have hih := ih (by omega)
      have hne : ((k + 1 : ℕ) + 1 : ℚ) ≠ 0 := by positivity
      have hzero : P.coeff (k + 2) * ((k + 1 : ℕ) + 1 : ℚ) = 0 := by
        cases k with
        | zero =>
          simp only [zero_add, Nat.cast_zero, mul_one] at hstep ⊢
          linarith
        | succ j =>
          simp only [Nat.succ_ne_zero, false_or, Nat.add_eq_right, ↓reduceIte] at hih
          rw [hih] at hstep
          linarith
      have hcoeff : P.coeff (k + 2) = 0 := (mul_eq_zero.mp hzero).resolve_right hne
      simpa using hcoeff

/-- In any `ℚ`-algebra `A`, if `q ^ (N + 1) = 0`, then evaluating `truncExpPoly N` at
`truncLogPoly N (q)` yields `1 + q`. -/
theorem aeval_truncExpPoly_truncLogPoly_of_nilpotent {A : Type*} [CommRing A] [Algebra ℚ A]
    {q : A} {N : ℕ} (hq : q ^ (N + 1) = 0) :
    Polynomial.aeval (Polynomial.aeval q (truncLogPoly N)) (truncExpPoly N) = 1 + q := by
  rw [← Polynomial.aeval_comp]
  set P := (truncExpPoly N).comp (truncLogPoly N)
  have hpow : ∀ n, N + 1 ≤ n → q ^ n = 0 := by
    intro n hn
    rw [← Nat.add_sub_of_le hn, pow_add, hq, zero_mul]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (le_max_right (P.natDegree + 1) 2)
  have hP : Polynomial.aeval q P = ∑ i ∈ Finset.range (k + 2), P.coeff i • q ^ i := by
    rw [← hk]
    apply Polynomial.aeval_eq_sum_range'
    omega
  rw [hP, Finset.sum_range_succ', Finset.sum_range_succ']
  have hsum : ∑ i ∈ Finset.range k, P.coeff (i + 1 + 1) • q ^ (i + 1 + 1) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i + 1 + 1 ≤ N
    · have hc := coeff_truncExpPoly_comp_truncLogPoly N (i + 1 + 1) hi
      simp [P, hc]
    · rw [hpow (i + 1 + 1) (by omega), smul_zero]
  have h0 : P.coeff 0 • q ^ 0 = 1 := by
    have hc := coeff_truncExpPoly_comp_truncLogPoly N 0 (Nat.zero_le N)
    simp [P, hc]
  have h1 : P.coeff 1 • q ^ 1 = q := by
    by_cases hN : 1 ≤ N
    · have hc := coeff_truncExpPoly_comp_truncLogPoly N 1 hN
      simp [P, hc]
    · have hq0 : q = 0 := by simpa [show N = 0 by omega] using hq
      simp [hq0]
  rw [hsum, h0, h1, zero_add, add_comm]

variable {R : Type*} {V : Type*} [CommRing R] [DecidableEq V]

/-- The universal divided-power logarithm `∑_{k=1}^{|V|} (-1)^{k-1} (k-1)! Q^{[k]}`
defined over any commutative ring `R`. -/
@[expose]
def dividedPowLog [Fintype V] (Q : MultilinearAlg R V) : MultilinearAlg R V :=
  ∑ k ∈ Finset.Icc 1 (Fintype.card V),
    (((-1 : R) ^ (k - 1)) * ((k - 1).factorial : R)) • dividedPow Q k

/-- The constant term of `dividedPowLog Q` is `0`. -/
@[simp] theorem constantTerm_dividedPowLog [Fintype V] (Q : MultilinearAlg R V) :
    (dividedPowLog Q).coeff ∅ = 0 := by
  rw [dividedPowLog, sum_coeff]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [smul_coeff, dividedPow_coeff_empty Q (Finset.mem_Icc.mp hk).1, mul_zero]

/-- Base change commutes with `dividedPowLog`. -/
theorem map_dividedPowLog [Fintype V] {S : Type*} [CommRing S] (φ : R →+* S)
    (Q : MultilinearAlg R V) :
    map φ (dividedPowLog Q) = dividedPowLog (map φ Q) := by
  simp only [dividedPowLog, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ext T
  simp [map_coeff, smul_coeff, map_mul, map_pow, map_neg, map_one, map_natCast]

/-- Universal integral logarithm identity: over any commutative ring `R`,
`Γ(dividedPowLog Q) = 1 + Q` for every `Q` in the maximal ideal of `A_R(V)`. -/
theorem gamma_dividedPowLog [Fintype V] {Q : MultilinearAlg R V} (hQ : Q.coeff ∅ = 0) :
    gamma (dividedPowLog Q) = 1 + Q := by
  let Pℤ := MvPolynomial (Finset V) ℤ
  let Pℚ := MvPolynomial (Finset V) ℚ
  let U : MultilinearAlg Pℤ V := ⟨fun S ↦ if S = ∅ then 0 else MvPolynomial.X S⟩
  let ι : Pℤ →+* Pℚ := MvPolynomial.map (Int.castRingHom ℚ)
  let Uℚ : MultilinearAlg Pℚ V := map ι U
  have hUℚ0 : Uℚ.coeff ∅ = 0 := by
    simp [Uℚ, U]
  let : Algebra ℚ (MultilinearAlg Pℚ V) :=
    ((algebraMap Pℚ (MultilinearAlg Pℚ V)).comp (algebraMap ℚ Pℚ)).toAlgebra
  have hdiv : ∀ (q : MultilinearAlg Pℚ V), q.coeff ∅ = 0 → ∀ k : ℕ,
      dividedPow q k = algebraMap ℚ (MultilinearAlg Pℚ V) (k.factorial : ℚ)⁻¹ * q ^ k := by
    intro q hq k
    have hfac := factorial_nsmul_dividedPow hq k
    have hne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    calc dividedPow q k
        = algebraMap ℚ (MultilinearAlg Pℚ V) ((k.factorial : ℚ)⁻¹ * (k.factorial : ℚ)) *
            dividedPow q k := by
            rw [inv_mul_cancel₀ hne, map_one, one_mul]
      _ = algebraMap ℚ (MultilinearAlg Pℚ V) (k.factorial : ℚ)⁻¹ *
            (algebraMap ℚ (MultilinearAlg Pℚ V) (k.factorial : ℚ) * dividedPow q k) := by
            rw [map_mul, mul_assoc]
      _ = algebraMap ℚ (MultilinearAlg Pℚ V) (k.factorial : ℚ)⁻¹ *
            (k.factorial • dividedPow q k) := by
            rw [map_natCast, nsmul_eq_mul]
      _ = algebraMap ℚ (MultilinearAlg Pℚ V) (k.factorial : ℚ)⁻¹ * q ^ k := by
            rw [hfac]
  have hgamma : gamma (dividedPowLog Uℚ) =
      Polynomial.aeval (dividedPowLog Uℚ) (truncExpPoly (Fintype.card V)) := by
    rw [gamma_eq_sum_dividedPow, truncExpPoly_def, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    exact hdiv (dividedPowLog Uℚ) (constantTerm_dividedPowLog Uℚ) k
  have hlog : dividedPowLog Uℚ = Polynomial.aeval Uℚ (truncLogPoly (Fintype.card V)) := by
    rw [dividedPowLog, truncLogPoly_def, map_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, hdiv Uℚ hUℚ0 k, Algebra.smul_def]
    have hcast :
        algebraMap Pℚ (MultilinearAlg Pℚ V)
          (((-1 : Pℚ) ^ (k - 1)) * ((k - 1).factorial : Pℚ)) =
        algebraMap ℚ (MultilinearAlg Pℚ V)
          (((-1 : ℚ) ^ (k - 1)) * ((k - 1).factorial : ℚ)) := by
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
    rw [hcast, ← mul_assoc, ← map_mul]
    congr 2
    have hfac : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
      cases k with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    have hne : ((k - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfac, mul_inv, mul_comm ((k : ℚ)⁻¹), ← mul_assoc, mul_assoc ((-1 : ℚ) ^ (k - 1)),
      mul_inv_cancel₀ hne, mul_one]
  have hUℚ : gamma (dividedPowLog Uℚ) = 1 + Uℚ := by
    rw [hgamma, hlog]
    exact aeval_truncExpPoly_truncLogPoly_of_nilpotent
      (pow_eq_zero_of_card_lt hUℚ0 (Nat.lt_succ_self _))
  have hmap : map ι (gamma (dividedPowLog U)) = map ι (1 + U) := by
    rw [map_gamma, map_dividedPowLog, map_add, map_one]
    exact hUℚ
  have hU : gamma (dividedPowLog U) = 1 + U := by
    apply MultilinearAlg.ext
    funext S
    have hS := congr_arg (fun f ↦ f.coeff S) hmap
    simp only [map_coeff] at hS
    exact MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective hS
  let ev : Pℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) Q.coeff
  have hUQ : map ev U = Q := by
    apply MultilinearAlg.ext
    funext S
    rw [map_coeff]
    change ev (if S = ∅ then 0 else MvPolynomial.X S) = Q.coeff S
    by_cases hS : S = ∅
    · subst hS; simp [hQ]
    · rw [ite_eq_right hS]
      exact MvPolynomial.eval₂Hom_X' (Int.castRingHom R) Q.coeff S
  have hfinal := congr_arg (map ev) hU
  simpa only [map_gamma, map_dividedPowLog, map_add, map_one, hUQ] using hfinal

/-- The characteristic-`p` truncated divided-power logarithm
`R_Q = ∑_{k=1}^p (-1)^{k-1} (k-1)! Q^{[k]}`. -/
@[expose]
def charPLog (p : ℕ) (Q : MultilinearAlg R V) : MultilinearAlg R V :=
  ∑ k ∈ Finset.Icc 1 p,
    (((-1 : R) ^ (k - 1)) * ((k - 1).factorial : R)) • dividedPow Q k

/-- The constant term of `charPLog p Q` is `0`. -/
@[simp] theorem constantTerm_charPLog (p : ℕ) (Q : MultilinearAlg R V) :
    (charPLog p Q).coeff ∅ = 0 := by
  rw [charPLog, sum_coeff]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [smul_coeff, dividedPow_coeff_empty Q (Finset.mem_Icc.mp hk).1, mul_zero]

/-- Degree bound for the characteristic-`p` truncated logarithm: `deg (charPLog p Q) ≤ p * deg Q`.
-/
theorem deg_charPLog_le [Fintype V] (p : ℕ) (Q : MultilinearAlg R V) :
    deg (charPLog p Q) ≤ p * deg Q := by
  refine deg_sum_le _ _ fun k hk ↦ ?_
  calc deg _ ≤ deg (dividedPow Q k) := deg_smul_le _ _
    _ ≤ k * deg Q := deg_dividedPow_le Q k
    _ ≤ p * deg Q := Nat.mul_le_mul_right _ (Finset.mem_Icc.mp hk).2

/-- Over a field `K` of prime characteristic `p`, `charPLog p Q = dividedPowLog Q`. -/
theorem charPLog_eq_dividedPowLog [Fintype V] {K : Type*} [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (Q : MultilinearAlg K V) :
    charPLog p Q = dividedPowLog Q := by
  unfold charPLog dividedPowLog
  have h1 :
      ∑ k ∈ Finset.Icc 1 p,
          (((-1 : K) ^ (k - 1)) * ((k - 1).factorial : K)) • dividedPow Q k =
        ∑ k ∈ Finset.Icc 1 (max p (Fintype.card V)),
          (((-1 : K) ^ (k - 1)) * ((k - 1).factorial : K)) • dividedPow Q k := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_left _ _)) fun k hk hkp ↦ ?_
    simp only [Finset.mem_Icc, not_and, not_le] at hk hkp
    have hlt : p < k := hkp hk.1
    have hpk : p ≤ k - 1 := by omega
    have hdvd : p ∣ (k - 1).factorial := Nat.dvd_factorial (Fact.out : p.Prime).pos hpk
    have hzero : ((k - 1).factorial : K) = 0 := (CharP.cast_eq_zero_iff K p _).mpr hdvd
    simp [hzero]
  have h2 :
      ∑ k ∈ Finset.Icc 1 (Fintype.card V),
          (((-1 : K) ^ (k - 1)) * ((k - 1).factorial : K)) • dividedPow Q k =
        ∑ k ∈ Finset.Icc 1 (max p (Fintype.card V)),
          (((-1 : K) ^ (k - 1)) * ((k - 1).factorial : K)) • dividedPow Q k := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_right _ _)) fun k hk hkv ↦ ?_
    simp only [Finset.mem_Icc, not_and, not_le] at hk hkv
    have hlt : Fintype.card V < k := hkv hk.1
    rw [dividedPow_eq_zero_of_card_lt Q hlt, smul_zero]
  rw [h1, h2]

/-- Characteristic-`p` degree-bounded logarithm: over a field `K` of prime characteristic `p`,
every `1 + Q` with `Q ∈ maximalIdeal K V` admits a logarithm `R_Q ∈ maximalIdeal K V`
satisfying `1 + Q = Γ(R_Q)` and `deg(R_Q) ≤ p * deg(Q)`. -/
theorem exists_charP_truncatedExp_log [Fintype V] {K : Type*} [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p]
    {Q : MultilinearAlg K V} (hQ : Q ∈ maximalIdeal K V) :
    ∃ R ∈ maximalIdeal K V, 1 + Q = gamma R ∧ deg R ≤ p * deg Q := by
  refine ⟨charPLog p Q, constantTerm_charPLog p Q, ?_, deg_charPLog_le p Q⟩
  rw [charPLog_eq_dividedPowLog p Q, gamma_dividedPowLog hQ]

end CharPLog

/-! ### Euler Derivations `E_i` and Subset Operators `E_S` -/

section EulerDeriv

variable {R : Type*} {V : Type*} [CommRing R] [DecidableEq V]

/-- The underlying map of the `i`-th Euler derivation `E_i = x_i ∂/∂x_i` on `A_R(V)`. -/
@[expose]
def eulerDerivFun (i : V) (f : MultilinearAlg R V) : MultilinearAlg R V :=
  ⟨fun S ↦ if i ∈ S then f.coeff S else 0⟩

/-- The `S`-coefficient of `eulerDerivFun i f` is `f.coeff S` if `i ∈ S` and `0` otherwise. -/
@[simp] theorem eulerDerivFun_coeff (i : V) (f : MultilinearAlg R V) (S : Finset V) :
    (eulerDerivFun i f).coeff S = if i ∈ S then f.coeff S else 0 := rfl

/-- Leibniz rule for `eulerDerivFun i`. -/
theorem eulerDerivFun_leibniz (i : V) (f g : MultilinearAlg R V) :
    eulerDerivFun i (f * g) = f * eulerDerivFun i g + eulerDerivFun i f * g := by
  ext S
  simp only [eulerDerivFun_coeff, add_coeff, mul_coeff, ← Finset.sum_add_distrib]
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi]
    refine Finset.sum_congr rfl fun T _hT ↦ ?_
    by_cases hiT : i ∈ T
    · simp [hiT]
    · have hiST : i ∈ S \ T := Finset.mem_sdiff.mpr ⟨hi, hiT⟩
      simp [hiT, hiST]
  · rw [ite_eq_right hi]
    refine (Finset.sum_eq_zero fun T hT ↦ ?_).symm
    have hiT : i ∉ T := fun h ↦ hi (Finset.mem_powerset.mp hT h)
    have hiST : i ∉ S \ T := fun h ↦ hi (Finset.mem_sdiff.mp h).1
    simp [hiT, hiST]

/-- The `i`-th Euler derivation `E_i : Derivation R (MultilinearAlg R V) (MultilinearAlg R V)`. -/
@[expose]
def eulerDeriv (i : V) : Derivation R (MultilinearAlg R V) (MultilinearAlg R V) where
  toFun := eulerDerivFun i
  map_add' f g := by ext S; simp only [eulerDerivFun_coeff, add_coeff]; split_ifs <;> simp
  map_smul' c f := by
    ext S; simp only [eulerDerivFun_coeff, smul_coeff, RingHom.id_apply]; split_ifs <;> simp
  map_one_eq_zero' := by
    change eulerDerivFun i 1 = 0
    ext S
    simp only [eulerDerivFun_coeff, one_coeff, zero_coeff]
    split_ifs with h1 h2 <;> simp_all
  leibniz' f g := by
    change eulerDerivFun i (f * g) = f * eulerDerivFun i g + g * eulerDerivFun i f
    rw [eulerDerivFun_leibniz, mul_comm (eulerDerivFun i f) g]

/-- The `S`-coefficient of `eulerDeriv i f` is `f.coeff S` if `i ∈ S` and `0` otherwise. -/
@[simp] theorem eulerDeriv_coeff (i : V) (f : MultilinearAlg R V) (S : Finset V) :
    (eulerDeriv (R := R) i f).coeff S = if i ∈ S then f.coeff S else 0 := rfl

/-- Coordinate Euler derivations commute: `E_i (E_j f) = E_j (E_i f)`. -/
theorem eulerDeriv_comm (i j : V) (f : MultilinearAlg R V) :
    eulerDeriv i (eulerDeriv j f) = eulerDeriv j (eulerDeriv i f) := by
  ext S; simp only [eulerDeriv_coeff]; split_ifs <;> rfl

/-- Each coordinate Euler derivation is idempotent: `E_i (E_i f) = E_i f`. -/
@[simp] theorem eulerDeriv_idem (i : V) (f : MultilinearAlg R V) :
    eulerDeriv i (eulerDeriv i f) = eulerDeriv i f := by
  ext S; simp only [eulerDeriv_coeff]; split_ifs <;> rfl

/-- Euler derivations do not increase degree: `deg (eulerDeriv i f) ≤ deg f`. -/
theorem deg_eulerDeriv_le [Fintype V] (i : V) (f : MultilinearAlg R V) :
    deg (eulerDeriv i f) ≤ deg f := by
  rw [deg_le_iff]
  intro S hS
  rw [eulerDeriv_coeff, coeff_eq_zero_of_deg_lt hS]
  simp

/-- Fundamental identity for Euler derivations on the truncated exponential:
`E_i(Γ(f)) = E_i(f) * Γ(f)`. -/
theorem eulerDeriv_gamma [Fintype V] (i : V) (f : MultilinearAlg R V) :
    eulerDeriv i (gamma f) = eulerDeriv i f * gamma f := by
  have hfactor : ∀ S : Finset V, S ≠ ∅ →
      eulerDeriv i (1 + monomial S (f.coeff S)) =
        eulerDeriv i (monomial S (f.coeff S)) * (1 + monomial S (f.coeff S)) := by
    intro S hS
    rw [map_add, Derivation.map_one_eq_zero, zero_add, mul_add, mul_one]
    suffices eulerDeriv i (monomial S (f.coeff S)) * monomial S (f.coeff S) = 0 by
      rw [this, add_zero]
    by_cases hi : i ∈ S
    · have he : eulerDeriv i (monomial S (f.coeff S)) = monomial S (f.coeff S) := by
        ext T
        simp only [eulerDeriv_coeff, monomial_coeff]
        split_ifs with h1 h2 <;> simp_all
      rw [he, monomial_sq_of_nonempty (Finset.nonempty_iff_ne_empty.mpr hS)]
    · have he : eulerDeriv i (monomial S (f.coeff S)) = 0 := by
        ext T
        simp only [eulerDeriv_coeff, monomial_coeff, zero_coeff]
        split_ifs with h1 h2 <;> simp_all
      rw [he, zero_mul]
  have hprod : ∀ s : Finset (Finset V), (∀ S ∈ s, S ≠ ∅) →
      eulerDeriv i (∏ S ∈ s, (1 + monomial S (f.coeff S))) =
        (∑ S ∈ s, eulerDeriv i (monomial S (f.coeff S))) *
          ∏ S ∈ s, (1 + monomial S (f.coeff S)) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz,
        ih (fun S hS ↦ hs S (Finset.mem_insert_of_mem hS)),
        hfactor a (hs a (Finset.mem_insert_self a s))]
      simp only [smul_eq_mul]
      ring
  rw [gamma, hprod]
  · congr 1
    ext T
    simp only [sum_coeff, eulerDeriv_coeff, monomial_coeff]
    by_cases hi : i ∈ T
    · simp only [hi, ↓reduceIte]
      rw [Finset.sum_eq_single T]
      · simp
      · intro S _ hST
        simp [Ne.symm hST]
      · intro hT
        exfalso
        apply hT
        have hTne : T ≠ ∅ := Finset.ne_empty_of_mem hi
        simp [hTne]
    · simp only [hi, ↓reduceIte]
      refine Finset.sum_eq_zero fun S _ ↦ ?_
      by_cases hTS : T = S
      · subst hTS
        simp
      · simp
  · intro S hS
    simp_all

/-- The subset Euler operator `E_S = ∏_{i ∈ S} E_i` on `A_R(V)`. -/
@[expose]
def eulerSubset (S : Finset V) (f : MultilinearAlg R V) : MultilinearAlg R V :=
  ⟨fun T ↦ if S ⊆ T then f.coeff T else 0⟩

/-- The `T`-coefficient of `eulerSubset S f` is `f.coeff T` if `S ⊆ T` and `0` otherwise. -/
@[simp] theorem eulerSubset_coeff (S : Finset V) (f : MultilinearAlg R V) (T : Finset V) :
    (eulerSubset S f).coeff T = if S ⊆ T then f.coeff T else 0 := rfl

/-- The empty subset Euler operator is the identity: `eulerSubset ∅ f = f`. -/
@[simp] theorem eulerSubset_empty (f : MultilinearAlg R V) : eulerSubset ∅ f = f := by
  ext T; simp

/-- Inductive step for subset Euler operators:
`eulerSubset (insert i S) f = eulerDeriv i (eulerSubset S f)`. -/
theorem eulerSubset_insert (i : V) (S : Finset V) (f : MultilinearAlg R V) :
    eulerSubset (insert i S) f = eulerDeriv i (eulerSubset S f) := by
  ext T
  simp only [eulerSubset_coeff, eulerDeriv_coeff, Finset.insert_subset_iff]
  split_ifs <;> tauto

/-- Degree-bounded product formula for subset Euler derivations of `Γ(f)`:
for every `S : Finset V`, there exists `H : A_R(V)` with `E_S(Γ(f)) = H * Γ(f)`
and `deg(H) ≤ deg(f) * |S|`. -/
theorem exists_eulerSubset_gamma_eq_mul_gamma [Fintype V] (S : Finset V)
    (f : MultilinearAlg R V) :
    ∃ H : MultilinearAlg R V,
      eulerSubset S (gamma f) = H * gamma f ∧ deg H ≤ deg f * S.card := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1, ?_, ?_⟩
    · rw [eulerSubset_empty, one_mul]
    · rw [Finset.card_empty, mul_zero, deg_le_iff]
      intro T hT
      simp only [one_coeff, ite_eq_right_iff]
      intro h
      subst h
      simp at hT
  | @insert i S hi ih =>
    rcases ih with ⟨H, hH, hdeg⟩
    refine ⟨H * eulerDeriv i f + eulerDeriv i H, ?_, ?_⟩
    · rw [eulerSubset_insert, hH]
      have hleib :
          eulerDeriv i (H * gamma f) = H * eulerDeriv i (gamma f) + eulerDeriv i H * gamma f :=
        eulerDerivFun_leibniz i H (gamma f)
      rw [hleib, eulerDeriv_gamma]
      ring
    · rw [Finset.card_insert_of_notMem hi, deg_le_iff]
      intro T hT
      rw [add_coeff]
      have h1 : (H * eulerDeriv i f).coeff T = 0 := by
        rw [mul_coeff]
        refine Finset.sum_eq_zero fun U hU ↦ ?_
        have hsub : U ⊆ T := Finset.mem_powerset.mp hU
        have hcard : (T \ U).card + U.card = T.card := Finset.card_sdiff_add_card_eq_card hsub
        by_cases hU' : deg f * S.card < U.card
        · have hHU : H.coeff U = 0 := coeff_eq_zero_of_deg_lt (lt_of_le_of_lt hdeg hU')
          rw [hHU, zero_mul]
        · have hTU' : deg f < (T \ U).card := by
            have : deg f * (S.card + 1) = deg f * S.card + deg f := by ring
            omega
          have hEf : (eulerDeriv i f).coeff (T \ U) = 0 :=
            coeff_eq_zero_of_deg_lt (lt_of_le_of_lt (deg_eulerDeriv_le i f) hTU')
          rw [hEf, mul_zero]
      have h2 : (eulerDeriv i H).coeff T = 0 := by
        refine coeff_eq_zero_of_deg_lt ?_
        have hle : deg (eulerDeriv i H) ≤ deg f * (S.card + 1) :=
          le_trans (deg_eulerDeriv_le i H) (le_trans hdeg (Nat.mul_le_mul_left _ (Nat.le_succ _)))
        exact lt_of_le_of_lt hle hT
      rw [h1, h2, add_zero]

end EulerDeriv

end MultilinearAlg

end PaperLib
