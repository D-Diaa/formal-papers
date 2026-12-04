module

public import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RepresentationTheory.Basic

import PaperLib.GroupTheory.FiniteAbelian.SubgroupDuality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.LinearAlgebra.Complex.Conjugation
import TauCeti.RepresentationTheory.BaseChange
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Invariant-Factor Divisibility and Minimal Faithful Representations of Finite Abelian Groups

This module establishes invariant-factor divisibility under surjective and injective homomorphisms
of finite abelian groups (Jacobson's Exercise 3.9.4) and determines the sharp minimal faithful
complex and real representation dimensions of finite commutative groups.

## Main declarations

- **Invariant-factor divisibility under homomorphisms and subgroups**:
  - `PaperLib.AddCommGroup.invariantFactors_dvd_of_surjective`,
    `PaperLib.AddCommGroup.invariantFactors_length_le_of_surjective`,
    `PaperLib.AddCommGroup.invariantFactors_dvd_of_injective`,
    `PaperLib.AddCommGroup.invariantFactors_length_le_of_injective`: if $f : M \to_+ M'$ is
    surjective or $f : B \to_+ A$ is injective between finite additive abelian groups, the
    invariant-factor chain of the quotient/subgroup is at most as long as that of the ambient group
    and divides it tail-aligned from the largest invariant factor down.
  - `PaperLib.CommGroup.invariantFactors_dvd_of_surjective`,
    `PaperLib.CommGroup.invariantFactors_length_le_of_surjective`,
    `PaperLib.CommGroup.invariantFactors_dvd_of_injective`,
    `PaperLib.CommGroup.invariantFactors_length_le_of_injective`: multiplicative counterparts.
- **Invariant-factor counts and minimal faithful complex and real dimensions**:
  - `PaperLib.CommGroup.twoCount`, `PaperLib.CommGroup.twoCount_def`,
    `PaperLib.CommGroup.twoCount_le_length`,
    `PaperLib.CommGroup.twoCount_eq_zero_of_subsingleton`,
    `PaperLib.CommGroup.gtTwoCount`, `PaperLib.CommGroup.gtTwoCount_def`,
    `PaperLib.CommGroup.twoCount_add_gtTwoCount`,
    `PaperLib.CommGroup.gtTwoCount_eq_zero_of_subsingleton`: counts of invariant factors equal to
    $2$ and strictly greater than $2$ in `CommGroup.invariantFactors A`.
  - `PaperLib.Representation.exists_faithful_complex_rep_commGroup`,
    `PaperLib.Representation.exists_faithful_complex_rep_commGroup_ulift`,
    `PaperLib.Representation.length_invariantFactors_le_finrank_of_faithful_complex`: every finite
    commutative group $A$ admits a faithful complex representation of dimension
    `PaperLib.CommGroup.twoCount A + PaperLib.CommGroup.gtTwoCount A` (the invariant-factor
    length), and every faithful finite-dimensional complex representation of $A$ has dimension at
    least this bound.
  - `PaperLib.Representation.exists_faithful_real_rep_commGroup`,
    `PaperLib.Representation.exists_faithful_real_rep_commGroup_ulift`,
    `PaperLib.Representation.real_faithful_rep_piece_bounds`,
    `PaperLib.Representation.twoCount_add_two_mul_gtTwoCount_le_finrank`: every finite commutative
    group $A$ admits a faithful real representation of dimension
    `PaperLib.CommGroup.twoCount A + 2 * PaperLib.CommGroup.gtTwoCount A`, and every faithful
    finite-dimensional real representation of $A$ decomposes into $p$ one-dimensional and $q$
    two-dimensional pieces with
    `PaperLib.CommGroup.twoCount A + PaperLib.CommGroup.gtTwoCount A ≤ p + q` and
    `PaperLib.CommGroup.gtTwoCount A ≤ q`, forcing
    `PaperLib.CommGroup.twoCount A + 2 * PaperLib.CommGroup.gtTwoCount A ≤ Module.finrank ℝ V`.
- **Concrete benchmark evaluations**:
  - `PaperLib.CommGroup.twoCount_zmod_two`, `PaperLib.CommGroup.gtTwoCount_zmod_two`,
    `PaperLib.CommGroup.twoCount_zmod_four`, `PaperLib.CommGroup.gtTwoCount_zmod_four`,
    `PaperLib.CommGroup.twoCount_zmod_two_prod_zmod_four`,
    `PaperLib.CommGroup.gtTwoCount_zmod_two_prod_zmod_four`,
    `PaperLib.Representation.finrank_faithful_complex_zmod_two_prod_zmod_four`,
    `PaperLib.Representation.finrank_faithful_real_zmod_two_prod_zmod_four`.
-/

public section

open scoped TensorProduct

/-! ### 1. Invariant-Factor Divisibility under Surjective and Injective Homomorphisms -/

namespace PaperLib.AddCommGroup

open _root_.AddCommGroup

private lemma card_ker_nsmul_mul_card_range_nsmul (X : Type*) [AddCommGroup X]
    (n : ℕ) :
    Nat.card (nsmulAddMonoidHom (α := X) n).ker *
      Nat.card (nsmulAddMonoidHom (α := X) n).range = Nat.card X := by
  rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange
    (nsmulAddMonoidHom (α := X) n)).toEquiv, ← AddSubgroup.index_eq_card]
  exact AddSubgroup.card_mul_index _

private lemma gcd_prime_pow_succ {p : ℕ} (hp : p.Prime) (e n : ℕ) :
    Nat.gcd (p ^ (e + 1)) n = Nat.gcd (p ^ e) n * (if p ^ (e + 1) ∣ n then p else 1) := by
  split_ifs with hdvd
  · rw [Nat.gcd_eq_left hdvd, Nat.gcd_eq_left ((pow_dvd_pow p (Nat.le_succ e)).trans hdvd),
      pow_succ]
  · rw [mul_one]
    refine Nat.dvd_antisymm ?_
      (Nat.dvd_gcd ((Nat.gcd_dvd_left (p ^ e) n).trans (pow_dvd_pow p (Nat.le_succ e)))
        (Nat.gcd_dvd_right (p ^ e) n))
    obtain ⟨k, hk_le, hgcd⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p ^ (e + 1)) n)
    have hk_ne : k ≠ e + 1 := fun h ↦ hdvd (h ▸ hgcd ▸ Nat.gcd_dvd_right (p ^ (e + 1)) n)
    have hk_le_e : k ≤ e := Nat.lt_succ_iff.mp (lt_of_le_of_ne hk_le hk_ne)
    exact Nat.dvd_gcd (hgcd ▸ pow_dvd_pow p hk_le_e) (Nat.gcd_dvd_right (p ^ (e + 1)) n)

private noncomputable def primePowCount (X : Type*) [AddCommGroup X] [Finite X] (p e : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin (invariantFactors X).length ↦
    p ^ (e + 1) ∣ (invariantFactors X)[i]).card

private lemma card_ker_nsmul_prime_pow_succ (X : Type*) [AddCommGroup X] [Finite X]
    {p : ℕ} (hp : p.Prime) (e : ℕ) :
    Nat.card (nsmulAddMonoidHom (α := X) (p ^ (e + 1))).ker =
      Nat.card (nsmulAddMonoidHom (α := X) (p ^ e)).ker * p ^ primePowCount X p e := by
  rw [← prod_gcd_invariantFactors_eq_card_ker_nsmul X (pow_pos hp.pos (e + 1)),
    ← prod_gcd_invariantFactors_eq_card_ker_nsmul X (pow_pos hp.pos e)]
  simp_rw [gcd_prime_pow_succ hp e, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rfl

private def mulPrimeMap (X : Type*) [AddCommGroup X] (p e : ℕ) :
    (nsmulAddMonoidHom (α := X) (p ^ e)).range →+
      (nsmulAddMonoidHom (α := X) (p ^ (e + 1))).range where
  toFun x := ⟨p • x.1, by
    obtain ⟨y, hy⟩ := x.2
    refine ⟨y, ?_⟩
    change p ^ (e + 1) • y = p • x.1
    rw [← hy, nsmulAddMonoidHom_apply, pow_succ', mul_smul]⟩
  map_zero' := Subtype.ext (smul_zero p)
  map_add' _ _ := Subtype.ext (smul_add p _ _)

private lemma mulPrimeMap_surjective (X : Type*) [AddCommGroup X] (p e : ℕ) :
    Function.Surjective (mulPrimeMap X p e) := by
  rintro ⟨z, y, rfl⟩
  refine ⟨⟨p ^ e • y, ⟨y, rfl⟩⟩, Subtype.ext ?_⟩
  change p • (p ^ e • y) = p ^ (e + 1) • y
  rw [← mul_smul, ← pow_succ']

private lemma ker_mulPrimeMap_eq (X : Type*) [AddCommGroup X] (p e : ℕ) :
    (mulPrimeMap X p e).ker =
      (nsmulAddMonoidHom (α := (nsmulAddMonoidHom (α := X) (p ^ e)).range) p).ker := by
  ext x
  simp [mulPrimeMap, Subtype.ext_iff]

private lemma card_quotient_nsmul_range_prime_pow (X : Type*) [AddCommGroup X] [Finite X]
    {p : ℕ} (hp : p.Prime) (e : ℕ) :
    Nat.card ((nsmulAddMonoidHom (α := X) (p ^ e)).range ⧸
      (nsmulAddMonoidHom (α := (nsmulAddMonoidHom (α := X) (p ^ e)).range) p).range) =
      p ^ primePowCount X p e := by
  let R₀ := (nsmulAddMonoidHom (α := X) (p ^ e)).range
  let R₁ := (nsmulAddMonoidHom (α := X) (p ^ (e + 1))).range
  let φ := nsmulAddMonoidHom (α := R₀) p
  have h1 : Nat.card (nsmulAddMonoidHom (α := X) (p ^ e)).ker * Nat.card R₀ =
      Nat.card (nsmulAddMonoidHom (α := X) (p ^ (e + 1))).ker * Nat.card R₁ := by
    rw [card_ker_nsmul_mul_card_range_nsmul X (p ^ e),
      card_ker_nsmul_mul_card_range_nsmul X (p ^ (e + 1))]
  rw [card_ker_nsmul_prime_pow_succ X hp e, mul_assoc] at h1
  have hker_pos : 0 < Nat.card (nsmulAddMonoidHom (α := X) (p ^ e)).ker := Nat.card_pos
  have hR₀ : Nat.card R₀ = p ^ primePowCount X p e * Nat.card R₁ :=
    Nat.mul_left_cancel hker_pos h1
  have hψ : Nat.card (mulPrimeMap X p e).ker * Nat.card R₁ = Nat.card R₀ := by
    rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective
      (mulPrimeMap X p e) (mulPrimeMap_surjective X p e)).toEquiv,
      ← AddSubgroup.index_eq_card]
    exact AddSubgroup.card_mul_index _
  have hR₁_pos : 0 < Nat.card R₁ := Nat.card_pos
  have hker_eq : Nat.card φ.ker = p ^ primePowCount X p e := by
    rw [← ker_mulPrimeMap_eq X p e]
    exact Nat.mul_right_cancel hR₁_pos (hψ.trans hR₀)
  have hφ : Nat.card φ.range * Nat.card (R₀ ⧸ φ.range) = Nat.card φ.range * Nat.card φ.ker := by
    rw [← AddSubgroup.index_eq_card, AddSubgroup.card_mul_index,
      ← card_ker_nsmul_mul_card_range_nsmul R₀ p, mul_comm]
  have hφ_pos : 0 < Nat.card φ.range := Nat.card_pos
  exact (Nat.mul_left_cancel hφ_pos hφ).trans hker_eq

private def restrictNsmulRange {M M' : Type*} [AddCommGroup M] [AddCommGroup M']
    (f : M →+ M') (n : ℕ) :
    (nsmulAddMonoidHom (α := M) n).range →+ (nsmulAddMonoidHom (α := M') n).range where
  toFun x := ⟨f x.1, by
    obtain ⟨y, hy⟩ := x.2
    exact ⟨f y, by change n • f y = f x.1; rw [← map_nsmul, ← hy, nsmulAddMonoidHom_apply]⟩⟩
  map_zero' := Subtype.ext (map_zero f)
  map_add' _ _ := Subtype.ext (map_add f _ _)

private lemma restrictNsmulRange_surjective {M M' : Type*} [AddCommGroup M] [AddCommGroup M']
    {f : M →+ M'} (hf : Function.Surjective f) (n : ℕ) :
    Function.Surjective (restrictNsmulRange f n) := by
  rintro ⟨z, y', rfl⟩
  obtain ⟨y, rfl⟩ := hf y'
  exact ⟨⟨n • y, ⟨y, rfl⟩⟩, Subtype.ext (by simp [restrictNsmulRange])⟩

private lemma card_quotient_nsmul_le_of_surjective {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Finite A] (g : A →+ B) (hg : Function.Surjective g) (p : ℕ) :
    Nat.card (B ⧸ (nsmulAddMonoidHom (α := B) p).range) ≤
      Nat.card (A ⧸ (nsmulAddMonoidHom (α := A) p).range) := by
  have hle : (nsmulAddMonoidHom (α := A) p).range ≤
      (nsmulAddMonoidHom (α := B) p).range.comap g := by
    rintro a ⟨x, rfl⟩
    exact ⟨g x, by simp⟩
  let q : A ⧸ (nsmulAddMonoidHom (α := A) p).range →+
      B ⧸ (nsmulAddMonoidHom (α := B) p).range :=
    QuotientAddGroup.map _ _ g hle
  have hq : Function.Surjective q := by
    intro ybar
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective _ ybar
    obtain ⟨a, rfl⟩ := hg b
    exact ⟨QuotientAddGroup.mk' _ a, rfl⟩
  exact Nat.card_le_card_of_surjective q hq

private lemma primePowCount_le_of_surjective {M M' : Type*} [AddCommGroup M] [AddCommGroup M']
    [Finite M] [Finite M'] {f : M →+ M'} (hf : Function.Surjective f)
    {p : ℕ} (hp : p.Prime) (e : ℕ) :
    primePowCount M' p e ≤ primePowCount M p e := by
  rw [← Nat.pow_le_pow_iff_right hp.one_lt,
    ← card_quotient_nsmul_range_prime_pow M' hp e,
    ← card_quotient_nsmul_range_prime_pow M hp e]
  exact card_quotient_nsmul_le_of_surjective
    (restrictNsmulRange f (p ^ e)) (restrictNsmulRange_surjective hf (p ^ e)) p

/-- **Invariant-factor divisibility under surjective homomorphisms**: if $f : M \to_+ M'$ is a
surjective homomorphism between finite additive abelian groups with invariant-factor chains
$d = [d_0, \dots, d_{s-1}]$ of $M$ and $d' = [d'_0, \dots, d'_{t-1}]$ of $M'$, then $t \le s$
and $d'_{t - 1 - k} \mid d_{s - 1 - k}$ for every $k < t$. -/
theorem invariantFactors_dvd_of_surjective {M M' : Type*} [AddCommGroup M] [AddCommGroup M']
    [Finite M] [Finite M'] (f : M →+ M') (hf : Function.Surjective f) :
    ∃ hlen : (invariantFactors M').length ≤ (invariantFactors M).length,
      ∀ (k : ℕ) (hk : k < (invariantFactors M').length),
        (invariantFactors M')[(invariantFactors M').length - 1 - k] ∣
          (invariantFactors M)[(invariantFactors M).length - 1 - k]'(by omega) := by
  let d := invariantFactors M
  let d' := invariantFactors M'
  have hd : IsInvariantFactorChain d := isInvariantFactorChain_invariantFactors M
  have hd' : IsInvariantFactorChain d' := isInvariantFactorChain_invariantFactors M'
  have hlen : d'.length ≤ d.length := by
    by_cases ht : d'.length = 0
    · simp [ht]
    · have ht_pos : 0 < d'.length := Nat.pos_of_ne_zero ht
      let p := Nat.minFac d'[0]
      have hp : p.Prime := Nat.minFac_prime (ne_of_gt (hd'.one_lt (List.getElem_mem ht_pos)))
      have hp0 : p ∣ d'[0] := Nat.minFac_dvd d'[0]
      have hcnt' : primePowCount M' p 0 = d'.length := by
        have huniv : (Finset.univ.filter fun j : Fin d'.length ↦ p ^ (0 + 1) ∣ d'[j]) =
            Finset.univ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, zero_add, pow_one]
          exact iff_true_intro (dvd_trans hp0
            (hd'.dvd_of_le (i := ⟨0, ht_pos⟩) (j := j) (Fin.mk_le_mk.mpr (Nat.zero_le _))))
        rw [primePowCount, huniv, Finset.card_univ, Fintype.card_fin]
      have hcnt : primePowCount M p 0 ≤ (invariantFactors M).length :=
        (Finset.card_filter_le _ _).trans (by simp)
      exact hcnt'.symm.trans_le ((primePowCount_le_of_surjective hf hp 0).trans hcnt)
  refine ⟨hlen, fun k hk ↦ ?_⟩
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p m hp hm
  rcases m with _ | e
  · simp
  · have hk_le' : k + 1 ≤ primePowCount M' p e := by
      let t := (invariantFactors M').length
      have ht_eq : t = d'.length := rfl
      have _hk_t : k < t := hk
      let ι : Fin (k + 1) → Fin (invariantFactors M').length :=
        fun i ↦ ⟨t - 1 - k + i.1, by omega⟩
      have hι_inj : Function.Injective ι := fun i₁ i₂ h ↦
        Fin.ext (by have := Fin.mk.inj h; omega)
      have hι_mem : ∀ i ∈ (Finset.univ : Finset (Fin (k + 1))),
          ι i ∈ Finset.univ.filter (fun j : Fin (invariantFactors M').length ↦
            p ^ (e + 1) ∣ (invariantFactors M')[j]) := fun i _ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact dvd_trans hm
          (hd'.dvd_of_le (i := ⟨t - 1 - k, by omega⟩) (j := ι i)
            (Fin.mk_le_mk.mpr (Nat.le_add_right (t - 1 - k) i.1)))
      have hcard := Finset.card_le_card_of_injOn ι hι_mem hι_inj.injOn
      rw [Finset.card_univ, Fintype.card_fin] at hcard
      exact hcard
    have hk_le : k + 1 ≤ primePowCount M p e :=
      hk_le'.trans (primePowCount_le_of_surjective hf hp e)
    by_contra hnot
    let S := Finset.univ.filter (fun i : Fin d.length ↦ p ^ (e + 1) ∣ d[i])
    have hS_ge : ∀ i ∈ S, d.length - k ≤ i.1 := fun i hi ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_contra hlt
      have hle_idx : i ≤ ⟨d.length - 1 - k, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
      exact hnot (dvd_trans hi (hd.dvd_of_le hle_idx))
    let π : S → Fin k := fun i ↦ ⟨i.1.1 - (d.length - k), by
      have h1 := hS_ge i.1 i.2
      have _h2 := i.1.2
      omega⟩
    have hπ_inj : Function.Injective π := fun i₁ i₂ h ↦ by
      have h1 := hS_ge i₁.1 i₁.2
      have h2 := hS_ge i₂.1 i₂.2
      have hmk := Fin.mk.inj h
      exact Subtype.ext (Fin.ext (by omega))
    have hS_le : S.card ≤ k := by
      simpa using Fintype.card_le_of_injective π hπ_inj
    change S.card ≤ k at hS_le
    change k + 1 ≤ S.card at hk_le
    omega

/-- Under a surjective homomorphism $f : M \to_+ M'$ of finite additive abelian groups, the
number of invariant factors of $M'$ is at most that of $M$. -/
theorem invariantFactors_length_le_of_surjective {M M' : Type*} [AddCommGroup M] [AddCommGroup M']
    [Finite M] [Finite M'] (f : M →+ M') (hf : Function.Surjective f) :
    (invariantFactors M').length ≤ (invariantFactors M).length :=
  (invariantFactors_dvd_of_surjective f hf).1

/-- **Invariant-factor divisibility under injective homomorphisms**: if $f : B \to_+ A$ is an
injective homomorphism between finite additive abelian groups with invariant-factor chains
$d' = [d'_0, \dots, d'_{t-1}]$ of $B$ and $d = [d_0, \dots, d_{s-1}]$ of $A$, then $t \le s$
and $d'_{t - 1 - k} \mid d_{s - 1 - k}$ for every $k < t$. -/
theorem invariantFactors_dvd_of_injective {B A : Type*} [AddCommGroup B] [AddCommGroup A]
    [Finite B] [Finite A] (f : B →+ A) (hf : Function.Injective f) :
    ∃ hlen : (invariantFactors B).length ≤ (invariantFactors A).length,
      ∀ (k : ℕ) (hk : k < (invariantFactors B).length),
        (invariantFactors B)[(invariantFactors B).length - 1 - k] ∣
          (invariantFactors A)[(invariantFactors A).length - 1 - k]'(by omega) := by
  let e₁ : B ≃+ f.range :=
    AddEquiv.ofBijective f.rangeRestrict ⟨f.rangeRestrict_injective_iff.mpr hf,
      f.rangeRestrict_surjective⟩
  obtain ⟨K, -, ⟨e₂⟩⟩ := exists_addSubgroup_addEquiv_quotient_and_quotient_addEquiv f.range
  have heq : invariantFactors B = invariantFactors (A ⧸ K) :=
    invariantFactors_congr (e₁.trans e₂.symm)
  obtain ⟨hlen, hdvd⟩ := invariantFactors_dvd_of_surjective (QuotientAddGroup.mk' K)
    (QuotientAddGroup.mk'_surjective K)
  refine ⟨heq ▸ hlen, fun k hk ↦ ?_⟩
  have hk' : k < (invariantFactors (A ⧸ K)).length := heq ▸ hk
  simpa [heq] using hdvd k hk'

/-- Under an injective homomorphism $f : B \to_+ A$ of finite additive abelian groups, the number
of invariant factors of $B$ is at most that of $A$. -/
theorem invariantFactors_length_le_of_injective {B A : Type*} [AddCommGroup B] [AddCommGroup A]
    [Finite B] [Finite A] (f : B →+ A) (hf : Function.Injective f) :
    (invariantFactors B).length ≤ (invariantFactors A).length :=
  (invariantFactors_dvd_of_injective f hf).1

end PaperLib.AddCommGroup

namespace PaperLib.CommGroup

open _root_.CommGroup

/-- **Multiplicative invariant-factor divisibility under surjective homomorphisms**: if
$f : G \to_* G'$ is a surjective homomorphism between finite commutative groups, then the
invariant-factor chain of $G'$ has length at most that of $G$ and divides it tail-aligned. -/
theorem invariantFactors_dvd_of_surjective {G G' : Type*} [CommGroup G] [CommGroup G']
    [Finite G] [Finite G'] (f : G →* G') (hf : Function.Surjective f) :
    ∃ hlen : (invariantFactors G').length ≤ (invariantFactors G).length,
      ∀ (k : ℕ) (hk : k < (invariantFactors G').length),
        (invariantFactors G')[(invariantFactors G').length - 1 - k] ∣
          (invariantFactors G)[(invariantFactors G).length - 1 - k]'(by omega) := by
  simp_rw [invariantFactors_def]
  exact PaperLib.AddCommGroup.invariantFactors_dvd_of_surjective (MonoidHom.toAdditive f) hf

/-- Under a surjective homomorphism $f : G \to_* G'$ of finite commutative groups, the number of
invariant factors of $G'$ is at most that of $G$. -/
theorem invariantFactors_length_le_of_surjective {G G' : Type*} [CommGroup G] [CommGroup G']
    [Finite G] [Finite G'] (f : G →* G') (hf : Function.Surjective f) :
    (invariantFactors G').length ≤ (invariantFactors G).length :=
  (invariantFactors_dvd_of_surjective f hf).1

/-- **Multiplicative invariant-factor divisibility under injective homomorphisms**: if
$f : H \to_* G$ is an injective homomorphism between finite commutative groups, then the
invariant-factor chain of $H$ has length at most that of $G$ and divides it tail-aligned. -/
theorem invariantFactors_dvd_of_injective {H G : Type*} [CommGroup H] [CommGroup G]
    [Finite H] [Finite G] (f : H →* G) (hf : Function.Injective f) :
    ∃ hlen : (invariantFactors H).length ≤ (invariantFactors G).length,
      ∀ (k : ℕ) (hk : k < (invariantFactors H).length),
        (invariantFactors H)[(invariantFactors H).length - 1 - k] ∣
          (invariantFactors G)[(invariantFactors G).length - 1 - k]'(by omega) := by
  simp_rw [invariantFactors_def]
  exact PaperLib.AddCommGroup.invariantFactors_dvd_of_injective (MonoidHom.toAdditive f) hf

/-- Under an injective homomorphism $f : H \to_* G$ of finite commutative groups, the number of
invariant factors of $H$ is at most that of $G$. -/
theorem invariantFactors_length_le_of_injective {H G : Type*} [CommGroup H] [CommGroup G]
    [Finite H] [Finite G] (f : H →* G) (hf : Function.Injective f) :
    (invariantFactors H).length ≤ (invariantFactors G).length :=
  (invariantFactors_dvd_of_injective f hf).1

/-! ### 2. Counts of Invariant Factors Equal to `2` and Strictly Greater Than `2` -/

/-- The number of invariant factors of a finite commutative group $A$ equal to $2$. -/
noncomputable def twoCount (A : Type*) [CommGroup A] [Finite A] : ℕ :=
  (invariantFactors A).count 2

/-- Definitional unfolding of `PaperLib.CommGroup.twoCount`. -/
theorem twoCount_def (A : Type*) [CommGroup A] [Finite A] :
    twoCount A = (invariantFactors A).count 2 := by rfl

/-- The number of invariant factors of a finite commutative group $A$ strictly greater than $2$. -/
noncomputable def gtTwoCount (A : Type*) [CommGroup A] [Finite A] : ℕ :=
  (invariantFactors A).length - twoCount A

/-- Definitional unfolding of `PaperLib.CommGroup.gtTwoCount`. -/
theorem gtTwoCount_def (A : Type*) [CommGroup A] [Finite A] :
    gtTwoCount A = (invariantFactors A).length - twoCount A := by rfl

/-- `PaperLib.CommGroup.twoCount A` is at most `(CommGroup.invariantFactors A).length`. -/
theorem twoCount_le_length (A : Type*) [CommGroup A] [Finite A] :
    twoCount A ≤ (invariantFactors A).length :=
  List.count_le_length

/-- The sum `PaperLib.CommGroup.twoCount A + PaperLib.CommGroup.gtTwoCount A` equals
`(CommGroup.invariantFactors A).length`. -/
@[simp]
theorem twoCount_add_gtTwoCount (A : Type*) [CommGroup A] [Finite A] :
    twoCount A + gtTwoCount A = (invariantFactors A).length :=
  Nat.add_sub_of_le (twoCount_le_length A)

/-- For a subsingleton commutative group, `PaperLib.CommGroup.twoCount A = 0`. -/
@[simp]
theorem twoCount_eq_zero_of_subsingleton (A : Type*) [CommGroup A] [Finite A] [Subsingleton A] :
    twoCount A = 0 := by
  rw [twoCount_def, invariantFactors_eq_nil_iff.mpr inferInstance, List.count_nil]

/-- For a subsingleton commutative group, `PaperLib.CommGroup.gtTwoCount A = 0`. -/
@[simp]
theorem gtTwoCount_eq_zero_of_subsingleton (A : Type*) [CommGroup A] [Finite A] [Subsingleton A] :
    gtTwoCount A = 0 := by
  rw [gtTwoCount_def, invariantFactors_eq_nil_iff.mpr inferInstance, List.length_nil, Nat.zero_sub]

end PaperLib.CommGroup

private lemma card_filter_getElem_eq (d : List ℕ) (a : ℕ) :
    (Finset.univ.filter fun k : Fin d.length ↦ d[k] = a).card = d.count a := by
  rw [Finset.card_filter]
  induction d with
  | nil => simp
  | cons x xs ih =>
    change (∑ i : Fin (xs.length + 1), if (x :: xs)[i.1] = a then 1 else 0) =
      List.count a (x :: xs)
    rw [Fin.sum_univ_succ, List.count_cons, ← ih, add_comm]
    congr 1
    by_cases h : x = a
    · simp [h]
    · simp [h]

private lemma two_lt_getElem_of_count_two_le {d : List ℕ}
    (hd : AddCommGroup.IsInvariantFactorChain d) {i : Fin d.length} (hcount : d.count 2 ≤ i.1) :
    2 < d[i] := by
  by_contra hle
  have h1 : 1 < d[i] := hd.one_lt (List.getElem_mem i.2)
  have hdi : d[i] = 2 := by omega
  let S := Finset.univ.filter fun k : Fin d.length ↦ d[k] = 2
  have hsub : ∀ j : Fin (i.1 + 1), (⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩ : Fin d.length) ∈ S :=
    fun j ↦ by
      have hjn_lt : j.1 < d.length := Nat.lt_of_lt_of_le j.2 i.2
      have hjn_le : j.1 ≤ i.1 := Nat.lt_succ_iff.mp j.2
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have hdvd : d[j.1]'hjn_lt ∣ d[i] :=
        hd.dvd_of_le (i := ⟨j.1, hjn_lt⟩) (j := i) (Fin.mk_le_mk.mpr hjn_le)
      rw [hdi] at hdvd
      have hj1 : 1 < d[j.1]'hjn_lt := hd.one_lt (List.getElem_mem hjn_lt)
      have hj2 : d[j.1]'hjn_lt ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      exact le_antisymm hj2 hj1
  let ι : Fin (i.1 + 1) → S := fun j ↦ ⟨⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩, hsub j⟩
  have hι : Function.Injective ι := fun j₁ j₂ h ↦
    Fin.ext (Fin.mk.inj (Subtype.mk.inj h))
  have hcard : i.1 + 1 ≤ S.card := by
    simpa using Fintype.card_le_of_injective ι hι
  have hScard : S.card = d.count 2 := card_filter_getElem_eq d 2
  omega

private lemma getElem_eq_two_of_lt_count_two {d : List ℕ}
    (hd : AddCommGroup.IsInvariantFactorChain d) {i : Fin d.length} (hlt : i.1 < d.count 2) :
    d[i] = 2 := by
  by_contra hne
  have h1 : 1 < d[i] := hd.one_lt (List.getElem_mem i.2)
  have hgt : 2 < d[i] := by omega
  let S := Finset.univ.filter fun k : Fin d.length ↦ d[k] = 2
  have hlt_i : ∀ k ∈ S, k.1 < i.1 := fun k hk ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    by_contra hge
    have hdvd : d[i] ∣ d[k] := hd.dvd_of_le (Fin.mk_le_mk.mpr (by omega))
    rw [hk] at hdvd
    have hle : d[i] ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  let π : S → Fin i.1 := fun k ↦ ⟨k.1.1, hlt_i k.1 k.2⟩
  have hπ : Function.Injective π := fun k₁ k₂ h ↦ Subtype.ext (Fin.ext (Fin.mk.inj h))
  have hcard : S.card ≤ i.1 := by
    simpa using Fintype.card_le_of_injective π hπ
  have hScard : S.card = d.count 2 := card_filter_getElem_eq d 2
  omega

/-! ### 3. Minimal Faithful Complex Representation Dimension -/

namespace PaperLib.Representation

open _root_.Representation

private noncomputable def zmodComplexUnit (n : ℕ) [NeZero n] : ℂˣ :=
  ((Complex.isPrimitiveRoot_exp n NeZero.out).isUnit NeZero.out).unit

private lemma zmodComplexUnit_pow (n : ℕ) [NeZero n] : zmodComplexUnit n ^ n = 1 := by
  rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]
  exact (Complex.isPrimitiveRoot_exp n NeZero.out).pow_eq_one

private noncomputable def zmodComplexChar (n : ℕ) [NeZero n] : Multiplicative (ZMod n) →* ℂˣ where
  toFun x := zmodComplexUnit n ^ (Multiplicative.toAdd x).val
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul, ZMod.val_add]
    have hdiv := Nat.div_add_mod ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) n
    rw [← pow_add]
    conv_rhs => rw [← hdiv, pow_add, pow_mul, zmodComplexUnit_pow, one_pow, one_mul]

private lemma zmodComplexChar_injective (n : ℕ) [NeZero n] :
    Function.Injective (zmodComplexChar n) := by
  intro x y hxy
  have hval : (zmodComplexUnit n : ℂ) ^ (Multiplicative.toAdd x).val =
      (zmodComplexUnit n : ℂ) ^ (Multiplicative.toAdd y).val := by
    simpa [zmodComplexChar, Units.ext_iff, Units.val_pow_eq_pow_val] using hxy
  have hinj := (Complex.isPrimitiveRoot_exp n NeZero.out).pow_inj
    (ZMod.val_lt (Multiplicative.toAdd x)) (ZMod.val_lt (Multiplicative.toAdd y)) hval
  exact Multiplicative.toAdd.injective (ZMod.val_injective n hinj)

/-- **Upper bound for complex representations of finite abelian groups**: every finite commutative
group $A$ admits a faithful finite-dimensional complex representation of dimension equal to
`(CommGroup.invariantFactors A).length`. -/
theorem exists_faithful_complex_rep_commGroup (A : Type*) [CommGroup A] [Finite A] :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (ρ : Representation ℂ A V),
      Function.Injective ρ ∧ Module.finrank ℂ V = (CommGroup.invariantFactors A).length := by
  let d := CommGroup.invariantFactors A
  have hd := CommGroup.isInvariantFactorChain_invariantFactors A
  obtain ⟨e⟩ := CommGroup.nonempty_mulEquiv_invariantFactors A
  have hne : ∀ i : Fin d.length, NeZero d[i] := fun i ↦ ⟨(hd.pos (List.getElem_mem i.2)).ne'⟩
  let V := Fin d.length → ℂ
  let ρ : Representation ℂ A V :=
    { toFun := fun a ↦
        { toFun := fun v i ↦ (zmodComplexChar d[i] (e a i) : ℂ) * v i
          map_add' := fun u v ↦ funext fun i ↦ mul_add _ (u i) (v i)
          map_smul' := fun c v ↦ funext fun i ↦ by
            change (zmodComplexChar d[i] (e a i) : ℂ) * (c * v i) =
              c * ((zmodComplexChar d[i] (e a i) : ℂ) * v i)
            ring }
      map_one' := by
        ext v i
        simp
      map_mul' := fun a b ↦ LinearMap.ext fun v ↦ funext fun i ↦ by
        change (zmodComplexChar d[i] (e (a * b) i) : ℂ) * v i =
          (zmodComplexChar d[i] (e a i) : ℂ) * ((zmodComplexChar d[i] (e b i) : ℂ) * v i)
        rw [map_mul, Pi.mul_apply, map_mul, Units.val_mul, mul_assoc] }
  refine ⟨V, inferInstance, inferInstance, inferInstance, ρ, fun a b hab ↦ ?_,
    Module.finrank_fin_fun ℂ⟩
  apply e.injective
  ext i
  apply zmodComplexChar_injective d[i]
  have hpi : (zmodComplexChar d[i] (e a i) : ℂ) * Pi.single (M := fun _ ↦ ℂ) i (1 : ℂ) i =
      (zmodComplexChar d[i] (e b i) : ℂ) * Pi.single (M := fun _ ↦ ℂ) i (1 : ℂ) i :=
    congrArg (fun f : Module.End ℂ V ↦ f (Pi.single (M := fun _ ↦ ℂ) i (1 : ℂ)) i) hab
  rw [Pi.single_eq_same, mul_one, mul_one, ← Units.ext_iff] at hpi
  exact hpi

/-- Universe-polymorphic form of `PaperLib.Representation.exists_faithful_complex_rep_commGroup`
producing a carrier in any target universe. -/
theorem exists_faithful_complex_rep_commGroup_ulift.{u, w} (A : Type u) [CommGroup A] [Finite A] :
    ∃ (V : Type w) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (ρ : Representation ℂ A V),
      Function.Injective ρ ∧ Module.finrank ℂ V = (CommGroup.invariantFactors A).length := by
  obtain ⟨V, _, _, _, ρ, hρ, hdim⟩ := exists_faithful_complex_rep_commGroup A
  let eqv : ULift.{w, 0} V ≃ₗ[ℂ] V := ULift.moduleEquiv
  let ρ' : Representation ℂ A (ULift.{w, 0} V) :=
    { toFun := fun a ↦ eqv.symm.conj (ρ a)
      map_one' := LinearMap.ext fun v ↦ by simp
      map_mul' := fun a b ↦ LinearMap.ext fun v ↦ by simp [mul_apply_eq_comp] }
  refine ⟨ULift.{w, 0} V, inferInstance, inferInstance, inferInstance, ρ', fun a b hab ↦ ?_, ?_⟩
  · apply hρ
    ext v
    have := congrArg (fun f : Module.End ℂ (ULift.{w, 0} V) ↦ eqv (f (eqv.symm v))) hab
    simpa [ρ', LinearEquiv.conj_apply] using this
  · rw [eqv.finrank_eq, hdim]

private lemma complex_irreducible_commGroup_char {A W : Type*} [CommGroup A]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (σ : Representation ℂ A W) (hσ : σ.IsIrreducible) :
    Module.finrank ℂ W = 1 ∧
      ∃ χ : A →* ℂˣ, ∀ a : A, σ a = (χ a : ℂ) • (1 : Module.End ℂ W) := by
  have : σ.IsIrreducible := hσ
  have : Nontrivial W := hσ.nontrivial
  choose c hc using fun a : A ↦ hσ.exists_forall_apply_eq_smul (σ a) fun g v ↦ by
    rw [← mul_apply_eq_comp, ← map_mul, mul_comm a g, map_mul, mul_apply_eq_comp]
  obtain ⟨v, hv⟩ := exists_ne (0 : W)
  have hmul : ∀ a b : A, c (a * b) = c a * c b := fun a b ↦ by
    refine smul_left_injective ℂ hv ?_
    dsimp only
    rw [← hc, map_mul, mul_apply_eq_comp, hc b, map_smul, hc a, smul_smul, mul_comm]
  have hone : c 1 = 1 := smul_left_injective ℂ hv (by simp [← hc])
  let line : Subrepresentation σ :=
    { toSubmodule := ℂ ∙ v
      apply_mem_toSubmodule := fun a w hw ↦ by
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw
        rw [map_smul, hc, smul_smul]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v) }
  have hline : line = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top line).resolve_left fun h ↦ hv <| by
    have hmem : v ∈ line.toSubmodule := Submodule.mem_span_singleton_self v
    rw [h, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hmem
    exact hmem
  have hfin : Module.finrank ℂ W = 1 :=
    (finrank_eq_one_iff_of_ne_zero v hv).mpr (congrArg Subrepresentation.toSubmodule hline)
  let χm : A →* ℂ := { toFun := c, map_one' := hone, map_mul' := hmul }
  refine ⟨hfin, χm.toHomUnits, fun a ↦ LinearMap.ext fun w ↦ ?_⟩
  simpa [χm] using hc a w

private lemma complex_rep_char_family.{u, v} {A : Type u} [CommGroup A] [Finite A] :
    ∀ (n : ℕ) (V : Type v) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      Module.finrank ℂ V = n →
      ∀ (ρ : Representation ℂ A V),
        ∃ χ : Fin n → (A →* ℂˣ), ∀ a : A, (∀ i : Fin n, χ i a = 1) → ρ a = 1 := by
  intro n
  refine @Nat.strong_induction_on
    (fun n ↦ ∀ (V : Type v) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      Module.finrank ℂ V = n →
      ∀ (ρ : Representation ℂ A V),
        ∃ χ : Fin n → (A →* ℂˣ), ∀ a : A, (∀ i : Fin n, χ i a = 1) → ρ a = 1)
    n fun n ih V _ _ _ hdim ρ ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton V := Module.finrank_zero_iff.mp hdim
    exact ⟨Fin.elim0, fun a _ ↦ LinearMap.ext fun v ↦ Subsingleton.elim _ _⟩
  · have : Nontrivial V := Module.finrank_pos_iff.mp (hdim ▸ hn)
    have : NeZero (Nat.card A : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
    obtain ⟨τ₁, -, hτ₁_irr⟩ := exists_isIrreducible_subrepresentation ρ
    obtain ⟨τ₂, hcompl⟩ := exists_isCompl τ₁
    obtain ⟨hdim₁, χ₀, hχ₀⟩ := complex_irreducible_commGroup_char τ₁.toRepresentation hτ₁_irr
    have hcompl_sub : IsCompl τ₁.toSubmodule τ₂.toSubmodule :=
      Subrepresentation.isCompl_toSubmodule.mpr hcompl
    have hsum : Module.finrank ℂ τ₁.toSubmodule + Module.finrank ℂ τ₂.toSubmodule =
        Module.finrank ℂ V :=
      Submodule.finrank_add_eq_of_isCompl hcompl_sub
    have hdim₂ : Module.finrank ℂ τ₂.toSubmodule = n - 1 := by omega
    obtain ⟨χ', hχ'⟩ := ih (n - 1) (by omega) τ₂.toSubmodule hdim₂ τ₂.toRepresentation
    have hn_eq : n = (n - 1) + 1 := by omega
    let χ : Fin n → (A →* ℂˣ) := fun i ↦ Fin.cases χ₀ χ' (Fin.cast hn_eq i)
    refine ⟨χ, fun a ha ↦ ?_⟩
    have ha₀ : χ₀ a = 1 := by
      have h0 : Fin.cast hn_eq ⟨0, hn⟩ = (0 : Fin ((n - 1) + 1)) := Fin.ext rfl
      simpa [χ, h0] using ha ⟨0, hn⟩
    have ha' : ∀ j : Fin (n - 1), χ' j a = 1 := fun j ↦ by
      have hj : Fin.cast hn_eq ⟨j.1 + 1, by omega⟩ = j.succ := Fin.ext rfl
      simpa [χ, hj] using ha ⟨j.1 + 1, by omega⟩
    have hτ₁_id : τ₁.toRepresentation a = 1 := by
      rw [hχ₀ a, ha₀, Units.val_one, one_smul]
    have hτ₂_id : τ₂.toRepresentation a = 1 := hχ' a ha'
    ext x
    obtain ⟨v, hv, w, hw, hvw⟩ :=
      Submodule.mem_sup.mp (hcompl_sub.sup_eq_top ▸ (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ V)))
    have hv' : ρ a v = v := by
      have := congrArg Subtype.val (DFunLike.congr_fun hτ₁_id ⟨v, hv⟩)
      simpa [Subrepresentation.toRepresentation] using this
    have hw' : ρ a w = w := by
      have := congrArg Subtype.val (DFunLike.congr_fun hτ₂_id ⟨w, hw⟩)
      simpa [Subrepresentation.toRepresentation] using this
    rw [← hvw, map_add, hv', hw']
    rfl

private noncomputable def complexRootsOfUnityMulEquivZMod (m : ℕ) [NeZero m] :
    rootsOfUnity m ℂ ≃* Multiplicative (ZMod m) := by
  let _ := Fintype.ofFinite (rootsOfUnity m ℂ)
  let hζ := Complex.isPrimitiveRoot_exp m NeZero.out
  let f : Multiplicative (ZMod m) →* rootsOfUnity m ℂ :=
    { toFun := fun x ↦ hζ.toRootsOfUnity ^ (Multiplicative.toAdd x).val
      map_one' := by simp
      map_mul' := fun x y ↦ by
        simp only [toAdd_mul, ZMod.val_add]
        have hdiv := Nat.div_add_mod ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) m
        have hpow : hζ.toRootsOfUnity ^ m = 1 := OneMemClass.coe_eq_one.mp hζ.toRootsOfUnity.prop
        rw [← pow_add]
        conv_rhs => rw [← hdiv, pow_add, pow_mul, hpow, one_pow, one_mul] }
  have hinj : Function.Injective f := fun x y hxy ↦ by
    have hval : (((f x : rootsOfUnity m ℂ) : ℂˣ) : ℂ) =
        (((f y : rootsOfUnity m ℂ) : ℂˣ) : ℂ) := by
      rw [hxy]
    have hcoe : ∀ z : Multiplicative (ZMod m),
        (((f z : rootsOfUnity m ℂ) : ℂˣ) : ℂ) =
          Complex.exp (2 * Real.pi * Complex.I / m) ^ (Multiplicative.toAdd z).val := fun z ↦ by
      simp only [f]
      rfl
    rw [hcoe x, hcoe y] at hval
    have hpow := hζ.pow_inj (ZMod.val_lt (Multiplicative.toAdd x))
      (ZMod.val_lt (Multiplicative.toAdd y)) hval
    exact Multiplicative.toAdd.injective (ZMod.val_injective m hpow)
  have hcard : Fintype.card (Multiplicative (ZMod m)) = Fintype.card (rootsOfUnity m ℂ) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Complex.card_rootsOfUnity]
  exact (MulEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, hcard⟩)).symm

private lemma invariantFactors_replicate_of_one_lt {n m : ℕ} [NeZero m] (hm : 1 < m) :
    CommGroup.invariantFactors (Fin n → Multiplicative (ZMod m)) = List.replicate n m := by
  let L := List.replicate n m
  have hL_len : L.length = n := List.length_replicate
  have hL_chain : AddCommGroup.IsInvariantFactorChain L := by
    rw [AddCommGroup.isInvariantFactorChain_iff]
    refine ⟨fun x hx ↦ ?_, List.pairwise_replicate.mpr (Or.inr dvd_rfl) |>.isChain⟩
    rw [List.mem_replicate] at hx
    exact hx.2 ▸ hm
  have hL_get : ∀ k : Fin L.length, L[k] = m := fun k ↦ by simp [L]
  let e : (Fin n → Multiplicative (ZMod m)) ≃*
      (∀ k : Fin L.length, Multiplicative (ZMod L[k])) :=
    { toFun := fun f k ↦
        (ZMod.ringEquivCongr (hL_get k)).symm.toAddEquiv.toMultiplicative
          (f (Fin.cast hL_len k))
      invFun := fun g i ↦
        (ZMod.ringEquivCongr (hL_get (Fin.cast hL_len.symm i))).toAddEquiv.toMultiplicative
          (g (Fin.cast hL_len.symm i))
      left_inv := fun f ↦ funext fun i ↦
        (ZMod.ringEquivCongr _).toAddEquiv.toMultiplicative.apply_symm_apply (f i)
      right_inv := fun g ↦ funext fun k ↦
        (ZMod.ringEquivCongr (hL_get k)).toAddEquiv.toMultiplicative.symm_apply_apply (g k)
      map_mul' := fun f₁ f₂ ↦ funext fun k ↦ map_mul _ _ _ }
  exact CommGroup.invariantFactors_eq_iff.mpr ⟨hL_chain, ⟨e⟩⟩

/-- **Lower bound for complex representations of finite abelian groups**: for every faithful
finite-dimensional complex representation $\rho : A \to \mathrm{GL}(V)$ of a finite commutative
group $A$, `(CommGroup.invariantFactors A).length ≤ Module.finrank ℂ V`. -/
theorem length_invariantFactors_le_finrank_of_faithful_complex {A V : Type*}
    [CommGroup A] [Finite A] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ A V) (hρ : Function.Injective ρ) :
    (CommGroup.invariantFactors A).length ≤ Module.finrank ℂ V := by
  by_cases hsub : Subsingleton A
  · rw [CommGroup.invariantFactors_eq_nil_iff.mpr hsub, List.length_nil]
    exact Nat.zero_le _
  · have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨a₀, ha₀⟩ := exists_ne (1 : A)
    let m := Monoid.exponent A
    have hm_pos : 0 < m := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
    have hm_gt1 : 1 < m := by
      by_contra hm1
      have hm_eq : m = 1 := by omega
      exact ha₀ (by simpa [m, hm_eq] using Monoid.pow_exponent_eq_one a₀)
    have : NeZero m := ⟨hm_pos.ne'⟩
    obtain ⟨χ, hχ⟩ := complex_rep_char_family (Module.finrank ℂ V) V rfl ρ
    let e := complexRootsOfUnityMulEquivZMod m
    let Φ : A →* (Fin (Module.finrank ℂ V) → Multiplicative (ZMod m)) :=
      { toFun := fun a i ↦ e ⟨χ i a, by
          rw [mem_rootsOfUnity, ← map_pow, Monoid.pow_exponent_eq_one, map_one]⟩
        map_one' := funext fun i ↦ by
          have : (⟨χ i 1, by
            rw [mem_rootsOfUnity, ← map_pow, Monoid.pow_exponent_eq_one, map_one]⟩ :
              rootsOfUnity m ℂ) = 1 := Subtype.ext (map_one _)
          rw [this, map_one]
          rfl
        map_mul' := fun a b ↦ funext fun i ↦ by
          have : (⟨χ i (a * b), by
            rw [mem_rootsOfUnity, ← map_pow, Monoid.pow_exponent_eq_one, map_one]⟩ :
              rootsOfUnity m ℂ) =
            ⟨χ i a, by rw [mem_rootsOfUnity, ← map_pow, Monoid.pow_exponent_eq_one, map_one]⟩ *
            ⟨χ i b, by rw [mem_rootsOfUnity, ← map_pow, Monoid.pow_exponent_eq_one, map_one]⟩ :=
            Subtype.ext (map_mul _ _ _)
          rw [this, map_mul]
          rfl }
    have hΦ : Function.Injective Φ := fun a b hab ↦ by
      rw [← mul_inv_eq_one]
      apply hρ
      rw [map_one]
      apply hχ
      intro i
      have hi : Φ a i = Φ b i := congrArg (fun f ↦ f i) hab
      have hsub_eq := Subtype.mk.inj (e.injective hi)
      rw [map_mul, map_inv, hsub_eq, mul_inv_cancel]
    have hlen := PaperLib.CommGroup.invariantFactors_length_le_of_injective Φ hΦ
    rw [invariantFactors_replicate_of_one_lt hm_gt1, List.length_replicate] at hlen
    exact hlen

/-! ### 4. Minimal Faithful Real Representation Dimension -/

private def zmodTwoSignChar : Multiplicative (ZMod 2) →* ℝˣ where
  toFun x := (-1 : ℝˣ) ^ (Multiplicative.toAdd x).val
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul, ZMod.val_add]
    have hdiv := Nat.div_add_mod ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) 2
    have hpow : (-1 : ℝˣ) ^ 2 = 1 := Units.ext (by norm_num)
    rw [← pow_add]
    conv_rhs => rw [← hdiv, pow_add, pow_mul, hpow, one_pow, one_mul]

private lemma zmodTwoSignChar_injective : Function.Injective zmodTwoSignChar := by
  intro x y hxy
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
  obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective y
  have hval : (-1 : ℝ) ^ a.val = (-1 : ℝ) ^ b.val := by
    simpa [zmodTwoSignChar] using congrArg Units.val hxy
  have ha : a.val < 2 := a.val_lt
  have hb : b.val < 2 := b.val_lt
  interval_cases ha_eq : a.val <;> interval_cases hb_eq : b.val
  · exact congrArg Multiplicative.ofAdd (ZMod.val_injective 2 (ha_eq.trans hb_eq.symm))
  · norm_num at hval
  · norm_num at hval
  · exact congrArg Multiplicative.ofAdd (ZMod.val_injective 2 (ha_eq.trans hb_eq.symm))

/-- **Upper bound for real representations of finite abelian groups**: every finite commutative
group $A$ admits a faithful finite-dimensional real representation of dimension equal to
`PaperLib.CommGroup.twoCount A + 2 * PaperLib.CommGroup.gtTwoCount A`. -/
theorem exists_faithful_real_rep_commGroup (A : Type*) [CommGroup A] [Finite A] :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V) (_ : FiniteDimensional ℝ V)
      (ρ : Representation ℝ A V),
      Function.Injective ρ ∧
        Module.finrank ℝ V =
          PaperLib.CommGroup.twoCount A + 2 * PaperLib.CommGroup.gtTwoCount A := by
  let d := CommGroup.invariantFactors A
  have hd := CommGroup.isInvariantFactorChain_invariantFactors A
  obtain ⟨e⟩ := CommGroup.nonempty_mulEquiv_invariantFactors A
  let p := PaperLib.CommGroup.twoCount A
  let q := PaperLib.CommGroup.gtTwoCount A
  have hpq : p + q = d.length := PaperLib.CommGroup.twoCount_add_gtTwoCount A
  have hne : ∀ k : Fin d.length, NeZero d[k] := fun k ↦ ⟨(hd.pos (List.getElem_mem k.2)).ne'⟩
  let idx₁ : Fin p → Fin d.length := fun i ↦ Fin.cast hpq ⟨i.1, by omega⟩
  let idx₂ : Fin q → Fin d.length := fun j ↦ Fin.cast hpq ⟨p + j.1, by omega⟩
  have hd_two : ∀ i : Fin p, d[idx₁ i] = 2 := fun i ↦
    getElem_eq_two_of_lt_count_two hd i.2
  let ε : Fin p → (A →* ℝˣ) := fun i ↦
    zmodTwoSignChar.comp
      ((ZMod.ringEquivCongr (hd_two i)).toAddEquiv.toMultiplicative.toMonoidHom.comp
        ((Pi.evalMonoidHom (fun k : Fin d.length ↦ Multiplicative (ZMod d[k])) (idx₁ i)).comp
          e.toMonoidHom))
  let χ : Fin q → (A →* ℂˣ) := fun j ↦
    (zmodComplexChar d[idx₂ j]).comp
      ((Pi.evalMonoidHom (fun k : Fin d.length ↦ Multiplicative (ZMod d[k])) (idx₂ j)).comp
        e.toMonoidHom)
  let V := (Fin p → ℝ) × (Fin q → ℂ)
  let ρ₁ : Representation ℝ A (Fin p → ℝ) :=
    { toFun := fun a ↦
        { toFun := fun u i ↦ (ε i a : ℝ) * u i
          map_add' := fun u₁ u₂ ↦ funext fun i ↦ mul_add _ (u₁ i) (u₂ i)
          map_smul' := fun r u ↦ funext fun i ↦ by
            change (ε i a : ℝ) * (r * u i) = r * ((ε i a : ℝ) * u i)
            ring }
      map_one' := LinearMap.ext fun u ↦ funext fun i ↦ by simp
      map_mul' := fun a b ↦ LinearMap.ext fun u ↦ funext fun i ↦ by
        change (ε i (a * b) : ℝ) * u i = (ε i a : ℝ) * ((ε i b : ℝ) * u i)
        rw [map_mul, Units.val_mul, mul_assoc] }
  let ρ₂ : Representation ℝ A (Fin q → ℂ) :=
    { toFun := fun a ↦
        { toFun := fun w j ↦ (χ j a : ℂ) * w j
          map_add' := fun w₁ w₂ ↦ funext fun j ↦ mul_add _ (w₁ j) (w₂ j)
          map_smul' := fun r w ↦ funext fun j ↦ by
            change (χ j a : ℂ) * ((r : ℂ) * w j) = (r : ℂ) * ((χ j a : ℂ) * w j)
            ring }
      map_one' := LinearMap.ext fun w ↦ funext fun j ↦ by simp
      map_mul' := fun a b ↦ LinearMap.ext fun w ↦ funext fun j ↦ by
        change (χ j (a * b) : ℂ) * w j = (χ j a : ℂ) * ((χ j b : ℂ) * w j)
        rw [map_mul, Units.val_mul, mul_assoc] }
  let ρ : Representation ℝ A V := ρ₁.prod ρ₂
  have hdim : Module.finrank ℝ V = p + 2 * q := by
    rw [Module.finrank_prod, Module.finrank_fin_fun ℝ, Module.finrank_pi_fintype ℝ,
      Complex.finrank_real_complex]
    simp [mul_comm]
  refine ⟨V, inferInstance, inferInstance, inferInstance, ρ, fun a b hab ↦ ?_, hdim⟩
  apply e.injective
  ext k
  by_cases hk : k.1 < p
  · let i : Fin p := ⟨k.1, hk⟩
    have hki : k = idx₁ i := Fin.ext rfl
    rw [hki]
    apply (ZMod.ringEquivCongr (hd_two i)).toAddEquiv.toMultiplicative.injective
    apply zmodTwoSignChar_injective
    have hpi : (ε i a : ℝ) * Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ) i =
        (ε i b : ℝ) * Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ) i :=
      congrArg
        (fun f : Module.End ℝ V ↦ (f (Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ), 0)).1 i) hab
    rw [Pi.single_eq_same, mul_one, mul_one, ← Units.ext_iff] at hpi
    exact hpi
  · have hk_lt : k.1 < p + q := (Fin.cast hpq.symm k).2
    let j : Fin q := ⟨k.1 - p, by omega⟩
    have hkj : k = idx₂ j := Fin.ext (by simp [idx₂, j]; omega)
    rw [hkj]
    apply zmodComplexChar_injective d[idx₂ j]
    have hpj : (χ j a : ℂ) * Pi.single (M := fun _ ↦ ℂ) j (1 : ℂ) j =
        (χ j b : ℂ) * Pi.single (M := fun _ ↦ ℂ) j (1 : ℂ) j :=
      congrArg
        (fun f : Module.End ℝ V ↦ (f (0, Pi.single (M := fun _ ↦ ℂ) j (1 : ℂ))).2 j) hab
    rw [Pi.single_eq_same, mul_one, mul_one, ← Units.ext_iff] at hpj
    exact hpj

/-- Universe-polymorphic form of `PaperLib.Representation.exists_faithful_real_rep_commGroup`
producing a carrier in any target universe. -/
theorem exists_faithful_real_rep_commGroup_ulift.{u, w} (A : Type u) [CommGroup A] [Finite A] :
    ∃ (V : Type w) (_ : AddCommGroup V) (_ : Module ℝ V) (_ : FiniteDimensional ℝ V)
      (ρ : Representation ℝ A V),
      Function.Injective ρ ∧
        Module.finrank ℝ V =
          PaperLib.CommGroup.twoCount A + 2 * PaperLib.CommGroup.gtTwoCount A := by
  obtain ⟨V, _, _, _, ρ, hρ, hdim⟩ := exists_faithful_real_rep_commGroup A
  let eqv : ULift.{w, 0} V ≃ₗ[ℝ] V := ULift.moduleEquiv
  let ρ' : Representation ℝ A (ULift.{w, 0} V) :=
    { toFun := fun a ↦ eqv.symm.conj (ρ a)
      map_one' := LinearMap.ext fun v ↦ by simp
      map_mul' := fun a b ↦ LinearMap.ext fun v ↦ by simp [mul_apply_eq_comp] }
  refine ⟨ULift.{w, 0} V, inferInstance, inferInstance, inferInstance, ρ', fun a b hab ↦ ?_, ?_⟩
  · apply hρ
    ext v
    have := congrArg (fun f : Module.End ℝ (ULift.{w, 0} V) ↦ eqv (f (eqv.symm v))) hab
    simpa [ρ', LinearEquiv.conj_apply] using this
  · rw [eqv.finrank_eq, hdim]

private lemma real_irreducible_commGroup_piece {A W : Type*} [CommGroup A] [Finite A]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (σ : Representation ℝ A W) (hσ : σ.IsIrreducible) :
    (Module.finrank ℝ W = 1 ∧
      ∃ ε : A →* Multiplicative (ZMod 2), ∀ a : A, ε a = 1 → σ a = 1) ∨
    (Module.finrank ℝ W = 2 ∧
      ∃ χ : A →* Multiplicative (ZMod (2 * Monoid.exponent A)), ∀ a : A, χ a = 1 → σ a = 1) := by
  have : σ.IsIrreducible := hσ
  have : Nontrivial W := hσ.nontrivial
  have hW_pos : 0 < Module.finrank ℝ W := Module.finrank_pos
  let m := Monoid.exponent A
  have hm_pos : 0 < m := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  have : NeZero m := ⟨hm_pos.ne'⟩
  have : NeZero (2 * m) := ⟨(Nat.mul_pos (by decide) hm_pos).ne'⟩
  let σC : Representation ℂ A (ℂ ⊗[ℝ] W) := baseChange ℂ σ
  have hC_pos : 0 < Module.finrank ℂ (ℂ ⊗[ℝ] W) := by
    rw [Module.finrank_tensorProduct, Module.finrank_self, one_mul]
    exact hW_pos
  have : Nontrivial (ℂ ⊗[ℝ] W) := Module.finrank_pos_iff.mp hC_pos
  obtain ⟨L, hL_ne, hL_irr⟩ := exists_isIrreducible_subrepresentation σC
  obtain ⟨_, χ, hχ⟩ := complex_irreducible_commGroup_char L.toRepresentation hL_irr
  have hL_sub_ne : L.toSubmodule ≠ ⊥ := fun h ↦
    hL_ne (Subrepresentation.toSubmodule_injective (h.trans Subrepresentation.toSubmodule_bot.symm))
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL_sub_ne
  have hv₀_eig : ∀ a : A, σC a v₀ = (χ a : ℂ) • v₀ := fun a ↦ by
    have h1 := congrArg Subtype.val (DFunLike.congr_fun (hχ a) ⟨v₀, hv₀_mem⟩)
    simpa [Subrepresentation.toRepresentation] using h1
  obtain ⟨w₁, w₂, hv₀_eq⟩ := TauCeti.exists_one_tmul_add_I_tmul v₀
  have hw_act : ∀ a : A,
      σ a w₁ = (χ a : ℂ).re • w₁ - (χ a : ℂ).im • w₂ ∧
      σ a w₂ = (χ a : ℂ).re • w₂ + (χ a : ℂ).im • w₁ := fun a ↦ by
    have h_eq : (1 : ℂ) ⊗ₜ[ℝ] (σ a w₁) + Complex.I ⊗ₜ[ℝ] (σ a w₂) =
        (1 : ℂ) ⊗ₜ[ℝ] ((χ a : ℂ).re • w₁ - (χ a : ℂ).im • w₂) +
          Complex.I ⊗ₜ[ℝ] ((χ a : ℂ).re • w₂ + (χ a : ℂ).im • w₁) := by
      calc (1 : ℂ) ⊗ₜ[ℝ] (σ a w₁) + Complex.I ⊗ₜ[ℝ] (σ a w₂)
          = (σ a).baseChange ℂ ((1 : ℂ) ⊗ₜ[ℝ] w₁ + Complex.I ⊗ₜ[ℝ] w₂) := by
            simp [map_add, LinearMap.baseChange_tmul]
        _ = σC a v₀ := by rw [← hv₀_eq, baseChange_apply]
        _ = (χ a : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] w₁ + Complex.I ⊗ₜ[ℝ] w₂) := by
            rw [hv₀_eig a, hv₀_eq]
        _ = (1 : ℂ) ⊗ₜ[ℝ] ((χ a : ℂ).re • w₁ - (χ a : ℂ).im • w₂) +
              Complex.I ⊗ₜ[ℝ] ((χ a : ℂ).re • w₂ + (χ a : ℂ).im • w₁) :=
            TauCeti.smul_one_tmul_add_I_tmul W (χ a : ℂ) w₁ w₂
    exact (TauCeti.one_tmul_add_I_tmul_inj W).mp h_eq
  let U : Submodule ℝ W := Submodule.span ℝ ({w₁, w₂} : Set W)
  let U_rep : Subrepresentation σ :=
    { toSubmodule := U
      apply_mem_toSubmodule := fun a u hu ↦ by
        have hle : U.map (σ a) ≤ U := by
          rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
          rintro w (rfl | rfl)
          · simp only [SetLike.mem_coe, Submodule.mem_comap, (hw_act a).1]
            exact U.sub_mem (U.smul_mem _ (Submodule.subset_span (by simp)))
              (U.smul_mem _ (Submodule.subset_span (by simp)))
          · simp only [SetLike.mem_coe, Submodule.mem_comap, (hw_act a).2]
            exact U.add_mem (U.smul_mem _ (Submodule.subset_span (by simp)))
              (U.smul_mem _ (Submodule.subset_span (by simp)))
        exact hle (Submodule.mem_map_of_mem hu) }
  have hU_ne : U_rep ≠ ⊥ := fun h ↦ hv₀_ne <| by
    have hU_bot : U = ⊥ := by
      simpa [U_rep] using congrArg Subrepresentation.toSubmodule h
    have hw₁0 : w₁ = 0 := by
      have : w₁ ∈ (⊥ : Submodule ℝ W) := hU_bot ▸ Submodule.subset_span (by simp)
      simpa using this
    have hw₂0 : w₂ = 0 := by
      have : w₂ ∈ (⊥ : Submodule ℝ W) := hU_bot ▸ Submodule.subset_span (by simp)
      simpa using this
    rw [hv₀_eq, hw₁0, hw₂0, TensorProduct.tmul_zero, TensorProduct.tmul_zero, add_zero]
  have hU_top : U = ⊤ := by
    have hrep_top := (IsSimpleOrder.eq_bot_or_eq_top U_rep).resolve_left hU_ne
    simpa [U_rep] using congrArg Subrepresentation.toSubmodule hrep_top
  have h_triv_of_chi : ∀ a : A, χ a = 1 → σ a = 1 := fun a ha ↦ by
    have hre : (χ a : ℂ).re = 1 := by rw [ha, Units.val_one, Complex.one_re]
    have him : (χ a : ℂ).im = 0 := by rw [ha, Units.val_one, Complex.one_im]
    have h1 : σ a w₁ = w₁ := by rw [(hw_act a).1, hre, him, one_smul, zero_smul, sub_zero]
    have h2 : σ a w₂ = w₂ := by rw [(hw_act a).2, hre, him, one_smul, zero_smul, add_zero]
    ext u
    have hu : u ∈ U := hU_top ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun x _ ↦ σ a x = (1 : Module.End ℝ W) x)
      (fun x hx ↦ ?_) (by simp) (fun x y _ _ hx hy ↦ by simp [map_add, hx, hy])
      (fun r x _ hx ↦ by simp [map_smul, hx]) hu
    rcases hx with rfl | rfl
    · simpa using h1
    · simpa using h2
  let φ : ℝ × ℝ →ₗ[ℝ] W :=
    { toFun := fun p ↦ p.1 • w₁ + p.2 • w₂
      map_add' := fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_smul' := fun r p ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_add, smul_smul]; rfl }
  have hrange : LinearMap.range φ = ⊤ := by
    rw [← hU_top]
    ext u
    simp only [LinearMap.mem_range, Prod.exists, φ, U, Submodule.mem_span_pair, eq_comm]
    rfl
  have hdim_le : Module.finrank ℝ W ≤ 2 := by
    have h1 : Module.finrank ℝ (LinearMap.range φ) ≤ Module.finrank ℝ (ℝ × ℝ) :=
      LinearMap.finrank_range_le φ
    rw [hrange, finrank_top, Module.finrank_prod, Module.finrank_self] at h1
    exact h1
  have hdim_cases : Module.finrank ℝ W = 1 ∨ Module.finrank ℝ W = 2 := by omega
  rcases hdim_cases with hdim1 | hdim2
  · left
    refine ⟨hdim1, ?_⟩
    obtain ⟨w, hw_ne⟩ := exists_ne (0 : W)
    have hspan : Submodule.span ℝ {w} = ⊤ := (finrank_eq_one_iff_of_ne_zero w hw_ne).mp hdim1
    have hmem : ∀ u : W, ∃ r : ℝ, r • w = u := fun u ↦
      Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top)
    obtain ⟨c₁, hc₁⟩ := hmem w₁
    obtain ⟨c₂, hc₂⟩ := hmem w₂
    let z : ℂ := (c₁ : ℂ) + (c₂ : ℂ) * Complex.I
    have hv₀_z : v₀ = z ⊗ₜ[ℝ] w := by
      rw [hv₀_eq, ← hc₁, ← hc₂, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
        Complex.real_smul, Complex.real_smul, mul_one, ← TensorProduct.add_tmul]
    have hz_ne : z ≠ 0 := fun hz0 ↦ hv₀_ne (by rw [hv₀_z, hz0, TensorProduct.zero_tmul])
    have hinj_w : Function.Injective (fun c : ℂ ↦ c ⊗ₜ[ℝ] w) := by
      have hinj_span : Function.Injective (LinearMap.toSpanSingleton ℝ W w) :=
        LinearMap.ker_eq_bot.mp (LinearMap.ker_toSpanSingleton ℝ hw_ne)
      have hsurj_span : Function.Surjective (LinearMap.toSpanSingleton ℝ W w) :=
        LinearMap.range_eq_top.mp (by rw [LinearMap.range_toSpanSingleton, hspan])
      let eW : ℝ ≃ₗ[ℝ] W := LinearEquiv.ofBijective _ ⟨hinj_span, hsurj_span⟩
      let bil : ℂ →ₗ[ℝ] W →ₗ[ℝ] ℂ :=
        { toFun := fun c ↦
            { toFun := fun u ↦ c * (eW.symm u : ℂ)
              map_add' := fun u₁ u₂ ↦ by simp [mul_add]
              map_smul' := fun r u ↦ by
                simp only [map_smul, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul,
                  RingHom.id_apply]
                ring }
          map_add' := fun c₁ c₂ ↦ LinearMap.ext fun u ↦ by simp [add_mul]
          map_smul' := fun r c ↦ LinearMap.ext fun u ↦ by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Complex.real_smul,
              RingHom.id_apply]
            ring }
      let proj := TensorProduct.lift bil
      have hproj : ∀ c : ℂ, proj (c ⊗ₜ[ℝ] w) = c := fun c ↦ by
        have heW1 : eW.symm w = 1 := by
          rw [← one_smul ℝ w]
          exact eW.symm_apply_apply 1
        simp only [proj, TensorProduct.lift.tmul, bil, LinearMap.coe_mk, AddHom.coe_mk, heW1,
          Complex.ofReal_one, mul_one]
      intro a b hab
      have hab' : proj (a ⊗ₜ[ℝ] w) = proj (b ⊗ₜ[ℝ] w) := congrArg proj hab
      rwa [hproj a, hproj b] at hab'
    have hchi_sq : ∀ a : A, (χ a) ^ 2 = 1 := fun a ↦ by
      obtain ⟨r, hr⟩ := hmem (σ a w)
      have htmul : ((χ a : ℂ) * z) ⊗ₜ[ℝ] w = (z * (r : ℂ)) ⊗ₜ[ℝ] w := by
        calc ((χ a : ℂ) * z) ⊗ₜ[ℝ] w
            = (χ a : ℂ) • (z ⊗ₜ[ℝ] w) := (TensorProduct.smul_tmul' (χ a : ℂ) z w).symm
          _ = (χ a : ℂ) • v₀ := by rw [← hv₀_z]
          _ = σC a v₀ := (hv₀_eig a).symm
          _ = z ⊗ₜ[ℝ] (σ a w) := by
            rw [hv₀_z, baseChange_apply, LinearMap.baseChange_tmul]
          _ = z ⊗ₜ[ℝ] (r • w) := by rw [← hr]
          _ = (r • z) ⊗ₜ[ℝ] w := (TensorProduct.smul_tmul r z w).symm
          _ = (z * (r : ℂ)) ⊗ₜ[ℝ] w := by rw [Complex.real_smul, mul_comm]
      have hcr : (χ a : ℂ) * z = z * (r : ℂ) := hinj_w htmul
      rw [mul_comm (χ a : ℂ) z] at hcr
      have hcr' : (χ a : ℂ) = (r : ℂ) := mul_left_cancel₀ hz_ne hcr
      have hpow_m : (χ a : ℂ) ^ m = 1 := by
        have h1 : (χ a) ^ m = 1 := by rw [← map_pow, Monoid.pow_exponent_eq_one, map_one]
        rw [← Units.val_one, ← Units.val_pow_eq_pow_val, h1]
      have hnorm : ‖(r : ℂ)‖ = 1 := by
        rw [← hcr']
        exact Complex.norm_eq_one_of_pow_eq_one hpow_m hm_pos.ne'
      have habs : |r| = 1 := by simpa [Complex.norm_real] using hnorm
      have hr2 : r ^ 2 = 1 := by rw [← sq_abs r, habs, one_pow]
      rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one, hcr', ← Complex.ofReal_pow, hr2,
        Complex.ofReal_one]
    let e2 := complexRootsOfUnityMulEquivZMod 2
    refine ⟨{
      toFun := fun a ↦ e2 ⟨χ a, (mem_rootsOfUnity 2 (χ a)).mpr (hchi_sq a)⟩
      map_one' := by
        have : (⟨χ 1, (mem_rootsOfUnity 2 (χ 1)).mpr (hchi_sq 1)⟩ : rootsOfUnity 2 ℂ) = 1 :=
          Subtype.ext (map_one _)
        rw [this, map_one]
      map_mul' := fun a b ↦ by
        have : (⟨χ (a * b), (mem_rootsOfUnity 2 (χ (a * b))).mpr (hchi_sq (a * b))⟩ :
            rootsOfUnity 2 ℂ) =
          ⟨χ a, (mem_rootsOfUnity 2 (χ a)).mpr (hchi_sq a)⟩ *
          ⟨χ b, (mem_rootsOfUnity 2 (χ b)).mpr (hchi_sq b)⟩ := Subtype.ext (map_mul _ _ _)
        rw [this, map_mul] }, fun a ha ↦ ?_⟩
    have h1 : (⟨χ a, (mem_rootsOfUnity 2 (χ a)).mpr (hchi_sq a)⟩ : rootsOfUnity 2 ℂ) = 1 :=
      e2.injective (ha.trans (map_one e2).symm)
    exact h_triv_of_chi a (Subtype.mk.inj h1)
  · right
    refine ⟨hdim2, ?_⟩
    have hchi_pow : ∀ a : A, (χ a) ^ (2 * m) = 1 := fun a ↦ by
      rw [mul_comm, pow_mul, ← map_pow, Monoid.pow_exponent_eq_one, map_one, one_pow]
    let e2m := complexRootsOfUnityMulEquivZMod (2 * m)
    refine ⟨{
      toFun := fun a ↦ e2m ⟨χ a, (mem_rootsOfUnity (2 * m) (χ a)).mpr (hchi_pow a)⟩
      map_one' := by
        have : (⟨χ 1, (mem_rootsOfUnity (2 * m) (χ 1)).mpr (hchi_pow 1)⟩ :
            rootsOfUnity (2 * m) ℂ) = 1 := Subtype.ext (map_one _)
        rw [this, map_one]
      map_mul' := fun a b ↦ by
        have : (⟨χ (a * b), (mem_rootsOfUnity (2 * m) (χ (a * b))).mpr (hchi_pow (a * b))⟩ :
            rootsOfUnity (2 * m) ℂ) =
          ⟨χ a, (mem_rootsOfUnity (2 * m) (χ a)).mpr (hchi_pow a)⟩ *
          ⟨χ b, (mem_rootsOfUnity (2 * m) (χ b)).mpr (hchi_pow b)⟩ := Subtype.ext (map_mul _ _ _)
        rw [this, map_mul] }, fun a ha ↦ ?_⟩
    have h1 : (⟨χ a, (mem_rootsOfUnity (2 * m) (χ a)).mpr (hchi_pow a)⟩ :
        rootsOfUnity (2 * m) ℂ) = 1 := e2m.injective (ha.trans (map_one e2m).symm)
    exact h_triv_of_chi a (Subtype.mk.inj h1)

private lemma real_rep_piece_family.{u, v} {A : Type u} [CommGroup A] [Finite A] :
    ∀ (n : ℕ) (V : Type v) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V],
      Module.finrank ℝ V = n →
      ∀ (ρ : Representation ℝ A V),
        ∃ (p q : ℕ) (ε : Fin p → (A →* Multiplicative (ZMod 2)))
          (χ : Fin q → (A →* Multiplicative (ZMod (2 * Monoid.exponent A)))),
          Module.finrank ℝ V = p + 2 * q ∧
            ∀ a : A, (∀ i : Fin p, ε i a = 1) → (∀ j : Fin q, χ j a = 1) → ρ a = 1 := by
  intro n
  refine @Nat.strong_induction_on
    (fun n ↦ ∀ (V : Type v) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V],
      Module.finrank ℝ V = n →
      ∀ (ρ : Representation ℝ A V),
        ∃ (p q : ℕ) (ε : Fin p → (A →* Multiplicative (ZMod 2)))
          (χ : Fin q → (A →* Multiplicative (ZMod (2 * Monoid.exponent A)))),
          Module.finrank ℝ V = p + 2 * q ∧
            ∀ a : A, (∀ i : Fin p, ε i a = 1) → (∀ j : Fin q, χ j a = 1) → ρ a = 1)
    n fun n ih V _ _ _ hdim ρ ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton V := Module.finrank_zero_iff.mp hdim
    exact ⟨0, 0, Fin.elim0, Fin.elim0, by simp [hdim],
      fun a _ _ ↦ LinearMap.ext fun v ↦ Subsingleton.elim _ _⟩
  · have : Nontrivial V := Module.finrank_pos_iff.mp (hdim ▸ hn)
    have : NeZero (Nat.card A : ℝ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
    obtain ⟨τ₁, -, hτ₁_irr⟩ := exists_isIrreducible_subrepresentation ρ
    obtain ⟨τ₂, hcompl⟩ := exists_isCompl τ₁
    have hcompl_sub : IsCompl τ₁.toSubmodule τ₂.toSubmodule :=
      Subrepresentation.isCompl_toSubmodule.mpr hcompl
    have hsum : Module.finrank ℝ τ₁.toSubmodule + Module.finrank ℝ τ₂.toSubmodule =
        Module.finrank ℝ V :=
      Submodule.finrank_add_eq_of_isCompl hcompl_sub
    rcases real_irreducible_commGroup_piece τ₁.toRepresentation hτ₁_irr with
      ⟨hdim₁, ε₀, hε₀⟩ | ⟨hdim₁, χ₀, hχ₀⟩
    · have hdim₂ : Module.finrank ℝ τ₂.toSubmodule = n - 1 := by omega
      obtain ⟨p, q, ε', χ', hpq, hrest⟩ :=
        ih (n - 1) (by omega) τ₂.toSubmodule hdim₂ τ₂.toRepresentation
      let ε : Fin (p + 1) → (A →* Multiplicative (ZMod 2)) := Fin.cases ε₀ ε'
      refine ⟨p + 1, q, ε, χ', by omega, fun a haε haχ ↦ ?_⟩
      have ha₀ : ε₀ a = 1 := by simpa [ε] using haε 0
      have ha' : ∀ i : Fin p, ε' i a = 1 := fun i ↦ by simpa [ε] using haε i.succ
      have hτ₁_id : τ₁.toRepresentation a = 1 := hε₀ a ha₀
      have hτ₂_id : τ₂.toRepresentation a = 1 := hrest a ha' haχ
      ext x
      obtain ⟨v, hv, w, hw, hvw⟩ :=
        Submodule.mem_sup.mp (hcompl_sub.sup_eq_top ▸ (Submodule.mem_top : x ∈ (⊤ : Submodule ℝ V)))
      have hv' : ρ a v = v := by
        have := congrArg Subtype.val (DFunLike.congr_fun hτ₁_id ⟨v, hv⟩)
        simpa [Subrepresentation.toRepresentation] using this
      have hw' : ρ a w = w := by
        have := congrArg Subtype.val (DFunLike.congr_fun hτ₂_id ⟨w, hw⟩)
        simpa [Subrepresentation.toRepresentation] using this
      rw [← hvw, map_add, hv', hw']
      rfl
    · have hdim₂ : Module.finrank ℝ τ₂.toSubmodule = n - 2 := by omega
      obtain ⟨p, q, ε', χ', hpq, hrest⟩ :=
        ih (n - 2) (by omega) τ₂.toSubmodule hdim₂ τ₂.toRepresentation
      let χ : Fin (q + 1) → (A →* Multiplicative (ZMod (2 * Monoid.exponent A))) :=
        Fin.cases χ₀ χ'
      refine ⟨p, q + 1, ε', χ, by omega, fun a haε haχ ↦ ?_⟩
      have ha₀ : χ₀ a = 1 := by simpa [χ] using haχ 0
      have ha' : ∀ j : Fin q, χ' j a = 1 := fun j ↦ by simpa [χ] using haχ j.succ
      have hτ₁_id : τ₁.toRepresentation a = 1 := hχ₀ a ha₀
      have hτ₂_id : τ₂.toRepresentation a = 1 := hrest a haε ha'
      ext x
      obtain ⟨v, hv, w, hw, hvw⟩ :=
        Submodule.mem_sup.mp (hcompl_sub.sup_eq_top ▸ (Submodule.mem_top : x ∈ (⊤ : Submodule ℝ V)))
      have hv' : ρ a v = v := by
        have := congrArg Subtype.val (DFunLike.congr_fun hτ₁_id ⟨v, hv⟩)
        simpa [Subrepresentation.toRepresentation] using this
      have hw' : ρ a w = w := by
        have := congrArg Subtype.val (DFunLike.congr_fun hτ₂_id ⟨w, hw⟩)
        simpa [Subrepresentation.toRepresentation] using this
      rw [← hvw, map_add, hv', hw']
      rfl

private def replicateTwoAppendMulEquiv (p q m : ℕ) :
    ((Fin p → Multiplicative (ZMod 2)) × (Fin q → Multiplicative (ZMod (2 * m)))) ≃*
      (∀ k : Fin (List.replicate p 2 ++ List.replicate q (2 * m)).length,
        Multiplicative (ZMod (List.replicate p 2 ++ List.replicate q (2 * m))[k])) := by
  let L := List.replicate p 2 ++ List.replicate q (2 * m)
  have hL_len : L.length = p + q := by simp [L]
  have hL_lt : ∀ {k : ℕ} (hk : k < p), L[k]'(by rw [hL_len]; omega) = 2 := fun {k} hk ↦ by
    have hk1 : k < (List.replicate p 2).length := by simpa using hk
    rw [List.getElem_append_left hk1, List.getElem_replicate]
  have hL_ge : ∀ {k : ℕ} (_hk1 : ¬ k < p) (hk2 : k < L.length), L[k]'hk2 = 2 * m :=
    fun {k} _hk1 hk2 ↦ by
      have hk_ge : (List.replicate p 2).length ≤ k := by simp; omega
      rw [List.getElem_append_right hk_ge, List.getElem_replicate]
  exact
    { toFun := fun pair k ↦
        if hk : k.1 < p then
          (ZMod.ringEquivCongr (hL_lt hk)).symm.toAddEquiv.toMultiplicative (pair.1 ⟨k.1, hk⟩)
        else
          (ZMod.ringEquivCongr (hL_ge hk k.2)).symm.toAddEquiv.toMultiplicative
            (pair.2 ⟨k.1 - p, by have hk_lt := (Fin.cast hL_len k).2; dsimp at hk_lt; omega⟩)
      invFun := fun g ↦
        (fun i : Fin p ↦
          (ZMod.ringEquivCongr (hL_lt i.2)).toAddEquiv.toMultiplicative
            (g (Fin.cast hL_len.symm ⟨i.1, by omega⟩)),
         fun j : Fin q ↦
          (ZMod.ringEquivCongr
            (hL_ge (k := p + j.1) (by omega)
              (Fin.cast hL_len.symm ⟨p + j.1, by omega⟩).2)).toAddEquiv.toMultiplicative
            (g (Fin.cast hL_len.symm ⟨p + j.1, by omega⟩)))
      left_inv := fun ⟨f₁, f₂⟩ ↦ Prod.ext
        (funext fun i ↦ by
          dsimp only
          have hlt : (Fin.cast hL_len.symm ⟨i.1, by omega⟩ : Fin L.length).1 < p := i.2
          rw [dite_eq_left hlt]
          exact (ZMod.ringEquivCongr (hL_lt i.2)).toAddEquiv.toMultiplicative.apply_symm_apply
            (f₁ i))
        (funext fun j ↦ by
          dsimp only
          have hnot : ¬ (Fin.cast hL_len.symm ⟨p + j.1, by omega⟩ : Fin L.length).1 < p := by
            dsimp; omega
          rw [dite_eq_right hnot]
          have hj : (⟨(Fin.cast hL_len.symm ⟨p + j.1, by omega⟩ : Fin L.length).1 - p,
              by dsimp; omega⟩ : Fin q) = j := Fin.ext (by dsimp; omega)
          rw [hj]
          exact (ZMod.ringEquivCongr _).toAddEquiv.toMultiplicative.apply_symm_apply (f₂ j))
      right_inv := fun g ↦ funext fun k ↦ by
        by_cases hk : k.1 < p
        · dsimp only
          rw [dite_eq_left hk]
          exact (ZMod.ringEquivCongr (hL_lt hk)).toAddEquiv.toMultiplicative.symm_apply_apply
            (g k)
        · dsimp only
          rw [dite_eq_right hk]
          have hk_lt : k.1 < p + q := (Fin.cast hL_len k).2
          have hfun : ∀ (x : Fin L.length) (hx : k = x) (ex : L[x] = 2 * m),
              (ZMod.ringEquivCongr (hL_ge hk k.2)).symm.toAddEquiv.toMultiplicative
                ((ZMod.ringEquivCongr ex).toAddEquiv.toMultiplicative (g x)) = g k := by
            rintro x rfl _ex
            exact (ZMod.ringEquivCongr
              (hL_ge hk k.2)).toAddEquiv.toMultiplicative.symm_apply_apply (g k)
          exact hfun (Fin.cast hL_len.symm ⟨p + (k.1 - p), by omega⟩)
            (Fin.ext (by dsimp; omega)) _
      map_mul' := fun pair₁ pair₂ ↦ funext fun k ↦ by
        by_cases hk : k.1 < p
        · simp only [dite_eq_left hk, Prod.fst_mul, Pi.mul_apply, map_mul]
        · simp only [dite_eq_right hk, Prod.snd_mul, Pi.mul_apply, map_mul] }

/-- **Piece-count bounds for faithful real representations of finite abelian groups**: for every
faithful finite-dimensional real representation $\rho : A \to \mathrm{GL}(V)$ of a finite
commutative group $A$, there exist natural numbers $p$ and $q$ (the numbers of one-dimensional and
two-dimensional irreducible summands) such that $\dim_{\mathbb{R}} V = p + 2q$,
`PaperLib.CommGroup.twoCount A + PaperLib.CommGroup.gtTwoCount A ≤ p + q`, and
`PaperLib.CommGroup.gtTwoCount A ≤ q`. -/
theorem real_faithful_rep_piece_bounds {A V : Type*} [CommGroup A] [Finite A]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (ρ : Representation ℝ A V) (hρ : Function.Injective ρ) :
    ∃ p q : ℕ, Module.finrank ℝ V = p + 2 * q ∧
      PaperLib.CommGroup.twoCount A + PaperLib.CommGroup.gtTwoCount A ≤ p + q ∧
      PaperLib.CommGroup.gtTwoCount A ≤ q := by
  by_cases hsub : Subsingleton A
  · refine ⟨Module.finrank ℝ V, 0, by simp, by simp, by simp⟩
  · have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨a₀, ha₀⟩ := exists_ne (1 : A)
    let m := Monoid.exponent A
    have hm_pos : 0 < m := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
    have hm_gt1 : 1 < m := by
      by_contra hm1
      have hm_eq : m = 1 := by omega
      exact ha₀ (by simpa [m, hm_eq] using Monoid.pow_exponent_eq_one a₀)
    have : NeZero (2 * m) := ⟨(Nat.mul_pos (by decide) hm_pos).ne'⟩
    obtain ⟨p, q, ε, χ, hdim, hker⟩ := real_rep_piece_family (Module.finrank ℝ V) V rfl ρ
    let B := (Fin p → Multiplicative (ZMod 2)) × (Fin q → Multiplicative (ZMod (2 * m)))
    let Φ : A →* B :=
      { toFun := fun a ↦ (fun i ↦ ε i a, fun j ↦ χ j a)
        map_one' := Prod.ext (funext fun i ↦ map_one (ε i)) (funext fun j ↦ map_one (χ j))
        map_mul' := fun a b ↦
          Prod.ext (funext fun i ↦ map_mul (ε i) a b) (funext fun j ↦ map_mul (χ j) a b) }
    have hΦ : Function.Injective Φ := fun a b hab ↦ by
      rw [← mul_inv_eq_one]
      apply hρ
      rw [map_one]
      refine hker (a * b⁻¹) (fun i ↦ ?_) (fun j ↦ ?_)
      · have hi : ε i a = ε i b := congrArg (fun x : B ↦ x.1 i) hab
        rw [map_mul, map_inv, hi, mul_inv_cancel]
      · have hj : χ j a = χ j b := congrArg (fun x : B ↦ x.2 j) hab
        rw [map_mul, map_inv, hj, mul_inv_cancel]
    let L := List.replicate p 2 ++ List.replicate q (2 * m)
    have hL_len : L.length = p + q := by simp [L]
    have hL_chain : AddCommGroup.IsInvariantFactorChain L := by
      rw [AddCommGroup.isInvariantFactorChain_iff]
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · rcases List.mem_append.mp hx with hx1 | hx2
        · rw [(List.mem_replicate.mp hx1).2]
          decide
        · rw [(List.mem_replicate.mp hx2).2]
          omega
      · refine List.Pairwise.isChain ?_
        rw [List.pairwise_append]
        refine ⟨List.pairwise_replicate.mpr (Or.inr dvd_rfl),
          List.pairwise_replicate.mpr (Or.inr dvd_rfl), fun a ha b hb ↦ ?_⟩
        rw [(List.mem_replicate.mp ha).2, (List.mem_replicate.mp hb).2]
        exact dvd_mul_right 2 m
    have hB_inv : CommGroup.invariantFactors B = L :=
      CommGroup.invariantFactors_eq_iff.mpr ⟨hL_chain, ⟨replicateTwoAppendMulEquiv p q m⟩⟩
    obtain ⟨hlen, hdvd⟩ := PaperLib.CommGroup.invariantFactors_dvd_of_injective Φ hΦ
    rw [hB_inv, hL_len, ← PaperLib.CommGroup.twoCount_add_gtTwoCount A] at hlen
    refine ⟨p, q, hdim, hlen, ?_⟩
    by_contra hq_lt
    push Not at hq_lt
    let d := CommGroup.invariantFactors A
    have hd := CommGroup.isInvariantFactorChain_invariantFactors A
    have hs_eq : PaperLib.CommGroup.twoCount A + PaperLib.CommGroup.gtTwoCount A = d.length :=
      PaperLib.CommGroup.twoCount_add_gtTwoCount A
    have hq_lt_s : q < d.length := by omega
    have hidx_lt_L : L.length - 1 - q < L.length := by
      rw [hL_len]
      omega
    have hdvd_q : d[d.length - 1 - q] ∣ L[L.length - 1 - q]'hidx_lt_L := by
      have h1 := hdvd q hq_lt_s
      have hidx_lt_B : (CommGroup.invariantFactors B).length - 1 - q <
          (CommGroup.invariantFactors B).length := by rw [hB_inv]; exact hidx_lt_L
      have hopt : (CommGroup.invariantFactors B)[(CommGroup.invariantFactors B).length - 1 - q]? =
          some (L[L.length - 1 - q]'hidx_lt_L) := by
        rw [hB_inv, List.getElem?_eq_getElem hidx_lt_L]
      rw [List.getElem?_eq_getElem hidx_lt_B, Option.some.injEq] at hopt
      exact hopt ▸ h1
    have hidx_lt_p : L.length - 1 - q < p := by
      have _hL' : L.length = p + q := hL_len
      omega
    have hL_entry : L[L.length - 1 - q]'hidx_lt_L = 2 := by
      have hk1 : L.length - 1 - q < (List.replicate p 2).length := by simpa using hidx_lt_p
      rw [List.getElem_append_left hk1, List.getElem_replicate]
    rw [hL_entry] at hdvd_q
    have hlen_d : d.length =
        PaperLib.CommGroup.twoCount A + PaperLib.CommGroup.gtTwoCount A := hs_eq.symm
    have hcount_le : d.count 2 ≤ d.length - 1 - q := by
      rw [← PaperLib.CommGroup.twoCount_def A, hlen_d]
      omega
    have hidx_lt_d : d.length - 1 - q < d.length := by
      rw [hlen_d]
      omega
    have hgt2 : 2 < d[d.length - 1 - q] :=
      two_lt_getElem_of_count_two_le hd (i := ⟨d.length - 1 - q, hidx_lt_d⟩) hcount_le
    have hle2 : d[d.length - 1 - q] ≤ 2 := Nat.le_of_dvd (by decide) hdvd_q
    omega

/-- **Sharp lower bound for minimal faithful real representations of finite abelian groups**: for
every faithful finite-dimensional real representation $\rho : A \to \mathrm{GL}(V)$ of a finite
commutative group $A$,
`PaperLib.CommGroup.twoCount A + 2 * PaperLib.CommGroup.gtTwoCount A ≤ Module.finrank ℝ V`. -/
theorem twoCount_add_two_mul_gtTwoCount_le_finrank {A V : Type*} [CommGroup A] [Finite A]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (ρ : Representation ℝ A V) (hρ : Function.Injective ρ) :
    PaperLib.CommGroup.twoCount A + 2 * PaperLib.CommGroup.gtTwoCount A ≤ Module.finrank ℝ V := by
  obtain ⟨p, q, hdim, hsum, hq⟩ := real_faithful_rep_piece_bounds ρ hρ
  omega

end PaperLib.Representation

/-! ### 5. Concrete Benchmark Evaluations -/

namespace PaperLib.CommGroup

open _root_.CommGroup

private lemma invariantFactors_multiplicative_zmod {n : ℕ} [Finite (ZMod n)] (hn : 1 < n) :
    invariantFactors (Multiplicative (ZMod n)) = [n] := by
  have : NeZero n := ⟨(Nat.zero_lt_of_lt hn).ne'⟩
  have : Nontrivial (Multiplicative (ZMod n)) :=
    Additive.toMul.nontrivial_congr.mp (ZMod.nontrivial_iff.mpr hn.ne')
  rw [invariantFactors_eq_singleton_card_of_isCyclic, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod]

/-- Benchmark evaluation: `PaperLib.CommGroup.twoCount (Multiplicative (ZMod 2)) = 1`. -/
theorem twoCount_zmod_two : twoCount (Multiplicative (ZMod 2)) = 1 := by
  rw [twoCount_def, invariantFactors_multiplicative_zmod (by decide)]
  decide

/-- Benchmark evaluation: `PaperLib.CommGroup.gtTwoCount (Multiplicative (ZMod 2)) = 0`. -/
theorem gtTwoCount_zmod_two : gtTwoCount (Multiplicative (ZMod 2)) = 0 := by
  rw [gtTwoCount_def, invariantFactors_multiplicative_zmod (by decide), twoCount_zmod_two]
  decide

/-- Benchmark evaluation: `PaperLib.CommGroup.twoCount (Multiplicative (ZMod 4)) = 0`. -/
theorem twoCount_zmod_four : twoCount (Multiplicative (ZMod 4)) = 0 := by
  rw [twoCount_def, invariantFactors_multiplicative_zmod (by decide)]
  decide

/-- Benchmark evaluation: `PaperLib.CommGroup.gtTwoCount (Multiplicative (ZMod 4)) = 1`. -/
theorem gtTwoCount_zmod_four : gtTwoCount (Multiplicative (ZMod 4)) = 1 := by
  rw [gtTwoCount_def, invariantFactors_multiplicative_zmod (by decide), twoCount_zmod_four]
  decide

private lemma invariantFactors_multiplicative_zmod_two_prod_zmod_four :
    invariantFactors (Multiplicative (ZMod 2) × Multiplicative (ZMod 4)) = [2, 4] := by
  have hchain : AddCommGroup.IsInvariantFactorChain [2, 4] := by
    rw [AddCommGroup.isInvariantFactorChain_cons_cons_iff,
      AddCommGroup.isInvariantFactorChain_singleton_iff]
    decide
  let L : List ℕ := [2, 4]
  let e : (Multiplicative (ZMod 2) × Multiplicative (ZMod 4)) ≃*
      (∀ k : Fin L.length, Multiplicative (ZMod L[k])) :=
    { toFun := fun p k ↦ match k with
        | ⟨0, _⟩ => p.1
        | ⟨1, _⟩ => p.2
      invFun := fun g ↦ (g ⟨0, by decide⟩, g ⟨1, by decide⟩)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun g ↦ funext fun k ↦ by fin_cases k <;> rfl
      map_mul' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ funext fun k ↦ by fin_cases k <;> rfl }
  exact invariantFactors_eq_iff.mpr ⟨hchain, ⟨e⟩⟩

/-- Benchmark evaluation:
`PaperLib.CommGroup.twoCount (Multiplicative (ZMod 2) × Multiplicative (ZMod 4)) = 1`. -/
theorem twoCount_zmod_two_prod_zmod_four :
    twoCount (Multiplicative (ZMod 2) × Multiplicative (ZMod 4)) = 1 := by
  rw [twoCount_def, invariantFactors_multiplicative_zmod_two_prod_zmod_four]
  decide

/-- Benchmark evaluation:
`PaperLib.CommGroup.gtTwoCount (Multiplicative (ZMod 2) × Multiplicative (ZMod 4)) = 1`. -/
theorem gtTwoCount_zmod_two_prod_zmod_four :
    gtTwoCount (Multiplicative (ZMod 2) × Multiplicative (ZMod 4)) = 1 := by
  rw [gtTwoCount_def, invariantFactors_multiplicative_zmod_two_prod_zmod_four,
    twoCount_zmod_two_prod_zmod_four]
  decide

end PaperLib.CommGroup

namespace PaperLib.Representation

open _root_.Representation

/-- On $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$, the sharp minimal faithful complex
representation dimension is $2$: a faithful complex representation of dimension $2$ exists and
every faithful finite-dimensional complex representation has dimension $\ge 2$. -/
theorem finrank_faithful_complex_zmod_two_prod_zmod_four :
    (∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (ρ : Representation ℂ (Multiplicative (ZMod 2) × Multiplicative (ZMod 4)) V),
      Function.Injective ρ ∧ Module.finrank ℂ V = 2) ∧
    (∀ (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ (Multiplicative (ZMod 2) × Multiplicative (ZMod 4)) V),
      Function.Injective ρ → 2 ≤ Module.finrank ℂ V) := by
  have hlen : (CommGroup.invariantFactors
      (Multiplicative (ZMod 2) × Multiplicative (ZMod 4))).length = 2 := by
    rw [← PaperLib.CommGroup.twoCount_add_gtTwoCount,
      PaperLib.CommGroup.twoCount_zmod_two_prod_zmod_four,
      PaperLib.CommGroup.gtTwoCount_zmod_two_prod_zmod_four]
  refine ⟨?_, fun V _ _ _ ρ hρ ↦ ?_⟩
  · obtain ⟨V, h1, h2, h3, ρ, hρ, hdim⟩ := exists_faithful_complex_rep_commGroup
      (Multiplicative (ZMod 2) × Multiplicative (ZMod 4))
    exact ⟨V, h1, h2, h3, ρ, hρ, hdim.trans hlen⟩
  · exact hlen ▸ length_invariantFactors_le_finrank_of_faithful_complex ρ hρ

/-- On $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$, the sharp minimal faithful real
representation dimension is $3$: a faithful real representation of dimension $3$ exists and every
faithful finite-dimensional real representation has dimension $\ge 3$. -/
theorem finrank_faithful_real_zmod_two_prod_zmod_four :
    (∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V) (_ : FiniteDimensional ℝ V)
      (ρ : Representation ℝ (Multiplicative (ZMod 2) × Multiplicative (ZMod 4)) V),
      Function.Injective ρ ∧ Module.finrank ℝ V = 3) ∧
    (∀ (V : Type*) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (ρ : Representation ℝ (Multiplicative (ZMod 2) × Multiplicative (ZMod 4)) V),
      Function.Injective ρ → 3 ≤ Module.finrank ℝ V) := by
  have hval : PaperLib.CommGroup.twoCount (Multiplicative (ZMod 2) × Multiplicative (ZMod 4)) +
      2 * PaperLib.CommGroup.gtTwoCount (Multiplicative (ZMod 2) × Multiplicative (ZMod 4)) =
      3 := by
    rw [PaperLib.CommGroup.twoCount_zmod_two_prod_zmod_four,
      PaperLib.CommGroup.gtTwoCount_zmod_two_prod_zmod_four]
  refine ⟨?_, fun V _ _ _ ρ hρ ↦ ?_⟩
  · obtain ⟨V, h1, h2, h3, ρ, hρ, hdim⟩ := exists_faithful_real_rep_commGroup
      (Multiplicative (ZMod 2) × Multiplicative (ZMod 4))
    exact ⟨V, h1, h2, h3, ρ, hρ, hdim.trans hval⟩
  · exact hval ▸ twoCount_add_two_mul_gtTwoCount_le_finrank ρ hρ

end PaperLib.Representation

end
