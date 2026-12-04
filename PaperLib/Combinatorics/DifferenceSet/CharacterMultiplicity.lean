module

public import PaperLib.Combinatorics.DifferenceSet.Multiplier

import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-!
# Character Multiplicities, Subgroup Projections, and Parameter Classification for PDSs

This module develops cyclotomic character-sum eigenvalue multiplicities, Ma's quotient-group
character projection identity along arbitrary subgroups, coprime-factor Hall subgroup existence for
finite abelian groups, and the complete parameter classification of regular
`(2n^2 + 1, 2n, 1, 2)`-partial difference sets (Berlekamp--van Lint--Seidel; Ma), together with
both multiplicative and additive interfaces and concrete witnesses.

For a Type II regular `(v, k, l, m)`-partial difference set `D` in a finite abelian group `G` whose
discriminant satisfies `s ^ 2 = pdsDiscriminant k l m` (`s > 0`), the nontrivial character sums take
at most the two integer eigenvalues `r₁ = (l - m + s) / 2` and `r₂ = (l - m - s) / 2`, with
multiplicities `f` and `g` satisfying `f + g = v - 1`, `k + f * r₁ + g * r₂ = 0`, and
`s * f = -k - (v - 1) * r₂`. Projecting along any subgroup `P ≤ G` of index `q = |G ⧸ P|` restricts
to the `q` characters factoring through `G ⧸ P`, yielding
`q * |D ∩ P| = k + (q - 1) * r₂ + a * s` for some `0 ≤ a < q`. Combining Ma's discriminant
dichotomy, the multiplicity divisibility relation `s ∣ 63`, and subgroup projections for `s ∈ {7,
21, 63}` proves that a regular `(2n^2 + 1, 2n, 1, 2)`-PDS in a finite abelian group exists for
`n ≥ 1` only when `n ∈ {1, 2, 11}` (and for `n ≥ 3` only when `n = 11`).

## Main declarations

- `CommGroup.card_ker_powMonoidHom_of_card_eq_mul_coprime`,
  `CommGroup.exists_subgroup_card_eq_of_card_eq_mul_coprime`,
  `AddCommGroup.card_ker_nsmulAddMonoidHom_of_card_eq_mul_coprime`,
  `AddCommGroup.exists_addSubgroup_card_eq_of_card_eq_mul_coprime`: coprime-factor subgroup and
  quotient order decomposition in finite abelian groups.
- `Finset.IsRegularMulPDS.mulCharSum_eq_or_eq_of_sq_eq`,
  `Finset.IsRegularMulPDS.exists_charSum_multiplicities`,
  `Finset.IsRegularPDS.exists_charSum_multiplicities`: Type II integer eigenvalues and character
  multiplicity equations.
- `Finset.IsRegularMulPDS.exists_quotient_charSum_count`,
  `Finset.IsRegularPDS.exists_quotient_charSum_count`: Ma's subgroup projection identity counting
  `#(D.filter (· ∈ P))` via quotient characters.
- `Finset.IsRegularMulPDS.eq_eleven_of_three_le_one_two`,
  `Finset.IsRegularMulPDS.eq_one_or_two_or_eleven_of_one_two`,
  `Finset.IsRegularPDS.eq_eleven_of_three_le_one_two`,
  `Finset.IsRegularPDS.eq_one_or_two_or_eleven_of_one_two`: classification of regular
  `(2n^2 + 1, 2n, 1, 2)`-partial difference sets in finite abelian groups.
- `Finset.isRegularPDS_one_two_zmod_three`, `Finset.isRegularMulPDS_one_two_zmod_three`,
  `Finset.isRegularPDS_hamming_zmod_three_prod`, `Finset.isRegularMulPDS_hamming_zmod_three_prod`,
  `Finset.not_exists_isRegularPDS_nineteen_six_one_two`,
  `Finset.not_exists_isRegularMulPDS_nineteen_six_one_two`: positive witnesses for `n = 1, 2` and
  nonexistence witness for `n = 3`.
-/

public section

namespace CommGroup

private lemma coprime_card_of_forall_pow_eq_one {H : Type*} [Group H] [Finite H] {a b : ℕ}
    (hpow : ∀ x : H, x ^ a = 1) (hcop : Nat.Coprime a b) :
    Nat.Coprime (Nat.card H) b := by
  by_contra hnot
  have hg_ne1 : Nat.gcd (Nat.card H) b ≠ 1 := hnot
  set p := (Nat.gcd (Nat.card H) b).minFac
  have hp : p.Prime := Nat.minFac_prime hg_ne1
  have hp_dvd_gcd : p ∣ Nat.gcd (Nat.card H) b := Nat.minFac_dvd _
  have hpH : p ∣ Nat.card H := dvd_trans hp_dvd_gcd (Nat.gcd_dvd_left _ _)
  have hpb : p ∣ b := dvd_trans hp_dvd_gcd (Nat.gcd_dvd_right _ _)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hpH
  have hpa : p ∣ a := hx ▸ orderOf_dvd_of_pow_eq_one (hpow x)
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)

/-- In a finite commutative group `G` of order `m * q` with `Nat.Coprime m q`, the `m`-torsion
subgroup `(powMonoidHom m).ker` has cardinality `m` and quotient cardinality `q`. -/
theorem card_ker_powMonoidHom_of_card_eq_mul_coprime {G : Type*} [CommGroup G] [Fintype G]
    {m q : ℕ} (hcard : Fintype.card G = m * q) (hcop : Nat.Coprime m q) :
    Nat.card (powMonoidHom m : G →* G).ker = m ∧
      Nat.card (G ⧸ (powMonoidHom m : G →* G).ker) = q := by
  set P : Subgroup G := (powMonoidHom m : G →* G).ker
  set R : Subgroup G := (powMonoidHom m : G →* G).range
  have hpos : 0 < m * q := hcard ▸ Fintype.card_pos
  have hm_pos : 0 < m := Nat.pos_of_mul_pos_right hpos
  have hq_pos : 0 < q := Nat.pos_of_mul_pos_left hpos
  have hP_pow : ∀ x : P, x ^ m = 1 := fun x ↦ Subtype.ext x.2
  have hR_pow : ∀ y : R, y ^ q = 1 := by
    rintro ⟨_, g, rfl⟩
    apply Subtype.ext
    change (g ^ m) ^ q = 1
    rw [← pow_mul, ← hcard, pow_card_eq_one]
  have hP_cop : Nat.Coprime (Nat.card P) q := coprime_card_of_forall_pow_eq_one hP_pow hcop
  have hR_cop : Nat.Coprime (Nat.card R) m := coprime_card_of_forall_pow_eq_one hR_pow hcop.symm
  have hQR : Nat.card (G ⧸ P) = Nat.card R :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange (powMonoidHom m : G →* G)).toEquiv
  have hmul : Nat.card (G ⧸ P) * Nat.card P = m * q := by
    rw [← Subgroup.card_eq_card_quotient_mul_card_subgroup P, Nat.card_eq_fintype_card, hcard]
  have hP_dvd : Nat.card P ∣ m :=
    hP_cop.dvd_of_dvd_mul_left ⟨Nat.card (G ⧸ P), by linarith⟩
  have hQ_dvd : Nat.card (G ⧸ P) ∣ q :=
    (hQR ▸ hR_cop).dvd_of_dvd_mul_left ⟨Nat.card P, by linarith⟩
  have hP_le : Nat.card P ≤ m := Nat.le_of_dvd hm_pos hP_dvd
  have hQ_le : Nat.card (G ⧸ P) ≤ q := Nat.le_of_dvd hq_pos hQ_dvd
  exact ⟨by nlinarith, by nlinarith⟩

/-- In a finite commutative group `G` of order `m * q` with `Nat.Coprime m q`, there exists a
subgroup `P : Subgroup G` with `Nat.card P = m` and `Nat.card (G ⧸ P) = q`. -/
theorem exists_subgroup_card_eq_of_card_eq_mul_coprime {G : Type*} [CommGroup G] [Fintype G]
    {m q : ℕ} (hcard : Fintype.card G = m * q) (hcop : Nat.Coprime m q) :
    ∃ P : Subgroup G, Nat.card P = m ∧ Nat.card (G ⧸ P) = q :=
  ⟨(powMonoidHom m : G →* G).ker, card_ker_powMonoidHom_of_card_eq_mul_coprime hcard hcop⟩

end CommGroup

namespace AddCommGroup

/-- In a finite additive commutative group `G` of order `m * q` with `Nat.Coprime m q`, the
`m`-torsion subgroup `(nsmulAddMonoidHom m).ker` has cardinality `m` and quotient cardinality
`q`. -/
theorem card_ker_nsmulAddMonoidHom_of_card_eq_mul_coprime {G : Type*} [AddCommGroup G] [Fintype G]
    {m q : ℕ} (hcard : Fintype.card G = m * q) (hcop : Nat.Coprime m q) :
    Nat.card (nsmulAddMonoidHom m : G →+ G).ker = m ∧
      Nat.card (G ⧸ (nsmulAddMonoidHom m : G →+ G).ker) = q := by
  have hcardM : Fintype.card (Multiplicative G) = m * q := by
    rwa [Fintype.card_multiplicative]
  have hPm := (CommGroup.card_ker_powMonoidHom_of_card_eq_mul_coprime hcardM hcop).1
  have hpow : ∀ (n : ℕ) (x : G), Multiplicative.ofAdd (n • x) = Multiplicative.ofAdd x ^ n := by
    intro n x
    induction n with
    | zero =>
      rw [zero_nsmul, pow_zero]
      rfl
    | succ n ih =>
      rw [succ_nsmul, pow_succ, ← ih]
      rfl
  set P : AddSubgroup G := (nsmulAddMonoidHom m : G →+ G).ker
  have hmem : ∀ x : G, x ∈ P ↔
      Multiplicative.ofAdd x ∈ (powMonoidHom m : Multiplicative G →* Multiplicative G).ker := by
    intro x
    change m • x = 0 ↔ Multiplicative.ofAdd x ^ m = Multiplicative.ofAdd 0
    rw [← hpow m x]
    exact Multiplicative.ofAdd.injective.eq_iff.symm
  have hP : Nat.card P = m :=
    (Nat.card_congr (Equiv.subtypeEquiv Multiplicative.ofAdd hmem)).trans hPm
  have hm_pos : 0 < m := Nat.pos_of_mul_pos_right (hcard ▸ Fintype.card_pos)
  have hmul : m * q = Nat.card (G ⧸ P) * m := by
    rw [← hcard, ← Nat.card_eq_fintype_card,
      AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup P, hP]
  exact ⟨hP, by nlinarith⟩

/-- In a finite additive commutative group `G` of order `m * q` with `Nat.Coprime m q`, there exists
an additive subgroup `P : AddSubgroup G` with `Nat.card P = m` and `Nat.card (G ⧸ P) = q`. -/
theorem exists_addSubgroup_card_eq_of_card_eq_mul_coprime {G : Type*} [AddCommGroup G] [Fintype G]
    {m q : ℕ} (hcard : Fintype.card G = m * q) (hcop : Nat.Coprime m q) :
    ∃ P : AddSubgroup G, Nat.card P = m ∧ Nat.card (G ⧸ P) = q :=
  ⟨(nsmulAddMonoidHom m : G →+ G).ker,
    card_ker_nsmulAddMonoidHom_of_card_eq_mul_coprime hcard hcop⟩

end AddCommGroup

namespace Finset

open PaperLib.Finset (mulCharSum mulCharSum_def mulCharSum_one)

section CyclotomicHelpers

private lemma hasEnoughRootsOfUnity_cyclotomicField_of_exponent_dvd {n : ℕ} [NeZero n]
    {Q : Type*} [CommGroup Q] (hexp : Monoid.exponent Q ∣ n) :
    HasEnoughRootsOfUnity (CyclotomicField n ℚ) (Monoid.exponent Q) := by
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  have : HasEnoughRootsOfUnity (CyclotomicField n ℚ) n :=
    ⟨⟨IsCyclotomicExtension.zeta n ℚ _, IsCyclotomicExtension.zeta_spec n ℚ _⟩,
      rootsOfUnity.isCyclic _ n⟩
  exact HasEnoughRootsOfUnity.of_dvd (CyclotomicField n ℚ) hexp

@[instance_reducible]
private noncomputable def charFintypeOfExponentDvd {n : ℕ} [NeZero n]
    (Q : Type*) [CommGroup Q] [Fintype Q] (hexp : Monoid.exponent Q ∣ n) :
    Fintype (Q →* (CyclotomicField n ℚ)ˣ) := by
  have := hasEnoughRootsOfUnity_cyclotomicField_of_exponent_dvd hexp
  exact Fintype.ofFinite _

private lemma card_char_eq_of_exponent_dvd {n : ℕ} [NeZero n]
    (Q : Type*) [CommGroup Q] [Fintype Q] (hexp : Monoid.exponent Q ∣ n) :
    @Fintype.card (Q →* (CyclotomicField n ℚ)ˣ) (charFintypeOfExponentDvd Q hexp) =
      Fintype.card Q := by
  have := hasEnoughRootsOfUnity_cyclotomicField_of_exponent_dvd hexp
  let _ : Fintype (Q →* (CyclotomicField n ℚ)ˣ) := charFintypeOfExponentDvd Q hexp
  rw [← Nat.card_eq_fintype_card, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity,
    Nat.card_eq_fintype_card]

private lemma sum_char_apply_eq_ite_of_exponent_dvd {n : ℕ} [NeZero n]
    {Q : Type*} [CommGroup Q] [Fintype Q] [DecidableEq Q] (hexp : Monoid.exponent Q ∣ n) (y : Q) :
    let _ := charFintypeOfExponentDvd Q hexp
    ∑ ψ : Q →* (CyclotomicField n ℚ)ˣ, (ψ y : CyclotomicField n ℚ) =
      if y = 1 then (Fintype.card Q : CyclotomicField n ℚ) else 0 := by
  have := hasEnoughRootsOfUnity_cyclotomicField_of_exponent_dvd hexp
  let _ : Fintype (Q →* (CyclotomicField n ℚ)ˣ) := charFintypeOfExponentDvd Q hexp
  dsimp only
  split_ifs with hy
  · subst hy
    simp only [map_one, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact congrArg Nat.cast (card_char_eq_of_exponent_dvd Q hexp)
  · obtain ⟨χ, hχ⟩ :=
      CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Q (CyclotomicField n ℚ) hy
    have hmul : (χ y : CyclotomicField n ℚ) *
        ∑ ψ : Q →* (CyclotomicField n ℚ)ˣ, (ψ y : CyclotomicField n ℚ) =
        ∑ ψ : Q →* (CyclotomicField n ℚ)ˣ, (ψ y : CyclotomicField n ℚ) := by
      rw [Finset.mul_sum]
      exact Fintype.sum_bijective (χ * ·) (Group.mulLeft_bijective χ) _ _ fun ψ ↦ by
        simp [MonoidHom.mul_apply, Units.val_mul]
    have hsub : ((χ y : CyclotomicField n ℚ) - 1) *
        ∑ ψ : Q →* (CyclotomicField n ℚ)ˣ, (ψ y : CyclotomicField n ℚ) = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left fun h0 ↦ hχ (Units.ext (sub_eq_zero.mp h0))

private lemma exists_eigenvalues_of_sq_eq_pdsDiscriminant {k l m s : ℕ}
    (hs : (s : ℤ) ^ 2 = pdsDiscriminant k l m) :
    ∃ r₁ r₂ : ℤ, 2 * r₁ = (l : ℤ) - m + s ∧ 2 * r₂ = (l : ℤ) - m - s := by
  have hmod : (s : ℤ) ^ 2 = ((l : ℤ) - m) ^ 2 + 4 * ((k : ℤ) - m) := by
    rwa [pdsDiscriminant_def] at hs
  have h2 : (2 : ℤ) ∣ ((s : ℤ) - ((l : ℤ) - m)) * ((s : ℤ) + ((l : ℤ) - m)) :=
    ⟨2 * ((k : ℤ) - m), by linarith⟩
  rcases Int.prime_two.dvd_or_dvd h2 with ⟨c, hc⟩ | ⟨c, hc⟩
  · exact ⟨(l : ℤ) - m + c, -c, by linarith, by linarith⟩
  · exact ⟨c, (l : ℤ) - m - c, by linarith, by linarith⟩

end CyclotomicHelpers

section CharacterMultiplicities

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

/-- For a regular `(v, k, l, m)`-partial difference set `D` whose discriminant satisfies
`(s : ℤ) ^ 2 = pdsDiscriminant k l m` and integers `r₁, r₂` with `2 * r₁ = l - m + s` and
`2 * r₂ = l - m - s`, every nontrivial character `φ : G →* Kˣ` into an integral domain `K` of
characteristic not `2` (`(2 : K) ≠ 0`) has `mulCharSum D φ = r₁` or `mulCharSum D φ = r₂`. -/
theorem IsRegularMulPDS.mulCharSum_eq_or_eq_of_sq_eq {K : Type*} [CommRing K] [IsDomain K]
    (h2 : (2 : K) ≠ 0) {v k l m s : ℕ} {D : Finset G} (hD : D.IsRegularMulPDS v k l m)
    (hs : (s : ℤ) ^ 2 = pdsDiscriminant k l m) {r₁ r₂ : ℤ}
    (hr₁ : 2 * r₁ = (l : ℤ) - m + s) (hr₂ : 2 * r₂ = (l : ℤ) - m - s)
    {φ : G →* Kˣ} (hφ : φ ≠ 1) :
    mulCharSum D φ = (r₁ : K) ∨ mulCharSum D φ = (r₂ : K) := by
  have hsq := PaperLib.Finset.IsRegularMulPDS.two_mul_charSum_sub_sq_eq hD hφ
  rw [← hs] at hsq
  push_cast at hsq
  have hfact : (2 * mulCharSum D φ - ((l : K) - (m : K)) - (s : K)) *
      (2 * mulCharSum D φ - ((l : K) - (m : K)) + (s : K)) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.mp hfact with hpos | hneg
  · left
    apply mul_left_cancel₀ h2
    have hcast := congrArg (Int.cast (R := K)) hr₁
    push_cast at hcast
    linear_combination hpos - hcast
  · right
    apply mul_left_cancel₀ h2
    have hcast := congrArg (Int.cast (R := K)) hr₂
    push_cast at hcast
    linear_combination hneg - hcast

/-- **Type II character-sum eigenvalues and multiplicity identity**: for any regular
`(v, k, l, m)`-partial difference set `D` in a finite abelian group `G` and any `s : ℕ` with
`0 < s` and `(s : ℤ) ^ 2 = pdsDiscriminant k l m`, there exist integer character eigenvalues
`r₁, r₂ : ℤ` and nonnegative multiplicities `f, g : ℕ` such that `2 * r₁ = l - m + s`,
`2 * r₂ = l - m - s`, `f + g = v - 1`, `k + f * r₁ + g * r₂ = 0`, and
`s * f = -k - (v - 1) * r₂`. -/
theorem IsRegularMulPDS.exists_charSum_multiplicities {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularMulPDS v k l m) {s : ℕ} (hs_pos : 0 < s)
    (hs : (s : ℤ) ^ 2 = pdsDiscriminant k l m) :
    ∃ r₁ r₂ : ℤ, 2 * r₁ = (l : ℤ) - m + s ∧ 2 * r₂ = (l : ℤ) - m - s ∧
      ∃ f g : ℕ, f + g = v - 1 ∧
        (k : ℤ) + (f : ℤ) * r₁ + (g : ℤ) * r₂ = 0 ∧
        (s : ℤ) * (f : ℤ) = -(k : ℤ) - ((v : ℤ) - 1) * r₂ := by
  classical
  obtain ⟨r₁, r₂, hr₁, hr₂⟩ := exists_eigenvalues_of_sq_eq_pdsDiscriminant hs
  have hdiff : r₁ - r₂ = (s : ℤ) := by linarith
  have _ : NeZero (Fintype.card G) := ⟨Fintype.card_ne_zero⟩
  have hexp : Monoid.exponent G ∣ Fintype.card G :=
    Monoid.exponent_dvd_of_forall_pow_eq_one fun _ ↦ pow_card_eq_one
  set K := CyclotomicField (Fintype.card G) ℚ
  let _ : Fintype (G →* Kˣ) := charFintypeOfExponentDvd G hexp
  have hr_ne : (r₁ : K) ≠ (r₂ : K) := by
    intro heq
    have hrr : r₁ = r₂ := Int.cast_injective heq
    omega
  set S : Finset (G →* Kˣ) := (univ : Finset (G →* Kˣ)).erase 1
  set F₁ : Finset (G →* Kˣ) := S.filter fun φ ↦ mulCharSum D φ = (r₁ : K)
  set F₂ : Finset (G →* Kˣ) := S.filter fun φ ↦ mulCharSum D φ = (r₂ : K)
  have hdisj : Disjoint F₁ F₂ :=
    disjoint_filter.mpr fun _ _ h1 h2 ↦ hr_ne (h1.symm.trans h2)
  have hunion : F₁ ∪ F₂ = S := by
    ext φ
    simp only [mem_union, mem_filter, F₁, F₂]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hS ↦ ?_⟩
    rcases hD.mulCharSum_eq_or_eq_of_sq_eq two_ne_zero hs hr₁ hr₂ (mem_erase.mp hS).1 with h1 | h2
    · exact Or.inl ⟨hS, h1⟩
    · exact Or.inr ⟨hS, h2⟩
  have hfg : #F₁ + #F₂ = v - 1 := by
    rw [← card_union_of_disjoint hdisj, hunion,
      card_erase_of_mem (mem_univ (1 : G →* Kˣ)), card_univ,
      card_char_eq_of_exponent_dvd G hexp, hD.1.card_group]
  have hZ : (k : ℤ) + (#F₁ : ℤ) * r₁ + (#F₂ : ℤ) * r₂ = 0 := by
    have hsum_all : ∑ φ : G →* Kˣ, mulCharSum D φ = 0 := by
      simp_rw [mulCharSum_def]
      rw [Finset.sum_comm,
        Finset.sum_congr rfl fun d _ ↦ sum_char_apply_eq_ite_of_exponent_dvd hexp d,
        Finset.sum_ite_eq', ite_eq_right_iff.mpr fun h ↦ (hD.one_notMem h).elim]
    have hF₁_sum : ∑ φ ∈ F₁, mulCharSum D φ = (#F₁ : K) * (r₁ : K) := by
      rw [Finset.sum_congr rfl fun φ hφ ↦ (mem_filter.mp hφ).2, Finset.sum_const, nsmul_eq_mul]
    have hF₂_sum : ∑ φ ∈ F₂, mulCharSum D φ = (#F₂ : K) * (r₂ : K) := by
      rw [Finset.sum_congr rfl fun φ hφ ↦ (mem_filter.mp hφ).2, Finset.sum_const, nsmul_eq_mul]
    have hS_sum : ∑ φ ∈ S, mulCharSum D φ = (#F₁ : K) * (r₁ : K) + (#F₂ : K) * (r₂ : K) := by
      rw [← hunion, sum_union hdisj, hF₁_sum, hF₂_sum]
    rw [← add_sum_erase (univ : Finset (G →* Kˣ)) (fun φ ↦ mulCharSum D φ) (mem_univ 1),
      mulCharSum_one, hD.1.card, hS_sum] at hsum_all
    apply (Int.cast_eq_zero (α := K)).mp
    push_cast
    linear_combination hsum_all
  have hv1 : 1 ≤ v := hD.1.card_group ▸ Fintype.card_pos
  have hfgZ : (#F₁ : ℤ) + (#F₂ : ℤ) = (v : ℤ) - 1 := by omega
  exact ⟨r₁, r₂, hr₁, hr₂, #F₁, #F₂, hfg, hZ, by nlinarith⟩

/-- **Ma's subgroup projection identity**: for any regular `(v, k, l, m)`-partial difference set `D`
in a finite abelian group `G`, any `s : ℕ` with `0 < s` and `(s : ℤ) ^ 2 = pdsDiscriminant k l m`,
and any subgroup `P : Subgroup G`, there exist `r₂ : ℤ` and `a : ℕ` with `2 * r₂ = l - m - s`,
`a < Fintype.card (G ⧸ P)`, and
`|G ⧸ P| * #(D.filter (· ∈ P)) = k + (|G ⧸ P| - 1) * r₂ + a * s`. -/
theorem IsRegularMulPDS.exists_quotient_charSum_count {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularMulPDS v k l m) {s : ℕ} (hs_pos : 0 < s)
    (hs : (s : ℤ) ^ 2 = pdsDiscriminant k l m) (P : Subgroup G) [DecidablePred (· ∈ P)] :
    ∃ (r₂ : ℤ) (a : ℕ), 2 * r₂ = (l : ℤ) - m - s ∧
      a < Fintype.card (G ⧸ P) ∧
      (Fintype.card (G ⧸ P) : ℤ) * (#(D.filter (· ∈ P)) : ℤ) =
        (k : ℤ) + ((Fintype.card (G ⧸ P) : ℤ) - 1) * r₂ + (a : ℤ) * (s : ℤ) := by
  classical
  obtain ⟨r₁, r₂, hr₁, hr₂⟩ := exists_eigenvalues_of_sq_eq_pdsDiscriminant hs
  have hdiff : r₁ - r₂ = (s : ℤ) := by linarith
  have _ : NeZero (Fintype.card G) := ⟨Fintype.card_ne_zero⟩
  set Q := G ⧸ P
  set q := Fintype.card Q
  have hq_pos : 1 ≤ q := Fintype.card_pos
  have hexpQ : Monoid.exponent Q ∣ Fintype.card G := by
    refine Monoid.exponent_dvd_of_forall_pow_eq_one fun y ↦ ?_
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective P y
    rw [← hg, ← map_pow, pow_card_eq_one, map_one]
  set K := CyclotomicField (Fintype.card G) ℚ
  let _ : Fintype (Q →* Kˣ) := charFintypeOfExponentDvd Q hexpQ
  have hr_ne : (r₁ : K) ≠ (r₂ : K) := by
    intro heq
    have hrr : r₁ = r₂ := Int.cast_injective heq
    omega
  set SQ : Finset (Q →* Kˣ) := (univ : Finset (Q →* Kˣ)).erase 1
  set A₁ : Finset (Q →* Kˣ) :=
    SQ.filter fun ψ ↦ mulCharSum D (ψ.comp (QuotientGroup.mk' P)) = (r₁ : K)
  set A₂ : Finset (Q →* Kˣ) :=
    SQ.filter fun ψ ↦ mulCharSum D (ψ.comp (QuotientGroup.mk' P)) = (r₂ : K)
  have hcomp_ne_one : ∀ {ψ : Q →* Kˣ}, ψ ≠ 1 → ψ.comp (QuotientGroup.mk' P) ≠ 1 := by
    intro ψ hψ h1
    apply hψ
    refine MonoidHom.ext fun y ↦ ?_
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective P y
    rw [← hg]
    exact congrArg (fun χ : G →* Kˣ ↦ χ g) h1
  have hdisj : Disjoint A₁ A₂ :=
    disjoint_filter.mpr fun _ _ h1 h2 ↦ hr_ne (h1.symm.trans h2)
  have hunion : A₁ ∪ A₂ = SQ := by
    ext ψ
    simp only [mem_union, mem_filter, A₁, A₂]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hSQ ↦ ?_⟩
    have hψ1 : ψ.comp (QuotientGroup.mk' P) ≠ 1 := hcomp_ne_one (mem_erase.mp hSQ).1
    rcases hD.mulCharSum_eq_or_eq_of_sq_eq two_ne_zero hs hr₁ hr₂ hψ1 with h1 | h2
    · exact Or.inl ⟨hSQ, h1⟩
    · exact Or.inr ⟨hSQ, h2⟩
  have hab : #A₁ + #A₂ = q - 1 := by
    rw [← card_union_of_disjoint hdisj, hunion,
      card_erase_of_mem (mem_univ (1 : Q →* Kˣ)), card_univ,
      card_char_eq_of_exponent_dvd Q hexpQ]
  refine ⟨r₂, #A₁, hr₂, by omega, ?_⟩
  have hproj_lhs :
      ∑ ψ : Q →* Kˣ, mulCharSum D (ψ.comp (QuotientGroup.mk' P)) =
        (q : K) * (#(D.filter (· ∈ P)) : K) := by
    simp_rw [mulCharSum_def, MonoidHom.comp_apply]
    rw [Finset.sum_comm]
    have hterm : ∀ d ∈ D,
        (∑ ψ : Q →* Kˣ, (ψ (QuotientGroup.mk' P d) : K)) =
          if d ∈ P then (q : K) else 0 := by
      intro d _
      rw [sum_char_apply_eq_ite_of_exponent_dvd hexpQ (QuotientGroup.mk' P d),
        QuotientGroup.mk'_apply]
      by_cases hdP : d ∈ P
      · have hmk : (d : G ⧸ P) = 1 := (QuotientGroup.eq_one_iff d).mpr hdP
        simp [hdP, hmk, q]
      · have hmk : (d : G ⧸ P) ≠ 1 := fun h ↦ hdP ((QuotientGroup.eq_one_iff d).mp h)
        simp [hdP, hmk]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hA₁_sum : ∑ ψ ∈ A₁, mulCharSum D (ψ.comp (QuotientGroup.mk' P)) = (#A₁ : K) * (r₁ : K) := by
    rw [Finset.sum_congr rfl fun ψ hψ ↦ (mem_filter.mp hψ).2, Finset.sum_const, nsmul_eq_mul]
  have hA₂_sum : ∑ ψ ∈ A₂, mulCharSum D (ψ.comp (QuotientGroup.mk' P)) = (#A₂ : K) * (r₂ : K) := by
    rw [Finset.sum_congr rfl fun ψ hψ ↦ (mem_filter.mp hψ).2, Finset.sum_const, nsmul_eq_mul]
  have hSQ_sum :
      ∑ ψ ∈ SQ, mulCharSum D (ψ.comp (QuotientGroup.mk' P)) =
        (#A₁ : K) * (r₁ : K) + (#A₂ : K) * (r₂ : K) := by
    rw [← hunion, sum_union hdisj, hA₁_sum, hA₂_sum]
  have hone : (1 : Q →* Kˣ).comp (QuotientGroup.mk' P) = 1 := by ext; rfl
  rw [← add_sum_erase (univ : Finset (Q →* Kˣ))
    (fun ψ ↦ mulCharSum D (ψ.comp (QuotientGroup.mk' P))) (mem_univ 1),
    hone, mulCharSum_one, hD.1.card, hSQ_sum] at hproj_lhs
  have hZ : (q : ℤ) * (#(D.filter (· ∈ P)) : ℤ) =
      (k : ℤ) + (#A₁ : ℤ) * r₁ + (#A₂ : ℤ) * r₂ := by
    apply Int.cast_injective (α := K)
    push_cast
    linear_combination -hproj_lhs
  have habZ : (#A₁ : ℤ) + (#A₂ : ℤ) = (q : ℤ) - 1 := by omega
  nlinarith

end CharacterMultiplicities

section AdditiveCharacterMultiplicities

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- **Additive Type II character-sum eigenvalues and multiplicity identity**: for any additive
regular `(v, k, l, m)`-partial difference set `D` in `G` and `s : ℕ` with `0 < s` and
`(s : ℤ) ^ 2 = pdsDiscriminant k l m`, there exist `r₁, r₂ : ℤ` and `f, g : ℕ` satisfying
`2 * r₁ = l - m + s`, `2 * r₂ = l - m - s`, `f + g = v - 1`, `k + f * r₁ + g * r₂ = 0`, and
`s * f = -k - (v - 1) * r₂`. -/
theorem IsRegularPDS.exists_charSum_multiplicities {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularPDS v k l m) {s : ℕ} (hs_pos : 0 < s)
    (hs : (s : ℤ) ^ 2 = pdsDiscriminant k l m) :
    ∃ r₁ r₂ : ℤ, 2 * r₁ = (l : ℤ) - m + s ∧ 2 * r₂ = (l : ℤ) - m - s ∧
      ∃ f g : ℕ, f + g = v - 1 ∧
        (k : ℤ) + (f : ℤ) * r₁ + (g : ℤ) * r₂ = 0 ∧
        (s : ℤ) * (f : ℤ) = -(k : ℤ) - ((v : ℤ) - 1) * r₂ :=
  (isRegularMulPDS_map_ofAdd_iff.mpr hD).exists_charSum_multiplicities hs_pos hs

/-- **Additive Ma's subgroup projection identity**: for any additive regular `(v, k, l, m)`-partial
difference set `D` in `G`, any `s : ℕ` with `0 < s` and `(s : ℤ) ^ 2 = pdsDiscriminant k l m`, and
any additive subgroup `P : AddSubgroup G`, there exist `r₂ : ℤ` and `a : ℕ` with
`2 * r₂ = l - m - s`, `a < Fintype.card (G ⧸ P)`, and
`|G ⧸ P| * #(D.filter (· ∈ P)) = k + (|G ⧸ P| - 1) * r₂ + a * s`. -/
theorem IsRegularPDS.exists_quotient_charSum_count {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularPDS v k l m) {s : ℕ} (hs_pos : 0 < s)
    (hs : (s : ℤ) ^ 2 = pdsDiscriminant k l m) (P : AddSubgroup G) [DecidablePred (· ∈ P)] :
    ∃ (r₂ : ℤ) (a : ℕ), 2 * r₂ = (l : ℤ) - m - s ∧
      a < Fintype.card (G ⧸ P) ∧
      (Fintype.card (G ⧸ P) : ℤ) * (#(D.filter (· ∈ P)) : ℤ) =
        (k : ℤ) + ((Fintype.card (G ⧸ P) : ℤ) - 1) * r₂ + (a : ℤ) * (s : ℤ) := by
  let Pm : Subgroup (Multiplicative G) := Subgroup.toAddSubgroup'.symm P
  let _ : DecidablePred (· ∈ Pm) := fun x ↦ ‹DecidablePred (· ∈ P)› (Multiplicative.toAdd x)
  obtain ⟨r₂, a, hr₂, ha, hproj⟩ :=
    (isRegularMulPDS_map_ofAdd_iff.mpr hD).exists_quotient_charSum_count hs_pos hs Pm
  have hPcard : Nat.card Pm = Nat.card P :=
    Nat.card_congr (Equiv.subtypeEquiv Multiplicative.toAdd fun _ ↦ Iff.rfl)
  have hPpos : 0 < Nat.card P := Nat.card_pos
  have hQcard : Fintype.card (Multiplicative G ⧸ Pm) = Fintype.card (G ⧸ P) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    have hmul : Nat.card (Multiplicative G ⧸ Pm) * Nat.card P =
        Nat.card (G ⧸ P) * Nat.card P := by
      rw [← hPcard, ← Subgroup.card_eq_card_quotient_mul_card_subgroup Pm,
        Nat.card_congr Multiplicative.toAdd,
        AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup P, hPcard]
    nlinarith
  have hfilt :
      #((D.map Multiplicative.ofAdd.toEmbedding).filter (· ∈ Pm)) = #(D.filter (· ∈ P)) := by
    rw [Finset.filter_map, Finset.card_map]
    rfl
  rw [hQcard] at ha hproj
  rw [hfilt] at hproj
  exact ⟨r₂, a, hr₂, ha, hproj⟩

end AdditiveCharacterMultiplicities

section OneTwoClassification

private lemma eq_of_five_le_and_dvd_sixty_three {s : ℕ} (hs5 : 5 ≤ s) (hdvd : s ∣ 63) :
    s = 7 ∨ s = 9 ∨ s = 21 ∨ s = 63 := by
  rcases hdvd with ⟨t, ht⟩
  have ht1 : 1 ≤ t := by nlinarith
  have ht12 : t ≤ 12 := by nlinarith
  interval_cases t <;> omega

private lemma false_of_coprime_quotient_projection {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {v k s m q : ℕ} {D : Finset G} (hD : D.IsRegularMulPDS v k 1 2)
    (hs_pos : 0 < s) (hs : (s : ℤ) ^ 2 = pdsDiscriminant k 1 2)
    (hvmq : v = m * q) (hcop : Nat.Coprime m q)
    (himp : ∀ (r₂ : ℤ) (a c : ℕ), 2 * r₂ = -1 - (s : ℤ) → a < q →
      (q : ℤ) * (c : ℤ) = (k : ℤ) + ((q : ℤ) - 1) * r₂ + (a : ℤ) * (s : ℤ) → False) :
    False := by
  classical
  have hcard : Fintype.card G = m * q := hD.1.card_group.trans hvmq
  obtain ⟨P, -, hQ⟩ := CommGroup.exists_subgroup_card_eq_of_card_eq_mul_coprime hcard hcop
  rw [Nat.card_eq_fintype_card] at hQ
  obtain ⟨r₂, a, hr₂, ha, hproj⟩ := hD.exists_quotient_charSum_count hs_pos hs P
  rw [hQ] at ha hproj
  exact himp r₂ a #(D.filter (· ∈ P)) (by omega) ha hproj

/-- **Classification of regular `(2n^2 + 1, 2n, 1, 2)`-partial difference sets for `n ≥ 3`**
(Berlekamp--van Lint--Seidel; Ma): if a finite multiplicative abelian group `G` contains a regular
`(2n^2 + 1, 2n, 1, 2)`-partial difference set with `3 ≤ n`, then `n = 11`. -/
theorem IsRegularMulPDS.eq_eleven_of_three_le_one_two {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {n : ℕ} (hn : 3 ≤ n) {D : Finset G}
    (hD : D.IsRegularMulPDS (2 * n ^ 2 + 1) (2 * n) 1 2) :
    n = 11 := by
  have hv : 2 ≤ 2 * n ^ 2 + 1 := by nlinarith
  have hdisc_val : pdsDiscriminant (2 * n) 1 2 = 8 * (n : ℤ) - 7 := by
    rw [pdsDiscriminant_def]
    push_cast
    ring
  have hdisc_ne : pdsDiscriminant (2 * n) 1 2 ≠ ((2 * n ^ 2 + 1 : ℕ) : ℤ) := by
    rw [hdisc_val]
    push_cast
    intro heq
    have hsq : 2 * ((n : ℤ) - 2) ^ 2 = 0 := by linear_combination -heq
    have hn3 : (3 : ℤ) ≤ (n : ℤ) := Nat.ofNat_le_cast.mpr hn
    nlinarith
  have htypeII :=
    PaperLib.Finset.IsRegularMulPDS.isTypeIIMulPDS_of_pdsDiscriminant_ne hD hv hdisc_ne
  obtain ⟨s, hs⟩ : ∃ s : ℕ, (s : ℤ) ^ 2 = pdsDiscriminant (2 * n) 1 2 := by
    rcases htypeII.2 with ⟨z, hz⟩
    exact ⟨z.natAbs, by rw [Int.natAbs_sq, sq, ← hz]⟩
  have hs_eq : (s : ℤ) ^ 2 = 8 * (n : ℤ) - 7 := hs.trans hdisc_val
  have hs5 : 5 ≤ s := by
    by_contra hlt
    have hs4 : (s : ℤ) ≤ 4 := by omega
    have hs0 : (0 : ℤ) ≤ (s : ℤ) := Nat.cast_nonneg s
    have hn3 : (3 : ℤ) ≤ (n : ℤ) := Nat.ofNat_le_cast.mpr hn
    nlinarith
  have hs_pos : 0 < s := by omega
  obtain ⟨r₁, r₂, -, hr₂, f, g, -, -, hsf⟩ := hD.exists_charSum_multiplicities hs_pos hs
  have hdiv63 : s ∣ 63 := by
    push_cast at hsf hr₂
    have hsf1 : (s : ℤ) * (f : ℤ) = (n : ℤ) ^ 2 * ((s : ℤ) + 1) - 2 * (n : ℤ) := by
      linear_combination hsf - (n : ℤ) ^ 2 * hr₂
    have h8n : 8 * (n : ℤ) = (s : ℤ) ^ 2 + 7 := by linarith
    have h64 : 64 * ((s : ℤ) * (f : ℤ)) =
        ((s : ℤ) ^ 2 + 7) ^ 2 * ((s : ℤ) + 1) - 16 * ((s : ℤ) ^ 2 + 7) := by
      calc 64 * ((s : ℤ) * (f : ℤ))
          = (8 * (n : ℤ)) ^ 2 * ((s : ℤ) + 1) - 16 * (8 * (n : ℤ)) := by
              linear_combination 64 * hsf1
        _ = ((s : ℤ) ^ 2 + 7) ^ 2 * ((s : ℤ) + 1) - 16 * ((s : ℤ) ^ 2 + 7) := by rw [h8n]
    have hpoly : (63 : ℤ) =
        (s : ℤ) * (((s : ℤ) ^ 2 + 7) ^ 2 + (s : ℤ) ^ 3 - 2 * (s : ℤ) - 64 * (f : ℤ)) := by
      linear_combination h64
    exact Int.ofNat_dvd.mp ⟨((s : ℤ) ^ 2 + 7) ^ 2 + (s : ℤ) ^ 3 - 2 * (s : ℤ) - 64 * (f : ℤ),
      hpoly⟩
  rcases eq_of_five_le_and_dvd_sixty_three hs5 hdiv63 with rfl | rfl | rfl | rfl
  · exfalso
    have hn7 : n = 7 := by omega
    subst hn7
    exact false_of_coprime_quotient_projection hD hs_pos hs (m := 11) (q := 9) (by omega)
      (by decide) fun r₂ a c hr₂' ha hproj ↦ by omega
  · omega
  · exfalso
    have hn56 : n = 56 := by omega
    subst hn56
    exact false_of_coprime_quotient_projection hD hs_pos hs (m := 153) (q := 41) (by omega)
      (by decide) fun r₂ a c hr₂' ha hproj ↦ by omega
  · exfalso
    have hn497 : n = 497 := by omega
    subst hn497
    have hcop63 : Nat.Coprime 243 2033 := by
      rw [show (243 : ℕ) = 3 ^ 5 by omega]
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three |>.mpr (by omega)).pow_left 5
    exact false_of_coprime_quotient_projection hD hs_pos hs (m := 243) (q := 2033) (by omega)
      hcop63 fun r₂ a c hr₂' ha hproj ↦ by omega

/-- **Classification of regular `(2n^2 + 1, 2n, 1, 2)`-partial difference sets for `n ≥ 1`**
(Berlekamp--van Lint--Seidel; Ma): if a finite multiplicative abelian group `G` contains a regular
`(2n^2 + 1, 2n, 1, 2)`-partial difference set with `1 ≤ n`, then `n = 1`, `n = 2`, or `n = 11`. -/
theorem IsRegularMulPDS.eq_one_or_two_or_eleven_of_one_two {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {n : ℕ} (hn : 1 ≤ n) {D : Finset G}
    (hD : D.IsRegularMulPDS (2 * n ^ 2 + 1) (2 * n) 1 2) :
    n = 1 ∨ n = 2 ∨ n = 11 := by
  by_cases h3 : 3 ≤ n
  · exact Or.inr (Or.inr (hD.eq_eleven_of_three_le_one_two h3))
  · omega

/-- **Additive classification of regular `(2n^2 + 1, 2n, 1, 2)`-partial difference sets (`n ≥ 3`)**:
if a finite additive abelian group `G` contains a regular `(2n^2 + 1, 2n, 1, 2)`-partial difference
set with `3 ≤ n`, then `n = 11`. -/
theorem IsRegularPDS.eq_eleven_of_three_le_one_two {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {n : ℕ} (hn : 3 ≤ n) {D : Finset G}
    (hD : D.IsRegularPDS (2 * n ^ 2 + 1) (2 * n) 1 2) :
    n = 11 :=
  (isRegularMulPDS_map_ofAdd_iff.mpr hD).eq_eleven_of_three_le_one_two hn

/-- **Additive classification of regular `(2n^2 + 1, 2n, 1, 2)`-partial difference sets (`n ≥ 1`)**:
if a finite additive abelian group `G` contains a regular `(2n^2 + 1, 2n, 1, 2)`-partial difference
set with `1 ≤ n`, then `n = 1`, `n = 2`, or `n = 11`. -/
theorem IsRegularPDS.eq_one_or_two_or_eleven_of_one_two {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {n : ℕ} (hn : 1 ≤ n) {D : Finset G}
    (hD : D.IsRegularPDS (2 * n ^ 2 + 1) (2 * n) 1 2) :
    n = 1 ∨ n = 2 ∨ n = 11 :=
  (isRegularMulPDS_map_ofAdd_iff.mpr hD).eq_one_or_two_or_eleven_of_one_two hn

end OneTwoClassification

section Witnesses

/-- Positive `n = 1` witness: `{1, 2} ⊆ ZMod 3` is a regular `(3, 2, 1, 2)`-partial difference
set. -/
theorem isRegularPDS_one_two_zmod_three :
    ({1, 2} : Finset (ZMod 3)).IsRegularPDS 3 2 1 2 := by
  refine ⟨?_, by decide, ?_⟩
  · rw [isPartialDifferenceSet_iff, ZMod.card 3]; decide
  · rw [isNegClosed_iff]; decide

/-- Multiplicative `n = 1` witness on `Multiplicative (ZMod 3)`. -/
theorem isRegularMulPDS_one_two_zmod_three :
    (({1, 2} : Finset (ZMod 3)).map Multiplicative.ofAdd.toEmbedding).IsRegularMulPDS 3 2 1 2 :=
  isRegularMulPDS_map_ofAdd_iff.mpr isRegularPDS_one_two_zmod_three

/-- Positive `n = 2` witness: the Hamming cross `{(1, 0), (2, 0), (0, 1), (0, 2)} ⊆ ZMod 3 × ZMod 3`
is a regular `(9, 4, 1, 2)`-partial difference set. -/
theorem isRegularPDS_hamming_zmod_three_prod :
    ({(1, 0), (2, 0), (0, 1), (0, 2)} : Finset (ZMod 3 × ZMod 3)).IsRegularPDS 9 4 1 2 := by
  refine ⟨?_, by decide, ?_⟩
  · rw [isPartialDifferenceSet_iff, Fintype.card_prod, ZMod.card 3]; decide
  · rw [isNegClosed_iff]; decide

/-- Multiplicative `n = 2` witness on `Multiplicative (ZMod 3 × ZMod 3)`. -/
theorem isRegularMulPDS_hamming_zmod_three_prod :
    (({(1, 0), (2, 0), (0, 1), (0, 2)} : Finset (ZMod 3 × ZMod 3)).map
      Multiplicative.ofAdd.toEmbedding).IsRegularMulPDS 9 4 1 2 :=
  isRegularMulPDS_map_ofAdd_iff.mpr isRegularPDS_hamming_zmod_three_prod

/-- Negative `n = 3` witness: no finite additive abelian group contains a regular
`(19, 6, 1, 2)`-partial difference set. -/
theorem not_exists_isRegularPDS_nineteen_six_one_two.{u} :
    ¬ ∃ (G : Type u) (_ : AddCommGroup G) (_ : Fintype G) (_ : DecidableEq G) (D : Finset G),
      D.IsRegularPDS 19 6 1 2 := by
  rintro ⟨G, _, _, _, D, hD⟩
  have h3 : (3 : ℕ) = 11 := hD.eq_eleven_of_three_le_one_two (n := 3) (le_refl 3)
  omega

/-- Negative `n = 3` multiplicative witness: no finite multiplicative abelian group contains a
regular `(19, 6, 1, 2)`-partial difference set. -/
theorem not_exists_isRegularMulPDS_nineteen_six_one_two.{u} :
    ¬ ∃ (G : Type u) (_ : CommGroup G) (_ : Fintype G) (_ : DecidableEq G) (D : Finset G),
      D.IsRegularMulPDS 19 6 1 2 := by
  rintro ⟨G, _, _, _, D, hD⟩
  have h3 : (3 : ℕ) = 11 := hD.eq_eleven_of_three_le_one_two (n := 3) (le_refl 3)
  omega

end Witnesses

end Finset
