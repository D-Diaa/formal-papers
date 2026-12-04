module

public import PaperLib.GroupTheory.PropertyTau.Family

import PaperLib.Meta.Megatheorem

/-!
# Congruence Property `(τ)` for `SL(ι, ℤ)` and Arithmetic Expander Corollaries

This module develops congruence property `(τ)` for the integral special linear groups
`SL(ι, ℤ)` and its arithmetic expander consequences:

1. **Base cases, non-degeneracy, and sharpness under standard Lean axioms**:
   - Rank `≤ 1` base cases `Matrix.SpecialLinearGroup.hasPropertyTauWRT_congruenceFamily_punit`
     and `Matrix.SpecialLinearGroup.hasPropertyTauWRT_congruenceFamily_empty` in every universe.
   - Non-degeneracy `Matrix.SpecialLinearGroup.nontrivial_specialLinearGroup_int`,
     `Matrix.SpecialLinearGroup.principalCongruenceSubgroupZMod_ne_top_of_two_le`, and
     `Matrix.SpecialLinearGroup.nontrivial_sanovSubgroup`.
   - Sharpness counterexamples showing that unrestricted property `(τ)` fails for `sanovSubgroup`
     and `FreeGroup (Fin 2)`, and that the generating hypothesis `Subgroup.closure ↑S = ⊤` is
     necessary for family `(τ)`-pairs and uniform congruence Cheeger expansion.
2. **Selberg–Kazhdan–Lubotzky congruence property `(τ)` pillar (`megatheorem`)**:
   - `Matrix.SpecialLinearGroup.hasPropertyTauWRT_congruenceFamily_int`: for every finite
     decidable index type `ι` with `2 ≤ Fintype.card ι`, `SL(ι, ℤ)` has property `(τ)` with
     respect to `congruenceFamily ι` (Selberg 1965 for `|ι| = 2`; Kazhdan 1967 for `|ι| ≥ 3`;
     Lubotzky 1994, Theorem 4.3.2).
3. **Unconditional `@[megatheorem_corollary]` consequences**:
   - All-rank congruence property `(τ)` for both `congruenceFamily ι` and
     `{Γ | IsCongruenceSubgroup Γ}`.
   - Uniform generating-set `(τ)`-pairs and Cheeger edge-boundary expansion across all congruence
     coset spaces `SL(ι, ℤ) ⧸ K` and principal congruence quotients `SL(ι, ℤ) ⧸ Γ(N)`.
   - Lubotzky's Sanov free-group congruence expanders (Lubotzky 1994, Example 4.3.3) on
     `sanovSubgroup` and `FreeGroup (Fin 2)`.

## Main results

* `Matrix.SpecialLinearGroup.hasPropertyTauWRT_congruenceFamily_punit`,
  `Matrix.SpecialLinearGroup.hasPropertyTauWRT_congruenceFamily_empty`,
  `Matrix.SpecialLinearGroup.nontrivial_specialLinearGroup_int`,
  `Matrix.SpecialLinearGroup.principalCongruenceSubgroupZMod_ne_top_of_two_le`,
  `Matrix.SpecialLinearGroup.nontrivial_sanovSubgroup`,
  `Matrix.SpecialLinearGroup.not_hasPropertyTau_sanovSubgroup`,
  `Matrix.SpecialLinearGroup.not_hasPropertyTau_freeGroup_fin_two`,
  `Matrix.SpecialLinearGroup.not_exists_isFamilyTauPair_congruenceFamily_singleton_one`,
  `Matrix.SpecialLinearGroup.not_exists_congruence_cheeger_expansion_singleton_one`:
  base cases, non-degeneracy, and hypothesis-sharpness results under standard Lean axioms.
* `Matrix.SpecialLinearGroup.hasPropertyTauWRT_congruenceFamily_int`: canonical `megatheorem`
  pillar for congruence property `(τ)` of `SL(ι, ℤ)` when `2 ≤ Fintype.card ι`.
* `Matrix.SpecialLinearGroup.hasPropertyTauWRT_congruenceFamily_int_all`,
  `Matrix.SpecialLinearGroup.hasPropertyTauWRT_isCongruenceSubgroup_int`: unconditional all-rank
  `@[megatheorem_corollary]` congruence property `(τ)`.
* `Matrix.SpecialLinearGroup.exists_isFamilyTauPair_congruenceFamily_of_closure_eq_top`,
  `Matrix.SpecialLinearGroup.exists_congruence_cheeger_expansion_of_closure_eq_top`,
  `Matrix.SpecialLinearGroup.exists_principalCongruence_cheeger_expansion_of_closure_eq_top`:
  uniform Cheeger edge-boundary expansion across all congruence quotients of `SL(ι, ℤ)`.
* `Matrix.SpecialLinearGroup.hasPropertyTauWRT_sanovSubgroup_congruence`,
  `Matrix.SpecialLinearGroup.hasPropertyTauWRT_freeGroup_fin_two_sanovCongruence`,
  `Matrix.SpecialLinearGroup.exists_sanovSubgroup_congruence_cheeger_expansion`: congruence
  property `(τ)` and uniform 2-generator Cheeger expansion on Sanov's free subgroup `sanovSubgroup`
  and `FreeGroup (Fin 2)`.

## References

* A. Selberg, *On the estimation of Fourier coefficients of modular forms*, in *Theory of Numbers*,
  Proc. Sympos. Pure Math. **VIII**, Amer. Math. Soc., Providence, RI, 1965, pp. 1–15,
  DOI: `10.1090/pspum/008/0182610`.
* D. A. Kazhdan, *Connection of the dual space of a group with the structure of its closed
  subgroups*, Funct. Anal. Appl. **1** (1967), 63–65, DOI: `10.1007/BF01075866`.
* A. Lubotzky, *Discrete Groups, Expanding Graphs and Invariant Measures*, Progress in
  Mathematics **125**, Birkhäuser, Basel, 1994, Theorem 4.3.2 and Example 4.3.3,
  DOI: `10.1007/978-3-0346-0332-4`.
* B. Bekka, P. de la Harpe, and A. Valette, *Kazhdan's Property (T)*, New Mathematical
  Monographs **11**, Cambridge University Press, Cambridge, 2008,
  DOI: `10.1017/CBO9780511542749`.

## Tags

property tau, congruence subgroups, special linear group, expanders, Sanov subgroup
-/

public section

open scoped Pointwise

namespace Matrix.SpecialLinearGroup

section BaseCasesAndSharpness

universe u

/-- **Rank-`1` base case (under standard Lean axioms):** `SL(PUnit, ℤ)` has congruence property
`(τ)` in every universe `u`. -/
theorem hasPropertyTauWRT_congruenceFamily_punit :
    Group.HasPropertyTauWRT (Matrix.SpecialLinearGroup PUnit.{u + 1} ℤ)
      (congruenceFamily PUnit.{u + 1}) :=
  hasPropertyTauWRT_congruenceFamily_of_card_le_one (by simp)

/-- **Rank-`0` base case (under standard Lean axioms):** `SL(PEmpty, ℤ)` has congruence property
`(τ)` in every universe `u`. -/
theorem hasPropertyTauWRT_congruenceFamily_empty :
    Group.HasPropertyTauWRT (Matrix.SpecialLinearGroup PEmpty.{u + 1} ℤ)
      (congruenceFamily PEmpty.{u + 1}) :=
  hasPropertyTauWRT_congruenceFamily_of_card_le_one (by simp)

/-- **Non-degeneracy of `SL(ι, ℤ)` (under standard Lean axioms):** whenever `2 ≤ Fintype.card ι`,
`SL(ι, ℤ)` is nontrivial, witnessed by an elementary integer transvection `1 + E_{ij}`. -/
theorem nontrivial_specialLinearGroup_int {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : 2 ≤ Fintype.card ι) :
    Nontrivial (Matrix.SpecialLinearGroup ι ℤ) := by
  have h1lt : 1 < Fintype.card ι := by omega
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card h1lt
  refine ⟨⟨⟨_root_.Matrix.transvection i j (1 : ℤ),
    _root_.Matrix.det_transvection_of_ne i j hij 1⟩, 1, ?_⟩⟩
  intro hEq
  have hij_eq := congrArg (fun g : Matrix.SpecialLinearGroup ι ℤ ↦ (g : Matrix ι ι ℤ) i j) hEq
  simp [_root_.Matrix.transvection, hij] at hij_eq

/-- **Properness of principal congruence subgroups (under standard Lean axioms):** for every
`ι` with `2 ≤ Fintype.card ι` and every level `N ≥ 2`, `principalCongruenceSubgroupZMod ι N ≠ ⊤`. -/
theorem principalCongruenceSubgroupZMod_ne_top_of_two_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : 2 ≤ Fintype.card ι) {N : ℕ} (hN : 2 ≤ N) :
    principalCongruenceSubgroupZMod ι N ≠ ⊤ := by
  have h1lt : 1 < Fintype.card ι := by omega
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card h1lt
  let g : Matrix.SpecialLinearGroup ι ℤ :=
    ⟨_root_.Matrix.transvection i j (1 : ℤ), _root_.Matrix.det_transvection_of_ne i j hij 1⟩
  intro htop
  have hg : g ∈ principalCongruenceSubgroupZMod ι N := htop.symm ▸ Subgroup.mem_top g
  have hdvd : (N : ℤ) ∣ ((g : Matrix ι ι ℤ) i j - (1 : Matrix ι ι ℤ) i j) :=
    (mem_principalCongruenceSubgroupZMod_iff_dvd.mp hg) i j
  have hval : (g : Matrix ι ι ℤ) i j - (1 : Matrix ι ι ℤ) i j = 1 := by
    simp [g, _root_.Matrix.transvection, hij]
  rw [hval] at hdvd
  have hle : (N : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd
  omega

/-- **Non-degeneracy of Sanov's free subgroup (under standard Lean axioms):** `sanovSubgroup`
is nontrivial (`sanovEquiv (FreeGroup.of 0) ≠ 1`). -/
theorem nontrivial_sanovSubgroup : Nontrivial sanovSubgroup := by
  refine ⟨⟨sanovEquiv (FreeGroup.of 0), 1, fun hEq ↦ ?_⟩⟩
  have h01 : (FreeGroup.of (0 : Fin 2) : FreeGroup (Fin 2)) = 1 :=
    sanovEquiv.injective (hEq.trans (map_one sanovEquiv).symm)
  have hl := congrArg (FreeGroup.lift ![Multiplicative.ofAdd (1 : ℤ), 1]) h01
  simp at hl

/-- **Sharpness of congruence restriction on `FreeGroup (Fin 2)` (under standard Lean axioms):**
the rank-`2` free group does *not* have unrestricted property `(τ)`. -/
theorem not_hasPropertyTau_freeGroup_fin_two : ¬ Group.HasPropertyTau (FreeGroup (Fin 2)) := by
  intro hτ
  let π : FreeGroup (Fin 2) →* Multiplicative ℤ := FreeGroup.lift ![Multiplicative.ofAdd 1, 1]
  have hπ_surj : Function.Surjective π := fun z ↦
    ⟨FreeGroup.of 0 ^ Multiplicative.toAdd z, Multiplicative.toAdd.injective (by simp [π])⟩
  exact Group.not_hasPropertyTau_multiplicative_int (hτ.of_surjective hπ_surj)

/-- **Sharpness of congruence restriction on `sanovSubgroup` (under standard Lean axioms):**
although `sanovSubgroup` has congruence property `(τ)`, it does *not* have unrestricted
property `(τ)`. -/
theorem not_hasPropertyTau_sanovSubgroup : ¬ Group.HasPropertyTau sanovSubgroup := fun hτ ↦
  not_hasPropertyTau_freeGroup_fin_two ((sanovEquiv.hasPropertyTau_iff).mpr hτ)

private lemma two_le_card_sl2_quot_gamma_two :
    2 ≤ Nat.card (Matrix.SpecialLinearGroup (Fin 2) ℤ ⧸
      principalCongruenceSubgroupZMod (Fin 2) 2) := by
  let g : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 1; 0, 1], by decide⟩
  have hg_not_mem : g ∉ principalCongruenceSubgroupZMod (Fin 2) 2 := by
    intro hg
    have hdvd : (2 : ℤ) ∣ ((g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 -
        (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 1) :=
      (mem_principalCongruenceSubgroupZMod_iff_dvd.mp hg) 0 1
    simp [g] at hdvd
  have hnt : Nontrivial (Matrix.SpecialLinearGroup (Fin 2) ℤ ⧸
      principalCongruenceSubgroupZMod (Fin 2) 2) :=
    ⟨⟨(g : Matrix.SpecialLinearGroup (Fin 2) ℤ ⧸
        principalCongruenceSubgroupZMod (Fin 2) 2), 1, by
      rwa [ne_eq, QuotientGroup.eq_one_iff]⟩⟩
  have : Finite (Matrix.SpecialLinearGroup (Fin 2) ℤ ⧸
      principalCongruenceSubgroupZMod (Fin 2) 2) := Subgroup.finite_quotient_of_finiteIndex
  exact Finite.one_lt_card

/-- **Sharpness of the generating hypothesis for `(τ)`-pairs (under standard Lean axioms):** the
non-generating singleton `{1}` is not a `(τ)`-pair for `congruenceFamily (Fin 2)`. -/
theorem not_exists_isFamilyTauPair_congruenceFamily_singleton_one :
    ¬ ∃ ε : ℝ, Group.IsFamilyTauPair (congruenceFamily (Fin 2))
      ({1} : Finset (Matrix.SpecialLinearGroup (Fin 2) ℤ)) ε := by
  rintro ⟨ε, hτ⟩
  have hcard := two_le_card_sl2_quot_gamma_two
  let A : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ ⧸
      principalCongruenceSubgroupZMod (Fin 2) 2) :=
    {(1 : Matrix.SpecialLinearGroup (Fin 2) ℤ ⧸
      principalCongruenceSubgroupZMod (Fin 2) 2)}
  have hA_card : A.ncard = 1 := Set.ncard_singleton _
  have hbound := hτ.coset_cheeger_expansion
    ⟨principalCongruenceSubgroupZMod (Fin 2) 2,
      principalCongruenceSubgroupZMod_mem_congruenceFamily 2, inferInstance, le_rfl⟩
    (A := A) (by omega)
  simp only [Finset.sum_singleton, one_smul, sdiff_self, Set.bot_eq_empty, Set.ncard_empty,
    Nat.cast_zero, hA_card, Nat.cast_one, mul_one] at hbound
  have hε : 0 < ε := hτ.pos
  nlinarith [sq_pos_of_pos hε]

/-- **Sharpness of the generating hypothesis for congruence Cheeger expansion (under standard Lean
axioms):** without `Subgroup.closure ↑S = ⊤`, `S = {1}` admits no positive Cheeger constant across
congruence quotients of `SL(Fin 2, ℤ)`. -/
theorem not_exists_congruence_cheeger_expansion_singleton_one :
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ (K : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)), IsCongruenceSubgroup K →
        ∀ (A : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ ⧸ K)),
          2 * A.ncard ≤ Nat.card (Matrix.SpecialLinearGroup (Fin 2) ℤ ⧸ K) →
            c * (A.ncard : ℝ) ≤
              ∑ s ∈ ({1} : Finset (Matrix.SpecialLinearGroup (Fin 2) ℤ)),
                (((s • A) \ A).ncard : ℝ) := by
  rintro ⟨c, hc, hbound⟩
  have hcard := two_le_card_sl2_quot_gamma_two
  let A : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ ⧸
      principalCongruenceSubgroupZMod (Fin 2) 2) :=
    {(1 : Matrix.SpecialLinearGroup (Fin 2) ℤ ⧸
      principalCongruenceSubgroupZMod (Fin 2) 2)}
  have hA_card : A.ncard = 1 := Set.ncard_singleton _
  have hc_le := hbound (principalCongruenceSubgroupZMod (Fin 2) 2)
    (isCongruenceSubgroup_principalCongruenceSubgroupZMod 2) A (by omega)
  simp only [Finset.sum_singleton, one_smul, sdiff_self, Set.bot_eq_empty, Set.ncard_empty,
    Nat.cast_zero, hA_card, Nat.cast_one, mul_one] at hc_le
  linarith

end BaseCasesAndSharpness

/-- **Selberg–Kazhdan–Lubotzky Congruence Property `(τ)` for `SL(ι, ℤ)`** (A. Selberg, *On the
estimation of Fourier coefficients of modular forms*, Proc. Sympos. Pure Math. **VIII**, Amer.
Math. Soc., Providence, RI, 1965, pp. 1–15, DOI: `10.1090/pspum/008/0182610`, for `|ι| = 2`;
D. A. Kazhdan, *Connection of the dual space of a group with the structure of its closed
subgroups*, *Funct. Anal. Appl.* **1** (1967), 63–65, DOI: `10.1007/BF01075866`, for `|ι| ≥ 3`;
A. Lubotzky, *Discrete Groups, Expanding Graphs and Invariant Measures*, Progress in Mathematics
**125**, Birkhäuser, Basel, 1994, Theorem 4.3.2, DOI: `10.1007/978-3-0346-0332-4`): for every
finite decidable index type `ι` with `2 ≤ Fintype.card ι`, the arithmetic group `SL(ι, ℤ)` has
Lubotzky's property `(τ)` with respect to its principal congruence subgroup family
`congruenceFamily ι`. -/
megatheorem hasPropertyTauWRT_congruenceFamily_int
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hι : 2 ≤ Fintype.card ι) :
    Group.HasPropertyTauWRT (Matrix.SpecialLinearGroup ι ℤ)
      (Matrix.SpecialLinearGroup.congruenceFamily ι)

section Corollaries

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (ι) in
/-- **All-rank congruence property `(τ)` for `SL(ι, ℤ)` (`congruenceFamily` form).** Combining the
base case `hasPropertyTauWRT_congruenceFamily_of_card_le_one` (`|ι| ≤ 1`, proved under standard
Lean axioms) with `hasPropertyTauWRT_congruenceFamily_int` (`2 ≤ |ι|`) establishes congruence
property `(τ)` for every finite index type `ι`. -/
@[megatheorem_corollary]
theorem hasPropertyTauWRT_congruenceFamily_int_all :
    Group.HasPropertyTauWRT (Matrix.SpecialLinearGroup ι ℤ) (congruenceFamily ι) := by
  rcases le_or_gt (Fintype.card ι) 1 with hle | hgt
  · exact hasPropertyTauWRT_congruenceFamily_of_card_le_one hle
  · exact hasPropertyTauWRT_congruenceFamily_int hgt

variable (ι) in
/-- **All-rank congruence property `(τ)` for `SL(ι, ℤ)` (`IsCongruenceSubgroup` form).** -/
@[megatheorem_corollary]
theorem hasPropertyTauWRT_isCongruenceSubgroup_int :
    Group.HasPropertyTauWRT (Matrix.SpecialLinearGroup ι ℤ) {Γ | IsCongruenceSubgroup Γ} :=
  (hasPropertyTauWRT_isCongruenceSubgroup_iff ι).mpr (hasPropertyTauWRT_congruenceFamily_int_all ι)

/-- **Generating-set congruence `(τ)`-pair for `SL(ι, ℤ)`.** Every finite generating set `S` of
`SL(ι, ℤ)` admits `ε > 0` such that `(S, ε)` is a family `(τ)`-pair for `congruenceFamily ι`. -/
@[megatheorem_corollary]
theorem exists_isFamilyTauPair_congruenceFamily_of_closure_eq_top
    {S : Finset (Matrix.SpecialLinearGroup ι ℤ)}
    (hS : Subgroup.closure (S : Set (Matrix.SpecialLinearGroup ι ℤ)) = ⊤) :
    ∃ ε : ℝ, Group.IsFamilyTauPair (congruenceFamily ι) S ε :=
  (hasPropertyTauWRT_congruenceFamily_int_all ι).exists_isFamilyTauPair_of_closure_eq_top hS

/-- **Uniform Cheeger expansion across all congruence coset spaces `SL(ι, ℤ) ⧸ K`.** For any finite
generating set `S` of `SL(ι, ℤ)`, there exists `c > 0` such that every congruence subgroup
`K ≤ SL(ι, ℤ)` and every subset `A ⊆ SL(ι, ℤ) ⧸ K` of at most half the cosets satisfies
`c * A.ncard ≤ ∑ s ∈ S, ((s • A) \ A).ncard`. -/
@[megatheorem_corollary]
theorem exists_congruence_cheeger_expansion_of_closure_eq_top
    {S : Finset (Matrix.SpecialLinearGroup ι ℤ)}
    (hS : Subgroup.closure (S : Set (Matrix.SpecialLinearGroup ι ℤ)) = ⊤) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (K : Subgroup (Matrix.SpecialLinearGroup ι ℤ)), IsCongruenceSubgroup K →
        ∀ (A : Set (Matrix.SpecialLinearGroup ι ℤ ⧸ K)),
          2 * A.ncard ≤ Nat.card (Matrix.SpecialLinearGroup ι ℤ ⧸ K) →
            c * (A.ncard : ℝ) ≤ ∑ s ∈ S, (((s • A) \ A).ncard : ℝ) := by
  obtain ⟨ε, hτ⟩ := exists_isFamilyTauPair_congruenceFamily_of_closure_eq_top hS
  refine ⟨ε ^ 2 / 4, by have := hτ.pos; positivity, fun K hK A hA ↦ ?_⟩
  let _ : K.FiniteIndex := hK.finiteIndex
  obtain ⟨N, hN, hNK⟩ := isCongruenceSubgroup_iff.mp hK
  have : NeZero N := ⟨hN⟩
  exact hτ.coset_cheeger_expansion
    ⟨principalCongruenceSubgroupZMod ι N, principalCongruenceSubgroupZMod_mem_congruenceFamily N,
      inferInstance, hNK⟩ hA

/-- **Uniform Cheeger expansion across all principal congruence quotients `SL(ι, ℤ) ⧸ Γ(N)`.** -/
@[megatheorem_corollary]
theorem exists_principalCongruence_cheeger_expansion_of_closure_eq_top
    {S : Finset (Matrix.SpecialLinearGroup ι ℤ)}
    (hS : Subgroup.closure (S : Set (Matrix.SpecialLinearGroup ι ℤ)) = ⊤) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (N : ℕ) [NeZero N]
        (A : Set (Matrix.SpecialLinearGroup ι ℤ ⧸ principalCongruenceSubgroupZMod ι N)),
        2 * A.ncard ≤
            Nat.card (Matrix.SpecialLinearGroup ι ℤ ⧸ principalCongruenceSubgroupZMod ι N) →
          c * (A.ncard : ℝ) ≤ ∑ s ∈ S, (((s • A) \ A).ncard : ℝ) := by
  obtain ⟨c, hc, hbound⟩ := exists_congruence_cheeger_expansion_of_closure_eq_top hS
  exact ⟨c, hc, fun N _ A hA ↦
    hbound (principalCongruenceSubgroupZMod ι N)
      (isCongruenceSubgroup_principalCongruenceSubgroupZMod N) A hA⟩

end Corollaries

section SanovExpanders

/-- **Congruence property `(τ)` on Sanov's free subgroup `sanovSubgroup ≤ SL(Fin 2, ℤ)`**
(Lubotzky 1994, Example 4.3.3): although neither `SL(Fin 2, ℤ)` nor `sanovSubgroup ≃* F₂` has full
property `(τ)`, `sanovSubgroup` inherits property `(τ)` with respect to its congruence family
`{M ≤ sanovSubgroup | ∃ N ≠ 0, Γ(N) ∩ sanovSubgroup ≤ M}` via `Γ(4N) ≤ Γ(4) ≤ sanovSubgroup`. -/
@[megatheorem_corollary]
theorem hasPropertyTauWRT_sanovSubgroup_congruence :
    Group.HasPropertyTauWRT sanovSubgroup
      {M : Subgroup sanovSubgroup |
        ∃ N : ℕ, N ≠ 0 ∧
          (principalCongruenceSubgroupZMod (Fin 2) N).subgroupOf sanovSubgroup ≤ M} := by
  have hSL2 : Group.HasPropertyTauWRT (Matrix.SpecialLinearGroup (Fin 2) ℤ)
      (congruenceFamily (Fin 2)) :=
    hasPropertyTauWRT_congruenceFamily_int (by decide : 2 ≤ Fintype.card (Fin 2))
  refine (hSL2.subgroup sanovSubgroup).of_refines fun M ⟨N, hN, hNM⟩ hM_fin ↦ ?_
  have h4N : 4 * N ≠ 0 := mul_ne_zero (by decide) hN
  have : NeZero (4 * N) := ⟨h4N⟩
  have hle_sanov : principalCongruenceSubgroupZMod (Fin 2) (4 * N) ≤ sanovSubgroup :=
    (principalCongruenceSubgroupZMod_anti_of_dvd (Nat.dvd_mul_right 4 N)).trans
      principalCongruenceSubgroupZMod_four_le_sanovSubgroup
  have hle_M : (principalCongruenceSubgroupZMod (Fin 2) (4 * N)).subgroupOf sanovSubgroup ≤ M :=
    (Subgroup.subgroupOf_mono sanovSubgroup
      (principalCongruenceSubgroupZMod_anti_of_dvd (Nat.dvd_mul_left N 4))).trans hNM
  exact ⟨M, ⟨principalCongruenceSubgroupZMod (Fin 2) (4 * N),
    principalCongruenceSubgroupZMod_mem_congruenceFamily (4 * N), inferInstance,
    hle_sanov, hle_M⟩, hM_fin, le_rfl⟩

/-- **Congruence property `(τ)` transported to the rank-`2` free group `FreeGroup (Fin 2)`** along
Sanov's isomorphism `sanovEquiv : FreeGroup (Fin 2) ≃* sanovSubgroup`. -/
@[megatheorem_corollary]
theorem hasPropertyTauWRT_freeGroup_fin_two_sanovCongruence :
    Group.HasPropertyTauWRT (FreeGroup (Fin 2))
      ((Subgroup.map sanovEquiv.symm.toMonoidHom) ''
        {M : Subgroup sanovSubgroup |
          ∃ N : ℕ, N ≠ 0 ∧
            (principalCongruenceSubgroupZMod (Fin 2) N).subgroupOf sanovSubgroup ≤ M}) :=
  (sanovEquiv.symm.hasPropertyTauWRT_iff _).mpr hasPropertyTauWRT_sanovSubgroup_congruence

/-- **Lubotzky's explicit `2`-generator Cheeger expanders on congruence quotients of `sanovSubgroup`
(Lubotzky 1994, Example 4.3.3):** with respect to the `2`-element free generating set `{a, b}` of
`sanovSubgroup`, there exists `c > 0` such that every finite-index congruence subgroup
`M ≤ sanovSubgroup` (`Γ(N) ∩ sanovSubgroup ≤ M`, `N ≠ 0`) satisfies the uniform Cheeger bound
`c * A.ncard ≤ ∑ s ∈ {a, b}, ((s • A) \ A).ncard` whenever
`2 * A.ncard ≤ Nat.card (sanovSubgroup ⧸ M)`. -/
@[megatheorem_corollary]
theorem exists_sanovSubgroup_congruence_cheeger_expansion :
    ∃ c : ℝ, 0 < c ∧
      ∀ (M : Subgroup sanovSubgroup) [M.FiniteIndex],
        (∃ N : ℕ, N ≠ 0 ∧
          (principalCongruenceSubgroupZMod (Fin 2) N).subgroupOf sanovSubgroup ≤ M) →
        ∀ (A : Set (sanovSubgroup ⧸ M)),
          2 * A.ncard ≤ Nat.card (sanovSubgroup ⧸ M) →
            c * (A.ncard : ℝ) ≤
              ∑ s ∈ ({(⟨sanovA, sanovA_mem_sanovSubgroup⟩ : sanovSubgroup),
                ⟨sanovB, sanovB_mem_sanovSubgroup⟩} : Finset sanovSubgroup),
                (((s • A) \ A).ncard : ℝ) := by
  let S₀ : Finset sanovSubgroup :=
    {⟨sanovA, sanovA_mem_sanovSubgroup⟩, ⟨sanovB, sanovB_mem_sanovSubgroup⟩}
  have hgen : Subgroup.closure (S₀ : Set sanovSubgroup) = ⊤ := by
    apply Subgroup.map_injective sanovSubgroup.subtype_injective
    have htop : Subgroup.map sanovSubgroup.subtype ⊤ = sanovSubgroup := by ext x; simp
    rw [MonoidHom.map_closure, htop]
    refine Eq.trans (congrArg Subgroup.closure ?_) sanovSubgroup_def.symm
    ext g
    simp only [S₀, Subgroup.coe_subtype, Set.mem_image, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨x, hx, hxg⟩ ↦ hxg ▸ hx.elim (fun h ↦ Or.inl (congrArg Subtype.val h))
        (fun h ↦ Or.inr (congrArg Subtype.val h)),
      fun hg ↦ hg.elim (fun h ↦ ⟨⟨sanovA, sanovA_mem_sanovSubgroup⟩, Or.inl rfl, h.symm⟩)
        (fun h ↦ ⟨⟨sanovB, sanovB_mem_sanovSubgroup⟩, Or.inr rfl, h.symm⟩)⟩
  obtain ⟨ε, hτ⟩ :=
    hasPropertyTauWRT_sanovSubgroup_congruence.exists_isFamilyTauPair_of_closure_eq_top hgen
  refine ⟨ε ^ 2 / 4, by have := hτ.pos; positivity, fun M _ hM A hA ↦ ?_⟩
  exact hτ.coset_cheeger_expansion ⟨M, hM, inferInstance, le_rfl⟩ hA

end SanovExpanders

end Matrix.SpecialLinearGroup
