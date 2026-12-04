module

public import PaperLib.GroupTheory.Finite.InsolubleLength.Basic
public import PaperLib.GroupTheory.Solvable.DerivedLength
public import Mathlib.GroupTheory.Sylow

import PaperLib.GroupTheory.Finite.InsolubleLength.SoclePermutation
import PaperLib.GroupTheory.FiniteSimpleGroup.OddOrder
import PaperLib.GroupTheory.FiniteSimpleGroup.QuasisimpleCover
import PaperLib.Meta.Megatheorem
import Mathlib.Algebra.Group.Shrink
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Khukhro–Shumyatsky Insoluble Length Bound via Sylow $2$-Subgroup Derived Length

This module introduces the predicate `PaperLib.Group.HasSylowDerivedLengthLe` bounding the derived
length of Sylow $p$-subgroups, proves its basic invariance, quotient-preservation, and
trivial-Sylow characterizations under standard Lean axioms, provides base-case and
hypothesis-sharpness examples on small odd-order groups, `DihedralGroup 3`,
`alternatingGroup (Fin 5)`, and `PaperLib.Group.iterWreathA5`, and derives the Khukhro–Shumyatsky
insoluble-length theorem `PaperLib.Group.khukhroShumyatsky_insolubleLength_bound` and its
universe-polymorphic corollaries from the Feit–Thompson Odd Order Theorem
(`Group.isSolvable_of_odd_natCard`), Schreier's Outer Automorphism Theorem
(`Group.derivedSeries_outAut_three`), and the socle factor-permutation reduction in
`PaperLib.GroupTheory.Finite.InsolubleLength.SoclePermutation`.

## Main definitions

- `PaperLib.Group.HasSylowDerivedLengthLe`: predicate requiring every Sylow $p$-subgroup of a
  group $K$ to have derived length at most $l$.

## Main results

- **Sylow derived-length API**: `PaperLib.Group.hasSylowDerivedLengthLe_def`,
  `PaperLib.Group.hasSylowDerivedLengthLe_iff`, `PaperLib.Group.HasSylowDerivedLengthLe.mono`,
  `PaperLib.Group.HasSylowDerivedLengthLe.of_mulEquiv`,
  `PaperLib.MulEquiv.hasSylowDerivedLengthLe_iff`,
  `PaperLib.Group.HasSylowDerivedLengthLe.of_surjective`,
  `PaperLib.Group.hasSylowDerivedLengthLe_of_sylow`,
  `PaperLib.Group.hasSylowDerivedLengthLe_zero_iff_not_dvd_natCard`,
  `PaperLib.Group.hasSylowDerivedLengthLe_two_zero_iff_odd_natCard`.
- **Base cases and sharpness examples (under standard Lean axioms)**:
  `PaperLib.Group.insolubleLength_eq_zero_of_odd_natCard_lt_sixty`,
  `PaperLib.Group.insolubleLength_eq_zero_of_hasSylowDerivedLengthLe_two_zero_lt_sixty`,
  `PaperLib.Group.hasSylowDerivedLengthLe_two_one_dihedralGroup_three`,
  `PaperLib.Group.hasSylowDerivedLengthLe_two_one_alternatingGroup_fin_five`,
  `PaperLib.Group.not_exists_uniform_insolubleLength_bound`.
- **Khukhro–Shumyatsky insoluble-length theorem and corollaries**:
  `PaperLib.Group.khukhroShumyatsky_insolubleLength_bound`,
  `PaperLib.Group.exists_insolubleLength_le_of_sylow_two_derivedLength_le`,
  `PaperLib.Group.exists_fun_insolubleLength_le_of_sylow_two_derivedLength_le`,
  `PaperLib.Group.insolubleLength_eq_zero_of_hasSylowDerivedLengthLe_zero`.

## References

- E. I. Khukhro and P. Shumyatsky, *Nonsoluble and non-$p$-soluble length of finite groups*,
  Israel J. Math. 207 (2015), 507–525, `doi:10.1007/s11856-015-1180-x`.
- W. Feit and J. G. Thompson, *Solvability of groups of odd order*, Pacific J. Math. 13 (1963),
  775–1029, `doi:10.2140/pjm.1963.13.775`.
- P. Hall and G. Higman, *On the $p$-length of $p$-soluble groups and reduction theorems for
  Burnside's problem*, Proc. London Math. Soc. (3) 6 (1956), 1–42, `doi:10.1112/plms/s3-6.1.1`.
- R. M. Guralnick and G. Tracey, *On the generalized Fitting height and insoluble length of finite
  groups*, Bull. London Math. Soc. 52 (2020), 924–931, `doi:10.1112/blms.12372`.
- A. Bors and A. Shalev, *Words, permutations, and the nonsolvable length of a finite group*,
  J. Combin. Algebra (2021), `doi:10.4171/jca/51`.
- F. Fumagalli, F. Leinen, and O. Puglisi, *An upper bound for the nonsolvable length of a finite
  group in terms of its shortest law*, Proc. London Math. Soc. (2022), `doi:10.1112/plms.12476`.
-/

public section

namespace PaperLib

/-! ### 1. Sylow Derived-Length Bounds -/

section SylowDerivedLength

/-- A group $K$ satisfies `PaperLib.Group.HasSylowDerivedLengthLe p l K` if every Sylow
$p$-subgroup of $K$ has derived length at most $l$. -/
@[expose]
def Group.HasSylowDerivedLengthLe (p l : ℕ) (K : Type*) [Group K] : Prop :=
  ∀ P : Sylow p K, _root_.Group.derivedLength P ≤ l

/-- Definitional equality unfolding `PaperLib.Group.HasSylowDerivedLengthLe`. -/
theorem Group.hasSylowDerivedLengthLe_def (p l : ℕ) (K : Type*) [Group K] :
    Group.HasSylowDerivedLengthLe p l K =
      ∀ P : Sylow p K, _root_.Group.derivedLength P ≤ l := rfl

/-- Characterization of `PaperLib.Group.HasSylowDerivedLengthLe` as a bound on the derived length
of every Sylow $p$-subgroup. -/
@[grind =]
theorem Group.hasSylowDerivedLengthLe_iff {p l : ℕ} {K : Type*} [Group K] :
    Group.HasSylowDerivedLengthLe p l K ↔ ∀ P : Sylow p K, _root_.Group.derivedLength P ≤ l :=
  Iff.rfl

/-- Weakening the derived-length bound in `PaperLib.Group.HasSylowDerivedLengthLe`. -/
theorem Group.HasSylowDerivedLengthLe.mono {p l₁ l₂ : ℕ} {K : Type*} [Group K]
    (hK : Group.HasSylowDerivedLengthLe p l₁ K) (hle : l₁ ≤ l₂) :
    Group.HasSylowDerivedLengthLe p l₂ K :=
  fun P ↦ (hK P).trans hle

/-- Group isomorphisms preserve `PaperLib.Group.HasSylowDerivedLengthLe` across universes. -/
theorem Group.HasSylowDerivedLengthLe.of_mulEquiv.{u, v} {p l : ℕ} {K : Type u} {L : Type v}
    [Group K] [Group L] (hK : Group.HasSylowDerivedLengthLe p l K) (e : K ≃* L) :
    Group.HasSylowDerivedLengthLe p l L := by
  intro Q
  have hQle : (Q : Subgroup L) ≤ e.toMonoidHom.range := by
    rw [MonoidHom.range_eq_top_of_surjective _ e.surjective]
    exact le_top
  let P : Sylow p K := Q.comapOfInjective e.toMonoidHom e.injective hQle
  let ePQ : (P : Subgroup K) ≃* (Q : Subgroup L) :=
    { toFun := fun x ↦ ⟨e x.1, x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, by
        change e (e.symm y.1) ∈ Q; rw [e.apply_symm_apply]; exact y.2⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_mul' := fun x₁ x₂ ↦ Subtype.ext (map_mul e x₁.1 x₂.1) }
  rw [← ePQ.derivedLength_eq]
  exact hK P

/-- Two isomorphic groups satisfy `PaperLib.Group.HasSylowDerivedLengthLe p l` simultaneously
across universes. -/
theorem MulEquiv.hasSylowDerivedLengthLe_iff.{u, v} {p l : ℕ} {K : Type u} {L : Type v}
    [Group K] [Group L] (e : K ≃* L) :
    Group.HasSylowDerivedLengthLe p l K ↔ Group.HasSylowDerivedLengthLe p l L :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

/-- Surjective homomorphisms from finite groups preserve `PaperLib.Group.HasSylowDerivedLengthLe`
for any prime $p$. -/
theorem Group.HasSylowDerivedLengthLe.of_surjective.{u, v} {p l : ℕ} [Fact p.Prime]
    {K : Type u} {L : Type v} [Group K] [Group L] [Finite K]
    (hK : Group.HasSylowDerivedLengthLe p l K) (φ : K →* L) (hφ : Function.Surjective φ) :
    Group.HasSylowDerivedLengthLe p l L := by
  intro Q
  obtain ⟨P, rfl⟩ := Sylow.mapSurjective_surjective (hf := hφ) p Q
  let ψ : (P : Subgroup K) →* ((P.mapSurjective hφ : Sylow p L) : Subgroup L) :=
    (φ.comp (P : Subgroup K).subtype).codRestrict _ fun x ↦
      _root_.Subgroup.mem_map_of_mem φ x.2
  have hψ_surj : Function.Surjective ψ := fun ⟨y, hy⟩ ↦ by
    obtain ⟨x, hx, rfl⟩ := _root_.Subgroup.mem_map.mp (show y ∈ (P : Subgroup K).map φ from hy)
    exact ⟨⟨x, hx⟩, rfl⟩
  have hnilp : _root_.Group.IsNilpotent (P : Subgroup K) := P.isPGroup.isNilpotent
  have e : ((P : Subgroup K) ⧸ ψ.ker) ≃* ((P.mapSurjective hφ : Sylow p L) : Subgroup L) :=
    QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj
  have hle : _root_.Group.derivedLength ((P.mapSurjective hφ : Sylow p L) : Subgroup L) ≤
      _root_.Group.derivedLength (P : Subgroup K) := by
    rw [← e.derivedLength_eq]
    exact _root_.Group.derivedLength_quotient_le ψ.ker
  exact hle.trans (hK P)

/-- In a finite group $K$ and for a prime $p$, bounding the derived length of one Sylow
$p$-subgroup $P_0$ suffices for `PaperLib.Group.HasSylowDerivedLengthLe p l K`. -/
theorem Group.hasSylowDerivedLengthLe_of_sylow {p l : ℕ} [Fact p.Prime] {K : Type*} [Group K]
    [Finite K] (P₀ : Sylow p K) (hP₀ : _root_.Group.derivedLength P₀ ≤ l) :
    Group.HasSylowDerivedLengthLe p l K := fun P ↦ by
  rwa [← (Sylow.equiv P₀ P).derivedLength_eq]

/-- In a finite group $K$ and for a prime $p$, `PaperLib.Group.HasSylowDerivedLengthLe p 0 K` holds
if and only if $p \nmid |K|$. -/
theorem Group.hasSylowDerivedLengthLe_zero_iff_not_dvd_natCard {p : ℕ} [Fact p.Prime] {K : Type*}
    [Group K] [Finite K] : Group.HasSylowDerivedLengthLe p 0 K ↔ ¬ p ∣ Nat.card K := by
  refine ⟨fun h0 hdvd ↦ ?_, fun hndvd P ↦ ?_⟩
  · obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p K))
    have hnilp : _root_.Group.IsNilpotent (P : Subgroup K) := P.isPGroup.isNilpotent
    have hsub : Subsingleton (P : Subgroup K) :=
      _root_.Group.derivedLength_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (h0 P))
    have hp_dvd : p ∣ Nat.card (P : Subgroup K) := P.dvd_card_of_dvd_card hdvd
    rw [Nat.card_unique] at hp_dvd
    exact (Fact.out : p.Prime).not_dvd_one hp_dvd
  · have hPcard : Nat.card (P : Subgroup K) = 1 := by
      rw [P.card_eq_multiplicity, Nat.factorization_eq_zero_of_not_dvd hndvd, pow_zero]
    have hsub : Subsingleton (P : Subgroup K) := (Nat.card_eq_one_iff_unique.mp hPcard).1
    exact Nat.le_of_eq _root_.Group.derivedLength_of_subsingleton

/-- In a finite group $K$, `PaperLib.Group.HasSylowDerivedLengthLe 2 0 K` holds if and only if
$|K|$ is odd. -/
theorem Group.hasSylowDerivedLengthLe_two_zero_iff_odd_natCard {K : Type*} [Group K] [Finite K] :
    Group.HasSylowDerivedLengthLe 2 0 K ↔ Odd (Nat.card K) := by
  rw [Group.hasSylowDerivedLengthLe_zero_iff_not_dvd_natCard, ← even_iff_two_dvd,
    Nat.not_even_iff_odd]

end SylowDerivedLength

/-! ### 2. Base Cases and Hypothesis-Sharpness Examples -/

section BaseCasesAndSharpness

/-- Unconditional small odd-order base case: every finite group $K$ of odd order $|K| < 60$ has
insoluble length $0$. -/
theorem Group.insolubleLength_eq_zero_of_odd_natCard_lt_sixty {K : Type*} [Group K] [Finite K]
    (hodd : Odd (Nat.card K)) (hlt : Nat.card K < 60) : Group.insolubleLength K = 0 := by
  have hsolv : _root_.Group.IsSolvable K := _root_.Group.isSolvable_of_odd_natCard_lt_sixty hodd hlt
  exact Group.insolubleLength_eq_zero_of_isSolvable K

/-- Unconditional $l = 0$ small-order base case: every finite group $K$ of cardinality $|K| < 60$
satisfying `PaperLib.Group.HasSylowDerivedLengthLe 2 0 K` has insoluble length $0$. -/
theorem Group.insolubleLength_eq_zero_of_hasSylowDerivedLengthLe_two_zero_lt_sixty {K : Type*}
    [Group K] [Finite K] (h0 : Group.HasSylowDerivedLengthLe 2 0 K) (hlt : Nat.card K < 60) :
    Group.insolubleLength K = 0 :=
  Group.insolubleLength_eq_zero_of_odd_natCard_lt_sixty
    (Group.hasSylowDerivedLengthLe_two_zero_iff_odd_natCard.mp h0) hlt

/-- Solvable abelian-Sylow example: the dihedral group $D_6 = \mathrm{DihedralGroup}(3)$ satisfies
`PaperLib.Group.HasSylowDerivedLengthLe 2 1` (and not `2 0`) while having insoluble length $0$. -/
theorem Group.hasSylowDerivedLengthLe_two_one_dihedralGroup_three :
    Group.HasSylowDerivedLengthLe 2 1 (DihedralGroup 3) ∧
      ¬ Group.HasSylowDerivedLengthLe 2 0 (DihedralGroup 3) ∧
      Group.insolubleLength (DihedralGroup 3) = 0 := by
  have h21 : Group.HasSylowDerivedLengthLe 2 1 (DihedralGroup 3) := fun P ↦ by
    have hPcard : Nat.card (P : Subgroup (DihedralGroup 3)) = 2 := by
      have hcard := P.card_eq_multiplicity
      rw [DihedralGroup.nat_card, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.prime_two.factorization, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3), add_zero, pow_one] at hcard
      exact hcard
    have hcyc : IsCyclic (P : Subgroup (DihedralGroup 3)) := isCyclic_of_prime_card hPcard
    exact _root_.Group.derivedLength_le_one_iff_isMulCommutative.mpr inferInstance
  have hnot0 : ¬ Group.HasSylowDerivedLengthLe 2 0 (DihedralGroup 3) := by
    rw [Group.hasSylowDerivedLengthLe_two_zero_iff_odd_natCard, DihedralGroup.nat_card]
    decide
  have hsolv : _root_.Group.IsMetabelian (DihedralGroup 3) := DihedralGroup.isMetabelian_three
  exact ⟨h21, hnot0, Group.insolubleLength_eq_zero_of_isSolvable (DihedralGroup 3)⟩

/-- Nonsoluble abelian-Sylow example: $A_5 = \mathrm{alternatingGroup}(\mathrm{Fin}\,5)$ has
abelian Sylow $2$-subgroups of order $4$ (`PaperLib.Group.HasSylowDerivedLengthLe 2 1`, and not
`2 0`) and insoluble length $1$. -/
theorem Group.hasSylowDerivedLengthLe_two_one_alternatingGroup_fin_five :
    Group.HasSylowDerivedLengthLe 2 1 (alternatingGroup (Fin 5)) ∧
      ¬ Group.HasSylowDerivedLengthLe 2 0 (alternatingGroup (Fin 5)) ∧
      Group.insolubleLength (alternatingGroup (Fin 5)) = 1 := by
  have h21 : Group.HasSylowDerivedLengthLe 2 1 (alternatingGroup (Fin 5)) := fun P ↦ by
    have hPcard : Nat.card (P : Subgroup (alternatingGroup (Fin 5))) = 2 ^ 2 := by
      have hcard := P.card_eq_multiplicity
      rw [alternatingGroup.natCard_fin_five, show (60 : ℕ) = 2 ^ 2 * 15 from rfl,
        Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 15), add_zero] at hcard
      exact hcard
    have hcomm : IsMulCommutative (P : Subgroup (alternatingGroup (Fin 5))) :=
      IsPGroup.isMulCommutative_of_card_eq_prime_sq hPcard
    exact _root_.Group.derivedLength_le_one_iff_isMulCommutative.mpr hcomm
  have hnot0 : ¬ Group.HasSylowDerivedLengthLe 2 0 (alternatingGroup (Fin 5)) := by
    rw [Group.hasSylowDerivedLengthLe_two_zero_iff_odd_natCard, alternatingGroup.natCard_fin_five]
    decide
  exact ⟨h21, hnot0, Group.insolubleLength_alternatingGroup_fin_five⟩

/-- Hypothesis-sharpness counterexample: dropping the Sylow $2$-subgroup derived-length bound
breaks the uniform bound on `PaperLib.Group.insolubleLength` across finite groups, as witnessed by
the iterated wreath products `PaperLib.Group.iterWreathA5`. -/
theorem Group.not_exists_uniform_insolubleLength_bound :
    ¬ ∃ B : ℕ, ∀ (K : Type) [Group K] [Finite K], Group.insolubleLength K ≤ B := by
  rintro ⟨B, hB⟩
  have hle := hB (Group.iterWreathA5 B)
  have hge := Group.le_insolubleLength_iterWreathA5 B
  omega

end BaseCasesAndSharpness

/-! ### 3. Normal-Extension Reduction of Insoluble Length -/

section InsolubleLengthReduction

universe u

private lemma insolubleLength_le_quotient_of_isSolvable {Q : Type u} [Group Q] [Finite Q]
    (N : Subgroup Q) [N.Normal] [_root_.Group.IsSolvable ↥N] :
    Group.insolubleLength Q ≤ Group.insolubleLength (Q ⧸ N) := by
  let h := Group.insolubleLength (Q ⧸ N)
  obtain ⟨T, hT⟩ := Group.exists_isAlternatingInsolubleSeries_insolubleLength (Q ⧸ N)
  let π : Q →* Q ⧸ N := QuotientGroup.mk' N
  let S : Fin (2 * h + 2) → Subgroup Q := fun i ↦
    if (i : ℕ) = 0 then ⊥ else (T i).comap π
  refine Group.insolubleLength_le_of_isAlternatingInsolubleSeries (h := h) (S := S)
    ⟨by simp [S], ?_, ?_, ?_, fun i _ ↦ ?_⟩
  · have hn0 : ¬ ((⟨2 * h + 1, by omega⟩ : Fin (2 * h + 2)) : ℕ) = 0 := by simp
    simp only [S, hn0, ↓reduceIte]
    have hlast : T ⟨2 * h + 1, by omega⟩ = ⊤ := hT.apply_last
    rw [hlast, _root_.Subgroup.comap_top]
  · intro i j hij
    dsimp only [S]
    split_ifs with hi hj
    · exact le_rfl
    · exact bot_le
    · exfalso; have : (i : ℕ) ≤ (j : ℕ) := hij; omega
    · exact _root_.Subgroup.comap_mono (hT.monotone hij)
  · intro i; dsimp only [S]; split_ifs
    · exact _root_.Subgroup.normal_bot
    · exact (hT.normal i).comap π
  · by_cases hi0 : (i : ℕ) = 0
    · have hiz : i = 0 := Fin.ext hi0
      subst hiz
      have hev : Even (((0 : Fin (2 * h + 1)) : ℕ)) := by simp
      simp only [hev, ↓reduceIte]
      have hS1 : S (0 : Fin (2 * h + 1)).succ = (T 1).comap π := by simp [S]
      have hN_le : N ≤ (T 1).comap π := fun n hn ↦ by
        rw [_root_.Subgroup.mem_comap]
        have h1 : π n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
        rw [h1]
        exact (T 1).one_mem
      let _ : (T 0).Normal := hT.normal 0
      let incN : ↥N →* ↥((T 1).comap π) :=
        { toFun := fun n ↦ ⟨n.1, hN_le n.2⟩
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl }
      let ψ₀ : ↥((T 1).comap π) →* ↥(T 1) ⧸ (T 0).subgroupOf (T 1) :=
        (QuotientGroup.mk' ((T 0).subgroupOf (T 1))).comp
          { toFun := fun x ↦ ⟨π x.1, x.2⟩
            map_one' := Subtype.ext (map_one π)
            map_mul' := fun _ _ ↦ Subtype.ext (map_mul π _ _) }
      have hT1_solv : _root_.Group.IsSolvable (↥(T 1) ⧸ (T 0).subgroupOf (T 1)) :=
        hT.isSolvable_factor 0 (by simp)
      have hker_le : ψ₀.ker ≤ incN.range := fun x hx ↦ by
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
          QuotientGroup.eq_one_iff, _root_.Subgroup.mem_subgroupOf, hT.apply_zero,
          _root_.Subgroup.mem_bot] at hx
        exact ⟨⟨x.1, (QuotientGroup.eq_one_iff x.1).mp hx⟩, rfl⟩
      have hcomap_solv : _root_.Group.IsSolvable ↥((T 1).comap π) :=
        _root_.Group.isSolvable_of_ker_le_range incN ψ₀ hker_le
      have hsucc_solv : _root_.Group.IsSolvable ↥(S (0 : Fin (2 * h + 1)).succ) :=
        _root_.Group.isSolvable_of_isSolvable_injective
          (f := (_root_.MulEquiv.subgroupCongr hS1).toMonoidHom)
          (_root_.MulEquiv.subgroupCongr hS1).injective
      infer_instance
    · have hcs_ne : ¬ ((i.castSucc : Fin (2 * h + 2)) : ℕ) = 0 := hi0
      have hsc_ne : ¬ ((i.succ : Fin (2 * h + 2)) : ℕ) = 0 := by simp
      have hS_cs : S i.castSucc = (T i.castSucc).comap π := by simp only [S, hcs_ne, ↓reduceIte]
      have hS_sc : S i.succ = (T i.succ).comap π := by simp only [S, hsc_ne, ↓reduceIte]
      let _ : (T i.castSucc).Normal := hT.normal i.castSucc
      let _ : (S i.castSucc).Normal := hS_cs ▸ ‹(T i.castSucc).Normal›.comap π
      let eLift : ↥(S i.succ) →* ↥(T i.succ) ⧸ (T i.castSucc).subgroupOf (T i.succ) :=
        (QuotientGroup.mk' ((T i.castSucc).subgroupOf (T i.succ))).comp
          { toFun := fun ⟨x, hx⟩ ↦
              ⟨π x, show π x ∈ T i.succ from (hS_sc ▸ hx : x ∈ (T i.succ).comap π)⟩
            map_one' := Subtype.ext (map_one π)
            map_mul' := fun _ _ ↦ Subtype.ext (map_mul π _ _) }
      have heLift_surj : Function.Surjective eLift := fun q ↦ by
        obtain ⟨⟨y, hy⟩, rfl⟩ := QuotientGroup.mk'_surjective _ q
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
        exact ⟨⟨x, hS_sc.symm ▸ hy⟩, rfl⟩
      have heLift_ker : eLift.ker = (S i.castSucc).subgroupOf (S i.succ) := by
        ext ⟨x, hx⟩
        simp only [eLift, MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
          QuotientGroup.eq_one_iff, _root_.Subgroup.mem_subgroupOf, hS_cs]
        rfl
      let eFac : (↥(S i.succ) ⧸ (S i.castSucc).subgroupOf (S i.succ)) ≃*
          (↥(T i.succ) ⧸ (T i.castSucc).subgroupOf (T i.succ)) :=
        (QuotientGroup.quotientMulEquivOfEq heLift_ker.symm).trans
          (QuotientGroup.quotientKerEquivOfSurjective eLift heLift_surj)
      split_ifs with hev
      · have := hT.isSolvable_factor i hev
        exact _root_.Group.isSolvable_of_isSolvable_injective
          (f := eFac.toMonoidHom) eFac.injective
      · exact (hT.isNonabelianSimpleProd_factor i hev).of_mulEquiv eFac.symm

private lemma insolubleLength_le_succ_quotient_of_isNonabelianSimpleProd {G₁ : Type u} [Group G₁]
    [Finite G₁] (M : Subgroup G₁) [M.Normal] (hM : Group.IsNonabelianSimpleProd ↥M) :
    Group.insolubleLength G₁ ≤ Group.insolubleLength (G₁ ⧸ M) + 1 := by
  let h' := Group.insolubleLength (G₁ ⧸ M)
  obtain ⟨U, hU⟩ := Group.exists_isAlternatingInsolubleSeries_insolubleLength (G₁ ⧸ M)
  let π : G₁ →* G₁ ⧸ M := QuotientGroup.mk' M
  have hU0 : (U 0).comap π = M := by
    rw [hU.apply_zero]
    ext x
    simp only [_root_.Subgroup.mem_comap, _root_.Subgroup.mem_bot]
    exact QuotientGroup.eq_one_iff x
  let S : Fin (2 * (h' + 1) + 2) → Subgroup G₁ := fun i ↦
    if (i : ℕ) ≤ 1 then ⊥ else (U ⟨(i : ℕ) - 2, by omega⟩).comap π
  refine Group.insolubleLength_le_of_isAlternatingInsolubleSeries (h := h' + 1) (S := S)
    ⟨by simp [S], ?_, ?_, ?_, fun i _ ↦ ?_⟩
  · have hnle : ¬ ((⟨2 * (h' + 1) + 1, by omega⟩ : Fin (2 * (h' + 1) + 2)) : ℕ) ≤ 1 := by simp
    simp only [S, hnle, ↓reduceIte]
    have hlast : (⟨((⟨2 * (h' + 1) + 1, by omega⟩ : Fin (2 * (h' + 1) + 2)) : ℕ) - 2,
        by omega⟩ : Fin (2 * h' + 2)) = ⟨2 * h' + 1, by omega⟩ :=
      Fin.ext (by change (2 * (h' + 1) + 1) - 2 = 2 * h' + 1; omega)
    have hU_last : U ⟨2 * h' + 1, by omega⟩ = ⊤ := hU.apply_last
    rw [hlast, hU_last, _root_.Subgroup.comap_top]
  · intro i j hij
    dsimp only [S]
    split_ifs with hi hj
    · exact le_rfl
    · exact bot_le
    · exfalso; have : (i : ℕ) ≤ (j : ℕ) := hij; omega
    · exact _root_.Subgroup.comap_mono (hU.monotone (by simp only [Fin.le_def]; omega))
  · intro i; dsimp only [S]; split_ifs
    · exact _root_.Subgroup.normal_bot
    · exact (hU.normal _).comap π
  · by_cases hi0 : (i : ℕ) = 0
    · have hev : Even (i : ℕ) := by rw [hi0]; decide
      simp only [hev, ↓reduceIte]
      have hS1 : S i.succ = ⊥ := by simp [S, hi0]
      have : Subsingleton ↥(S i.succ) := hS1 ▸ inferInstance
      infer_instance
    · by_cases hi1 : (i : ℕ) = 1
      · have hodd : ¬ Even (i : ℕ) := by rw [hi1]; decide
        simp only [hodd, ↓reduceIte]
        have hS_cs : S i.castSucc = ⊥ := by simp [S, hi1]
        have hS_sc : S i.succ = M := by
          have h2 : ¬ ((i.succ : Fin (2 * (h' + 1) + 2)) : ℕ) ≤ 1 := by simp [hi1]
          simp only [S, h2, ↓reduceIte]
          have hz : (⟨(i.succ : ℕ) - 2, by omega⟩ : Fin (2 * h' + 2)) = 0 :=
            Fin.ext (by simp [hi1])
          rw [hz, hU0]
        let eM : (↥(S i.succ) ⧸ (S i.castSucc).subgroupOf (S i.succ)) ≃* ↥M :=
          (QuotientGroup.quotientMulEquivOfEq
            (by rw [hS_cs, _root_.Subgroup.bot_subgroupOf])).trans
            (QuotientGroup.quotientBot.trans (_root_.MulEquiv.subgroupCongr hS_sc))
        exact hM.of_mulEquiv eM.symm
      · have hi_ge : 2 ≤ (i : ℕ) := by omega
        let j : Fin (2 * h' + 1) := ⟨(i : ℕ) - 2, by omega⟩
        have hcs_gt : ¬ ((i.castSucc : Fin (2 * (h' + 1) + 2)) : ℕ) ≤ 1 := by
          simp only [Fin.val_castSucc]; omega
        have hsc_gt : ¬ ((i.succ : Fin (2 * (h' + 1) + 2)) : ℕ) ≤ 1 := by
          simp only [Fin.val_succ]; omega
        have hS_cs : S i.castSucc = (U j.castSucc).comap π := by
          simp only [S, hcs_gt, ↓reduceIte]; rfl
        have hS_sc : S i.succ = (U j.succ).comap π := by
          have hj_eq : (⟨(i.succ : ℕ) - 2, by omega⟩ : Fin (2 * h' + 2)) = j.succ :=
            Fin.ext (by change (i : ℕ) + 1 - 2 = (i : ℕ) - 2 + 1; omega)
          simp only [S, hsc_gt, ↓reduceIte, hj_eq]
        let _ : (U j.castSucc).Normal := hU.normal j.castSucc
        let _ : (S i.castSucc).Normal := hS_cs ▸ ‹(U j.castSucc).Normal›.comap π
        let eLift : ↥(S i.succ) →* ↥(U j.succ) ⧸ (U j.castSucc).subgroupOf (U j.succ) :=
          (QuotientGroup.mk' ((U j.castSucc).subgroupOf (U j.succ))).comp
            { toFun := fun ⟨x, hx⟩ ↦
                ⟨π x, show π x ∈ U j.succ from (hS_sc ▸ hx : x ∈ (U j.succ).comap π)⟩
              map_one' := Subtype.ext (map_one π)
              map_mul' := fun _ _ ↦ Subtype.ext (map_mul π _ _) }
        have heLift_surj : Function.Surjective eLift := fun q ↦ by
          obtain ⟨⟨y, hy⟩, rfl⟩ := QuotientGroup.mk'_surjective _ q
          obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M y
          exact ⟨⟨x, hS_sc.symm ▸ hy⟩, rfl⟩
        have heLift_ker : eLift.ker = (S i.castSucc).subgroupOf (S i.succ) := by
          ext ⟨x, hx⟩
          simp only [eLift, MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
            QuotientGroup.eq_one_iff, _root_.Subgroup.mem_subgroupOf, hS_cs]
          rfl
        let eFac : (↥(S i.succ) ⧸ (S i.castSucc).subgroupOf (S i.succ)) ≃*
            (↥(U j.succ) ⧸ (U j.castSucc).subgroupOf (U j.succ)) :=
          (QuotientGroup.quotientMulEquivOfEq heLift_ker.symm).trans
            (QuotientGroup.quotientKerEquivOfSurjective eLift heLift_surj)
        have hev_eq : Even (i : ℕ) ↔ Even (j : ℕ) := by
          have hval : (i : ℕ) = (j : ℕ) + 2 := by simp [j]; omega
          rw [hval, Nat.even_add]; simp
        split_ifs with hev
        · have := hU.isSolvable_factor j (hev_eq.mp hev)
          exact _root_.Group.isSolvable_of_isSolvable_injective
            (f := eFac.toMonoidHom) eFac.injective
        · exact (hU.isNonabelianSimpleProd_factor j (hev_eq.not.mp hev)).of_mulEquiv eFac.symm

@[megatheorem_corollary]
private lemma derivedSeries_pi_outAut_three {k : ℕ} (S : Fin k → Type u) [∀ i, Group (S i)]
    [∀ i, Finite (S i)] [∀ i, _root_.Group.IsNonabelianSimple (S i)] :
    _root_.Subgroup.derivedSeries (∀ i : Fin k, MulAut.OutAut (S i)) 3 = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  rw [_root_.Subgroup.mem_bot]
  ext i
  have himg : _root_.Pi.evalMonoidHom (fun j ↦ MulAut.OutAut (S j)) i u ∈
      _root_.Subgroup.derivedSeries (MulAut.OutAut (S i)) 3 :=
    _root_.Subgroup.map_derivedSeries_le_derivedSeries
      (_root_.Pi.evalMonoidHom (fun j ↦ MulAut.OutAut (S j)) i) 3
      (_root_.Subgroup.mem_map_of_mem _ hu)
  rwa [_root_.Group.derivedSeries_outAut_three (S i), _root_.Subgroup.mem_bot] at himg

@[megatheorem_corollary]
private lemma insolubleLength_le_of_hasSylowDerivedLengthLe_two (l : ℕ) :
    ∀ (K : Type) [Group K] [Finite K],
      Group.HasSylowDerivedLengthLe 2 l K → Group.insolubleLength K ≤ l := by
  induction l with
  | zero =>
    intro K _ _ h0
    have hodd : Odd (Nat.card K) := Group.hasSylowDerivedLengthLe_two_zero_iff_odd_natCard.mp h0
    have hsolv : _root_.Group.IsSolvable K := _root_.Group.isSolvable_of_odd_natCard hodd
    exact Nat.le_of_eq (Group.insolubleLength_eq_zero_of_isSolvable K)
  | succ d ih =>
    intro G _ _ hG
    let R₀ := _root_.Subgroup.solvableRadical G
    let G₁ := G ⧸ R₀
    have hR₁ : _root_.Subgroup.solvableRadical G₁ = ⊥ :=
      _root_.Subgroup.solvableRadical_quotient_solvableRadical_eq_bot
    have hG₁ : Group.HasSylowDerivedLengthLe 2 (d + 1) G₁ :=
      hG.of_surjective (QuotientGroup.mk' R₀) (QuotientGroup.mk'_surjective R₀)
    let M := _root_.Subgroup.socle G₁
    have hM_prod : Group.IsNonabelianSimpleProd ↥M :=
      Subgroup.isNonabelianSimpleProd_socle_of_solvableRadical_eq_bot hR₁
    obtain ⟨k, S, _, hS, ⟨e⟩⟩ :=
      Subgroup.isNonabelianSimpleProd_socle_of_solvableRadical_eq_bot hR₁
    have : ∀ i, Finite (S i) := fun i ↦ (hS i).1
    have : ∀ i, _root_.Group.IsNonabelianSimple (S i) := fun i ↦ (hS i).2
    let K₁ := (Subgroup.socleFactorPermHom e).ker
    have hMK₁ : M ≤ K₁ := Subgroup.socle_le_ker_socleFactorPermHom e
    have hEven : ∀ i, Even (Nat.card (S i)) :=
      fun i ↦ _root_.Group.IsNonabelianSimple.even_natCard (S i)
    have hG₁K₁ : Group.HasSylowDerivedLengthLe 2 d (G₁ ⧸ K₁) :=
      Subgroup.derivedLength_sylow_two_quotient_ker_socleFactorPermHom_le hEven e hG₁
    have hil_K₁ : Group.insolubleLength (G₁ ⧸ K₁) ≤ d := ih (G₁ ⧸ K₁) hG₁K₁
    let πM : G₁ →* G₁ ⧸ M := QuotientGroup.mk' M
    let Nbar : Subgroup (G₁ ⧸ M) := K₁.map πM
    have hNbar_norm : Nbar.Normal :=
      _root_.Subgroup.Normal.map inferInstance πM (QuotientGroup.mk'_surjective M)
    let qN : ↥K₁ →* ↥Nbar :=
      (πM.comp K₁.subtype).codRestrict Nbar fun x ↦ _root_.Subgroup.mem_map_of_mem πM x.2
    have hqN_surj : Function.Surjective qN := fun ⟨y, hy⟩ ↦ by
      obtain ⟨x, hx, rfl⟩ := _root_.Subgroup.mem_map.mp hy
      exact ⟨⟨x, hx⟩, rfl⟩
    have hqN_ker : M.subgroupOf K₁ ≤ qN.ker := fun x hx ↦
      Subtype.ext ((QuotientGroup.eq_one_iff x.1).mpr hx)
    let qN_lift : (↥K₁ ⧸ M.subgroupOf K₁) →* ↥Nbar := QuotientGroup.lift _ qN hqN_ker
    have hqN_lift_surj : Function.Surjective qN_lift := fun y ↦ by
      obtain ⟨x, rfl⟩ := hqN_surj y
      exact ⟨QuotientGroup.mk x, rfl⟩
    obtain ⟨φOut, hφOut_inj⟩ :=
      Subgroup.exists_injective_quotient_socle_ker_socleFactorPermHom hR₁ e
    have hPi_solv : _root_.Group.IsSolvable (∀ i : Fin k, MulAut.OutAut (S i)) :=
      ⟨⟨3, derivedSeries_pi_outAut_three S⟩⟩
    have hKM_solv : _root_.Group.IsSolvable (↥K₁ ⧸ M.subgroupOf K₁) :=
      _root_.Group.isSolvable_of_isSolvable_injective (f := φOut) hφOut_inj
    have hNbar_solv : _root_.Group.IsSolvable ↥Nbar :=
      _root_.Group.isSolvable_of_surjective hqN_lift_surj
    let eQQ : ((G₁ ⧸ M) ⧸ Nbar) ≃* (G₁ ⧸ K₁) :=
      QuotientGroup.quotientQuotientEquivQuotient M K₁ hMK₁
    have hil_M : Group.insolubleLength (G₁ ⧸ M) ≤ d := by
      calc Group.insolubleLength (G₁ ⧸ M)
          ≤ Group.insolubleLength ((G₁ ⧸ M) ⧸ Nbar) :=
            insolubleLength_le_quotient_of_isSolvable Nbar
        _ = Group.insolubleLength (G₁ ⧸ K₁) := MulEquiv.insolubleLength_eq eQQ
        _ ≤ d := hil_K₁
    calc Group.insolubleLength G
        ≤ Group.insolubleLength G₁ := insolubleLength_le_quotient_of_isSolvable R₀
      _ ≤ Group.insolubleLength (G₁ ⧸ M) + 1 :=
          insolubleLength_le_succ_quotient_of_isNonabelianSimpleProd M hM_prod
      _ ≤ d + 1 := Nat.add_le_add_right hil_M 1

end InsolubleLengthReduction

/-! ### 4. Khukhro–Shumyatsky Insoluble Length Theorem and Corollaries -/

section KhukhroShumyatskyCorollaries

/-- **Khukhro–Shumyatsky Insoluble Length Theorem** (Khukhro and Shumyatsky, 2015, *Nonsoluble
and non-$p$-soluble length of finite groups*, Israel J. Math. 207(2), 507–525): for every
$l \in \mathbb{N}$, there exists $B \in \mathbb{N}$ such that every finite group $K$ whose Sylow
$2$-subgroups have derived length at most $l$ has insoluble length $\lambda(K) \le B$. -/
@[megatheorem_corollary]
theorem Group.khukhroShumyatsky_insolubleLength_bound (l : ℕ) :
    ∃ B : ℕ, ∀ (K : Type) [Group K] [Finite K],
      Group.HasSylowDerivedLengthLe 2 l K → Group.insolubleLength K ≤ B :=
  ⟨l, insolubleLength_le_of_hasSylowDerivedLengthLe_two l⟩

/-- Universe-polymorphic Khukhro–Shumyatsky insoluble-length bound: for every $l \in \mathbb{N}$,
there is a uniform bound $B \in \mathbb{N}$ on `PaperLib.Group.insolubleLength K` for all finite
groups $K : \mathrm{Type}\,u$ satisfying `PaperLib.Group.HasSylowDerivedLengthLe 2 l K`. -/
@[megatheorem_corollary]
theorem Group.exists_insolubleLength_le_of_sylow_two_derivedLength_le.{u} (l : ℕ) :
    ∃ B : ℕ, ∀ (K : Type u) [Group K] [Finite K],
      Group.HasSylowDerivedLengthLe 2 l K → Group.insolubleLength K ≤ B := by
  obtain ⟨B, hB⟩ := Group.khukhroShumyatsky_insolubleLength_bound l
  refine ⟨B, fun K _ _ hK ↦ ?_⟩
  let e : Shrink.{0} K ≃* K := Shrink.mulEquiv
  have hfin : Finite (Shrink.{0} K) := Finite.of_equiv K e.symm.toEquiv
  have hShr : Group.HasSylowDerivedLengthLe 2 l (Shrink.{0} K) := hK.of_mulEquiv e.symm
  rw [← MulEquiv.insolubleLength_eq e]
  exact hB (Shrink.{0} K) hShr

/-- Bounding-function form of
`PaperLib.Group.exists_insolubleLength_le_of_sylow_two_derivedLength_le`: there exists
$f : \mathbb{N} \to \mathbb{N}$ such that every finite group $K : \mathrm{Type}\,u$ with Sylow
$2$-subgroups of derived length at most $l$ satisfies
`PaperLib.Group.insolubleLength K ≤ f l`. -/
@[megatheorem_corollary]
theorem Group.exists_fun_insolubleLength_le_of_sylow_two_derivedLength_le.{u} :
    ∃ f : ℕ → ℕ, ∀ (l : ℕ) (K : Type u) [Group K] [Finite K],
      Group.HasSylowDerivedLengthLe 2 l K → Group.insolubleLength K ≤ f l :=
  ⟨fun l ↦ Classical.choose (Group.exists_insolubleLength_le_of_sylow_two_derivedLength_le.{u} l),
    fun l ↦ Classical.choose_spec
      (Group.exists_insolubleLength_le_of_sylow_two_derivedLength_le.{u} l)⟩

/-- Exact $l = 0$ specialization via the Feit–Thompson Odd Order Theorem: every finite group $K$
whose Sylow $2$-subgroups have derived length $0$ has odd order and hence insoluble length $0$. -/
@[megatheorem_corollary]
theorem Group.insolubleLength_eq_zero_of_hasSylowDerivedLengthLe_zero.{u} {K : Type u} [Group K]
    [Finite K] (h0 : Group.HasSylowDerivedLengthLe 2 0 K) : Group.insolubleLength K = 0 := by
  have hodd : Odd (Nat.card K) := Group.hasSylowDerivedLengthLe_two_zero_iff_odd_natCard.mp h0
  have hsolv : _root_.Group.IsSolvable K := _root_.Group.isSolvable_of_odd_natCard hodd
  exact Group.insolubleLength_eq_zero_of_isSolvable K

end KhukhroShumyatskyCorollaries

end PaperLib
