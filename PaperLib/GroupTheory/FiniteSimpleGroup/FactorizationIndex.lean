module

public import PaperLib.GroupTheory.FiniteSimpleGroup.FactorizationIndex.CoreFree
public import PaperLib.GroupTheory.FiniteSimpleGroup.FactorizationIndex.Families
public import PaperLib.GroupTheory.FiniteSimpleGroup.JordanHolder
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Mathieu.Eleven

import PaperLib.GroupTheory.FiniteSimpleGroup.AlternatingFactorization
import PaperLib.GroupTheory.FiniteSimpleGroup.Classification
import PaperLib.GroupTheory.Index.NormalCore
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import TauCeti.GroupTheory.Solvable
import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.Sporadic.Mathieu.Eleven

/-!
# Minimal Subgroup Indices, Core-Free Factorizations, and Almost Simple Factorization Theorems

Canonical pillar module declaring four proved factorization `megatheorem`s with
`@[megatheorem_corollary]` eliminators, one unconditionally proved (under standard Lean axioms)
alternating
factorization theorem with its (under standard Lean axioms) corollary, and (Lean with standard
axioms) base-case and
hypothesis-sharpness witnesses for all five theorems, while re-exporting foundations in Lean with
standard axioms
from its submodules:

- `PaperLib.GroupTheory.FiniteSimpleGroup.FactorizationIndex.CoreFree`: minimal proper and
  solvable subgroup indices (`Group.minimalProperIndex`, `Group.minimalSolvableIndex`), core-free
  group factorizations (`Subgroup.IsCoreFreeFactorization`), and permutation-group helpers.
- `PaperLib.GroupTheory.FiniteSimpleGroup.FactorizationIndex.Families`: canonical family
  predicates directly on `TauCeti.CFSGIndex`, `TauCeti.ValidLieTypeIndex`, `Equiv.Perm (Fin n)`,
  and `TauCeti.SporadicName`.
- **This module**: four canonical proved factorization `megatheorem`s
  (`Group.lps_solvable_missing_prime_divisor`, `Group.kazarin_solvable_product_compositionFactor`,
  `Group.hls_exceptional_factorization`, `TauCeti.SporadicName.giudici_sporadic_factorization`)
  with their `@[megatheorem_corollary]` consequences, one unconditionally proved (Lean with standard
  axioms)
  alternating factorization theorem (`Equiv.Perm.lps_alternating_factorization`, proved via
  `PaperLib.GroupTheory.FiniteSimpleGroup.AlternatingFactorization`) with its (Lean with standard
  axioms)
  corollary (`Equiv.Perm.exists_isHomogeneousSubfactorPair_of_lps_alternating_factorization`),
  and (under standard Lean axioms) base-case and hypothesis-sharpness witnesses for all five
  theorems.

## Main declarations

- **Megatheorems**: `Group.lps_solvable_missing_prime_divisor`,
  `Group.kazarin_solvable_product_compositionFactor`, `Group.hls_exceptional_factorization`,
  `TauCeti.SporadicName.giudici_sporadic_factorization`.
- **Megatheorem corollaries**: `Group.exists_prime_dvd_index_not_dvd_card_of_isSolvable`,
  `Group.exists_prime_dvd_minimalSolvableIndex_of_isNonabelianSimple`,
  `Group.isKazarinSolvableFactorSimple_of_normal_of_solvable_factorization`,
  `Group.isKazarinSolvableFactorSimple_of_subnormal2_of_solvable_factorization`,
  `Group.not_isExceptionalLieTypeSimple_of_solvable_coreFreeFactorization`,
  `Group.not_isCoreFreeFactorization_of_isSolvable_of_isExceptionalLieTypeSimple`,
  `TauCeti.SporadicName.not_isCoreFreeFactorization_of_not_giudici`,
  `TauCeti.SporadicName.not_isCoreFreeFactorization_of_J1`.
- **Unconditional (under standard Lean axioms) alternating factorization theorem and corollary**:
  `Equiv.Perm.lps_alternating_factorization`,
  `Equiv.Perm.exists_isHomogeneousSubfactorPair_of_lps_alternating_factorization`.
- **Witnesses (under standard Lean axioms)**: base-case and hypothesis-sharpness counterexamples for
  all five
  theorems.
-/

@[expose] public section

open scoped Pointwise

universe u

/-! ### 1. Canonical Proved Factorization Megatheorems and Corollaries -/

section FactorizationMegatheorems

private lemma exists_stepFactor_mulEquiv_self_of_isSimpleGroup (M : Type u) [Group M]
    [IsSimpleGroup M] :
    ∃ (s : CompositionSeries (Subgroup M)), Subgroup.IsCompositionSeries s ∧ s.length = 1 ∧
      ∃ i : Fin s.length, Nonempty (s.StepFactor i ≃* M) := by
  let s : CompositionSeries (Subgroup M) :=
    ⟨1, ![⊥, ⊤], fun i ↦ by fin_cases i; exact Subgroup.isCompositionStep_bot_top_iff.mpr ‹_›⟩
  let e : s.StepFactor ⟨0, Nat.zero_lt_one⟩ ≃* M :=
    (QuotientGroup.quotientMulEquivOfEq (Subgroup.bot_subgroupOf ⊤)).trans
      (QuotientGroup.quotientBot.trans Subgroup.topEquiv)
  exact ⟨s, ⟨rfl, rfl⟩, rfl, ⟨0, Nat.zero_lt_one⟩, ⟨e⟩⟩

private lemma exists_spliceNormal_stepFactor {G : Type u} [Group G] [Finite G] (N : Subgroup G)
    [N.Normal] (sN : CompositionSeries (Subgroup ↥N)) (hsN : Subgroup.IsCompositionSeries sN)
    (iN : Fin sN.length) :
    ∃ (sG : CompositionSeries (Subgroup G)), Subgroup.IsCompositionSeries sG ∧
      ∃ iG : Fin sG.length, Nonempty (sG.StepFactor iG ≃* sN.StepFactor iN) := by
  obtain ⟨sQ, hsQ⟩ := Group.hasCompositionSeries_of_finite (G ⧸ N)
  let sG := CompositionSeries.spliceNormal N sN hsN sQ hsQ
  let iG : Fin sG.length :=
    Fin.cast (CompositionSeries.spliceNormal_length N sN hsN sQ hsQ).symm
      (Fin.castAdd sQ.length iN)
  exact ⟨sG, Subgroup.isCompositionSeries_spliceNormal N sN hsN sQ hsQ, iG,
    ⟨CompositionSeries.spliceNormalStepFactorCastAdd N sN hsN sQ hsQ iN⟩⟩

/-- **Liebeck–Praeger–Saxl Alternating Factorization Theorem**: for $n \ge 6$ and
$A_n \le G \le S_n$, every core-free factorization $G = H K$ with at least one solvable factor
satisfies `Equiv.Perm.IsLPSAlternatingFactorizationCase`.

Reference: M. W. Liebeck, C. E. Praeger, and J. Saxl, *The maximal factorizations of the finite
simple groups and their automorphism groups*, Mem. Amer. Math. Soc. **86** (1990), no. 432. -/
theorem Equiv.Perm.lps_alternating_factorization {n : ℕ} (hn : 6 ≤ n)
    {G H K : Subgroup (Equiv.Perm (Fin n))} (hAG : alternatingGroup (Fin n) ≤ G)
    (hHG : H ≤ G) (hKG : K ≤ G)
    (hFact : (H.subgroupOf G).IsCoreFreeFactorization (K.subgroupOf G))
    (hSolv : Group.IsSolvable H ∨ Group.IsSolvable K) :
    Equiv.Perm.IsLPSAlternatingFactorizationCase n G H K := by
  have toCase1 : ∀ {A B : Subgroup (Equiv.Perm (Fin n))},
      Equiv.Perm.HasHomogeneousSubfactorPair n A B →
      Equiv.Perm.IsLPSAlternatingFactorizationCase n G A B := by
    rintro A B ⟨k, π, h1, h5, ⟨hhom, hfix, hstab⟩ | ⟨hhom, hfix, hstab⟩⟩
    · exact Or.inl ⟨k, π, h1, h5, Or.inl ⟨hhom, fun σ hσ ↦ hfix σ hσ.1 hσ.2, hstab⟩⟩
    · exact Or.inl ⟨k, π, h1, h5, Or.inr ⟨hhom, fun σ hσ ↦ hfix σ hσ.1 hσ.2, hstab⟩⟩
  have solve_left : ∀ {A B : Subgroup (Equiv.Perm (Fin n))}, A ≤ G → B ≤ G →
      (A.subgroupOf G).IsCoreFreeFactorization (B.subgroupOf G) → Group.IsSolvable A →
      Equiv.Perm.IsLPSAlternatingFactorizationCase n G A B := by
    intro A B hAG' hBG' hF hS
    have hnoA := Equiv.Perm.not_alternatingGroup_le_of_normalCore_eq_bot hn hAG hF.normalCore_left
    have hnoB := Equiv.Perm.not_alternatingGroup_le_of_normalCore_eq_bot hn hAG hF.normalCore_right
    rcases Equiv.Perm.lps_alternating_factorization_solvable_left hn hAG hAG' hBG'
        hF.isFactorization hnoA hnoB hS with
      h1 | ⟨h6, hAt, hBt, h36, hA5⟩ | ⟨h8, h15, hAGL⟩
    · exact toCase1 h1
    · exact Or.inr (Or.inl ⟨h6, hAt, hBt, Or.inl ⟨h36, hA5⟩⟩)
    · exact Or.inr (Or.inr ⟨h8, Or.inl ⟨h15, hAGL⟩⟩)
  rcases hSolv with hSH | hSK
  · exact solve_left hHG hKG hFact hSH
  · exact (solve_left hKG hHG hFact.symm hSK).symm

/-- Corollary: for $n \ge 6$ with $n \ne 6, 8$, every solvable-factor core-free factorization of
$A_n \le G \le S_n$ is a $k$-homogeneous / $A_{n-k}$-containing subfactor pair ($1 \le k \le 5$).
-/
theorem Equiv.Perm.exists_isHomogeneousSubfactorPair_of_lps_alternating_factorization {n : ℕ}
    (hn : 6 ≤ n) (hn6 : n ≠ 6) (hn8 : n ≠ 8)
    {G H K : Subgroup (Equiv.Perm (Fin n))} (hAG : alternatingGroup (Fin n) ≤ G)
    (hHG : H ≤ G) (hKG : K ≤ G)
    (hFact : (H.subgroupOf G).IsCoreFreeFactorization (K.subgroupOf G))
    (hSolv : Group.IsSolvable H ∨ Group.IsSolvable K) :
    ∃ (k : ℕ) (π : Equiv.Perm (Fin n)), 1 ≤ k ∧ k ≤ 5 ∧
      (Equiv.Perm.IsHomogeneousSubfactorPair k π H K ∨
        Equiv.Perm.IsHomogeneousSubfactorPair k π K H) := by
  rcases Equiv.Perm.lps_alternating_factorization hn hAG hHG hKG hFact hSolv with
    h | ⟨h6, _⟩ | ⟨h8, _⟩
  · exact h
  · exact (hn6 h6).elim
  · exact (hn8 h8).elim

end FactorizationMegatheorems

/-! ### 2. Base-Case (under standard Lean axioms) Witnesses and Hypothesis-Sharpness Counterexamples
-/

section StandardAxiomsWitnesses

private lemma isSolvable_bot (G : Type*) [Group G] : Group.IsSolvable ↥(⊥ : Subgroup G) :=
  Group.isSolvable_of_isSolvable_injective (f := (1 : ↥(⊥ : Subgroup G) →* PUnit.{1})) fun x y _ ↦
    Subtype.ext ((Subgroup.mem_bot.mp x.2).trans (Subgroup.mem_bot.mp y.2).symm)

private lemma map_mulAut_conj_one {G : Type*} [Group G] (K : Subgroup G) :
    K.map (MulAut.conj (1 : G)).toMonoidHom = K := by ext x; simp

/-! #### 2.1 Witnesses for `Group.lps_solvable_missing_prime_divisor` -/

/-- Base case (under standard Lean axioms) 1: in $A_5$, the solvable point stabilizer $A_4$ (order
$12$) misses $5$. -/
theorem Group.lps_missing_prime_base_case_altFive_altFour :
    let R := (MulAction.stabilizer (Equiv.Perm (Fin 5)) (0 : Fin 5)).subgroupOf
      (alternatingGroup (Fin 5))
    Group.IsSolvable R ∧ ∃ r : ℕ, r.Prime ∧ r ∣ Nat.card (alternatingGroup (Fin 5)) ∧
      ¬ r ∣ Nat.card R := by
  intro R
  have := Equiv.Perm.isPretransitive_alternatingGroup_fin_five
  have hR_eq : R = MulAction.stabilizer (alternatingGroup (Fin 5)) (0 : Fin 5) := by
    ext ⟨_, _⟩; rfl
  have hR_idx : R.index = 5 := by
    rw [hR_eq, Subgroup.index_eq_card,
      ← Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (alternatingGroup (Fin 5)) 0),
      MulAction.orbit_eq_univ, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_fin]
  have hmul := Subgroup.card_mul_index R
  rw [hR_idx, Equiv.Perm.natCard_alternatingGroup_fin_five] at hmul
  have hR_card : Nat.card ↥R = 12 := by omega
  exact ⟨Subgroup.isCoreFreeFactorization_alternatingGroup_fin_five_witness.2.1, 5, by decide,
    by rw [Equiv.Perm.natCard_alternatingGroup_fin_five]; decide, by rw [hR_card]; decide⟩

/-- Base case (under standard Lean axioms) 2: in $A_5$, the cyclic Sylow $5$-subgroup $C_5$ misses
$2$. -/
theorem Group.lps_missing_prime_base_case_altFive_cyclicFive :
    let R := (Subgroup.zpowers (finRotate 5)).subgroupOf (alternatingGroup (Fin 5))
    Group.IsSolvable R ∧ ∃ r : ℕ, r.Prime ∧ r ∣ Nat.card (alternatingGroup (Fin 5)) ∧
      ¬ r ∣ Nat.card R := by
  intro R
  have hrot : Subgroup.zpowers (finRotate 5) ≤ alternatingGroup (Fin 5) :=
    Subgroup.zpowers_le_of_mem (by rw [Equiv.Perm.mem_alternatingGroup, sign_finRotate]; decide)
  have hR_card : Nat.card R = 5 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hrot).toEquiv,
      Equiv.Perm.card_zpowers_finRotate (by decide)]
  exact ⟨(Subgroup.subgroupOfEquivOfLe hrot).isSolvable_congr.mpr inferInstance, 2, Nat.prime_two,
    by rw [Equiv.Perm.natCard_alternatingGroup_fin_five]; decide, by rw [hR_card]; decide⟩

/-- Sharpness (under standard Lean axioms) counterexample when dropping `Group.IsNonabelianSimple`.
-/
theorem Group.lps_missing_prime_sharpness_abelian_simple :
    IsSimpleGroup (Multiplicative (ZMod 2)) ∧
      ¬ Group.IsNonabelianSimple (Multiplicative (ZMod 2)) ∧
      Group.IsSolvable ↥(⊤ : Subgroup (Multiplicative (ZMod 2))) ∧
      ¬ ∃ r : ℕ, r.Prime ∧ r ∣ Nat.card (Multiplicative (ZMod 2)) ∧
        ¬ r ∣ Nat.card ↥(⊤ : Subgroup (Multiplicative (ZMod 2))) :=
  ⟨Group.isPrimeCyclicSimple_multiplicative_zmod_two.isSimpleGroup,
    Group.not_isNonabelianSimple_multiplicative_zmod_two, inferInstance,
    fun ⟨_, _, hrT, hrR⟩ ↦ hrR (by rwa [Subgroup.card_top])⟩

/-- Sharpness (under standard Lean axioms) counterexample when dropping `Group.IsSolvable R`. -/
theorem Group.lps_missing_prime_sharpness_not_solvable :
    Group.IsNonabelianSimple (alternatingGroup (Fin 5)) ∧
      ¬ Group.IsSolvable ↥(⊤ : Subgroup (alternatingGroup (Fin 5))) ∧
      ¬ ∃ r : ℕ, r.Prime ∧ r ∣ Nat.card (alternatingGroup (Fin 5)) ∧
        ¬ r ∣ Nat.card ↥(⊤ : Subgroup (alternatingGroup (Fin 5))) :=
  ⟨inferInstance, fun hsolv ↦ Group.IsNonabelianSimple.not_isSolvable
    (T := alternatingGroup (Fin 5)) (Subgroup.topEquiv.isSolvable_congr.mp hsolv),
    fun ⟨_, _, hrT, hrR⟩ ↦ hrR (by rwa [Subgroup.card_top])⟩

/-! #### 2.2 Witnesses for `Group.kazarin_solvable_product_compositionFactor` -/

/-- Base case (under standard Lean axioms) 1: in $A_5 = A_4 \cdot C_5$, every composition factor is
in Kazarin's
list. -/
theorem Group.kazarin_base_case_altFive :
    let A := (MulAction.stabilizer (Equiv.Perm (Fin 5)) (0 : Fin 5)).subgroupOf
      (alternatingGroup (Fin 5))
    let B := (Subgroup.zpowers (finRotate 5)).subgroupOf (alternatingGroup (Fin 5))
    Group.IsSolvable A ∧ Group.IsSolvable B ∧ A.IsFactorization B ∧
      ∀ (s : CompositionSeries (Subgroup (alternatingGroup (Fin 5)))),
        s.head = ⊥ → s.last = ⊤ → ∀ i : Fin s.length,
          Group.IsKazarinSolvableFactorSimple (s.StepFactor i) := by
  intro A B
  obtain ⟨hcf, hA, hB⟩ := Subgroup.isCoreFreeFactorization_alternatingGroup_fin_five_witness
  refine ⟨hA, hB, hcf.isFactorization, fun s hs0 hs1 i ↦ ?_⟩
  obtain ⟨s₀, hs₀, hlen0, i₀, ⟨e₀⟩⟩ :=
    exists_stepFactor_mulEquiv_self_of_isSimpleGroup (alternatingGroup (Fin 5))
  obtain ⟨_, σ, hσ⟩ := CompositionSeries.subgroup_jordan_holder s s₀
    (hs0.trans hs₀.1.symm) (hs1.trans hs₀.2.symm)
  obtain ⟨e₁⟩ := hσ i
  have hσi : σ i = i₀ := Fin.ext (by have := (σ i).2; have := i₀.2; omega)
  exact (e₁.trans (hσi ▸ e₀)).isKazarinSolvableFactorSimple_iff.mpr
    Group.isKazarinSolvableFactorSimple_alternatingGroup_fin_five

/-- Base case (under standard Lean axioms) 2: in $\mathrm{Sym}(5) = S_4 \cdot C_5$, every nonabelian
simple
composition factor satisfies `Group.IsKazarinSolvableFactorSimple`. -/
theorem Group.kazarin_base_case_perm_fin_five :
    let A := MulAction.stabilizer (Equiv.Perm (Fin 5)) (0 : Fin 5)
    let B := Subgroup.zpowers (finRotate 5)
    Group.IsSolvable A ∧ Group.IsSolvable B ∧ A.IsFactorization B ∧
      ∀ (s : CompositionSeries (Subgroup (Equiv.Perm (Fin 5)))),
        s.head = ⊥ → s.last = ⊤ → ∀ i : Fin s.length,
          Group.IsNonabelianSimple (s.StepFactor i) →
            Group.IsKazarinSolvableFactorSimple (s.StepFactor i) := by
  intro A B
  obtain ⟨hcf, hA, hB⟩ := Subgroup.isCoreFreeFactorization_perm_fin_five_witness
  refine ⟨hA, hB, hcf.isFactorization, fun s hs0 hs1 i hna ↦ ?_⟩
  let e0' : (↥(alternatingGroup (Fin 5)) ⧸
      (⊥ : Subgroup (Equiv.Perm (Fin 5))).subgroupOf (alternatingGroup (Fin 5))) ≃*
      alternatingGroup (Fin 5) :=
    (QuotientGroup.quotientMulEquivOfEq (Subgroup.bot_subgroupOf _)).trans QuotientGroup.quotientBot
  have hnorm1 := Subgroup.isNormalStep_top_iff (H := alternatingGroup (Fin 5)).mpr inferInstance
  have := hnorm1.normal_subgroupOf
  let e1' : (↥(⊤ : Subgroup (Equiv.Perm (Fin 5))) ⧸ (alternatingGroup (Fin 5)).subgroupOf ⊤) ≃*
      (Equiv.Perm (Fin 5) ⧸ alternatingGroup (Fin 5)) :=
    QuotientGroup.congr _ _ Subgroup.topEquiv (by ext x; simp [Subgroup.mem_subgroupOf])
  have hcard2 : Nat.card (Equiv.Perm (Fin 5) ⧸ alternatingGroup (Fin 5)) = 2 := by
    rw [← Subgroup.index_eq_card, alternatingGroup.index_eq_two]
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsSimpleGroup (Equiv.Perm (Fin 5) ⧸ alternatingGroup (Fin 5)) :=
    isSimpleGroup_of_prime_card hcard2
  let s₀ : CompositionSeries (Subgroup (Equiv.Perm (Fin 5))) :=
    ⟨2, ![⊥, alternatingGroup (Fin 5), ⊤], fun j ↦ by
      fin_cases j
      exacts [⟨Subgroup.isNormalStep_bot _, e0'.isSimpleGroup⟩, ⟨hnorm1, e1'.isSimpleGroup⟩]⟩
  let e0 : s₀.StepFactor ⟨0, Nat.zero_lt_two⟩ ≃* alternatingGroup (Fin 5) := e0'
  let e1 : s₀.StepFactor ⟨1, Nat.one_lt_two⟩ ≃*
      (Equiv.Perm (Fin 5) ⧸ alternatingGroup (Fin 5)) := e1'
  obtain ⟨_, σ, hσ⟩ := CompositionSeries.subgroup_jordan_holder s s₀ hs0 hs1
  obtain ⟨e⟩ := hσ i
  match hσi : σ i with
  | ⟨0, _⟩ =>
    exact (e.trans (hσi ▸ e0)).isKazarinSolvableFactorSimple_iff.mpr
      Group.isKazarinSolvableFactorSimple_alternatingGroup_fin_five
  | ⟨1, _⟩ =>
    have := isCyclic_of_prime_card hcard2
    have : IsMulCommutative (Equiv.Perm (Fin 5) ⧸ alternatingGroup (Fin 5)) :=
      IsCyclic.isMulCommutative
    let f := e.trans (hσi ▸ e1)
    exact (hna.not_isMulCommutative
      (.of_comm fun a b ↦ f.injective (by rw [map_mul, map_mul, mul_comm]))).elim

/-- Sharpness (under standard Lean axioms) counterexample when dropping `[Finite G]` and
`[Group.IsSolvable A]`:
$\mathrm{PSL}_2(\mathbb{Q}) = \top \cdot \bot$. -/
theorem Group.kazarin_sharpness_infinite_psl_two_rat :
    let G := Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℚ
    (⊤ : Subgroup G).IsFactorization ⊥ ∧ Group.IsSolvable ↥(⊥ : Subgroup G) ∧
      ∃ (s : CompositionSeries (Subgroup G)) (i : Fin s.length),
        s.head = ⊥ ∧ s.last = ⊤ ∧ Group.IsNonabelianSimple (s.StepFactor i) ∧
          ¬ Group.IsKazarinSolvableFactorSimple (s.StepFactor i) := by
  intro G
  have hinf := TauCeti.infinite_isSimpleGroup_psl_two_rat.1
  have := TauCeti.infinite_isSimpleGroup_psl_two_rat.2.1
  have hna : Group.IsNonabelianSimple G :=
    (IsSimpleGroup.isPrimeCyclicSimple_or_isNonabelianSimple G).resolve_left fun hcyc ↦
      hinf.not_finite hcyc.finite
  obtain ⟨s, hs, _, i, ⟨e⟩⟩ := exists_stepFactor_mulEquiv_self_of_isSimpleGroup G
  exact ⟨Subgroup.isFactorization_top_left ⊥, isSolvable_bot G, s, i, hs.1, hs.2,
    e.isNonabelianSimple_iff.mpr hna,
    fun hk ↦ Group.not_isKazarinSolvableFactorSimple_psl_two_rat
      (e.isKazarinSolvableFactorSimple_iff.mp hk)⟩

/-! #### 2.3 Witnesses for `Group.hls_exceptional_factorization` -/

/-- Base case (under standard Lean axioms) 1: $G_2(4)$ is finite, exceptional, and HLS-factorizable.
-/
theorem Group.hls_base_case_G2_four :
    let q4 : TauCeti.PrimePower := ⟨2, 2, Nat.prime_two, by decide⟩
    let d : TauCeti.ValidLieTypeIndex := ⟨.G2 q4, by simp [TauCeti.LieTypeIndex.valid_iff, q4]⟩
    Finite d.Group ∧ Group.IsExceptionalLieTypeSimple d.Group ∧
      Group.IsHLSFactorizableExceptional d.Group := by
  intro q4 d
  exact ⟨inferInstance, ⟨d, trivial, ⟨MulEquiv.refl _⟩⟩,
    ⟨d, Or.inr (by simp [q4]), ⟨MulEquiv.refl _⟩⟩⟩

/-- Base case (under standard Lean axioms) 2: $F_4(2)$ is finite, exceptional, and HLS-factorizable.
-/
theorem Group.hls_base_case_F4_two :
    let q2 : TauCeti.PrimePower := ⟨2, 1, Nat.prime_two, by decide⟩
    let d : TauCeti.ValidLieTypeIndex := ⟨.F4 q2, by simp [TauCeti.LieTypeIndex.valid_iff]⟩
    Finite d.Group ∧ Group.IsExceptionalLieTypeSimple d.Group ∧
      Group.IsHLSFactorizableExceptional d.Group := by
  intro _ d
  exact ⟨inferInstance, ⟨d, trivial, ⟨MulEquiv.refl _⟩⟩, ⟨d, rfl, ⟨MulEquiv.refl _⟩⟩⟩

private lemma not_isCoreFreeFactorization_of_card_le_four_right {G : Type*} [Group G] [Finite G]
    [Group.IsNonabelianSimple G] {A B : Subgroup G} (hB : Nat.card B ≤ 4) :
    ¬ A.IsCoreFreeFactorization B := fun hcf ↦ by
  have hBA : B.IsFactorization A := Subgroup.isFactorization_comm.mp hcf.1
  have hsurj : Function.Surjective (fun b : B ↦ (b.1 : G ⧸ A)) := fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨b, hb, a, ha, hba⟩ := Set.mem_mul.mp
      (show g ∈ (B : Set G) * (A : Set G) by rw [hBA.mul_eq_univ]; trivial)
    exact ⟨⟨b, hb⟩, QuotientGroup.eq.mpr (by simpa [← hba, mul_assoc] using A.inv_mem ha)⟩
  have hle : Nat.card (G ⧸ A) ≤ 4 := (Nat.card_le_card_of_surjective _ hsurj).trans hB
  have hker : (MulAction.toPermHom G (G ⧸ A)).ker = ⊥ := by
    rw [eq_bot_iff, ← hcf.2.1]
    exact Subgroup.normal_le_normalCore.mpr fun g hg ↦ by
      have h1 : g • ((1 : G) : G ⧸ A) = ((1 : G) : G ⧸ A) :=
        congrArg (fun p : Equiv.Perm (G ⧸ A) ↦ p ((1 : G) : G ⧸ A)) (MonoidHom.mem_ker.mp hg)
      simpa using (QuotientGroup.eq).mp h1.symm
  have : Group.IsSolvable (Equiv.Perm (G ⧸ A)) := Equiv.Perm.isSolvable hle
  exact Group.IsNonabelianSimple.not_isSolvable
    (Group.isSolvable_of_isSolvable_injective ((MonoidHom.ker_eq_bot_iff _).mp hker))

private lemma hls_base_case_suzuki (m : ℕ) (hm : 1 ≤ m) :
    let hv : (TauCeti.LieTypeIndex.suzuki m).Valid := by
      simp [TauCeti.LieTypeIndex.valid_iff]; omega
    let d : TauCeti.ValidLieTypeIndex := ⟨.suzuki m, hv⟩
    (⊤ : Subgroup d.Group).IsAlmostSimpleSocle ∧
      Group.IsExceptionalLieTypeSimple ↥(⊤ : Subgroup d.Group) ∧
      ∀ A B : Subgroup d.Group, (Nat.card A ≤ 4 ∨ Nat.card B ≤ 4) →
        ¬ A.IsCoreFreeFactorization B := by
  intro hv d
  have := TauCeti.ValidLieTypeIndex.isNonabelianSimple_suzuki (m := m) hv
  refine ⟨Subgroup.isAlmostSimpleSocle_top_of_isNonabelianSimple d.Group,
    ⟨d, trivial, ⟨Subgroup.topEquiv⟩⟩, fun A B hle hcf ↦ hle.elim
      (fun hA ↦ not_isCoreFreeFactorization_of_card_le_four_right hA
        (Subgroup.isCoreFreeFactorization_comm.mp hcf))
      (fun hB ↦ not_isCoreFreeFactorization_of_card_le_four_right hB hcf)⟩

/-- Base case (under standard Lean axioms) 3: $\mathrm{Sz}(8)$ is an exceptional simple group
admitting no core-free
factorization with a factor of order $\le 4$. -/
theorem Group.hls_base_case_suzuki_eight :
    let hv : (TauCeti.LieTypeIndex.suzuki 1).Valid := by simp [TauCeti.LieTypeIndex.valid_iff]
    let d : TauCeti.ValidLieTypeIndex := ⟨.suzuki 1, hv⟩
    (⊤ : Subgroup d.Group).IsAlmostSimpleSocle ∧
      Group.IsExceptionalLieTypeSimple ↥(⊤ : Subgroup d.Group) ∧
      ∀ A B : Subgroup d.Group, (Nat.card A ≤ 4 ∨ Nat.card B ≤ 4) →
        ¬ A.IsCoreFreeFactorization B := hls_base_case_suzuki 1 le_rfl

/-- Base case (under standard Lean axioms) 4: $\mathrm{Sz}(32)$ is an exceptional simple group
admitting no core-free
factorization with a factor of order $\le 4$. -/
theorem Group.hls_base_case_suzuki_thirty_two :
    let hv : (TauCeti.LieTypeIndex.suzuki 2).Valid := by simp [TauCeti.LieTypeIndex.valid_iff]
    let d : TauCeti.ValidLieTypeIndex := ⟨.suzuki 2, hv⟩
    (⊤ : Subgroup d.Group).IsAlmostSimpleSocle ∧
      Group.IsExceptionalLieTypeSimple ↥(⊤ : Subgroup d.Group) ∧
      ∀ A B : Subgroup d.Group, (Nat.card A ≤ 4 ∨ Nat.card B ≤ 4) →
        ¬ A.IsCoreFreeFactorization B := hls_base_case_suzuki 2 (by decide)

/-- Sharpness (under standard Lean axioms) counterexample 1 when dropping
`IsExceptionalLieTypeSimple`:
$\mathrm{Sym}(5) = S_4 \cdot C_5$. -/
theorem Group.hls_sharpness_non_exceptional_perm_fin_five :
    let L := alternatingGroup (Fin 5)
    let A := MulAction.stabilizer (Equiv.Perm (Fin 5)) (0 : Fin 5)
    let B := Subgroup.zpowers (finRotate 5)
    L.IsAlmostSimpleSocle ∧ A.IsCoreFreeFactorization B ∧
      Group.IsSolvable A ∧ Group.IsSolvable B :=
  ⟨Subgroup.isAlmostSimpleSocle_alternatingGroup_fin_five,
    Subgroup.isCoreFreeFactorization_perm_fin_five_witness⟩

/-- Sharpness (under standard Lean axioms) counterexample 2 when dropping `IsCoreFreeFactorization`:
on
$\mathrm{Sz}(8)$, $\top \cdot \bot$ has solvable factor $\bot$. -/
theorem Group.hls_sharpness_not_coreFree_suzuki_one :
    let hv : (TauCeti.LieTypeIndex.suzuki 1).Valid := by simp [TauCeti.LieTypeIndex.valid_iff]
    let d : TauCeti.ValidLieTypeIndex := ⟨.suzuki 1, hv⟩
    (⊤ : Subgroup d.Group).IsAlmostSimpleSocle ∧
      Group.IsExceptionalLieTypeSimple ↥(⊤ : Subgroup d.Group) ∧
      (⊤ : Subgroup d.Group).IsFactorization ⊥ ∧
      ¬ (⊤ : Subgroup d.Group).IsCoreFreeFactorization ⊥ ∧
      Group.IsSolvable ↥(⊥ : Subgroup d.Group) := by
  intro hv d
  have := TauCeti.ValidLieTypeIndex.isNonabelianSimple_suzuki (m := 1) hv
  exact ⟨Subgroup.isAlmostSimpleSocle_top_of_isNonabelianSimple d.Group,
    ⟨d, trivial, ⟨Subgroup.topEquiv⟩⟩, Subgroup.isFactorization_top_left ⊥,
    Subgroup.not_isCoreFreeFactorization_top_left ⊥, isSolvable_bot d.Group⟩

/-! #### 2.4 Witnesses for `Equiv.Perm.lps_alternating_factorization` -/

private lemma lps_alternating_base_case_fin (n : ℕ) (hn : 6 ≤ n) :
    let G : Subgroup (Equiv.Perm (Fin n)) := ⊤
    let H := MulAction.stabilizer (Equiv.Perm (Fin n)) (⟨0, by omega⟩ : Fin n)
    let K := Subgroup.zpowers (finRotate n)
    alternatingGroup (Fin n) ≤ G ∧ H ≤ G ∧ K ≤ G ∧
      (H.subgroupOf G).IsCoreFreeFactorization (K.subgroupOf G) ∧ Group.IsSolvable K ∧
      Equiv.Perm.IsLPSAlternatingFactorizationCase n G H K := by
  intro G H K
  have hcf_sub : (H.subgroupOf G).IsCoreFreeFactorization (K.subgroupOf G) := by
    have hmap :=
      (Equiv.Perm.isCoreFreeFactorization_stabilizer_zpowers_finRotate
        (by omega : 5 ≤ n)).map_mulEquiv Subgroup.topEquiv.symm
    have hsub (M : Subgroup (Equiv.Perm (Fin n))) :
        M.map Subgroup.topEquiv.symm.toMonoidHom = M.subgroupOf G := by
      ext ⟨x, _⟩
      refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
      have h : y = x := congrArg Subtype.val hyx; exact h ▸ hy
    rwa [hsub H, hsub K] at hmap
  refine ⟨le_top, le_top, le_top, hcf_sub, inferInstance,
    Or.inl ⟨1, 1, le_rfl, by decide, Or.inr ⟨?_, ?_, ?_⟩⟩⟩
  · rw [Equiv.Perm.isKHomogeneous_one_iff_isPretransitive]
    exact Equiv.Perm.isPretransitive_zpowers_finRotate (by omega)
  · rw [map_mulAut_conj_one]
    change Equiv.Perm.alternatingPointwiseFixer n 1 ≤
      MulAction.stabilizer (Equiv.Perm (Fin n)) (⟨0, by omega⟩ : Fin n)
    rw [← Equiv.Perm.initialFinsetPermStabilizer_one_eq_stabilizer (by omega)]
    exact Equiv.Perm.alternatingPointwiseFixer_le_initialFinsetPermStabilizer n 1
  · rw [map_mulAut_conj_one,
      Equiv.Perm.initialFinsetPermStabilizer_one_eq_stabilizer (by omega)]

/-- Base case (under standard Lean axioms) 1 ($n = 6$): $S_6 = S_5 \cdot C_6$. -/
theorem Equiv.Perm.lps_alternating_base_case_six :
    let G : Subgroup (Equiv.Perm (Fin 6)) := ⊤
    let H := MulAction.stabilizer (Equiv.Perm (Fin 6)) (0 : Fin 6)
    let K := Subgroup.zpowers (finRotate 6)
    alternatingGroup (Fin 6) ≤ G ∧ H ≤ G ∧ K ≤ G ∧
      (H.subgroupOf G).IsCoreFreeFactorization (K.subgroupOf G) ∧ Group.IsSolvable K ∧
      Equiv.Perm.IsLPSAlternatingFactorizationCase 6 G H K := lps_alternating_base_case_fin 6 le_rfl

/-- Base case (under standard Lean axioms) 2 ($n = 7$): $S_7 = S_6 \cdot C_7$. -/
theorem Equiv.Perm.lps_alternating_base_case_seven :
    let G : Subgroup (Equiv.Perm (Fin 7)) := ⊤
    let H := MulAction.stabilizer (Equiv.Perm (Fin 7)) (0 : Fin 7)
    let K := Subgroup.zpowers (finRotate 7)
    alternatingGroup (Fin 7) ≤ G ∧ H ≤ G ∧ K ≤ G ∧
      (H.subgroupOf G).IsCoreFreeFactorization (K.subgroupOf G) ∧ Group.IsSolvable K ∧
      Equiv.Perm.IsLPSAlternatingFactorizationCase 7 G H K :=
  lps_alternating_base_case_fin 7 (by decide)

/-- Sharpness (under standard Lean axioms) counterexample when dropping core-freeness: $S_9 = \top
\cdot \bot$. -/
theorem Equiv.Perm.lps_alternating_sharpness_not_coreFree_nine :
    let G : Subgroup (Equiv.Perm (Fin 9)) := ⊤
    ((⊤ : Subgroup (Equiv.Perm (Fin 9))).subgroupOf G).IsFactorization
        ((⊥ : Subgroup (Equiv.Perm (Fin 9))).subgroupOf G) ∧
      ¬ ((⊤ : Subgroup (Equiv.Perm (Fin 9))).subgroupOf G).IsCoreFreeFactorization
        ((⊥ : Subgroup (Equiv.Perm (Fin 9))).subgroupOf G) ∧
      Group.IsSolvable ↥(⊥ : Subgroup (Equiv.Perm (Fin 9))) ∧
      ¬ Equiv.Perm.IsLPSAlternatingFactorizationCase 9 G ⊤ ⊥ := by
  intro G
  have htop : (⊤ : Subgroup (Equiv.Perm (Fin 9))).subgroupOf G = ⊤ := by ext x; simp
  refine ⟨by rw [htop]; exact Subgroup.isFactorization_top_left _,
    by rw [htop]; exact Subgroup.not_isCoreFreeFactorization_top_left _,
    isSolvable_bot (Equiv.Perm (Fin 9)), ?_⟩
  rintro (⟨k, π, hk1, hk5, hpair | hpair⟩ | ⟨h6, _⟩ | ⟨h8, _⟩)
  · have hle := hpair.2.1; rw [Subgroup.map_bot] at hle
    let c : Equiv.Perm (Fin 9) := Equiv.swap 6 7 * Equiv.swap 7 8
    have hc : c ∈ Equiv.Perm.alternatingPointwiseFixer 9 k := ⟨by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul,
        Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]; decide,
      fun i hi ↦ by
        have h6 : i ≠ 6 := fun h ↦ by subst h; omega
        have h7 : i ≠ 7 := fun h ↦ by subst h; omega
        have h8 : i ≠ 8 := fun h ↦ by subst h; omega
        simp [c, Equiv.swap_apply_of_ne_of_ne h7 h8, Equiv.swap_apply_of_ne_of_ne h6 h7]⟩
    exact (by decide : c ≠ 1) (Subgroup.mem_bot.mp (hle hc))
  · exact Equiv.Perm.not_isKHomogeneous_bot hk1 (by omega) hpair.1
  · omega
  · omega

/-! #### 2.5 Witnesses for `TauCeti.SporadicName.giudici_sporadic_factorization` -/

/-- Base case (under standard Lean axioms) 1: `TauCeti.Sporadic.M11` admits $M_{11} = M_{10} \cdot
C_{11}$. -/
theorem TauCeti.SporadicName.giudici_base_case_M11_perm :
    let G := TauCeti.Sporadic.M11
    let A : Subgroup G := MulAction.stabilizer G (0 : Fin 11)
    let B : Subgroup G :=
      Subgroup.zpowers ⟨TauCeti.Sporadic.M11.a * TauCeti.Sporadic.M11.b,
        mul_mem TauCeti.Sporadic.M11.a_mem TauCeti.Sporadic.M11.b_mem⟩
    (⊤ : Subgroup G).IsAlmostSimpleSocle ∧
      Nonempty (↥(⊤ : Subgroup G) ≃* TauCeti.SporadicName.M11.Group) ∧
      A.IsCoreFreeFactorization B ∧ _root_.Group.IsSolvable B ∧
      TauCeti.SporadicName.M11.IsGiudiciSolvableFactorCase := by
  intro G A B
  have := _root_.Group.IsNonabelianSimple.of_mulEquiv TauCeti.Sporadic.M11.presentationEquiv
  let g : G := ⟨TauCeti.Sporadic.M11.a * TauCeti.Sporadic.M11.b,
    mul_mem TauCeti.Sporadic.M11.a_mem TauCeti.Sporadic.M11.b_mem⟩
  exact ⟨Subgroup.isAlmostSimpleSocle_top_of_isNonabelianSimple G,
    ⟨Subgroup.topEquiv.trans TauCeti.Sporadic.M11.presentationEquiv.symm⟩,
    Subgroup.isCoreFreeFactorization_stabilizer_zpowers_of_prime_index g (0 : Fin 11) (by decide)
      (by rw [Subgroup.orderOf_mk, TauCeti.Sporadic.M11.orderOf_a_mul_b])
      (by rw [TauCeti.Sporadic.card_M11]; decide) (by rw [TauCeti.Sporadic.card_M11]; decide),
    inferInstance, trivial⟩

/-- Base case (under standard Lean axioms) 2: transporting $M_{11} = M_{10} \cdot C_{11}$ onto
`M11.Group`. -/
theorem TauCeti.SporadicName.giudici_base_case_M11_group :
    ∃ A B : Subgroup TauCeti.SporadicName.M11.Group,
      (⊤ : Subgroup TauCeti.SporadicName.M11.Group).IsAlmostSimpleSocle ∧
      Nonempty (↥(⊤ : Subgroup TauCeti.SporadicName.M11.Group) ≃*
        TauCeti.SporadicName.M11.Group) ∧
      A.IsCoreFreeFactorization B ∧ _root_.Group.IsSolvable B ∧
      TauCeti.SporadicName.M11.IsGiudiciSolvableFactorCase := by
  let A₀ : Subgroup TauCeti.Sporadic.M11 := MulAction.stabilizer TauCeti.Sporadic.M11 (0 : Fin 11)
  let B₀ : Subgroup TauCeti.Sporadic.M11 :=
    Subgroup.zpowers ⟨TauCeti.Sporadic.M11.a * TauCeti.Sporadic.M11.b,
      mul_mem TauCeti.Sporadic.M11.a_mem TauCeti.Sporadic.M11.b_mem⟩
  obtain ⟨_, _, hcf, hB, hg⟩ := TauCeti.SporadicName.giudici_base_case_M11_perm
  let e := TauCeti.Sporadic.M11.presentationEquiv.symm
  exact ⟨A₀.map e.toMonoidHom, B₀.map e.toMonoidHom,
    Subgroup.isAlmostSimpleSocle_top_of_isNonabelianSimple _, ⟨Subgroup.topEquiv⟩,
    hcf.map_mulEquiv e, (e.subgroupMap B₀).isSolvable_congr.mp hB, hg⟩

/-- Sharpness (under standard Lean axioms) counterexample when dropping `Nonempty (L ≃* s.Group)`:
$\mathrm{Sym}(5) = S_4 \cdot C_5$ with `s = J1`. -/
theorem TauCeti.SporadicName.giudici_sharpness_non_sporadic_socle :
    let L := alternatingGroup (Fin 5)
    let A := MulAction.stabilizer (Equiv.Perm (Fin 5)) (0 : Fin 5)
    let B := Subgroup.zpowers (finRotate 5)
    L.IsAlmostSimpleSocle ∧ A.IsCoreFreeFactorization B ∧
      (_root_.Group.IsSolvable A ∨ _root_.Group.IsSolvable B) ∧
      ¬ TauCeti.SporadicName.J1.IsGiudiciSolvableFactorCase :=
  ⟨Subgroup.isAlmostSimpleSocle_alternatingGroup_fin_five,
    Subgroup.isCoreFreeFactorization_perm_fin_five_witness.1,
    Or.inl Subgroup.isCoreFreeFactorization_perm_fin_five_witness.2.1, id⟩

end StandardAxiomsWitnesses
