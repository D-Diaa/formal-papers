module

public import PaperLib.SetTheory.IteratedProperForcing.ProperStage
public import PaperLib.SetTheory.Cardinal.CardinalInvariants.PseudointersectionBounds
public import PaperLib.Topology.SelectionPrinciples.ContinuumCardinals

import PaperLib.SetTheory.Cardinal.Characteristics
import PaperLib.SetTheory.Forcing.Closure
import PaperLib.SetTheory.Forcing.CohenCollapse
import PaperLib.SetTheory.Forcing.InfiniteSunflower
import PaperLib.SetTheory.IteratedProperForcing.IdealSaturation
import PaperLib.SetTheory.IteratedProperForcing.MartinsAxiomConsequences
import PaperLib.Topology.SelectionPrinciples.BaireCardinals
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Pairing
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Bases
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Baumgartner's Axiom A, Countable-Support Fusion, Knaster Products, and Martin's Axiom

This module develops four central pillars of proper forcing, chain conditions, and Martin's Axiom
under standard Lean axioms:

1. **Baumgartner's Axiom A (`SetTheory.BaumgartnerMillikenDef.SatisfiesBaumgartnerAxiomA`)**:
   - The `BaumgartnerAxiomAStructure P` fusion-relation structure with `leAt`, transitivity,
     monotonicity, strong fusion, and dense-open countable predense refinement, together with
     equivalence to the antichain and maximal-antichain compatibility formulations.
   - Unification of `ccc` (`Forcing.HasCCC`) and `ω`-closed (`Forcing.IsOmegaClosed`) forcing
     preorders under Axiom A.
   - The Fusion Lemma (`fusion_countable_refinement`), closure under countable-support fusion
     (`exists_countableSupport_fusion_lowerBound`), countable-factor products
     (`satisfiesBaumgartnerAxiomA_prod_of_countable`), and two-step properness
     (`twoStep_isProper_of_satisfiesBaumgartnerAxiomA`).
   - Nontrivial positive and negative witnesses on `Forcing.BinaryTreeCond`,
     `Forcing.AddPoset (Cardinal.aleph 1) (Set ℕ) Bool`, their product, and
     `Forcing.LevyCollapse (Set ℕ)`.
2. **Properness and `ω₁`-Preservation (`axiomAPoset_isProper_preservesOmega1`)**:
   - Explicit Player II winning strategy in Shelah's properness game from an Axiom A structure,
     yielding `Forcing.IsProper P`, countable trapping of ordinal names, and non-collapse of `ω₁`.
3. **Shanin's Δ-System Lemma and Arbitrary Finite-Support Knaster Products
   (`knasterPoset_finiteProduct_isCCC`)**:
   - Generalizes countable-factor results to arbitrary families `P : I → Type v` of Knaster posets
     with `OrderTop`, proving both `Forcing.IsKnaster` and `Forcing.HasCCC` for
     `Forcing.FinSupportProd P`.
4. **Rasiowa–Sikorski, `addMeager`, Booth's Lemma, Bounding Number, and Continuum Cardinality
   (`martinsAxiom_meagerUnion_and_bounding`)**:
   - Unconditional `MA(ℵ₀)`, the meager ideal additivity cardinal `addMeager`, Booth's Lemma
     (`κ < PaperLib.Cardinal.pseudointersectionNumber`), meager union additivity under `MA(κ)`
     (`κ < addMeager`), `κ < Cardinal.boundingNumber`, and `(2 : Cardinal.{0}) ^ lam = 𝔠` for
     `ℵ₀ ≤ lam ≤ κ`.
-/

public section

open scoped Cardinal Ordinal

universe u v w

namespace SetTheory.BaumgartnerMillikenDef

/-! ### 1. Baumgartner's Axiom A, Fusion, Countable-Support Fusion, and Unification -/

section AxiomADefinition

/-- A **Baumgartner Axiom A structure** on a forcing preorder `(P, ≤)` (`q ≤ p` means `q` extends
`p`), equipping `P` with a refining family of preorders `leAt n` satisfying fusion and countable
predense refinement of dense open subsets. -/
@[ext]
structure BaumgartnerAxiomAStructure (P : Type u) [Preorder P] : Type u where
  /-- Level-`n` refinement relation graph `{(q, p) | q ≤_n p}`. -/
  rel : ℕ → Set (P × P)
  /-- Every level-`n` refinement extends in the underlying forcing preorder: `q ≤_n p → q ≤ p`. -/
  le_of_leAt : ∀ ⦃n : ℕ⦄ ⦃q p : P⦄, (q, p) ∈ rel n → q ≤ p
  /-- Reflexivity of level-`n` refinement. -/
  leAt_refl : ∀ (n : ℕ) (p : P), (p, p) ∈ rel n
  /-- Transitivity of level-`n` refinement. -/
  leAt_trans : ∀ ⦃n : ℕ⦄ ⦃r q p : P⦄, (r, q) ∈ rel n → (q, p) ∈ rel n → (r, p) ∈ rel n
  /-- Monotonicity across levels: `m ≤ n → q ≤_n p → q ≤_m p`. -/
  leAt_mono : ∀ ⦃m n : ℕ⦄ ⦃q p : P⦄, m ≤ n → (q, p) ∈ rel n → (q, p) ∈ rel m
  /-- Strong fusion axiom: any sequence with `f (n + 1) ≤_n f n` has a bound `q` with
  `∀ n, q ≤_n f n`. -/
  fusion : ∀ f : ℕ → P, (∀ n : ℕ, (f (n + 1), f n) ∈ rel n) →
    ∃ q : P, ∀ n : ℕ, (q, f n) ∈ rel n
  /-- Dense-open refinement axiom: for every `p`, `n`, and dense open `D`, some `q ≤_n p` admits a
  countable subset `B ⊆ D` that is predense below `q`. -/
  dense_refinement : ∀ (p : P) (n : ℕ) (D : Set P), Forcing.IsDense D → IsLowerSet D →
    ∃ q : P, (q, p) ∈ rel n ∧ ∃ B ⊆ D, B.Countable ∧ Forcing.IsPredenseBelow q B

/-- Level-`n` refinement relation `q ≤_n p` of a `BaumgartnerAxiomAStructure`. -/
@[expose] def BaumgartnerAxiomAStructure.leAt {P : Type u} [Preorder P]
    (S : BaumgartnerAxiomAStructure P) (n : ℕ) (q p : P) : Prop :=
  (q, p) ∈ S.rel n

/-- Characterization of `BaumgartnerAxiomAStructure.leAt`. -/
@[simp, grind =]
theorem BaumgartnerAxiomAStructure.leAt_iff {P : Type u} [Preorder P]
    (S : BaumgartnerAxiomAStructure P) (n : ℕ) (q p : P) :
    S.leAt n q p ↔ (q, p) ∈ S.rel n :=
  Iff.rfl

/-- A forcing preorder `(P, ≤)` **satisfies Baumgartner's Axiom A** if it admits a
`BaumgartnerAxiomAStructure`. -/
def SatisfiesBaumgartnerAxiomA (P : Type u) [Preorder P] : Prop :=
  Nonempty (BaumgartnerAxiomAStructure P)

/-- Definitional equality for `SatisfiesBaumgartnerAxiomA`. -/
theorem satisfiesBaumgartnerAxiomA_def (P : Type u) [Preorder P] :
    SatisfiesBaumgartnerAxiomA P = Nonempty (BaumgartnerAxiomAStructure P) := by
  rfl

/-- Characterization of `SatisfiesBaumgartnerAxiomA`. -/
@[simp, grind =]
theorem satisfiesBaumgartnerAxiomA_iff (P : Type u) [Preorder P] :
    SatisfiesBaumgartnerAxiomA P ↔ Nonempty (BaumgartnerAxiomAStructure P) :=
  Iff.rfl

/-- Every level-`0` refinement `S.leAt 0 q p` implies `q ≤ p`. -/
theorem BaumgartnerAxiomAStructure.le_of_leAt_zero {P : Type u} [Preorder P]
    (S : BaumgartnerAxiomAStructure P) {q p : P} (h : S.leAt 0 q p) : q ≤ p :=
  S.le_of_leAt h

/-- From any `BaumgartnerAxiomAStructure`, every antichain `A` admits a level-`n` refinement
`q ≤_n p` compatible with only countably many elements of `A`. -/
theorem BaumgartnerAxiomAStructure.exists_leAt_countable_compat_antichain {P : Type u} [Preorder P]
    (S : BaumgartnerAxiomAStructure P) (p : P) (n : ℕ) {A : Set P}
    (hA : IsAntichain Forcing.Compat A) :
    ∃ q : P, S.leAt n q p ∧ {a ∈ A | Forcing.Compat q a}.Countable := by
  let D : Set P := {r : P | (∃ a ∈ A, r ≤ a) ∨ ∀ s ≤ r, ∀ a ∈ A, ¬ Forcing.Compat s a}
  have hD_dense : Forcing.IsDense D := Forcing.isDense_iff.mpr fun r ↦ by
    by_cases h : ∃ s ≤ r, ∃ a ∈ A, Forcing.Compat s a
    · obtain ⟨s, hsr, a, haA, hcompat⟩ := h
      obtain ⟨t, hts, hta⟩ := Forcing.compat_iff.mp hcompat
      exact ⟨t, hts.trans hsr, Or.inl ⟨a, haA, hta⟩⟩
    · push Not at h
      exact ⟨r, le_rfl, Or.inr h⟩
  have hD_low : IsLowerSet D := fun r' r hrr' hr ↦ by
    rcases hr with ⟨a, haA, hra⟩ | hno
    · exact Or.inl ⟨a, haA, hrr'.trans hra⟩
    · exact Or.inr fun s hsr' a haA ↦ hno s (hsr'.trans hrr') a haA
  obtain ⟨q, hqp, B, hBD, hBcnt, hBpre⟩ := S.dense_refinement p n D hD_dense hD_low
  refine ⟨q, hqp, ?_⟩
  have hcov : {a ∈ A | Forcing.Compat q a} ⊆ ⋃ b ∈ B, {a ∈ A | b ≤ a} := by
    rintro a ⟨haA, hqa⟩
    obtain ⟨r, hrq, hra⟩ := Forcing.compat_iff.mp hqa
    obtain ⟨b, hbB, hrb⟩ := hBpre r hrq
    obtain ⟨s, hsr, hsb⟩ := Forcing.compat_iff.mp hrb
    have hs_compat_a : Forcing.Compat s a := Forcing.compat_iff.mpr ⟨s, le_rfl, hsr.trans hra⟩
    rcases hBD hbB with ⟨a', ha'A, hba'⟩ | hno
    · have ha_eq : a = a' := by
        by_contra hne
        exact hA haA ha'A hne (Forcing.compat_iff.mpr ⟨s, hsr.trans hra, hsb.trans hba'⟩)
      exact Set.mem_iUnion₂.mpr ⟨b, hbB, haA, ha_eq ▸ hba'⟩
    · exact False.elim (hno s hsb a haA hs_compat_a)
  refine (hBcnt.biUnion fun b _ ↦ ?_).mono hcov
  refine Set.Subsingleton.countable fun a₁ ⟨ha₁, hb₁⟩ a₂ ⟨ha₂, hb₂⟩ ↦ ?_
  by_contra hne
  exact hA ha₁ ha₂ hne (Forcing.compat_iff.mpr ⟨b, hb₁, hb₂⟩)

/-- Equivalence between `SatisfiesBaumgartnerAxiomA` and the antichain-compatibility formulation
of Baumgartner's Axiom A. -/
theorem satisfiesBaumgartnerAxiomA_iff_antichain (P : Type u) [Preorder P] :
    SatisfiesBaumgartnerAxiomA P ↔
      ∃ leAt : ℕ → P → P → Prop,
        (∀ ⦃n : ℕ⦄ ⦃q p : P⦄, leAt n q p → q ≤ p) ∧
        (∀ (n : ℕ) (p : P), leAt n p p) ∧
        (∀ ⦃n : ℕ⦄ ⦃r q p : P⦄, leAt n r q → leAt n q p → leAt n r p) ∧
        (∀ ⦃m n : ℕ⦄ ⦃q p : P⦄, m ≤ n → leAt n q p → leAt m q p) ∧
        (∀ f : ℕ → P, (∀ n : ℕ, leAt n (f (n + 1)) (f n)) →
          ∃ q : P, ∀ n : ℕ, leAt n q (f n)) ∧
        (∀ (p : P) (n : ℕ) (A : Set P), IsAntichain Forcing.Compat A →
          ∃ q : P, leAt n q p ∧ {a ∈ A | Forcing.Compat q a}.Countable) := by
  refine ⟨fun ⟨S⟩ ↦ ⟨S.leAt, S.le_of_leAt, S.leAt_refl, S.leAt_trans, S.leAt_mono,
    S.fusion, fun p n A hA ↦ S.exists_leAt_countable_compat_antichain p n hA⟩, ?_⟩
  rintro ⟨leAt, hle, hrefl, htrans, hmono, hfus, hanti⟩
  refine ⟨⟨fun n ↦ {x : P × P | leAt n x.1 x.2}, hle, hrefl, htrans, hmono, hfus,
    fun p n D hD _ ↦ ?_⟩⟩
  obtain ⟨A, hAD, hAmax⟩ := hD.exists_maxAntichain_subset
  obtain ⟨q, hqp, hcnt⟩ := hanti p n A (Forcing.isMaxAntichain_compat_iff.mp hAmax).1
  refine ⟨q, hqp, {a ∈ A | Forcing.Compat q a}, fun _ ha ↦ hAD ha.1, hcnt, fun r hrq ↦ ?_⟩
  obtain ⟨a, haA, hra⟩ := (Forcing.isMaxAntichain_compat_iff.mp hAmax).2 r
  exact ⟨a, ⟨haA, hra.of_le_left hrq⟩, hra⟩

/-- Equivalence between `SatisfiesBaumgartnerAxiomA` and the maximal-antichain formulation of
Baumgartner's Axiom A. -/
theorem satisfiesBaumgartnerAxiomA_iff_maxAntichain (P : Type u) [Preorder P] :
    SatisfiesBaumgartnerAxiomA P ↔
      ∃ leAt : ℕ → P → P → Prop,
        (∀ ⦃n : ℕ⦄ ⦃q p : P⦄, leAt n q p → q ≤ p) ∧
        (∀ (n : ℕ) (p : P), leAt n p p) ∧
        (∀ ⦃n : ℕ⦄ ⦃r q p : P⦄, leAt n r q → leAt n q p → leAt n r p) ∧
        (∀ ⦃m n : ℕ⦄ ⦃q p : P⦄, m ≤ n → leAt n q p → leAt m q p) ∧
        (∀ f : ℕ → P, (∀ n : ℕ, leAt n (f (n + 1)) (f n)) →
          ∃ q : P, ∀ n : ℕ, leAt n q (f n)) ∧
        (∀ (p : P) (n : ℕ) (A : Set P), IsMaxAntichain Forcing.Compat A →
          ∃ q : P, leAt n q p ∧ {a ∈ A | Forcing.Compat q a}.Countable) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨leAt, h₁, h₂, h₃, h₄, h₅, h₆⟩ := (satisfiesBaumgartnerAxiomA_iff_antichain P).mp h
    exact ⟨leAt, h₁, h₂, h₃, h₄, h₅, fun p n A hA ↦ h₆ p n A hA.1⟩
  · rintro ⟨leAt, hle, hrefl, htrans, hmono, hfus, hmax⟩
    refine ⟨⟨fun n ↦ {x : P × P | leAt n x.1 x.2}, hle, hrefl, htrans, hmono, hfus,
      fun p n D hD _ ↦ ?_⟩⟩
    obtain ⟨A, hAD, hAmax⟩ := hD.exists_maxAntichain_subset
    obtain ⟨q, hqp, hcnt⟩ := hmax p n A hAmax
    refine ⟨q, hqp, {a ∈ A | Forcing.Compat q a}, fun _ ha ↦ hAD ha.1, hcnt, fun r hrq ↦ ?_⟩
    obtain ⟨a, haA, hra⟩ := (Forcing.isMaxAntichain_compat_iff.mp hAmax).2 r
    exact ⟨a, ⟨haA, hra.of_le_left hrq⟩, hra⟩

end AxiomADefinition

section UnificationAndFusion

/-- Every `ccc` forcing preorder satisfies Baumgartner's Axiom A (via `leAt n q p := q = p`). -/
theorem satisfiesBaumgartnerAxiomA_of_hasCCC {P : Type u} [Preorder P]
    (hCCC : Forcing.HasCCC P) : SatisfiesBaumgartnerAxiomA P := by
  refine ⟨⟨fun _ ↦ {x : P × P | x.1 = x.2}, fun _ _ _ h ↦ le_of_eq h, fun _ _ ↦ rfl,
    fun _ _ _ _ h₁ h₂ ↦ h₁.trans h₂, fun _ _ _ _ _ h ↦ h, fun f hf ↦ ?_, fun p _ D hD _ ↦ ?_⟩⟩
  · refine ⟨f 0, fun n ↦ ?_⟩
    induction n with
    | zero => rfl
    | succ k ih => exact ih.trans (hf k).symm
  · obtain ⟨A, hAD, hAmax⟩ := hD.exists_maxAntichain_subset
    refine ⟨p, rfl, A, hAD, hCCC.countable (Forcing.isMaxAntichain_compat_iff.mp hAmax).1,
      fun r _ ↦ (Forcing.isMaxAntichain_compat_iff.mp hAmax).2 r⟩

/-- Every `ω`-closed forcing preorder satisfies Baumgartner's Axiom A (via `leAt n q p := q ≤ p`).
-/
theorem satisfiesBaumgartnerAxiomA_of_isOmegaClosed {P : Type u} [Preorder P]
    (hCl : Forcing.IsOmegaClosed P) : SatisfiesBaumgartnerAxiomA P :=
  ⟨{ rel := fun _ ↦ {x : P × P | x.1 ≤ x.2}
     le_of_leAt := fun _ _ _ h ↦ h
     leAt_refl := fun _ _ ↦ le_rfl
     leAt_trans := fun _ _ _ _ h₁ h₂ ↦ h₁.trans h₂
     leAt_mono := fun _ _ _ _ _ h ↦ h
     fusion := fun f hf ↦ hCl.exists_lowerBound_nat f (antitone_nat_of_succ_le hf)
     dense_refinement := fun p _ D hD _ ↦ by
       obtain ⟨q, hqp, hqD⟩ := Forcing.isDense_iff.mp hD p
       exact ⟨q, hqp, {q}, Set.singleton_subset_iff.mpr hqD, Set.countable_singleton q,
         fun r hrq ↦ ⟨q, rfl, Forcing.compat_of_le_right hrq⟩⟩ }⟩

/-- **Axiom A Fusion Lemma**: given a `BaumgartnerAxiomAStructure P`, an initial condition `p`,
a level `n`, and a countable sequence `(D k)` of dense open subsets of `P`, there exists `q ≤_n p`
together with countable subsets `B k ⊆ D k` each predense below `q`. -/
theorem BaumgartnerAxiomAStructure.fusion_countable_refinement {P : Type u} [Preorder P]
    (S : BaumgartnerAxiomAStructure P) (p : P) (n : ℕ) (D : ℕ → Set P)
    (hd : ∀ k, Forcing.IsDense (D k)) (hlow : ∀ k, IsLowerSet (D k)) :
    ∃ q : P, S.leAt n q p ∧ ∃ B : ℕ → Set P,
      ∀ k, B k ⊆ D k ∧ (B k).Countable ∧ Forcing.IsPredenseBelow q (B k) := by
  have hstep : ∀ (m : ℕ) (r : P), ∃ r' : P, S.leAt (n + m) r' r ∧
      ∃ B ⊆ D m, B.Countable ∧ Forcing.IsPredenseBelow r' B :=
    fun m r ↦ S.dense_refinement r (n + m) (D m) (hd m) (hlow m)
  let seq : ℕ → P := Nat.rec p fun m cur ↦ Classical.choose (hstep m cur)
  let B : ℕ → Set P := fun m ↦ Classical.choose (Classical.choose_spec (hstep m (seq m))).2
  let g : ℕ → P := fun j ↦ if j ≤ n then p else seq (j - n)
  have hg : ∀ j : ℕ, S.leAt j (g (j + 1)) (g j) := fun j ↦ by
    by_cases h1 : j + 1 ≤ n
    · have h0 : j ≤ n := Nat.le_of_succ_le h1
      simp only [g, h1, h0, ↓reduceIte]
      exact S.leAt_refl j p
    · by_cases h0 : j ≤ n
      · have hjn : j = n := le_antisymm h0 (Nat.le_of_not_lt fun hlt ↦ h1 hlt)
        subst j
        simp only [g, h1, le_rfl, ↓reduceIte, Nat.add_sub_cancel_left]
        have hspec : S.leAt (n + 0) (seq 1) p := (Classical.choose_spec (hstep 0 p)).1
        simpa only [Nat.add_zero] using hspec
      · have hlt : n < j := Nat.lt_of_not_ge h0
        have hadd : n + (j - n) = j := Nat.add_sub_of_le hlt.le
        have hsub : j + 1 - n = (j - n) + 1 := Nat.sub_add_comm hlt.le
        simp only [g, h1, h0, ↓reduceIte, hsub]
        have hspec : S.leAt (n + (j - n)) (seq (j - n + 1)) (seq (j - n)) :=
          (Classical.choose_spec (hstep (j - n) (seq (j - n)))).1
        rwa [hadd] at hspec
  obtain ⟨q, hq⟩ := S.fusion g hg
  refine ⟨q, by simpa [g] using hq n, B, fun k ↦ ?_⟩
  have hspec := Classical.choose_spec (Classical.choose_spec (hstep k (seq k))).2
  have hnot : ¬ (n + k + 1 ≤ n) := by omega
  have hsub : n + k + 1 - n = k + 1 := by omega
  have hq_le : q ≤ seq (k + 1) := by
    have hle := S.le_of_leAt (hq (n + k + 1))
    simpa [g, hnot, hsub] using hle
  exact ⟨hspec.1, hspec.2.1, hspec.2.2.mono_cond hq_le⟩

/-- **Axiom A Fusion Lemma** (existential wrapper on `BaumgartnerAxiomAStructure`). -/
theorem fusion_countable_refinement {P : Type u} [Preorder P]
    (S : BaumgartnerAxiomAStructure P) (p : P) (n : ℕ) (D : ℕ → Set P)
    (hd : ∀ k, Forcing.IsDense (D k)) (hlow : ∀ k, IsLowerSet (D k)) :
    ∃ q : P, S.leAt n q p ∧ ∃ B : ℕ → Set P,
      ∀ k, B k ⊆ D k ∧ (B k).Countable ∧ Forcing.IsPredenseBelow q (B k) :=
  S.fusion_countable_refinement p n D hd hlow

/-- **Countable-Support Fusion Theorem**: for any family `P : ι → Type v` of Axiom A posets with
`OrderTop`, any descending countable-support sequence `(p n)` guided by a nested sequence `(F n)` of
finite bookkeeping sets exhausting `⋃ n, (p n).supp` with `(A i).leAt n (p (n + 1) i) (p n i)`
for `i ∈ F n` admits a countable-support fusion lower bound `q`. -/
theorem exists_countableSupport_fusion_lowerBound {ι : Type u} {P : ι → Type v}
    [∀ i, Preorder (P i)] [∀ i, OrderTop (P i)]
    (A : ∀ i, BaumgartnerAxiomAStructure (P i))
    (p : ℕ → Forcing.CountableSupportCond P)
    (F : ℕ → Finset ι) (hF_mono : Monotone F)
    (hF_cov : (⋃ n : ℕ, ((p n).supp : Set ι)) ⊆ ⋃ n : ℕ, (F n : Set ι))
    (hstep_leAt : ∀ (n : ℕ), ∀ i ∈ F n, (A i).leAt n (p (n + 1) i) (p n i))
    (hstep_le : ∀ (n : ℕ) (i : ι), p (n + 1) i ≤ p n i) :
    ∃ q : Forcing.CountableSupportCond P,
      (∀ (n : ℕ) (i : ι), q i ≤ p n i) ∧
      (∀ (n : ℕ), ∀ i ∈ F n, (A i).leAt n (q i) (p n i)) ∧
      (∀ (n : ℕ) (i : ι), i ∉ (⋃ m : ℕ, (F m : Set ι)) → (A i).leAt n (q i) (p n i)) := by
  classical
  have hex_coord : ∀ i : ι, ∃ qi : P i,
      (∀ n : ℕ, qi ≤ p n i) ∧
      (∀ n : ℕ, i ∈ F n → (A i).leAt n qi (p n i)) ∧
      (i ∉ (⋃ m : ℕ, (F m : Set ι)) → qi = ⊤) := by
    intro i
    by_cases hi : i ∈ ⋃ m : ℕ, (F m : Set ι)
    · have hex : ∃ m : ℕ, i ∈ F m := Set.mem_iUnion.mp hi
      let N : ℕ := Nat.find hex
      have hN : i ∈ F N := Nat.find_spec hex
      let g : ℕ → P i := fun m ↦ if m ≤ N then p N i else p m i
      have hg : ∀ m : ℕ, (A i).leAt m (g (m + 1)) (g m) := fun m ↦ by
        by_cases h1 : m + 1 ≤ N
        · have h0 : m ≤ N := Nat.le_of_succ_le h1
          simp only [g, h1, h0, ↓reduceIte]
          exact (A i).leAt_refl m (p N i)
        · by_cases h0 : m ≤ N
          · have hmN : m = N := le_antisymm h0 (Nat.le_of_not_lt fun hlt ↦ h1 hlt)
            subst hmN
            simp only [g, Nat.not_succ_le_self N, le_rfl, ↓reduceIte]
            exact hstep_leAt N i hN
          · have hNm : N ≤ m := le_of_not_ge h0
            simp only [g, h1, h0, ↓reduceIte]
            exact hstep_leAt m i (hF_mono hNm hN)
      obtain ⟨qi, hqi⟩ := (A i).fusion g hg
      have hqi_le : ∀ n : ℕ, qi ≤ p n i := fun n ↦ by
        by_cases hn : n ≤ N
        · have hleN : qi ≤ p N i := by simpa [g] using (A i).le_of_leAt (hqi N)
          have hanti : Antitone (fun k : ℕ ↦ p k i) := antitone_nat_of_succ_le fun k ↦ hstep_le k i
          exact hleN.trans (hanti hn)
        · simpa [g, hn] using (A i).le_of_leAt (hqi n)
      refine ⟨qi, hqi_le, fun n hin ↦ ?_, fun hnot ↦ False.elim (hnot hi)⟩
      have hNn : N ≤ n := Nat.find_min' hex hin
      by_cases hnN : n = N
      · subst hnN; simpa [g] using hqi N
      · have hgt : ¬ (n ≤ N) := not_le_of_gt (lt_of_le_of_ne hNn (Ne.symm hnN))
        simpa [g, hgt] using hqi n
    · refine ⟨⊤, fun n ↦ ?_, fun n hin ↦ False.elim (hi (Set.mem_iUnion.mpr ⟨n, hin⟩)),
        fun _ ↦ rfl⟩
      have hnot_supp : i ∉ ((p n).supp : Set ι) :=
        fun hmem ↦ hi (hF_cov (Set.mem_iUnion.mpr ⟨n, hmem⟩))
      rw [Forcing.CountableSupportCond.coe_supp, Forcing.notMem_support_iff] at hnot_supp
      rw [hnot_supp]
  let qFun : ∀ i : ι, P i := fun i ↦ Classical.choose (hex_coord i)
  have hsupp_sub : Forcing.support qFun ⊆ ⋃ m : ℕ, (F m : Set ι) := fun i hi ↦ by
    by_contra hnot
    exact hi ((Classical.choose_spec (hex_coord i)).2.2 hnot)
  have hq_cnt : (Forcing.support qFun).Countable :=
    (Set.countable_iUnion fun m ↦ (F m).finite_toSet.countable).mono hsupp_sub
  refine ⟨⟨qFun, hq_cnt⟩, fun n i ↦ (Classical.choose_spec (hex_coord i)).1 n,
    fun n i hin ↦ (Classical.choose_spec (hex_coord i)).2.1 n hin, fun n i hi ↦ ?_⟩
  have hq_top : qFun i = ⊤ := (Classical.choose_spec (hex_coord i)).2.2 hi
  have hp_top : p n i = ⊤ := by
    by_contra hne
    exact hi (hF_cov (Set.mem_iUnion.mpr ⟨n,
      (Forcing.CountableSupportCond.mem_supp_iff).mpr hne⟩))
  change (A i).leAt n (qFun i) (p n i)
  rw [hq_top, hp_top]
  exact (A i).leAt_refl n ⊤

/-- Countable-support fusion specialized to `Forcing.BoundedSupportProd (Cardinal.aleph 1) P`. -/
theorem exists_boundedSupportProd_fusion_lowerBound {ι : Type u} {P : ι → Type v}
    [∀ i, Preorder (P i)] [∀ i, OrderTop (P i)]
    (A : ∀ i, BaumgartnerAxiomAStructure (P i))
    (p : ℕ → Forcing.BoundedSupportProd (Cardinal.aleph 1) P)
    (F : ℕ → Finset ι) (hF_mono : Monotone F)
    (hF_cov : (⋃ n : ℕ, Forcing.support (p n : ∀ i, P i)) ⊆ ⋃ n : ℕ, (F n : Set ι))
    (hstep_leAt : ∀ (n : ℕ), ∀ i ∈ F n, (A i).leAt n (p (n + 1) i) (p n i))
    (hstep_le : ∀ n : ℕ, p (n + 1) ≤ p n) :
    ∃ q : Forcing.BoundedSupportProd (Cardinal.aleph 1) P,
      (∀ n : ℕ, q ≤ p n) ∧ (∀ (n : ℕ), ∀ i ∈ F n, (A i).leAt n (q i) (p n i)) := by
  let pC : ℕ → Forcing.CountableSupportCond P := fun n ↦
    ⟨p n, Cardinal.le_aleph0_iff_set_countable.mp
      (Cardinal.lt_aleph_one_iff.mp (p n).card_support_coe_lt)⟩
  have hF_cov' : (⋃ n : ℕ, ((pC n).supp : Set ι)) ⊆ ⋃ n : ℕ, (F n : Set ι) := by
    refine Set.iUnion_subset fun n ↦ ?_
    rw [Forcing.CountableSupportCond.coe_supp]
    change Forcing.support (p n : ∀ i, P i) ⊆ _
    exact (Set.subset_iUnion (fun k ↦ Forcing.support (p k : ∀ i, P i)) n).trans hF_cov
  obtain ⟨qC, hq_le, hq_leAt, _⟩ := exists_countableSupport_fusion_lowerBound A pC F hF_mono
    hF_cov' hstep_leAt (fun n i ↦ hstep_le n i)
  refine ⟨⟨qC, Cardinal.lt_aleph_one_iff.mpr
    (Cardinal.le_aleph0_iff_set_countable.mpr qC.countable_support')⟩,
    fun n i ↦ hq_le n i, hq_leAt⟩

/-- Product closure of Baumgartner's Axiom A: if `P` is countable and `Q` satisfies Axiom A,
then `P × Q` satisfies Axiom A. -/
theorem satisfiesBaumgartnerAxiomA_prod_of_countable {P : Type u} {Q : Type v}
    [Preorder P] [Preorder Q] [Countable P] (hQ : SatisfiesBaumgartnerAxiomA Q) :
    SatisfiesBaumgartnerAxiomA (P × Q) := by
  obtain ⟨AQ⟩ := hQ
  refine ⟨⟨fun n ↦ {x : (P × Q) × (P × Q) | x.1.1 = x.2.1 ∧ AQ.leAt n x.1.2 x.2.2},
    fun _ _ _ h ↦ ⟨le_of_eq h.1, AQ.le_of_leAt h.2⟩,
    fun n a ↦ ⟨rfl, AQ.leAt_refl n a.2⟩,
    fun _ _ _ _ h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, AQ.leAt_trans h₁.2 h₂.2⟩,
    fun _ _ _ _ hmn h ↦ ⟨h.1, AQ.leAt_mono hmn h.2⟩,
    fun f hf ↦ ?_,
    fun ⟨p, q⟩ n D hD hlow ↦ ?_⟩⟩
  · have hconst : ∀ k : ℕ, (f k).1 = (f 0).1 := fun k ↦ by
      induction k with
      | zero => rfl
      | succ m ih => exact (hf m).1.trans ih
    obtain ⟨qStar, hqStar⟩ := AQ.fusion (fun k ↦ (f k).2) (fun k ↦ (hf k).2)
    exact ⟨((f 0).1, qStar), fun k ↦ ⟨(hconst k).symm, hqStar k⟩⟩
  · let S : Set P := {p' : P | p' ≤ p}
    have hSne : S.Nonempty := ⟨p, le_rfl⟩
    obtain ⟨e, he⟩ := (Set.to_countable S).exists_eq_range hSne
    let E : ℕ → Set Q := fun k ↦ {r : Q | ∃ p'' ≤ e k, (p'', r) ∈ D}
    have hE_dense : ∀ k : ℕ, Forcing.IsDense (E k) := fun k r ↦ by
      obtain ⟨⟨p'', r'⟩, hle, hmem⟩ := Forcing.isDense_iff.mp hD (e k, r)
      exact ⟨r', hle.2, p'', hle.1, hmem⟩
    have hE_low : ∀ k : ℕ, IsLowerSet (E k) := fun k r r' hle ⟨p'', hp'', hmem⟩ ↦
      ⟨p'', hp'', hlow (⟨le_rfl, hle⟩ : (p'', r') ≤ (p'', r)) hmem⟩
    obtain ⟨q', hq'q, C, hC⟩ := AQ.fusion_countable_refinement q n E hE_dense hE_low
    let wit : ∀ k : ℕ, C k → P := fun k r ↦
      Classical.choose ((hC k).1 r.2)
    have hwit_spec : ∀ k (r : C k), wit k r ≤ e k ∧ (wit k r, r.1) ∈ D :=
      fun k r ↦ Classical.choose_spec ((hC k).1 r.2)
    let B : Set (P × Q) := ⋃ k : ℕ, Set.range fun r : C k ↦ (wit k r, r.1)
    refine ⟨(p, q'), ⟨rfl, hq'q⟩, B, ?_, ?_, ?_⟩
    · rintro _ ⟨_, ⟨k, rfl⟩, r, rfl⟩
      exact (hwit_spec k r).2
    · refine Set.countable_iUnion fun k ↦ ?_
      have : Countable (C k) := (hC k).2.1.to_subtype
      exact Set.countable_range _
    · rintro ⟨p₁, q₁⟩ ⟨hp₁, hq₁⟩
      have hp₁S : p₁ ∈ S := hp₁
      rw [he] at hp₁S
      obtain ⟨k, hk⟩ := hp₁S
      obtain ⟨r, hrC, hqr⟩ := (hC k).2.2 q₁ hq₁
      obtain ⟨s, hsq₁, hsr⟩ := Forcing.compat_iff.mp hqr
      refine ⟨(wit k ⟨r, hrC⟩, r), Set.mem_iUnion.mpr ⟨k, ⟨⟨r, hrC⟩, rfl⟩⟩, ?_⟩
      have hwp₁ : wit k ⟨r, hrC⟩ ≤ p₁ := (hwit_spec k ⟨r, hrC⟩).1.trans hk.le
      exact Forcing.compat_iff.mpr ⟨(wit k ⟨r, hrC⟩, s), ⟨hwp₁, hsq₁⟩, ⟨le_rfl, hsr⟩⟩

end UnificationAndFusion

/-! ### 2. Properness, Explicit Winning Strategy, Trapping, and `ω₁`-Preservation -/

section PropernessAndOmegaOne

private noncomputable def baumgartnerStratState {P : Type u} [Preorder P]
    (S : BaumgartnerAxiomAStructure P) (p₀ : P) :
    ∀ (n : ℕ) (hist : Fin (n + 1) → Forcing.DenseOpenSet P),
      { x : P × Set P // x.2.Countable ∧ x.2 ⊆ (hist (Fin.last n)).1 }
  | 0, hist =>
    let D0 := hist (Fin.last 0)
    let hex := S.dense_refinement p₀ 0 D0.1 D0.2.1 D0.2.2
    ⟨(Classical.choose hex, Classical.choose (Classical.choose_spec hex).2),
      (Classical.choose_spec (Classical.choose_spec hex).2).2.1,
      (Classical.choose_spec (Classical.choose_spec hex).2).1⟩
  | n + 1, hist =>
    let prev := baumgartnerStratState S p₀ n (fun j : Fin (n + 1) ↦ hist j.castSucc)
    let Dn := hist (Fin.last (n + 1))
    let hex := S.dense_refinement prev.1.1 (n + 1) Dn.1 Dn.2.1 Dn.2.2
    ⟨(Classical.choose hex, Classical.choose (Classical.choose_spec hex).2),
      (Classical.choose_spec (Classical.choose_spec hex).2).2.1,
      (Classical.choose_spec (Classical.choose_spec hex).2).1⟩

private noncomputable def baumgartnerProperStrategy {P : Type u} [Preorder P]
    (S : BaumgartnerAxiomAStructure P) (p₀ : P) : Forcing.ProperStrategy P where
  move n hist k :=
    if k = Fin.last n then (baumgartnerStratState S p₀ n hist).1.2 else ∅
  countable_move n hist k := by
    by_cases hk : k = Fin.last n
    · simp only [hk, ↓reduceIte]
      exact (baumgartnerStratState S p₀ n hist).2.1
    · simp only [hk, ↓reduceIte]
      exact Set.countable_empty
  move_subset n hist k := by
    by_cases hk : k = Fin.last n
    · subst hk
      simp only [↓reduceIte]
      exact (baumgartnerStratState S p₀ n hist).2.2
    · simp only [hk, ↓reduceIte]
      exact Set.empty_subset _

private lemma baumgartnerProperStrategy_isWinningFrom {P : Type u} [Preorder P]
    (S : BaumgartnerAxiomAStructure P) (p₀ : P) :
    (baumgartnerProperStrategy S p₀).IsWinningFrom p₀ := by
  intro D
  let pref : ∀ n : ℕ, Fin (n + 1) → Forcing.DenseOpenSet P := fun n j ↦ D j.1
  let f : ℕ → P := fun
    | 0 => p₀
    | n + 1 => (baumgartnerStratState S p₀ n (pref n)).1.1
  have hf : ∀ n : ℕ, S.leAt n (f (n + 1)) (f n) := fun n ↦ by
    cases n with
    | zero =>
      let hex := S.dense_refinement p₀ 0 (pref 0 (Fin.last 0)).1
        (pref 0 (Fin.last 0)).2.1 (pref 0 (Fin.last 0)).2.2
      exact (Classical.choose_spec hex).1
    | succ m =>
      let prev := baumgartnerStratState S p₀ m (fun j : Fin (m + 1) ↦ pref (m + 1) j.castSucc)
      let hex := S.dense_refinement prev.1.1 (m + 1) (pref (m + 1) (Fin.last (m + 1))).1
        (pref (m + 1) (Fin.last (m + 1))).2.1 (pref (m + 1) (Fin.last (m + 1))).2.2
      exact (Classical.choose_spec hex).1
  obtain ⟨q, hq⟩ := S.fusion f hf
  refine ⟨q, S.le_of_leAt (hq 0), fun k ↦ ?_⟩
  have hk_last : (⟨k, Nat.lt_succ_of_le le_rfl⟩ : Fin (k + 1)) = Fin.last k := rfl
  have hpre : Forcing.IsPredenseBelow (f (k + 1))
      ((baumgartnerProperStrategy S p₀).move k (pref k) ⟨k, Nat.lt_succ_of_le le_rfl⟩) := by
    simp only [baumgartnerProperStrategy, hk_last, ↓reduceIte]
    cases k with
    | zero =>
      let hex := S.dense_refinement p₀ 0 (pref 0 (Fin.last 0)).1
        (pref 0 (Fin.last 0)).2.1 (pref 0 (Fin.last 0)).2.2
      exact (Classical.choose_spec (Classical.choose_spec hex).2).2.2
    | succ m =>
      let prev := baumgartnerStratState S p₀ m (fun j : Fin (m + 1) ↦ pref (m + 1) j.castSucc)
      let hex := S.dense_refinement prev.1.1 (m + 1) (pref (m + 1) (Fin.last (m + 1))).1
        (pref (m + 1) (Fin.last (m + 1))).2.1 (pref (m + 1) (Fin.last (m + 1))).2.2
      exact (Classical.choose_spec (Classical.choose_spec hex).2).2.2
  have hsub : (baumgartnerProperStrategy S p₀).move k (pref k) ⟨k, Nat.lt_succ_of_le le_rfl⟩ ⊆
      ⋃ (n : ℕ) (hnk : k ≤ n),
        (baumgartnerProperStrategy S p₀).move n (pref n) ⟨k, Nat.lt_succ_of_le hnk⟩ :=
    Set.subset_iUnion₂_of_subset k le_rfl Set.Subset.rfl
  exact (hpre.mono_cond (S.le_of_leAt (hq (k + 1)))).mono hsub

/-- Every Axiom A forcing preorder admits a winning Player II strategy in Shelah's properness
game from every condition `p₀ : P`. -/
theorem hasWinningProperStrategy_of_satisfiesBaumgartnerAxiomA {P : Type u} [Preorder P]
    (hA : SatisfiesBaumgartnerAxiomA P) (p₀ : P) :
    Forcing.HasWinningProperStrategy P p₀ := by
  obtain ⟨S⟩ := hA
  exact ⟨baumgartnerProperStrategy S p₀, baumgartnerProperStrategy_isWinningFrom S p₀⟩

/-- Every forcing preorder satisfying Baumgartner's Axiom A is proper (`Forcing.IsProper P`),
via Shelah's game characterization `Forcing.isProper_iff_forall_hasWinningProperStrategy`. -/
theorem isProper_of_satisfiesBaumgartnerAxiomA {P : Type u} [Preorder P]
    (hA : SatisfiesBaumgartnerAxiomA P) : Forcing.IsProper P :=
  Forcing.isProper_iff_forall_hasWinningProperStrategy.mpr
    (hasWinningProperStrategy_of_satisfiesBaumgartnerAxiomA hA)

/-- **Two-Step Properness from an Axiom A Base**: if `P` satisfies Baumgartner's Axiom A and
`F : Forcing.FiberedForcing P Q` has antichain mixing and a proper fiber, then `Forcing.TwoStep F`
is proper. -/
theorem twoStep_isProper_of_satisfiesBaumgartnerAxiomA {P : Type u} [Preorder P] [OrderTop P]
    (hA : SatisfiesBaumgartnerAxiomA P) {Q : P → Type v} [∀ p, Preorder (Q p)]
    [∀ p, OrderTop (Q p)] {F : Forcing.FiberedForcing P Q}
    (hmix : F.HasAntichainMixing) (hfiber : F.HasProperFiber) :
    Forcing.IsProper (Forcing.TwoStep F) :=
  @Forcing.TwoStep.isProper P _ _ (isProper_of_satisfiesBaumgartnerAxiomA hA) Q _ _ F hmix hfiber

/-- **Fusion Countable Trapping of Ordinal Names**: from a `BaumgartnerAxiomAStructure P`, any
downward-persistent densely deciding relation `R : ℕ → P → Ordinal.{v} → Prop` admits a level-`n`
fusion refinement `q ≤_n p` and a countable set `C : Set Ordinal.{v}` trapping extensions below
`q`. -/
theorem BaumgartnerAxiomAStructure.exists_leAt_countable_ordinal_trapping {P : Type u} [Preorder P]
    (S : BaumgartnerAxiomAStructure P) (R : ℕ → P → Ordinal.{v} → Prop)
    (hpersist : ∀ k {r s : P} {ξ : Ordinal.{v}}, s ≤ r → R k r ξ → R k s ξ)
    (hdense : ∀ (k : ℕ) (r : P), ∃ s ≤ r, ∃ ξ : Ordinal.{v}, R k s ξ)
    (p : P) (n : ℕ) :
    ∃ q : P, S.leAt n q p ∧ ∃ C : Set Ordinal.{v}, C.Countable ∧
      ∀ (k : ℕ) (r : P), r ≤ q → ∃ s ≤ r, ∃ ξ ∈ C, R k s ξ := by
  let D : ℕ → Set P := fun k ↦ {r : P | ∃ ξ : Ordinal.{v}, R k r ξ}
  have hD_dense : ∀ k, Forcing.IsDense (D k) := fun k r ↦ by
    obtain ⟨s, hsr, ξ, hξ⟩ := hdense k r
    exact ⟨s, hsr, ξ, hξ⟩
  have hD_low : ∀ k, IsLowerSet (D k) := fun k r' r hle ⟨ξ, hξ⟩ ↦ ⟨ξ, hpersist k hle hξ⟩
  obtain ⟨q, hqp, B, hB⟩ := S.fusion_countable_refinement p n D hD_dense hD_low
  let ξWit : ∀ k : ℕ, B k → Ordinal.{v} := fun k b ↦ Classical.choose ((hB k).1 b.2)
  have hξ_spec : ∀ k (b : B k), R k b.1 (ξWit k b) := fun k b ↦
    Classical.choose_spec ((hB k).1 b.2)
  let C : Set Ordinal.{v} := ⋃ k : ℕ, Set.range (ξWit k)
  refine ⟨q, hqp, C, ?_, fun k r hrq ↦ ?_⟩
  · refine Set.countable_iUnion fun k ↦ ?_
    have : Countable (B k) := (hB k).2.1.to_subtype
    exact Set.countable_range _
  · obtain ⟨b, hbB, hrb⟩ := (hB k).2.2 r hrq
    obtain ⟨s, hsr, hsb⟩ := Forcing.compat_iff.mp hrb
    exact ⟨s, hsr, ξWit k ⟨b, hbB⟩, Set.mem_iUnion.mpr ⟨k, ⟨⟨b, hbB⟩, rfl⟩⟩,
      hpersist k hsb (hξ_spec k ⟨b, hbB⟩)⟩

/-- Countable trapping of ordinal names under `SatisfiesBaumgartnerAxiomA`. -/
theorem countable_ordinal_trapping_of_satisfiesBaumgartnerAxiomA {P : Type u} [Preorder P]
    (hA : SatisfiesBaumgartnerAxiomA P) (R : ℕ → P → Ordinal.{v} → Prop)
    (hpersist : ∀ k {r s : P} {ξ : Ordinal.{v}}, s ≤ r → R k r ξ → R k s ξ)
    (hdense : ∀ (k : ℕ) (r : P), ∃ s ≤ r, ∃ ξ : Ordinal.{v}, R k s ξ) (p : P) :
    ∃ q ≤ p, ∃ C : Set Ordinal.{v}, C.Countable ∧
      ∀ (k : ℕ) (r : P), r ≤ q → ∃ s ≤ r, ∃ ξ ∈ C, R k s ξ := by
  obtain ⟨S⟩ := hA
  obtain ⟨q, hqp, C, hCcnt, hCcov⟩ :=
    S.exists_leAt_countable_ordinal_trapping R hpersist hdense p 0
  exact ⟨q, S.le_of_leAt hqp, C, hCcnt, hCcov⟩

/-- **Preservation of `ω₁` under Axiom A**: no condition in an Axiom A poset forces a
surjection `ℕ → Set.Iio (Ordinal.omega 1 : Ordinal.{u})`. -/
theorem preserves_omegaOne_of_satisfiesBaumgartnerAxiomA {P : Type u} [Preorder P]
    (hA : SatisfiesBaumgartnerAxiomA P)
    (R : P → ℕ → Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → Prop)
    (hsingle : ∀ ⦃p₁ p₂ : P⦄ ⦃n : ℕ⦄ ⦃α₁ α₂ : Set.Iio (Ordinal.omega 1 : Ordinal.{u})⦄,
      R p₁ n α₁ → R p₂ n α₂ → α₁ ≠ α₂ → ¬ Forcing.Compat p₁ p₂)
    (hdense : ∀ (n : ℕ) (r : P),
      ∃ q ≤ r, ∃ α : Set.Iio (Ordinal.omega 1 : Ordinal.{u}), R q n α)
    (p : P) :
    ∃ q ≤ p, ∃ αStar : Set.Iio (Ordinal.omega 1 : Ordinal.{u}),
      ∀ (r : P), r ≤ q → ∀ (n : ℕ), ¬ R r n αStar := by
  have hProp : Forcing.IsProper P := isProper_of_satisfiesBaumgartnerAxiomA hA
  have hUnc : Uncountable (Set.Iio (Ordinal.omega 1 : Ordinal.{u})) := by
    refine ⟨fun hcnt ↦ ?_⟩
    have hcnt' : Countable (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType :=
      Function.Injective.countable Forcing.omegaOneEquivIio.{u}.injective
    have hle : (Cardinal.aleph 1 : Cardinal.{u}) ≤ ℵ₀ := by
      have hmk : #(Cardinal.aleph 1 : Cardinal.{u}).ord.ToType = Cardinal.aleph 1 := by
        simp
      rw [← hmk]
      exact Cardinal.mk_le_aleph0
    exact (not_le_of_gt Cardinal.aleph0_lt_aleph_one) hle
  exact @Forcing.IsProper.exists_not_rel_of_uncountable P _ hProp
    (Set.Iio (Ordinal.omega 1 : Ordinal.{u})) hUnc R hsingle hdense p

/-- **Combined Axiom A Properness and `ω₁`-Preservation Theorem**: every forcing preorder
satisfying `SatisfiesBaumgartnerAxiomA P` is proper (`Forcing.IsProper P`), satisfies countable
trapping for ordinal names, and preserves `ω₁`. -/
theorem axiomAPoset_isProper_preservesOmega1 {P : Type u} [Preorder P]
    (hA : SatisfiesBaumgartnerAxiomA P) :
    Forcing.IsProper P ∧
      (∀ (R : ℕ → P → Ordinal.{u} → Prop),
        (∀ k {r s : P} {ξ : Ordinal.{u}}, s ≤ r → R k r ξ → R k s ξ) →
        (∀ (k : ℕ) (r : P), ∃ s ≤ r, ∃ ξ : Ordinal.{u}, R k s ξ) →
        ∀ p : P, ∃ q ≤ p, ∃ C : Set Ordinal.{u}, C.Countable ∧
          ∀ (k : ℕ) (r : P), r ≤ q → ∃ s ≤ r, ∃ ξ ∈ C, R k s ξ) ∧
      (∀ (R : P → ℕ → Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → Prop),
        (∀ ⦃p₁ p₂ : P⦄ ⦃n : ℕ⦄ ⦃α₁ α₂ : Set.Iio (Ordinal.omega 1 : Ordinal.{u})⦄,
          R p₁ n α₁ → R p₂ n α₂ → α₁ ≠ α₂ → ¬ Forcing.Compat p₁ p₂) →
        (∀ (n : ℕ) (r : P),
          ∃ q ≤ r, ∃ α : Set.Iio (Ordinal.omega 1 : Ordinal.{u}), R q n α) →
        ∀ p : P, ∃ q ≤ p, ∃ αStar : Set.Iio (Ordinal.omega 1 : Ordinal.{u}),
          ∀ (r : P), r ≤ q → ∀ (n : ℕ), ¬ R r n αStar) :=
  ⟨isProper_of_satisfiesBaumgartnerAxiomA hA,
    fun R hp hd p ↦ countable_ordinal_trapping_of_satisfiesBaumgartnerAxiomA hA R hp hd p,
    fun R hs hd p ↦ preserves_omegaOne_of_satisfiesBaumgartnerAxiomA hA R hs hd p⟩

section AxiomAWitnesses

/-- Concrete `[Nontrivial]` `ccc` witness: `Forcing.BinaryTreeCond` satisfies Baumgartner's
Axiom A. -/
theorem nontrivial_satisfiesBaumgartnerAxiomA_binaryTreeCond :
    Nontrivial Forcing.BinaryTreeCond ∧ SatisfiesBaumgartnerAxiomA Forcing.BinaryTreeCond :=
  ⟨inferInstance, satisfiesBaumgartnerAxiomA_of_hasCCC Forcing.hasCCC_binaryTreeCond⟩

/-- Concrete `[Nontrivial]` `ω`-closed witness: `Forcing.AddPoset ℵ₁ (Set ℕ) Bool` satisfies
Baumgartner's Axiom A. -/
theorem nontrivial_satisfiesBaumgartnerAxiomA_addPoset_aleph_one :
    Nontrivial (Forcing.AddPoset (Cardinal.aleph 1) (Set ℕ) Bool) ∧
      SatisfiesBaumgartnerAxiomA (Forcing.AddPoset (Cardinal.aleph 1) (Set ℕ) Bool) :=
  ⟨Forcing.AddPoset.nontrivial_of_one_lt
      (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_aleph_one),
    satisfiesBaumgartnerAxiomA_of_isOmegaClosed inferInstance⟩

/-- Concrete `[Nontrivial]` witness separating Axiom A from both `ccc` and `ω`-closure:
`BinaryTreeCond × AddPoset ℵ₁ (Set ℕ) Bool` satisfies Axiom A, yet is neither `ccc` nor
`ω`-closed. -/
theorem nontrivial_satisfiesBaumgartnerAxiomA_not_ccc_not_omegaClosed :
    let Q := Forcing.BinaryTreeCond × Forcing.AddPoset (Cardinal.aleph 1) (Set ℕ) Bool
    Nontrivial Q ∧ SatisfiesBaumgartnerAxiomA Q ∧
      ¬ Forcing.HasCCC Q ∧ ¬ Forcing.IsOmegaClosed Q := by
  dsimp only
  refine ⟨inferInstance,
    satisfiesBaumgartnerAxiomA_prod_of_countable
      nontrivial_satisfiesBaumgartnerAxiomA_addPoset_aleph_one.2,
    fun hCCC ↦ ?_, fun hCl ↦ ?_⟩
  · have hAddCCC : Forcing.HasCCC (Forcing.AddPoset (Cardinal.aleph 1) (Set ℕ) Bool) := by
      refine ⟨fun A hA ↦ ?_⟩
      let e : Forcing.AddPoset (Cardinal.aleph 1) (Set ℕ) Bool →
          Forcing.BinaryTreeCond × Forcing.AddPoset (Cardinal.aleph 1) (Set ℕ) Bool :=
        fun q ↦ (⊤, q)
      have himg : IsAntichain Forcing.Compat (e '' A) := by
        rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩ hne ⟨⟨_, r₂⟩, hr₁, hr₂⟩
        exact hA hq₁ hq₂ (fun hEq ↦ hne (congrArg e hEq)) ⟨r₂, hr₁.2, hr₂.2⟩
      exact Set.countable_of_injective_of_countable_image
        (show Function.Injective e from fun _ _ h ↦ congrArg Prod.snd h).injOn
        (hCCC.countable himg)
    let cond : (ℕ → Bool) → Forcing.AddPoset (Cardinal.aleph 1) (Set ℕ) Bool := fun f ↦
      { toPFun := fun s ↦ ⟨∃ n : ℕ, s = {n}, fun h ↦ f (Classical.choose h)⟩
        card_dom_lt := by
          have hsub : PFun.Dom (fun s : Set ℕ ↦
              (⟨∃ n : ℕ, s = {n}, fun h ↦ f (Classical.choose h)⟩ : Part Bool)) ⊆
              Set.range (fun n : ℕ ↦ ({n} : Set ℕ)) := by
            rintro s ⟨n, rfl⟩
            exact ⟨n, rfl⟩
          have hcnt : (Set.range (fun n : ℕ ↦ ({n} : Set ℕ))).Countable := Set.countable_range _
          exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt
            (Cardinal.lt_aleph_one_iff.mpr (Cardinal.le_aleph0_iff_set_countable.mpr hcnt)) }
    have hcond_eval : ∀ f n, (cond f).toPFun {n} = Part.some (f n) := fun f n ↦ by
      refine Part.eq_some_iff.mpr ⟨⟨n, rfl⟩, ?_⟩
      have hn : Classical.choose (⟨n, rfl⟩ : ∃ m : ℕ, ({n} : Set ℕ) = {m}) = n :=
        Set.singleton_injective
          (Classical.choose_spec (⟨n, rfl⟩ : ∃ m : ℕ, ({n} : Set ℕ) = {m})).symm
      dsimp only [cond]
      exact congrArg f hn
    have hcond_inj : Function.Injective cond := fun f g hfg ↦ by
      ext n
      have h1 := congrArg
        (fun p : Forcing.AddPoset (Cardinal.aleph 1) (Set ℕ) Bool ↦ p.toPFun {n}) hfg
      rw [hcond_eval, hcond_eval] at h1
      exact Part.some_inj.mp h1
    have hS_anti : IsAntichain Forcing.Compat (Set.range cond) := by
      rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩ hne hc
      have hfg : f ≠ g := fun hEq ↦ hne (congrArg cond hEq)
      have hex : ∃ n : ℕ, f n ≠ g n := by
        by_contra! hall
        exact hfg (funext hall)
      obtain ⟨n, hn⟩ := hex
      obtain ⟨r, hr₁, hr₂⟩ := Forcing.compat_iff.mp hc
      have h1 : f n ∈ r.toPFun {n} :=
        Forcing.AddPoset.mem_of_le hr₁ (by rw [hcond_eval]; exact Part.mem_some _)
      have h2 : g n ∈ r.toPFun {n} :=
        Forcing.AddPoset.mem_of_le hr₂ (by rw [hcond_eval]; exact Part.mem_some _)
      exact hn (Part.mem_unique h1 h2)
    have hcnt : Countable (ℕ → Bool) := by
      have hScnt := hAddCCC.countable hS_anti
      rw [← Set.countable_coe_iff] at hScnt
      exact Function.Injective.countable (f :=
        fun f ↦ (⟨cond f, Set.mem_range_self f⟩ : Set.range cond))
        fun f g h ↦ hcond_inj (congrArg Subtype.val h)
    classical
    obtain ⟨e, he⟩ := exists_injective_nat (ℕ → Bool)
    exact Function.cantor_injective (fun s : Set ℕ ↦ e (fun m ↦ decide (m ∈ s)))
      (fun s t hst ↦ by
        have hf := he hst
        ext m
        have hm := congrFun hf m
        simpa using hm)
  · let f : ℕ → Forcing.BinaryTreeCond × Forcing.AddPoset (Cardinal.aleph 1) (Set ℕ) Bool :=
      fun k ↦ (⟨List.replicate k true⟩, ⊤)
    have hf_anti : Antitone f := antitone_nat_of_succ_le fun k ↦
      ⟨Forcing.binaryTreeCond_le_iff.mpr ⟨[true], List.replicate_succ'.symm⟩, le_rfl⟩
    obtain ⟨⟨u, _⟩, hu⟩ := hCl.exists_lowerBound_nat f hf_anti
    have hlen : u.val.length + 1 ≤ u.val.length := by
      have hle := Forcing.binaryTreeCond_le_iff.mp (hu (u.val.length + 1)).1
      simpa [f] using hle.length_le
    omega

/-- Negative `[Nontrivial]` witness: the countable Lévy collapse `Forcing.LevyCollapse (Set ℕ)` is
nontrivial and does **not** satisfy Baumgartner's Axiom A (via `Forcing.not_isProper_levyCollapse`).
-/
theorem nontrivial_not_satisfiesBaumgartnerAxiomA_levyCollapse :
    Nontrivial (Forcing.LevyCollapse (Set ℕ)) ∧
      ¬ SatisfiesBaumgartnerAxiomA (Forcing.LevyCollapse (Set ℕ)) :=
  have : Uncountable (Set ℕ) := ⟨fun _ ↦
    let ⟨e, he⟩ := exists_injective_nat (Set ℕ); Function.cantor_injective e he⟩
  ⟨inferInstance, fun hA ↦ Forcing.not_isProper_levyCollapse
    (isProper_of_satisfiesBaumgartnerAxiomA hA)⟩

end AxiomAWitnesses

end PropernessAndOmegaOne

/-! ### 3. Shanin's Δ-System Lemma and Arbitrary Finite-Support Knaster Products -/

section KnasterFinSupportProd

/-- **Shanin's Δ-System Lemma (Finset Wrapper)**: every uncountable `Finset`-valued family
indexed by an uncountable set `s` admits an uncountable subfamily `t ⊆ s` and a finite root `r`
such that `F i ∩ F j = r` for all distinct `i, j ∈ t`. -/
theorem shanin_deltaSystem_finset {ι : Type*} {α : Type*} [DecidableEq α]
    {s : Set ι} (hs : ¬ s.Countable) (F : ι → Finset α) :
    ∃ (r : Finset α) (t : Set ι), t ⊆ s ∧ ¬ t.Countable ∧
      t.Pairwise fun i j ↦ F i ∩ F j = r :=
  Finset.exists_uncountable_pairwise_inter_eq hs F

private lemma exists_uncountable_compat_on_finset {I : Type u} {P : I → Type v}
    [∀ i, Preorder (P i)] [∀ i, OrderTop (P i)] [∀ i, Forcing.IsKnaster (P i)]
    (s : Finset I) :
    ∀ {U : Set (Forcing.FinSupportProd P)}, ¬ U.Countable →
      ∃ V ⊆ U, ¬ V.Countable ∧ ∀ p ∈ V, ∀ q ∈ V, ∀ i ∈ s, Forcing.Compat (p i) (q i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro U hU
    exact ⟨U, Set.Subset.rfl, hU, fun _ _ _ _ _ hi ↦ False.elim (Finset.notMem_empty _ hi)⟩
  | @insert a s _ ih =>
    intro U hU
    obtain ⟨U₁, hU₁_sub, hU₁_unc, hU₁_compat⟩ := ih hU
    let π : Forcing.FinSupportProd P → P a := fun p ↦ p a
    rcases Set.exists_uncountable_fiber_or_uncountable_image hU₁_unc π with
      ⟨b, _, hb_unc⟩ | himg_unc
    · refine ⟨U₁ ∩ π ⁻¹' {b}, Set.inter_subset_left.trans hU₁_sub, hb_unc,
        fun p hp q hq i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with hia | his
      · subst hia
        have hpa : p i = b := hp.2
        have hqa : q i = b := hq.2
        rw [hpa, hqa]
      · exact hU₁_compat p hp.1 q hq.1 i his
    · obtain ⟨W, hW_sub, hW_unc, hW_pw⟩ :=
        Forcing.IsKnaster.exists_uncountable_pairwise_compat himg_unc
      refine ⟨U₁ ∩ π ⁻¹' W, Set.inter_subset_left.trans hU₁_sub, ?_, fun p hp q hq i hi ↦ ?_⟩
      · intro hcnt
        have hW_eq : W ⊆ π '' (U₁ ∩ π ⁻¹' W) := fun w hw ↦ by
          obtain ⟨p, hpU₁, rfl⟩ := hW_sub hw
          exact ⟨p, ⟨hpU₁, hw⟩, rfl⟩
        exact hW_unc ((hcnt.image π).mono hW_eq)
      · rcases Finset.mem_insert.mp hi with hia | his
        · subst hia
          by_cases heq : p i = q i
          · rw [heq]
          · exact hW_pw hp.2 hq.2 heq
        · exact hU₁_compat p hp.1 q hq.1 i his

/-- **Arbitrary Finite-Support Product Knaster Theorem**: for any index type `I : Type u` and any
family `P : I → Type v` of Knaster preorders with `OrderTop`, `Forcing.FinSupportProd P` satisfies
`Forcing.IsKnaster`, strictly generalizing the countable-factor case. -/
theorem finSupportProd_isKnaster {I : Type u} {P : I → Type v}
    [∀ i, Preorder (P i)] [∀ i, OrderTop (P i)] [∀ i, Forcing.IsKnaster (P i)] :
    Forcing.IsKnaster (Forcing.FinSupportProd P) where
  exists_uncountable_pairwise_compat S hS := by
    classical
    let F : Forcing.FinSupportProd P → Finset I := fun p ↦
      (Cardinal.lt_aleph0_iff_set_finite.mp p.card_support_coe_lt).toFinset
    obtain ⟨r, T₀, hT₀_sub, hT₀_unc, hT₀_sun⟩ := shanin_deltaSystem_finset hS F
    obtain ⟨T, hT_sub, hT_unc, hT_core⟩ := exists_uncountable_compat_on_finset r hT₀_unc
    refine ⟨T, hT_sub.trans hT₀_sub, hT_unc, fun p hp q hq hpq ↦
      Forcing.compat_finSupportProd_iff.mpr fun i ↦ ?_⟩
    by_cases hir : i ∈ r
    · exact hT_core p hp q hq i hir
    · have hcap : F p ∩ F q = r := hT₀_sun (hT_sub hp) (hT_sub hq) hpq
      by_cases hip : i ∈ F p
      · have hiq : i ∉ F q := fun hq_mem ↦ hir (hcap ▸ Finset.mem_inter.mpr ⟨hip, hq_mem⟩)
        have hq_top : q i = ⊤ := Forcing.notMem_support_iff.mp fun hsup ↦
          hiq ((Set.Finite.mem_toFinset _).mpr hsup)
        exact Forcing.compat_of_le_right (hq_top ▸ le_top)
      · have hp_top : p i = ⊤ := Forcing.notMem_support_iff.mp fun hsup ↦
          hip ((Set.Finite.mem_toFinset _).mpr hsup)
        exact Forcing.compat_of_le_left (hp_top ▸ le_top)

/-- **Arbitrary Finite-Support Product `ccc` Theorem**: for any family `P : I → Type v` of Knaster
preorders with `OrderTop`, `Forcing.FinSupportProd P` satisfies `Forcing.HasCCC`. -/
theorem finSupportProd_hasCCC {I : Type u} {P : I → Type v}
    [∀ i, Preorder (P i)] [∀ i, OrderTop (P i)] [∀ i, Forcing.IsKnaster (P i)] :
    Forcing.HasCCC (Forcing.FinSupportProd P) :=
  (finSupportProd_isKnaster (I := I) (P := P)).hasCCC

/-- **Combined Knaster Finite-Support Product Theorem**: for any index type `I : Type u` and any
family `P : I → Type v` of Knaster preorders with `OrderTop`, `Forcing.FinSupportProd P` satisfies
both `Forcing.IsKnaster` and `Forcing.HasCCC`. -/
theorem knasterPoset_finiteProduct_isCCC {I : Type u} (P : I → Type v)
    [∀ i, Preorder (P i)] [∀ i, OrderTop (P i)] [∀ i, Forcing.IsKnaster (P i)] :
    Forcing.IsKnaster (Forcing.FinSupportProd P) ∧ Forcing.HasCCC (Forcing.FinSupportProd P) :=
  ⟨finSupportProd_isKnaster, finSupportProd_hasCCC⟩

/-- Concrete `[Nontrivial]` witness with **uncountable** Knaster factors:
`FinSupportProd (fun _ : Set ℕ ↦ AddPoset ℵ₀ (Set ℕ) Bool)` is nontrivial, has uncountable
coordinate factors, and satisfies both `Forcing.IsKnaster` and `Forcing.HasCCC`. -/
theorem nontrivial_uncountable_knaster_finSupportProd_addPoset :
    let P : Set ℕ → Type := fun _ ↦ Forcing.AddPoset ℵ₀ (Set ℕ) Bool
    Nontrivial (Forcing.FinSupportProd P) ∧
      (∀ s : Set ℕ, ¬ Countable (P s)) ∧
      Forcing.IsKnaster (Forcing.FinSupportProd P) ∧
      Forcing.HasCCC (Forcing.FinSupportProd P) := by
  dsimp only
  have : Nontrivial (Forcing.AddPoset ℵ₀ (Set ℕ) Bool) :=
    Forcing.AddPoset.nontrivial_of_one_lt Cardinal.one_lt_aleph0
  refine ⟨Forcing.nontrivial_boundedSupportProd_of_one_lt Cardinal.one_lt_aleph0 (∅ : Set ℕ),
    fun _ hcnt ↦ ?_, knasterPoset_finiteProduct_isCCC _⟩
  let emb : Set ℕ → Forcing.AddPoset ℵ₀ (Set ℕ) Bool := fun a ↦
    { toPFun := fun t ↦ ⟨t = a, fun _ ↦ true⟩
      card_dom_lt := by
        have hdom : PFun.Dom (fun t : Set ℕ ↦ (⟨t = a, fun _ ↦ true⟩ : Part Bool)) = {a} := by
          ext t
          rfl
        rw [hdom, Cardinal.mk_singleton]
        exact Cardinal.one_lt_aleph0 }
  have hemb_inj : Function.Injective emb := fun a b hab ↦ by
    have hdom : (a = a) = (a = b) :=
      congrArg (fun p : Forcing.AddPoset ℵ₀ (Set ℕ) Bool ↦ (p.toPFun a).Dom) hab
    exact hdom ▸ rfl
  have : Countable (Set ℕ) := Function.Injective.countable hemb_inj
  obtain ⟨e, he⟩ := exists_injective_nat (Set ℕ)
  exact Function.cantor_injective e he

end KnasterFinSupportProd

/-! ### 4. Rasiowa–Sikorski, `addMeager`, Booth's Lemma, and Martin's Axiom -/

section MartinsAxiomAndInvariants

/-- **Rasiowa–Sikorski Theorem**: for any forcing preorder `(P, ≤)`, any starting condition
`p₀ : P`, and any countable family `𝒟 : Set (Set P)` of downward-dense sets, there exists a
`𝒟`-generic filter `G : Order.PFilter P` containing `p₀`. -/
theorem exists_generic_of_countable {P : Type u} [Preorder P] (p₀ : P)
    {𝒟 : Set (Set P)} (h𝒟 : 𝒟.Countable) (hdense : ∀ D ∈ 𝒟, Order.IsDenseSet D) :
    ∃ G : Order.PFilter P, p₀ ∈ G ∧ G.IsGeneric 𝒟 :=
  Order.exists_pfilter_isGeneric_of_countable p₀ h𝒟 hdense

/-- **Martin's Axiom at `ℵ₀` (`MA(ℵ₀)`)**: holds unconditionally under standard Lean axioms. -/
theorem martinsAxiom_aleph0_unconditional :
    Cardinal.MartinsAxiom.{u} (Cardinal.aleph0 : Cardinal.{u}) :=
  Cardinal.martinsAxiom_aleph0

/-- **Additivity of the meager ideal (`addMeager`)** on `ℝ`: the least cardinality of a family of
meager subsets of `ℝ` whose union is not meager. -/
noncomputable def addMeager : Cardinal.{0} :=
  sInf {#ℳ | (ℳ : Set (Set ℝ)) (_ : (∀ M ∈ ℳ, IsMeagre M) ∧ ¬ IsMeagre (⋃₀ ℳ))}

/-- Definitional equality unfolding `addMeager`. -/
theorem addMeager_def :
    addMeager = sInf {#ℳ | (ℳ : Set (Set ℝ)) (_ : (∀ M ∈ ℳ, IsMeagre M) ∧ ¬ IsMeagre (⋃₀ ℳ))} := by
  rfl

private lemma isMeagre_singleton_real (x : ℝ) : IsMeagre ({x} : Set ℝ) := by
  refine IsNowhereDense.isMeagre ?_
  rw [isClosed_singleton.isNowhereDense_iff]
  refine Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
  have hyx : y = x := interior_subset hy
  subst hyx
  have hmem : y + δ / 2 ∈ ({y} : Set ℝ) := interior_subset <| hball <| by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδpos)]
    exact half_lt_self hδpos
  have hne : y + δ / 2 ≠ y := by simp [(half_pos hδpos).ne']
  exact hne (Set.mem_singleton_iff.mp hmem)

private lemma nonempty_addMeagerSet :
    {#ℳ | (ℳ : Set (Set ℝ)) (_ : (∀ M ∈ ℳ, IsMeagre M) ∧ ¬ IsMeagre (⋃₀ ℳ))}.Nonempty := by
  let ℳ : Set (Set ℝ) := Set.range fun x : ℝ ↦ ({x} : Set ℝ)
  refine ⟨#ℳ, ℳ, ⟨?_, ?_⟩, rfl⟩
  · rintro _ ⟨x, rfl⟩
    exact isMeagre_singleton_real x
  · have huniv : ⋃₀ ℳ = Set.univ := by
      ext x
      exact ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ Set.mem_sUnion.mpr ⟨{x}, ⟨x, rfl⟩, rfl⟩⟩
    rw [huniv]
    exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty

/-- Upper bound on `addMeager` from any family of meager subsets of `ℝ` with non-meager union. -/
theorem addMeager_le_of_not_isMeagre_sUnion {ℳ : Set (Set ℝ)}
    (hM : ∀ M ∈ ℳ, IsMeagre M) (hnot : ¬ IsMeagre (⋃₀ ℳ)) :
    addMeager ≤ #ℳ :=
  csInf_le (OrderBot.bddBelow _) ⟨ℳ, ⟨hM, hnot⟩, rfl⟩

/-- Threshold characterization of `addMeager`: `κ < addMeager` holds if and only if every union
of at most `κ` meager subsets of `ℝ` is meager. -/
theorem lt_addMeager_iff {κ : Cardinal.{0}} :
    κ < addMeager ↔ ∀ ℳ : Set (Set ℝ), (∀ M ∈ ℳ, IsMeagre M) → #ℳ ≤ κ → IsMeagre (⋃₀ ℳ) := by
  refine ⟨fun hlt ℳ hM hcard ↦ ?_, fun h ↦ ?_⟩
  · by_contra hnot
    exact not_le_of_gt hlt ((addMeager_le_of_not_isMeagre_sUnion hM hnot).trans hcard)
  · obtain ⟨ℳ₀, ⟨hM₀, hnot₀⟩, hcard₀⟩ := csInf_mem nonempty_addMeagerSet
    by_contra! hle
    exact hnot₀ (h ℳ₀ hM₀ (hcard₀.trans_le hle))

/-- `ℵ₁ ≤ addMeager`. -/
theorem aleph_one_le_addMeager : Cardinal.aleph 1 ≤ addMeager := by
  obtain ⟨ℳ₀, ⟨hM₀, hnot₀⟩, hcard₀⟩ := csInf_mem nonempty_addMeagerSet
  rw [addMeager_def, ← hcard₀, Cardinal.aleph_one_le_iff]
  by_contra! hle
  have hcnt : ℳ₀.Countable := Cardinal.le_aleph0_iff_set_countable.mp hle
  rw [Set.sUnion_eq_biUnion] at hnot₀
  exact hnot₀ (isMeagre_biUnion hcnt hM₀)

/-- `ℵ₀ < addMeager`. -/
theorem aleph0_lt_addMeager : ℵ₀ < addMeager :=
  Cardinal.aleph0_lt_aleph_one.trans_le aleph_one_le_addMeager

/-- `addMeager ≤ Cardinal.covMeager`. -/
theorem addMeager_le_covMeager : addMeager ≤ Cardinal.covMeager := by
  obtain ⟨𝒰, hM, hcov, hcard⟩ := Cardinal.exists_meagre_cover_card_eq_covMeager
  rw [← hcard]
  refine addMeager_le_of_not_isMeagre_sUnion hM ?_
  rw [hcov]
  exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty

/-- `addMeager ≤ 𝔠`. -/
theorem addMeager_le_continuum : addMeager ≤ 𝔠 :=
  addMeager_le_covMeager.trans Cardinal.covMeager_le_continuum

private structure BoothCond (ℱ : Set (Set ℕ)) : Type where
  stem : Finset ℕ
  side : Finset ℱ

private instance instPreorderBoothCond (ℱ : Set (Set ℕ)) : Preorder (BoothCond ℱ) where
  le q p := p.stem ⊆ q.stem ∧ p.side ⊆ q.side ∧ ∀ n ∈ q.stem \ p.stem, ∀ A ∈ p.side, n ∈ A.1
  le_refl p := ⟨Finset.Subset.rfl, Finset.Subset.rfl, fun _ hn _ _ ↦ by simp at hn⟩
  le_trans _ q _ hrq hqp := ⟨hqp.1.trans hrq.1, hqp.2.1.trans hrq.2.1, fun n hn A hA ↦ by
    have hn_r : n ∈ _ := hn
    obtain ⟨hn_r_mem, hn_not_p⟩ := Finset.mem_sdiff.mp hn_r
    by_cases hnq : n ∈ q.stem
    · exact hqp.2.2 n (Finset.mem_sdiff.mpr ⟨hnq, hn_not_p⟩) A hA
    · exact hrq.2.2 n (Finset.mem_sdiff.mpr ⟨hn_r_mem, hnq⟩) A (hqp.2.1 hA)⟩

private instance instNonemptyBoothCond (ℱ : Set (Set ℕ)) : Nonempty (BoothCond ℱ) :=
  ⟨⟨∅, ∅⟩⟩

private lemma boothCond_isKnaster (ℱ : Set (Set ℕ)) : Forcing.IsKnaster (BoothCond ℱ) :=
  Forcing.isKnaster_iff.mpr fun S hS ↦ by
    classical
    obtain ⟨s, hs_unc⟩ :=
      Set.exists_uncountable_fiber_of_countable hS (fun p : BoothCond ℱ ↦ p.stem)
    refine ⟨{p ∈ S | p.stem = s}, Set.sep_subset _ _, hs_unc, fun p hp q hq _ ↦ ?_⟩
    have hps : p.stem = s := hp.2
    have hqs : q.stem = s := hq.2
    refine Forcing.compat_iff.mpr ⟨⟨s, p.side ∪ q.side⟩, ?_, ?_⟩
    · refine ⟨hps.le, Finset.subset_union_left, fun n hn ↦ by simp [hps] at hn⟩
    · refine ⟨hqs.le, Finset.subset_union_right, fun n hn ↦ by simp [hqs] at hn⟩

/-- **Booth's Lemma**: under `Cardinal.MartinsAxiom.{0} κ`, every family `ℱ : Set (Set ℕ)` with the
strong finite intersection property and `#ℱ ≤ κ` admits an infinite pseudointersection. -/
theorem exists_infinite_pseudointersection_of_martinsAxiom {κ : Cardinal.{0}}
    (hMA : Cardinal.MartinsAxiom.{0} κ) {ℱ : Set (Set ℕ)}
    (hsfip : PaperLib.Set.HasStrongFiniteIntersection ℱ) (hcard : #ℱ ≤ κ) :
    ∃ P : Set ℕ, P.Infinite ∧ PaperLib.Set.IsPseudointersection P ℱ := by
  classical
  rcases le_or_gt κ ℵ₀ with hκ0 | hκ0
  · exact Set.exists_isPseudointersection_of_countable hsfip
      (Cardinal.le_aleph0_iff_set_countable.mp (hcard.trans hκ0))
  · let D_mem : ℱ → Set (BoothCond ℱ) := fun A ↦ {p : BoothCond ℱ | A ∈ p.side}
    let D_inf : ℕ → Set (BoothCond ℱ) := fun m ↦ {p : BoothCond ℱ | ∃ n ∈ p.stem, m ≤ n}
    let 𝒟 : Set (Set (BoothCond ℱ)) := Set.range D_mem ∪ Set.range D_inf
    have hdense : ∀ D ∈ 𝒟, Order.IsDenseSet D := fun D hD ↦ by
      rw [Order.isDenseSet_iff]
      rcases hD with ⟨A, rfl⟩ | ⟨m, rfl⟩
      · intro p
        refine ⟨⟨p.stem, insert A p.side⟩, Finset.mem_insert_self A p.side,
          Finset.Subset.rfl, Finset.subset_insert A p.side, fun n hn ↦ by simp at hn⟩
      · intro p
        let S₀ : Finset (Set ℕ) := p.side.image Subtype.val
        have hS₀_sub : (S₀ : Set (Set ℕ)) ⊆ ℱ := by
          intro B hB
          obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB)
          exact A.2
        have hInf : (⋂ B ∈ S₀, B).Infinite := hsfip S₀ hS₀_sub
        have hDiff : ((⋂ B ∈ S₀, B) \ (Finset.range m : Set ℕ)).Nonempty :=
          (hInf.sdiff (Finset.finite_toSet (Finset.range m))).nonempty
        obtain ⟨n, hn_inter, hn_not_range⟩ := hDiff
        have hmn : m ≤ n := by
          by_contra! hlt
          exact hn_not_range (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt))
        refine ⟨⟨insert n p.stem, p.side⟩, ⟨n, Finset.mem_insert_self n p.stem, hmn⟩,
          Finset.subset_insert n p.stem, Finset.Subset.rfl, fun k hk A hA ↦ ?_⟩
        rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hk).1 with rfl | hk_old
        · have hAS₀ : A.1 ∈ S₀ := Finset.mem_image.mpr ⟨A, hA, rfl⟩
          exact Set.mem_iInter₂.mp hn_inter A.1 hAS₀
        · exact False.elim ((Finset.mem_sdiff.mp hk).2 hk_old)
    have hmk : #𝒟 ≤ κ := by
      calc #𝒟 ≤ #(Set.range D_mem) + #(Set.range D_inf) := Cardinal.mk_union_le _ _
        _ ≤ #ℱ + #ℕ := add_le_add Cardinal.mk_range_le Cardinal.mk_range_le
        _ ≤ κ + ℵ₀ := add_le_add hcard (by simp)
        _ = κ := Cardinal.add_eq_left hκ0.le hκ0.le
    have hccc : Order.HasCountableChainCondition (BoothCond ℱ) :=
      Order.HasCountableChainCondition.ofForcingHasCCC (boothCond_isKnaster ℱ).hasCCC
    obtain ⟨G, hG⟩ := (Cardinal.martinsAxiom_iff.mp hMA) (BoothCond ℱ) hccc 𝒟 hdense hmk
    let P : Set ℕ := ⋃ p ∈ (G : Set (BoothCond ℱ)), (p.stem : Set ℕ)
    refine ⟨P, ?_, PaperLib.Set.isPseudointersection_iff.mpr fun A hA ↦ ?_⟩
    · refine Set.infinite_of_forall_exists_gt fun m ↦ ?_
      obtain ⟨p, ⟨n, hnp, hmn⟩, hpG⟩ := Order.PFilter.isGeneric_iff.mp hG _ (Or.inr ⟨m + 1, rfl⟩)
      exact ⟨n, Set.mem_iUnion₂.mpr ⟨p, hpG, hnp⟩, by omega⟩
    · obtain ⟨p₀, hp₀A, hp₀G⟩ := Order.PFilter.isGeneric_iff.mp hG _ (Or.inl ⟨⟨A, hA⟩, rfl⟩)
      refine (Finset.finite_toSet p₀.stem).subset fun n ⟨hnP, hnA⟩ ↦ ?_
      obtain ⟨p, hpG, hnp⟩ := Set.mem_iUnion₂.mp hnP
      obtain ⟨r, -, hrp, hrp₀⟩ := G.directed p hpG p₀ hp₀G
      by_contra hnot
      exact hnA (hrp₀.2.2 n (Finset.mem_sdiff.mpr ⟨hrp.1 hnp, hnot⟩) ⟨A, hA⟩ hp₀A)

/-- Under `Cardinal.MartinsAxiom.{0} κ`, `κ < PaperLib.Cardinal.pseudointersectionNumber`. -/
theorem lt_pseudointersectionNumber_of_martinsAxiom {κ : Cardinal.{0}}
    (hMA : Cardinal.MartinsAxiom.{0} κ) : κ < PaperLib.Cardinal.pseudointersectionNumber := by
  obtain ⟨ℱ, ⟨hsfip, hno⟩, hcard⟩ :=
    csInf_mem PaperLib.Cardinal.nonempty_pseudointersectionNumber_set
  by_contra! hle
  exact hno (exists_infinite_pseudointersection_of_martinsAxiom hMA hsfip (hcard.trans_le hle))

private structure MeagerApproxCond {X : Type*} {I : Type} (U : ℕ → Set X) (F : I → Set X) :
    Type where
  s : Finset (ℕ × ℕ)
  E : Finset (I × ℕ)
  coh : ∀ x ∈ E, ∀ n : ℕ, (x.2, n) ∈ s → Disjoint (U n) (F x.1)

private instance instPreorderMeagerApproxCond {X : Type*} {I : Type}
    (U : ℕ → Set X) (F : I → Set X) : Preorder (MeagerApproxCond U F) where
  le q p := p.s ⊆ q.s ∧ p.E ⊆ q.E
  le_refl _ := ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
  le_trans _ _ _ hrq hqp := ⟨hqp.1.trans hrq.1, hqp.2.trans hrq.2⟩

private instance instNonemptyMeagerApproxCond {X : Type*} {I : Type}
    (U : ℕ → Set X) (F : I → Set X) : Nonempty (MeagerApproxCond U F) :=
  ⟨⟨∅, ∅, fun _ hx ↦ by simp at hx⟩⟩

private lemma meagerApproxCond_isKnaster {X : Type*} {I : Type}
    (U : ℕ → Set X) (F : I → Set X) :
    Forcing.IsKnaster (MeagerApproxCond U F) :=
  Forcing.isKnaster_iff.mpr fun S hS ↦ by
    classical
    obtain ⟨s₀, hs₀_unc⟩ :=
      Set.exists_uncountable_fiber_of_countable hS (fun p : MeagerApproxCond U F ↦ p.s)
    refine ⟨{p ∈ S | p.s = s₀}, Set.sep_subset _ _, hs₀_unc, fun p hp q hq _ ↦ ?_⟩
    have hps : p.s = s₀ := hp.2
    have hqs : q.s = s₀ := hq.2
    refine Forcing.compat_iff.mpr ⟨⟨s₀, p.E ∪ q.E, fun x hx n hkn ↦ ?_⟩,
      ⟨hps.le, Finset.subset_union_left⟩, ⟨hqs.le, Finset.subset_union_right⟩⟩
    rcases Finset.mem_union.mp hx with hxp | hxq
    · exact p.coh x hxp n (hps ▸ hkn)
    · exact q.coh x hxq n (hqs ▸ hkn)

/-- **Meager Union Theorem under `MA(κ)`**: in any second-countable topological space `X`, under
`Cardinal.MartinsAxiom.{0} κ`, every union of a family `ℳ : Set (Set X)` of meager sets with
`#ℳ ≤ κ` is meager. -/
theorem isMeagre_sUnion_of_secondCountable_of_martinsAxiom {X : Type u} [TopologicalSpace X]
    [SecondCountableTopology X] {κ : Cardinal.{0}} (hMA : Cardinal.MartinsAxiom.{0} κ)
    {ℳ : Set (Set X)} (hM : ∀ M ∈ ℳ, IsMeagre M)
    (hcard : Cardinal.lift.{0, u} #ℳ ≤ Cardinal.lift.{u, 0} κ) :
    IsMeagre (⋃₀ ℳ) := by
  classical
  rcases isEmpty_or_nonempty X with _ | hNeX
  · rw [Set.eq_empty_of_isEmpty (⋃₀ ℳ)]; exact IsMeagre.empty
  rcases le_or_gt κ ℵ₀ with hκ0 | hκ0
  · have hle : Cardinal.lift.{0, u} #ℳ ≤ Cardinal.lift.{u, 0} (ℵ₀ : Cardinal.{0}) :=
      hcard.trans (Cardinal.lift_le.mpr hκ0)
    rw [Cardinal.lift_aleph0.{u, 0}, ← Cardinal.lift_aleph0.{0, u}] at hle
    have hcnt : ℳ.Countable := Cardinal.le_aleph0_iff_set_countable.mp (Cardinal.lift_le.mp hle)
    rw [Set.sUnion_eq_biUnion]
    exact isMeagre_biUnion hcnt hM
  rcases ℳ.eq_empty_or_nonempty with rfl | hNeM
  · simp [IsMeagre.empty]
  have hex_surj : ∃ (J : Type) (φ : J → ℳ), Function.Surjective φ ∧ #J ≤ κ := by
    let J := κ.out
    have hJ : #J = κ := Cardinal.mk_out κ
    have : Nonempty (ULift.{0, u} ℳ) := ⟨ULift.up ⟨hNeM.some, hNeM.some_mem⟩⟩
    obtain ⟨f⟩ := (Cardinal.le_def (ULift.{0, u} ℳ) (ULift.{u, 0} J)).mp
      (by simpa [Cardinal.mk_uLift, hJ] using hcard)
    refine ⟨J, fun j ↦ (Function.invFun f (ULift.up j)).down, fun m ↦ ?_, hJ.le⟩
    obtain ⟨x, hx⟩ := Function.invFun_surjective f.injective (ULift.up m)
    exact ⟨x.down, congrArg ULift.down hx⟩
  obtain ⟨J, φ, hφ_surj, hJ_le⟩ := hex_surj
  obtain ⟨ℬ, hℬ_cnt, -, hℬ_basis⟩ := TopologicalSpace.exists_countable_basis X
  let ℬ₀ : Set (Set X) := {B ∈ ℬ | B.Nonempty}
  have hℬ₀_ne : ℬ₀.Nonempty := by
    obtain ⟨x⟩ := hNeX
    obtain ⟨B, hB, hxB, _⟩ := hℬ_basis.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨B, hB, ⟨x, hxB⟩⟩
  have hℬ₀_cnt : ℬ₀.Countable := hℬ_cnt.mono (Set.sep_subset _ _)
  obtain ⟨U, hU_range⟩ := hℬ₀_cnt.exists_eq_range hℬ₀_ne
  have hU_mem : ∀ k, U k ∈ ℬ₀ := fun k ↦ by
    rw [hU_range]
    exact Set.mem_range_self k
  have hU_open : ∀ k, IsOpen (U k) := fun k ↦ hℬ_basis.isOpen (hU_mem k).1
  have hU_ne : ∀ k, (U k).Nonempty := fun k ↦ (hU_mem k).2
  have hex_seq : ∀ j : J, ∃ C : ℕ → Set X,
      (∀ r, IsClosed (C r) ∧ IsNowhereDense (C r)) ∧ (φ j).1 ⊆ ⋃ r, C r := fun j ↦ by
    obtain ⟨S, hSnd, hScnt, hsub⟩ :=
      isMeagre_iff_countable_union_isNowhereDense.mp (hM (φ j).1 (φ j).2)
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ ↦ ∅, fun _ ↦ ⟨isClosed_empty, isNowhereDense_empty⟩, by simpa using hsub⟩
    · obtain ⟨g, rfl⟩ := hScnt.exists_eq_range hne
      refine ⟨fun r ↦ closure (g r), fun r ↦ ⟨isClosed_closure, (hSnd _ ⟨r, rfl⟩).closure⟩,
        fun x hx ↦ ?_⟩
      obtain ⟨_, ⟨r, rfl⟩, hxr⟩ := Set.mem_sUnion.mp (hsub hx)
      exact Set.mem_iUnion.mpr ⟨r, subset_closure hxr⟩
  choose C hC_clnd hC_cov using hex_seq
  let I := J × ℕ
  let F : I → Set X := fun α ↦ C α.1 α.2
  have hF_clnd : ∀ α : I, IsClosed (F α) ∧ IsNowhereDense (F α) := fun α ↦ hC_clnd α.1 α.2
  let Q := MeagerApproxCond U F
  let D_dense : ℕ × ℕ → Set Q := fun ⟨k, m⟩ ↦ {p : Q | ∃ n : ℕ, (k, n) ∈ p.s ∧ U n ⊆ U m}
  let D_avoid : I → Set Q := fun α ↦ {p : Q | ∃ k : ℕ, (α, k) ∈ p.E}
  let 𝒟 : Set (Set Q) := Set.range D_dense ∪ Set.range D_avoid
  have hdense : ∀ D ∈ 𝒟, Order.IsDenseSet D := fun D hD ↦ by
    rw [Order.isDenseSet_iff]
    rcases hD with ⟨⟨k, m⟩, rfl⟩ | ⟨α, rfl⟩
    · intro p
      let Fk : Finset I := (p.E.filter fun x ↦ x.2 = k).image Prod.fst
      have hW_open : IsOpen (⋂ α ∈ Fk, (F α)ᶜ) := by
        induction Fk using Finset.induction_on with
        | empty => simp [isOpen_univ]
        | @insert α s _ ih =>
          rw [Finset.set_biInter_insert]
          exact (hF_clnd α).1.isOpen_compl.inter ih
      have hW_dense : Dense (⋂ α ∈ Fk, (F α)ᶜ) := by
        induction Fk using Finset.induction_on with
        | empty => simp [dense_univ]
        | @insert α s _ ih =>
          rw [Finset.set_biInter_insert]
          exact (isClosed_isNowhereDense_iff_compl.mp (hF_clnd α)).2.inter_of_isOpen_left ih
            (hF_clnd α).1.isOpen_compl
      obtain ⟨z, hzU, hzW⟩ := hW_dense.inter_open_nonempty (U m) (hU_open m) (hU_ne m)
      obtain ⟨B, hB, hzB, hBV⟩ :=
        hℬ_basis.exists_subset_of_mem_open (Set.mem_inter hzU hzW) ((hU_open m).inter hW_open)
      have hB0 : B ∈ ℬ₀ := ⟨hB, ⟨z, hzB⟩⟩
      rw [hU_range] at hB0
      obtain ⟨n, hn_eq⟩ := hB0
      have hn_sub : U n ⊆ U m ∩ ⋂ α ∈ Fk, (F α)ᶜ := hn_eq.trans_subset hBV
      refine ⟨⟨insert (k, n) p.s, p.E, fun x hx n' hkn' ↦ ?_⟩,
        ⟨n, Finset.mem_insert_self _ _, hn_sub.trans Set.inter_subset_left⟩,
        Finset.subset_insert _ _, Finset.Subset.rfl⟩
      rcases Finset.mem_insert.mp hkn' with hEq | hOld
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        have hxFk : x.1 ∈ Fk := Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩, rfl⟩
        exact Set.disjoint_iff.mpr fun w ⟨hwU, hwF⟩ ↦
          Set.mem_iInter₂.mp (hn_sub.trans Set.inter_subset_right hwU) x.1 hxFk hwF
      · exact p.coh x hx n' hOld
    · intro p
      let k : ℕ := p.s.sup Prod.fst + 1
      have hk_not : ∀ n : ℕ, (k, n) ∉ p.s := fun n hn ↦ by
        have hle := Finset.le_sup (f := Prod.fst) hn
        omega
      refine ⟨⟨p.s, insert (α, k) p.E, fun x hx n hkn ↦ ?_⟩,
        ⟨k, Finset.mem_insert_self _ _⟩, Finset.Subset.rfl, Finset.subset_insert _ _⟩
      rcases Finset.mem_insert.mp hx with rfl | hxOld
      · exact False.elim (hk_not n hkn)
      · exact p.coh x hxOld n hkn
  have hmk : #𝒟 ≤ κ := by
    have h1 : #(Set.range D_dense) ≤ κ :=
      (Cardinal.mk_range_le.trans (by simp)).trans hκ0.le
    have h2 : #(Set.range D_avoid) ≤ κ := by
      calc #(Set.range D_avoid) ≤ #I := Cardinal.mk_range_le
        _ = #J * ℵ₀ := by simp [I, Cardinal.mk_prod]
        _ ≤ κ * ℵ₀ := mul_le_mul_left hJ_le ℵ₀
        _ = κ := Cardinal.mul_aleph0_eq hκ0.le
    exact (Cardinal.mk_union_le _ _).trans
      ((add_le_add h1 h2).trans_eq (Cardinal.add_eq_self hκ0.le))
  have hccc : Order.HasCountableChainCondition Q :=
    Order.HasCountableChainCondition.ofForcingHasCCC (meagerApproxCond_isKnaster U F).hasCCC
  obtain ⟨G, hG⟩ := (Cardinal.martinsAxiom_iff.mp hMA) Q hccc 𝒟 hdense hmk
  let O : ℕ → Set X := fun k ↦ ⋃ (p : Q) (_ : p ∈ G) (n : ℕ) (_ : (k, n) ∈ p.s), U n
  have hO_open : ∀ k, IsOpen (O k) := fun k ↦
    isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun n ↦
      isOpen_iUnion fun _ ↦ hU_open n
  have hO_dense : ∀ k, Dense (O k) := fun k ↦ dense_iff_inter_open.mpr fun V hVo ⟨x, hxV⟩ ↦ by
    obtain ⟨B, hB, hxB, hBV⟩ := hℬ_basis.exists_subset_of_mem_open hxV hVo
    have hB0 : B ∈ ℬ₀ := ⟨hB, ⟨x, hxB⟩⟩
    rw [hU_range] at hB0
    obtain ⟨m, hm_eq⟩ := hB0
    obtain ⟨p, ⟨n, hkn, hnm⟩, hpG⟩ := Order.PFilter.isGeneric_iff.mp hG _ (Or.inl ⟨(k, m), rfl⟩)
    obtain ⟨y, hy⟩ := hU_ne n
    exact ⟨y, hBV (hm_eq ▸ hnm hy), by simp only [O, Set.mem_iUnion]; exact ⟨p, hpG, n, hkn, hy⟩⟩
  have hsub : ⋃₀ ℳ ⊆ ⋃ k : ℕ, (O k)ᶜ := by
    intro x hx
    obtain ⟨M, hMℳ, hxM⟩ := Set.mem_sUnion.mp hx
    obtain ⟨j, hj⟩ := hφ_surj ⟨M, hMℳ⟩
    have hxM' : x ∈ (φ j).1 := (congrArg Subtype.val hj) ▸ hxM
    obtain ⟨r, hxr⟩ := Set.mem_iUnion.mp (hC_cov j hxM')
    obtain ⟨p₁, ⟨k, hk_mem⟩, hp₁G⟩ := Order.PFilter.isGeneric_iff.mp hG _ (Or.inr ⟨(j, r), rfl⟩)
    refine Set.mem_iUnion.mpr ⟨k, fun hxO ↦ ?_⟩
    simp only [O, Set.mem_iUnion] at hxO
    obtain ⟨p₂, hp₂G, n, hkn, hxn⟩ := hxO
    obtain ⟨w, -, hwp₁, hwp₂⟩ := G.directed p₁ hp₁G p₂ hp₂G
    exact (w.coh ((j, r), k) (hwp₁.2 hk_mem) n (hwp₂.1 hkn)).notMem_of_mem_left hxn hxr
  exact IsMeagre.mono hsub (isMeagre_iUnion fun k ↦
    (isClosed_isNowhereDense_iff_compl.mpr
      ⟨by simpa using hO_open k, by simpa using hO_dense k⟩).2.isMeagre)

/-- Under `Cardinal.MartinsAxiom.{0} κ`, every union of `≤ κ` meager subsets of `ℝ` is meager. -/
theorem isMeagre_sUnion_real_of_martinsAxiom {κ : Cardinal.{0}}
    (hMA : Cardinal.MartinsAxiom.{0} κ) {ℳ : Set (Set ℝ)} (hM : ∀ M ∈ ℳ, IsMeagre M)
    (hcard : #ℳ ≤ κ) : IsMeagre (⋃₀ ℳ) :=
  isMeagre_sUnion_of_secondCountable_of_martinsAxiom hMA hM (by simpa using hcard)

/-- Under `Cardinal.MartinsAxiom.{0} κ`, `κ < addMeager`. -/
theorem lt_addMeager_of_martinsAxiom {κ : Cardinal.{0}}
    (hMA : Cardinal.MartinsAxiom.{0} κ) : κ < addMeager :=
  lt_addMeager_iff.mpr fun _ hM hcard ↦ isMeagre_sUnion_real_of_martinsAxiom hMA hM hcard

/-- Under `Cardinal.MartinsAxiom.{0} κ`, `κ < Cardinal.boundingNumber`. -/
theorem lt_boundingNumber_of_martinsAxiom {κ : Cardinal.{0}}
    (hMA : Cardinal.MartinsAxiom.{0} κ) : κ < Cardinal.boundingNumber :=
  Cardinal.MartinsAxiom.lt_boundingNumber.{0} (by simpa only [Cardinal.lift_id] using hMA)

/-- **Main Martin's Axiom Consequence Theorem**: under `Cardinal.MartinsAxiom.{0} κ`, we obtain
`κ < addMeager`, `κ < PaperLib.Cardinal.pseudointersectionNumber`,
`κ < Cardinal.boundingNumber`, `(2 : Cardinal.{0}) ^ lam = 𝔠` for every infinite `lam ≤ κ`,
and meager additivity on `ℝ`. -/
theorem martinsAxiom_meagerUnion_and_bounding {κ : Cardinal.{0}}
    (hMA : Cardinal.MartinsAxiom.{0} κ) :
    κ < addMeager ∧
      κ < PaperLib.Cardinal.pseudointersectionNumber ∧
      κ < Cardinal.boundingNumber ∧
      (∀ {lam : Cardinal.{0}}, ℵ₀ ≤ lam → lam ≤ κ → (2 : Cardinal.{0}) ^ lam = 𝔠) ∧
      (∀ ℳ : Set (Set ℝ), (∀ M ∈ ℳ, IsMeagre M) → #ℳ ≤ κ → IsMeagre (⋃₀ ℳ)) :=
  ⟨lt_addMeager_of_martinsAxiom hMA,
    lt_pseudointersectionNumber_of_martinsAxiom hMA,
    lt_boundingNumber_of_martinsAxiom hMA,
    fun hω hlam ↦ Cardinal.MartinsAxiom.two_power_eq_continuum hMA hω hlam,
    fun _ hM hcard ↦ isMeagre_sUnion_real_of_martinsAxiom hMA hM hcard⟩

/-- Unconditional positive and negative boundary witnesses for `Cardinal.MartinsAxiom`:
`MA(ℵ₀)` holds while `MA(𝔠)` fails. -/
theorem martinsAxiom_aleph0_and_not_continuum_witness :
    Cardinal.MartinsAxiom.{0} ℵ₀ ∧ ¬ Cardinal.MartinsAxiom.{0} 𝔠 :=
  ⟨martinsAxiom_aleph0_unconditional, Cardinal.not_martinsAxiom_continuum⟩

end MartinsAxiomAndInvariants

end SetTheory.BaumgartnerMillikenDef
