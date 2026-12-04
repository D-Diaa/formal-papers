module

public import PaperLib.ModelTheory.Classification.Forking
public import PaperLib.ModelTheory.Classification.Nip
public import PaperLib.ModelTheory.NIP.KeislerMeasure.Properties
public import PaperLib.ModelTheory.NIP.VCDimensionAlternation.SauerShelah
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Statistics.HighDimensional.VapnikChervonenkis.SauerShelahShattering
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact

/-!
# NIP VC-Dimension, Sauer–Shelah Bounds, and Keisler Measure Approximation

This module develops the Vapnik–Chervonenkis dimension theory of partitioned first-order formulas,
the VC uniform finite-approximation theorem for `NIP` Keisler measures, and the finite VC
`(k₀, k₀)`-transversal theorem under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Formula VC-Dimension Witnesses and Sauer–Shelah–Perles Polynomial Bounds**
   (`sauerShelah_vcDensity_polynomialShatterBound`, `formulaVCDim_leFormula_int`,
   `formulaVCDim_bitFormula_nat`): connects first-order shattering `Formula.HasShatteredSetOfCard`
   to `ModelTheory.TypesNIPSimple.formulaVCDim`, proves exact binomial-sum, polynomial `(n + 1)^d`,
   and exponential `(e · n / d)^d` bounds on definable trace families, and records non-degenerate
   positive and negative witnesses on `(ℤ, ≤)` and `(ℕ, bit)`.
2. **Empirical Type Measures and VC Uniform Approximation** (`vcApproxSampleSize`,
   `toGlobalCompleteType`, `empiricalTypeMeasure`, `nipKeislerMeasure_uniformLaw_finiteApprox`,
   `coheirKeislerMeasure_uniformLaw_finiteApprox`): proves the VC uniform `ε`-approximation
   theorem for global Keisler measures on any `NIP` formula via finite double-sampling,
   Rademacher Hoeffding bounds, and Stone-space compactness, preserving global coheir invariance
   for finitely satisfiable measures.
3. **Finite VC Transversal Lemma** (`finite_vc_transversal_of_k_intersection`): derives the
   bounded transversal theorem from dual and primal finite VC-dimension bounds via Hahn–Banach
   separation (`geometric_hahn_banach_compact_closed`) and finite VC `ε`-approximation.
-/

public section

universe u v u₁ u₂ w

open FirstOrder FirstOrder.Language
open PaperLib.FirstOrder.Language
open scoped PaperLib.FirstOrder

namespace PaperLib.ModelTheory.DistalLascarSvenonius

/-! ### 1. Formula VC-Dimension and Sauer–Shelah Polynomial Shatter Bounds -/

section VCDim

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

private lemma descFactorial_le_pow (n k : ℕ) : n.descFactorial k ≤ n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le n k) ih

private lemma choose_le_pow_self (n i : ℕ) : n.choose i ≤ n ^ i := by
  have hfac : 1 ≤ i.factorial := Nat.factorial_pos i
  calc n.choose i ≤ i.factorial * n.choose i := Nat.le_mul_of_pos_left _ hfac
    _ = n.descFactorial i := (Nat.descFactorial_eq_factorial_mul_choose n i).symm
    _ ≤ n ^ i := descFactorial_le_pow n i

/-- Elementary binomial-sum bound: `∑ i ∈ Finset.range (d + 1), n.choose i ≤ (n + 1) ^ d`. -/
theorem sum_choose_le_succ_pow (n d : ℕ) :
    ∑ i ∈ Finset.range (d + 1), n.choose i ≤ (n + 1) ^ d := by
  rw [add_pow]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpos : 1 ≤ d.choose i := Nat.choose_pos hid
  have h1 : n.choose i ≤ n ^ i * 1 ^ (d - i) := by simpa using choose_le_pow_self n i
  calc n.choose i ≤ n ^ i * 1 ^ (d - i) := h1
    _ ≤ n ^ i * 1 ^ (d - i) * d.choose i := Nat.le_mul_of_pos_right _ hpos

/-- **Sauer–Shelah–Perles and Polynomial VC-Density Shatter Bound**: if `φ(x; y)` shatters no
`(d + 1)`-element subset of `M^α`, then for every finite `S ⊆ M^α`, the trace family
`φ.traceFamily M S` satisfies the exact binomial sum bound, the unconditional polynomial bound
`(S.ncard + 1)^d`, and (for `1 ≤ d ≤ S.ncard`) the exponential bound `(e · |S| / d)^d`. -/
theorem sauerShelah_vcDensity_polynomialShatterBound {φ : L.Formula (α ⊕ β)} {M : Type w}
    [L.Structure M] {d : ℕ} (hshat : ¬ φ.HasShatteredSetOfCard M (d + 1))
    {S : Set (α → M)} (hS : S.Finite) :
    (φ.traceFamily M S).ncard ≤ ∑ i ∈ Finset.range (d + 1), S.ncard.choose i ∧
    ((φ.traceFamily M S).ncard : ℝ) ≤ (S.ncard + 1 : ℝ) ^ d ∧
    (1 ≤ d → d ≤ S.ncard →
      ((φ.traceFamily M S).ncard : ℝ) ≤ (Real.exp 1 * (S.ncard : ℝ) / (d : ℝ)) ^ d) := by
  have hbin : (φ.traceFamily M S).ncard ≤ ∑ i ∈ Finset.range (d + 1), S.ncard.choose i :=
    φ.ncard_traceFamily_le_sum_choose (Nat.succ_pos d) hshat hS
  refine ⟨hbin, ?_, ?_⟩
  · have hnat : (φ.traceFamily M S).ncard ≤ (S.ncard + 1) ^ d :=
      hbin.trans (sum_choose_le_succ_pow S.ncard d)
    exact_mod_cast hnat
  · intro hd hdn
    calc ((φ.traceFamily M S).ncard : ℝ)
        ≤ ((∑ i ∈ Finset.range (d + 1), S.ncard.choose i : ℕ) : ℝ) := Nat.cast_le.mpr hbin
      _ ≤ (Real.exp 1 * (S.ncard : ℝ) / (d : ℝ)) ^ d :=
          Statistics.VapnikChervonenkis.sum_choose_le_exp_mul_div_pow hd hdn

section VCDimWitnesses

/-- Positive non-degenerate VC-dimension witness: the order formula `leFormula` on `(ℤ, ≤)` has
exact VC-dimension `ModelTheory.TypesNIPSimple.formulaVCDim ℤ leFormula = 1`. -/
theorem formulaVCDim_leFormula_int :
    let _ : Language.order.Structure ℤ := Language.orderStructure ℤ
    ModelTheory.TypesNIPSimple.formulaVCDim ℤ leFormula = 1 := by
  let _ : Language.order.Structure ℤ := Language.orderStructure ℤ
  have hle : ModelTheory.TypesNIPSimple.formulaVCDim ℤ leFormula ≤ (1 : ℕ∞) :=
    ModelTheory.TypesNIPSimple.formulaVCDim_le_coe_iff.mpr
      not_hasShatteredSetOfCard_leFormula_int_two
  have hshat1 : leFormula.HasShatteredSetOfCard ℤ 1 := by
    let x₀ : Unit → ℤ := fun _ ↦ 0
    refine ⟨{x₀}, Finset.card_singleton x₀, fun U hU ↦ ?_⟩
    by_cases hx₀ : x₀ ∈ U
    · refine ⟨fun _ ↦ 0, Set.ext fun x ↦ ?_⟩
      simp only [Finset.coe_singleton, Set.mem_inter_iff, Set.mem_singleton_iff,
        Formula.mem_fiber_iff]
      refine ⟨fun ⟨hx, _⟩ ↦ hx ▸ hx₀, fun hx ↦ ?_⟩
      have heq : x = x₀ := Finset.mem_singleton.mp (Finset.mem_coe.mp (hU hx))
      exact ⟨heq, by subst heq; change (0 : ℤ) ≤ 0; norm_num⟩
    · refine ⟨fun _ ↦ -1, Set.ext fun x ↦ ?_⟩
      simp only [Finset.coe_singleton, Set.mem_inter_iff, Set.mem_singleton_iff,
        Formula.mem_fiber_iff]
      refine ⟨fun ⟨hx, hle0⟩ ↦ ?_,
        fun hx ↦ absurd (Finset.mem_singleton.mp (Finset.mem_coe.mp (hU hx)) ▸ hx) hx₀⟩
      subst hx
      have hbad : (0 : ℤ) ≤ -1 := hle0
      omega
  have hge : (1 : ℕ∞) ≤ ModelTheory.TypesNIPSimple.formulaVCDim ℤ leFormula :=
    ModelTheory.TypesNIPSimple.coe_le_formulaVCDim_of_hasShatteredFinsetOfCard hshat1
  exact le_antisymm hle hge

/-- Negative VC-dimension witness: the binary bit-membership formula `bitFormula` on
`(ℕ, natBitStructure)` has infinite VC-dimension
`ModelTheory.TypesNIPSimple.formulaVCDim ℕ bitFormula = ⊤`. -/
theorem formulaVCDim_bitFormula_nat :
    let _ : bitLanguage.Structure ℕ := natBitStructure
    ModelTheory.TypesNIPSimple.formulaVCDim ℕ bitFormula = ⊤ := by
  let _ : bitLanguage.Structure ℕ := natBitStructure
  by_contra hne
  exact not_isNIPIn_bitFormula_nat
    (ModelTheory.TypesNIPSimple.isNIPFormulaIn_iff_vcDim_lt_top.mpr (lt_top_iff_ne_top.mpr hne))

/-- Concrete non-degenerate trace bound witness for `sauerShelah_vcDensity_polynomialShatterBound`:
on any finite subset `S ⊆ Unit → ℤ`, `leFormula` cuts out at most `S.ncard + 1` traces. -/
private theorem sauerShelah_leFormula_int_witness {S : Set (Unit → ℤ)} (hS : S.Finite) :
    let _ : Language.order.Structure ℤ := Language.orderStructure ℤ
    ((leFormula.traceFamily ℤ S).ncard : ℝ) ≤ (S.ncard + 1 : ℝ) ∧
    (1 ≤ S.ncard → ((leFormula.traceFamily ℤ S).ncard : ℝ) ≤ Real.exp 1 * (S.ncard : ℝ)) := by
  let _ : Language.order.Structure ℤ := Language.orderStructure ℤ
  obtain ⟨_, hpoly, hexp⟩ := sauerShelah_vcDensity_polynomialShatterBound
    not_hasShatteredSetOfCard_leFormula_int_two hS
  refine ⟨by simpa using hpoly, fun h1 ↦ by simpa using hexp le_rfl h1⟩

/-- Joint non-vacuity and separation witness for `ModelTheory.TypesNIPSimple.formulaVCDim`: there
exist a nontrivial `NIP` structure (`ℤ` with `leFormula`) of VC-dimension `1 ≠ ⊤` and a nontrivial
`IP` structure (`ℕ` with `bitFormula`) of VC-dimension `⊤`. -/
private theorem exists_nontrivial_formulaVCDim_witnesses :
    (∃ (L : Language.{0, 0}) (M : Type) (_ : Nontrivial M) (_ : L.Structure M)
        (φ : L.Formula (Unit ⊕ Unit)), ModelTheory.TypesNIPSimple.formulaVCDim M φ = 1) ∧
    (∃ (L : Language.{0, 0}) (M : Type) (_ : Nontrivial M) (_ : L.Structure M)
        (φ : L.Formula (Unit ⊕ Unit)), ModelTheory.TypesNIPSimple.formulaVCDim M φ = ⊤) :=
  ⟨⟨Language.order, ℤ, inferInstance, Language.orderStructure ℤ, leFormula,
      formulaVCDim_leFormula_int⟩,
   ⟨bitLanguage, ℕ, inferInstance, natBitStructure, bitFormula, formulaVCDim_bitFormula_nat⟩⟩

end VCDimWitnesses

end VCDim

/-! ### 2. Empirical Type Measures and VC Uniform Approximation of NIP Keisler Measures -/

section VCApprox

/-- Explicit sample size bound `O(((d + 1) / ε²) · log(2 + (d + 1) / ε²))` for the
Vapnik–Chervonenkis uniform `ε`-approximation theorem. -/
noncomputable def vcApproxSampleSize (d : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (256 * ((d + 1 : ℝ) / ε ^ 2) * Real.log (2 + (d + 1 : ℝ) / ε ^ 2)) + 32

/-- Definitional equation for `vcApproxSampleSize`. -/
theorem vcApproxSampleSize_def (d : ℕ) (ε : ℝ) :
    vcApproxSampleSize d ε =
      Nat.ceil (256 * ((d + 1 : ℝ) / ε ^ 2) * Real.log (2 + (d + 1 : ℝ) / ε ^ 2)) + 32 := by rfl

/-- `vcApproxSampleSize d ε` is always strictly positive (in fact `≥ 32`). -/
theorem vcApproxSampleSize_pos (d : ℕ) (ε : ℝ) : 0 < vcApproxSampleSize d ε := by
  unfold vcApproxSampleSize; omega

private lemma isExpansionOn_univSymm {L : Language.{u, v}} {M : Type w} [L.Structure M] :
    (L.lhomWithConstantsMap (Equiv.Set.univ M).symm).IsExpansionOn M where
  map_onFunction := fun {n} f _ ↦ by
    cases n with
    | zero => cases f <;> rfl
    | succ _ => cases f with | inl _ => rfl | inr c => exact c.elim
  map_onRelation := fun r _ ↦ by cases r with | inl _ => rfl | inr r => exact r.elim

private lemma isExpansionOn_univVal {L : Language.{u, v}} {M : Type w} [L.Structure M] :
    (L.lhomWithConstantsMap (Subtype.val : ↥(Set.univ : Set M) → M)).IsExpansionOn M where
  map_onFunction := fun {n} f _ ↦ by
    cases n with
    | zero => cases f <;> rfl
    | succ _ => cases f with | inl _ => rfl | inr c => exact c.elim
  map_onRelation := fun r _ ↦ by cases r with | inl _ => rfl | inr r => exact r.elim

/-- Canonical translation of a complete type over `(Set.univ : Set M)` to a global complete type
in `(L[[M]].completeTheory M).CompleteType α`. -/
def toGlobalCompleteType {L : Language.{u, v}} {M : Type w} [L.Structure M] {α : Type u₁}
    (p : (L[[(Set.univ : Set M)]].completeTheory M).CompleteType α) :
    (L[[M]].completeTheory M).CompleteType α :=
  let _ : (L.lhomWithConstantsMap (Equiv.Set.univ M).symm).IsExpansionOn M :=
    isExpansionOn_univSymm
  DefinableSet.completeTypeComap (M := M)
    (L.lhomWithConstantsMap (Equiv.Set.univ M).symm) α p

/-- Definitional equation for `toGlobalCompleteType` via `DefinableSet.completeTypeComap`. -/
theorem toGlobalCompleteType_def {L : Language.{u, v}} {M : Type w} [L.Structure M] {α : Type u₁}
    (p : (L[[(Set.univ : Set M)]].completeTheory M).CompleteType α)
    [(L.lhomWithConstantsMap (Equiv.Set.univ M).symm).IsExpansionOn M] :
    toGlobalCompleteType p =
      DefinableSet.completeTypeComap (M := M)
        (L.lhomWithConstantsMap (Equiv.Set.univ M).symm) α p := by rfl

/-- Formula membership characterization for `toGlobalCompleteType`. -/
@[simp, grind =]
theorem mem_toGlobalCompleteType_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [Nonempty M] {α : Type u₁}
    (p : (L[[(Set.univ : Set M)]].completeTheory M).CompleteType α) (ψ : L[[M]].Formula α) :
    Formula.equivSentence ψ ∈ toGlobalCompleteType p ↔
      Formula.equivSentence
        ((L.lhomWithConstantsMap (Equiv.Set.univ M).symm).onFormula ψ) ∈ p := by
  let _ : (L.lhomWithConstantsMap (Equiv.Set.univ M).symm).IsExpansionOn M :=
    isExpansionOn_univSymm
  let ι : L[[M]] →ᴸ L[[(Set.univ : Set M)]] := L.lhomWithConstantsMap (Equiv.Set.univ M).symm
  rw [toGlobalCompleteType, DefinableSet.mem_completeTypeComap_iff]
  change (ι.addConstants α).onSentence (Formula.equivSentence ψ) ∈ p ↔
    Formula.equivSentence (ι.onFormula ψ) ∈ p
  have h1 : (ι.addConstants α).onSentence (Formula.equivSentence ψ) =
      Formula.equivSentence (Formula.equivSentence.symm
        ((ι.addConstants α).onSentence (Formula.equivSentence ψ))) := by simp
  rw [h1]
  refine DefinableSet.completeType_mem_iff_of_realize_iff (fun a ↦ ?_) p
  let _ : (constantsOn α).Structure M := constantsOn.structure a
  have _ : (ι.addConstants α).IsExpansionOn M := LHom.sumMap_isExpansionOn _ _ M
  rw [Formula.realize_equivSentence_symm, LHom.realize_onSentence]
  have hR : (Formula.equivSentence ψ).Realize M ↔ ψ.Realize a := by
    rw [Formula.realize_equivSentence]; rfl
  rw [hR, LHom.realize_onFormula]

/-- A type over `Set.univ` translates to a global coheir over `A` if and only if its Dirac Keisler
measure is finitely satisfiable in `A`. -/
theorem isCoheirOver_toGlobalCompleteType_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [Nonempty M] {α : Type u₁} {A : Set M}
    {p : (L[[(Set.univ : Set M)]].completeTheory M).CompleteType α} :
    (toGlobalCompleteType p).IsCoheirOver A ↔
      KeislerMeasure.IsFinitelySatisfiableIn (KeislerMeasure.diracType p) A := by
  let _ : (L.lhomWithConstantsMap (Equiv.Set.univ M).symm).IsExpansionOn M :=
    isExpansionOn_univSymm
  let _ : (L.lhomWithConstantsMap (Subtype.val : ↥(Set.univ : Set M) → M)).IsExpansionOn M :=
    isExpansionOn_univVal
  rw [Theory.CompleteType.isCoheirOver_iff, KeislerMeasure.isFinitelySatisfiableIn_iff]
  constructor
  · intro hcoh D hDpos
    have hmem : DefinableSet.memCompleteType D p := by
      by_contra hnm; rw [KeislerMeasure.diracType_apply_of_notMem hnm] at hDpos
      exact lt_irrefl 0 hDpos
    obtain ⟨φ, hφ⟩ := D.2
    have hmemφ : Formula.equivSentence φ ∈ p :=
      (DefinableSet.memCompleteType_iff_of_eq hφ p).mp hmem
    let ψ : L[[M]].Formula α :=
      (L.lhomWithConstantsMap (Subtype.val : ↥(Set.univ : Set M) → M)).onFormula φ
    have hmemψ : Formula.equivSentence ψ ∈ toGlobalCompleteType p := by
      rw [mem_toGlobalCompleteType_iff]
      refine (DefinableSet.completeType_mem_iff_of_realize_iff (fun a ↦ ?_) p).mpr hmemφ
      rw [LHom.realize_onFormula, LHom.realize_onFormula]
    obtain ⟨a, haA, haψ⟩ := hcoh ψ hmemψ
    refine ⟨a, haA, ?_⟩
    exact (Set.ext_iff.mp hφ a).mpr ((LHom.realize_onFormula _ _).mp haψ)
  · intro hfs ψ hmemψ
    let φ : L[[(Set.univ : Set M)]].Formula α :=
      (L.lhomWithConstantsMap (Equiv.Set.univ M).symm).onFormula ψ
    have hmemφ : Formula.equivSentence φ ∈ p := (mem_toGlobalCompleteType_iff p ψ).mp hmemψ
    let D : L.DefinableSet (Set.univ : Set M) α := DefinableSet.ofFormula φ
    have hDpos : 0 < KeislerMeasure.diracType p D := by
      rw [KeislerMeasure.diracType_apply_of_mem
        ((DefinableSet.memCompleteType_ofFormula φ p).mpr hmemφ)]
      norm_num
    obtain ⟨a, haA, haD⟩ := hfs D hDpos
    exact ⟨a, haA, (LHom.realize_onFormula _ _).mp ((DefinableSet.mem_ofFormula_iff φ a).mp haD)⟩

/-- The empirical average Keisler measure `(1 / k) ∑ j, δ_{p j}` of a finite nonempty tuple of
complete types `p : Fin k → CompleteType α`. -/
noncomputable def empiricalTypeMeasure {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [Nonempty M] {A : Set M} {α : Type u₁} {k : ℕ} (hk : 0 < k)
    (p : Fin k → (L[[A]].completeTheory M).CompleteType α) : L.KeislerMeasure A α where
  toFun D := (k : ℝ)⁻¹ * ∑ j : Fin k, KeislerMeasure.diracType (p j) D
  map_bot' := by simp
  map_top' := by simp [Nat.cast_ne_zero.mpr hk.ne']
  nonneg' D := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k))
    (Finset.sum_nonneg fun j _ ↦ (KeislerMeasure.diracType (p j)).apply_nonneg D)
  map_sup_disjoint' D E hDE := by
    simp only [(KeislerMeasure.diracType _).map_sup_disjoint hDE, Finset.sum_add_distrib, mul_add]

/-- Evaluation formula for `empiricalTypeMeasure`. -/
@[simp, grind =]
theorem empiricalTypeMeasure_apply {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [Nonempty M] {A : Set M} {α : Type u₁} {k : ℕ} (hk : 0 < k)
    (p : Fin k → (L[[A]].completeTheory M).CompleteType α) (D : L.DefinableSet A α) :
    empiricalTypeMeasure hk p D =
      (k : ℝ)⁻¹ * ∑ j : Fin k, KeislerMeasure.diracType (p j) D := by rfl

/-- If every constituent type `p j` is a global coheir over `A`, then `empiricalTypeMeasure hk p`
is finitely satisfiable in `A`. -/
theorem empiricalTypeMeasure_isFinitelySatisfiableIn {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Nonempty M] {A : Set M} {α : Type u₁} {k : ℕ} (hk : 0 < k)
    {p : Fin k → (L[[(Set.univ : Set M)]].completeTheory M).CompleteType α}
    (hp : ∀ j : Fin k, (toGlobalCompleteType (p j)).IsCoheirOver A) :
    KeislerMeasure.IsFinitelySatisfiableIn (empiricalTypeMeasure hk p) A := by
  rw [KeislerMeasure.isFinitelySatisfiableIn_iff]
  intro D hDpos
  rw [empiricalTypeMeasure_apply] at hDpos
  have hsum_pos : 0 < ∑ j : Fin k, KeislerMeasure.diracType (p j) D :=
    pos_of_mul_pos_right hDpos (inv_pos.mpr (Nat.cast_pos.mpr hk)).le
  obtain ⟨j, _, hjpos⟩ : ∃ j ∈ (Finset.univ : Finset (Fin k)),
      0 < KeislerMeasure.diracType (p j) D := by
    by_contra hall; push Not at hall
    linarith [Finset.sum_nonpos fun j hj ↦ hall j hj]
  exact (KeislerMeasure.isFinitelySatisfiableIn_iff.mp
    (isCoheirOver_toGlobalCompleteType_iff.mp (hp j))) D hjpos

/-- If every constituent type `p j` is a global coheir over `A`, then `empiricalTypeMeasure hk p`
is `A`-invariant. -/
theorem empiricalTypeMeasure_isInvariantOver {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Nonempty M] {A : Set M} {α : Type u₁} {k : ℕ} (hk : 0 < k)
    {p : Fin k → (L[[(Set.univ : Set M)]].completeTheory M).CompleteType α}
    (hp : ∀ j : Fin k, (toGlobalCompleteType (p j)).IsCoheirOver A) :
    KeislerMeasure.IsInvariantOver (empiricalTypeMeasure hk p) A :=
  KeislerMeasure.IsFinitelySatisfiableIn.isInvariantOver
    (empiricalTypeMeasure_isFinitelySatisfiableIn hk hp)

/-! #### Private Finite Double-Sampling & Rademacher Hoeffding Machinery -/

private def boolSign (b : Bool) : ℝ := if b then -1 else 1

private lemma rademacher_mgf_bound {k : ℕ} (v : Fin k → ℝ) (hv : ∀ i, |v i| ≤ 1) (t : ℝ) :
    ((2 : ℝ) ^ k)⁻¹ *
      ∑ σ : Fin k → Bool, Real.exp (t * ∑ i : Fin k, boolSign (σ i) * v i) ≤
      Real.exp ((k : ℝ) * t ^ 2 / 2) := by
  have hsum_eq : ∑ σ : Fin k → Bool, Real.exp (t * ∑ i : Fin k, boolSign (σ i) * v i) =
      ∏ i : Fin k, (2 * Real.cosh (t * v i)) := by
    simp_rw [Finset.mul_sum, Real.exp_sum]
    rw [← Fintype.prod_sum (fun (i : Fin k) (b : Bool) ↦ Real.exp (t * (boolSign b * v i)))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_bool, Real.cosh_eq]; simp only [boolSign, ↓reduceIte, Bool.false_eq_true]
    ring_nf
  rw [hsum_eq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  calc ∏ i : Fin k, Real.cosh (t * v i)
      ≤ ∏ _i : Fin k, Real.exp (t ^ 2 / 2) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ (Real.cosh_pos _).le) fun i _ ↦
          (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.mpr (by
            have hvi : (v i) ^ 2 ≤ 1 := by nlinarith [sq_abs (v i), hv i, abs_nonneg (v i)]
            nlinarith [sq_nonneg t]))
    _ = Real.exp ((k : ℝ) * t ^ 2 / 2) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
        congr 1; ring

private lemma rademacher_one_sided_tail {k : ℕ} (v : Fin k → ℝ) (hv : ∀ i, |v i| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ((2 : ℝ) ^ k)⁻¹ * ((Finset.univ.filter fun σ : Fin k → Bool ↦
        (k : ℝ) * ε / 2 < ∑ i : Fin k, boolSign (σ i) * v i).card : ℝ) ≤
      Real.exp (- ((k : ℝ) * ε ^ 2 / 8)) := by
  let S := Finset.univ.filter fun σ : Fin k → Bool ↦
    (k : ℝ) * ε / 2 < ∑ i : Fin k, boolSign (σ i) * v i
  have hmarkov : (S.card : ℝ) * Real.exp ((ε / 2) * ((k : ℝ) * ε / 2)) ≤
      ∑ σ : Fin k → Bool, Real.exp ((ε / 2) * ∑ i : Fin k, boolSign (σ i) * v i) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact (Finset.sum_le_sum fun σ hσ ↦ Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hσ).2.le (by positivity))).trans
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ (Real.exp_pos _).le)
  have hmul : ((2 : ℝ) ^ k)⁻¹ * ((S.card : ℝ) * Real.exp ((ε / 2) * ((k : ℝ) * ε / 2))) ≤
      Real.exp ((k : ℝ) * (ε / 2) ^ 2 / 2) :=
    (mul_le_mul_of_nonneg_left hmarkov (by positivity)).trans (rademacher_mgf_bound v hv (ε / 2))
  have hdiv : ((2 : ℝ) ^ k)⁻¹ * (S.card : ℝ) ≤
      Real.exp ((k : ℝ) * (ε / 2) ^ 2 / 2) / Real.exp ((ε / 2) * ((k : ℝ) * ε / 2)) := by
    rw [le_div_iff₀ (Real.exp_pos _)]
    linarith [mul_assoc ((2 : ℝ) ^ k)⁻¹ (S.card : ℝ) (Real.exp ((ε / 2) * ((k : ℝ) * ε / 2)))]
  refine hdiv.trans_eq ?_; rw [← Real.exp_sub]; congr 1; ring

private lemma rademacher_tail_bound {k : ℕ} (v : Fin k → ℝ) (hv : ∀ i, |v i| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ((2 : ℝ) ^ k)⁻¹ * ((Finset.univ.filter fun σ : Fin k → Bool ↦
        (k : ℝ) * ε / 2 < |∑ i : Fin k, boolSign (σ i) * v i|).card : ℝ) ≤
      2 * Real.exp (- ((k : ℝ) * ε ^ 2 / 8)) := by
  let S := Finset.univ.filter fun σ : Fin k → Bool ↦
    (k : ℝ) * ε / 2 < |∑ i : Fin k, boolSign (σ i) * v i|
  let S₁ := Finset.univ.filter fun σ : Fin k → Bool ↦
    (k : ℝ) * ε / 2 < ∑ i : Fin k, boolSign (σ i) * v i
  let S₂ := Finset.univ.filter fun σ : Fin k → Bool ↦
    (k : ℝ) * ε / 2 < ∑ i : Fin k, boolSign (σ i) * (-v i)
  have hsub : S ⊆ S₁ ∪ S₂ := fun σ hσ ↦ by
    have habs := (Finset.mem_filter.mp hσ).2
    rw [Finset.mem_union]
    rcases lt_or_ge (∑ i : Fin k, boolSign (σ i) * v i) 0 with hneg | hnn
    · right; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [mul_neg, Finset.sum_neg_distrib]; rwa [abs_of_neg hneg] at habs
    · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [abs_of_nonneg hnn] at habs⟩
  have hcard : (S.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le S₁ S₂)
  calc ((2 : ℝ) ^ k)⁻¹ * (S.card : ℝ)
      ≤ ((2 : ℝ) ^ k)⁻¹ * (S₁.card : ℝ) + ((2 : ℝ) ^ k)⁻¹ * (S₂.card : ℝ) := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left hcard (by positivity)
    _ ≤ Real.exp (- ((k : ℝ) * ε ^ 2 / 8)) + Real.exp (- ((k : ℝ) * ε ^ 2 / 8)) :=
        add_le_add (rademacher_one_sided_tail v hv hε)
          (rademacher_one_sided_tail (fun i ↦ -v i) (fun i ↦ by simpa using hv i) hε)
    _ = 2 * Real.exp (- ((k : ℝ) * ε ^ 2 / 8)) := by ring

private lemma prodWeight_eval_mul {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw1 : ∑ s : Ω, w s = 1)
    {k : ℕ} (g : Ω → ℝ) (hg : ∑ s : Ω, w s * g s = 0) (i₁ i₂ : Fin k) :
    ∑ x : Fin k → Ω, (∏ t : Fin k, w (x t)) * (g (x i₁) * g (x i₂)) =
      if i₁ = i₂ then ∑ s : Ω, w s * (g s) ^ 2 else 0 := by
  let h : Fin k → Ω → ℝ := fun i s ↦
    if i = i₁ then (if i₁ = i₂ then w s * (g s) ^ 2 else w s * g s)
    else if i = i₂ then w s * g s else w s
  have hrew : ∀ x : Fin k → Ω,
      (∏ t : Fin k, w (x t)) * (g (x i₁) * g (x i₂)) = ∏ i : Fin k, h i (x i) := fun x ↦ by
    by_cases heq : i₁ = i₂
    · subst heq
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ h i (x i)) (Finset.mem_univ i₁),
        ← Finset.mul_prod_erase Finset.univ (fun i ↦ w (x i)) (Finset.mem_univ i₁)]
      have hrest : ∏ i ∈ Finset.univ.erase i₁, h i (x i) =
          ∏ i ∈ Finset.univ.erase i₁, w (x i) :=
        Finset.prod_congr rfl fun i hi ↦ by simp [h, (Finset.mem_erase.mp hi).1]
      rw [hrest]; simp only [h, ↓reduceIte]; ring
    · have hmem2 : i₂ ∈ Finset.univ.erase i₁ :=
        Finset.mem_erase.mpr ⟨Ne.symm heq, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ h i (x i)) (Finset.mem_univ i₁),
        ← Finset.mul_prod_erase (Finset.univ.erase i₁) (fun i ↦ h i (x i)) hmem2,
        ← Finset.mul_prod_erase Finset.univ (fun i ↦ w (x i)) (Finset.mem_univ i₁),
        ← Finset.mul_prod_erase (Finset.univ.erase i₁) (fun i ↦ w (x i)) hmem2]
      have hrest : ∏ i ∈ (Finset.univ.erase i₁).erase i₂, h i (x i) =
          ∏ i ∈ (Finset.univ.erase i₁).erase i₂, w (x i) :=
        Finset.prod_congr rfl fun i hi ↦ by
          simp [h, (Finset.mem_erase.mp hi).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1]
      rw [hrest]; simp only [h, ↓reduceIte, heq, Ne.symm heq]; ring
  simp_rw [hrew, ← Fintype.prod_sum h]
  by_cases heq : i₁ = i₂
  · subst heq
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁),
      Finset.prod_eq_one (fun i hi ↦ by simp [h, (Finset.mem_erase.mp hi).1, hw1]), mul_one]
    simp [h]
  · have hmem2 : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨Ne.symm heq, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁),
      ← Finset.mul_prod_erase (Finset.univ.erase i₁) _ hmem2]
    simp [h, heq, hg]

private lemma chebyshev_sample_bound {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (hw0 : ∀ s, 0 ≤ w s) (hw1 : ∑ s : Ω, w s = 1) (E : Ω → Bool) {k : ℕ} (hk : 0 < k)
    {ε : ℝ} (hε : 0 < ε) (hkε : 2 ≤ (k : ℝ) * ε ^ 2) :
    (1 / 2 : ℝ) ≤ ∑ y : Fin k → Ω,
      if |(k : ℝ)⁻¹ * (∑ i : Fin k, if E (y i) then (1 : ℝ) else 0) -
          (∑ s : Ω, w s * if E s then (1 : ℝ) else 0)| ≤ ε / 2
      then ∏ i : Fin k, w (y i) else 0 := by
  classical
  let ind : Ω → ℝ := fun s ↦ if E s then 1 else 0
  let μ : ℝ := ∑ s : Ω, w s * ind s
  let g : Ω → ℝ := fun s ↦ ind s - μ
  have hg_mean : ∑ s : Ω, w s * g s = 0 := by
    simp only [g, mul_sub, Finset.sum_sub_distrib, mul_comm (w _) μ, ← Finset.mul_sum, hw1,
      mul_one]
    exact sub_self _
  have hg_sq : ∑ s : Ω, w s * (g s) ^ 2 ≤ 1 / 4 := by
    have h1 : ∀ s : Ω, w s * (g s) ^ 2 =
        w s * ind s - 2 * μ * (w s * ind s) + μ ^ 2 * w s := fun s ↦ by
      have hsq : (ind s) ^ 2 = ind s := by dsimp [ind]; split_ifs <;> norm_num
      dsimp only [g]; linear_combination (w s) * hsq
    have hexp : ∑ s : Ω, w s * (g s) ^ 2 = μ * (1 - μ) := by
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw1]; ring
    rw [hexp]; nlinarith [sq_nonneg (μ - 1 / 2)]
  have hvar : ∑ y : Fin k → Ω, (∏ i : Fin k, w (y i)) *
      ((k : ℝ)⁻¹ * (∑ i : Fin k, ind (y i)) - μ) ^ 2 ≤ (4 * (k : ℝ))⁻¹ := by
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have hdiff : ∀ y : Fin k → Ω, ((k : ℝ)⁻¹ * (∑ i : Fin k, ind (y i)) - μ) ^ 2 =
        ((k : ℝ) ^ 2)⁻¹ * ∑ i : Fin k, ∑ j : Fin k, g (y i) * g (y j) := fun y ↦ by
      have hsub : (k : ℝ)⁻¹ * (∑ i : Fin k, ind (y i)) - μ = (k : ℝ)⁻¹ * ∑ i : Fin k, g (y i) := by
        simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_sub]; field_simp [hk_ne]
      rw [hsub, mul_pow, inv_pow]; congr 1
      rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    have hsum_eq : ∑ y : Fin k → Ω, (∏ i : Fin k, w (y i)) *
        ((k : ℝ)⁻¹ * (∑ i : Fin k, ind (y i)) - μ) ^ 2 =
        ((k : ℝ) ^ 2)⁻¹ * ∑ i : Fin k, ∑ j : Fin k,
          ∑ y : Fin k → Ω, (∏ t : Fin k, w (y t)) * (g (y i) * g (y j)) := by
      simp_rw [hdiff, ← mul_assoc, mul_comm (∏ _ : Fin k, w _) (((k : ℝ) ^ 2)⁻¹), mul_assoc,
        ← Finset.mul_sum]
      congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hsum_eq]; simp_rw [prodWeight_eval_mul w hw1 g hg_mean]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    calc ((k : ℝ) ^ 2)⁻¹ * ((k : ℝ) * ∑ s : Ω, w s * (g s) ^ 2)
        ≤ ((k : ℝ) ^ 2)⁻¹ * ((k : ℝ) * (1 / 4)) := by gcongr
      _ = (4 * (k : ℝ))⁻¹ := by field_simp [hk_ne]
  let bad := Finset.univ.filter fun y : Fin k → Ω ↦
    ε / 2 < |(k : ℝ)⁻¹ * (∑ i : Fin k, ind (y i)) - μ|
  have hmarkov : (ε / 2) ^ 2 * ∑ y ∈ bad, ∏ i : Fin k, w (y i) ≤ (4 * (k : ℝ))⁻¹ := by
    rw [Finset.mul_sum]
    calc ∑ y ∈ bad, (ε / 2) ^ 2 * ∏ i : Fin k, w (y i)
        ≤ ∑ y ∈ bad, (∏ i : Fin k, w (y i)) * ((k : ℝ)⁻¹ * (∑ i : Fin k, ind (y i)) - μ) ^ 2 :=
            Finset.sum_le_sum fun y hy ↦ by
              rw [mul_comm]
              refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ ↦ hw0 (y i))
              have := (Finset.mem_filter.mp hy).2
              nlinarith [sq_abs ((k : ℝ)⁻¹ * (∑ i : Fin k, ind (y i)) - μ), hε]
      _ ≤ _ := (Finset.sum_le_univ_sum_of_nonneg fun y ↦
            mul_nonneg (Finset.prod_nonneg fun i _ ↦ hw0 (y i)) (sq_nonneg _)).trans hvar
  have hbad_le : ∑ y ∈ bad, ∏ i : Fin k, w (y i) ≤ 1 / 2 := by
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have hε_ne : ε ≠ 0 := hε.ne'
    have h1 := (le_div_iff₀' (by positivity : 0 < (ε / 2) ^ 2)).mpr hmarkov
    rw [show (4 * (k : ℝ))⁻¹ / (ε / 2) ^ 2 = ((k : ℝ) * ε ^ 2)⁻¹ by
      field_simp [hk_ne, hε_ne]; ring] at h1
    exact h1.trans ((inv_anti₀ (by norm_num) hkε).trans_eq (by norm_num))
  have htot : (∑ y : Fin k → Ω,
      if |(k : ℝ)⁻¹ * (∑ i : Fin k, ind (y i)) - μ| ≤ ε / 2 then ∏ i : Fin k, w (y i) else 0) +
      ∑ y ∈ bad, ∏ i : Fin k, w (y i) = 1 := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    have hcomb : ∀ y : Fin k → Ω,
        (if |(k : ℝ)⁻¹ * (∑ i : Fin k, ind (y i)) - μ| ≤ ε / 2 then ∏ i : Fin k, w (y i) else 0) +
        (if ε / 2 < |(k : ℝ)⁻¹ * (∑ i : Fin k, ind (y i)) - μ| then ∏ i : Fin k, w (y i) else 0) =
        ∏ i : Fin k, w (y i) := fun y ↦ by
      by_cases hle : |(k : ℝ)⁻¹ * (∑ i : Fin k, ind (y i)) - μ| ≤ ε / 2
      · simp [hle, not_lt.mpr hle]
      · simp [hle, lt_of_not_ge hle]
    simp_rw [hcomb]; rw [← Fintype.prod_sum (fun (_ : Fin k) (s : Ω) ↦ w s)]; simp [hw1]
  linarith

private lemma vc_sample_size_tail_lt_one (d : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let k := vcApproxSampleSize d ε
    2 ≤ (k : ℝ) * ε ^ 2 ∧
      4 * (2 * (k : ℝ) + 1) ^ d * Real.exp (- ((k : ℝ) * ε ^ 2 / 8)) < 1 := by
  intro k
  let A : ℝ := (d + 1 : ℝ) / ε ^ 2
  have hA1 : 1 ≤ A := (one_le_div (by positivity)).mpr
    (by have hε2 : ε ^ 2 ≤ 1 := by nlinarith
        linarith [Nat.cast_nonneg (α := ℝ) d])
  have hlog3 : (1 : ℝ) < Real.log (2 + A) :=
    (Real.lt_log_iff_exp_lt (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  have hk_ge : 256 * A * Real.log (2 + A) + 32 ≤ (k : ℝ) := by
    have hk_eq : (k : ℝ) = (Nat.ceil (256 * A * Real.log (2 + A)) : ℝ) + 32 := by
      simp [k, vcApproxSampleSize, A]
    linarith [Nat.le_ceil (256 * A * Real.log (2 + A))]
  have hkε_ge : 256 * (d + 1 : ℝ) * Real.log (2 + A) + 32 * ε ^ 2 ≤ (k : ℝ) * ε ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hk_ge (sq_nonneg ε)
    have hAε : A * ε ^ 2 = (d + 1 : ℝ) := div_mul_cancel₀ _ (ne_of_gt (sq_pos_of_pos hε0))
    nlinarith [hmul]
  refine ⟨by nlinarith [sq_nonneg ε], ?_⟩
  have hlog2_lt : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [Real.exp_one_gt_d9])
  have hlog4_lt : Real.log 4 < 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith
  have hlog32_lt : Real.log 32 < 5 := by
    rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith
  have h2k_pos : 0 < 2 * (k : ℝ) + 1 := by positivity
  have hM_pos : 0 < 32 * A := by positivity
  have hlog2k : Real.log (2 * (k : ℝ) + 1) ≤
      Real.log (32 * A) + (2 * (k : ℝ) + 1) / (32 * A) - 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos h2k_pos hM_pos)
    rw [Real.log_div h2k_pos.ne' hM_pos.ne'] at h; linarith
  have hlog32A : Real.log (32 * A) ≤ 6 * Real.log (2 + A) := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith [Real.log_le_log (by linarith) (show A ≤ 2 + A by linarith)]
  have hd_ratio : (d : ℝ) * ((2 * (k : ℝ) + 1) / (32 * A)) ≤ (k : ℝ) * ε ^ 2 / 16 + 1 / 32 := by
    have h1 : (d : ℝ) / A ≤ ε ^ 2 := by
      dsimp only [A]; rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg ε]
    have h2 : (d : ℝ) * ((2 * (k : ℝ) + 1) / (32 * A)) =
        ((d : ℝ) / A) * ((2 * (k : ℝ) + 1) / 32) := by field_simp
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (2 * (k : ℝ) + 1) / 32 by positivity)
    nlinarith [sq_nonneg ε]
  have hlog_lhs :
      Real.log (4 * (2 * (k : ℝ) + 1) ^ d * Real.exp (- ((k : ℝ) * ε ^ 2 / 8))) < 0 := by
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by norm_num) (pow_pos h2k_pos d).ne', Real.log_pow, Real.log_exp]
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hterm1 : (d : ℝ) * Real.log (2 * (k : ℝ) + 1) ≤
        (d : ℝ) * (6 * Real.log (2 + A)) + ((k : ℝ) * ε ^ 2 / 16 + 1 / 32) := by
      nlinarith [mul_le_mul_of_nonneg_left hlog2k hd0, mul_le_mul_of_nonneg_left hlog32A hd0]
    nlinarith [sq_nonneg ε]
  simpa [Real.exp_zero] using (Real.log_lt_iff_lt_exp (by positivity)).mp hlog_lhs

private lemma finite_vc_approx {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (hw0 : ∀ s, 0 ≤ w s) (hw1 : ∑ s : Ω, w s = 1)
    {m : ℕ} (E : Fin m → Ω → Bool) {d : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hvc : ∀ (x y : Fin (vcApproxSampleSize d ε) → Ω),
      0 < (∏ i, w (x i)) * (∏ i, w (y i)) →
      (Finset.univ.image fun j : Fin m ↦
        (fun i : Fin (vcApproxSampleSize d ε) ↦
          (if E j (x i) then (1 : ℝ) else 0) - (if E j (y i) then (1 : ℝ) else 0))).card ≤
      (2 * vcApproxSampleSize d ε + 1) ^ d) :
    ∃ x : Fin (vcApproxSampleSize d ε) → Ω,
      (∀ i, 0 < w (x i)) ∧
      ∀ j : Fin m,
        |(vcApproxSampleSize d ε : ℝ)⁻¹ *
            (∑ i : Fin (vcApproxSampleSize d ε), if E j (x i) then (1 : ℝ) else 0) -
          (∑ s : Ω, w s * if E j s then (1 : ℝ) else 0)| ≤ ε := by
  classical
  set k := vcApproxSampleSize d ε
  have hk : 0 < k := vcApproxSampleSize_pos d ε
  have ⟨hkε, htail_lt⟩ := vc_sample_size_tail_lt_one d hε0 hε1
  let ind : Fin m → Ω → ℝ := fun j s ↦ if E j s then 1 else 0
  let μ : Fin m → ℝ := fun j ↦ ∑ s : Ω, w s * ind j s
  let emp : Fin m → (Fin k → Ω) → ℝ := fun j x ↦ (k : ℝ)⁻¹ * ∑ i : Fin k, ind j (x i)
  let W : (Fin k → Ω) → ℝ := fun x ↦ ∏ i : Fin k, w (x i)
  have hW0 : ∀ x, 0 ≤ W x := fun x ↦ Finset.prod_nonneg fun i _ ↦ hw0 (x i)
  have hW1 : ∑ x : Fin k → Ω, W x = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin k) (s : Ω) ↦ w s)]; simp [hw1]
  let Bad := Finset.univ.filter fun x : Fin k → Ω ↦ ∃ j : Fin m, ε < |emp j x - μ j|
  let DBad := Finset.univ.filter fun p : (Fin k → Ω) × (Fin k → Ω) ↦
    ∃ j : Fin m, ε / 2 < |emp j p.1 - emp j p.2|
  have hsymm : ∑ x ∈ Bad, W x ≤ 2 * ∑ p ∈ DBad, W p.1 * W p.2 := by
    have hinner : ∀ x ∈ Bad, (1 / 2 : ℝ) * W x ≤
        ∑ y : Fin k → Ω, if (x, y) ∈ DBad then W x * W y else 0 := fun x hx ↦ by
      obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hx).2
      have hsub : (∑ y : Fin k → Ω, if |emp j y - μ j| ≤ ε / 2 then W y else 0) ≤
          ∑ y : Fin k → Ω, if (x, y) ∈ DBad then W y else 0 :=
        Finset.sum_le_sum fun y _ ↦ by
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; apply h2; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, ?_⟩
            have htri := abs_add_le (emp j x - emp j y) (emp j y - μ j)
            rw [sub_add_sub_cancel] at htri; linarith
          · exact hW0 y
          · exact le_rfl
      calc (1 / 2 : ℝ) * W x = W x * (1 / 2) := mul_comm _ _
        _ ≤ W x * ∑ y : Fin k → Ω, if (x, y) ∈ DBad then W y else 0 :=
            mul_le_mul_of_nonneg_left
              ((chebyshev_sample_bound w hw0 hw1 (E j) hk hε0 hkε).trans hsub) (hW0 x)
        _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    have hsum1 : (1 / 2 : ℝ) * ∑ x ∈ Bad, W x ≤
        ∑ x : Fin k → Ω, ∑ y : Fin k → Ω, if (x, y) ∈ DBad then W x * W y else 0 := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum hinner).trans (Finset.sum_le_univ_sum_of_nonneg fun x ↦
        Finset.sum_nonneg fun y _ ↦ by
          split_ifs <;> [exact mul_nonneg (hW0 x) (hW0 y); exact le_rfl])
    have hsum2 : (∑ x : Fin k → Ω, ∑ y : Fin k → Ω, if (x, y) ∈ DBad then W x * W y else 0) =
        ∑ p ∈ DBad, W p.1 * W p.2 := by
      rw [← Fintype.sum_prod_type', Finset.sum_filter]
      exact Finset.sum_congr rfl fun p _ ↦ by simp [DBad]
    linarith
  let swapPair (σ : Fin k → Bool) :
      ((Fin k → Ω) × (Fin k → Ω)) ≃ ((Fin k → Ω) × (Fin k → Ω)) :=
    { toFun := fun p ↦ (fun i ↦ if σ i then p.2 i else p.1 i, fun i ↦ if σ i then p.1 i else p.2 i)
      invFun := fun p ↦ (fun i ↦ if σ i then p.2 i else p.1 i, fun i ↦ if σ i then p.1 i else p.2 i)
      left_inv := fun ⟨_, _⟩ ↦ by ext i <;> dsimp <;> split_ifs <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ by ext i <;> dsimp <;> split_ifs <;> rfl }
  have hW_swap : ∀ (σ : Fin k → Bool) (p : (Fin k → Ω) × (Fin k → Ω)),
      W (swapPair σ p).1 * W (swapPair σ p).2 = W p.1 * W p.2 := fun σ _ ↦ by
    dsimp only [W, swapPair, Equiv.coe_fn_mk]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by split_ifs <;> ring
  have hemp_swap : ∀ (σ : Fin k → Bool) (j : Fin m) (p : (Fin k → Ω) × (Fin k → Ω)),
      emp j (swapPair σ p).1 - emp j (swapPair σ p).2 =
      (k : ℝ)⁻¹ * ∑ i : Fin k, boolSign (σ i) * (ind j (p.1 i) - ind j (p.2 i)) := fun σ j _ ↦ by
    dsimp only [emp, swapPair, Equiv.coe_fn_mk]
    rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [boolSign]; split_ifs <;> ring
  have hDBad_eq : ∑ p ∈ DBad, W p.1 * W p.2 =
      ∑ p : (Fin k → Ω) × (Fin k → Ω), W p.1 * W p.2 *
        (((2 : ℝ) ^ k)⁻¹ * ((Finset.univ.filter fun σ : Fin k → Bool ↦
          ∃ j : Fin m, (k : ℝ) * ε / 2 <
            |∑ i : Fin k, boolSign (σ i) * (ind j (p.1 i) - ind j (p.2 i))|).card : ℝ)) := by
    have hper_σ : ∀ σ : Fin k → Bool, ∑ p ∈ DBad, W p.1 * W p.2 =
        ∑ p : (Fin k → Ω) × (Fin k → Ω),
          if swapPair σ p ∈ DBad then W p.1 * W p.2 else 0 := fun σ ↦ by
      have h1 : ∑ p ∈ DBad, W p.1 * W p.2 =
          ∑ p : (Fin k → Ω) × (Fin k → Ω), if p ∈ DBad then W p.1 * W p.2 else 0 := by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun p _ ↦ by simp [DBad]
      rw [h1, ← Equiv.sum_comp (swapPair σ) (fun p ↦ if p ∈ DBad then W p.1 * W p.2 else 0)]
      exact Finset.sum_congr rfl fun p _ ↦ by simp [hW_swap σ p]
    have havg : ∑ p ∈ DBad, W p.1 * W p.2 =
        ((2 : ℝ) ^ k)⁻¹ * ∑ σ : Fin k → Bool, ∑ p : (Fin k → Ω) × (Fin k → Ω),
          if swapPair σ p ∈ DBad then W p.1 * W p.2 else 0 := by
      simp_rw [← hper_σ, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp [show ((2 : ℝ) ^ k) ≠ 0 by positivity]
    rw [havg, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hcond : ∀ σ : Fin k → Bool, (swapPair σ p ∈ DBad) ↔
        ∃ j : Fin m, (k : ℝ) * ε / 2 <
          |∑ i : Fin k, boolSign (σ i) * (ind j (p.1 i) - ind j (p.2 i))| := fun σ ↦ by
      simp only [DBad, Finset.mem_filter, Finset.mem_univ, true_and, hemp_swap,
        abs_mul, abs_of_pos (inv_pos.mpr hk_pos)]
      exact exists_congr fun j ↦ by
        rw [lt_inv_mul_iff₀ hk_pos]; constructor <;> intro h <;> linarith
    simp_rw [hcond, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
  have hDBad_le : ∑ p ∈ DBad, W p.1 * W p.2 ≤
      2 * (2 * (k : ℝ) + 1) ^ d * Real.exp (- ((k : ℝ) * ε ^ 2 / 8)) := by
    rw [hDBad_eq]
    have hpt : ∀ p : (Fin k → Ω) × (Fin k → Ω),
        W p.1 * W p.2 * (((2 : ℝ) ^ k)⁻¹ * ((Finset.univ.filter fun σ : Fin k → Bool ↦
          ∃ j : Fin m, (k : ℝ) * ε / 2 <
            |∑ i : Fin k, boolSign (σ i) * (ind j (p.1 i) - ind j (p.2 i))|).card : ℝ)) ≤
        W p.1 * W p.2 * (2 * (2 * (k : ℝ) + 1) ^ d * Real.exp (- ((k : ℝ) * ε ^ 2 / 8))) := by
      intro p
      by_cases hWp : W p.1 * W p.2 = 0
      · simp [hWp]
      have hWpos : 0 < W p.1 * W p.2 :=
        lt_of_le_of_ne (mul_nonneg (hW0 p.1) (hW0 p.2)) (Ne.symm hWp)
      refine mul_le_mul_of_nonneg_left ?_ hWpos.le
      let V := Finset.univ.image fun j : Fin m ↦ fun i : Fin k ↦ ind j (p.1 i) - ind j (p.2 i)
      have hsub : (Finset.univ.filter fun σ : Fin k → Bool ↦
          ∃ j : Fin m, (k : ℝ) * ε / 2 <
            |∑ i : Fin k, boolSign (σ i) * (ind j (p.1 i) - ind j (p.2 i))|) ⊆
          V.biUnion fun v ↦ Finset.univ.filter fun σ : Fin k → Bool ↦
            (k : ℝ) * ε / 2 < |∑ i : Fin k, boolSign (σ i) * v i| := fun σ hσ ↦ by
        obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hσ).2
        exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hj⟩⟩
      have hcard_le : ((Finset.univ.filter fun σ : Fin k → Bool ↦
          ∃ j : Fin m, (k : ℝ) * ε / 2 <
            |∑ i : Fin k, boolSign (σ i) * (ind j (p.1 i) - ind j (p.2 i))|).card : ℝ) ≤
          ∑ v ∈ V, ((Finset.univ.filter fun σ : Fin k → Bool ↦
            (k : ℝ) * ε / 2 < |∑ i : Fin k, boolSign (σ i) * v i|).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      calc ((2 : ℝ) ^ k)⁻¹ * _
          ≤ ∑ v ∈ V, ((2 : ℝ) ^ k)⁻¹ * ((Finset.univ.filter fun σ : Fin k → Bool ↦
              (k : ℝ) * ε / 2 < |∑ i : Fin k, boolSign (σ i) * v i|).card : ℝ) := by
            rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hcard_le (by positivity)
        _ ≤ ∑ _v ∈ V, (2 * Real.exp (- ((k : ℝ) * ε ^ 2 / 8))) :=
            Finset.sum_le_sum fun v hv ↦ by
              obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
              exact rademacher_tail_bound _
                (fun i ↦ by dsimp only [ind]; split_ifs <;> norm_num) hε0
        _ = (V.card : ℝ) * (2 * Real.exp (- ((k : ℝ) * ε ^ 2 / 8))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 * k + 1 : ℕ) ^ d : ℝ) * (2 * Real.exp (- ((k : ℝ) * ε ^ 2 / 8))) :=
            mul_le_mul_of_nonneg_right
              ((Nat.cast_le.mpr (hvc p.1 p.2 hWpos)).trans_eq (Nat.cast_pow _ d)) (by positivity)
        _ = 2 * (2 * (k : ℝ) + 1) ^ d * Real.exp (- ((k : ℝ) * ε ^ 2 / 8)) := by push_cast; ring
    calc _ ≤ (∑ p : (Fin k → Ω) × (Fin k → Ω), W p.1 * W p.2) *
            (2 * (2 * (k : ℝ) + 1) ^ d * Real.exp (- ((k : ℝ) * ε ^ 2 / 8))) := by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum fun p _ ↦ hpt p
      _ = _ := by rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, hW1, mul_one, one_mul]
  have hex : ∃ x : Fin k → Ω, x ∉ Bad ∧ 0 < W x := by
    by_contra hall; push Not at hall
    have hsum_le : ∑ x : Fin k → Ω, W x ≤ ∑ x ∈ Bad, W x := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ x ∈ Bad) W]
      have h1 : ∑ x ∈ Finset.univ.filter (fun x ↦ x ∈ Bad), W x = ∑ x ∈ Bad, W x :=
        Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl
      have h2 : ∑ x ∈ Finset.univ.filter (fun x ↦ x ∉ Bad), W x ≤ 0 :=
        Finset.sum_nonpos fun x hx ↦ hall x (Finset.mem_filter.mp hx).2
      linarith
    linarith
  obtain ⟨x, hx_notBad, hWx_pos⟩ := hex
  refine ⟨x, fun i ↦ ?_, fun j ↦ ?_⟩
  · by_contra hle
    rw [show W x = 0 from Finset.prod_eq_zero (Finset.mem_univ i)
      (le_antisymm (not_lt.mp hle) (hw0 (x i)))] at hWx_pos
    exact lt_irrefl 0 hWx_pos
  · exact not_lt.mp fun hgt ↦ hx_notBad (Finset.mem_filter.mpr ⟨Finset.mem_univ x, j, hgt⟩)

private lemma mem_finset_inf_definable {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {A : Set M} {α ι : Type*} (s : Finset ι) (f : ι → L.DefinableSet A α) (a : α → M) :
    a ∈ s.inf f ↔ ∀ i ∈ s, a ∈ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [DefinableSet.mem_top]
  | insert i s _ ih => simp [Finset.inf_insert, DefinableSet.mem_inf, ih]

private lemma mem_finset_sup_definable {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {A : Set M} {α ι : Type*} (s : Finset ι) (f : ι → L.DefinableSet A α) (a : α → M) :
    a ∈ s.sup f ↔ ∃ i ∈ s, a ∈ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty, Finset.notMem_empty, false_and, exists_false, iff_false]
    intro h
    exact (DefinableSet.mem_compl.mp (compl_top (α := L.DefinableSet A α) ▸ h)) DefinableSet.mem_top
  | insert i s _ ih => simp [Finset.sup_insert, DefinableSet.mem_sup, ih]

private lemma not_mem_bot_definable {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {A : Set M} {α : Type*} (a : α → M) : a ∉ (⊥ : L.DefinableSet A α) := fun h ↦
  (DefinableSet.mem_compl.mp (compl_top (α := L.DefinableSet A α) ▸ h)) DefinableSet.mem_top

private lemma keislerMeasure_vc_approx_general {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Nonempty M] {α : Type u₁} {β : Type u₂}
    {φ : L.Formula (α ⊕ β)} {d : ℕ} (hshat : ¬ φ.HasShatteredSetOfCard M (d + 1))
    (μ : L.KeislerMeasure (Set.univ : Set M) α) {ε : ℝ} (hε : 0 < ε)
    (P : (α → M) → Prop)
    (hP : ∀ D : L.DefinableSet (Set.univ : Set M) α, 0 < μ D → ∃ a : α → M, P a ∧ a ∈ D)
    (hClosed : IsClosed {q : (L[[(Set.univ : Set M)]].completeTheory M).CompleteType α |
      ∀ D : L.DefinableSet (Set.univ : Set M) α, DefinableSet.memCompleteType D q →
        ∃ a : α → M, P a ∧ a ∈ D}) :
    ∃ (k : ℕ) (p : Fin k → (L[[(Set.univ : Set M)]].completeTheory M).CompleteType α),
      0 < k ∧ k ≤ vcApproxSampleSize d ε ∧
      (∀ j : Fin k, ∀ D : L.DefinableSet (Set.univ : Set M) α,
        DefinableSet.memCompleteType D (p j) → ∃ a : α → M, P a ∧ a ∈ D) ∧
      ∀ b : β → M,
        |μ (DefinableSet.ofFiber φ b) -
          (k : ℝ)⁻¹ * ∑ j : Fin k, KeislerMeasure.diracType (p j) (DefinableSet.ofFiber φ b)| ≤
            ε := by
  classical
  by_cases hε1 : ε ≤ 1
  swap
  · obtain ⟨a₀, ha₀P, _⟩ := hP ⊤ (by rw [μ.map_top]; norm_num)
    refine ⟨1, fun _ ↦ (L[[(Set.univ : Set M)]].completeTheory M).typeOf a₀,
      Nat.one_pos, by unfold vcApproxSampleSize; omega,
      fun _ D hD ↦ ⟨a₀, ha₀P, (DefinableSet.memCompleteType_typeOf D a₀).mp hD⟩, fun b ↦ ?_⟩
    simp only [Nat.cast_one, inv_one, one_mul, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    have h1 := μ.apply_nonneg (DefinableSet.ofFiber φ b)
    have h2 := μ.le_one (DefinableSet.ofFiber φ b)
    have h3 := (KeislerMeasure.diracType
      ((L[[(Set.univ : Set M)]].completeTheory M).typeOf a₀)).apply_nonneg
      (DefinableSet.ofFiber φ b)
    have h4 := (KeislerMeasure.diracType
      ((L[[(Set.univ : Set M)]].completeTheory M).typeOf a₀)).le_one (DefinableSet.ofFiber φ b)
    rw [abs_le]; constructor <;> linarith
  set k := vcApproxSampleSize d ε
  have hk : 0 < k := vcApproxSampleSize_pos d ε
  let X := Fin k → (L[[(Set.univ : Set M)]].completeTheory M).CompleteType α
  let C : Set X := {p : X | ∀ j : Fin k, ∀ D : L.DefinableSet (Set.univ : Set M) α,
    DefinableSet.memCompleteType D (p j) → ∃ a : α → M, P a ∧ a ∈ D}
  have hC_closed : IsClosed C := by
    have hCeq : C = ⋂ j : Fin k, (fun p : X ↦ p j) ⁻¹'
        {q | ∀ D : L.DefinableSet (Set.univ : Set M) α, DefinableSet.memCompleteType D q →
          ∃ a : α → M, P a ∧ a ∈ D} := by ext p; simp [C]
    rw [hCeq]; exact isClosed_iInter fun j ↦ hClosed.preimage (continuous_apply j)
  let K : (β → M) → Set X := fun b ↦
    {p : X | |μ (DefinableSet.ofFiber φ b) -
      (k : ℝ)⁻¹ * ∑ j : Fin k, KeislerMeasure.diracType (p j) (DefinableSet.ofFiber φ b)| ≤ ε}
  have hK_closed : ∀ b : β → M, IsClosed (K b) := fun b ↦ by
    let D := DefinableSet.ofFiber φ b
    have hfun : (fun p : X ↦ |μ D - (k : ℝ)⁻¹ * ∑ j : Fin k, KeislerMeasure.diracType (p j) D|) =
        fun p : X ↦ |μ D - (k : ℝ)⁻¹ * ∑ j : Fin k, KeislerMeasure.clopenIndicator D (p j)| :=
      funext fun p ↦ by simp [KeislerMeasure.diracType_apply, KeislerMeasure.clopenIndicator_apply]
    have hcont : Continuous fun p : X ↦
        |μ D - (k : ℝ)⁻¹ * ∑ j : Fin k, KeislerMeasure.diracType (p j) D| := by
      rw [hfun]
      have hsum : ∀ s : Finset (Fin k), Continuous fun p : X ↦
          ∑ j ∈ s, KeislerMeasure.clopenIndicator D (p j) := fun s ↦ by
        classical
        refine Finset.induction_on s continuous_const fun j s hjs ih ↦ ?_
        have heq : (fun p : X ↦ ∑ i ∈ insert j s, KeislerMeasure.clopenIndicator D (p i)) =
            fun p ↦ KeislerMeasure.clopenIndicator D (p j) +
              ∑ i ∈ s, KeislerMeasure.clopenIndicator D (p i) :=
          funext fun _ ↦ Finset.sum_insert hjs
        rw [heq]
        exact ((KeislerMeasure.clopenIndicator D).continuous.comp (continuous_apply j)).add ih
      exact (continuous_const.sub (continuous_const.mul (hsum Finset.univ))).abs
    exact isClosed_le hcont continuous_const
  let Fam : Set (Set X) := insert C (Set.range K)
  have hFam_closed : ∀ t ∈ Fam, IsClosed t := by
    rintro t (rfl | ⟨b, rfl⟩)
    · exact hC_closed
    · exact hK_closed b
  have hFIP : ∀ t ⊆ Fam, t.Finite → (⋂₀ t).Nonempty := by
    intro t htFam htFin
    let t' := htFin.toFinset.filter (· ≠ C)
    let pickB : {S : Set X // S ∈ t'} → β → M := fun S ↦
      ((htFam (htFin.mem_toFinset.mp (Finset.mem_filter.mp S.2).1)).resolve_left
        (Finset.mem_filter.mp S.2).2).choose
    let B₀ : Finset (β → M) := Finset.univ.image pickB
    have hB₀ : ∀ S ∈ t, S = C ∨ ∃ b ∈ B₀, S = K b := fun S hSt ↦ by
      by_cases hSC : S = C
      · exact Or.inl hSC
      · refine Or.inr ⟨pickB ⟨S, Finset.mem_filter.mpr ⟨htFin.mem_toFinset.mpr hSt, hSC⟩⟩,
          Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
        exact ((htFam hSt).resolve_left hSC).choose_spec.symm
    let m := B₀.card
    let eB : Fin m ≃ B₀ := (Fintype.equivFinOfCardEq (by simp [m])).symm
    let Ω := Fin m → Bool
    let atom : Ω → L.DefinableSet (Set.univ : Set M) α := fun σ ↦ Finset.univ.inf fun j : Fin m ↦
      if σ j then DefinableSet.ofFiber φ (eB j).1 else (DefinableSet.ofFiber φ (eB j).1)ᶜ
    have hmem_atom : ∀ (σ : Ω) (a : α → M),
        a ∈ atom σ ↔ ∀ j : Fin m, (a ∈ DefinableSet.ofFiber φ (eB j).1) ↔ σ j = true :=
      fun σ a ↦ by
        rw [mem_finset_inf_definable]; simp only [Finset.mem_univ, forall_true_left]
        exact forall_congr' fun j ↦ by cases hσ : σ j <;> simp [DefinableSet.mem_compl]
    have hdisj : Pairwise (Function.onFun Disjoint atom) := fun σ₁ σ₂ hne ↦ by
      rw [Function.onFun, disjoint_iff]
      refine DefinableSet.ext fun a ↦
        ⟨fun h ↦ False.elim ?_, fun h ↦ False.elim (not_mem_bot_definable a h)⟩
      obtain ⟨h1, h2⟩ := DefinableSet.mem_inf.mp h; apply hne; funext j
      have hm1 := (hmem_atom σ₁ a).mp h1 j; have hm2 := (hmem_atom σ₂ a).mp h2 j
      cases hσ1 : σ₁ j <;> cases hσ2 : σ₂ j <;> simp_all
    have hsup_top : Finset.univ.sup atom = ⊤ := DefinableSet.ext fun a ↦ by
      rw [mem_finset_sup_definable]
      exact ⟨fun _ ↦ DefinableSet.mem_top, fun _ ↦
        ⟨fun j ↦ decide (a ∈ DefinableSet.ofFiber φ (eB j).1), Finset.mem_univ _,
          (hmem_atom _ a).mpr fun j ↦ by simp⟩⟩
    have hfiber_sup : ∀ j : Fin m, DefinableSet.ofFiber φ (eB j).1 =
        (Finset.univ.filter fun σ : Ω ↦ σ j = true).sup atom := fun j ↦
      DefinableSet.ext fun a ↦ by
        rw [mem_finset_sup_definable]
        refine ⟨fun ha ↦ ⟨fun i ↦ decide (a ∈ DefinableSet.ofFiber φ (eB i).1),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true ha⟩,
          (hmem_atom _ a).mpr fun i ↦ by simp⟩,
          fun ⟨σ, hσ, ha⟩ ↦ ((hmem_atom σ a).mp ha j).mpr (Finset.mem_filter.mp hσ).2⟩
    let w : Ω → ℝ := fun σ ↦ μ (atom σ)
    have hw0 : ∀ σ, 0 ≤ w σ := fun σ ↦ μ.apply_nonneg (atom σ)
    have hw1 : ∑ σ : Ω, w σ = 1 := by
      have h1 := KeislerMeasure.map_finset_sup_disjoint' μ Finset.univ atom
        (fun _ _ _ _ hne ↦ hdisj hne)
      rw [hsup_top, μ.map_top] at h1; exact h1.symm
    have hμ_eq : ∀ j : Fin m, μ (DefinableSet.ofFiber φ (eB j).1) =
        ∑ σ : Ω, w σ * if σ j then (1 : ℝ) else 0 := fun j ↦ by
      rw [hfiber_sup j,
        KeislerMeasure.map_finset_sup_disjoint' μ _ atom (fun _ _ _ _ hne ↦ hdisj hne),
        Finset.sum_filter]
      exact Finset.sum_congr rfl fun σ _ ↦ by cases σ j <;> simp [w]
    let wit : Ω → α → M := fun σ ↦
      if hσ : 0 < w σ then (hP (atom σ) hσ).choose else fun _ ↦ Classical.arbitrary M
    have hwit_mem : ∀ {σ : Ω}, 0 < w σ → P (wit σ) ∧ wit σ ∈ atom σ := fun {σ} hσ ↦ by
      simp only [wit, hσ, ↓reduceDIte]; exact (hP (atom σ) hσ).choose_spec
    have hvc : ∀ (x y : Fin k → Ω), 0 < (∏ i, w (x i)) * (∏ i, w (y i)) →
        (Finset.univ.image fun j : Fin m ↦ (fun i : Fin k ↦
          (if x i j then (1 : ℝ) else 0) - (if y i j then (1 : ℝ) else 0))).card ≤
        (2 * k + 1) ^ d := by
      intro x y hpos
      have hw_pos : ∀ (z : Fin k → Ω), 0 < ∏ t, w (z t) → ∀ i, 0 < w (z i) := fun z hz i ↦ by
        by_contra hle
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (le_antisymm (not_lt.mp hle) (hw0 _))] at hz
        exact lt_irrefl 0 hz
      have hx_pos := hw_pos x (pos_of_mul_pos_left hpos (Finset.prod_nonneg fun i _ ↦ hw0 (y i)))
      have hy_pos := hw_pos y (pos_of_mul_pos_right hpos (Finset.prod_nonneg fun i _ ↦ hw0 (x i)))
      let Sfin := (Finset.univ.image fun i : Fin k ↦ wit (x i)) ∪
        (Finset.univ.image fun i : Fin k ↦ wit (y i))
      have hS_ncard : (Sfin : Set (α → M)).ncard ≤ 2 * k := by
        rw [Set.ncard_coe_finset]
        exact (Finset.card_union_le _ _).trans ((Nat.add_le_add Finset.card_image_le
          Finset.card_image_le).trans_eq (by simp [two_mul]))
      have htr_fin := φ.finite_traceFamily Sfin.finite_toSet
      have htr_card : htr_fin.toFinset.card ≤ (2 * k + 1) ^ d := by
        rw [← Set.ncard_eq_toFinset_card _ htr_fin]
        exact ((φ.ncard_traceFamily_le_sum_choose (Nat.succ_pos d) hshat Sfin.finite_toSet).trans
          (sum_choose_le_succ_pow _ d)).trans
          (Nat.pow_le_pow_left (Nat.add_le_add_right hS_ncard 1) d)
      let g : Set (α → M) → (Fin k → ℝ) := fun T i ↦
        (if wit (x i) ∈ T then (1 : ℝ) else 0) - (if wit (y i) ∈ T then (1 : ℝ) else 0)
      have hsub_img : (Finset.univ.image fun j : Fin m ↦ (fun i : Fin k ↦
          (if x i j then (1 : ℝ) else 0) - (if y i j then (1 : ℝ) else 0))) ⊆
          htr_fin.toFinset.image g := fun v hv ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
        refine Finset.mem_image.mpr
          ⟨(Sfin : Set (α → M)) ∩ φ.fiber M (eB j).1, htr_fin.mem_toFinset.mpr ⟨(eB j).1, rfl⟩,
            funext fun i ↦ ?_⟩
        have hxi : wit (x i) ∈ (Sfin : Set (α → M)) := Finset.mem_coe.mpr
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
        have hyi : wit (y i) ∈ (Sfin : Set (α → M)) := Finset.mem_coe.mpr
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
        have hx_iff : wit (x i) ∈ (Sfin : Set (α → M)) ∩ φ.fiber M (eB j).1 ↔ x i j = true := by
          rw [Set.mem_inter_iff, and_iff_right hxi]
          simpa [DefinableSet.mem_ofFiber_iff, Formula.mem_fiber_iff] using
            (hmem_atom (x i) (wit (x i))).mp (hwit_mem (hx_pos i)).2 j
        have hy_iff : wit (y i) ∈ (Sfin : Set (α → M)) ∩ φ.fiber M (eB j).1 ↔ y i j = true := by
          rw [Set.mem_inter_iff, and_iff_right hyi]
          simpa [DefinableSet.mem_ofFiber_iff, Formula.mem_fiber_iff] using
            (hmem_atom (y i) (wit (y i))).mp (hwit_mem (hy_pos i)).2 j
        dsimp only [g]; simp only [hx_iff, hy_iff]
      exact ((Finset.card_le_card hsub_img).trans Finset.card_image_le).trans htr_card
    obtain ⟨x, hx_pos, hx_approx⟩ := finite_vc_approx w hw0 hw1 (fun j σ ↦ σ j) hε hε1 hvc
    let p : X := fun i ↦ (L[[(Set.univ : Set M)]].completeTheory M).typeOf (wit (x i))
    refine ⟨p, Set.mem_sInter.mpr fun S hSt ↦ ?_⟩
    rcases hB₀ S hSt with rfl | ⟨b, hbB0, rfl⟩
    · exact fun i D hD ↦ ⟨wit (x i), (hwit_mem (hx_pos i)).1,
        (DefinableSet.memCompleteType_typeOf D (wit (x i))).mp hD⟩
    · let j : Fin m := eB.symm ⟨b, hbB0⟩
      change |μ (DefinableSet.ofFiber φ b) -
        (k : ℝ)⁻¹ * ∑ i : Fin k, KeislerMeasure.diracType (p i) (DefinableSet.ofFiber φ b)| ≤ ε
      rw [show b = (eB j).1 by simp [j], hμ_eq j]
      have hdirac : ∀ i : Fin k,
          KeislerMeasure.diracType (p i) (DefinableSet.ofFiber φ (eB j).1) =
          if x i j then (1 : ℝ) else 0 := fun i ↦ by
        rw [KeislerMeasure.diracType_apply, DefinableSet.memCompleteType_typeOf]
        have hiff := (hmem_atom (x i) (wit (x i))).mp (hwit_mem (hx_pos i)).2 j
        cases hval : x i j <;> simp [hiff, hval]
      simp_rw [hdirac]; rw [abs_sub_comm]; exact hx_approx j
  obtain ⟨p, hp⟩ := CompactSpace.nonempty_sInter hFam_closed hFIP
  exact ⟨k, p, hk, le_rfl, Set.mem_sInter.mp hp C (Set.mem_insert C _),
    fun b ↦ Set.mem_sInter.mp hp (K b) (Set.mem_insert_of_mem C ⟨b, rfl⟩)⟩

private lemma isClosed_witnessed_types {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [Nonempty M] {α : Type u₁} (P : (α → M) → Prop) :
    IsClosed {q : (L[[(Set.univ : Set M)]].completeTheory M).CompleteType α |
      ∀ D : L.DefinableSet (Set.univ : Set M) α, DefinableSet.memCompleteType D q →
        ∃ a : α → M, P a ∧ a ∈ D} := by
  have heq : {q : (L[[(Set.univ : Set M)]].completeTheory M).CompleteType α |
      ∀ D : L.DefinableSet (Set.univ : Set M) α, DefinableSet.memCompleteType D q →
        ∃ a : α → M, P a ∧ a ∈ D} =
      ⋂ (D : L.DefinableSet (Set.univ : Set M) α) (_ : ¬ ∃ a : α → M, P a ∧ a ∈ D),
        (DefinableSet.typeSet D)ᶜ := by
    ext q; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff,
      DefinableSet.mem_typeSet_iff]
    exact ⟨fun h D hno hmem ↦ hno (h D hmem),
      fun h D hmem ↦ by by_contra hno; exact h D hno hmem⟩
  rw [heq]
  exact isClosed_iInter fun D ↦ isClosed_iInter fun _ ↦
    (DefinableSet.isOpen_typeSet D).isClosed_compl

/-- **Vapnik–Chervonenkis Uniform Approximation Theorem for NIP Keisler Measures**: for any
`NIP` formula `φ(x; y)` (`¬ φ.HasShatteredSetOfCard M (d + 1)`), any global Keisler measure `μ`,
and any `ε > 0`, there exist `0 < k ≤ vcApproxSampleSize d ε` and complete types
`p : Fin k → S_α(M)` whose empirical average approximates `μ` within `ε` uniformly over all
fibers `φ(x; b)`. -/
theorem nipKeislerMeasure_uniformLaw_finiteApprox {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Nonempty M] {α : Type u₁} {β : Type u₂}
    {φ : L.Formula (α ⊕ β)} {d : ℕ} (hshat : ¬ φ.HasShatteredSetOfCard M (d + 1))
    (μ : L.KeislerMeasure (Set.univ : Set M) α) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (p : Fin k → (L[[(Set.univ : Set M)]].completeTheory M).CompleteType α),
      0 < k ∧ k ≤ vcApproxSampleSize d ε ∧
      ∀ b : β → M, |μ (DefinableSet.ofFiber φ b) -
        (k : ℝ)⁻¹ * ∑ j : Fin k, KeislerMeasure.diracType (p j) (DefinableSet.ofFiber φ b)| ≤
          ε := by
  have hP : ∀ D : L.DefinableSet (Set.univ : Set M) α, 0 < μ D → ∃ a : α → M, True ∧ a ∈ D := by
    intro D hDpos; by_contra hnone; push Not at hnone
    have hbot : D = ⊥ := DefinableSet.ext fun a ↦
      ⟨fun ha ↦ False.elim (hnone a trivial ha), fun ha ↦ False.elim (not_mem_bot_definable a ha)⟩
    rw [hbot, μ.map_bot] at hDpos; exact lt_irrefl 0 hDpos
  obtain ⟨k, p, hk, hkle, _, happrox⟩ :=
    keislerMeasure_vc_approx_general hshat μ hε (fun _ ↦ True) hP
      (isClosed_witnessed_types (L := L) (M := M) (fun _ ↦ True))
  exact ⟨k, p, hk, hkle, happrox⟩

/-- **Coheir Uniform Approximation for Finitely Satisfiable NIP Keisler Measures**: if `μ` is
finitely satisfiable in `A ⊆ M`, then every approximating type `p j` in the VC uniform
`ε`-approximation can additionally be chosen to be a global coheir over `A`, so the empirical
average is finitely satisfiable in `A` and `A`-invariant. -/
theorem coheirKeislerMeasure_uniformLaw_finiteApprox {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Nonempty M] {A : Set M} {α : Type u₁} {β : Type u₂}
    {φ : L.Formula (α ⊕ β)} {d : ℕ} (hshat : ¬ φ.HasShatteredSetOfCard M (d + 1))
    {μ : L.KeislerMeasure (Set.univ : Set M) α} (hfs : KeislerMeasure.IsFinitelySatisfiableIn μ A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (p : Fin k → (L[[(Set.univ : Set M)]].completeTheory M).CompleteType α),
      0 < k ∧ k ≤ vcApproxSampleSize d ε ∧
      (∀ j : Fin k, (toGlobalCompleteType (p j)).IsCoheirOver A) ∧
      ∀ b : β → M, |μ (DefinableSet.ofFiber φ b) -
        (k : ℝ)⁻¹ * ∑ j : Fin k, KeislerMeasure.diracType (p j) (DefinableSet.ofFiber φ b)| ≤
          ε := by
  obtain ⟨k, p, hk, hkle, hpP, happrox⟩ :=
    keislerMeasure_vc_approx_general hshat μ hε (fun a ↦ ∀ i, a i ∈ A)
      (KeislerMeasure.isFinitelySatisfiableIn_iff.mp hfs)
      (isClosed_witnessed_types (L := L) (M := M) (fun a ↦ ∀ i, a i ∈ A))
  refine ⟨k, p, hk, hkle, fun j ↦ ?_, happrox⟩
  rw [isCoheirOver_toGlobalCompleteType_iff, KeislerMeasure.isFinitelySatisfiableIn_iff]
  intro D hDpos
  have hDmem : DefinableSet.memCompleteType D (p j) := by
    by_contra hnm; rw [KeislerMeasure.diracType_apply_of_notMem hnm] at hDpos
    exact lt_irrefl 0 hDpos
  exact hpP j D hDmem

end VCApprox

/-! ### 3. Finite VC Transversal Lemma -/

section VCTransversal

private lemma trace_diff_card_le_of_not_shatters {Ω Γ : Type*} [Fintype Γ]
    (Q : Γ → Ω → Prop) [DecidableRel Q] {d k : ℕ}
    (hno : ∀ S : Finset Ω, S.card = d + 1 →
      ∃ U ⊆ S, ∀ g : Γ, S.filter (fun ω ↦ Q g ω) ≠ U)
    (x y : Fin k → Ω) :
    (Finset.univ.image fun g : Γ ↦
      (fun i : Fin k ↦
        (if Q g (x i) then (1 : ℝ) else 0) - (if Q g (y i) then (1 : ℝ) else 0))).card ≤
      (2 * k + 1) ^ d := by
  classical
  let Sfin : Finset Ω := Finset.univ.image x ∪ Finset.univ.image y
  have hS_card : Sfin.card ≤ 2 * k :=
    (Finset.card_union_le _ _).trans ((Nat.add_le_add Finset.card_image_le
      Finset.card_image_le).trans_eq (by simp [two_mul]))
  let 𝒜 : Finset (Finset ↥Sfin) :=
    Finset.univ.image fun g : Γ ↦ Finset.univ.filter fun ω : ↥Sfin ↦ Q g ω.1
  have h𝒜_vc : 𝒜.vcDim ≤ d := by
    by_contra hlt
    have hge : d + 1 ≤ 𝒜.shatterer.sup Finset.card := by
      change ¬ (𝒜.shatterer.sup Finset.card ≤ d) at hlt; omega
    obtain ⟨s, hs_mem, hs_card⟩ := (Finset.le_sup_iff (Nat.succ_pos d)).mp hge
    obtain ⟨s', hs'_sub, hs'_card⟩ := Finset.exists_subset_card_eq hs_card
    have hs'_shat : 𝒜.Shatters s' := (Finset.mem_shatterer.mp hs_mem).mono_right hs'_sub
    let S : Finset Ω := s'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hS_eq : S.card = d + 1 := by simp [S, hs'_card]
    obtain ⟨U, hUS, hU_no⟩ := hno S hS_eq
    let t : Finset ↥Sfin := s'.filter fun ω : ↥Sfin ↦ ω.1 ∈ U
    obtain ⟨T, hT𝒜, hst⟩ := hs'_shat (show t ⊆ s' from Finset.filter_subset _ _)
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hT𝒜
    refine hU_no g (Finset.ext fun ω ↦ ?_)
    simp only [Finset.mem_filter, S, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨ω', hω's', rfl⟩, hQ⟩
      have hmem : ω' ∈ s' ∩ Finset.univ.filter (fun ω : ↥Sfin ↦ Q g ω.1) :=
        Finset.mem_inter.mpr ⟨hω's', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ⟩⟩
      rw [hst] at hmem
      exact (Finset.mem_filter.mp hmem).2
    · intro hωU
      obtain ⟨ω', hω's', rfl⟩ : ∃ ω' ∈ s', ω'.1 = ω := by
        have := hUS hωU
        simpa [S] using this
      refine ⟨⟨ω', hω's', rfl⟩, ?_⟩
      have hmem : ω' ∈ t := Finset.mem_filter.mpr ⟨hω's', hωU⟩
      rw [← hst] at hmem
      exact (Finset.mem_filter.mp (Finset.mem_inter.mp hmem).2).2
  have h𝒜_card : 𝒜.card ≤ (2 * k + 1) ^ d := by
    have h1 : 𝒜.card ≤ ∑ i ∈ Finset.Iic 𝒜.vcDim, (Fintype.card ↥Sfin).choose i :=
      (Finset.card_le_card_shatterer 𝒜).trans Finset.card_shatterer_le_sum_vcDim
    have h2 : ∑ i ∈ Finset.Iic 𝒜.vcDim, (Fintype.card ↥Sfin).choose i ≤
        ∑ i ∈ Finset.range (d + 1), Sfin.card.choose i := by
      rw [Fintype.card_coe, show Finset.range (d + 1) = Finset.Iic d from by
        ext i; simp only [Finset.mem_range, Finset.mem_Iic]; omega]
      exact Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr h𝒜_vc)
    exact h1.trans (h2.trans ((sum_choose_le_succ_pow Sfin.card d).trans
      (Nat.pow_le_pow_left (Nat.add_le_add_right hS_card 1) d)))
  let Φ : Finset ↥Sfin → (Fin k → ℝ) := fun T i ↦
    (if (⟨x i, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩ :
      ↥Sfin) ∈ T then (1 : ℝ) else 0) -
    (if (⟨y i, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩ :
      ↥Sfin) ∈ T then (1 : ℝ) else 0)
  have hsub_img : (Finset.univ.image fun g : Γ ↦
      (fun i : Fin k ↦
        (if Q g (x i) then (1 : ℝ) else 0) - (if Q g (y i) then (1 : ℝ) else 0))) ⊆
      𝒜.image Φ := fun v hv ↦ by
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hv
    refine Finset.mem_image.mpr
      ⟨Finset.univ.filter (fun ω : ↥Sfin ↦ Q g ω.1),
        Finset.mem_image_of_mem _ (Finset.mem_univ g), funext fun i ↦ ?_⟩
    by_cases h1 : Q g (x i) <;> by_cases h2 : Q g (y i) <;> simp [Φ, h1, h2]
  exact ((Finset.card_le_card hsub_img).trans Finset.card_image_le).trans h𝒜_card

private lemma vc_approx_relation {Ω Γ : Type*} [Fintype Ω] [Finite Γ]
    (Q : Γ → Ω → Prop) [DecidableRel Q] (w : Ω → ℝ)
    (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω : Ω, w ω = 1)
    {d : ℕ} (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hno : ∀ S : Finset Ω, S.card = d + 1 →
      ∃ U ⊆ S, ∀ g : Γ, S.filter (fun ω ↦ Q g ω) ≠ U) :
    ∃ f : Fin (vcApproxSampleSize d ε) → Ω, ∀ g : Γ,
      |(vcApproxSampleSize d ε : ℝ)⁻¹ *
          (∑ i : Fin (vcApproxSampleSize d ε), if Q g (f i) then (1 : ℝ) else 0) -
        (∑ ω : Ω, w ω * if Q g ω then (1 : ℝ) else 0)| ≤ ε := by
  let _ : Fintype Γ := Fintype.ofFinite Γ
  let m := Fintype.card Γ
  let e : Fin m ≃ Γ := (Fintype.equivFin Γ).symm
  let E : Fin m → Ω → Bool := fun j ω ↦ decide (Q (e j) ω)
  have hvc : ∀ (x y : Fin (vcApproxSampleSize d ε) → Ω),
      0 < (∏ i, w (x i)) * (∏ i, w (y i)) →
      (Finset.univ.image fun j : Fin m ↦
        (fun i : Fin (vcApproxSampleSize d ε) ↦
          (if E j (x i) then (1 : ℝ) else 0) - (if E j (y i) then (1 : ℝ) else 0))).card ≤
      (2 * vcApproxSampleSize d ε + 1) ^ d := fun x y _ ↦ by
    have hsub : (Finset.univ.image fun j : Fin m ↦
        (fun i : Fin (vcApproxSampleSize d ε) ↦
          (if E j (x i) then (1 : ℝ) else 0) - (if E j (y i) then (1 : ℝ) else 0))) ⊆
        (Finset.univ.image fun g : Γ ↦
          (fun i : Fin (vcApproxSampleSize d ε) ↦
            (if Q g (x i) then (1 : ℝ) else 0) - (if Q g (y i) then (1 : ℝ) else 0))) := by
      intro v hv
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
      refine Finset.mem_image.mpr ⟨e j, Finset.mem_univ _, funext fun i ↦ ?_⟩
      simp [E]
    exact (Finset.card_le_card hsub).trans (trace_diff_card_le_of_not_shatters Q hno x y)
  obtain ⟨f, _, hf⟩ := finite_vc_approx w hw0 hw1 E hε0 hε1 hvc
  refine ⟨f, fun g ↦ ?_⟩
  simpa [E] using hf (e.symm g)

/-- **Finite VC Transversal Lemma**: for a finite nonempty type `X`, a finite type `B`, and a binary
relation `R : X → B → Prop` whose primal family `{ {x | R x b} | b : B }` shatters no `(d' + 1)`-set
and whose dual family `{ {b | R x b} | x : X }` shatters no `(d + 1)`-set, if every
`vcApproxSampleSize d (1 / 4)` elements of `B` have a common witness `x : X`, then there exist
`vcApproxSampleSize d' (1 / 8)` elements of `X` hitting every `b : B`. -/
theorem finite_vc_transversal_of_k_intersection {X B : Type*} [Finite X] [Finite B]
    [Nonempty X] (R : X → B → Prop) [DecidableRel R]
    {d d' : ℕ}
    (hdual : ∀ S : Finset B, S.card = d + 1 →
      ∃ U ⊆ S, ∀ x : X, S.filter (fun b ↦ R x b) ≠ U)
    (hprimal : ∀ S : Finset X, S.card = d' + 1 →
      ∃ U ⊆ S, ∀ b : B, S.filter (fun x ↦ R x b) ≠ U)
    (hinter : ∀ f : Fin (vcApproxSampleSize d (1 / 4)) → B,
      ∃ x : X, ∀ j, R x (f j)) :
    ∃ g : Fin (vcApproxSampleSize d' (1 / 8)) → X,
      ∀ b : B, ∃ i, R (g i) b := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype B := Fintype.ofFinite B
  let v : X → (B → ℝ) := fun x b ↦ if R x b then 1 else 0
  let C : Set (B → ℝ) := convexHull ℝ (Set.range v)
  let D : Set (B → ℝ) := {f : B → ℝ | ∀ b : B, (1 / 4 : ℝ) ≤ f b}
  have hC_conv : Convex ℝ C := convex_convexHull ℝ (Set.range v)
  have hC_comp : IsCompact C := (Set.finite_range v).isCompact_convexHull (𝕜 := ℝ)
  have hD_conv : Convex ℝ D := by
    intro f hf g hg a b ha hb hab x
    have h1 : (1 / 4 : ℝ) ≤ f x := hf x
    have h2 : (1 / 4 : ℝ) ≤ g x := hg x
    change (1 / 4 : ℝ) ≤ a * f x + b * g x
    nlinarith
  have hD_closed : IsClosed D := by
    have hDeq : D = ⋂ b : B, (fun f : B → ℝ ↦ f b) ⁻¹' Set.Ici (1 / 4 : ℝ) := by
      ext f; simp [D]
    rw [hDeq]
    exact isClosed_iInter fun b ↦ isClosed_Ici.preimage (continuous_apply b)
  have hmeet : (C ∩ D).Nonempty := by
    by_contra hnot
    have hdisj : Disjoint C D := Set.disjoint_iff.mpr fun _ hx ↦ hnot ⟨_, hx⟩
    obtain ⟨ℓ, u, c, hC_lt, huc, hD_gt⟩ :=
      geometric_hahn_banach_compact_closed hC_conv hC_comp hD_conv hD_closed hdisj
    let w : B → ℝ := fun b ↦ ℓ (Pi.single b (1 : ℝ))
    let f₀ : B → ℝ := fun _ ↦ (1 / 4 : ℝ)
    have hf₀_mem : f₀ ∈ D := fun _ ↦ le_rfl
    have hw_nonneg : ∀ b : B, 0 ≤ w b := by
      intro b
      by_contra hb_neg
      push Not at hb_neg
      let t : ℝ := (|ℓ f₀ - c| + 1) / (-w b)
      have ht_nonneg : 0 ≤ t := div_nonneg (by positivity) (neg_pos.mpr hb_neg).le
      have hmem : f₀ + t • Pi.single b (1 : ℝ) ∈ D := fun b' ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, f₀]
        split_ifs <;> linarith
      have hlt := hD_gt _ hmem
      rw [map_add, map_smul, smul_eq_mul] at hlt
      have htw : t * w b = -(|ℓ f₀ - c| + 1) := by
        dsimp only [t]
        have hne : w b ≠ 0 := hb_neg.ne
        field_simp [hne]
      linarith [le_abs_self (ℓ f₀ - c)]
    have hℓ_eval : ∀ g : B → ℝ, ℓ g = ∑ b : B, g b * w b := fun g ↦ by
      have hg_eq : g = ∑ b : B, g b • Pi.single b (1 : ℝ) := funext fun b' ↦ by
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hg_eq]
      rw [map_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by rw [map_smul, smul_eq_mul]
    have hvx_nonneg : ∀ x : X, 0 ≤ ℓ (v x) := fun x ↦ by
      rw [hℓ_eval]
      exact Finset.sum_nonneg fun b _ ↦
        mul_nonneg (by dsimp [v]; split_ifs <;> norm_num) (hw_nonneg b)
    have hvx_mem : ∀ x : X, v x ∈ C := fun x ↦ subset_convexHull ℝ (Set.range v) ⟨x, rfl⟩
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have hc_pos : 0 < c := (hvx_nonneg x₀).trans_lt ((hC_lt _ (hvx_mem x₀)).trans huc)
    have hf₀_eval : ℓ f₀ = (1 / 4 : ℝ) * ∑ b : B, w b := by
      rw [hℓ_eval, Finset.mul_sum]
    have hcf₀ : c < (1 / 4 : ℝ) * ∑ b : B, w b := hf₀_eval ▸ hD_gt f₀ hf₀_mem
    have hw_sum_pos : 0 < ∑ b : B, w b := by linarith
    let ν : B → ℝ := fun b ↦ w b / ∑ b' : B, w b'
    have hν0 : ∀ b : B, 0 ≤ ν b := fun b ↦ div_nonneg (hw_nonneg b) hw_sum_pos.le
    have hν1 : ∑ b : B, ν b = 1 := by rw [← Finset.sum_div, div_self hw_sum_pos.ne']
    have hν_lt : ∀ x : X, ∑ b : B, ν b * (if R x b then (1 : ℝ) else 0) < 1 / 4 := fun x ↦ by
      have hsum : ∑ b : B, ν b * (if R x b then (1 : ℝ) else 0) = ℓ (v x) / ∑ b' : B, w b' := by
        rw [hℓ_eval, Finset.sum_div]
        exact Finset.sum_congr rfl fun b _ ↦ by dsimp [ν, v]; ring
      rw [hsum, div_lt_iff₀ hw_sum_pos]
      exact ((hC_lt _ (hvx_mem x)).trans huc).trans hcf₀
    obtain ⟨f, hf⟩ :=
      vc_approx_relation R ν hν0 hν1 (1 / 4) (by norm_num) (by norm_num) hdual
    obtain ⟨x, hx⟩ := hinter f
    have hfx := hf x
    have hk_pos : (0 : ℝ) < (vcApproxSampleSize d (1 / 4) : ℝ) :=
      Nat.cast_pos.mpr (vcApproxSampleSize_pos d (1 / 4))
    have hcard_eq : (vcApproxSampleSize d (1 / 4) : ℝ)⁻¹ *
        (∑ j : Fin (vcApproxSampleSize d (1 / 4)), if R x (f j) then (1 : ℝ) else 0) = 1 := by
      have h1 : ∀ j : Fin (vcApproxSampleSize d (1 / 4)),
          (if R x (f j) then (1 : ℝ) else 0) = 1 := fun j ↦ by simp [hx j]
      simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ hk_pos.ne'
    rw [hcard_eq] at hfx
    have hlt := hν_lt x
    rw [abs_le] at hfx
    linarith
  obtain ⟨u, huC, huD⟩ := hmeet
  obtain ⟨ι, _, w, z, hw0, hw1, hz, hsum_u⟩ := mem_convexHull_iff_exists_fintype.mp huC
  have hz' : ∀ i : ι, ∃ x : X, v x = z i := fun i ↦ hz i
  choose pick hpick using hz'
  let μ : X → ℝ := fun x ↦ ∑ i : ι, if pick i = x then w i else 0
  have hμ0 : ∀ x : X, 0 ≤ μ x := fun x ↦
    Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact hw0 i; exact le_rfl]
  have hμ1 : ∑ x : X, μ x = 1 := by
    calc ∑ x : X, μ x
        = ∑ x : X, ∑ i : ι, (if pick i = x then w i else 0) := rfl
      _ = ∑ i : ι, ∑ x : X, (if pick i = x then w i else 0) := Finset.sum_comm
      _ = ∑ i : ι, w i := Finset.sum_congr rfl fun i _ ↦ by simp
      _ = 1 := hw1
  have hμ_ge : ∀ b : B, (1 / 4 : ℝ) ≤ ∑ x : X, μ x * (if R x b then (1 : ℝ) else 0) := fun b ↦ by
    have hu_eq : u b = ∑ x : X, μ x * (if R x b then (1 : ℝ) else 0) := by
      rw [← hsum_u, Finset.sum_apply]
      calc ∑ i : ι, (w i • z i) b
          = ∑ i : ι, w i * v (pick i) b := Finset.sum_congr rfl fun i _ ↦ by simp [hpick i]
        _ = ∑ i : ι, ∑ x : X, (if pick i = x then w i * v x b else 0) :=
            Finset.sum_congr rfl fun i _ ↦ by simp
        _ = ∑ x : X, ∑ i : ι, (if pick i = x then w i * v x b else 0) := Finset.sum_comm
        _ = ∑ x : X, μ x * (if R x b then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun x _ ↦ by
              simp only [μ, Finset.sum_mul, v]
              exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    exact hu_eq ▸ huD b
  obtain ⟨g, hg⟩ :=
    vc_approx_relation (fun b x ↦ R x b) μ hμ0 hμ1 (1 / 8) (by norm_num) (by norm_num) hprimal
  refine ⟨g, fun b ↦ ?_⟩
  have hgb := hg b
  rw [abs_le] at hgb
  have hge_b := hμ_ge b
  have hpos_sum : 0 < (vcApproxSampleSize d' (1 / 8) : ℝ)⁻¹ *
      ∑ i : Fin (vcApproxSampleSize d' (1 / 8)), if R (g i) b then (1 : ℝ) else 0 := by
    linarith
  by_contra hnone
  push Not at hnone
  have hzero : ∑ i : Fin (vcApproxSampleSize d' (1 / 8)),
      (if R (g i) b then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [hnone i]
  rw [hzero, mul_zero] at hpos_sum
  exact lt_irrefl 0 hpos_sum

end VCTransversal

end PaperLib.ModelTheory.DistalLascarSvenonius
