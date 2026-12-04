module

public import PaperLib.Dynamics.Flow.RoofSuspension.Measure
public import PaperLib.Dynamics.SymbolicDynamics.CompactSubstitutionSpectral

import PaperLib.Analysis.ErgodicDualityPrinciple.MeasureDuality
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UrysohnsLemma

/-!
# Unique and Strict Ergodicity of Compact Primitive Recognizable Substitutions

This module establishes the ergodic theory for substitution subshifts `substSubshift ρ hρ`
associated to continuous, non-erasing, primitive, recognizable substitutions `ρ : A → List A` on a
nontrivial compact Hausdorff alphabet `A` whose normalized complexified substitution operator
`((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ).complexify` is quasi-compact:

1. **Shift homeomorphism and Kakutani–Rohlin tower**:
   Constructs `substShiftHomeomorph ρ hρ : substSubshift ρ hρ ≃ₜ substSubshift ρ hρ`, proves
   closure of `substLanguage ρ` and `substSubshift ρ hρ` under `substWord (substIter ρ k)` and
   `biSubst (substIter ρ k)`, and promotes recognizability into the continuous Kakutani–Rohlin
   tower homeomorphism `substTowerHomeomorph`.
2. **Spectral equidistribution and unique regular invariant probability measure**:
   Pushes the `k`-th Kakutani–Rohlin tower base measure down via `towerBaseMeasure`, relates
   subshift integrals to `(substOp ρ hρ ^ k)`, controls word-window boundaries uniformly via
   exponential block-length growth (`2 ^ p`), and proves via Stone–Weierstrass and
   Riesz–Markov–Kakutani measure duality that `substSubshift ρ hρ` carries a unique regular
   shift-invariant Borel probability measure `μ`, satisfying `∫ x, f (x.1 0) ∂μ = φ f`.
3. **Second-countable unique/strict ergodicity and suspension flows**:
   Specializes to `[SecondCountableTopology A]` for `MeasureTheory.IsUniquelyErgodic` and
   `MeasureTheory.IsStrictlyErgodic`, and lifts unique regular invariant measures as well as
   unique and strict ergodicity to continuous positive-roof suspensions over `substShiftHomeomorph`.

## Main declarations

* `SymbolicDynamics.FullShift.substShiftHomeomorph`
* `SymbolicDynamics.FullShift.substLanguage_mapsTo_substWord_substIter`
* `SymbolicDynamics.FullShift.biSubst_substIter_mem_substSubshift`
* `SymbolicDynamics.FullShift.substTowerHomeomorph`
* `SymbolicDynamics.FullShift.exists_unique_regular_isProbabilityMeasure_substSubshift`
* `SymbolicDynamics.FullShift.integral_comp_zero_unique_regular_substSubshift`
* `SymbolicDynamics.FullShift.isUniquelyErgodic_substSubshift_of_secondCountable`
* `SymbolicDynamics.FullShift.isStrictlyErgodic_substSubshift_of_secondCountable`
* `SymbolicDynamics.FullShift.exists_unique_regular_isProbabilityMeasure_substSuspension`
* `SymbolicDynamics.FullShift.isUniquelyErgodic_substSuspension_of_secondCountable`
* `SymbolicDynamics.FullShift.isStrictlyErgodic_substSuspension_of_secondCountable`
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Topology Uniformity

namespace SymbolicDynamics.FullShift

/-! ### 1. Shift Homeomorphism and Kakutani–Rohlin Tower Homeomorphism -/

section ShiftAndTower

variable {A : Type*} [TopologicalSpace A]

private lemma continuous_list_length : Continuous (List.length : List A → ℕ) :=
  continuous_iff_continuousAt.mpr List.continuousAt_length

private lemma continuous_list_drop : ∀ k : ℕ, Continuous (List.drop k : List A → List A)
  | 0 => continuous_id
  | k + 1 => by
    have hcomp : (List.drop (k + 1) : List A → List A) = List.drop k ∘ List.drop 1 := by
      ext1 l; simp
    rw [hcomp]
    exact (continuous_list_drop k).comp (continuous_iff_continuousAt.mpr fun l ↦ by
      cases l with
      | nil => rw [ContinuousAt, nhds_nil]; exact tendsto_pure_nhds _ _
      | cons _ _ => rw [ContinuousAt, List.tendsto_cons_iff]; exact tendsto_snd)

/-- The bilateral unit-shift homeomorphism `substShiftHomeomorph ρ hρ` on `substSubshift ρ hρ`. -/
@[expose] def substShiftHomeomorph (ρ : A → List A) (hρ : Continuous ρ) :
    (substSubshift ρ hρ) ≃ₜ (substSubshift ρ hρ) where
  toFun := (substSubshift ρ hρ).restrictShift (1 : ℤ)
  invFun := (substSubshift ρ hρ).restrictShift (-1 : ℤ)
  left_inv x := by
    rw [← Subshift.restrictShift_add, add_neg_cancel, Subshift.restrictShift_zero]
  right_inv x := by
    rw [← Subshift.restrictShift_add, neg_add_cancel, Subshift.restrictShift_zero]
  continuous_toFun := (substSubshift ρ hρ).continuous_restrictShift 1
  continuous_invFun := (substSubshift ρ hρ).continuous_restrictShift (-1)

/-- Definitional unfolding of `substShiftHomeomorph`. -/
theorem substShiftHomeomorph_def (ρ : A → List A) (hρ : Continuous ρ) :
    (substShiftHomeomorph ρ hρ : substSubshift ρ hρ → substSubshift ρ hρ) =
      (substSubshift ρ hρ).restrictShift (1 : ℤ) := rfl

/-- Evaluation of `substShiftHomeomorph`. -/
@[simp, grind =] theorem substShiftHomeomorph_apply (ρ : A → List A) (hρ : Continuous ρ)
    (x : substSubshift ρ hρ) :
    substShiftHomeomorph ρ hρ x = (substSubshift ρ hρ).restrictShift (1 : ℤ) x := rfl

/-- Evaluation of `(substShiftHomeomorph ρ hρ).symm`. -/
@[simp, grind =] theorem substShiftHomeomorph_symm_apply (ρ : A → List A) (hρ : Continuous ρ)
    (x : substSubshift ρ hρ) :
    (substShiftHomeomorph ρ hρ).symm x = (substSubshift ρ hρ).restrictShift (-1 : ℤ) x := rfl

/-- Natural-power evaluation of `substShiftHomeomorph`. -/
theorem substShiftHomeomorph_pow_apply (ρ : A → List A) (hρ : Continuous ρ) (n : ℕ)
    (x : substSubshift ρ hρ) :
    (substShiftHomeomorph ρ hρ ^ n) x = (substSubshift ρ hρ).restrictShift (n : ℤ) x := by
  induction n generalizing x with
  | zero => simp [Subshift.restrictShift_zero]
  | succ n ih =>
    rw [pow_succ', Homeomorph.mul_apply, ih, substShiftHomeomorph_apply,
      ← Subshift.restrictShift_add, Nat.cast_succ, add_comm]

/-- Integer-power evaluation of `substShiftHomeomorph`. -/
theorem substShiftHomeomorph_zpow_apply (ρ : A → List A) (hρ : Continuous ρ) (n : ℤ)
    (x : substSubshift ρ hρ) :
    (substShiftHomeomorph ρ hρ ^ n) x = (substSubshift ρ hρ).restrictShift n x := by
  cases n with
  | ofNat m => exact substShiftHomeomorph_pow_apply ρ hρ m x
  | negSucc m =>
    rw [zpow_negSucc, ← inv_pow]
    have hpow : ∀ k : ℕ, ∀ y : substSubshift ρ hρ,
        ((substShiftHomeomorph ρ hρ)⁻¹ ^ k) y =
          (substSubshift ρ hρ).restrictShift (-(k : ℤ)) y := fun k ↦ by
      induction k with
      | zero => intro y; simp [Subshift.restrictShift_zero]
      | succ k ih =>
        intro y
        rw [pow_succ', Homeomorph.mul_apply, ih y]
        change (substShiftHomeomorph ρ hρ).symm _ = _
        rw [substShiftHomeomorph_symm_apply, ← Subshift.restrictShift_add]
        congr 1; omega
    simpa [Int.negSucc_eq] using hpow (m + 1) x

/-- `substLanguage ρ` is closed under applying `substWord (substIter ρ k)`. -/
theorem substLanguage_mapsTo_substWord_substIter {ρ : A → List A} (hρ : Continuous ρ) (k : ℕ) :
    MapsTo (substWord (substIter ρ k)) (substLanguage ρ) (substLanguage ρ) := by
  let S : Set (List A) := {u : List A | ∃ (m : ℕ) (a : A), u <:+: substIter ρ m a}
  have hS : MapsTo (substWord (substIter ρ k)) S S := by
    rintro u ⟨m, a, hu⟩; refine ⟨m + k, a, ?_⟩
    rw [substIter_add, ← substWord_def]; exact substWord_isInfix hu
  intro w hw
  rw [substLanguage_def] at hw ⊢
  exact closure_mono (image_subset_iff.mpr hS)
    (image_closure_subset_closure_image (continuous_substWord (continuous_substIter hρ k))
      ⟨w, hw, rfl⟩)

omit [TopologicalSpace A] in
private lemma biSlice_biSubst_substBlockStart_add (φ : A → List A) (hφ : ∀ a, φ a ≠ [])
    (y : ℤ → A) (m : ℤ) :
    ∀ d : ℕ,
      InfiniteWord.biSlice (biSubst φ hφ y) (substBlockStart φ y m)
        (substBlockStart φ y (m + (d : ℤ)) - substBlockStart φ y m).toNat =
      substWord φ (InfiniteWord.biSlice y m d)
  | 0 => by simp [substWord_nil]
  | d + 1 => by
    have hle : substBlockStart φ y m ≤ substBlockStart φ y (m + (d : ℤ)) :=
      (substBlockStart_strictMono hφ y).monotone (by omega)
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, substBlockStart_add_one]
    rw [show (substBlockStart φ y (m + (d : ℤ)) + ((φ (y (m + (d : ℤ)))).length : ℤ) -
        substBlockStart φ y m).toNat =
      (substBlockStart φ y (m + (d : ℤ)) - substBlockStart φ y m).toNat +
        (φ (y (m + (d : ℤ)))).length by omega]
    rw [InfiniteWord.biSlice_add, biSlice_biSubst_substBlockStart_add φ hφ y m d,
      show substBlockStart φ y m +
        ((substBlockStart φ y (m + (d : ℤ)) - substBlockStart φ y m).toNat : ℤ) =
        substBlockStart φ y (m + (d : ℤ)) by omega,
      biSlice_biSubst_substBlockStart, InfiniteWord.biSlice_add, InfiniteWord.biSlice_one,
      substWord_append, substWord_cons, substWord_nil, List.append_nil]

omit [TopologicalSpace A] in
private lemma biSlice_infix_of_le (x : ℤ → A) {a i : ℤ} {m n : ℕ} (hle : a ≤ i)
    (hge : i + (n : ℤ) ≤ a + (m : ℤ)) :
    InfiniteWord.biSlice x i n <:+: InfiniteWord.biSlice x a m := by
  let d : ℕ := (i - a).toNat; let r : ℕ := m - (d + n); have hd : a + (d : ℤ) = i := by omega
  refine ⟨InfiniteWord.biSlice x a d, InfiniteWord.biSlice x (i + (n : ℤ)) r, ?_⟩
  conv_rhs => rw [show m = d + n + r by omega]
  rw [InfiniteWord.biSlice_add, InfiniteWord.biSlice_add, hd, Nat.cast_add, ← add_assoc, hd]

/-- `biSubst (substIter ρ k)` maps `substSubshift ρ hρ` into itself. -/
theorem biSubst_substIter_mem_substSubshift {ρ : A → List A} (hρ : Continuous ρ)
    (hρ_ne : ∀ a, ρ a ≠ []) (k : ℕ) {y : ℤ → A} (hy : y ∈ substSubshift ρ hρ) :
    biSubst (substIter ρ k) (substIter_ne_nil hρ_ne k) y ∈ substSubshift ρ hρ := by
  rw [mem_substSubshift_iff]; intro i n
  let φ := substIter ρ k; have hφ := substIter_ne_nil hρ_ne k
  by_cases hn : n = 0
  · subst hn; have hneA : Nonempty A := ⟨y 0⟩; simpa using nil_mem_substLanguage ρ
  · let m₁ := biBlockIndex φ hφ y i; let m₂ := biBlockIndex φ hφ y (i + (n : ℤ))
    have hm₁ := biBlockIndex_spec φ hφ y i; have hm₂ := biBlockIndex_spec φ hφ y (i + (n : ℤ))
    have hm_le : m₁ ≤ m₂ := by
      have hlt : substBlockStart φ y m₁ < substBlockStart φ y (m₂ + 1) := by
        have hpos : (0 : ℤ) < n := by omega
        linarith [hm₁.1, hm₂.2]
      have := (substBlockStart_strictMono hφ y).lt_iff_lt.mp hlt; omega
    let d : ℕ := (m₂ + 1 - m₁).toNat
    have hd : m₁ + (d : ℤ) = m₂ + 1 := by omega
    let L : ℕ := (substBlockStart φ y (m₁ + (d : ℤ)) - substBlockStart φ y m₁).toNat
    have hle_b : substBlockStart φ y m₁ ≤ substBlockStart φ y (m₁ + (d : ℤ)) :=
      (substBlockStart_strictMono hφ y).monotone (by omega)
    have hL : substBlockStart φ y m₁ + (L : ℤ) = substBlockStart φ y (m₂ + 1) := by
      dsimp only [L]; rw [hd] at hle_b ⊢; omega
    have hinf : InfiniteWord.biSlice (biSubst φ hφ y) i n <:+:
        InfiniteWord.biSlice (biSubst φ hφ y) (substBlockStart φ y m₁) L :=
      biSlice_infix_of_le _ hm₁.1 (by linarith [hm₂.2, hL])
    have hmem : InfiniteWord.biSlice (biSubst φ hφ y) (substBlockStart φ y m₁) L ∈
        substLanguage ρ := by
      dsimp only [L]; rw [biSlice_biSubst_substBlockStart_add φ hφ y m₁ d]
      exact substLanguage_mapsTo_substWord_substIter hρ k ((mem_substSubshift_iff.mp hy) m₁ d)
    exact mem_substLanguage_of_infix hinf hmem

private lemma exists_length_substIter_le_of_compact [CompactSpace A] (ρ : A → List A)
    (hρ : Continuous ρ) (k : ℕ) :
    ∃ M : ℕ, ∀ a : A, (substIter ρ k a).length ≤ M :=
  (isCompact_range (continuous_list_length.comp
    (continuous_substIter hρ k))).finite_of_discrete.bddAbove.imp fun _ hM a ↦ hM ⟨a, rfl⟩

private def substTowerToFun (ρ : A → List A) (hρ : Continuous ρ) (hρ_ne : ∀ a, ρ a ≠ [])
    (k : ℕ) (p : {p : substSubshift ρ hρ × ℕ // p.2 < (substIter ρ k (p.1.1 0)).length}) :
    substSubshift ρ hρ :=
  ⟨shift (p.1.2 : ℤ) (biSubst (substIter ρ k) (substIter_ne_nil hρ_ne k) p.1.1.1),
    (substSubshift ρ hρ).mapsTo _ (biSubst_substIter_mem_substSubshift hρ hρ_ne k p.1.1.2)⟩

private lemma bijective_substTowerToFun (ρ : A → List A) (hρ : Continuous ρ)
    (hρ_ne : ∀ a, ρ a ≠ []) (hrec : IsRecognizableSubstitution ρ hρ hρ_ne)
    {k : ℕ} (hk : 0 < k) :
    Function.Bijective (substTowerToFun ρ hρ hρ_ne k) := by
  refine ⟨fun p₁ p₂ h ↦ ?_, fun x ↦ ?_⟩
  · have h1 := (hrec k hk (substTowerToFun ρ hρ hρ_ne k p₁).1
        (substTowerToFun ρ hρ hρ_ne k p₁).2).unique
      (y₁ := (⟨p₁.1.1.1, p₁.1.1.2⟩, p₁.1.2)) (y₂ := (⟨p₂.1.1.1, p₂.1.1.2⟩, p₂.1.2))
      ⟨p₁.2, rfl⟩ ⟨p₂.2, (congrArg Subtype.val h).symm⟩
    exact Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun q ↦ q.1.1) h1)) (congrArg Prod.snd h1))
  · obtain ⟨⟨⟨y, hy⟩, i⟩, ⟨hi, hshift⟩, _⟩ := hrec k hk x.1 x.2
    exact ⟨⟨(⟨y, hy⟩, i), hi⟩, Subtype.ext hshift⟩

private lemma continuous_substTowerToFun (ρ : A → List A) (hρ : Continuous ρ)
    (hρ_ne : ∀ a, ρ a ≠ []) (k : ℕ) :
    Continuous (substTowerToFun ρ hρ hρ_ne k) := by
  let Tower := {p : substSubshift ρ hρ × ℕ // p.2 < (substIter ρ k (p.1.1 0)).length}
  rw [continuous_iff_continuousAt]; intro p₀
  have hUo : IsOpen {p : Tower | p.1.2 = p₀.1.2} :=
    (isOpen_discrete {p₀.1.2}).preimage (continuous_snd.comp continuous_subtype_val)
  let g : Tower → substSubshift ρ hρ := fun p ↦
    ⟨shift (p₀.1.2 : ℤ) (biSubst (substIter ρ k) (substIter_ne_nil hρ_ne k) p.1.1.1),
      (substSubshift ρ hρ).mapsTo _ (biSubst_substIter_mem_substSubshift hρ hρ_ne k p.1.1.2)⟩
  have hg_cont : Continuous g :=
    ((continuous_shift _).comp ((continuous_biSubst _ (continuous_substIter hρ k)).comp
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)))).subtype_mk _
  exact (hg_cont.continuousAt (x := p₀)).congr_of_eventuallyEq
    (Filter.mem_of_superset (hUo.mem_nhds rfl) fun p (hp : p.1.2 = p₀.1.2) ↦
      Subtype.ext (by
        change shift (p.1.2 : ℤ) (biSubst (substIter ρ k) (substIter_ne_nil hρ_ne k) p.1.1.1) =
          shift (p₀.1.2 : ℤ) (biSubst (substIter ρ k) (substIter_ne_nil hρ_ne k) p.1.1.1)
        rw [hp]))

private lemma compactSpace_substTower [CompactSpace A] (ρ : A → List A) (hρ : Continuous ρ)
    (k : ℕ) :
    CompactSpace {p : substSubshift ρ hρ × ℕ // p.2 < (substIter ρ k (p.1.1 0)).length} := by
  obtain ⟨M, hM⟩ := exists_length_substIter_le_of_compact ρ hρ k
  have hS_cl : IsClosed {p : substSubshift ρ hρ × ℕ | p.2 < (substIter ρ k (p.1.1 0)).length} := by
    have heq : {p : substSubshift ρ hρ × ℕ | p.2 < (substIter ρ k (p.1.1 0)).length} =
        {p : substSubshift ρ hρ × ℕ | p.2 + 1 ≤ (substIter ρ k (p.1.1 0)).length} := by
      ext p; simp only [Set.mem_ofPred_eq]; omega
    rw [heq]
    exact isClosed_le
      (continuous_snd.add (continuous_const : Continuous fun _ : substSubshift ρ hρ × ℕ ↦ (1 : ℕ)))
      (continuous_list_length.comp ((continuous_substIter hρ k).comp
        ((continuous_apply (0 : ℤ)).comp (continuous_subtype_val.comp continuous_fst))))
  have hS_sub : {p : substSubshift ρ hρ × ℕ | p.2 < (substIter ρ k (p.1.1 0)).length} ⊆
      Set.univ ×ˢ (Finset.Iic M : Set ℕ) := fun p hp ↦
    ⟨Set.mem_univ _, Finset.mem_Iic.mpr (le_trans (Nat.le_of_lt hp) (hM _))⟩
  exact isCompact_iff_compactSpace.mp
    ((isCompact_univ.prod (Finset.finite_toSet (Finset.Iic M)).isCompact).of_isClosed_subset
      hS_cl hS_sub)

/-- The Kakutani–Rohlin tower homeomorphism associated to a recognizable continuous non-erasing
substitution `ρ` at level `k > 0`. -/
def substTowerHomeomorph [CompactSpace A] [T2Space A] (ρ : A → List A) (hρ : Continuous ρ)
    (hρ_ne : ∀ a, ρ a ≠ []) (hrec : IsRecognizableSubstitution ρ hρ hρ_ne)
    {k : ℕ} (hk : 0 < k) :
    {p : substSubshift ρ hρ × ℕ // p.2 < (substIter ρ k (p.1.1 0)).length} ≃ₜ
      substSubshift ρ hρ :=
  let e := Equiv.ofBijective (substTowerToFun ρ hρ hρ_ne k)
    (bijective_substTowerToFun ρ hρ hρ_ne hrec hk)
  { toEquiv := e
    continuous_toFun := continuous_substTowerToFun ρ hρ hρ_ne k
    continuous_invFun :=
      (@Continuous.homeoOfEquivCompactToT2 _ _ _ _ (compactSpace_substTower ρ hρ k) _ e
        (continuous_substTowerToFun ρ hρ hρ_ne k)).continuous_invFun }

/-- Definitional expansion of `substTowerHomeomorph`. -/
theorem substTowerHomeomorph_def [CompactSpace A] [T2Space A] (ρ : A → List A) (hρ : Continuous ρ)
    (hρ_ne : ∀ a, ρ a ≠ []) (hrec : IsRecognizableSubstitution ρ hρ hρ_ne)
    {k : ℕ} (hk : 0 < k)
    (p : {p : substSubshift ρ hρ × ℕ // p.2 < (substIter ρ k (p.1.1 0)).length}) :
    (substTowerHomeomorph ρ hρ hρ_ne hrec hk p : ℤ → A) =
      shift (p.1.2 : ℤ) (biSubst (substIter ρ k) (substIter_ne_nil hρ_ne k) p.1.1.1) := by rfl

/-- Evaluation of `substTowerHomeomorph`. -/
@[simp, grind =] theorem substTowerHomeomorph_apply [CompactSpace A] [T2Space A]
    (ρ : A → List A) (hρ : Continuous ρ) (hρ_ne : ∀ a, ρ a ≠ [])
    (hrec : IsRecognizableSubstitution ρ hρ hρ_ne) {k : ℕ} (hk : 0 < k)
    (p : {p : substSubshift ρ hρ × ℕ // p.2 < (substIter ρ k (p.1.1 0)).length}) :
    (substTowerHomeomorph ρ hρ hρ_ne hrec hk p : ℤ → A) =
      shift (p.1.2 : ℤ) (biSubst (substIter ρ k) (substIter_ne_nil hρ_ne k) p.1.1.1) := by rfl

end ShiftAndTower

/-! ### 2. Tower Base Measures, Spectral Equidistribution, and Unique Regular Measure -/

section KakutaniRohlinMeasures

variable {A : Type*} [TopologicalSpace A] [CompactSpace A] [T2Space A]

omit [CompactSpace A] [T2Space A] in
private lemma continuous_evalZeroSubshift (ρ : A → List A) (hρ : Continuous ρ) :
    Continuous (fun y : substSubshift ρ hρ ↦ y.1 0) :=
  (continuous_apply (0 : ℤ)).comp continuous_subtype_val

omit [T2Space A] in
private lemma integrable_continuousMap_of_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsFiniteMeasure ν] (F : C(X, ℝ)) :
    Integrable F ν :=
  F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)

omit [T2Space A] in
private lemma integrable_comp_evalZero (ρ : A → List A) (hρ : Continuous ρ)
    [MeasurableSpace (substSubshift ρ hρ)] [BorelSpace (substSubshift ρ hρ)]
    (ν : Measure (substSubshift ρ hρ)) [IsFiniteMeasure ν] (g : C(A, ℝ)) :
    Integrable (fun y : substSubshift ρ hρ ↦ g (y.1 0)) ν :=
  (g.continuous.comp (continuous_evalZeroSubshift ρ hρ)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private def towerBaseEmb (ρ : A → List A) (hρ : Continuous ρ) (hρ_ne : ∀ a, ρ a ≠ [])
    (hrec : IsRecognizableSubstitution ρ hρ hρ_ne) {k : ℕ} (hk : 0 < k)
    (y : substSubshift ρ hρ) : substSubshift ρ hρ :=
  substTowerHomeomorph ρ hρ hρ_ne hrec hk ⟨(y, 0), substIter_length_pos hρ_ne k (y.1 0)⟩

private lemma isOpenEmbedding_towerBaseEmb (ρ : A → List A) (hρ : Continuous ρ)
    (hρ_ne : ∀ a, ρ a ≠ []) (hrec : IsRecognizableSubstitution ρ hρ hρ_ne)
    {k : ℕ} (hk : 0 < k) :
    Topology.IsOpenEmbedding (towerBaseEmb ρ hρ hρ_ne hrec hk) := by
  let Tower := {p : substSubshift ρ hρ × ℕ // p.2 < (substIter ρ k (p.1.1 0)).length}
  let e₀ : substSubshift ρ hρ → Tower := fun y ↦ ⟨(y, 0), substIter_length_pos hρ_ne k (y.1 0)⟩
  have he₀_cont : Continuous e₀ := (continuous_id.prodMk continuous_const).subtype_mk _
  have he₀_inj : Function.Injective e₀ := fun y₁ y₂ h ↦ by
    simpa [e₀] using congrArg (fun p : Tower ↦ p.1.1) h
  have he₀_open : IsOpenMap e₀ := fun U hU ↦ by
    have him : e₀ '' U = {p : Tower | p.1.1 ∈ U ∧ p.1.2 = 0} := by
      ext p; refine ⟨fun ⟨y, hyU, hy⟩ ↦ ?_, fun ⟨hpU, hp0⟩ ↦ ?_⟩
      · subst hy; exact ⟨hyU, rfl⟩
      · exact ⟨p.1.1, hpU, Subtype.ext (Prod.ext rfl hp0.symm)⟩
    rw [him]
    exact (hU.preimage (continuous_fst.comp continuous_subtype_val)).inter
      ((isOpen_discrete {0}).preimage (continuous_snd.comp continuous_subtype_val))
  exact (substTowerHomeomorph ρ hρ hρ_ne hrec hk).isOpenEmbedding.comp
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap he₀_cont he₀_inj he₀_open)

private lemma pow_shift_towerBaseEmb (ρ : A → List A) (hρ : Continuous ρ)
    (hρ_ne : ∀ a, ρ a ≠ []) (hrec : IsRecognizableSubstitution ρ hρ hρ_ne)
    {k : ℕ} (hk : 0 < k) (y : substSubshift ρ hρ) {i : ℕ}
    (hi : i < (substIter ρ k (y.1 0)).length) :
    (substShiftHomeomorph ρ hρ ^ i) (towerBaseEmb ρ hρ hρ_ne hrec hk y) =
      substTowerHomeomorph ρ hρ hρ_ne hrec hk ⟨(y, i), hi⟩ := by
  apply Subtype.ext
  rw [substShiftHomeomorph_pow_apply, Subshift.coe_restrictShift]
  simp only [towerBaseEmb, substTowerHomeomorph_apply, Nat.cast_zero, shift_zero]

private lemma pow_shift_towerBaseEmb_eval_zero (ρ : A → List A) (hρ : Continuous ρ)
    (hρ_ne : ∀ a, ρ a ≠ []) (hrec : IsRecognizableSubstitution ρ hρ hρ_ne)
    {k : ℕ} (hk : 0 < k) (y : substSubshift ρ hρ) {i : ℕ}
    (hi : i < (substIter ρ k (y.1 0)).length) :
    (((substShiftHomeomorph ρ hρ ^ i) (towerBaseEmb ρ hρ hρ_ne hrec hk y)).1 0) =
      (substIter ρ k (y.1 0))[i]'hi := by
  rw [pow_shift_towerBaseEmb ρ hρ hρ_ne hrec hk y hi, substTowerHomeomorph_apply, shift_apply,
    add_zero]
  have h := biSubst_substBlockStart_add (substIter ρ k) (substIter_ne_nil hρ_ne k) y.1 0 hi
  rwa [substBlockStart_zero, zero_add] at h

private lemma pow_shift_towerBaseEmb_eval_add (ρ : A → List A) (hρ : Continuous ρ)
    (hρ_ne : ∀ a, ρ a ≠ []) (hrec : IsRecognizableSubstitution ρ hρ hρ_ne)
    {k : ℕ} (hk : 0 < k) (y : substSubshift ρ hρ) {i j : ℕ}
    (hij : i + j < (substIter ρ k (y.1 0)).length) :
    (((substShiftHomeomorph ρ hρ ^ i) (towerBaseEmb ρ hρ hρ_ne hrec hk y)).1 (j : ℤ)) =
      (substIter ρ k (y.1 0))[i + j]'hij := by
  rw [pow_shift_towerBaseEmb ρ hρ hρ_ne hrec hk y (by omega), substTowerHomeomorph_apply,
    shift_apply, ← Nat.cast_add]
  have h := biSubst_substBlockStart_add (substIter ρ k) (substIter_ne_nil hρ_ne k) y.1 0 hij
  rwa [substBlockStart_zero, zero_add] at h

private def towerBaseMeasure (ρ : A → List A) (hρ : Continuous ρ)
    [MeasurableSpace (substSubshift ρ hρ)] (hρ_ne : ∀ a, ρ a ≠ [])
    (hrec : IsRecognizableSubstitution ρ hρ hρ_ne) (μ : Measure (substSubshift ρ hρ))
    {k : ℕ} (hk : 0 < k) : Measure (substSubshift ρ hρ) :=
  (μ.restrict (Set.range (towerBaseEmb ρ hρ hρ_ne hrec hk))).comap
    (towerBaseEmb ρ hρ hρ_ne hrec hk)

private lemma isFiniteMeasure_towerBaseMeasure (ρ : A → List A) (hρ : Continuous ρ)
    [MeasurableSpace (substSubshift ρ hρ)] [BorelSpace (substSubshift ρ hρ)]
    (hρ_ne : ∀ a, ρ a ≠ []) (hrec : IsRecognizableSubstitution ρ hρ hρ_ne)
    (μ : Measure (substSubshift ρ hρ)) [IsProbabilityMeasure μ] {k : ℕ} (hk : 0 < k) :
    IsFiniteMeasure (towerBaseMeasure ρ hρ hρ_ne hrec μ hk) := by
  refine ⟨?_⟩
  have hemb := (isOpenEmbedding_towerBaseEmb ρ hρ hρ_ne hrec hk).measurableEmbedding
  rw [towerBaseMeasure, hemb.comap_apply, Set.image_univ, Measure.restrict_apply_self]
  exact (measure_mono (Set.subset_univ _)).trans_lt (by simp)

private lemma measurePreserving_pow_of_measurePreserving {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] (σ : X ≃ₜ X) {μ : Measure X}
    (hmp : MeasurePreserving σ μ μ) (i : ℕ) : MeasurePreserving (σ ^ i) μ μ := by
  induction i with
  | zero =>
    have h1 : (⇑((1 : X ≃ₜ X)) : X → X) = id := rfl
    exact ⟨measurable_id, by simp [h1]⟩
  | succ i ih =>
    have hco : (⇑(σ ^ i * σ) : X → X) = ⇑(σ ^ i) ∘ ⇑σ := rfl
    rw [pow_succ, hco]; exact ih.comp hmp

private lemma integral_eq_towerBaseMeasure_sum (ρ : A → List A) (hρ : Continuous ρ)
    [MeasurableSpace (substSubshift ρ hρ)] [BorelSpace (substSubshift ρ hρ)]
    (hρ_ne : ∀ a, ρ a ≠ []) (hrec : IsRecognizableSubstitution ρ hρ hρ_ne)
    {μ : Measure (substSubshift ρ hρ)} [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving (substShiftHomeomorph ρ hρ) μ μ) {k : ℕ} (hk : 0 < k)
    (F : C(substSubshift ρ hρ, ℝ)) :
    ∫ x : substSubshift ρ hρ, F x ∂μ =
      ∫ y : substSubshift ρ hρ,
        (∑ i ∈ Finset.range (substIter ρ k (y.1 0)).length,
          F ((substShiftHomeomorph ρ hρ ^ i) (towerBaseEmb ρ hρ hρ_ne hrec hk y)))
        ∂(towerBaseMeasure ρ hρ hρ_ne hrec μ hk) := by
  let X := substSubshift ρ hρ
  let Φ := substTowerHomeomorph ρ hρ hρ_ne hrec hk
  let ι₀ := towerBaseEmb ρ hρ hρ_ne hrec hk
  let σ := substShiftHomeomorph ρ hρ
  let nu_k := towerBaseMeasure ρ hρ hρ_ne hrec μ hk
  have hfin_k := isFiniteMeasure_towerBaseMeasure ρ hρ hρ_ne hrec μ hk
  have hι₀_emb := (isOpenEmbedding_towerBaseEmb ρ hρ hρ_ne hrec hk).measurableEmbedding
  obtain ⟨L_max, hL_max⟩ := exists_length_substIter_le_of_compact ρ hρ k
  let B : ℕ → Set X := fun i ↦ {x : X | (Φ.symm x).1.2 = i}
  let C_set : ℕ → Set X := fun i ↦ {y : X | i < (substIter ρ k (y.1 0)).length}
  have hB_meas : ∀ i, MeasurableSet (B i) := fun i ↦
    ((isOpen_discrete {i}).preimage
      (continuous_snd.comp (continuous_subtype_val.comp Φ.symm.continuous))).measurableSet
  have hC_meas : ∀ i, MeasurableSet (C_set i) := fun i ↦
    (isOpen_lt continuous_const (continuous_list_length.comp ((continuous_substIter hρ k).comp
      ((continuous_apply (0 : ℤ)).comp continuous_subtype_val)))).measurableSet
  have hpre : ∀ i : ℕ, (σ ^ i) ⁻¹' B i = ι₀ '' C_set i := fun i ↦ by
    ext w; refine ⟨fun hw ↦ ?_, ?_⟩
    · change (Φ.symm ((σ ^ i) w)).1.2 = i at hw
      let p := Φ.symm ((σ ^ i) w)
      have hp_len : i < (substIter ρ k (p.1.1.1 0)).length := by rw [← hw]; exact p.2
      refine ⟨p.1.1, hp_len, ?_⟩
      apply (σ ^ i).injective
      rw [pow_shift_towerBaseEmb ρ hρ hρ_ne hrec hk p.1.1 hp_len]
      have hp_eq : ⟨(p.1.1, i), hp_len⟩ = p := Subtype.ext (Prod.ext rfl hw.symm)
      rw [hp_eq]; exact Φ.apply_symm_apply ((σ ^ i) w)
    · rintro ⟨y, hy, rfl⟩
      change (Φ.symm ((σ ^ i) (ι₀ y))).1.2 = i
      rw [pow_shift_towerBaseEmb ρ hρ hρ_ne hrec hk y hy, Φ.symm_apply_apply]
  have hB_piece : ∀ i : ℕ, ∫ x in B i, F x ∂μ =
      ∫ y in C_set i, F ((σ ^ i) (ι₀ y)) ∂nu_k := fun i ↦ by
    have hmpi := measurePreserving_pow_of_measurePreserving σ hmp i
    have hF_m : AEStronglyMeasurable F (μ.map (σ ^ i)) := F.continuous.aestronglyMeasurable
    calc ∫ x in B i, F x ∂μ
        = ∫ x in B i, F x ∂(μ.map (σ ^ i)) := by rw [hmpi.map_eq]
      _ = ∫ w in (σ ^ i) ⁻¹' B i, F ((σ ^ i) w) ∂μ :=
          setIntegral_map (hB_meas i) hF_m (σ ^ i).continuous.aemeasurable
      _ = ∫ w in ι₀ '' C_set i, F ((σ ^ i) w) ∂μ := by rw [hpre i]
      _ = ∫ w in ι₀ '' C_set i, F ((σ ^ i) w) ∂(nu_k.map ι₀) := by
          have hsub : ι₀ '' C_set i ⊆ Set.range ι₀ := Set.image_subset_range _ _
          have hmap : nu_k.map ι₀ = μ.restrict (Set.range ι₀) := by
            dsimp only [nu_k, towerBaseMeasure]
            rw [hι₀_emb.map_comap, Measure.restrict_restrict hι₀_emb.measurableSet_range,
              Set.inter_self]
          have hres : μ.restrict (ι₀ '' C_set i) = (nu_k.map ι₀).restrict (ι₀ '' C_set i) := by
            rw [hmap, Measure.restrict_restrict (hι₀_emb.measurableSet_image.mpr (hC_meas i)),
              Set.inter_eq_left.mpr hsub]
          change ∫ w, F ((σ ^ i) w) ∂(μ.restrict (ι₀ '' C_set i)) =
            ∫ w, F ((σ ^ i) w) ∂((nu_k.map ι₀).restrict (ι₀ '' C_set i))
          rw [hres]
      _ = ∫ y in C_set i, F ((σ ^ i) (ι₀ y)) ∂nu_k := by
          rw [hι₀_emb.setIntegral_map (fun w ↦ F ((σ ^ i) w)) (ι₀ '' C_set i),
            hι₀_emb.injective.preimage_image]
  have huniv_B : (⋃ i ∈ Finset.range (L_max + 1), B i) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_univ, iff_true]
    exact ⟨(Φ.symm x).1.2, Nat.lt_succ_of_le (Nat.le_of_lt ((Φ.symm x).2.trans_le (hL_max _))),
      rfl⟩
  have hdisj_B : Set.Pairwise (↑(Finset.range (L_max + 1))) (fun i j ↦ Disjoint (B i) (B j)) := by
    intro i _ j _ hij; rw [Set.disjoint_left]; intro x hx1 hx2; exact hij (hx1.symm.trans hx2)
  have hsum_lhs : ∫ x : X, F x ∂μ = ∑ i ∈ Finset.range (L_max + 1), ∫ x in B i, F x ∂μ := by
    rw [← setIntegral_univ, ← huniv_B]
    exact integral_biUnion_finset (Finset.range (L_max + 1)) (fun i _ ↦ hB_meas i) hdisj_B
      fun i _ ↦ (integrable_continuousMap_of_compact μ F).integrableOn
  have hint_piece : ∀ i ∈ Finset.range (L_max + 1),
      Integrable (C_set i |>.indicator fun y ↦ F ((σ ^ i) (ι₀ y))) nu_k := fun i _ ↦ by
    let ι_i : X → X := fun y ↦ (σ ^ i) (ι₀ y)
    have hcont_i : Continuous ι_i :=
      (σ ^ i).continuous.comp (isOpenEmbedding_towerBaseEmb ρ hρ hρ_ne hrec hk).continuous
    exact ((F.continuous.comp hcont_i).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator (hC_meas i)
  calc ∫ x : X, F x ∂μ
      = ∑ i ∈ Finset.range (L_max + 1), ∫ y in C_set i, F ((σ ^ i) (ι₀ y)) ∂nu_k := by
          rw [hsum_lhs]; exact Finset.sum_congr rfl fun i _ ↦ hB_piece i
    _ = ∑ i ∈ Finset.range (L_max + 1),
          ∫ y : X, (C_set i).indicator (fun z ↦ F ((σ ^ i) (ι₀ z))) y ∂nu_k :=
          Finset.sum_congr rfl fun i _ ↦ (integral_indicator (hC_meas i)).symm
    _ = ∫ y : X, ∑ i ∈ Finset.range (L_max + 1),
          (C_set i).indicator (fun z ↦ F ((σ ^ i) (ι₀ z))) y ∂nu_k :=
          (integral_finsetSum (Finset.range (L_max + 1)) hint_piece).symm
    _ = ∫ y : X, ∑ i ∈ Finset.range (substIter ρ k (y.1 0)).length,
          F ((σ ^ i) (ι₀ y)) ∂nu_k := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          have hsub : (substIter ρ k (y.1 0)).length ≤ L_max + 1 :=
            Nat.le_succ_of_le (hL_max (y.1 0))
          simp only [Set.indicator_apply]
          rw [Finset.sum_congr rfl (fun (_ : ℕ) _ ↦ rfl), ← Finset.sum_filter,
            show (Finset.range (L_max + 1)).filter (fun i ↦ y ∈ C_set i) =
              Finset.range (substIter ρ k (y.1 0)).length from by
                ext i; simp only [Finset.mem_filter, Finset.mem_range, C_set]
                exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_lt_of_le h hsub, h⟩⟩]

omit [CompactSpace A] [T2Space A] in
private lemma sum_map_eq_sum_fin {α : Type*} :
    ∀ (l : List α) (f : α → ℝ), (l.map f).sum = ∑ i : Fin l.length, f l[i]
  | [], _ => by simp
  | a :: l, f => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ]
    congr 1; exact sum_map_eq_sum_fin l f

omit [CompactSpace A] [T2Space A] in
private lemma prod_map_eq_prod_fin {α : Type*} :
    ∀ (l : List α) (f : α → ℝ), (l.map f).prod = ∏ i : Fin l.length, f l[i]
  | [], _ => by simp
  | a :: l, f => by
    simp only [List.map_cons, List.prod_cons, List.length_cons, Fin.prod_univ_succ]
    congr 1; exact prod_map_eq_prod_fin l f

private lemma integral_eval_zero_eq_towerBaseMeasure_pow (ρ : A → List A) (hρ : Continuous ρ)
    [MeasurableSpace (substSubshift ρ hρ)] [BorelSpace (substSubshift ρ hρ)]
    (hρ_ne : ∀ a, ρ a ≠ []) (hrec : IsRecognizableSubstitution ρ hρ hρ_ne)
    {μ : Measure (substSubshift ρ hρ)} [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving (substShiftHomeomorph ρ hρ) μ μ) {k : ℕ} (hk : 0 < k)
    (f : C(A, ℝ)) :
    ∫ x : substSubshift ρ hρ, f (x.1 0) ∂μ =
      ∫ y : substSubshift ρ hρ, ((substOp ρ hρ ^ k) f) (y.1 0)
        ∂(towerBaseMeasure ρ hρ hρ_ne hrec μ hk) := by
  let F : C(substSubshift ρ hρ, ℝ) :=
    f.comp ⟨fun x : substSubshift ρ hρ ↦ x.1 0,
      (continuous_apply (0 : ℤ)).comp continuous_subtype_val⟩
  refine (integral_eq_towerBaseMeasure_sum ρ hρ hρ_ne hrec hmp hk F).trans
    (integral_congr_ae (Eventually.of_forall fun y ↦ ?_))
  dsimp only
  rw [substOp_pow_apply, sum_map_eq_sum_fin]
  refine Finset.sum_bij (fun i hi ↦ ⟨i, Finset.mem_range.mp hi⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.mk.inj h) (fun i _ ↦ ⟨i.1, Finset.mem_range.mpr i.2, Fin.ext rfl⟩)
    (fun i hi ↦ ?_)
  change f (((substShiftHomeomorph ρ hρ ^ i) (towerBaseEmb ρ hρ hρ_ne hrec hk y)).1 0) = _
  rw [pow_shift_towerBaseEmb_eval_zero ρ hρ hρ_ne hrec hk y (Finset.mem_range.mp hi)]; rfl

end KakutaniRohlinMeasures

section WindowApproximation

variable {A : Type*} [TopologicalSpace A]

private def evalWindow : List C(A, ℝ) → List A → ℝ
  | [], _ => 1
  | _ :: _, [] => 0
  | f :: hs, b :: bs => f b * evalWindow hs bs

private def windowSum (hs : List C(A, ℝ)) (w : List A) : ℝ :=
  ∑ i ∈ Finset.range w.length, if i + hs.length ≤ w.length then evalWindow hs (w.drop i) else 0

private lemma continuous_evalWindow : ∀ hs : List C(A, ℝ), Continuous (evalWindow hs)
  | [] => continuous_const
  | f :: hs => continuous_iff_continuousAt.mpr fun l ↦ by
    cases l with
    | nil => rw [ContinuousAt, nhds_nil]; exact tendsto_pure_nhds _ _
    | cons _ _ =>
      rw [ContinuousAt, List.tendsto_cons_iff]
      exact (f.continuous.continuousAt.tendsto.comp tendsto_fst).mul
        ((continuous_evalWindow hs).continuousAt.tendsto.comp tendsto_snd)

private lemma continuous_windowSum (hs : List C(A, ℝ)) : Continuous (windowSum hs) := by
  rw [continuous_iff_continuousAt]; intro w₀
  have hSo : IsOpen {w : List A | w.length = w₀.length} :=
    (isOpen_discrete {w₀.length}).preimage continuous_list_length
  let g : List A → ℝ := fun w ↦
    ∑ i ∈ Finset.range w₀.length,
      if i + hs.length ≤ w₀.length then evalWindow hs (w.drop i) else 0
  have hg_cont : Continuous g :=
    continuous_finsetSum _ fun i _ ↦ by
      by_cases hi : i + hs.length ≤ w₀.length
      · simp only [hi, ↓reduceIte]; exact (continuous_evalWindow hs).comp (continuous_list_drop i)
      · simp only [hi, ↓reduceIte]; exact continuous_const
  exact hg_cont.continuousAt.congr_of_eventuallyEq
    (Filter.mem_of_superset (hSo.mem_nhds rfl) fun w (hw : w.length = w₀.length) ↦ by
      change windowSum hs w = g w; simp only [windowSum, g, hw])

private lemma prod_map_norm_nonneg [CompactSpace A] (hs : List C(A, ℝ)) : 0 ≤ (hs.map norm).prod :=
  List.prod_nonneg fun _ h ↦ let ⟨_, _, hx⟩ := List.mem_map.mp h; hx ▸ norm_nonneg _

omit [TopologicalSpace A] in
private lemma card_filter_lt_add_le (L m : ℕ) :
    ((Finset.range L).filter (fun i ↦ L < i + m)).card ≤ m := by
  refine (Finset.card_le_card (t := Finset.Ico (L - m) L) fun i hi ↦ ?_).trans
    (by rw [Nat.card_Ico]; omega)
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  exact Finset.mem_Ico.mpr ⟨by omega, hi.1⟩

private lemma abs_evalWindow_le [CompactSpace A] :
    ∀ (hs : List C(A, ℝ)) (w : List A), |evalWindow hs w| ≤ (hs.map norm).prod
  | [], _ => by simp [evalWindow]
  | f :: hs, [] => by
    simp only [evalWindow, abs_zero, List.map_cons, List.prod_cons]
    exact mul_nonneg (norm_nonneg f) (prod_map_norm_nonneg hs)
  | f :: hs, b :: bs => by
    simp only [evalWindow, abs_mul, List.map_cons, List.prod_cons]
    have hfb : |f b| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm b
    exact mul_le_mul hfb (abs_evalWindow_le hs bs) (abs_nonneg _) (norm_nonneg f)

private lemma evalWindow_append_prefix (hs : List C(A, ℝ)) (u v : List A)
    (hu : hs.length ≤ u.length) : evalWindow hs (u ++ v) = evalWindow hs u := by
  induction hs generalizing u with
  | nil => simp [evalWindow]
  | cons f hs ih =>
    cases u with
    | nil => simp at hu
    | cons _ bs =>
      simp only [List.cons_append, evalWindow, List.length_cons] at hu ⊢
      congr 1; exact ih bs (by omega)

private lemma abs_windowSum_flatten_sub_sum_le [CompactSpace A] (hs : List C(A, ℝ)) :
    ∀ ws : List (List A),
      |windowSum hs ws.flatten - (ws.map (windowSum hs)).sum| ≤
        (ws.length : ℝ) * (hs.length : ℝ) * (hs.map norm).prod
  | [] => by simp [windowSum]
  | w :: ws => by
    simp only [List.flatten_cons, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have hsplit : windowSum hs (w ++ ws.flatten) =
        (∑ i ∈ Finset.range w.length,
          if i + hs.length ≤ w.length + ws.flatten.length then
            evalWindow hs ((w ++ ws.flatten).drop i) else 0) +
        windowSum hs ws.flatten := by
      simp only [windowSum, List.length_append, Finset.sum_range_add]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← List.drop_drop, List.drop_left' rfl]
      simp only [show (w.length + j + hs.length ≤ w.length + ws.flatten.length) ↔
          (j + hs.length ≤ ws.flatten.length) by omega]
    have hhead : |(∑ i ∈ Finset.range w.length,
          if i + hs.length ≤ w.length + ws.flatten.length then
            evalWindow hs ((w ++ ws.flatten).drop i) else 0) - windowSum hs w| ≤
        (hs.length : ℝ) * (hs.map norm).prod := by
      dsimp only [windowSum]; rw [← Finset.sum_sub_distrib]
      have hterm : ∀ i ∈ Finset.range w.length,
          |(if i + hs.length ≤ w.length + ws.flatten.length then
              evalWindow hs ((w ++ ws.flatten).drop i) else 0) -
            (if i + hs.length ≤ w.length then evalWindow hs (w.drop i) else 0)| ≤
          if w.length < i + hs.length then (hs.map norm).prod else 0 := fun i hi ↦ by
        have hiw : i < w.length := Finset.mem_range.mp hi
        by_cases h1 : i + hs.length ≤ w.length
        · have h2 : i + hs.length ≤ w.length + ws.flatten.length := by omega
          have hnot : ¬ w.length < i + hs.length := by omega
          simp only [h1, h2, hnot, ↓reduceIte]
          rw [List.drop_append, show i - w.length = 0 by omega, List.drop_zero,
            evalWindow_append_prefix hs (w.drop i) ws.flatten
              (by rw [List.length_drop]; omega), sub_self, abs_zero]
        · have hlt : w.length < i + hs.length := by omega
          simp only [h1, hlt, ↓reduceIte, sub_zero]
          split_ifs
          · exact abs_evalWindow_le hs _
          · rw [abs_zero]; exact prod_map_norm_nonneg hs
      have hcount : (∑ i ∈ Finset.range w.length,
          if w.length < i + hs.length then (hs.map norm).prod else (0 : ℝ)) ≤
          (hs.length : ℝ) * (hs.map norm).prod := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (card_filter_lt_add_le w.length hs.length)) (prod_map_norm_nonneg hs)
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans hcount)
    have heq : windowSum hs (w ++ ws.flatten) - (windowSum hs w + (ws.map (windowSum hs)).sum) =
        ((∑ i ∈ Finset.range w.length,
          if i + hs.length ≤ w.length + ws.flatten.length then
            evalWindow hs ((w ++ ws.flatten).drop i) else 0) - windowSum hs w) +
        (windowSum hs ws.flatten - (ws.map (windowSum hs)).sum) := by rw [hsplit]; ring
    rw [heq]
    calc |(_ - windowSum hs w) + (windowSum hs ws.flatten - (ws.map (windowSum hs)).sum)|
        ≤ |_ - windowSum hs w| + |windowSum hs ws.flatten - (ws.map (windowSum hs)).sum| :=
          abs_add_le _ _
      _ ≤ (hs.length : ℝ) * (hs.map norm).prod +
            (ws.length : ℝ) * (hs.length : ℝ) * (hs.map norm).prod :=
          add_le_add hhead (abs_windowSum_flatten_sub_sum_le hs ws)
      _ = ((ws.length : ℝ) + 1) * (hs.length : ℝ) * (hs.map norm).prod := by ring

private noncomputable def windowMap (ρ : A → List A) (hρ : Continuous ρ)
    (hs : List C(A, ℝ)) (m : ℕ) : C(A, ℝ) where
  toFun a := windowSum hs (substIter ρ m a)
  continuous_toFun := (continuous_windowSum hs).comp (continuous_substIter hρ m)

private lemma evalWindow_biSlice_prefix (hs : List C(A, ℝ)) (w : List A)
    {i : ℕ} (hi : i + hs.length ≤ w.length) (x : ℤ → A)
    (hx : ∀ j : Fin hs.length, x (j : ℤ) = w[i + (j : ℕ)]'(by omega)) :
    evalWindow hs (w.drop i) = ∏ j : Fin hs.length, hs[j] (x (j : ℤ)) := by
  induction hs generalizing i w x with
  | nil => simp [evalWindow]
  | cons f hs ih =>
    simp only [List.length_cons] at hi
    cases hw : w.drop i with
    | nil =>
      have := congrArg List.length hw; simp only [List.length_drop, List.length_nil] at this; omega
    | cons b bs =>
      have hwb : b = w[i]'(by omega) := by
        have h1 : (w.drop i)[0]? = some b := by rw [hw]; rfl
        rw [List.getElem?_drop, add_zero, List.getElem?_eq_getElem (by omega)] at h1
        exact (Option.some.inj h1).symm
      have hb_x : x 0 = b := by simpa [hwb] using hx ⟨0, by simp⟩
      have hdrop_succ : w.drop (i + 1) = bs := by rw [← List.drop_drop (i := 1), hw]; rfl
      have ih' := ih (w := w) (i := i + 1) (by omega) (fun j ↦ x (j + 1)) (fun j ↦ by
        have := hx ⟨(j : ℕ) + 1, by simp⟩
        simpa [Nat.cast_succ, add_comm 1 (j : ℕ), add_assoc] using this)
      rw [hdrop_succ] at ih'
      simp only [evalWindow, ← hb_x, ih', Fin.prod_univ_succ, List.length_cons,
        Fin.val_zero, Fin.val_succ]
      congr 1

end WindowApproximation

/-! ### 3. Uniqueness of Regular Invariant Measure and Strict Ergodicity -/

section UniqueErgodicityMain

variable {A : Type*} [TopologicalSpace A] [CompactSpace A] [T2Space A] [Nontrivial A]

private lemma one_lt_gelfandRadius_of_isPrimitive {ρ : A → List A} (hρ : Continuous ρ)
    (hρ_ne : ∀ a, ρ a ≠ []) (hprim : IsPrimitiveSubstitution ρ) :
    1 < gelfandRadius (substOp ρ hρ) := by
  obtain ⟨K, _, hK_len⟩ := exists_pos_two_le_length_substIter hρ_ne hprim
  have h2_le : (2 : ℝ) ≤ (gelfandRadius (substOp ρ hρ)) ^ K :=
    le_gelfandRadius_pow_substOp ρ hρ (m := 2) (k := K) hK_len
  have hr_pos : 0 < gelfandRadius (substOp ρ hρ) :=
    lt_of_lt_of_le zero_lt_one (one_le_gelfandRadius_substOp ρ hρ hρ_ne)
  by_contra hle; push Not at hle
  have hpow_le : (gelfandRadius (substOp ρ hρ)) ^ K ≤ 1 := pow_le_one₀ hr_pos.le hle
  linarith

private lemma tendsto_towerBaseMeasure_pow_eval
    {ρ : A → List A} (hρ : Continuous ρ)
    [MeasurableSpace (substSubshift ρ hρ)] [BorelSpace (substSubshift ρ hρ)]
    (hρ_ne : ∀ a, ρ a ≠ []) (hprim : IsPrimitiveSubstitution ρ)
    (hrec : IsRecognizableSubstitution ρ hρ hρ_ne)
    {μ : Measure (substSubshift ρ hρ)} [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving (substShiftHomeomorph ρ hρ) μ μ)
    {ℓ : C(A, ℝ)} (hℓ : IsNaturalLengthFunction ρ (gelfandRadius (substOp ρ hρ)) ℓ)
    {φ : StrongDual ℝ C(A, ℝ)} (hφ1 : φ 1 = 1)
    {r_in : ℝ} (hr_in_nn : 0 ≤ r_in) (hr_in_lt : r_in < 1) {C : ℝ} (hC_pos : 0 < C)
    (hC : ∀ (n : ℕ) (f : C(A, ℝ)),
      ‖(((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ) ^ n) f - φ f • ℓ‖ ≤
        C * r_in ^ n * ‖f‖)
    (m : ℕ) (g : C(A, ℝ)) :
    Tendsto (fun n : ℕ ↦
        ∫ y, ((substOp ρ hρ ^ (n + 1)) g) (y.1 0)
          ∂(towerBaseMeasure ρ hρ hρ_ne hrec μ (Nat.add_pos_right m (Nat.succ_pos n))))
      atTop (𝓝 (φ g / gelfandRadius (substOp ρ hρ) ^ m)) := by
  let r : ℝ := gelfandRadius (substOp ρ hρ)
  have hr_gt : 1 < r := one_lt_gelfandRadius_of_isPrimitive hρ hρ_ne hprim
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt
  let T : C(A, ℝ) →L[ℝ] C(A, ℝ) := r⁻¹ • substOp ρ hρ
  obtain ⟨a_min, _, ha_min⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty ℓ.continuous.continuousOn
  let ℓ_min : ℝ := ℓ a_min
  have hℓ_min_pos : 0 < ℓ_min := hℓ.2.1 a_min
  have h_pow_T : ∀ (j : ℕ) (f : C(A, ℝ)), (substOp ρ hρ ^ j) f = r ^ j • (T ^ j) f := fun j f ↦ by
    have h : T ^ j = (r ^ j)⁻¹ • substOp ρ hρ ^ j := by dsimp only [T]; rw [smul_pow, inv_pow]
    rw [h, smul_apply, smul_smul, mul_inv_cancel₀ (pow_ne_zero j hr_pos.ne'), one_smul]
  have h_norm_err : ∀ (j : ℕ) (f : C(A, ℝ)) (a : A),
      |((T ^ j) f) a - φ f * ℓ a| ≤ C * r_in ^ j * ‖f‖ := fun j f a ↦ by
    have ha := ContinuousMap.norm_coe_le_norm (((T ^ j) f) - φ f • ℓ) a
    rw [Real.norm_eq_abs, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul] at ha
    exact ha.trans (hC j f)
  have hr_in_lim : Tendsto (fun n : ℕ ↦ C * r_in ^ (n + 1)) atTop (𝓝 0) := by
    have h0 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr_in_nn hr_in_lt).comp
      (tendsto_add_atTop_nat 1)).const_mul C
    simpa only [Function.comp_def, mul_zero] using h0
  have hnorm1 : ‖(1 : C(A, ℝ))‖ ≤ 1 :=
    (ContinuousMap.norm_le _ zero_le_one).mpr fun _ ↦ by simp
  have h_mass : ∀ᶠ n in atTop,
      let nu_k := towerBaseMeasure ρ hρ hρ_ne hrec μ (Nat.add_pos_right m (Nat.succ_pos n))
      r ^ (m + (n + 1)) * nu_k.real Set.univ ≤ 2 / ℓ_min := by
    filter_upwards [hr_in_lim.eventually (gt_mem_nhds (half_pos hℓ_min_pos))] with n hn
    let k := m + (n + 1)
    let nu_k := towerBaseMeasure ρ hρ hρ_ne hrec μ (Nat.add_pos_right m (Nat.succ_pos n))
    have hfin_k := isFiniteMeasure_towerBaseMeasure ρ hρ hρ_ne hrec μ
      (Nat.add_pos_right m (Nat.succ_pos n))
    have h1_int : 1 = r ^ k * ∫ y, ((T ^ k) 1) (y.1 0) ∂nu_k := by
      have h := integral_eval_zero_eq_towerBaseMeasure_pow ρ hρ hρ_ne hrec hmp
        (Nat.add_pos_right m (Nat.succ_pos n)) 1
      rw [h_pow_T k 1] at h; simpa [integral_const_mul] using h
    have hT1_lo : ∀ y : substSubshift ρ hρ, ℓ_min / 2 ≤ ((T ^ k) 1) (y.1 0) := fun y ↦ by
      have herr := h_norm_err k 1 (y.1 0); rw [hφ1, one_mul] at herr
      have h1n : C * r_in ^ k ≤ C * r_in ^ (n + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr_in_nn hr_in_lt.le (by omega)) hC_pos.le
      have hcr : C * r_in ^ k * ‖(1 : C(A, ℝ))‖ ≤ C * r_in ^ (n + 1) :=
        (mul_le_mul_of_nonneg_left hnorm1 (by positivity)).trans (by nlinarith)
      have hle := (abs_sub_le_iff.mp herr).2
      have hℓy : ℓ_min ≤ ℓ (y.1 0) := ha_min (Set.mem_univ _)
      linarith
    have hint_lo : (ℓ_min / 2) * nu_k.real Set.univ ≤ ∫ y, ((T ^ k) 1) (y.1 0) ∂nu_k := by
      have hint := integral_mono (integrable_const _)
        (integrable_comp_evalZero ρ hρ nu_k ((T ^ k) 1)) hT1_lo
      rwa [integral_const, smul_eq_mul, mul_comm] at hint
    have hmul := mul_le_mul_of_nonneg_left hint_lo (pow_nonneg hr_pos.le k)
    rw [← h1_int] at hmul; rw [le_div_iff₀ hℓ_min_pos]; linarith
  have h_ell : Tendsto (fun n : ℕ ↦
      let nu_k := towerBaseMeasure ρ hρ hρ_ne hrec μ (Nat.add_pos_right m (Nat.succ_pos n))
      r ^ (m + (n + 1)) * ∫ y, ℓ (y.1 0) ∂nu_k) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp h_mass
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
      (hr_in_lim.eventually (gt_mem_nhds (by positivity : 0 < ε * ℓ_min / 2)))
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    let k := m + (n + 1)
    let nu_k := towerBaseMeasure ρ hρ hρ_ne hrec μ (Nat.add_pos_right m (Nat.succ_pos n))
    have hfin_k := isFiniteMeasure_towerBaseMeasure ρ hρ hρ_ne hrec μ
      (Nat.add_pos_right m (Nat.succ_pos n))
    have h1_int : 1 = r ^ k * ∫ y, ((T ^ k) 1) (y.1 0) ∂nu_k := by
      have h := integral_eval_zero_eq_towerBaseMeasure_pow ρ hρ hρ_ne hrec hmp
        (Nat.add_pos_right m (Nat.succ_pos n)) 1
      rw [h_pow_T k 1] at h; simpa [integral_const_mul] using h
    have hint_ell := integrable_comp_evalZero ρ hρ nu_k ℓ
    have hint_Tk1 := integrable_comp_evalZero ρ hρ nu_k ((T ^ k) 1)
    have hdiff : r ^ k * ∫ y, ℓ (y.1 0) ∂nu_k - 1 =
        r ^ k * ∫ y, (ℓ (y.1 0) - ((T ^ k) 1) (y.1 0)) ∂nu_k := by
      rw [h1_int, ← mul_sub]; congr 1; exact (integral_sub hint_ell hint_Tk1).symm
    rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos (pow_pos hr_pos k)]
    have hint_err : |∫ y, (ℓ (y.1 0) - ((T ^ k) 1) (y.1 0)) ∂nu_k| ≤
        C * r_in ^ (n + 1) * nu_k.real Set.univ := by
      have hpt : ∀ y : substSubshift ρ hρ,
          |ℓ (y.1 0) - ((T ^ k) 1) (y.1 0)| ≤ C * r_in ^ (n + 1) := fun y ↦ by
        have herr := h_norm_err k 1 (y.1 0); rw [hφ1, one_mul, abs_sub_comm] at herr
        have h1n : C * r_in ^ k ≤ C * r_in ^ (n + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr_in_nn hr_in_lt.le (by omega)) hC_pos.le
        exact herr.trans ((mul_le_mul_of_nonneg_left hnorm1 (by positivity)).trans (by nlinarith))
      calc |∫ y, _ ∂nu_k| ≤ ∫ y, |_| ∂nu_k := abs_integral_le_integral_abs
        _ ≤ ∫ _ : substSubshift ρ hρ, C * r_in ^ (n + 1) ∂nu_k :=
            integral_mono (hint_ell.sub hint_Tk1).abs (integrable_const _) hpt
        _ = C * r_in ^ (n + 1) * nu_k.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
    have hm1 := hN₁ n ((le_max_left _ _).trans hn)
    have hm2 := hN₂ n ((le_max_right _ _).trans hn)
    calc r ^ k * |∫ y, _ ∂nu_k|
        ≤ r ^ k * (C * r_in ^ (n + 1) * nu_k.real Set.univ) :=
          mul_le_mul_of_nonneg_left hint_err (pow_pos hr_pos k).le
      _ = (C * r_in ^ (n + 1)) * (r ^ k * nu_k.real Set.univ) := by ring
      _ ≤ (C * r_in ^ (n + 1)) * (2 / ℓ_min) :=
          mul_le_mul_of_nonneg_left hm1 (mul_nonneg hC_pos.le (pow_nonneg hr_in_nn _))
      _ < (ε * ℓ_min / 2) * (2 / ℓ_min) := mul_lt_mul_of_pos_right hm2 (div_pos two_pos hℓ_min_pos)
      _ = ε := by field_simp [hℓ_min_pos.ne']
  have h_err_g : Tendsto (fun n : ℕ ↦
      let nu_k := towerBaseMeasure ρ hρ hρ_ne hrec μ (Nat.add_pos_right m (Nat.succ_pos n))
      ∫ y, ((substOp ρ hρ ^ (n + 1)) g) (y.1 0) ∂nu_k -
        (φ g / r ^ m) * (r ^ (m + (n + 1)) * ∫ y, ℓ (y.1 0) ∂nu_k)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp h_mass
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
      (hr_in_lim.eventually (gt_mem_nhds (by positivity :
        0 < ε * (r ^ m * ℓ_min) / (2 * (‖g‖ + 1)))))
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    let k := m + (n + 1)
    let nu_k := towerBaseMeasure ρ hρ hρ_ne hrec μ (Nat.add_pos_right m (Nat.succ_pos n))
    have hfin_k := isFiniteMeasure_towerBaseMeasure ρ hρ hρ_ne hrec μ
      (Nat.add_pos_right m (Nat.succ_pos n))
    have hint_Tg := integrable_comp_evalZero ρ hρ nu_k ((T ^ (n + 1)) g)
    have hint_phi_ell := (integrable_comp_evalZero ρ hρ nu_k ℓ).const_mul (φ g)
    have hdiff : ∫ y, ((substOp ρ hρ ^ (n + 1)) g) (y.1 0) ∂nu_k -
        (φ g / r ^ m) * (r ^ k * ∫ y, ℓ (y.1 0) ∂nu_k) =
        r ^ (n + 1) * ∫ y, (((T ^ (n + 1)) g) (y.1 0) - φ g * ℓ (y.1 0)) ∂nu_k := by
      have h_sub : ∫ y, ((substOp ρ hρ ^ (n + 1)) g) (y.1 0) ∂nu_k -
          (φ g / r ^ m) * (r ^ k * ∫ y, ℓ (y.1 0) ∂nu_k) =
          r ^ (n + 1) * (∫ y, ((T ^ (n + 1)) g) (y.1 0) ∂nu_k -
            ∫ y, (φ g * ℓ (y.1 0)) ∂nu_k) := by
        rw [h_pow_T (n + 1) g]; simp only [ContinuousMap.smul_apply, smul_eq_mul]
        rw [integral_const_mul, integral_const_mul,
          show r ^ k = r ^ m * r ^ (n + 1) by dsimp [k]; rw [pow_add]]
        field_simp [hr_pos.ne']
      rw [h_sub]; congr 1; exact (integral_sub hint_Tg hint_phi_ell).symm
    rw [Real.dist_eq, sub_zero, hdiff, abs_mul, abs_of_pos (pow_pos hr_pos (n + 1))]
    have hint_err : |∫ y, (((T ^ (n + 1)) g) (y.1 0) - φ g * ℓ (y.1 0)) ∂nu_k| ≤
        C * r_in ^ (n + 1) * ‖g‖ * nu_k.real Set.univ := by
      calc |∫ y, _ ∂nu_k| ≤ ∫ y, |_| ∂nu_k := abs_integral_le_integral_abs
        _ ≤ ∫ _ : substSubshift ρ hρ, C * r_in ^ (n + 1) * ‖g‖ ∂nu_k :=
            integral_mono (hint_Tg.sub hint_phi_ell).abs (integrable_const _)
              (fun y ↦ h_norm_err (n + 1) g (y.1 0))
        _ = C * r_in ^ (n + 1) * ‖g‖ * nu_k.real Set.univ := by
            rw [integral_const, smul_eq_mul, mul_comm]
    have hm1 := hN₁ n ((le_max_left _ _).trans hn)
    have hm2 := hN₂ n ((le_max_right _ _).trans hn)
    have hrm_le : r ^ (n + 1) * nu_k.real Set.univ ≤ 2 / (r ^ m * ℓ_min) := by
      rw [le_div_iff₀ (mul_pos (pow_pos hr_pos m) hℓ_min_pos)]
      have : r ^ (n + 1) * nu_k.real Set.univ * (r ^ m * ℓ_min) =
          (r ^ k * nu_k.real Set.univ) * ℓ_min := by dsimp [k]; rw [pow_add]; ring
      rw [this]; exact (le_div_iff₀ hℓ_min_pos).mp hm1
    calc r ^ (n + 1) * |∫ y, _ ∂nu_k|
        ≤ r ^ (n + 1) * (C * r_in ^ (n + 1) * ‖g‖ * nu_k.real Set.univ) :=
          mul_le_mul_of_nonneg_left hint_err (pow_pos hr_pos (n + 1)).le
      _ = (C * r_in ^ (n + 1)) * ‖g‖ * (r ^ (n + 1) * nu_k.real Set.univ) := by ring
      _ ≤ (C * r_in ^ (n + 1)) * (‖g‖ + 1) * (2 / (r ^ m * ℓ_min)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith)
            (mul_nonneg hC_pos.le (pow_nonneg hr_in_nn _))) hrm_le (by positivity) (by positivity)
      _ < (ε * (r ^ m * ℓ_min) / (2 * (‖g‖ + 1))) * (‖g‖ + 1) * (2 / (r ^ m * ℓ_min)) :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hm2 (by positivity))
            (div_pos two_pos (mul_pos (pow_pos hr_pos m) hℓ_min_pos))
      _ = ε := by field_simp [(pow_pos hr_pos m).ne', hℓ_min_pos.ne']
  simpa only [zero_add, mul_one, sub_add_cancel] using h_err_g.add (h_ell.const_mul (φ g / r ^ m))

private lemma integral_prod_eq_of_regular_measurePreserving
    {ρ : A → List A} (hρ : Continuous ρ)
    [MeasurableSpace (substSubshift ρ hρ)] [BorelSpace (substSubshift ρ hρ)]
    (hρ_ne : ∀ a, ρ a ≠ []) (hprim : IsPrimitiveSubstitution ρ)
    (hrec : IsRecognizableSubstitution ρ hρ hρ_ne)
    (hqc : (((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ).complexify).IsQuasiCompactOperator)
    {μ₁ μ₂ : Measure (substSubshift ρ hρ)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hmp₁ : MeasurePreserving (substShiftHomeomorph ρ hρ) μ₁ μ₁)
    (hmp₂ : MeasurePreserving (substShiftHomeomorph ρ hρ) μ₂ μ₂)
    (hs : List C(A, ℝ)) :
    ∫ x : substSubshift ρ hρ, (∏ j : Fin hs.length, hs[j] (x.1 (j : ℤ))) ∂μ₁ =
      ∫ x : substSubshift ρ hρ, (∏ j : Fin hs.length, hs[j] (x.1 (j : ℤ))) ∂μ₂ := by
  obtain ⟨ℓ, φ, hℓ, hφ1, _, _, _, r_in, hr_in_nn, hr_in_lt, C, hC_pos, hC⟩ :=
    exists_spectral_pair_substOp hρ hρ_ne hprim hqc
  let r : ℝ := gelfandRadius (substOp ρ hρ)
  obtain ⟨K, _, hK_len⟩ := exists_pos_two_le_length_substIter hρ_ne hprim
  let F : C(substSubshift ρ hρ, ℝ) :=
    ⟨fun x ↦ ∏ j : Fin hs.length, hs[j] (x.1 (j : ℤ)),
      continuous_finsetProd _ fun j _ ↦
        hs[j].continuous.comp ((continuous_apply (j : ℤ)).comp continuous_subtype_val)⟩
  let B_hs : ℝ := (hs.length : ℝ) * (hs.map norm).prod
  have hB_hs_nn : 0 ≤ B_hs := mul_nonneg (Nat.cast_nonneg _) (prod_map_norm_nonneg hs)
  have h_approx : ∀ {μ : Measure (substSubshift ρ hρ)} [IsProbabilityMeasure μ],
      MeasurePreserving (substShiftHomeomorph ρ hρ) μ μ → ∀ p : ℕ,
      let m := max (p * K) 1
      |∫ x : substSubshift ρ hρ, F x ∂μ - φ (windowMap ρ hρ hs m) / r ^ m| ≤
        2 * B_hs / (2 ^ p : ℝ) := by
    intro μ _ hmp p m
    have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have h2p_le : ∀ a : A, (2 ^ p : ℝ) ≤ (substIter ρ m a).length := fun a ↦ by
      have hlen_ge : (substIter ρ (p * K) a).length ≤ (substIter ρ m a).length := by
        by_cases hpK : p * K = 0
        · have hm_eq : m = 1 := by simp [m, hpK]
          rw [hpK, hm_eq, substIter_zero, List.length_singleton]
          exact substIter_length_pos hρ_ne 1 a
        · have hm_eq : m = p * K := max_eq_left (Nat.pos_of_ne_zero hpK)
          rw [hm_eq]
      exact_mod_cast (two_pow_le_length_substIter hK_len p a).trans hlen_ge
    have h_n_bound : ∀ n : ℕ, 0 < n →
        let nu_k := towerBaseMeasure ρ hρ hρ_ne hrec μ (Nat.add_pos_left hm_pos n)
        |∫ x, F x ∂μ - ∫ y, ((substOp ρ hρ ^ n) (windowMap ρ hρ hs m)) (y.1 0) ∂nu_k| ≤
          2 * B_hs / (2 ^ p : ℝ) := by
      intro n hn nu_k
      let k := m + n; have hk : 0 < k := Nat.add_pos_left hm_pos n
      have hfin_k := isFiniteMeasure_towerBaseMeasure ρ hρ hρ_ne hrec μ hk
      have h1_int : 1 = ∫ y, ((substOp ρ hρ ^ k) 1) (y.1 0) ∂nu_k := by
        simpa using integral_eval_zero_eq_towerBaseMeasure_pow ρ hρ hρ_ne hrec hmp hk 1
      have h1_sum : ∀ l : List A, (l.map (⇑(1 : C(A, ℝ)))).sum = (l.length : ℝ) := fun l ↦ by
        induction l with
        | nil => simp
        | cons _ _ ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
          rw [ih]; simp [add_comm]
      have hflat_len : ∀ (c : ℝ) (hc : 0 ≤ c) (φ : A → List A)
          (hφ : ∀ a : A, c ≤ ((φ a).length : ℝ)),
          ∀ l : List A, c * (l.length : ℝ) ≤ ((l.flatMap φ).length : ℝ) := by
        intro c hc φ hφ l; induction l with
        | nil => simp
        | cons b bs ih =>
          simp only [List.length_cons, List.flatMap_cons, List.length_append, Nat.cast_add,
            Nat.cast_succ]
          linarith [hφ b]
      have hnu_le : nu_k.real Set.univ ≤ (2 ^ p : ℝ)⁻¹ := by
        have hge : ∀ y : substSubshift ρ hρ, (2 ^ p : ℝ) ≤ ((substOp ρ hρ ^ k) 1) (y.1 0) :=
          fun y ↦ by
            rw [substOp_pow_apply, h1_sum, show k = m + n by rfl, substIter_add]
            have h1 := hflat_len 1 zero_le_one (substIter ρ n)
              (fun b ↦ by exact_mod_cast substIter_length_pos hρ_ne n b) (substIter ρ m (y.1 0))
            linarith [h2p_le (y.1 0)]
        have hint_le : ∫ y, (2 ^ p : ℝ) ∂nu_k ≤ ∫ y, ((substOp ρ hρ ^ k) 1) (y.1 0) ∂nu_k :=
          integral_mono (integrable_const _) (integrable_comp_evalZero ρ hρ nu_k _) hge
        rw [integral_const, smul_eq_mul, ← h1_int] at hint_le
        rw [inv_eq_one_div, le_div_iff₀ (by positivity)]; exact hint_le
      have h_step1 : |∫ x, F x ∂μ - ∫ y, windowMap ρ hρ hs k (y.1 0) ∂nu_k| ≤
          B_hs / (2 ^ p : ℝ) := by
        rw [integral_eq_towerBaseMeasure_sum ρ hρ hρ_ne hrec hmp hk F]
        have hint1 : Integrable (fun y : substSubshift ρ hρ ↦
            ∑ i ∈ Finset.range (substIter ρ k (y.1 0)).length,
              F ((substShiftHomeomorph ρ hρ ^ i) (towerBaseEmb ρ hρ hρ_ne hrec hk y))) nu_k := by
          have hcont : Continuous (fun y : substSubshift ρ hρ ↦
              ∑ i ∈ Finset.range (substIter ρ k (y.1 0)).length,
                F ((substShiftHomeomorph ρ hρ ^ i) (towerBaseEmb ρ hρ hρ_ne hrec hk y))) := by
            rw [continuous_iff_continuousAt]; intro y₀
            let len₀ := (substIter ρ k (y₀.1 0)).length
            have hUo : IsOpen {y : substSubshift ρ hρ |
                (substIter ρ k (y.1 0)).length = len₀} :=
              (isOpen_discrete {len₀}).preimage (continuous_list_length.comp
                ((continuous_substIter hρ k).comp (continuous_evalZeroSubshift ρ hρ)))
            have hcont_sum : Continuous (fun y : substSubshift ρ hρ ↦
                ∑ i ∈ Finset.range len₀,
                  F ((substShiftHomeomorph ρ hρ ^ i) (towerBaseEmb ρ hρ hρ_ne hrec hk y))) :=
              continuous_finsetSum _ fun i _ ↦ F.continuous.comp
                ((substShiftHomeomorph ρ hρ ^ i).continuous.comp
                  (isOpenEmbedding_towerBaseEmb ρ hρ hρ_ne hrec hk).continuous)
            exact hcont_sum.continuousAt.congr_of_eventuallyEq
              (Filter.mem_of_superset (hUo.mem_nhds rfl) fun y hy ↦ by
                change (substIter ρ k (y.1 0)).length = len₀ at hy; simp [hy])
          exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hint2 := integrable_comp_evalZero ρ hρ nu_k (windowMap ρ hρ hs k)
        rw [← integral_sub hint1 hint2]
        have hpt : ∀ y : substSubshift ρ hρ,
            |∑ i ∈ Finset.range (substIter ρ k (y.1 0)).length,
              F ((substShiftHomeomorph ρ hρ ^ i) (towerBaseEmb ρ hρ hρ_ne hrec hk y)) -
              windowMap ρ hρ hs k (y.1 0)| ≤ B_hs := fun y ↦ by
          change |∑ i ∈ Finset.range (substIter ρ k (y.1 0)).length,
              F ((substShiftHomeomorph ρ hρ ^ i) (towerBaseEmb ρ hρ hρ_ne hrec hk y)) -
              ∑ i ∈ Finset.range (substIter ρ k (y.1 0)).length,
                (if i + hs.length ≤ (substIter ρ k (y.1 0)).length then
                  evalWindow hs ((substIter ρ k (y.1 0)).drop i) else 0)| ≤ B_hs
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hterm : ∀ i ∈ Finset.range (substIter ρ k (y.1 0)).length,
              |F ((substShiftHomeomorph ρ hρ ^ i) (towerBaseEmb ρ hρ hρ_ne hrec hk y)) -
                (if i + hs.length ≤ (substIter ρ k (y.1 0)).length then
                  evalWindow hs ((substIter ρ k (y.1 0)).drop i) else 0)| ≤
                if (substIter ρ k (y.1 0)).length < i + hs.length then
                  (hs.map norm).prod else 0 := fun i hi ↦ by
            have hi_lt : i < (substIter ρ k (y.1 0)).length := Finset.mem_range.mp hi
            by_cases hfit : i + hs.length ≤ (substIter ρ k (y.1 0)).length
            · have hnot : ¬ (substIter ρ k (y.1 0)).length < i + hs.length := by omega
              simp only [hfit, hnot, ↓reduceIte]
              have hev := evalWindow_biSlice_prefix hs (substIter ρ k (y.1 0)) hfit
                ((substShiftHomeomorph ρ hρ ^ i) (towerBaseEmb ρ hρ hρ_ne hrec hk y)).1
                fun j ↦ pow_shift_towerBaseEmb_eval_add ρ hρ hρ_ne hrec hk y (by omega)
              change |F _ - evalWindow hs _| ≤ 0
              rw [show F ((substShiftHomeomorph ρ hρ ^ i) (towerBaseEmb ρ hρ hρ_ne hrec hk y)) =
                evalWindow hs ((substIter ρ k (y.1 0)).drop i) from hev.symm, sub_self, abs_zero]
            · have hlt : (substIter ρ k (y.1 0)).length < i + hs.length := by omega
              simp only [hfit, hlt, ↓reduceIte, sub_zero]
              let x_i := (substShiftHomeomorph ρ hρ ^ i) (towerBaseEmb ρ hρ hρ_ne hrec hk y)
              change |∏ j : Fin hs.length, hs[j] (x_i.1 (j : ℤ))| ≤ (hs.map norm).prod
              rw [Finset.abs_prod]
              calc ∏ j : Fin hs.length, |hs[j] (x_i.1 (j : ℤ))|
                  ≤ ∏ j : Fin hs.length, ‖hs[j]‖ := by
                    gcongr with j; simpa [Real.norm_eq_abs] using hs[j].norm_coe_le_norm _
                _ = (hs.map norm).prod := by rw [prod_map_eq_prod_fin]
          refine (Finset.sum_le_sum hterm).trans ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (card_filter_lt_add_le (substIter ρ k (y.1 0)).length hs.length))
            (prod_map_norm_nonneg hs)
        calc |∫ y, _ ∂nu_k| ≤ ∫ y, |_| ∂nu_k := abs_integral_le_integral_abs
          _ ≤ ∫ _ : substSubshift ρ hρ, B_hs ∂nu_k :=
              integral_mono (hint1.sub hint2).abs (integrable_const _) hpt
          _ = B_hs * nu_k.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
          _ ≤ B_hs / (2 ^ p : ℝ) := by
              rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hnu_le hB_hs_nn
      have h_step2 : |∫ y, windowMap ρ hρ hs k (y.1 0) ∂nu_k -
          ∫ y, ((substOp ρ hρ ^ n) (windowMap ρ hρ hs m)) (y.1 0) ∂nu_k| ≤
          B_hs / (2 ^ p : ℝ) := by
        have hint1 := integrable_comp_evalZero ρ hρ nu_k (windowMap ρ hρ hs k)
        have hint2 := integrable_comp_evalZero ρ hρ nu_k ((substOp ρ hρ ^ n) (windowMap ρ hρ hs m))
        rw [← integral_sub hint1 hint2]
        have hflat : ∀ l : List A,
            l.flatMap (substIter ρ m) = (l.map (substIter ρ m)).flatten := fun l ↦ by
          induction l with | nil => rfl | cons b bs ih => simp [ih]
        have hwm : (⇑(windowMap ρ hρ hs m) : A → ℝ) = fun a ↦ windowSum hs (substIter ρ m a) :=
          rfl
        have hpt : ∀ y : substSubshift ρ hρ,
            |windowMap ρ hρ hs k (y.1 0) -
              ((substOp ρ hρ ^ n) (windowMap ρ hρ hs m)) (y.1 0)| ≤
              B_hs * ((substOp ρ hρ ^ n) 1) (y.1 0) := fun y ↦ by
          change |windowSum hs (substIter ρ k (y.1 0)) -
              ((substOp ρ hρ ^ n) (windowMap ρ hρ hs m)) (y.1 0)| ≤
            B_hs * ((substOp ρ hρ ^ n) 1) (y.1 0)
          rw [show k = n + m by omega, substIter_add, hflat, substOp_pow_apply, hwm]
          have hcomp : ((substIter ρ n (y.1 0)).map (fun a ↦ windowSum hs (substIter ρ m a))) =
              ((substIter ρ n (y.1 0)).map (substIter ρ m)).map (windowSum hs) := by
            rw [List.map_map]; rfl
          rw [hcomp]
          calc |windowSum hs (((substIter ρ n (y.1 0)).map (substIter ρ m)).flatten) - _|
              ≤ (((substIter ρ n (y.1 0)).map (substIter ρ m)).length : ℝ) * B_hs := by
                have h := abs_windowSum_flatten_sub_sum_le hs
                  ((substIter ρ n (y.1 0)).map (substIter ρ m))
                rwa [mul_assoc] at h
            _ = B_hs * ((substOp ρ hρ ^ n) 1) (y.1 0) := by
                rw [List.length_map, substOp_pow_apply, h1_sum, mul_comm]
        have hint_1n : ∫ y, ((substOp ρ hρ ^ n) 1) (y.1 0) ∂nu_k ≤ (2 ^ p : ℝ)⁻¹ := by
          have hpt2 : ∀ y : substSubshift ρ hρ,
              (2 ^ p : ℝ) * ((substOp ρ hρ ^ n) 1) (y.1 0) ≤ ((substOp ρ hρ ^ k) 1) (y.1 0) :=
            fun y ↦ by
              rw [substOp_pow_apply, substOp_pow_apply, h1_sum, h1_sum, show k = n + m by omega,
                substIter_add]
              exact hflat_len (2 ^ p) (by positivity) (substIter ρ m) h2p_le _
          have hint_le : ∫ y, (2 ^ p : ℝ) * ((substOp ρ hρ ^ n) 1) (y.1 0) ∂nu_k ≤
              ∫ y, ((substOp ρ hρ ^ k) 1) (y.1 0) ∂nu_k :=
            integral_mono ((integrable_comp_evalZero ρ hρ nu_k ((substOp ρ hρ ^ n) 1)).const_mul _)
              (integrable_comp_evalZero ρ hρ nu_k ((substOp ρ hρ ^ k) 1)) hpt2
          rw [integral_const_mul, ← h1_int, mul_comm] at hint_le
          rw [inv_eq_one_div, le_div_iff₀ (by positivity)]; exact hint_le
        calc |∫ y, _ ∂nu_k| ≤ ∫ y, |_| ∂nu_k := abs_integral_le_integral_abs
          _ ≤ ∫ y, B_hs * ((substOp ρ hρ ^ n) 1) (y.1 0) ∂nu_k :=
              integral_mono (hint1.sub hint2).abs
                ((integrable_comp_evalZero ρ hρ nu_k ((substOp ρ hρ ^ n) 1)).const_mul _) hpt
          _ = B_hs * ∫ y, ((substOp ρ hρ ^ n) 1) (y.1 0) ∂nu_k := integral_const_mul _ _
          _ ≤ B_hs / (2 ^ p : ℝ) := by
              rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hint_1n hB_hs_nn
      calc |∫ x, F x ∂μ - ∫ y, ((substOp ρ hρ ^ n) (windowMap ρ hρ hs m)) (y.1 0) ∂nu_k|
          = |(∫ x, F x ∂μ - ∫ y, windowMap ρ hρ hs k (y.1 0) ∂nu_k) +
              (∫ y, windowMap ρ hρ hs k (y.1 0) ∂nu_k -
                ∫ y, ((substOp ρ hρ ^ n) (windowMap ρ hρ hs m)) (y.1 0) ∂nu_k)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ B_hs / (2 ^ p : ℝ) + B_hs / (2 ^ p : ℝ) := add_le_add h_step1 h_step2
        _ = 2 * B_hs / (2 ^ p : ℝ) := by ring
    have h_lim := tendsto_towerBaseMeasure_pow_eval hρ hρ_ne hprim hrec hmp hℓ hφ1
      hr_in_nn hr_in_lt hC_pos hC m (windowMap ρ hρ hs m)
    exact le_of_tendsto ((continuous_abs.continuousAt.tendsto).comp (tendsto_const_nhds.sub h_lim))
      (Eventually.of_forall fun n ↦ h_n_bound (n + 1) (Nat.succ_pos n))
  have h_diff_p : ∀ p : ℕ, |∫ x, F x ∂μ₁ - ∫ x, F x ∂μ₂| ≤ 4 * B_hs / (2 ^ p : ℝ) := fun p ↦ by
    let m := max (p * K) 1; have h1 := h_approx hmp₁ p; have h2 := h_approx hmp₂ p
    dsimp only at h1 h2
    calc |∫ x, F x ∂μ₁ - ∫ x, F x ∂μ₂|
        = |(∫ x, F x ∂μ₁ - φ (windowMap ρ hρ hs m) / r ^ m) -
            (∫ x, F x ∂μ₂ - φ (windowMap ρ hρ hs m) / r ^ m)| := by ring_nf
      _ ≤ |∫ x, F x ∂μ₁ - φ (windowMap ρ hρ hs m) / r ^ m| +
            |∫ x, F x ∂μ₂ - φ (windowMap ρ hρ hs m) / r ^ m| := abs_sub _ _
      _ ≤ 2 * B_hs / (2 ^ p : ℝ) + 2 * B_hs / (2 ^ p : ℝ) := add_le_add h1 h2
      _ = 4 * B_hs / (2 ^ p : ℝ) := by ring
  have h_tend : Tendsto (fun p : ℕ ↦ 4 * B_hs / (2 ^ p : ℝ)) atTop (𝓝 0) := by
    have h12 : Tendsto (fun p : ℕ ↦ (1 / 2 : ℝ) ^ p) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    simpa only [mul_zero, one_div, inv_pow, ← div_eq_mul_inv] using h12.const_mul (4 * B_hs)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
    (ge_of_tendsto h_tend (Eventually.of_forall h_diff_p)) (abs_nonneg _)))

private lemma integral_finset_prod_eq_of_regular_measurePreserving
    {ρ : A → List A} (hρ : Continuous ρ)
    [MeasurableSpace (substSubshift ρ hρ)] [BorelSpace (substSubshift ρ hρ)]
    (hρ_ne : ∀ a, ρ a ≠ []) (hprim : IsPrimitiveSubstitution ρ)
    (hrec : IsRecognizableSubstitution ρ hρ hρ_ne)
    (hqc : (((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ).complexify).IsQuasiCompactOperator)
    {μ₁ μ₂ : Measure (substSubshift ρ hρ)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hmp₁ : MeasurePreserving (substShiftHomeomorph ρ hρ) μ₁ μ₁)
    (hmp₂ : MeasurePreserving (substShiftHomeomorph ρ hρ) μ₂ μ₂)
    (s : Finset ℤ) (g : ℤ → C(A, ℝ)) :
    ∫ x : substSubshift ρ hρ, (∏ i ∈ s, (g i) (x.1 i)) ∂μ₁ =
      ∫ x : substSubshift ρ hρ, (∏ i ∈ s, (g i) (x.1 i)) ∂μ₂ := by
  classical
  by_cases hs : s.Nonempty
  · let a : ℤ := s.min' hs; let b : ℤ := s.max' hs
    have hab : a ≤ b := Finset.min'_le s b (Finset.max'_mem s hs)
    let L : ℕ := (b - a + 1).toNat
    let gs : List C(A, ℝ) := List.ofFn fun j : Fin L ↦
      if a + (j : ℤ) ∈ s then g (a + (j : ℤ)) else 1
    have hprod_eq : ∀ x : substSubshift ρ hρ,
        (∏ i ∈ s, (g i) (x.1 i)) =
          ∏ j : Fin gs.length, gs[j] (((substShiftHomeomorph ρ hρ ^ a) x).1 (j : ℤ)) := fun x ↦ by
      rw [substShiftHomeomorph_zpow_apply, Subshift.coe_restrictShift]
      have hlen : (∏ j : Fin gs.length, gs[j] (shift a x.1 (j : ℤ))) =
          ∏ j : Fin L, (if a + (j : ℤ) ∈ s then g (a + (j : ℤ)) else 1) (x.1 (a + (j : ℤ))) := by
        refine Finset.prod_bij (fun (j : Fin gs.length) _ ↦ ⟨j.1, by
            simpa [gs, List.length_ofFn] using j.2⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun j _ ↦ ⟨⟨j.1, by simp [gs, List.length_ofFn]⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun j _ ↦ by simp [gs, List.getElem_ofFn, shift_apply])
      rw [hlen, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun j : Fin L ↦ a + (j : ℤ) ∈ s)]
      have h1 : (∏ j ∈ Finset.univ.filter (fun j : Fin L ↦ a + (j : ℤ) ∉ s),
          (if a + (j : ℤ) ∈ s then g (a + (j : ℤ)) else 1) (x.1 (a + (j : ℤ)))) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          have hnot : a + (j : ℤ) ∉ s := (Finset.mem_filter.mp hj).2; simp [hnot]
      rw [h1, mul_one]
      refine Finset.prod_bij (fun i _ ↦ ⟨(i - a).toNat, by
        have hai := Finset.min'_le s i ‹_›; have hib := Finset.le_max' s i ‹_›; dsimp [L]; omega⟩)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hai := Finset.min'_le s i hi
          rw [Int.toNat_of_nonneg (sub_nonneg.mpr hai), add_sub_cancel]; exact hi⟩)
        (fun i₁ hi₁ i₂ hi₂ h ↦ by
          have hai₁ := Finset.min'_le s i₁ hi₁; have hai₂ := Finset.min'_le s i₂ hi₂
          have hv := Fin.mk.inj h; omega)
        (fun j hj ↦ by
          have hmem : a + (j : ℤ) ∈ s := (Finset.mem_filter.mp hj).2
          exact ⟨a + (j : ℤ), hmem, Fin.ext (by simp)⟩)
        (fun i hi ↦ by
          have hai := Finset.min'_le s i hi
          simp [show a + max (i - a) 0 = i by omega, hi])
    have hshift_eq : ∀ {μ : Measure (substSubshift ρ hρ)},
        MeasurePreserving (substShiftHomeomorph ρ hρ) μ μ →
        ∫ x, (∏ i ∈ s, (g i) (x.1 i)) ∂μ =
          ∫ y, (∏ j : Fin gs.length, gs[j] (y.1 (j : ℤ))) ∂μ := fun {μ} hmp ↦ by
      have hmpa : MeasurePreserving (substShiftHomeomorph ρ hρ ^ a) μ μ := by
        cases a with
        | ofNat m => simpa using measurePreserving_pow_of_measurePreserving _ hmp m
        | negSucc m =>
          have hsymm : MeasurePreserving (substShiftHomeomorph ρ hρ).symm μ μ :=
            ⟨(substShiftHomeomorph ρ hρ).symm.continuous.measurable, by
              have h := congrArg (Measure.map (substShiftHomeomorph ρ hρ).symm) hmp.map_eq
              rw [Measure.map_map (substShiftHomeomorph ρ hρ).symm.continuous.measurable
                (substShiftHomeomorph ρ hρ).continuous.measurable,
                Homeomorph.symm_comp_self, Measure.map_id] at h
              exact h.symm⟩
          have hpow := measurePreserving_pow_of_measurePreserving
            (substShiftHomeomorph ρ hρ).symm hsymm (m + 1)
          rw [zpow_negSucc, ← inv_pow]
          exact hpow
      calc ∫ x, (∏ i ∈ s, (g i) (x.1 i)) ∂μ
          = ∫ x, (∏ j : Fin gs.length,
              gs[j] (((substShiftHomeomorph ρ hρ ^ a) x).1 (j : ℤ))) ∂μ :=
            integral_congr_ae (Eventually.of_forall hprod_eq)
        _ = ∫ y, (∏ j : Fin gs.length, gs[j] (y.1 (j : ℤ)))
              ∂(μ.map (substShiftHomeomorph ρ hρ ^ a)) := by
            rw [integral_map hmpa.measurable.aemeasurable
              (continuous_finsetProd _ fun j _ ↦
                gs[j].continuous.comp ((continuous_apply (j : ℤ)).comp
                  continuous_subtype_val)).aestronglyMeasurable]
        _ = ∫ y, (∏ j : Fin gs.length, gs[j] (y.1 (j : ℤ))) ∂μ := by rw [hmpa.map_eq]
    rw [hshift_eq hmp₁, hshift_eq hmp₂]
    exact integral_prod_eq_of_regular_measurePreserving hρ hρ_ne hprim hrec hqc hmp₁ hmp₂ gs
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp

private noncomputable def coordProdSubalgebra (ρ : A → List A) (hρ : Continuous ρ) :
    Subalgebra ℝ C(substSubshift ρ hρ, ℝ) :=
  let X := substSubshift ρ hρ
  { Submodule.span ℝ {F : C(X, ℝ) | ∃ (s : Finset ℤ) (g : ℤ → C(A, ℝ)),
      ∀ x : X, F x = ∏ i ∈ s, (g i) (x.1 i)} with
    one_mem' := Submodule.subset_span ⟨∅, fun _ ↦ 1, fun _ ↦ by simp⟩
    mul_mem' := fun {F₁ F₂} hF₁ hF₂ ↦ by
      classical
      refine Submodule.span_induction (p := fun F _ ↦ ∀ F₂ ∈ _, F * F₂ ∈ _) ?_
        (fun _ _ ↦ by simp)
        (fun _ _ _ _ h₁ h₂ F₂ hF₂ ↦ by
          rw [add_mul]; exact Submodule.add_mem _ (h₁ F₂ hF₂) (h₂ F₂ hF₂))
        (fun r _ _ h₁ F₂ hF₂ ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r (h₁ F₂ hF₂))
        hF₁ F₂ hF₂
      rintro F₁ ⟨s₁, g₁, h1⟩ F₂ hF₂
      refine Submodule.span_induction (p := fun F₂ _ ↦ F₁ * F₂ ∈ _) ?_
        (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
        (fun r _ _ h₁ ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r h₁) hF₂
      rintro F₂ ⟨s₂, g₂, h2⟩
      have hsub_union : ∀ (s₁ s₂ : Finset ℤ) (g : ℤ → C(A, ℝ)) (x : X),
          (∏ i ∈ s₁ ∪ s₂, (if i ∈ s₁ then g i else 1) (x.1 i)) = ∏ i ∈ s₁, (g i) (x.1 i) := by
        intro s₁ s₂ g x
        rw [← Finset.prod_filter_mul_prod_filter_not (s₁ ∪ s₂) (· ∈ s₁)]
        have h1' : (∏ i ∈ (s₁ ∪ s₂).filter (· ∉ s₁), (if i ∈ s₁ then g i else 1) (x.1 i)) = 1 :=
          Finset.prod_eq_one fun i hi ↦ by
            have hnot : i ∉ s₁ := (Finset.mem_filter.mp hi).2; simp [hnot]
        have hf : (s₁ ∪ s₂).filter (· ∈ s₁) = s₁ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_union]; tauto
        rw [h1', mul_one, hf]; exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]
      refine Submodule.subset_span ⟨s₁ ∪ s₂, fun i ↦
        (if i ∈ s₁ then g₁ i else 1) * (if i ∈ s₂ then g₂ i else 1), fun x ↦ ?_⟩
      rw [ContinuousMap.mul_apply, h1 x, h2 x]
      simp only [ContinuousMap.mul_apply]; rw [Finset.prod_mul_distrib, hsub_union s₁ s₂ g₁ x]
      rw [Finset.union_comm s₁ s₂, hsub_union s₂ s₁ g₂ x]
    algebraMap_mem' := fun r ↦ by
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨∅, fun _ ↦ 1, fun _ ↦ by simp⟩) }

omit [Nontrivial A] in
private lemma dense_coordProdSubalgebra (ρ : A → List A) (hρ : Continuous ρ) :
    Dense (coordProdSubalgebra ρ hρ : Set C(substSubshift ρ hρ, ℝ)) := by
  let X := substSubshift ρ hρ
  have hsep : (coordProdSubalgebra ρ hρ).SeparatesPoints := fun x y hxy ↦ by
    obtain ⟨i, hi⟩ : ∃ i : ℤ, x.1 i ≠ y.1 i := by
      by_contra h; push Not at h; exact hxy (Subtype.ext (funext h))
    obtain ⟨f, hf0, hf1, _⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton (x := x.1 i)) (isClosed_singleton (x := y.1 i))
      (Set.disjoint_singleton.mpr hi)
    let F : C(X, ℝ) := f.comp ⟨fun z : X ↦ z.1 i, (continuous_apply i).comp continuous_subtype_val⟩
    refine ⟨F, ⟨F, Submodule.subset_span ⟨{i}, fun _ ↦ f, fun z ↦ by simp [F]⟩, rfl⟩, ?_⟩
    change f (x.1 i) ≠ f (y.1 i); rw [hf0 rfl, hf1 rfl]; exact zero_ne_one
  exact fun f ↦ ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints
    (coordProdSubalgebra ρ hρ) hsep f

/-- Existence and uniqueness of a regular shift-invariant Borel probability measure on
`substSubshift ρ hρ` (without assuming second countability on `A`). -/
theorem exists_unique_regular_isProbabilityMeasure_substSubshift
    {ρ : A → List A} (hρ : Continuous ρ)
    [MeasurableSpace (substSubshift ρ hρ)] [BorelSpace (substSubshift ρ hρ)]
    (hρ_ne : ∀ a, ρ a ≠ []) (hprim : IsPrimitiveSubstitution ρ)
    (hrec : IsRecognizableSubstitution ρ hρ hρ_ne)
    (hqc : (((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ).complexify).IsQuasiCompactOperator) :
    ∃! μ : Measure (substSubshift ρ hρ),
      IsProbabilityMeasure μ ∧ μ.Regular ∧
        MeasurePreserving (substShiftHomeomorph ρ hρ) μ μ := by
  let X := substSubshift ρ hρ
  obtain ⟨x₀, hx₀⟩ := substSubshift_nonempty hρ hρ_ne hprim
  have hneX : Nonempty X := ⟨⟨x₀, hx₀⟩⟩
  let σ := substShiftHomeomorph ρ hρ
  obtain ⟨μ₀, hμ₀_erg, hμ₀_reg, hμ₀_prob⟩ :=
    MeasureTheory.exists_ergodic_regular_isProbabilityMeasure ⟨(σ : X → X), σ.continuous⟩
  refine ⟨μ₀, ⟨hμ₀_prob, hμ₀_reg, hμ₀_erg.toMeasurePreserving⟩, ?_⟩
  rintro μ ⟨hμ_prob, hμ_reg, hμ_mp⟩
  have hμp := hμ_prob; have hμr := hμ_reg
  refine eq_of_regular_forall_integral_continuousMap_eq fun F ↦ ?_
  have hdense := dense_coordProdSubalgebra ρ hρ
  have h_eq_on_A : ∀ G ∈ coordProdSubalgebra ρ hρ, ∫ x : X, G x ∂μ = ∫ x : X, G x ∂μ₀ :=
    fun G hG ↦ by
      refine Submodule.span_induction (p := fun H _ ↦ ∫ x : X, H x ∂μ = ∫ x : X, H x ∂μ₀)
        ?_ ?_ ?_ ?_ hG
      · rintro H ⟨s, g, hH⟩; simp_rw [hH]
        exact integral_finset_prod_eq_of_regular_measurePreserving hρ hρ_ne hprim hrec hqc
          hμ_mp hμ₀_erg.toMeasurePreserving s g
      · change ∫ x : X, (0 : ℝ) ∂μ = ∫ x : X, (0 : ℝ) ∂μ₀; rw [integral_zero, integral_zero]
      · intro H₁ H₂ _ _ ih₁ ih₂
        change ∫ x, H₁ x + H₂ x ∂μ = ∫ x, H₁ x + H₂ x ∂μ₀
        rw [integral_add (integrable_continuousMap_of_compact μ H₁)
            (integrable_continuousMap_of_compact μ H₂),
          integral_add (integrable_continuousMap_of_compact μ₀ H₁)
            (integrable_continuousMap_of_compact μ₀ H₂), ih₁, ih₂]
      · intro c H _ ih
        change ∫ x, c * H x ∂μ = ∫ x, c * H x ∂μ₀
        rw [integral_const_mul, integral_const_mul, ih]
  have hcont_int (ν : Measure X) [IsProbabilityMeasure ν] :
      Continuous (fun H : C(X, ℝ) ↦ ∫ x : X, H x ∂ν) :=
    continuous_iff_continuousAt.mpr fun H₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦
      Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun H hH ↦ by
        rw [Real.dist_eq, ← integral_sub (integrable_continuousMap_of_compact ν H)
          (integrable_continuousMap_of_compact ν H₀)]
        have hpt : ∀ x : X, |H x - H₀ x| ≤ dist H H₀ := fun x ↦ by
          rw [← Real.dist_eq]; exact ContinuousMap.dist_apply_le_dist x
        let absDiff : C(X, ℝ) := ⟨fun x ↦ |H x - H₀ x|, (H.continuous.sub H₀.continuous).abs⟩
        calc |∫ x, H x - H₀ x ∂ν| ≤ ∫ x, |H x - H₀ x| ∂ν := abs_integral_le_integral_abs
          _ ≤ ∫ _ : X, dist H H₀ ∂ν :=
              integral_mono (integrable_continuousMap_of_compact ν absDiff) (integrable_const _) hpt
          _ = dist H H₀ := by simp
          _ < ε := hH⟩
  have h_eq_cl : ∀ H ∈ closure (coordProdSubalgebra ρ hρ : Set C(X, ℝ)),
      ∫ x : X, H x ∂μ = ∫ x : X, H x ∂μ₀ :=
    fun H hH ↦ isClosed_eq (hcont_int μ) (hcont_int μ₀) |>.closure_subset_iff.mpr h_eq_on_A hH
  exact h_eq_cl F (hdense.closure_eq ▸ Set.mem_univ F)

/-- Identification of coordinate-`0` integrals against the unique regular invariant Borel
probability measure via the normalized dual eigenfunctional `φ`. -/
theorem integral_comp_zero_unique_regular_substSubshift
    {ρ : A → List A} (hρ : Continuous ρ)
    [MeasurableSpace (substSubshift ρ hρ)] [BorelSpace (substSubshift ρ hρ)]
    (hρ_ne : ∀ a, ρ a ≠ []) (hprim : IsPrimitiveSubstitution ρ)
    (hrec : IsRecognizableSubstitution ρ hρ hρ_ne)
    (hqc : (((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ).complexify).IsQuasiCompactOperator)
    {μ : Measure (substSubshift ρ hρ)} [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving (substShiftHomeomorph ρ hρ) μ μ)
    {φ : StrongDual ℝ C(A, ℝ)} (hφ1 : φ 1 = 1)
    (hφ_eig : ContinuousLinearMap.precomp ℝ (substOp ρ hρ) φ = gelfandRadius (substOp ρ hρ) • φ)
    (f : C(A, ℝ)) :
    ∫ x : substSubshift ρ hρ, f (x.1 0) ∂μ = φ f := by
  obtain ⟨ℓ, φ₀, hℓ, hφ₀1, _, _, hφ₀_eig, r_in, hr_in_nn, hr_in_lt, C, hC_pos, hC⟩ :=
    exists_spectral_pair_substOp hρ hρ_ne hprim hqc
  have hφ_eq : φ f = φ₀ f := by
    have h := eq_smul_of_precomp_substOp_eq hρ hρ_ne hprim hqc hφ₀1 hφ₀_eig hφ_eig f
    rwa [hφ1, one_mul] at h
  rw [hφ_eq]
  have h_lim := tendsto_towerBaseMeasure_pow_eval hρ hρ_ne hprim hrec hmp hℓ hφ₀1
    hr_in_nn hr_in_lt hC_pos hC 0 f
  have h_const_lim : Tendsto (fun _ : ℕ ↦ ∫ x : substSubshift ρ hρ, f (x.1 0) ∂μ)
      atTop (𝓝 (φ₀ f)) := by
    simpa only [pow_zero, div_one] using h_lim.congr fun n ↦ by
      simpa only [zero_add] using (integral_eval_zero_eq_towerBaseMeasure_pow ρ hρ hρ_ne hrec hmp
        (Nat.add_pos_right 0 (Nat.succ_pos n)) f).symm
  exact tendsto_nhds_unique tendsto_const_nhds h_const_lim

omit [Nontrivial A] in
private lemma regular_of_secondCountable_substSubshift [SecondCountableTopology A]
    (ρ : A → List A) (hρ : Continuous ρ)
    [MeasurableSpace (substSubshift ρ hρ)] [BorelSpace (substSubshift ρ hρ)]
    (μ : Measure (substSubshift ρ hρ)) [IsProbabilityMeasure μ] : μ.Regular := by
  have hsc_pi : SecondCountableTopology (ℤ → A) := inferInstance
  have hsc : SecondCountableTopology (substSubshift ρ hρ) :=
    TopologicalSpace.Subtype.secondCountableTopology (substSubshift ρ hρ : Set (ℤ → A))
  have hmet := TopologicalSpace.metrizableSpace_of_t3_secondCountable (substSubshift ρ hρ)
  let u : UniformSpace (substSubshift ρ hρ) :=
    TopologicalSpace.pseudoMetrizableSpaceUniformity (substSubshift ρ hρ)
  have hucg : 𝓤[u].IsCountablyGenerated :=
    TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated (substSubshift ρ hρ)
  have hcomp : @CompleteSpace (substSubshift ρ hρ) u :=
    (@completeSpace_iff_isComplete_univ _ u).mpr (@IsCompact.isComplete _ u _ isCompact_univ)
  have hcpm : TopologicalSpace.IsCompletelyPseudoMetrizableSpace (substSubshift ρ hρ) :=
    @TopologicalSpace.IsCompletelyPseudoMetrizableSpace.of_completeSpace_pseudometrizable _ u hcomp
      hucg
  have hir : μ.InnerRegular := inferInstance
  infer_instance

/-- **Unique ergodicity** of `(substSubshift ρ hρ, restrictShift 1)` when `A` is second-countable.
-/
theorem isUniquelyErgodic_substSubshift_of_secondCountable [SecondCountableTopology A]
    {ρ : A → List A} (hρ : Continuous ρ)
    [MeasurableSpace (substSubshift ρ hρ)] [BorelSpace (substSubshift ρ hρ)]
    (hρ_ne : ∀ a, ρ a ≠ []) (hprim : IsPrimitiveSubstitution ρ)
    (hrec : IsRecognizableSubstitution ρ hρ hρ_ne)
    (hqc : (((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ).complexify).IsQuasiCompactOperator) :
    IsUniquelyErgodic ((substSubshift ρ hρ).restrictShift (1 : ℤ)) := by
  obtain ⟨μ₀, ⟨hμ₀_prob, _, hμ₀_mp⟩, huniq⟩ :=
    exists_unique_regular_isProbabilityMeasure_substSubshift hρ hρ_ne hprim hrec hqc
  refine ⟨μ₀, ⟨hμ₀_mp, hμ₀_prob⟩, fun μ ⟨hmp, hprob⟩ ↦ ?_⟩
  have hp := hprob
  exact huniq μ ⟨hprob, regular_of_secondCountable_substSubshift ρ hρ μ, hmp⟩

/-- **Strict ergodicity** of `(substSubshift ρ hρ, restrictShift 1)` when `A` is second-countable.
-/
theorem isStrictlyErgodic_substSubshift_of_secondCountable [SecondCountableTopology A]
    {ρ : A → List A} (hρ : Continuous ρ)
    [MeasurableSpace (substSubshift ρ hρ)] [BorelSpace (substSubshift ρ hρ)]
    (hρ_ne : ∀ a, ρ a ≠ []) (hprim : IsPrimitiveSubstitution ρ)
    (hrec : IsRecognizableSubstitution ρ hρ hρ_ne)
    (hqc : (((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ).complexify).IsQuasiCompactOperator) :
    IsStrictlyErgodic ((substSubshift ρ hρ).restrictShift (1 : ℤ)) := by
  obtain ⟨x₀, hx₀⟩ := substSubshift_nonempty hρ hρ_ne hprim
  have hneS : Nonempty (substSubshift ρ hρ) := ⟨⟨x₀, hx₀⟩⟩
  rw [isStrictlyErgodic_iff]
  exact ⟨(substSubshift ρ hρ).continuous_restrictShift 1,
    isMinimalSubset_substSubshift hρ hρ_ne hprim,
    isUniquelyErgodic_substSubshift_of_secondCountable hρ hρ_ne hprim hrec hqc⟩

/-! ### 4. Continuous Positive-Roof Suspension Flows -/

/-- Existence and uniqueness of a regular flow-invariant Borel probability measure on any
continuous positive-roof suspension over `(substSubshift ρ hρ, substShiftHomeomorph ρ hρ)`. -/
theorem exists_unique_regular_isProbabilityMeasure_substSuspension
    {ρ : A → List A} (hρ : Continuous ρ)
    [MeasurableSpace (substSubshift ρ hρ)] [BorelSpace (substSubshift ρ hρ)]
    (hρ_ne : ∀ a, ρ a ≠ []) (hprim : IsPrimitiveSubstitution ρ)
    (hrec : IsRecognizableSubstitution ρ hρ hρ_ne)
    (hqc : (((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ).complexify).IsQuasiCompactOperator)
    {f : substSubshift ρ hρ → ℝ} (hf : Continuous f) (hf_pos : ∀ x, 0 < f x) :
    ∃! ν : Measure (Dynamics.RoofSuspensionSpace (substShiftHomeomorph ρ hρ) f),
      IsProbabilityMeasure ν ∧ ν.Regular ∧ ∀ t : ℝ, MeasurePreserving
        (Dynamics.roofSuspensionFlow (substShiftHomeomorph ρ hρ) f hf t) ν ν := by
  obtain ⟨μ₀, ⟨hμ₀_prob, hμ₀_reg, hμ₀_mp⟩, huniq⟩ :=
    exists_unique_regular_isProbabilityMeasure_substSubshift hρ hρ_ne hprim hrec hqc
  have hμ₀p := hμ₀_prob; have hμ₀r := hμ₀_reg
  obtain ⟨ε, hε, hflo⟩ := Dynamics.exists_pos_le_of_continuous_pos hf hf_pos
  let σ := substShiftHomeomorph ρ hρ
  refine ⟨MeasureTheory.roofSuspensionMeasure σ μ₀ f,
    ⟨MeasureTheory.isProbabilityMeasure_roofSuspensionMeasure_of_compact σ μ₀ hf hf_pos,
      MeasureTheory.regular_roofSuspensionMeasure σ (μ := μ₀) hf hf_pos, fun t ↦
        Dynamics.measurePreserving_roofSuspensionFlow_roofSuspensionMeasure σ hμ₀_mp hf hε hflo t⟩,
    ?_⟩
  rintro ν ⟨hν_prob, hν_reg, hν_mp⟩; have hνp := hν_prob; have hνr := hν_reg
  obtain ⟨μ, ⟨hμ_prob, hμ_reg, hμ_mp, hν_eq⟩, _⟩ :=
    Dynamics.existsUnique_regular_baseMeasure_of_roofSuspension σ hf hf_pos hν_mp
  rw [hν_eq, huniq μ ⟨hμ_prob, hμ_reg, hμ_mp⟩]

/-- **Unique ergodicity** of any continuous positive-roof suspension flow over
`substSubshift ρ hρ` when `A` is second-countable. -/
theorem isUniquelyErgodic_substSuspension_of_secondCountable [SecondCountableTopology A]
    {ρ : A → List A} (hρ : Continuous ρ)
    [MeasurableSpace (substSubshift ρ hρ)] [BorelSpace (substSubshift ρ hρ)]
    (hρ_ne : ∀ a, ρ a ≠ []) (hprim : IsPrimitiveSubstitution ρ)
    (hrec : IsRecognizableSubstitution ρ hρ hρ_ne)
    (hqc : (((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ).complexify).IsQuasiCompactOperator)
    {f : substSubshift ρ hρ → ℝ} (hf : Continuous f) (hf_pos : ∀ x, 0 < f x) :
    (Dynamics.roofSuspensionFlow (substShiftHomeomorph ρ hρ) f hf).IsUniquelyErgodic := by
  rw [Dynamics.isUniquelyErgodic_roofSuspensionFlow_iff _ hf hf_pos]
  exact isUniquelyErgodic_substSubshift_of_secondCountable hρ hρ_ne hprim hrec hqc

/-- **Strict ergodicity** of any continuous positive-roof suspension flow over
`substSubshift ρ hρ` when `A` is second-countable. -/
theorem isStrictlyErgodic_substSuspension_of_secondCountable [SecondCountableTopology A]
    {ρ : A → List A} (hρ : Continuous ρ)
    [MeasurableSpace (substSubshift ρ hρ)] [BorelSpace (substSubshift ρ hρ)]
    (hρ_ne : ∀ a, ρ a ≠ []) (hprim : IsPrimitiveSubstitution ρ)
    (hrec : IsRecognizableSubstitution ρ hρ hρ_ne)
    (hqc : (((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ).complexify).IsQuasiCompactOperator)
    {f : substSubshift ρ hρ → ℝ} (hf : Continuous f) (hf_pos : ∀ x, 0 < f x) :
    (Dynamics.roofSuspensionFlow (substShiftHomeomorph ρ hρ) f hf).IsStrictlyErgodic := by
  rw [Dynamics.isStrictlyErgodic_roofSuspensionFlow_iff _ hf hf_pos]
  exact isStrictlyErgodic_substSubshift_of_secondCountable hρ hρ_ne hprim hrec hqc

end UniqueErgodicityMain
end SymbolicDynamics.FullShift
