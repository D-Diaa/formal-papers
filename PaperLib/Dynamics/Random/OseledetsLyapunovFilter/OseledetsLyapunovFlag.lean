module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Dynamics.Random.OseledetsLyapunovFilter.ExteriorSingularValues
import PaperLib.Dynamics.Random.OseledetsLyapunovFilter.RaghunathanLyapunovFlag
import PaperLib.Dynamics.Random.OseledetsLyapunovFilter.SubadditiveKingmanErgodic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Dynamics.BirkhoffSum.Basic
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import Mathlib.Order.Monotone.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Oseledets Multiplicative Ergodic Theorem and Lyapunov Filtrations

This module proves Raghunathan's one-sided Oseledets multiplicative ergodic theorem for invertible
real linear cocycles on finite-dimensional real inner product spaces over a measure-preserving
probability space, under standard Lean axioms, building on `ExteriorSingularValues`,
`SubadditiveKingmanErgodic`, and `RaghunathanLyapunovFlag`.

## Main results

- `Dynamics.LivsicOseledetsBSG.raghunathan_deterministic_lyapunovFlag`: deterministic Raghunathan
  Lyapunov filtration theorem packaged as an `OseledetsLyapunovFlag`.
- `Dynamics.LivsicOseledetsBSG.raghunathanOseledets_oneSidedLyapunovFlag`: existence of a
  `T`-equivariant strictly decreasing Lyapunov flag with exact directional Lyapunov limits almost
  everywhere.
- `Dynamics.LivsicOseledetsBSG.oseledets_detLogRate_eq_sumMultiplicity`: Liouville determinant
  growth-rate formula relating `n⁻¹ log |det A^{(n)}(ω)|` to the multiplicity-weighted sum of
  Lyapunov exponents and its global integral.
- `Dynamics.LivsicOseledetsBSG.raghunathanOseledets_ergodic_constantExponents`: almost-everywhere
  constancy of Lyapunov exponents and multiplicities for ergodic base transformations.
-/

public section

namespace Dynamics.LivsicOseledetsBSG

open Filter MeasureTheory
open scoped Topology BigOperators RealInnerProductSpace

/-! ### Section 1: Linear Cocycles, Oseledets Lyapunov Flags, and Uniqueness -/

/-- The `n`-step linear equivalence cocycle `A^{(n)}(ω) = A(T^{n-1} ω) ∘ ⋯ ∘ A(ω)`. -/
@[expose] def linearEquivCocycle {Ω V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : Ω → Ω) (A : Ω → V ≃L[ℝ] V) : ℕ → Ω → V ≃L[ℝ] V
  | 0, _ => ContinuousLinearEquiv.refl ℝ V
  | n + 1, ω => (linearEquivCocycle T A n ω).trans (A (T^[n] ω))

/-- The `n`-step continuous linear operator cocycle `A^{(n)}(ω) : V →L[ℝ] V`. -/
@[expose] def operatorCocycle {Ω V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : Ω → Ω) (A : Ω → V ≃L[ℝ] V) (n : ℕ) (ω : Ω) : V →L[ℝ] V :=
  (linearEquivCocycle T A n ω : V →L[ℝ] V)

@[simp] lemma linearEquivCocycle_zero {Ω V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : Ω → Ω) (A : Ω → V ≃L[ℝ] V) (ω : Ω) :
    linearEquivCocycle T A 0 ω = ContinuousLinearEquiv.refl ℝ V := rfl

@[simp] lemma linearEquivCocycle_succ {Ω V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : Ω → Ω) (A : Ω → V ≃L[ℝ] V) (n : ℕ) (ω : Ω) :
    linearEquivCocycle T A (n + 1) ω = (linearEquivCocycle T A n ω).trans (A (T^[n] ω)) := rfl

@[simp] lemma operatorCocycle_zero {Ω V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : Ω → Ω) (A : Ω → V ≃L[ℝ] V) (ω : Ω) :
    operatorCocycle T A 0 ω = ContinuousLinearMap.id ℝ V := rfl

@[simp] lemma operatorCocycle_succ {Ω V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : Ω → Ω) (A : Ω → V ≃L[ℝ] V) (n : ℕ) (ω : Ω) :
    operatorCocycle T A (n + 1) ω = (A (T^[n] ω) : V →L[ℝ] V).comp (operatorCocycle T A n ω) := rfl

theorem linearEquivCocycle_add {Ω V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : Ω → Ω) (A : Ω → V ≃L[ℝ] V) (m n : ℕ) (ω : Ω) :
    linearEquivCocycle T A (m + n) ω =
      (linearEquivCocycle T A m ω).trans (linearEquivCocycle T A n (T^[m] ω)) := by
  induction n with
  | zero => ext x; simp
  | succ n ih =>
    rw [← Nat.add_assoc, linearEquivCocycle_succ, linearEquivCocycle_succ, ih]
    ext x; simp [Nat.add_comm m n, Function.iterate_add_apply]

theorem operatorCocycle_add {Ω V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : Ω → Ω) (A : Ω → V ≃L[ℝ] V) (m n : ℕ) (ω : Ω) :
    operatorCocycle T A (m + n) ω =
      (operatorCocycle T A n (T^[m] ω)).comp (operatorCocycle T A m ω) := by
  ext x; simp [operatorCocycle, linearEquivCocycle_add]

theorem operatorCocycle_succ_right {Ω V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : Ω → Ω) (A : Ω → V ≃L[ℝ] V) (n : ℕ) (ω : Ω) :
    operatorCocycle T A (n + 1) ω = (operatorCocycle T A n (T ω)).comp (A ω : V →L[ℝ] V) := by
  have h := operatorCocycle_add T A 1 n ω
  rw [Nat.add_comm] at h; ext x; simpa [operatorCocycle] using congrArg (fun f ↦ f x) h

/-- A strictly decreasing filtration `⊤ = V₀ > V₁ > ⋯ > V_r = ⊥` of a real inner product space `V`
paired with strictly decreasing real Lyapunov exponents `λ₀ > λ₁ > ⋯ > λ_{r-1}`. -/
structure OseledetsLyapunovFlag (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  /-- Number of distinct Lyapunov exponents. -/
  numExponents : ℕ
  /-- Strictly decreasing Lyapunov exponents `λ₀ > λ₁ > ⋯ > λ_{r-1}`. -/
  exponent : Fin numExponents → ℝ
  /-- Strictly decreasing flag `⊤ = V₀ > V₁ > ⋯ > V_r = ⊥`. -/
  subspace : Fin (numExponents + 1) → Submodule ℝ V
  /-- The Lyapunov exponents are strictly decreasing. -/
  exponent_strictAnti : StrictAnti exponent
  /-- The top subspace of the filtration is the full space `⊤`. -/
  subspace_zero : subspace 0 = ⊤
  /-- The bottom subspace of the filtration is the zero subspace `⊥`. -/
  subspace_last : subspace (Fin.last numExponents) = ⊥
  /-- The filtration is strictly decreasing. -/
  subspace_strictAnti : StrictAnti subspace

/-- Multiplicity `dim V_j - dim V_{j+1}` of the `j`-th Lyapunov exponent in an Oseledets flag. -/
@[expose] noncomputable def OseledetsLyapunovFlag.multiplicity {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (F : OseledetsLyapunovFlag V) (j : Fin F.numExponents) : ℕ :=
  Module.finrank ℝ (F.subspace j.castSucc) - Module.finrank ℝ (F.subspace j.succ)

lemma OseledetsLyapunovFlag.multiplicity_def {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (F : OseledetsLyapunovFlag V) (j : Fin F.numExponents) :
    F.multiplicity j =
      Module.finrank ℝ (F.subspace j.castSucc) - Module.finrank ℝ (F.subspace j.succ) := rfl

lemma OseledetsLyapunovFlag.subspace_antitone {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (F : OseledetsLyapunovFlag V) : Antitone F.subspace :=
  F.subspace_strictAnti.antitone

theorem OseledetsLyapunovFlag.multiplicity_pos {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (F : OseledetsLyapunovFlag V)
    (j : Fin F.numExponents) : 0 < F.multiplicity j :=
  Nat.sub_pos_of_lt (Submodule.finrank_lt_finrank_of_lt
    (F.subspace_strictAnti Fin.castSucc_lt_succ))

theorem OseledetsLyapunovFlag.numExponents_pos {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Nontrivial V] (F : OseledetsLyapunovFlag V) : 0 < F.numExponents := by
  by_contra h
  have h0 : F.numExponents = 0 := Nat.eq_zero_of_not_pos h
  have hidx : (0 : Fin (F.numExponents + 1)) = Fin.last F.numExponents := by ext; simp [h0]
  exact top_ne_bot (by rw [← F.subspace_zero, hidx, F.subspace_last] : (⊤ : Submodule ℝ V) = ⊥)

theorem OseledetsLyapunovFlag.sum_multiplicity {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (F : OseledetsLyapunovFlag V) :
    ∑ j : Fin F.numExponents, F.multiplicity j = Module.finrank ℝ V := by
  have hsum : ∀ m : ℕ, (hm : m ≤ F.numExponents) →
      ∑ j : Fin m, (Module.finrank ℝ (F.subspace ⟨j.1, by omega⟩) -
        Module.finrank ℝ (F.subspace ⟨j.1 + 1, by omega⟩)) =
      Module.finrank ℝ V - Module.finrank ℝ (F.subspace ⟨m, by omega⟩) := by
    intro m; induction m with
    | zero =>
      intro _; change 0 = Module.finrank ℝ V - Module.finrank ℝ (F.subspace 0)
      rw [F.subspace_zero, finrank_top, Nat.sub_self]
    | succ m ih =>
      intro hm; rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      have h1 := Submodule.finrank_mono (F.subspace_antitone (show (⟨m, by omega⟩ :
        Fin (F.numExponents + 1)) ≤ ⟨m + 1, by omega⟩ from Nat.le_succ m))
      have h2 := Submodule.finrank_le (F.subspace ⟨m, by omega⟩); omega
  have h := hsum F.numExponents le_rfl
  change _ = Module.finrank ℝ V - Module.finrank ℝ (F.subspace (Fin.last F.numExponents)) at h
  rw [F.subspace_last, finrank_bot, Nat.sub_zero] at h
  exact (Finset.sum_congr rfl fun j _ ↦ by rw [OseledetsLyapunovFlag.multiplicity_def]; rfl).trans h

/-- Predicate asserting that `F` is the Oseledets Lyapunov flag for the operator sequence `L`,
meaning every vector in `V_j \ V_{j+1}` achieves exact exponential growth rate `F.exponent j`. -/
def IsOseledetsLyapunovFlag {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (L : ℕ → V →L[ℝ] V) (F : OseledetsLyapunovFlag V) : Prop :=
  ∀ (j : Fin F.numExponents) (v : V),
    v ∈ F.subspace j.castSucc → v ∉ F.subspace j.succ →
      Tendsto (fun n : ℕ ↦ Real.log ‖L n v‖ / (n : ℝ)) atTop (𝓝 (F.exponent j))

@[simp] lemma isOseledetsLyapunovFlag_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (L : ℕ → V →L[ℝ] V) (F : OseledetsLyapunovFlag V) :
    IsOseledetsLyapunovFlag L F ↔
      ∀ (j : Fin F.numExponents) (v : V),
        v ∈ F.subspace j.castSucc → v ∉ F.subspace j.succ →
          Tendsto (fun n : ℕ ↦ Real.log ‖L n v‖ / (n : ℝ)) atTop (𝓝 (F.exponent j)) := Iff.rfl

theorem OseledetsLyapunovFlag.exists_unique_index {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (F : OseledetsLyapunovFlag V) {v : V} (hv : v ≠ 0) :
    ∃! j : Fin F.numExponents, v ∈ F.subspace j.castSucc ∧ v ∉ F.subspace j.succ := by
  classical
  have hS : (Finset.univ.filter fun j : Fin (F.numExponents + 1) ↦ v ∈ F.subspace j).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [F.subspace_zero]; trivial⟩⟩
  let m := (Finset.univ.filter fun j : Fin (F.numExponents + 1) ↦ v ∈ F.subspace j).max' hS
  have hm_mem : v ∈ F.subspace m := (Finset.mem_filter.mp (Finset.max'_mem _ hS)).2
  have hm_lt : m.1 < F.numExponents := by
    by_contra hge
    have hmeq : m = Fin.last F.numExponents := Fin.ext (by simp only [Fin.val_last]; omega)
    rw [hmeq, F.subspace_last] at hm_mem; exact hv (by simpa using hm_mem)
  let j₀ : Fin F.numExponents := ⟨m.1, hm_lt⟩
  have hj₀_not : v ∉ F.subspace j₀.succ := fun hmem ↦ Nat.not_succ_le_self m.1
    (Finset.le_max' _ j₀.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩))
  refine ⟨j₀, ⟨hm_mem, hj₀_not⟩, fun j ⟨hj1, hj2⟩ ↦ ?_⟩
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hj2 (F.subspace_antitone (show j.succ ≤ j₀.castSucc from hlt) hm_mem)
  · exact hj₀_not (F.subspace_antitone (show j₀.succ ≤ j.castSucc from hgt) hj1)

theorem IsOseledetsLyapunovFlag.mem_subspace_iff {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {L : ℕ → V →L[ℝ] V} {F : OseledetsLyapunovFlag V}
    (hF : IsOseledetsLyapunovFlag L F) (j : Fin F.numExponents) (v : V) :
    v ∈ F.subspace j.castSucc ↔
      v = 0 ∨ ∀ ε > 0, ∀ᶠ n : ℕ in atTop, Real.log ‖L n v‖ / (n : ℝ) ≤ F.exponent j + ε := by
  constructor
  · intro hv; by_cases h0 : v = 0
    · exact Or.inl h0
    · right; obtain ⟨j₁, ⟨hv1, hv2⟩, _⟩ := F.exists_unique_index h0
      have hjj : j ≤ j₁ := by
        by_contra hlt; push Not at hlt
        exact hv2 (F.subspace_antitone (show j₁.succ ≤ j.castSucc from hlt) hv)
      intro ε hε
      filter_upwards [(tendsto_order.mp (hF j₁ v hv1 hv2)).2 (F.exponent j₁ + ε) (by linarith)]
        with n hn
      linarith [F.exponent_strictAnti.antitone hjj]
  · rintro (rfl | hbound)
    · exact Submodule.zero_mem _
    · by_cases h0 : v = 0
      · exact h0 ▸ Submodule.zero_mem _
      · obtain ⟨j₁, ⟨hv1, hv2⟩, _⟩ := F.exists_unique_index h0
        by_cases hjj : j ≤ j₁
        · exact F.subspace_antitone (show j.castSucc ≤ j₁.castSucc from hjj) hv1
        · exfalso; push Not at hjj; have hlt := F.exponent_strictAnti hjj
          set ε := (F.exponent j₁ - F.exponent j) / 3
          have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by norm_num)
          obtain ⟨n, hn1, hn2⟩ := (((tendsto_order.mp (hF j₁ v hv1 hv2)).1
            (F.exponent j₁ - ε) (by linarith)).and (hbound ε hε)).exists
          dsimp only [ε] at hn1 hn2; linarith

private theorem eq_of_strictAnti_range_eq {r : ℕ} {f₁ f₂ : Fin r → ℝ}
    (h₁ : StrictAnti f₁) (h₂ : StrictAnti f₂) (hr : Set.range f₁ = Set.range f₂) : f₁ = f₂ := by
  have hle : ∀ {g₁ g₂ : Fin r → ℝ}, StrictAnti g₁ → StrictAnti g₂ →
      Set.range g₁ ⊆ Set.range g₂ → ∀ i : Fin r, g₁ i ≤ g₂ i := by
    intro g₁ g₂ hg₁ hg₂ hsub i; by_contra hgt; push Not at hgt
    have himg : (Finset.Iic i).image g₁ ⊆ (Finset.Iio i).image g₂ := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      obtain ⟨k, hk⟩ := hsub ⟨j, rfl⟩
      have hki : k < i := by
        by_contra hge; push Not at hge
        linarith [hg₂.antitone hge, hg₁.antitone (Finset.mem_Iic.mp hj)]
      exact Finset.mem_image.mpr ⟨k, Finset.mem_Iio.mpr hki, hk⟩
    have hc := Finset.card_le_card himg
    rw [Finset.card_image_of_injective _ hg₁.injective,
      Finset.card_image_of_injective _ hg₂.injective, Fin.card_Iic, Fin.card_Iio] at hc; omega
  funext i; exact le_antisymm (hle h₁ h₂ hr.subset i) (hle h₂ h₁ hr.symm.subset i)

/-- Any two Oseledets Lyapunov flags for the same operator sequence `(L n)` have identical
number of exponents, exponents, filtration subspaces, and multiplicities. -/
theorem isOseledetsLyapunovFlag_eq_data
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {L : ℕ → V →L[ℝ] V}
    {F₁ F₂ : OseledetsLyapunovFlag V}
    (hF₁ : IsOseledetsLyapunovFlag L F₁) (hF₂ : IsOseledetsLyapunovFlag L F₂) :
    ∃ hnum : F₁.numExponents = F₂.numExponents,
      (∀ j : Fin F₁.numExponents, F₁.exponent j = F₂.exponent (j.cast hnum)) ∧
      (∀ j : Fin (F₁.numExponents + 1),
        F₁.subspace j = F₂.subspace (j.cast (congrArg (· + 1) hnum))) ∧
      (∀ j : Fin F₁.numExponents, F₁.multiplicity j = F₂.multiplicity (j.cast hnum)) := by
  have hsub_range : ∀ {G₁ G₂ : OseledetsLyapunovFlag V},
      IsOseledetsLyapunovFlag L G₁ → IsOseledetsLyapunovFlag L G₂ →
      Set.range G₁.exponent ⊆ Set.range G₂.exponent := by
    rintro G₁ G₂ hG₁ hG₂ _ ⟨j₁, rfl⟩
    obtain ⟨v, hv1, hv2⟩ := IsConcreteLE.exists_of_lt (G₁.subspace_strictAnti Fin.castSucc_lt_succ)
    obtain ⟨j₂, ⟨hw1, hw2⟩, _⟩ := G₂.exists_unique_index (fun h0 ↦ hv2 (h0 ▸ Submodule.zero_mem _))
    exact ⟨j₂, tendsto_nhds_unique (hG₂ j₂ v hw1 hw2) (hG₁ j₁ v hv1 hv2)⟩
  have hrange : Set.range F₁.exponent = Set.range F₂.exponent :=
    Set.Subset.antisymm (hsub_range hF₁ hF₂) (hsub_range hF₂ hF₁)
  have hnum : F₁.numExponents = F₂.numExponents := by
    have hc : (Finset.univ.image F₁.exponent).card = (Finset.univ.image F₂.exponent).card :=
      congrArg Finset.card (Finset.coe_injective (by simpa using hrange))
    simpa [Finset.card_image_of_injective _ F₁.exponent_strictAnti.injective,
      Finset.card_image_of_injective _ F₂.exponent_strictAnti.injective] using hc
  have hexp : ∀ j : Fin F₁.numExponents, F₁.exponent j = F₂.exponent (j.cast hnum) := by
    refine congrFun (eq_of_strictAnti_range_eq F₁.exponent_strictAnti
      (fun a b hab ↦ F₂.exponent_strictAnti hab) ?_)
    rw [hrange]; ext x
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.cast hnum.symm, by simpa using hj⟩, fun ⟨j, hj⟩ ↦ ⟨j.cast hnum, hj⟩⟩
  have hsub : ∀ j : Fin (F₁.numExponents + 1),
      F₁.subspace j = F₂.subspace (j.cast (congrArg (· + 1) hnum)) := by
    intro j; by_cases hj : j.1 < F₁.numExponents
    · let j' : Fin F₁.numExponents := ⟨j.1, hj⟩
      have h1 : j = j'.castSucc := Fin.ext rfl
      have h2 : j.cast (congrArg (· + 1) hnum) = (j'.cast hnum).castSucc := Fin.ext rfl
      rw [h2, h1]; ext v; rw [hF₁.mem_subspace_iff, hF₂.mem_subspace_iff, hexp j']
    · have h1 : j = Fin.last F₁.numExponents := Fin.ext (by simp only [Fin.val_last]; omega)
      have h2 : j.cast (congrArg (· + 1) hnum) = Fin.last F₂.numExponents :=
        Fin.ext (by simp only [Fin.val_cast, Fin.val_last]; omega)
      rw [h2, h1, F₁.subspace_last, F₂.subspace_last]
  refine ⟨hnum, hexp, hsub, fun j ↦ ?_⟩
  rw [OseledetsLyapunovFlag.multiplicity_def, OseledetsLyapunovFlag.multiplicity_def,
    hsub j.castSucc, hsub j.succ]; rfl

theorem IsOseledetsLyapunovFlag.sum_multiplicity_mul_exponent_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {L : ℕ → V →L[ℝ] V} {F₁ F₂ : OseledetsLyapunovFlag V}
    (hF₁ : IsOseledetsLyapunovFlag L F₁) (hF₂ : IsOseledetsLyapunovFlag L F₂) :
    ∑ j : Fin F₁.numExponents, (F₁.multiplicity j : ℝ) * F₁.exponent j =
      ∑ j : Fin F₂.numExponents, (F₂.multiplicity j : ℝ) * F₂.exponent j := by
  obtain ⟨hnum, hexp, _, hmult⟩ := isOseledetsLyapunovFlag_eq_data hF₁ hF₂
  refine Fintype.sum_equiv (finCongr hnum) _ _ fun j ↦ ?_
  rw [hmult j, hexp j]; rfl

/-! ### Section 2: Deterministic Raghunathan Filtration via Singular-Value Projections -/

/-- Deterministic Raghunathan multiplicative ergodic theorem packaged as an
`OseledetsLyapunovFlag`: if `B n` has subexponential step growth and the normalized log singular
values of `P n = B (n - 1) ∘ ⋯ ∘ B 0` converge to `μ i`, then there exists an Oseledets Lyapunov
flag `F` for `P` whose exponents and multiplicities match those of `μ`. -/
theorem raghunathan_deterministic_lyapunovFlag
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Nontrivial V] (B : ℕ → V ≃L[ℝ] V)
    (hB_subexp : Tendsto (fun n : ℕ ↦ (Real.posLog ‖(B n : V →L[ℝ] V)‖ +
      Real.posLog ‖((B n).symm : V →L[ℝ] V)‖) / (n : ℝ)) atTop (𝓝 0))
    (μ : Fin (Module.finrank ℝ V) → ℝ) (hμ_anti : Antitone μ)
    (hσ_lim : ∀ i : Fin (Module.finrank ℝ V), Tendsto (fun n : ℕ ↦
      Real.log (((Nat.rec (ContinuousLinearEquiv.refl ℝ V)
        (fun k acc ↦ acc.trans (B k)) n : V ≃L[ℝ] V) : V →ₗ[ℝ] V).singularValues i) /
        (n : ℝ)) atTop (𝓝 (μ i))) :
    let P : ℕ → V ≃L[ℝ] V :=
      fun n ↦ Nat.rec (ContinuousLinearEquiv.refl ℝ V) (fun k acc ↦ acc.trans (B k)) n
    ∃ F : OseledetsLyapunovFlag V,
      IsOseledetsLyapunovFlag (fun n ↦ (P n).toContinuousLinearMap) F ∧
      Set.range F.exponent = Set.range μ ∧
      ∀ j : Fin F.numExponents, F.multiplicity j =
        (Finset.univ.filter fun i : Fin (Module.finrank ℝ V) ↦ μ i = F.exponent j).card := by
  intro P
  obtain ⟨r, lamExp, V_sub, hlam_anti, hV_zero, hV_last, hV_strictAnti, hgrowth, hrange, hmult⟩ :=
    raghunathan_deterministic_filtration B hB_subexp μ hμ_anti hσ_lim
  exact ⟨⟨r, lamExp, V_sub, hlam_anti, hV_zero, hV_last, hV_strictAnti⟩, hgrowth, hrange, hmult⟩

/-! ### Section 3: Stochastic Oseledets Multiplicative Ergodic Theorem -/

private lemma linearEquivCocycle_eq_natRec {Ω V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : Ω → Ω) (A : Ω → V ≃L[ℝ] V) (ω : Ω) (n : ℕ) : linearEquivCocycle T A n ω =
      Nat.rec (ContinuousLinearEquiv.refl ℝ V) (fun k acc ↦ acc.trans (A (T^[k] ω))) n := by
  induction n with | zero => rfl | succ n ih => simp only [linearEquivCocycle_succ, ih]

private lemma natRec_toCLM_eq {Ω V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : Ω → Ω) (A : Ω → V ≃L[ℝ] V) (ω : Ω) (n : ℕ) :
    (Nat.rec (motive := fun _ ↦ V ≃L[ℝ] V) (ContinuousLinearEquiv.refl ℝ V)
      (fun k acc ↦ acc.trans (A (T^[k] ω))) n).toContinuousLinearMap = operatorCocycle T A n ω := by
  ext x; exact congrArg (fun e : V ≃L[ℝ] V ↦ e x) (linearEquivCocycle_eq_natRec T A ω n).symm

private lemma natRec_toLinearMap_eq {Ω V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : Ω → Ω) (A : Ω → V ≃L[ℝ] V) (ω : Ω) (n : ℕ) :
    ((Nat.rec (motive := fun _ ↦ V ≃L[ℝ] V) (ContinuousLinearEquiv.refl ℝ V)
      (fun k acc ↦ acc.trans (A (T^[k] ω))) n : V ≃L[ℝ] V) : V →ₗ[ℝ] V) =
      ((operatorCocycle T A n ω : V →L[ℝ] V) : V →ₗ[ℝ] V) := by
  ext x; exact congrArg (fun e : V ≃L[ℝ] V ↦ e x) (linearEquivCocycle_eq_natRec T A ω n).symm

private lemma posLog_cocycle_le_birkhoffSum
    {Ω V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]
    (T : Ω → Ω) (A : Ω → V ≃L[ℝ] V) (n : ℕ) (ω : Ω) : Real.posLog ‖operatorCocycle T A n ω‖ ≤
      birkhoffSum T (fun x ↦ Real.posLog ‖(A x : V →L[ℝ] V)‖) n ω := by
  induction n with
  | zero => simp [operatorCocycle_zero, ContinuousLinearMap.norm_id]
  | succ n ih =>
    rw [operatorCocycle_succ, birkhoffSum_succ_apply]
    have h1 := (Real.posLog_le_posLog (le_trans (by norm_num) (norm_nonneg _))
      (ContinuousLinearMap.opNorm_comp_le (A (T^[n] ω) : V →L[ℝ] V)
        (operatorCocycle T A n ω))).trans Real.posLog_mul
    linarith

private lemma posLog_symm_cocycle_le_birkhoffSum
    {Ω V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]
    (T : Ω → Ω) (A : Ω → V ≃L[ℝ] V) (n : ℕ) (ω : Ω) :
    Real.posLog ‖((linearEquivCocycle T A n ω).symm : V →L[ℝ] V)‖ ≤
      birkhoffSum T (fun x ↦ Real.posLog ‖((A x).symm : V →L[ℝ] V)‖) n ω := by
  induction n with
  | zero => simp [linearEquivCocycle_zero, ContinuousLinearMap.norm_id]
  | succ n ih =>
    rw [linearEquivCocycle_succ, birkhoffSum_succ_apply]
    have hcomp : (((linearEquivCocycle T A n ω).trans (A (T^[n] ω))).symm : V →L[ℝ] V) =
        ((linearEquivCocycle T A n ω).symm : V →L[ℝ] V).comp
          ((A (T^[n] ω)).symm : V →L[ℝ] V) := by ext x; simp
    have hnorm : ‖(((linearEquivCocycle T A n ω).trans (A (T^[n] ω))).symm : V →L[ℝ] V)‖ ≤
        ‖((linearEquivCocycle T A n ω).symm : V →L[ℝ] V)‖ * ‖((A (T^[n] ω)).symm : V →L[ℝ] V)‖ := by
      simpa [hcomp] using ContinuousLinearMap.opNorm_comp_le
        ((linearEquivCocycle T A n ω).symm : V →L[ℝ] V) ((A (T^[n] ω)).symm : V →L[ℝ] V)
    have h1 := (Real.posLog_le_posLog (le_trans (by norm_num) (norm_nonneg _)) hnorm).trans
      Real.posLog_mul
    linarith

private lemma measurable_clm_norms_of_inner
    {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (L : Ω → V →L[ℝ] V)
    (hL : ∀ u v : V, Measurable (fun ω ↦ ⟪u, L ω v⟫)) :
    Measurable (fun ω ↦ ‖L ω‖) ∧
      ∀ k : ℕ, Measurable (fun ω ↦
        ‖(exteriorPower.map k (L ω : V →ₗ[ℝ] V)).toContinuousLinearMap‖) := by
  let _ : MeasurableSpace (V →L[ℝ] V) := borel (V →L[ℝ] V)
  have _ : BorelSpace (V →L[ℝ] V) := ⟨rfl⟩
  let d := Module.finrank ℝ V
  let b : OrthonormalBasis (Fin d) ℝ V := stdOrthonormalBasis ℝ V
  let coord : Fin d → (V →L[ℝ] ℝ) := fun j ↦
    (EuclideanSpace.proj j).comp (b.repr : V →L[ℝ] EuclideanSpace ℝ (Fin d))
  let recCLM : (Fin d → Fin d → ℝ) → (V →L[ℝ] V) := fun m ↦
    ∑ i : Fin d, ∑ j : Fin d, (m i j) • ((coord j).smulRight (b i))
  have hrec_cont : Continuous recCLM := by
    have hsum : ∀ (s : Finset (Fin d)) (f : Fin d → (Fin d → Fin d → ℝ) → (V →L[ℝ] V)),
        (∀ i ∈ s, Continuous (f i)) → Continuous fun m ↦ ∑ i ∈ s, f i m := fun s f hf ↦ by
      classical induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert i s hi ih =>
        simp_rw [Finset.sum_insert hi]
        exact (hf i (Finset.mem_insert_self i s)).add
          (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    exact hsum _ _ fun i _ ↦ hsum _ _ fun j _ ↦ continuous_smul.comp
      (((continuous_apply j).comp (continuous_apply i)).prodMk continuous_const)
  have hrec_eq : ∀ T0 : V →L[ℝ] V, recCLM (fun i j ↦ ⟪b i, T0 (b j)⟫) = T0 := fun T0 ↦ by
    ext x; dsimp only [recCLM]
    have hcoord : ∀ j y, coord j y = b.repr y j := fun _ _ ↦ rfl
    simp only [sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hcoord]
    have hinner : ∀ i : Fin d,
        (∑ j : Fin d, ⟪b i, T0 (b j)⟫ • b.repr x j • b i) = ⟪b i, T0 x⟫ • b i := fun i ↦ by
      have h1 : ∀ j : Fin d, ⟪b i, T0 (b j)⟫ • b.repr x j • b i =
          (⟪b i, b.repr x j • T0 (b j)⟫) • b i := fun j ↦ by
        rw [smul_smul, real_inner_smul_right, mul_comm]
      simp_rw [h1, ← Finset.sum_smul, ← inner_sum, ← map_smul, ← map_sum, b.sum_repr x]
    have hr : ∀ i : Fin d, ⟪b i, T0 x⟫ = b.repr (T0 x) i :=
      fun i ↦ (b.repr_apply_apply (T0 x) i).symm
    simp_rw [hinner, hr]; exact b.sum_repr (T0 x)
  have hmat_meas : Measurable (fun ω (i j : Fin d) ↦ ⟪b i, L ω (b j)⟫) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ hL (b i) (b j)
  have hL_meas : Measurable L := by
    rw [show L = fun ω ↦ recCLM (fun i j ↦ ⟪b i, L ω (b j)⟫) from
      funext fun ω ↦ (hrec_eq (L ω)).symm]
    exact hrec_cont.measurable.comp hmat_meas
  refine ⟨continuous_norm.measurable.comp hL_meas, fun k ↦ ?_⟩
  exact (continuous_norm.comp (continuous_exteriorPowerMap_toCLM k)).measurable.comp hL_meas

private lemma cocycle_measurability_facts
    {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (T : Ω → Ω) (hT_meas : Measurable T) (A : Ω → V ≃L[ℝ] V)
    (hA_meas : ∀ u v : V, Measurable (fun ω ↦ ⟪u, A ω v⟫)) :
    Measurable (fun ω ↦ ‖(A ω : V →L[ℝ] V)‖) ∧
      Measurable (fun ω ↦ ‖((A ω).symm : V →L[ℝ] V)‖) ∧
      Measurable (fun ω ↦ LinearMap.det ((A ω : V →L[ℝ] V) : V →ₗ[ℝ] V)) ∧
      ∀ (k n : ℕ), Measurable (fun ω ↦
        ‖(exteriorPower.map k
          ((operatorCocycle T A n ω : V →L[ℝ] V) : V →ₗ[ℝ] V)).toContinuousLinearMap‖) := by
  let d := Module.finrank ℝ V
  let b : OrthonormalBasis (Fin d) ℝ V := stdOrthonormalBasis ℝ V
  let M : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω ↦ Matrix.of fun i j ↦ ⟪b i, A ω (b j)⟫
  let N : Ω → Matrix (Fin d) (Fin d) ℝ :=
    fun ω ↦ LinearMap.toMatrix b.toBasis b.toBasis ((A ω).symm : V →ₗ[ℝ] V)
  have hM_eq : ∀ ω,
      LinearMap.toMatrix b.toBasis b.toBasis ((A ω : V →L[ℝ] V) : V →ₗ[ℝ] V) = M ω := by
    intro ω; ext i j; simp [M, LinearMap.toMatrix_apply, b.repr_apply_apply]
  have hMN : ∀ ω, M ω * N ω = 1 := fun ω ↦ by
    rw [← hM_eq ω, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id b.toBasis]
    congr 1; ext x; simp
  have hdet_eq : ∀ ω, LinearMap.det ((A ω : V →L[ℝ] V) : V →ₗ[ℝ] V) = (M ω).det := fun ω ↦ by
    rw [← LinearMap.det_toMatrix b.toBasis, hM_eq ω]
  have hdet_mat_meas : ∀ (E : Ω → Matrix (Fin d) (Fin d) ℝ),
      (∀ i j, Measurable (fun ω ↦ E ω i j)) → Measurable (fun ω ↦ (E ω).det) := fun E hE ↦ by
    simp_rw [Matrix.det_apply']
    exact Finset.measurable_sum _ fun σ _ ↦
      (Finset.measurable_prod _ fun i _ ↦ hE (σ i) i).const_mul _
  have hM_meas : ∀ i j, Measurable (fun ω ↦ M ω i j) := fun i j ↦ hA_meas (b i) (b j)
  have hdetM_meas : Measurable (fun ω ↦ (M ω).det) := hdet_mat_meas M hM_meas
  have hN_eq : ∀ ω i j, N ω i j = (M ω).det⁻¹ * (M ω).adjugate i j := fun ω i j ↦ by
    have hdet_ne : (M ω).det ≠ 0 :=
      left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hMN ω, Matrix.det_one])
    have hadj : (M ω).adjugate = (M ω).det • N ω := by
      calc (M ω).adjugate = (M ω).adjugate * (M ω * N ω) := by rw [hMN ω, Matrix.mul_one]
        _ = ((M ω).adjugate * M ω) * N ω := by rw [Matrix.mul_assoc]
        _ = ((M ω).det • (1 : Matrix (Fin d) (Fin d) ℝ)) * N ω := by rw [Matrix.adjugate_mul]
        _ = (M ω).det • N ω := by rw [Matrix.smul_mul, Matrix.one_mul]
    have hij := congrArg (fun X : Matrix (Fin d) (Fin d) ℝ ↦ X i j) hadj
    simp only [Matrix.smul_apply, smul_eq_mul] at hij; rw [hij]; field_simp [hdet_ne]
  have hN_meas : ∀ i j, Measurable (fun ω ↦ N ω i j) := fun i j ↦ by
    simp_rw [hN_eq _ i j]; refine hdetM_meas.inv.mul ?_; simp_rw [Matrix.adjugate_apply]
    refine hdet_mat_meas (fun ω ↦ (M ω).updateRow j (Pi.single i 1)) fun r c ↦ ?_
    by_cases hr : r = j
    · subst hr; simp [Matrix.updateRow_self]
    · simp only [Matrix.updateRow_ne hr]; exact hM_meas r c
  have hAsymm_inner : ∀ u v : V, Measurable (fun ω ↦ ⟪u, (A ω).symm v⟫) := fun u v ↦ by
    have heq : ∀ ω, ⟪u, (A ω).symm v⟫ =
        ∑ i : Fin d, ∑ j : Fin d, b.repr u i * b.repr v j * N ω i j := fun ω ↦ by
      conv_lhs => rw [← b.sum_repr u, ← b.sum_repr v, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum, inner_sum]; simp_rw [real_inner_smul_left, map_smul, real_inner_smul_right]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hNij : N ω i j = ⟪b i, (A ω).symm (b j)⟫ := by
        simp [N, LinearMap.toMatrix_apply, b.repr_apply_apply]
      rw [hNij]; ring
    simp_rw [heq]
    exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      (hN_meas i j).const_mul _
  have hcocycle_inner : ∀ n u v, Measurable (fun ω ↦ ⟪u, operatorCocycle T A n ω v⟫) := by
    intro n; induction n with
    | zero => intro u v; simp [operatorCocycle_zero, measurable_const]
    | succ n ih =>
      intro u v
      have heq : ∀ ω, ⟪u, operatorCocycle T A (n + 1) ω v⟫ =
          ∑ k : Fin d, ⟪b k, operatorCocycle T A n ω v⟫ * ⟪u, A (T^[n] ω) (b k)⟫ := fun ω ↦ by
        have hsum : operatorCocycle T A n ω v =
            ∑ k : Fin d, ⟪b k, operatorCocycle T A n ω v⟫ • b k := by
          simp_rw [← b.repr_apply_apply]; exact (b.sum_repr _).symm
        conv_lhs =>
          rw [operatorCocycle_succ, ContinuousLinearMap.comp_apply, hsum, map_sum, inner_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, real_inner_smul_right]; rfl
      simp_rw [heq]
      exact Finset.measurable_sum _ fun k _ ↦
        (ih (b k) v).mul ((hA_meas u (b k)).comp (hT_meas.iterate n))
  refine ⟨(measurable_clm_norms_of_inner (fun ω ↦ (A ω : V →L[ℝ] V)) hA_meas).1,
    (measurable_clm_norms_of_inner (fun ω ↦ ((A ω).symm : V →L[ℝ] V)) hAsymm_inner).1,
    by simp_rw [hdet_eq]; exact hdetM_meas,
    fun k n ↦ (measurable_clm_norms_of_inner (operatorCocycle T A n) (hcocycle_inner n)).2 k⟩

private lemma abs_det_cocycle_eq_prod
    {Ω V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (T : Ω → Ω) (A : Ω → V ≃L[ℝ] V) (n : ℕ) (ω : Ω) :
    |LinearMap.det ((operatorCocycle T A n ω : V →L[ℝ] V) : V →ₗ[ℝ] V)| =
      ∏ k ∈ Finset.range n, |LinearMap.det ((A (T^[k] ω) : V →L[ℝ] V) : V →ₗ[ℝ] V)| := by
  induction n with
  | zero => simp [operatorCocycle_zero]
  | succ n ih =>
    have hcomp : (((A (T^[n] ω) : V →L[ℝ] V).comp (operatorCocycle T A n ω) : V →L[ℝ] V) :
        V →ₗ[ℝ] V) = ((A (T^[n] ω) : V →L[ℝ] V) : V →ₗ[ℝ] V).comp
          ((operatorCocycle T A n ω : V →L[ℝ] V) : V →ₗ[ℝ] V) := rfl
    rw [operatorCocycle_succ, hcomp, LinearMap.det_comp, abs_mul,
      Finset.prod_range_succ, ih, mul_comm]

private lemma log_abs_det_cocycle_eq_birkhoffSum
    {Ω V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (T : Ω → Ω) (A : Ω → V ≃L[ℝ] V) (n : ℕ) (ω : Ω) :
    Real.log |LinearMap.det ((operatorCocycle T A n ω : V →L[ℝ] V) : V →ₗ[ℝ] V)| =
      birkhoffSum T (fun x ↦ Real.log |LinearMap.det ((A x : V →L[ℝ] V) : V →ₗ[ℝ] V)|) n ω := by
  rw [abs_det_cocycle_eq_prod, Real.log_prod]; · rfl
  intro k _
  have h1 : LinearMap.det ((A (T^[k] ω) : V →L[ℝ] V) : V →ₗ[ℝ] V) *
      LinearMap.det (((A (T^[k] ω)).symm : V →L[ℝ] V) : V →ₗ[ℝ] V) = 1 := by
    rw [← LinearMap.det_comp]; simp
  exact abs_ne_zero.mpr (left_ne_zero_of_mul_eq_one h1)

private noncomputable def defaultOseledetsLyapunovFlag
    (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Nontrivial V] :
    OseledetsLyapunovFlag V :=
  { numExponents := 1, exponent := fun _ ↦ 0, subspace := fun j ↦ if j = 0 then ⊤ else ⊥
    exponent_strictAnti := fun a b hab ↦ by exfalso; omega
    subspace_zero := by simp, subspace_last := by simp [Fin.last]
    subspace_strictAnti := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | simp }

private lemma fin_sum_sub_telescope (d : ℕ) (g : ℕ → ℝ) (hg0 : g 0 = 0) :
    ∑ i : Fin d, (g (i.1 + 1) - g i.1) = g d := by
  induction d with | zero => simp [hg0] | succ d ih => rw [Fin.sum_univ_castSucc]; simp [ih]

private lemma sum_multiplicity_mul_exponent_eq_sum
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (F : OseledetsLyapunovFlag V) (μ : Fin (Module.finrank ℝ V) → ℝ)
    (hrange : Set.range F.exponent = Set.range μ)
    (hmult : ∀ j : Fin F.numExponents, F.multiplicity j =
      (Finset.univ.filter fun i : Fin (Module.finrank ℝ V) ↦ μ i = F.exponent j).card) :
    ∑ j : Fin F.numExponents, (F.multiplicity j : ℝ) * F.exponent j =
      ∑ i : Fin (Module.finrank ℝ V), μ i := by
  classical
  let B : Fin F.numExponents → Finset (Fin (Module.finrank ℝ V)) :=
    fun j ↦ Finset.univ.filter fun i ↦ μ i = F.exponent j
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin F.numExponents))) B :=
    fun a _ b _ hab ↦ by
      change Disjoint (B a) (B b); rw [Finset.disjoint_left]; intro i ha hb
      exact hab (F.exponent_strictAnti.injective
        ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2))
  have huniv : Finset.univ.biUnion B = Finset.univ := by
    ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, B, Finset.mem_filter]
    exact ⟨fun _ ↦ trivial, fun _ ↦
      let ⟨j, hj⟩ := hrange.symm.subset ⟨i, rfl⟩; ⟨j, hj.symm⟩⟩
  rw [Finset.sum_congr rfl fun j _ ↦ by rw [hmult j, ← nsmul_eq_mul, ← Finset.sum_const],
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i hi ↦
      (Finset.mem_filter.mp hi).2.symm, ← Finset.sum_biUnion hdisj, huniv]

private theorem oseledets_kingman_system
    {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    (A : Ω → V ≃L[ℝ] V)
    (hA_meas : ∀ u v : V, Measurable (fun ω ↦ ⟪u, A ω v⟫))
    (hA_int : Integrable (fun ω ↦ Real.posLog ‖(A ω : V →L[ℝ] V)‖) μ)
    (hA_symm_int : Integrable (fun ω ↦ Real.posLog ‖((A ω).symm : V →L[ℝ] V)‖) μ) :
    let H₀ : Ω → ℝ := fun ω ↦
      Real.posLog ‖(A ω : V →L[ℝ] V)‖ + Real.posLog ‖((A ω).symm : V →L[ℝ] V)‖
    ∃ μ_exp : Fin (Module.finrank ℝ V) → Ω → ℝ,
      (∀ i, Integrable (μ_exp i) μ) ∧
      (∀ i, ∀ᵐ ω ∂μ, μ_exp i (T ω) = μ_exp i ω) ∧
      (∀ᵐ ω ∂μ, Antitone (fun i ↦ μ_exp i ω)) ∧
      (∀ᵐ ω ∂μ, ∀ i : Fin (Module.finrank ℝ V), Tendsto (fun n : ℕ ↦
        Real.log (((operatorCocycle T A n ω : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues i) /
          (n : ℝ)) atTop (𝓝 (μ_exp i ω))) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ H₀ (T^[n] ω) / (n : ℝ)) atTop (𝓝 0)) ∧
      Integrable (fun ω ↦ Real.log |LinearMap.det ((A ω : V →L[ℝ] V) : V →ₗ[ℝ] V)|) μ ∧
      (∫ ω, (∑ i : Fin (Module.finrank ℝ V), μ_exp i ω) ∂μ =
        ∫ ω, Real.log |LinearMap.det ((A ω : V →L[ℝ] V) : V →ₗ[ℝ] V)| ∂μ) := by
  intro H₀
  let d := Module.finrank ℝ V
  obtain ⟨hAn_meas, hAsymmn_meas, hdetA_meas, hExt_meas⟩ :=
    cocycle_measurability_facts T hT.measurable A hA_meas
  have hH₀_meas : Measurable H₀ :=
    (Real.continuous_posLog.measurable.comp hAn_meas).add
      (Real.continuous_posLog.measurable.comp hAsymmn_meas)
  have hH₀_int : Integrable H₀ μ := hA_int.add hA_symm_int
  have hH₀_nn : ∀ ω, 0 ≤ H₀ ω := fun ω ↦ add_nonneg Real.posLog_nonneg Real.posLog_nonneg
  have hB_ae : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ H₀ (T^[n] ω) / (n : ℝ)) atTop (𝓝 0) :=
    ae_tendsto_iterate_div_zero hT hH₀_int hH₀_nn
  let F_k : ℕ → ℕ → Ω → ℝ := fun k n ω ↦
    ∑ i ∈ Finset.range k,
      Real.log (((operatorCocycle T A n ω : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues i)
  have hF_ext : ∀ k ≤ d, ∀ n ω,
      F_k k n ω = Real.log ‖(exteriorPower.map k
        ((operatorCocycle T A n ω : V →L[ℝ] V) : V →ₗ[ℝ] V)).toContinuousLinearMap‖ := by
    intro k hk n ω
    dsimp only [F_k]
    rw [norm_exteriorPowerMap_eq_prod_singularValues _ hk, Real.log_prod]
    intro i hi
    exact ((linearEquivCocycle T A n ω :
      V →ₗ[ℝ] V).injective_iff_forall_lt_finrank_singularValues_pos.mp
      (linearEquivCocycle T A n ω).injective i (lt_of_lt_of_le (Finset.mem_range.mp hi) hk)).ne'
  have hF_kingman : ∀ k : ℕ, k ≤ d →
      ∃ g : Ω → ℝ, Integrable g μ ∧ (∀ᵐ ω ∂μ, g (T ω) = g ω) ∧
        ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ F_k k n ω / (n : ℝ)) atTop (𝓝 (g ω)) := by
    intro k hk
    by_cases hk0 : k = 0
    · refine ⟨fun _ ↦ 0, integrable_zero _ _ _, ae_of_all _ fun _ ↦ rfl, ae_of_all _ fun ω ↦ ?_⟩
      simp [F_k, hk0]
    · have hFmeas : ∀ n, Measurable (F_k k n) := fun n ↦ by
        rw [show F_k k n = fun ω ↦ Real.log ‖(exteriorPower.map k
          ((operatorCocycle T A n ω : V →L[ℝ] V) : V →ₗ[ℝ] V)).toContinuousLinearMap‖ from
          funext fun ω ↦ hF_ext k hk n ω]
        exact Real.measurable_log.comp (hExt_meas k n)
      have hF0 : ∀ ω, F_k k 0 ω = 0 := fun ω ↦ Finset.sum_eq_zero fun i hi ↦ by
        have hbd := singularValue_bounds_of_equiv (ContinuousLinearEquiv.refl ℝ V)
          (lt_of_lt_of_le (Finset.mem_range.mp hi) hk)
        have hid : ((ContinuousLinearEquiv.refl ℝ V : V ≃L[ℝ] V) : V →ₗ[ℝ] V) =
            LinearMap.id := by ext x; rfl
        simp only [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.norm_id, hid] at hbd
        have h1 : (LinearMap.id : V →ₗ[ℝ] V).singularValues i = 1 :=
          le_antisymm hbd.2.2 (by simpa using hbd.2.1)
        change Real.log ((LinearMap.id : V →ₗ[ℝ] V).singularValues i) = 0; rw [h1, Real.log_one]
      have hFsub : ∀ m n ω, F_k k (m + n) ω ≤ F_k k m ω + F_k k n (T^[m] ω) := fun m n ω ↦ by
        have hcomp : ((linearEquivCocycle T A (m + n) ω : V →L[ℝ] V) : V →ₗ[ℝ] V) =
            ((linearEquivCocycle T A n (T^[m] ω) : V →L[ℝ] V) : V →ₗ[ℝ] V).comp
              ((linearEquivCocycle T A m ω : V →L[ℝ] V) : V →ₗ[ℝ] V) := by
          ext x
          simpa [operatorCocycle] using congrArg (fun f ↦ f x) (operatorCocycle_add T A m n ω)
        dsimp only [F_k, operatorCocycle]; rw [add_comm (∑ i ∈ Finset.range k, _), hcomp]
        exact exteriorPower_singularValue_subadditive
          (linearEquivCocycle T A m ω).injective
          (linearEquivCocycle T A n (T^[m] ω)).injective hk
      have hFdom : ∀ n ω, |F_k k n ω| ≤ birkhoffSum T (fun x ↦ (k : ℝ) * H₀ x) n ω := fun n ω ↦ by
        calc |F_k k n ω|
            ≤ ∑ i ∈ Finset.range k, |Real.log
                (((linearEquivCocycle T A n ω : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues i)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i ∈ Finset.range k,
                (Real.posLog ‖operatorCocycle T A n ω‖ +
                  Real.posLog ‖((linearEquivCocycle T A n ω).symm : V →L[ℝ] V)‖) :=
              Finset.sum_le_sum fun i hi ↦ abs_log_singularValue_le_posLog
                (linearEquivCocycle T A n ω) (lt_of_lt_of_le (Finset.mem_range.mp hi) hk)
          _ = (k : ℝ) * (Real.posLog ‖operatorCocycle T A n ω‖ +
                Real.posLog ‖((linearEquivCocycle T A n ω).symm : V →L[ℝ] V)‖) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ (k : ℝ) * (birkhoffSum T (fun x ↦ Real.posLog ‖(A x : V →L[ℝ] V)‖) n ω +
                birkhoffSum T (fun x ↦ Real.posLog ‖((A x).symm : V →L[ℝ] V)‖) n ω) := by
              gcongr
              · exact posLog_cocycle_le_birkhoffSum T A n ω
              · exact posLog_symm_cocycle_le_birkhoffSum T A n ω
          _ = birkhoffSum T (fun x ↦ (k : ℝ) * H₀ x) n ω := by
              rw [← birkhoffSum_add_apply]
              simp only [birkhoffSum, Finset.mul_sum, Pi.add_apply, H₀]
      exact kingman_subadditive_ae_tendsto hT hFmeas hF0 hFsub (hH₀_meas.const_mul _)
        (hH₀_int.const_mul _) (fun ω ↦ mul_nonneg (Nat.cast_nonneg k) (hH₀_nn ω)) hFdom
  choose g hg_int hg_inv hg_lim using fun k : Fin (d + 1) ↦ hF_kingman k.1 (Nat.lt_succ_iff.mp k.2)
  let g0_ae : ∀ᵐ ω ∂μ, g 0 ω = 0 := (hg_lim 0).mono fun ω hω ↦ by
    have hz : Tendsto (fun n : ℕ ↦ F_k 0 n ω / (n : ℝ)) atTop (𝓝 0) := by simp [F_k]
    exact tendsto_nhds_unique hω hz
  let μ_exp : Fin d → Ω → ℝ := fun i ω ↦ g i.succ ω - g i.castSucc ω
  have hμ_int : ∀ i, Integrable (μ_exp i) μ := fun i ↦ (hg_int i.succ).sub (hg_int i.castSucc)
  have hμ_inv : ∀ i, ∀ᵐ ω ∂μ, μ_exp i (T ω) = μ_exp i ω := fun i ↦
    (hg_inv i.succ).and (hg_inv i.castSucc) |>.mono fun ω ⟨h1, h2⟩ ↦ by simp [μ_exp, h1, h2]
  have hσ_lim : ∀ᵐ ω ∂μ, ∀ i : Fin d, Tendsto (fun n : ℕ ↦
      Real.log (((operatorCocycle T A n ω : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues i) /
        (n : ℝ)) atTop (𝓝 (μ_exp i ω)) := by
    rw [ae_all_iff]; intro i
    filter_upwards [hg_lim i.succ, hg_lim i.castSucc] with ω h1 h2
    have hdiff : ∀ n : ℕ, Real.log
        (((operatorCocycle T A n ω : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues i) / (n : ℝ) =
        F_k (i.1 + 1) n ω / (n : ℝ) - F_k i.1 n ω / (n : ℝ) := fun n ↦ by
      dsimp only [F_k]; rw [← sub_div, Finset.sum_range_succ, add_sub_cancel_left]
    simp_rw [hdiff]; exact h1.sub h2
  have hμ_anti : ∀ᵐ ω ∂μ, Antitone (fun i ↦ μ_exp i ω) := hσ_lim.mono fun ω hω a b hab ↦ by
    refine le_of_tendsto_of_tendsto (hω b) (hω a) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpos : 0 < ((operatorCocycle T A n ω : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues b :=
      ((linearEquivCocycle T A n ω :
        V →ₗ[ℝ] V).injective_iff_forall_lt_finrank_singularValues_pos.mp
        (linearEquivCocycle T A n ω).injective b b.2)
    have hanti := ((operatorCocycle T A n ω : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues_antitone hab
    exact div_le_div_of_nonneg_right (Real.log_le_log hpos hanti) hn_pos.le
  let f_det : Ω → ℝ := fun ω ↦ Real.log |LinearMap.det ((A ω : V →L[ℝ] V) : V →ₗ[ℝ] V)|
  have hf_det_meas : Measurable f_det :=
    Real.measurable_log.comp (continuous_abs.measurable.comp hdetA_meas)
  have hf_det_dom : ∀ ω, |f_det ω| ≤ (d : ℝ) * H₀ ω := fun ω ↦ by
    have heq : f_det ω = ∑ i ∈ Finset.range d,
        Real.log (((A ω : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues i) := by
      dsimp only [f_det]; rw [abs_det_eq_prod_singularValues, Real.log_prod]
      intro i hi
      exact ((A ω : V →ₗ[ℝ] V).injective_iff_forall_lt_finrank_singularValues_pos.mp
        (A ω).injective i (Finset.mem_range.mp hi)).ne'
    rw [heq]
    calc |∑ i ∈ Finset.range d, Real.log (((A ω : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues i)|
        ≤ ∑ i ∈ Finset.range d, |Real.log (((A ω : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range d, H₀ ω := Finset.sum_le_sum fun i hi ↦
          abs_log_singularValue_le_posLog (A ω) (Finset.mem_range.mp hi)
      _ = (d : ℝ) * H₀ ω := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hf_det_int : Integrable f_det μ :=
    (hH₀_int.const_mul (d : ℝ)).mono' hf_det_meas.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hf_det_dom ω)
  obtain ⟨h_birk, _, _, hh_eq, hh_lim⟩ :=
    birkhoff_ae_tendsto_measurePreserving hT hf_det_meas hf_det_int
  have hgd_eq_hbirk : g (Fin.last d) =ᵐ[μ] h_birk :=
    ((hg_lim (Fin.last d)).and hh_lim).mono fun ω ⟨hg_ω, hh_ω⟩ ↦ by
      have hFd : ∀ n, F_k d n ω = birkhoffSum T f_det n ω := fun n ↦ by
        rw [← log_abs_det_cocycle_eq_birkhoffSum, abs_det_eq_prod_singularValues, Real.log_prod]
        intro i hi; exact ((linearEquivCocycle T A n ω :
          V →ₗ[ℝ] V).injective_iff_forall_lt_finrank_singularValues_pos.mp
          (linearEquivCocycle T A n ω).injective i (Finset.mem_range.mp hi)).ne'
      simp only [Fin.val_last] at hg_ω; simp_rw [← hFd] at hh_ω
      exact tendsto_nhds_unique hg_ω hh_ω
  have hsum_eq_gd : ∀ᵐ ω ∂μ, (∑ i : Fin d, μ_exp i ω) = g (Fin.last d) ω :=
    g0_ae.mono fun ω h0 ↦ by
      let φ : ℕ → ℝ := fun m ↦ if hm : m ≤ d then g ⟨m, Nat.lt_succ_of_le hm⟩ ω else 0
      have htel : ∀ i : Fin d, μ_exp i ω = φ (i.1 + 1) - φ i.1 := fun i ↦ by
        have h1 : i.1 + 1 ≤ d := i.2
        have h2 : i.1 ≤ d := i.2.le
        simp only [φ, h1, h2, ↓reduceDIte, μ_exp]; rfl
      simp_rw [htel]
      simpa [φ, Fin.last] using fin_sum_sub_telescope d φ (by simp [φ, h0])
  have hint_eq : ∫ ω, (∑ i : Fin d, μ_exp i ω) ∂μ = ∫ ω, f_det ω ∂μ := by
    rw [integral_congr_ae hsum_eq_gd, integral_congr_ae hgd_eq_hbirk, hh_eq]
  exact ⟨μ_exp, hμ_int, hμ_inv, hμ_anti, hσ_lim, hB_ae, hf_det_int, hint_eq⟩

private lemma cocycle_flag_shift_equivariance
    {Ω V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (T : Ω → Ω) (A : Ω → V ≃L[ℝ] V) (ω : Ω)
    {F₁ F₂ : OseledetsLyapunovFlag V}
    (hF₁ : IsOseledetsLyapunovFlag (fun n ↦ operatorCocycle T A n ω) F₁)
    (hF₂ : IsOseledetsLyapunovFlag (fun n ↦ operatorCocycle T A n (T ω)) F₂) :
    ∃ hnum : F₁.numExponents = F₂.numExponents,
      (∀ j : Fin F₁.numExponents, F₁.exponent j = F₂.exponent (j.cast hnum)) ∧
      (∀ j : Fin F₁.numExponents, F₁.multiplicity j = F₂.multiplicity (j.cast hnum)) ∧
      (∀ j : Fin (F₁.numExponents + 1),
        Submodule.map (A ω : V →ₗ[ℝ] V) (F₁.subspace j) =
          F₂.subspace (j.cast (congrArg (· + 1) hnum))) := by
  have hrg : ∀ K : Submodule ℝ V, K ≤ LinearMap.range ((A ω : V →L[ℝ] V) : V →ₗ[ℝ] V) :=
    fun _ ↦ le_top.trans (LinearMap.range_eq_top.mpr (A ω).surjective).ge
  let G : OseledetsLyapunovFlag V :=
    { numExponents := F₂.numExponents, exponent := F₂.exponent
      subspace := fun j ↦ (F₂.subspace j).comap ((A ω : V →L[ℝ] V) : V →ₗ[ℝ] V)
      exponent_strictAnti := F₂.exponent_strictAnti
      subspace_zero := by rw [F₂.subspace_zero, Submodule.comap_top]
      subspace_last := by
        rw [F₂.subspace_last, Submodule.comap_bot]; exact LinearMap.ker_eq_bot.mpr (A ω).injective
      subspace_strictAnti := fun a b hab ↦ by
        have hlt := F₂.subspace_strictAnti hab
        refine lt_of_le_of_ne (Submodule.comap_mono hlt.le) fun heq ↦ hlt.ne ?_
        have hmap := congrArg (Submodule.map ((A ω : V →L[ℝ] V) : V →ₗ[ℝ] V)) heq
        rwa [Submodule.map_comap_eq_self (hrg _), Submodule.map_comap_eq_self (hrg _)] at hmap }
  have hG : IsOseledetsLyapunovFlag (fun n ↦ operatorCocycle T A n ω) G := fun j v hv1 hv2 ↦ by
    have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (1 + (1 : ℝ) / (n : ℝ))) atTop
          (𝓝 ((1 : ℝ) / (1 + 0))) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div ((tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)) (by norm_num)
      rw [add_zero, div_one] at hinv
      refine hinv.congr' (by filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
                             have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; push_cast; field_simp)
    have hmul := (hF₂ j (A ω v) hv1 hv2).mul hdiv; rw [mul_one] at hmul
    refine (tendsto_add_atTop_iff_nat 1).mp (hmul.congr' ?_)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [operatorCocycle_succ_right, ContinuousLinearMap.comp_apply]
    change Real.log ‖operatorCocycle T A n (T ω) (A ω v)‖ / ↑n * (↑n / ↑(n + 1)) =
      Real.log ‖operatorCocycle T A n (T ω) (A ω v)‖ / ↑(n + 1)
    field_simp
  obtain ⟨hnum, hexp, hsub, hmult⟩ := isOseledetsLyapunovFlag_eq_data hF₁ hG
  have hmap_sub : ∀ j : Fin (F₁.numExponents + 1),
      Submodule.map ((A ω : V →L[ℝ] V) : V →ₗ[ℝ] V) (F₁.subspace j) =
        F₂.subspace (j.cast (congrArg (· + 1) hnum)) := fun j ↦ by
    have h1 := congrArg (Submodule.map ((A ω : V →L[ℝ] V) : V →ₗ[ℝ] V)) (hsub j)
    dsimp only [G] at h1; rwa [Submodule.map_comap_eq_self (hrg _)] at h1
  have hmult2 : ∀ j : Fin F₁.numExponents, F₁.multiplicity j = F₂.multiplicity (j.cast hnum) := by
    have hfr : ∀ K : Submodule ℝ V, Module.finrank ℝ
        (K.comap ((A ω : V →L[ℝ] V) : V →ₗ[ℝ] V)) = Module.finrank ℝ K := fun K ↦ by
      have heq : K.comap ((A ω : V →L[ℝ] V) : V →ₗ[ℝ] V) = K.map ((A ω).symm : V →ₗ[ℝ] V) := by
        ext x; simp only [Submodule.mem_comap, Submodule.mem_map]
        exact ⟨fun hx ↦ ⟨A ω x, hx, by simp⟩, fun ⟨y, hy, hyx⟩ ↦ by subst hyx; simpa using hy⟩
      rw [heq]; exact ((A ω).symm.toLinearEquiv.submoduleMap K).finrank_eq.symm
    intro j
    rw [hmult j, OseledetsLyapunovFlag.multiplicity_def, OseledetsLyapunovFlag.multiplicity_def]
    dsimp only [G]; rw [hfr, hfr]
  exact ⟨hnum, hexp, hmult2, hmap_sub⟩

/-- Raghunathan–Oseledets one-sided multiplicative ergodic theorem: for any invertible cocycle
`A` over a probability-measure-preserving transformation `(Ω, μ, T)` satisfying
`log⁺ ‖A‖, log⁺ ‖A⁻¹‖ ∈ L¹(μ)`, there exists a family of `OseledetsLyapunovFlag`s
`F ω` with exact directional Lyapunov limits almost everywhere and `T`-equivariance
`A(ω)(V_j(ω)) = V_j(T ω)` almost everywhere. -/
theorem raghunathanOseledets_oneSidedLyapunovFlag
    {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    (A : Ω → V ≃L[ℝ] V)
    (hA_meas : ∀ u v : V, Measurable (fun ω ↦ ⟪u, A ω v⟫))
    (hA_int : Integrable (fun ω ↦ Real.posLog ‖(A ω : V →L[ℝ] V)‖) μ)
    (hA_symm_int : Integrable (fun ω ↦ Real.posLog ‖((A ω).symm : V →L[ℝ] V)‖) μ) :
    ∃ F : Ω → OseledetsLyapunovFlag V,
      (∀ᵐ ω ∂μ, IsOseledetsLyapunovFlag (fun n ↦ operatorCocycle T A n ω) (F ω)) ∧
      (∀ᵐ ω ∂μ, ∃ hnum : (F ω).numExponents = (F (T ω)).numExponents,
        (∀ j : Fin (F ω).numExponents,
          (F ω).exponent j = (F (T ω)).exponent (j.cast hnum)) ∧
        (∀ j : Fin (F ω).numExponents,
          (F ω).multiplicity j = (F (T ω)).multiplicity (j.cast hnum)) ∧
        (∀ j : Fin ((F ω).numExponents + 1),
          Submodule.map (A ω : V →ₗ[ℝ] V) ((F ω).subspace j) =
            (F (T ω)).subspace (j.cast (congrArg (· + 1) hnum)))) := by
  classical
  let H₀ : Ω → ℝ := fun ω ↦
    Real.posLog ‖(A ω : V →L[ℝ] V)‖ + Real.posLog ‖((A ω).symm : V →L[ℝ] V)‖
  obtain ⟨μ_exp, _, _, hμ_anti, hσ_lim, hB_ae, _, _⟩ :=
    oseledets_kingman_system hT A hA_meas hA_int hA_symm_int
  let good : Ω → Prop := fun ω ↦
    Tendsto (fun n : ℕ ↦ H₀ (T^[n] ω) / (n : ℝ)) atTop (𝓝 0) ∧
    Antitone (fun i ↦ μ_exp i ω) ∧
    ∀ i : Fin (Module.finrank ℝ V), Tendsto (fun n : ℕ ↦
      Real.log (((operatorCocycle T A n ω : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues i) /
        (n : ℝ)) atTop (𝓝 (μ_exp i ω))
  have hgood_ae : ∀ᵐ ω ∂μ, good ω := hB_ae.and (hμ_anti.and hσ_lim)
  have hdet : ∀ ω, good ω → ∃ F : OseledetsLyapunovFlag V,
      IsOseledetsLyapunovFlag (fun n ↦ operatorCocycle T A n ω) F := by
    intro ω ⟨hB, hAnti, hσ⟩
    have hσ' : ∀ i : Fin (Module.finrank ℝ V), Tendsto (fun n : ℕ ↦
        Real.log (((Nat.rec (ContinuousLinearEquiv.refl ℝ V)
          (fun k acc ↦ acc.trans (A (T^[k] ω))) n : V ≃L[ℝ] V) : V →ₗ[ℝ] V).singularValues i) /
          (n : ℝ)) atTop (𝓝 (μ_exp i ω)) := fun i ↦ by
      refine (hσ i).congr fun n ↦ ?_; rw [natRec_toLinearMap_eq T A ω n]
    obtain ⟨F, hF, _, _⟩ := raghunathan_deterministic_lyapunovFlag
      (fun n ↦ A (T^[n] ω)) hB (fun i ↦ μ_exp i ω) hAnti hσ'
    refine ⟨F, fun j v hv1 hv2 ↦ (hF j v hv1 hv2).congr fun n ↦ ?_⟩
    dsimp only; rw [natRec_toCLM_eq T A ω n]
  let F : Ω → OseledetsLyapunovFlag V := fun ω ↦
    if h : good ω then (hdet ω h).choose else defaultOseledetsLyapunovFlag V
  have hF_ae : ∀ᵐ ω ∂μ, IsOseledetsLyapunovFlag (fun n ↦ operatorCocycle T A n ω) (F ω) :=
    hgood_ae.mono fun ω hω ↦ by dsimp only [F]; split_ifs; exact (hdet ω hω).choose_spec
  have hFT_ae : ∀ᵐ ω ∂μ,
      IsOseledetsLyapunovFlag (fun n ↦ operatorCocycle T A n (T ω)) (F (T ω)) :=
    hT.quasiMeasurePreserving.ae hF_ae
  refine ⟨F, hF_ae, (hF_ae.and hFT_ae).mono fun ω ⟨h1, h2⟩ ↦ ?_⟩
  exact cocycle_flag_shift_equivariance T A ω h1 h2

/-- Liouville determinant growth-rate identity: for any almost-everywhere Oseledets Lyapunov flag
`F` of an integrable cocycle `(Ω, μ, T, A)`, `n⁻¹ log |det A^{(n)}(ω)|` converges a.e. to the
multiplicity-weighted Lyapunov exponent sum, whose integral equals `∫ log |det A| dμ`. -/
theorem oseledets_detLogRate_eq_sumMultiplicity
    {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    (A : Ω → V ≃L[ℝ] V)
    (hA_meas : ∀ u v : V, Measurable (fun ω ↦ ⟪u, A ω v⟫))
    (hA_int : Integrable (fun ω ↦ Real.posLog ‖(A ω : V →L[ℝ] V)‖) μ)
    (hA_symm_int : Integrable (fun ω ↦ Real.posLog ‖((A ω).symm : V →L[ℝ] V)‖) μ)
    {F : Ω → OseledetsLyapunovFlag V}
    (hF : ∀ᵐ ω ∂μ, IsOseledetsLyapunovFlag (fun n ↦ operatorCocycle T A n ω) (F ω)) :
    Integrable (fun ω ↦ Real.log |LinearMap.det ((A ω : V →L[ℝ] V) : V →ₗ[ℝ] V)|) μ ∧
    Integrable (fun ω ↦
      ∑ j : Fin (F ω).numExponents, ((F ω).multiplicity j : ℝ) * (F ω).exponent j) μ ∧
    (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      Real.log |LinearMap.det ((operatorCocycle T A n ω : V →L[ℝ] V) : V →ₗ[ℝ] V)| / (n : ℝ))
      atTop (𝓝 (∑ j : Fin (F ω).numExponents,
        ((F ω).multiplicity j : ℝ) * (F ω).exponent j))) ∧
    ∫ ω, (∑ j : Fin (F ω).numExponents, ((F ω).multiplicity j : ℝ) * (F ω).exponent j) ∂μ =
      ∫ ω, Real.log |LinearMap.det ((A ω : V →L[ℝ] V) : V →ₗ[ℝ] V)| ∂μ := by
  obtain ⟨μ_exp, hμ_int, _, hμ_anti, hσ_lim, hB_ae, hdet_int, hdet_eq⟩ :=
    oseledets_kingman_system hT A hA_meas hA_int hA_symm_int
  have hsum_ae : ∀ᵐ ω ∂μ,
      (∑ j : Fin (F ω).numExponents, ((F ω).multiplicity j : ℝ) * (F ω).exponent j) =
        ∑ i : Fin (Module.finrank ℝ V), μ_exp i ω := by
    filter_upwards [hF, hB_ae, hμ_anti, hσ_lim] with ω hFω hBω hAntiω hσω
    have hσ' : ∀ i : Fin (Module.finrank ℝ V), Tendsto (fun n : ℕ ↦
        Real.log (((Nat.rec (ContinuousLinearEquiv.refl ℝ V)
          (fun k acc ↦ acc.trans (A (T^[k] ω))) n : V ≃L[ℝ] V) : V →ₗ[ℝ] V).singularValues i) /
          (n : ℝ)) atTop (𝓝 (μ_exp i ω)) := fun i ↦ by
      refine (hσω i).congr fun n ↦ ?_; rw [natRec_toLinearMap_eq T A ω n]
    obtain ⟨F₀, hF₀, hrange, hmult⟩ := raghunathan_deterministic_lyapunovFlag
      (fun n ↦ A (T^[n] ω)) hBω (fun i ↦ μ_exp i ω) hAntiω hσ'
    have hF₀' : IsOseledetsLyapunovFlag (fun n ↦ operatorCocycle T A n ω) F₀ :=
      fun j v hv1 hv2 ↦ (hF₀ j v hv1 hv2).congr fun n ↦ by
        dsimp only; rw [natRec_toCLM_eq T A ω n]
    rw [hFω.sum_multiplicity_mul_exponent_eq hF₀']
    exact sum_multiplicity_mul_exponent_eq_sum F₀ (fun i ↦ μ_exp i ω) hrange hmult
  have hsum_F_int : Integrable (fun ω ↦
      ∑ j : Fin (F ω).numExponents, ((F ω).multiplicity j : ℝ) * (F ω).exponent j) μ := by
    have hint : ∀ s : Finset (Fin (Module.finrank ℝ V)),
        Integrable (fun ω ↦ ∑ i ∈ s, μ_exp i ω) μ := fun s ↦ by
      classical induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih => simp_rw [Finset.sum_insert hi]; exact (hμ_int i).add ih
    exact (hint Finset.univ).congr (hsum_ae.mono fun _ h ↦ h.symm)
  have hlogdet_lim : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      Real.log |LinearMap.det ((operatorCocycle T A n ω : V →L[ℝ] V) : V →ₗ[ℝ] V)| / (n : ℝ))
      atTop (𝓝 (∑ j : Fin (F ω).numExponents,
        ((F ω).multiplicity j : ℝ) * (F ω).exponent j)) := by
    filter_upwards [hσ_lim, hsum_ae] with ω hσω hsumω
    have heq : ∀ n : ℕ,
        Real.log |LinearMap.det ((operatorCocycle T A n ω : V →L[ℝ] V) : V →ₗ[ℝ] V)| / (n : ℝ) =
          ∑ i : Fin (Module.finrank ℝ V),
            Real.log (((operatorCocycle T A n ω : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues i) /
              (n : ℝ) := fun n ↦ by
      rw [abs_det_eq_prod_singularValues, Real.log_prod,
        ← Fin.sum_univ_eq_sum_range, Finset.sum_div]
      intro i hi
      exact ((linearEquivCocycle T A n ω :
        V →ₗ[ℝ] V).injective_iff_forall_lt_finrank_singularValues_pos.mp
        (linearEquivCocycle T A n ω).injective i (Finset.mem_range.mp hi)).ne'
    simp_rw [heq, hsumω]
    have hts : ∀ s : Finset (Fin (Module.finrank ℝ V)), Tendsto (fun n : ℕ ↦ ∑ i ∈ s,
        Real.log (((operatorCocycle T A n ω : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues i) /
          (n : ℝ)) atTop (𝓝 (∑ i ∈ s, μ_exp i ω)) := fun s ↦ by
      classical induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih => simp_rw [Finset.sum_insert hi]; exact (hσω i).add ih
    exact hts Finset.univ
  refine ⟨hdet_int, hsum_F_int, hlogdet_lim, ?_⟩
  rw [integral_congr_ae hsum_ae, hdet_eq]

/-- Ergodic Oseledets multiplicative ergodic theorem: when `T` is `μ`-ergodic on a probability
space, the number of Lyapunov exponents `r`, the ordered exponents `λ₀ > ⋯ > λ_{r-1}`, and their
multiplicities `mult j` are almost surely constant and sum (weighted) to `∫ log |det A| dμ`. -/
theorem raghunathanOseledets_ergodic_constantExponents
    {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    {T : Ω → Ω} (hErg : Ergodic T μ)
    (A : Ω → V ≃L[ℝ] V)
    (hA_meas : ∀ u v : V, Measurable (fun ω ↦ ⟪u, A ω v⟫))
    (hA_int : Integrable (fun ω ↦ Real.posLog ‖(A ω : V →L[ℝ] V)‖) μ)
    (hA_symm_int : Integrable (fun ω ↦ Real.posLog ‖((A ω).symm : V →L[ℝ] V)‖) μ) :
    ∃ (r : ℕ) (lamExp : Fin r → ℝ) (mult : Fin r → ℕ) (F : Ω → OseledetsLyapunovFlag V),
      0 < r ∧ StrictAnti lamExp ∧ (∀ j, 0 < mult j) ∧
      ∑ j : Fin r, mult j = Module.finrank ℝ V ∧
      (∑ j : Fin r, (mult j : ℝ) * lamExp j =
        ∫ ω, Real.log |LinearMap.det ((A ω : V →L[ℝ] V) : V →ₗ[ℝ] V)| ∂μ) ∧
      (∀ᵐ ω ∂μ, IsOseledetsLyapunovFlag (fun n ↦ operatorCocycle T A n ω) (F ω)) ∧
      (∀ᵐ ω ∂μ, ∃ hnum : (F ω).numExponents = r,
        (∀ j : Fin (F ω).numExponents, (F ω).exponent j = lamExp (j.cast hnum)) ∧
        (∀ j : Fin (F ω).numExponents, (F ω).multiplicity j = mult (j.cast hnum))) ∧
      (∀ᵐ ω ∂μ, ∃ hnum : (F ω).numExponents = (F (T ω)).numExponents,
        ∀ j : Fin ((F ω).numExponents + 1),
          Submodule.map (A ω : V →ₗ[ℝ] V) ((F ω).subspace j) =
            (F (T ω)).subspace (j.cast (congrArg (· + 1) hnum))) := by
  classical
  let H₀ : Ω → ℝ := fun ω ↦
    Real.posLog ‖(A ω : V →L[ℝ] V)‖ + Real.posLog ‖((A ω).symm : V →L[ℝ] V)‖
  let d := Module.finrank ℝ V
  have hd_pos : 0 < d := Module.finrank_pos
  obtain ⟨μ_exp, hμ_int, hμ_inv, hμ_anti, hσ_lim, hB_ae, _, hdet_eq⟩ :=
    oseledets_kingman_system hErg.toMeasurePreserving A hA_meas hA_int hA_symm_int
  choose μ₀ hμ₀ using fun i : Fin d ↦
    hErg.ae_eq_const_of_ae_eq_comp_ae (hμ_int i).aestronglyMeasurable (hμ_inv i)
  have hμ₀_all : ∀ᵐ ω ∂μ, ∀ i : Fin d, μ_exp i ω = μ₀ i := ae_all_iff.mpr hμ₀
  have hμ₀_anti : Antitone μ₀ := by
    obtain ⟨ω₀, hω₀_eq, hω₀_anti⟩ := (hμ₀_all.and hμ_anti).exists
    exact fun a b hab ↦ by rw [← hω₀_eq a, ← hω₀_eq b]; exact hω₀_anti hab
  let S : Finset ℝ := Finset.univ.image μ₀
  let r := S.card
  have hr_pos : 0 < r := Finset.card_pos.mpr
    ⟨μ₀ ⟨0, hd_pos⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let eS : Fin r ≃o S := S.orderIsoOfFin rfl
  let lamExp : Fin r → ℝ := fun t ↦ (eS (Fin.rev t)).1
  have hlam_anti : StrictAnti lamExp := fun a b hab ↦ eS.strictMono (Fin.rev_lt_rev.mpr hab)
  have hlam_range : Set.range lamExp = Set.range μ₀ := by
    ext x; constructor
    · rintro ⟨t, rfl⟩; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (eS (Fin.rev t)).2; exact ⟨i, hi⟩
    · rintro ⟨i, rfl⟩; exact ⟨Fin.rev (eS.symm
        ⟨μ₀ i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩), by simp [lamExp]⟩
  let B_fin : Fin r → Finset (Fin d) := fun t ↦ Finset.univ.filter fun i ↦ μ₀ i = lamExp t
  let mult : Fin r → ℕ := fun t ↦ (B_fin t).card
  have hmult_pos : ∀ t, 0 < mult t := fun t ↦ by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (eS (Fin.rev t)).2
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hB_disj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin r)) : Set (Fin r)) B_fin :=
    fun a _ b _ hab ↦ by
      change Disjoint (B_fin a) (B_fin b); rw [Finset.disjoint_left]; intro i ha hb
      exact hab (hlam_anti.injective
        ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2))
  have huniv : Finset.univ.biUnion B_fin = Finset.univ := by
    ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, B_fin, Finset.mem_filter]
    exact ⟨fun _ ↦ trivial, fun _ ↦
      let ⟨t, ht⟩ := hlam_range.symm.subset ⟨i, rfl⟩; ⟨t, ht.symm⟩⟩
  have hsum_mult : ∑ t : Fin r, mult t = d := by
    rw [show ∑ t : Fin r, mult t = (Finset.univ.biUnion B_fin).card from
      (Finset.card_biUnion hB_disj).symm, huniv, Finset.card_univ, Fintype.card_fin]
  let good : Ω → Prop := fun ω ↦
    Tendsto (fun n : ℕ ↦ H₀ (T^[n] ω) / (n : ℝ)) atTop (𝓝 0) ∧
    ∀ i : Fin d, Tendsto (fun n : ℕ ↦
      Real.log (((operatorCocycle T A n ω : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues i) /
        (n : ℝ)) atTop (𝓝 (μ₀ i))
  have hgood_ae : ∀ᵐ ω ∂μ, good ω := (hB_ae.and (hσ_lim.and hμ₀_all)).mono fun ω ⟨hB, hσ, heq⟩ ↦
    ⟨hB, fun i ↦ by simpa only [heq i] using hσ i⟩
  have hdet : ∀ ω, good ω → ∃ F : OseledetsLyapunovFlag V,
      IsOseledetsLyapunovFlag (fun n ↦ operatorCocycle T A n ω) F ∧
      Set.range F.exponent = Set.range μ₀ ∧
      ∀ j : Fin F.numExponents, F.multiplicity j =
        (Finset.univ.filter fun i : Fin d ↦ μ₀ i = F.exponent j).card := by
    intro ω ⟨hB, hσ⟩
    have hσ' : ∀ i : Fin d, Tendsto (fun n : ℕ ↦
        Real.log (((Nat.rec (ContinuousLinearEquiv.refl ℝ V)
          (fun k acc ↦ acc.trans (A (T^[k] ω))) n : V ≃L[ℝ] V) : V →ₗ[ℝ] V).singularValues i) /
          (n : ℝ)) atTop (𝓝 (μ₀ i)) := fun i ↦ by
      refine (hσ i).congr fun n ↦ ?_; rw [natRec_toLinearMap_eq T A ω n]
    obtain ⟨F, hF, hrange, hmult⟩ := raghunathan_deterministic_lyapunovFlag
      (fun n ↦ A (T^[n] ω)) hB μ₀ hμ₀_anti hσ'
    exact ⟨F, fun j v hv1 hv2 ↦ (hF j v hv1 hv2).congr fun n ↦ by
      dsimp only; rw [natRec_toCLM_eq T A ω n], hrange, hmult⟩
  let F : Ω → OseledetsLyapunovFlag V := fun ω ↦
    if h : good ω then (hdet ω h).choose else defaultOseledetsLyapunovFlag V
  have hF_ae : ∀ᵐ ω ∂μ, IsOseledetsLyapunovFlag (fun n ↦ operatorCocycle T A n ω) (F ω) :=
    hgood_ae.mono fun ω hω ↦ by dsimp only [F]; split_ifs; exact (hdet ω hω).choose_spec.1
  have hFT_ae : ∀ᵐ ω ∂μ,
      IsOseledetsLyapunovFlag (fun n ↦ operatorCocycle T A n (T ω)) (F (T ω)) :=
    hErg.toMeasurePreserving.quasiMeasurePreserving.ae hF_ae
  have hconst_flag : ∀ᵐ ω ∂μ, ∃ hnum : (F ω).numExponents = r,
      (∀ j : Fin (F ω).numExponents, (F ω).exponent j = lamExp (j.cast hnum)) ∧
      (∀ j : Fin (F ω).numExponents, (F ω).multiplicity j = mult (j.cast hnum)) :=
    hgood_ae.mono fun ω hω ↦ by
      have hspec := (hdet ω hω).choose_spec
      have hF_eq : F ω = (hdet ω hω).choose := by dsimp only [F]; split_ifs; rfl
      rw [hF_eq]
      have hrange : Set.range ((hdet ω hω).choose).exponent = Set.range lamExp :=
        hspec.2.1.trans hlam_range.symm
      have hnum : ((hdet ω hω).choose).numExponents = r := by
        have hcard : (Finset.univ.image ((hdet ω hω).choose).exponent).card =
            (Finset.univ.image lamExp).card :=
          congrArg Finset.card (Finset.coe_injective (by simpa using hrange))
        simpa [Finset.card_image_of_injective _
            ((hdet ω hω).choose).exponent_strictAnti.injective,
          Finset.card_image_of_injective _ hlam_anti.injective] using hcard
      have hexp : ∀ j : Fin ((hdet ω hω).choose).numExponents,
          ((hdet ω hω).choose).exponent j = lamExp (j.cast hnum) := by
        refine congrFun (eq_of_strictAnti_range_eq ((hdet ω hω).choose).exponent_strictAnti
          (fun a b hab ↦ hlam_anti hab) ?_)
        rw [hrange]; ext x
        exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.cast hnum.symm, by simpa using hj⟩,
          fun ⟨j, hj⟩ ↦ ⟨j.cast hnum, hj⟩⟩
      refine ⟨hnum, hexp, fun j ↦ ?_⟩; rw [hspec.2.2 j, hexp j]
  have hsum_eq_det : ∑ j : Fin r, (mult j : ℝ) * lamExp j =
      ∫ ω, Real.log |LinearMap.det ((A ω : V →L[ℝ] V) : V →ₗ[ℝ] V)| ∂μ := by
    have hsum_μ₀ : ∑ j : Fin r, (mult j : ℝ) * lamExp j = ∑ i : Fin d, μ₀ i := by
      rw [show ∑ j : Fin r, (mult j : ℝ) * lamExp j =
          ∑ j : Fin r, ∑ _i ∈ B_fin j, lamExp j
          from Finset.sum_congr rfl fun j _ ↦ by
            dsimp only [mult]; rw [Finset.sum_const, nsmul_eq_mul],
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i hi ↦
          (Finset.mem_filter.mp hi).2.symm, ← Finset.sum_biUnion hB_disj, huniv]
    have hae_sum : (fun ω ↦ ∑ i : Fin d, μ_exp i ω) =ᵐ[μ] fun _ ↦ ∑ i : Fin d, μ₀ i :=
      hμ₀_all.mono fun ω hω ↦ Finset.sum_congr rfl fun i _ ↦ hω i
    rw [hsum_μ₀, ← hdet_eq, integral_congr_ae hae_sum, integral_const]; simp
  refine ⟨r, lamExp, mult, F, hr_pos, hlam_anti, hmult_pos, hsum_mult, hsum_eq_det,
    hF_ae, hconst_flag, (hF_ae.and hFT_ae).mono fun ω ⟨h1, h2⟩ ↦ ?_⟩
  obtain ⟨hnum, _, _, hmap⟩ := cocycle_flag_shift_equivariance T A ω h1 h2; exact ⟨hnum, hmap⟩

/-! ### Section 4: Non-Degenerate Concrete Witnesses -/

private noncomputable def diagCLE {d : ℕ} (c : Fin d → ℝ) (hc : ∀ i, c i ≠ 0) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ c i * x i)
      invFun := fun x ↦ WithLp.toLp 2 (fun i ↦ (c i)⁻¹ * x i)
      map_add' := fun _ _ ↦ by ext i; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext i; simp [mul_left_comm]
      left_inv := fun _ ↦ by ext i; simp [inv_mul_cancel_left₀ (hc i)]
      right_inv := fun _ ↦ by ext i; simp [mul_inv_cancel_left₀ (hc i)] }

private lemma diagCLE_iterate_apply {d : ℕ} (c : Fin d → ℝ) (hc : ∀ i, c i ≠ 0)
    (n : ℕ) (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (operatorCocycle id (fun _ : Unit ↦ diagCLE c hc) n () v) i = c i ^ n * v i := by
  induction n with
  | zero => simp [operatorCocycle_zero]
  | succ n ih =>
    rw [operatorCocycle_succ, ContinuousLinearMap.comp_apply]
    change c i * (operatorCocycle id (fun _ : Unit ↦ diagCLE c hc) n () v) i = _
    rw [ih, pow_succ', mul_assoc]

private lemma span_singleton_flag_strictAnti {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {u w : V} (hu : u ≠ 0) (hw : w ∉ Submodule.span ℝ {u}) :
    StrictAnti (![⊤, Submodule.span ℝ {u}, ⊥] : Fin 3 → Submodule ℝ V) := by
  have hbot : (⊥ : Submodule ℝ V) < Submodule.span ℝ {u} := bot_lt_iff_ne_bot.mpr fun h ↦
    hu (by simpa [h] using Submodule.mem_span_singleton_self (R := ℝ) u)
  have htop : Submodule.span ℝ {u} < ⊤ := lt_top_iff_ne_top.mpr fun h ↦ hw (h ▸ trivial)
  intro a b hab
  fin_cases a <;> fin_cases b <;>
    first | exact absurd hab (by decide) | exact htop | exact hbot | exact hbot.trans htop

private abbrev mkTwoStepFlag {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a b : ℝ} (hab : b < a) {u w : V} (hu : u ≠ 0) (hw : w ∉ Submodule.span ℝ {u}) :
    OseledetsLyapunovFlag V where
  numExponents := 2
  exponent := ![a, b]
  subspace := ![⊤, Submodule.span ℝ {u}, ⊥]
  exponent_strictAnti := fun x y hxy ↦ by
    fin_cases x <;> fin_cases y <;> first | exact absurd hxy (by decide) | exact hab
  subspace_zero := rfl
  subspace_last := rfl
  subspace_strictAnti := span_singleton_flag_strictAnti hu hw

private lemma tendsto_log_norm_squeeze_exp {V : Type*} [NormedAddCommGroup V]
    (u : ℕ → V) {α m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hbound : ∀ n : ℕ, m * Real.exp (α * (n : ℝ)) ≤ ‖u n‖ ∧
      ‖u n‖ ≤ M * Real.exp (α * (n : ℝ))) :
    Tendsto (fun n : ℕ ↦ Real.log ‖u n‖ / (n : ℝ)) atTop (𝓝 α) := by
  have ht := fun c : ℝ ↦ by
    simpa using (tendsto_const_nhds (x := Real.log c) |>.div_atTop
      tendsto_natCast_atTop_atTop).add (tendsto_const_nhds (x := α))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (ht m) (ht M)
    (by filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
        have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have h := Real.log_le_log (mul_pos hm (Real.exp_pos _)) (hbound n).1
        rw [Real.log_mul hm.ne' (Real.exp_pos _).ne', Real.log_exp] at h
        simpa [add_div, mul_div_cancel_right₀ _ hp.ne'] using div_le_div_of_nonneg_right h hp.le)
    (by filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
        have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have h := Real.log_le_log (lt_of_lt_of_le (mul_pos hm (Real.exp_pos _)) (hbound n).1)
          (hbound n).2
        rw [Real.log_mul hM.ne' (Real.exp_pos _).ne', Real.log_exp] at h
        simpa [add_div, mul_div_cancel_right₀ _ hp.ne'] using div_le_div_of_nonneg_right h hp.le)

/-- Non-degenerate 2-dimensional witness for `raghunathanOseledets_oneSidedLyapunovFlag`,
`oseledets_detLogRate_eq_sumMultiplicity`, and `isOseledetsLyapunovFlag_eq_data` using the
hyperbolic diagonal cocycle `diag(e², e⁻¹)` on `ℝ²`: verifies distinct exponents `2 > -1`,
multiplicities `(1, 1)`, determinant integral `2 + (-1) = 1`, the exact filtration flag `F₀`, and
uniqueness of exponents and multiplicities for any Oseledets flag of the cocycle. -/
theorem oseledets_diagonal_fin2_witness :
    let μ : Measure Unit := Measure.dirac ()
    let T : Unit → Unit := id
    let V := EuclideanSpace ℝ (Fin 2)
    let c : Fin 2 → ℝ := ![Real.exp 2, Real.exp (-1)]
    ∃ (A : Unit → V ≃L[ℝ] V) (F₀ : OseledetsLyapunovFlag V),
      (∀ x i, A () x i = c i * x i) ∧
      IsOseledetsLyapunovFlag (fun n ↦ operatorCocycle T A n ()) F₀ ∧
      (∫ ω, Real.log |LinearMap.det ((A ω : V →L[ℝ] V) : V →ₗ[ℝ] V)| ∂μ = 1) ∧
      F₀.numExponents = 2 ∧ F₀.subspace 1 = Submodule.span ℝ {EuclideanSpace.single 1 1} ∧
      (∀ _ : F₀.numExponents = 2,
        F₀.exponent ⟨0, by omega⟩ = 2 ∧ F₀.exponent ⟨1, by omega⟩ = -1 ∧
        F₀.multiplicity ⟨0, by omega⟩ = 1 ∧ F₀.multiplicity ⟨1, by omega⟩ = 1) ∧
      (∀ F : OseledetsLyapunovFlag V,
        IsOseledetsLyapunovFlag (fun n ↦ operatorCocycle T A n ()) F →
        ∃ hF : F.numExponents = 2,
          F.exponent ⟨0, by omega⟩ = 2 ∧ F.exponent ⟨1, by omega⟩ = -1 ∧
          F.multiplicity ⟨0, by omega⟩ = 1 ∧ F.multiplicity ⟨1, by omega⟩ = 1) := by
  intro μ T V c
  have hc : ∀ i, c i ≠ 0 := fun i ↦ by fin_cases i <;> exact (Real.exp_pos _).ne'
  let A : Unit → V ≃L[ℝ] V := fun _ ↦ diagCLE c hc
  let e1 : V := EuclideanSpace.single 1 1
  have he1_ne : e1 ≠ 0 := fun h0 ↦ by have := congrArg (· 1) h0; simp [e1] at this
  have hmem_span : ∀ v : V, v ∈ Submodule.span ℝ {e1} ↔ v 0 = 0 := fun v ↦ by
    rw [Submodule.mem_span_singleton]
    refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun hv0 ↦ ⟨v 1, by
      ext i; change v 1 * e1 i = v i; fin_cases i <;> simp [e1, hv0]⟩⟩
    have h0 : t * e1 0 = v 0 := congrArg (· 0) ht; simpa [e1] using h0.symm
  let F₀ : OseledetsLyapunovFlag V := mkTwoStepFlag (a := 2) (b := -1) (by norm_num) he1_ne
    (fun hmem ↦ by have h0 := (hmem_span (EuclideanSpace.single 0 1)).mp hmem; simp at h0)
  have hflag : IsOseledetsLyapunovFlag (fun n ↦ operatorCocycle T A n ()) F₀ := by
    intro j v hv1 hv2; fin_cases j
    · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv2 ((hmem_span v).mpr h0)
      have hv_ne : v ≠ 0 := fun h0 ↦ hv0 (by rw [h0]; rfl)
      refine tendsto_log_norm_squeeze_exp (fun n ↦ operatorCocycle T A n () v)
        (abs_pos.mpr hv0) (norm_pos_iff.mpr hv_ne) fun n ↦ ?_
      have hsq : ‖operatorCocycle T A n () v‖ ^ 2 =
          (Real.exp (2 * (n : ℝ)) * v 0) ^ 2 + (Real.exp (-(n : ℝ)) * v 1) ^ 2 := by
        dsimp only [T, A]; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
          diagCLE_iterate_apply, diagCLE_iterate_apply]; simp [c, ← Real.exp_nat_mul]; ring_nf
      have hlo_sq : (|v 0| * Real.exp (2 * (n : ℝ))) ^ 2 ≤ ‖operatorCocycle T A n () v‖ ^ 2 := by
        rw [hsq, mul_pow, sq_abs]; linarith [sq_nonneg (Real.exp (-(n : ℝ)) * v 1)]
      have hhi_sq : ‖operatorCocycle T A n () v‖ ^ 2 ≤ (‖v‖ * Real.exp (2 * (n : ℝ))) ^ 2 := by
        rw [hsq, mul_pow ‖v‖, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, add_mul]
        have hexp_le : Real.exp (-(n : ℝ)) ≤ Real.exp (2 * (n : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have h1 : (Real.exp (-(n : ℝ)) * v 1) ^ 2 ≤ v 1 ^ 2 * Real.exp (2 * (n : ℝ)) ^ 2 := by
          rw [mul_pow, mul_comm (v 1 ^ 2)]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Real.exp_pos _).le hexp_le 2) (sq_nonneg _)
        linarith [show (Real.exp (2 * (n : ℝ)) * v 0) ^ 2 = v 0 ^ 2 * Real.exp (2 * (n : ℝ)) ^ 2
          by ring]
      exact ⟨(sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hlo_sq,
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hhi_sq⟩
    · have hv0 : v 0 = 0 := (hmem_span v).mp hv1
      have hv_ne : v ≠ 0 := fun h0 ↦ hv2 (h0 ▸ Submodule.zero_mem _)
      have hv1_ne : v 1 ≠ 0 := fun h1 ↦ hv_ne (by ext i; fin_cases i <;> simp [hv0, h1])
      refine tendsto_log_norm_squeeze_exp (fun n ↦ operatorCocycle T A n () v)
        (abs_pos.mpr hv1_ne) (abs_pos.mpr hv1_ne) fun n ↦ ?_
      have hsq : ‖operatorCocycle T A n () v‖ ^ 2 =
          (|v 1| * Real.exp ((-1 : ℝ) * (n : ℝ))) ^ 2 := by
        dsimp only [T, A]; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
          diagCLE_iterate_apply, diagCLE_iterate_apply]
        simp [c, hv0, ← Real.exp_nat_mul, sq_abs, mul_pow, mul_comm]
      have hnorm := (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
      exact ⟨hnorm.ge, hnorm.le⟩
  have hdet_int : ∫ ω, Real.log |LinearMap.det ((A ω : V →L[ℝ] V) : V →ₗ[ℝ] V)| ∂μ = 1 := by
    let b0 : Module.Basis (Fin 2) ℝ V :=
      (Pi.basisFun ℝ (Fin 2)).map (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm
    have hmat : LinearMap.toMatrix b0 b0 ((A () : V →L[ℝ] V) : V →ₗ[ℝ] V) = Matrix.diagonal c := by
      have hA_b0 : ∀ j : Fin 2, ((A () : V →L[ℝ] V) : V →ₗ[ℝ] V) (b0 j) = c j • b0 j := fun j ↦ by
        ext i; change c i * (b0 j) i = c j * (b0 j) i
        have hb : (b0 j) i = if i = j then 1 else 0 := by
          dsimp only [b0]; rw [Module.Basis.map_apply, Pi.basisFun_apply]
          change (Pi.single j 1 : Fin 2 → ℝ) i = _; simp [Pi.single_apply, eq_comm]
        rw [hb]; split_ifs with hij <;> simp [hij]
      ext i j; rw [LinearMap.toMatrix_apply, hA_b0 j, map_smul, Finsupp.smul_apply,
        Module.Basis.repr_self, Finsupp.single_apply, Matrix.diagonal_apply]
      split_ifs with hij <;> simp_all
    have hdet1 : LinearMap.det ((A () : V →L[ℝ] V) : V →ₗ[ℝ] V) = Real.exp 1 := by
      rw [← LinearMap.det_toMatrix b0, hmat, Matrix.det_diagonal, Fin.prod_univ_two]
      simp [c, ← Real.exp_add]; norm_num
    rw [integral_dirac _ (), hdet1, abs_of_pos (Real.exp_pos _), Real.log_exp]
  have hsp : Module.finrank ℝ (Submodule.span ℝ {e1}) = 1 := finrank_span_singleton he1_ne
  have hm0 : F₀.multiplicity 0 = 1 := by
    rw [OseledetsLyapunovFlag.multiplicity_def]
    change Module.finrank ℝ (⊤ : Submodule ℝ V) - Module.finrank ℝ (Submodule.span ℝ {e1}) = 1
    rw [finrank_top, finrank_euclideanSpace_fin, hsp]
  have hm1 : F₀.multiplicity 1 = 1 := by
    rw [OseledetsLyapunovFlag.multiplicity_def]
    change Module.finrank ℝ (Submodule.span ℝ {e1}) - Module.finrank ℝ (⊥ : Submodule ℝ V) = 1
    rw [finrank_bot, hsp]
  refine ⟨A, F₀, fun _ _ ↦ rfl, hflag, hdet_int, rfl, rfl,
    fun _ ↦ ⟨rfl, rfl, hm0, hm1⟩, fun F hF ↦ ?_⟩
  obtain ⟨hnum, hexp, _, hmult⟩ := isOseledetsLyapunovFlag_eq_data hflag hF
  refine ⟨hnum.symm, ?_, ?_, ?_, ?_⟩
  · exact (hexp ⟨0, Nat.zero_lt_two⟩).symm
  · exact (hexp ⟨1, Nat.one_lt_two⟩).symm
  · exact (hmult ⟨0, Nat.zero_lt_two⟩).symm.trans hm0
  · exact (hmult ⟨1, Nat.one_lt_two⟩).symm.trans hm1

/-- Non-degenerate 3-dimensional multiplicity witness for `OseledetsLyapunovFlag` and
`IsOseledetsLyapunovFlag` with repeated exponent `3` (multiplicity `2`) and `-2` (multiplicity `1`)
on `diag(e³, e³, e⁻²)`, directly verifying the flag `F₀`, its weighted sum `2·3 + 1·(-2) = 4`, and
uniqueness of exponents and multiplicities for any Oseledets flag of the cocycle. -/
theorem oseledets_diagonal_fin3_multiplicity_witness :
    let V := EuclideanSpace ℝ (Fin 3)
    let c : Fin 3 → ℝ := ![Real.exp 3, Real.exp 3, Real.exp (-2)]
    ∃ (A : Unit → V ≃L[ℝ] V) (F₀ : OseledetsLyapunovFlag V),
      (∀ x i, A () x i = c i * x i) ∧
      IsOseledetsLyapunovFlag (fun n ↦ operatorCocycle id A n ()) F₀ ∧
      F₀.numExponents = 2 ∧ F₀.subspace 1 = Submodule.span ℝ {EuclideanSpace.single 2 1} ∧
      (∑ j : Fin F₀.numExponents, (F₀.multiplicity j : ℝ) * F₀.exponent j = 4) ∧
      (∀ _ : F₀.numExponents = 2,
        F₀.exponent ⟨0, by omega⟩ = 3 ∧ F₀.exponent ⟨1, by omega⟩ = -2 ∧
        F₀.multiplicity ⟨0, by omega⟩ = 2 ∧ F₀.multiplicity ⟨1, by omega⟩ = 1) ∧
      (∀ F : OseledetsLyapunovFlag V,
        IsOseledetsLyapunovFlag (fun n ↦ operatorCocycle id A n ()) F →
        ∃ hF : F.numExponents = 2,
          F.exponent ⟨0, by omega⟩ = 3 ∧ F.exponent ⟨1, by omega⟩ = -2 ∧
          F.multiplicity ⟨0, by omega⟩ = 2 ∧ F.multiplicity ⟨1, by omega⟩ = 1) := by
  intro V c
  let T : Unit → Unit := id
  have hc : ∀ i, c i ≠ 0 := fun i ↦ by fin_cases i <;> exact (Real.exp_pos _).ne'
  let A : Unit → V ≃L[ℝ] V := fun _ ↦ diagCLE c hc
  let e2 : V := EuclideanSpace.single 2 1
  have he2_ne : e2 ≠ 0 := fun h0 ↦ by have := congrArg (· 2) h0; simp [e2] at this
  have hmem_span : ∀ v : V, v ∈ Submodule.span ℝ {e2} ↔ v 0 = 0 ∧ v 1 = 0 := fun v ↦ by
    rw [Submodule.mem_span_singleton]
    refine ⟨fun ⟨t, ht⟩ ↦ ⟨?_, ?_⟩, fun ⟨hv0, hv1⟩ ↦ ⟨v 2, by
      ext i; change v 2 * e2 i = v i; fin_cases i <;> simp [e2, hv0, hv1]⟩⟩
    · have h0 : t * e2 0 = v 0 := congrArg (· 0) ht; simpa [e2] using h0.symm
    · have h1 : t * e2 1 = v 1 := congrArg (· 1) ht; simpa [e2] using h1.symm
  let F₀ : OseledetsLyapunovFlag V := mkTwoStepFlag (a := 3) (b := -2) (by norm_num) he2_ne
    (fun hmem ↦ by have h01 := (hmem_span (EuclideanSpace.single 0 1)).mp hmem; simp at h01)
  have hflag : IsOseledetsLyapunovFlag (fun n ↦ operatorCocycle T A n ()) F₀ := by
    intro j v hv1 hv2; fin_cases j
    · have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra hnot; push Not at hnot; exact hv2 ((hmem_span v).mpr hnot)
      let m := Real.sqrt (v 0 ^ 2 + v 1 ^ 2)
      have hm_sq : m ^ 2 = v 0 ^ 2 + v 1 ^ 2 := Real.sq_sqrt (by positivity)
      have hm_pos : 0 < m := Real.sqrt_pos.mpr (by
        rcases hv01 with h0 | h1 <;>
          [exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _);
           exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)])
      have hv_ne : v ≠ 0 := fun h0 ↦ by rcases hv01 with h | h <;> simp [h0] at h
      refine tendsto_log_norm_squeeze_exp (fun n ↦ operatorCocycle T A n () v)
        hm_pos (norm_pos_iff.mpr hv_ne) fun n ↦ ?_
      have hsq : ‖operatorCocycle T A n () v‖ ^ 2 =
          (v 0 ^ 2 + v 1 ^ 2) * Real.exp (3 * (n : ℝ)) ^ 2 +
            v 2 ^ 2 * Real.exp (-2 * (n : ℝ)) ^ 2 := by
        have hpow : ∀ a : ℝ, Real.exp a ^ n = Real.exp (a * (n : ℝ)) :=
          fun a ↦ by rw [← Real.exp_nat_mul, mul_comm]
        dsimp only [T, A]; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
          diagCLE_iterate_apply, diagCLE_iterate_apply, diagCLE_iterate_apply]
        simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [hpow 3, hpow (-2)]; ring
      have hlo_sq : (m * Real.exp (3 * (n : ℝ))) ^ 2 ≤ ‖operatorCocycle T A n () v‖ ^ 2 := by
        rw [mul_pow, hm_sq, hsq]
        linarith [mul_nonneg (sq_nonneg (v 2)) (sq_nonneg (Real.exp (-2 * (n : ℝ))))]
      have hhi_sq : ‖operatorCocycle T A n () v‖ ^ 2 ≤ (‖v‖ * Real.exp (3 * (n : ℝ))) ^ 2 := by
        rw [hsq, mul_pow ‖v‖, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, add_mul, add_mul]
        have hexp_le : Real.exp (-2 * (n : ℝ)) ≤ Real.exp (3 * (n : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have h1 : v 2 ^ 2 * Real.exp (-2 * (n : ℝ)) ^ 2 ≤ v 2 ^ 2 * Real.exp (3 * (n : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Real.exp_pos _).le hexp_le 2) (sq_nonneg _)
        linarith
      exact ⟨(sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hlo_sq,
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hhi_sq⟩
    · obtain ⟨hv0, hv1⟩ := (hmem_span v).mp hv1
      have hv_ne : v ≠ 0 := fun h0 ↦ hv2 (h0 ▸ Submodule.zero_mem _)
      have hv2_ne : v 2 ≠ 0 := fun h2 ↦ hv_ne (by ext i; fin_cases i <;> simp [hv0, hv1, h2])
      refine tendsto_log_norm_squeeze_exp (fun n ↦ operatorCocycle T A n () v)
        (abs_pos.mpr hv2_ne) (abs_pos.mpr hv2_ne) fun n ↦ ?_
      have hsq : ‖operatorCocycle T A n () v‖ ^ 2 = (|v 2| * Real.exp (-2 * (n : ℝ))) ^ 2 := by
        dsimp only [T, A]; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
          diagCLE_iterate_apply, diagCLE_iterate_apply, diagCLE_iterate_apply]
        simp [c, hv0, hv1, ← Real.exp_nat_mul, sq_abs, mul_pow, mul_comm]
      have hnorm := (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
      exact ⟨hnorm.ge, hnorm.le⟩
  have hsp : Module.finrank ℝ (Submodule.span ℝ {e2}) = 1 := finrank_span_singleton he2_ne
  have hm0 : F₀.multiplicity 0 = 2 := by
    rw [OseledetsLyapunovFlag.multiplicity_def]
    change Module.finrank ℝ (⊤ : Submodule ℝ V) - Module.finrank ℝ (Submodule.span ℝ {e2}) = 2
    rw [finrank_top, finrank_euclideanSpace_fin, hsp]
  have hm1 : F₀.multiplicity 1 = 1 := by
    rw [OseledetsLyapunovFlag.multiplicity_def]
    change Module.finrank ℝ (Submodule.span ℝ {e2}) - Module.finrank ℝ (⊥ : Submodule ℝ V) = 1
    rw [finrank_bot, hsp]
  have hsum4 : ∑ j : Fin F₀.numExponents, (F₀.multiplicity j : ℝ) * F₀.exponent j = 4 := by
    change ∑ j : Fin 2, (F₀.multiplicity j : ℝ) * F₀.exponent j = 4
    rw [Fin.sum_univ_two, hm0, hm1]
    simp [F₀]; norm_num
  refine ⟨A, F₀, fun _ _ ↦ rfl, hflag, rfl, rfl, hsum4,
    fun _ ↦ ⟨rfl, rfl, hm0, hm1⟩, fun F hF ↦ ?_⟩
  obtain ⟨hnum, hexp, _, hmult⟩ := isOseledetsLyapunovFlag_eq_data hflag hF
  refine ⟨hnum.symm, ?_, ?_, ?_, ?_⟩
  · exact (hexp ⟨0, Nat.zero_lt_two⟩).symm
  · exact (hexp ⟨1, Nat.one_lt_two⟩).symm
  · exact (hmult ⟨0, Nat.zero_lt_two⟩).symm.trans hm0
  · exact (hmult ⟨1, Nat.one_lt_two⟩).symm.trans hm1

/-- Negative witness: replacing the top Lyapunov exponent `2` of `diag(e², e⁻¹)` with an incorrect
value `5` fails `IsOseledetsLyapunovFlag`. -/
theorem not_isOseledetsLyapunovFlag_wrongExponent_witness :
    let V := EuclideanSpace ℝ (Fin 2)
    let c : Fin 2 → ℝ := ![Real.exp 2, Real.exp (-1)]
    ∃ (A : Unit → V ≃L[ℝ] V) (F_bad : OseledetsLyapunovFlag V),
      (∀ x i, A () x i = c i * x i) ∧ F_bad.numExponents = 2 ∧
      (∀ h : F_bad.numExponents = 2, F_bad.exponent ⟨0, by omega⟩ = 5) ∧
      (∀ h : F_bad.numExponents = 2,
        F_bad.subspace ⟨1, by omega⟩ = Submodule.span ℝ {EuclideanSpace.single 1 1}) ∧
      ¬ IsOseledetsLyapunovFlag (fun n ↦ operatorCocycle id A n ()) F_bad := by
  intro V c
  have hc : ∀ i, c i ≠ 0 := fun i ↦ by fin_cases i <;> exact (Real.exp_pos _).ne'
  let A : Unit → V ≃L[ℝ] V := fun _ ↦ diagCLE c hc
  let e1 : V := EuclideanSpace.single 1 1; let e0 : V := EuclideanSpace.single 0 1
  have he1_ne : e1 ≠ 0 := fun h0 ↦ by have := congrArg (· 1) h0; simp [e1] at this
  have he0_not : e0 ∉ Submodule.span ℝ {e1} := fun hmem ↦ by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
    have h0 : t * e1 0 = e0 0 := congrArg (· 0) ht; simp [e0, e1] at h0
  let F_bad := mkTwoStepFlag (a := 5) (b := -1) (by norm_num) he1_ne he0_not
  refine ⟨A, F_bad, fun _ _ ↦ rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun hbad ↦ ?_⟩
  have hlim5 := hbad 0 e0 (by simp [F_bad, mkTwoStepFlag]) he0_not
  have hlim2 : Tendsto (fun n : ℕ ↦ Real.log ‖operatorCocycle id A n () e0‖ / (n : ℝ))
      atTop (𝓝 2) := by
    refine tendsto_log_norm_squeeze_exp (fun n ↦ operatorCocycle id A n () e0)
      zero_lt_one zero_lt_one fun n ↦ ?_
    have hsq : ‖operatorCocycle id A n () e0‖ ^ 2 = (1 * Real.exp (2 * (n : ℝ))) ^ 2 := by
      have hpow : Real.exp 2 ^ n = Real.exp (2 * (n : ℝ)) := by rw [← Real.exp_nat_mul, mul_comm]
      dsimp only [A]; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
        diagCLE_iterate_apply, diagCLE_iterate_apply]
      simp only [c, e0, Matrix.cons_val_zero, Matrix.cons_val_one, hpow]; simp
    have hnorm := (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    exact ⟨hnorm.ge, hnorm.le⟩
  have h52 : (5 : ℝ) = 2 := by
    simpa [F_bad, mkTwoStepFlag] using tendsto_nhds_unique hlim5 hlim2
  norm_num at h52

end Dynamics.LivsicOseledetsBSG
