module

public import PaperLib.Dynamics.Ergodic.JewettKriegerFdn.RokhlinTowerUniformPartitions
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic
public import PaperLib.Dynamics.Ergodic.JewettKriegerFdn.UniformBlockRefinementCore1

/-!
# Inductive Uniform Block Coding and Minimal Subshift Construction

This module formalizes the symbolic dynamics of minimal strictly ergodic subshifts,
combinatorial block-averaging bounds for spacer-tiled Rokhlin towers, and the inductive
uniform block-refinement construction on ergodic aperiodic standard Borel probability systems.

## Main Definitions
* `shiftMap`, `shiftMapInv`: the two-sided left and right shift maps on `ℤ → α`.
* `shiftWord`, `shiftCylinder`, `shiftWordFreq`: finite-word extraction, cylinder sets,
  and empirical word frequencies in the symbolic shift space `ℤ → α`.
* `IsSubshift`, `HasUniformWordFreq`, `IsMinimalSubshift`: closed shift-invariant subsets,
  uniform convergence of cylinder word frequencies, and topological minimality.
* `itinerary`, `itineraryMeasure`, `symbolicSupport`: the two-sided symbolic coding map,
  its pushforward shift-invariant measure, and its essential symbolic support.
* `spacerTilingCode`: measurable recoding of a finite partition outside a Rokhlin tower
  by tiling spacer excursions with a fixed uniform block.
* `recurrentSet`: the invariant full-measure set of points returning to a base set
  infinitely often in both past and future.

## Main Results
* `isMinimalSubshift_of_hasUniformWordFreq`: a subshift with uniform word frequencies that
  are strictly positive on all occurring words is minimal.
* `unique_measure_of_hasUniformWordFreq`: a subshift with uniform word frequencies admits
  at most one shift-invariant Borel probability measure supported on it (unique ergodicity).
* `strictly_ergodic_minimal_of_uniform_partition`: a partition with a.e. uniform word
  frequencies yields a minimal, uniquely ergodic symbolic support.
* `abs_shiftWordFreq_sub_le_of_block_decomp`: combinatorial frequency bound for any
  two-sided sequence decomposed into uniform `H`-blocks, uniform `N`-spacer blocks,
  and short tails.
* `exists_uniform_block_approx` and `exists_uniform_block_approx_le`: single-step uniform
  block recoding of any finite measurable partition on an ergodic aperiodic system.
* `exists_inductive_uniform_block_seq`: inductive sequence of uniform block refinements
  with summable modifications and an a.e. stabilizing measurable limit partition.
-/

@[expose] public section

namespace PaperLib.Dynamics.Ergodic.JewettKriegerFdn.UniformBlockRefinement

open MeasureTheory Filter Set Topology
open scoped ENNReal
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.RokhlinTowerUniformPartitions

/-! ### Section 1: Symbolic Shift Space, Cylinders, Uniform Frequencies, and Minimality -/

section TowerRecoding

variable {X α : Type*} [MeasurableSpace X] [MeasurableSpace α]

/-- The spacer-tiling recoding of `π : X → α` associated to a Rokhlin tower `T` of height `H`,
a uniform filler block `u₀ : Fin N → α` (`0 < N`), and a fallback symbol `a₀ : α`. It agrees
with `π` on `T.towerSet` and tiles each excursion outside `T.towerSet` with periodic copies
of `u₀`. -/
noncomputable def spacerTilingCode (e : X ≃ᵐ X) {H N : ℕ} (T : RokhlinTower e H)
    (π : X → α) (u₀ : Fin N → α) (hN : 0 < N) (a₀ : α) (x : X) : α :=
  open scoped Classical in
  if x ∈ T.towerSet then π x
  else if h : ∃ k : ℕ, (e.symm)^[k] x ∈ T.base then
    u₀ ⟨(Nat.find h - H) % N, Nat.mod_lt _ hN⟩
  else a₀

omit [MeasurableSpace α] in
lemma spacerTilingCode_eq_of_mem_towerSet (e : X ≃ᵐ X) {H N : ℕ} (T : RokhlinTower e H)
    (π : X → α) (u₀ : Fin N → α) (hN : 0 < N) (a₀ : α) {x : X} (hx : x ∈ T.towerSet) :
    spacerTilingCode e T π u₀ hN a₀ x = π x := by
  simp [spacerTilingCode, hx]

omit [MeasurableSpace α] in
lemma spacerTilingCode_diff_subset (e : X ≃ᵐ X) {H N : ℕ} (T : RokhlinTower e H)
    (π : X → α) (u₀ : Fin N → α) (hN : 0 < N) (a₀ : α) :
    {x | spacerTilingCode e T π u₀ hN a₀ x ≠ π x} ⊆ T.towerSetᶜ := by
  intro x hx
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff] at hx ⊢
  intro hmem
  exact hx (spacerTilingCode_eq_of_mem_towerSet e T π u₀ hN a₀ hmem)

lemma measurable_spacerTilingCode (e : X ≃ᵐ X) {H N : ℕ} (T : RokhlinTower e H)
    (π : X → α) (hπ : Measurable π) (u₀ : Fin N → α) (hN : 0 < N) (a₀ : α) :
    Measurable (spacerTilingCode e T π u₀ hN a₀) := by
  intro s hs
  classical
  let A : ℕ → Set X := fun k => (e.symm)^[k] ⁻¹' T.base
  let D : ℕ → Set X := fun k => T.towerSetᶜ ∩ (A k ∩ ⋂ j : Fin k, (A j.1)ᶜ)
  let E : Set X := T.towerSetᶜ ∩ (⋃ k : ℕ, A k)ᶜ
  have hA : ∀ k, MeasurableSet (A k) := fun k =>
    (e.symm.measurable.iterate k) T.measurableSet_base
  have hD : ∀ k, MeasurableSet (D k) := fun k =>
    T.measurableSet_towerSet.compl.inter
      ((hA k).inter (MeasurableSet.iInter fun j => (hA j.1).compl))
  have hE : MeasurableSet E :=
    T.measurableSet_towerSet.compl.inter (MeasurableSet.iUnion hA).compl
  have hpre : spacerTilingCode e T π u₀ hN a₀ ⁻¹' s =
      (T.towerSet ∩ π ⁻¹' s) ∪
      (⋃ k : ℕ, if u₀ ⟨(k - H) % N, Nat.mod_lt _ hN⟩ ∈ s then D k else ∅) ∪
      (if a₀ ∈ s then E else ∅) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion,
      spacerTilingCode]
    by_cases hxT : x ∈ T.towerSet
    · simp only [hxT, ↓reduceIte, true_and]
      have hnotD : ∀ k, x ∉ D k := fun k h => h.1 hxT
      have hnotE : x ∉ E := fun h => h.1 hxT
      constructor
      · intro h; exact Or.inl (Or.inl h)
      · rintro ((h | ⟨k, hk⟩) | h)
        · exact h
        · split_ifs at hk
          · exact (hnotD k hk).elim
          · exact hk.elim
        · split_ifs at h
          · exact (hnotE h).elim
          · exact h.elim
    · simp only [hxT, ↓reduceIte, false_and, false_or]
      by_cases hex : ∃ k : ℕ, (e.symm)^[k] x ∈ T.base
      · simp only [hex, ↓reduceDIte]
        set k₀ := Nat.find hex
        have hk₀_mem : x ∈ A k₀ := Nat.find_spec hex
        have hk₀_D : x ∈ D k₀ := by
          refine ⟨hxT, hk₀_mem, Set.mem_iInter.mpr fun j => ?_⟩
          exact Nat.find_min hex j.2
        have hnotE : x ∉ E := fun h => h.2 (Set.mem_iUnion.mpr ⟨k₀, hk₀_mem⟩)
        constructor
        · intro h
          refine Or.inl ⟨k₀, ?_⟩
          have h' : u₀ ⟨(k₀ - H) % N, Nat.mod_lt _ hN⟩ ∈ s := by
            dsimp only [k₀]
            convert h
          simp [h', hk₀_D]
        · rintro (⟨k, hk⟩ | h)
          · split_ifs at hk with hmem
            · have hkeq : k = k₀ := by
                have hle : k₀ ≤ k := Nat.find_min' hex hk.2.1
                by_contra hne
                have hlt : k₀ < k := lt_of_le_of_ne hle (Ne.symm hne)
                exact (Set.mem_iInter.mp hk.2.2 ⟨k₀, hlt⟩) hk₀_mem
              rw [hkeq] at hmem
              dsimp only [k₀] at hmem
              convert hmem
            · exact hk.elim
          · split_ifs at h
            · exact (hnotE h).elim
            · exact h.elim
      · simp only [hex, ↓reduceDIte]
        have hnotD : ∀ k, x ∉ D k := fun k h => hex ⟨k, h.2.1⟩
        have hxE : x ∈ E := ⟨hxT, by simpa [A] using hex⟩
        constructor
        · intro h
          exact Or.inr (by simp [h, hxE])
        · rintro (⟨k, hk⟩ | h)
          · split_ifs at hk
            · exact (hnotD k hk).elim
            · exact hk.elim
          · split_ifs at h with hmem
            · exact hmem
            · exact h.elim
  rw [hpre]
  refine ((T.measurableSet_towerSet.inter (hπ hs)).union ?_).union ?_
  · exact MeasurableSet.iUnion fun k => by
      split_ifs
      · exact hD k
      · exact MeasurableSet.empty
  · split_ifs
    · exact hE
    · exact MeasurableSet.empty

omit [MeasurableSpace α] in
/-- On a spacer excursion between consecutive visits `s < t` to `T.base` along an orbit of `e`,
the spacer-tiling recoding reproduces `u₀` on every complete `N`-block after the first `H`
steps. -/
lemma spacerTilingCode_on_spacer (e : X ≃ᵐ X) {H N : ℕ} (T : RokhlinTower e H)
    (π : X → α) (u₀ : Fin N → α) (hN : 0 < N) (a₀ : α)
    (x : X) (s t : ℤ) (hs : (e.toEquiv ^ s) x ∈ T.base)
    (_hst : s + (H : ℤ) ≤ t)
    (hno : ∀ r : ℤ, s < r → r < t → (e.toEquiv ^ r) x ∉ T.base)
    (j : ℕ) (hj : s + (H : ℤ) + ((j + 1) * N : ℕ) ≤ t) (i : Fin N) :
    spacerTilingCode e T π u₀ hN a₀
      ((e.toEquiv ^ (s + (H : ℤ) + (j * N : ℕ) + (i.1 : ℤ))) x) = u₀ i := by
  classical
  let m : ℕ := H + j * N + i.1
  let y : X := (e.toEquiv ^ (s + (H : ℤ) + (j * N : ℕ) + (i.1 : ℤ))) x
  have hm_cast : (m : ℤ) = (H : ℤ) + (j * N : ℕ) + (i.1 : ℤ) := by
    simp only [m]
    push_cast
    ring
  have hsymm : ∀ k : ℕ, (e.symm)^[k] y = (e.toEquiv ^ (s + (m : ℤ) - (k : ℤ))) x := by
    intro k
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id_eq, Nat.cast_zero, sub_zero, y, m]
      congr 2
      push_cast
      ring
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      change (e.toEquiv⁻¹) ((e.toEquiv ^ (s + (m : ℤ) - (k : ℤ))) x) = _
      rw [← zpow_neg_one, ← Equiv.Perm.mul_apply, ← zpow_add]
      congr 2
      push_cast
      ring
  have hi : i.1 < N := i.2
  have hj' : s + (H : ℤ) + (j * N : ℕ) + (N : ℤ) ≤ t := by
    have hmul : ((j + 1) * N : ℕ) = j * N + N := by ring
    rw [hmul, Nat.cast_add] at hj
    linarith
  have hy_not_tower : y ∉ T.towerSet := by
    intro hy
    simp only [RokhlinTower.towerSet, Set.mem_iUnion, Set.mem_image] at hy
    rcases hy with ⟨⟨k, hk⟩, z, hz, hzy⟩
    have hz_eq : (e.symm)^[k] y = z := by
      rw [← hzy]
      exact Function.LeftInverse.iterate e.symm_apply_apply k z
    rw [hsymm k] at hz_eq
    have hmem : (e.toEquiv ^ (s + (m : ℤ) - (k : ℤ))) x ∈ T.base := hz_eq ▸ hz
    exact hno (s + (m : ℤ) - (k : ℤ)) (by omega) (by omega) hmem
  have hm : (e.symm)^[m] y ∈ T.base := by
    rw [hsymm m]
    simpa only [add_sub_cancel_right] using hs
  have hex : ∃ k : ℕ, (e.symm)^[k] y ∈ T.base := ⟨m, hm⟩
  have hfind : Nat.find hex = m := by
    apply le_antisymm (Nat.find_min' hex hm)
    by_contra hlt
    push Not at hlt
    have hspec : (e.symm)^[Nat.find hex] y ∈ T.base := Nat.find_spec hex
    rw [hsymm (Nat.find hex)] at hspec
    exact hno (s + (m : ℤ) - (Nat.find hex : ℤ)) (by omega) (by omega) hspec
  change spacerTilingCode e T π u₀ hN a₀ y = u₀ i
  unfold spacerTilingCode
  rw [ite_eq_right hy_not_tower, dite_eq_left hex]
  congr 1
  ext
  simp only [hfind, m]
  have hsub : H + j * N + i.1 - H = i.1 + j * N := by omega
  rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]

/-- The `e`-invariant set of points whose two-sided orbit enters `B` infinitely often in both
past and future. -/
def recurrentSet (e : X ≃ᵐ X) (B : Set X) : Set X :=
  {x | (∀ n : ℤ, ∃ m : ℤ, m ≤ n ∧ (e.toEquiv ^ m) x ∈ B) ∧
       (∀ n : ℤ, ∃ m : ℤ, n ≤ m ∧ (e.toEquiv ^ m) x ∈ B)}

lemma recurrentSet_properties (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (herg : Ergodic e μ) (B : Set X) (hB : MeasurableSet B) (hpos : 0 < μ B) :
    MeasurableSet (recurrentSet e B) ∧
      MapsTo e (recurrentSet e B) (recurrentSet e B) ∧
      MapsTo e.symm (recurrentSet e B) (recurrentSet e B) ∧
      μ (recurrentSet e B)ᶜ = 0 := by
  let P : Set X := ⋃ k : ℕ, (e.symm)^[k] ⁻¹' B
  let F : Set X := ⋃ k : ℕ, e^[k] ⁻¹' B
  have hP : MeasurableSet P :=
    MeasurableSet.iUnion fun k => hB.preimage (e.symm.measurable.iterate k)
  have hF : MeasurableSet F :=
    MeasurableSet.iUnion fun k => hB.preimage (e.measurable.iterate k)
  have hzpow_add_nat : ∀ (n : ℤ) (k : ℕ) (x : X),
      e^[k] ((e.toEquiv ^ n) x) = (e.toEquiv ^ (n + (k : ℤ))) x := by
    intro n k x
    rw [← pow_toEquiv_apply, ← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, add_comm]
  have hzpow_sub_nat : ∀ (n : ℤ) (k : ℕ) (x : X),
      (e.symm)^[k] ((e.toEquiv ^ n) x) = (e.toEquiv ^ (n - (k : ℤ))) x := by
    intro n k x
    rw [← pow_toEquiv_apply e.symm k]
    have hsymm : e.symm.toEquiv ^ k = e.toEquiv ^ (-(k : ℤ)) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      rfl
    rw [hsymm, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_eq_sub]
  have hrec : recurrentSet e B =
      (⋂ n : ℤ, (fun x => (e.toEquiv ^ n) x) ⁻¹' P) ∩
      (⋂ n : ℤ, (fun x => (e.toEquiv ^ n) x) ⁻¹' F) := by
    ext x
    simp only [recurrentSet, P, F, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage,
      mem_iUnion]
    constructor
    · rintro ⟨hpast, hfut⟩
      refine ⟨fun n => ?_, fun n => ?_⟩
      · rcases hpast n with ⟨m, hmn, hm⟩
        refine ⟨(n - m).toNat, ?_⟩
        rw [hzpow_sub_nat, Int.toNat_of_nonneg (sub_nonneg.mpr hmn), sub_sub_cancel]
        exact hm
      · rcases hfut n with ⟨m, hnm, hm⟩
        refine ⟨(m - n).toNat, ?_⟩
        rw [hzpow_add_nat, Int.toNat_of_nonneg (sub_nonneg.mpr hnm), add_sub_cancel]
        exact hm
    · rintro ⟨hpast, hfut⟩
      refine ⟨fun n => ?_, fun n => ?_⟩
      · rcases hpast n with ⟨k, hk⟩
        rw [hzpow_sub_nat] at hk
        exact ⟨n - (k : ℤ), by omega, hk⟩
      · rcases hfut n with ⟨k, hk⟩
        rw [hzpow_add_nat] at hk
        exact ⟨n + (k : ℤ), by omega, hk⟩
  have hmeas : MeasurableSet (recurrentSet e B) := by
    rw [hrec]
    exact (MeasurableSet.iInter fun n => hP.preimage (measurable_zpow_toEquiv e n)).inter
      (MeasurableSet.iInter fun n => hF.preimage (measurable_zpow_toEquiv e n))
  have hmaps_e : MapsTo e (recurrentSet e B) (recurrentSet e B) := by
    intro x ⟨hpast, hfut⟩
    have hstep : ∀ m : ℤ, (e.toEquiv ^ m) (e x) = (e.toEquiv ^ (m + 1)) x := by
      intro m
      rw [zpow_add_one]
      rfl
    refine ⟨fun n => ?_, fun n => ?_⟩
    · rcases hpast (n + 1) with ⟨m, hmn, hm⟩
      refine ⟨m - 1, by omega, ?_⟩
      rw [hstep, sub_add_cancel]
      exact hm
    · rcases hfut (n + 1) with ⟨m, hnm, hm⟩
      refine ⟨m - 1, by omega, ?_⟩
      rw [hstep, sub_add_cancel]
      exact hm
  have hmaps_symm : MapsTo e.symm (recurrentSet e B) (recurrentSet e B) := by
    intro x ⟨hpast, hfut⟩
    have hstep : ∀ m : ℤ, (e.toEquiv ^ m) (e.symm x) = (e.toEquiv ^ (m - 1)) x := by
      intro m
      rw [zpow_sub_one]
      rfl
    refine ⟨fun n => ?_, fun n => ?_⟩
    · rcases hpast (n - 1) with ⟨m, hmn, hm⟩
      refine ⟨m + 1, by omega, ?_⟩
      rw [hstep, add_sub_cancel_right]
      exact hm
    · rcases hfut (n - 1) with ⟨m, hnm, hm⟩
      refine ⟨m + 1, by omega, ?_⟩
      rw [hstep, add_sub_cancel_right]
      exact hm
  have hmp_zpow : ∀ n : ℤ, MeasurePreserving (fun x : X => (e.toEquiv ^ n) x) μ μ := by
    intro n
    cases n with
    | ofNat k =>
      have h : (fun x : X => (e.toEquiv ^ Int.ofNat k) x) = e^[k] := by
        ext x; exact pow_toEquiv_apply e k x
      rw [h]
      exact herg.toMeasurePreserving.iterate k
    | negSucc k =>
      have h : (fun x : X => (e.toEquiv ^ Int.negSucc k) x) = (e.symm)^[k + 1] := by
        ext x; exact zpow_negSucc_toEquiv_apply e k x
      rw [h]
      exact (herg.toMeasurePreserving.symm e).iterate (k + 1)
  have hP_null : μ Pᶜ = 0 := by
    rw [prob_compl_eq_zero_iff hP]
    exact measure_iUnion_past_eq_one e μ herg B hB hpos
  have hF_null : μ Fᶜ = 0 := by
    rw [prob_compl_eq_zero_iff hF]
    have hsub : (⋃ m : ℕ, e^[m + 1] ⁻¹' B) ⊆ F :=
      iUnion_subset fun m => subset_iUnion (fun k : ℕ => e^[k] ⁻¹' B) (m + 1)
    exact le_antisymm prob_le_one
      ((measure_iUnion_future_eq_one e μ herg B hB hpos).symm.trans_le (measure_mono hsub))
  have hcompl_null : μ (recurrentSet e B)ᶜ = 0 := by
    rw [hrec, compl_inter, compl_iInter, compl_iInter]
    refine measure_union_null ?_ ?_
    · refine measure_iUnion_null fun n => ?_
      rw [← preimage_compl, (hmp_zpow n).measure_preimage hP.compl.nullMeasurableSet]
      exact hP_null
    · refine measure_iUnion_null fun n => ?_
      rw [← preimage_compl, (hmp_zpow n).measure_preimage hF.compl.nullMeasurableSet]
      exact hF_null
  exact ⟨hmeas, hmaps_e, hmaps_symm, hcompl_null⟩

/-- Single-step uniform block coding: on an ergodic aperiodic standard Borel probability
system, any finite measurable partition `π : X → α` can be modified on a set of measure `< ε`
to a measurable partition `π'` whose length-`L` empirical word frequencies converge uniformly
on a measurable `e`-invariant full-measure set `X₀` to within `δ` of the original cylinder
measures of `π`. -/
theorem exists_uniform_block_approx
    [StandardBorelSpace X] [Finite α] [Nonempty α] [MeasurableSingletonClass α]
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (herg : Ergodic e μ) (hap : IsAperiodic e μ)
    (π : X → α) (hπ : Measurable π) (L : ℕ) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (π' : X → α) (X₀ : Set X) (W₀ : ℕ),
      Measurable π' ∧
      MeasurableSet X₀ ∧
      MapsTo e X₀ X₀ ∧
      MapsTo e.symm X₀ X₀ ∧
      μ X₀ᶜ = 0 ∧
      μ.real {x | π' x ≠ π x} < ε ∧
      ∀ W ≥ W₀, ∀ x ∈ X₀, ∀ w : Fin L → α,
        |wordFreq e π' L w W x - μ.real (wordCylinder e π L w)| < δ := by
  classical
  let a₀ : α := Classical.arbitrary α
  let N₀ : ℕ := max 1 (Nat.ceil (8 * (L : ℝ) / δ) + 1)
  have hN₀_pos : 0 < N₀ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  obtain ⟨N, hN_ge, T₁, hT₁_compl, hT₁_unif⟩ :=
    exists_rokhlinTower_uniform_subwordFreq e μ herg hap π hπ L N₀ (δ / 8) (1 / 2)
      (by positivity) (by norm_num)
  have hN_ge' : N₀ ≤ N := le_trans (le_max_left _ _) hN_ge
  have hN : 0 < N := lt_of_lt_of_le hN₀_pos hN_ge'
  have hT₁_base_nonempty : T₁.base.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hts : μ T₁.towerSet = 0 := by
      rw [T₁.measure_towerSet μ herg.toMeasurePreserving, h, measure_empty, mul_zero]
    have hc : μ.real T₁.towerSetᶜ = 1 := by
      rw [probReal_compl_eq_one_sub T₁.measurableSet_towerSet, Measure.real, hts]
      simp
    linarith
  obtain ⟨x₁, hx₁⟩ := hT₁_base_nonempty
  let u₀ : Fin N → α := itineraryWord e π N x₁
  have hu₀ : ∀ w : Fin L → α, |subwordFreq u₀ w - μ.real (wordCylinder e π L w)| ≤ δ / 8 :=
    fun w => le_of_lt (hT₁_unif x₁ hx₁ w)
  let H₀ : ℕ := max N (Nat.ceil (8 * (N : ℝ) / δ) + 1)
  have hε' : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
  obtain ⟨H, hH_ge, T, hT_compl, hT_unif⟩ :=
    exists_rokhlinTower_uniform_subwordFreq e μ herg hap π hπ L H₀ (δ / 8) (min ε (1 / 2))
      (by positivity) hε'
  have hH_ge' : H₀ ≤ H := le_trans (le_max_left _ _) hH_ge
  have hNH : N ≤ H := le_trans (le_max_left _ _) hH_ge'
  have hH_pos : 0 < H := lt_of_lt_of_le hN hNH
  have hT_base_pos : 0 < μ T.base := by
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero] at h0
    have hts : μ T.towerSet = 0 := by
      rw [T.measure_towerSet μ herg.toMeasurePreserving, h0, mul_zero]
    have hc : μ.real T.towerSetᶜ = 1 := by
      rw [probReal_compl_eq_one_sub T.measurableSet_towerSet, Measure.real, hts]
      simp
    have hlt : μ.real T.towerSetᶜ < 1 / 2 := lt_of_lt_of_le hT_compl (min_le_right _ _)
    linarith
  let π' : X → α := spacerTilingCode e T π u₀ hN a₀
  let X₀ : Set X := recurrentSet e T.base
  let W₀ : ℕ := max 1 (Nat.ceil (16 * ((H : ℝ) + (N : ℝ)) / δ) + 1)
  have hrec := recurrentSet_properties e μ herg T.base T.measurableSet_base hT_base_pos
  refine ⟨π', X₀, W₀,
    measurable_spacerTilingCode e T π hπ u₀ hN a₀,
    hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2, ?_, ?_⟩
  · have hsub : {x | π' x ≠ π x} ⊆ T.towerSetᶜ :=
      spacerTilingCode_diff_subset e T π u₀ hN a₀
    calc μ.real {x | π' x ≠ π x}
        ≤ μ.real T.towerSetᶜ := measureReal_mono hsub
      _ < min ε (1 / 2) := hT_compl
      _ ≤ ε := min_le_left _ _
  · intro W hW_ge x hx w
    have hW_pos : 0 < W := lt_of_lt_of_le (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) hW_ge
    rw [← shiftWordFreq_itinerary]
    let B : Set ℤ := {s : ℤ | (e.toEquiv ^ s) x ∈ T.base}
    have hsep : ∀ s ∈ B, ∀ t ∈ B, s < t → s + (H : ℤ) ≤ t := by
      intro s hs t ht hst
      by_contra hlt
      push Not at hlt
      let k : ℕ := (t - s).toNat
      have hk_pos : 0 < k := by omega
      have hk_lt : k < H := by omega
      have hkt : s + (k : ℤ) = t := by omega
      have hmem0 : (e.toEquiv ^ t) x ∈ e^[0] '' T.base := ⟨(e.toEquiv ^ t) x, ht, rfl⟩
      have hmemk : (e.toEquiv ^ t) x ∈ e^[k] '' T.base := by
        refine ⟨(e.toEquiv ^ s) x, hs, ?_⟩
        rw [← pow_toEquiv_apply, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add,
          add_comm (k : ℤ) s, hkt]
      have hne : (⟨0, hH_pos⟩ : Fin H) ≠ ⟨k, hk_lt⟩ := by
        intro heq
        have : 0 = k := congrArg Fin.val heq
        omega
      have hdisj : Disjoint (e^[0] '' T.base) (e^[k] '' T.base) := T.4 hne
      exact Set.disjoint_left.mp hdisj hmem0 hmemk
    have hbelow : ∀ z : ℤ, ∃ s ∈ B, s ≤ z := by
      intro z
      obtain ⟨s, hsz, hs⟩ := hx.1 z
      exact ⟨s, hs, hsz⟩
    have habove : ∀ z : ℤ, ∃ t ∈ B, z ≤ t := by
      intro z
      obtain ⟨t, hzt, ht⟩ := hx.2 z
      exact ⟨t, ht, hzt⟩
    have hHgood : ∀ s ∈ B,
        |subwordFreq (fun i : Fin H => itinerary e π' x (s + (i.1 : ℤ))) w -
          μ.real (wordCylinder e π L w)| ≤ δ / 8 := by
      intro s hs
      have hword : (fun i : Fin H => itinerary e π' x (s + (i.1 : ℤ))) =
          itineraryWord e π H ((e.toEquiv ^ s) x) := by
        ext i
        simp only [itinerary, itineraryWord]
        have hstep : (e.toEquiv ^ (s + (i.1 : ℤ))) x = e^[i.1] ((e.toEquiv ^ s) x) := by
          rw [add_comm, zpow_add, Equiv.Perm.mul_apply, zpow_natCast, pow_toEquiv_apply]
        rw [hstep]
        have hmem_tower : e^[i.1] ((e.toEquiv ^ s) x) ∈ T.towerSet :=
          Set.mem_iUnion.mpr ⟨i, ⟨(e.toEquiv ^ s) x, hs, rfl⟩⟩
        exact spacerTilingCode_eq_of_mem_towerSet e T π u₀ hN a₀ hmem_tower
      rw [hword]
      exact le_of_lt (hT_unif ((e.toEquiv ^ s) x) hs w)
    have hNgood : ∀ s ∈ B, ∀ t ∈ B, s < t → (∀ r ∈ B, s < r → t ≤ r) →
        ∀ j : ℕ, s + (H : ℤ) + ((j + 1) * N : ℕ) ≤ t →
        |subwordFreq (fun i : Fin N =>
            itinerary e π' x (s + (H : ℤ) + (j * N : ℕ) + (i.1 : ℤ))) w -
          μ.real (wordCylinder e π L w)| ≤ δ / 8 := by
      intro s hs t ht hst hnext j hj
      have hword : (fun i : Fin N =>
          itinerary e π' x (s + (H : ℤ) + (j * N : ℕ) + (i.1 : ℤ))) = u₀ := by
        ext i
        exact spacerTilingCode_on_spacer e T π u₀ hN a₀ x s t hs (hsep s hs t ht hst)
          (fun r hsr hrt hrB => not_le.mpr hrt (hnext r hrB hsr)) j hj i
      rw [hword]
      exact hu₀ w
    have hbound := abs_shiftWordFreq_sub_le_of_block_decomp
      (itinerary e π' x) B L N H W w (μ.real (wordCylinder e π L w)) (δ / 8)
      hN hNH hW_pos measureReal_nonneg
      ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ) (by positivity)
      hsep hbelow habove hHgood hNgood
    have hLN : (L : ℝ) / (N : ℝ) < δ / 8 := by
      have hN_gt : 8 * (L : ℝ) / δ < (N : ℝ) := by
        have h1 : (Nat.ceil (8 * (L : ℝ) / δ) : ℝ) < (N : ℝ) := by
          have : Nat.ceil (8 * (L : ℝ) / δ) + 1 ≤ N :=
            le_trans (le_max_right _ _) hN_ge'
          exact_mod_cast (Nat.lt_of_succ_le this)
        exact lt_of_le_of_lt (Nat.le_ceil _) h1
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ))]
      have h2 : 8 * (L : ℝ) < (N : ℝ) * δ := by
        rwa [div_lt_iff₀ hδ] at hN_gt
      linarith
    have hNH_lt : (N : ℝ) / (H : ℝ) < δ / 8 := by
      have hH_gt : 8 * (N : ℝ) / δ < (H : ℝ) := by
        have h1 : (Nat.ceil (8 * (N : ℝ) / δ) : ℝ) < (H : ℝ) := by
          have : Nat.ceil (8 * (N : ℝ) / δ) + 1 ≤ H :=
            le_trans (le_max_right _ _) hH_ge'
          exact_mod_cast (Nat.lt_of_succ_le this)
        exact lt_of_le_of_lt (Nat.le_ceil _) h1
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (H : ℝ))]
      have h2 : 8 * (N : ℝ) < (H : ℝ) * δ := by
        rwa [div_lt_iff₀ hδ] at hH_gt
      linarith
    have hHN_W : 2 * (H : ℝ) / (W : ℝ) + 2 * (N : ℝ) / (W : ℝ) < δ / 8 := by
      have hW_gt : 16 * ((H : ℝ) + (N : ℝ)) / δ < (W : ℝ) := by
        have h1 : (Nat.ceil (16 * ((H : ℝ) + (N : ℝ)) / δ) : ℝ) < (W : ℝ) := by
          have : Nat.ceil (16 * ((H : ℝ) + (N : ℝ)) / δ) + 1 ≤ W :=
            le_trans (le_max_right _ _) hW_ge
          exact_mod_cast (Nat.lt_of_succ_le this)
        exact lt_of_le_of_lt (Nat.le_ceil _) h1
      have h2 : 16 * ((H : ℝ) + (N : ℝ)) < (W : ℝ) * δ := by
        rwa [div_lt_iff₀ hδ] at hW_gt
      have hW_rpos : (0 : ℝ) < (W : ℝ) := by positivity
      rw [← add_div, div_lt_iff₀ hW_rpos]
      linarith
    linarith

/-- Cylinder measure additivity over length-`L` extensions of a shorter word of length `L' ≤ L`. -/
lemma wordCylinder_measureReal_eq_sum_ext [Fintype α] [DecidableEq α] [MeasurableSingletonClass α]
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (π : X → α) (hπ : Measurable π) {L' L : ℕ} (hLL : L' ≤ L) (w' : Fin L' → α) :
    μ.real (wordCylinder e π L' w') =
      ∑ w ∈ (Finset.univ : Finset (Fin L → α)).filter
        (fun w => (fun i : Fin L' => w ⟨i.1, lt_of_lt_of_le i.2 hLL⟩) = w'),
        μ.real (wordCylinder e π L w) := by
  let S : Finset (Fin L → α) := (Finset.univ : Finset (Fin L → α)).filter
    (fun w => (fun i : Fin L' => w ⟨i.1, lt_of_lt_of_le i.2 hLL⟩) = w')
  have hmem : ∀ (k : ℕ) (u : Fin k → α) (x : X),
      x ∈ wordCylinder e π k u ↔ ∀ i : Fin k, π (e^[i.1] x) = u i := by
    intro k u x
    rw [wordCylinder_eq_iInter]
    simp
  have hunion : wordCylinder e π L' w' = ⋃ w ∈ S, wordCylinder e π L w := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, hmem, S]
    constructor
    · intro hx
      refine ⟨fun i : Fin L => π (e^[i.1] x), ?_, fun i => rfl⟩
      ext i
      exact hx i
    · rintro ⟨w, hw, hwx⟩ i
      rw [hwx ⟨i.1, lt_of_lt_of_le i.2 hLL⟩]
      exact congr_fun hw i
  have hdisj : (S : Set (Fin L → α)).PairwiseDisjoint (fun w => wordCylinder e π L w) := by
    intro w₁ _ w₂ _ hne
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ => hne ?_
    ext i
    rw [← (hmem L w₁ x).mp hx₁ i, (hmem L w₂ x).mp hx₂ i]
  rw [hunion, measureReal_biUnion_finset hdisj (fun w _ => measurableSet_wordCylinder e hπ L w)]

omit [MeasurableSpace α] in
/-- Word frequency additivity over length-`L` extensions of a shorter word of length `L' ≤ L`. -/
lemma wordFreq_eq_sum_ext [Fintype α] [DecidableEq α]
    (e : X ≃ᵐ X) (π : X → α) {L' L : ℕ} (hLL : L' ≤ L) (w' : Fin L' → α) (W : ℕ) (x : X) :
    wordFreq e π L' w' W x =
      ∑ w ∈ (Finset.univ : Finset (Fin L → α)).filter
        (fun w => (fun i : Fin L' => w ⟨i.1, lt_of_lt_of_le i.2 hLL⟩) = w'),
        wordFreq e π L w W x := by
  simp_rw [wordFreq_eq_card_div]
  rw [← Finset.sum_div, ← Nat.cast_sum]
  congr 1
  norm_cast
  have hmap : ∀ k ∈ (Finset.univ : Finset (Fin W)).filter
      (fun k => itineraryWord e π L' (e^[k.1] x) = w'),
      itineraryWord e π L (e^[k.1] x) ∈
        (Finset.univ : Finset (Fin L → α)).filter
          (fun w => (fun i : Fin L' => w ⟨i.1, lt_of_lt_of_le i.2 hLL⟩) = w') := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    funext i
    rw [← hk]
    rfl
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  refine Finset.sum_congr rfl fun w hw => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  intro hk
  funext i
  rw [← hw, ← hk]
  rfl

/-- Multi-length uniform block approximation: simultaneous uniformity for all word lengths
`L' ≤ L` within tolerance `δ`. -/
theorem exists_uniform_block_approx_le
    [StandardBorelSpace X] [Finite α] [Nonempty α] [MeasurableSingletonClass α]
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (herg : Ergodic e μ) (hap : IsAperiodic e μ)
    (π : X → α) (hπ : Measurable π) (L : ℕ) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (π' : X → α) (X₀ : Set X) (W₀ : ℕ),
      Measurable π' ∧
      MeasurableSet X₀ ∧
      MapsTo e X₀ X₀ ∧
      MapsTo e.symm X₀ X₀ ∧
      μ X₀ᶜ = 0 ∧
      μ.real {x | π' x ≠ π x} < ε ∧
      ∀ L' ≤ L, ∀ W ≥ W₀, ∀ x ∈ X₀, ∀ w : Fin L' → α,
        |wordFreq e π' L' w W x - μ.real (wordCylinder e π L' w)| < δ := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let δ' : ℝ := δ / ((Fintype.card α : ℝ) ^ L + 1)
  have hδ' : 0 < δ' := by positivity
  obtain ⟨π', X₀, W₀, hπ', hX₀, hmap, hmap_symm, hX₀c, hdiff, hfreq⟩ :=
    exists_uniform_block_approx e μ herg hap π hπ L ε δ' hε hδ'
  refine ⟨π', X₀, W₀, hπ', hX₀, hmap, hmap_symm, hX₀c, hdiff, ?_⟩
  intro L' hLL W hW x hx w'
  let S : Finset (Fin L → α) :=
    (Finset.univ : Finset (Fin L → α)).filter
      (fun w => (fun i : Fin L' => w ⟨i.1, lt_of_lt_of_le i.2 hLL⟩) = w')
  have hcard : (S.card : ℝ) ≤ (Fintype.card α : ℝ) ^ L := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  calc
    |wordFreq e π' L' w' W x - μ.real (wordCylinder e π L' w')|
      = |∑ w ∈ S, (wordFreq e π' L w W x - μ.real (wordCylinder e π L w))| := by
        rw [wordFreq_eq_sum_ext e π' hLL w' W x,
          wordCylinder_measureReal_eq_sum_ext e μ π hπ hLL w', Finset.sum_sub_distrib]
    _ ≤ ∑ w ∈ S, |wordFreq e π' L w W x - μ.real (wordCylinder e π L w)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w ∈ S, δ' := Finset.sum_le_sum fun w _ => (hfreq W hW x hx w).le
    _ = (S.card : ℝ) * δ' := by rw [Finset.sum_const, nsmul_eq_mul]
    _ < ((Fintype.card α : ℝ) ^ L + 1) * δ' :=
        mul_lt_mul_of_pos_right (by linarith) hδ'
    _ = δ := mul_div_cancel₀ δ (by positivity)

/-! ### Section 4: Inductive Uniform Block Refinement Sequence and Borel-Cantelli Limit -/

/-- Borel-Cantelli a.e. stabilization for a sequence of measurable partitions with summable
stepwise modification measures. -/
lemma ae_eventually_eq_of_summable_diff
    [Countable α] [MeasurableSingletonClass α] [Nonempty α]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (P : ℕ → X → α) (hP : ∀ n, Measurable (P n))
    (ε : ℝ) (hε : 0 < ε)
    (hdiff : ∀ n, μ.real {x | P (n + 1) x ≠ P n x} < ε / (2 : ℝ) ^ (n + 1)) :
    ∃ (Plim : X → α),
      Measurable Plim ∧
      (∀ᵐ x ∂μ, ∃ N : ℕ, ∀ n ≥ N, P n x = Plim x) ∧
      μ.real {x | Plim x ≠ P 0 x} ≤ ε := by
  classical
  let E : ℕ → Set X := fun n => {x | P (n + 1) x ≠ P n x}
  have hgeom : HasSum (fun n : ℕ => ε / (2 : ℝ) ^ (n + 1)) ε := by
    have h1 : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) (1 - 1 / 2)⁻¹ :=
      hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
    have h2 : HasSum (fun n : ℕ => (ε / 2) * (1 / 2 : ℝ) ^ n) ((ε / 2) * (1 - 1 / 2)⁻¹) :=
      h1.mul_left (ε / 2)
    convert h2 using 1
    · ext n
      rw [pow_succ', div_eq_mul_inv, one_div, inv_pow, mul_inv, ← mul_assoc]
      ring
    · ring
  have hsum_le : ∑' n : ℕ, μ (E n) ≤ ENNReal.ofReal ε := by
    have hle : ∀ n : ℕ, μ (E n) ≤ ENNReal.ofReal (ε / (2 : ℝ) ^ (n + 1)) := fun n => by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (E n))]
      exact ENNReal.ofReal_le_ofReal (hdiff n).le
    calc
      ∑' n : ℕ, μ (E n) ≤ ∑' n : ℕ, ENNReal.ofReal (ε / (2 : ℝ) ^ (n + 1)) :=
        tsum_le_tsum hle
      _ = ENNReal.ofReal (∑' n : ℕ, ε / (2 : ℝ) ^ (n + 1)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hgeom.summable).symm
      _ = ENNReal.ofReal ε := by rw [hgeom.tsum_eq]
  have hlimsup : μ (limsup E atTop) = 0 :=
    measure_limsup_atTop_eq_zero (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum_le)
  let a₀ : α := Classical.arbitrary α
  let S : Set X := {x | ∃ N : ℕ, ∀ n ≥ N, P n x = P N x}
  let Plim : X → α := fun x =>
    if h : ∃ N : ℕ, ∀ n ≥ N, P n x = P N x then P (Nat.find h) x else a₀
  have hT_meas : ∀ a : α, MeasurableSet (⋃ N : ℕ, ⋂ n ≥ N, P n ⁻¹' {a}) := fun a =>
    MeasurableSet.iUnion fun N =>
      MeasurableSet.iInter fun n =>
        MeasurableSet.iInter fun _ => (measurableSet_singleton a).preimage (hP n)
  have hS_eq : S = ⋃ a : α, ⋃ N : ℕ, ⋂ n ≥ N, P n ⁻¹' {a} := by
    ext x
    simp only [S, mem_ofPred_eq, mem_iUnion, mem_iInter, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨N, hN⟩
      exact ⟨P N x, N, fun n hn => hN n hn⟩
    · rintro ⟨a, N, hN⟩
      exact ⟨N, fun n hn => (hN n hn).trans (hN N le_rfl).symm⟩
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    exact MeasurableSet.iUnion hT_meas
  have hPlim_meas : Measurable Plim := by
    intro s _
    rw [show Plim ⁻¹' s = ⋃ a ∈ s, Plim ⁻¹' {a} by ext x; simp]
    refine MeasurableSet.biUnion s.to_countable fun a _ => ?_
    have hpre : Plim ⁻¹' {a} = (⋃ N : ℕ, ⋂ n ≥ N, P n ⁻¹' {a}) ∪ (if a = a₀ then Sᶜ else ∅) := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_union, mem_iUnion, mem_iInter]
      constructor
      · intro hx
        by_cases h : ∃ N : ℕ, ∀ n ≥ N, P n x = P N x
        · left
          refine ⟨Nat.find h, fun n hn => ?_⟩
          have hPlim_x : Plim x = P (Nat.find h) x := dite_eq_left h
          rw [← hx, hPlim_x]
          exact Nat.find_spec h n hn
        · right
          have hPlim_x : Plim x = a₀ := dite_eq_right h
          have ha : a = a₀ := hx.symm.trans hPlim_x
          simp [ha, S, h]
      · rintro (⟨N, hN⟩ | hx)
        · have h : ∃ N : ℕ, ∀ n ≥ N, P n x = P N x :=
            ⟨N, fun n hn => (hN n hn).trans (hN N le_rfl).symm⟩
          have hPlim_x : Plim x = P (Nat.find h) x := dite_eq_left h
          rw [hPlim_x]
          have h1 := Nat.find_spec h (max N (Nat.find h)) (le_max_right _ _)
          have h2 := hN (max N (Nat.find h)) (le_max_left _ _)
          exact h1.symm.trans h2
        · split_ifs at hx with ha
          · subst ha
            have h : ¬ ∃ N : ℕ, ∀ n ≥ N, P n x = P N x := hx
            exact dite_eq_right h
          · exact False.elim hx
    rw [hpre]
    refine (hT_meas a).union ?_
    split_ifs
    · exact hS_meas.compl
    · exact MeasurableSet.empty
  have hae : ∀ᵐ x ∂μ, ∃ N : ℕ, ∀ n ≥ N, P n x = Plim x := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) hlimsup
    by_contra hnot
    rw [mem_limsup_iff_frequently_mem, not_frequently, eventually_atTop] at hnot
    obtain ⟨N, hN⟩ := hnot
    have hconst : ∀ n ≥ N, P n x = P N x := by
      intro n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      induction k with
      | zero => simp
      | succ k ih =>
        have hk : P (N + k + 1) x = P (N + k) x := by
          have := hN (N + k) (Nat.le_add_right N k)
          simp only [E, mem_ofPred_eq, not_not] at this
          exact this
        rw [← add_assoc, hk, ih (Nat.le_add_right N k)]
    have h : ∃ N : ℕ, ∀ n ≥ N, P n x = P N x := ⟨N, hconst⟩
    have hPlim_x : Plim x = P (Nat.find h) x := dite_eq_left h
    exact hx ⟨Nat.find h, fun n hn => (Nat.find_spec h n hn).trans hPlim_x.symm⟩
  have hdiff0 : μ.real {x | Plim x ≠ P 0 x} ≤ ε := by
    have hsub : {x | Plim x ≠ P 0 x} ⊆ ⋃ n : ℕ, E n := by
      intro x hx
      by_contra hnot
      simp only [mem_iUnion, E, mem_ofPred_eq, not_exists, not_not] at hnot
      have hconst : ∀ n : ℕ, P n x = P 0 x := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => exact (hnot n).trans ih
      have h : ∃ N : ℕ, ∀ n ≥ N, P n x = P N x :=
        ⟨0, fun n _ => hconst n⟩
      have hPlim_x : Plim x = P (Nat.find h) x := dite_eq_left h
      exact hx (hPlim_x.trans (hconst (Nat.find h)))
    have hμ : μ {x | Plim x ≠ P 0 x} ≤ ENNReal.ofReal ε :=
      (measure_mono hsub).trans ((measure_iUnion_le E).trans hsum_le)
    calc
      μ.real {x | Plim x ≠ P 0 x} = (μ {x | Plim x ≠ P 0 x}).toReal := rfl
      _ ≤ (ENNReal.ofReal ε).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ
      _ = ε := ENNReal.toReal_ofReal hε.le
  exact ⟨Plim, hPlim_meas, hae, hdiff0⟩

/-- Inductive uniform block refinement: starting from any finite measurable partition
`π : X → α` on an ergodic aperiodic standard Borel probability system and any `ε > 0`,
there exists an inductive sequence of measurable partitions `P n`, invariant full-measure
sets `X_n`, window thresholds `W_n`, and an a.e. stabilizing measurable limit partition `Plim`
such that `P 0 = π`, each step modifies a set of measure `< ε / 2^{n+1}`, `P (n + 1)` is
uniform for all words of length `≤ n + 1` within `1 / 2^{n+1}` on `X_n`, and
`μ.real {x | Plim x ≠ π x} ≤ ε`. -/
theorem exists_inductive_uniform_block_seq
    [StandardBorelSpace X] [Finite α] [Nonempty α] [MeasurableSingletonClass α]
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (herg : Ergodic e μ) (hap : IsAperiodic e μ)
    (π : X → α) (hπ : Measurable π) (ε : ℝ) (hε : 0 < ε) :
    ∃ (P : ℕ → X → α) (Xseq : ℕ → Set X) (Wseq : ℕ → ℕ) (Plim : X → α),
      P 0 = π ∧
      (∀ n, Measurable (P n)) ∧
      Measurable Plim ∧
      (∀ n, MeasurableSet (Xseq n) ∧ MapsTo e (Xseq n) (Xseq n) ∧
        MapsTo e.symm (Xseq n) (Xseq n) ∧ μ (Xseq n)ᶜ = 0) ∧
      (∀ n, μ.real {x | P (n + 1) x ≠ P n x} < ε / (2 : ℝ) ^ (n + 1)) ∧
      (∀ n, ∀ L ≤ n + 1, ∀ W ≥ Wseq n, ∀ x ∈ Xseq n, ∀ w : Fin L → α,
        |wordFreq e (P (n + 1)) L w W x - μ.real (wordCylinder e (P n) L w)| <
          1 / (2 : ℝ) ^ (n + 1)) ∧
      (∀ᵐ x ∂μ, ∃ N : ℕ, ∀ n ≥ N, P n x = Plim x) ∧
      μ.real {x | Plim x ≠ π x} ≤ ε := by
  have hstep : ∀ (n : ℕ) (p : {f : X → α // Measurable f}),
      ∃ (π' : X → α) (X₀ : Set X) (W₀ : ℕ),
        Measurable π' ∧
        MeasurableSet X₀ ∧
        MapsTo e X₀ X₀ ∧
        MapsTo e.symm X₀ X₀ ∧
        μ X₀ᶜ = 0 ∧
        μ.real {x | π' x ≠ p.1 x} < ε / (2 : ℝ) ^ (n + 1) ∧
        ∀ L' ≤ n + 1, ∀ W ≥ W₀, ∀ x ∈ X₀, ∀ w : Fin L' → α,
          |wordFreq e π' L' w W x - μ.real (wordCylinder e p.1 L' w)| <
            1 / (2 : ℝ) ^ (n + 1) := fun n p =>
    exists_uniform_block_approx_le e μ herg hap p.1 p.2 (n + 1)
      (ε / (2 : ℝ) ^ (n + 1)) (1 / (2 : ℝ) ^ (n + 1)) (by positivity) (by positivity)
  let Psub : ℕ → {f : X → α // Measurable f} :=
    Nat.rec ⟨π, hπ⟩ fun n p =>
      ⟨(hstep n p).choose, (hstep n p).choose_spec.choose_spec.choose_spec.1⟩
  let P : ℕ → X → α := fun n => (Psub n).1
  let Xseq : ℕ → Set X := fun n => (hstep n (Psub n)).choose_spec.choose
  let Wseq : ℕ → ℕ := fun n => (hstep n (Psub n)).choose_spec.choose_spec.choose
  have hspec := fun n => (hstep n (Psub n)).choose_spec.choose_spec.choose_spec
  obtain ⟨Plim, hPlim_meas, hPlim_ae, hPlim_diff⟩ :=
    ae_eventually_eq_of_summable_diff μ P (fun n => (Psub n).2) ε hε
      (fun n => (hspec n).2.2.2.2.2.1)
  refine ⟨P, Xseq, Wseq, Plim, rfl, fun n => (Psub n).2, hPlim_meas, ?_, ?_, ?_, hPlim_ae,
      hPlim_diff⟩
  · intro n
    exact ⟨(hspec n).2.1, (hspec n).2.2.1, (hspec n).2.2.2.1, (hspec n).2.2.2.2.1⟩
  · intro n
    exact (hspec n).2.2.2.2.2.1
  · intro n
    exact (hspec n).2.2.2.2.2.2

end TowerRecoding

end PaperLib.Dynamics.Ergodic.JewettKriegerFdn.UniformBlockRefinement
