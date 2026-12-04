module

public import PaperLib.Combinatorics.HypergraphRegularity.InducedRemoval.LoebMeasure

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity

/-!
# Keisler's Fubini Theorem on Loeb Probability Spaces

This module establishes Keisler's Fubini theorem for Loeb probability spaces on
`UltraTuple N U (j + l)`, covering internal sets, Loeb null sets, arbitrary Loeb-measurable
sets, and bounded Loeb-measurable real-valued functions.
-/

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti.UniformHypergraph.InducedRemoval

open TauCeti.UniformHypergraph

/-! ### Completeness and ultrafilter-limit helpers -/

section Helpers

variable {N : ℕ → ℕ} {U : Ultrafilter ℕ} {k : ℕ}

public lemma measurableSet_of_ae_eq_loeb (hN : ∀ n, 0 < N n) (hU : (U : Filter ℕ) ≤ atTop)
    {S T : Set (UltraTuple N U k)} (hT : MeasurableSet[loebMeasurableSpace hN U k] T)
    (hnull : loebMeasure hN hU k (symmDiff S T) = 0) :
    MeasurableSet[loebMeasurableSpace hN U k] S := by
  have hdiff : MeasurableSet[loebMeasurableSpace hN U k] (symmDiff S T) :=
    measurableSet_of_loebMeasure_eq_zero hN hU hnull
  have hEq : S = symmDiff T (symmDiff S T) := by
    ext x; simp only [Set.mem_symmDiff]
    by_cases h1 : x ∈ S <;> by_cases h2 : x ∈ T <;> simp [h1, h2]
  rw [hEq]
  exact (hT.diff hdiff).union (hdiff.diff hT)

public lemma measurable_of_ae_eq_loeb (hN : ∀ n, 0 < N n) (hU : (U : Filter ℕ) ≤ atTop)
    {f g : UltraTuple N U k → ℝ} (hg : Measurable[loebMeasurableSpace hN U k] g)
    (hae : f =ᵐ[loebMeasure hN hU k] g) :
    Measurable[loebMeasurableSpace hN U k] f := by
  let _ : MeasurableSpace (UltraTuple N U k) := loebMeasurableSpace hN U k
  intro s hs
  have hsub : symmDiff (f ⁻¹' s) (g ⁻¹' s) ⊆ {x | f x ≠ g x} := by
    intro x hx
    simp only [Set.mem_symmDiff, Set.mem_preimage] at hx
    intro heq
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (heq ▸ h1)
    · exact h2 (heq.symm ▸ h1)
  have hnull : loebMeasure hN hU k (symmDiff (f ⁻¹' s) (g ⁻¹' s)) = 0 :=
    measure_mono_null hsub (ae_iff.mp hae)
  exact measurableSet_of_ae_eq_loeb hN hU (hg hs) hnull

public lemma ultraLim_finset_sum {ι : Type*} (s : Finset ι) (a : ι → ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (h0 : ∀ i ∈ s, ∀ᶠ n in (U : Filter ℕ), 0 ≤ a i n)
    (h1 : ∀ i ∈ s, ∀ᶠ n in (U : Filter ℕ), a i n ≤ M) :
    ultraLim U (fun n ↦ ∑ i ∈ s, a i n) = ∑ i ∈ s, ultraLim U (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have h0j : ∀ᶠ n in (U : Filter ℕ), 0 ≤ a j n := h0 j (Finset.mem_insert_self j s)
    have h1j : ∀ᶠ n in (U : Filter ℕ), a j n ≤ M := h1 j (Finset.mem_insert_self j s)
    have h0s : ∀ᶠ n in (U : Filter ℕ), 0 ≤ ∑ i ∈ s, a i n := by
      have hall := (Filter.eventually_all_finset s).mpr fun i hi ↦
        h0 i (Finset.mem_insert_of_mem hi)
      exact hall.mono fun n hn ↦ Finset.sum_nonneg hn
    have h1s : ∀ᶠ n in (U : Filter ℕ), ∑ i ∈ s, a i n ≤ (#s : ℝ) * M := by
      have hall := (Filter.eventually_all_finset s).mpr fun i hi ↦
        h1 i (Finset.mem_insert_of_mem hi)
      exact hall.mono fun n hn ↦ by
        calc ∑ i ∈ s, a i n ≤ ∑ _i ∈ s, M := Finset.sum_le_sum hn
          _ = (#s : ℝ) * M := by simp
    have hM' : M ≤ ((#s : ℝ) + 1) * M := by
      have : (0 : ℝ) ≤ (#s : ℝ) * M := by positivity
      linarith
    have hMs' : (#s : ℝ) * M ≤ ((#s : ℝ) + 1) * M := by linarith
    have heq : (fun n ↦ ∑ i ∈ insert j s, a i n) = fun n ↦ a j n + ∑ i ∈ s, a i n := by
      funext n; exact Finset.sum_insert hj
    rw [heq, Finset.sum_insert hj,
      ultraLim_add (M := ((#s : ℝ) + 1) * M) h0j (h1j.mono fun _ h ↦ h.trans hM')
        h0s (h1s.mono fun _ h ↦ h.trans hMs'),
      ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))]

public lemma ultraLim_const_mul {a : ℕ → ℝ} {c M : ℝ}
    (h0 : ∀ᶠ n in (U : Filter ℕ), 0 ≤ a n) (hM : ∀ᶠ n in (U : Filter ℕ), a n ≤ M) :
    ultraLim U (fun n ↦ c * a n) = c * ultraLim U a :=
  ((tendsto_ultraLim h0 hM).const_mul c).limUnder_eq

private lemma step_approx_bounds {M : ℕ} (hM : 0 < M) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (P : Fin M → Prop) [DecidablePred P]
    (himp : ∀ i : Fin M, P i → ((i.1 + 1 : ℝ) / (M : ℝ)) ≤ u)
    (hconv : ∀ i : Fin M, ((i.1 + 1 : ℝ) / (M : ℝ)) < u → P i) :
    u - 1 / (M : ℝ) ≤ (#(Finset.univ.filter P) : ℝ) / (M : ℝ) ∧
      (#(Finset.univ.filter P) : ℝ) / (M : ℝ) ≤ u := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  constructor
  · by_cases hle1 : (M : ℝ) * u ≤ 1
    · have h1 : u - 1 / (M : ℝ) ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ hMpos]
        linarith
      exact h1.trans (by positivity)
    · push Not at hle1
      have hceil_pos : 1 ≤ Nat.ceil ((M : ℝ) * u) :=
        Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by linarith))
      let q : ℕ := Nat.ceil ((M : ℝ) * u) - 1
      have hq_succ : q + 1 = Nat.ceil ((M : ℝ) * u) := Nat.sub_add_cancel hceil_pos
      have hq_lt : (q : ℝ) < (M : ℝ) * u :=
        Nat.lt_ceil.mp (by omega : q < Nat.ceil ((M : ℝ) * u))
      have hq_le_M : q ≤ M := by
        have hceil_le : Nat.ceil ((M : ℝ) * u) ≤ M :=
          Nat.ceil_le.mpr (by nlinarith)
        omega
      have hcard_le : q ≤ #(Finset.univ.filter P) := by
        calc q = #(Finset.range q) := (Finset.card_range q).symm
          _ ≤ #(Finset.univ.filter P) := by
              refine Finset.card_le_card_of_injOn
                (fun k ↦ if hk : k < M then ⟨k, hk⟩ else ⟨0, hM⟩) ?_ ?_
              · intro k hk
                have hklt : k < q := Finset.mem_range.mp hk
                have hkM : k < M := lt_of_lt_of_le hklt hq_le_M
                simp only [hkM, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter,
                  Finset.mem_univ, true_and]
                apply hconv
                rw [div_lt_iff₀ hMpos]
                have hkle : (k + 1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hklt
                linarith
              · intro k₁ hk₁ k₂ hk₂ heq
                have h1M : k₁ < M := lt_of_lt_of_le (Finset.mem_range.mp hk₁) hq_le_M
                have h2M : k₂ < M := lt_of_lt_of_le (Finset.mem_range.mp hk₂) hq_le_M
                simp only [h1M, h2M, ↓reduceDIte, Fin.mk.injEq] at heq
                exact heq
      have hMu_le : (M : ℝ) * u ≤ (q : ℝ) + 1 := by
        have hle := Nat.le_ceil ((M : ℝ) * u)
        have hcast : (Nat.ceil ((M : ℝ) * u) : ℝ) = (q : ℝ) + 1 := by exact_mod_cast hq_succ.symm
        linarith
      have hq_cast : (q : ℝ) ≤ (#(Finset.univ.filter P) : ℝ) := by exact_mod_cast hcard_le
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hMpos]
      linarith
  · rw [div_le_iff₀ hMpos]
    have hcard_le : #(Finset.univ.filter P) ≤ Nat.floor ((M : ℝ) * u) := by
      calc #(Finset.univ.filter P)
          ≤ #(Finset.range (Nat.floor ((M : ℝ) * u))) := by
            refine Finset.card_le_card_of_injOn (fun i : Fin M ↦ i.1) ?_ ?_
            · intro i hi
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              have hiu := (div_le_iff₀ hMpos).mp (himp i hi)
              have hle : i.1 + 1 ≤ Nat.floor ((M : ℝ) * u) :=
                Nat.le_floor (by push_cast; linarith)
              dsimp only
              exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
            · intro i₁ _ i₂ _ h; exact Fin.ext h
        _ = Nat.floor ((M : ℝ) * u) := Finset.card_range _
    have hfl : (Nat.floor ((M : ℝ) * u) : ℝ) ≤ (M : ℝ) * u :=
      Nat.floor_le (by positivity)
    have hcast : (#(Finset.univ.filter P) : ℝ) ≤ (Nat.floor ((M : ℝ) * u) : ℝ) := by
      exact_mod_cast hcard_le
    linarith

end Helpers

/-! ### Concatenation of ultraproduct tuples and Keisler's Fubini theorem -/

section KeislerFubini

variable {N : ℕ → ℕ} {U : Ultrafilter ℕ}

/-- Concatenate a `j`-tuple and an `l`-tuple of ultraproduct vertices. -/
@[expose] public def appendTuple {j l : ℕ} (y : UltraTuple N U j) (z : UltraTuple N U l) :
    UltraTuple N U (j + l) :=
  fun i ↦ Fin.addCases (motive := fun _ ↦ UltraVertex N U) (fun a ↦ y.coords a)
    (fun b ↦ z.coords b) i

@[simp] public lemma appendTuple_coords_castAdd {j l : ℕ}
    (y : UltraTuple N U j) (z : UltraTuple N U l) (a : Fin j) :
    (appendTuple y z).coords (Fin.castAdd l a) = y.coords a := by
  change Fin.addCases (motive := fun _ ↦ UltraVertex N U) (fun a ↦ y.coords a)
    (fun b ↦ z.coords b) (Fin.castAdd l a) = y.coords a
  simp

@[simp] public lemma appendTuple_coords_natAdd {j l : ℕ}
    (y : UltraTuple N U j) (z : UltraTuple N U l) (b : Fin l) :
    (appendTuple y z).coords (Fin.natAdd j b) = z.coords b := by
  change Fin.addCases (motive := fun _ ↦ UltraVertex N U) (fun a ↦ y.coords a)
    (fun b ↦ z.coords b) (Fin.natAdd j b) = z.coords b
  simp

@[simp] public lemma appendTuple_reindex_castAdd {j l : ℕ}
    (y : UltraTuple N U j) (z : UltraTuple N U l) :
    (appendTuple y z).reindex (Fin.castAdd l) = y := by
  ext i; simp

@[simp] public lemma appendTuple_reindex_natAdd {j l : ℕ}
    (y : UltraTuple N U j) (z : UltraTuple N U l) :
    (appendTuple y z).reindex (Fin.natAdd j) = z := by
  ext i; simp

@[simp] public lemma appendTuple_reindex_split {j l : ℕ} (x : UltraTuple N U (j + l)) :
    appendTuple (x.reindex (Fin.castAdd l)) (x.reindex (Fin.natAdd j)) = x := by
  ext i
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;> simp

@[simp] public lemma repTuple_appendTuple {j l : ℕ} (y : UltraTuple N U j) (z : UltraTuple N U l)
    (n : ℕ) :
    repTuple (appendTuple y z) n = Fin.addCases (repTuple y n) (repTuple z n) := by
  funext i
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;> simp

/-- Finite slice of `A ⊆ (Fin (j + l) → Fin m)` at fixed right coordinates `t₂ : Fin l → Fin m`. -/
@[expose] public def sliceFinset {j l m : ℕ}
    (A : Finset (Fin (j + l) → Fin m)) (t₂ : Fin l → Fin m) :
    Finset (Fin j → Fin m) :=
  Finset.univ.filter fun t₁ ↦ Fin.addCases t₁ t₂ ∈ A

@[simp] public lemma mem_sliceFinset {j l m : ℕ} {A : Finset (Fin (j + l) → Fin m)}
    {t₂ : Fin l → Fin m} {t₁ : Fin j → Fin m} :
    t₁ ∈ sliceFinset A t₂ ↔ Fin.addCases t₁ t₂ ∈ A := by
  simp [sliceFinset]

public lemma slice_internalSet {j l : ℕ} (A : ∀ n : ℕ, Finset (Fin (j + l) → Fin (N n)))
    (z : UltraTuple N U l) :
    {y : UltraTuple N U j | appendTuple y z ∈ internalSet U A} =
      internalSet U (fun n ↦ sliceFinset (A n) (repTuple z n)) := by
  ext y
  simp [mem_internalSet_iff, repTuple_appendTuple]

public lemma card_eq_sum_sliceFinset {j l m : ℕ} (A : Finset (Fin (j + l) → Fin m)) :
    #A = ∑ t₂ : Fin l → Fin m, #(sliceFinset A t₂) := by
  classical
  let e : (Fin (j + l) → Fin m) ≃ (Fin j → Fin m) × (Fin l → Fin m) :=
    { toFun := fun t ↦ (t ∘ Fin.castAdd l, t ∘ Fin.natAdd j)
      invFun := fun p ↦ Fin.addCases p.1 p.2
      left_inv := fun t ↦ by
        funext i
        refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;> simp
      right_inv := fun ⟨t₁, t₂⟩ ↦ by
        ext i <;> simp }
  have hcard : #A = #((Finset.univ : Finset ((Fin j → Fin m) × (Fin l → Fin m))).filter
      fun p ↦ Fin.addCases p.1 p.2 ∈ A) := by
    refine Finset.card_bij (fun t _ ↦ e t) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change e.symm (e t) ∈ A
      rw [e.symm_apply_apply]
      exact ht
    · intro t₁ _ t₂ _ h; exact e.injective h
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact ⟨e.symm p, hp.2, e.apply_symm_apply p⟩
  rw [hcard, Finset.card_filter, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
  rw [sliceFinset, Finset.card_filter]

/-- Keisler's Fubini theorem for internal subsets of `UltraTuple N U (j + l)`. -/
public theorem loeb_fubini_internal (hN : ∀ n, 0 < N n) (hU : (U : Filter ℕ) ≤ atTop) {j l : ℕ}
    (A : ∀ n : ℕ, Finset (Fin (j + l) → Fin (N n))) :
    Measurable[loebMeasurableSpace hN U l]
      (fun z ↦ (loebMeasure hN hU j {y | appendTuple y z ∈ internalSet U A}).toReal) ∧
    ∫ z, (loebMeasure hN hU j {y | appendTuple y z ∈ internalSet U A}).toReal
      ∂(loebMeasure hN hU l) =
      (loebMeasure hN hU (j + l) (internalSet U A)).toReal := by
  classical
  let _ : MeasurableSpace (UltraTuple N U l) := loebMeasurableSpace hN U l
  let μl := loebMeasure hN hU l
  let _ : IsProbabilityMeasure μl := isProbabilityMeasure_loebMeasure hN hU
  let F : UltraTuple N U l → ℝ :=
    fun z ↦ (loebMeasure hN hU j {y | appendTuple y z ∈ internalSet U A}).toReal
  let sdens (n : ℕ) (t₂ : Fin l → Fin (N n)) : ℝ :=
    (#(sliceFinset (A n) t₂) : ℝ) / (N n : ℝ) ^ j
  have hsdens_0 : ∀ n t₂, 0 ≤ sdens n t₂ := fun n t₂ ↦ by dsimp [sdens]; positivity
  have hsdens_1 : ∀ n t₂, sdens n t₂ ≤ 1 := fun n t₂ ↦ by
    dsimp only [sdens]
    have hpos : (0 : ℝ) < (N n : ℝ) ^ j := pow_pos (by exact_mod_cast hN n) j
    rw [div_le_one hpos]
    have hle : #(sliceFinset (A n) t₂) ≤ (N n) ^ j := by
      calc #(sliceFinset (A n) t₂)
          ≤ #(Finset.univ : Finset (Fin j → Fin (N n))) := Finset.card_le_univ _
        _ = (N n) ^ j := by simp
    exact_mod_cast hle
  have hF_eq : ∀ z, F z = ultraLim U (fun n ↦ sdens n (repTuple z n)) := by
    intro z
    dsimp only [F]
    rw [slice_internalSet, loebMeasure_internalSet hN hU,
      ENNReal.toReal_ofReal (internalDensity_nonneg hN _)]
    rfl
  have hF_0 : ∀ z, 0 ≤ F z := fun z ↦ ENNReal.toReal_nonneg
  have hF_1 : ∀ z, F z ≤ 1 := fun z ↦ by
    rw [hF_eq z]
    exact ultraLim_le (Eventually.of_forall fun n ↦ hsdens_0 n _)
      (Eventually.of_forall fun n ↦ hsdens_1 n _)
  have hF_meas : Measurable F := by
    refine measurable_of_Iio fun t ↦ ?_
    have hpre : F ⁻¹' Set.Iio t =
        ⋃ m : ℕ, internalSet U (fun n ↦ Finset.univ.filter fun t₂ : Fin l → Fin (N n) ↦
          sdens n t₂ ≤ t - 1 / ((m : ℝ) + 1)) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, mem_internalSet_iff,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hlt
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        refine ⟨m, ?_⟩
        have hlt' : F z < t - 1 / ((m : ℝ) + 1) := by linarith
        have htend := tendsto_ultraLim (U := U) (a := fun n ↦ sdens n (repTuple z n)) (M := 1)
          (Eventually.of_forall fun n ↦ hsdens_0 n _)
          (Eventually.of_forall fun n ↦ hsdens_1 n _)
        rw [← hF_eq z] at htend
        exact (htend.eventually (eventually_lt_nhds hlt')).mono fun _ h ↦ h.le
      · rintro ⟨m, hev⟩
        have htend := tendsto_ultraLim (U := U) (a := fun n ↦ sdens n (repTuple z n)) (M := 1)
          (Eventually.of_forall fun n ↦ hsdens_0 n _)
          (Eventually.of_forall fun n ↦ hsdens_1 n _)
        rw [← hF_eq z] at htend
        have hle : F z ≤ t - 1 / ((m : ℝ) + 1) := le_of_tendsto htend hev
        have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        linarith
    rw [hpre]
    exact MeasurableSet.iUnion fun m ↦ measurableSet_internalSet hN _
  refine ⟨hF_meas, ?_⟩
  have hF_int : Integrable F μl :=
    Integrable.of_bound hF_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun z ↦ by rw [Real.norm_of_nonneg (hF_0 z)]; exact hF_1 z)
  have hdiff : ∀ M : ℕ, 0 < M →
      |∫ z, F z ∂μl - (loebMeasure hN hU (j + l) (internalSet U A)).toReal| ≤
        2 / (M : ℝ) := by
    intro M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    let E (i : Fin M) : ∀ n : ℕ, Finset (Fin l → Fin (N n)) :=
      fun n ↦ Finset.univ.filter fun t₂ ↦ ((i.1 + 1 : ℝ) / (M : ℝ)) ≤ sdens n t₂
    let s : UltraTuple N U l → ℝ :=
      fun z ↦ (1 / (M : ℝ)) * ∑ i : Fin M,
        Set.indicator (internalSet U (E i)) (fun _ ↦ (1 : ℝ)) z
    have hs_bounds : ∀ z, F z - 1 / (M : ℝ) ≤ s z ∧ s z ≤ F z := by
      intro z
      have hP_imp : ∀ i : Fin M, z ∈ internalSet U (E i) → ((i.1 + 1 : ℝ) / (M : ℝ)) ≤ F z := by
        intro i hi
        have htend := tendsto_ultraLim (U := U) (a := fun n ↦ sdens n (repTuple z n)) (M := 1)
          (Eventually.of_forall fun n ↦ hsdens_0 n _)
          (Eventually.of_forall fun n ↦ hsdens_1 n _)
        rw [← hF_eq z] at htend
        exact ge_of_tendsto htend (hi.mono fun n hn ↦ (Finset.mem_filter.mp hn).2)
      have hP_conv : ∀ i : Fin M, ((i.1 + 1 : ℝ) / (M : ℝ)) < F z → z ∈ internalSet U (E i) := by
        intro i hi
        have htend := tendsto_ultraLim (U := U) (a := fun n ↦ sdens n (repTuple z n)) (M := 1)
          (Eventually.of_forall fun n ↦ hsdens_0 n _)
          (Eventually.of_forall fun n ↦ hsdens_1 n _)
        rw [← hF_eq z] at htend
        exact (htend.eventually (eventually_gt_nhds hi)).mono fun n hn ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn.le⟩
      have hsum_eq : s z =
          (#(Finset.univ.filter fun i : Fin M ↦ z ∈ internalSet U (E i)) : ℝ) / (M : ℝ) := by
        dsimp only [s]
        rw [one_div_mul_eq_div, Finset.card_filter, Nat.cast_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : z ∈ internalSet U (E i) <;> simp [hi]
      rw [hsum_eq]
      exact step_approx_bounds hM (hF_0 z) (hF_1 z) (fun i ↦ z ∈ internalSet U (E i))
        hP_imp hP_conv
    have hs_int : Integrable s μl := by
      refine Integrable.const_mul ?_ _
      refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
      exact (integrable_const (1 : ℝ)).indicator (measurableSet_internalSet hN (E i))
    have hint_s : ∫ z, s z ∂μl =
        (1 / (M : ℝ)) * ∑ i : Fin M, internalDensity N U (E i) := by
      dsimp only [s]
      rw [integral_const_mul, integral_finsetSum]
      · congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_indicator (measurableSet_internalSet hN (E i)), setIntegral_const,
          smul_eq_mul, mul_one, Measure.real, loebMeasure_internalSet hN hU,
          ENNReal.toReal_ofReal (internalDensity_nonneg hN _)]
      · intro i _
        exact (integrable_const (1 : ℝ)).indicator (measurableSet_internalSet hN (E i))
    have hstage_diff : ∀ n : ℕ,
        |(1 / (M : ℝ)) * (∑ i : Fin M, (#(E i n) : ℝ) / (N n : ℝ) ^ l) -
          (#(A n) : ℝ) / (N n : ℝ) ^ (j + l)| ≤ 1 / (M : ℝ) := by
      intro n
      have hNlpos : (0 : ℝ) < (N n : ℝ) ^ l := pow_pos (by exact_mod_cast hN n) l
      have hA_avg : (#(A n) : ℝ) / (N n : ℝ) ^ (j + l) =
          (∑ t₂ : Fin l → Fin (N n), sdens n t₂) / (N n : ℝ) ^ l := by
        rw [card_eq_sum_sliceFinset, Nat.cast_sum, pow_add, ← div_div, Finset.sum_div]
      have hE_avg : (1 / (M : ℝ)) * (∑ i : Fin M, (#(E i n) : ℝ) / (N n : ℝ) ^ l) =
          (∑ t₂ : Fin l → Fin (N n),
            (#(Finset.univ.filter fun i : Fin M ↦ ((i.1 + 1 : ℝ) / (M : ℝ)) ≤ sdens n t₂) : ℝ) /
              (M : ℝ)) / (N n : ℝ) ^ l := by
        have hswap : ∑ i : Fin M, (#(E i n) : ℝ) =
            ∑ t₂ : Fin l → Fin (N n),
              (#(Finset.univ.filter fun i : Fin M ↦
                ((i.1 + 1 : ℝ) / (M : ℝ)) ≤ sdens n t₂) : ℝ) := by
          dsimp only [E]
          simp_rw [Finset.card_filter, Nat.cast_sum]
          exact Finset.sum_comm
        calc (1 / (M : ℝ)) * (∑ i : Fin M, (#(E i n) : ℝ) / (N n : ℝ) ^ l)
            = (1 / (M : ℝ)) * ((∑ i : Fin M, (#(E i n) : ℝ)) / (N n : ℝ) ^ l) := by
                rw [← Finset.sum_div]
          _ = ((∑ i : Fin M, (#(E i n) : ℝ)) / (M : ℝ)) / (N n : ℝ) ^ l := by
                ring
          _ = ((∑ t₂ : Fin l → Fin (N n),
                (#(Finset.univ.filter fun i : Fin M ↦
                  ((i.1 + 1 : ℝ) / (M : ℝ)) ≤ sdens n t₂) : ℝ)) / (M : ℝ)) / (N n : ℝ) ^ l := by
                rw [hswap]
          _ = (∑ t₂ : Fin l → Fin (N n),
                (#(Finset.univ.filter fun i : Fin M ↦
                  ((i.1 + 1 : ℝ) / (M : ℝ)) ≤ sdens n t₂) : ℝ) / (M : ℝ)) / (N n : ℝ) ^ l := by
                rw [Finset.sum_div]
      rw [hA_avg, hE_avg, ← sub_div, ← Finset.sum_sub_distrib, abs_div,
        abs_of_pos hNlpos, div_le_iff₀ hNlpos]
      calc |∑ t₂ : Fin l → Fin (N n),
            ((#(Finset.univ.filter fun i : Fin M ↦
                ((i.1 + 1 : ℝ) / (M : ℝ)) ≤ sdens n t₂) : ℝ) / (M : ℝ) - sdens n t₂)|
          ≤ ∑ t₂ : Fin l → Fin (N n),
              |(#(Finset.univ.filter fun i : Fin M ↦
                ((i.1 + 1 : ℝ) / (M : ℝ)) ≤ sdens n t₂) : ℝ) / (M : ℝ) - sdens n t₂| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _t₂ : Fin l → Fin (N n), (1 / (M : ℝ)) := by
            refine Finset.sum_le_sum fun t₂ _ ↦ ?_
            have hb := step_approx_bounds hM (hsdens_0 n t₂) (hsdens_1 n t₂)
              (fun i ↦ ((i.1 + 1 : ℝ) / (M : ℝ)) ≤ sdens n t₂)
              (fun _ h ↦ h) (fun _ h ↦ h.le)
            rw [abs_le]; constructor <;> linarith
        _ = 1 / (M : ℝ) * (N n : ℝ) ^ l := by
            simp [mul_comm]
    have hlim_s : (1 / (M : ℝ)) * ∑ i : Fin M, internalDensity N U (E i) =
        ultraLim U (fun n ↦ (1 / (M : ℝ)) * ∑ i : Fin M, (#(E i n) : ℝ) / (N n : ℝ) ^ l) := by
      simp_rw [internalDensity_def]
      rw [← ultraLim_finset_sum Finset.univ (fun i n ↦ (#(E i n) : ℝ) / (N n : ℝ) ^ l) 1
        zero_le_one (fun i _ ↦ Eventually.of_forall (fun _ ↦ by positivity))
        (fun i _ ↦ Eventually.of_forall (internalDensity_stage_le_one hN (E i)))]
      rw [ultraLim_const_mul
        (Eventually.of_forall fun n ↦ Finset.sum_nonneg fun i _ ↦ by positivity)
        (M := (M : ℝ)) (Eventually.of_forall fun n ↦ by
          calc ∑ i : Fin M, (#(E i n) : ℝ) / (N n : ℝ) ^ l ≤ ∑ _i : Fin M, (1 : ℝ) :=
                Finset.sum_le_sum fun i _ ↦ internalDensity_stage_le_one hN (E i) n
            _ = (M : ℝ) := by simp)]
    have hpart1 : |∫ z, F z ∂μl - ∫ z, s z ∂μl| ≤ 1 / (M : ℝ) := by
      rw [← integral_sub hF_int hs_int]
      have h1 : |∫ z, (F z - s z) ∂μl| ≤ ∫ z, |F z - s z| ∂μl :=
        abs_integral_le_integral_abs
      have h2 : ∫ z, |F z - s z| ∂μl ≤ ∫ _z, (1 / (M : ℝ)) ∂μl := by
        refine integral_mono (hF_int.sub hs_int).abs (integrable_const _) fun z ↦ ?_
        have hb := hs_bounds z
        rw [abs_le]; constructor <;> linarith
      have h3 : ∫ _z, (1 / (M : ℝ)) ∂μl = 1 / (M : ℝ) := by simp
      exact h1.trans (h2.trans_eq h3)
    have hpart2 : |∫ z, s z ∂μl - (loebMeasure hN hU (j + l) (internalSet U A)).toReal| ≤
        1 / (M : ℝ) := by
      rw [hint_s, hlim_s, loebMeasure_internalSet hN hU,
        ENNReal.toReal_ofReal (internalDensity_nonneg hN _), internalDensity_def]
      have ht1 := tendsto_ultraLim (U := U)
        (a := fun n ↦ (1 / (M : ℝ)) * ∑ i : Fin M, (#(E i n) : ℝ) / (N n : ℝ) ^ l) (M := 1)
        (Eventually.of_forall fun n ↦ mul_nonneg (by positivity)
          (Finset.sum_nonneg fun i _ ↦ by positivity))
        (Eventually.of_forall fun n ↦ by
          have hsum : ∑ i : Fin M, (#(E i n) : ℝ) / (N n : ℝ) ^ l ≤ (M : ℝ) := by
            calc ∑ i : Fin M, (#(E i n) : ℝ) / (N n : ℝ) ^ l ≤ ∑ _i : Fin M, (1 : ℝ) :=
                  Finset.sum_le_sum fun i _ ↦ internalDensity_stage_le_one hN (E i) n
              _ = (M : ℝ) := by simp
          rw [one_div_mul_eq_div, div_le_one hMpos]; exact hsum)
      have ht2 := tendsto_ultraLim (U := U)
        (a := fun n ↦ (#(A n) : ℝ) / (N n : ℝ) ^ (j + l)) (M := 1)
        (Eventually.of_forall fun _ ↦ by positivity)
        (Eventually.of_forall (internalDensity_stage_le_one hN A))
      exact le_of_tendsto ((ht1.sub ht2).abs) (Eventually.of_forall hstage_diff)
    calc |∫ z, F z ∂μl - (loebMeasure hN hU (j + l) (internalSet U A)).toReal|
        = |(∫ z, F z ∂μl - ∫ z, s z ∂μl) +
            (∫ z, s z ∂μl - (loebMeasure hN hU (j + l) (internalSet U A)).toReal)| := by ring_nf
      _ ≤ |∫ z, F z ∂μl - ∫ z, s z ∂μl| +
            |∫ z, s z ∂μl - (loebMeasure hN hU (j + l) (internalSet U A)).toReal| :=
          abs_add_le _ _
      _ ≤ 1 / (M : ℝ) + 1 / (M : ℝ) := add_le_add hpart1 hpart2
      _ = 2 / (M : ℝ) := by ring
  by_contra hne
  have hpos : 0 < |∫ z, F z ∂μl - (loebMeasure hN hU (j + l) (internalSet U A)).toReal| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / |∫ z, F z ∂μl -
    (loebMeasure hN hU (j + l) (internalSet U A)).toReal|)
  have hMpos : 0 < M := by
    have : (0 : ℝ) < (M : ℝ) := lt_trans (by positivity) hM
    exact_mod_cast this
  have hbound := hdiff M hMpos
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hlt : 2 / (M : ℝ) <
      |∫ z, F z ∂μl - (loebMeasure hN hU (j + l) (internalSet U A)).toReal| := by
    rw [div_lt_iff₀ hMposR]
    linarith [(div_lt_iff₀ hpos).mp hM]
  linarith

/-- Keisler's Fubini theorem for Loeb null sets. -/
public theorem loeb_fubini_null (hN : ∀ n, 0 < N n) (hU : (U : Filter ℕ) ≤ atTop) {j l : ℕ}
    {S : Set (UltraTuple N U (j + l))} (hS : loebMeasure hN hU (j + l) S = 0) :
    ∀ᵐ z ∂(loebMeasure hN hU l),
      loebMeasure hN hU j {y | appendTuple y z ∈ S} = 0 := by
  let _ : MeasurableSpace (UltraTuple N U l) := loebMeasurableSpace hN U l
  let _ : MeasurableSpace (UltraTuple N U j) := loebMeasurableSpace hN U j
  let μl := loebMeasure hN hU l
  let μj := loebMeasure hN hU j
  let _ : IsProbabilityMeasure μl := isProbabilityMeasure_loebMeasure hN hU
  have hcov : ∀ m : ℕ, ∃ A : ℕ → ∀ n : ℕ, Finset (Fin (j + l) → Fin (N n)),
      S ⊆ ⋃ i, internalSet U (A i) ∧
      ∑' i, loebMeasure hN hU (j + l) (internalSet U (A i)) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
    intro m
    obtain ⟨A, hSA, hsum⟩ := exists_internal_cover hN hU S
      (ε := ENNReal.ofReal ((1 / 2 : ℝ) ^ m)) (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    rw [hS, zero_add] at hsum
    exact ⟨A, hSA, hsum⟩
  choose A hSA hAsum using hcov
  have hmeas_piece : ∀ m i, Measurable (fun z : UltraTuple N U l ↦
      μj {y | appendTuple y z ∈ internalSet U (A m i)}) := by
    intro m i
    have hm := (loeb_fubini_internal hN hU (A m i)).1
    have hEq : (fun z : UltraTuple N U l ↦ μj {y | appendTuple y z ∈ internalSet U (A m i)}) =
        fun z ↦ ENNReal.ofReal (μj {y | appendTuple y z ∈ internalSet U (A m i)}).toReal := by
      funext z
      exact (ENNReal.ofReal_toReal (loebMeasure_ne_top hN hU _)).symm
    rw [hEq]
    exact ENNReal.measurable_ofReal.comp hm
  have hlint_piece : ∀ m i,
      ∫⁻ z, μj {y | appendTuple y z ∈ internalSet U (A m i)} ∂μl =
        loebMeasure hN hU (j + l) (internalSet U (A m i)) := by
    intro m i
    have hfub := loeb_fubini_internal hN hU (A m i)
    have h1 : ENNReal.ofReal (∫ z, (μj {y | appendTuple y z ∈ internalSet U (A m i)}).toReal ∂μl) =
        ∫⁻ z, μj {y | appendTuple y z ∈ internalSet U (A m i)} ∂μl := by
      rw [ofReal_integral_eq_lintegral_ofReal]
      · refine lintegral_congr fun z ↦ ENNReal.ofReal_toReal (loebMeasure_ne_top hN hU _)
      · exact Integrable.of_bound hfub.1.aestronglyMeasurable 1 (Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one
            ((loebMeasure_le_one hN hU _).trans_eq ENNReal.ofReal_one.symm))
      · exact Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg
    rw [← h1, hfub.2, ENNReal.ofReal_toReal (loebMeasure_ne_top hN hU _)]
  let g : ℕ → UltraTuple N U l → ℝ≥0∞ :=
    fun m z ↦ ∑' i, μj {y | appendTuple y z ∈ internalSet U (A m i)}
  let G : UltraTuple N U l → ℝ≥0∞ := fun z ↦ ⨅ m, g m z
  have hg_meas : ∀ m, Measurable (g m) := by
    intro m
    have hEq : g m = fun z ↦ ⨆ s : Finset ℕ, ∑ i ∈ s,
        μj {y | appendTuple y z ∈ internalSet U (A m i)} := by
      funext z; exact tsum_eq_iSup_sum
    rw [hEq]
    exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun i _ ↦ hmeas_piece m i
  have hG_meas : Measurable G := Measurable.iInf hg_meas
  have hG_lint : ∫⁻ z, G z ∂μl = 0 := by
    refine le_antisymm ?_ zero_le
    have hle_m : ∀ m : ℕ, ∫⁻ z, G z ∂μl ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
      intro m
      calc ∫⁻ z, G z ∂μl
          ≤ ∫⁻ z, g m z ∂μl := lintegral_mono fun z ↦ iInf_le (fun k ↦ g k z) m
        _ = ∑' i, ∫⁻ z, μj {y | appendTuple y z ∈ internalSet U (A m i)} ∂μl :=
            lintegral_tsum fun i ↦ (hmeas_piece m i).aemeasurable
        _ = ∑' i, loebMeasure hN hU (j + l) (internalSet U (A m i)) :=
            tsum_congr (hlint_piece m)
        _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := hAsum m
    have htend0 : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ m)) atTop (𝓝 0) := by
      have hr0 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hr0
    exact ge_of_tendsto htend0 (Eventually.of_forall hle_m)
  have hG_zero : G =ᵐ[μl] 0 := (lintegral_eq_zero_iff hG_meas).mp hG_lint
  refine hG_zero.mono fun z hz ↦ ?_
  refine le_antisymm ?_ zero_le
  have hleG : μj {y | appendTuple y z ∈ S} ≤ G z := by
    refine le_iInf fun m ↦ ?_
    have hsub : {y : UltraTuple N U j | appendTuple y z ∈ S} ⊆
        ⋃ i, {y : UltraTuple N U j | appendTuple y z ∈ internalSet U (A m i)} := by
      intro y hy
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hSA m hy)
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    exact (measure_mono hsub).trans (measure_iUnion_le _)
  exact hleG.trans_eq hz

/-- Keisler's Fubini theorem for arbitrary Loeb-measurable sets. -/
public theorem loeb_fubini_set (hN : ∀ n, 0 < N n) (hU : (U : Filter ℕ) ≤ atTop) {j l : ℕ}
    {S : Set (UltraTuple N U (j + l))}
    (hS : MeasurableSet[loebMeasurableSpace hN U (j + l)] S) :
    (∀ᵐ z ∂(loebMeasure hN hU l),
      MeasurableSet[loebMeasurableSpace hN U j] {y | appendTuple y z ∈ S}) ∧
    Measurable[loebMeasurableSpace hN U l]
      (fun z ↦ (loebMeasure hN hU j {y | appendTuple y z ∈ S}).toReal) ∧
    ∫ z, (loebMeasure hN hU j {y | appendTuple y z ∈ S}).toReal
      ∂(loebMeasure hN hU l) =
      (loebMeasure hN hU (j + l) S).toReal := by
  let _ : MeasurableSpace (UltraTuple N U l) := loebMeasurableSpace hN U l
  let _ : MeasurableSpace (UltraTuple N U j) := loebMeasurableSpace hN U j
  let _ : MeasurableSpace (UltraTuple N U (j + l)) := loebMeasurableSpace hN U (j + l)
  obtain ⟨A, hA⟩ := exists_internal_ae_eq hN hU hS
  have hnull := loeb_fubini_null hN hU hA
  have hslice_sd : ∀ z, symmDiff {y : UltraTuple N U j | appendTuple y z ∈ S}
      {y : UltraTuple N U j | appendTuple y z ∈ internalSet U A} =
      {y : UltraTuple N U j | appendTuple y z ∈ symmDiff S (internalSet U A)} := by
    intro z; ext y; simp [Set.mem_symmDiff]
  have hae_meas : ∀ᵐ z ∂(loebMeasure hN hU l),
      MeasurableSet[loebMeasurableSpace hN U j] {y | appendTuple y z ∈ S} := by
    refine hnull.mono fun z hz ↦ ?_
    have hA_slice : MeasurableSet[loebMeasurableSpace hN U j]
        {y | appendTuple y z ∈ internalSet U A} := by
      rw [slice_internalSet]; exact measurableSet_internalSet hN _
    exact measurableSet_of_ae_eq_loeb hN hU hA_slice (by rwa [hslice_sd])
  have hae_eq :
      (fun z ↦ (loebMeasure hN hU j {y | appendTuple y z ∈ S}).toReal) =ᵐ[loebMeasure hN hU l]
      (fun z ↦ (loebMeasure hN hU j {y | appendTuple y z ∈ internalSet U A}).toReal) := by
    refine hnull.mono fun z hz ↦ ?_
    rw [← hslice_sd] at hz
    have hEq : loebMeasure hN hU j {y | appendTuple y z ∈ S} =
        loebMeasure hN hU j {y | appendTuple y z ∈ internalSet U A} :=
      measure_congr (ae_eq_set.mpr ⟨measure_mono_null Set.subset_union_left hz,
        measure_mono_null Set.subset_union_right hz⟩)
    dsimp only; rw [hEq]
  have hfub := loeb_fubini_internal hN hU A
  have hmeas : Measurable[loebMeasurableSpace hN U l]
      (fun z ↦ (loebMeasure hN hU j {y | appendTuple y z ∈ S}).toReal) :=
    measurable_of_ae_eq_loeb hN hU hfub.1 hae_eq
  have hEq_tot : loebMeasure hN hU (j + l) S = loebMeasure hN hU (j + l) (internalSet U A) :=
    measure_congr (ae_eq_set.mpr ⟨measure_mono_null Set.subset_union_left hA,
      measure_mono_null Set.subset_union_right hA⟩)
  refine ⟨hae_meas, hmeas, ?_⟩
  rw [integral_congr_ae hae_eq, hfub.2, hEq_tot]

private noncomputable def fubiniStep {α : Type*} (f : α → ℝ) (C : ℝ) (M : ℕ) (x : α) : ℝ :=
  (C / ((M : ℝ) + 1)) * ∑ i : Fin (M + 1),
    Set.indicator {x | (((i.1 : ℝ) + 1) / ((M : ℝ) + 1)) * C ≤ f x} (fun _ ↦ (1 : ℝ)) x

private lemma fubiniStep_bounds {α : Type*} {f : α → ℝ} {C : ℝ} (hC0 : 0 < C)
    (hf0 : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) (M : ℕ) (x : α) :
    f x - C / ((M : ℝ) + 1) ≤ fubiniStep f C M x ∧ fubiniStep f C M x ≤ f x := by
  classical
  have hMpos : 0 < M + 1 := Nat.succ_pos M
  have hMposR : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  let E (i : Fin (M + 1)) : Set α := {y | (((i.1 : ℝ) + 1) / ((M : ℝ) + 1)) * C ≤ f y}
  have hb := step_approx_bounds hMpos (div_nonneg (hf0 x) hC0.le) ((div_le_one hC0).mpr (hfC x))
    (fun i : Fin (M + 1) ↦ x ∈ E i)
    (fun i hi ↦ by
      dsimp only [E, Set.mem_ofPred_eq] at hi
      rw [le_div_iff₀ hC0]
      simpa [Nat.cast_add, Nat.cast_one] using hi)
    (fun i hi ↦ by
      dsimp only [E, Set.mem_ofPred_eq]
      have hlt := (lt_div_iff₀ hC0).mp hi
      simpa [Nat.cast_add, Nat.cast_one] using hlt.le)
  have hs_eq : fubiniStep f C M x =
      C * ((#(Finset.univ.filter fun i : Fin (M + 1) ↦ x ∈ E i) : ℝ) / ((M : ℝ) + 1)) := by
    dsimp only [fubiniStep, E]
    rw [Finset.card_filter, Nat.cast_sum, div_mul_eq_mul_div, mul_div_assoc]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : (((i.1 : ℝ) + 1) / ((M : ℝ) + 1)) * C ≤ f x <;> simp [hi]
  rw [hs_eq]
  have h1 : f x - C / ((M : ℝ) + 1) = C * (f x / C - 1 / ((M : ℝ) + 1)) := by
    field_simp [hC0.ne']
  have h2 : f x = C * (f x / C) := by field_simp [hC0.ne']
  constructor
  · exact h1.trans_le (mul_le_mul_of_nonneg_left (by simpa using hb.1) hC0.le)
  · exact (mul_le_mul_of_nonneg_left (by simpa using hb.2) hC0.le).trans_eq h2.symm

private lemma loeb_fubini_step_fubini (hN : ∀ n, 0 < N n) (hU : (U : Filter ℕ) ≤ atTop)
    {j l : ℕ} {f : UltraTuple N U (j + l) → ℝ} (C : ℝ)
    (hf : Measurable[loebMeasurableSpace hN U (j + l)] f) (M : ℕ) :
    (∀ᵐ z ∂(loebMeasure hN hU l),
      Measurable[loebMeasurableSpace hN U j] (fun y ↦ fubiniStep f C M (appendTuple y z))) ∧
    Measurable[loebMeasurableSpace hN U l]
      (fun z ↦ ∫ y, fubiniStep f C M (appendTuple y z) ∂(loebMeasure hN hU j)) ∧
    ∫ x, fubiniStep f C M x ∂(loebMeasure hN hU (j + l)) =
      ∫ z, (∫ y, fubiniStep f C M (appendTuple y z) ∂(loebMeasure hN hU j))
        ∂(loebMeasure hN hU l) := by
  let _ : MeasurableSpace (UltraTuple N U l) := loebMeasurableSpace hN U l
  let _ : MeasurableSpace (UltraTuple N U j) := loebMeasurableSpace hN U j
  let _ : MeasurableSpace (UltraTuple N U (j + l)) := loebMeasurableSpace hN U (j + l)
  let μl := loebMeasure hN hU l
  let μj := loebMeasure hN hU j
  let μjl := loebMeasure hN hU (j + l)
  let _ : IsProbabilityMeasure μl := isProbabilityMeasure_loebMeasure hN hU
  let _ : IsProbabilityMeasure μj := isProbabilityMeasure_loebMeasure hN hU
  let _ : IsProbabilityMeasure μjl := isProbabilityMeasure_loebMeasure hN hU
  let E (i : Fin (M + 1)) : Set (UltraTuple N U (j + l)) :=
    {x | (((i.1 : ℝ) + 1) / ((M : ℝ) + 1)) * C ≤ f x}
  have hE_meas : ∀ i, MeasurableSet[loebMeasurableSpace hN U (j + l)] (E i) := fun i ↦
    measurableSet_le measurable_const hf
  have hgood : ∀ᵐ z ∂μl, ∀ i : Fin (M + 1),
      MeasurableSet[loebMeasurableSpace hN U j] {y | appendTuple y z ∈ E i} :=
    ae_all_iff.mpr fun i ↦ (loeb_fubini_set hN hU (hE_meas i)).1
  have hslice_meas : ∀ᵐ z ∂μl,
      Measurable[loebMeasurableSpace hN U j] (fun y ↦ fubiniStep f C M (appendTuple y z)) := by
    refine hgood.mono fun z hz ↦ ?_
    refine Measurable.const_mul ?_ _
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    have hEq : (fun y ↦ Set.indicator (E i) (fun _ ↦ (1 : ℝ)) (appendTuple y z)) =
        Set.indicator {y | appendTuple y z ∈ E i} (fun _ ↦ (1 : ℝ)) := by
      funext y; by_cases hy : appendTuple y z ∈ E i <;> simp [hy]
    rw [hEq]
    exact measurable_const.indicator (hz i)
  have hslice_eq : ∀ᵐ z ∂μl, ∫ y, fubiniStep f C M (appendTuple y z) ∂μj =
      (C / ((M : ℝ) + 1)) * ∑ i : Fin (M + 1), (μj {y | appendTuple y z ∈ E i}).toReal := by
    refine hgood.mono fun z hz ↦ ?_
    dsimp only [fubiniStep]
    rw [integral_const_mul, integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hEq : (fun y ↦ Set.indicator (E i) (fun _ ↦ (1 : ℝ)) (appendTuple y z)) =
          Set.indicator {y | appendTuple y z ∈ E i} (fun _ ↦ (1 : ℝ)) := by
        funext y; by_cases hy : appendTuple y z ∈ E i <;> simp [hy]
      rw [hEq, integral_indicator (hz i), setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    · intro i _
      have hEq : (fun y ↦ Set.indicator (E i) (fun _ ↦ (1 : ℝ)) (appendTuple y z)) =
          Set.indicator {y | appendTuple y z ∈ E i} (fun _ ↦ (1 : ℝ)) := by
        funext y; by_cases hy : appendTuple y z ∈ E i <;> simp [hy]
      rw [hEq]
      exact (integrable_const (1 : ℝ)).indicator (hz i)
  have hrhs_meas : Measurable[loebMeasurableSpace hN U l]
      (fun z ↦ (C / ((M : ℝ) + 1)) * ∑ i : Fin (M + 1),
        (μj {y | appendTuple y z ∈ E i}).toReal) :=
    Measurable.const_mul
      (Finset.measurable_sum Finset.univ fun i _ ↦ (loeb_fubini_set hN hU (hE_meas i)).2.1) _
  refine ⟨hslice_meas, measurable_of_ae_eq_loeb hN hU hrhs_meas hslice_eq, ?_⟩
  have hstep_int_eq : ∫ z, (∫ y, fubiniStep f C M (appendTuple y z) ∂μj) ∂μl =
      (C / ((M : ℝ) + 1)) * ∑ i : Fin (M + 1),
        ∫ z, (μj {y | appendTuple y z ∈ E i}).toReal ∂μl := by
    rw [integral_congr_ae hslice_eq, integral_const_mul, integral_finsetSum]
    intro i _
    exact Integrable.of_bound (loeb_fubini_set hN hU (hE_meas i)).2.1.aestronglyMeasurable 1
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one
          ((loebMeasure_le_one hN hU _).trans_eq ENNReal.ofReal_one.symm))
  rw [hstep_int_eq]
  dsimp only [fubiniStep]
  rw [integral_const_mul, integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_indicator (hE_meas i), setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, (loeb_fubini_set hN hU (hE_meas i)).2.2]
  · intro i _
    exact (integrable_const (1 : ℝ)).indicator (hE_meas i)

private lemma loeb_fubini_integral_nonneg (hN : ∀ n, 0 < N n) (hU : (U : Filter ℕ) ≤ atTop)
    {j l : ℕ} {f : UltraTuple N U (j + l) → ℝ} {C : ℝ}
    (hf : Measurable[loebMeasurableSpace hN U (j + l)] f)
    (hf0 : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) :
    (∀ᵐ z ∂(loebMeasure hN hU l),
      Measurable[loebMeasurableSpace hN U j] (fun y ↦ f (appendTuple y z))) ∧
    Measurable[loebMeasurableSpace hN U l]
      (fun z ↦ ∫ y, f (appendTuple y z) ∂(loebMeasure hN hU j)) ∧
    ∫ x, f x ∂(loebMeasure hN hU (j + l)) =
      ∫ z, (∫ y, f (appendTuple y z) ∂(loebMeasure hN hU j)) ∂(loebMeasure hN hU l) := by
  let _ : MeasurableSpace (UltraTuple N U l) := loebMeasurableSpace hN U l
  let _ : MeasurableSpace (UltraTuple N U j) := loebMeasurableSpace hN U j
  let _ : MeasurableSpace (UltraTuple N U (j + l)) := loebMeasurableSpace hN U (j + l)
  let μl := loebMeasure hN hU l
  let μj := loebMeasure hN hU j
  let μjl := loebMeasure hN hU (j + l)
  let _ : IsProbabilityMeasure μl := isProbabilityMeasure_loebMeasure hN hU
  let _ : IsProbabilityMeasure μj := isProbabilityMeasure_loebMeasure hN hU
  let _ : IsProbabilityMeasure μjl := isProbabilityMeasure_loebMeasure hN hU
  by_cases hC0 : C ≤ 0
  · have hfeq : f = fun _ ↦ 0 := funext fun x ↦ le_antisymm ((hfC x).trans hC0) (hf0 x)
    rw [hfeq]
    exact ⟨Eventually.of_forall fun _ ↦ measurable_const,
      by simp [measurable_const], by simp⟩
  push Not at hC0
  have hstep : ∀ M,
      (∀ᵐ z ∂μl, Measurable[loebMeasurableSpace hN U j]
        (fun y ↦ fubiniStep f C M (appendTuple y z))) ∧
      Measurable[loebMeasurableSpace hN U l]
        (fun z ↦ ∫ y, fubiniStep f C M (appendTuple y z) ∂μj) ∧
      ∫ x, fubiniStep f C M x ∂μjl =
        ∫ z, (∫ y, fubiniStep f C M (appendTuple y z) ∂μj) ∂μl :=
    fun M ↦ loeb_fubini_step_fubini hN hU C hf M
  have hstep_meas_all : ∀ᵐ z ∂μl, ∀ M,
      Measurable[loebMeasurableSpace hN U j] (fun y ↦ fubiniStep f C M (appendTuple y z)) :=
    ae_all_iff.mpr fun M ↦ (hstep M).1
  have hstep_meas_jl : ∀ M, Measurable[loebMeasurableSpace hN U (j + l)] (fubiniStep f C M) := by
    intro M
    refine Measurable.const_mul ?_ _
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.indicator (measurableSet_le measurable_const hf)
  have hstep_nonneg : ∀ M x, 0 ≤ fubiniStep f C M x := fun M x ↦
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have hzero : Tendsto (fun M : ℕ ↦ C / ((M : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)
  have hae_slice_meas : ∀ᵐ z ∂μl,
      Measurable[loebMeasurableSpace hN U j] (fun y ↦ f (appendTuple y z)) := by
    refine hstep_meas_all.mono fun z hz ↦ ?_
    refine measurable_of_tendsto_metrizable hz (tendsto_pi_nhds.mpr fun y ↦ ?_)
    rw [Metric.tendsto_atTop] at hzero ⊢
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := hzero ε hε
    refine ⟨M₀, fun M hM ↦ ?_⟩
    have hb := fubiniStep_bounds hC0 hf0 hfC M (appendTuple y z)
    have hM' := hM₀ M hM
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hM'
    rw [Real.dist_eq]
    have habs : |fubiniStep f C M (appendTuple y z) - f (appendTuple y z)| ≤ C / ((M : ℝ) + 1) := by
      rw [abs_le]; constructor <;> linarith
    exact habs.trans_lt hM'
  have hae_int_close : ∀ M, ∀ᵐ z ∂μl,
      |∫ y, f (appendTuple y z) ∂μj - ∫ y, fubiniStep f C M (appendTuple y z) ∂μj| ≤
        C / ((M : ℝ) + 1) := by
    intro M
    refine (hae_slice_meas.and (hstep M).1).mono fun z ⟨hfm, hsm⟩ ↦ ?_
    have hf_int : Integrable (fun y ↦ f (appendTuple y z)) μj :=
      Integrable.of_bound hfm.aestronglyMeasurable C
        (Eventually.of_forall fun y ↦ by rw [Real.norm_of_nonneg (hf0 _)]; exact hfC _)
    have hs_int : Integrable (fun y ↦ fubiniStep f C M (appendTuple y z)) μj :=
      Integrable.of_bound hsm.aestronglyMeasurable C
        (Eventually.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (hstep_nonneg M _)]
          exact (fubiniStep_bounds hC0 hf0 hfC M _).2.trans (hfC _))
    rw [← integral_sub hf_int hs_int]
    calc |∫ y, (f (appendTuple y z) - fubiniStep f C M (appendTuple y z)) ∂μj|
        ≤ ∫ y, |f (appendTuple y z) - fubiniStep f C M (appendTuple y z)| ∂μj :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _y, (C / ((M : ℝ) + 1)) ∂μj := by
          refine integral_mono (hf_int.sub hs_int).abs (integrable_const _) fun y ↦ ?_
          have hb := fubiniStep_bounds hC0 hf0 hfC M (appendTuple y z)
          rw [abs_le]; constructor <;> linarith
      _ = C / ((M : ℝ) + 1) := by simp
  have houter_meas : Measurable[loebMeasurableSpace hN U l]
      (fun z ↦ ∫ y, f (appendTuple y z) ∂μj) := by
    have hall : ∀ᵐ z ∂μl, ∀ M,
        |∫ y, f (appendTuple y z) ∂μj - ∫ y, fubiniStep f C M (appendTuple y z) ∂μj| ≤
          C / ((M : ℝ) + 1) :=
      ae_all_iff.mpr hae_int_close
    let bad : Set (UltraTuple N U l) :=
      {z | ¬ ∀ M, |∫ y, f (appendTuple y z) ∂μj - ∫ y, fubiniStep f C M (appendTuple y z) ∂μj| ≤
        C / ((M : ℝ) + 1)}
    have hbad_meas : MeasurableSet[loebMeasurableSpace hN U l] bad :=
      measurableSet_of_loebMeasure_eq_zero hN hU (ae_iff.mp hall)
    let g_lim : UltraTuple N U l → ℝ :=
      Set.indicator badᶜ (fun z ↦ ∫ y, f (appendTuple y z) ∂μj)
    have hg_meas : Measurable[loebMeasurableSpace hN U l] g_lim := by
      refine measurable_of_tendsto_metrizable
        (fun M ↦ (hstep M).2.1.indicator hbad_meas.compl)
        (tendsto_pi_nhds.mpr fun z ↦ ?_)
      by_cases hz : z ∈ bad
      · simp [g_lim, hz]
      · simp only [g_lim, Set.indicator_of_mem (Set.mem_compl hz)]
        have hzb : ∀ M,
            |∫ y, f (appendTuple y z) ∂μj - ∫ y, fubiniStep f C M (appendTuple y z) ∂μj| ≤
              C / ((M : ℝ) + 1) := by simpa [bad] using hz
        rw [Metric.tendsto_atTop] at hzero ⊢
        intro ε hε
        obtain ⟨M₀, hM₀⟩ := hzero ε hε
        refine ⟨M₀, fun M hM ↦ ?_⟩
        rw [Real.dist_eq, abs_sub_comm]
        have hM' := hM₀ M hM
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hM'
        exact (hzb M).trans_lt hM'
    refine measurable_of_ae_eq_loeb hN hU hg_meas (hall.mono fun z hz ↦ ?_)
    have hz' : z ∈ badᶜ := by simpa [bad] using hz
    simp [g_lim, hz']
  refine ⟨hae_slice_meas, houter_meas, ?_⟩
  have hf_int_jl : Integrable f μjl :=
    Integrable.of_bound hf.aestronglyMeasurable C
      (Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hf0 x)]; exact hfC x)
  have houter_int : Integrable (fun z ↦ ∫ y, f (appendTuple y z) ∂μj) μl := by
    refine Integrable.of_bound houter_meas.aestronglyMeasurable C ?_
    refine hae_slice_meas.mono fun z hzm ↦ ?_
    have h1 : |∫ y, f (appendTuple y z) ∂μj| ≤ ∫ y, |f (appendTuple y z)| ∂μj :=
      abs_integral_le_integral_abs
    have h2 : ∫ y, |f (appendTuple y z)| ∂μj ≤ ∫ _y, C ∂μj :=
      integral_mono
        (Integrable.of_bound hzm.aestronglyMeasurable C (Eventually.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (hf0 _)]; exact hfC _)).abs
        (integrable_const C) fun y ↦ by rw [abs_of_nonneg (hf0 _)]; exact hfC _
    exact h1.trans (h2.trans_eq (by simp))
  have hdiff : ∀ M : ℕ,
      |∫ x, f x ∂μjl - ∫ z, (∫ y, f (appendTuple y z) ∂μj) ∂μl| ≤ 2 * C / ((M : ℝ) + 1) := by
    intro M
    have hs_int_jl : Integrable (fubiniStep f C M) μjl :=
      Integrable.of_bound (hstep_meas_jl M).aestronglyMeasurable C
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (hstep_nonneg M x)]
          exact (fubiniStep_bounds hC0 hf0 hfC M x).2.trans (hfC x))
    have hs_outer_int : Integrable (fun z ↦ ∫ y, fubiniStep f C M (appendTuple y z) ∂μj) μl := by
      refine Integrable.of_bound (hstep M).2.1.aestronglyMeasurable C ?_
      refine (hstep M).1.mono fun z hsm ↦ ?_
      have hs_int_y : Integrable (fun y ↦ fubiniStep f C M (appendTuple y z)) μj :=
        Integrable.of_bound hsm.aestronglyMeasurable C
          (Eventually.of_forall fun y ↦ by
            rw [Real.norm_of_nonneg (hstep_nonneg M _)]
            exact (fubiniStep_bounds hC0 hf0 hfC M _).2.trans (hfC _))
      calc |∫ y, fubiniStep f C M (appendTuple y z) ∂μj|
          ≤ ∫ y, |fubiniStep f C M (appendTuple y z)| ∂μj := abs_integral_le_integral_abs
        _ ≤ ∫ _y, C ∂μj := integral_mono hs_int_y.abs (integrable_const C) fun y ↦ by
            rw [abs_of_nonneg (hstep_nonneg M _)]
            exact (fubiniStep_bounds hC0 hf0 hfC M _).2.trans (hfC _)
        _ = C := by simp
    have hp1 : |∫ x, f x ∂μjl - ∫ x, fubiniStep f C M x ∂μjl| ≤ C / ((M : ℝ) + 1) := by
      rw [← integral_sub hf_int_jl hs_int_jl]
      calc |∫ x, (f x - fubiniStep f C M x) ∂μjl|
          ≤ ∫ x, |f x - fubiniStep f C M x| ∂μjl := abs_integral_le_integral_abs
        _ ≤ ∫ _x, (C / ((M : ℝ) + 1)) ∂μjl := by
            refine integral_mono (hf_int_jl.sub hs_int_jl).abs (integrable_const _) fun x ↦ ?_
            have hb := fubiniStep_bounds hC0 hf0 hfC M x
            rw [abs_le]; constructor <;> linarith
        _ = C / ((M : ℝ) + 1) := by simp
    have hp2 : |∫ z, (∫ y, f (appendTuple y z) ∂μj) ∂μl -
        ∫ z, (∫ y, fubiniStep f C M (appendTuple y z) ∂μj) ∂μl| ≤ C / ((M : ℝ) + 1) := by
      rw [← integral_sub houter_int hs_outer_int]
      calc |∫ z, ((∫ y, f (appendTuple y z) ∂μj) -
              ∫ y, fubiniStep f C M (appendTuple y z) ∂μj) ∂μl|
          ≤ ∫ z, |(∫ y, f (appendTuple y z) ∂μj) -
              ∫ y, fubiniStep f C M (appendTuple y z) ∂μj| ∂μl :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _z, (C / ((M : ℝ) + 1)) ∂μl :=
            integral_mono_ae (houter_int.sub hs_outer_int).abs (integrable_const _)
              (hae_int_close M)
        _ = C / ((M : ℝ) + 1) := by simp
    rw [(hstep M).2.2] at hp1
    calc |∫ x, f x ∂μjl - ∫ z, (∫ y, f (appendTuple y z) ∂μj) ∂μl|
        = |(∫ x, f x ∂μjl - ∫ z, (∫ y, fubiniStep f C M (appendTuple y z) ∂μj) ∂μl) -
            (∫ z, (∫ y, f (appendTuple y z) ∂μj) ∂μl -
              ∫ z, (∫ y, fubiniStep f C M (appendTuple y z) ∂μj) ∂μl)| := by ring_nf
      _ ≤ |∫ x, f x ∂μjl - ∫ z, (∫ y, fubiniStep f C M (appendTuple y z) ∂μj) ∂μl| +
            |∫ z, (∫ y, f (appendTuple y z) ∂μj) ∂μl -
              ∫ z, (∫ y, fubiniStep f C M (appendTuple y z) ∂μj) ∂μl| := abs_sub _ _
      _ ≤ C / ((M : ℝ) + 1) + C / ((M : ℝ) + 1) := add_le_add hp1 hp2
      _ = 2 * C / ((M : ℝ) + 1) := by ring
  by_contra hne
  have hpos : 0 < |∫ x, f x ∂μjl - ∫ z, (∫ y, f (appendTuple y z) ∂μj) ∂μl| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * C /
    |∫ x, f x ∂μjl - ∫ z, (∫ y, f (appendTuple y z) ∂μj) ∂μl|)
  have hbound := hdiff M
  have hlt : 2 * C / ((M : ℝ) + 1) <
      |∫ x, f x ∂μjl - ∫ z, (∫ y, f (appendTuple y z) ∂μj) ∂μl| := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 2 * C < (M : ℝ) *
        |∫ x, f x ∂μjl - ∫ z, (∫ y, f (appendTuple y z) ∂μj) ∂μl| :=
      (div_lt_iff₀ hpos).mp hM
    nlinarith
  linarith

/-- **Keisler's Fubini Theorem** for bounded Loeb-measurable functions on
`UltraTuple N U (j + l)`. -/
public theorem loeb_fubini_integral (hN : ∀ n, 0 < N n) (hU : (U : Filter ℕ) ≤ atTop)
    {j l : ℕ} {f : UltraTuple N U (j + l) → ℝ} {C : ℝ}
    (hf : Measurable[loebMeasurableSpace hN U (j + l)] f)
    (hbound : ∀ x, |f x| ≤ C) :
    (∀ᵐ z ∂(loebMeasure hN hU l),
      Measurable[loebMeasurableSpace hN U j] (fun y ↦ f (appendTuple y z))) ∧
    Measurable[loebMeasurableSpace hN U l]
      (fun z ↦ ∫ y, f (appendTuple y z) ∂(loebMeasure hN hU j)) ∧
    ∫ x, f x ∂(loebMeasure hN hU (j + l)) =
      ∫ z, (∫ y, f (appendTuple y z) ∂(loebMeasure hN hU j)) ∂(loebMeasure hN hU l) := by
  let g : UltraTuple N U (j + l) → ℝ := fun x ↦ f x + C
  let _ : MeasurableSpace (UltraTuple N U (j + l)) := loebMeasurableSpace hN U (j + l)
  let μjl := loebMeasure hN hU (j + l)
  let _ : IsProbabilityMeasure μjl := isProbabilityMeasure_loebMeasure hN hU
  let _ : MeasurableSpace (UltraTuple N U l) := loebMeasurableSpace hN U l
  let μl := loebMeasure hN hU l
  let _ : IsProbabilityMeasure μl := isProbabilityMeasure_loebMeasure hN hU
  let _ : MeasurableSpace (UltraTuple N U j) := loebMeasurableSpace hN U j
  let μj := loebMeasure hN hU j
  let _ : IsProbabilityMeasure μj := isProbabilityMeasure_loebMeasure hN hU
  have hg : Measurable g := hf.add measurable_const
  have hg0 : ∀ x, 0 ≤ g x := fun x ↦ by
    have := (abs_le.mp (hbound x)).1; dsimp [g]; linarith
  have hgC : ∀ x, g x ≤ 2 * C := fun x ↦ by
    have := (abs_le.mp (hbound x)).2; dsimp [g]; linarith
  obtain ⟨h1, h2, h3⟩ := loeb_fubini_integral_nonneg hN hU hg hg0 hgC
  have hf_slice_meas : ∀ᵐ z ∂μl,
      Measurable[loebMeasurableSpace hN U j] (fun y ↦ f (appendTuple y z)) :=
    h1.mono fun z hz ↦ by
      have hEq : (fun y ↦ f (appendTuple y z)) = fun y ↦ g (appendTuple y z) - C := by
        funext y; dsimp [g]; ring
      rw [hEq]; exact hz.sub measurable_const
  have hslice_int_eq : ∀ᵐ z ∂μl,
      ∫ y, f (appendTuple y z) ∂μj = (∫ y, g (appendTuple y z) ∂μj) - C := by
    refine hf_slice_meas.mono fun z hzm ↦ ?_
    have hf_int : Integrable (fun y ↦ f (appendTuple y z)) μj :=
      Integrable.of_bound hzm.aestronglyMeasurable C (Eventually.of_forall fun y ↦ hbound _)
    have hEq : ∫ y, g (appendTuple y z) ∂μj = (∫ y, f (appendTuple y z) ∂μj) + C := by
      dsimp only [g]
      rw [integral_add hf_int (integrable_const C), integral_const]
      simp
    linarith
  have houter_meas : Measurable[loebMeasurableSpace hN U l]
      (fun z ↦ ∫ y, f (appendTuple y z) ∂μj) :=
    measurable_of_ae_eq_loeb hN hU (h2.sub measurable_const) hslice_int_eq
  refine ⟨hf_slice_meas, houter_meas, ?_⟩
  have hf_int_jl : Integrable f μjl :=
    Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hbound)
  have hg_outer_int : Integrable (fun z ↦ ∫ y, g (appendTuple y z) ∂μj) μl := by
    refine Integrable.of_bound h2.aestronglyMeasurable (2 * C) ?_
    refine h1.mono fun z hzm ↦ ?_
    have h_int : Integrable (fun y ↦ g (appendTuple y z)) μj :=
      Integrable.of_bound hzm.aestronglyMeasurable (2 * C)
        (Eventually.of_forall fun y ↦ by rw [Real.norm_of_nonneg (hg0 _)]; exact hgC _)
    calc |∫ y, g (appendTuple y z) ∂μj|
        ≤ ∫ y, |g (appendTuple y z)| ∂μj := abs_integral_le_integral_abs
      _ ≤ ∫ _y, (2 * C) ∂μj :=
          integral_mono h_int.abs (integrable_const _) fun y ↦ by
            rw [abs_of_nonneg (hg0 _)]; exact hgC _
      _ = 2 * C := by simp
  have hL : ∫ x, g x ∂μjl = (∫ x, f x ∂μjl) + C := by
    dsimp only [g]
    rw [integral_add hf_int_jl (integrable_const C), integral_const]
    simp
  have hR : ∫ z, (∫ y, f (appendTuple y z) ∂μj) ∂μl =
      (∫ z, (∫ y, g (appendTuple y z) ∂μj) ∂μl) - C := by
    rw [integral_congr_ae hslice_int_eq, integral_sub hg_outer_int (integrable_const C),
      integral_const]
    simp
  linarith

end KeislerFubini

end TauCeti.UniformHypergraph.InducedRemoval
