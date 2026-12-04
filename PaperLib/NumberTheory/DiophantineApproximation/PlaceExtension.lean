module

public import PaperLib.NumberTheory.DiophantineApproximation.SubspaceWeight
public import TauCeti.NumberTheory.Height.Twisted.Determinant
public import TauCeti.NumberTheory.NumberField.Global.Places.Extension
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import TauCeti.NumberTheory.NumberField.InfinitePlace.Mult
import TauCeti.NumberTheory.NumberField.SUnits.Lattice

/-!
# Place Extensions, Twisted Height Invariance, Hadamard Bounds, and Radical Scaling

Develops the extension-of-scalars machinery for twisted heights and twisted subspace determinants
across finite extensions `E / K` of number fields, together with two foundational tools used by
the absolute Minkowski theorem and the multihomogeneous Roth contradiction:

- `NumberField.placeDown`, `NumberField.localDeg`, `NumberField.placesAbove`: restriction of places
  `Place E → Place K`, local completion degree `[E_w : K_v]`, and finite fibers above each place.
- `NumberField.liftForms`, `NumberField.liftWeights`, `NumberField.liftSubmodule`: base change of
  local linear forms, weights, and subspaces from `K` to a finite extension `E / K`.
- `NumberField.twistedHeight_lift`, `NumberField.deltaL_lift`,
  `NumberField.twistedSubspaceDet_lift`: invariance of twisted heights, `deltaL`, and
  `twistedSubspaceDet` under finite field extensions.
- `NumberField.twistedSubspaceDet_le_mul_prod_twistedHeight`: Hadamard upper bound on
  `twistedSubspaceDet` in terms of a product of twisted heights of basis vectors.
- `NumberField.twistedSubspaceDet_span_singleton` and `NumberField.twistedSubspaceDet_top`:
  evaluation of `twistedSubspaceDet` in dimensions `1` and `n`.
- `NumberField.exists_radical_scaling`: given any finite family of positive local functions with
  finite multiplicative support over `K` and any `η > 0`, constructs a finite extension `E / K` in
  the same universe and nonzero radical scalars `α a ∈ E` that simultaneously equalize all local
  factors up to `placeArchFactor (H a) w` times an error `ε w ≥ 1` with `∏ᶠ w, ε w ≤ 1 + η`.
-/

public noncomputable section

open Finset Function IsDedekindDomain Module NumberField Set Set.powersetCard Submodule
open TauCeti TauCeti.GlobalNumberFields
open scoped AdicCompletionExtension BigOperators Matrix NumberField Polynomial
attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace NumberField

/-- Helper: `rpow` with positive exponent commutes with `ciSup` over a finite index type. -/
private theorem iSup_rpow_of_pos {ι : Type*} [Finite ι] {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    {r : ℝ} (hr : 0 < r) : (⨆ i, f i) ^ r = ⨆ i, f i ^ r := by
  rcases isEmpty_or_nonempty ι with hE | hNE
  · simp [Real.zero_rpow hr.ne']
  · refine le_antisymm ?_ ?_
    · have hle : ∀ i, f i ≤ (⨆ j, f j ^ r) ^ r⁻¹ := fun i ↦ by
        have h1 : f i ^ r ≤ ⨆ j, f j ^ r :=
          le_ciSup (f := fun j ↦ f j ^ r) (Set.finite_range _).bddAbove i
        have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (hf i) r) h1 (inv_pos.mpr hr).le
        rwa [← Real.rpow_mul (hf i), mul_inv_cancel₀ hr.ne', Real.rpow_one] at h2
      have hsup : ⨆ i, f i ≤ (⨆ j, f j ^ r) ^ r⁻¹ := ciSup_le hle
      have h3 := Real.rpow_le_rpow (Real.iSup_nonneg hf) hsup hr.le
      rwa [← Real.rpow_mul (Real.iSup_nonneg fun j ↦ Real.rpow_nonneg (hf j) r),
        inv_mul_cancel₀ hr.ne', Real.rpow_one] at h3
    · refine ciSup_le fun i ↦ ?_
      exact Real.rpow_le_rpow (hf i)
        (le_ciSup (f := f) (Set.finite_range _).bddAbove i) hr.le

/-- Helper: a function constant outside a finite set has finite range. -/
private theorem finite_range_of_out_eq {α β : Type*} {S : Finset α} {f : α → β} {f₀ : β}
    (hf : ∀ v ∉ S, f v = f₀) : (Set.range f).Finite := by
  refine ((S.finite_toSet.image f).insert f₀).subset ?_
  rintro _ ⟨v, rfl⟩
  by_cases hv : v ∈ S
  · exact Set.mem_insert_of_mem _ ⟨v, hv, rfl⟩
  · left
    exact hf v hv

/-- Helper: every strictly monotone map `Fin n → Fin n` is the identity. -/
private theorem strictMono_fin_eq_id {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f) (k : Fin n) :
    f k = k := by
  have hle : ∀ i : Fin n, i.val ≤ (f i).val := by
    intro ⟨i, hi⟩
    induction i with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have hm : m < n := Nat.lt_of_succ_lt hi
      have h1 : m ≤ (f ⟨m, hm⟩).val := ih hm
      have h2 : (f ⟨m, hm⟩).val < (f ⟨m + 1, hi⟩).val :=
        hf (show (⟨m, hm⟩ : Fin n) < ⟨m + 1, hi⟩ from Nat.lt_succ_self m)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 h2)
  have hsum : ∑ i : Fin n, (f i).val = ∑ i : Fin n, i.val := by
    have hbij : Function.Bijective f := (Finite.injective_iff_bijective).mp hf.injective
    exact Equiv.sum_comp (Equiv.ofBijective f hbij) (fun i : Fin n ↦ i.val)
  have heq_val : (f k).val = k.val := by
    by_contra hne
    have hlt : k.val < (f k).val := lt_of_le_of_ne (hle k) (Ne.symm hne)
    have hsum_lt : ∑ i : Fin n, i.val < ∑ i : Fin n, (f i).val :=
      Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨k, Finset.mem_univ k, hlt⟩
    omega
  exact Fin.ext heq_val

/-! ### Place restriction and local degree -/

section PlaceDown

variable (K : Type*) {E : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
  [Algebra K E]

/-- Restriction of a place of `E` to a place of the base number field `K`. -/
def placeDown : Place E → Place K
  | Sum.inl w => Sum.inl (w.under (𝓞 K))
  | Sum.inr w => Sum.inr (w.comap (algebraMap K E))

omit [NumberField K] [NumberField E] in
@[simp]
theorem placeDown_inl (w : HeightOneSpectrum (𝓞 E)) :
    placeDown K (Sum.inl w) = Sum.inl (w.under (𝓞 K)) := by
  simp [placeDown]

omit [NumberField K] [NumberField E] in
@[simp]
theorem placeDown_inr (w : InfinitePlace E) :
    placeDown K (Sum.inr w) = Sum.inr (w.comap (algebraMap K E)) := by
  simp [placeDown]

/-- Local degree `[E_w : K_v]` of a place `w` of `E` over `v = placeDown K w`. -/
def localDeg : Place E → ℕ
  | Sum.inl w => Module.finrank ((w.under (𝓞 K)).adicCompletion K) (w.adicCompletion E)
  | Sum.inr w => Module.finrank (w.comap (algebraMap K E)).Completion w.Completion

@[simp]
theorem localDeg_inl (w : HeightOneSpectrum (𝓞 E)) :
    localDeg K (Sum.inl w) =
      Module.finrank ((w.under (𝓞 K)).adicCompletion K) (w.adicCompletion E) := by
  simp [localDeg]

@[simp]
theorem localDeg_inr (w : InfinitePlace E) :
    localDeg K (Sum.inr w) =
      Module.finrank (w.comap (algebraMap K E)).Completion w.Completion := by
  simp [localDeg]

omit [NumberField K] [NumberField E] in
private theorem infinitePlace_liesOver_comap (w : InfinitePlace E) :
    w.LiesOver (w.comap (algebraMap K E)) :=
  InfinitePlace.liesOver_iff_comap_eq.mpr rfl

theorem localDeg_pos (w : Place E) : 0 < localDeg K w := by
  cases w with
  | inl w =>
    rw [localDeg_inl]
    exact Module.finrank_pos (R := (w.under (𝓞 K)).adicCompletion K) (M := w.adicCompletion E)
  | inr w =>
    rw [localDeg_inr]
    have : w.LiesOver (w.comap (algebraMap K E)) := infinitePlace_liesOver_comap K w
    exact Module.finrank_pos (R := (w.comap (algebraMap K E)).Completion) (M := w.Completion)

/-- Degree-normalized absolute value under field extension:
`normAbs w (algebraMap K E x) = normAbs (placeDown K w) x ^ (localDeg K w / [E : K])`. -/
theorem normAbs_algebraMap (w : Place E) (x : K) :
    normAbs w (algebraMap K E x) =
      normAbs (placeDown K w) x ^ ((localDeg K w : ℝ) / Module.finrank K E) := by
  have hfin : (Module.finrank ℚ E : ℝ) = Module.finrank ℚ K * Module.finrank K E := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ K E).symm
  have hnav : normalizedAbsValue w (algebraMap K E x) =
      normalizedAbsValue (placeDown K w) x ^ localDeg K w := by
    cases w with
    | inl w =>
      rw [placeDown_inl, localDeg_inl]
      exact normalizedAbsValue_inl_algebraMap (w.under (𝓞 K)) w x
    | inr w =>
      rw [placeDown_inr, localDeg_inr]
      have : w.LiesOver (w.comap (algebraMap K E)) := infinitePlace_liesOver_comap K w
      exact normalizedAbsValue_inr_algebraMap (w.comap (algebraMap K E)) w x
  rw [normAbs_apply, hnav, normAbs_apply, ← Real.rpow_natCast,
    ← Real.rpow_mul (normalizedAbsValue_nonneg _ _),
    ← Real.rpow_mul (normalizedAbsValue_nonneg _ _)]
  congr 1
  rw [hfin]
  field_simp

/-- `placeArchFactor C` transforms cleanly under `placeDown` and `localDeg / [E : K]`. -/
theorem placeArchFactor_rpow_localDeg {C : ℝ} (hC : 0 ≤ C) (w : Place E) :
    placeArchFactor C (placeDown K w) ^ ((localDeg K w : ℝ) / Module.finrank K E) =
      placeArchFactor C w := by
  cases w with
  | inl w =>
    simp [placeDown_inl]
  | inr w =>
    have : w.LiesOver (w.comap (algebraMap K E)) := infinitePlace_liesOver_comap K w
    simp only [placeDown_inr, placeArchFactor_inr, localDeg_inr]
    rw [← Real.rpow_mul hC]
    congr 1
    have hmult : ((w.comap (algebraMap K E)).mult : ℝ) *
        Module.finrank (w.comap (algebraMap K E)).Completion w.Completion = w.mult := by
      exact_mod_cast InfinitePlace.mult_mul_finrank (w.comap (algebraMap K E)) w
    have hfin : (Module.finrank ℚ E : ℝ) = Module.finrank ℚ K * Module.finrank K E := by
      exact_mod_cast (Module.finrank_mul_finrank ℚ K E).symm
    rw [hfin, ← hmult]
    field_simp

omit [NumberField K] in
theorem finite_preimage_placeDown (v : Place K) : {w : Place E | placeDown K w = v}.Finite := by
  cases v with
  | inl v =>
    have hfin : {w : HeightOneSpectrum (𝓞 E) | w.asIdeal.LiesOver v.asIdeal}.Finite :=
      Set.finite_coe_iff.mp (HeightOneSpectrum.finite_liesOver (R := 𝓞 K) (B := 𝓞 E) v)
    refine (hfin.image Sum.inl).subset ?_
    rintro (w | w) hw
    · refine ⟨w, ?_, rfl⟩
      rw [Set.mem_ofPred_eq, placeDown_inl] at hw
      exact (HeightOneSpectrum.under_eq_iff_liesOver (R := 𝓞 K) (B := 𝓞 E)).mp (Sum.inl.inj hw)
    · rw [Set.mem_ofPred_eq, placeDown_inr] at hw
      exact absurd hw (by simp)
  | inr v =>
    refine ((Set.toFinite (Set.univ : Set (InfinitePlace E))).image Sum.inr).subset ?_
    rintro (w | w) hw
    · rw [Set.mem_ofPred_eq, placeDown_inl] at hw
      exact absurd hw (by simp)
    · exact ⟨w, Set.mem_univ w, rfl⟩

variable (E)

/-- The finite set of places of `E` lying over a given place `v` of `K`. -/
def placesAbove (v : Place K) : Finset (Place E) :=
  (finite_preimage_placeDown (E := E) K v).toFinset

variable {K E}

omit [NumberField K] in
@[simp]
theorem mem_placesAbove {v : Place K} {w : Place E} :
    w ∈ placesAbove K E v ↔ placeDown K w = v := by
  simp [placesAbove]

variable (K)

/-- Sum of local degrees over all places `w ∣ v` equals `[E : K]`. -/
theorem sum_localDeg_placesAbove (v : Place K) :
    ∑ w ∈ placesAbove K E v, localDeg K w = Module.finrank K E := by
  classical
  cases v with
  | inl v =>
    have hfin : Finite {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver v.asIdeal} :=
      HeightOneSpectrum.finite_liesOver (R := 𝓞 K) (B := 𝓞 E) v
    let _ : Fintype {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver v.asIdeal} :=
      Fintype.ofFinite _
    rw [← v.sum_finrank_adicCompletion_of_finite (K := K) (B := 𝓞 E) (L := E)]
    refine Finset.sum_bij (fun w hw ↦ ?_) ?_ ?_ ?_ ?_
    · cases w with
      | inl w =>
        have hw' : placeDown K (Sum.inl w) = Sum.inl v := mem_placesAbove.mp hw
        rw [placeDown_inl] at hw'
        exact ⟨w, (HeightOneSpectrum.under_eq_iff_liesOver (R := 𝓞 K) (B := 𝓞 E)).mp
          (Sum.inl.inj hw')⟩
      | inr w =>
        exact absurd (mem_placesAbove.mp hw) (by simp [placeDown_inr])
    · intro _ _; exact Finset.mem_univ _
    · rintro (w₁ | w₁) hw₁ (w₂ | w₂) hw₂ h
      · exact congrArg Sum.inl (congrArg Subtype.val h)
      · exact absurd (mem_placesAbove.mp hw₂) (by simp [placeDown_inr])
      · exact absurd (mem_placesAbove.mp hw₁) (by simp [placeDown_inr])
      · exact absurd (mem_placesAbove.mp hw₁) (by simp [placeDown_inr])
    · rintro ⟨w, hw⟩ _
      refine ⟨Sum.inl w, mem_placesAbove.mpr ?_, rfl⟩
      rw [placeDown_inl]
      exact congrArg Sum.inl ((HeightOneSpectrum.under_eq_iff_liesOver).mpr hw)
    · rintro (w | w) hw
      · simp only [localDeg_inl]
        have hw' : placeDown K (Sum.inl w) = Sum.inl v := mem_placesAbove.mp hw
        rw [placeDown_inl] at hw'
        have hunder : w.under (𝓞 K) = v := Sum.inl.inj hw'
        cases hunder
        rfl
      · exact absurd (mem_placesAbove.mp hw) (by simp [placeDown_inr])
  | inr v =>
    rw [← InfinitePlace.sum_inertiaDeg_eq_finrank K E v]
    refine Finset.sum_bij (fun w hw ↦ ?_) ?_ ?_ ?_ ?_
    · cases w with
      | inl w => exact absurd (mem_placesAbove.mp hw) (by simp [placeDown_inl])
      | inr w => exact w
    · rintro (w | w) hw
      · exact absurd (mem_placesAbove.mp hw) (by simp [placeDown_inl])
      · rw [Set.mem_toFinset, InfinitePlace.mem_placesOver, InfinitePlace.liesOver_iff_comap_eq]
        have hw' : placeDown K (Sum.inr w) = Sum.inr v := mem_placesAbove.mp hw
        rw [placeDown_inr] at hw'
        exact Sum.inr.inj hw'
    · rintro (w₁ | w₁) hw₁ (w₂ | w₂) hw₂ h
      · exact absurd (mem_placesAbove.mp hw₁) (by simp [placeDown_inl])
      · exact absurd (mem_placesAbove.mp hw₁) (by simp [placeDown_inl])
      · exact absurd (mem_placesAbove.mp hw₂) (by simp [placeDown_inl])
      · exact congrArg Sum.inr h
    · intro w hw
      rw [Set.mem_toFinset, InfinitePlace.mem_placesOver, InfinitePlace.liesOver_iff_comap_eq] at hw
      exact ⟨Sum.inr w, mem_placesAbove.mpr (by rw [placeDown_inr, hw]), rfl⟩
    · rintro (w | w) hw
      · exact absurd (mem_placesAbove.mp hw) (by simp [placeDown_inl])
      · have hw' : placeDown K (Sum.inr w) = Sum.inr v := mem_placesAbove.mp hw
        rw [placeDown_inr] at hw'
        have hcom : w.comap (algebraMap K E) = v := Sum.inr.inj hw'
        cases hcom
        have : w.LiesOver (w.comap (algebraMap K E)) :=
          InfinitePlace.liesOver_iff_comap_eq.mpr rfl
        rw [localDeg_inr, InfinitePlace.inertiaDeg_eq_finrank]

theorem sum_localDeg_div_finrank_placesAbove (v : Place K) :
    ∑ w ∈ placesAbove K E v, ((localDeg K w : ℝ) / Module.finrank K E) = 1 := by
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_localDeg_placesAbove K v,
    div_self (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')]

theorem placesAbove_nonempty (v : Place K) : (placesAbove K E v).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hsum := sum_localDeg_placesAbove (E := E) K v
  rw [h, Finset.sum_empty] at hsum
  exact Module.finrank_pos.ne' hsum.symm

theorem prod_rpow_localDeg_div_finrank {a : ℝ} (ha : 0 ≤ a) (v : Place K) :
    ∏ w ∈ placesAbove K E v, a ^ ((localDeg K w : ℝ) / Module.finrank K E) = a := by
  rcases ha.eq_or_lt with rfl | hpos
  · obtain ⟨w₀, hw₀⟩ := placesAbove_nonempty (E := E) K v
    refine Finset.prod_eq_zero hw₀ ?_
    exact Real.zero_rpow (div_ne_zero (Nat.cast_ne_zero.mpr (localDeg_pos K w₀).ne')
      (Nat.cast_ne_zero.mpr Module.finrank_pos.ne'))
  · rw [← Real.rpow_sum_of_pos hpos, sum_localDeg_div_finrank_placesAbove K v, Real.rpow_one]

omit [NumberField K] in
theorem finite_preimage_placeDown_finset (S : Finset (Place K)) :
    {w : Place E | placeDown K w ∈ S}.Finite := by
  have h : {w : Place E | placeDown K w ∈ S} = ⋃ v ∈ S, {w : Place E | placeDown K w = v} := by
    ext w
    simp
  rw [h]
  exact S.finite_toSet.biUnion fun v _ ↦ finite_preimage_placeDown (E := E) K v

/-- Preimage of a finite set of places of `K` in `E`. -/
def liftPlaces (S : Finset (Place K)) : Finset (Place E) :=
  (finite_preimage_placeDown_finset (E := E) K S).toFinset

variable {K}

omit [NumberField K] in
@[simp]
theorem mem_liftPlaces {S : Finset (Place K)} {w : Place E} :
    w ∈ liftPlaces K S ↔ placeDown K w ∈ S := by
  simp [liftPlaces]

variable (K)

omit [NumberField K] in
theorem hasFiniteMulSupport_comp_placeDown {g : Place K → ℝ}
    (hg : Function.HasFiniteMulSupport g) :
    Function.HasFiniteMulSupport (fun w : Place E ↦ g (placeDown K w)) := by
  classical
  refine (liftPlaces K (E := E) hg.toFinset).finite_toSet.subset fun w hw ↦ ?_
  rw [Finset.mem_coe, mem_liftPlaces, hg.mem_toFinset]
  exact hw

omit [NumberField K] in
/-- Factorization of a `finprod` over `Place E` into a `finprod` over `Place K`
of fiber products. -/
theorem finprod_place_eq_finprod_prod_placesAbove {f : Place E → ℝ}
    (hf : Function.HasFiniteMulSupport f) :
    ∏ᶠ w : Place E, f w = ∏ᶠ v : Place K, ∏ w ∈ placesAbove K E v, f w := by
  classical
  set S : Finset (Place K) := hf.toFinset.image (placeDown K)
  have hsubE : Function.mulSupport f ⊆ (liftPlaces K (E := E) S : Set (Place E)) := by
    intro w hw
    rw [Finset.mem_coe, mem_liftPlaces]
    exact Finset.mem_image_of_mem (placeDown K) (hf.mem_toFinset.mpr hw)
  have hsubK : Function.mulSupport (fun v : Place K ↦ ∏ w ∈ placesAbove K E v, f w) ⊆
      (S : Set (Place K)) := by
    intro v hv
    by_contra hvS
    have h1 : ∏ w ∈ placesAbove K E v, f w = 1 := by
      refine Finset.prod_eq_one fun w hw ↦ ?_
      by_contra hfw
      have hmem : placeDown K w ∈ S :=
        Finset.mem_image_of_mem (placeDown K) (hf.mem_toFinset.mpr hfw)
      rw [mem_placesAbove.mp hw] at hmem
      exact hvS hmem
    exact hv h1
  have hbi : liftPlaces K (E := E) S = S.biUnion (placesAbove K E) := by
    ext w
    simp [mem_liftPlaces, mem_placesAbove]
  rw [finprod_eq_prod_of_mulSupport_subset _ hsubE,
    finprod_eq_prod_of_mulSupport_subset _ hsubK, hbi]
  refine Finset.prod_biUnion fun v₁ _ v₂ _ hne ↦ ?_
  change Disjoint (placesAbove K E v₁) (placesAbove K E v₂)
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  exact hne ((mem_placesAbove.mp hw₁).symm.trans (mem_placesAbove.mp hw₂))

/-- Key identity: `∏ᶠ w : Place E, g (placeDown K w) ^ (localDeg K w / [E : K]) = ∏ᶠ v, g v`. -/
theorem finprod_rpow_localDeg_div_finrank {g : Place K → ℝ}
    (hg : Function.HasFiniteMulSupport g) (hg0 : ∀ v, 0 ≤ g v) :
    ∏ᶠ w : Place E, g (placeDown K w) ^ ((localDeg K w : ℝ) / Module.finrank K E) =
      ∏ᶠ v : Place K, g v := by
  have hfin : Function.HasFiniteMulSupport
      (fun w : Place E ↦ g (placeDown K w) ^ ((localDeg K w : ℝ) / Module.finrank K E)) :=
    (hasFiniteMulSupport_comp_placeDown (E := E) K hg).subset fun w hw h1 ↦
      hw (by simp [h1])
  rw [finprod_place_eq_finprod_prod_placesAbove K hfin]
  refine finprod_congr fun v ↦ ?_
  calc ∏ w ∈ placesAbove K E v, g (placeDown K w) ^ ((localDeg K w : ℝ) / Module.finrank K E)
      = ∏ w ∈ placesAbove K E v, g v ^ ((localDeg K w : ℝ) / Module.finrank K E) :=
        Finset.prod_congr rfl fun w hw ↦ by rw [mem_placesAbove.mp hw]
    _ = g v := prod_rpow_localDeg_div_finrank K (hg0 v) v

end PlaceDown

/-! ### Lifting vectors and subspaces (pure field operations) -/

section FieldLift

variable (K E : Type*) [Field K] [Field E] [Algebra K E]

/-- Coordinatewise inclusion of vectors `K^n → E^n`. -/
@[expose] def liftVec {n : ℕ} (x : Fin n → K) : Fin n → E :=
  fun j ↦ algebraMap K E (x j)

/-- Scalar extension of a subspace `W ≤ K^n` to `E^n`. -/
@[expose] def liftSubmodule {n : ℕ} (W : Submodule K (Fin n → K)) : Submodule E (Fin n → E) :=
  Submodule.span E (liftVec K E '' (W : Set (Fin n → K)))

variable {K E} {n : ℕ}

@[simp]
theorem liftVec_apply (x : Fin n → K) (j : Fin n) : liftVec K E x j = algebraMap K E (x j) := by
  simp [liftVec]

theorem liftVec_injective : Function.Injective (liftVec K E (n := n)) := fun x y h ↦ by
  ext j
  exact (algebraMap K E).injective (by simpa [liftVec_apply] using congrFun h j)

@[simp]
theorem liftVec_eq_zero_iff (x : Fin n → K) : liftVec K E x = 0 ↔ x = 0 := by
  constructor
  · intro h
    refine liftVec_injective (K := K) (E := E) ?_
    ext j
    simpa [liftVec_apply] using congrFun h j
  · rintro rfl
    ext j
    simp [liftVec_apply]

theorem liftVec_dotProduct (a x : Fin n → K) :
    liftVec K E a ⬝ᵥ liftVec K E x = algebraMap K E (a ⬝ᵥ x) := by
  simp [dotProduct, liftVec_apply, map_sum, map_mul]

/-- Basis of `liftSubmodule K E W` obtained by lifting a basis of `W`. -/
def liftBasis {p : ℕ} {W : Submodule K (Fin n → K)} (b : Module.Basis (Fin p) K W) :
    Module.Basis (Fin p) E (liftSubmodule K E W) := by
  let x : Fin p → Fin n → E := fun k ↦ liftVec K E (b k : Fin n → K)
  have hx_mem : ∀ k, x k ∈ liftSubmodule K E W := fun k ↦
    Submodule.subset_span ⟨(b k : Fin n → K), (b k).2, rfl⟩
  let y : Fin p → liftSubmodule K E W := fun k ↦ ⟨x k, hx_mem k⟩
  have hli_x : LinearIndependent E x := by
    have h := (linearIndependent_algebraMap_comp_iff (R := K) (S := E)).mpr
      b.linearIndependent_coe_basis
    have hfun : (fun k j ↦ algebraMap K E ((b k : Fin n → K) j)) = x := by
      ext k j; exact (liftVec_apply _ _).symm
    exact hfun ▸ h
  have hli : LinearIndependent E y :=
    LinearIndependent.of_comp (liftSubmodule K E W).subtype hli_x
  have hspan : ⊤ ≤ Submodule.span E (Set.range y) := by
    intro ⟨u, hu⟩ _
    have hsp : liftSubmodule K E W = Submodule.span E (Set.range x) := by
      rw [liftSubmodule]
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
      · rintro _ ⟨v, hv, rfl⟩
        have hv_eq := b.sum_repr ⟨v, hv⟩
        have hlift : liftVec K E v = ∑ k, algebraMap K E (b.repr ⟨v, hv⟩ k) • x k := by
          ext j
          have hco := congrArg (fun z : W ↦ (z : Fin n → K) j) hv_eq.symm
          simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul] at hco
          simp only [liftVec_apply, hco, map_sum, map_mul, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, x]
        rw [hlift]
        exact Submodule.sum_mem _ fun k _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      · rintro _ ⟨k, rfl⟩
        exact ⟨(b k : Fin n → K), (b k).2, rfl⟩
    have hu' : u ∈ Submodule.span E (Set.range x) := hsp ▸ hu
    have hmap : (Submodule.span E (Set.range y)).map (liftSubmodule K E W).subtype =
        Submodule.span E (Set.range x) := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    have hmem : (liftSubmodule K E W).subtype ⟨u, hu⟩ ∈
        (Submodule.span E (Set.range y)).map (liftSubmodule K E W).subtype := by
      rw [hmap]
      exact hu'
    obtain ⟨z, hz, hzu⟩ := hmem
    have : z = ⟨u, hu⟩ := Subtype.ext hzu
    rwa [← this]
  exact Module.Basis.mk hli hspan

@[simp]
theorem liftBasis_coe {p : ℕ} {W : Submodule K (Fin n → K)} (b : Module.Basis (Fin p) K W)
    (k : Fin p) :
    ((liftBasis (E := E) b k : liftSubmodule K E W) : Fin n → E) =
      liftVec K E (b k : Fin n → K) := by
  simp [liftBasis]

theorem finrank_liftSubmodule (W : Submodule K (Fin n → K)) :
    Module.finrank E (liftSubmodule K E W) = Module.finrank K W := by
  let b := Module.finBasis K W
  rw [Module.finrank_eq_card_basis (liftBasis (E := E) b), Fintype.card_fin]

theorem liftSubmodule_top : liftSubmodule K E (⊤ : Submodule K (Fin n → K)) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_liftSubmodule, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun]

theorem liftSubmodule_bot : liftSubmodule K E (⊥ : Submodule K (Fin n → K)) = ⊥ := by
  apply le_bot_iff.mp
  rw [liftSubmodule, Submodule.span_le]
  rintro _ ⟨v, hv, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_bot] at hv
  subst hv
  simp [liftVec_eq_zero_iff]

theorem liftSubmodule_mono {U W : Submodule K (Fin n → K)} (h : U ≤ W) :
    liftSubmodule K E U ≤ liftSubmodule K E W :=
  Submodule.span_mono (Set.image_mono h)

theorem mem_liftSubmodule_of_mem {W : Submodule K (Fin n → K)} {x : Fin n → K} (hx : x ∈ W) :
    liftVec K E x ∈ liftSubmodule K E W :=
  Submodule.subset_span ⟨x, hx, rfl⟩

end FieldLift

/-! ### Lifting linear forms, weights, heights, and determinants -/

section Lift

variable (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]

/-- Lift a family of `K`-linear forms at places of `K` to `E`-linear forms at places of `E`. -/
@[expose] def liftForms {n : ℕ} (L : Place K → Fin n → Fin n → K) : Place E → Fin n → Fin n → E :=
  fun w i j ↦ algebraMap K E (L (placeDown K w) i j)

/-- Lift real weights from `K` to `E`, scaled by `[E_w : K_v] / [E : K]`. -/
@[expose] def liftWeights {n : ℕ} (c : Place K → Fin n → ℝ) : Place E → Fin n → ℝ :=
  fun w i ↦ ((localDeg K w : ℝ) / Module.finrank K E) * c (placeDown K w) i

variable {K E} {n : ℕ}

omit [NumberField K] [NumberField E] in
@[simp]
theorem liftForms_apply (L : Place K → Fin n → Fin n → K) (w : Place E) (i j : Fin n) :
    liftForms K E L w i j = algebraMap K E (L (placeDown K w) i j) := by rfl

theorem liftWeights_apply (c : Place K → Fin n → ℝ) (w : Place E) (i : Fin n) :
    liftWeights K E c w i = ((localDeg K w : ℝ) / Module.finrank K E) * c (placeDown K w) i := by
  rfl

omit [NumberField K] [NumberField E] in
theorem liftForms_dotProduct (L : Place K → Fin n → Fin n → K) (w : Place E) (i : Fin n)
    (x : Fin n → K) :
    liftForms K E L w i ⬝ᵥ liftVec K E x = algebraMap K E (L (placeDown K w) i ⬝ᵥ x) :=
  liftVec_dotProduct (L (placeDown K w) i) x

omit [NumberField K] [NumberField E] in
theorem liftForms_linearIndependent {L : Place K → Fin n → Fin n → K}
    (hL : ∀ v, LinearIndependent K (L v)) (w : Place E) :
    LinearIndependent E (liftForms K E L w) := by
  have hli := hL (placeDown K w)
  have hdet : (Matrix.of (L (placeDown K w))).det ≠ 0 := by
    rw [← Pi.basisFun_det_apply]
    exact ((Module.Basis.is_basis_iff_det (Pi.basisFun K (Fin n))).mp
      ⟨hli, hli.span_eq_top_of_card_eq_finrank' (by simp)⟩).ne_zero
  have hmat : Matrix.of (liftForms K E L w) =
      (algebraMap K E).mapMatrix (Matrix.of (L (placeDown K w))) := by
    ext i j; rfl
  have hdetE : (Matrix.of (liftForms K E L w)).det ≠ 0 := by
    rw [hmat, ← RingHom.map_det]
    exact map_ne_zero_of_mem_nonZeroDivisors _ (algebraMap K E).injective
      (mem_nonZeroDivisors_of_ne_zero hdet)
  have hunit : IsUnit ((Pi.basisFun E (Fin n)).det (liftForms K E L w)) := by
    rw [Pi.basisFun_det_apply]
    exact isUnit_iff_ne_zero.mpr hdetE
  exact ((Module.Basis.is_basis_iff_det (Pi.basisFun E (Fin n))).mpr hunit).1

omit [NumberField K] in
theorem liftForms_out {S : Finset (Place K)} {L : Place K → Fin n → Fin n → K}
    (hLout : ∀ v ∉ S, L v = coordForms K n v) {w : Place E} (hw : w ∉ liftPlaces K S) :
    liftForms K E L w = coordForms E n w := by
  have hv : placeDown K w ∉ S := fun h ↦ hw (mem_liftPlaces.mpr h)
  ext i j
  simp only [liftForms, hLout _ hv, coordForms_apply, Pi.single_apply]
  split_ifs <;> simp

theorem liftWeights_out {S : Finset (Place K)} {c : Place K → Fin n → ℝ}
    (hcout : ∀ v ∉ S, c v = 0) {w : Place E} (hw : w ∉ liftPlaces K S) :
    liftWeights K E c w = 0 := by
  have hv : placeDown K w ∉ S := fun h ↦ hw (mem_liftPlaces.mpr h)
  ext i
  simp [liftWeights, hcout _ hv]

theorem sum_liftWeights_eq (S : Finset (Place K)) (c : Place K → Fin n → ℝ) :
    ∑ w ∈ liftPlaces K (E := E) S, ∑ i : Fin n, liftWeights K E c w i =
      ∑ v ∈ S, ∑ i : Fin n, c v i := by
  classical
  have hbi : liftPlaces K (E := E) S = S.biUnion (placesAbove K E) := by
    ext w
    simp [mem_liftPlaces, mem_placesAbove]
  rw [hbi, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    calc ∑ w ∈ placesAbove K E v, ∑ i : Fin n,
            ((localDeg K w : ℝ) / Module.finrank K E) * c (placeDown K w) i
        = ∑ w ∈ placesAbove K E v,
            ((localDeg K w : ℝ) / Module.finrank K E) * (∑ i : Fin n, c v i) := by
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          rw [mem_placesAbove.mp hw, ← Finset.mul_sum]
      _ = (∑ w ∈ placesAbove K E v, ((localDeg K w : ℝ) / Module.finrank K E)) *
            (∑ i : Fin n, c v i) := (Finset.sum_mul _ _ _).symm
      _ = ∑ i : Fin n, c v i := by rw [sum_localDeg_div_finrank_placesAbove K v, one_mul]
  · intro v₁ _ v₂ _ hne
    change Disjoint (placesAbove K E v₁) (placesAbove K E v₂)
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    exact hne ((mem_placesAbove.mp hw₁).symm.trans (mem_placesAbove.mp hw₂))

/-- Local twisted height transforms by raising to `[E_w : K_v] / [E : K]`. -/
theorem twistedLocalHeight_lift (L : Place K → Fin n → Fin n → K) (c : Place K → Fin n → ℝ)
    {Q : ℝ} (hQ : 0 ≤ Q) (w : Place E) (x : Fin n → K) :
    twistedLocalHeight (liftForms K E L) (liftWeights K E c) Q w (liftVec K E x) =
      twistedLocalHeight L c Q (placeDown K w) x ^ ((localDeg K w : ℝ) / Module.finrank K E) := by
  have hexp : 0 < ((localDeg K w : ℝ) / Module.finrank K E) :=
    div_pos (Nat.cast_pos.mpr (localDeg_pos K w)) (Nat.cast_pos.mpr Module.finrank_pos)
  rw [twistedLocalHeight_def, twistedLocalHeight_def,
    iSup_rpow_of_pos (fun i ↦ mul_nonneg (normAbs_nonneg _ _) (Real.rpow_nonneg hQ _)) hexp]
  congr 1 with i
  rw [liftForms_dotProduct, normAbs_algebraMap, liftWeights,
    Real.mul_rpow (normAbs_nonneg _ _) (Real.rpow_nonneg hQ _),
    ← Real.rpow_mul hQ]
  congr 2
  ring

/-- Global twisted height is invariant under finite field extensions. -/
theorem twistedHeight_lift {S : Finset (Place K)} {L : Place K → Fin n → Fin n → K}
    {c : Place K → Fin n → ℝ} (hL : ∀ v, LinearIndependent K (L v))
    (hLout : ∀ v ∉ S, L v = coordForms K n v) (hcout : ∀ v ∉ S, c v = 0)
    {Q : ℝ} (hQ : 0 < Q) (x : Fin n → K) :
    twistedHeight (liftForms K E L) (liftWeights K E c) Q (liftVec K E x) =
      twistedHeight L c Q x := by
  by_cases hx : x = 0
  · subst hx
    have h0 : liftVec K E (0 : Fin n → K) = 0 := (liftVec_eq_zero_iff 0).mpr rfl
    rw [h0, twistedHeight_zero, twistedHeight_zero]
  · have hxE : liftVec K E x ≠ 0 := mt (liftVec_eq_zero_iff x).mp hx
    rw [twistedHeight_of_ne_zero hxE, twistedHeight_of_ne_zero hx]
    simp_rw [twistedLocalHeight_lift L c hQ.le]
    have hfin : Function.HasFiniteMulSupport (fun v : Place K ↦ twistedLocalHeight L c Q v x) :=
      hasFiniteMulSupport_twistedLocalHeight hL
        (finite_range_of_out_eq (f₀ := fun i : Fin n ↦ Pi.single i (1 : K)) fun v hv ↦ by
          rw [hLout v hv]; ext i j; exact congrFun (coordForms_apply v i) j)
        (hasFiniteSupport_of_out_eq_zero hcout) hx
    exact finprod_rpow_localDeg_div_finrank K hfin fun v ↦ twistedLocalHeight_nonneg hQ.le v x

/-- `deltaL` is invariant under finite field extensions. -/
theorem deltaL_lift {S : Finset (Place K)} {L : Place K → Fin n → Fin n → K}
    (hL : ∀ v, LinearIndependent K (L v)) (hLout : ∀ v ∉ S, L v = coordForms K n v) :
    deltaL (fun w : Place E ↦ Matrix.of (liftForms K E L w)) =
      deltaL (fun v : Place K ↦ Matrix.of (L v)) := by
  have hunit : ∀ v : Place K, IsUnit (Matrix.of (L v)) := fun v ↦
    (Matrix.isUnit_iff_isUnit_det _).mpr <| isUnit_iff_ne_zero.mpr <| by
      rw [← Pi.basisFun_det_apply]
      exact ((Module.Basis.is_basis_iff_det (Pi.basisFun K (Fin n))).mp
        ⟨hL v, (hL v).span_eq_top_of_card_eq_finrank' (by simp)⟩).ne_zero
  have hfin : Function.HasFiniteMulSupport (fun v : Place K ↦ normAbs v (Matrix.of (L v)).det) :=
    hasFiniteMulSupport_normAbs_det hunit
      (finite_range_of_out_eq (f₀ := Matrix.of fun i : Fin n ↦ Pi.single i (1 : K)) fun v hv ↦ by
        rw [hLout v hv]; ext i j; exact congrFun (coordForms_apply v i) j)
  rw [deltaL_def, deltaL_def]
  have hdet (w : Place E) :
      normAbs w (Matrix.of (liftForms K E L w)).det =
        normAbs (placeDown K w) (Matrix.of (L (placeDown K w))).det ^
          ((localDeg K w : ℝ) / Module.finrank K E) := by
    have hmat : Matrix.of (liftForms K E L w) =
        (algebraMap K E).mapMatrix (Matrix.of (L (placeDown K w))) := by
      ext i j; rfl
    rw [hmat, ← RingHom.map_det, normAbs_algebraMap]
  simp_rw [hdet]
  exact finprod_rpow_localDeg_div_finrank K hfin fun v ↦ normAbs_nonneg v _

/-- Local twisted subspace determinant transforms by raising to `[E_w : K_v] / [E : K]`. -/
theorem localTwistedSubspaceDet_lift {p : ℕ} (L : Place K → Fin n → Fin n → K)
    (c : Place K → Fin n → ℝ) {Q : ℝ} (hQ : 0 ≤ Q) (w : Place E) (x : Fin p → Fin n → K) :
    localTwistedSubspaceDet (liftForms K E L) (liftWeights K E c) Q w
        (fun k ↦ liftVec K E (x k)) =
      localTwistedSubspaceDet L c Q (placeDown K w) x ^
        ((localDeg K w : ℝ) / Module.finrank K E) := by
  have hexp : 0 < ((localDeg K w : ℝ) / Module.finrank K E) :=
    div_pos (Nat.cast_pos.mpr (localDeg_pos K w)) (Nat.cast_pos.mpr Module.finrank_pos)
  rw [localTwistedSubspaceDet_def, localTwistedSubspaceDet_def,
    iSup_rpow_of_pos (fun s ↦ mul_nonneg (normAbs_nonneg _ _) (Real.rpow_nonneg hQ _)) hexp]
  congr 1 with s
  have hpl : plucker (fun k i ↦ liftForms K E L w i ⬝ᵥ liftVec K E (x k)) s =
      algebraMap K E (plucker (fun k i ↦ L (placeDown K w) i ⬝ᵥ x k) s) := by
    rw [plucker_apply, plucker_apply, RingHom.map_det]
    congr 1
    ext k a
    exact liftForms_dotProduct L w (ofFinEmbEquiv.symm s a) (x k)
  rw [hpl, normAbs_algebraMap, Real.mul_rpow (normAbs_nonneg _ _) (Real.rpow_nonneg hQ _),
    ← Real.rpow_mul hQ]
  congr 2
  simp only [liftWeights, ← Finset.mul_sum]
  ring

/-- Global twisted subspace determinant is invariant under finite field extensions. -/
theorem twistedSubspaceDet_lift {S : Finset (Place K)} {L : Place K → Fin n → Fin n → K}
    {c : Place K → Fin n → ℝ} (hLout : ∀ v ∉ S, L v = coordForms K n v)
    (hcout : ∀ v ∉ S, c v = 0) {Q : ℝ} (hQ : 0 ≤ Q) (W : Submodule K (Fin n → K)) :
    twistedSubspaceDet (liftForms K E L) (liftWeights K E c) Q (liftSubmodule K E W) =
      twistedSubspaceDet L c Q W := by
  let b := Module.finBasis K W
  rw [twistedSubspaceDet_eq_of_basis (liftForms K E L) (liftWeights K E c) Q
      (liftBasis (E := E) b),
    twistedSubspaceDet_eq_of_basis L c Q b]
  simp_rw [liftBasis_coe, localTwistedSubspaceDet_lift L c hQ]
  have hfin := hasFiniteMulSupport_localTwistedSubspaceDet hLout hcout Q
    b.linearIndependent_coe_basis
  exact finprod_rpow_localDeg_div_finrank K hfin fun v ↦
    localTwistedSubspaceDet_nonneg L c hQ v _

end Lift

/-! ### Tower compatibility for place extensions -/

section Tower

variable {K E F : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
  [Field F] [NumberField F] [Algebra K E] [Algebra E F] [Algebra K F] [IsScalarTower K E F]

omit [NumberField K] [NumberField E] [NumberField F] in
theorem placeDown_placeDown (u : Place F) :
    placeDown K (placeDown E u) = placeDown K u := by
  cases u with
  | inl u =>
    simp only [placeDown_inl]
    exact congrArg Sum.inl (HeightOneSpectrum.under_under (A := 𝓞 K) (R := 𝓞 E) (C := 𝓞 F) u)
  | inr u =>
    simp only [placeDown_inr]
    congr 1
    ext x
    simp [InfinitePlace.comap_apply, ← IsScalarTower.algebraMap_apply K E F x]

theorem localDeg_mul (u : Place F) :
    localDeg K (placeDown E u) * localDeg E u = localDeg K u := by
  cases u with
  | inl u =>
    have hunder : (u.under (𝓞 E)).under (𝓞 K) = u.under (𝓞 K) :=
      HeightOneSpectrum.under_under (A := 𝓞 K) (R := 𝓞 E) (C := 𝓞 F) u
    have h1 := normAbs_algebraMap K (E := F) (Sum.inl u)
    have h2 := normAbs_algebraMap E (E := F) (Sum.inl u)
    have h3 := normAbs_algebraMap K (E := E) (Sum.inl (u.under (𝓞 E)))
    obtain ⟨a, ha_mem, ha0⟩ := (u.under (𝓞 K)).asIdeal.exists_mem_ne_zero_of_ne_bot
      (u.under (𝓞 K)).ne_bot
    set x : K := (a : K)
    have hx0 : x ≠ 0 := by simpa [x] using ha0
    have hxlt : normAbs (Sum.inl (u.under (𝓞 K))) x < 1 := by
      rw [normAbs_inl]
      have hvlt : HeightOneSpectrum.adicAbv K (u.under (𝓞 K)) x < 1 := by
        have hlt := (FinitePlace.norm_lt_one_iff_mem K (u.under (𝓞 K)) a).mpr ha_mem
        simpa [FinitePlace.mk_apply, FinitePlace.norm_embedding, x] using hlt
      exact Real.rpow_lt_one ((HeightOneSpectrum.adicAbv K _).nonneg _) hvlt
        (one_div_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos))
    have hxpos : 0 < normAbs (Sum.inl (u.under (𝓞 K))) x := normAbs_pos _ hx0
    have heq := h1 x
    rw [IsScalarTower.algebraMap_apply K E F x, h2, placeDown_inl, h3, placeDown_inl, hunder,
      ← Real.rpow_mul hxpos.le] at heq
    have hexp_eq := (Real.rpow_right_inj hxpos hxlt.ne).mp heq
    have hfin : (Module.finrank K F : ℝ) = Module.finrank K E * Module.finrank E F := by
      exact_mod_cast (Module.finrank_mul_finrank K E F).symm
    have hcast : (localDeg K (placeDown E (Sum.inl u)) : ℝ) * localDeg E (Sum.inl u) =
        localDeg K (Sum.inl u) := by
      rw [placeDown_inl]
      rw [hfin] at hexp_eq
      have hKE : (Module.finrank K E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
      have hEF : (Module.finrank E F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
      field_simp at hexp_eq
      linarith
    exact_mod_cast hcast
  | inr u =>
    simp only [placeDown_inr, localDeg_inr]
    set vE : InfinitePlace E := u.comap (algebraMap E F)
    set vK : InfinitePlace K := vE.comap (algebraMap K E)
    have hcom : vK = u.comap (algebraMap K F) := by
      ext x
      simp [vK, vE, InfinitePlace.comap_apply, ← IsScalarTower.algebraMap_apply K E F x]
    have : u.LiesOver vE := infinitePlace_liesOver_comap E u
    have : vE.LiesOver vK := infinitePlace_liesOver_comap K vE
    have : u.LiesOver (u.comap (algebraMap K F)) := infinitePlace_liesOver_comap K u
    have hm1 := InfinitePlace.mult_mul_finrank vE u
    have hm2 := InfinitePlace.mult_mul_finrank vK vE
    have hm3 := InfinitePlace.mult_mul_finrank (u.comap (algebraMap K F)) u
    have hne : vK.mult ≠ 0 := InfinitePlace.mult_ne_zero
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hne)
    rw [← mul_assoc, hm2, hm1, hcom, hm3]

omit [NumberField K] [NumberField E] [NumberField F] in
theorem liftForms_liftForms {n : ℕ} (L : Place K → Fin n → Fin n → K) :
    liftForms E F (liftForms K E L) = liftForms K F L := by
  ext u i j
  simp [liftForms, placeDown_placeDown, ← IsScalarTower.algebraMap_apply K E F]

theorem liftWeights_liftWeights {n : ℕ} (c : Place K → Fin n → ℝ) :
    liftWeights E F (liftWeights K E c) = liftWeights K F c := by
  ext u i
  simp only [liftWeights, placeDown_placeDown]
  rw [← mul_assoc]
  congr 1
  have hdeg : (localDeg K (placeDown E u) : ℝ) * localDeg E u = localDeg K u := by
    exact_mod_cast localDeg_mul (K := K) (E := E) (F := F) u
  have hfin : (Module.finrank K F : ℝ) = Module.finrank K E * Module.finrank E F := by
    exact_mod_cast (Module.finrank_mul_finrank K E F).symm
  rw [hfin, ← hdeg]
  ring

omit [NumberField K] [NumberField E] [NumberField F] in
theorem liftSubmodule_liftSubmodule {n : ℕ} (W : Submodule K (Fin n → K)) :
    liftSubmodule E F (liftSubmodule K E W) = liftSubmodule K F W := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [liftSubmodule, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    refine Submodule.span_induction (p := fun z _ ↦ liftVec E F z ∈ liftSubmodule K F W)
      ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨x, hx, rfl⟩
      have hcomp : liftVec E F (liftVec K E x) = liftVec K F x := by
        ext j
        simp [liftVec_apply, ← IsScalarTower.algebraMap_apply K E F]
      rw [hcomp]
      exact mem_liftSubmodule_of_mem hx
    · have h0 : liftVec E F (0 : Fin n → E) = 0 := (liftVec_eq_zero_iff 0).mpr rfl
      rw [h0]
      exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      have hadd : liftVec E F (x + y) = liftVec E F x + liftVec E F y := by
        ext j; simp [liftVec_apply]
      rw [hadd]
      exact Submodule.add_mem _ hx hy
    · intro r x _ hx
      have hsmul : liftVec E F (r • x) = algebraMap E F r • liftVec E F x := by
        ext j; simp [liftVec_apply]
      rw [hsmul]
      exact Submodule.smul_mem _ _ hx
  · rw [finrank_liftSubmodule, finrank_liftSubmodule, finrank_liftSubmodule]

end Tower

/-! ### Hadamard bound, dimension-1 and top-dimension evaluations of `twistedSubspaceDet` -/

section DetBounds

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- Local Hadamard bound: `localTwistedSubspaceDet` of a `p`-tuple is bounded by
`placeArchFactor (p!) v * ∏ k, twistedLocalHeight (x k)`. -/
theorem localTwistedSubspaceDet_le_mul_prod_twistedLocalHeight {p : ℕ}
    (L : Place K → Fin n → Fin n → K) (c : Place K → Fin n → ℝ) {Q : ℝ} (hQ : 0 < Q)
    (v : Place K) (x : Fin p → Fin n → K) :
    localTwistedSubspaceDet L c Q v x ≤
      placeArchFactor (p.factorial : ℝ) v * ∏ k : Fin p, twistedLocalHeight L c Q v (x k) := by
  classical
  rw [localTwistedSubspaceDet_def]
  rcases isEmpty_or_nonempty (powersetCard (Fin n) p) with hEmp | hNE
  · rw [iSup, Set.range_eq_empty_iff.mpr hEmp, Real.sSup_empty]
    exact mul_nonneg (placeArchFactor_nonneg (by positivity) v)
      (Finset.prod_nonneg fun _ _ ↦ twistedLocalHeight_nonneg hQ.le v _)
  · have : Nonempty (Finset.univ : Finset (Equiv.Perm (Fin p))) := ⟨⟨1, Finset.mem_univ 1⟩⟩
    refine ciSup_le fun s ↦ ?_
    have hdet : plucker (fun k i ↦ L v i ⬝ᵥ x k) s = ∑ σ : Equiv.Perm (Fin p),
        ((Equiv.Perm.sign σ : ℤ) : K) *
          ∏ k : Fin p, (L v (ofFinEmbEquiv.symm s k) ⬝ᵥ x (σ k)) := by
      rw [plucker_apply, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul]
      rfl
    rw [hdet]
    have hsum := normAbs_sum_le v Finset.univ
      (fun σ : Equiv.Perm (Fin p) ↦ ((Equiv.Perm.sign σ : ℤ) : K) *
        ∏ k : Fin p, (L v (ofFinEmbEquiv.symm s k) ⬝ᵥ x (σ k)))
    have hcard : (max 1 (Finset.univ : Finset (Equiv.Perm (Fin p))).card : ℝ) =
        (p.factorial : ℝ) := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      exact_mod_cast max_eq_right (Nat.factorial_pos p)
    rw [hcard] at hsum
    have hsum_eq : ∑ i ∈ s.1, c v i = ∑ k : Fin p, c v (ofFinEmbEquiv.symm s k) := by
      refine (Finset.sum_bij (fun k _ ↦ ofFinEmbEquiv.symm s k) ?_ ?_ ?_ ?_).symm
      · intro k _; exact (mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨k, rfl⟩
      · intro k₁ _ k₂ _ h; exact (ofFinEmbEquiv.symm s).injective h
      · intro i hi
        obtain ⟨k, hk⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem s i).mpr hi
        exact ⟨k, Finset.mem_univ k, hk⟩
      · intro _ _; rfl
    have hq_prod : Q ^ (-∑ i ∈ s.1, c v i) = ∏ k : Fin p, Q ^ (-c v (ofFinEmbEquiv.symm s k)) := by
      rw [hsum_eq, ← Finset.sum_neg_distrib, Real.rpow_sum_of_pos hQ]
    have hbound : (⨆ σ : (Finset.univ : Finset (Equiv.Perm (Fin p))),
        normAbs v (((Equiv.Perm.sign σ.1 : ℤ) : K) *
          ∏ k : Fin p, (L v (ofFinEmbEquiv.symm s k) ⬝ᵥ x (σ.1 k)))) *
          Q ^ (-∑ i ∈ s.1, c v i) ≤
        ∏ k : Fin p, twistedLocalHeight L c Q v (x k) := by
      rw [mul_comm, Real.mul_iSup_of_nonneg (Real.rpow_nonneg hQ.le _)]
      refine ciSup_le fun σ ↦ ?_
      rw [map_mul, map_prod]
      have hsign : normAbs v (((Equiv.Perm.sign σ.1 : ℤ) : K)) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ.1) with h | h <;> simp [h]
      rw [hsign, one_mul, hq_prod, mul_comm, ← Finset.prod_mul_distrib]
      calc ∏ k : Fin p,
              normAbs v (L v (ofFinEmbEquiv.symm s k) ⬝ᵥ x (σ.1 k)) *
                Q ^ (-c v (ofFinEmbEquiv.symm s k))
          ≤ ∏ k : Fin p, twistedLocalHeight L c Q v (x (σ.1 k)) :=
            Finset.prod_le_prod₀
              (fun _ _ ↦ mul_nonneg (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _))
              fun k _ ↦ by
                rw [twistedLocalHeight_def]
                exact le_ciSup (f := fun i : Fin n ↦
                  normAbs v (L v i ⬝ᵥ x (σ.1 k)) * Q ^ (-c v i))
                  (Set.finite_range _).bddAbove (ofFinEmbEquiv.symm s k)
        _ = ∏ k : Fin p, twistedLocalHeight L c Q v (x k) :=
            Equiv.prod_comp σ.1 (fun k ↦ twistedLocalHeight L c Q v (x k))
    calc normAbs v _ * Q ^ (-∑ i ∈ s.1, c v i)
        ≤ (placeArchFactor (p.factorial : ℝ) v *
            ⨆ σ : (Finset.univ : Finset (Equiv.Perm (Fin p))),
              normAbs v (((Equiv.Perm.sign σ.1 : ℤ) : K) *
                ∏ k : Fin p, (L v (ofFinEmbEquiv.symm s k) ⬝ᵥ x (σ.1 k)))) *
            Q ^ (-∑ i ∈ s.1, c v i) :=
          mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hQ.le _)
      _ = placeArchFactor (p.factorial : ℝ) v *
            ((⨆ σ : (Finset.univ : Finset (Equiv.Perm (Fin p))),
              normAbs v (((Equiv.Perm.sign σ.1 : ℤ) : K) *
                ∏ k : Fin p, (L v (ofFinEmbEquiv.symm s k) ⬝ᵥ x (σ.1 k)))) *
              Q ^ (-∑ i ∈ s.1, c v i)) := by ring
      _ ≤ placeArchFactor (p.factorial : ℝ) v * ∏ k : Fin p, twistedLocalHeight L c Q v (x k) :=
          mul_le_mul_of_nonneg_left hbound (placeArchFactor_nonneg (by positivity) v)

/-- **Global Hadamard bound on `twistedSubspaceDet`**: for any linearly independent `p`-tuple `x`,
`twistedSubspaceDet L c Q (span K (range x)) ≤ p! * ∏ k, twistedHeight L c Q (x k)`. -/
theorem twistedSubspaceDet_le_mul_prod_twistedHeight {S : Finset (Place K)} {p : ℕ}
    {L : Place K → Fin n → Fin n → K} {c : Place K → Fin n → ℝ}
    (hL : ∀ v, LinearIndependent K (L v))
    (hLout : ∀ v ∉ S, L v = coordForms K n v) (hcout : ∀ v ∉ S, c v = 0)
    {Q : ℝ} (hQ : 0 < Q) {x : Fin p → Fin n → K} (hx : LinearIndependent K x) :
    twistedSubspaceDet L c Q (Submodule.span K (Set.range x)) ≤
      (p.factorial : ℝ) * ∏ k : Fin p, twistedHeight L c Q (x k) := by
  let b : Module.Basis (Fin p) K (Submodule.span K (Set.range x)) := Module.Basis.span hx
  have hb : ∀ k, (b k : Fin n → K) = x k := fun k ↦ by simp [b]
  rw [twistedSubspaceDet_eq_of_basis L c Q b]
  simp_rw [hb]
  have hfin_lhs := hasFiniteMulSupport_localTwistedSubspaceDet hLout hcout Q hx
  have hfin_k (k : Fin p) :
      Function.HasFiniteMulSupport (fun v : Place K ↦ twistedLocalHeight L c Q v (x k)) :=
    hasFiniteMulSupport_twistedLocalHeight hL
      (finite_range_of_out_eq (f₀ := fun i : Fin n ↦ Pi.single i (1 : K)) fun v hv ↦ by
        rw [hLout v hv]; ext i j; exact congrFun (coordForms_apply v i) j)
      (hasFiniteSupport_of_out_eq_zero hcout) (hx.ne_zero k)
  have hfin_prod :
      Function.HasFiniteMulSupport
        (fun v : Place K ↦ ∏ k : Fin p, twistedLocalHeight L c Q v (x k)) :=
    Function.HasFiniteMulSupport.prod hfin_k Finset.univ
  have hfin_pf := hasFiniteMulSupport_placeArchFactor (K := K) (p.factorial : ℝ)
  calc ∏ᶠ v : Place K, localTwistedSubspaceDet L c Q v x
      ≤ ∏ᶠ v : Place K,
          placeArchFactor (p.factorial : ℝ) v * ∏ k : Fin p, twistedLocalHeight L c Q v (x k) :=
        finprod_le_finprod₀ hfin_lhs (fun v ↦ localTwistedSubspaceDet_nonneg L c hQ.le v x)
          (hfin_pf.mul hfin_prod)
          (fun v ↦ localTwistedSubspaceDet_le_mul_prod_twistedLocalHeight L c hQ v x)
    _ = (∏ᶠ v : Place K, placeArchFactor (p.factorial : ℝ) v) *
          ∏ᶠ v : Place K, ∏ k : Fin p, twistedLocalHeight L c Q v (x k) :=
        finprod_mul_distrib hfin_pf hfin_prod
    _ = (p.factorial : ℝ) * ∏ k : Fin p, ∏ᶠ v : Place K, twistedLocalHeight L c Q v (x k) := by
        rw [finprod_placeArchFactor_eq (Nat.cast_pos.mpr (Nat.factorial_pos p)),
          finprod_prod_comm Finset.univ _ (fun k _ ↦ hfin_k k)]
    _ = (p.factorial : ℝ) * ∏ k : Fin p, twistedHeight L c Q (x k) := by
        congr 1
        refine Finset.prod_congr rfl fun k _ ↦ (twistedHeight_of_ne_zero (hx.ne_zero k)).symm

/-- Dimension-1 specialization: `twistedSubspaceDet` of a line `span K {x}` equals
`twistedHeight L c Q x`. -/
theorem twistedSubspaceDet_span_singleton (L : Place K → Fin n → Fin n → K)
    (c : Place K → Fin n → ℝ) (Q : ℝ) {x : Fin n → K} (hx : x ≠ 0) :
    twistedSubspaceDet L c Q (Submodule.span K {x}) = twistedHeight L c Q x := by
  let x1 : Fin 1 → Fin n → K := fun _ ↦ x
  have hx1 : LinearIndependent K x1 := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.eq_zero i]
    have h0 : g 0 • x = 0 := by simpa [x1] using hg
    exact (smul_eq_zero.mp h0).resolve_right hx
  have hsp : Submodule.span K (Set.range x1) = Submodule.span K {x} := by
    congr 1
    ext y
    simp [x1]
  let b : Module.Basis (Fin 1) K (Submodule.span K {x}) :=
    (Module.Basis.span hx1).map (LinearEquiv.ofEq _ _ hsp)
  have hb : (fun k : Fin 1 ↦ (b k : Fin n → K)) = x1 := by
    ext k j
    simp [b, x1]
  rw [twistedSubspaceDet_eq_of_basis L c Q b, hb, twistedHeight_of_ne_zero hx]
  refine finprod_congr fun v ↦ ?_
  rw [localTwistedSubspaceDet_def, twistedLocalHeight_def]
  have hsingleton (i : Fin n) :
      ofFinEmbEquiv.symm (⟨{i}, Finset.card_singleton i⟩ : powersetCard (Fin n) 1) 0 = i := by
    have hmem : ofFinEmbEquiv.symm
        (⟨{i}, Finset.card_singleton i⟩ : powersetCard (Fin n) 1) 0 ∈ ({i} : Finset (Fin n)) :=
      (mem_range_ofFinEmbEquiv_symm_iff_mem ⟨{i}, Finset.card_singleton i⟩ _).mp ⟨0, rfl⟩
    exact Finset.mem_singleton.mp hmem
  let e : Fin n ≃ powersetCard (Fin n) 1 :=
    { toFun i := ⟨{i}, Finset.card_singleton i⟩
      invFun s := ofFinEmbEquiv.symm s 0
      left_inv i := hsingleton i
      right_inv s := by
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp s.2
        have hmem : ofFinEmbEquiv.symm s 0 ∈ s.1 :=
          (mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨0, rfl⟩
        have h0 : ofFinEmbEquiv.symm s 0 = i := Finset.mem_singleton.mp (hi ▸ hmem)
        exact Subtype.ext (by simp [hi, h0]) }
  rw [← e.iSup_comp]
  congr 1 with i
  have h0 : ofFinEmbEquiv.symm (e i) 0 = i := hsingleton i
  have hpl : plucker (fun k i' ↦ L v i' ⬝ᵥ x1 k) (e i) = L v i ⬝ᵥ x := by
    rw [plucker_apply, Matrix.det_fin_one]
    simp [x1, h0]
  rw [hpl]
  simp [e]

/-- Full-dimension evaluation:
`twistedSubspaceDet L c Q ⊤ = deltaL L * Q ^ (-∑ v ∈ S, ∑ i, c v i)`. -/
theorem twistedSubspaceDet_top {S : Finset (Place K)} {L : Place K → Fin n → Fin n → K}
    {c : Place K → Fin n → ℝ} (hL : ∀ v, LinearIndependent K (L v))
    (hLout : ∀ v ∉ S, L v = coordForms K n v) (hcout : ∀ v ∉ S, c v = 0)
    {Q : ℝ} (hQ : 0 < Q) :
    twistedSubspaceDet L c Q ⊤ =
      deltaL (fun v ↦ Matrix.of (L v)) * Q ^ (-∑ v ∈ S, ∑ i : Fin n, c v i) := by
  let b : Module.Basis (Fin n) K (⊤ : Submodule K (Fin n → K)) :=
    (Pi.basisFun K (Fin n)).map Submodule.topEquiv.symm
  have hb : ∀ k : Fin n, (b k : Fin n → K) = Pi.single k 1 := fun k ↦ by
    simp [b, Pi.basisFun_apply]
  rw [twistedSubspaceDet_eq_of_basis L c Q b]
  simp_rw [hb]
  have hlocal (v : Place K) :
      localTwistedSubspaceDet L c Q v (fun k ↦ Pi.single k 1) =
        normAbs v (Matrix.of (L v)).det * Q ^ (-∑ i : Fin n, c v i) := by
    let s0 : powersetCard (Fin n) n := ⟨Finset.univ, Finset.card_fin n⟩
    have hs_eq : ∀ s : powersetCard (Fin n) n, s = s0 := fun s ↦
      Subtype.ext (Finset.eq_univ_of_card s.1 (by rw [s.2, Fintype.card_fin]))
    have _ : Unique (powersetCard (Fin n) n) := ⟨⟨s0⟩, hs_eq⟩
    rw [localTwistedSubspaceDet_def, ciSup_unique]
    have hdef : (default : powersetCard (Fin n) n) = s0 := hs_eq default
    rw [hdef]
    have h0 : ∀ k : Fin n, ofFinEmbEquiv.symm s0 k = k :=
      strictMono_fin_eq_id (ofFinEmbEquiv.symm s0).strictMono
    have hpl : plucker (fun k i ↦ L v i ⬝ᵥ Pi.single k 1) s0 = (Matrix.of (L v)).det := by
      rw [plucker_apply, ← Matrix.det_transpose]
      congr 1
      ext i k
      simp [h0, dotProduct_single]
    rw [hpl]
  simp_rw [hlocal]
  have hunit : ∀ v : Place K, IsUnit (Matrix.of (L v)) := fun v ↦
    (Matrix.isUnit_iff_isUnit_det _).mpr <| isUnit_iff_ne_zero.mpr <| by
      rw [← Pi.basisFun_det_apply]
      exact ((Module.Basis.is_basis_iff_det (Pi.basisFun K (Fin n))).mp
        ⟨hL v, (hL v).span_eq_top_of_card_eq_finrank' (by simp)⟩).ne_zero
  have hfin_det := hasFiniteMulSupport_normAbs_det hunit
    (finite_range_of_out_eq (f₀ := Matrix.of fun i : Fin n ↦ Pi.single i (1 : K)) fun v hv ↦ by
      rw [hLout v hv]; ext i j; exact congrFun (coordForms_apply v i) j)
  have hsupp_q : Function.mulSupport (fun v : Place K ↦ Q ^ (-∑ i : Fin n, c v i)) ⊆
      (S : Set (Place K)) := fun v hv ↦ by
    by_contra hvS
    have hvS' : v ∉ S := by simpa using hvS
    exact hv (by simp [hcout v hvS'])
  have hfin_q : Function.HasFiniteMulSupport (fun v : Place K ↦ Q ^ (-∑ i : Fin n, c v i)) :=
    S.finite_toSet.subset hsupp_q
  rw [finprod_mul_distrib hfin_det hfin_q, ← deltaL_def,
    finprod_eq_prod_of_mulSupport_subset _ hsupp_q,
    ← Real.rpow_sum_of_pos hQ, Finset.sum_neg_distrib]

theorem twistedSubspaceDet_top_of_sum_zero {S : Finset (Place K)}
    {L : Place K → Fin n → Fin n → K} {c : Place K → Fin n → ℝ}
    (hL : ∀ v, LinearIndependent K (L v)) (hLout : ∀ v ∉ S, L v = coordForms K n v)
    (hcout : ∀ v ∉ S, c v = 0) (hcsum : ∑ v ∈ S, ∑ i : Fin n, c v i = 0)
    {Q : ℝ} (hQ : 0 < Q) :
    twistedSubspaceDet L c Q ⊤ = deltaL (fun v ↦ Matrix.of (L v)) := by
  rw [twistedSubspaceDet_top hL hLout hcout hQ, hcsum, neg_zero, Real.rpow_zero, mul_one]

end DetBounds

/-! ### Radical Scaling Lemma -/

section RadicalScaling

/-- Every splitting field of a polynomial over a number field `K` is itself a number field
in the same universe. -/
theorem numberField_splittingField {K : Type*} [Field K] [NumberField K] (P : K[X]) :
    NumberField P.SplittingField := by
  have hchar : CharZero P.SplittingField :=
    charZero_of_injective_algebraMap (algebraMap K P.SplittingField).injective
  have htower : IsScalarTower ℚ K P.SplittingField :=
    IsScalarTower.of_algebraMap_eq fun q ↦ by simp
  have hfinK : FiniteDimensional K P.SplittingField :=
    Polynomial.IsSplittingField.finiteDimensional P.SplittingField P
  have hfinQ : FiniteDimensional ℚ P.SplittingField := Module.Finite.trans K P.SplittingField
  exact ⟨⟩

/-- **Abstract Radical Scaling Lemma** (same-universe finite extension): given any finite family
of positive local functions `f a : Place K → ℝ` (`a : ι`) with finite multiplicative support and
global products `H a = ∏ᶠ v, f a v`, and any `η > 0`, there exist a finite extension `E / K` (in
the same universe as `K`), nonzero elements `α : ι → E`, and a local error function
`ε : Place E → ℝ` with finite multiplicative support such that:
- `1 ≤ ε w` for all `w : Place E` and `∏ᶠ w : Place E, ε w ≤ 1 + η`;
- at every `w : Place E` and every `a : ι`,
  `normAbs w (α a) * f a (placeDown K w) ^ (localDeg K w / [E : K])` lies between
  `(ε w)⁻¹ * placeArchFactor (H a) w` and `ε w * placeArchFactor (H a) w`. -/
theorem exists_radical_scaling.{u} {K : Type u} [Field K] [NumberField K]
    {ι : Type*} [Finite ι] (f : ι → Place K → ℝ)
    (hf_pos : ∀ a v, 0 < f a v)
    (hf_fin : ∀ a, Function.HasFiniteMulSupport (f a))
    {η : ℝ} (hη : 0 < η) :
    ∃ (E : Type u) (_ : Field E) (_ : NumberField E) (_ : Algebra K E)
      (α : ι → E) (ε : Place E → ℝ),
      (∀ a, α a ≠ 0) ∧
      Function.HasFiniteMulSupport ε ∧
      (∀ w, 1 ≤ ε w) ∧
      (∏ᶠ w : Place E, ε w ≤ 1 + η) ∧
      (∀ a w, (ε w)⁻¹ * placeArchFactor (∏ᶠ v, f a v) w ≤
          normAbs w (α a) * f a (placeDown K w) ^ ((localDeg K w : ℝ) / Module.finrank K E) ∧
        normAbs w (α a) * f a (placeDown K w) ^ ((localDeg K w : ℝ) / Module.finrank K E) ≤
          ε w * placeArchFactor (∏ᶠ v, f a v) w) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  -- Collect a finite set `Sfin` of finite places covering all finite multiplicative supports.
  let Sfin : Finset (HeightOneSpectrum (𝓞 K)) :=
    Finset.univ.biUnion fun a ↦
      ((hf_fin a).toFinset.filterMap (fun v : Place K ↦ v.elim some (fun _ ↦ none))
        (by
          intro v₁ v₂ p h₁ h₂
          cases v₁ <;> cases v₂ <;> simp_all))
  have hf_out : ∀ a (p : HeightOneSpectrum (𝓞 K)), p ∉ Sfin → f a (Sum.inl p) = 1 := by
    intro a p hp
    by_contra hne
    apply hp
    refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, ?_⟩
    rw [Finset.mem_filterMap]
    exact ⟨Sum.inl p, (hf_fin a).mem_toFinset.mpr hne, rfl⟩
  -- Use cocompactness of the `Sfin`-unit lattice.
  obtain ⟨R, hR0, hSunit⟩ := TauCeti.NumberField.SUnit.exists_forall_abs_log_sub_le Sfin
  let S_all : Finset (Place K) :=
    Sfin.image Sum.inl ∪ Finset.univ.image Sum.inr
  have hlogη : 0 < Real.log (1 + η) := Real.log_pos (by linarith)
  -- Pick `m ≥ 1` large enough that `S_all.card * R / (m * [K : ℚ]) ≤ log (1 + η)`.
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (S_all.card * R / (Module.finrank ℚ K * Real.log (1 + η)))
  let m : ℕ := max 1 m₀
  have hm_pos : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 m₀)
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hD_pos : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  have hm_bound : (S_all.card : ℝ) * (R / (m * Module.finrank ℚ K)) ≤ Real.log (1 + η) := by
    have hm_ge : (S_all.card : ℝ) * R / (Module.finrank ℚ K * Real.log (1 + η)) ≤ m :=
      le_trans hm₀.le (by exact_mod_cast le_max_right 1 m₀)
    have h1 := (div_le_iff₀ (mul_pos hD_pos hlogη)).mp hm_ge
    rw [show (S_all.card : ℝ) * (R / (m * Module.finrank ℚ K)) =
        (S_all.card : ℝ) * R / (m * Module.finrank ℚ K) by ring]
    rw [div_le_iff₀ (mul_pos hm_real hD_pos)]
    linarith
  -- For each `a : ι`, choose an `Sfin`-unit `u a` matching the local logarithms up to `R`.
  have hchoose : ∀ a : ι, ∃ u : (Sfin : Set (HeightOneSpectrum (𝓞 K))).unit K,
      (∀ q : InfinitePlace K,
        |q.mult * Real.log (q ((u : Kˣ) : K)) -
          m * (q.mult * Real.log (∏ᶠ v, f a v) - Module.finrank ℚ K * Real.log (f a (Sum.inr q)))|
          ≤ R) ∧
      (∀ p ∈ Sfin,
        |Real.log (FinitePlace.mk p ((u : Kˣ) : K)) -
          (-(m : ℝ) * Module.finrank ℚ K * Real.log (f a (Sum.inl p)))| ≤ R) := by
    intro a
    set H : ℝ := ∏ᶠ v : Place K, f a v
    have hH_prod :
        H = (∏ p ∈ Sfin, f a (Sum.inl p)) * (∏ q : InfinitePlace K, f a (Sum.inr q)) := by
      have hsub : Function.mulSupport (f a) ⊆ (S_all : Set (Place K)) := by
        rintro (p | q) hp
        · rw [Finset.mem_coe, Finset.mem_union]
          left
          refine Finset.mem_image_of_mem Sum.inl ?_
          by_contra hnot
          exact hp (hf_out a p hnot)
        · rw [Finset.mem_coe, Finset.mem_union]
          right
          exact Finset.mem_image_of_mem Sum.inr (Finset.mem_univ q)
      rw [show H = ∏ v ∈ S_all, f a v from finprod_eq_prod_of_mulSupport_subset _ hsub]
      rw [Finset.prod_union (by
        rw [Finset.disjoint_left]
        rintro _ hp hq
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨_, _, h⟩ := Finset.mem_image.mp hq
        exact Sum.inl_ne_inr h.symm)]
      rw [Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl.inj h),
        Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
    have hlogH : Real.log H =
        ∑ p ∈ Sfin, Real.log (f a (Sum.inl p)) +
          ∑ q : InfinitePlace K, Real.log (f a (Sum.inr q)) := by
      rw [hH_prod, Real.log_mul
        (Finset.prod_pos fun p _ ↦ hf_pos a (Sum.inl p)).ne'
        (Finset.prod_pos fun q _ ↦ hf_pos a (Sum.inr q)).ne',
        Real.log_prod (fun p _ ↦ (hf_pos a (Sum.inl p)).ne'),
        Real.log_prod (fun q _ ↦ (hf_pos a (Sum.inr q)).ne')]
    refine hSunit
      (fun q ↦ m * (q.mult * Real.log H - Module.finrank ℚ K * Real.log (f a (Sum.inr q))))
      (fun p ↦ -(m : ℝ) * Module.finrank ℚ K * Real.log (f a (Sum.inl p))) ?_
    have hsum_mult : ∑ q : InfinitePlace K, (q.mult : ℝ) = Module.finrank ℚ K := by
      exact_mod_cast InfinitePlace.sum_mult_eq (K := K)
    calc ∑ q : InfinitePlace K,
            (m : ℝ) * (q.mult * Real.log H - Module.finrank ℚ K * Real.log (f a (Sum.inr q))) +
          ∑ p ∈ Sfin, -(m : ℝ) * Module.finrank ℚ K * Real.log (f a (Sum.inl p))
        = (m : ℝ) * ((∑ q : InfinitePlace K, (q.mult : ℝ)) * Real.log H -
            Module.finrank ℚ K * (∑ q : InfinitePlace K, Real.log (f a (Sum.inr q)) +
              ∑ p ∈ Sfin, Real.log (f a (Sum.inl p)))) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
          ring
      _ = 0 := by
          rw [hsum_mult, add_comm (∑ q : InfinitePlace K, _), ← hlogH]
          ring
  choose u hu_inf hu_fin using hchoose
  -- Form the splitting field `E` of `∏ a, (X ^ m - C (u a))` (same universe `u`!).
  let P : K[X] := ∏ a : ι, (Polynomial.X ^ m - Polynomial.C ((u a : Kˣ) : K))
  let E : Type u := P.SplittingField
  let _ : NumberField E := numberField_splittingField P
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_pow_sub_C _ hm_pos.ne'
  have hP_splits : (P.map (algebraMap K E)).Splits := Polynomial.SplittingField.splits P
  -- Extract an `m`-th root `α a ∈ E` of `algebraMap K E (u a)` for each `a : ι`.
  have hroots : ∀ a : ι, ∃ α : E, α ^ m = algebraMap K E ((u a : Kˣ) : K) := by
    intro a
    set fa : K[X] := Polynomial.X ^ m - Polynomial.C ((u a : Kˣ) : K)
    have hdvd : fa ∣ P := Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
    have hdvdE : fa.map (algebraMap K E) ∣ P.map (algebraMap K E) :=
      Polynomial.map_dvd (algebraMap K E) hdvd
    have hPne : P.map (algebraMap K E) ≠ 0 := (hP_monic.map (algebraMap K E)).ne_zero
    have hfa_splits : (fa.map (algebraMap K E)).Splits := hP_splits.of_dvd hPne hdvdE
    have hfa_deg : (fa.map (algebraMap K E)).natDegree = m := by
      rw [(Polynomial.monic_X_pow_sub_C _ hm_pos.ne').natDegree_map,
        Polynomial.natDegree_X_pow_sub_C]
    obtain ⟨α, hα⟩ := hfa_splits.exists_eval_eq_zero (by
      rw [Polynomial.degree_eq_natDegree (by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hfa_deg; exact hm_pos.ne' hfa_deg.symm),
        hfa_deg]
      exact_mod_cast hm_pos.ne')
    refine ⟨α, ?_⟩
    simp only [fa, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero] at hα
    exact hα
  choose α hα_pow using hroots
  have hα_ne : ∀ a, α a ≠ 0 := by
    intro a h0
    have hpow := hα_pow a
    rw [h0, zero_pow hm_pos.ne'] at hpow
    have hu0 : ((u a : Kˣ) : K) ≠ 0 := (u a : Kˣ).ne_zero
    exact ((map_ne_zero (algebraMap K E)).mpr hu0) hpow.symm
  -- Define the local error factor `ε : Place E → ℝ`.
  let δ : ℝ := R / (m * Module.finrank ℚ K)
  have hδ0 : 0 ≤ δ := div_nonneg hR0 (mul_pos hm_real hD_pos).le
  let εK : Place K → ℝ := fun v ↦ if v ∈ S_all then Real.exp δ else 1
  let ε : Place E → ℝ := fun w ↦ εK (placeDown K w) ^ ((localDeg K w : ℝ) / Module.finrank K E)
  have hεK_one_le : ∀ v, 1 ≤ εK v := fun v ↦ by
    dsimp only [εK]
    split_ifs
    · exact Real.one_le_exp hδ0
    · exact le_rfl
  have hε_one_le : ∀ w, 1 ≤ ε w := fun w ↦
    Real.one_le_rpow (hεK_one_le _) (by positivity)
  have hsupp_εK : Function.mulSupport εK ⊆ (S_all : Set (Place K)) := fun v hv ↦ by
    by_contra hvS
    have hvS' : v ∉ S_all := by simpa using hvS
    exact hv (by simp [εK, hvS'])
  have hfin_εK : Function.HasFiniteMulSupport εK := S_all.finite_toSet.subset hsupp_εK
  have hfin_ε : Function.HasFiniteMulSupport ε :=
    (hasFiniteMulSupport_comp_placeDown (E := E) K hfin_εK).subset fun w hw h1 ↦
      hw (by simp [ε, h1])
  have hprod_ε : ∏ᶠ w : Place E, ε w ≤ 1 + η := by
    rw [finprod_rpow_localDeg_div_finrank K hfin_εK (fun v ↦ zero_le_one.trans (hεK_one_le v)),
      finprod_eq_prod_of_mulSupport_subset _ hsupp_εK]
    have hprod_eq : (∏ v ∈ S_all, εK v) = Real.exp ((S_all.card : ℝ) * δ) := by
      have hcongr : ∏ v ∈ S_all, εK v = ∏ _v ∈ S_all, Real.exp δ :=
        Finset.prod_congr rfl fun v hv ↦ by simp [εK, hv]
      rw [hcongr, Finset.prod_const, ← Real.exp_nat_mul]
    rw [hprod_eq]
    calc Real.exp ((S_all.card : ℝ) * δ)
        ≤ Real.exp (Real.log (1 + η)) := Real.exp_le_exp.mpr hm_bound
      _ = 1 + η := Real.exp_log (by linarith)
  -- Verify the local two-sided inequality at every place `w : Place E` and every `a : ι`.
  have hlocal_K : ∀ a (v : Place K),
      (εK v)⁻¹ * placeArchFactor (∏ᶠ v', f a v') v ≤
        normAbs v ((u a : Kˣ) : K) ^ ((m : ℝ)⁻¹) * f a v ∧
      normAbs v ((u a : Kˣ) : K) ^ ((m : ℝ)⁻¹) * f a v ≤
        εK v * placeArchFactor (∏ᶠ v', f a v') v := by
    intro a v
    set H : ℝ := ∏ᶠ v', f a v'
    have hH_pos : 0 < H := by
      dsimp only [H]
      rw [finprod_eq_prod _ (hf_fin a)]
      exact Finset.prod_pos fun v' _ ↦ hf_pos a v'
    have hu_pos : 0 < normAbs v ((u a : Kˣ) : K) := normAbs_pos v (u a : Kˣ).ne_zero
    cases v with
    | inl p =>
      simp only [placeArchFactor_inl, mul_one]
      by_cases hp : p ∈ Sfin
      · have hpS : Sum.inl p ∈ S_all :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem Sum.inl hp)
        have hεK_eq : εK (Sum.inl p) = Real.exp δ := by simp [εK, hpS]
        rw [hεK_eq, ← Real.exp_neg]
        have hfp : FinitePlace.mk p ((u a : Kˣ) : K) =
            HeightOneSpectrum.adicAbv K p ((u a : Kˣ) : K) := by
          rw [FinitePlace.mk_apply, FinitePlace.norm_embedding]
        have hfp_pos : 0 < FinitePlace.mk p ((u a : Kˣ) : K) :=
          FinitePlace.pos_iff.mpr (u a : Kˣ).ne_zero
        have hlog_lhs : Real.log (normAbs (Sum.inl p) ((u a : Kˣ) : K) ^ ((m : ℝ)⁻¹) *
            f a (Sum.inl p)) =
            (Real.log (FinitePlace.mk p ((u a : Kˣ) : K)) -
              (-(m : ℝ) * Module.finrank ℚ K * Real.log (f a (Sum.inl p)))) /
              (m * Module.finrank ℚ K) := by
          rw [Real.log_mul (Real.rpow_pos_of_pos hu_pos _).ne' (hf_pos a (Sum.inl p)).ne',
            Real.log_rpow hu_pos, normAbs_inl, ← hfp, Real.log_rpow hfp_pos]
          field_simp
          ring
        have habs : |Real.log (normAbs (Sum.inl p) ((u a : Kˣ) : K) ^ ((m : ℝ)⁻¹) *
            f a (Sum.inl p))| ≤ δ := by
          rw [hlog_lhs, abs_div, abs_of_pos (mul_pos hm_real hD_pos)]
          exact div_le_div_of_nonneg_right (hu_fin a p hp) (mul_pos hm_real hD_pos).le
        rw [abs_le] at habs
        have hpos_prod : 0 < normAbs (Sum.inl p) ((u a : Kˣ) : K) ^ ((m : ℝ)⁻¹) *
            f a (Sum.inl p) := mul_pos (Real.rpow_pos_of_pos hu_pos _) (hf_pos a (Sum.inl p))
        constructor
        · calc Real.exp (-δ)
              ≤ Real.exp (Real.log _) := Real.exp_le_exp.mpr habs.1
            _ = _ := Real.exp_log hpos_prod
        · calc _ = Real.exp (Real.log _) := (Real.exp_log hpos_prod).symm
            _ ≤ Real.exp δ := Real.exp_le_exp.mpr habs.2
      · have hval1 : p.valuation K ((u a : Kˣ) : K) = 1 :=
          (u a).property p hp
        have hfp1 : HeightOneSpectrum.adicAbv K p ((u a : Kˣ) : K) = 1 := by
          have h := (FinitePlace.mk_apply_eq_one_iff p ((u a : Kˣ) : K)).mpr hval1
          simpa [FinitePlace.mk_apply, FinitePlace.norm_embedding] using h
        have hna1 : normAbs (Sum.inl p) ((u a : Kˣ) : K) = 1 := by
          rw [normAbs_inl, hfp1, Real.one_rpow]
        have hpS : Sum.inl p ∉ S_all := by
          intro hmem
          rcases Finset.mem_union.mp hmem with h1 | h2
          · obtain ⟨p', hp', heq⟩ := Finset.mem_image.mp h1
            exact hp (Sum.inl.inj heq ▸ hp')
          · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
            exact Sum.inl_ne_inr heq.symm
        simp [εK, hpS, hna1, hf_out a p hp]
    | inr q =>
      have hqS : Sum.inr q ∈ S_all :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem Sum.inr (Finset.mem_univ q))
      have hεK_eq : εK (Sum.inr q) = Real.exp δ := by simp [εK, hqS]
      rw [hεK_eq, ← Real.exp_neg, placeArchFactor_inr]
      have hq_pos : 0 < q ((u a : Kˣ) : K) :=
        InfinitePlace.pos_iff.mpr (u a : Kˣ).ne_zero
      have hpos_prod : 0 < normAbs (Sum.inr q) ((u a : Kˣ) : K) ^ ((m : ℝ)⁻¹) *
          f a (Sum.inr q) := mul_pos (Real.rpow_pos_of_pos hu_pos _) (hf_pos a (Sum.inr q))
      have hlog_diff : Real.log (normAbs (Sum.inr q) ((u a : Kˣ) : K) ^ ((m : ℝ)⁻¹) *
          f a (Sum.inr q)) - ((q.mult : ℝ) / Module.finrank ℚ K) * Real.log H =
          (q.mult * Real.log (q ((u a : Kˣ) : K)) -
            m * (q.mult * Real.log H - Module.finrank ℚ K * Real.log (f a (Sum.inr q)))) /
            (m * Module.finrank ℚ K) := by
        rw [Real.log_mul (Real.rpow_pos_of_pos hu_pos _).ne' (hf_pos a (Sum.inr q)).ne',
          Real.log_rpow hu_pos, normAbs_inr, Real.log_rpow hq_pos]
        field_simp
        ring
      have habs : |Real.log (normAbs (Sum.inr q) ((u a : Kˣ) : K) ^ ((m : ℝ)⁻¹) *
          f a (Sum.inr q)) - ((q.mult : ℝ) / Module.finrank ℚ K) * Real.log H| ≤ δ := by
        rw [hlog_diff, abs_div, abs_of_pos (mul_pos hm_real hD_pos)]
        exact div_le_div_of_nonneg_right (hu_inf a q) (mul_pos hm_real hD_pos).le
      rw [abs_le] at habs
      have hHrpow : H ^ ((q.mult : ℝ) / Module.finrank ℚ K) =
          Real.exp (((q.mult : ℝ) / Module.finrank ℚ K) * Real.log H) := by
        rw [Real.rpow_def_of_pos hH_pos, mul_comm]
      constructor
      · rw [hHrpow, ← Real.exp_add]
        calc Real.exp (-δ + ((q.mult : ℝ) / Module.finrank ℚ K) * Real.log H)
            ≤ Real.exp (Real.log _) := Real.exp_le_exp.mpr (by linarith [habs.1])
          _ = _ := Real.exp_log hpos_prod
      · rw [hHrpow, ← Real.exp_add]
        calc _ = Real.exp (Real.log _) := (Real.exp_log hpos_prod).symm
          _ ≤ Real.exp (δ + ((q.mult : ℝ) / Module.finrank ℚ K) * Real.log H) :=
              Real.exp_le_exp.mpr (by linarith [habs.2])
  -- Lift the two-sided inequality from `K` to `E` using `normAbs w (α a)`.
  refine ⟨E, inferInstance, inferInstance, inferInstance, α, ε, hα_ne, hfin_ε, hε_one_le,
    hprod_ε, fun a w ↦ ?_⟩
  set v : Place K := placeDown K w
  set e : ℝ := (localDeg K w : ℝ) / Module.finrank K E
  have he0 : 0 ≤ e := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hH0 : 0 ≤ ∏ᶠ v', f a v' := finprod_nonneg fun v' ↦ (hf_pos a v').le
  have hα_norm : normAbs w (α a) = (normAbs v ((u a : Kˣ) : K) ^ ((m : ℝ)⁻¹)) ^ e := by
    have hpow : normAbs w (α a) ^ m = normAbs v ((u a : Kˣ) : K) ^ e := by
      rw [← map_pow, hα_pow a, normAbs_algebraMap]
    have h1 : (normAbs w (α a) ^ m) ^ ((m : ℝ)⁻¹) =
        (normAbs v ((u a : Kˣ) : K) ^ e) ^ ((m : ℝ)⁻¹) :=
      congrArg (fun t : ℝ ↦ t ^ ((m : ℝ)⁻¹)) hpow
    rw [Real.pow_rpow_inv_natCast (normAbs_nonneg _ _) hm_pos.ne',
      ← Real.rpow_mul (normAbs_nonneg _ _), mul_comm e _,
      Real.rpow_mul (normAbs_nonneg _ _)] at h1
    exact h1
  have hmul_eq : normAbs w (α a) * f a v ^ e =
      (normAbs v ((u a : Kˣ) : K) ^ ((m : ℝ)⁻¹) * f a v) ^ e := by
    rw [hα_norm, Real.mul_rpow (Real.rpow_nonneg (normAbs_nonneg _ _) _) (hf_pos a v).le]
  have hpf_eq : placeArchFactor (∏ᶠ v', f a v') v ^ e = placeArchFactor (∏ᶠ v', f a v') w :=
    placeArchFactor_rpow_localDeg K hH0 w
  obtain ⟨hlow, hup⟩ := hlocal_K a v
  constructor
  · have h1 := Real.rpow_le_rpow
      (mul_nonneg (inv_nonneg.mpr (zero_le_one.trans (hεK_one_le v)))
        (placeArchFactor_nonneg hH0 v)) hlow he0
    rw [Real.mul_rpow (inv_nonneg.mpr (zero_le_one.trans (hεK_one_le v)))
        (placeArchFactor_nonneg hH0 v),
      Real.inv_rpow (zero_le_one.trans (hεK_one_le v)), hpf_eq, ← hmul_eq] at h1
    exact h1
  · have h2 := Real.rpow_le_rpow
      (mul_nonneg (Real.rpow_nonneg (normAbs_nonneg _ _) _) (hf_pos a v).le) hup he0
    rw [Real.mul_rpow (zero_le_one.trans (hεK_one_le v)) (placeArchFactor_nonneg hH0 v),
      hpf_eq, ← hmul_eq] at h2
    exact h2

/-- **Vector specialization of Radical Scaling**: scales any finite family `(L a, c a, Q a, y a)`
over `K` by nonzero elements `α a` in a finite extension `E / K` (same universe) so that every
local twisted height is within a factor `ε w` of `placeArchFactor (twistedHeight ... (y a)) w`,
with `1 ≤ ε w` and `∏ᶠ w, ε w ≤ 1 + η`. -/
theorem exists_radical_scaling_vecs.{u} {K : Type u} [Field K] [NumberField K]
    {ι : Type*} [Finite ι] {n : ℕ}
    (S : Finset (Place K))
    (L : ι → Place K → Fin n → Fin n → K) (c : ι → Place K → Fin n → ℝ)
    (Q : ι → ℝ) (y : ι → Fin n → K)
    (hL : ∀ a v, LinearIndependent K (L a v))
    (hLout : ∀ a, ∀ v ∉ S, L a v = coordForms K n v)
    (hcout : ∀ a, ∀ v ∉ S, c a v = 0)
    (hQ : ∀ a, 0 < Q a) (hy : ∀ a, y a ≠ 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ (E : Type u) (_ : Field E) (_ : NumberField E) (_ : Algebra K E)
      (α : ι → E) (ε : Place E → ℝ),
      (∀ a, α a ≠ 0) ∧
      Function.HasFiniteMulSupport ε ∧
      (∀ w, 1 ≤ ε w) ∧
      (∏ᶠ w : Place E, ε w ≤ 1 + η) ∧
      (∀ a w,
        (ε w)⁻¹ * placeArchFactor (twistedHeight (L a) (c a) (Q a) (y a)) w ≤
          twistedLocalHeight (liftForms K E (L a)) (liftWeights K E (c a)) (Q a) w
            (α a • liftVec K E (y a)) ∧
        twistedLocalHeight (liftForms K E (L a)) (liftWeights K E (c a)) (Q a) w
            (α a • liftVec K E (y a)) ≤
          ε w * placeArchFactor (twistedHeight (L a) (c a) (Q a) (y a)) w) := by
  let f : ι → Place K → ℝ := fun a v ↦ twistedLocalHeight (L a) (c a) (Q a) v (y a)
  have hf_pos : ∀ a v, 0 < f a v := fun a v ↦ twistedLocalHeight_pos (hQ a) (hL a v) (hy a)
  have hf_fin : ∀ a, Function.HasFiniteMulSupport (f a) := fun a ↦
    hasFiniteMulSupport_twistedLocalHeight (hL a)
      (finite_range_of_out_eq (f₀ := fun i : Fin n ↦ Pi.single i (1 : K)) fun v hv ↦ by
        rw [hLout a v hv]; ext i j; exact congrFun (coordForms_apply v i) j)
      (hasFiniteSupport_of_out_eq_zero (hcout a)) (hy a)
  obtain ⟨E, hF, hNF, hAlg, α, ε, hα, hfin, hε1, hprod, hbound⟩ :=
    exists_radical_scaling f hf_pos hf_fin hη
  refine ⟨E, hF, hNF, hAlg, α, ε, hα, hfin, hε1, hprod, fun a w ↦ ?_⟩
  have hH : (∏ᶠ v, f a v) = twistedHeight (L a) (c a) (Q a) (y a) :=
    (twistedHeight_of_ne_zero (hy a)).symm
  have hloc : twistedLocalHeight (liftForms K E (L a)) (liftWeights K E (c a)) (Q a) w
        (α a • liftVec K E (y a)) =
      normAbs w (α a) * f a (placeDown K w) ^ ((localDeg K w : ℝ) / Module.finrank K E) := by
    rw [twistedLocalHeight_smul, twistedLocalHeight_lift (L a) (c a) (hQ a).le w (y a)]
  rw [hloc, ← hH]
  exact hbound a w

end RadicalScaling

end NumberField
