/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Probability.UniformOn

import PaperLib.Probability.RandomMatrix.FiniteField.DeterminantLimit
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Permanent Uniformity Conjecture and Characteristic-Two Sharpness over Finite Fields

This module formalizes the finite-field permanent asymptotic uniformity conjecture as a
canonical `Prop` predicate (`PaperLib.ProbabilityTheory.FiniteFieldPermanentUniformConjectureAt`
and `PaperLib.ProbabilityTheory.FiniteFieldPermanentUniformConjecture`) together with its
unconditional reductions and characteristic-two sharpness counterexample:

- `PaperLib.ProbabilityTheory.FiniteFieldPermanentUniformConjectureAt` and
  `PaperLib.ProbabilityTheory.FiniteFieldPermanentUniformConjecture`: open conjecture asserting that
  for every finite field `F` of odd characteristic (`2 ≠ 0` in `F`), the permanent of a uniformly
  random `n × n` matrix over `F` is asymptotically uniformly distributed on `F`.
- `PaperLib.ProbabilityTheory.finiteFieldPermanentUniformConjectureAt_iff_measurable`: equivalence
  showing the discrete `⊤` measurable space definition agrees with any `[MeasurableSpace F]`
  satisfying `[MeasurableSingletonClass F]`.
- `PaperLib.ProbabilityTheory.two_ne_zero_iff_ringChar_ne_two` and
  `PaperLib.ProbabilityTheory.finiteFieldPermanentUniformConjecture_iff_ringChar`: equivalence
  between `(2 : F) ≠ 0` and `ringChar F ≠ 2` for any field `F`.
- `PaperLib.ProbabilityTheory.finiteFieldPermanentUniformConjectureAt_iff_tendsto_zero`:
  unconditional reduction via row-rescaling symmetry showing that asymptotic uniformity on all
  `x : F` is equivalent to `Tendsto (Pr[permanent A = 0]) atTop (𝓝 (Fintype.card F : ℝ)⁻¹)`.
- `PaperLib.ProbabilityTheory.finiteFieldPermanentUniformConjectureAt_of_ringEquiv` and
  `PaperLib.ProbabilityTheory.FiniteFieldPermanentUniformConjecture.at_field`: ring-equivalence
  transfer and universe-polymorphic extraction across arbitrary universes.
- `PaperLib.ProbabilityTheory.permanent_eq_det_of_two_eq_zero` and
  `PaperLib.ProbabilityTheory.not_finiteFieldPermanentUniformConjectureAt_zmod_two`: unconditional
  identification `M.permanent = M.det` when `2 = 0` and refutation of asymptotic uniformity over
  `ZMod 2` via `5 / 8 ≤ galoisSingularityProb 2`.

## Main declarations

- `PaperLib.ProbabilityTheory.FiniteFieldPermanentUniformConjectureAt`,
  `PaperLib.ProbabilityTheory.FiniteFieldPermanentUniformConjecture`.
- `PaperLib.ProbabilityTheory.finiteFieldPermanentUniformConjectureAt_iff_measurable`,
  `PaperLib.ProbabilityTheory.two_ne_zero_iff_ringChar_ne_two`,
  `PaperLib.ProbabilityTheory.finiteFieldPermanentUniformConjecture_iff_ringChar`.
- `PaperLib.ProbabilityTheory.finiteFieldPermanentUniformConjectureAt_iff_tendsto_zero`,
  `PaperLib.ProbabilityTheory.FiniteFieldPermanentUniformConjecture.at_field`.
- `PaperLib.ProbabilityTheory.permanent_eq_det_of_two_eq_zero`,
  `PaperLib.ProbabilityTheory.not_finiteFieldPermanentUniformConjectureAt_zmod_two`.

## References

- Jason Fulman (2001), "Random matrix theory over finite fields", *Bulletin of the American
  Mathematical Society* **39** (1), 51–85, `doi:10.1090/s0273-0979-01-00920-x`.
- Gregor Dolinar, Alexander E. Guterman, Bojan Kuzma, and Marko Orel (2010), "On the Polya
  permanent problem over finite fields", *European Journal of Combinatorics* **32** (1), 116–132,
  `doi:10.1016/j.ejc.2010.07.001`.
- Terence Tao and Van Vu (2008), "On the permanent of random Bernoulli matrices", *Advances in
  Mathematics* **220** (3), 657–669, `doi:10.1016/j.aim.2008.09.006`.
- Rudolf Lidl and Harald Niederreiter (1996), *Finite Fields*, Cambridge University Press,
  `doi:10.1017/cbo9780511525926`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Finite-Field Permanent Asymptotic Uniformity Conjecture -/

/-- The finite-field permanent asymptotic uniformity conjecture at a fixed finite field `F`:
for a uniformly random `n × n` matrix `A` over `F` (with the discrete `⊤` measurable space) and
every `x : F`, the probability `Pr[A.permanent = x]` converges to `|F|⁻¹` as `n → ∞`. (Open
conjecture; strictly a `Prop` predicate.) -/
def FiniteFieldPermanentUniformConjectureAt (F : Type*) [Field F] [Fintype F] : Prop :=
  let _ : MeasurableSpace F := ⊤
  ∀ x : F,
    Tendsto
      (fun n : ℕ ↦
        (uniformOn (Set.univ : Set (Matrix (Fin n) (Fin n) F))).real {A | A.permanent = x})
      atTop (𝓝 (Fintype.card F : ℝ)⁻¹)

theorem finiteFieldPermanentUniformConjectureAt_def (F : Type*) [Field F] [Fintype F] :
    FiniteFieldPermanentUniformConjectureAt F =
      (let _ : MeasurableSpace F := ⊤
      ∀ x : F,
        Tendsto
          (fun n : ℕ ↦
            (uniformOn (Set.univ : Set (Matrix (Fin n) (Fin n) F))).real {A | A.permanent = x})
          atTop (𝓝 (Fintype.card F : ℝ)⁻¹)) := by
  rfl

theorem finiteFieldPermanentUniformConjectureAt_iff (F : Type*) [Field F] [Fintype F] :
    FiniteFieldPermanentUniformConjectureAt F ↔
      let _ : MeasurableSpace F := ⊤
      ∀ x : F,
        Tendsto
          (fun n : ℕ ↦
            (uniformOn (Set.univ : Set (Matrix (Fin n) (Fin n) F))).real {A | A.permanent = x})
          atTop (𝓝 (Fintype.card F : ℝ)⁻¹) := by
  exact Iff.rfl

/-- **Finite-Field Permanent Asymptotic Uniformity Conjecture** (open problem; see e.g.
Kopparty 2017, Scheinerman 2024, Ghasemi–Gross–Kopparty 2025, Hunter–Kwan–Sauermann 2026):
for every finite field `F` of odd characteristic (`(2 : F) ≠ 0`), the permanent of a uniformly
random `n × n` matrix over `F` is asymptotically uniform on `F`. -/
def FiniteFieldPermanentUniformConjecture : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 → FiniteFieldPermanentUniformConjectureAt F

theorem finiteFieldPermanentUniformConjecture_def :
    FiniteFieldPermanentUniformConjecture =
      (∀ (F : Type) [Field F] [Fintype F],
        (2 : F) ≠ 0 → FiniteFieldPermanentUniformConjectureAt F) := by
  rfl

/-- Over any field `F`, `(2 : F) ≠ 0` holds if and only if `ringChar F ≠ 2`. -/
theorem two_ne_zero_iff_ringChar_ne_two (F : Type*) [Field F] :
    (2 : F) ≠ 0 ↔ ringChar F ≠ 2 := by
  rw [← not_iff_not, not_ne_iff, not_ne_iff]
  constructor
  · intro h2
    have hdvd : ringChar F ∣ 2 := ringChar.dvd (by simpa using h2)
    rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | h0
    · exact ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left hp.ne_one
    · simp [h0] at hdvd
  · intro hrc
    have h := ringChar.spec F 2
    rw [hrc] at h
    simpa using h.mpr dvd_rfl

/-- Characterization of `FiniteFieldPermanentUniformConjecture` in terms of `ringChar F ≠ 2`. -/
theorem finiteFieldPermanentUniformConjecture_iff_ringChar :
    FiniteFieldPermanentUniformConjecture ↔
      ∀ (F : Type) [Field F] [Fintype F],
        ringChar F ≠ 2 → FiniteFieldPermanentUniformConjectureAt F := by
  simp only [FiniteFieldPermanentUniformConjecture, two_ne_zero_iff_ringChar_ne_two]

/-! ### 2. Measurable-Space Compatibility, Zero-Permanent Reduction, and Transfer -/

private lemma measurableSingletonClass_matrix_local (m n F : Type*)
    [MeasurableSpace F] [MeasurableSingletonClass F] [Finite m] [Finite n] :
    MeasurableSingletonClass (Matrix m n F) :=
  ⟨fun A ↦ by
    have hpre : (Matrix.ofMeasurableEquiv m n F).symm ⁻¹' {Matrix.of.symm A} = {A} := by
      ext B
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Matrix.ofMeasurableEquiv_symm_apply]
      exact ⟨fun h ↦ by ext i j; exact congrFun (congrFun h i) j, fun h ↦ by subst h; rfl⟩
    rw [← hpre]
    exact (Matrix.ofMeasurableEquiv m n F).symm.measurable (measurableSet_singleton _)⟩

private lemma uniformOn_univ_real_preimage_equiv {α β : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] [Finite α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Finite β]
    (e : α ≃ β) (s : Set β) :
    (uniformOn (Set.univ : Set α)).real (e ⁻¹' s) = (uniformOn (Set.univ : Set β)).real s := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  have : DiscreteMeasurableSpace α := MeasurableSingletonClass.toDiscreteMeasurableSpace
  have : DiscreteMeasurableSpace β := MeasurableSingletonClass.toDiscreteMeasurableSpace
  have hfin_pre : (e ⁻¹' s).Finite := Set.toFinite _
  have hfin_s : s.Finite := Set.toFinite _
  rw [Measure.real_def, Measure.real_def, uniformOn_univ, uniformOn_univ, ENNReal.toReal_div,
    ENNReal.toReal_div, Measure.count_apply_finite' hfin_pre MeasurableSet.of_discrete,
    Measure.count_apply_finite' hfin_s MeasurableSet.of_discrete,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, Set.Finite.card_toFinset, Set.Finite.card_toFinset,
    Fintype.card_congr e]
  congr 2
  exact Fintype.card_congr
    { toFun := fun a ↦ ⟨e a.1, a.2⟩
      invFun := fun b ↦ ⟨e.symm b.1, by simp [b.2]⟩
      left_inv := fun a ↦ Subtype.ext (e.symm_apply_apply a.1)
      right_inv := fun b ↦ Subtype.ext (e.apply_symm_apply b.1) }

private lemma uniformOn_matrix_real_eq_card_div {n : ℕ} {F : Type*} [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] (s : Set (Matrix (Fin n) (Fin n) F)) :
    (uniformOn (Set.univ : Set (Matrix (Fin n) (Fin n) F))).real s =
      (Nat.card s : ℝ) / (Fintype.card (Matrix (Fin n) (Fin n) F) : ℝ) := by
  classical
  have : MeasurableSingletonClass (Matrix (Fin n) (Fin n) F) :=
    measurableSingletonClass_matrix_local (Fin n) (Fin n) F
  have : DiscreteMeasurableSpace (Matrix (Fin n) (Fin n) F) :=
    MeasurableSingletonClass.toDiscreteMeasurableSpace
  have hfin : s.Finite := Set.toFinite _
  rw [Measure.real_def, uniformOn_univ, ENNReal.toReal_div,
    Measure.count_apply_finite' hfin MeasurableSet.of_discrete,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.card_eq_fintype_card,
    Set.Finite.card_toFinset]

/-- Compatibility of `FiniteFieldPermanentUniformConjectureAt F` with any measurable space on `F`
having measurable singletons. -/
theorem finiteFieldPermanentUniformConjectureAt_iff_measurable (F : Type*) [Field F] [Fintype F]
    [mF : MeasurableSpace F] [MeasurableSingletonClass F] :
    FiniteFieldPermanentUniformConjectureAt F ↔
      ∀ x : F,
        Tendsto
          (fun n : ℕ ↦
            (@uniformOn (Matrix (Fin n) (Fin n) F)
              (@Matrix.instMeasurableSpace _ _ _ mF) Set.univ).real {A | A.permanent = x})
          atTop (𝓝 (Fintype.card F : ℝ)⁻¹) := by
  have heq : ∀ (n : ℕ) (x : F),
      (@uniformOn (Matrix (Fin n) (Fin n) F)
        (@Matrix.instMeasurableSpace _ _ _ ⊤) Set.univ).real {A | A.permanent = x} =
      (@uniformOn (Matrix (Fin n) (Fin n) F)
        (@Matrix.instMeasurableSpace _ _ _ mF) Set.univ).real {A | A.permanent = x} := by
    intro n x
    have hmTop : @MeasurableSingletonClass F ⊤ :=
      @MeasurableSingletonClass.mk F ⊤ fun _ ↦ True.intro
    have h1 := @uniformOn_matrix_real_eq_card_div n F _ ⊤ hmTop {A | A.permanent = x}
    have h2 := @uniformOn_matrix_real_eq_card_div n F _ mF ‹MeasurableSingletonClass F›
      {A | A.permanent = x}
    exact h1.trans h2.symm
  simp only [FiniteFieldPermanentUniformConjectureAt]
  simp_rw [heq]

/-- By row-rescaling symmetry
(`PaperLib.ProbabilityTheory.measureReal_permanent_eq_of_ne_zero_val`), asymptotic uniformity of
`Matrix.permanent` on all values `x : F` is equivalent to convergence of `Pr[A.permanent = 0]` to
`|F|⁻¹`. -/
theorem finiteFieldPermanentUniformConjectureAt_iff_tendsto_zero (F : Type*) [Field F]
    [Fintype F] :
    FiniteFieldPermanentUniformConjectureAt F ↔
      let _ : MeasurableSpace F := ⊤
      Tendsto
        (fun n : ℕ ↦
          (uniformOn (Set.univ : Set (Matrix (Fin n) (Fin n) F))).real {A | A.permanent = 0})
        atTop (𝓝 (Fintype.card F : ℝ)⁻¹) := by
  let _ : MeasurableSpace F := ⊤
  have : MeasurableSingletonClass F := ⟨fun _ ↦ trivial⟩
  refine ⟨fun h ↦ h 0, fun h0 x ↦ ?_⟩
  by_cases hx : x = 0
  · exact hx ▸ h0
  · have hq1 : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
    have hqm1 : ((Fintype.card F : ℝ) - 1) ≠ 0 := by linarith
    have hq0 : (Fintype.card F : ℝ) ≠ 0 := by linarith
    have hval : (1 - (Fintype.card F : ℝ)⁻¹) / ((Fintype.card F : ℝ) - 1) =
        (Fintype.card F : ℝ)⁻¹ := by
      field_simp [hq0, hqm1]
    have hlim : Tendsto
        (fun n ↦
          (1 - (uniformOn (Set.univ : Set (Matrix (Fin n) (Fin n) F))).real
            {A | A.permanent = 0}) / ((Fintype.card F : ℝ) - 1))
        atTop (𝓝 (Fintype.card F : ℝ)⁻¹) := by
      rw [← hval]
      exact (tendsto_const_nhds (x := (1 : ℝ)) |>.sub h0).div_const _
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (measureReal_permanent_eq_of_ne_zero_val hn F hx).symm

private lemma permanent_map_ringHom {n : Type*} [Fintype n] [DecidableEq n]
    {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S) (A : Matrix n n R) :
    (A.map φ).permanent = φ A.permanent := by
  simp only [Matrix.permanent, Matrix.map_apply, map_sum, map_prod]

/-- `FiniteFieldPermanentUniformConjectureAt` is invariant under ring equivalence of finite
fields. -/
theorem finiteFieldPermanentUniformConjectureAt_of_ringEquiv
    {F₁ F₂ : Type*} [Field F₁] [Fintype F₁] [Field F₂] [Fintype F₂] (e : F₁ ≃+* F₂) :
    FiniteFieldPermanentUniformConjectureAt F₁ ↔ FiniteFieldPermanentUniformConjectureAt F₂ := by
  let _ : MeasurableSpace F₁ := ⊤
  let _ : MeasurableSpace F₂ := ⊤
  have : MeasurableSingletonClass F₁ := ⟨fun _ ↦ trivial⟩
  have : MeasurableSingletonClass F₂ := ⟨fun _ ↦ trivial⟩
  have hcard : Fintype.card F₁ = Fintype.card F₂ := Fintype.card_congr e.toEquiv
  have hprob : ∀ n : ℕ, ∀ x : F₁,
      (uniformOn (Set.univ : Set (Matrix (Fin n) (Fin n) F₁))).real {A | A.permanent = x} =
        (uniformOn (Set.univ : Set (Matrix (Fin n) (Fin n) F₂))).real
          {B | B.permanent = e x} := fun n x ↦ by
    classical
    have : MeasurableSingletonClass (Matrix (Fin n) (Fin n) F₁) :=
      measurableSingletonClass_matrix_local (Fin n) (Fin n) F₁
    have : MeasurableSingletonClass (Matrix (Fin n) (Fin n) F₂) :=
      measurableSingletonClass_matrix_local (Fin n) (Fin n) F₂
    let eM : Matrix (Fin n) (Fin n) F₁ ≃ Matrix (Fin n) (Fin n) F₂ :=
      { toFun := fun A ↦ A.map e
        invFun := fun B ↦ B.map e.symm
        left_inv := fun A ↦ by ext i j; simp
        right_inv := fun B ↦ by ext i j; simp }
    have hpre : eM ⁻¹' {B : Matrix (Fin n) (Fin n) F₂ | B.permanent = e x} =
        {A : Matrix (Fin n) (Fin n) F₁ | A.permanent = x} := by
      ext A
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      change (A.map (e : F₁ →+* F₂)).permanent = e x ↔ A.permanent = x
      rw [permanent_map_ringHom]
      exact e.injective.eq_iff
    rw [← hpre, uniformOn_univ_real_preimage_equiv]
  constructor
  · intro h y
    obtain ⟨x, rfl⟩ := e.surjective y
    simpa [FiniteFieldPermanentUniformConjectureAt, hcard, hprob] using h x
  · intro h x
    simpa [FiniteFieldPermanentUniformConjectureAt, hcard, hprob] using h (e x)

/-- Universe-polymorphic specialization of `FiniteFieldPermanentUniformConjecture` to a finite
field `F : Type*` in any universe. -/
theorem FiniteFieldPermanentUniformConjecture.at_field
    (hConj : FiniteFieldPermanentUniformConjecture)
    (F : Type*) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0) :
    FiniteFieldPermanentUniformConjectureAt F := by
  obtain ⟨p, hchar, k, hp_prime, hcard⟩ := FiniteField.card' F
  have hp_fact : Fact p.Prime := ⟨hp_prime⟩
  let _ : Algebra (ZMod p) F := (ZMod.castHom dvd_rfl F).toAlgebra
  let eRing : F ≃+* GaloisField p (k : ℕ) :=
    (GaloisField.algEquivGaloisFieldOfFintype p (k : ℕ) hcard).toRingEquiv
  let _ : Fintype (GaloisField p (k : ℕ)) := Fintype.ofFinite _
  have h2_gal : (2 : GaloisField p (k : ℕ)) ≠ 0 := fun h ↦ by
    apply h2
    have hzero : eRing (2 : F) = 0 := by simpa [map_ofNat] using h
    exact eRing.injective (hzero.trans (map_zero eRing).symm)
  exact (finiteFieldPermanentUniformConjectureAt_of_ringEquiv eRing).mpr
    (hConj (GaloisField p (k : ℕ)) h2_gal)

/-! ### 3. Characteristic-Two Identity and Sharpness Counterexample -/

/-- Over any commutative ring `R` with `2 = 0`, the permanent and determinant coincide for every
square matrix. -/
theorem permanent_eq_det_of_two_eq_zero {n : Type*} [DecidableEq n] [Fintype n]
    {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (M : Matrix n n R) :
    M.permanent = M.det := by
  have hneg : (-1 : R) = 1 := neg_eq_iff_add_eq_zero.mpr (by rw [one_add_one_eq_two, h2])
  rw [Matrix.det_apply', Matrix.permanent]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hsgn : (Equiv.Perm.sign σ : R) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · simp [h]
    · simp [h, hneg]
  rw [hsgn, one_mul]

/-- The odd-characteristic hypothesis in `FiniteFieldPermanentUniformConjecture` is sharp: over
`ZMod 2`, the permanent equals the determinant and therefore `Pr[A.permanent = 0]` converges to
`galoisSingularityProb 2 ≥ 5 / 8 > 1 / 2`. -/
theorem not_finiteFieldPermanentUniformConjectureAt_zmod_two :
    ¬ FiniteFieldPermanentUniformConjectureAt (ZMod 2) := by
  rw [finiteFieldPermanentUniformConjectureAt_iff_measurable]
  intro h
  have h0 := h 0
  have hdet := tendsto_measureReal_det_uniformOn (ZMod 2) 0
  simp only [↓reduceIte, ZMod.card] at hdet
  have heq : (fun n : ℕ ↦
      (uniformOn (Set.univ : Set (Matrix (Fin n) (Fin n) (ZMod 2)))).real
        {A | A.permanent = 0}) =
      (fun n : ℕ ↦
        (uniformOn (Set.univ : Set (Matrix (Fin n) (Fin n) (ZMod 2)))).real
          {A | A.det = 0}) := by
    ext n
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp_rw [permanent_eq_det_of_two_eq_zero h2]
  rw [heq] at h0
  have hlim : galoisSingularityProb 2 = (Fintype.card (ZMod 2) : ℝ)⁻¹ :=
    tendsto_nhds_unique hdet h0
  rw [ZMod.card] at hlim
  have hge := five_eighths_le_galoisSingularityProb_two
  norm_num at hlim
  linarith

end PaperLib.ProbabilityTheory
