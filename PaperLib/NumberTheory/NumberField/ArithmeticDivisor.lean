module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finsupp.BigOperators
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.RamificationInertia.Basic

import PaperLib.NumberTheory.RamificationInertia.PrimeSplitting
import TauCeti.RingTheory.DedekindDomain.PrimesAbove

/-!
# Arakelov Places and Arithmetic Divisors on Number Fields

This module defines Arakelov places (`NumberField.ArakelovPlace`), rational places
(`NumberField.ratFinitePlace`, `NumberField.ratInfinitePlace`), restriction and local degree sums
in finite extensions (`NumberField.ArakelovPlace.sum_localDegree_eq_finrank`), and `ℝ`-valued
Arakelov arithmetic divisors (`NumberField.ArithmeticDivisor`) with degree, normalized degree, and
pullback (`NumberField.ArithmeticDivisor.deg_pullback`, `normalizedDeg_pullback`).
-/

public section

open scoped BigOperators

namespace NumberField

/-! ### 1. Arakelov places of a number field (`NumberField.ArakelovPlace`) -/

/-- An Arakelov place of a field `K` (typically a number field) is either a nonarchimedean place
(a height-one prime ideal of `𝓞 K`) or an archimedean (infinite) place of `K`. -/
abbrev ArakelovPlace (K : Type*) [Field K] :=
  IsDedekindDomain.HeightOneSpectrum (𝓞 K) ⊕ NumberField.InfinitePlace K

namespace ArakelovPlace

section Basic

variable {K : Type*} [Field K]

/-- Embed a nonarchimedean place (`HeightOneSpectrum (𝓞 K)`) into `ArakelovPlace K`. -/
abbrev nonarch (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) : ArakelovPlace K := Sum.inl v

/-- Embed an archimedean place (`InfinitePlace K`) into `ArakelovPlace K`. -/
abbrev arch (v : NumberField.InfinitePlace K) : ArakelovPlace K := Sum.inr v

/-- Predicate asserting that an Arakelov place is nonarchimedean (finite). -/
@[expose] def IsNonarch (v : ArakelovPlace K) : Prop := v.isLeft

/-- Predicate asserting that an Arakelov place is archimedean (infinite). -/
@[expose] def IsArch (v : ArakelovPlace K) : Prop := v.isRight

/-- Definitional unfolding of `ArakelovPlace.IsNonarch`. -/
theorem isNonarch_def (v : ArakelovPlace K) : v.IsNonarch = v.isLeft := rfl

/-- Definitional unfolding of `ArakelovPlace.IsArch`. -/
theorem isArch_def (v : ArakelovPlace K) : v.IsArch = v.isRight := rfl

/-- Every embedded nonarchimedean place satisfies `IsNonarch`. -/
@[simp]
theorem isNonarch_nonarch (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    (nonarch v).IsNonarch := by simp [IsNonarch]

/-- No embedded archimedean place satisfies `IsNonarch`. -/
@[simp]
theorem not_isNonarch_arch (v : NumberField.InfinitePlace K) :
    ¬ (arch v).IsNonarch := by simp [IsNonarch]

/-- Every embedded archimedean place satisfies `IsArch`. -/
@[simp]
theorem isArch_arch (v : NumberField.InfinitePlace K) :
    (arch v).IsArch := by simp [IsArch]

/-- No embedded nonarchimedean place satisfies `IsArch`. -/
@[simp]
theorem not_isArch_nonarch (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    ¬ (nonarch v).IsArch := by simp [IsArch]

end Basic

end ArakelovPlace

/-! ### 2. Places of `ℚ` (`ratFinitePlace`, `ratInfinitePlace`) -/

section RatPlaces

/-- The nonarchimedean place of `ℚ` corresponding to a rational prime `p`. -/
@[expose] noncomputable def ratFinitePlace (p : ℕ) [Fact p.Prime] :
    IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, Fact.out⟩

/-- Definitional unfolding of `NumberField.ratFinitePlace`. -/
theorem ratFinitePlace_def (p : ℕ) [Fact p.Prime] :
    ratFinitePlace p = (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, Fact.out⟩ :=
  rfl

/-- The underlying ideal of `ratFinitePlace p` is `Ideal.span {(p : 𝓞 ℚ)}`. -/
theorem ratFinitePlace_asIdeal (p : ℕ) [Fact p.Prime] :
    (ratFinitePlace p).asIdeal = Ideal.span {(p : 𝓞 ℚ)} := by
  rw [ratFinitePlace]
  change ((Ideal.span {(p : ℤ)}).map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm) = _
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

/-- The absolute norm of the prime ideal corresponding to `ratFinitePlace p` is `p`. -/
@[simp]
theorem absNorm_ratFinitePlace (p : ℕ) [Fact p.Prime] :
    (ratFinitePlace p).asIdeal.absNorm = p := by
  rw [ratFinitePlace_asIdeal, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank ℚ,
    Module.finrank_self, pow_one]

/-- The unique archimedean (infinite) place of `ℚ`. -/
@[expose] noncomputable def ratInfinitePlace : NumberField.InfinitePlace ℚ := Rat.infinitePlace

/-- Definitional unfolding of `NumberField.ratInfinitePlace`. -/
theorem ratInfinitePlace_def : ratInfinitePlace = Rat.infinitePlace := rfl

/-- Evaluation of `NumberField.ratInfinitePlace` at a rational number `x` is `|x|`. -/
theorem ratInfinitePlace_apply (x : ℚ) : ratInfinitePlace x = |x| :=
  Rat.infinitePlace_apply ratInfinitePlace x

/-- Every infinite place of `ℚ` is equal to `NumberField.ratInfinitePlace`. -/
theorem eq_ratInfinitePlace (v : NumberField.InfinitePlace ℚ) : v = ratInfinitePlace :=
  Subsingleton.elim v ratInfinitePlace

/-- The archimedean place `NumberField.ratInfinitePlace` is real. -/
@[simp]
theorem isReal_ratInfinitePlace : ratInfinitePlace.IsReal := by
  rw [ratInfinitePlace_def]; exact Rat.isReal_infinitePlace

end RatPlaces

/-! ### 3. Restriction, lying over, ramification weight, and local degrees -/

namespace ArakelovPlace

section Extension

variable (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]

/-- Restriction (pullback) of an Arakelov place of `L` to `K` along `K → L`. -/
@[expose] noncomputable def comap : ArakelovPlace L → ArakelovPlace K
  | Sum.inl w => Sum.inl (w.under (𝓞 K))
  | Sum.inr w => Sum.inr (w.comap (algebraMap K L))

/-- Definitional unfolding of `ArakelovPlace.comap`. -/
theorem comap_def (w : ArakelovPlace L) :
    comap K w =
      match w with
      | Sum.inl u => Sum.inl (u.under (𝓞 K))
      | Sum.inr u => Sum.inr (u.comap (algebraMap K L)) :=
  rfl

/-- Restriction of a nonarchimedean Arakelov place. -/
@[simp]
theorem comap_nonarch (w : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) :
    comap K (nonarch w) = nonarch (w.under (𝓞 K)) := rfl

/-- Restriction of an archimedean Arakelov place. -/
@[simp]
theorem comap_arch (w : NumberField.InfinitePlace L) :
    comap K (arch w) = arch (w.comap (algebraMap K L)) := rfl

/-- `w : ArakelovPlace L` lies over `v : ArakelovPlace K` if `comap K w = v`. -/
@[expose] def LiesOver (w : ArakelovPlace L) (v : ArakelovPlace K) : Prop := comap K w = v

/-- Definitional unfolding of `ArakelovPlace.LiesOver`. -/
theorem liesOver_def (w : ArakelovPlace L) (v : ArakelovPlace K) :
    w.LiesOver K v = (comap K w = v) := rfl

/-- Characterization of `ArakelovPlace.LiesOver` via `comap`. -/
@[simp]
theorem liesOver_iff (w : ArakelovPlace L) (v : ArakelovPlace K) :
    w.LiesOver K v ↔ comap K w = v := Iff.rfl

/-- Lying over for two nonarchimedean places. -/
theorem liesOver_nonarch_nonarch (w : IsDedekindDomain.HeightOneSpectrum (𝓞 L))
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    (nonarch w).LiesOver K (nonarch v) ↔ w.under (𝓞 K) = v := by simp [LiesOver]

/-- Lying over for two archimedean places. -/
theorem liesOver_arch_arch (w : NumberField.InfinitePlace L)
    (v : NumberField.InfinitePlace K) :
    (arch w).LiesOver K (arch v) ↔ w.comap (algebraMap K L) = v := by simp [LiesOver]

/-- A nonarchimedean place never lies over an archimedean place. -/
theorem not_liesOver_nonarch_arch (w : IsDedekindDomain.HeightOneSpectrum (𝓞 L))
    (v : NumberField.InfinitePlace K) :
    ¬ (nonarch w).LiesOver K (arch v) := by simp [LiesOver]

/-- An archimedean place never lies over a nonarchimedean place. -/
theorem not_liesOver_arch_nonarch (w : NumberField.InfinitePlace L)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    ¬ (arch w).LiesOver K (nonarch v) := by simp [LiesOver]

/-- The ramification weight of an Arakelov place `w` of `L` over `K`: `e(w / v)` for a finite
place, and `2` (resp. `1`) for a ramified (resp. unramified) infinite place. -/
@[expose] noncomputable def ramificationWeight : ArakelovPlace L → ℕ
  | Sum.inl w => Ideal.ramificationIdx w.asIdeal (𝓞 K)
  | Sum.inr w =>
      @ite ℕ ((w.comap (algebraMap K L)).IsReal ∧ w.IsComplex) (Classical.propDecidable _) 2 1

/-- Definitional unfolding of `ArakelovPlace.ramificationWeight`. -/
theorem ramificationWeight_def (w : ArakelovPlace L) :
    ramificationWeight K w =
      match w with
      | Sum.inl u => Ideal.ramificationIdx u.asIdeal (𝓞 K)
      | Sum.inr u =>
          @ite ℕ ((u.comap (algebraMap K L)).IsReal ∧ u.IsComplex)
            (Classical.propDecidable _) 2 1 :=
  rfl

/-- Ramification weight at a nonarchimedean place. -/
@[simp]
theorem ramificationWeight_nonarch (w : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) :
    ramificationWeight K (nonarch w) = Ideal.ramificationIdx w.asIdeal (𝓞 K) :=
  rfl

/-- Ramification weight at an archimedean place. -/
@[simp]
theorem ramificationWeight_arch (w : NumberField.InfinitePlace L)
    [Decidable ((w.comap (algebraMap K L)).IsReal ∧ w.IsComplex)] :
    ramificationWeight K (arch w) =
      if (w.comap (algebraMap K L)).IsReal ∧ w.IsComplex then 2 else 1 := by
  simp only [ramificationWeight]
  congr 1

/-- The local degree `[L_w : K_v]` of an Arakelov place `w` of `L` over `K`: `e(w / v) * f(w / v)`
for a finite place, and `2` (resp. `1`) for a ramified (resp. unramified) infinite place. -/
@[expose] noncomputable def localDegree : ArakelovPlace L → ℕ
  | Sum.inl w => Ideal.ramificationIdx w.asIdeal (𝓞 K) * Ideal.inertiaDeg w.asIdeal (𝓞 K)
  | Sum.inr w =>
      @ite ℕ ((w.comap (algebraMap K L)).IsReal ∧ w.IsComplex) (Classical.propDecidable _) 2 1

/-- Definitional unfolding of `ArakelovPlace.localDegree`. -/
theorem localDegree_def (w : ArakelovPlace L) :
    localDegree K w =
      match w with
      | Sum.inl u => Ideal.ramificationIdx u.asIdeal (𝓞 K) * Ideal.inertiaDeg u.asIdeal (𝓞 K)
      | Sum.inr u =>
          @ite ℕ ((u.comap (algebraMap K L)).IsReal ∧ u.IsComplex)
            (Classical.propDecidable _) 2 1 :=
  rfl

/-- Local degree at a nonarchimedean place. -/
@[simp]
theorem localDegree_nonarch (w : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) :
    localDegree K (nonarch w) =
      Ideal.ramificationIdx w.asIdeal (𝓞 K) * Ideal.inertiaDeg w.asIdeal (𝓞 K) :=
  rfl

/-- Local degree at an archimedean place. -/
@[simp]
theorem localDegree_arch (w : NumberField.InfinitePlace L)
    [Decidable ((w.comap (algebraMap K L)).IsReal ∧ w.IsComplex)] :
    localDegree K (arch w) =
      if (w.comap (algebraMap K L)).IsReal ∧ w.IsComplex then 2 else 1 := by
  simp only [localDegree]
  congr 1

end Extension

section NumberFieldExtension

variable (K : Type*) {L : Type*} [Field K] [Field L]
  [NumberField K] [NumberField L] [Algebra K L]

private noncomputable def nonarchLiesOverEquiv
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    {w : ArakelovPlace L // w.LiesOver K (nonarch p)} ≃ p.asIdeal.primesOver (𝓞 L) where
  toFun := fun
    | ⟨Sum.inl q, hq⟩ =>
      ⟨q.asIdeal, q.isPrime,
        (IsDedekindDomain.HeightOneSpectrum.under_eq_iff_liesOver).1 (by simpa using hq)⟩
    | ⟨Sum.inr u, hu⟩ => False.elim ((not_liesOver_arch_nonarch K u p) hu)
  invFun := fun Q ↦
    have hQ_ne_bot : Q.1 ≠ ⊥ := fun hbot ↦ by
      have h_under : p.asIdeal = (⊥ : Ideal (𝓞 L)).under (𝓞 K) := hbot ▸ Q.2.2.over
      rw [Ideal.under_bot] at h_under
      exact p.ne_bot h_under
    ⟨nonarch ⟨Q.1, Q.2.1, hQ_ne_bot⟩, (liesOver_nonarch_nonarch K ⟨Q.1, Q.2.1, hQ_ne_bot⟩ p).2
      ((IsDedekindDomain.HeightOneSpectrum.under_eq_iff_liesOver).2 Q.2.2)⟩
  left_inv := fun
    | ⟨Sum.inl _, _⟩ => rfl
    | ⟨Sum.inr u, hu⟩ => False.elim ((not_liesOver_arch_nonarch K u p) hu)
  right_inv := fun _ ↦ rfl

omit [NumberField K] [NumberField L] in
private theorem infinitePlace_liesOver_iff_comap_eq
    (w : NumberField.InfinitePlace L) (u : NumberField.InfinitePlace K) :
    w.LiesOver u ↔ w.comap (algebraMap K L) = u :=
  ⟨fun _ ↦ NumberField.InfinitePlace.LiesOver.comap_eq w u,
    fun h ↦ ⟨AbsoluteValue.ext fun x ↦ congrArg (fun v : NumberField.InfinitePlace K ↦ v x) h⟩⟩

private noncomputable def archLiesOverEquiv (u : NumberField.InfinitePlace K) :
    {w : ArakelovPlace L // w.LiesOver K (arch u)} ≃
      NumberField.InfinitePlace.placesOver L u where
  toFun := fun
    | ⟨Sum.inl q, hq⟩ => False.elim ((not_liesOver_nonarch_arch K q u) hq)
    | ⟨Sum.inr w, hw⟩ => ⟨w, (infinitePlace_liesOver_iff_comap_eq K w u).2 (by simpa using hw)⟩
  invFun := fun w ↦
    ⟨arch w.1, (liesOver_arch_arch K w.1 u).2
      ((infinitePlace_liesOver_iff_comap_eq K w.1 u).1 w.2)⟩
  left_inv := fun
    | ⟨Sum.inl q, hq⟩ => False.elim ((not_liesOver_nonarch_arch K q u) hq)
    | ⟨Sum.inr _, _⟩ => rfl
  right_inv := fun _ ↦ rfl

private theorem finite_set_liesOver (v : ArakelovPlace K) :
    {w : ArakelovPlace L | w.LiesOver K v}.Finite := by
  refine Set.finite_coe_iff.mp ?_
  cases v with
  | inl p => exact Finite.of_equiv _ (nonarchLiesOverEquiv K p).symm
  | inr u => exact Finite.of_equiv _ (archLiesOverEquiv K u).symm

variable (L) in
/-- The finite set of Arakelov places of `L` lying over an Arakelov place `v` of `K`. -/
noncomputable def placesOverFinset (v : ArakelovPlace K) : Finset (ArakelovPlace L) :=
  (finite_set_liesOver K v).toFinset

/-- Definitional unfolding of `ArakelovPlace.placesOverFinset`. -/
theorem placesOverFinset_def (v : ArakelovPlace K) :
    (placesOverFinset K L v : Set (ArakelovPlace L)) = {w : ArakelovPlace L | w.LiesOver K v} :=
  Set.Finite.coe_toFinset (finite_set_liesOver K v)

/-- Membership in `ArakelovPlace.placesOverFinset K L v`. -/
@[simp]
theorem mem_placesOverFinset {v : ArakelovPlace K} {w : ArakelovPlace L} :
    w ∈ placesOverFinset K L v ↔ w.LiesOver K v :=
  Set.Finite.mem_toFinset (finite_set_liesOver K v)

private theorem sum_localDegree_nonarch (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    ∑ w ∈ placesOverFinset K L (nonarch p), localDegree K w = Module.finrank K L := by
  have h_eq : ∑ w ∈ placesOverFinset K L (nonarch p), localDegree K w =
      ∑ Q : p.asIdeal.primesOver (𝓞 L),
        Q.1.ramificationIdx (𝓞 K) * Q.1.inertiaDeg (𝓞 K) := by
    rw [← Finset.sum_coe_sort (placesOverFinset K L (nonarch p))]
    let e1 : placesOverFinset K L (nonarch p) ≃
        {w : ArakelovPlace L // w.LiesOver K (nonarch p)} :=
      Equiv.subtypeEquivRight (fun _ ↦ mem_placesOverFinset K)
    refine Fintype.sum_equiv (e1.trans (nonarchLiesOverEquiv K p)) _ _ fun x ↦ ?_
    rcases x with ⟨q | u, hq⟩
    · rfl
    · exfalso; simp at hq
  rw [h_eq]
  exact Ideal.sum_ramification_inertia_of_isIntegralClosure (𝓞 K) K L (𝓞 L) p.asIdeal

private theorem sum_localDegree_arch (u : NumberField.InfinitePlace K) :
    ∑ w ∈ placesOverFinset K L (arch u), localDegree K w = Module.finrank K L := by
  classical
  let S_unram := (NumberField.InfinitePlace.unramifiedPlacesOver L u).toFinset
  let S_ram := (NumberField.InfinitePlace.ramifiedPlacesOver L u).toFinset
  let S_all := (NumberField.InfinitePlace.placesOver L u).toFinset
  have h_eq : ∑ w ∈ placesOverFinset K L (arch u), localDegree K w =
      ∑ w ∈ S_all, if w.IsRamified K then 2 else 1 := by
    rw [← Finset.sum_coe_sort (placesOverFinset K L (arch u)), ← Finset.sum_coe_sort S_all]
    let e1 : placesOverFinset K L (arch u) ≃
        {w : ArakelovPlace L // w.LiesOver K (arch u)} :=
      Equiv.subtypeEquivRight (fun _ ↦ mem_placesOverFinset K)
    let e2 : NumberField.InfinitePlace.placesOver L u ≃ S_all :=
      (Equiv.subtypeEquivRight (fun _ ↦ Set.mem_toFinset)).symm
    refine Fintype.sum_equiv ((e1.trans (archLiesOverEquiv K u)).trans e2) _ _ fun x ↦ ?_
    rcases x with ⟨q | w, hw⟩
    · exfalso; simp at hw
    · simp only [Equiv.trans_apply, archLiesOverEquiv, Equiv.coe_fn_mk,
        localDegree_arch, NumberField.InfinitePlace.isRamified_iff]
      exact ite_congr (propext and_comm) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have h_disj : Disjoint S_unram S_ram := Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
    simp only [S_unram, S_ram, Set.mem_toFinset] at hw1 hw2
    exact Set.disjoint_left.mp
      (NumberField.InfinitePlace.disjoint_ramifiedPlacesOver_unramifiedPlacesOver L u) hw2 hw1
  have h_union : S_unram ∪ S_ram = S_all := by
    ext w
    simp only [S_unram, S_ram, S_all, Finset.mem_union, Set.mem_toFinset]
    rw [or_comm, ← Set.mem_union,
      NumberField.InfinitePlace.union_ramifiedPlacesOver_unramifiedPlacesOver L u]
  have h1 : (∑ w ∈ S_unram, if w.IsRamified K then 2 else 1) = S_unram.card := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun w hw ↦ by
      simp only [S_unram, Set.mem_toFinset] at hw; simp [hw.2]
  have h2 : (∑ w ∈ S_ram, if w.IsRamified K then 2 else 1) = 2 * S_ram.card := by
    rw [Finset.card_eq_sum_ones, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w hw ↦ by
      simp only [S_ram, Set.mem_toFinset] at hw; simp [hw.2]
  have h_unram_eq : S_unram.card = (NumberField.InfinitePlace.unramifiedPlacesOver L u).ncard := by
    rw [← Set.ncard_coe_finset S_unram]; congr 1; ext w; simp [S_unram]
  have h_ram_eq : S_ram.card = (NumberField.InfinitePlace.ramifiedPlacesOver L u).ncard := by
    rw [← Set.ncard_coe_finset S_ram]; congr 1; ext w; simp [S_ram]
  rw [h_eq, ← h_union, Finset.sum_union h_disj, h1, h2, h_unram_eq, h_ram_eq]
  exact NumberField.InfinitePlace.unramifiedPlacesOver_ncard_add_eq_finrank L u

/-- **Fundamental local degree identity**: for every Arakelov place `v` of `K`, the sum of
the local degrees `[L_w : K_v]` over all Arakelov places `w` of `L` lying over `v` equals
`[L : K]`. -/
theorem sum_localDegree_eq_finrank (v : ArakelovPlace K) :
    ∑ w ∈ placesOverFinset K L v, localDegree K w = Module.finrank K L := by
  cases v with
  | inl p => exact sum_localDegree_nonarch K p
  | inr u => exact sum_localDegree_arch K u

end NumberFieldExtension

end ArakelovPlace

/-! ### 4. Arakelov `ℝ`-arithmetic divisors (`NumberField.ArithmeticDivisor`) -/

/-- An Arakelov `ℝ`-arithmetic divisor on a number field `K` is a finitely supported formal
`ℝ`-linear combination of Arakelov places of `K`. -/
abbrev ArithmeticDivisor (K : Type*) [Field K] :=
  ArakelovPlace K →₀ ℝ

namespace ArithmeticDivisor

section Degree

variable {K : Type*} [Field K] [NumberField K]

/-- The local Arakelov weight of a place `v` of `K`: `Real.log (w.asIdeal.absNorm : ℝ)` at a
nonarchimedean place `w`, and `1` at an archimedean place. -/
@[expose] noncomputable def placeWeight (v : ArakelovPlace K) : ℝ :=
  match v with
  | Sum.inl w => Real.log (w.asIdeal.absNorm : ℝ)
  | Sum.inr _ => 1

/-- Definitional unfolding of `ArithmeticDivisor.placeWeight`. -/
theorem placeWeight_def (v : ArakelovPlace K) :
    placeWeight v =
      match v with
      | Sum.inl w => Real.log (w.asIdeal.absNorm : ℝ)
      | Sum.inr _ => 1 :=
  rfl

/-- Local Arakelov weight at a nonarchimedean place. -/
@[simp]
theorem placeWeight_nonarch (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    placeWeight (ArakelovPlace.nonarch w) = Real.log (w.asIdeal.absNorm : ℝ) := rfl

/-- Local Arakelov weight at an archimedean place. -/
@[simp]
theorem placeWeight_arch (w : NumberField.InfinitePlace K) :
    placeWeight (ArakelovPlace.arch w) = 1 := rfl

/-- The Arakelov degree of an arithmetic divisor `a` on `K`. -/
@[expose] noncomputable def deg (a : ArithmeticDivisor K) : ℝ :=
  a.sum (fun v c ↦ c * placeWeight v)

/-- Definitional unfolding of `ArithmeticDivisor.deg`. -/
theorem deg_def (a : ArithmeticDivisor K) :
    deg a = a.sum (fun v c ↦ c * placeWeight v) := rfl

/-- Arakelov degree of the zero divisor is `0`. -/
@[simp]
theorem deg_zero : deg (0 : ArithmeticDivisor K) = 0 := by simp [deg]

/-- Arakelov degree is additive. -/
@[simp]
theorem deg_add (a b : ArithmeticDivisor K) : deg (a + b) = deg a + deg b := by
  simp only [deg]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

/-- Arakelov degree is `ℝ`-homogeneous. -/
@[simp]
theorem deg_smul (r : ℝ) (a : ArithmeticDivisor K) : deg (r • a) = r * deg a := by
  simp only [deg]
  rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _), Finsupp.mul_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by ring

private theorem deg_sum {ι : Type*} (s : Finset ι) (f : ι → ArithmeticDivisor K) :
    deg (∑ i ∈ s, f i) = ∑ i ∈ s, deg (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

/-- Arakelov degree of a single place divisor. -/
theorem deg_single (v : ArakelovPlace K) (c : ℝ) :
    deg (Finsupp.single v c) = c * placeWeight v := by
  rw [deg, Finsupp.sum_single_index (h := fun v c ↦ c * placeWeight v) (zero_mul _)]

/-- Arakelov degree of a single nonarchimedean place divisor. -/
@[simp]
theorem deg_single_nonarch (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (c : ℝ) :
    deg (Finsupp.single (ArakelovPlace.nonarch w) c) = c * Real.log (w.asIdeal.absNorm : ℝ) := by
  rw [deg_single, placeWeight_nonarch]

/-- Arakelov degree of a single archimedean place divisor. -/
@[simp]
theorem deg_single_arch (w : NumberField.InfinitePlace K) (c : ℝ) :
    deg (Finsupp.single (ArakelovPlace.arch w) c) = c := by
  rw [deg_single, placeWeight_arch, mul_one]

variable (K) in
/-- The Arakelov degree as an `ℝ`-linear map `ArithmeticDivisor K →ₗ[ℝ] ℝ`. -/
@[expose] noncomputable def degLinearMap : ArithmeticDivisor K →ₗ[ℝ] ℝ where
  toFun := deg
  map_add' := deg_add
  map_smul' r a := by simp

/-- Evaluation of `ArithmeticDivisor.degLinearMap`. -/
@[simp]
theorem degLinearMap_apply (a : ArithmeticDivisor K) : degLinearMap K a = deg a := rfl

/-- The normalized Arakelov degree of an arithmetic divisor `a` on `K`, defined as
`a.deg / [K : ℚ]`. -/
@[expose] noncomputable def normalizedDeg (a : ArithmeticDivisor K) : ℝ :=
  deg a / (Module.finrank ℚ K : ℝ)

/-- Definitional unfolding of `ArithmeticDivisor.normalizedDeg`. -/
theorem normalizedDeg_def (a : ArithmeticDivisor K) :
    normalizedDeg a = deg a / (Module.finrank ℚ K : ℝ) := rfl

/-- Normalized Arakelov degree of the zero divisor is `0`. -/
@[simp]
theorem normalizedDeg_zero : normalizedDeg (0 : ArithmeticDivisor K) = 0 := by simp [normalizedDeg]

/-- Normalized Arakelov degree is additive. -/
@[simp]
theorem normalizedDeg_add (a b : ArithmeticDivisor K) :
    normalizedDeg (a + b) = normalizedDeg a + normalizedDeg b := by simp [normalizedDeg, add_div]

/-- Normalized Arakelov degree is `ℝ`-homogeneous. -/
@[simp]
theorem normalizedDeg_smul (r : ℝ) (a : ArithmeticDivisor K) :
    normalizedDeg (r • a) = r * normalizedDeg a := by simp [normalizedDeg, mul_div_assoc]

variable (K) in
/-- The normalized Arakelov degree as an `ℝ`-linear map `ArithmeticDivisor K →ₗ[ℝ] ℝ`. -/
@[expose] noncomputable def normalizedDegLinearMap : ArithmeticDivisor K →ₗ[ℝ] ℝ where
  toFun := normalizedDeg
  map_add' := normalizedDeg_add
  map_smul' r a := by simp

/-- Evaluation of `ArithmeticDivisor.normalizedDegLinearMap`. -/
@[simp]
theorem normalizedDegLinearMap_apply (a : ArithmeticDivisor K) :
    normalizedDegLinearMap K a = normalizedDeg a := rfl

/-- Over `ℚ`, the normalized Arakelov degree agrees with the unnormalized Arakelov degree. -/
@[simp]
theorem normalizedDeg_rat (a : ArithmeticDivisor ℚ) : normalizedDeg a = deg a := by
  simp [normalizedDeg]

end Degree

section Pullback

variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

/-- Pullback of an arithmetic divisor along a finite extension of number fields `K → L`,
sending `Finsupp.single v 1` to the sum over `w` lying over `v` of
`Finsupp.single w (ramificationWeight K w : ℝ)`. -/
@[expose] noncomputable def pullback : ArithmeticDivisor K →ₗ[ℝ] ArithmeticDivisor L :=
  Finsupp.lsum ℝ fun v ↦
    LinearMap.toSpanSingleton ℝ (ArithmeticDivisor L)
      (∑ w ∈ ArakelovPlace.placesOverFinset K L v,
        Finsupp.single w (ArakelovPlace.ramificationWeight K w : ℝ))

/-- Definitional unfolding of `ArithmeticDivisor.pullback`. -/
theorem pullback_def (a : ArithmeticDivisor K) :
    pullback K L a =
      a.sum fun v c ↦
        c • ∑ w ∈ ArakelovPlace.placesOverFinset K L v,
          Finsupp.single w (ArakelovPlace.ramificationWeight K w : ℝ) := by
  simp only [pullback, Finsupp.lsum_apply]
  rfl

/-- Pullback of a single place divisor. -/
@[simp]
theorem pullback_single (v : ArakelovPlace K) (c : ℝ) :
    pullback K L (Finsupp.single v c) =
      c • ∑ w ∈ ArakelovPlace.placesOverFinset K L v,
        Finsupp.single w (ArakelovPlace.ramificationWeight K w : ℝ) := by simp [pullback]

private theorem ramificationWeight_mul_placeWeight_of_liesOver
    {v : ArakelovPlace K} {w : ArakelovPlace L} (hw : w.LiesOver K v) :
    (ArakelovPlace.ramificationWeight K w : ℝ) * placeWeight w =
      (ArakelovPlace.localDegree K w : ℝ) * placeWeight v := by
  cases w with
  | inl q =>
    cases v with
    | inl p =>
      have : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
      have : q.asIdeal.LiesOver p.asIdeal :=
        (IsDedekindDomain.HeightOneSpectrum.under_eq_iff_liesOver).1
          ((ArakelovPlace.liesOver_nonarch_nonarch K q p).1 hw)
      have : Infinite (𝓞 K) := Module.Free.infinite ℤ (𝓞 K)
      have : Infinite (𝓞 L) := Module.Free.infinite ℤ (𝓞 L)
      have h_norm := Ideal.absNorm_pow_inertiaDeg p.asIdeal q.asIdeal
      simp only [ArakelovPlace.ramificationWeight_nonarch, placeWeight_nonarch,
        ArakelovPlace.localDegree_nonarch, Nat.cast_mul]
      rw [← h_norm, Nat.cast_pow, Real.log_pow]; ring
    | inr u => exact False.elim ((ArakelovPlace.not_liesOver_nonarch_arch K q u) hw)
  | inr w' =>
    cases v with
    | inl p => exact False.elim ((ArakelovPlace.not_liesOver_arch_nonarch K w' p) hw)
    | inr u =>
      classical
      simp only [ArakelovPlace.ramificationWeight_arch, placeWeight_arch,
        ArakelovPlace.localDegree_arch, mul_one]

/-- **Degree scaling under pullback**: pulling back an arithmetic divisor along a finite
extension `K → L` multiplies its Arakelov degree by `[L : K]`. -/
@[simp]
theorem deg_pullback (a : ArithmeticDivisor K) :
    deg (pullback K L a) = (Module.finrank K L : ℝ) * deg a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb, mul_add]
  | single v c =>
    rw [pullback_single, deg_smul, deg_sum, deg_single]
    have h_sum : (∑ w ∈ ArakelovPlace.placesOverFinset K L v,
        deg (Finsupp.single w (ArakelovPlace.ramificationWeight K w : ℝ))) =
        (Module.finrank K L : ℝ) * placeWeight v := by
      calc (∑ w ∈ ArakelovPlace.placesOverFinset K L v,
            deg (Finsupp.single w (ArakelovPlace.ramificationWeight K w : ℝ)))
          = ∑ w ∈ ArakelovPlace.placesOverFinset K L v,
              (ArakelovPlace.ramificationWeight K w : ℝ) * placeWeight w :=
            Finset.sum_congr rfl fun w _ ↦ deg_single w _
        _ = ∑ w ∈ ArakelovPlace.placesOverFinset K L v,
              (ArakelovPlace.localDegree K w : ℝ) * placeWeight v :=
            Finset.sum_congr rfl fun w hw ↦ ramificationWeight_mul_placeWeight_of_liesOver K L
              ((ArakelovPlace.mem_placesOverFinset K).1 hw)
        _ = (∑ w ∈ ArakelovPlace.placesOverFinset K L v,
              (ArakelovPlace.localDegree K w : ℝ)) * placeWeight v := (Finset.sum_mul _ _ _).symm
        _ = (Module.finrank K L : ℝ) * placeWeight v := by
            congr 1; exact_mod_cast ArakelovPlace.sum_localDegree_eq_finrank K v
    rw [h_sum]; ring

/-- **Invariance of normalized degree under pullback**: pulling back an arithmetic divisor along
a finite extension `K → L` preserves its normalized Arakelov degree. -/
@[simp]
theorem normalizedDeg_pullback (a : ArithmeticDivisor K) :
    normalizedDeg (pullback K L a) = normalizedDeg a := by
  rw [normalizedDeg_def, normalizedDeg_def, deg_pullback]
  have h_tower := Module.finrank_mul_finrank ℚ K L
  have h_pos : (Module.finrank K L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [← h_tower, Nat.cast_mul, mul_comm (Module.finrank K L : ℝ) (deg a),
    mul_div_mul_right _ _ h_pos]

end Pullback

end ArithmeticDivisor

/-! ### 5. Concrete zero-axiom witnesses over `ℚ` -/

section Witnesses

/-- Positive witness: the Arakelov degree of the `2`-adic prime divisor over `ℚ` is `log 2`. -/
theorem deg_ratFinitePlace_two :
    ArithmeticDivisor.deg
      (Finsupp.single (ArakelovPlace.nonarch (@ratFinitePlace 2 ⟨Nat.prime_two⟩)) (1 : ℝ)) =
      Real.log 2 := by simp

/-- Positive witness: the Arakelov degree of `3` times the archimedean place of `ℚ` is `3`. -/
theorem deg_ratInfinitePlace_three :
    ArithmeticDivisor.deg
      (Finsupp.single (ArakelovPlace.arch ratInfinitePlace) (3 : ℝ)) = 3 := by simp

/-- Positive witness: the `2`-adic place of `ℚ` is nonarchimedean. -/
theorem isNonarch_ratFinitePlace_two :
    (ArakelovPlace.nonarch (@ratFinitePlace 2 ⟨Nat.prime_two⟩)).IsNonarch := by simp

/-- Negative witness: the archimedean place of `ℚ` is not nonarchimedean. -/
theorem not_isNonarch_ratInfinitePlace :
    ¬ (ArakelovPlace.arch ratInfinitePlace).IsNonarch := by simp

/-- Positive witness: the archimedean place of `ℚ` is archimedean. -/
theorem isArch_ratInfinitePlace :
    (ArakelovPlace.arch ratInfinitePlace).IsArch := by simp

/-- Negative witness: the `2`-adic place of `ℚ` is not archimedean. -/
theorem not_isArch_ratFinitePlace_two :
    ¬ (ArakelovPlace.nonarch (@ratFinitePlace 2 ⟨Nat.prime_two⟩)).IsArch := by simp

/-- Distinctness witness: the `2`-adic and `3`-adic places of `ℚ` are distinct. -/
theorem ratFinitePlace_two_ne_three :
    @ratFinitePlace 2 ⟨Nat.prime_two⟩ ≠ @ratFinitePlace 3 ⟨Nat.prime_three⟩ := by
  intro h
  have h_norm := congrArg (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) ↦ v.asIdeal.absNorm) h
  simp at h_norm

end Witnesses

end NumberField
