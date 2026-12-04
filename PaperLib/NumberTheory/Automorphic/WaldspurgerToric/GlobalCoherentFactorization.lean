module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import TauCeti.Algebra.Quaternion.SplittingCriterion
public import TauCeti.Data.ZMod.IntUnitsPower
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Hilbert.Invariant
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Hilbert.Reciprocity
public import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic
public import TauCeti.NumberTheory.LocalField.QuadraticForm.PadicTwo
public import TauCeti.NumberTheory.QuadraticForm.Global.ArchimedeanSymbol
public import TauCeti.NumberTheory.QuadraticForm.Global.CohomologicalSymbol
public import TauCeti.NumberTheory.QuadraticForm.Global.HilbertSymbol

/-!
# Global Coherent vs Incoherent Factorization of Saito–Tunnell & Waldspurger Formulas

Global local-to-global synthesis for Gross–Prasad optimal torus embeddings, the Saito–Tunnell
quaternion dichotomy, and Waldspurger's central $L$-value formula over number fields and arbitrary
adelic place index sets:

1. **Number-Field Hilbert Reciprocity, Multiplicative Hasse Signs, & Ramification Parity**:
   Starting from `TauCeti.ClassFieldTheory.hilbertProductFormula` over any number field `K` and
   `a, b ∈ Kˣ`, we transport `ZMod 2`-valued local cohomological Hilbert invariants along
   `zmodTwoToSign : ZMod 2 →+ Additive ℤˣ` (`0 ↦ 1`, `1 ↦ -1`) to multiplicative local Hasse signs
   `finiteHasseSign` and `infiniteHasseSign`, link them to local quaternion algebra splitting and
   division criteria, prove `hilbertHasseSignProduct` and `hilbertHasseSignFinprod`, deduce even
   ramification cardinality `hilbertRamifiedParity`, and prove `coherentQuaternionObstruction`.
2. **Global Saito–Tunnell Root Numbers, Automorphic `-1` Reciprocity, & Central Vanishing**:
   `SaitoTunnellFactorization` (and unbundled `saitoTunnellTargetHasse`, `globalRootNumberOf`)
   relates cofinite local root numbers `ε_v ∈ ℤˣ` and central-character evaluations `χ_v(-1) ∈ ℤˣ`
   satisfying `∏ᶠ v, χ_v(-1) = 1`, proving cofinite support of `targetHasse v = χ_v(-1) * ε_v`,
   `∏ᶠ v, targetHasse v = globalRootNumber`, the coherent vs incoherent dichotomy, and self-dual
   central $L$-value vanishing when `globalRootNumber = -1`.
3. **Restricted Tensor (`finprod`) Eulerian Factorization & Waldspurger Positivity/Nonvanishing**:
   `EulerToricFactorization` and `RealEulerToricFactorization` model raw local toric integrals
   `I_raw`, nonvanishing unramified Euler ratios `R_v`, and normalized local integrals
   `I_norm = I_raw / R_v` equal to `1` cofinitely, proving `S`-enlargement invariance, the
   partial-to-completed Eulerian identity, critical-center nonnegativity `0 ≤ L_half`, and
   `(periodNormSq ≠ 0) ↔ (L_half ≠ 0 ∧ ∀ v, I_norm v ≠ 0)`.
4. **Concrete Arithmetic Witnesses over `ℚ` & Sharpness Counterexamples**:
   Explicit evaluation of `ℍ[ℚ, -1, -1]` (ramified at `{2, ∞}`, count `2`) and `ℍ[ℚ, 1, -1]`
   (split everywhere, count `0`), a coherent global Waldspurger witness on `ℕ` with bad set
   `{0, 1}` and positive central value, an incoherent Gross–Zagier sign profile on `ℚ` (`-1` at
   `∞` only) realized by no `a, b ∈ ℚˣ`, and a coherent (`globalRootNumber = +1`, `L_half > 0`)
   two-place mismatch obstruction where `I_norm v₁ = 0` forces `periodNormSq = 0`.

## Main declarations

- `Automorphic.GlobalEpsilon.zmodTwoToSign`, `Automorphic.GlobalEpsilon.zmodTwoSign`,
  `Automorphic.GlobalEpsilon.finiteHasseSign`, `Automorphic.GlobalEpsilon.infiniteHasseSign`,
  `Automorphic.GlobalEpsilon.placeHasseSign`, `Automorphic.GlobalEpsilon.ramifiedPlaceCard`
- `Automorphic.GlobalEpsilon.hilbertHasseSignProduct`,
  `Automorphic.GlobalEpsilon.hilbertHasseSignFinprod`,
  `Automorphic.GlobalEpsilon.hilbertRamifiedParity`,
  `Automorphic.GlobalEpsilon.coherentQuaternionObstruction`
- `Automorphic.GlobalEpsilon.saitoTunnellTargetHasse`,
  `Automorphic.GlobalEpsilon.globalRootNumberOf`,
  `Automorphic.GlobalEpsilon.SaitoTunnellFactorization`,
  `Automorphic.GlobalEpsilon.SaitoTunnellFactorization.finprod_targetHasse_eq_globalRootNumber`,
  `Automorphic.GlobalEpsilon.SaitoTunnellFactorization.centralValue_eq_zero_of_isIncoherent`
- `Automorphic.GlobalEpsilon.EulerToricFactorization`,
  `Automorphic.GlobalEpsilon.EulerToricFactorization.partial_eq_completed_waldspurger`,
  `Automorphic.GlobalEpsilon.RealEulerToricFactorization`,
  `Automorphic.GlobalEpsilon.RealEulerToricFactorization.centralValue_nonneg`,
  `Automorphic.GlobalEpsilon.RealEulerToricFactorization.periodNormSq_ne_zero_iff`
- `Automorphic.GlobalEpsilon.ramifiedPlaceCard_rat_hamilton`,
  `Automorphic.GlobalEpsilon.ramifiedPlaceCard_rat_split`,
  `Automorphic.GlobalEpsilon.natCoherentWaldspurgerExample`,
  `Automorphic.GlobalEpsilon.ratIncoherentFactorization`,
  `Automorphic.GlobalEpsilon.natWrongQuaternionObstructionExample`
-/

@[expose] public noncomputable section

namespace Automorphic.GlobalEpsilon

open Filter Function Finset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open NumberField.InfinitePlace
open scoped Quaternion

/-! ### 1. Sign Homomorphism `ZMod 2 →+ Additive ℤˣ`, Parity Combinatorics, & `Sum` Products -/

section SignAndParity
/-- Canonical additive group homomorphism `ZMod 2 →+ Additive ℤˣ` (`0 ↦ 1`, `1 ↦ -1`). -/
def zmodTwoToSign : ZMod 2 →+ Additive ℤˣ where
  toFun x := Additive.ofMul (TauCeti.hilbertSign x)
  map_zero' := by rw [TauCeti.hilbertSign_zero, ofMul_one]
  map_add' x y := by rw [TauCeti.hilbertSign_add, ofMul_mul]
/-- Direct sign evaluation `ZMod 2 → ℤˣ` underlying `zmodTwoToSign`, sending `0 ↦ 1, 1 ↦ -1`. -/
def zmodTwoSign (x : ZMod 2) : ℤˣ := Additive.toMul (zmodTwoToSign x)
/-- Unfolding identity relating `zmodTwoSign` to `zmodTwoToSign`. -/
@[simp] theorem toMul_zmodTwoToSign (x : ZMod 2) :
    Additive.toMul (zmodTwoToSign x) = zmodTwoSign x := rfl
/-- Agreement between `zmodTwoSign` and `TauCeti.hilbertSign` on `ZMod 2`. -/
theorem zmodTwoSign_eq_hilbertSign (x : ZMod 2) : zmodTwoSign x = TauCeti.hilbertSign x := rfl
/-- The trivial mod-`2` invariant `0` maps to `+1 ∈ ℤˣ`. -/
@[simp] theorem zmodTwoSign_zero : zmodTwoSign 0 = 1 := TauCeti.hilbertSign_zero
/-- The nontrivial mod-`2` invariant `1` maps to `-1 ∈ ℤˣ`. -/
@[simp] theorem zmodTwoSign_one : zmodTwoSign 1 = -1 := TauCeti.hilbertSign_one
/-- `zmodTwoSign` converts addition in `ZMod 2` into multiplication in `ℤˣ`. -/
theorem zmodTwoSign_add (x y : ZMod 2) :
    zmodTwoSign (x + y) = zmodTwoSign x * zmodTwoSign y := TauCeti.hilbertSign_add x y
/-- `zmodTwoSign` converts any finite sum in `ZMod 2` into the corresponding product in `ℤˣ`. -/
theorem zmodTwoSign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    zmodTwoSign (∑ i ∈ s, f i) = ∏ i ∈ s, zmodTwoSign (f i) := TauCeti.hilbertSign_sum s f
/-- `zmodTwoSign x = 1` holds if and only if `x = 0`. -/
@[simp] theorem zmodTwoSign_eq_one_iff (x : ZMod 2) : zmodTwoSign x = 1 ↔ x = 0 :=
  TauCeti.hilbertSign_eq_one_iff x
/-- `zmodTwoSign x = -1` holds if and only if `x = 1`. -/
@[simp] theorem zmodTwoSign_eq_neg_one_iff (x : ZMod 2) : zmodTwoSign x = -1 ↔ x = 1 := by
  rcases (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) x with rfl | rfl
  · rw [zmodTwoSign_zero]
    decide
  · rw [zmodTwoSign_one]
    decide
/-- Injectivity of the sign dictionary `zmodTwoSign : ZMod 2 → ℤˣ`. -/
theorem zmodTwoSign_injective : Function.Injective zmodTwoSign := by
  intro x y h
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x with rfl | rfl
  · rw [zmodTwoSign_zero] at h
    exact ((zmodTwoSign_eq_one_iff y).mp h.symm).symm
  · rw [zmodTwoSign_one] at h
    exact ((zmodTwoSign_eq_neg_one_iff y).mp h.symm).symm
/-- Bijectivity of the sign dictionary `zmodTwoSign : ZMod 2 → ℤˣ`. -/
theorem zmodTwoSign_bijective : Function.Bijective zmodTwoSign := by
  refine ⟨zmodTwoSign_injective, fun u ↦ ?_⟩
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨0, zmodTwoSign_zero⟩
  · exact ⟨1, zmodTwoSign_one⟩
/-- For any natural number `n`, `(-1 : ℤˣ) ^ n = 1` if and only if `n` is even. -/
theorem neg_one_intUnits_pow_eq_one_iff_even (n : ℕ) : (-1 : ℤˣ) ^ n = 1 ↔ Even n := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, pow_mul]
    have hsq : (-1 : ℤˣ) ^ 2 = 1 := by decide
    rw [hsq, one_pow]
    exact iff_of_true rfl ⟨k, by ring⟩
  · have hnoteven : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
    rw [pow_add, pow_mul, pow_one]
    have hsq : (-1 : ℤˣ) ^ 2 = 1 := by decide
    rw [hsq, one_pow, one_mul]
    exact iff_of_false (by decide) hnoteven
/-- For any natural number `n`, `(-1 : ℤˣ) ^ n = -1` if and only if `n` is odd. -/
theorem neg_one_intUnits_pow_eq_neg_one_iff_odd (n : ℕ) : (-1 : ℤˣ) ^ n = -1 ↔ Odd n := by
  rw [← Nat.not_even_iff_odd, ← neg_one_intUnits_pow_eq_one_iff_even]
  rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ n) with h | h
  · rw [h]
    decide
  · rw [h]
    decide
/-- Every finite product in `ℤˣ = {±1}` equals `(-1)` raised to the number of `-1` factors. -/
theorem prod_intUnits_eq_neg_one_pow_card {ι : Type*} (s : Finset ι) (f : ι → ℤˣ) :
    ∏ i ∈ s, f i = (-1 : ℤˣ) ^ (s.filter fun i ↦ f i = -1).card := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.prod_empty, Finset.filter_empty, Finset.card_empty, pow_zero]
  | cons a s ha ih =>
    rw [Finset.prod_cons, ih, Finset.filter_cons]
    rcases Int.units_eq_one_or (f a) with hfa | hfa
    · have hne : f a ≠ -1 := by
        rw [hfa]
        decide
      rw [ite_eq_right hne, hfa, one_mul]
    · rw [ite_eq_left hfa, hfa, Finset.card_cons, pow_succ']
/-- Restricted infinite product over `α ⊕ β` factors when both components have finite support. -/
theorem finprod_sum_elim {α β M : Type*} [CommMonoid M] {f : α → M} {g : β → M}
    (hf : HasFiniteMulSupport f) (hg : HasFiniteMulSupport g) :
    (∏ᶠ u : α ⊕ β, Sum.elim f g u) = (∏ᶠ a : α, f a) * (∏ᶠ b : β, g b) := by
  classical
  let S : Finset (α ⊕ β) := hf.toFinset.disjSum hg.toFinset
  have hsub : mulSupport (Sum.elim f g) ⊆ (S : Set (α ⊕ β)) := by
    intro u hu
    rw [Finset.mem_coe]
    rcases u with a | b
    · exact Finset.inl_mem_disjSum.mpr (hf.mem_toFinset.mpr hu)
    · exact Finset.inr_mem_disjSum.mpr (hg.mem_toFinset.mpr hu)
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub, Finset.prod_disjSum]
  dsimp only [Sum.elim_inl, Sum.elim_inr]
  rw [finprod_eq_prod f hf, finprod_eq_prod g hg]

end SignAndParity

/-! ### 2. Number-Field Hilbert Reciprocity, Ramification Parity, & Incoherent Obstruction -/

section NumberFieldHilbert

variable (K : Type) [Field K] [NumberField K]
/-- Multiplicative local Hasse invariant `∈ {±1}` of `ℍ[K, a, b]` at a finite place `v` of `K`. -/
def finiteHasseSign (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ) : ℤˣ :=
  Additive.toMul (zmodTwoToSign (TauCeti.ClassFieldTheory.finiteHilbertInvariantAt K v a b))
/-- Multiplicative local Hasse invariant `∈ {±1}` of `ℍ[K, a, b]` at an infinite place `w`. -/
def infiniteHasseSign (w : InfinitePlace K) (a b : Kˣ) : ℤˣ :=
  Additive.toMul (zmodTwoToSign (TauCeti.ClassFieldTheory.infiniteHilbertInvariantAt K w a b))
/-- Unified local Hasse invariant `∈ {±1}` of `ℍ[K, a, b]` across all places of `K`. -/
def placeHasseSign (u : HeightOneSpectrum (𝓞 K) ⊕ InfinitePlace K) (a b : Kˣ) : ℤˣ :=
  Sum.elim (fun v ↦ finiteHasseSign K v a b) (fun w ↦ infiniteHasseSign K w a b) u
/-- Finite set of archimedean places of `K` at which `ℍ[K, a, b]` is ramified (`inv_w = -1`). -/
def infiniteRamifiedSupport (a b : Kˣ) : Finset (InfinitePlace K) :=
  Finset.univ.filter fun w ↦ infiniteHasseSign K w a b = -1
/-- Total number of finite and archimedean places of `K` at which `ℍ[K, a, b]` is ramified. -/
def ramifiedPlaceCard (a b : Kˣ) : ℕ :=
  (TauCeti.ClassFieldTheory.finiteHilbertSupport K a b).card +
    (infiniteRamifiedSupport K a b).card
/-- Evaluation of `placeHasseSign` at a finite place `Sum.inl v`. -/
@[simp] theorem placeHasseSign_inl (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ) :
    placeHasseSign K (Sum.inl v) a b = finiteHasseSign K v a b := rfl
/-- Evaluation of `placeHasseSign` at an infinite place `Sum.inr w`. -/
@[simp] theorem placeHasseSign_inr (w : InfinitePlace K) (a b : Kˣ) :
    placeHasseSign K (Sum.inr w) a b = infiniteHasseSign K w a b := rfl
/-- Membership in `infiniteRamifiedSupport K a b` characterizes `infiniteHasseSign = -1`. -/
@[simp] theorem mem_infiniteRamifiedSupport {a b : Kˣ} {w : InfinitePlace K} :
    w ∈ infiniteRamifiedSupport K a b ↔ infiniteHasseSign K w a b = -1 := by
  simp only [infiniteRamifiedSupport, Finset.mem_filter, Finset.mem_univ, true_and]
/-- `finiteHasseSign` agrees with the localized norm-equation Hilbert symbol `(a_v, b_v)_v`. -/
theorem finiteHasseSign_eq_hilbertSymbol (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ) :
    finiteHasseSign K v a b =
      TauCeti.hilbertSymbol (v.unitAtFinitePlace a) (v.unitAtFinitePlace b) :=
  (TauCeti.hilbertSymbol_unitAtFinitePlace_eq_hilbertSign v a b).symm
/-- At a finite place `v`, `finiteHasseSign K v a b = 1` iff `ℍ[K_v, a, b] ≃ₐ[K_v] M₂(K_v)`. -/
theorem finiteHasseSign_eq_one_iff_splits (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ) :
    finiteHasseSign K v a b = 1 ↔
      Nonempty (ℍ[v.adicCompletion K,
          ((v.unitAtFinitePlace a : (v.adicCompletion K)ˣ) : v.adicCompletion K),
          ((v.unitAtFinitePlace b : (v.adicCompletion K)ˣ) : v.adicCompletion K)] ≃ₐ[
        v.adicCompletion K] Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) := by
  have : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  let _ : Invertible (2 : v.adicCompletion K) := invertibleOfNonzero two_ne_zero
  rw [finiteHasseSign_eq_hilbertSymbol, TauCeti.hilbertSymbol_eq_one_iff]
  exact (TauCeti.QuaternionAlgebra.nonempty_algEquiv_matrix_iff_exists_eq_sq_sub_mul_sq
    (v.unitAtFinitePlace a) (v.unitAtFinitePlace b)).symm
/-- At a finite place `v`, `finiteHasseSign K v a b = -1` iff `ℍ[K_v, a, b]` is a division
quaternion algebra. -/
theorem finiteHasseSign_eq_neg_one_iff_division (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ) :
    finiteHasseSign K v a b = -1 ↔
      ∀ x : ℍ[v.adicCompletion K,
          ((v.unitAtFinitePlace a : (v.adicCompletion K)ˣ) : v.adicCompletion K),
          ((v.unitAtFinitePlace b : (v.adicCompletion K)ˣ) : v.adicCompletion K)],
        x ≠ 0 → IsUnit x := by
  have : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  let _ : Invertible (2 : v.adicCompletion K) := invertibleOfNonzero two_ne_zero
  have hnot : finiteHasseSign K v a b = -1 ↔ ¬ finiteHasseSign K v a b = 1 := by
    rcases Int.units_eq_one_or (finiteHasseSign K v a b) with h | h
    · rw [h]
      decide
    · rw [h]
      decide
  rw [hnot, finiteHasseSign_eq_one_iff_splits]
  rw [TauCeti.QuaternionAlgebra.nonempty_algEquiv_matrix_iff_not_forall_isUnit, not_not]
/-- At a real place `w`, `infiniteHasseSign` agrees with the real norm-equation Hilbert symbol. -/
theorem infiniteHasseSign_eq_hilbertSymbol_of_isReal {w : InfinitePlace K} (hw : w.IsReal)
    (a b : Kˣ) :
    infiniteHasseSign K w a b =
      TauCeti.hilbertSymbol (TauCeti.unitAtRealPlace ⟨w, hw⟩ a)
        (TauCeti.unitAtRealPlace ⟨w, hw⟩ b) :=
  (TauCeti.hilbertSymbol_unitAtRealPlace_eq_hilbertSign ⟨w, hw⟩ a b).symm
/-- At a real place `w`, `infiniteHasseSign K w a b = -1` iff both `a` and `b` embed negatively. -/
theorem infiniteHasseSign_eq_neg_one_iff_of_isReal {w : InfinitePlace K} (hw : w.IsReal)
    (a b : Kˣ) :
    infiniteHasseSign K w a b = -1 ↔
      embedding_of_isReal hw (a : K) < 0 ∧ embedding_of_isReal hw (b : K) < 0 := by
  rw [infiniteHasseSign_eq_hilbertSymbol_of_isReal K hw a b]
  exact TauCeti.hilbertSymbol_unitAtRealPlace_eq_neg_one_iff ⟨w, hw⟩ a b
/-- At a complex place `w`, `infiniteHasseSign K w a b = 1` unconditionally. -/
theorem infiniteHasseSign_of_isComplex {w : InfinitePlace K} (hw : w.IsComplex) (a b : Kˣ) :
    infiniteHasseSign K w a b = 1 := by
  rw [infiniteHasseSign, toMul_zmodTwoToSign]
  rw [TauCeti.ClassFieldTheory.infiniteHilbertInvariantAt_eq_zero_of_isComplex K hw a b]
  exact zmodTwoSign_zero
/-- Symmetry of `finiteHasseSign` in `a` and `b`. -/
theorem finiteHasseSign_comm (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ) :
    finiteHasseSign K v a b = finiteHasseSign K v b a := by
  simp only [finiteHasseSign]
  rw [TauCeti.ClassFieldTheory.finiteHilbertInvariantAt_comm K v a b]
/-- Multiplicativity of `finiteHasseSign` in its first argument. -/
theorem finiteHasseSign_mul_left (v : HeightOneSpectrum (𝓞 K)) (a a' b : Kˣ) :
    finiteHasseSign K v (a * a') b = finiteHasseSign K v a b * finiteHasseSign K v a' b := by
  simp only [finiteHasseSign, toMul_zmodTwoToSign]
  rw [TauCeti.ClassFieldTheory.finiteHilbertInvariantAt_mul_left K v a a' b]
  exact zmodTwoSign_add _ _
/-- Symmetry of `infiniteHasseSign` in `a` and `b`. -/
theorem infiniteHasseSign_comm (w : InfinitePlace K) (a b : Kˣ) :
    infiniteHasseSign K w a b = infiniteHasseSign K w b a := by
  simp only [infiniteHasseSign]
  rw [TauCeti.ClassFieldTheory.infiniteHilbertInvariantAt_comm K w a b]
/-- Multiplicativity of `infiniteHasseSign` in its first argument. -/
theorem infiniteHasseSign_mul_left (w : InfinitePlace K) (a a' b : Kˣ) :
    infiniteHasseSign K w (a * a') b =
      infiniteHasseSign K w a b * infiniteHasseSign K w a' b := by
  simp only [infiniteHasseSign, toMul_zmodTwoToSign]
  rw [TauCeti.ClassFieldTheory.infiniteHilbertInvariantAt_mul_left K w a a' b]
  exact zmodTwoSign_add _ _
/-- At every finite place `v`, `finiteHasseSign K v 1 b = 1`. -/
@[simp] theorem finiteHasseSign_one_left (v : HeightOneSpectrum (𝓞 K)) (b : Kˣ) :
    finiteHasseSign K v 1 b = 1 := by
  have hmul := finiteHasseSign_mul_left K v 1 1 b
  rw [one_mul] at hmul
  rcases Int.units_eq_one_or (finiteHasseSign K v 1 b) with h | h
  · exact h
  · rw [h] at hmul
    exact absurd hmul (by decide)
/-- At every infinite place `w`, `infiniteHasseSign K w 1 b = 1`. -/
@[simp] theorem infiniteHasseSign_one_left (w : InfinitePlace K) (b : Kˣ) :
    infiniteHasseSign K w 1 b = 1 := by
  have hmul := infiniteHasseSign_mul_left K w 1 1 b
  rw [one_mul] at hmul
  rcases Int.units_eq_one_or (infiniteHasseSign K w 1 b) with h | h
  · exact h
  · rw [h] at hmul
    exact absurd hmul (by decide)
/-- Membership in `finiteHilbertSupport K a b` is equivalent to `finiteHasseSign K v a b = -1`. -/
theorem mem_finiteHilbertSupport_iff_finiteHasseSign_eq_neg_one {a b : Kˣ}
    {v : HeightOneSpectrum (𝓞 K)} :
    v ∈ TauCeti.ClassFieldTheory.finiteHilbertSupport K a b ↔
      finiteHasseSign K v a b = -1 := by
  rw [TauCeti.ClassFieldTheory.mem_finiteHilbertSupport, finiteHasseSign, toMul_zmodTwoToSign]
  rw [zmodTwoSign_eq_neg_one_iff]
  rcases (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1)
    (TauCeti.ClassFieldTheory.finiteHilbertInvariantAt K v a b) with h | h
  · rw [h]
    decide
  · rw [h]
    decide
/-- Outside `finiteHilbertSupport K a b`, `finiteHasseSign K v a b = 1`. -/
theorem finiteHasseSign_eq_one_of_notMem {a b : Kˣ} {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∉ TauCeti.ClassFieldTheory.finiteHilbertSupport K a b) :
    finiteHasseSign K v a b = 1 := by
  rw [finiteHasseSign, toMul_zmodTwoToSign]
  rw [TauCeti.ClassFieldTheory.finiteHilbertInvariantAt_eq_zero_of_notMem K hv]
  exact zmodTwoSign_zero
/-- The family `v ↦ finiteHasseSign K v a b` has finite multiplicative support. -/
theorem hasFiniteMulSupport_finiteHasseSign (a b : Kˣ) :
    HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 K) ↦ finiteHasseSign K v a b := by
  refine (TauCeti.ClassFieldTheory.finiteHilbertSupport K a b).finite_toSet.subset fun v hv ↦ ?_
  by_contra hnot
  exact hv (finiteHasseSign_eq_one_of_notMem K hnot)
/-- The unified family `u ↦ placeHasseSign K u a b` has finite multiplicative support. -/
theorem hasFiniteMulSupport_placeHasseSign (a b : Kˣ) :
    HasFiniteMulSupport fun u : HeightOneSpectrum (𝓞 K) ⊕ InfinitePlace K ↦
      placeHasseSign K u a b := by
  classical
  let S : Finset (HeightOneSpectrum (𝓞 K) ⊕ InfinitePlace K) :=
    (TauCeti.ClassFieldTheory.finiteHilbertSupport K a b).disjSum (infiniteRamifiedSupport K a b)
  refine S.finite_toSet.subset fun u hu ↦ ?_
  rw [Function.mem_mulSupport] at hu
  rw [Finset.mem_coe]
  rcases u with v | w
  · refine Finset.inl_mem_disjSum.mpr ?_
    rw [mem_finiteHilbertSupport_iff_finiteHasseSign_eq_neg_one]
    exact (Int.units_eq_one_or (finiteHasseSign K v a b)).resolve_left hu
  · refine Finset.inr_mem_disjSum.mpr ?_
    rw [mem_infiniteRamifiedSupport]
    exact (Int.units_eq_one_or (infiniteHasseSign K w a b)).resolve_left hu
/-- **Global Hilbert Sign Product Formula over Number Fields.** For every number field `K` and
`a, b ∈ Kˣ`, the product of local Hasse signs across finite and archimedean places equals `+1`. -/
theorem hilbertHasseSignProduct (a b : Kˣ) :
    (∏ v ∈ TauCeti.ClassFieldTheory.finiteHilbertSupport K a b, finiteHasseSign K v a b) *
      (∏ w : InfinitePlace K, infiniteHasseSign K w a b) = (1 : ℤˣ) := by
  have hsign := congrArg zmodTwoSign (TauCeti.ClassFieldTheory.hilbertProductFormula (K := K) a b)
  rw [zmodTwoSign_add, zmodTwoSign_sum, zmodTwoSign_sum, zmodTwoSign_zero] at hsign
  exact hsign
/-- Restricted infinite product (`finprod`) form of the global Hilbert sign product formula. -/
theorem hilbertHasseSignFinprod (a b : Kˣ) :
    (∏ᶠ v : HeightOneSpectrum (𝓞 K), finiteHasseSign K v a b) *
      (∏ w : InfinitePlace K, infiniteHasseSign K w a b) = (1 : ℤˣ) := by
  have hsub : mulSupport (fun v : HeightOneSpectrum (𝓞 K) ↦ finiteHasseSign K v a b) ⊆
      (TauCeti.ClassFieldTheory.finiteHilbertSupport K a b : Set (HeightOneSpectrum (𝓞 K))) := by
    intro v hv
    by_contra hnot
    exact hv (finiteHasseSign_eq_one_of_notMem K hnot)
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
  exact hilbertHasseSignProduct K a b
/-- Unified restricted product formula `∏ᶠ u, placeHasseSign K u a b = 1` across all places. -/
theorem hilbertPlaceHasseSignFinprod (a b : Kˣ) :
    (∏ᶠ u : HeightOneSpectrum (𝓞 K) ⊕ InfinitePlace K, placeHasseSign K u a b) = (1 : ℤˣ) := by
  dsimp only [placeHasseSign]
  have hinf : HasFiniteMulSupport (fun w : InfinitePlace K ↦ infiniteHasseSign K w a b) :=
    Set.toFinite _
  rw [finprod_sum_elim (hasFiniteMulSupport_finiteHasseSign K a b) hinf]
  rw [finprod_eq_prod_of_fintype (fun w : InfinitePlace K ↦ infiniteHasseSign K w a b)]
  exact hilbertHasseSignFinprod K a b
/-- Evaluation of the global Hilbert sign product as `(-1) ^ ramifiedPlaceCard K a b`. -/
theorem hilbertHasseSignProduct_eq_neg_one_pow (a b : Kˣ) :
    (∏ v ∈ TauCeti.ClassFieldTheory.finiteHilbertSupport K a b, finiteHasseSign K v a b) *
      (∏ w : InfinitePlace K, infiniteHasseSign K w a b) =
      (-1 : ℤˣ) ^ ramifiedPlaceCard K a b := by
  have hfin :
      ∏ v ∈ TauCeti.ClassFieldTheory.finiteHilbertSupport K a b, finiteHasseSign K v a b =
        (-1 : ℤˣ) ^ (TauCeti.ClassFieldTheory.finiteHilbertSupport K a b).card := by
    rw [Finset.prod_congr rfl fun v hv ↦
      (mem_finiteHilbertSupport_iff_finiteHasseSign_eq_neg_one K).mp hv]
    exact Finset.prod_const (-1 : ℤˣ)
  have hinf :
      ∏ w : InfinitePlace K, infiniteHasseSign K w a b =
        (-1 : ℤˣ) ^ (infiniteRamifiedSupport K a b).card :=
    prod_intUnits_eq_neg_one_pow_card Finset.univ (fun w ↦ infiniteHasseSign K w a b)
  rw [hfin, hinf, ← pow_add, ramifiedPlaceCard]
/-- **Number-Field Hilbert Ramification Parity (`hilbertRamifiedParity`).** Over every number
field `K` and for all `a, b ∈ Kˣ`, the total number of finite and archimedean places of `K` at
which `ℍ[K, a, b]` is ramified (`inv_v = -1`) is even. -/
theorem hilbertRamifiedParity (a b : Kˣ) : Even (ramifiedPlaceCard K a b) := by
  rw [← neg_one_intUnits_pow_eq_one_iff_even, ← hilbertHasseSignProduct_eq_neg_one_pow K a b]
  exact hilbertHasseSignProduct K a b
/-- **Incoherent Quaternion Obstruction over Number Fields (`coherentQuaternionObstruction`).**
Given any target local Saito–Tunnell sign assignment `(ε_fin, ε_inf)` across the finite and
infinite places of `K` with global product `-1`, every global quaternion algebra `ℍ[K, a, b]`
disagrees with `(ε_fin, ε_inf)` at some finite or archimedean place of `K`. -/
theorem coherentQuaternionObstruction
    (ε_fin : HeightOneSpectrum (𝓞 K) → ℤˣ) (ε_inf : InfinitePlace K → ℤˣ)
    (hInc : (∏ᶠ v : HeightOneSpectrum (𝓞 K), ε_fin v) * (∏ w : InfinitePlace K, ε_inf w) = -1)
    (a b : Kˣ) :
    (∃ v : HeightOneSpectrum (𝓞 K), finiteHasseSign K v a b ≠ ε_fin v) ∨
      (∃ w : InfinitePlace K, infiniteHasseSign K w a b ≠ ε_inf w) := by
  by_contra hmatch
  push Not at hmatch
  rcases hmatch with ⟨hfin, hinf⟩
  have hprod :
      (∏ᶠ v : HeightOneSpectrum (𝓞 K), ε_fin v) * (∏ w : InfinitePlace K, ε_inf w) = 1 := by
    rw [← finprod_congr hfin, ← Fintype.prod_congr _ _ hinf]
    exact hilbertHasseSignFinprod K a b
  rw [hInc] at hprod
  exact absurd hprod (by decide)
/-- Nonexistence formulation of `coherentQuaternionObstruction`. -/
theorem not_exists_quaternion_matching_incoherent_signs
    (ε_fin : HeightOneSpectrum (𝓞 K) → ℤˣ) (ε_inf : InfinitePlace K → ℤˣ)
    (hInc : (∏ᶠ v : HeightOneSpectrum (𝓞 K), ε_fin v) * (∏ w : InfinitePlace K, ε_inf w) = -1) :
    ¬ ∃ a b : Kˣ,
      (∀ v : HeightOneSpectrum (𝓞 K), finiteHasseSign K v a b = ε_fin v) ∧
        (∀ w : InfinitePlace K, infiniteHasseSign K w a b = ε_inf w) := by
  rintro ⟨a, b, hfin, hinf⟩
  rcases coherentQuaternionObstruction K ε_fin ε_inf hInc a b with ⟨v, hv⟩ | ⟨w, hw⟩
  · exact hv (hfin v)
  · exact hw (hinf w)

end NumberFieldHilbert

/-! ### 3. Global Saito–Tunnell Sign Factorization, Root Numbers, & Central Vanishing -/

section SaitoTunnellGlobal
/-- Unbundled local Saito–Tunnell target Hasse sign `χ_v(-1) * ε_v ∈ ℤˣ`. -/
def saitoTunnellTargetHasse {Place : Type*} (χ_neg1 ε : Place → ℤˣ) (v : Place) : ℤˣ :=
  χ_neg1 v * ε v
/-- Unbundled global root number `∏ᶠ v, ε_v ∈ ℤˣ`. -/
def globalRootNumberOf {Place : Type*} (ε : Place → ℤˣ) : ℤˣ := ∏ᶠ v : Place, ε v
/-- Pointwise unfolding of `saitoTunnellTargetHasse`. -/
@[simp] theorem saitoTunnellTargetHasse_apply {Place : Type*} (χ_neg1 ε : Place → ℤˣ) (v : Place) :
    saitoTunnellTargetHasse χ_neg1 ε v = χ_neg1 v * ε v := rfl
/-- Unfolding formula for `globalRootNumberOf`. -/
theorem globalRootNumberOf_def {Place : Type*} (ε : Place → ℤˣ) :
    globalRootNumberOf ε = ∏ᶠ v : Place, ε v := rfl
/-- Global Saito–Tunnell epsilon-sign factorization over an arbitrary place index type `Place`,
combining cofinitely supported local root numbers `ε_v ∈ ℤˣ` and central-character `-1` signs
`χ_v(-1) ∈ ℤˣ` satisfying global Hecke reciprocity `∏ᶠ v, χ_v(-1) = 1`. -/
structure SaitoTunnellFactorization (Place : Type*) where
  /-- Local root number `ε(1/2, π_{E_v} ⊗ χ_v) ∈ {±1}` at each place `v`. -/
  localRootNumber : Place → ℤˣ
  /-- Local central-character sign `χ_v(-1) = ω_{π_v}(-1) ∈ {±1}` at each place `v`. -/
  centralCharNegOne : Place → ℤˣ
  /-- Almost all places have local root number `+1`. -/
  finiteSupport_localRootNumber : {v : Place | localRootNumber v ≠ 1}.Finite
  /-- Almost all places have `χ_v(-1) = +1`. -/
  finiteSupport_centralCharNegOne : {v : Place | centralCharNegOne v ≠ 1}.Finite
  /-- Global Artin/Hecke reciprocity on `-1 ∈ Fˣ ↪ 𝔸_Fˣ`: `∏ᶠ v, χ_v(-1) = 1`. -/
  prod_centralCharNegOne : (∏ᶠ v : Place, centralCharNegOne v) = 1

namespace SaitoTunnellFactorization

variable {Place : Type*} (D : SaitoTunnellFactorization Place)
/-- Local Saito–Tunnell target Hasse invariant `targetHasse v = χ_v(-1) * ε_v ∈ {±1}`. -/
def targetHasse (v : Place) : ℤˣ := saitoTunnellTargetHasse D.centralCharNegOne D.localRootNumber v
/-- Global automorphic root number `ε(1/2, π_E ⊗ χ) = ∏ᶠ v, ε_v ∈ {±1}`. -/
def globalRootNumber : ℤˣ := globalRootNumberOf D.localRootNumber
/-- Coherent regime predicate: `∏ᶠ v, D.targetHasse v = 1`. -/
def IsCoherent : Prop := (∏ᶠ v : Place, D.targetHasse v) = 1
/-- Incoherent (Gross–Zagier) regime predicate: `∏ᶠ v, D.targetHasse v = -1`. -/
def IsIncoherent : Prop := (∏ᶠ v : Place, D.targetHasse v) = -1
/-- Pointwise unfolding of `targetHasse`. -/
@[simp] theorem targetHasse_apply (v : Place) :
    D.targetHasse v = D.centralCharNegOne v * D.localRootNumber v := rfl
/-- Unfolding formula for `globalRootNumber`. -/
theorem globalRootNumber_def : D.globalRootNumber = ∏ᶠ v : Place, D.localRootNumber v := rfl
/-- Characterization of `IsCoherent`. -/
@[simp] theorem isCoherent_iff : D.IsCoherent ↔ (∏ᶠ v : Place, D.targetHasse v) = 1 := Iff.rfl
/-- Characterization of `IsIncoherent`. -/
@[simp] theorem isIncoherent_iff : D.IsIncoherent ↔ (∏ᶠ v : Place, D.targetHasse v) = -1 := Iff.rfl
/-- Finite multiplicative support of `D.localRootNumber`. -/
theorem hasFiniteMulSupport_localRootNumber : HasFiniteMulSupport D.localRootNumber :=
  D.finiteSupport_localRootNumber
/-- Finite multiplicative support of `D.centralCharNegOne`. -/
theorem hasFiniteMulSupport_centralCharNegOne : HasFiniteMulSupport D.centralCharNegOne :=
  D.finiteSupport_centralCharNegOne
/-- `D.targetHasse` differs from `+1` at only finitely many places. -/
theorem finiteSupport_targetHasse : {v : Place | D.targetHasse v ≠ 1}.Finite := by
  refine (D.finiteSupport_centralCharNegOne.union D.finiteSupport_localRootNumber).subset ?_
  intro v hv
  rw [Set.mem_ofPred_eq, targetHasse_apply] at hv
  rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  by_contra hboth
  push Not at hboth
  rw [hboth.1, hboth.2, one_mul] at hv
  exact hv rfl
/-- `HasFiniteMulSupport` form of `finiteSupport_targetHasse`. -/
theorem hasFiniteMulSupport_targetHasse : HasFiniteMulSupport D.targetHasse :=
  D.finiteSupport_targetHasse
/-- **Global Saito–Tunnell Product Cancellation.** Because `∏ᶠ v, χ_v(-1) = 1`, the restricted
product of local Saito–Tunnell target Hasse signs equals `D.globalRootNumber`. -/
theorem finprod_targetHasse_eq_globalRootNumber :
    (∏ᶠ v : Place, D.targetHasse v) = D.globalRootNumber := by
  simp only [targetHasse, saitoTunnellTargetHasse_apply]
  rw [finprod_mul_distrib D.hasFiniteMulSupport_centralCharNegOne
    D.hasFiniteMulSupport_localRootNumber]
  rw [D.prod_centralCharNegOne, one_mul, globalRootNumber, globalRootNumberOf]
/-- Every global root number takes value `+1` or `-1` in `ℤˣ`. -/
theorem globalRootNumber_eq_one_or_neg_one : D.globalRootNumber = 1 ∨ D.globalRootNumber = -1 :=
  Int.units_eq_one_or D.globalRootNumber
/-- **Coherent Criterion.** `(∏ᶠ v, D.targetHasse v) = 1 ↔ D.globalRootNumber = 1`. -/
theorem finprod_targetHasse_eq_one_iff :
    (∏ᶠ v : Place, D.targetHasse v) = 1 ↔ D.globalRootNumber = 1 := by
  rw [D.finprod_targetHasse_eq_globalRootNumber]
/-- **Incoherent Criterion.** `(∏ᶠ v, D.targetHasse v) = -1 ↔ D.globalRootNumber = -1`. -/
theorem finprod_targetHasse_eq_neg_one_iff :
    (∏ᶠ v : Place, D.targetHasse v) = -1 ↔ D.globalRootNumber = -1 := by
  rw [D.finprod_targetHasse_eq_globalRootNumber]
/-- Equivalence between `D.IsCoherent` and `D.globalRootNumber = 1`. -/
theorem isCoherent_iff_globalRootNumber_eq_one : D.IsCoherent ↔ D.globalRootNumber = 1 :=
  D.finprod_targetHasse_eq_one_iff
/-- Equivalence between `D.IsIncoherent` and `D.globalRootNumber = -1`. -/
theorem isIncoherent_iff_globalRootNumber_eq_neg_one : D.IsIncoherent ↔ D.globalRootNumber = -1 :=
  D.finprod_targetHasse_eq_neg_one_iff
/-- **Exhaustive Coherent vs Incoherent Dichotomy.** -/
theorem coherent_dichotomy :
    (D.IsCoherent ∨ D.IsIncoherent) ∧ ¬ (D.IsCoherent ∧ D.IsIncoherent) := by
  rw [D.isCoherent_iff_globalRootNumber_eq_one, D.isIncoherent_iff_globalRootNumber_eq_neg_one]
  refine ⟨D.globalRootNumber_eq_one_or_neg_one, fun ⟨h1, h2⟩ ↦ ?_⟩
  rw [h1] at h2
  exact absurd h2 (by decide)
/-- Finite set of places at which `D.targetHasse v = -1`. -/
def ramifiedTargetFinset : Finset Place := D.finiteSupport_targetHasse.toFinset
/-- Membership in `D.ramifiedTargetFinset` characterizes `D.targetHasse v = -1`. -/
@[simp] theorem mem_ramifiedTargetFinset {v : Place} :
    v ∈ D.ramifiedTargetFinset ↔ D.targetHasse v = -1 := by
  rw [ramifiedTargetFinset, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  rcases Int.units_eq_one_or (D.targetHasse v) with h | h
  · rw [h]
    decide
  · rw [h]
    decide
/-- Parity of `D.ramifiedTargetFinset.card` governs coherence (`Even` iff `D.IsCoherent`). -/
theorem isCoherent_iff_even_card_ramifiedTargetFinset :
    D.IsCoherent ↔ Even D.ramifiedTargetFinset.card := by
  rw [isCoherent_iff]
  have hprod : (∏ᶠ v : Place, D.targetHasse v) = (-1 : ℤˣ) ^ D.ramifiedTargetFinset.card := by
    rw [finprod_eq_prod D.targetHasse D.hasFiniteMulSupport_targetHasse]
    have heq : D.hasFiniteMulSupport_targetHasse.toFinset = D.ramifiedTargetFinset := rfl
    rw [heq, Finset.prod_congr rfl fun v hv ↦ D.mem_ramifiedTargetFinset.mp hv]
    exact Finset.prod_const (-1 : ℤˣ)
  rw [hprod]
  exact neg_one_intUnits_pow_eq_one_iff_even D.ramifiedTargetFinset.card
/-- **Functional-Equation Central Vanishing (`globalRootNumber = -1 ⟹ L(1/2) = 0`).** -/
theorem centralValue_eq_zero_of_globalRootNumber_eq_neg_one {L_half : ℂ}
    (hFE : L_half = ((D.globalRootNumber : ℤ) : ℂ) * L_half)
    (hRoot : D.globalRootNumber = -1) : L_half = 0 := by
  rw [hRoot, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hFE
  have htwo : (2 : ℂ) * L_half = 0 := by linear_combination hFE
  exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero
/-- In the incoherent Saito–Tunnell regime (`D.IsIncoherent`), any central value `L_half : ℂ`
satisfying `L_half = (D.globalRootNumber : ℤ) * L_half` vanishes. -/
theorem centralValue_eq_zero_of_isIncoherent {L_half : ℂ}
    (hFE : L_half = ((D.globalRootNumber : ℤ) : ℂ) * L_half) (hInc : D.IsIncoherent) :
    L_half = 0 :=
  D.centralValue_eq_zero_of_globalRootNumber_eq_neg_one hFE
    (D.isIncoherent_iff_globalRootNumber_eq_neg_one.mp hInc)
/-- Contrapositive coherence deduction from `L_half ≠ 0`. -/
theorem isCoherent_of_centralValue_ne_zero {L_half : ℂ}
    (hFE : L_half = ((D.globalRootNumber : ℤ) : ℂ) * L_half) (hL : L_half ≠ 0) :
    D.globalRootNumber = 1 ∧ D.IsCoherent := by
  rcases D.globalRootNumber_eq_one_or_neg_one with h1 | hneg
  · exact ⟨h1, D.isCoherent_iff_globalRootNumber_eq_one.mpr h1⟩
  · exact absurd (D.centralValue_eq_zero_of_globalRootNumber_eq_neg_one hFE hneg) hL
/-- **Number-Field Saito–Tunnell Incoherent Obstruction.** Over `HeightOneSpectrum (𝓞 K) ⊕
InfinitePlace K`, `DK.globalRootNumber = -1` rules out any global quaternion algebra `ℍ[K, a, b]`
matching `DK.targetHasse`. -/
theorem no_global_quaternion_of_globalRootNumber_eq_neg_one {K : Type} [Field K] [NumberField K]
    (DK : SaitoTunnellFactorization (HeightOneSpectrum (𝓞 K) ⊕ InfinitePlace K))
    (hRoot : DK.globalRootNumber = -1) (a b : Kˣ) :
    ∃ u : HeightOneSpectrum (𝓞 K) ⊕ InfinitePlace K,
      placeHasseSign K u a b ≠ DK.targetHasse u := by
  by_contra hall
  push Not at hall
  have hprod :
      (∏ᶠ u : HeightOneSpectrum (𝓞 K) ⊕ InfinitePlace K, DK.targetHasse u) = 1 := by
    rw [← finprod_congr hall]
    exact hilbertPlaceHasseSignFinprod K a b
  rw [DK.finprod_targetHasse_eq_globalRootNumber, hRoot] at hprod
  exact absurd hprod (by decide)

end SaitoTunnellFactorization

end SaitoTunnellGlobal

/-! ### 4. Restricted Tensor (`finprod`) Eulerian Factorization & Waldspurger's Central Formula -/

section EulerianWaldspurger
/-- Local unramified Euler $L$-factor ratio `(zetaTwo * L_baseChange) / (L_eta * L_adjoint)`. -/
def localEulerQuotient {𝕜 : Type*} [Field 𝕜] (zetaTwo L_baseChange L_eta L_adjoint : 𝕜) : 𝕜 :=
  (zetaTwo * L_baseChange) / (L_eta * L_adjoint)
/-- Unfolding formula for `localEulerQuotient`. -/
@[simp] theorem localEulerQuotient_def {𝕜 : Type*} [Field 𝕜]
    (zetaTwo L_baseChange L_eta L_adjoint : 𝕜) :
    localEulerQuotient zetaTwo L_baseChange L_eta L_adjoint =
      (zetaTwo * L_baseChange) / (L_eta * L_adjoint) := rfl
/-- `localEulerQuotient` is nonzero whenever each of the four local Euler factors is nonzero. -/
theorem localEulerQuotient_ne_zero {𝕜 : Type*} [Field 𝕜]
    {zetaTwo L_baseChange L_eta L_adjoint : 𝕜}
    (hζ : zetaTwo ≠ 0) (hL : L_baseChange ≠ 0) (hη : L_eta ≠ 0) (hAd : L_adjoint ≠ 0) :
    localEulerQuotient zetaTwo L_baseChange L_eta L_adjoint ≠ 0 :=
  div_ne_zero (mul_ne_zero hζ hL) (mul_ne_zero hη hAd)
/-- Finite-product compatibility of `localEulerQuotient` across any finite set of places `S`. -/
theorem prod_localEulerQuotient {Place 𝕜 : Type*} [Field 𝕜] (S : Finset Place)
    (zetaTwo L_baseChange L_eta L_adjoint : Place → 𝕜) :
    (∏ v ∈ S, localEulerQuotient (zetaTwo v) (L_baseChange v) (L_eta v) (L_adjoint v)) =
      localEulerQuotient (∏ v ∈ S, zetaTwo v) (∏ v ∈ S, L_baseChange v)
        (∏ v ∈ S, L_eta v) (∏ v ∈ S, L_adjoint v) := by
  simp only [localEulerQuotient_def, Finset.prod_div_distrib, Finset.prod_mul_distrib]
/-- Complex restricted-product Eulerian toric factorization over `Place`, packaging nonvanishing
local Euler ratios `eulerQuotient : Place → ℂ` and raw local toric integrals `rawToricIntegral`
agreeing cofinitely. -/
structure EulerToricFactorization (Place : Type*) where
  /-- Nonvanishing local unramified Euler $L$-factor ratio `R_v : Place → ℂ`. -/
  eulerQuotient : Place → ℂ
  /-- Raw local toric matrix-coefficient period integral `I_raw : Place → ℂ`. -/
  rawToricIntegral : Place → ℂ
  /-- Nonvanishing of the local Euler normalization factor `R_v ≠ 0` at every place. -/
  eulerQuotient_ne_zero : ∀ v : Place, eulerQuotient v ≠ 0
  /-- Cofinite unramified identity: `I_raw v = R_v v` at all but finitely many places `v`. -/
  eventually_unramified : ∀ᶠ v in Filter.cofinite, rawToricIntegral v = eulerQuotient v

namespace EulerToricFactorization

variable {Place : Type*} (F : EulerToricFactorization Place)
/-- Normalized local toric matrix-coefficient integral `I_norm v = I_raw v / R_v v : ℂ`. -/
def normIntegral (v : Place) : ℂ := F.rawToricIntegral v / F.eulerQuotient v
/-- Global restricted Eulerian product `∏ᶠ v, I_norm v : ℂ` over all places. -/
def globalNormProduct : ℂ := ∏ᶠ v : Place, F.normIntegral v
/-- Pointwise unfolding of `normIntegral`. -/
@[simp] theorem normIntegral_apply (v : Place) :
    F.normIntegral v = F.rawToricIntegral v / F.eulerQuotient v := rfl
/-- Unfolding formula for `globalNormProduct`. -/
theorem globalNormProduct_def : F.globalNormProduct = ∏ᶠ v : Place, F.normIntegral v := rfl
/-- At any unramified place where `I_raw v = R_v v`, `F.normIntegral v = 1`. -/
theorem normIntegral_eq_one_of_eq {v : Place} (hv : F.rawToricIntegral v = F.eulerQuotient v) :
    F.normIntegral v = 1 := by
  rw [normIntegral_apply, hv]
  exact div_self (F.eulerQuotient_ne_zero v)
/-- `F.normIntegral v = 1` holds if and only if `F.rawToricIntegral v = F.eulerQuotient v`. -/
theorem normIntegral_eq_one_iff (v : Place) :
    F.normIntegral v = 1 ↔ F.rawToricIntegral v = F.eulerQuotient v :=
  div_eq_one_iff_eq (F.eulerQuotient_ne_zero v)
/-- `F.normIntegral v = 0` holds if and only if `F.rawToricIntegral v = 0`. -/
theorem normIntegral_eq_zero_iff (v : Place) :
    F.normIntegral v = 0 ↔ F.rawToricIntegral v = 0 :=
  div_eq_zero_iff.trans (or_iff_left (F.eulerQuotient_ne_zero v))
/-- The set of places `{v | F.rawToricIntegral v ≠ F.eulerQuotient v}` is finite. -/
theorem finite_ramifiedSet : {v : Place | F.rawToricIntegral v ≠ F.eulerQuotient v}.Finite :=
  Filter.eventually_cofinite.mp F.eventually_unramified
/-- The normalized local integral `F.normIntegral` has finite multiplicative support. -/
theorem finite_mulSupport_normIntegral : {v : Place | F.normIntegral v ≠ 1}.Finite := by
  refine F.finite_ramifiedSet.subset fun v hv ↦ ?_
  rw [Set.mem_ofPred_eq, Ne, F.normIntegral_eq_one_iff] at hv
  exact hv
/-- `HasFiniteMulSupport` form of `finite_mulSupport_normIntegral`. -/
theorem hasFiniteMulSupport_normIntegral : HasFiniteMulSupport F.normIntegral :=
  F.finite_mulSupport_normIntegral
/-- **Restriction & `S`-Enlargement Invariance.** For every finite set `S : Finset Place`
containing `{v | F.rawToricIntegral v ≠ F.eulerQuotient v}`, `∏ᶠ v, F.normIntegral v` equals
`∏ v ∈ S, (F.rawToricIntegral v / F.eulerQuotient v)`. -/
theorem finprod_normIntegral_eq_prod_of_subset (S : Finset Place)
    (hS : ∀ v : Place, F.rawToricIntegral v ≠ F.eulerQuotient v → v ∈ S) :
    (∏ᶠ v : Place, F.normIntegral v) = ∏ v ∈ S, (F.rawToricIntegral v / F.eulerQuotient v) := by
  have hsub : mulSupport F.normIntegral ⊆ (S : Set Place) := fun v hv ↦ by
    rw [Function.mem_mulSupport, Ne, F.normIntegral_eq_one_iff] at hv
    exact hS v hv
  exact finprod_eq_prod_of_mulSupport_subset F.normIntegral hsub
/-- Enlarging a finite bad set `S₁` to `S₂` leaves the finite normalized product unchanged. -/
theorem prod_normIntegral_congr_enlarge (S₁ S₂ : Finset Place)
    (hS₁ : ∀ v : Place, F.rawToricIntegral v ≠ F.eulerQuotient v → v ∈ S₁)
    (hS₂ : ∀ v : Place, F.rawToricIntegral v ≠ F.eulerQuotient v → v ∈ S₂) :
    (∏ v ∈ S₁, (F.rawToricIntegral v / F.eulerQuotient v)) =
      ∏ v ∈ S₂, (F.rawToricIntegral v / F.eulerQuotient v) := by
  rw [← F.finprod_normIntegral_eq_prod_of_subset S₁ hS₁]
  exact F.finprod_normIntegral_eq_prod_of_subset S₂ hS₂
/-- **Exact Restricted-Product Nonvanishing Equivalence.** Because `F.normIntegral` has finite
multiplicative support, `∏ᶠ v, F.normIntegral v ≠ 0` iff `∀ v, F.normIntegral v ≠ 0`. -/
theorem finprod_normIntegral_ne_zero_iff :
    (∏ᶠ v : Place, F.normIntegral v) ≠ 0 ↔ ∀ v : Place, F.normIntegral v ≠ 0 :=
  ⟨fun hprod v hv ↦ hprod (finprod_eq_zero F.normIntegral v hv F.hasFiniteMulSupport_normIntegral),
    finprod_ne_zero⟩
/-- **Exact Partial-to-Completed Eulerian Identity (Waldspurger 1985 Thm. 2 / Yuan–Zhang–Zhang
Thm. 1.4.1).** Whenever `completedRatio = partialRatio * ∏ v ∈ S, R_v v` for `S` containing all
places with `I_raw v ≠ R_v v`, the partial-$L^S$ formula equals the completed-$L$ formula. -/
theorem partial_eq_completed_waldspurger (S : Finset Place)
    (hS : ∀ v : Place, F.rawToricIntegral v ≠ F.eulerQuotient v → v ∈ S)
    (partialRatio completedRatio : ℂ)
    (hComp : completedRatio = partialRatio * ∏ v ∈ S, F.eulerQuotient v) :
    (2 : ℂ)⁻¹ * partialRatio * (∏ v ∈ S, F.rawToricIntegral v) =
      (2 : ℂ)⁻¹ * completedRatio * (∏ᶠ v : Place, F.normIntegral v) := by
  rw [F.finprod_normIntegral_eq_prod_of_subset S hS, Finset.prod_div_distrib, hComp]
  have hprod_ne : (∏ v ∈ S, F.eulerQuotient v) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ ↦ F.eulerQuotient_ne_zero v
  calc
    (2 : ℂ)⁻¹ * partialRatio * (∏ v ∈ S, F.rawToricIntegral v)
        = (2 : ℂ)⁻¹ * partialRatio *
            ((∏ v ∈ S, F.eulerQuotient v) *
              ((∏ v ∈ S, F.rawToricIntegral v) / ∏ v ∈ S, F.eulerQuotient v)) := by
          rw [mul_div_cancel₀ _ hprod_ne]
    _ = (2 : ℂ)⁻¹ * (partialRatio * ∏ v ∈ S, F.eulerQuotient v) *
          ((∏ v ∈ S, F.rawToricIntegral v) / ∏ v ∈ S, F.eulerQuotient v) := by ring
/-- Petersson-scaled partial-to-completed Waldspurger identity including `petNorm : ℂ`. -/
theorem partial_eq_completed_waldspurger_with_petersson (S : Finset Place)
    (hS : ∀ v : Place, F.rawToricIntegral v ≠ F.eulerQuotient v → v ∈ S)
    (petNorm partialRatio completedRatio : ℂ)
    (hComp : completedRatio = partialRatio * ∏ v ∈ S, F.eulerQuotient v) :
    (2 : ℂ)⁻¹ * petNorm * partialRatio * (∏ v ∈ S, F.rawToricIntegral v) =
      (2 : ℂ)⁻¹ * petNorm * completedRatio * (∏ᶠ v : Place, F.normIntegral v) := by
  have hbase := F.partial_eq_completed_waldspurger S hS partialRatio completedRatio hComp
  calc
    (2 : ℂ)⁻¹ * petNorm * partialRatio * (∏ v ∈ S, F.rawToricIntegral v)
        = petNorm * ((2 : ℂ)⁻¹ * partialRatio * (∏ v ∈ S, F.rawToricIntegral v)) := by ring
    _ = petNorm * ((2 : ℂ)⁻¹ * completedRatio * (∏ᶠ v : Place, F.normIntegral v)) := by rw [hbase]
    _ = (2 : ℂ)⁻¹ * petNorm * completedRatio * (∏ᶠ v : Place, F.normIntegral v) := by ring
/-- Complex global period nonvanishing equivalence under Tamagawa Waldspurger factorization. -/
theorem periodNormSq_ne_zero_iff_complex
    {periodNormSq petNorm zetaTwo L_half L_one_eta L_one_Ad : ℂ}
    (hPet : petNorm ≠ 0) (hζ : zetaTwo ≠ 0) (hη : L_one_eta ≠ 0) (hAd : L_one_Ad ≠ 0)
    (hWald : periodNormSq =
      (2 : ℂ)⁻¹ * petNorm * ((zetaTwo * L_half) / (L_one_eta * L_one_Ad)) *
        (∏ᶠ v : Place, F.normIntegral v)) :
    periodNormSq ≠ 0 ↔ (L_half ≠ 0 ∧ ∀ v : Place, F.normIntegral v ≠ 0) := by
  rw [hWald]
  simp only [mul_ne_zero_iff, div_ne_zero_iff, F.finprod_normIntegral_ne_zero_iff]
  have htwo : (2 : ℂ)⁻¹ ≠ 0 := inv_ne_zero two_ne_zero
  exact ⟨fun ⟨⟨⟨_, _⟩, ⟨_, hL⟩, _⟩, hall⟩ ↦ ⟨hL, hall⟩,
    fun ⟨hL, hall⟩ ↦ ⟨⟨⟨htwo, hPet⟩, ⟨hζ, hL⟩, ⟨hη, hAd⟩⟩, hall⟩⟩

end EulerToricFactorization

/-- Real Hermitian specialization of `EulerToricFactorization` with `0 ≤ I_raw v / R_v v`. -/
structure RealEulerToricFactorization (Place : Type*) where
  /-- Nonvanishing real local unramified Euler $L$-factor ratio `R_v : Place → ℝ`. -/
  eulerQuotient : Place → ℝ
  /-- Raw real local Hermitian toric matrix-coefficient integral `I_raw : Place → ℝ`. -/
  rawToricIntegral : Place → ℝ
  /-- Nonvanishing of `R_v ≠ 0` at every place `v`. -/
  eulerQuotient_ne_zero : ∀ v : Place, eulerQuotient v ≠ 0
  /-- Cofinite unramified identity `I_raw v = R_v v` for almost all `v`. -/
  eventually_unramified : ∀ᶠ v in Filter.cofinite, rawToricIntegral v = eulerQuotient v
  /-- Local positive-semidefiniteness `0 ≤ I_raw v / R_v v` of normalized local integrals. -/
  normIntegral_nonneg : ∀ v : Place, 0 ≤ rawToricIntegral v / eulerQuotient v

namespace RealEulerToricFactorization

variable {Place : Type*} (R : RealEulerToricFactorization Place)

/-- Real normalized local toric integral `I_norm v = I_raw v / R_v v : ℝ`. -/
def normIntegral (v : Place) : ℝ := R.rawToricIntegral v / R.eulerQuotient v
/-- Complexification `toComplex : EulerToricFactorization Place` via `Complex.ofReal`. -/
def toComplex : EulerToricFactorization Place where
  eulerQuotient v := (R.eulerQuotient v : ℂ)
  rawToricIntegral v := (R.rawToricIntegral v : ℂ)
  eulerQuotient_ne_zero v := Complex.ofReal_ne_zero.mpr (R.eulerQuotient_ne_zero v)
  eventually_unramified := R.eventually_unramified.mono fun _ hv ↦ congrArg Complex.ofReal hv
/-- Pointwise unfolding of `RealEulerToricFactorization.normIntegral`. -/
@[simp] theorem normIntegral_apply (v : Place) :
    R.normIntegral v = R.rawToricIntegral v / R.eulerQuotient v := rfl
/-- Compatibility between `R.toComplex.normIntegral` and `Complex.ofReal (R.normIntegral v)`. -/
theorem toComplex_normIntegral (v : Place) :
    R.toComplex.normIntegral v = (R.normIntegral v : ℂ) := by
  simp only [EulerToricFactorization.normIntegral_apply, toComplex, normIntegral_apply,
    Complex.ofReal_div]
/-- Finite multiplicative support of `R.normIntegral`. -/
theorem hasFiniteMulSupport_normIntegral : HasFiniteMulSupport R.normIntegral := by
  refine (Filter.eventually_cofinite.mp R.eventually_unramified).subset fun v hv ↦ ?_
  rw [Function.mem_mulSupport, normIntegral_apply, Ne, div_eq_one_iff_eq (R.eulerQuotient_ne_zero
    v)]
    at hv
  exact hv
/-- Global restricted product compatibility under complexification `Complex.ofReal`. -/
theorem toComplex_finprod_normIntegral :
    (∏ᶠ v : Place, R.toComplex.normIntegral v) = ((∏ᶠ v : Place, R.normIntegral v : ℝ) : ℂ) := by
  simp only [toComplex_normIntegral]
  exact (map_finprod Complex.ofRealHom R.hasFiniteMulSupport_normIntegral).symm
/-- Nonnegativity `0 ≤ ∏ᶠ v, R.normIntegral v` of the restricted local toric product. -/
theorem finprod_normIntegral_nonneg : 0 ≤ ∏ᶠ v : Place, R.normIntegral v :=
  finprod_nonneg R.normIntegral_nonneg
/-- Strict positivity equivalence: `0 < ∏ᶠ v, R.normIntegral v` iff `∀ v, R.normIntegral v ≠ 0`. -/
theorem finprod_normIntegral_pos_iff :
    0 < (∏ᶠ v : Place, R.normIntegral v) ↔ ∀ v : Place, R.normIntegral v ≠ 0 := by
  rw [lt_iff_le_and_ne]
  refine ⟨fun ⟨_, hne⟩ v hv ↦ hne.symm
    (finprod_eq_zero R.normIntegral v hv R.hasFiniteMulSupport_normIntegral), fun hall ↦ ?_⟩
  exact ⟨R.finprod_normIntegral_nonneg, (finprod_ne_zero hall).symm⟩
/-- **Waldspurger's Central $L$-Value Positivity Theorem (`0 ≤ L(1/2, π_E ⊗ χ)`).** -/
theorem centralValue_nonneg
    {periodNormSq petNorm zetaTwo L_half L_one_eta L_one_Ad : ℝ}
    (hPeriod : 0 ≤ periodNormSq) (hPet : 0 < petNorm) (hζ : 0 < zetaTwo)
    (hη : 0 < L_one_eta) (hAd : 0 < L_one_Ad)
    (hProd : 0 < ∏ᶠ v : Place, R.normIntegral v)
    (hWald : periodNormSq =
      (2 : ℝ)⁻¹ * petNorm * ((zetaTwo * L_half) / (L_one_eta * L_one_Ad)) *
        (∏ᶠ v : Place, R.normIntegral v)) :
    0 ≤ L_half := by
  have hc : 0 < (2 : ℝ)⁻¹ * petNorm * (zetaTwo / (L_one_eta * L_one_Ad)) *
      (∏ᶠ v : Place, R.normIntegral v) :=
    mul_pos (mul_pos (mul_pos (by norm_num) hPet) (div_pos hζ (mul_pos hη hAd))) hProd
  have hmul :
      ((2 : ℝ)⁻¹ * petNorm * (zetaTwo / (L_one_eta * L_one_Ad)) *
        (∏ᶠ v : Place, R.normIntegral v)) * L_half = periodNormSq := by
    rw [hWald]
    ring
  rw [← hmul] at hPeriod
  exact nonneg_of_mul_nonneg_right hPeriod hc
/-- **Reality and Critical-Center Nonnegativity of Complex Central $L$-Values.** -/
theorem complex_centralValue_im_eq_zero_and_re_nonneg
    (toricPeriod L_half : ℂ) {petNorm zetaTwo L_one_eta L_one_Ad : ℝ}
    (hPet : 0 < petNorm) (hζ : 0 < zetaTwo) (hη : 0 < L_one_eta) (hAd : 0 < L_one_Ad)
    (hProd : 0 < ∏ᶠ v : Place, R.normIntegral v)
    (hWald : ((‖toricPeriod‖ ^ 2 : ℝ) : ℂ) =
      (2 : ℂ)⁻¹ * (petNorm : ℂ) *
        (((zetaTwo : ℂ) * L_half) / ((L_one_eta : ℂ) * (L_one_Ad : ℂ))) *
        (∏ᶠ v : Place, R.toComplex.normIntegral v)) :
    L_half.im = 0 ∧ 0 ≤ L_half.re := by
  rw [R.toComplex_finprod_normIntegral] at hWald
  let c : ℝ := (2 : ℝ)⁻¹ * petNorm * (zetaTwo / (L_one_eta * L_one_Ad)) *
    (∏ᶠ v : Place, R.normIntegral v)
  have hc : 0 < c :=
    mul_pos (mul_pos (mul_pos (by norm_num) hPet) (div_pos hζ (mul_pos hη hAd))) hProd
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have h_rearranged : (c : ℂ) * L_half = ((‖toricPeriod‖ ^ 2 : ℝ) : ℂ) := by
    have hcast : (c : ℂ) = (2 : ℂ)⁻¹ * (petNorm : ℂ) *
        ((zetaTwo : ℂ) / ((L_one_eta : ℂ) * (L_one_Ad : ℂ))) *
        ((∏ᶠ v : Place, R.normIntegral v : ℝ) : ℂ) := by
      push_cast [c]
      ring
    rw [hcast, hWald]
    ring
  have hL : L_half = (((‖toricPeriod‖ ^ 2 / c : ℝ)) : ℂ) := by
    apply mul_left_cancel₀ hc_ne
    rw [h_rearranged, Complex.ofReal_div]
    exact (mul_div_cancel₀ _ hc_ne).symm
  rw [hL, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, div_nonneg (sq_nonneg ‖toricPeriod‖) hc.le⟩
/-- **Exact Global Period Nonvanishing Equivalence (`periodNormSq ≠ 0 ↔ L_half ≠ 0 ∧ ...`).** -/
theorem periodNormSq_ne_zero_iff
    {periodNormSq petNorm zetaTwo L_half L_one_eta L_one_Ad : ℝ}
    (hPet : 0 < petNorm) (hζ : 0 < zetaTwo) (hη : 0 < L_one_eta) (hAd : 0 < L_one_Ad)
    (hWald : periodNormSq =
      (2 : ℝ)⁻¹ * petNorm * ((zetaTwo * L_half) / (L_one_eta * L_one_Ad)) *
        (∏ᶠ v : Place, R.normIntegral v)) :
    periodNormSq ≠ 0 ↔ (L_half ≠ 0 ∧ ∀ v : Place, R.normIntegral v ≠ 0) := by
  rw [hWald]
  have hfin : (∏ᶠ v : Place, R.normIntegral v) ≠ 0 ↔ ∀ v : Place, R.normIntegral v ≠ 0 :=
    ⟨fun hp v hv ↦ hp (finprod_eq_zero R.normIntegral v hv R.hasFiniteMulSupport_normIntegral),
      finprod_ne_zero⟩
  simp only [mul_ne_zero_iff, div_ne_zero_iff, hfin]
  have htwo : (2 : ℝ)⁻¹ ≠ 0 := by norm_num
  exact ⟨fun ⟨⟨⟨_, _⟩, ⟨_, hL⟩, _⟩, hall⟩ ↦ ⟨hL, hall⟩,
    fun ⟨hL, hall⟩ ↦ ⟨⟨⟨htwo, hPet.ne'⟩, ⟨hζ.ne', hL⟩, ⟨hη.ne', hAd.ne'⟩⟩, hall⟩⟩

end RealEulerToricFactorization

end EulerianWaldspurger

/-! ### 5. Concrete Arithmetic Witnesses over `ℚ` & Sharpness Counterexamples -/

section ConcreteWitnessesAndSharpness

/-- The dyadic finite place `(2) ∈ HeightOneSpectrum (𝓞 ℚ)` of `ℚ`. -/
def ratPrimeTwoPlace : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2, Nat.prime_two⟩
/-- Over any number field `K` and `b ∈ Kˣ`, `ℍ[K, 1, b]` splits everywhere (`count = 0`). -/
theorem ramifiedPlaceCard_one_left (K : Type) [Field K] [NumberField K] (b : Kˣ) :
    TauCeti.ClassFieldTheory.finiteHilbertSupport K 1 b = ∅ ∧
      infiniteRamifiedSupport K 1 b = ∅ ∧ ramifiedPlaceCard K 1 b = 0 := by
  have hfin : TauCeti.ClassFieldTheory.finiteHilbertSupport K 1 b = ∅ := by
    ext v
    simp only [mem_finiteHilbertSupport_iff_finiteHasseSign_eq_neg_one, finiteHasseSign_one_left,
      Finset.notMem_empty, iff_false]
    decide
  have hinf : infiniteRamifiedSupport K 1 b = ∅ := by
    ext w
    simp only [mem_infiniteRamifiedSupport, infiniteHasseSign_one_left, Finset.notMem_empty,
      iff_false]
    decide
  refine ⟨hfin, hinf, ?_⟩
  simp only [ramifiedPlaceCard, hfin, hinf, Finset.card_empty]
/-- **Witness 1a (Split Quaternion Algebra `ℍ[ℚ, 1, -1]` over `ℚ`).** -/
theorem ramifiedPlaceCard_rat_split :
    TauCeti.ClassFieldTheory.finiteHilbertSupport ℚ 1 (-1) = ∅ ∧
      infiniteRamifiedSupport ℚ 1 (-1) = ∅ ∧ ramifiedPlaceCard ℚ 1 (-1) = 0 :=
  ramifiedPlaceCard_one_left ℚ (-1)
/-- At `Rat.infinitePlace`, Hamilton's quaternion algebra `ℍ[ℚ, -1, -1]` has Hasse sign `-1`. -/
theorem infiniteHasseSign_rat_hamilton : infiniteHasseSign ℚ Rat.infinitePlace (-1) (-1) = -1 := by
  rw [infiniteHasseSign_eq_neg_one_iff_of_isReal ℚ Rat.isReal_infinitePlace (-1) (-1)]
  simp only [Units.val_neg, Units.val_one, map_neg, map_one]
  exact ⟨neg_one_lt_zero, neg_one_lt_zero⟩
/-- The archimedean ramified set of `ℍ[ℚ, -1, -1]` is `{Rat.infinitePlace}`. -/
theorem infiniteRamifiedSupport_rat_hamilton :
    infiniteRamifiedSupport ℚ (-1) (-1) = {Rat.infinitePlace} := by
  ext w
  have hw : w = Rat.infinitePlace := Subsingleton.elim w Rat.infinitePlace
  rw [hw, mem_infiniteRamifiedSupport, Finset.mem_singleton]
  exact iff_of_true infiniteHasseSign_rat_hamilton rfl
/-- At the dyadic place `ratPrimeTwoPlace` of `ℚ`, `ℍ[ℚ, -1, -1]` has local Hasse sign `-1`. -/
theorem finiteHasseSign_rat_two_hamilton :
    finiteHasseSign ℚ ratPrimeTwoPlace (-1) (-1) = -1 := by
  rw [finiteHasseSign_eq_hilbertSymbol, ratPrimeTwoPlace]
  rw [TauCeti.hilbertSymbol_unitAtFinitePlace_rat ⟨2, Nat.prime_two⟩ (-1) (-1)]
  have hneg : Units.map (algebraMap ℚ ℚ_[2]).toMonoidHom (-1 : ℚˣ) = (-1 : ℚ_[2]ˣ) := by
    ext
    simp
  rw [hneg]
  exact TauCeti.hilbertSymbol_neg_one_neg_one_padicTwo
/-- At every odd finite place `v ≠ ratPrimeTwoPlace` of `ℚ`, `ℍ[ℚ, -1, -1]` splits (`= 1`). -/
theorem finiteHasseSign_rat_of_ne_two_hamilton {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ≠ ratPrimeTwoPlace) : finiteHasseSign ℚ v (-1) (-1) = 1 := by
  let ℓ : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v
  have hv_eq : v = (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ℓ :=
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm_apply_apply v).symm
  have hℓ2 : (ℓ : ℕ) ≠ 2 := fun h2 ↦
    hv (hv_eq.trans (congrArg (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm
      (Subtype.ext h2)))
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  have hndvd : ¬ ((ℓ : ℕ) : ℤ) ∣ (-1 : ℤ) := fun hd ↦
    ℓ.2.one_lt.ne' (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp (dvd_neg.mp hd)))
  rw [hv_eq, finiteHasseSign_eq_hilbertSymbol]
  rw [TauCeti.hilbertSymbol_unitAtFinitePlace_rat ℓ (-1) (-1)]
  have hu : Units.map (algebraMap ℚ ℚ_[(ℓ : ℕ)]).toMonoidHom (-1 : ℚˣ) =
      Units.mk0 ((-1 : ℤ) : ℚ_[(ℓ : ℕ)])
        (Int.cast_ne_zero.mpr (by decide : (-1 : ℤ) ≠ 0)) := by
    ext
    simp
  rw [hu]
  exact TauCeti.Padic.hilbertSymbol_intCast_intCast_eq_one hℓ2 hndvd hndvd
/-- The finite Hilbert support of `ℍ[ℚ, -1, -1]` over `ℚ` is `{ratPrimeTwoPlace}`. -/
theorem finiteHilbertSupport_rat_hamilton :
    TauCeti.ClassFieldTheory.finiteHilbertSupport ℚ (-1) (-1) = {ratPrimeTwoPlace} := by
  ext v
  rw [mem_finiteHilbertSupport_iff_finiteHasseSign_eq_neg_one, Finset.mem_singleton]
  by_cases hv : v = ratPrimeTwoPlace
  · rw [hv]
    exact iff_of_true finiteHasseSign_rat_two_hamilton rfl
  · simp only [hv, iff_false]
    rw [finiteHasseSign_rat_of_ne_two_hamilton hv]
    decide
/-- **Witness 1b (Hamilton Quaternion Algebra `ℍ[ℚ, -1, -1]` over `ℚ`).** -/
theorem ramifiedPlaceCard_rat_hamilton :
    ramifiedPlaceCard ℚ (-1) (-1) = 2 ∧ Even (ramifiedPlaceCard ℚ (-1) (-1)) := by
  have hcard : ramifiedPlaceCard ℚ (-1) (-1) = 2 := by
    rw [ramifiedPlaceCard, finiteHilbertSupport_rat_hamilton, infiniteRamifiedSupport_rat_hamilton]
    rw [Finset.card_singleton, Finset.card_singleton]
  exact ⟨hcard, hilbertRamifiedParity ℚ (-1) (-1)⟩
/-- **Witness 2 (Explicit Coherent Global Waldspurger Factorization over `Place = ℕ`).** -/
def natCoherentWaldspurgerExample : RealEulerToricFactorization ℕ where
  eulerQuotient _ := 2
  rawToricIntegral n := if n = 0 then 1 else if n = 1 then 3 else 2
  eulerQuotient_ne_zero _ := by norm_num
  eventually_unramified := by
    rw [Filter.eventually_cofinite]
    refine ({0, 1} : Finset ℕ).finite_toSet.subset fun n hn ↦ ?_
    rw [Set.mem_ofPred_eq] at hn
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    by_contra hnot
    push Not at hnot
    rw [ite_eq_right hnot.1, ite_eq_right hnot.2] at hn
    exact hn rfl
  normIntegral_nonneg n := by
    by_cases h0 : n = 0
    · rw [ite_eq_left h0]
      norm_num
    · rw [ite_eq_right h0]
      by_cases h1 : n = 1
      · rw [ite_eq_left h1]
        norm_num
      · rw [ite_eq_right h1]
        norm_num
/-- Evaluation of `natCoherentWaldspurgerExample`: `∏ᶠ n, I_norm n = 3/4 > 0` and exact
partial-to-completed identity on `S = {0, 1}`. -/
theorem natCoherentWaldspurgerExample_spec :
    (∏ᶠ n : ℕ, natCoherentWaldspurgerExample.normIntegral n) = 3 / 4 ∧
      0 < (∏ᶠ n : ℕ, natCoherentWaldspurgerExample.normIntegral n) ∧
      ((2 : ℂ)⁻¹ * (1 / 3 : ℂ) *
          (∏ n ∈ ({0, 1} : Finset ℕ), natCoherentWaldspurgerExample.toComplex.rawToricIntegral n) =
        (2 : ℂ)⁻¹ * (4 / 3 : ℂ) *
          (∏ᶠ n : ℕ, natCoherentWaldspurgerExample.toComplex.normIntegral n)) := by
  have hS : ∀ n : ℕ,
      natCoherentWaldspurgerExample.toComplex.rawToricIntegral n ≠
        natCoherentWaldspurgerExample.toComplex.eulerQuotient n →
        n ∈ ({0, 1} : Finset ℕ) := fun n hn ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton]
    by_contra hnot
    push Not at hnot
    apply hn
    simp only [RealEulerToricFactorization.toComplex, natCoherentWaldspurgerExample]
    rw [ite_eq_right hnot.1, ite_eq_right hnot.2]
  have hsub : mulSupport natCoherentWaldspurgerExample.normIntegral ⊆
      (({0, 1} : Finset ℕ) : Set ℕ) := fun n hn ↦ by
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    by_contra hnot
    push Not at hnot
    apply hn
    simp only [RealEulerToricFactorization.normIntegral_apply, natCoherentWaldspurgerExample]
    rw [ite_eq_right hnot.1, ite_eq_right hnot.2]
    norm_num
  have hprod : (∏ᶠ n : ℕ, natCoherentWaldspurgerExample.normIntegral n) = 3 / 4 := by
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub, Finset.prod_pair (by decide : (0 : ℕ) ≠ 1)]
    simp only [RealEulerToricFactorization.normIntegral_apply, natCoherentWaldspurgerExample]
    norm_num
  refine ⟨hprod, ?_, ?_⟩
  · rw [hprod]
    norm_num
  · refine natCoherentWaldspurgerExample.toComplex.partial_eq_completed_waldspurger
      ({0, 1} : Finset ℕ) hS (1 / 3 : ℂ) (4 / 3 : ℂ) ?_
    rw [Finset.prod_pair (by decide : (0 : ℕ) ≠ 1)]
    simp only [RealEulerToricFactorization.toComplex, natCoherentWaldspurgerExample]
    norm_num
/-- **Sharpness 1 (Incoherent Gross–Zagier Sign Factorization on `ℚ`).** -/
def ratIncoherentFactorization :
    SaitoTunnellFactorization (HeightOneSpectrum (𝓞 ℚ) ⊕ InfinitePlace ℚ) where
  localRootNumber u := Sum.elim (fun _ ↦ (1 : ℤˣ)) (fun _ ↦ (-1 : ℤˣ)) u
  centralCharNegOne _ := 1
  finiteSupport_localRootNumber := by
    refine (Finset.univ.map Function.Embedding.inr :
      Finset (HeightOneSpectrum (𝓞 ℚ) ⊕ InfinitePlace ℚ)).finite_toSet.subset fun u hu ↦ ?_
    rw [Set.mem_ofPred_eq] at hu
    rcases u with v | w
    · exact absurd rfl hu
    · simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_univ, Function.Embedding.inr_apply,
        true_and]
      exact ⟨w, rfl⟩
  finiteSupport_centralCharNegOne := Set.finite_empty.subset fun _ h ↦ absurd rfl h
  prod_centralCharNegOne := finprod_one
/-- **Sharpness 1 Theorem (`ratIncoherentFactorization_obstruction_and_vanishing`).** -/
theorem ratIncoherentFactorization_obstruction_and_vanishing :
    ratIncoherentFactorization.globalRootNumber = -1 ∧
      ratIncoherentFactorization.IsIncoherent ∧
      (¬ ∃ a b : ℚˣ,
        (∀ v : HeightOneSpectrum (𝓞 ℚ), finiteHasseSign ℚ v a b = 1) ∧
          (∀ w : InfinitePlace ℚ, infiniteHasseSign ℚ w a b = -1)) ∧
      (∀ L_half : ℂ,
        L_half = ((ratIncoherentFactorization.globalRootNumber : ℤ) : ℂ) * L_half →
          L_half = 0) := by
  have hroot : ratIncoherentFactorization.globalRootNumber = -1 := by
    rw [SaitoTunnellFactorization.globalRootNumber_def, ratIncoherentFactorization]
    have hfin : HasFiniteMulSupport (fun _ : HeightOneSpectrum (𝓞 ℚ) ↦ (1 : ℤˣ)) :=
      Set.finite_empty.subset fun _ h ↦ h rfl
    have hinf : HasFiniteMulSupport (fun _ : InfinitePlace ℚ ↦ (-1 : ℤˣ)) := Set.toFinite _
    rw [finprod_sum_elim hfin hinf, finprod_one, one_mul, finprod_unique]
  refine ⟨hroot,
    ratIncoherentFactorization.isIncoherent_iff_globalRootNumber_eq_neg_one.mpr hroot, ?_, ?_⟩
  · refine not_exists_quaternion_matching_incoherent_signs ℚ (fun _ ↦ 1) (fun _ ↦ -1) ?_
    rw [finprod_one, one_mul, Fintype.prod_unique]
  · exact fun L_half hFE ↦
      ratIncoherentFactorization.centralValue_eq_zero_of_globalRootNumber_eq_neg_one hFE hroot
/-- **Sharpness 2a (Coherent Two-Place Quaternion Mismatch on `ℚ`).** -/
theorem rat_coherent_two_place_quaternion_mismatch :
    finiteHasseSign ℚ ratPrimeTwoPlace 1 (-1) ≠
        finiteHasseSign ℚ ratPrimeTwoPlace (-1) (-1) ∧
      infiniteHasseSign ℚ Rat.infinitePlace 1 (-1) ≠
        infiniteHasseSign ℚ Rat.infinitePlace (-1) (-1) := by
  rw [finiteHasseSign_one_left, finiteHasseSign_rat_two_hamilton]
  rw [infiniteHasseSign_one_left, infiniteHasseSign_rat_hamilton]
  exact ⟨by decide, by decide⟩
/-- **Sharpness 2b (Local Saito–Tunnell Obstruction on the Wrong Quaternion Algebra `B'`).** -/
def natWrongQuaternionObstructionExample : RealEulerToricFactorization ℕ where
  eulerQuotient _ := 2
  rawToricIntegral n := if n = 0 ∨ n = 1 then 0 else 2
  eulerQuotient_ne_zero _ := by norm_num
  eventually_unramified := by
    rw [Filter.eventually_cofinite]
    refine ({0, 1} : Finset ℕ).finite_toSet.subset fun n hn ↦ ?_
    rw [Set.mem_ofPred_eq] at hn
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    by_contra hnot
    rw [ite_eq_right hnot] at hn
    exact hn rfl
  normIntegral_nonneg n := by
    by_cases h01 : n = 0 ∨ n = 1
    · rw [ite_eq_left h01]
      norm_num
    · rw [ite_eq_right h01]
      norm_num
/-- **Sharpness 2 Theorem (`natWrongQuaternionObstruction_period_eq_zero`).** -/
theorem natWrongQuaternionObstruction_period_eq_zero :
    natWrongQuaternionObstructionExample.normIntegral 0 = 0 ∧
      natWrongQuaternionObstructionExample.normIntegral 1 = 0 ∧
      (∏ᶠ n : ℕ, natWrongQuaternionObstructionExample.normIntegral n) = 0 ∧
      (2 : ℝ)⁻¹ * (4 : ℝ) * (((2 : ℝ) * (2 : ℝ)) / ((1 : ℝ) * (3 : ℝ))) *
        (∏ᶠ n : ℕ, natWrongQuaternionObstructionExample.normIntegral n) = 0 := by
  have h0 : natWrongQuaternionObstructionExample.normIntegral 0 = 0 := by
    simp only [RealEulerToricFactorization.normIntegral_apply, natWrongQuaternionObstructionExample,
      true_or, ↓reduceIte, zero_div]
  have h1 : natWrongQuaternionObstructionExample.normIntegral 1 = 0 := by
    simp only [RealEulerToricFactorization.normIntegral_apply, natWrongQuaternionObstructionExample,
      or_true, ↓reduceIte, zero_div]
  have hprod : (∏ᶠ n : ℕ, natWrongQuaternionObstructionExample.normIntegral n) = 0 :=
    finprod_eq_zero natWrongQuaternionObstructionExample.normIntegral 0 h0
      natWrongQuaternionObstructionExample.hasFiniteMulSupport_normIntegral
  refine ⟨h0, h1, hprod, ?_⟩
  rw [hprod, mul_zero]

/-- Complex `EulerToricFactorization ℕ` associated with `natCoherentWaldspurgerExample`. -/
def natCoherentComplexEuler : EulerToricFactorization ℕ :=
  natCoherentWaldspurgerExample.toComplex

/-- Complex `EulerToricFactorization ℕ` associated with `natWrongQuaternionObstructionExample`. -/
def natObstructionComplexEuler : EulerToricFactorization ℕ :=
  natWrongQuaternionObstructionExample.toComplex

/-- Everywhere-unramified coherent `SaitoTunnellFactorization` on `ℕ`. -/
def natTrivialCoherentFactorization : SaitoTunnellFactorization ℕ where
  localRootNumber _ := 1
  centralCharNegOne _ := 1
  finiteSupport_localRootNumber := Set.finite_empty.subset fun _ h ↦ h rfl
  finiteSupport_centralCharNegOne := Set.finite_empty.subset fun _ h ↦ h rfl
  prod_centralCharNegOne := finprod_one

/-- Concrete ground witness: `natTrivialCoherentFactorization` is coherent. -/
theorem natTrivialCoherentFactorization_isCoherent :
    natTrivialCoherentFactorization.IsCoherent := by
  rw [natTrivialCoherentFactorization.isCoherent_iff_globalRootNumber_eq_one,
    SaitoTunnellFactorization.globalRootNumber_def]
  exact finprod_one

/-- Singleton-ramified incoherent `SaitoTunnellFactorization` on `ℕ` at `n = 0`. -/
def natSingletonIncoherentFactorization : SaitoTunnellFactorization ℕ where
  localRootNumber n := if n = 0 then -1 else 1
  centralCharNegOne _ := 1
  finiteSupport_localRootNumber := by
    refine ({0} : Finset ℕ).finite_toSet.subset fun n hn ↦ ?_
    rw [Set.mem_ofPred_eq] at hn
    rw [Finset.mem_coe, Finset.mem_singleton]
    by_contra hnot
    rw [ite_eq_right hnot] at hn
    exact hn rfl
  finiteSupport_centralCharNegOne := Set.finite_empty.subset fun _ h ↦ h rfl
  prod_centralCharNegOne := finprod_one

/-- Concrete ground witness: `natSingletonIncoherentFactorization` is incoherent. -/
theorem natSingletonIncoherentFactorization_isIncoherent :
    natSingletonIncoherentFactorization.IsIncoherent := by
  rw [natSingletonIncoherentFactorization.isIncoherent_iff_globalRootNumber_eq_neg_one,
    SaitoTunnellFactorization.globalRootNumber_def]
  have hsub : mulSupport natSingletonIncoherentFactorization.localRootNumber ⊆
      (({0} : Finset ℕ) : Set ℕ) := fun n hn ↦ by
    rw [Finset.mem_coe, Finset.mem_singleton]
    by_contra hnot
    exact hn (by simp [natSingletonIncoherentFactorization, hnot])
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub, Finset.prod_singleton]
  rfl

end ConcreteWitnessesAndSharpness

end Automorphic.GlobalEpsilon
