module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import PaperLib.Computability.QueryComplexity.ApproxDegBenchmarks
public import PaperLib.Computability.QueryComplexity.ApproximateDegreeDual
public import PaperLib.Computability.QueryComplexity.FrequencyDualTruncation

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Frequency-Vector Symmetrization for Tuple Encodings

This module proves multivariate polynomial symmetrization theorems reducing low-degree Boolean
polynomials on item-local tuple encodings to low-degree multivariate polynomials on bounded
frequency vectors:

1. **General `S_N` tuple symmetrization (`exists_mvPoly_tupleSymmetrize`)**: for any item-local
   encoding `encTuple code : (Fin N → Fin R) → BitString (N * m)` and any `p ∈ lowDegree ℝ _ D`,
   there exists `Q : MvPolynomial (Fin R) ℝ` of total degree at most `D` whose value on every
   frequency vector `w : Fin R → ℕ` with `∑ r, w r = N` equals the uniform average of
   `p (encTuple code f)` over all tuples `f` having frequency vector `w`.
2. **Surjectivity reduction (`surj_mvPoly_of_lowDegree`)**: from a degree-`D` approximation to
   `surjFun (2 ^ (b + 1)) b`, obtains `Q : MvPolynomial (Fin (2 ^ b - 1)) ℝ` of total degree at
   most `D` approximating `∀ r, 1 ≤ w r` on `{w | mvWeight w ≤ 2 ^ (b + 1) - 1}`.
3. **$k$-element distinctness reduction (`kED_mvPoly_of_lowDegree`)**: for all `k ≥ 2`, via
   power-sum `S_N × S_N` symmetrization and exact filler-bin completion, reduces any degree-`D`
   approximation to `kEDFun k (2 ^ b) b` to `Q : MvPolynomial (Fin R') ℝ` of total degree at most
   `D` approximating `∀ r, w r < k` on `{w | mvWeight w ≤ 2 ^ b}` for any `R'`.
4. **Base-`B` unary encoding reduction (`baseBUnary_mvPoly_of_lowDegree`)**: reduces any degree-`D`
   approximation on `W_max * (t * B)` bits to a frequency polynomial `Q : MvPolynomial (Fin M) ℝ`
   of total degree at most `D` on `{w | mvWeight w ≤ W_max}`.

## Main definitions

* `PaperLib.QueryComplexity.encTuple`: item-local bitstring encoding of `Fin N → Fin R`.
* `PaperLib.QueryComplexity.tupleFreq`: frequency vector `r ↦ #{i | f i = r}` of a tuple.
* `PaperLib.QueryComplexity.baseBDigit`, `PaperLib.QueryComplexity.baseBCode`: base-`B` unary
  encoding of `Fin (M + 1)` into `BitString (t * B)`.

## Main results

* `PaperLib.QueryComplexity.exists_mvPoly_tupleSymmetrize`: general `S_N` tuple symmetrization.
* `PaperLib.QueryComplexity.surj_mvPoly_of_lowDegree`: frequency reduction for `SURJ`.
* `PaperLib.QueryComplexity.kED_mvPoly_of_lowDegree`: uniform frequency reduction for `kED`
  (`k ≥ 2`).
* `PaperLib.QueryComplexity.baseBUnary_mvPoly_of_lowDegree`: frequency reduction for base-`B`
  unary encodings.

## References

* [A. Ambainis, *Polynomial degree and lower bounds in quantum complexity: Collision and element
  distinctness with small range*, Theory of Computing 1 (2005), pp. 37–46;
  DOI: 10.4086/toc.2005.v001a003]
* [M. Bun, R. Kothari, J. Thaler, *The polynomial method strikes back: tight quantum query bounds
  via dual polynomials*, Theory of Computing 16 (2020), pp. 1–71;
  DOI: 10.4086/toc.2020.v016a010]
* [A. A. Sherstov, *The approximate degree of DNF and CNF formulas*, SIAM J. Comput. 54(3) (2025),
  pp. 702–774; DOI: 10.1137/23M1614536]
-/

public section

open scoped BigOperators
open Finset Cslib Cslib.BitString

namespace PaperLib.QueryComplexity

/-! ### Item-local tuple encodings and frequency vectors -/

/-- Item-local bitstring encoding of a tuple `f : Fin N → Fin R` via per-symbol code
`code : Fin R → BitString m`. -/
def encTuple {N R m : ℕ} (code : Fin R → BitString m) (f : Fin N → Fin R) : BitString (N * m) :=
  fun idx =>
    let ij := finProdFinEquiv.symm idx
    code (f ij.1) ij.2

/-- Frequency vector `r ↦ #{i : Fin N | f i = r}` of a tuple `f : Fin N → Fin R`. -/
def tupleFreq {N R : ℕ} (f : Fin N → Fin R) (r : Fin R) : ℕ :=
  #{i : Fin N | f i = r}

lemma tupleFreq_eq_card_filter {N R : ℕ} (f : Fin N → Fin R) (r : Fin R) :
    tupleFreq f r = #{i : Fin N | f i = r} := by
  rfl

lemma encTuple_apply {N R m : ℕ} (code : Fin R → BitString m) (f : Fin N → Fin R)
    (i : Fin N) (j : Fin m) :
    encTuple code f (finProdFinEquiv (i, j)) = code (f i) j := by
  simp [encTuple]

@[simp]
lemma decodeTuple_encTuple_encodeFin {N b : ℕ} (f : Fin N → Fin (2 ^ b)) :
    decodeTuple N b (encTuple (encodeFin b) f) = f := by
  funext i
  rw [decodeTuple_apply]
  have hbit : (fun j : Fin b => encTuple (encodeFin b) f (finProdFinEquiv (i, j))) =
      encodeFin b (f i) := by
    funext j; exact encTuple_apply (encodeFin b) f i j
  rw [hbit, decodeFin_encodeFin]

@[simp]
lemma tupleFreq_comp_perm {N R : ℕ} (f : Fin N → Fin R) (π : Equiv.Perm (Fin N)) (r : Fin R) :
    tupleFreq (f ∘ π) r = tupleFreq f r := by
  simp only [tupleFreq]
  refine Finset.card_bij (fun i _ => π i)
    (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h => π.injective h)
    (fun j hj => ⟨π.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa using (Finset.mem_filter.mp hj).2⟩, by simp⟩)

@[simp]
lemma sum_tupleFreq {N R : ℕ} (f : Fin N → Fin R) :
    ∑ r : Fin R, tupleFreq f r = N := by
  simp only [tupleFreq]
  have h := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ) (f := f)
    (fun _ _ => Finset.mem_univ _)
  simpa [Fintype.card_fin] using h.symm

lemma exists_tuple_with_freq {N R : ℕ} (w : Fin R → ℕ) (hw : ∑ r : Fin R, w r = N) :
    ∃ f : Fin N → Fin R, tupleFreq f = w := by
  classical
  have hcard : Fintype.card (Σ r : Fin R, Fin (w r)) = Fintype.card (Fin N) := by
    simp [Fintype.card_sigma, hw]
  let e : Fin N ≃ Σ r : Fin R, Fin (w r) := (Fintype.equivOfCardEq hcard).symm
  refine ⟨fun i => (e i).1, funext fun r => ?_⟩
  simp only [tupleFreq]
  refine Finset.card_bij
    (t := Finset.univ.filter fun p : Σ r' : Fin R, Fin (w r') => p.1 = r)
    (fun i _ => e i)
    (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h => e.injective h)
    (fun p hp => ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa using (Finset.mem_filter.mp hp).2⟩, by simp⟩) |>.trans ?_
  have hbij : #{p : Σ r' : Fin R, Fin (w r') | p.1 = r} = Fintype.card (Fin (w r)) := by
    refine Finset.card_bij
      (s := Finset.univ.filter fun p : Σ r' : Fin R, Fin (w r') => p.1 = r)
      (t := (Finset.univ : Finset (Fin (w r))))
      (fun p hp => (Finset.mem_filter.mp hp).2 ▸ p.2)
      (fun _ _ => Finset.mem_univ _)
      (fun p hp q hq heq => by
        rcases p with ⟨r1, j1⟩; rcases q with ⟨r2, j2⟩
        have hr1 : r1 = r := (Finset.mem_filter.mp hp).2
        have hr2 : r2 = r := (Finset.mem_filter.mp hq).2
        subst hr1; subst hr2
        exact Sigma.ext rfl (heq_of_eq heq))
      (fun j _ => ⟨⟨r, j⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
  simpa [Fintype.card_fin] using hbij

/-! ### Combinatorial `S_N` fiber counting and falling-factorial polynomials -/

private lemma card_perm_eq_tuple {N R : ℕ} (f₀ f : Fin N → Fin R)
    (heq : tupleFreq f = tupleFreq f₀) :
    #{π : Equiv.Perm (Fin N) | f₀ ∘ π = f} = ∏ r : Fin R, (tupleFreq f₀ r).factorial := by
  classical
  let e : {π : Equiv.Perm (Fin N) // f₀ ∘ π = f} ≃
      (∀ r : Fin R, {i : Fin N // f i = r} ≃ {j : Fin N // f₀ j = r}) :=
    { toFun := fun ⟨π, hπ⟩ r =>
        { toFun := fun ⟨i, hi⟩ => ⟨π i, by simpa [Function.comp_apply, ← hi] using congr_fun hπ i⟩
          invFun := fun ⟨j, hj⟩ => ⟨π.symm j, by
            have := congr_fun hπ (π.symm j)
            simpa [Function.comp_apply, hj] using this.symm⟩
          left_inv := fun ⟨i, _⟩ => Subtype.ext (π.symm_apply_apply i)
          right_inv := fun ⟨j, _⟩ => Subtype.ext (π.apply_symm_apply j) }
      invFun := fun g =>
        ⟨{ toFun := fun i => (g (f i) ⟨i, rfl⟩).1
           invFun := fun j => ((g (f₀ j)).symm ⟨j, rfl⟩).1
           left_inv := fun i => by
             have hcast : ∀ {r₁ r₂ : Fin R} (hr : r₁ = r₂) (x : {j : Fin N // f₀ j = r₁}),
                 ((g r₂).symm ⟨x.1, x.2.trans hr⟩).1 = ((g r₁).symm x).1 := by
               rintro r _ rfl x; rfl
             have hf : f₀ (g (f i) ⟨i, rfl⟩).1 = f i := (g (f i) ⟨i, rfl⟩).2
             have h1 := hcast hf.symm (g (f i) ⟨i, rfl⟩)
             simpa using h1
           right_inv := fun j => by
             have hcast : ∀ {r₁ r₂ : Fin R} (hr : r₁ = r₂) (x : {i : Fin N // f i = r₁}),
                 (g r₂ ⟨x.1, x.2.trans hr⟩).1 = (g r₁ x).1 := by
               rintro r _ rfl x; rfl
             have hf : f ((g (f₀ j)).symm ⟨j, rfl⟩).1 = f₀ j := ((g (f₀ j)).symm ⟨j, rfl⟩).2
             have h1 := hcast hf.symm ((g (f₀ j)).symm ⟨j, rfl⟩)
             simpa using h1 },
          funext fun i => (g (f i) ⟨i, rfl⟩).2⟩
      left_inv := fun ⟨π, _⟩ => Subtype.ext (Equiv.ext fun _ => rfl)
      right_inv := fun g => funext fun r => Equiv.ext fun ⟨i, hi⟩ => by
        subst hi; rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi]
  refine Finset.prod_congr rfl fun r _ => ?_
  have h1 : Fintype.card {i : Fin N // f i = r} = tupleFreq f₀ r := by
    rw [Fintype.card_subtype, ← congr_fun heq r]; rfl
  have h2 : Fintype.card {j : Fin N // f₀ j = r} = tupleFreq f₀ r := by
    rw [Fintype.card_subtype]; rfl
  let eqv := Fintype.equivOfCardEq (h1.trans h2.symm)
  have hc := Fintype.card_congr (Equiv.equivCongr eqv (Equiv.refl {j : Fin N // f₀ j = r}))
  rw [hc, Fintype.card_perm, h2]

private lemma sum_freq_eq_perm_avg {N R : ℕ} (w : Fin R → ℕ) (f₀ : Fin N → Fin R)
    (hf₀ : tupleFreq f₀ = w) (h : (Fin N → Fin R) → ℝ) :
    let Fw := Finset.univ.filter (fun f : Fin N → Fin R => tupleFreq f = w)
    (∑ f ∈ Fw, h f) / (Fw.card : ℝ) =
      (∑ π : Equiv.Perm (Fin N), h (f₀ ∘ π)) / (N.factorial : ℝ) := by
  classical
  intro Fw
  set C : ℕ := ∏ r : Fin R, (w r).factorial
  have hC_pos : 0 < C := Finset.prod_pos fun _ _ => Nat.factorial_pos _
  have hfib : ∀ f ∈ Fw, #{π : Equiv.Perm (Fin N) | f₀ ∘ π = f} = C := fun f hf => by
    have h1 := card_perm_eq_tuple f₀ f ((Finset.mem_filter.mp hf).2.trans hf₀.symm)
    simpa only [C, hf₀] using h1
  have hsum_perm : ∑ π : Equiv.Perm (Fin N), h (f₀ ∘ π) = (C : ℝ) * ∑ f ∈ Fw, h f := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Fw)
      (g := fun π : Equiv.Perm (Fin N) => f₀ ∘ π)
      (fun π _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        ext r; rw [tupleFreq_comp_perm, hf₀]⟩)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [Finset.sum_congr rfl fun π hπ => by rw [(Finset.mem_filter.mp hπ).2],
      Finset.sum_const, hfib f hf, nsmul_eq_mul]
  have hcard_perm : (N.factorial : ℝ) = (C : ℝ) * (Fw.card : ℝ) := by
    have hnat : N.factorial = C * Fw.card := by
      have h1 := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Fw)
        (f := fun π : Equiv.Perm (Fin N) => f₀ ∘ π)
        (fun π _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          ext r; rw [tupleFreq_comp_perm, hf₀]⟩)
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h1
      rw [h1, Finset.sum_congr rfl fun f hf => hfib f hf, Finset.sum_const, smul_eq_mul, mul_comm]
    exact_mod_cast hnat
  have hFw_pos : 0 < Fw.card := Finset.card_pos.mpr
    ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₀⟩⟩
  rw [hsum_perm, hcard_perm]
  have hCne : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC_pos.ne'
  have hFne : (Fw.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hFw_pos.ne'
  field_simp [hCne, hFne]

private lemma card_perm_restrict_eq {N : ℕ} (I : Finset (Fin N)) (e : {i // i ∈ I} ↪ Fin N) :
    #{π : Equiv.Perm (Fin N) | ∀ i : {i // i ∈ I}, π i.1 = e i} = (N - I.card).factorial := by
  classical
  let img : Finset (Fin N) := Finset.univ.image e
  have himg_card : img.card = I.card := by
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_coe]
  have hcompl_card : Fintype.card {j : Fin N // j ∉ I} = Fintype.card {j : Fin N // j ∉ img} := by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, himg_card]
  have hcard_c : Fintype.card {j : Fin N // j ∉ I} = N - I.card := by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  let φ : {π : Equiv.Perm (Fin N) // ∀ i : {i // i ∈ I}, π i.1 = e i} ≃
      ({j : Fin N // j ∉ I} ≃ {j : Fin N // j ∉ img}) :=
    { toFun := fun ⟨π, hπ⟩ =>
        { toFun := fun ⟨j, hj⟩ => ⟨π j, fun hmem => by
            obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
            have hEq : π i.1 = π j := (hπ i).trans hi
            exact hj (π.injective hEq ▸ i.2)⟩
          invFun := fun ⟨k, hk⟩ => ⟨π.symm k, fun hmem => by
            have h1 := hπ ⟨π.symm k, hmem⟩
            simp only [Equiv.apply_symm_apply] at h1
            exact hk (Finset.mem_image.mpr ⟨⟨π.symm k, hmem⟩, Finset.mem_univ _, h1.symm⟩)⟩
          left_inv := fun ⟨j, _⟩ => Subtype.ext (π.symm_apply_apply j)
          right_inv := fun ⟨k, _⟩ => Subtype.ext (π.apply_symm_apply k) }
      invFun := fun ψ =>
        ⟨{ toFun := fun j => if h : j ∈ I then e ⟨j, h⟩ else (ψ ⟨j, h⟩).1
           invFun := fun k =>
             if h : k ∈ img then (Classical.choose (Finset.mem_image.mp h)).1
             else (ψ.symm ⟨k, h⟩).1
           left_inv := fun j => by
             by_cases hj : j ∈ I
             · have hmem : e ⟨j, hj⟩ ∈ img := Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩
               simp only [hj, ↓reduceDIte, hmem]
               have hspec := (Classical.choose_spec (Finset.mem_image.mp hmem)).2
               exact congrArg Subtype.val (e.injective hspec)
             · have hnot : (ψ ⟨j, hj⟩).1 ∉ img := (ψ ⟨j, hj⟩).2
               simp only [hj, ↓reduceDIte, hnot]
               have h1 : ψ.symm ⟨(ψ ⟨j, hj⟩).1, hnot⟩ = ⟨j, hj⟩ := by
                 have : (⟨(ψ ⟨j, hj⟩).1, hnot⟩ : {k : Fin N // k ∉ img}) = ψ ⟨j, hj⟩ := rfl
                 rw [this, ψ.symm_apply_apply]
               exact congrArg Subtype.val h1
           right_inv := fun k => by
             by_cases hk : k ∈ img
             · have hi : e (Classical.choose (Finset.mem_image.mp hk)) = k :=
                 (Classical.choose_spec (Finset.mem_image.mp hk)).2
               have hmemI : (Classical.choose (Finset.mem_image.mp hk)).1 ∈ I :=
                 (Classical.choose (Finset.mem_image.mp hk)).2
               simp only [hk, ↓reduceDIte, hmemI]
               exact hi
             · have hnot : (ψ.symm ⟨k, hk⟩).1 ∉ I := (ψ.symm ⟨k, hk⟩).2
               simp only [hk, ↓reduceDIte, hnot]
               have h1 : ψ ⟨(ψ.symm ⟨k, hk⟩).1, hnot⟩ = ⟨k, hk⟩ := by
                 have : (⟨(ψ.symm ⟨k, hk⟩).1, hnot⟩ : {j : Fin N // j ∉ I}) = ψ.symm ⟨k, hk⟩ := rfl
                 rw [this, ψ.apply_symm_apply]
               exact congrArg Subtype.val h1 },
          fun ⟨i, hi⟩ => by simp [hi]⟩
      left_inv := fun ⟨π, hπ⟩ => Subtype.ext (Equiv.ext fun j => by
        by_cases hj : j ∈ I
        · simp [hj, hπ ⟨j, hj⟩]
        · simp [hj])
      right_inv := fun ψ => Equiv.ext fun ⟨j, hj⟩ => by simp [hj] }
  rw [← Fintype.card_subtype, Fintype.card_congr φ]
  let eqv := Fintype.equivOfCardEq hcompl_card
  rw [Fintype.card_congr (Equiv.equivCongr eqv (Equiv.refl _)), Fintype.card_perm,
    ← hcompl_card, hcard_c]

private lemma card_perm_pattern {N R : ℕ} (f₀ : Fin N → Fin R) (I : Finset (Fin N))
    (a : {i // i ∈ I} → Fin R) :
    #{π : Equiv.Perm (Fin N) | ∀ i : {i // i ∈ I}, f₀ (π i.1) = a i} =
      (N - I.card).factorial *
        ∏ r : Fin R, (tupleFreq f₀ r).descFactorial #{i : {i // i ∈ I} | a i = r} := by
  classical
  let E := {e : {i // i ∈ I} ↪ Fin N // ∀ i, f₀ (e i) = a i}
  have hfib : #{π : Equiv.Perm (Fin N) | ∀ i : {i // i ∈ I}, f₀ (π i.1) = a i} =
      (N - I.card).factorial * Fintype.card E := by
    let proj : {π : Equiv.Perm (Fin N) // ∀ i : {i // i ∈ I}, f₀ (π i.1) = a i} → E :=
      fun ⟨π, hπ⟩ => ⟨⟨fun i => π i.1, fun x y h => Subtype.ext (π.injective h)⟩, hπ⟩
    rw [← Fintype.card_subtype, ← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (t := Finset.univ) (f := proj)
        (fun _ _ => Finset.mem_univ _)]
    have hterm : ∀ e : E, #{p : {π : Equiv.Perm (Fin N) // ∀ i : {i // i ∈ I}, f₀ (π i.1) = a i} |
        proj p = e} = (N - I.card).factorial := by
      intro e
      rw [← card_perm_restrict_eq I e.1]
      refine Finset.card_bij (fun p _ => p.1)
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by
          have h1 := congrArg (fun x : E => x.1 i) (Finset.mem_filter.mp hp).2
          exact h1⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun π hπ => ?_)
      have hπe : ∀ i : {i // i ∈ I}, π i.1 = e.1 i := (Finset.mem_filter.mp hπ).2
      refine ⟨⟨π, fun i => by rw [hπe i, e.2 i]⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Subtype.ext (Function.Embedding.ext hπe)⟩, rfl⟩
    rw [Finset.sum_congr rfl fun e _ => hterm e, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_comm]
  rw [hfib]; congr 1
  let ψ : E ≃ (∀ r : Fin R, {i : {i // i ∈ I} // a i = r} ↪ {j : Fin N // f₀ j = r}) :=
    { toFun := fun ⟨e, he⟩ r =>
        ⟨fun ⟨i, hi⟩ => ⟨e i, (he i).trans hi⟩, fun x y h =>
          Subtype.ext (e.injective (congrArg Subtype.val h))⟩
      invFun := fun g =>
        ⟨⟨fun i => (g (a i) ⟨i, rfl⟩).1, fun x y h => by
            have hx := (g (a x) ⟨x, rfl⟩).2
            have hy := (g (a y) ⟨y, rfl⟩).2
            have ha : a x = a y := hx.symm.trans ((congrArg f₀ h).trans hy)
            have hcast : ∀ {r₁ r₂ : Fin R} (hr : r₁ = r₂) (u : {i : {i // i ∈ I} // a i = r₁}),
                (g r₂ ⟨u.1, u.2.trans hr⟩).1 = (g r₁ u).1 := by rintro r _ rfl u; rfl
            have hsub : g (a y) ⟨x, ha⟩ = g (a y) ⟨y, rfl⟩ :=
              Subtype.ext ((hcast ha ⟨x, rfl⟩).trans h)
            exact congrArg Subtype.val ((g (a y)).injective hsub)⟩,
          fun i => (g (a i) ⟨i, rfl⟩).2⟩
      left_inv := fun ⟨e, _⟩ => Subtype.ext (Function.Embedding.ext fun _ => rfl)
      right_inv := fun g => funext fun r => Function.Embedding.ext fun ⟨i, hi⟩ => by
        subst hi; rfl }
  rw [Fintype.card_congr ψ, Fintype.card_pi]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [Fintype.card_embedding_eq, Fintype.card_subtype, Fintype.card_subtype]
  rfl

private lemma mvTotalDegree_sub_le {σ : Type*} (p q : MvPolynomial σ ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  have hneg : (-q).totalDegree ≤ q.totalDegree := by
    have heq : (-q : MvPolynomial σ ℝ) = MvPolynomial.C (-1 : ℝ) * q := by simp
    rw [heq]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add])
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max_left _ hneg)

/-- Multivariate falling-factorial polynomial `∏_{j < k} (X r - j)` of total degree at most `k`. -/
private noncomputable def mvDescPoly {R : ℕ} (r : Fin R) (k : ℕ) : MvPolynomial (Fin R) ℝ :=
  ∏ j ∈ Finset.range k, (MvPolynomial.X r - MvPolynomial.C (j : ℝ))

private lemma mvDescPoly_totalDegree_le {R : ℕ} (r : Fin R) (k : ℕ) :
    (mvDescPoly r k).totalDegree ≤ k := by
  refine (MvPolynomial.totalDegree_finsetProd (Finset.range k)
    (fun j : ℕ => (MvPolynomial.X r - MvPolynomial.C (j : ℝ) : MvPolynomial (Fin R) ℝ))).trans ?_
  calc ∑ j ∈ Finset.range k,
          ((MvPolynomial.X r - MvPolynomial.C (j : ℝ) : MvPolynomial (Fin R) ℝ)).totalDegree
      ≤ ∑ _j ∈ Finset.range k, 1 := Finset.sum_le_sum fun j _ =>
        (mvTotalDegree_sub_le _ _).trans
          (max_le (MvPolynomial.totalDegree_X (R := ℝ) r).le
            (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1))
    _ = k := by simp

private lemma mvDescPoly_eval {R : ℕ} (r : Fin R) (k : ℕ) (w : Fin R → ℕ) :
    MvPolynomial.eval (fun s => (w s : ℝ)) (mvDescPoly r k) = ((w r).descFactorial k : ℝ) := by
  simp only [mvDescPoly, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
    by_cases hkw : k ≤ w r
    · rw [Nat.cast_mul, Nat.cast_sub hkw]; ring
    · have h0 : (w r).descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      have h1 : w r - k = 0 := by omega
      simp [h0, h1]

/-- **General `S_N` tuple symmetrization**: for any item-local encoding
`encTuple code : (Fin N → Fin R) → BitString (N * m)` and any `p ∈ lowDegree ℝ (Fin (N * m)) D`,
there exists `Q : MvPolynomial (Fin R) ℝ` with `Q.totalDegree ≤ D` such that for every frequency
vector `w : Fin R → ℕ` summing to `N`, `Q(w)` equals the average of `p (encTuple code f)` over
all tuples `f` with frequency vector `w`. -/
theorem exists_mvPoly_tupleSymmetrize {N R m D : ℕ} (code : Fin R → BitString m)
    {p : BitString (N * m) → ℝ} (hp : p ∈ lowDegree ℝ (Fin (N * m)) D) :
    ∃ Q : MvPolynomial (Fin R) ℝ, Q.totalDegree ≤ D ∧
      ∀ (w : Fin R → ℕ), (∑ r : Fin R, w r = N) →
        let Fw := Finset.univ.filter (fun f : Fin N → Fin R => tupleFreq f = w)
        MvPolynomial.eval (fun r => (w r : ℝ)) Q =
          (∑ f ∈ Fw, p (encTuple code f)) / (Fw.card : ℝ) := by
  classical
  -- First prove for a single Fourier character `chi ℝ S` with `#S ≤ D`.
  have hchar : ∀ S : Finset (Fin (N * m)), #S ≤ D →
      ∃ Q : MvPolynomial (Fin R) ℝ, Q.totalDegree ≤ D ∧
        ∀ (w : Fin R → ℕ), (∑ r : Fin R, w r = N) →
          let Fw := Finset.univ.filter (fun f : Fin N → Fin R => tupleFreq f = w)
          MvPolynomial.eval (fun r => (w r : ℝ)) Q =
            (∑ f ∈ Fw, chi ℝ S (encTuple code f)) / (Fw.card : ℝ) := by
    intro S hSD
    let I : Finset (Fin N) := S.image (fun idx => (finProdFinEquiv.symm idx).1)
    have hI_le : I.card ≤ D := Finset.card_image_le.trans hSD
    have hI_le_N : I.card ≤ N := by
      simpa [Fintype.card_fin] using Finset.card_le_univ I
    let g : Fin N → Fin R → ℝ := fun i r =>
      ∏ idx ∈ S with (finProdFinEquiv.symm idx).1 = i,
        signVal (code r (finProdFinEquiv.symm idx).2)
    have hchi_eq : ∀ f : Fin N → Fin R,
        chi ℝ S (encTuple code f) = ∏ i ∈ I, g i (f i) := by
      intro f
      rw [chi_eq_prod_signVal]
      rw [← Finset.prod_fiberwise_of_maps_to (s := S) (t := I)
        (g := fun idx => (finProdFinEquiv.symm idx).1)
        (fun idx hidx => Finset.mem_image_of_mem _ hidx)]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun idx hidx => ?_
      have hi := (Finset.mem_filter.mp hidx).2
      simp only [encTuple, hi]
    let Q : MvPolynomial (Fin R) ℝ :=
      MvPolynomial.C ((N.descFactorial I.card : ℝ)⁻¹) *
        ∑ a : {i // i ∈ I} → Fin R,
          MvPolynomial.C (∏ i : {i // i ∈ I}, g i.1 (a i)) *
            ∏ r : Fin R, mvDescPoly r #{i : {i // i ∈ I} | a i = r}
    refine ⟨Q, ?_, ?_⟩
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine MvPolynomial.totalDegree_finsetSum_le fun a _ => ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      calc ∑ r : Fin R, (mvDescPoly r #{i : {i // i ∈ I} | a i = r}).totalDegree
          ≤ ∑ r : Fin R, #{i : {i // i ∈ I} | a i = r} :=
            Finset.sum_le_sum fun r _ => mvDescPoly_totalDegree_le r _
        _ = Fintype.card {i // i ∈ I} := by
            have h := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
              (f := a) (fun _ _ => Finset.mem_univ _)
            simpa using h.symm
        _ = I.card := Fintype.card_coe I
        _ ≤ D := hI_le
    · intro w hw
      dsimp only
      obtain ⟨f₀, hf₀⟩ := exists_tuple_with_freq w hw
      rw [sum_freq_eq_perm_avg w f₀ hf₀ (fun f => chi ℝ S (encTuple code f))]
      have hsum_expand : ∑ π : Equiv.Perm (Fin N), chi ℝ S (encTuple code (f₀ ∘ π)) =
          ∑ a : {i // i ∈ I} → Fin R, (∏ i : {i // i ∈ I}, g i.1 (a i)) *
            (#{π : Equiv.Perm (Fin N) | ∀ i : {i // i ∈ I}, f₀ (π i.1) = a i} : ℝ) := by
        have hstep : ∀ π : Equiv.Perm (Fin N),
            chi ℝ S (encTuple code (f₀ ∘ π)) =
              ∑ a : {i // i ∈ I} → Fin R, (∏ i : {i // i ∈ I}, g i.1 (a i)) *
                if ∀ i : {i // i ∈ I}, f₀ (π i.1) = a i then (1 : ℝ) else 0 := by
          intro π
          rw [hchi_eq (f₀ ∘ π)]
          let a₀ : {i // i ∈ I} → Fin R := fun i => f₀ (π i.1)
          rw [Finset.sum_eq_single a₀]
          · have hite : (if ∀ i : {i // i ∈ I}, f₀ (π i.1) = a₀ i then (1 : ℝ) else 0) = 1 := by
              simp [a₀]
            rw [hite, mul_one]
            exact (Finset.prod_coe_sort I fun i => g i (f₀ (π i))).symm
          · intro a _ hne
            have hnot : ¬ ∀ i : {i // i ∈ I}, f₀ (π i.1) = a i := fun hall =>
              hne (funext fun i => (hall i).symm)
            have hite : (if ∀ i : {i // i ∈ I}, f₀ (π i.1) = a i then (1 : ℝ) else 0) = 0 := by
              split_ifs; rfl
            rw [hite, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          nsmul_eq_mul, mul_one]
      rw [hsum_expand]
      simp only [Q, map_mul, MvPolynomial.eval_C, map_sum, map_prod, mvDescPoly_eval]
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [card_perm_pattern f₀ I a, hf₀]
      have hfac_eq : (N.factorial : ℝ) =
          ((N - I.card).factorial : ℝ) * (N.descFactorial I.card : ℝ) := by
        have hnat : N.factorial = (N - I.card).factorial * N.descFactorial I.card := by
          have h1 := Nat.descFactorial_eq_factorial_mul_choose N I.card
          have h2 := Nat.choose_mul_factorial_mul_factorial hI_le_N
          rw [h1]; linarith
        exact_mod_cast hnat
      have hne1 : ((N - I.card).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne2 : (N.descFactorial I.card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hI_le_N).ne'
      rw [hfac_eq]
      push_cast
      field_simp [hne1, hne2]
  choose Q_S hQ_deg hQ_eval using hchar
  let lowS : Finset (Finset (Fin (N * m))) := Finset.univ.filter (fun S => #S ≤ D)
  let Q' : MvPolynomial (Fin R) ℝ :=
    ∑ S ∈ lowS.attach, MvPolynomial.C (fourierCoeff p S.1) * Q_S S.1 (Finset.mem_filter.mp S.2).2
  refine ⟨Q', ?_, ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun S _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact hQ_deg S.1 (Finset.mem_filter.mp S.2).2
  · intro w hw
    have hlow := (mem_lowDegree_iff_fourierCoeff_eq_zero (f := p)).mp hp
    have hp_exp : ∀ x : BitString (N * m),
        p x = ∑ S ∈ lowS, fourierCoeff p S * chi ℝ S x := by
      intro x
      rw [← sum_fourierCoeff_mul_chi p x]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun S _ hnot => ?_
      have hgt : D < #S := by
        simp only [lowS, Finset.mem_filter, Finset.mem_univ, true_and] at hnot; omega
      simp [hlow S hgt]
    simp only [Q', map_sum, map_mul, MvPolynomial.eval_C]
    rw [Finset.sum_congr rfl fun S _ => by rw [hQ_eval S.1 (Finset.mem_filter.mp S.2).2 w hw]]
    rw [Finset.sum_attach lowS (fun S => fourierCoeff p S *
      ((∑ f ∈ Finset.univ.filter (fun f : Fin N → Fin R => tupleFreq f = w),
        chi ℝ S (encTuple code f)) /
      (#{f : Fin N → Fin R | tupleFreq f = w} : ℝ)))]
    have hpull : ∀ S : Finset (Fin (N * m)),
        fourierCoeff p S *
          ((∑ f ∈ Finset.univ.filter (fun f : Fin N → Fin R => tupleFreq f = w),
            chi ℝ S (encTuple code f)) /
          (#{f : Fin N → Fin R | tupleFreq f = w} : ℝ)) =
        (∑ f ∈ Finset.univ.filter (fun f : Fin N → Fin R => tupleFreq f = w),
          fourierCoeff p S * chi ℝ S (encTuple code f)) /
        (#{f : Fin N → Fin R | tupleFreq f = w} : ℝ) := fun S => by
      rw [← Finset.mul_sum, mul_div_assoc]
    simp_rw [hpull, ← Finset.sum_div]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun f _ => (hp_exp (encTuple code f)).symm

/-! ### Substituting the dummy-bin coordinate -/

private noncomputable def subLastVar {R' : ℕ} (N : ℕ) (Q : MvPolynomial (Fin (R' + 1)) ℝ) :
    MvPolynomial (Fin R') ℝ :=
  MvPolynomial.aeval (fun i : Fin (R' + 1) =>
    if h : i.1 < R' then MvPolynomial.X ⟨i.1, h⟩
    else MvPolynomial.C (N : ℝ) - ∑ r : Fin R', MvPolynomial.X r) Q

private lemma subLastVar_totalDegree_le {R' : ℕ} (N : ℕ) (Q : MvPolynomial (Fin (R' + 1)) ℝ) :
    (subLastVar N Q).totalDegree ≤ Q.totalDegree := by
  classical
  let φ : Fin (R' + 1) → MvPolynomial (Fin R') ℝ := fun i =>
    if h : i.1 < R' then MvPolynomial.X ⟨i.1, h⟩
    else MvPolynomial.C (N : ℝ) - ∑ r : Fin R', MvPolynomial.X r
  have hφ_deg : ∀ i : Fin (R' + 1), (φ i).totalDegree ≤ 1 := by
    intro i; dsimp only [φ]; split_ifs
    · exact (MvPolynomial.totalDegree_X _).le
    · refine (mvTotalDegree_sub_le _ _).trans
        (max_le (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1) ?_)
      exact MvPolynomial.totalDegree_finsetSum_le fun r _ => (MvPolynomial.totalDegree_X r).le
  change (MvPolynomial.aeval φ Q).totalDegree ≤ Q.totalDegree
  rw [Q.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun d hd => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  have hprod : (d.prod fun i e => φ i ^ e).totalDegree ≤ ∑ i : Fin (R' + 1), d i := by
    rw [Finsupp.prod]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ i ∈ d.support, (φ i ^ d i).totalDegree
        ≤ ∑ i ∈ d.support, d i * (φ i).totalDegree :=
          Finset.sum_le_sum fun i _ => MvPolynomial.totalDegree_pow _ _
      _ ≤ ∑ i ∈ d.support, d i :=
          Finset.sum_le_sum fun i _ => by
            have := Nat.mul_le_mul_left (d i) (hφ_deg i); simpa using this
      _ ≤ ∑ i : Fin (R' + 1), d i := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  exact hprod.trans (by simpa [Finsupp.sum_fintype] using MvPolynomial.le_totalDegree hd)

private lemma subLastVar_eval {R' : ℕ} (N : ℕ) (Q : MvPolynomial (Fin (R' + 1)) ℝ)
    (w : Fin R' → ℕ) (hw : ∑ r : Fin R', w r ≤ N) :
    let wExt : Fin (R' + 1) → ℕ := fun i =>
      if h : i.1 < R' then w ⟨i.1, h⟩ else N - ∑ r : Fin R', w r
    MvPolynomial.eval (fun r => (w r : ℝ)) (subLastVar N Q) =
      MvPolynomial.eval (fun i => (wExt i : ℝ)) Q := by
  intro wExt
  simp only [subLastVar]
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp only [map_add, ihp, ihq]
  | mul_X p i ih =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, ih]
    congr 1; dsimp only [wExt]; split_ifs
    · simp
    · simp only [map_sub, MvPolynomial.eval_C, map_sum, MvPolynomial.eval_X]
      rw [Nat.cast_sub hw, Nat.cast_sum]

/-! ### Reduction 1: Surjectivity (`SURJ_{2^(b+1), 2^b}`) -/

/-- **Surjectivity frequency reduction**: if `p ∈ lowDegree ℝ (Fin (2^(b+1) * b)) D`
`ε`-approximates `surjFun (2^(b+1)) b`, then there exists `Q : MvPolynomial (Fin (2^b - 1)) ℝ`
with `Q.totalDegree ≤ D` that `ε`-approximates `decide (∀ r, 1 ≤ (w r).1)` on all
`w : Fin (2^b - 1) → Fin (T + 1)` with `mvWeight w ≤ 2^(b+1) - 1`. -/
theorem surj_mvPoly_of_lowDegree {b D T : ℕ} {ε : ℝ}
    {p : BitString (2 ^ (b + 1) * b) → ℝ} (hp : p ∈ lowDegree ℝ (Fin (2 ^ (b + 1) * b)) D)
    (happrox : ∀ x, |p x - signVal (surjFun (2 ^ (b + 1)) b x)| ≤ ε) :
    ∃ Q : MvPolynomial (Fin (2 ^ b - 1)) ℝ, Q.totalDegree ≤ D ∧
      ∀ w : Fin (2 ^ b - 1) → Fin (T + 1), mvWeight w ≤ 2 ^ (b + 1) - 1 →
        |MvPolynomial.eval (fun r => ((w r).1 : ℝ)) Q -
          signVal (decide (∀ r : Fin (2 ^ b - 1), 1 ≤ (w r).1))| ≤ ε := by
  have h2b_pos : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  set R' := 2 ^ b - 1
  have hR'_succ : R' + 1 = 2 ^ b := by omega
  let eFin : Fin (R' + 1) ≃ Fin (2 ^ b) := finCongr hR'_succ
  obtain ⟨Q₀, hQ₀_deg, hQ₀_eval⟩ :=
    exists_mvPoly_tupleSymmetrize (N := 2 ^ (b + 1)) (R := R' + 1) (m := b)
      (fun r => encodeFin b (eFin r)) hp
  refine ⟨subLastVar (2 ^ (b + 1)) Q₀, (subLastVar_totalDegree_le _ _).trans hQ₀_deg, ?_⟩
  intro w hw
  have hw_le : ∑ r : Fin R', (w r).1 ≤ 2 ^ (b + 1) := by
    rw [mvWeight_eq_sum] at hw; omega
  let wExt : Fin (R' + 1) → ℕ := fun i =>
    if h : i.1 < R' then (w ⟨i.1, h⟩).1 else 2 ^ (b + 1) - ∑ r : Fin R', (w r).1
  have hwExt_sum : ∑ i : Fin (R' + 1), wExt i = 2 ^ (b + 1) := by
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ r : Fin R', wExt r.castSucc = ∑ r : Fin R', (w r).1 :=
      Finset.sum_congr rfl fun r _ => by simp [wExt, r.2]
    have h2 : wExt (Fin.last R') = 2 ^ (b + 1) - ∑ r : Fin R', (w r).1 := by simp [wExt]
    rw [h1, h2, Nat.add_sub_of_le hw_le]
  have hval := subLastVar_eval (2 ^ (b + 1)) Q₀ (fun r => (w r).1) hw_le
  rw [hval, hQ₀_eval wExt hwExt_sum]
  set Fw := Finset.univ.filter (fun f : Fin (2 ^ (b + 1)) → Fin (R' + 1) => tupleFreq f = wExt)
  obtain ⟨f₀, hf₀⟩ := exists_tuple_with_freq wExt hwExt_sum
  have hFw_pos : 0 < Fw.card := Finset.card_pos.mpr
    ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₀⟩⟩
  have hsurj_eq : ∀ f ∈ Fw,
      surjFun (2 ^ (b + 1)) b (encTuple (fun r => encodeFin b (eFin r)) f) =
        decide (∀ r : Fin R', 1 ≤ (w r).1) := by
    intro f hf
    have htf : tupleFreq f = wExt := (Finset.mem_filter.mp hf).2
    have hdec : decodeTuple (2 ^ (b + 1)) b (encTuple (fun r => encodeFin b (eFin r)) f) =
        fun i => eFin (f i) := by
      have h1 : encTuple (fun r => encodeFin b (eFin r)) f =
          encTuple (encodeFin b) (fun i => eFin (f i)) := rfl
      rw [h1, decodeTuple_encTuple_encodeFin]
    rw [Bool.eq_iff_iff, surjFun_eq_true_iff, hdec, decide_eq_true_eq]
    constructor
    · intro hsurj r
      obtain ⟨i, hi⟩ := hsurj (eFin r.castSucc)
      have hfi : f i = r.castSucc := eFin.injective hi
      have hpos : 0 < tupleFreq f r.castSucc :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfi⟩⟩
      rw [htf] at hpos
      have : wExt r.castSucc = (w r).1 := by simp [wExt, r.2]
      omega
    · intro hall y
      let r0 := eFin.symm y
      have hpos : 1 ≤ wExt r0 := by
        dsimp only [wExt]; split_ifs with hlt
        · exact hall ⟨r0.1, hlt⟩
        · rw [mvWeight_eq_sum] at hw; omega
      have hcard_pos : 0 < tupleFreq f r0 := by rw [htf]; omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hcard_pos
      exact ⟨i, by dsimp only; rw [(Finset.mem_filter.mp hi).2, eFin.apply_symm_apply]⟩
  have hrew : (∑ f ∈ Fw, p (encTuple (fun r => encodeFin b (eFin r)) f)) / (Fw.card : ℝ) -
      signVal (decide (∀ r : Fin R', 1 ≤ (w r).1)) =
      (∑ f ∈ Fw, (p (encTuple (fun r => encodeFin b (eFin r)) f) -
        signVal (surjFun (2 ^ (b + 1)) b (encTuple (fun r => encodeFin b (eFin r)) f)))) /
      (Fw.card : ℝ) := by
    have hcard_ne : (Fw.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hFw_pos.ne'
    have hconst : ∑ f ∈ Fw,
        signVal (surjFun (2 ^ (b + 1)) b (encTuple (fun r => encodeFin b (eFin r)) f)) =
        (Fw.card : ℝ) * signVal (decide (∀ r : Fin R', 1 ≤ (w r).1)) := by
      rw [Finset.sum_congr rfl fun f hf => by rw [hsurj_eq f hf], Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_sub_distrib, hconst, sub_div, mul_div_cancel_left₀ _ hcard_ne]
  rw [hrew, abs_div, abs_of_pos (a := (Fw.card : ℝ)) (Nat.cast_pos.mpr hFw_pos),
    div_le_iff₀ (Nat.cast_pos.mpr hFw_pos)]
  calc |∑ f ∈ Fw, (p (encTuple (fun r => encodeFin b (eFin r)) f) -
          signVal (surjFun (2 ^ (b + 1)) b (encTuple (fun r => encodeFin b (eFin r)) f)))|
      ≤ ∑ f ∈ Fw, |p (encTuple (fun r => encodeFin b (eFin r)) f) -
          signVal (surjFun (2 ^ (b + 1)) b (encTuple (fun r => encodeFin b (eFin r)) f))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _f ∈ Fw, ε := Finset.sum_le_sum fun f _ => happrox _
    _ = ε * (Fw.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-! ### Reduction 2: Uniform $k$-element distinctness (`kEDFun k (2^b) b`, all `k ≥ 2`) -/

/-- Ordered-distinct sum `∑_{e : Fin t ↪ Fin N} ∏_{a : Fin t} (w (e a)) ^ (exps a)`. -/
private noncomputable def distinctPowSum {N t : ℕ} (exps : Fin t → ℕ) (w : Fin N → ℝ) : ℝ :=
  ∑ e : Fin t ↪ Fin N, ∏ a : Fin t, (w (e a)) ^ (exps a)

/-- Power sum `s_j(w) = ∑_{i : Fin N} (w i)^j` lifted as a multivariate polynomial in `u : Fin R'`
along the exact filler-bin embedding `w(u)` (`s_j(w(u)) = N + ∑_r (u_r^j - u_r)` for `j ≥ 1`). -/
private noncomputable def powerSumPoly {R' : ℕ} (N j : ℕ) : MvPolynomial (Fin R') ℝ :=
  MvPolynomial.C (N : ℝ) + ∑ r : Fin R', (MvPolynomial.X r ^ j - MvPolynomial.X r)

private lemma powerSumPoly_totalDegree_le {R' : ℕ} (N j : ℕ) (hj : 1 ≤ j) :
    (powerSumPoly (R' := R') N j).totalDegree ≤ j := by
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le j
  · refine MvPolynomial.totalDegree_finsetSum_le fun r _ => ?_
    refine (mvTotalDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X])
    · exact (MvPolynomial.totalDegree_X r).le.trans hj

/-- Induction on `t` expressing `distinctPowSum exps w` (for `exps a ≥ 1`) as a polynomial in the
power sums `s_j(w)` of total degree at most `∑ a, exps a` in the active variables `Fin R'`. -/
private lemma exists_mvPoly_distinctPowSum {N R' : ℕ} :
    ∀ (t : ℕ) (exps : Fin t → ℕ), (∀ a, 1 ≤ exps a) →
      ∃ P : MvPolynomial (Fin R') ℝ, P.totalDegree ≤ ∑ a : Fin t, exps a ∧
        ∀ (u : Fin R' → ℕ) (w : Fin N → ℝ),
          (∀ j : ℕ, 1 ≤ j → ∑ i : Fin N, (w i) ^ j =
            (N : ℝ) + ∑ r : Fin R', ((u r : ℝ) ^ j - (u r : ℝ))) →
          MvPolynomial.eval (fun r => (u r : ℝ)) P = distinctPowSum exps w := by
  intro t
  induction t with
  | zero =>
    intro exps _
    refine ⟨1, by simp, fun u w _ => ?_⟩
    simp [distinctPowSum]
  | succ t ih =>
    intro exps hexps
    let expsTail : Fin t → ℕ := fun a => exps a.succ
    obtain ⟨Ptail, hPtail_deg, hPtail_eval⟩ := ih expsTail (fun a => hexps a.succ)
    have hmerge : ∀ j : Fin t, ∃ Pj : MvPolynomial (Fin R') ℝ,
        Pj.totalDegree ≤ ∑ a : Fin (t + 1), exps a ∧
        ∀ (u : Fin R' → ℕ) (w : Fin N → ℝ),
          (∀ m : ℕ, 1 ≤ m → ∑ i : Fin N, (w i) ^ m =
            (N : ℝ) + ∑ r : Fin R', ((u r : ℝ) ^ m - (u r : ℝ))) →
          MvPolynomial.eval (fun r => (u r : ℝ)) Pj =
            distinctPowSum (Function.update expsTail j (expsTail j + exps 0)) w := by
      intro j
      obtain ⟨Pj, hPj_deg, hPj_eval⟩ := ih (Function.update expsTail j (expsTail j + exps 0))
        (fun a => by
          by_cases ha : a = j
          · subst ha; simp only [Function.update_self]
            have : 1 ≤ expsTail a := hexps a.succ; omega
          · simp only [Function.update_of_ne ha]; exact hexps a.succ)
      refine ⟨Pj, hPj_deg.trans (le_of_eq ?_), hPj_eval⟩
      rw [Fin.sum_univ_succ, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ expsTail (Finset.mem_univ j), Function.update_self]
      have hrest : ∑ a ∈ Finset.univ.erase j,
            Function.update expsTail j (expsTail j + exps 0) a =
          ∑ a ∈ Finset.univ.erase j, expsTail a :=
        Finset.sum_congr rfl fun a ha => by
          simp [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
      rw [hrest]; simp only [expsTail]; ring
    choose Pj hPj_deg hPj_eval using hmerge
    let P : MvPolynomial (Fin R') ℝ :=
      powerSumPoly (R' := R') N (exps 0) * Ptail - ∑ j : Fin t, Pj j
    refine ⟨P, ?_, ?_⟩
    · refine (mvTotalDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [Fin.sum_univ_succ]
        exact Nat.add_le_add (powerSumPoly_totalDegree_le N (exps 0) (hexps 0)) hPtail_deg
      · exact MvPolynomial.totalDegree_finsetSum_le fun j _ => hPj_deg j
    · intro u w hpow
      simp only [P, map_sub, map_mul, map_sum, powerSumPoly, map_add, MvPolynomial.eval_C,
        MvPolynomial.eval_X, map_pow]
      rw [← hpow (exps 0) (hexps 0), hPtail_eval u w hpow]
      rw [Finset.sum_congr rfl fun j _ => hPj_eval j u w hpow]
      suffices hsplit : (∑ i : Fin N, (w i) ^ (exps 0)) * distinctPowSum expsTail w =
          distinctPowSum exps w +
            ∑ j : Fin t, distinctPowSum (Function.update expsTail j (expsTail j + exps 0)) w by
        linarith
      simp only [distinctPowSum, Finset.mul_sum, Finset.sum_mul]
      have hinner : ∀ e : Fin t ↪ Fin N,
          ∑ i : Fin N, (w i) ^ (exps 0) * ∏ a : Fin t, (w (e a)) ^ (expsTail a) =
            (∑ i ∈ Finset.univ.filter (fun i : Fin N => i ∉ Finset.univ.image e),
              (w i) ^ (exps 0) * ∏ a : Fin t, (w (e a)) ^ (expsTail a)) +
            ∑ j : Fin t, ∏ a : Fin t,
              (w (e a)) ^ (Function.update expsTail j (expsTail j + exps 0) a) := by
        intro e
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : Fin N => i ∉ Finset.univ.image e)]
        congr 1
        have hfilt : Finset.univ.filter (fun i : Fin N => ¬ i ∉ Finset.univ.image e) =
            Finset.univ.image e := by ext i; simp
        rw [hfilt, Finset.sum_image (fun _ _ _ _ h => e.injective h)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          Function.update_self, pow_add]
        have hrest : ∏ a ∈ Finset.univ.erase j,
              (w (e a)) ^ (Function.update expsTail j (expsTail j + exps 0) a) =
            ∏ a ∈ Finset.univ.erase j, (w (e a)) ^ (expsTail a) :=
          Finset.prod_congr rfl fun a ha => by
            simp [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
        rw [hrest]; ring
      rw [Finset.sum_congr rfl fun e _ => hinner e, Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      -- Bijection between `(e : Fin t ↪ Fin N, i ∉ image e)` and `Fin (t + 1) ↪ Fin N`.
      let E0 := Σ e : Fin t ↪ Fin N, {i : Fin N // i ∉ Finset.univ.image e}
      let φ : E0 ≃ (Fin (t + 1) ↪ Fin N) :=
        { toFun := fun ⟨e, ⟨i, hi⟩⟩ =>
            ⟨Fin.cons i e, fun x y h => by
              revert h
              refine Fin.cases ?_ (fun x' => ?_) x <;> refine Fin.cases ?_ (fun y' => ?_) y <;>
                intro h
              · rfl
              · simp only [Fin.cons_zero, Fin.cons_succ] at h
                exact absurd (Finset.mem_image.mpr ⟨y', Finset.mem_univ _, h.symm⟩) hi
              · simp only [Fin.cons_zero, Fin.cons_succ] at h
                exact absurd (Finset.mem_image.mpr ⟨x', Finset.mem_univ _, h⟩) hi
              · simp only [Fin.cons_succ] at h; exact congrArg Fin.succ (e.injective h)⟩
          invFun := fun f =>
            ⟨⟨fun a => f a.succ, fun x y h => Fin.succ_injective _ (f.injective h)⟩,
              ⟨f 0, fun hmem => by
                obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hmem
                exact Fin.succ_ne_zero a (f.injective ha)⟩⟩
          left_inv := fun ⟨e, ⟨i, _⟩⟩ => by
            apply Sigma.ext
            · exact Function.Embedding.ext fun _ => rfl
            · exact heq_of_eq (Subtype.ext rfl)
          right_inv := fun f => Function.Embedding.ext fun x => by
            refine Fin.cases rfl (fun _ => rfl) x }
      have hlhs : ∑ e : Fin t ↪ Fin N,
            ∑ i ∈ Finset.univ.filter (fun i : Fin N => i ∉ Finset.univ.image e),
              (w i) ^ (exps 0) * ∏ a : Fin t, (w (e a)) ^ (expsTail a) =
          ∑ p : E0, (w p.2.1) ^ (exps 0) * ∏ a : Fin t, (w (p.1 a)) ^ (expsTail a) := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun e _ => ?_
        exact Finset.sum_subtype (p := fun i : Fin N => i ∉ Finset.univ.image e)
          (Finset.univ.filter fun i : Fin N => i ∉ Finset.univ.image e)
          (fun _ => by simp)
          (fun i => (w i) ^ (exps 0) * ∏ a : Fin t, (w (e a)) ^ (expsTail a))
      rw [hlhs]
      exact Fintype.sum_equiv φ _ _ fun ⟨e, ⟨i, _⟩⟩ => by
        simp only [φ, Equiv.coe_fn_mk, Fin.prod_univ_succ, expsTail]
        rfl

/-- Exact filler-bin completion `u : Fin R' → ℕ` (with `∑ r, u r ≤ N`) into `w : Fin N → ℕ`
whose nonzero bins are the nonzero entries of `u` together with `N - ∑ r, u r` bins of size `1`. -/
private def fillerBins {N R' : ℕ} (u : Fin R' → ℕ) : Fin N → ℕ :=
  let A : Finset (Fin R') := Finset.univ.filter (fun r => 1 ≤ u r)
  let eA : Fin A.card ↪o Fin R' := A.orderEmbOfFin rfl
  fun i =>
    if h1 : i.1 < A.card then u (eA ⟨i.1, h1⟩)
    else if i.1 < A.card + (N - ∑ r : Fin R', u r) then 1
    else 0

private lemma fillerBins_spec {N R' : ℕ} (u : Fin R' → ℕ) (hu : ∑ r : Fin R', u r ≤ N) :
    let w := fillerBins (N := N) u
    (∑ i : Fin N, w i = N) ∧
    (∀ j : ℕ, 1 ≤ j →
      ∑ i : Fin N, (w i : ℝ) ^ j = (N : ℝ) + ∑ r : Fin R', ((u r : ℝ) ^ j - (u r : ℝ))) ∧
    (∀ k : ℕ, 2 ≤ k → ((∀ i : Fin N, w i < k) ↔ (∀ r : Fin R', u r < k))) := by
  classical
  intro w
  let A : Finset (Fin R') := Finset.univ.filter (fun r => 1 ≤ u r)
  let eA : Fin A.card ↪o Fin R' := A.orderEmbOfFin rfl
  have hA_le_sum : A.card ≤ ∑ r : Fin R', u r := by
    calc A.card = ∑ _r ∈ A, 1 := by simp
      _ ≤ ∑ r ∈ A, u r := Finset.sum_le_sum fun r hr => (Finset.mem_filter.mp hr).2
      _ ≤ ∑ r : Fin R', u r := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hbound : A.card + (N - ∑ r : Fin R', u r) ≤ N := by omega
  have hpow : ∀ j : ℕ, 1 ≤ j →
      ∑ i : Fin N, (w i : ℝ) ^ j = (N : ℝ) + ∑ r : Fin R', ((u r : ℝ) ^ j - (u r : ℝ)) := by
    intro j hj
    have hsplit : ∑ i : Fin N, (w i : ℝ) ^ j =
        (∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < A.card), (w i : ℝ) ^ j) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin N =>
          A.card ≤ i.1 ∧ i.1 < A.card + (N - ∑ r : Fin R', u r)), (w i : ℝ) ^ j) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => i.1 < A.card)]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not _
        (fun i : Fin N => i.1 < A.card + (N - ∑ r : Fin R', u r))]
      have h0 : ∑ i ∈ (Finset.univ.filter fun i : Fin N => ¬ i.1 < A.card).filter
            (fun i => ¬ i.1 < A.card + (N - ∑ r : Fin R', u r)), (w i : ℝ) ^ j = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
          have h2 := (Finset.mem_filter.mp hi).2
          have hwi : w i = 0 := by
            change (if h1 : i.1 < A.card then u (eA ⟨i.1, h1⟩)
              else if i.1 < A.card + (N - ∑ r : Fin R', u r) then 1 else 0) = 0
            split_ifs; rfl
          rw [hwi, Nat.cast_zero, zero_pow (by omega)]
      rw [h0, add_zero]
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hpart1 : ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < A.card), (w i : ℝ) ^ j =
        ∑ r : Fin R', (u r : ℝ) ^ j := by
      have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < A.card), (w i : ℝ) ^ j =
          ∑ r ∈ A, (u r : ℝ) ^ j := by
        refine Finset.sum_bij (fun i hi => eA ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
          (fun i hi => Finset.orderEmbOfFin_mem A rfl ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
          (fun a ha b hb hab => by
            have h1 := congrArg Fin.val (eA.injective hab)
            exact Fin.ext h1)
          (fun r hr => by
            have hmem : r ∈ Set.range eA := by rw [Finset.range_orderEmbOfFin A rfl]; exact hr
            obtain ⟨idx, rfl⟩ := hmem
            exact ⟨⟨idx.1, lt_of_lt_of_le idx.2 (by omega)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, idx.2⟩, rfl⟩)
          (fun i hi => by
            have hlt : i.1 < A.card := (Finset.mem_filter.mp hi).2
            change ((if h1 : i.1 < A.card then u (eA ⟨i.1, h1⟩)
              else if i.1 < A.card + (N - ∑ r : Fin R', u r) then 1 else 0 : ℕ) : ℝ) ^ j = _
            simp only [hlt, ↓reduceDIte])
      rw [hbij]
      refine Finset.sum_subset (Finset.subset_univ A) fun r _ hnot => ?_
      have hur : u r = 0 := by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hnot; omega
      rw [hur, Nat.cast_zero, zero_pow (by omega)]
    have hpart2 : ∑ i ∈ Finset.univ.filter (fun i : Fin N =>
          A.card ≤ i.1 ∧ i.1 < A.card + (N - ∑ r : Fin R', u r)), (w i : ℝ) ^ j =
        (N : ℝ) - ∑ r : Fin R', (u r : ℝ) := by
      have hcongr : ∀ i ∈ Finset.univ.filter (fun i : Fin N =>
            A.card ≤ i.1 ∧ i.1 < A.card + (N - ∑ r : Fin R', u r)), (w i : ℝ) ^ j = 1 := by
        intro i hi
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
        have hwi : w i = 1 := by
          change (if h1 : i.1 < A.card then u (eA ⟨i.1, h1⟩)
            else if i.1 < A.card + (N - ∑ r : Fin R', u r) then 1 else 0) = 1
          split_ifs <;> omega
        rw [hwi, Nat.cast_one, one_pow]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : #{i : Fin N | A.card ≤ i.1 ∧ i.1 < A.card + (N - ∑ r : Fin R', u r)} =
          N - ∑ r : Fin R', u r := by
        have hbij : #{i : Fin N | A.card ≤ i.1 ∧ i.1 < A.card + (N - ∑ r : Fin R', u r)} =
            (Finset.univ : Finset (Fin (N - ∑ r : Fin R', u r))).card := by
          refine Finset.card_bij
            (fun i hi => ⟨i.1 - A.card, by have := (Finset.mem_filter.mp hi).2; omega⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a ha b hb hab => by
              have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
              have hval : a.1 - A.card = b.1 - A.card := congrArg Fin.val hab
              exact Fin.ext (by omega))
            (fun k _ => ⟨⟨A.card + k.1, lt_of_lt_of_le (by have := k.2; omega) hbound⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; constructor <;>
                (have := k.2; omega)⟩,
              Fin.ext (by dsimp only; omega)⟩)
        simpa [Fintype.card_fin] using hbij
      rw [hcard, Nat.cast_sub hu, Nat.cast_sum]
    rw [hsplit, hpart1, hpart2, Finset.sum_sub_distrib]; ring
  refine ⟨?_, hpow, ?_⟩
  · have h1 := hpow 1 le_rfl
    simp only [pow_one, sub_self, Finset.sum_const_zero, add_zero] at h1
    exact_mod_cast h1
  · intro k hk
    constructor
    · intro hall r
      by_cases hr : 1 ≤ u r
      · have hrA : r ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
        have hmem : r ∈ Set.range eA := by rw [Finset.range_orderEmbOfFin A rfl]; exact hrA
        obtain ⟨idx, rfl⟩ := hmem
        have hi := hall ⟨idx.1, lt_of_lt_of_le idx.2 (by omega)⟩
        change (if h1 : idx.1 < A.card then u (eA ⟨idx.1, h1⟩)
          else if idx.1 < A.card + (N - ∑ r : Fin R', u r) then 1 else 0) < k at hi
        simpa only [idx.2, ↓reduceDIte] using hi
      · omega
    · intro hall i
      change (if h1 : i.1 < A.card then u (eA ⟨i.1, h1⟩)
        else if i.1 < A.card + (N - ∑ r : Fin R', u r) then 1 else 0) < k
      split_ifs
      · exact hall _
      · omega
      · omega

/-- **Uniform $k$-element distinctness frequency reduction (`k ≥ 2`)**: if
`p ∈ lowDegree ℝ (Fin (2^b * b)) D` `ε`-approximates `kEDFun k (2^b) b`, then for any `R' : ℕ`
there exists `Q : MvPolynomial (Fin R') ℝ` with `Q.totalDegree ≤ D` that `ε`-approximates
`decide (∀ r : Fin R', (u r).1 < k)` on all `u : Fin R' → Fin (T + 1)` with
`mvWeight u ≤ 2^b`. -/
theorem kED_mvPoly_of_lowDegree {k b R' D T : ℕ} {ε : ℝ} (hk : 2 ≤ k)
    {p : BitString (2 ^ b * b) → ℝ} (hp : p ∈ lowDegree ℝ (Fin (2 ^ b * b)) D)
    (happrox : ∀ x, |p x - signVal (kEDFun k (2 ^ b) b x)| ≤ ε) :
    ∃ Q : MvPolynomial (Fin R') ℝ, Q.totalDegree ≤ D ∧
      ∀ u : Fin R' → Fin (T + 1), mvWeight u ≤ 2 ^ b →
        |MvPolynomial.eval (fun r => ((u r).1 : ℝ)) Q -
          signVal (decide (∀ r : Fin R', (u r).1 < k))| ≤ ε := by
  classical
  let N := 2 ^ b
  obtain ⟨Q₀, hQ₀_deg, hQ₀_eval⟩ :=
    exists_mvPoly_tupleSymmetrize (N := N) (R := N) (m := b) (encodeFin b) hp
  have hmon : ∀ d ∈ Q₀.support, ∃ Pd : MvPolynomial (Fin R') ℝ, Pd.totalDegree ≤ D ∧
      ∀ (u : Fin R' → ℕ), ∑ r : Fin R', u r ≤ N →
        MvPolynomial.eval (fun r => (u r : ℝ)) Pd =
          (∑ σ : Equiv.Perm (Fin N),
            ∏ i : Fin N, ((fillerBins (N := N) u (σ i) : ℕ) : ℝ) ^ (d i)) / (N.factorial : ℝ) := by
    intro d hd
    set t := d.support.card
    let eS : Fin t ↪o Fin N := d.support.orderEmbOfFin rfl
    let exps : Fin t → ℕ := fun a => d (eS a)
    have hexps : ∀ a, 1 ≤ exps a := fun a =>
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.orderEmbOfFin_mem d.support rfl a))
    have hsum_exps : ∑ a : Fin t, exps a ≤ D := by
      have h1 : ∑ a : Fin t, exps a = ∑ i ∈ d.support, d i :=
        Finset.sum_bij (fun a _ => eS a)
          (fun a _ => Finset.orderEmbOfFin_mem d.support rfl a)
          (fun _ _ _ _ h => eS.injective h)
          (fun i hi => by
            have hmem : i ∈ Set.range eS := by
              rw [Finset.range_orderEmbOfFin d.support rfl]; exact hi
            obtain ⟨a, rfl⟩ := hmem; exact ⟨a, Finset.mem_univ a, rfl⟩)
          (fun _ _ => rfl)
      rw [h1]
      exact (MvPolynomial.le_totalDegree hd).trans hQ₀_deg
    have ht_le_N : t ≤ N := by
      simpa [Fintype.card_fin] using Finset.card_le_univ d.support
    obtain ⟨P, hP_deg, hP_eval⟩ := exists_mvPoly_distinctPowSum (N := N) (R' := R') t exps hexps
    refine ⟨MvPolynomial.C ((N.descFactorial t : ℝ)⁻¹) * P, ?_, ?_⟩
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact hP_deg.trans hsum_exps
    · intro u hu
      set w := fillerBins (N := N) u
      have hspec := fillerBins_spec (N := N) u hu
      rw [map_mul, MvPolynomial.eval_C, hP_eval u (fun i => (w i : ℝ)) hspec.2.1]
      have hperm_eq : ∑ σ : Equiv.Perm (Fin N), ∏ i : Fin N, (w (σ i) : ℝ) ^ (d i) =
          ((N - t).factorial : ℝ) * distinctPowSum exps (fun i => (w i : ℝ)) := by
        have hdrop : ∀ σ : Equiv.Perm (Fin N),
            ∏ i : Fin N, (w (σ i) : ℝ) ^ (d i) = ∏ a : Fin t, (w (σ (eS a)) : ℝ) ^ (exps a) := by
          intro σ
          rw [← Finset.prod_subset (Finset.subset_univ d.support) (fun i _ hnot => by
            have : d i = 0 := Finsupp.notMem_support_iff.mp hnot; simp [this])]
          symm
          refine Finset.prod_bij (fun a _ => eS a)
            (fun a _ => Finset.orderEmbOfFin_mem d.support rfl a)
            (fun _ _ _ _ h => eS.injective h)
            (fun i hi => by
              have hmem : i ∈ Set.range eS := by
                rw [Finset.range_orderEmbOfFin d.support rfl]; exact hi
              obtain ⟨a, rfl⟩ := hmem; exact ⟨a, Finset.mem_univ a, rfl⟩)
            (fun _ _ => rfl)
        simp_rw [hdrop]
        let proj : Equiv.Perm (Fin N) → (Fin t ↪ Fin N) :=
          fun σ => ⟨fun a => σ (eS a), fun x y h => eS.injective (σ.injective h)⟩
        rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := proj)
          (fun _ _ => Finset.mem_univ _), distinctPowSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        have hcongr : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => proj σ = e),
              ∏ a : Fin t, (w (σ (eS a)) : ℝ) ^ (exps a) =
            ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => proj σ = e),
              ∏ a : Fin t, (w (e a) : ℝ) ^ (exps a) :=
          Finset.sum_congr rfl fun σ hσ => Finset.prod_congr rfl fun a _ => by
            have hfa : σ (eS a) = e a :=
              congrArg (fun f : Fin t ↪ Fin N => f a) (Finset.mem_filter.mp hσ).2
            rw [hfa]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard : #{σ : Equiv.Perm (Fin N) | proj σ = e} = (N - t).factorial := by
          let e' : {i // i ∈ d.support} ↪ Fin N :=
            ⟨fun i => e (Classical.choose (show i.1 ∈ Set.range eS by
                rw [Finset.range_orderEmbOfFin d.support rfl]; exact i.2)),
              fun x y h => by
                have hx := Classical.choose_spec (show x.1 ∈ Set.range eS by
                  rw [Finset.range_orderEmbOfFin d.support rfl]; exact x.2)
                have hy := Classical.choose_spec (show y.1 ∈ Set.range eS by
                  rw [Finset.range_orderEmbOfFin d.support rfl]; exact y.2)
                have hidx := e.injective h
                exact Subtype.ext (hx.symm.trans ((congrArg eS hidx).trans hy))⟩
          rw [← card_perm_restrict_eq d.support e']
          congr 1; ext σ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hσ i
            have hspec := Classical.choose_spec (show i.1 ∈ Set.range eS by
              rw [Finset.range_orderEmbOfFin d.support rfl]; exact i.2)
            have h1 := congrArg (fun f : Fin t ↪ Fin N => f (Classical.choose
              (show i.1 ∈ Set.range eS by
                rw [Finset.range_orderEmbOfFin d.support rfl]; exact i.2))) hσ
            change σ (eS (Classical.choose _)) = e (Classical.choose _) at h1
            change σ i.1 = e (Classical.choose _)
            rwa [hspec] at h1
          · intro hσ
            refine Function.Embedding.ext fun a => ?_
            have ha := hσ ⟨eS a, Finset.orderEmbOfFin_mem d.support rfl a⟩
            have hspec := Classical.choose_spec (show eS a ∈ Set.range eS by
              rw [Finset.range_orderEmbOfFin d.support rfl]
              exact Finset.orderEmbOfFin_mem d.support rfl a)
            have hidx := eS.injective hspec
            change σ (eS a) = e (Classical.choose _) at ha
            change σ (eS a) = e a
            rwa [hidx] at ha
        exact_mod_cast hcard
      rw [hperm_eq]
      have hfac_eq : (N.factorial : ℝ) = ((N - t).factorial : ℝ) * (N.descFactorial t : ℝ) := by
        have hnat : N.factorial = (N - t).factorial * N.descFactorial t := by
          have h1 := Nat.descFactorial_eq_factorial_mul_choose N t
          have h2 := Nat.choose_mul_factorial_mul_factorial ht_le_N
          rw [h1]; linarith
        exact_mod_cast hnat
      have hne1 : ((N - t).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne2 : (N.descFactorial t : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr ht_le_N).ne'
      rw [hfac_eq]
      field_simp [hne1, hne2]
  choose Pd hPd_deg hPd_eval using hmon
  let Q : MvPolynomial (Fin R') ℝ :=
    ∑ d ∈ Q₀.support.attach, MvPolynomial.C (Q₀.coeff d.1) * Pd d.1 d.2
  refine ⟨Q, ?_, ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun d _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact hPd_deg d.1 d.2
  · intro u hu
    have hu_le : ∑ r : Fin R', (u r).1 ≤ N := by rwa [← mvWeight_eq_sum]
    set w := fillerBins (N := N) (fun r => (u r).1)
    have hspec := fillerBins_spec (N := N) (fun r => (u r).1) hu_le
    have hQ_eq : MvPolynomial.eval (fun r => ((u r).1 : ℝ)) Q =
        (∑ σ : Equiv.Perm (Fin N), MvPolynomial.eval (fun i => (w (σ i) : ℝ)) Q₀) /
          (N.factorial : ℝ) := by
      simp only [Q, map_sum, map_mul, MvPolynomial.eval_C]
      rw [Finset.sum_congr rfl fun d _ => by rw [hPd_eval d.1 d.2 (fun r => (u r).1) hu_le]]
      rw [Finset.sum_attach Q₀.support (fun d => Q₀.coeff d *
        ((∑ σ : Equiv.Perm (Fin N), ∏ i : Fin N, (w (σ i) : ℝ) ^ (d i)) / (N.factorial : ℝ)))]
      have hpull : ∀ d : Fin N →₀ ℕ, Q₀.coeff d *
          ((∑ σ : Equiv.Perm (Fin N), ∏ i : Fin N, (w (σ i) : ℝ) ^ (d i)) / (N.factorial : ℝ)) =
          (∑ σ : Equiv.Perm (Fin N), Q₀.coeff d * ∏ i : Fin N, (w (σ i) : ℝ) ^ (d i)) /
          (N.factorial : ℝ) := fun d => by rw [← Finset.mul_sum, mul_div_assoc]
      simp_rw [hpull, ← Finset.sum_div]
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [MvPolynomial.eval_eq']
    rw [hQ_eq]
    have hterm_err : ∀ σ : Equiv.Perm (Fin N),
        |MvPolynomial.eval (fun i => (w (σ i) : ℝ)) Q₀ -
          signVal (decide (∀ r : Fin R', (u r).1 < k))| ≤ ε := by
      intro σ
      have hwσ_sum : ∑ i : Fin N, w (σ i) = N :=
        (Fintype.sum_equiv σ _ _ fun _ => rfl).trans hspec.1
      rw [hQ₀_eval (fun i => w (σ i)) hwσ_sum]
      set Fw := Finset.univ.filter (fun f : Fin N → Fin N => tupleFreq f = fun i => w (σ i))
      obtain ⟨f₀, hf₀⟩ := exists_tuple_with_freq (fun i => w (σ i)) hwσ_sum
      have hFw_pos : 0 < Fw.card := Finset.card_pos.mpr
        ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₀⟩⟩
      have hkED_eq : ∀ f ∈ Fw,
          kEDFun k N b (encTuple (encodeFin b) f) = decide (∀ r : Fin R', (u r).1 < k) := by
        intro f hf
        have htf : tupleFreq f = fun i => w (σ i) := (Finset.mem_filter.mp hf).2
        rw [Bool.eq_iff_iff, kEDFun_eq_true_iff, decodeTuple_encTuple_encodeFin, decide_eq_true_eq]
        have h1 : (∀ i : Fin N, #{j : Fin N | f j = i} < k) ↔ ∀ i : Fin N, w (σ i) < k := by
          refine forall_congr' fun i => ?_
          have := congr_fun htf i; simp only [tupleFreq] at this; rw [this]
        have h2 : (∀ i : Fin N, w (σ i) < k) ↔ ∀ i : Fin N, w i < k :=
          ⟨fun h i => by simpa using h (σ.symm i), fun h i => h (σ i)⟩
        exact h1.trans (h2.trans (hspec.2.2 k hk))
      have hrew : (∑ f ∈ Fw, p (encTuple (encodeFin b) f)) / (Fw.card : ℝ) -
          signVal (decide (∀ r : Fin R', (u r).1 < k)) =
          (∑ f ∈ Fw, (p (encTuple (encodeFin b) f) -
            signVal (kEDFun k N b (encTuple (encodeFin b) f)))) / (Fw.card : ℝ) := by
        have hne : (Fw.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hFw_pos.ne'
        have hconst : ∑ f ∈ Fw, signVal (kEDFun k N b (encTuple (encodeFin b) f)) =
            (Fw.card : ℝ) * signVal (decide (∀ r : Fin R', (u r).1 < k)) := by
          rw [Finset.sum_congr rfl fun f hf => by rw [hkED_eq f hf], Finset.sum_const, nsmul_eq_mul]
        rw [Finset.sum_sub_distrib, hconst, sub_div, mul_div_cancel_left₀ _ hne]
      rw [hrew, abs_div, abs_of_pos (a := (Fw.card : ℝ)) (Nat.cast_pos.mpr hFw_pos),
        div_le_iff₀ (Nat.cast_pos.mpr hFw_pos)]
      calc |∑ f ∈ Fw, (p (encTuple (encodeFin b) f) -
              signVal (kEDFun k N b (encTuple (encodeFin b) f)))|
          ≤ ∑ f ∈ Fw, |p (encTuple (encodeFin b) f) -
              signVal (kEDFun k N b (encTuple (encodeFin b) f))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _f ∈ Fw, ε := Finset.sum_le_sum fun f _ => happrox _
        _ = ε * (Fw.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
    have hrew_all : (∑ σ : Equiv.Perm (Fin N), MvPolynomial.eval (fun i => (w (σ i) : ℝ)) Q₀) /
        (N.factorial : ℝ) - signVal (decide (∀ r : Fin R', (u r).1 < k)) =
        (∑ σ : Equiv.Perm (Fin N), (MvPolynomial.eval (fun i => (w (σ i) : ℝ)) Q₀ -
          signVal (decide (∀ r : Fin R', (u r).1 < k)))) / (N.factorial : ℝ) := by
      have hcard : (Finset.univ : Finset (Equiv.Perm (Fin N))).card = N.factorial := by
        simp [Fintype.card_perm, Fintype.card_fin]
      rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul, sub_div,
        mul_div_cancel_left₀ _ hfac_pos.ne']
    rw [hrew_all, abs_div, abs_of_pos (a := (N.factorial : ℝ)) hfac_pos, div_le_iff₀ hfac_pos]
    calc |∑ σ : Equiv.Perm (Fin N), (MvPolynomial.eval (fun i => (w (σ i) : ℝ)) Q₀ -
            signVal (decide (∀ r : Fin R', (u r).1 < k)))|
        ≤ ∑ σ : Equiv.Perm (Fin N), |MvPolynomial.eval (fun i => (w (σ i) : ℝ)) Q₀ -
            signVal (decide (∀ r : Fin R', (u r).1 < k))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin N), ε := Finset.sum_le_sum fun σ _ => hterm_err σ
      _ = ε * (N.factorial : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul, mul_comm]

/-! ### Reduction 3: Base-`B` unary encoding for DNF boosting -/

/-- The `j`-th base-`B` digit `(val / B ^ j) % B` as an element of `Fin B` (for `1 ≤ B`). -/
def baseBDigit {B : ℕ} (hB : 1 ≤ B) (val j : ℕ) : Fin B :=
  ⟨(val / B ^ j) % B, Nat.mod_lt _ (by omega)⟩

/-- Base-`B` unary code of `r : Fin (M + 1)` into `BitString (t * B)`: bit `(j, u)` is `true`
iff the `j`-th base-`B` digit of `r.1` equals `u`. -/
def baseBCode {B : ℕ} (hB : 1 ≤ B) (t M : ℕ) (r : Fin (M + 1)) : BitString (t * B) :=
  fun idx =>
    let ju := finProdFinEquiv.symm idx
    decide (baseBDigit hB r.1 ju.1.1 = ju.2)

lemma baseBCode_apply {B : ℕ} (hB : 1 ≤ B) (t M : ℕ) (r : Fin (M + 1)) (j : Fin t) (u : Fin B) :
    baseBCode hB t M r (finProdFinEquiv (j, u)) = decide (baseBDigit hB r.1 j.1 = u) := by
  simp [baseBCode]

lemma baseBDigit_injective {B t : ℕ} (hB : 1 ≤ B) {a b : ℕ} (ha : a < B ^ t) (hb : b < B ^ t)
    (heq : ∀ j : Fin t, baseBDigit hB a j.1 = baseBDigit hB b j.1) : a = b := by
  induction t generalizing a b with
  | zero => simp only [pow_zero] at ha hb; omega
  | succ t ih =>
    have h0 : a % B = b % B := by
      have := congrArg Fin.val (heq ⟨0, Nat.succ_pos t⟩)
      simpa [baseBDigit] using this
    have hdiv : a / B = b / B := by
      have ha' : a / B < B ^ t := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; rwa [pow_succ] at ha
      have hb' : b / B < B ^ t := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; rwa [pow_succ] at hb
      refine ih ha' hb' fun j => Fin.ext ?_
      have := congrArg Fin.val (heq j.succ)
      simp only [baseBDigit, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul] at this ⊢
      exact this
    have h1 := Nat.div_add_mod a B
    have h2 := Nat.div_add_mod b B
    rw [← h1, ← h2, h0, hdiv]

lemma baseBCode_all_digits_true_iff {B t M : ℕ} (hB : 1 ≤ B) (hM : M + 1 ≤ B ^ t)
    (r s : Fin (M + 1)) :
    (∀ j : Fin t, baseBCode hB t M r (finProdFinEquiv (j, baseBDigit hB s.1 j.1)) = true) ↔
      r = s := by
  simp only [baseBCode_apply, decide_eq_true_eq]
  constructor
  · intro hall
    exact Fin.ext (baseBDigit_injective hB (lt_of_lt_of_le r.2 hM) (lt_of_lt_of_le s.2 hM) hall)
  · rintro rfl _; rfl

/-- **Base-`B` unary frequency reduction**: if `p ∈ lowDegree ℝ (Fin (W_max * (t * B))) D`
`ε`-approximates a frequency-dependent Boolean function `G` on all base-`B` unary encoded tuples
`f : Fin W_max → Fin (M + 1)`, then there exists `Q : MvPolynomial (Fin M) ℝ` with
`Q.totalDegree ≤ D` that `ε`-approximates `G` on all `w : Fin M → Fin (T + 1)` with
`mvWeight w ≤ W_max`. -/
theorem baseBUnary_mvPoly_of_lowDegree {W_max B t M D T : ℕ} {ε : ℝ} (hB : 1 ≤ B)
    (G : (Fin M → ℕ) → Bool)
    {p : BitString (W_max * (t * B)) → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin (W_max * (t * B))) D)
    (happrox : ∀ f : Fin W_max → Fin (M + 1),
      |p (encTuple (baseBCode hB t M) f) -
        signVal (G (fun r : Fin M => tupleFreq f r.castSucc))| ≤ ε) :
    ∃ Q : MvPolynomial (Fin M) ℝ, Q.totalDegree ≤ D ∧
      ∀ w : Fin M → Fin (T + 1), mvWeight w ≤ W_max →
        |MvPolynomial.eval (fun r => ((w r).1 : ℝ)) Q -
          signVal (G (fun r => (w r).1))| ≤ ε := by
  obtain ⟨Q₀, hQ₀_deg, hQ₀_eval⟩ :=
    exists_mvPoly_tupleSymmetrize (N := W_max) (R := M + 1) (m := t * B) (baseBCode hB t M) hp
  refine ⟨subLastVar W_max Q₀, (subLastVar_totalDegree_le _ _).trans hQ₀_deg, ?_⟩
  intro w hw
  have hw_le : ∑ r : Fin M, (w r).1 ≤ W_max := by rwa [← mvWeight_eq_sum]
  let wExt : Fin (M + 1) → ℕ := fun i =>
    if h : i.1 < M then (w ⟨i.1, h⟩).1 else W_max - ∑ r : Fin M, (w r).1
  have hwExt_sum : ∑ i : Fin (M + 1), wExt i = W_max := by
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ r : Fin M, wExt r.castSucc = ∑ r : Fin M, (w r).1 :=
      Finset.sum_congr rfl fun r _ => by simp [wExt, r.2]
    have h2 : wExt (Fin.last M) = W_max - ∑ r : Fin M, (w r).1 := by simp [wExt]
    rw [h1, h2, Nat.add_sub_of_le hw_le]
  rw [subLastVar_eval W_max Q₀ (fun r => (w r).1) hw_le, hQ₀_eval wExt hwExt_sum]
  set Fw := Finset.univ.filter (fun f : Fin W_max → Fin (M + 1) => tupleFreq f = wExt)
  obtain ⟨f₀, hf₀⟩ := exists_tuple_with_freq wExt hwExt_sum
  have hFw_pos : 0 < Fw.card := Finset.card_pos.mpr
    ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₀⟩⟩
  have hG_eq : ∀ f ∈ Fw,
      G (fun r : Fin M => tupleFreq f r.castSucc) = G (fun r => (w r).1) := by
    intro f hf
    congr 1; funext r
    have htf := congr_fun (Finset.mem_filter.mp hf).2 r.castSucc
    simpa [wExt, r.2] using htf
  have hrew : (∑ f ∈ Fw, p (encTuple (baseBCode hB t M) f)) / (Fw.card : ℝ) -
      signVal (G (fun r => (w r).1)) =
      (∑ f ∈ Fw, (p (encTuple (baseBCode hB t M) f) -
        signVal (G (fun r : Fin M => tupleFreq f r.castSucc)))) / (Fw.card : ℝ) := by
    have hne : (Fw.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hFw_pos.ne'
    have hconst : ∑ f ∈ Fw, signVal (G (fun r : Fin M => tupleFreq f r.castSucc)) =
        (Fw.card : ℝ) * signVal (G (fun r => (w r).1)) := by
      rw [Finset.sum_congr rfl fun f hf => by rw [hG_eq f hf], Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_sub_distrib, hconst, sub_div, mul_div_cancel_left₀ _ hne]
  rw [hrew, abs_div, abs_of_pos (a := (Fw.card : ℝ)) (Nat.cast_pos.mpr hFw_pos),
    div_le_iff₀ (Nat.cast_pos.mpr hFw_pos)]
  calc |∑ f ∈ Fw, (p (encTuple (baseBCode hB t M) f) -
          signVal (G (fun r : Fin M => tupleFreq f r.castSucc)))|
      ≤ ∑ f ∈ Fw, |p (encTuple (baseBCode hB t M) f) -
          signVal (G (fun r : Fin M => tupleFreq f r.castSucc))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _f ∈ Fw, ε := Finset.sum_le_sum fun f _ => happrox f
    _ = ε * (Fw.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

end PaperLib.QueryComplexity
