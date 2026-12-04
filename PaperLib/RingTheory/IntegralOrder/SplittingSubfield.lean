module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import PaperLib.Algebra.CentralSimple.ReducedCharpoly
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Extension
public import TauCeti.RingTheory.IntegralOrder.Basic

import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import PaperLib.NumberTheory.GlobalBrauerAdmissibility.HasseMaassSchilling
import PaperLib.NumberTheory.GlobalBrauerAdmissibility.LocalGlobalIndex
import PaperLib.NumberTheory.GlobalBrauerAdmissibility.LocalNormPolynomial
import PaperLib.RingTheory.Noncommutative.EichlerCancellationFdn.EichlerStrongApprox
import TauCeti.NumberTheory.LocalField.Henselian
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Approximation
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Hensel
import TauCeti.RingTheory.IntegralOrder.LeftOrder

/-!
# Hensel Splitting Perturbation, Normal Generation of `SL_n`, and Eichler Splitting Subfields

Three algebraic and number-theoretic building blocks for Eichler strong approximation over `ℚ`
(proved under standard Lean axioms):

* `PaperLib.IntegralOrder.exists_splitting_perturbation_bound`: over any char-0 nonarchimedean
  local field `E`, monic polynomials `g ∈ 𝒪[E][X]` of degree `n ≥ 1` sufficiently `𝓂[E]`-adically
  close to `∏_{i < n} (X - i)` have `n` pairwise distinct roots in `𝒪[E]`.
* `PaperLib.IntegralOrder.eq_top_of_mem_transvection_of_conj_gl`: over any field `F` and `n ≥ 2`,
  any `GL_n(F)`-normal subgroup `H ≤ SL_n(F)` containing a nontrivial transvection equals `SL_n(F)`.
* `PaperLib.IntegralOrder.exists_splitting_subfield_eichler_rat`: for a central simple `ℚ`-algebra
  `A` of degree `n ≥ 2` satisfying the Eichler condition and splitting at a finite place `v₀`,
  constructs an infinite-order `ℤ`-integral norm-1 unit `η ∈ Aˣ` and a norm-1 unit `ξ ∈ Aˣ`
  clearing into a `ℤ`-order by a power of `p₀ ∈ v₀` with hyperbolic diagonalization at `v₀`.

## References
* M. Eichler, *Über die Idealklassenzahl hyperkomplexer Systeme*, Math. Z. 43 (1938), 481–494.
* M. Kneser, *Starke Approximation in algebraischen Gruppen I*, J. Reine Angew. Math. 218 (1965).
* I. Reiner, *Maximal Orders*, LMS Monogr. 28, Oxford Univ. Press, 2003, §34.
-/

public section

open Polynomial Matrix Module IsDedekindDomain NumberField IsDiscreteValuationRing
open TauCeti TauCeti.Algebra TauCeti.BrauerGroup
open scoped TensorProduct MatrixGroups ValuativeRel IsLocalRing

namespace PaperLib.IntegralOrder

/-! ### Part 1: Hensel simple-root splitting perturbation over nonarchimedean local fields -/

section HenselSplitting

/-- **Hensel simple-root splitting perturbation**: over a characteristic-zero nonarchimedean local
field `E`, for every `n ≥ 1` and `f₀ = ∏ i : Fin n, (X - C (i.1 : 𝒪[E]))`, there exists a
precision `k : ℕ` such that every monic `g : 𝒪[E][X]` of degree `n` congruent to `f₀` modulo
`𝓂[E] ^ k` in degrees `< n` has `n` pairwise distinct roots in `𝒪[E]`. -/
theorem exists_splitting_perturbation_bound
    (E : Type*) [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] {n : ℕ} (_hn : 1 ≤ n) :
    let f₀ : 𝒪[E][X] := ∏ i : Fin n, (Polynomial.X - Polynomial.C (i.1 : 𝒪[E]))
    ∃ k : ℕ, ∀ g : 𝒪[E][X], g.Monic → g.natDegree = n →
      (∀ j < n, g.coeff j - f₀.coeff j ∈ IsLocalRing.maximalIdeal 𝒪[E] ^ k) →
      ∃ r : Fin n → 𝒪[E], Function.Injective r ∧ ∀ i : Fin n, g.IsRoot (r i) := by
  classical
  have _ : HenselianLocalRing 𝒪[E] := henselianLocalRing_integer E
  have _ : CharZero 𝒪[E] := ⟨fun _ _ h ↦ by simpa using congrArg (algebraMap 𝒪[E] E) h⟩
  let a : Fin n → 𝒪[E] := fun i ↦ (i.1 : 𝒪[E])
  let f₀ : 𝒪[E][X] := ∏ i : Fin n, (Polynomial.X - Polynomial.C (a i))
  have hf₀_mon : f₀.Monic := monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (a i)
  have hf₀_deg : f₀.natDegree = n := by
    rw [natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (a i)]; simp
  have ha_inj : Function.Injective a := fun _ _ h ↦ Fin.ext (Nat.cast_injective h)
  have hf₀_deriv_ne (i : Fin n) : f₀.derivative.eval (a i) ≠ 0 := by
    have hder : f₀.derivative.eval (a i) = ∏ j ∈ Finset.univ.erase i, (a i - a j) := by
      dsimp only [f₀]
      rw [(Finset.mul_prod_erase Finset.univ (fun j : Fin n ↦ X - C (a j))
          (Finset.mem_univ i)).symm, derivative_mul, derivative_sub, derivative_X, derivative_C,
        sub_zero, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul,
        add_zero, eval_prod]
      exact Finset.prod_congr rfl fun _ _ ↦ by simp
    rw [hder]; exact Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hj).1 (ha_inj h.symm)
  let B : ℕ := max
    (Finset.univ.sup fun i : Fin n ↦ (addVal 𝒪[E] (f₀.derivative.eval (a i))).toNat + 1)
    ((Finset.univ ×ˢ Finset.univ).sup fun p : Fin n × Fin n ↦
      if p.1 = p.2 then 0 else (addVal 𝒪[E] (a p.1 - a p.2)).toNat + 1)
  have hBderiv (i : Fin n) : addVal 𝒪[E] (f₀.derivative.eval (a i)) < (B : ℕ∞) := by
    rw [← ENat.natCast_toNat ((addVal_eq_top_iff).not.mpr (hf₀_deriv_ne i))]
    exact_mod_cast Nat.lt_of_succ_le ((Finset.le_sup (f := fun j : Fin n ↦
      (addVal 𝒪[E] (f₀.derivative.eval (a j))).toNat + 1) (Finset.mem_univ i)).trans
      (le_max_left _ _))
  have hBdiff (i j : Fin n) (hne : i ≠ j) : addVal 𝒪[E] (a i - a j) < (B : ℕ∞) := by
    rw [← ENat.natCast_toNat ((addVal_eq_top_iff).not.mpr (sub_ne_zero.mpr fun h ↦ hne (ha_inj h)))]
    have hsup := Finset.le_sup (f := fun p : Fin n × Fin n ↦
      if p.1 = p.2 then 0 else (addVal 𝒪[E] (a p.1 - a p.2)).toNat + 1)
      (Finset.mk_mem_product (Finset.mem_univ i) (Finset.mem_univ j))
    simp only [hne, ↓reduceIte] at hsup
    exact_mod_cast Nat.lt_of_succ_le (hsup.trans (le_max_right _ _))
  refine ⟨2 * B + 1, fun g hg_mon hg_deg hg_close ↦ ?_⟩
  have hcoeff_all (j : ℕ) : (g - f₀).coeff j ∈ IsLocalRing.maximalIdeal 𝒪[E] ^ (2 * B + 1) := by
    rw [coeff_sub]; rcases lt_trichotomy j n with hlt | hjeq | hgt
    · exact hg_close j hlt
    · rw [hjeq, show g.coeff n = 1 by rw [← hg_deg]; exact hg_mon.leadingCoeff,
        show f₀.coeff n = 1 by rw [← hf₀_deg]; exact hf₀_mon.leadingCoeff, sub_self]
      exact zero_mem _
    · rw [coeff_eq_zero_of_natDegree_lt (hg_deg.trans_lt hgt),
        coeff_eq_zero_of_natDegree_lt (hf₀_deg.trans_lt hgt), sub_self]; exact zero_mem _
  have hhensel (i : Fin n) : ∃! z : 𝒪[E], g.IsRoot z ∧ (B : ℕ∞) ≤ addVal 𝒪[E] (z - a i) := by
    have hderiv_mem : g.derivative.eval (a i) - f₀.derivative.eval (a i) ∈
        IsLocalRing.maximalIdeal 𝒪[E] ^ (2 * B + 1) := by
      rw [← eval_sub, ← derivative_sub, eval_eq_sum_range]
      exact Submodule.sum_mem _ fun j _ ↦ by
        rw [coeff_derivative]
        exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (hcoeff_all _))
    have hder_lt : addVal 𝒪[E] (f₀.derivative.eval (a i)) <
        addVal 𝒪[E] (g.derivative.eval (a i) - f₀.derivative.eval (a i)) :=
      (hBderiv i).trans_le
        ((show (B : ℕ∞) ≤ ((2 * B + 1 : ℕ) : ℕ∞) by exact_mod_cast (by omega)).trans
          (TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal.mp hderiv_mem))
    have hdr : addVal 𝒪[E] (g.derivative.eval (a i)) < (B : ℕ∞) := by
      rw [show addVal 𝒪[E] (g.derivative.eval (a i)) = addVal 𝒪[E] (f₀.derivative.eval (a i)) by
        rw [← add_sub_cancel (f₀.derivative.eval (a i)) (g.derivative.eval (a i))]
        exact (addVal 𝒪[E]).map_add_eq_of_lt_left hder_lt]; exact hBderiv i
    rw [Polynomial.existsUnique_isRoot_le_addVal_iff g (a i) hdr]
    have hev : ((2 * B + 1 : ℕ) : ℕ∞) ≤ addVal 𝒪[E] (g.eval (a i)) := by
      have hsub := TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal.mp (by
        rw [← eval_sub, eval_eq_sum_range]
        exact Submodule.sum_mem _ fun j _ ↦ Ideal.mul_mem_right _ _ (hcoeff_all j) :
        g.eval (a i) - f₀.eval (a i) ∈ IsLocalRing.maximalIdeal 𝒪[E] ^ (2 * B + 1))
      rwa [show f₀.eval (a i) = 0 by
        rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp), sub_zero] at hsub
    exact ((add_le_add le_rfl hdr.le).trans
      (by exact_mod_cast (show B + B ≤ 2 * B + 1 by omega))).trans hev
  choose r hr_spec _ using hhensel
  refine ⟨r, fun i j hij ↦ ?_, fun i ↦ (hr_spec i).1⟩
  by_contra hne
  exact not_lt_of_ge (by
    rw [show a i - a j = (r j - a j) - (r i - a i) by rw [hij]; ring]
    exact (le_min (hr_spec j).2 (hr_spec i).2).trans ((addVal 𝒪[E]).map_sub _ _)) (hBdiff i j hne)

end HenselSplitting

/-! ### Part 2: `GL_n`-normal generation of `SL_n(F)` from a single nontrivial transvection -/

section GLNormalGeneration

private def diagUnit {F : Type*} [Field F] {n : ℕ} (i₀ : Fin n) (u : Fˣ) : GL (Fin n) F where
  val := diagonal (Function.update (fun _ : Fin n ↦ (1 : F)) i₀ (u : F))
  inv := diagonal (Function.update (fun _ : Fin n ↦ (1 : F)) i₀ (↑u⁻¹ : F))
  val_inv := by
    rw [diagonal_mul_diagonal]; ext r s; by_cases hrs : r = s
    · subst hrs; by_cases hr : r = i₀ <;> [subst hr; skip] <;> simp [Function.update_of_ne, *]
    · simp [diagonal_apply_ne _ hrs, one_apply_ne hrs]
  inv_val := by
    rw [diagonal_mul_diagonal]; ext r s; by_cases hrs : r = s
    · subst hrs; by_cases hr : r = i₀ <;> [subst hr; skip] <;> simp [Function.update_of_ne, *]
    · simp [diagonal_apply_ne _ hrs, one_apply_ne hrs]

private def permUnit {F : Type*} [Field F] {n : ℕ} (σ : Equiv.Perm (Fin n)) : GL (Fin n) F where
  val := Matrix.of fun r s ↦ if r = σ s then (1 : F) else 0
  inv := Matrix.of fun r s ↦ if σ r = s then (1 : F) else 0
  val_inv := by
    ext r s; simp only [Matrix.mul_apply, of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm r)]
    · by_cases h : r = s <;> simp [h]
    · intro k _ hk; simp [show r ≠ σ k from fun h ↦ hk (by rw [h, Equiv.symm_apply_apply])]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  inv_val := by
    ext r s; simp only [Matrix.mul_apply, of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ r)]
    · by_cases h : r = s
      · subst h; simp
      · simp [h, show σ r ≠ σ s from fun h' ↦ h (σ.injective h')]
    · exact fun k _ hk ↦ by simp [Ne.symm hk]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- **`GL_n`-normal generation of `SL_n(F)` from a single nontrivial transvection**:
over any field `F` and `n ≥ 2`, if a subgroup `H ≤ SL_n(F)` is closed under conjugation by
`GL_n(F)` and contains a single nontrivial elementary transvection `transvection hij c` (`c ≠ 0`),
then `H = ⊤`. -/
theorem eq_top_of_mem_transvection_of_conj_gl
    (F : Type*) [Field F] {n : ℕ} (_hn : 2 ≤ n)
    (H : Subgroup (Matrix.SpecialLinearGroup (Fin n) F))
    (hconj : ∀ (g : GL (Fin n) F) (h : Matrix.SpecialLinearGroup (Fin n) F), h ∈ H →
      (⟨g.val * h.val * g.inv, by
        rw [det_mul, det_mul, h.prop, mul_one, ← det_mul, g.val_inv, det_one]⟩ :
        Matrix.SpecialLinearGroup (Fin n) F) ∈ H)
    {i₀ j₀ : Fin n} (hij : i₀ ≠ j₀) {c : F} (hc : c ≠ 0)
    (htrans : Matrix.SpecialLinearGroup.transvection hij c ∈ H) : H = ⊤ := by
  have hsame (a : F) : Matrix.SpecialLinearGroup.transvection hij a ∈ H := by
    by_cases ha : a = 0
    · subst ha
      exact (show Matrix.SpecialLinearGroup.transvection hij (0 : F) = 1 by
        ext r s; simp [Matrix.SpecialLinearGroup.transvection, transvection]) ▸ H.one_mem
    · let g : GL (Fin n) F := diagUnit i₀ (Units.mk0 (a * c⁻¹) (mul_ne_zero ha (inv_ne_zero hc)))
      have heq : (⟨g.val * (Matrix.SpecialLinearGroup.transvection hij c).val * g.inv, by
          rw [det_mul, det_mul, (Matrix.SpecialLinearGroup.transvection hij c).prop,
            mul_one, ← det_mul, g.val_inv, det_one]⟩ : Matrix.SpecialLinearGroup (Fin n) F) =
          Matrix.SpecialLinearGroup.transvection hij a := by
        apply Subtype.ext; change g.val * transvection i₀ j₀ c * g.inv = transvection i₀ j₀ a
        rw [transvection, transvection, mul_add, mul_one, add_mul, g.val_inv]
        congr 1; ext r s; simp only [g, diagUnit, mul_diagonal, diagonal_mul]
        by_cases hr : r = i₀
        · subst hr; by_cases hs : s = j₀
          · subst hs; simp [Matrix.single, Function.update_of_ne hij.symm, inv_mul_cancel_right₀ hc]
          · simp [Matrix.single, Ne.symm hs]
        · simp [Matrix.single, Ne.symm hr]
      exact heq ▸ hconj g _ htrans
  open PaperLib.RingTheory.Noncommutative.StrongApproximation in
  have hall (i' j' : Fin n) (hij' : i' ≠ j') (a : F) : transvectionSL i' j' hij' a ∈ H := by
    let τ₁ := Equiv.swap i₀ i'
    have hτ₁_j_ne : τ₁ j₀ ≠ i' := fun h ↦
      hij (τ₁.injective (h.trans (Equiv.swap_apply_left i₀ i').symm).symm)
    let σ := τ₁.trans (Equiv.swap (τ₁ j₀) j')
    have hσi : σ i₀ = i' := by
      simp only [σ, Equiv.trans_apply, τ₁, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne hτ₁_j_ne.symm hij'
    have hσj : σ j₀ = j' := by simp only [σ, Equiv.trans_apply, Equiv.swap_apply_left]
    let P : GL (Fin n) F := permUnit σ
    have heq : (⟨P.val * (Matrix.SpecialLinearGroup.transvection hij a).val * P.inv, by
        rw [det_mul, det_mul, (Matrix.SpecialLinearGroup.transvection hij a).prop,
          mul_one, ← det_mul, P.val_inv, det_one]⟩ : Matrix.SpecialLinearGroup (Fin n) F) =
        transvectionSL i' j' hij' a := by
      apply Subtype.ext; change P.val * transvection i₀ j₀ a * P.inv = transvection i' j' a
      rw [transvection, transvection, mul_add, mul_one, add_mul, P.val_inv]
      congr 1; ext r s; simp only [Matrix.mul_apply, P, permUnit, of_apply, Matrix.single]
      rw [Finset.sum_eq_single (σ.symm s)]
      · rw [Finset.sum_eq_single i₀]
        · by_cases hr : i' = r
          · subst hr; by_cases hs : j' = s
            · subst hs; rw [← (show j₀ = σ.symm j' by rw [← hσj, Equiv.symm_apply_apply])]
              simp only [hσi, hσj, ↓reduceIte, mul_one, one_mul, and_self]
            · have h2 : j₀ ≠ σ.symm s := fun h ↦ hs (by rw [← hσj, h, Equiv.apply_symm_apply])
              simp only [hσi, hs, h2, ↓reduceIte, mul_zero, zero_mul, and_false]
          · simp [hr, show r ≠ σ i₀ by rw [hσi]; exact Ne.symm hr]
        · exact fun k _ hk ↦ by simp [hk.symm]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      · exact fun k _ hk ↦ by
          simp [show σ k ≠ s from fun h ↦ hk (by rw [← h, Equiv.symm_apply_apply])]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    exact heq ▸ hconj P _ (hsame a)
  open PaperLib.RingTheory.Noncommutative.StrongApproximation in
  have hle : elementarySubgroup n F ≤ H :=
    (Subgroup.closure_le H).mpr fun _ ⟨i', j', hij', a, h⟩ ↦ h ▸ hall i' j' hij' a
  open PaperLib.RingTheory.Noncommutative.StrongApproximation in
  rw [elementarySubgroup_eq_top_of_isLocalRing] at hle; exact top_le_iff.mp hle

end GLNormalGeneration

/-! ### Part 3: Eichler splitting subfields over `ℚ` -/

section EichlerSplittingRat

open scoped IntermediateField AdicCompletionExtension

private noncomputable def intToLocalInt {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : 𝓞 K →+* 𝒪[v.adicCompletion K] :=
  (algebraMap (𝓞 K) (v.adicCompletion K)).codRestrict _ v.algebraMap_mem_integer_adicCompletion

private theorem intToLocalInt_mem_maximalIdeal_pow_of_mem_prod {K : Type*} [Field K] [NumberField K]
    {S : Finset (HeightOneSpectrum (𝓞 K))} {N : ℕ} {x : 𝓞 K}
    (hx : x ∈ ∏ v ∈ S, v.asIdeal ^ N) {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ S) :
    intToLocalInt v x ∈ 𝓂[v.adicCompletion K] ^ N :=
  (v.mem_maximalIdeal_integer_pow_iff).mpr <|
    (v.mem_asIdeal_pow_iff_valued_algebraMap_le (K := K)).mp
      (Ideal.dvd_iff_le.mp (Finset.dvd_prod_of_mem (fun u ↦ u.asIdeal ^ N) hv) hx)

private theorem exists_int_forall_sub_mem_maximalIdeal_pow {K : Type*} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (α : ∀ v : HeightOneSpectrum (𝓞 K), 𝒪[v.adicCompletion K]) (N : ℕ) :
    ∃ b₀ : 𝓞 K, ∀ v ∈ S, intToLocalInt v b₀ - α v ∈ 𝓂[v.adicCompletion K] ^ N := by
  obtain ⟨b₀, hb₀⟩ := HeightOneSpectrum.exists_forall_valued_sub_le (K := K) S
    (fun v ↦ v.integerEquivAdicCompletionIntegers (α v)) (fun _ ↦ N)
  refine ⟨b₀, fun v hv ↦ ?_⟩
  rw [v.mem_maximalIdeal_integer_pow_iff, AddSubgroupClass.coe_sub, Valuation.map_sub_swap]
  have h := hb₀ v hv; rwa [v.coe_integerEquivAdicCompletionIntegers] at h

private noncomputable def mkMonicPoly {R : Type*} [CommRing R] (n : ℕ) (b : ℕ → R) : R[X] :=
  X ^ n + ∑ i ∈ Finset.range n, C (b i) * X ^ i

private theorem mkMonicPoly_props {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ) (b : ℕ → R) :
    (mkMonicPoly n b).natDegree = n ∧ (mkMonicPoly n b).Monic ∧
      ∀ j < n, (mkMonicPoly n b).coeff j = b j := by
  have hsum (j : ℕ) :
      (∑ i ∈ Finset.range n, C (b i) * X ^ i).coeff j = if j < n then b j else 0 := by
    rw [← Polynomial.lcoeff_apply, map_sum]; simp only [Polynomial.lcoeff_apply]
    by_cases hj : j < n
    · rw [ite_eq_left hj, Finset.sum_eq_single j]
      · simp [coeff_C_mul, coeff_X_pow]
      · intro i _ hij; simp [coeff_C_mul, coeff_X_pow, hij.symm]
      · exact fun h ↦ absurd (Finset.mem_range.mpr hj) h
    · rw [ite_eq_right hj]
      exact Finset.sum_eq_zero fun i hi ↦ by
        have hji : j ≠ i := fun h ↦ hj (h.symm ▸ Finset.mem_range.mp hi)
        simp [coeff_C_mul, coeff_X_pow, hji]
  have hcn : (mkMonicPoly n b).coeff n = 1 := by
    rw [mkMonicPoly, coeff_add, coeff_X_pow_self, hsum n]; simp
  have hdeg : (mkMonicPoly n b).natDegree = n :=
    le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun j hnj ↦ by
      rw [mkMonicPoly, coeff_add, coeff_X_pow, hsum j]; simp [not_lt.mpr hnj.le, hnj.ne'])
      (le_natDegree_of_ne_zero (by rw [hcn]; exact one_ne_zero))
  exact ⟨hdeg, by rw [Monic, leadingCoeff, hdeg, hcn], fun j hjn ↦ by
    rw [mkMonicPoly, coeff_add, coeff_X_pow, hsum j]; simp [hjn, hjn.ne]⟩

private theorem mkMonicPoly_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ)
    (b : ℕ → R) : (mkMonicPoly n b).map f = mkMonicPoly n (fun i ↦ f (b i)) := by
  simp [mkMonicPoly, Polynomial.map_sum]

private theorem mkMonicPoly_eval {R : Type*} [CommRing R] (n : ℕ) (b : ℕ → R) (t : R) :
    (mkMonicPoly n b).eval t = t ^ n + ∑ i ∈ Finset.range n, b i * t ^ i := by
  change (evalRingHom t) (X ^ n + ∑ i ∈ Finset.range n, C (b i) * X ^ i) = _
  rw [map_add, map_sum]; simp

private theorem exists_prime_asIdeal_eq_span_rat (v : HeightOneSpectrum (𝓞 ℚ)) :
    ∃ p : ℕ, Nat.Prime p ∧ v.asIdeal = Ideal.span {(p : 𝓞 ℚ)} := by
  let e := Rat.ringOfIntegersEquiv; let I : Ideal ℤ := v.asIdeal.map e.toRingHom
  have hI_prime : I.IsPrime := Ideal.map_isPrime_of_equiv e
  have hI_ne_bot : I ≠ ⊥ := fun hbot ↦ v.ne_bot <| eq_bot_iff.mpr fun x hx ↦ by
    have hmem : e x ∈ I := Ideal.mem_map_of_mem e.toRingHom hx
    rw [hbot, Ideal.mem_bot] at hmem; simpa [Ideal.mem_bot] using e.injective (by simpa using hmem)
  let g := Submodule.IsPrincipal.generator I
  have hI_span : I = Ideal.span {g} := (Submodule.IsPrincipal.span_singleton_generator I).symm
  let p : ℕ := g.natAbs
  refine ⟨p, Int.prime_iff_natAbs_prime.mp ((Ideal.span_singleton_prime fun hg0 ↦
    hI_ne_bot (by rw [hI_span, hg0, Ideal.span_singleton_zero])).mp (hI_span ▸ hI_prime)), ?_⟩
  have hI_span_p : I = Ideal.span {(p : ℤ)} := by
    rw [hI_span]; rcases Int.natAbs_eq g with h | h
    · exact congrArg (fun z : ℤ ↦ Ideal.span {z}) h
    · rw [h, Ideal.span_singleton_neg]
  rw [show v.asIdeal = I.map e.symm.toRingHom by
    rw [Ideal.map_map, show e.symm.toRingHom.comp e.toRingHom = RingHom.id _ by ext x; simp,
      Ideal.map_id], hI_span_p, Ideal.map_span, Set.image_singleton]
  change Ideal.span {e.symm (p : ℤ)} = Ideal.span {(p : 𝓞 ℚ)}; rw [map_natCast]

private theorem exists_heightOneSpectrum_notMem_rat (S : Finset (HeightOneSpectrum (𝓞 ℚ))) :
    ∃ v : HeightOneSpectrum (𝓞 ℚ), v ∉ S := by
  let e := Rat.ringOfIntegersEquiv
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (S.sup (fun v ↦ v.asIdeal.absNorm) + 2)
  let I : Ideal (𝓞 ℚ) := (Ideal.span {(p : ℤ)}).map e.symm.toRingHom
  have hI_prime : I.IsPrime := by
    have : (Ideal.span {(p : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp_prime.ne_zero)).mpr
        (Nat.prime_iff_prime_int.mp hp_prime)
    exact Ideal.map_isPrime_of_equiv e.symm
  have hI_ne_bot : I ≠ ⊥ := fun hbot ↦ hp_prime.ne_zero <| Int.natCast_eq_zero.mp <| by
    have hmem : e.symm (p : ℤ) ∈ I := Ideal.mem_map_of_mem e.symm.toRingHom (Ideal.subset_span rfl)
    rw [hbot, Ideal.mem_bot] at hmem; simpa using congrArg e hmem
  let v : HeightOneSpectrum (𝓞 ℚ) := ⟨I, hI_prime, hI_ne_bot⟩
  refine ⟨v, fun hvS ↦ ?_⟩
  have hle := Finset.le_sup (f := fun u : HeightOneSpectrum (𝓞 ℚ) ↦ u.asIdeal.absNorm) hvS
  have hnorm : v.asIdeal.absNorm = p := by
    have hfin : Module.finrank ℤ (𝓞 ℚ) = 1 := by
      simpa using LinearEquiv.finrank_eq e.toIntAlgEquiv.toLinearEquiv
    rw [show v.asIdeal = Ideal.span {(p : 𝓞 ℚ)} by
      change (Ideal.span {(p : ℤ)}).map e.symm.toRingHom = Ideal.span {(p : 𝓞 ℚ)}
      rw [Ideal.map_span, Set.image_singleton]; simp [map_natCast], Ideal.absNorm_span_singleton,
      show Algebra.norm ℤ (p : 𝓞 ℚ) = (p : ℤ) by
        simpa [hfin] using Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 ℚ) (p : ℤ)]; simp
  omega

private theorem eval_pos_of_even_of_large_const {n : ℕ} (heven : Even n) (hn2 : 2 ≤ n)
    (c : ℕ → ℝ) (c₀ : ℝ)
    (hc₀ : (∑ i ∈ Finset.Ico 1 n, |c i|) * (∑ i ∈ Finset.Ico 1 n, |c i| + 1) ^ n < c₀) (t : ℝ) :
    0 < t ^ n + (∑ i ∈ Finset.Ico 1 n, c i * t ^ i) + c₀ := by
  let C : ℝ := ∑ i ∈ Finset.Ico 1 n, |c i|
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ abs_nonneg (c i)
  let R : ℝ := C + 1; have hR : 1 ≤ R := by linarith
  have hc₀_pos : 0 < c₀ := lt_of_le_of_lt (mul_nonneg hC (by positivity)) hc₀
  have htn : 0 ≤ t ^ n := heven.pow_nonneg t
  have hbound (M : ℝ) (hM : ∀ i ∈ Finset.Ico 1 n, |t| ^ i ≤ M) :
      |∑ i ∈ Finset.Ico 1 n, c i * t ^ i| ≤ C * M :=
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ by
      rw [abs_mul, abs_pow]; exact mul_le_mul_of_nonneg_left (hM i hi) (abs_nonneg _))).trans_eq
      (Finset.sum_mul _ _ _).symm
  rcases lt_or_ge R |t| with htR | htR
  · have hsum := hbound (|t| ^ (n - 1)) fun i hi ↦
      pow_le_pow_right₀ (hR.trans htR.le) (Nat.le_pred_of_lt (Finset.mem_Ico.mp hi).2)
    have hdom : C * |t| ^ (n - 1) < t ^ n := by
      have h1 : C * |t| ^ (n - 1) < |t| * |t| ^ (n - 1) :=
        mul_lt_mul_of_pos_right (by dsimp [R] at htR; linarith) (pow_pos (by linarith) _)
      rw [← pow_succ', Nat.sub_add_cancel (by omega)] at h1
      rwa [show |t| ^ n = t ^ n by rw [← abs_pow, abs_of_nonneg htn]] at h1
    linarith [neg_le_of_abs_le hsum]
  · have hsum := hbound (R ^ n) fun i hi ↦
      (pow_le_pow_left₀ (abs_nonneg t) htR i).trans
        (pow_le_pow_right₀ hR (Finset.mem_Ico.mp hi).2.le)
    linarith [neg_le_of_abs_le hsum]

private theorem isSplittingField_adjoinRoot_of_local (K : Type) [Field K] [NumberField K]
    (A : Type) [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A]
    [FiniteDimensional K A] {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
      finiteInvAt K v (Additive.ofMul (BrauerGroup.mk (CSA.of K A))) = 0)
    {g : K[X]} (hg_mon : g.Monic) (hg_deg : g.natDegree = deg K A) (hg_irr : Irreducible g)
    (hg_fin : ∀ v ∈ S, Irreducible (g.map (algebraMap K (v.adicCompletion K))))
    (hg_inf : ∀ (w : InfinitePlace K) (hw : w.IsReal), ¬ IsSplittingField K A w.Completion →
      ∀ t : ℝ, (g.map (w.embedding_of_isReal hw)).eval t ≠ 0) :
    let _ : Fact (Irreducible g) := ⟨hg_irr⟩
    IsSplittingField K A (AdjoinRoot g) := by
  classical
  let _ : Fact (Irreducible g) := ⟨hg_irr⟩; let L := AdjoinRoot g
  have _ : FiniteDimensional K L := (AdjoinRoot.powerBasis hg_irr.ne_zero).finite
  have _ : NumberField L := NumberField.of_module_finite K L
  have heval_root {R : Type} [CommRing R] (φ : L →+* R) :
      eval₂ (φ.comp (algebraMap K L)) (φ (AdjoinRoot.root g)) g = 0 := by
    rw [← hom_eval₂, show eval₂ (algebraMap K L) (AdjoinRoot.root g) g = 0 from
      AdjoinRoot.eval₂_root g, map_zero]
  rw [← mk_mem_ker_baseChange_iff_isSplittingField, MonoidHom.mem_ker,
    baseChange_eq_one_iff_forall_places K L (BrauerGroup.mk (CSA.of K A))]
  refine ⟨fun v u _ ↦ ?_, fun w u _ hw _ ↦ ?_⟩
  · by_cases hv : v ∈ S
    · let F := v.adicCompletion K; let E := u.adicCompletion L
      let β : E := algebraMap L E (AdjoinRoot.root g)
      have haeval : aeval β (g.map (algebraMap K F)) = 0 := by
        rw [aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq K F E,
          IsScalarTower.algebraMap_eq K L E]; exact heval_root (algebraMap L E)
      have hdegβ : finrank F F⟮β⟯ = deg K A := by
        rw [_root_.IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral β),
          (minpoly.eq_of_irreducible_of_monic (hg_fin v hv) haeval (hg_mon.map _)).symm,
          hg_mon.natDegree_map, hg_deg]
      have hdvd_deg :
          PaperLib.BrauerGroup.index (baseChange K F (BrauerGroup.mk (CSA.of K A))) ∣ deg K A := by
        rw [baseChange_mk, PaperLib.BrauerGroup.index_mk, ← deg_baseChange K F A]
        exact index_dvd_deg F (F ⊗[K] A)
      exact hdvd_deg.trans ⟨finrank F⟮β⟯ E, by rw [← hdegβ, finrank_mul_finrank F F⟮β⟯ E]⟩
    · rw [(finiteInvAt_ofMul_eq_zero_iff K v _).mp (hS v hv), PaperLib.BrauerGroup.index_one]
      exact one_dvd _
  · rcases u.isReal_or_isComplex with hu | hu
    · exfalso
      have hnsplit : ¬ IsSplittingField K A w.Completion := by
        rwa [← Algebra.infiniteInvAt_mk_eq_zero_iff_isSplittingField]
      have hcomap : u.comap (algebraMap K L) = w := InfinitePlace.LiesOver.comap_eq u w
      have hcomp_emb : (u.embedding_of_isReal hu).comp (algebraMap K L) =
          w.embedding_of_isReal hw := by
        ext c; subst hcomap
        rw [RingHom.comp_apply, InfinitePlace.embedding_of_isReal_comap, RingHom.comp_apply]
      exact hg_inf w hw hnsplit (u.embedding_of_isReal hu (AdjoinRoot.root g)) <| by
        rw [eval_map, ← hcomp_emb]; exact heval_root (u.embedding_of_isReal hu)
    · exact hu

private theorem exists_inf_order_integral_norm_one_unit
    (A : Type) [Ring A] [Algebra ℚ A] [Algebra.IsCentral ℚ A] [IsSimpleRing A]
    [FiniteDimensional ℚ A] (L : Type) [Field L] [NumberField L] (ι : L →ₐ[ℚ] A)
    (hfin : finrank ℚ L = deg ℚ A) (hrank : 1 ≤ NumberField.Units.rank L) :
    ∃ η : Aˣ, reducedNorm ℚ A (η : A) = 1 ∧ IsIntegral ℤ (η : A) ∧
      ∀ m : ℕ, 0 < m → η ^ m ≠ 1 := by
  let i₀ : Fin (NumberField.Units.rank L) := ⟨0, by omega⟩
  let u : (𝓞 L)ˣ := NumberField.Units.fundSystem L i₀
  let u2L : Lˣ := Units.map (algebraMap (𝓞 L) L).toMonoidHom (u ^ 2)
  let η : Aˣ := Units.map ι.toMonoidHom u2L
  refine ⟨η, ?_, ?_, fun m hm heq ↦ ?_⟩
  · rw [show (η : A) = ι (((u : 𝓞 L) : L) ^ 2) by simp [η, u2L],
      reducedNorm_algHom_maximalSubfield ℚ ι hfin, map_pow,
      Algebra.norm_localization ℤ (nonZeroDivisors ℤ) (u : 𝓞 L)]
    have hnorm_unit : IsUnit (Algebra.norm ℤ (u : 𝓞 L)) :=
      isUnit_iff_exists_inv.mpr ⟨_, by rw [← map_mul, Units.mul_inv, map_one]⟩
    rcases Int.isUnit_iff.mp hnorm_unit with h1 | hneg1 <;> [rw [h1]; rw [hneg1]] <;> norm_num
  · rw [show (η : A) = ι ((((u ^ 2 : (𝓞 L)ˣ) : 𝓞 L) : L)) by simp [η, u2L]]
    exact (((u ^ 2 : (𝓞 L)ˣ) : 𝓞 L).prop).map (ι.restrictScalars ℤ)
  · have h1 : ι (((u ^ (2 * m) : (𝓞 L)ˣ) : 𝓞 L) : L) = ι 1 := by
      rw [← (show (η ^ m : Aˣ).val = ι (((u ^ (2 * m) : (𝓞 L)ˣ) : 𝓞 L) : L) by
        simp [η, u2L, pow_mul]), heq, Units.val_one, map_one]
    have h3 : u ^ (2 * m) = 1 := Units.ext (Subtype.ext (ι.injective h1))
    obtain ⟨_, _, huniq⟩ := NumberField.Units.exist_unique_eq_mul_prod L (1 : (𝓞 L)ˣ)
    let e0 : Fin (NumberField.Units.rank L) → ℤ := fun _ ↦ 0
    let e1 : Fin (NumberField.Units.rank L) → ℤ := Pi.single i₀ ((2 * m : ℕ) : ℤ)
    have hrep1 : (1 : (𝓞 L)ˣ) =
        (1 : Units.torsion L) * ∏ i, NumberField.Units.fundSystem L i ^ e1 i := by
      rw [Finset.prod_eq_single i₀]
      · simp only [e1, Pi.single_eq_same, zpow_natCast, OneMemClass.coe_one, one_mul]; exact h3.symm
      · intro j _ hj; simp [e1, Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have he_eq : ((1 : Units.torsion L), e1) = ((1 : Units.torsion L), e0) :=
      (huniq _ hrep1).trans (huniq _ (by simp [e0])).symm
    have hval0 : e1 i₀ = e0 i₀ := congrFun (congrArg Prod.snd he_eq) i₀
    simp only [e1, e0, Pi.single_eq_same] at hval0; omega

private theorem exists_eichler_splitting_poly_rat
    (A : Type) [Ring A] [Algebra ℚ A] [Algebra.IsCentral ℚ A] [IsSimpleRing A]
    [FiniteDimensional ℚ A] (hn : 2 ≤ deg ℚ A)
    (hE : deg ℚ A ≠ 2 ∨ ∃ w₀ : InfinitePlace ℚ, IsSplittingField ℚ A w₀.Completion)
    (v₀ : HeightOneSpectrum (𝓞 ℚ))
    (hv₀_split : @IsSplittingField ℚ A (v₀.adicCompletion ℚ) _ _ _ _
      (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v₀)) :
    ∃ (g : (𝓞 ℚ)[X]) (hg_irr : Irreducible (g.map (algebraMap (𝓞 ℚ) ℚ))),
      g.Monic ∧ g.natDegree = deg ℚ A ∧
      (∃ r : Fin (deg ℚ A) → 𝒪[v₀.adicCompletion ℚ],
        Function.Injective r ∧ ∀ i, (g.map (intToLocalInt v₀)).IsRoot (r i)) ∧
      let _ : Fact (Irreducible (g.map (algebraMap (𝓞 ℚ) ℚ))) := ⟨hg_irr⟩
      let _ : NumberField (AdjoinRoot (g.map (algebraMap (𝓞 ℚ) ℚ))) :=
        NumberField.of_module_finite ℚ _
      IsSplittingField ℚ A (AdjoinRoot (g.map (algebraMap (𝓞 ℚ) ℚ))) ∧
      1 ≤ NumberField.Units.rank (AdjoinRoot (g.map (algebraMap (𝓞 ℚ) ℚ))) := by
  classical
  set n := deg ℚ A
  let S_ram := ClassFieldTheory.brauerSupport ℚ
    (ClassFieldTheory.brauerGroupEquivBr ℚ (Additive.ofMul (BrauerGroup.mk (CSA.of ℚ A))))
  obtain ⟨v_aux, hv_aux⟩ := exists_heightOneSpectrum_notMem_rat (insert v₀ S_ram)
  let S_irr : Finset (HeightOneSpectrum (𝓞 ℚ)) := insert v_aux (S_ram.erase v₀)
  have hv₀_not_irr : v₀ ∉ S_irr := by
    simp only [S_irr, Finset.mem_insert, Finset.mem_erase, not_or]
    exact ⟨fun h ↦ hv_aux (h ▸ Finset.mem_insert_self v₀ S_ram), fun h ↦ h.1 rfl⟩
  let S : Finset (HeightOneSpectrum (𝓞 ℚ)) := insert v₀ S_irr
  choose f_loc hf_mon hf_deg _ hf_irr using fun v : HeightOneSpectrum (𝓞 ℚ) ↦
    Algebra.exists_monic_irreducible_natDegree_eq_and_coeff_zero_eq (v.adicCompletion ℚ)
      (by omega : 0 < n) (one_ne_zero : (1 : 𝒪[v.adicCompletion ℚ]) ≠ 0)
  choose T_loc hT_loc using fun v : HeightOneSpectrum (𝓞 ℚ) ↦
    Algebra.exists_irreducible_perturbation_bound (v.adicCompletion ℚ) (f_loc v) (hf_mon v)
      (hf_irr v)
  let f₀ : 𝒪[v₀.adicCompletion ℚ][X] :=
    ∏ i : Fin n, (Polynomial.X - Polynomial.C (i.1 : 𝒪[v₀.adicCompletion ℚ]))
  obtain ⟨T_split, hT_split⟩ :=
    exists_splitting_perturbation_bound (v₀.adicCompletion ℚ) (n := n) (by omega)
  let N : ℕ := max (S_irr.sup T_loc) T_split + 1
  let target (j : ℕ) (v : HeightOneSpectrum (𝓞 ℚ)) : 𝒪[v.adicCompletion ℚ] :=
    if h : v = v₀ then h ▸ f₀.coeff j else (f_loc v).coeff j
  choose a₀ ha₀_close using fun j : ℕ ↦
    exists_int_forall_sub_mem_maximalIdeal_pow S (target j) N
  let I_mod : Ideal (𝓞 ℚ) := ∏ v ∈ S, v.asIdeal ^ N
  have hI_ne : I_mod ≠ ⊥ := Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero N v.ne_bot
  let m_nat : ℕ := I_mod.absNorm
  have hm_pos : 0 < m_nat := by
    rw [show m_nat = I_mod.absNorm from rfl, Ideal.absNorm_of_ne_bot hI_ne]
    exact Ring.HasFiniteQuotients.cardQuot_pos I_mod hI_ne
  have hm_mem : (m_nat : 𝓞 ℚ) ∈ I_mod := Ideal.absNorm_mem I_mod
  have hshift_close (a : ℕ → 𝓞 ℚ) (j₀ k_shift : ℕ)
      (ha : ∀ j < n, ∀ v ∈ S, intToLocalInt v (a j) - target j v ∈ 𝓂[v.adicCompletion ℚ] ^ N) :
      ∀ j < n, ∀ v ∈ S,
        intToLocalInt v (Function.update a j₀ (a j₀ + (k_shift * m_nat : ℕ)) j) - target j v ∈
          𝓂[v.adicCompletion ℚ] ^ N := fun j hj v hv ↦ by
    by_cases hjj : j = j₀
    · subst hjj
      rw [show intToLocalInt v (Function.update a j (a j + (k_shift * m_nat : ℕ)) j) -
          target j v = (intToLocalInt v (a j) - target j v) +
            intToLocalInt v ((k_shift * m_nat : ℕ) : 𝓞 ℚ) by
        simp only [Function.update_self, map_add]; ring]
      exact add_mem (ha j hj v hv) (intToLocalInt_mem_maximalIdeal_pow_of_mem_prod
        (by rw [Nat.cast_mul]; exact I_mod.mul_mem_left _ hm_mem) hv)
    · rw [Function.update_of_ne hjj]; exact ha j hj v hv
  have hsplit_from (a : ℕ → 𝓞 ℚ)
      (ha_close : ∀ j < n, ∀ v ∈ S, intToLocalInt v (a j) - target j v ∈ 𝓂[v.adicCompletion ℚ] ^ N)
      (hinf : ∀ (w : InfinitePlace ℚ) (hw : w.IsReal), ¬ IsSplittingField ℚ A w.Completion →
        ∀ t : ℝ, (((mkMonicPoly n a).map (algebraMap (𝓞 ℚ) ℚ)).map
          (w.embedding_of_isReal hw)).eval t ≠ 0) :
      let g := mkMonicPoly n a; let gℚ := g.map (algebraMap (𝓞 ℚ) ℚ)
      ∃ (hg_irr : Irreducible gℚ), g.Monic ∧ g.natDegree = n ∧
        (∃ r : Fin n → 𝒪[v₀.adicCompletion ℚ],
          Function.Injective r ∧ ∀ i, (g.map (intToLocalInt v₀)).IsRoot (r i)) ∧
        let _ : Fact (Irreducible gℚ) := ⟨hg_irr⟩
        IsSplittingField ℚ A (AdjoinRoot gℚ) := by
    let g := mkMonicPoly n a; let gℚ := g.map (algebraMap (𝓞 ℚ) ℚ)
    obtain ⟨hg_deg, hg_mon, hg_coeff⟩ := mkMonicPoly_props n a
    have hg_loc_irr : ∀ v ∈ S_irr, Irreducible (gℚ.map (algebraMap ℚ (v.adicCompletion ℚ))) := by
      intro v hv; have hv_ne : v ≠ v₀ := fun h ↦ hv₀_not_irr (h ▸ hv)
      let gv : 𝒪[v.adicCompletion ℚ][X] := g.map (intToLocalInt v)
      have hgv_mon : gv.Monic := hg_mon.map _
      have hgv_deg_n : gv.natDegree = n := by rw [hg_mon.natDegree_map, hg_deg]
      rw [← (show gv.map (algebraMap 𝒪[v.adicCompletion ℚ] (v.adicCompletion ℚ)) =
          gℚ.map (algebraMap ℚ (v.adicCompletion ℚ)) by
        rw [Polynomial.map_map, Polynomial.map_map]; congr 1; ext r
        obtain ⟨z, hz⟩ := Rat.ringOfIntegersEquiv.symm.surjective r
        rw [← hz, show Rat.ringOfIntegersEquiv.symm z = (z : 𝓞 ℚ) from map_intCast _ z]
        simp only [map_intCast])]
      refine hT_loc v gv hgv_mon (hgv_deg_n.trans (hf_deg v).symm) fun j ↦
        Ideal.pow_le_pow_right (((Finset.le_sup (f := T_loc) hv).trans
          (le_max_left _ T_split)).trans (Nat.le_succ _)) ?_
      rcases lt_trichotomy j n with hlt | hjeq | hgt
      · have h1 := ha_close j hlt v (Finset.mem_insert_of_mem hv)
        simp only [target, dite_eq_right hv_ne] at h1
        rwa [show gv.coeff j = intToLocalInt v (a j) by rw [coeff_map, hg_coeff j hlt]]
      · rw [hjeq, show gv.coeff n = 1 by rw [← hgv_deg_n]; exact hgv_mon.leadingCoeff,
          show (f_loc v).coeff n = 1 by rw [← hf_deg v]; exact (hf_mon v).leadingCoeff, sub_self]
        exact zero_mem _
      · rw [coeff_eq_zero_of_natDegree_lt (hgv_deg_n.trans_lt hgt),
          coeff_eq_zero_of_natDegree_lt ((hf_deg v).trans_lt hgt), sub_self]; exact zero_mem _
    have hgℚ_irr : Irreducible gℚ :=
      Monic.irreducible_of_irreducible_map (algebraMap ℚ (v_aux.adicCompletion ℚ)) gℚ
        (hg_mon.map _) (hg_loc_irr v_aux (Finset.mem_insert_self v_aux _))
    refine ⟨hgℚ_irr, hg_mon, hg_deg,
      hT_split (g.map (intToLocalInt v₀)) (hg_mon.map _) (by rw [hg_mon.natDegree_map, hg_deg])
        fun j hlt ↦ Ideal.pow_le_pow_right
          ((le_max_right (S_irr.sup T_loc) T_split).trans (Nat.le_succ _)) (by
            have h1 := ha_close j hlt v₀ (Finset.mem_insert_self v₀ S_irr)
            simp only [target, ↓reduceDIte] at h1
            rwa [show (g.map (intToLocalInt v₀)).coeff j = intToLocalInt v₀ (a j) by
              rw [coeff_map, hg_coeff j hlt]]), ?_⟩
    refine isSplittingField_adjoinRoot_of_local ℚ A (S := S_irr) (fun v hv ↦ ?_)
      (hg_mon.map _) (by rw [hg_mon.natDegree_map, hg_deg]) hgℚ_irr
      (fun v hv ↦ by convert hg_loc_irr v hv using 2; exact RingHom.ext_rat _ _) hinf
    by_cases hv0 : v = v₀
    · subst hv0; exact (Algebra.finiteInvAt_mk_eq_zero_iff_isSplittingField ℚ v A).mpr hv₀_split
    · rw [finiteInvAt_apply]
      exact ClassFieldTheory.finiteInvAt_eq_zero_of_notMem_brauerSupport ℚ fun hmem ↦
        hv (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hv0, hmem⟩))
  have hrank_of_ge3 (gℚ : ℚ[X]) (hg_irr : Irreducible gℚ) (hg_deg : gℚ.natDegree = n)
      (hn3 : 3 ≤ n) :
      let _ : Fact (Irreducible gℚ) := ⟨hg_irr⟩
      let _ : NumberField (AdjoinRoot gℚ) := NumberField.of_module_finite ℚ _
      1 ≤ NumberField.Units.rank (AdjoinRoot gℚ) := by
    let _ : Fact (Irreducible gℚ) := ⟨hg_irr⟩
    let _ : NumberField (AdjoinRoot gℚ) := NumberField.of_module_finite ℚ _
    have hfin : finrank ℚ (AdjoinRoot gℚ) = n := by
      rw [(AdjoinRoot.powerBasis hg_irr.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hg_deg]
    have := InfinitePlace.card_add_two_mul_card_eq_rank (AdjoinRoot gℚ)
    have := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces (AdjoinRoot gℚ)
    change 1 ≤ Fintype.card (InfinitePlace (AdjoinRoot gℚ)) - 1; omega
  by_cases hsplit_inf : ∃ w₀ : InfinitePlace ℚ, IsSplittingField ℚ A w₀.Completion
  · obtain ⟨w₀, hw₀_split⟩ := hsplit_inf
    have hall_inf_split : ∀ w : InfinitePlace ℚ, IsSplittingField ℚ A w.Completion :=
      fun w ↦ by rwa [Subsingleton.elim w w₀]
    by_cases hn2 : n = 2
    · let a0R : ℝ := ((a₀ 0 : 𝓞 ℚ) : ℚ); let a1R : ℝ := ((a₀ 1 : 𝓞 ℚ) : ℚ)
      obtain ⟨k₁, hk₁⟩ := exists_nat_gt (|a1R| + 4 * |a0R| + 4)
      let a : ℕ → 𝓞 ℚ := Function.update a₀ 1 (a₀ 1 + (k₁ * m_nat : ℕ))
      obtain ⟨hgℚ_irr, hg_mon, hg_deg, hg_split_v₀, hsplitL⟩ :=
        hsplit_from a (hshift_close a₀ 1 k₁ (fun j _ v hv ↦ ha₀_close j v hv))
          (fun w _ hnsplit ↦ absurd (hall_inf_split w) hnsplit)
      let g := mkMonicPoly n a; let gℚ := g.map (algebraMap (𝓞 ℚ) ℚ)
      let _ : Fact (Irreducible gℚ) := ⟨hgℚ_irr⟩
      let _ : NumberField (AdjoinRoot gℚ) := NumberField.of_module_finite ℚ _
      refine ⟨g, hgℚ_irr, hg_mon, hg_deg, hg_split_v₀, hsplitL, ?_⟩
      let bR : ℝ := ((a 1 : 𝓞 ℚ) : ℚ); let cR : ℝ := ((a 0 : 𝓞 ℚ) : ℚ)
      have hkm : (k₁ : ℝ) ≤ (k₁ : ℝ) * (m_nat : ℝ) :=
        le_mul_of_one_le_right (Nat.cast_nonneg k₁) (by exact_mod_cast hm_pos)
      have hbR_gt : 4 * |cR| + 4 < bR := by
        rw [show cR = a0R by simp [cR, a0R, a],
          show bR = a1R + (k₁ : ℝ) * (m_nat : ℝ) by simp [bR, a1R, a]]; linarith [neg_abs_le a1R]
      have hdisc_pos : 0 < bR ^ 2 - 4 * cR := by nlinarith [le_abs_self cR, abs_nonneg cR]
      let s := Real.sqrt (bR ^ 2 - 4 * cR)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc_pos
      have hs_sq : s ^ 2 = bR ^ 2 - 4 * cR := Real.sq_sqrt hdisc_pos.le
      let t₁ := (-bR + s) / 2; let t₂ := (-bR - s) / 2
      have ht_ne : t₁ ≠ t₂ := by dsimp [t₁, t₂]; linarith
      have heval_real (t : ℝ) (ht : t ^ 2 + bR * t + cR = 0) :
          eval₂ (algebraMap ℚ ℝ) t gℚ = 0 := by
        rw [eval₂_eq_eval_map, show gℚ.map (algebraMap ℚ ℝ) =
            mkMonicPoly 2 (fun i ↦ ((a i : 𝓞 ℚ) : ℝ)) by
              simp only [gℚ, g, hn2, mkMonicPoly_map]; rfl,
          mkMonicPoly_eval, Finset.sum_range_succ, Finset.sum_range_one]
        simpa [bR, cR] using (by linarith : t ^ 2 + (cR * 1 + bR * t) = 0)
      let τ (t : ℝ) (ht : t ^ 2 + bR * t + cR = 0) : AdjoinRoot gℚ →+* ℂ :=
        Complex.ofRealHom.comp
          (AdjoinRoot.liftAlgHom gℚ (Algebra.ofId ℚ ℝ) t (heval_real t ht)).toRingHom
      have hτ (t : ℝ) (ht) : τ t ht (AdjoinRoot.root gℚ) = (t : ℂ) := by
        simp only [τ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Complex.ofRealHom_eq_coe]
        exact congrArg Complex.ofReal (AdjoinRoot.liftAlgHom_root _ _ _ _)
      let φ₁ := τ t₁ (by dsimp [t₁]; nlinarith [hs_sq])
      let φ₂ := τ t₂ (by dsimp [t₂]; nlinarith [hs_sq])
      have hpl_ne : InfinitePlace.mk φ₁ ≠ InfinitePlace.mk φ₂ := fun h ↦ by
        rw [InfinitePlace.mk_eq_iff] at h
        rcases h with h | h <;>
          have hv := congrArg (fun f : AdjoinRoot gℚ →+* ℂ ↦ f (AdjoinRoot.root gℚ)) h
        · simp only [φ₁, φ₂, hτ, Complex.ofReal_inj] at hv; exact ht_ne hv
        · simp only [φ₁, φ₂, ComplexEmbedding.conjugate_coe_eq, hτ, Complex.conj_ofReal,
            Complex.ofReal_inj] at hv; exact ht_ne hv
      have hle := Finset.card_le_card (Finset.subset_univ ({InfinitePlace.mk φ₁,
        InfinitePlace.mk φ₂} : Finset (InfinitePlace (AdjoinRoot gℚ))))
      rw [Finset.card_pair hpl_ne] at hle
      change 2 ≤ Fintype.card (InfinitePlace (AdjoinRoot gℚ)) at hle
      change 1 ≤ Fintype.card (InfinitePlace (AdjoinRoot gℚ)) - 1; omega
    · obtain ⟨hgℚ_irr, hg_mon, hg_deg, hg_split_v₀, hsplitL⟩ :=
        hsplit_from a₀ (fun j _ v hv ↦ ha₀_close j v hv)
          (fun w _ hnsplit ↦ absurd (hall_inf_split w) hnsplit)
      exact ⟨mkMonicPoly n a₀, hgℚ_irr, hg_mon, hg_deg, hg_split_v₀, hsplitL,
        hrank_of_ge3 _ hgℚ_irr (by rw [hg_mon.natDegree_map, hg_deg]) (by omega)⟩
  · have hn_ne2 : n ≠ 2 := hE.resolve_right hsplit_inf
    have heven : Even n := by
      have hidx2 : PaperLib.BrauerGroup.index
          (baseChange ℚ Rat.infinitePlace.Completion (BrauerGroup.mk (CSA.of ℚ A))) = 2 :=
        (index_eq_one_or_two_of_infinitePlace Rat.infinitePlace _).resolve_left fun h1 ↦ by
          rw [PaperLib.BrauerGroup.index_eq_one_iff, ← MonoidHom.mem_ker,
            mk_mem_ker_baseChange_iff_isSplittingField] at h1
          exact hsplit_inf ⟨Rat.infinitePlace, h1⟩
      refine even_iff_two_dvd.mpr ?_; change 2 ∣ deg ℚ A
      rw [← hidx2, baseChange_mk, PaperLib.BrauerGroup.index_mk,
        ← deg_baseChange ℚ Rat.infinitePlace.Completion A]; exact index_dvd_deg _ _
    have hn3 : 3 ≤ n := by obtain ⟨r, hr⟩ := heven; omega
    let C : ℝ := ∑ i ∈ Finset.Ico 1 n, |(((a₀ i : 𝓞 ℚ) : ℚ) : ℝ)|
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt (max 0 (C * (C + 1) ^ n - (((a₀ 0 : 𝓞 ℚ) : ℚ) : ℝ)))
    let a : ℕ → 𝓞 ℚ := Function.update a₀ 0 (a₀ 0 + (k₀ * m_nat : ℕ))
    obtain ⟨hgℚ_irr, hg_mon, hg_deg, hg_split_v₀, hsplitL⟩ :=
      hsplit_from a (hshift_close a₀ 0 k₀ (fun j _ v hv ↦ ha₀_close j v hv)) (fun w hw _ t ↦ by
        rw [show w.embedding_of_isReal hw = algebraMap ℚ ℝ from RingHom.ext_rat _ _,
          show ((mkMonicPoly n a).map (algebraMap (𝓞 ℚ) ℚ)).map (algebraMap ℚ ℝ) =
            mkMonicPoly n (fun i ↦ (((a i : 𝓞 ℚ) : ℚ) : ℝ)) by simp only [mkMonicPoly_map]; rfl,
          mkMonicPoly_eval]
        have hkm : (k₀ : ℝ) ≤ (k₀ : ℝ) * (m_nat : ℝ) :=
          le_mul_of_one_le_right (Nat.cast_nonneg k₀) (by exact_mod_cast hm_pos)
        have hgt : C * (C + 1) ^ n < (((a 0 : 𝓞 ℚ) : ℚ) : ℝ) := by
          have h1 := (le_max_right (0 : ℝ) _).trans_lt hk₀
          have h2 : (((a 0 : 𝓞 ℚ) : ℚ) : ℝ) =
              (((a₀ 0 : 𝓞 ℚ) : ℚ) : ℝ) + (k₀ : ℝ) * (m_nat : ℝ) := by simp [a]
          linarith
        have h0_mem : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
        have hrange_eq : (Finset.range n).erase 0 = Finset.Ico 1 n := by
          ext i; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
        rw [← Finset.sum_erase_add _ _ h0_mem, hrange_eq, pow_zero, mul_one, ← add_assoc,
          Finset.sum_congr rfl fun i hi ↦ by
            have hi0 : i ≠ 0 := by have := (Finset.mem_Ico.mp hi).1; omega
            rw [show a i = a₀ i from Function.update_of_ne hi0 _ _]]
        exact (eval_pos_of_even_of_large_const heven hn
          (fun i ↦ (((a₀ i : 𝓞 ℚ) : ℚ) : ℝ)) (((a 0 : 𝓞 ℚ) : ℚ) : ℝ) hgt t).ne')
    exact ⟨mkMonicPoly n a, hgℚ_irr, hg_mon, hg_deg, hg_split_v₀, hsplitL,
      hrank_of_ge3 _ hgℚ_irr (by rw [hg_mon.natDegree_map, hg_deg]) hn3⟩

private theorem splitPlaceAlgEquiv
    {E₀ : Type*} [Field E₀] [Algebra ℚ E₀] {g : ℚ[X]} (hg_irr : Irreducible g) {n : ℕ}
    (hg_deg : g.natDegree = n) (r : Fin n → E₀) (hr_inj : Function.Injective r)
    (hr_root : ∀ i, (g.map (algebraMap ℚ E₀)).IsRoot (r i)) :
    let _ : Fact (Irreducible g) := ⟨hg_irr⟩
    let σ : Fin n → (AdjoinRoot g →ₐ[ℚ] E₀) := fun i ↦
      AdjoinRoot.liftAlgHom g (Algebra.ofId ℚ E₀) (r i)
        (by rw [eval₂_eq_eval_map]; exact hr_root i)
    ∃ Φ : E₀ ⊗[ℚ] AdjoinRoot g ≃ₐ[E₀] (Fin n → E₀),
      ∀ (e : E₀) (x : AdjoinRoot g) (i : Fin n), Φ (e ⊗ₜ[ℚ] x) i = e * σ i x := by
  classical
  let _ : Fact (Irreducible g) := ⟨hg_irr⟩; let L := AdjoinRoot g
  let σ : Fin n → (L →ₐ[ℚ] E₀) := fun i ↦
    AdjoinRoot.liftAlgHom g (Algebra.ofId ℚ E₀) (r i) (by rw [eval₂_eq_eval_map]; exact hr_root i)
  let Φ_hom : E₀ ⊗[ℚ] L →ₐ[E₀] (Fin n → E₀) :=
    Algebra.TensorProduct.lift (Algebra.ofId E₀ (Fin n → E₀)) (AlgHom.pi σ)
      (fun _ _ ↦ Commute.all _ _)
  have hΦ_apply (e : E₀) (x : L) (i : Fin n) : Φ_hom (e ⊗ₜ[ℚ] x) i = e * σ i x := by simp [Φ_hom]
  have hsurj : Function.Surjective Φ_hom := fun v ↦ by
    have hbasis (j : Fin n) : ∃ t : E₀ ⊗[ℚ] L, Φ_hom t = Pi.single j (1 : E₀) := by
      let P : E₀[X] := ∏ k ∈ Finset.univ.erase j, (C ((r j - r k)⁻¹) * (X - C (r k)))
      refine ⟨∑ l ∈ Finset.range (P.natDegree + 1),
        (P.coeff l) ⊗ₜ[ℚ] ((AdjoinRoot.root g : L) ^ l), ?_⟩
      ext i; rw [map_sum, Finset.sum_apply, show ∑ l ∈ Finset.range (P.natDegree + 1),
          Φ_hom ((P.coeff l) ⊗ₜ[ℚ] ((AdjoinRoot.root g : L) ^ l)) i = P.eval (r i) by
        have hσi : σ i (AdjoinRoot.root g) = r i := AdjoinRoot.liftAlgHom_root _ _ _ _
        rw [eval_eq_sum_range]; exact Finset.sum_congr rfl fun l _ ↦ by rw [hΦ_apply, map_pow, hσi]]
      by_cases hij : i = j
      · subst hij; rw [Pi.single_eq_same]; change (evalRingHom (r i)) P = 1; rw [map_prod]
        exact Finset.prod_eq_one fun k hk ↦ by
          have hne : r i - r k ≠ 0 :=
            sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hk).1 (hr_inj h.symm)
          simp [inv_mul_cancel₀ hne]
      · rw [Pi.single_eq_of_ne hij]; change (evalRingHom (r i)) P = 0; rw [map_prod]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) (by simp)
    choose t ht using hbasis
    refine ⟨∑ j : Fin n, (v j) • t j, ?_⟩
    rw [map_sum]; ext i; rw [Finset.sum_apply]; simp only [map_smul, ht, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hfin_L : finrank ℚ L = n := by
    rw [(AdjoinRoot.powerBasis hg_irr.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hg_deg]
  have _ : FiniteDimensional ℚ L := (AdjoinRoot.powerBasis hg_irr.ne_zero).finite
  have hfin_eq : finrank E₀ (E₀ ⊗[ℚ] L) = finrank E₀ (Fin n → E₀) := by
    rw [Module.finrank_tensorProduct, Module.finrank_self, one_mul, hfin_L, Module.finrank_fin_fun]
  exact ⟨AlgEquiv.ofBijective Φ_hom
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mpr hsurj, hsurj⟩,
    hΦ_apply⟩

private theorem charpoly_mulLeft_and_norm_of_splitPlaceAlgEquiv
    {E₀ L : Type*} [Field E₀] [Algebra ℚ E₀] [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    {n : ℕ} (σ : Fin n → (L →ₐ[ℚ] E₀)) (Φ : E₀ ⊗[ℚ] L ≃ₐ[E₀] (Fin n → E₀))
    (hΦ : ∀ (e : E₀) (x : L) (i : Fin n), Φ (e ⊗ₜ[ℚ] x) i = e * σ i x) (y : L) :
    (LinearMap.mulLeft ℚ y).charpoly.map (algebraMap ℚ E₀) =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (σ i y)) ∧
    algebraMap ℚ E₀ (Algebra.norm ℚ y) = ∏ i : Fin n, σ i y := by
  have hconj : Φ.toLinearEquiv.conj (LinearMap.baseChange E₀ (LinearMap.mulLeft ℚ y)) =
      LinearMap.mulLeft E₀ (fun i : Fin n ↦ σ i y) := by
    apply LinearMap.ext; intro v; obtain ⟨t, rfl⟩ := Φ.surjective v
    change Φ ((LinearMap.baseChange E₀ (LinearMap.mulLeft ℚ y)) (Φ.symm (Φ t))) = _
    rw [AlgEquiv.symm_apply_apply]
    refine TensorProduct.inductionOn t (fun e x ↦ ?_) (fun _ _ h₁ h₂ ↦ by
      simp only [map_add, h₁, h₂, LinearMap.mulLeft_apply])
    ext i; simp only [LinearMap.baseChange_tmul, LinearMap.mulLeft_apply, hΦ, Pi.mul_apply, map_mul]
    ring
  have hcp : (LinearMap.mulLeft ℚ y).charpoly.map (algebraMap ℚ E₀) =
      ∏ i : Fin n, (X - C (σ i y)) := by
    rw [← LinearMap.charpoly_baseChange, ← LinearEquiv.charpoly_conj Φ.toLinearEquiv, hconj]
    let B := Pi.basisFun E₀ (Fin n); rw [← LinearMap.charpoly_toMatrix _ B]
    rw [show LinearMap.toMatrix B B (LinearMap.mulLeft E₀ (fun i : Fin n ↦ σ i y)) =
        diagonal (fun i : Fin n ↦ σ i y) by
      ext i j; by_cases hij : i = j <;> [subst hij; skip] <;> simp [B, *], charpoly_diagonal]
  refine ⟨hcp, ?_⟩
  have hfin : finrank ℚ L = n := by
    have h1 := LinearEquiv.finrank_eq Φ.toLinearEquiv
    rwa [Module.finrank_tensorProduct, Module.finrank_self, one_mul, Module.finrank_fin_fun] at h1
  have hdet : Algebra.norm ℚ y = (-1 : ℚ) ^ n * (LinearMap.mulLeft ℚ y).charpoly.coeff 0 := by
    change LinearMap.det (LinearMap.mulLeft ℚ y) = _
    let B := Module.finBasis ℚ L
    rw [← LinearMap.det_toMatrix B, det_eq_sign_charpoly_coeff, LinearMap.charpoly_toMatrix,
      Fintype.card_fin, hfin]
  have h0 := congrArg (fun p : E₀[X] ↦ p.coeff 0) hcp
  have hprod0 : (∏ i : Fin n, (X - C (σ i y))).coeff 0 = (-1 : E₀) ^ n * ∏ i : Fin n, σ i y := by
    rw [coeff_zero_eq_eval_zero, eval_prod]; simp [Finset.prod_neg]
  rw [coeff_map, hprod0] at h0
  rw [hdet, map_mul, map_pow, map_neg, map_one, h0, ← mul_assoc, ← mul_pow]; simp

private theorem exists_diag_of_splitPlaceAlgEquiv
    {E₀ L A : Type*} [Field E₀] [Algebra ℚ E₀] [Field L] [Algebra ℚ L]
    [Ring A] [Nontrivial A] [Algebra ℚ A] {n : ℕ}
    (e₀ : E₀ ⊗[ℚ] A ≃ₐ[E₀] Matrix (Fin n) (Fin n) E₀) (ι : L →ₐ[ℚ] A)
    (σ : Fin n → (L →ₐ[ℚ] E₀)) (Φ : E₀ ⊗[ℚ] L ≃ₐ[E₀] (Fin n → E₀))
    (hΦ : ∀ (e : E₀) (x : L) (i : Fin n), Φ (e ⊗ₜ[ℚ] x) i = e * σ i x) (x : L) :
    ∃ G : GL (Fin n) E₀,
      G.val⁻¹ * e₀ ((1 : E₀) ⊗ₜ[ℚ] ι x) * G.val = diagonal (fun i : Fin n ↦ σ i x) := by
  classical
  let ψ := e₀.toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id E₀ E₀) ι)
  let Θ : (Fin n → E₀) →ₐ[E₀] Matrix (Fin n) (Fin n) E₀ := ψ.comp Φ.symm.toAlgHom
  have hΘ_inj : Function.Injective Θ :=
    (e₀.injective.comp (Module.Flat.lTensor_preserves_injective_linearMap ι.toLinearMap
      ι.injective)).comp Φ.symm.injective
  have hΘ_apply (z : L) : Θ (fun i ↦ σ i z) = e₀ ((1 : E₀) ⊗ₜ[ℚ] ι z) := by
    rw [← (show Φ ((1 : E₀) ⊗ₜ[ℚ] z) = fun i ↦ σ i z by ext i; simp [hΦ])]; simp [Θ, ψ]
  let E : Fin n → Matrix (Fin n) (Fin n) E₀ := fun i ↦ Θ (Pi.single i (1 : E₀))
  have hE_ne (i : Fin n) : E i ≠ 0 := fun h0 ↦ by
    have h1 : Pi.single i (1 : E₀) = 0 := hΘ_inj (by rw [map_zero]; exact h0)
    have h2 := congrFun h1 i; simp at h2
  have hE_mul (i j : Fin n) : E i * E j = if i = j then E i else 0 := by
    rw [← map_mul]; by_cases hij : i = j
    · subst hij
      simp [E, show (Pi.single i (1 : E₀) : Fin n → E₀) * Pi.single i 1 = Pi.single i 1 by
        ext k; by_cases hk : k = i <;> simp [hk]]
    · simp [E, hij, show (Pi.single i (1 : E₀) : Fin n → E₀) * Pi.single j 1 = 0 by
        ext k; by_cases hk : k = i <;> simp [hk, hij]]
  have hv_ex (i : Fin n) : ∃ w : Fin n → E₀, (E i).mulVec w ≠ 0 := by
    by_contra h; push Not at h; apply hE_ne i; ext r s
    simpa [mulVec_single_one] using congrFun (h (Pi.single s 1)) r
  choose w hw using hv_ex
  let v : Fin n → (Fin n → E₀) := fun i ↦ (E i).mulVec (w i)
  have hv_lin : LinearIndependent E₀ v := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    have h0 := congrArg (E i).mulVec hc; rw [mulVec_zero, mulVec_sum] at h0
    rw [show ∑ j : Fin n, (E i).mulVec (c j • v j) = c i • v i by
      rw [Finset.sum_eq_single i]
      · simp only [mulVec_smul, v, mulVec_mulVec, hE_mul, ↓reduceIte]
      · intro j _ hji
        simp only [mulVec_smul, v, mulVec_mulVec, hE_mul, ite_eq_right hji.symm, zero_mulVec,
          smul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h] at h0
    exact (smul_eq_zero.mp h0).resolve_right (hw i)
  let G_mat : Matrix (Fin n) (Fin n) E₀ := Matrix.of fun r j ↦ v j r
  have hG_inj : Function.Injective G_mat.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro c hc; ext j
    exact Fintype.linearIndependent_iff.mp hv_lin c (by
      ext r; have hr := congrFun hc r
      simp only [mulVecLin_apply, mulVec, dotProduct, G_mat, of_apply, Pi.zero_apply] at hr
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      simpa [mul_comm] using hr) j
  have hG_det : G_mat.det ≠ 0 := fun h0 ↦ zero_ne_one <| by
    let e_lin := LinearEquiv.ofBijective G_mat.mulVecLin
      ⟨hG_inj, (LinearMap.injective_iff_surjective (f := G_mat.mulVecLin)).mp hG_inj⟩
    have hHG : LinearMap.toMatrix' e_lin.symm.toLinearMap * G_mat = 1 := by
      apply toLin'.injective; rw [toLin'_mul, toLin'_one]
      exact LinearMap.ext fun c ↦ by
        rw [LinearMap.comp_apply, toLin'_toMatrix', LinearMap.id_apply]
        exact e_lin.symm_apply_apply c
    have h1 := congrArg det hHG; rwa [det_mul, h0, mul_zero, det_one] at h1
  let G : GL (Fin n) E₀ := GeneralLinearGroup.mkOfDetNeZero G_mat hG_det
  refine ⟨G, ?_⟩
  have hMG : e₀ ((1 : E₀) ⊗ₜ[ℚ] ι x) * G.val = G.val * diagonal (fun i : Fin n ↦ σ i x) := by
    ext r j
    have hcol : (e₀ ((1 : E₀) ⊗ₜ[ℚ] ι x)).mulVec (v j) = σ j x • v j := by
      rw [← hΘ_apply x]
      change (Θ (fun i ↦ σ i x)).mulVec ((Θ (Pi.single j 1)).mulVec (w j)) = _
      rw [mulVec_mulVec, ← map_mul,
        show (fun i : Fin n ↦ σ i x) * Pi.single j (1 : E₀) = σ j x • Pi.single j (1 : E₀) by
          ext k; by_cases hk : k = j <;> simp [hk], map_smul, smul_mulVec]
    rw [show (e₀ ((1 : E₀) ⊗ₜ[ℚ] ι x) * G.val) r j = (e₀ ((1 : E₀) ⊗ₜ[ℚ] ι x)).mulVec (v j) r by
      simp [Matrix.mul_apply, mulVec, dotProduct, G, G_mat], hcol, Pi.smul_apply, smul_eq_mul,
      mul_diagonal]; simp [G, G_mat, mul_comm]
  rw [Matrix.mul_assoc, hMG, ← Matrix.mul_assoc,
    nonsing_inv_mul G.val (isUnit_iff_ne_zero.mpr hG_det), Matrix.one_mul]

private theorem exists_order_containing_ringOfIntegers_image
    (L A : Type) [Field L] [NumberField L] [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A]
    (ι : L →ₐ[ℚ] A) :
    ∃ Γ : Subalgebra ℤ A, TauCeti.IntegralOrder.IsOrder ℚ Γ ∧ ∀ x : 𝓞 L, ι (x : L) ∈ Γ := by
  let R₀ : Subalgebra ℤ A := (integralClosure ℤ L).map (ι.restrictScalars ℤ)
  let bA := Module.finBasis ℚ A
  let M₀ : Submodule ℤ A := Submodule.span ℤ (Set.range bA)
  let M : Submodule ℤ A := R₀.toSubmodule * M₀
  have hR₀_fg : R₀.toSubmodule.FG := by
    let fOL : 𝓞 L →ₗ[ℤ] A :=
      (ι.restrictScalars ℤ).toLinearMap.comp (Submodule.subtype (integralClosure ℤ L).toSubmodule)
    rw [show R₀.toSubmodule = (⊤ : Submodule ℤ (𝓞 L)).map fOL by
      ext y; simp only [R₀, Subalgebra.mem_toSubmodule, Subalgebra.mem_map]
      exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨⟨x, hx⟩, Submodule.mem_top, h⟩,
        fun ⟨⟨x, hx⟩, _, h⟩ ↦ ⟨x, hx, h⟩⟩]
    exact (Module.Finite.fg_top (R := ℤ) (M := 𝓞 L)).map fOL
  have _ : Submodule.IsLattice ℚ M :=
    ⟨hR₀_fg.mul (Submodule.fg_span (Set.finite_range bA)),
      fun _ _ hs ↦ hs.localization ℚ (nonZeroDivisors ℤ)⟩
  have _ : Submodule.IsFullLattice ℚ M := ⟨by
    rw [eq_top_iff, ← bA.span_eq]
    refine Submodule.span_le.mpr fun x hx ↦ Submodule.subset_span ?_
    change x ∈ R₀.toSubmodule * M₀
    simpa only [one_mul] using Submodule.mul_mem_mul (show (1 : A) ∈ R₀.toSubmodule from R₀.one_mem)
      (show x ∈ M₀ from Submodule.subset_span hx)⟩
  refine ⟨M.leftOrder, Submodule.leftOrder_isOrder M, fun x ↦ ?_⟩
  rw [Submodule.mem_leftOrder_iff]; intro m hm
  have hRR : R₀.toSubmodule * R₀.toSubmodule ≤ R₀.toSubmodule :=
    Submodule.mul_le.mpr fun a ha b hb ↦ R₀.mul_mem ha hb
  exact (show R₀.toSubmodule * M ≤ M by
    dsimp [M]; rw [← mul_assoc]
    exact Submodule.mul_le.mpr fun a ha b hb ↦ Submodule.mul_mem_mul (hRR ha) hb)
    (Submodule.mul_mem_mul (show ι (x : L) ∈ R₀.toSubmodule from ⟨(x : L), x.prop, rfl⟩) hm)

private theorem valued_p_eq_exp_neg_one (v₀ : HeightOneSpectrum (𝓞 ℚ)) {p₀ : ℕ}
    (hp₀ : Nat.Prime p₀) (hv₀ : v₀.asIdeal = Ideal.span {(p₀ : 𝓞 ℚ)}) :
    Valued.v (p₀ : v₀.adicCompletion ℚ) = WithZero.exp (-1) := by
  let E₀ := v₀.adicCompletion ℚ
  have hle1 : Valued.v (p₀ : E₀) ≤ WithZero.exp (-1) := by
    have h1 : (p₀ : 𝓞 ℚ) ∈ v₀.asIdeal ^ 1 := by rw [pow_one, hv₀]; exact Ideal.subset_span rfl
    simpa [map_natCast] using (v₀.mem_asIdeal_pow_iff_valued_algebraMap_le (K := ℚ)).mp h1
  have hnot2 : ¬ Valued.v (p₀ : E₀) ≤ WithZero.exp (-2) := fun hle2 ↦ by
    have hmem2 : (p₀ : 𝓞 ℚ) ∈ v₀.asIdeal ^ 2 :=
      (v₀.mem_asIdeal_pow_iff_valued_algebraMap_le (K := ℚ)).mpr (by simpa [map_natCast] using hle2)
    rw [hv₀, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem2
    obtain ⟨d, hd⟩ := hmem2
    have h1 := congrArg Rat.ringOfIntegersEquiv hd; simp only [map_natCast, map_mul, map_pow] at h1
    nlinarith [Nat.le_of_dvd hp₀.pos
      (Int.natCast_dvd_natCast.mp ⟨Rat.ringOfIntegersEquiv d, h1⟩), hp₀.two_le]
  obtain ⟨l, hl⟩ := WithZero.ne_zero_iff_exists.mp
    ((Valuation.ne_zero_iff (Valued.v (R := E₀))).mpr (Nat.cast_ne_zero.mpr hp₀.ne_zero))
  rw [← hl] at hle1 hnot2 ⊢
  have h1 : Multiplicative.toAdd l ≤ -1 := WithZero.coe_le_coe.mp hle1
  have h2 : ¬ Multiplicative.toAdd l ≤ -2 := fun h ↦ hnot2 (WithZero.coe_le_coe.mpr h)
  exact congrArg WithZero.coe
    (Multiplicative.toAdd.injective (by omega : Multiplicative.toAdd l = -1))

private theorem rat_den_eq_one_of_pow_mul_int_and_mem_integer
    (v₀ : HeightOneSpectrum (𝓞 ℚ)) {p₀ : ℕ} (hp₀ : Nat.Prime p₀)
    (hv₀ : v₀.asIdeal = Ideal.span {(p₀ : 𝓞 ℚ)}) {q : ℚ} {M : ℕ} {z : ℤ}
    (hint : (p₀ : ℚ) ^ M * q = (z : ℚ))
    (hmem : algebraMap ℚ (v₀.adicCompletion ℚ) q ∈ 𝒪[v₀.adicCompletion ℚ]) :
    ∃ w : ℤ, q = (w : ℚ) := by
  have hden_eq : q.den = 1 := by
    by_contra hne1
    have hmul_int : (p₀ : ℤ) ^ M * q.num = z * (q.den : ℤ) := by
      have h1 : ((p₀ : ℚ) ^ M * q) * (q.den : ℚ) = (z : ℚ) * (q.den : ℚ) := by rw [hint]
      rw [mul_assoc, Rat.mul_den_eq_num] at h1; exact_mod_cast h1
    have hdvd_pow : q.den ∣ p₀ ^ M := q.reduced.symm.dvd_of_dvd_mul_right (by
      have h1 : (q.den : ℤ) ∣ (p₀ : ℤ) ^ M * q.num := ⟨z, by linarith⟩
      simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr h1)
    obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd hne1
    have hp₀_dvd_den : p₀ ∣ q.den :=
      ((Nat.prime_dvd_prime_iff_eq hr_prime hp₀).mp
        (hr_prime.dvd_of_dvd_pow (hr_dvd.trans hdvd_pow))) ▸ hr_dvd
    let E₀ := v₀.adicCompletion ℚ
    have hnum_eq : algebraMap ℚ E₀ q * (q.den : E₀) = (q.num : E₀) := by
      have h1 := congrArg (algebraMap ℚ E₀) (Rat.mul_den_eq_num q)
      rw [map_mul, map_natCast, map_intCast] at h1; exact h1
    have heq := ValuativeRel.isEquiv (ValuativeRel.valuation E₀) (Valued.v (R := E₀))
    have hden_le : Valued.v (q.den : E₀) ≤ WithZero.exp (-1) := by
      obtain ⟨k, hk⟩ := hp₀_dvd_den
      have hmem_v : (q.den : 𝓞 ℚ) ∈ v₀.asIdeal ^ 1 := by
        rw [pow_one, hv₀, hk, Nat.cast_mul]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      simpa [map_natCast] using (v₀.mem_asIdeal_pow_iff_valued_algebraMap_le (K := ℚ)).mp hmem_v
    have hnum_le : Valued.v (q.num : E₀) ≤ WithZero.exp (-1) := by
      have hq_le : Valued.v (algebraMap ℚ E₀ q) ≤ 1 := by
        rw [← map_one (Valued.v (R := E₀)), ← heq.le_iff_le, map_one]
        exact (Valuation.mem_integer_iff _ _).mp hmem
      rw [← hnum_eq, map_mul]
      exact (mul_le_mul_of_nonneg_right hq_le zero_le).trans (by simpa using hden_le)
    have hmem_v : (q.num : 𝓞 ℚ) ∈ v₀.asIdeal ^ 1 :=
      (v₀.mem_asIdeal_pow_iff_valued_algebraMap_le (K := ℚ)).mpr
        (by simpa [map_intCast] using hnum_le)
    rw [pow_one, hv₀, Ideal.mem_span_singleton] at hmem_v; obtain ⟨c, hc⟩ := hmem_v
    have h1 := congrArg Rat.ringOfIntegersEquiv hc
    simp only [map_intCast, map_mul, map_natCast] at h1
    exact hp₀.not_dvd_one (q.reduced ▸
      Nat.dvd_gcd (Int.natCast_dvd.mp ⟨Rat.ringOfIntegersEquiv c, h1⟩) hp₀_dvd_den)
  exact ⟨q.num, by rw [← Rat.num_div_den q, hden_eq]; simp⟩

private theorem mem_ringOfIntegers_of_pow_mul_mem_and_local_int
    (v₀ : HeightOneSpectrum (𝓞 ℚ)) {p₀ : ℕ} (hp₀ : Nat.Prime p₀)
    (hv₀ : v₀.asIdeal = Ideal.span {(p₀ : 𝓞 ℚ)}) (L : Type) [Field L] [NumberField L] {n : ℕ}
    (σ : Fin n → (L →+* v₀.adicCompletion ℚ))
    (hchar : ∀ y : L, (LinearMap.mulLeft ℚ y).charpoly.map (algebraMap ℚ (v₀.adicCompletion ℚ)) =
      ∏ i : Fin n, (X - C (σ i y)))
    {y : L} {a : ℕ} (hpow : IsIntegral ℤ ((p₀ : L) ^ a * y))
    (hloc : ∀ i : Fin n, σ i y ∈ 𝒪[v₀.adicCompletion ℚ]) : IsIntegral ℤ y := by
  let E₀ := v₀.adicCompletion ℚ; let P : ℚ[X] := (LinearMap.mulLeft ℚ y).charpoly
  have hP_mon : P.Monic := LinearMap.charpoly_monic _
  have hP_eval : aeval y P = 0 := by
    have hch := congrArg (fun f : L →ₗ[ℚ] L ↦ f 1)
      (LinearMap.aeval_self_charpoly (LinearMap.mulLeft ℚ y))
    have haeval_mulLeft (q : ℚ[X]) : (aeval (LinearMap.mulLeft ℚ y) q) 1 = aeval y q := by
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ => simp [map_add, hp₁, hp₂]
      | monomial k r =>
        have hpow_lm (m : ℕ) : ((LinearMap.mulLeft ℚ y) ^ m) 1 = y ^ m := by
          induction m with
          | zero => simp
          | succ m ih => rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.mulLeft_apply, pow_succ']
        simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, hpow_lm,
          smul_mul_assoc, one_mul]
    rwa [haeval_mulLeft] at hch
  let c : ℚ := (p₀ : ℚ) ^ a; let Q : ℚ[X] := (LinearMap.mulLeft ℚ (c • y)).charpoly
  have hQ_int : ∀ j : ℕ, ∃ w : ℤ, Q.coeff j = (w : ℚ) := by
    let z : 𝓞 L := ⟨c • y, by
      rw [Algebra.smul_def, show algebraMap ℚ L c = (p₀ : L) ^ a by simp [c]]; exact hpow⟩
    let QZ : ℤ[X] := (LinearMap.mulLeft ℤ z).charpoly
    have hQ_eq : Q = QZ.map (algebraMap ℤ ℚ) := by
      dsimp only [Q, QZ]
      let bZ := NumberField.RingOfIntegers.basis L
      let bQ := bZ.localizationLocalization ℚ (nonZeroDivisors ℤ) L
      rw [← LinearMap.charpoly_toMatrix _ bQ, ← LinearMap.charpoly_toMatrix _ bZ, ← charpoly_map]
      congr 1; ext i j; simp only [Matrix.map_apply, LinearMap.toMatrix_apply, bQ]
      rw [show bZ.localizationLocalization ℚ (nonZeroDivisors ℤ) L j = ((bZ j : 𝓞 L) : L) by
          simp [Basis.localizationLocalization_apply],
        show (LinearMap.mulLeft ℚ (c • y)) ((bZ j : 𝓞 L) : L) =
          algebraMap (𝓞 L) L ((LinearMap.mulLeft ℤ z) (bZ j)) from rfl,
        show algebraMap (𝓞 L) L ((LinearMap.mulLeft ℤ z) (bZ j)) =
          ∑ k, ((bZ.repr ((LinearMap.mulLeft ℤ z) (bZ j)) k : ℤ) : ℚ) •
            (bZ.localizationLocalization ℚ (nonZeroDivisors ℤ) L k) by
          have h1 := congrArg (algebraMap (𝓞 L) L)
            (bZ.sum_repr ((LinearMap.mulLeft ℤ z) (bZ j))).symm
          simp only [map_sum, map_zsmul] at h1; rw [h1]
          exact Finset.sum_congr rfl fun k _ ↦ by
            rw [← Int.cast_smul_eq_zsmul ℚ, Basis.localizationLocalization_apply],
        map_sum, ← Finsupp.applyAddHom_apply, map_sum]
      simp [Basis.repr_self, Finsupp.single_apply]
    exact fun j ↦ ⟨QZ.coeff j, by rw [hQ_eq, coeff_map]; rfl⟩
  have hQP_comp : Q.comp (C c * X) = C (c ^ n) * P := by
    apply map_injective (algebraMap ℚ E₀) (algebraMap ℚ E₀).injective
    rw [Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.map_mul, Polynomial.map_C, hchar (c • y), hchar y, prod_comp]
    rw [Finset.prod_congr rfl fun i (_ : i ∈ Finset.univ) ↦ by
      have hσ_smul : σ i (c • y) = algebraMap ℚ E₀ c * σ i y := by
        rw [Algebra.smul_def, map_mul]; congr 1
        exact congrArg (fun f : ℚ →+* E₀ ↦ f c)
          (RingHom.ext_rat ((σ i).comp (algebraMap ℚ L)) (algebraMap ℚ E₀))
      change (X - C (σ i (c • y))).comp (C (algebraMap ℚ E₀ c) * X) =
        C (algebraMap ℚ E₀ c) * (X - C (σ i y))
      rw [sub_comp, X_comp, C_comp, hσ_smul, map_mul, mul_sub],
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← map_pow, ← map_pow]
  have hP_coeff_int (j : ℕ) : ∃ w : ℤ, P.coeff j = (w : ℚ) := by
    obtain ⟨wQ, hwQ⟩ := hQ_int j
    have hcoeff_eq := congrArg (fun p : ℚ[X] ↦ p.coeff j) hQP_comp
    rw [comp_C_mul_X_coeff, coeff_C_mul] at hcoeff_eq
    have hpow_mul_int : (p₀ : ℚ) ^ (a * n) * P.coeff j = ((wQ * (p₀ : ℤ) ^ (a * j) : ℤ) : ℚ) := by
      rw [← (show c ^ n = (p₀ : ℚ) ^ (a * n) by simp [c, pow_mul]), ← hcoeff_eq, hwQ,
        show c ^ j = (p₀ : ℚ) ^ (a * j) by simp [c, pow_mul]]; push_cast; ring
    have hcoeff_loc : algebraMap ℚ E₀ (P.coeff j) ∈ 𝒪[E₀] := by
      rw [← coeff_map, hchar y]
      let P_int : 𝒪[E₀][X] := ∏ i : Fin n, (X - C ⟨σ i y, hloc i⟩)
      rw [← (show P_int.map (algebraMap 𝒪[E₀] E₀) = ∏ i : Fin n, (X - C (σ i y)) by
        rw [Polynomial.map_prod]; exact Finset.prod_congr rfl fun _ _ ↦ by simp; rfl), coeff_map]
      exact (P_int.coeff j).prop
    exact rat_den_eq_one_of_pow_mul_int_and_mem_integer v₀ hp₀ hv₀ hpow_mul_int hcoeff_loc
  choose w hw using hP_coeff_int
  let PZ : ℤ[X] := ∑ j ∈ Finset.range (P.natDegree + 1), C (w j) * X ^ j
  have hPZ_map : PZ.map (algebraMap ℤ ℚ) = P := by
    ext j; rw [coeff_map, ← Polynomial.lcoeff_apply, map_sum]; simp only [Polynomial.lcoeff_apply]
    by_cases hj : j < P.natDegree + 1
    · rw [Finset.sum_eq_single j]
      · simp [coeff_X_pow, hw j]
      · intro k _ hkj; simp [coeff_X_pow, hkj.symm]
      · intro h; exact absurd (Finset.mem_range.mpr hj) h
    · rw [Finset.sum_eq_zero]
      · simp only [map_zero]; exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
      · intro k hk; have hjk : j ≠ k := by have := Finset.mem_range.mp hk; omega
        simp [coeff_X_pow, hjk]
  have hPZ_mon : PZ.Monic := by
    rw [Monic, leadingCoeff, show PZ.natDegree = P.natDegree by
      rw [← hPZ_map, natDegree_map_eq_of_injective Int.cast_injective]]
    apply Int.cast_injective (α := ℚ)
    rw [show ((PZ.coeff P.natDegree : ℤ) : ℚ) = (PZ.map (algebraMap ℤ ℚ)).coeff P.natDegree by
      rw [coeff_map]; rfl, hPZ_map, ← leadingCoeff, hP_mon.leadingCoeff]; simp
  refine ⟨PZ, hPZ_mon, ?_⟩
  change aeval y PZ = 0; rw [← aeval_map_algebraMap ℚ, hPZ_map]; exact hP_eval

private theorem exists_distinct_primes_and_hyperbolic_element
    (v₀ : HeightOneSpectrum (𝓞 ℚ)) {p₀ : ℕ} (hp₀ : Nat.Prime p₀)
    (hv₀ : v₀.asIdeal = Ideal.span {(p₀ : 𝓞 ℚ)}) (L : Type) [Field L] [NumberField L] {n : ℕ}
    (hn : 2 ≤ n) (hfinL : finrank ℚ L = n) (σ : Fin n → (L →+* v₀.adicCompletion ℚ))
    (hchar : ∀ y : L, (LinearMap.mulLeft ℚ y).charpoly.map (algebraMap ℚ (v₀.adicCompletion ℚ)) =
      ∏ i : Fin n, (X - C (σ i y)))
    (hnorm : ∀ y : L, algebraMap ℚ (v₀.adicCompletion ℚ) (Algebra.norm ℚ y) = ∏ i : Fin n, σ i y)
    (α : L) (hα_int : IsIntegral ℤ α) (hα_inj : Function.Injective fun i : Fin n ↦ σ i α) :
    ∃ (π : Lˣ) (k₀ : ℕ), Algebra.norm ℚ (π : L) = 1 ∧
      IsIntegral ℤ ((p₀ : L) ^ k₀ * (π : L)) ∧ IsIntegral ℤ ((p₀ : L) ^ k₀ * (↑π⁻¹ : L)) ∧
      ValuativeRel.valuation (v₀.adicCompletion ℚ) (σ ⟨0, by omega⟩ (π : L)) < 1 ∧
      1 < ValuativeRel.valuation (v₀.adicCompletion ℚ) (σ ⟨1, by omega⟩ (π : L)) ∧
      ValuativeRel.valuation (v₀.adicCompletion ℚ) (σ ⟨0, by omega⟩ (π : L)) *
        ValuativeRel.valuation (v₀.adicCompletion ℚ) (σ ⟨1, by omega⟩ (π : L)) = 1 ∧
      ∀ i : Fin n, 2 ≤ i.1 → ValuativeRel.valuation (v₀.adicCompletion ℚ) (σ i (π : L)) = 1 := by
  classical
  let E₀ := v₀.adicCompletion ℚ; have hp₀_ne : (p₀ : E₀) ≠ 0 := Nat.cast_ne_zero.mpr hp₀.ne_zero
  have hp_eq := valued_p_eq_exp_neg_one v₀ hp₀ hv₀
  have heq_val := ValuativeRel.isEquiv (ValuativeRel.valuation E₀) (Valued.v (R := E₀))
  have hσ_int (i : Fin n) (x : 𝓞 L) : σ i (x : L) ∈ 𝒪[E₀] := by
    obtain ⟨P, hP_mon, hP_eval⟩ := x.prop
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      (⟨P.map (algebraMap ℤ 𝒪[E₀]), hP_mon.map _, by
        rw [eval₂_map]
        have h2 : σ i (eval₂ (algebraMap ℤ L) (x : L) P) = 0 := by
          have hx0 : eval₂ (algebraMap ℤ L) (x : L) P = 0 := hP_eval; rw [hx0, map_zero]
        rw [hom_eval₂] at h2; convert h2 using 2; ext z; simp⟩ : IsIntegral 𝒪[E₀] (σ i (x : L)))
    exact hy ▸ y.prop
  let σ_int (i : Fin n) : 𝓞 L →+* 𝒪[E₀] :=
    ((σ i).comp (algebraMap (𝓞 L) L)).codRestrict 𝒪[E₀] (hσ_int i)
  have hp₀_mem_m : (p₀ : 𝒪[E₀]) ∈ 𝓂[E₀] := by
    have h1 := intToLocalInt_mem_maximalIdeal_pow_of_mem_prod (S := {v₀}) (N := 1)
      (by rw [Finset.prod_singleton, pow_one, hv₀]; exact Ideal.subset_span rfl)
      (Finset.mem_singleton_self v₀)
    rw [pow_one] at h1
    exact (show intToLocalInt v₀ (p₀ : 𝓞 ℚ) = (p₀ : 𝒪[E₀]) from map_natCast _ p₀) ▸ h1
  let 𝔓 (i : Fin n) : HeightOneSpectrum (𝓞 L) :=
    { asIdeal := Ideal.comap (σ_int i) 𝓂[E₀], isPrime := Ideal.IsPrime.comap (σ_int i)
      ne_bot := fun hbot ↦ hp₀.ne_zero <| Nat.cast_eq_zero.mp <| by
        have hmem : (p₀ : 𝓞 L) ∈ Ideal.comap (σ_int i) 𝓂[E₀] := by
          rw [Ideal.mem_comap, map_natCast]; exact hp₀_mem_m
        rwa [hbot, Ideal.mem_bot] at hmem }
  have h𝔓_inj : Function.Injective 𝔓 := by
    intro i j hij; by_contra hne
    let r : Fin n → 𝒪[E₀] := fun k ↦ ⟨σ k α, hσ_int k ⟨α, hα_int⟩⟩
    have hr_val_diff (l : Fin n) :
        ∃ d : ℕ, l ≠ j → Valued.v ((r j : E₀) - (r l : E₀)) = WithZero.exp (-(d : ℤ)) := by
      by_cases hlj : l = j
      · exact ⟨0, fun h ↦ absurd hlj h⟩
      · obtain ⟨u, hu⟩ := WithZero.ne_zero_iff_exists.mp
          ((Valuation.ne_zero_iff (Valued.v (R := E₀))).mpr
            (sub_ne_zero.mpr fun h ↦ hlj (hα_inj h.symm)))
        have hle1 : Valued.v ((r j : E₀) - (r l : E₀)) ≤ 1 := by
          rw [← map_one (Valued.v (R := E₀)), ← heq_val.le_iff_le, map_one]
          exact (Valuation.mem_integer_iff _ _).mp (sub_mem (r j).prop (r l).prop)
        have hu_le : Multiplicative.toAdd u ≤ 0 := by
          rw [← hu] at hle1; exact WithZero.coe_le_coe.mp hle1
        refine ⟨(-Multiplicative.toAdd u).toNat, fun _ ↦ ?_⟩
        rw [← hu]; exact congrArg WithZero.coe (Multiplicative.toAdd.injective (by simp; omega))
    choose d_tot hd_tot using hr_val_diff
    let e : ℕ := ∑ l ∈ Finset.univ.erase j, d_tot l
    choose b hb_close using fun l : Fin n ↦ exists_int_forall_sub_mem_maximalIdeal_pow {v₀}
      (fun v ↦ if h : v = v₀ then h ▸ r l else 0) (e + 1)
    let c : Fin n → ℤ := fun l ↦ Rat.ringOfIntegersEquiv (b l)
    have hrc_le (l : Fin n) :
        Valued.v ((r l : E₀) - (c l : E₀)) ≤ WithZero.exp (-((e + 1 : ℕ) : ℤ)) := by
      have h1 := hb_close l v₀ (Finset.mem_singleton_self v₀); simp only [↓reduceDIte] at h1
      rw [v₀.mem_maximalIdeal_integer_pow_iff, AddSubgroupClass.coe_sub,
        Valuation.map_sub_swap] at h1
      rwa [show (intToLocalInt v₀ (b l) : E₀) = (c l : E₀) by
        rw [show b l = (c l : 𝓞 ℚ) by
          rw [← Rat.ringOfIntegersEquiv.symm_apply_apply (b l)]; exact map_intCast _ (c l)]
        exact map_intCast _ (c l)] at h1
    let H : L := ∏ l ∈ Finset.univ.erase j, (α - (c l : L))
    have hH_int : IsIntegral ℤ H :=
      IsIntegral.prod _ fun l _ ↦ hα_int.sub (isIntegral_intCast (c l))
    have hσH_j : Valued.v (σ j H) = WithZero.exp (-(e : ℤ)) := by
      rw [map_prod, map_prod, Finset.prod_congr rfl fun l hl ↦ by
        have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
        have hle_e : d_tot l ≤ e := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hl
        have hlt : Valued.v ((r l : E₀) - (c l : E₀)) < Valued.v ((r j : E₀) - (r l : E₀)) :=
          lt_of_le_of_lt (hrc_le l) (by
            rw [hd_tot l hlj]
            exact WithZero.coe_lt_coe.mpr (by change (-((e + 1 : ℕ) : ℤ)) < -(d_tot l : ℤ); omega))
        change Valued.v (σ j (α - (c l : L))) = WithZero.exp (-(d_tot l : ℤ))
        rw [show σ j (α - (c l : L)) = ((r j : E₀) - (r l : E₀)) + ((r l : E₀) - (c l : E₀)) by
          simp [r, map_sub, map_intCast], Valuation.map_add_eq_of_lt_left _ hlt, hd_tot l hlj]]
      have hprod_exp (s : Finset (Fin n)) (f : Fin n → ℤ) :
          ∏ l ∈ s, WithZero.exp (f l) = WithZero.exp (∑ l ∈ s, f l) := by
        induction s using Finset.induction with
        | empty => simp [WithZero.exp]
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, WithZero.exp, WithZero.exp,
            WithZero.exp, ← WithZero.coe_mul, ← ofAdd_add]
      rw [hprod_exp]; congr 1; simp only [e, Finset.sum_neg_distrib, Nat.cast_sum]
    have hσH_ne (k : Fin n) (hkj : k ≠ j) :
        Valued.v (σ k H) ≤ WithZero.exp (-((e + 1 : ℕ) : ℤ)) := by
      rw [map_prod, map_prod, ← Finset.mul_prod_erase _ _
        (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)]
      have hrest_le : ∏ l ∈ (Finset.univ.erase j).erase k, Valued.v (σ k (α - (c l : L))) ≤ 1 :=
        Finset.prod_le_one fun l _ ↦ by
          rw [← map_one (Valued.v (R := E₀)), ← heq_val.le_iff_le, map_one]
          exact (Valuation.mem_integer_iff _ _).mp (by
            simpa [map_sub, map_intCast] using sub_mem (r k).prop (intCast_mem _ (c l)))
      exact (mul_le_mul_of_nonneg_left hrest_le zero_le).trans (by
        simpa [r, map_sub, map_intCast] using hrc_le k)
    let y : L := H / (p₀ : L) ^ e
    have hpy_int : IsIntegral ℤ ((p₀ : L) ^ e * y) := by
      rwa [show (p₀ : L) ^ e * y = H from
        mul_div_cancel₀ H (pow_ne_zero e (Nat.cast_ne_zero.mpr hp₀.ne_zero))]
    have hexp : (WithZero.exp (-1)) ^ e = WithZero.exp (-(e : ℤ)) := by
      change WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) ^ e = _
      rw [← WithZero.coe_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_neg, mul_one]; rfl
    have hval_yj : Valued.v (σ j y) = 1 := by
      simp only [y, map_div₀, map_pow, map_natCast, hσH_j, hp_eq, hexp]
      exact div_self WithZero.coe_ne_zero
    have hval_yk (k : Fin n) (hkj : k ≠ j) : Valued.v (σ k y) ≤ WithZero.exp (-1) := by
      simp only [y, map_div₀, map_pow, map_natCast, hp_eq, hexp]
      refine (div_le_div_of_nonneg_right (hσH_ne k hkj) zero_le).trans_eq ?_
      change WithZero.coe (Multiplicative.ofAdd _) / WithZero.coe (Multiplicative.ofAdd _) =
        WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))
      rw [← WithZero.coe_div, ← ofAdd_sub]; congr 2; omega
    have hσy_int (k : Fin n) : σ k y ∈ 𝒪[E₀] := by
      rw [Valuation.mem_integer_iff, ← map_one (ValuativeRel.valuation E₀), heq_val.le_iff_le,
        map_one]
      by_cases hkj : k = j
      · subst hkj; exact le_of_eq hval_yj
      · exact (hval_yk k hkj).trans (by decide)
    let y_ol : 𝓞 L := ⟨y,
      mem_ringOfIntegers_of_pow_mul_mem_and_local_int v₀ hp₀ hv₀ L σ hchar hpy_int hσy_int⟩
    have hy_in_i : y_ol ∈ (𝔓 i).asIdeal := by
      change σ_int i y_ol ∈ 𝓂[E₀]; rw [← pow_one 𝓂[E₀]]
      exact (v₀.mem_maximalIdeal_integer_pow_iff (K := ℚ) (n := 1)).mpr (by
        change Valued.v (σ i y) ≤ WithZero.exp (-((1 : ℕ) : ℤ)); exact hval_yk i hne)
    rw [hij] at hy_in_i
    have hle := (v₀.mem_maximalIdeal_integer_pow_iff (K := ℚ) (n := 1)).mp (by
      rw [pow_one]; exact hy_in_i : σ_int j y_ol ∈ 𝓂[E₀] ^ 1)
    change Valued.v (σ j y) ≤ WithZero.exp (-1) at hle
    rw [hval_yj] at hle; exact absurd hle (by decide)
  have habsNorm_eq (i : Fin n) : Ideal.absNorm (𝔓 i).asIdeal = p₀ := by
    have _ : Fact p₀.Prime := ⟨hp₀⟩
    have hcard_res_le : Nat.card 𝓀[E₀] ≤ p₀ := by
      have _ : CharP 𝓀[E₀] p₀ := (CharP.charP_iff_prime_eq_zero hp₀).mpr <|
        (IsLocalRing.residue_eq_zero_iff (p₀ : 𝒪[E₀])).mpr hp₀_mem_m
      let f_zmod : ZMod p₀ →+* 𝓀[E₀] := ZMod.castHom dvd_rfl 𝓀[E₀]
      simpa using Nat.card_le_card_of_surjective f_zmod fun x ↦ by
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b₀, hb₀⟩ := exists_int_forall_sub_mem_maximalIdeal_pow {v₀}
          (fun v ↦ if h : v = v₀ then h ▸ y else 0) 1
        let z0 : ℤ := Rat.ringOfIntegersEquiv b₀
        refine ⟨(z0 : ZMod p₀), ?_⟩
        rw [map_intCast]; change (z0 : 𝓀[E₀]) = IsLocalRing.residue 𝒪[E₀] y
        rw [← sub_eq_zero, ← map_intCast (IsLocalRing.residue 𝒪[E₀]) z0, ← map_sub,
          IsLocalRing.residue_eq_zero_iff, ← (show intToLocalInt v₀ b₀ = (z0 : 𝒪[E₀]) by
            rw [show b₀ = (z0 : 𝓞 ℚ) by
              rw [← Rat.ringOfIntegersEquiv.symm_apply_apply b₀]; exact map_intCast _ z0,
              map_intCast])]
        have h1 := hb₀ v₀ (Finset.mem_singleton_self v₀)
        simp only [↓reduceDIte, pow_one] at h1; exact h1
    have hcard_quot_le : Nat.card (𝓞 L ⧸ (𝔓 i).asIdeal) ≤ Nat.card 𝓀[E₀] := by
      let φ : 𝓞 L →+* 𝓀[E₀] := (IsLocalRing.residue 𝒪[E₀]).comp (σ_int i)
      have hker : RingHom.ker φ = (𝔓 i).asIdeal := by
        ext x; simp only [RingHom.mem_ker, RingHom.comp_apply, φ, IsLocalRing.residue_eq_zero_iff,
          𝔓, Ideal.mem_comap]
      exact Nat.card_le_card_of_injective
        (Ideal.Quotient.lift (𝔓 i).asIdeal φ fun _ ha ↦ by rw [← hker] at ha; exact ha) <|
        (injective_iff_map_eq_zero _).mpr fun q hq ↦ by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (hker ▸ hq)
    have hcard_quot_ge : p₀ ≤ Nat.card (𝓞 L ⧸ (𝔓 i).asIdeal) := by
      have _ := (𝔓 i).isMaximal
      have _ : Nontrivial (𝓞 L ⧸ (𝔓 i).asIdeal) :=
        Ideal.Quotient.nontrivial_iff.mpr (𝔓 i).isMaximal.ne_top
      have _ : CharP (𝓞 L ⧸ (𝔓 i).asIdeal) p₀ := (CharP.charP_iff_prime_eq_zero hp₀).mpr <| by
        change Ideal.Quotient.mk (𝔓 i).asIdeal (p₀ : 𝓞 L) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]; change σ_int i (p₀ : 𝓞 L) ∈ 𝓂[E₀]
        simpa [map_natCast] using hp₀_mem_m
      let f_emb : ZMod p₀ →+* 𝓞 L ⧸ (𝔓 i).asIdeal := ZMod.castHom dvd_rfl _
      simpa using Nat.card_le_card_of_injective f_emb f_emb.injective
    rw [Ideal.absNorm_apply]; change Nat.card (𝓞 L ⧸ (𝔓 i).asIdeal) = p₀; omega
  have hp₀_span_eq : Ideal.span {(p₀ : 𝓞 L)} = ∏ i : Fin n, (𝔓 i).asIdeal := by
    obtain ⟨J, hJ⟩ : ∏ i : Fin n, (𝔓 i).asIdeal ∣ Ideal.span {(p₀ : 𝓞 L)} :=
      Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ (Ideal.isCoprime_iff_sup_eq).mpr <|
        (𝔓 i).isMaximal.coprime_of_ne (𝔓 j).isMaximal
          fun h ↦ hij (h𝔓_inj (HeightOneSpectrum.ext h))) fun i _ ↦ by
        rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
        change σ_int i (p₀ : 𝓞 L) ∈ 𝓂[E₀]; simpa [map_natCast] using hp₀_mem_m
    have hnorm_J : Ideal.absNorm J = 1 := by
      have h1 := congrArg Ideal.absNorm hJ; rw [map_mul, map_prod] at h1
      have hlhs : Ideal.absNorm (Ideal.span {(p₀ : 𝓞 L)}) = p₀ ^ n := by
        rw [Ideal.absNorm_span_singleton]
        have h2 := Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 L) (p₀ : ℤ)
        rw [NumberField.RingOfIntegers.rank L, hfinL] at h2
        rw [show (p₀ : 𝓞 L) = algebraMap ℤ (𝓞 L) (p₀ : ℤ) by simp, h2]; simp
      simp only [hlhs, habsNorm_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
      nlinarith [pow_pos hp₀.pos n]
    rw [hJ, Ideal.absNorm_eq_one_iff.mp hnorm_J, Ideal.mul_top]
  let h : ℕ := NumberField.classNumber L; have hh_pos : 0 < h := NumberField.classNumber_pos L
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hprinc (i : Fin n) : ∃ π_i q_i : 𝓞 L, π_i ≠ 0 ∧ (𝔓 i).asIdeal ^ h = Ideal.span {π_i} ∧
      (p₀ : 𝓞 L) ^ h = π_i * q_i ∧ (Algebra.norm ℚ (π_i : L)) ^ 2 = (p₀ : ℚ) ^ (2 * h) ∧
      (∀ k : Fin n, k ≠ i → ValuativeRel.valuation E₀ (σ k (π_i : L)) = 1) ∧
      ValuativeRel.valuation E₀ (σ i (π_i : L)) = (ValuativeRel.valuation E₀ (p₀ : E₀)) ^ h := by
    have hne : (𝔓 i).asIdeal ∈ nonZeroDivisors (Ideal (𝓞 L)) :=
      mem_nonZeroDivisors_of_ne_zero (𝔓 i).ne_bot
    have hp : Submodule.IsPrincipal ((𝔓 i).asIdeal ^ h) :=
      (ClassGroup.mk0_eq_one_iff (Submonoid.pow_mem _ hne h)).mp (by
        have hpow : (ClassGroup.mk0 ⟨(𝔓 i).asIdeal, hne⟩) ^ h = 1 := pow_card_eq_one
        rwa [← map_pow] at hpow)
    let π_i := Submodule.IsPrincipal.generator ((𝔓 i).asIdeal ^ h)
    have hspan : (𝔓 i).asIdeal ^ h = Ideal.span {π_i} :=
      (Submodule.IsPrincipal.span_singleton_generator _).symm
    obtain ⟨q_i, hq_i⟩ : ∃ q_i : 𝓞 L, (p₀ : 𝓞 L) ^ h = π_i * q_i := by
      have hdvdh : Ideal.span {π_i} ∣ Ideal.span {(p₀ : 𝓞 L) ^ h} := by
        rw [← hspan, ← Ideal.span_singleton_pow]
        exact pow_dvd_pow_of_dvd
          (by rw [hp₀_span_eq]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) h
      rwa [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton] at hdvdh
    have habs : (Algebra.norm ℤ π_i).natAbs = p₀ ^ h := by
      rw [← Ideal.absNorm_span_singleton, ← hspan, map_pow, habsNorm_eq i]
    have hnormQ : Algebra.norm ℚ (π_i : L) = ((Algebra.norm ℤ π_i : ℤ) : ℚ) :=
      Algebra.norm_localization ℤ (nonZeroDivisors ℤ) π_i
    have hnorm_sq_val : (Algebra.norm ℚ (π_i : L)) ^ 2 = (p₀ : ℚ) ^ (2 * h) ∧
        ValuativeRel.valuation E₀ (algebraMap ℚ E₀ (Algebra.norm ℚ (π_i : L))) =
          (ValuativeRel.valuation E₀ (p₀ : E₀)) ^ h := by
      rcases Int.natAbs_eq (Algebra.norm ℤ π_i) with hpos | hneg
      · exact ⟨by rw [hnormQ, hpos, habs]; push_cast; ring,
          by rw [hnormQ, hpos, habs]; simp [map_pow, map_natCast]⟩
      · exact ⟨by rw [hnormQ, hneg, habs]; push_cast; ring,
          by rw [hnormQ, hneg, habs]; simp [map_neg, map_pow, map_natCast]⟩
    have hunit_ne (k : Fin n) (hki : k ≠ i) : ValuativeRel.valuation E₀ (σ k (π_i : L)) = 1 := by
      have hnot_mem : π_i ∉ (𝔓 k).asIdeal := fun hmem ↦
        hki (h𝔓_inj (HeightOneSpectrum.ext ((𝔓 i).isMaximal.eq_of_le (𝔓 k).isPrime.ne_top
          ((𝔓 k).isPrime.le_of_pow_le
            (by rw [hspan, Ideal.span_singleton_le_iff_mem]; exact hmem))).symm))
      exact (Valuation.integer.integers (ValuativeRel.valuation E₀)).one_of_isUnit
        (by by_contra hnu; exact hnot_mem ((IsLocalRing.mem_maximalIdeal _).mpr hnu))
    refine ⟨π_i, q_i, fun h0 ↦ pow_ne_zero h (𝔓 i).ne_bot (by
      rw [hspan, h0, Ideal.span_singleton_zero, Ideal.zero_eq_bot]),
      hspan, hq_i, hnorm_sq_val.1, hunit_ne, ?_⟩
    have hval_prod := congrArg (ValuativeRel.valuation E₀) (hnorm (π_i : L))
    rw [map_prod, hnorm_sq_val.2, Finset.prod_eq_single i] at hval_prod
    · exact hval_prod.symm
    · intro k _ hki; exact hunit_ne k hki
    · intro h'; exact absurd (Finset.mem_univ i) h'
  obtain ⟨π₀, q₀, hπ₀_ne, _, hq₀, hπ₀_sq, hπ₀_ne_val, hπ₀_val⟩ := hprinc i0
  obtain ⟨π₁, q₁, hπ₁_ne, _, hq₁, hπ₁_sq, hπ₁_ne_val, hπ₁_val⟩ := hprinc i1
  have hπ₀_neL : (π₀ : L) ≠ 0 := by exact_mod_cast hπ₀_ne
  have hπ₁_neL : (π₁ : L) ≠ 0 := by exact_mod_cast hπ₁_ne
  let π_val : L := ((π₀ : L) / (π₁ : L)) ^ 2
  let π : Lˣ := Units.mk0 π_val (pow_ne_zero 2 (div_ne_zero hπ₀_neL hπ₁_neL))
  have hvp₀_lt : ValuativeRel.valuation E₀ (p₀ : E₀) < 1 := lt_of_le_of_ne
    ((Valuation.mem_integer_iff _ _).mp (natCast_mem _ p₀)) fun h1 ↦
      ((IsLocalRing.mem_maximalIdeal _).mp hp₀_mem_m)
        ((Valuation.integer.integers (ValuativeRel.valuation E₀)).isUnit_iff_valuation_eq_one.mpr
          (by simpa using h1))
  have hvp₀_ne0 : ValuativeRel.valuation E₀ (p₀ : E₀) ≠ 0 := (Valuation.ne_zero_iff _).mpr hp₀_ne
  have hvp₀_pow_lt : (ValuativeRel.valuation E₀ (p₀ : E₀)) ^ (2 * h) < 1 :=
    ((pow_le_pow_of_le_one zero_le hvp₀_lt.le (by omega : 1 ≤ 2 * h)).trans_eq (pow_one _)).trans_lt
      hvp₀_lt
  have hv0 : ValuativeRel.valuation E₀ (σ i0 (π : L)) =
      (ValuativeRel.valuation E₀ (p₀ : E₀)) ^ (2 * h) := by
    simp only [π, Units.val_mk0, π_val, map_pow, map_div₀, hπ₀_val, hπ₁_ne_val i0 hi01, div_one,
      ← pow_mul, mul_comm h 2]
  have hv1 : ValuativeRel.valuation E₀ (σ i1 (π : L)) =
      ((ValuativeRel.valuation E₀ (p₀ : E₀)) ^ (2 * h))⁻¹ := by
    simp only [π, Units.val_mk0, π_val, map_pow, map_div₀, hπ₀_ne_val i1 hi01.symm, hπ₁_val,
      one_div, inv_pow, ← pow_mul, mul_comm h 2]
  refine ⟨π, 2 * h, ?_, ?_, ?_, ?_, ?_, ?_, fun i hi2 ↦ ?_⟩
  · simp only [π, Units.val_mk0, π_val, map_pow, div_eq_mul_inv, map_mul, Algebra.norm_inv]
    rw [mul_pow, inv_pow, hπ₀_sq, hπ₁_sq,
      mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp₀.ne_zero))]
  · rw [show (p₀ : L) ^ (2 * h) * (π : L) = (((q₁ * π₀) ^ 2 : 𝓞 L) : L) by
      have hq₁L : (p₀ : L) ^ h = (π₁ : L) * (q₁ : L) := by exact_mod_cast hq₁
      simp only [π, Units.val_mk0, π_val, pow_mul', hq₁L]; push_cast; field_simp [hπ₁_neL]]
    exact ((q₁ * π₀) ^ 2).prop
  · rw [show (p₀ : L) ^ (2 * h) * (↑π⁻¹ : L) = (((q₀ * π₁) ^ 2 : 𝓞 L) : L) by
      have hq₀L : (p₀ : L) ^ h = (π₀ : L) * (q₀ : L) := by exact_mod_cast hq₀
      rw [show (↑π⁻¹ : L) = ((π₁ : L) / (π₀ : L)) ^ 2 by
        simp only [π, Units.val_inv_eq_inv_val, Units.val_mk0, π_val, ← inv_pow, inv_div],
        pow_mul', hq₀L]; push_cast; field_simp [hπ₀_neL]]
    exact ((q₀ * π₁) ^ 2).prop
  · change ValuativeRel.valuation E₀ (σ i0 (π : L)) < 1; rw [hv0]; exact hvp₀_pow_lt
  · change 1 < ValuativeRel.valuation E₀ (σ i1 (π : L)); rw [hv1]
    exact (one_lt_inv₀ (zero_lt_iff.mpr (pow_ne_zero _ hvp₀_ne0))).mpr hvp₀_pow_lt
  · change ValuativeRel.valuation E₀ (σ i0 (π : L)) * ValuativeRel.valuation E₀ (σ i1 (π : L)) = 1
    rw [hv0, hv1, mul_inv_cancel₀ (pow_ne_zero _ hvp₀_ne0)]
  · have hi0 : i ≠ i0 := fun h' ↦ by have := congrArg Fin.val h'; simp [i0] at this; omega
    have hi1 : i ≠ i1 := fun h' ↦ by have := congrArg Fin.val h'; simp [i1] at this; omega
    change ValuativeRel.valuation E₀ (σ i (π : L)) = 1
    simp only [π, Units.val_mk0, π_val, map_pow, map_div₀, hπ₀_ne_val i hi0, hπ₁_ne_val i hi1,
      div_one, one_pow]

end EichlerSplittingRat

/-- **Eichler splitting maximal subfield over `ℚ` with infinite norm-1 unit and split-place
hyperbolic element**: for a central simple `ℚ`-algebra `A` of degree `n ≥ 2` satisfying the
Eichler condition and splitting at a finite place `v₀` via `e₀`, there exist a `ℤ`-integral
norm-1 unit `η : Aˣ` of infinite order, a norm-1 unit `ξ : Aˣ` whose denominators clear into a
`ℤ`-order `Γ` by a power of the prime `p₀ ∈ v₀`, and a diagonalizing matrix `G : GL (Fin n) ℚ_{v₀}`
conjugating `e₀ (1 ⊗ₜ ξ)` to `diag (d₀, ..., d_{n-1})` with hyperbolic valuations
`v(d₀) < 1 < v(d₁)`, `v(d₀) v(d₁) = 1`, and `v(dᵢ) = 1` for `i ≥ 2`. -/
theorem exists_splitting_subfield_eichler_rat
    (A : Type) [Ring A] [Algebra ℚ A] [Algebra.IsCentral ℚ A] [IsSimpleRing A]
    [FiniteDimensional ℚ A] (hn : 2 ≤ TauCeti.Algebra.deg ℚ A)
    (hE : TauCeti.Algebra.deg ℚ A ≠ 2 ∨
      ∃ w₀ : NumberField.InfinitePlace ℚ, TauCeti.Algebra.IsSplittingField ℚ A w₀.Completion)
    (v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (e₀ : (v₀.adicCompletion ℚ) ⊗[ℚ] A ≃ₐ[v₀.adicCompletion ℚ]
      Matrix (Fin (TauCeti.Algebra.deg ℚ A)) (Fin (TauCeti.Algebra.deg ℚ A))
        (v₀.adicCompletion ℚ)) :
    ∃ (η : Aˣ) (ξ : Aˣ) (Γ : Subalgebra ℤ A) (p₀ k₀ : ℕ)
      (G : GL (Fin (TauCeti.Algebra.deg ℚ A)) (v₀.adicCompletion ℚ))
      (d : Fin (TauCeti.Algebra.deg ℚ A) → (v₀.adicCompletion ℚ)ˣ),
      TauCeti.Algebra.reducedNorm ℚ A (η : A) = 1 ∧ IsIntegral ℤ (η : A) ∧
      (∀ m : ℕ, 0 < m → η ^ m ≠ 1) ∧ TauCeti.Algebra.reducedNorm ℚ A (ξ : A) = 1 ∧
      TauCeti.IntegralOrder.IsOrder ℚ Γ ∧ Nat.Prime p₀ ∧ (p₀ : 𝓞 ℚ) ∈ v₀.asIdeal ∧
      (p₀ : ℚ) ^ k₀ • (ξ : A) ∈ Γ ∧ (p₀ : ℚ) ^ k₀ • (↑ξ⁻¹ : A) ∈ Γ ∧
      G.val⁻¹ * e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (ξ : A)) * G.val =
        Matrix.diagonal (fun i ↦ (d i : v₀.adicCompletion ℚ)) ∧
      ValuativeRel.valuation (v₀.adicCompletion ℚ) (d ⟨0, by omega⟩ : v₀.adicCompletion ℚ) < 1 ∧
      1 < ValuativeRel.valuation (v₀.adicCompletion ℚ) (d ⟨1, by omega⟩ : v₀.adicCompletion ℚ) ∧
      ValuativeRel.valuation (v₀.adicCompletion ℚ) (d ⟨0, by omega⟩ : v₀.adicCompletion ℚ) *
        ValuativeRel.valuation (v₀.adicCompletion ℚ) (d ⟨1, by omega⟩ : v₀.adicCompletion ℚ) = 1 ∧
      ∀ i : Fin (TauCeti.Algebra.deg ℚ A), 2 ≤ i.1 →
        ValuativeRel.valuation (v₀.adicCompletion ℚ) (d i : v₀.adicCompletion ℚ) = 1 := by
  classical
  let n := TauCeti.Algebra.deg ℚ A
  let _ : Algebra ℚ (v₀.adicCompletion ℚ) :=
    HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v₀
  obtain ⟨p₀, hp₀, hv₀_span⟩ := exists_prime_asIdeal_eq_span_rat v₀
  obtain ⟨g, hg_irr, hg_mon, hg_deg, ⟨r, hr_inj, hr_root⟩, hsplitL, hrank⟩ :=
    exists_eichler_splitting_poly_rat A hn hE v₀
      ((@TauCeti.Algebra.isSplittingField_iff ℚ _ A _ _ (v₀.adicCompletion ℚ) _
        (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v₀)).mpr ⟨n, ⟨e₀⟩⟩)
  let gℚ : ℚ[X] := g.map (algebraMap (𝓞 ℚ) ℚ)
  let _ : Fact (Irreducible gℚ) := ⟨hg_irr⟩; let L := AdjoinRoot gℚ
  have _ : FiniteDimensional ℚ L := (AdjoinRoot.powerBasis hg_irr.ne_zero).finite
  have _ : NumberField L := NumberField.of_module_finite ℚ L
  have hgℚ_deg : gℚ.natDegree = n := by rw [hg_mon.natDegree_map, hg_deg]
  have hfinL : finrank ℚ L = n := by
    rw [(AdjoinRoot.powerBasis hg_irr.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hgℚ_deg]
  obtain ⟨ι⟩ :=
    Algebra.nonempty_algHom_of_finrank_eq_deg_of_isSplittingField ℚ L A hfinL hsplitL
  obtain ⟨η, hη_norm, hη_int, hη_inf⟩ :=
    exists_inf_order_integral_norm_one_unit A L ι hfinL hrank
  obtain ⟨Γ, hΓ_ord, hΓ_mem⟩ := exists_order_containing_ringOfIntegers_image L A ι
  have hr_root_E₀ (i : Fin n) :
      (gℚ.map (algebraMap ℚ (v₀.adicCompletion ℚ))).IsRoot (r i : v₀.adicCompletion ℚ) := by
    rw [← (show (g.map (intToLocalInt v₀)).map
        (algebraMap 𝒪[v₀.adicCompletion ℚ] (v₀.adicCompletion ℚ)) =
        gℚ.map (algebraMap ℚ (v₀.adicCompletion ℚ)) by
      rw [Polynomial.map_map, Polynomial.map_map]; rfl), Polynomial.IsRoot]
    change ((g.map (intToLocalInt v₀)).map
      (algebraMap 𝒪[v₀.adicCompletion ℚ] (v₀.adicCompletion ℚ))).eval
        (algebraMap 𝒪[v₀.adicCompletion ℚ] (v₀.adicCompletion ℚ) (r i)) = 0
    rw [eval_map_apply, hr_root i, map_zero]
  have hr_inj_E₀ : Function.Injective (fun i : Fin n ↦ (r i : v₀.adicCompletion ℚ)) :=
    Subtype.val_injective.comp hr_inj
  let σ : Fin n → (L →ₐ[ℚ] v₀.adicCompletion ℚ) := fun i ↦
    AdjoinRoot.liftAlgHom gℚ (Algebra.ofId ℚ (v₀.adicCompletion ℚ)) (r i : v₀.adicCompletion ℚ)
      (by rw [eval₂_eq_eval_map]; exact hr_root_E₀ i)
  obtain ⟨Φ, hΦ⟩ := splitPlaceAlgEquiv hg_irr hgℚ_deg (fun i ↦ (r i : v₀.adicCompletion ℚ))
    hr_inj_E₀ hr_root_E₀
  have hα_int : IsIntegral ℤ (AdjoinRoot.root gℚ : L) := by
    let gZ : ℤ[X] := g.map Rat.ringOfIntegersEquiv.toRingHom
    refine ⟨gZ, hg_mon.map _, ?_⟩
    change aeval (AdjoinRoot.root gℚ) gZ = 0
    rw [← aeval_map_algebraMap ℚ, show gZ.map (algebraMap ℤ ℚ) = gℚ by
      simp only [gZ, gℚ, Polynomial.map_map]; congr 1; ext x
      obtain ⟨z, hz⟩ := Rat.ringOfIntegersEquiv.symm.surjective x
      rw [← hz, show Rat.ringOfIntegersEquiv.symm z = (z : 𝓞 ℚ) from map_intCast _ z]; simp]
    exact AdjoinRoot.aeval_eq gℚ ▸ by simp [AdjoinRoot.mk_self]
  have hα_inj : Function.Injective fun i : Fin n ↦ (σ i).toRingHom (AdjoinRoot.root gℚ) := by
    intro i j hij; dsimp only at hij
    have hσr (k : Fin n) : (σ k).toRingHom (AdjoinRoot.root gℚ) = (r k : v₀.adicCompletion ℚ) :=
      AdjoinRoot.liftAlgHom_root _ _ _ _
    rw [hσr i, hσr j] at hij; exact hr_inj_E₀ hij
  obtain ⟨π, k₀, hπ_norm, hπ_pos_mem, hπ_inv_mem, hv0_lt, hv1_gt, hv01_eq, hvi_eq⟩ :=
    exists_distinct_primes_and_hyperbolic_element v₀ hp₀ hv₀_span L hn hfinL
      (fun i ↦ (σ i).toRingHom)
      (fun y ↦ by
        convert (charpoly_mulLeft_and_norm_of_splitPlaceAlgEquiv σ Φ hΦ y).1 using 2
        exact RingHom.ext_rat _ _)
      (fun y ↦ by
        convert (charpoly_mulLeft_and_norm_of_splitPlaceAlgEquiv σ Φ hΦ y).2 using 1
        exact congrArg (fun f : ℚ →+* v₀.adicCompletion ℚ ↦ f _) (RingHom.ext_rat _ _))
      (AdjoinRoot.root gℚ) hα_int hα_inj
  let ξ : Aˣ := Units.map ι.toMonoidHom π
  obtain ⟨G, hG_diag⟩ := exists_diag_of_splitPlaceAlgEquiv e₀ ι σ Φ hΦ (π : L)
  let d : Fin n → (v₀.adicCompletion ℚ)ˣ := fun i ↦ Units.map (σ i).toMonoidHom π
  refine ⟨η, ξ, Γ, p₀, k₀, G, d, hη_norm, hη_int, hη_inf, ?_, hΓ_ord, hp₀,
    hv₀_span ▸ Ideal.subset_span rfl, ?_, ?_, hG_diag, hv0_lt, hv1_gt, hv01_eq, hvi_eq⟩
  · change reducedNorm ℚ A (ι (π : L)) = 1
    rw [reducedNorm_algHom_maximalSubfield ℚ ι hfinL, hπ_norm]
  · rw [show (p₀ : ℚ) ^ k₀ • (ξ : A) = ι ((p₀ : L) ^ k₀ * (π : L)) by
      simp [ξ, Algebra.smul_def, map_mul, map_pow, map_natCast]]
    exact hΓ_mem ⟨(p₀ : L) ^ k₀ * (π : L), hπ_pos_mem⟩
  · rw [show (p₀ : ℚ) ^ k₀ • (↑ξ⁻¹ : A) = ι ((p₀ : L) ^ k₀ * (↑π⁻¹ : L)) by
      simp [ξ, Algebra.smul_def, map_mul, map_pow, map_natCast]]
    exact hΓ_mem ⟨(p₀ : L) ^ k₀ * (↑π⁻¹ : L), hπ_inv_mem⟩

end PaperLib.IntegralOrder
