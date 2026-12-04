/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Substitution
public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.ModularFunctionFieldDegree

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Unramified.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.RegularLocalRing.Descent

/-!
# Formal Cusp Algebra and Integral Closure at Infinity for `X₁(L)`

This module develops the commutative-algebraic core needed to analyze the cuspidal neighborhoods of
the modular curve `X₁(L)` (`4 ≤ L`) integrally over `R := Localization.Away (L : ℤ)` and over its
cyclotomic extension `D := CycloBase L`:

1. **Complete splitting of finite étale algebras with full sections**
   (`split_finiteEtale_of_section`, `bijective_pi_of_finiteEtale_sections`): a finite étale algebra
   over an integral domain `S` with pairwise distinct sections exhausting all geometric points over
   an algebraically closed field extending `S` splits canonically as `B ≃ₐ[S] (ι → S)`.
2. **Formal-completion comparison for integral closures**
   (`bijective_integralClosure_tensor_powerSeries`) and **regularity descent from power-series
   completions** (`isRegularLocalRing_of_powerSeries_tensor`): a finite `k[X]`-algebra whose formal
   completion at `X = 0` is isomorphic to a finite product of power-series rings `k⟦X⟧` is regular
   at every prime above `(X)`.
3. **The integral ring at infinity `Y1InfRing L h4`**: the integral closure of `R[t]` (`t = j⁻¹`)
   in `Y1FunctionField ℚ L`, together with its finiteness over `R[t]`, flatness and finite
   presentation over `R`, the cyclotomic function-field base change
   `CycloField L ⊗[ℚ] Y1FunctionField ℚ L ≃ₐ[CycloField L] Y1FunctionField (CycloField L) L`,
   and the integral base change
   `CycloBase L ⊗[R] Y1InfRing L h4 ≃ₐ[CycloBase L] Y1InfRingCyclo L h4`
   proved via the unramified trace-dual basis `exists_traceDual_basis_cycloBase`.

## References

* P. Deligne and M. Rapoport, *Les schémas de modules de courbes elliptiques*, Lecture Notes in
  Math. **349**, Springer (1973), VII.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Math. Studies **108**,
  Princeton Univ. Press (1985), Chapter 10.
* The Stacks Project, Tags 00TF and 032L.
-/

public section

open Polynomial PowerSeries TensorProduct
open scoped NumberField TensorProduct

namespace PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

universe u

/-! ### 1. Splitting of Finite Étale Algebras with Complete Families of Sections -/

section FiniteEtaleSplit

private theorem isNilpotent_ker_quotientMap_sq {B : Type u} [CommRing B] (I : Ideal B) :
    IsNilpotent (RingHom.ker (Ideal.quotientMap I (RingHom.id B)
      (by rw [Ideal.comap_id]; exact Ideal.pow_le_self (by norm_num) :
        I ^ 2 ≤ Ideal.comap (RingHom.id B) I))) := by
  let π : B ⧸ I ^ 2 →+* B ⧸ I := Ideal.quotientMap I (RingHom.id B)
    (by rw [Ideal.comap_id]; exact Ideal.pow_le_self (by norm_num))
  refine ⟨2, ?_⟩
  rw [Ideal.zero_eq_bot, eq_bot_iff]
  intro z hz
  have hz' : z ∈ RingHom.ker π • RingHom.ker π := by
    rw [smul_eq_mul, ← sq]
    exact hz
  refine Submodule.smul_induction_on hz' ?_ ?_
  · intro a ha b hb
    obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
    have ha' : a' ∈ I := by
      have : π (Ideal.Quotient.mk (I ^ 2) a') = 0 := ha
      simpa [π, Ideal.Quotient.eq_zero_iff_mem] using this
    have hb' : b' ∈ I := by
      have : π (Ideal.Quotient.mk (I ^ 2) b') = 0 := hb
      simpa [π, Ideal.Quotient.eq_zero_iff_mem] using this
    rw [Submodule.mem_bot, smul_eq_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, sq]
    exact Ideal.mul_mem_mul ha' hb'
  · intro x y hx hy
    exact Submodule.add_mem _ hx hy

/-- A section `σ : B →ₐ[S] S` of a finite étale `S`-algebra splits off an idempotent direct factor
`S` inside `B`. -/
theorem split_finiteEtale_of_section {S B : Type u} [CommRing S] [CommRing B] [Algebra S B]
    [Algebra.Etale S B] [Module.Finite S B] (σ : B →ₐ[S] S) :
    ∃ e : B, e * e = e ∧ σ e = 1 ∧ ∀ b : B, σ b = 0 → e * b = 0 := by
  let I : Ideal B := RingHom.ker σ.toRingHom
  have hσ_alg : ∀ s : S, σ (algebraMap S B s) = s := fun s ↦ by
    simp [Algebra.algebraMap_self]
  have hI_fg : I.FG := by
    obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := S) (M := B)
    let f : B →ₗ[S] I :=
      { toFun := fun b ↦ ⟨b - algebraMap S B (σ b), by
          change σ (b - algebraMap S B (σ b)) = 0
          rw [map_sub, hσ_alg, sub_self]⟩
        map_add' := fun x y ↦ Subtype.ext (by
          change (x + y) - algebraMap S B (σ (x + y)) =
            (x - algebraMap S B (σ x)) + (y - algebraMap S B (σ y))
          rw [map_add, map_add]; ring)
        map_smul' := fun s x ↦ Subtype.ext (by
          change s • x - algebraMap S B (σ (s • x)) = s • (x - algebraMap S B (σ x))
          rw [Algebra.smul_def, Algebra.smul_def, map_mul, hσ_alg, map_mul]; ring) }
    have hsurj : Function.Surjective f := fun ⟨x, hx⟩ ↦
      ⟨x, Subtype.ext (by
        have hx0 : σ x = 0 := hx
        change x - algebraMap S B (σ x) = x
        rw [hx0, map_zero, sub_zero])⟩
    classical
    refine ⟨T.image (fun t ↦ (f t : B)), le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      rcases hx with ⟨t, -, rfl⟩
      exact (f t).2
    · intro x hx
      obtain ⟨b, hb⟩ := hsurj ⟨x, hx⟩
      have hb_span : b ∈ Submodule.span S (T : Set B) := by rw [hT]; trivial
      have hfx : (f b : B) = x := congrArg Subtype.val hb
      rw [← hfx]
      refine Submodule.span_induction (p := fun b _ ↦
        (f b : B) ∈ Ideal.span ((T.image (fun t ↦ (f t : B)) : Finset B) : Set B)) ?_ ?_ ?_ ?_
        hb_span
      · intro t ht
        exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ht))
      · rw [map_zero]; exact Ideal.zero_mem _
      · intro u v _ _ hu hv
        rw [map_add]; exact Ideal.add_mem _ hu hv
      · intro s u _ hu
        rw [map_smul]
        have hsm : ((s • f u : I) : B) = algebraMap S B s * (f u : B) := Algebra.smul_def s _
        rw [hsm]
        exact Ideal.mul_mem_left _ _ hu
  have hI_sq : I ≤ I • I := by
    let q : B →ₐ[S] B ⧸ I ^ 2 := Ideal.Quotient.mkₐ S (I ^ 2)
    let g₂ : B →ₐ[S] B ⧸ I ^ 2 := q.comp ((Algebra.ofId S B).comp σ)
    let π : B ⧸ I ^ 2 →+* B ⧸ I := Ideal.quotientMap I (RingHom.id B)
      (by rw [Ideal.comap_id]; exact Ideal.pow_le_self (by norm_num))
    have hg : q = g₂ := Algebra.FormallyUnramified.ext' π (isNilpotent_ker_quotientMap_sq I) q g₂
      fun b ↦ by
        have hdiff : b - algebraMap S B (σ b) ∈ I := by
          change σ (b - algebraMap S B (σ b)) = 0
          rw [map_sub, hσ_alg, sub_self]
        change Ideal.Quotient.mk I b = Ideal.Quotient.mk I (algebraMap S B (σ b))
        exact Ideal.Quotient.eq.mpr hdiff
    intro x hx
    have hx' := AlgHom.congr_fun hg x
    have hx0 : σ x = 0 := hx
    have hq : Ideal.Quotient.mk (I ^ 2) x = 0 := by
      have hg2 : g₂ x = 0 := by
        change Ideal.Quotient.mk (I ^ 2) (algebraMap S B (σ x)) = 0
        rw [hx0, map_zero, map_zero]
      exact hx'.trans hg2
    rw [Ideal.Quotient.eq_zero_iff_mem, sq] at hq
    exact hq
  obtain ⟨r, hr_mem, hr_ann⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    I I hI_fg (by simpa using hI_sq)
  refine ⟨r, ?_, ?_, fun b hb ↦ hr_ann b hb⟩
  · have h2 : r * (r - 1) = 0 := hr_ann (r - 1) hr_mem
    linear_combination h2
  · have h1 : σ (r - 1) = 0 := hr_mem
    rw [map_sub, map_one, sub_eq_zero] at h1
    exact h1

/-- **Complete splitting of a finite étale algebra**: if `B` is finite étale over an integral domain
`S`, `σ : ι → (B →ₐ[S] S)` is a finite family of pairwise distinct sections, and every `S`-algebra
homomorphism from `B` into an algebraically closed field `Ω` extending `S` factors through some
`σ i`, then `b ↦ (σ i b)_i` is an `S`-algebra isomorphism `B ≃ₐ[S] (ι → S)`. -/
theorem bijective_pi_of_finiteEtale_sections {S B Ω : Type u} [CommRing S] [IsDomain S]
    [CommRing B] [Algebra S B] [Algebra.Etale S B] [Module.Finite S B]
    [Field Ω] [IsAlgClosed Ω] [Algebra S Ω] (hSΩ : Function.Injective (algebraMap S Ω))
    {ι : Type*} [Finite ι] (σ : ι → (B →ₐ[S] S))
    (hσ_inj : Function.Injective σ)
    (hΩ : ∀ τ : B →ₐ[S] Ω, ∃ i : ι, τ = (Algebra.ofId S Ω).comp (σ i)) :
    Function.Bijective (AlgHom.pi σ) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hσ_alg : ∀ (i : ι) (s : S), σ i (algebraMap S B s) = s := fun i s ↦ by
    simp [Algebra.algebraMap_self]
  choose e he_idem he_one he_ker using fun i ↦ split_finiteEtale_of_section (σ i)
  have hσ_orth : ∀ i j, i ≠ j → σ j (e i) = 0 := by
    intro i j hij
    have hidem : σ j (e i) * σ j (e i) = σ j (e i) := by rw [← map_mul, he_idem i]
    have h01 : σ j (e i) = 0 ∨ σ j (e i) = 1 := by
      have hfac : σ j (e i) * (σ j (e i) - 1) = 0 := by linear_combination hidem
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    rcases h01 with h0 | h1
    · exact h0
    · exfalso
      apply hij
      apply hσ_inj
      ext b
      have hb : σ i (b - algebraMap S B (σ i b)) = 0 := by
        rw [map_sub, hσ_alg, sub_self]
      have hmul := congrArg (σ j) (he_ker i _ hb)
      rw [map_mul, h1, one_mul, map_sub, hσ_alg, map_zero, sub_eq_zero] at hmul
      exact hmul.symm
  have he_orth : ∀ i j, i ≠ j → e i * e j = 0 := fun i j hij ↦
    he_ker i (e j) (hσ_orth j i hij.symm)
  let erem : B := 1 - ∑ i : ι, e i
  have herem_idem : erem * erem = erem := by
    have hsum_idem : (∑ i : ι, e i) * (∑ j : ι, e j) = ∑ i : ι, e i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · exact he_idem i
      · intro j _ hji; exact he_orth i j hji.symm
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    dsimp only [erem]
    linear_combination hsum_idem
  have herem_σ : ∀ i : ι, σ i erem = 0 := by
    intro i
    simp only [erem, map_sub, map_one, map_sum]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ hσ_orth j i hji)
      (fun hi ↦ (hi (Finset.mem_univ i)).elim), he_one i, sub_self]
  have herem_zero : erem = 0 := by
    by_contra hne
    have : Module.Flat S B := inferInstance
    let iΩ : S →ₗ[S] Ω := Algebra.linearMap S Ω
    have hten_inj : Function.Injective (LinearMap.rTensor B iΩ) :=
      Module.Flat.rTensor_preserves_injective_linearMap iΩ hSΩ
    have h1t_ne : (1 : Ω) ⊗ₜ[S] erem ≠ 0 := by
      intro h0
      have h0' : LinearMap.rTensor B iΩ ((1 : S) ⊗ₜ[S] erem) = LinearMap.rTensor B iΩ 0 := by
        simpa [iΩ] using h0
      have h1 : (1 : S) ⊗ₜ[S] erem = 0 := hten_inj h0'
      have h2 := congrArg (TensorProduct.lid S B) h1
      simp only [TensorProduct.lid_tmul, one_smul, map_zero] at h2
      exact hne h2
    let J : Ideal (Ω ⊗[S] B) := Ideal.span {(1 : Ω ⊗[S] B) - (1 : Ω) ⊗ₜ[S] erem}
    have hJ_ne : J ≠ ⊤ := by
      intro htop
      rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
      obtain ⟨c, hc⟩ := htop
      have hidem : ((1 : Ω) ⊗ₜ[S] erem) * ((1 : Ω) ⊗ₜ[S] erem) = (1 : Ω) ⊗ₜ[S] erem := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, herem_idem]
      have hmul := congrArg (fun x ↦ ((1 : Ω) ⊗ₜ[S] erem) * x) hc
      simp only [mul_one] at hmul
      have hzero : ((1 : Ω) ⊗ₜ[S] erem) * (((1 : Ω ⊗[S] B) - (1 : Ω) ⊗ₜ[S] erem) * c) = 0 := by
        rw [← mul_assoc, mul_sub, mul_one, hidem, sub_self, zero_mul]
      exact h1t_ne (hmul.trans hzero)
    obtain ⟨𝔪, h𝔪_max, hJle⟩ := Ideal.exists_le_maximal J hJ_ne
    let _ : Field ((Ω ⊗[S] B) ⧸ 𝔪) := Ideal.Quotient.field 𝔪
    have : Module.Finite Ω (Ω ⊗[S] B) := inferInstance
    have : Module.Finite Ω ((Ω ⊗[S] B) ⧸ 𝔪) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ Ω 𝔪).toLinearMap
        Ideal.Quotient.mk_surjective
    have : Algebra.IsIntegral Ω ((Ω ⊗[S] B) ⧸ 𝔪) := Algebra.IsIntegral.of_finite _ _
    have hbij : Function.Bijective (algebraMap Ω ((Ω ⊗[S] B) ⧸ 𝔪)) :=
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    let eΩ : ((Ω ⊗[S] B) ⧸ 𝔪) ≃ₐ[Ω] Ω := (AlgEquiv.ofBijective (Algebra.ofId Ω _) hbij).symm
    let τ : B →ₐ[S] Ω :=
      (eΩ.toAlgHom.restrictScalars S).comp
        (((Ideal.Quotient.mkₐ Ω 𝔪).restrictScalars S).comp
          (Algebra.TensorProduct.includeRight (R := S) (A := Ω) (B := B)))
    obtain ⟨i, hi⟩ := hΩ τ
    have hτ1 : τ erem = 1 := by
      have hmem : (1 : Ω ⊗[S] B) - (1 : Ω) ⊗ₜ[S] erem ∈ 𝔪 :=
        hJle (Ideal.subset_span (Set.mem_singleton _))
      have hq : Ideal.Quotient.mk 𝔪 ((1 : Ω) ⊗ₜ[S] erem) = 1 := by
        have h0 : Ideal.Quotient.mk 𝔪 ((1 : Ω ⊗[S] B) - (1 : Ω) ⊗ₜ[S] erem) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr hmem
        rw [map_sub, map_one, sub_eq_zero] at h0
        exact h0.symm
      change eΩ (Ideal.Quotient.mk 𝔪 ((1 : Ω) ⊗ₜ[S] erem)) = 1
      rw [hq, map_one]
    have hτ0 : τ erem = 0 := by
      rw [hi]
      change algebraMap S Ω (σ i erem) = 0
      rw [herem_σ i, map_zero]
    exact one_ne_zero (hτ1.symm.trans hτ0)
  have hsum_one : ∑ i : ι, e i = 1 := sub_eq_zero.mp herem_zero |>.symm
  constructor
  · intro b₁ b₂ h
    have hsub : ∀ i : ι, σ i (b₁ - b₂) = 0 := fun i ↦ by
      have hi : σ i b₁ = σ i b₂ := congrFun h i
      rw [map_sub, hi, sub_self]
    have hprod : (∑ i : ι, e i) * (b₁ - b₂) = 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun i _ ↦ he_ker i _ (hsub i)
    rw [hsum_one, one_mul] at hprod
    exact sub_eq_zero.mp hprod
  · intro v
    refine ⟨∑ i : ι, algebraMap S B (v i) * e i, funext fun j ↦ ?_⟩
    change σ j (∑ i : ι, algebraMap S B (v i) * e i) = v j
    rw [map_sum, Finset.sum_eq_single j]
    · rw [map_mul, hσ_alg, he_one, mul_one]
    · intro i _ hij
      rw [map_mul, hσ_orth i j hij, mul_zero]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim

end FiniteEtaleSplit

/-! ### 2. Formal-Completion Comparison for Integral Closures and Regularity Descent -/

section FormalCompletion

private noncomputable def powerSeriesTruncMod {R : Type u} [CommRing R] (M : ℕ) :
    R⟦X⟧ →ₗ[R[X]] R[X] ⧸ Ideal.span {(Polynomial.X : R[X]) ^ M} where
  toFun s := Ideal.Quotient.mk _ (PowerSeries.trunc M s)
  map_add' s₁ s₂ := by rw [map_add, map_add]
  map_smul' p s := by
    rw [Algebra.smul_def]
    change Ideal.Quotient.mk _ (PowerSeries.trunc M (p • s)) =
      Ideal.Quotient.mk _ p * Ideal.Quotient.mk _ (PowerSeries.trunc M s)
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    let diff : R[X] := PowerSeries.trunc M (p • s) - p * PowerSeries.trunc M s
    have hcoeff : ∀ n < M, diff.coeff n = 0 := by
      intro n hn
      dsimp only [diff]
      rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc,
        ite_eq_left_iff.mpr fun h ↦ (h hn).elim, Polynomial.coeff_mul]
      change PowerSeries.coeff n ((p : R⟦X⟧) * s) - _ = 0
      rw [PowerSeries.coeff_mul]
      refine sub_eq_zero.mpr (Finset.sum_congr rfl fun x hx ↦ ?_)
      have hx2 : x.2 < M :=
        Nat.lt_of_le_of_lt
          ((Nat.le_add_left x.2 x.1).trans_eq (Finset.HasAntidiagonal.mem_antidiagonal.mp hx)) hn
      rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left_iff.mpr fun h ↦ (h hx2).elim]
    let q : R[X] :=
      ⟨Finsupp.onFinset (Finset.range (diff.natDegree + 1)) (fun k ↦ diff.coeff (k + M))
        fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by
          have hle := Polynomial.le_natDegree_of_ne_zero hk; omega))⟩
    refine ⟨q, ?_⟩
    ext n
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs with hn
    · change diff.coeff n = diff.coeff (n - M + M)
      rw [Nat.sub_add_cancel hn]
    · exact hcoeff n (not_le.mp hn)

private noncomputable def tensorTruncModProj {R B : Type u} [CommRing R] [AddCommGroup B]
    [Module R[X] B] (M : ℕ) :
    R⟦X⟧ ⊗[R[X]] B →ₗ[R[X]]
      B ⧸ (Ideal.span {(Polynomial.X : R[X]) ^ M} • (⊤ : Submodule R[X] B)) :=
  let I : Ideal R[X] := Ideal.span {(Polynomial.X : R[X]) ^ M}
  let N : Submodule R[X] B := I • (⊤ : Submodule R[X] B)
  let raw : R[X] →ₗ[R[X]] B →ₗ[R[X]] B ⧸ N :=
    { toFun := fun p ↦ N.mkQ.comp (LinearMap.lsmul R[X] B p)
      map_add' := fun p₁ p₂ ↦ by ext b; simp
      map_smul' := fun r p ↦ by ext b; simp [mul_smul] }
  let act : R[X] ⧸ I →ₗ[R[X]] B →ₗ[R[X]] B ⧸ N :=
    Submodule.liftQ I raw (fun p hp ↦ by
      rw [LinearMap.mem_ker]
      ext b
      change Submodule.Quotient.mk (p • b) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul hp (Submodule.mem_top : b ∈ (⊤ : Submodule R[X] B)))
  TensorProduct.lift (act.comp (powerSeriesTruncMod M))

private theorem tensorTruncModProj_one_tmul {R B : Type u} [CommRing R] [AddCommGroup B]
    [Module R[X] B] (M : ℕ) (b : B) :
    tensorTruncModProj M ((1 : R⟦X⟧) ⊗ₜ[R[X]] b) = Submodule.Quotient.mk b := by
  let I : Ideal R[X] := Ideal.span {(Polynomial.X : R[X]) ^ M}
  have h1_mod : powerSeriesTruncMod M (1 : R⟦X⟧) = Ideal.Quotient.mk I 1 := by
    simp only [powerSeriesTruncMod, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hM : M = 0
    · have hItop : I = ⊤ := by rw [Ideal.eq_top_iff_one]; simp [I, hM]
      exact Ideal.Quotient.eq.mpr (by change _ - _ ∈ I; rw [hItop]; trivial)
    · congr 1
      ext k
      rw [PowerSeries.coeff_trunc, Polynomial.coeff_one]
      by_cases hk : k = 0
      · subst hk
        simp [Nat.pos_of_ne_zero hM]
      · split_ifs with hlt
        · rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h ↦ (hk h).elim]
        · rfl
  dsimp only [tensorTruncModProj]
  rw [TensorProduct.lift.tmul, LinearMap.comp_apply, h1_mod]
  erw [Submodule.liftQ_apply]
  simp

/-- **Formal-completion comparison for integral closures**: if `R` is a Noetherian ring, `F` is a
field containing `R[X]`, `B = integralClosure R[X] F` is finite over `R[X]`, and `C` is an
`R⟦X⟧`-algebra with `X` regular on `C` receiving an injective `φ : R⟦X⟧ ⊗_{R[X]} B →ₐ[R⟦X⟧] C`
whose cokernel is killed by `X ^ N`, then `φ` is bijective. -/
theorem bijective_integralClosure_tensor_powerSeries {R F C : Type u} [CommRing R]
    [IsNoetherianRing R] [Field F] [Algebra R[X] F]
    (hRX_inj : Function.Injective (algebraMap R[X] F))
    [CommRing C] [Algebra R⟦X⟧ C] (hX_reg : IsSMulRegular C (PowerSeries.X : R⟦X⟧))
    (B : Subalgebra R[X] F) (hB_eq : B = integralClosure R[X] F) [Module.Finite R[X] B]
    (φ : R⟦X⟧ ⊗[R[X]] B →ₐ[R⟦X⟧] C) (hφ_inj : Function.Injective φ)
    (hX_kill : ∃ N : ℕ, ∀ c : C, (PowerSeries.X : R⟦X⟧) ^ N • c ∈ Set.range φ) :
    Function.Bijective φ := by
  refine ⟨hφ_inj, fun c ↦ ?_⟩
  obtain ⟨N, hN⟩ := hX_kill
  obtain ⟨t, ht⟩ := hN c
  have hmod : ∀ u : R⟦X⟧ ⊗[R[X]] B, ∃ (b : B) (z : R⟦X⟧ ⊗[R[X]] B),
      u = 1 ⊗ₜ[R[X]] b + (PowerSeries.X : R⟦X⟧) ^ N • z := by
    intro u
    induction u using TensorProduct.inductionOn with
    | add u₁ u₂ h₁ h₂ =>
      obtain ⟨b₁, z₁, rfl⟩ := h₁
      obtain ⟨b₂, z₂, rfl⟩ := h₂
      refine ⟨b₁ + b₂, z₁ + z₂, ?_⟩
      rw [tmul_add, smul_add]
      abel
    | tmul s b =>
      let p : R[X] := PowerSeries.trunc N s
      let q : R⟦X⟧ := PowerSeries.mk fun k ↦ PowerSeries.coeff (k + N) s
      have hs : s = algebraMap R[X] R⟦X⟧ p + PowerSeries.X ^ N * q := by
        ext n
        rw [map_add, PowerSeries.coeff_X_pow_mul']
        have hp_coeff : PowerSeries.coeff n (algebraMap R[X] R⟦X⟧ p) = p.coeff n :=
          Polynomial.coeff_coe p n
        rw [hp_coeff, PowerSeries.coeff_trunc]
        by_cases hn : n < N
        · have hnot : ¬ N ≤ n := not_le.mpr hn
          rw [ite_eq_left_iff.mpr fun h ↦ (h hn).elim,
            ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, add_zero]
        · have hle : N ≤ n := not_lt.mp hn
          rw [ite_eq_right_iff.mpr fun h ↦ (hn h).elim,
            ite_eq_left_iff.mpr fun h ↦ (h hle).elim, zero_add, PowerSeries.coeff_mk,
            Nat.sub_add_cancel hle]
      refine ⟨p • b, q ⊗ₜ[R[X]] b, ?_⟩
      rw [hs, add_tmul]
      congr 1
      have hp1 : algebraMap R[X] R⟦X⟧ p = p • (1 : R⟦X⟧) := by rw [Algebra.smul_def, mul_one]
      rw [hp1, TensorProduct.smul_tmul]
  obtain ⟨b, z, htz⟩ := hmod t
  let d : C := c - φ z
  have hd_eq : (PowerSeries.X : R⟦X⟧) ^ N • d = φ (1 ⊗ₜ[R[X]] b) := by
    dsimp only [d]
    rw [smul_sub, ← ht, htz, map_add, map_smul]
    abel
  have h10 : (1 : R) ≠ 0 := fun h ↦ one_ne_zero (α := F) (by
    have h0 : algebraMap R[X] F (Polynomial.C (1 : R)) = algebraMap R[X] F (Polynomial.C 0) :=
      congrArg (fun r ↦ algebraMap R[X] F (Polynomial.C r)) h
    simp at h0)
  have : Nontrivial R := ⟨1, 0, h10⟩
  have hX_ne : algebraMap R[X] F Polynomial.X ≠ 0 := fun h0 ↦
    Polynomial.X_ne_zero (hRX_inj (h0.trans (map_zero _).symm))
  have hX_pow_eq : ∀ k : ℕ,
      (PowerSeries.X : R⟦X⟧) ^ k = algebraMap R[X] R⟦X⟧ ((Polynomial.X : R[X]) ^ k) := by
    intro k
    have hX_alg : (PowerSeries.X : R⟦X⟧) = algebraMap R[X] R⟦X⟧ Polynomial.X :=
      Polynomial.coe_X.symm
    rw [map_pow, hX_alg]
  let x : F := (b : F) / (algebraMap R[X] F Polynomial.X) ^ N
  have hpow_mem : ∀ m : ℕ, (algebraMap R[X] F Polynomial.X) ^ N * x ^ m ∈ B := by
    intro m
    obtain ⟨um, hum⟩ := hN (d ^ m)
    have h1 : φ ((PowerSeries.X : R⟦X⟧) ^ (N * m) • um) =
        φ (1 ⊗ₜ[R[X]] ((Polynomial.X : R[X]) ^ N • b ^ m)) := by
      rw [map_smul, hum]
      have hLHS : (PowerSeries.X : R⟦X⟧) ^ (N * m) • ((PowerSeries.X : R⟦X⟧) ^ N • d ^ m) =
          (PowerSeries.X : R⟦X⟧) ^ N • (((PowerSeries.X : R⟦X⟧) ^ N • d) ^ m) := by
        rw [_root_.smul_pow, ← pow_mul, smul_smul, smul_smul, mul_comm]
      rw [hLHS, hd_eq, ← map_pow, ← map_smul]
      congr 1
      have hpow_tmul : ∀ k : ℕ, ((1 : R⟦X⟧) ⊗ₜ[R[X]] b) ^ k = (1 : R⟦X⟧) ⊗ₜ[R[X]] (b ^ k) := by
        intro k
        induction k with
        | zero => simp [Algebra.TensorProduct.one_def]
        | succ k ih =>
          rw [pow_succ, pow_succ, ih, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [hpow_tmul m, hX_pow_eq N, algebraMap_smul, TensorProduct.smul_tmul',
        TensorProduct.smul_tmul]
    have h2 : (PowerSeries.X : R⟦X⟧) ^ (N * m) • um =
        1 ⊗ₜ[R[X]] ((Polynomial.X : R[X]) ^ N • b ^ m) := hφ_inj h1
    let I : Ideal R[X] := Ideal.span {(Polynomial.X : R[X]) ^ (N * m)}
    let M : Submodule R[X] B := I • (⊤ : Submodule R[X] B)
    let proj : R⟦X⟧ ⊗[R[X]] B →ₗ[R[X]] B ⧸ M := tensorTruncModProj (N * m)
    have hproj_lhs : proj ((PowerSeries.X : R⟦X⟧) ^ (N * m) • um) = 0 := by
      have hsm : (PowerSeries.X : R⟦X⟧) ^ (N * m) • um =
          ((Polynomial.X : R[X]) ^ (N * m)) • um := by
        rw [hX_pow_eq (N * m), algebraMap_smul]
      rw [hsm, map_smul]
      obtain ⟨b', hb'⟩ := Submodule.Quotient.mk_surjective M (proj um)
      rw [← hb', ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) trivial
    have hproj_rhs : proj (1 ⊗ₜ[R[X]] ((Polynomial.X : R[X]) ^ N • b ^ m)) =
        Submodule.Quotient.mk ((Polynomial.X : R[X]) ^ N • b ^ m) :=
      tensorTruncModProj_one_tmul (N * m) _
    have hmem_M : (Polynomial.X : R[X]) ^ N • b ^ m ∈ M := by
      rw [← Submodule.Quotient.mk_eq_zero, ← hproj_rhs, ← h2, hproj_lhs]
    have hex_bm : ∃ bm : B, (Polynomial.X : R[X]) ^ (N * m) • bm =
        (Polynomial.X : R[X]) ^ N • b ^ m := by
      refine Submodule.smul_induction_on hmem_M ?_ ?_
      · intro r hr y _
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hr
        exact ⟨q • y, by rw [mul_smul]⟩
      · rintro u v ⟨bu, hbu⟩ ⟨bv, hbv⟩
        exact ⟨bu + bv, by rw [smul_add, hbu, hbv]⟩
    obtain ⟨bm, hbm⟩ := hex_bm
    have hbm_F : (algebraMap R[X] F Polynomial.X) ^ (N * m) * (bm : F) =
        (algebraMap R[X] F Polynomial.X) ^ N * (b : F) ^ m := by
      have := congrArg (fun u : B ↦ (u : F)) hbm
      simpa [Algebra.smul_def, map_pow] using this
    have hx_eq : (algebraMap R[X] F Polynomial.X) ^ N * x ^ m = (bm : F) := by
      have hXNm : (algebraMap R[X] F Polynomial.X) ^ (N * m) ≠ 0 := pow_ne_zero _ hX_ne
      apply mul_left_cancel₀ hXNm
      rw [hbm_F]
      dsimp only [x]
      rw [div_pow, ← pow_mul]
      field_simp [hX_ne]
    rw [hx_eq]
    exact bm.2
  have hx_int : IsIntegral R[X] x := by
    let Bmod : Submodule R[X] F := B.toSubmodule
    let sc : F →ₗ[R[X]] F := LinearMap.mulLeft R[X] ((algebraMap R[X] F Polynomial.X) ^ N)⁻¹
    let Mbig : Submodule R[X] F := Bmod.map sc
    have : Module.Finite R[X] Bmod := ‹Module.Finite R[X] B›
    have : Module.Finite R[X] Mbig := Module.Finite.map Bmod sc
    have hle : (Algebra.adjoin R[X] ({x} : Set F)).toSubmodule ≤ Mbig := by
      intro y hy
      rw [Subalgebra.mem_toSubmodule, Algebra.adjoin_singleton_eq_range_aeval] at hy
      obtain ⟨p, rfl⟩ := hy
      have hmul : (algebraMap R[X] F Polynomial.X) ^ N * Polynomial.aeval x p ∈ B := by
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ h₁ h₂ => rw [map_add, mul_add]; exact B.add_mem h₁ h₂
        | monomial m a =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
            Polynomial.aeval_X, mul_left_comm]
          exact B.mul_mem (B.algebraMap_mem a) (hpow_mem m)
      refine ⟨(algebraMap R[X] F Polynomial.X) ^ N * Polynomial.aeval x p, hmul, ?_⟩
      change ((algebraMap R[X] F Polynomial.X) ^ N)⁻¹ *
        ((algebraMap R[X] F Polynomial.X) ^ N * Polynomial.aeval x p) = Polynomial.aeval x p
      rw [inv_mul_cancel_left₀ (pow_ne_zero N hX_ne)]
    have : IsNoetherian R[X] Mbig := isNoetherian_of_isNoetherianRing_of_finite R[X] Mbig
    have hfg : ((Algebra.adjoin R[X] ({x} : Set F)).toSubmodule).FG := by
      let sub : Submodule R[X] Mbig :=
        (Algebra.adjoin R[X] ({x} : Set F)).toSubmodule.comap Mbig.subtype
      have hsub_fg : sub.FG := IsNoetherian.noetherian sub
      have hmap : sub.map Mbig.subtype = (Algebra.adjoin R[X] ({x} : Set F)).toSubmodule :=
        Submodule.map_comap_eq_of_le (by rwa [Submodule.range_subtype])
      rw [← hmap]
      exact hsub_fg.map _
    have : Module.Finite R[X] (Algebra.adjoin R[X] ({x} : Set F)) :=
      Module.Finite.iff_fg.mpr hfg
    exact isIntegral_of_submodule_noetherian (Algebra.adjoin R[X] ({x} : Set F))
      (isNoetherian_of_isNoetherianRing_of_finite R[X] _) x (Algebra.self_mem_adjoin_singleton _ _)
  have hx_mem : x ∈ B := by rw [hB_eq]; exact hx_int
  have hbx : (Polynomial.X : R[X]) ^ N • (⟨x, hx_mem⟩ : B) = b := by
    apply Subtype.ext
    have h1 : (((Polynomial.X : R[X]) ^ N • (⟨x, hx_mem⟩ : B) : B) : F) =
        (algebraMap R[X] F Polynomial.X) ^ N * x := by
      simp [Algebra.smul_def, map_pow]
    rw [h1]
    exact mul_div_cancel₀ _ (pow_ne_zero N hX_ne)
  have hφx : φ (1 ⊗ₜ[R[X]] (⟨x, hx_mem⟩ : B)) = d := by
    apply hX_reg.pow N
    change (PowerSeries.X : R⟦X⟧) ^ N • φ (1 ⊗ₜ[R[X]] (⟨x, hx_mem⟩ : B)) =
      (PowerSeries.X : R⟦X⟧) ^ N • d
    rw [hd_eq, ← map_smul]
    congr 1
    rw [hX_pow_eq N, algebraMap_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul, hbx]
  refine ⟨1 ⊗ₜ[R[X]] (⟨x, hx_mem⟩ : B) + z, ?_⟩
  rw [map_add, hφx]
  dsimp only [d]
  abel

/-- Any localization of a principal ideal ring is a principal ideal ring. -/
theorem isPrincipalIdealRing_of_isLocalization {R S : Type*} [CommRing R] [IsPrincipalIdealRing R]
    (M : Submonoid R) [CommRing S] [Algebra R S] [IsLocalization M S] :
    IsPrincipalIdealRing S := by
  refine ⟨fun I ↦ ?_⟩
  obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal (I.comap (algebraMap R S))
  refine ⟨algebraMap R S a, ?_⟩
  have hmc : Ideal.map (algebraMap R S) (I.comap (algebraMap R S)) = I := by
    refine le_antisymm Ideal.map_comap_le fun x hx ↦ ?_
    obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq M x
    have hr : r ∈ I.comap (algebraMap R S) := by
      rw [Ideal.mem_comap, ← IsLocalization.mk'_spec' S r s]
      exact I.mul_mem_left _ hx
    have hmk : IsLocalization.mk' S r s =
        IsLocalization.mk' S 1 s * algebraMap R S r := by
      rw [mul_comm, ← IsLocalization.mk'_eq_mul_mk'_one]
    rw [hmk]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hr)
  rw [← hmc, ha, Ideal.map_span, Set.image_singleton]

/-- Every localization of a finite product of power-series rings `ι → k⟦X⟧` over a field `k` at a
prime ideal is a regular local ring. -/
theorem isRegularLocalRing_atPrime_pi_powerSeries {k : Type u} [Field k] {ι : Type*} [Finite ι]
    (P : Ideal (ι → k⟦X⟧)) [hP : P.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime P) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hne_one : (∑ i : ι, Pi.single (M := fun _ : ι ↦ k⟦X⟧) i 1) ∉ P := by
    have h1 : (∑ i : ι, Pi.single (M := fun _ : ι ↦ k⟦X⟧) i 1) = 1 := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [h1]
    exact fun h1P ↦ hP.ne_top (Ideal.eq_top_of_isUnit_mem P h1P isUnit_one)
  have hex : ∃ i₀ : ι, Pi.single (M := fun _ : ι ↦ k⟦X⟧) i₀ 1 ∉ P := by
    by_contra hall
    push Not at hall
    exact hne_one (P.sum_mem fun i _ ↦ hall i)
  obtain ⟨i₀, hi₀⟩ := hex
  have hother : ∀ j ≠ i₀, Pi.single (M := fun _ : ι ↦ k⟦X⟧) j 1 ∈ P := by
    intro j hj
    have hmul : Pi.single (M := fun _ : ι ↦ k⟦X⟧) j 1 *
        Pi.single (M := fun _ : ι ↦ k⟦X⟧) i₀ 1 = 0 := by
      ext m
      by_cases hm : m = j
      · subst hm; simp [hj]
      · simp [hm]
    exact (hP.mem_or_mem (hmul.symm ▸ P.zero_mem)).resolve_right hi₀
  let ev : (ι → k⟦X⟧) →+* k⟦X⟧ := Pi.evalRingHom (fun _ : ι ↦ k⟦X⟧) i₀
  let Q₀ : Ideal k⟦X⟧ := P.map ev
  have hP_eq : P = Q₀.comap ev := by
    refine le_antisymm Ideal.le_comap_map fun x hx ↦ ?_
    have hx' : ev x ∈ Q₀ := hx
    have hQ₀_mem : ∀ y ∈ Q₀, Pi.single (M := fun _ : ι ↦ k⟦X⟧) i₀ y ∈ P := by
      intro y hy
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by
        rw [Pi.single_add]; exact P.add_mem ha hb) (fun r a _ ha ↦ by
        have hsm : Pi.single (M := fun _ : ι ↦ k⟦X⟧) i₀ (r * a) =
            Pi.single (M := fun _ : ι ↦ k⟦X⟧) i₀ r *
              Pi.single (M := fun _ : ι ↦ k⟦X⟧) i₀ a := by
          ext m; by_cases hm : m = i₀ <;> simp [hm]
        simpa [smul_eq_mul, hsm] using P.mul_mem_left _ ha) hy
      rintro _ ⟨z, hz, rfl⟩
      have hsingle : Pi.single (M := fun _ : ι ↦ k⟦X⟧) i₀ (ev z) =
          z * Pi.single (M := fun _ : ι ↦ k⟦X⟧) i₀ 1 := by
        ext m; by_cases hm : m = i₀ <;> simp [hm, ev]
      rw [hsingle]
      exact P.mul_mem_right _ hz
    have hdec : x = Pi.single (M := fun _ : ι ↦ k⟦X⟧) i₀ (ev x) +
        ∑ j ∈ Finset.univ.erase i₀, x * Pi.single (M := fun _ : ι ↦ k⟦X⟧) j 1 := by
      ext m
      by_cases hm : m = i₀
      · subst hm
        simp [ev, Finset.sum_apply, Pi.single_apply]
      · rw [Pi.add_apply, Pi.single_eq_of_ne hm, zero_add, Finset.sum_apply,
          Finset.sum_eq_single m]
        · simp
        · intro j _ hjm; simp [hjm.symm]
        · intro hm'; exact (hm' (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩)).elim
    rw [hdec]
    exact P.add_mem (hQ₀_mem _ hx') (P.sum_mem fun j hj ↦
      P.mul_mem_left _ (hother j (Finset.mem_erase.mp hj).1))
  have hQ₀_prime : Q₀.IsPrime := by
    refine ⟨fun htop ↦ ?_, fun {a b} hab ↦ ?_⟩
    · apply hP.ne_top
      rw [hP_eq, htop, Ideal.comap_top]
    · have hmem : Pi.single i₀ a * Pi.single i₀ b ∈ P := by
        rw [hP_eq, Ideal.mem_comap, map_mul]
        simpa [ev] using hab
      rcases hP.mem_or_mem hmem with ha | hb
      · left; exact Ideal.mem_map_of_mem ev ha |> fun h ↦ by simpa [ev] using h
      · right; exact Ideal.mem_map_of_mem ev hb |> fun h ↦ by simpa [ev] using h
  have hle : P.primeCompl ≤ Q₀.primeCompl.comap ev := fun x hx ↦ by
    change ev x ∉ Q₀
    intro hmem
    exact hx (hP_eq.symm ▸ hmem)
  let fwd : Localization.AtPrime P →+* Localization.AtPrime Q₀ :=
    IsLocalization.map (Localization.AtPrime Q₀) ev hle
  let lift_const : k⟦X⟧ →+* Localization.AtPrime P :=
    { toFun := fun a ↦ algebraMap (ι → k⟦X⟧) (Localization.AtPrime P) (Pi.single i₀ a)
      map_one' := by
        have hu : IsUnit (algebraMap (ι → k⟦X⟧) (Localization.AtPrime P) (Pi.single i₀ 1)) :=
          IsLocalization.map_units (Localization.AtPrime P) (⟨Pi.single i₀ 1, hi₀⟩ : P.primeCompl)
        have hid : algebraMap (ι → k⟦X⟧) (Localization.AtPrime P) (Pi.single i₀ 1) *
            algebraMap (ι → k⟦X⟧) (Localization.AtPrime P) (Pi.single i₀ 1) =
            algebraMap (ι → k⟦X⟧) (Localization.AtPrime P) (Pi.single i₀ 1) := by
          rw [← map_mul]; congr 1; ext m; by_cases hm : m = i₀ <;> simp [hm]
        exact hu.mul_left_cancel (by rw [hid, mul_one])
      map_mul' := fun a b ↦ by
        rw [← map_mul]; congr 1; ext m; by_cases hm : m = i₀ <;> simp [hm]
      map_zero' := by simp
      map_add' := fun a b ↦ by rw [← map_add, Pi.single_add] }
  have hlift_unit : ∀ s : Q₀.primeCompl, IsUnit (lift_const s.1) := by
    rintro ⟨s, hs⟩
    have hmem : Pi.single i₀ s ∈ P.primeCompl := by
      change Pi.single i₀ s ∉ P
      rw [hP_eq, Ideal.mem_comap]
      simpa [ev] using hs
    exact IsLocalization.map_units (Localization.AtPrime P) (⟨Pi.single i₀ s, hmem⟩ : P.primeCompl)
  let bwd : Localization.AtPrime Q₀ →+* Localization.AtPrime P :=
    IsLocalization.lift hlift_unit
  have heq_alg : ∀ x : ι → k⟦X⟧,
      algebraMap (ι → k⟦X⟧) (Localization.AtPrime P) (Pi.single i₀ (ev x)) =
        algebraMap (ι → k⟦X⟧) (Localization.AtPrime P) x := fun x ↦ by
    have hu : IsUnit (algebraMap (ι → k⟦X⟧) (Localization.AtPrime P) (Pi.single i₀ 1)) :=
      IsLocalization.map_units (Localization.AtPrime P) (⟨Pi.single i₀ 1, hi₀⟩ : P.primeCompl)
    apply hu.mul_right_cancel
    rw [← map_mul, ← map_mul]
    congr 1
    ext m
    by_cases hm : m = i₀ <;> simp [hm, ev]
  have hfb : fwd.comp bwd = RingHom.id _ := by
    refine IsLocalization.ringHom_ext Q₀.primeCompl (RingHom.ext fun a ↦ ?_)
    change fwd (bwd (algebraMap k⟦X⟧ (Localization.AtPrime Q₀) a)) = _
    rw [IsLocalization.lift_eq]
    change fwd (algebraMap (ι → k⟦X⟧) (Localization.AtPrime P) (Pi.single i₀ a)) = _
    rw [IsLocalization.map_eq]
    simp [ev]
  have hbf : bwd.comp fwd = RingHom.id _ := by
    refine IsLocalization.ringHom_ext P.primeCompl (RingHom.ext fun x ↦ ?_)
    change bwd (fwd (algebraMap (ι → k⟦X⟧) (Localization.AtPrime P) x)) = _
    rw [IsLocalization.map_eq, IsLocalization.lift_eq]
    exact heq_alg x
  let eLoc : Localization.AtPrime P ≃+* Localization.AtPrime Q₀ :=
    { fwd with
      invFun := bwd
      left_inv := fun x ↦ RingHom.congr_fun hbf x
      right_inv := fun y ↦ RingHom.congr_fun hfb y }
  have hreg_Q₀ : IsRegularLocalRing (Localization.AtPrime Q₀) := by
    have : IsPrincipalIdealRing k⟦X⟧ := inferInstance
    have : IsPrincipalIdealRing (Localization.AtPrime Q₀) :=
      isPrincipalIdealRing_of_isLocalization Q₀.primeCompl
    infer_instance
  exact IsRegularLocalRing.of_ringEquiv eLoc.symm

/-- **Regularity descent from a formal power-series completion**: if `k` is a field, `A` is a
`k[X]`-algebra whose formal completion `k⟦X⟧ ⊗[k[X]] A` is isomorphic as a `k⟦X⟧`-algebra to a
finite product `ι → k⟦X⟧`, then `Localization.AtPrime 𝔮` is a regular local ring for every prime
ideal `𝔮` of `A` containing `algebraMap k[X] A X`. -/
theorem isRegularLocalRing_of_powerSeries_tensor {k A : Type u} [Field k] [CommRing A]
    [Algebra k[X] A] [Algebra k A] [IsScalarTower k k[X] A]
    {ι : Type*} [Finite ι] [Algebra k⟦X⟧ (ι → k⟦X⟧)]
    (e : k⟦X⟧ ⊗[k[X]] A ≃ₐ[k⟦X⟧] (ι → k⟦X⟧))
    (𝔮 : Ideal A) [𝔮.IsPrime] (hX : algebraMap k[X] A Polynomial.X ∈ 𝔮) :
    IsRegularLocalRing (Localization.AtPrime 𝔮) := by
  have hflat_ps : Module.Flat k[X] k⟦X⟧ := by
    have : Module.IsTorsionFree k[X] k⟦X⟧ := by
      refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun p s hps ↦ ?_
      have hmul : (p : k⟦X⟧) * s = 0 := by
        simpa [Algebra.smul_def] using hps
      rcases mul_eq_zero.mp hmul with hp | hs
      · left
        ext n
        have hc := congrArg (PowerSeries.coeff n) hp
        simpa [Polynomial.coeff_coe] using hc
      · right; exact hs
    exact Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr
      (Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance)
  let ψ : A →+* (ι → k⟦X⟧) :=
    e.toRingHom.comp (Algebra.TensorProduct.includeRight (R := k[X]) (A := k⟦X⟧) (B := A)).toRingHom
  let _ : Algebra A (ι → k⟦X⟧) := ψ.toAlgebra
  have hflat_A : Module.Flat A (ι → k⟦X⟧) := by
    have : Module.Flat A (A ⊗[k[X]] k⟦X⟧) := inferInstance
    let eSwap := Algebra.TensorProduct.comm k[X] A k⟦X⟧
    let eComp : (A ⊗[k[X]] k⟦X⟧) ≃+* (ι → k⟦X⟧) := eSwap.toRingEquiv.trans e.toRingEquiv
    let eA : (A ⊗[k[X]] k⟦X⟧) ≃ₗ[A] (ι → k⟦X⟧) :=
      { eComp.toAddEquiv with
        map_smul' := fun a x ↦ by
          change e (eSwap (a • x)) = ψ a * e (eSwap x)
          have hsm : a • x = (a ⊗ₜ[k[X]] (1 : k⟦X⟧)) * x := by
            rw [Algebra.smul_def]
            rfl
          rw [hsm, map_mul, map_mul]
          rfl }
    exact Module.Flat.of_linearEquiv eA.symm
  -- Construct a prime ideal `P` of `ι → k⟦X⟧` lying over `𝔮` using `X ∈ 𝔮`
  let qk : k →+* A ⧸ 𝔮 := (Ideal.Quotient.mk 𝔮).comp (algebraMap k A)
  let ev0 : k⟦X⟧ →+* A ⧸ 𝔮 := qk.comp PowerSeries.constantCoeff
  have hev0_poly : ∀ p : k[X], ev0 (algebraMap k[X] k⟦X⟧ p) =
      Ideal.Quotient.mk 𝔮 (algebraMap k[X] A p) := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | monomial n c =>
      cases n with
      | zero =>
        rw [Polynomial.monomial_zero_left]
        have hC : algebraMap k[X] k⟦X⟧ (Polynomial.C c) = PowerSeries.C c := Polynomial.coe_C c
        rw [hC]
        change qk (PowerSeries.constantCoeff (PowerSeries.C c)) =
          Ideal.Quotient.mk 𝔮 (algebraMap k[X] A (Polynomial.C c))
        rw [PowerSeries.constantCoeff_C]
        change Ideal.Quotient.mk 𝔮 (algebraMap k A c) =
          Ideal.Quotient.mk 𝔮 (algebraMap k[X] A (algebraMap k k[X] c))
        rw [← IsScalarTower.algebraMap_apply k k[X] A]
      | succ m =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, map_mul,
          map_pow, map_mul, map_pow]
        have hX0 : Ideal.Quotient.mk 𝔮 (algebraMap k[X] A Polynomial.X) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr hX
        have hpsX : ev0 (algebraMap k[X] k⟦X⟧ Polynomial.X) = 0 := by
          rw [show algebraMap k[X] k⟦X⟧ Polynomial.X = PowerSeries.X from Polynomial.coe_X]
          simp [ev0]
        rw [hpsX, hX0, zero_pow (Nat.succ_ne_zero m), mul_zero, mul_zero]
  let ev0Alg : k⟦X⟧ →ₐ[k[X]] A ⧸ 𝔮 :=
    { toRingHom := ev0
      commutes' := fun p ↦ hev0_poly p }
  let mkAlg : A →ₐ[k[X]] A ⧸ 𝔮 := Ideal.Quotient.mkₐ k[X] 𝔮
  let π : k⟦X⟧ ⊗[k[X]] A →ₐ[k[X]] A ⧸ 𝔮 :=
    Algebra.TensorProduct.lift ev0Alg mkAlg (fun _ _ ↦ Commute.all _ _)
  let P : Ideal (ι → k⟦X⟧) := RingHom.ker (π.toRingHom.comp e.symm.toRingHom)
  have hP_prime : P.IsPrime := RingHom.ker_isPrime _
  have hP_over : P.LiesOver 𝔮 := by
    refine ⟨?_⟩
    ext a
    change a ∈ 𝔮 ↔ π (e.symm (ψ a)) = 0
    have h1 : e.symm (ψ a) = 1 ⊗ₜ[k[X]] a := e.symm_apply_apply _
    rw [h1]
    change a ∈ 𝔮 ↔ Algebra.TensorProduct.lift ev0Alg mkAlg (fun _ _ ↦ Commute.all _ _)
      (1 ⊗ₜ[k[X]] a) = 0
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.symm
  let _ : Algebra (Localization.AtPrime 𝔮) (Localization.AtPrime P) :=
    Localization.AtPrime.algebraOfLiesOver 𝔮 P
  have : IsRegularLocalRing (Localization.AtPrime P) :=
    isRegularLocalRing_atPrime_pi_powerSeries P
  exact TauCeti.IsRegularLocalRing.of_flat_of_isLocalHom (S := Localization.AtPrime P)

end FormalCompletion

/-! ### 3. The Integral Ring at Infinity `Y1InfRing` and Cyclotomic Base Change -/

section RingAtInfinity

private theorem transcendental_ratFunc_inv_X (K : Type) [Field K] :
    Transcendental K (RatFunc.X : RatFunc K)⁻¹ := by
  have hX_ne : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  let _ : Invertible (RatFunc.X : RatFunc K)⁻¹ := invertibleOfNonzero (inv_ne_zero hX_ne)
  rw [transcendental_iff]
  intro P hP
  by_contra hP_ne
  have h0 : Polynomial.aeval (RatFunc.X : RatFunc K) P.reverse = 0 := by
    have hrev := Polynomial.eval₂_reverse_eq_zero_iff (algebraMap K (RatFunc K))
      (RatFunc.X : RatFunc K)⁻¹ P
    have hinv : (⅟ (RatFunc.X : RatFunc K)⁻¹) = RatFunc.X := by
      rw [invOf_eq_inv, inv_inv]
    rw [Polynomial.aeval_def, ← hinv]
    exact hrev.mpr (by simpa [Polynomial.aeval_def] using hP)
  have hrev_zero : P.reverse = 0 :=
    (transcendental_iff.mp (RatFunc.transcendental_X (K := K))) P.reverse h0
  have hcoeff : P.reverse.coeff 0 = P.leadingCoeff := Polynomial.coeff_zero_reverse P
  rw [hrev_zero, Polynomial.coeff_zero] at hcoeff
  exact Polynomial.leadingCoeff_ne_zero.mpr hP_ne hcoeff.symm

private theorem ratFuncInvPoly_injective (K : Type) [Field K] :
    Function.Injective (Polynomial.aeval (RatFunc.X : RatFunc K)⁻¹ : K[X] →ₐ[K] RatFunc K) :=
  fun p q hpq ↦ by
    have h0 : Polynomial.aeval (RatFunc.X : RatFunc K)⁻¹ (p - q) = 0 := by
      rw [map_sub, hpq, sub_self]
    exact sub_eq_zero.mp ((transcendental_iff.mp (transcendental_ratFunc_inv_X K)) (p - q) h0)

private noncomputable def ratFuncInvHom (K : Type) [Field K] : RatFunc K →ₐ[K] RatFunc K :=
  IsFractionRing.liftAlgHom (K := RatFunc K)
    (g := (Polynomial.aeval (RatFunc.X : RatFunc K)⁻¹ : K[X] →ₐ[K] RatFunc K))
    (ratFuncInvPoly_injective K)

private theorem ratFuncInvHom_X (K : Type) [Field K] :
    ratFuncInvHom K RatFunc.X = (RatFunc.X : RatFunc K)⁻¹ := by
  conv_lhs => rw [← RatFunc.algebraMap_X]
  change IsFractionRing.lift (ratFuncInvPoly_injective K)
    (algebraMap K[X] (RatFunc K) Polynomial.X) = _
  rw [IsFractionRing.lift_algebraMap]
  simp

/-- The `K`-algebra involution `X ↦ X⁻¹` of the rational function field `RatFunc K`. -/
noncomputable def ratFuncInvEquiv (K : Type) [Field K] : RatFunc K ≃ₐ[K] RatFunc K :=
  let f := ratFuncInvHom K
  have hff : f.comp f = AlgHom.id K (RatFunc K) := by
    have hpoly : ∀ p : K[X], (f.comp f) (algebraMap K[X] (RatFunc K) p) =
        (AlgHom.id K (RatFunc K)) (algebraMap K[X] (RatFunc K) p) := fun p ↦ by
      have h1 : (f.comp f).comp (IsScalarTower.toAlgHom K K[X] (RatFunc K)) =
          IsScalarTower.toAlgHom K K[X] (RatFunc K) := by
        ext
        simp [f, ratFuncInvHom_X]
      exact AlgHom.congr_fun h1 p
    exact AlgHom.toRingHom_injective (IsLocalization.ringHom_ext (nonZeroDivisors K[X])
      (RingHom.ext hpoly))
  AlgEquiv.ofAlgHom f f hff hff

@[simp]
theorem ratFuncInvEquiv_X (K : Type) [Field K] :
    ratFuncInvEquiv K RatFunc.X = (RatFunc.X : RatFunc K)⁻¹ :=
  ratFuncInvHom_X K

/-- The `ℚ`-algebra embedding `RatFunc ℚ →ₐ[ℚ] Y1FunctionField ℚ L` sending `X ↦ j⁻¹`. -/
noncomputable def y1InvJRatFuncHom {K : Type} [Field K] (φℂ : K →+* ℂ)
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φℂ L h4
    RatFunc K →ₐ[K] Y1FunctionField K L :=
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φℂ L h4
  (y1JRatFuncHom φℂ L h4).comp (ratFuncInvEquiv K).toAlgHom

theorem y1InvJRatFuncHom_X {K : Type} [Field K] (φℂ : K →+* ℂ)
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φℂ L h4
    y1InvJRatFuncHom φℂ L h4 RatFunc.X =
      (algebraMap (Y1CoordRing K L) (Y1FunctionField K L) (y1JInvariant K L))⁻¹ := by
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φℂ L h4
  change y1JRatFuncHom φℂ L h4 (ratFuncInvEquiv K RatFunc.X) = _
  rw [ratFuncInvEquiv_X, map_inv₀, y1JRatFuncHom_X]

/-- The ring homomorphism underlying `y1InvJRatFuncHom` (polymorphic in `K` to avoid rational
algebra diamonds). -/
private noncomputable def y1InvJRatFuncRingHom {K : Type} [Field K] (φℂ : K →+* ℂ)
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φℂ L h4
    RatFunc K →+* Y1FunctionField K L :=
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φℂ L h4
  (y1InvJRatFuncHom φℂ L h4).toRingHom

private theorem y1InvJRatFuncRingHom_commutes {K : Type} [Field K] (φℂ : K →+* ℂ)
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (c : K) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φℂ L h4
    y1InvJRatFuncRingHom φℂ L h4 (algebraMap K[X] (RatFunc K) (Polynomial.C c)) =
      algebraMap K (Y1FunctionField K L) c := by
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φℂ L h4
  change y1InvJRatFuncHom φℂ L h4 (algebraMap K[X] (RatFunc K) (algebraMap K K[X] c)) = _
  rw [← IsScalarTower.algebraMap_apply K K[X] (RatFunc K)]
  exact (y1InvJRatFuncHom φℂ L h4).commutes c

private theorem finiteDimensional_y1FunctionField_invRatFunc {K : Type} [Field K] (φℂ : K →+* ℂ)
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φℂ L h4
    let _ : Algebra (RatFunc K) (Y1FunctionField K L) := (y1InvJRatFuncRingHom φℂ L h4).toAlgebra
    FiniteDimensional (RatFunc K) (Y1FunctionField K L) := by
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φℂ L h4
  have hfd_j := finiteDimensional_y1FunctionField_ratFunc φℂ L h4
  let _ : Algebra (RatFunc K) (Y1FunctionField K L) := (y1JRatFuncHom φℂ L h4).toAlgebra
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := RatFunc K) (M := Y1FunctionField K L)
  have hspan : ∀ z : Y1FunctionField K L, ∃ c : Fin n → RatFunc K,
      ∑ i, (y1JRatFuncHom φℂ L h4) (c i) * b i = z := fun z ↦ by
    have hz : z ∈ Submodule.span (RatFunc K) (Set.range b) := hb.symm ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hz
    obtain ⟨c, rfl⟩ := hz
    exact ⟨c, rfl⟩
  let _ : Algebra (RatFunc K) (Y1FunctionField K L) := (y1InvJRatFuncRingHom φℂ L h4).toAlgebra
  let f : (Fin n → RatFunc K) →ₗ[RatFunc K] Y1FunctionField K L :=
    { toFun := fun g ↦ ∑ i, y1InvJRatFuncRingHom φℂ L h4 (g i) * b i
      map_add' := fun _ _ ↦ by simp [map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r g ↦ by
        change ∑ i, y1InvJRatFuncRingHom φℂ L h4 (r * g i) * b i =
          y1InvJRatFuncRingHom φℂ L h4 r * ∑ i, y1InvJRatFuncRingHom φℂ L h4 (g i) * b i
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, mul_assoc] }
  refine Module.Finite.of_surjective f fun z ↦ ?_
  obtain ⟨c, rfl⟩ := hspan z
  refine ⟨fun i ↦ (ratFuncInvEquiv K).symm (c i), ?_⟩
  change ∑ i, (y1JRatFuncHom φℂ L h4) ((ratFuncInvEquiv K) ((ratFuncInvEquiv K).symm (c i))) *
    b i = ∑ i, (y1JRatFuncHom φℂ L h4) (c i) * b i
  simp

/-- The polynomial ring embedding `R[X] →+* Y1FunctionField ℚ L` sending `X ↦ j⁻¹` over
`R := Localization.Away (L : ℤ)`. -/
noncomputable def y1InvJPolyHom (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing ℚ L) :=
      isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
    (Localization.Away (L : ℤ))[X] →+* Y1FunctionField ℚ L :=
  let _ : IsDomain (Y1CoordRing ℚ L) :=
    isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
  let R := Localization.Away (L : ℤ)
  let awayToQ : R →+* ℚ := IsLocalization.Away.lift (L : ℤ) (g := Int.castRingHom ℚ)
    (by simpa using (Nat.cast_ne_zero (R := ℚ).mpr (NeZero.ne L)).isUnit)
  Polynomial.eval₂RingHom ((algebraMap ℚ (Y1FunctionField ℚ L)).comp awayToQ)
    (y1InvJRatFuncRingHom (algebraMap ℚ ℂ) L h4 RatFunc.X)

@[simp]
theorem y1InvJPolyHom_C (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (r : Localization.Away (L : ℤ)) :
    let _ : IsDomain (Y1CoordRing ℚ L) :=
      isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
    y1InvJPolyHom L h4 (Polynomial.C r) =
      algebraMap ℚ (Y1FunctionField ℚ L) (localizationAwayIntToRat L r) := by
  let _ : IsDomain (Y1CoordRing ℚ L) :=
    isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
  simp only [y1InvJPolyHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply]
  congr 1
  exact RingHom.congr_fun
    (IsLocalization.ringHom_ext (Submonoid.powers (L : ℤ))
      (RingHom.ext fun n ↦ by simp only [eq_intCast])) r

@[simp]
theorem y1InvJPolyHom_X (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing ℚ L) :=
      isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
    y1InvJPolyHom L h4 Polynomial.X =
      (algebraMap (Y1CoordRing ℚ L) (Y1FunctionField ℚ L) (y1JInvariant ℚ L))⁻¹ := by
  let _ : IsDomain (Y1CoordRing ℚ L) :=
    isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
  simp only [y1InvJPolyHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  exact y1InvJRatFuncHom_X (algebraMap ℚ ℂ) L h4

/-- The polynomial ring embedding `D[X] →+* Y1FunctionField (CycloField L) L` sending `X ↦ j⁻¹`
over `D := CycloBase L`. -/
noncomputable def y1InvJPolyHomCyclo (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
    (CycloBase L)[X] →+* Y1FunctionField (CycloField L) L :=
  let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
    isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
  Polynomial.eval₂RingHom ((algebraMap (CycloField L) (Y1FunctionField (CycloField L) L)).comp
    (algebraMap (CycloBase L) (CycloField L)))
    (y1InvJRatFuncRingHom (cycloFieldToComplex L) L h4 RatFunc.X)

@[simp]
theorem y1InvJPolyHomCyclo_C (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (u : CycloBase L) :
    let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
    y1InvJPolyHomCyclo L h4 (Polynomial.C u) =
      algebraMap (CycloField L) (Y1FunctionField (CycloField L) L)
        (algebraMap (CycloBase L) (CycloField L) u) := by
  let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
    isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
  simp only [y1InvJPolyHomCyclo, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
    RingHom.comp_apply]

@[simp]
theorem y1InvJPolyHomCyclo_X (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
    y1InvJPolyHomCyclo L h4 Polynomial.X =
      (algebraMap (Y1CoordRing (CycloField L) L) (Y1FunctionField (CycloField L) L)
        (y1JInvariant (CycloField L) L))⁻¹ := by
  let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
    isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
  simp only [y1InvJPolyHomCyclo, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  exact y1InvJRatFuncHom_X (cycloFieldToComplex L) L h4

/-- The coordinate ring at infinity `B_∞ := integralClosure R[t] (Y1FunctionField ℚ L)`
(`R := Localization.Away (L : ℤ)`, `t = j⁻¹`). -/
@[expose]
noncomputable def Y1InfRing (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing ℚ L) :=
      isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
    let _ : Algebra (Localization.Away (L : ℤ))[X] (Y1FunctionField ℚ L) :=
      (y1InvJPolyHom L h4).toAlgebra
    Subalgebra (Localization.Away (L : ℤ))[X] (Y1FunctionField ℚ L) :=
  let _ : IsDomain (Y1CoordRing ℚ L) :=
    isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
  let _ : Algebra (Localization.Away (L : ℤ))[X] (Y1FunctionField ℚ L) :=
    (y1InvJPolyHom L h4).toAlgebra
  integralClosure (Localization.Away (L : ℤ))[X] (Y1FunctionField ℚ L)

/-- The cyclotomic coordinate ring at infinity `integralClosure D[t] (Y1FunctionField K₀ L)`
(`D := CycloBase L`, `K₀ := CycloField L`, `t = j⁻¹`). -/
@[expose]
noncomputable def Y1InfRingCyclo (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
    let _ : Algebra (CycloBase L)[X] (Y1FunctionField (CycloField L) L) :=
      (y1InvJPolyHomCyclo L h4).toAlgebra
    Subalgebra (CycloBase L)[X] (Y1FunctionField (CycloField L) L) :=
  let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
    isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
  let _ : Algebra (CycloBase L)[X] (Y1FunctionField (CycloField L) L) :=
    (y1InvJPolyHomCyclo L h4).toAlgebra
  integralClosure (CycloBase L)[X] (Y1FunctionField (CycloField L) L)

/-- For any domain `A` with fraction field `K`, `RatFunc K` is a fraction field of `A[X]`. -/
theorem isFractionRing_polynomial_ratFunc {A K : Type} [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] :
    let _ : Algebra A[X] (RatFunc K) :=
      ((algebraMap K[X] (RatFunc K)).comp (Polynomial.mapRingHom (algebraMap A K))).toAlgebra
    IsFractionRing A[X] (RatFunc K) := by
  classical
  let φ : A[X] →+* RatFunc K :=
    (algebraMap K[X] (RatFunc K)).comp (Polynomial.mapRingHom (algebraMap A K))
  let _ : Algebra A[X] (RatFunc K) := φ.toAlgebra
  have hφ_inj : Function.Injective φ :=
    (IsFractionRing.injective K[X] (RatFunc K)).comp
      (Polynomial.map_injective _ (IsFractionRing.injective A K))
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨p, hp⟩
    have hp0 : p ≠ 0 := nonZeroDivisors.ne_zero hp
    exact (show φ p ≠ 0 from fun h ↦ hp0 (hφ_inj (h.trans (map_zero _).symm))).isUnit
  · intro z
    obtain ⟨num, den, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors K[X]) z
    have hclr : ∀ g : K[X], ∃ (d : nonZeroDivisors A) (gA : A[X]),
        gA.map (algebraMap A K) = Polynomial.C (algebraMap A K d) * g := by
      intro g
      obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A)
        (g.support.image g.coeff)
      refine ⟨d, ⟨Finsupp.onFinset g.support (fun i ↦
        if hi : i ∈ g.support then (hd (g.coeff i) (Finset.mem_image_of_mem _ hi)).choose
        else 0) (fun i hi ↦ by
          by_contra hns
          simp [hns] at hi)⟩, ?_⟩
      ext i
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
      change algebraMap A K (if hi : i ∈ g.support then _ else 0) = _
      split_ifs with hi
      · simpa [Algebra.smul_def] using (hd (g.coeff i) (Finset.mem_image_of_mem _ hi)).choose_spec
      · rw [map_zero, Polynomial.notMem_support_iff.mp hi, mul_zero]
    obtain ⟨d₁, numA, hnumA⟩ := hclr num
    obtain ⟨d₂, denA, hdenA⟩ := hclr den.1
    have hd1 : (d₁ : A) ≠ 0 := nonZeroDivisors.ne_zero d₁.2
    have hd2 : (d₂ : A) ≠ 0 := nonZeroDivisors.ne_zero d₂.2
    have hden0 : (den : K[X]) ≠ 0 := nonZeroDivisors.ne_zero den.2
    have hdenA0 : denA ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.map_zero] at hdenA
      have hc0 : Polynomial.C (algebraMap A K d₂) ≠ 0 := by
        rw [Ne, Polynomial.C_eq_zero]
        exact fun h ↦ hd2 (IsFractionRing.injective A K (h.trans (map_zero _).symm))
      exact mul_ne_zero hc0 hden0 hdenA.symm
    have hmul_den_ne : Polynomial.C (d₁ : A) * denA ≠ 0 :=
      mul_ne_zero (by simp [Polynomial.C_eq_zero, hd1]) hdenA0
    refine ⟨(Polynomial.C (d₂ : A) * numA,
      ⟨Polynomial.C (d₁ : A) * denA, mem_nonZeroDivisors_of_ne_zero hmul_den_ne⟩), ?_⟩
    change IsLocalization.mk' (RatFunc K) num den * φ (Polynomial.C (d₁ : A) * denA) =
      φ (Polynomial.C (d₂ : A) * numA)
    have hmap1 : (Polynomial.C (d₁ : A) * denA).map (algebraMap A K) =
        Polynomial.C (algebraMap A K d₁) * (Polynomial.C (algebraMap A K d₂) * den.1) := by
      rw [Polynomial.map_mul, Polynomial.map_C, hdenA]
    have hmap2 : (Polynomial.C (d₂ : A) * numA).map (algebraMap A K) =
        Polynomial.C (algebraMap A K d₂) * (Polynomial.C (algebraMap A K d₁) * num) := by
      rw [Polynomial.map_mul, Polynomial.map_C, hnumA]
    change IsLocalization.mk' (RatFunc K) num den *
        algebraMap K[X] (RatFunc K) ((Polynomial.C (d₁ : A) * denA).map (algebraMap A K)) =
      algebraMap K[X] (RatFunc K) ((Polynomial.C (d₂ : A) * numA).map (algebraMap A K))
    rw [hmap1, hmap2, map_mul, map_mul, map_mul, map_mul]
    have hspec : IsLocalization.mk' (RatFunc K) num den * algebraMap K[X] (RatFunc K) den.1 =
        algebraMap K[X] (RatFunc K) num := by
      rw [mul_comm]
      exact IsLocalization.mk'_spec' (RatFunc K) num den
    calc IsLocalization.mk' (RatFunc K) num den *
          (algebraMap K[X] (RatFunc K) (Polynomial.C (algebraMap A K d₁)) *
            (algebraMap K[X] (RatFunc K) (Polynomial.C (algebraMap A K d₂)) *
              algebraMap K[X] (RatFunc K) den.1))
        = algebraMap K[X] (RatFunc K) (Polynomial.C (algebraMap A K d₂)) *
            (algebraMap K[X] (RatFunc K) (Polynomial.C (algebraMap A K d₁)) *
              (IsLocalization.mk' (RatFunc K) num den *
                algebraMap K[X] (RatFunc K) den.1)) := by ring
      _ = _ := by rw [hspec]
  · intro x y hxy
    exact ⟨1, by simp [hφ_inj hxy]⟩

private theorem isDomain_localizationAway_nat (L : ℕ) [NeZero L] :
    IsDomain (Localization.Away (L : ℤ)) :=
  IsLocalization.isDomain_localization (M := Submonoid.powers (L : ℤ)) <| by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (by exact_mod_cast NeZero.ne L))

private theorem awayToRat_injective (L : ℕ) [NeZero L] :
    Function.Injective (IsLocalization.Away.lift (S := Localization.Away (L : ℤ)) (L : ℤ)
      (g := Int.castRingHom ℚ)
      (by simpa using (Nat.cast_ne_zero (R := ℚ).mpr (NeZero.ne L)).isUnit)) := by
  let R := Localization.Away (L : ℤ)
  have _ : IsDomain R := isDomain_localizationAway_nat L
  let awayToQ : R →+* ℚ := IsLocalization.Away.lift (L : ℤ) (g := Int.castRingHom ℚ)
    (by simpa using (Nat.cast_ne_zero (R := ℚ).mpr (NeZero.ne L)).isUnit)
  intro x y hxy
  obtain ⟨a₁, s₁, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (L : ℤ)) x
  obtain ⟨a₂, s₂, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (L : ℤ)) y
  obtain ⟨n₁, hn₁⟩ := s₁.2
  obtain ⟨n₂, hn₂⟩ := s₂.2
  have hs1 : (s₁ : ℤ) = (L : ℤ) ^ n₁ := hn₁.symm
  have hs2 : (s₂ : ℤ) = (L : ℤ) ^ n₂ := hn₂.symm
  have hL0 : ((L : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by exact_mod_cast NeZero.ne L)
  have h1 : awayToQ (IsLocalization.mk' R a₁ s₁) = (a₁ : ℚ) / ((L : ℤ) : ℚ) ^ n₁ := by
    rw [eq_div_iff (pow_ne_zero n₁ hL0)]
    have hs := congrArg awayToQ (IsLocalization.mk'_spec' R a₁ s₁)
    rw [hs1] at hs
    simpa [awayToQ, mul_comm] using hs
  have h2 : awayToQ (IsLocalization.mk' R a₂ s₂) = (a₂ : ℚ) / ((L : ℤ) : ℚ) ^ n₂ := by
    rw [eq_div_iff (pow_ne_zero n₂ hL0)]
    have hs := congrArg awayToQ (IsLocalization.mk'_spec' R a₂ s₂)
    rw [hs2] at hs
    simpa [awayToQ, mul_comm] using hs
  rw [h1, h2, div_eq_div_iff (pow_ne_zero n₁ hL0) (pow_ne_zero n₂ hL0)] at hxy
  have hint : (s₂ : ℤ) * a₁ = (s₁ : ℤ) * a₂ := by
    rw [mul_comm, mul_comm (s₁ : ℤ), hs1, hs2]
    exact_mod_cast hxy
  rw [IsLocalization.mk'_eq_iff_eq]
  exact congrArg (algebraMap ℤ R) hint

/-- `Y1InfRing L h4` is a finite module over `(Localization.Away (L : ℤ))[X]`. -/
theorem moduleFinite_y1InfRing (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing ℚ L) :=
      isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
    let _ : Algebra (Localization.Away (L : ℤ))[X] (Y1FunctionField ℚ L) :=
      (y1InvJPolyHom L h4).toAlgebra
    Module.Finite (Localization.Away (L : ℤ))[X] (Y1InfRing L h4) := by
  let _ : IsDomain (Y1CoordRing ℚ L) :=
    isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
  let R := Localization.Away (L : ℤ)
  have _ : IsDomain R := isDomain_localizationAway_nat L
  let awayToQ : R →+* ℚ := IsLocalization.Away.lift (L : ℤ) (g := Int.castRingHom ℚ)
    (by simpa using (Nat.cast_ne_zero (R := ℚ).mpr (NeZero.ne L)).isUnit)
  have hinj : Function.Injective awayToQ := awayToRat_injective L
  let _ : Algebra R ℚ := awayToQ.toAlgebra
  have hfracR : IsFractionRing R ℚ := by
    refine ⟨?_, ?_, fun hxy ↦ ⟨1, by simp [hinj hxy]⟩⟩
    · rintro ⟨r, hr⟩
      have hr0 : r ≠ 0 := nonZeroDivisors.ne_zero hr
      exact (show awayToQ r ≠ 0 from fun h ↦ hr0 (hinj (h.trans (map_zero _).symm))).isUnit
    · intro q
      refine ⟨(algebraMap ℤ R q.num, ⟨algebraMap ℤ R q.den,
        mem_nonZeroDivisors_of_ne_zero (by
          intro h0
          have hq := congrArg awayToQ h0
          simp only [awayToQ, IsLocalization.Away.lift_eq, Int.coe_castRingHom, map_zero,
            Int.cast_natCast, Nat.cast_eq_zero] at hq
          exact q.den_nz hq)⟩), ?_⟩
      change q * awayToQ (algebraMap ℤ R q.den) = awayToQ (algebraMap ℤ R q.num)
      simp only [awayToQ, IsLocalization.Away.lift_eq, Int.coe_castRingHom, Int.cast_natCast]
      exact Rat.mul_den_eq_num q
  let _ : Algebra R[X] (RatFunc ℚ) :=
    ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom awayToQ)).toAlgebra
  have _ : IsFractionRing R[X] (RatFunc ℚ) := isFractionRing_polynomial_ratFunc (A := R) (K := ℚ)
  let fInv : RatFunc ℚ →+* Y1FunctionField ℚ L :=
    y1InvJRatFuncRingHom (algebraMap ℚ ℂ) L h4
  let _ : Algebra (RatFunc ℚ) (Y1FunctionField ℚ L) := fInv.toAlgebra
  let _ : Algebra R[X] (Y1FunctionField ℚ L) := (y1InvJPolyHom L h4).toAlgebra
  have _ : IsScalarTower R[X] (RatFunc ℚ) (Y1FunctionField ℚ L) := by
    refine IsScalarTower.of_algebraMap_eq fun p ↦ ?_
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      change y1InvJPolyHom L h4 (p₁ + p₂) =
        fInv (algebraMap ℚ[X] (RatFunc ℚ) ((p₁ + p₂).map awayToQ))
      rw [Polynomial.map_add, (y1InvJPolyHom L h4).map_add,
        (algebraMap ℚ[X] (RatFunc ℚ)).map_add, fInv.map_add]
      exact congrArg₂ (· + ·) h₁ h₂
    | monomial n r =>
      change y1InvJPolyHom L h4 (Polynomial.monomial n r) =
        fInv (algebraMap ℚ[X] (RatFunc ℚ) ((Polynomial.monomial n r).map awayToQ))
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, (y1InvJPolyHom L h4).map_mul,
        (y1InvJPolyHom L h4).map_pow, (algebraMap ℚ[X] (RatFunc ℚ)).map_mul,
        (algebraMap ℚ[X] (RatFunc ℚ)).map_pow, fInv.map_mul, fInv.map_pow, RatFunc.algebraMap_X]
      have hC : y1InvJPolyHom L h4 (Polynomial.C r) =
          algebraMap ℚ (Y1FunctionField ℚ L) (awayToQ r) := by
        simp only [y1InvJPolyHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
          RingHom.comp_apply]
        rfl
      have hX : y1InvJPolyHom L h4 Polynomial.X = fInv RatFunc.X := by
        simp only [y1InvJPolyHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        rfl
      have hC2 : fInv (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C (awayToQ r))) =
          algebraMap ℚ (Y1FunctionField ℚ L) (awayToQ r) :=
        y1InvJRatFuncRingHom_commutes (algebraMap ℚ ℂ) L h4 (awayToQ r)
      rw [hC, hX, hC2]
  have _ : FiniteDimensional (RatFunc ℚ) (Y1FunctionField ℚ L) :=
    finiteDimensional_y1FunctionField_invRatFunc (algebraMap ℚ ℂ) L h4
  have _ : CharZero (RatFunc ℚ) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (RatFunc ℚ)).injective
  have _ : Algebra.IsSeparable (RatFunc ℚ) (Y1FunctionField ℚ L) := inferInstance
  have _ : IsPrincipalIdealRing R :=
    isPrincipalIdealRing_of_isLocalization (Submonoid.powers (L : ℤ))
  have _ : UniqueFactorizationMonoid R[X] := inferInstance
  have _ : IsIntegrallyClosed R[X] := inferInstance
  have _ : IsNoetherianRing R[X] := inferInstance
  change Module.Finite R[X] (integralClosure R[X] (Y1FunctionField ℚ L))
  exact IsIntegralClosure.finite R[X] (RatFunc ℚ) (Y1FunctionField ℚ L)
    (integralClosure R[X] (Y1FunctionField ℚ L))

/-- `Y1InfRing L h4` is flat and finitely presented over `R := Localization.Away (L : ℤ)`. -/
theorem moduleFlat_y1InfRing (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing ℚ L) :=
      isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
    let _ : Algebra (Localization.Away (L : ℤ))[X] (Y1FunctionField ℚ L) :=
      (y1InvJPolyHom L h4).toAlgebra
    let _ : Algebra (Localization.Away (L : ℤ)) (Y1InfRing L h4) :=
      ((algebraMap (Localization.Away (L : ℤ))[X] (Y1InfRing L h4)).comp
        Polynomial.C).toAlgebra
    Module.Flat (Localization.Away (L : ℤ)) (Y1InfRing L h4) ∧
      Algebra.FinitePresentation (Localization.Away (L : ℤ)) (Y1InfRing L h4) := by
  let _ : IsDomain (Y1CoordRing ℚ L) :=
    isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
  let R := Localization.Away (L : ℤ)
  have _ : IsDomain R := isDomain_localizationAway_nat L
  let awayToQ : R →+* ℚ := IsLocalization.Away.lift (L : ℤ) (g := Int.castRingHom ℚ)
    (by simpa using (Nat.cast_ne_zero (R := ℚ).mpr (NeZero.ne L)).isUnit)
  let _ : Algebra R[X] (Y1FunctionField ℚ L) := (y1InvJPolyHom L h4).toAlgebra
  let _ : Algebra R (Y1InfRing L h4) :=
    ((algebraMap R[X] (Y1InfRing L h4)).comp Polynomial.C).toAlgebra
  have _ : IsScalarTower R R[X] (Y1InfRing L h4) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsPrincipalIdealRing R :=
    isPrincipalIdealRing_of_isLocalization (Submonoid.powers (L : ℤ))
  have _ : Module.Finite R[X] (Y1InfRing L h4) := moduleFinite_y1InfRing L h4
  have _ : Algebra.FiniteType R[X] (Y1InfRing L h4) := inferInstance
  have _ : Algebra.FiniteType R (Y1InfRing L h4) := Algebra.FiniteType.trans (S := R[X])
    inferInstance inferInstance
  have _ : IsNoetherianRing R := inferInstance
  have hfp : Algebra.FinitePresentation R (Y1InfRing L h4) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have htf : Module.IsTorsionFree R (Y1InfRing L h4) := by
    refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun r b hrb ↦ ?_
    have hval : algebraMap ℚ (Y1FunctionField ℚ L) (awayToQ r) *
        (b : Y1FunctionField ℚ L) = 0 := by
      have h1 := congrArg (fun u : Y1InfRing L h4 ↦ (u : Y1FunctionField ℚ L)) hrb
      change y1InvJPolyHom L h4 (Polynomial.C r) * (b : Y1FunctionField ℚ L) = 0 at h1
      have hC : y1InvJPolyHom L h4 (Polynomial.C r) =
          algebraMap ℚ (Y1FunctionField ℚ L) (awayToQ r) := by
        simp only [y1InvJPolyHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
          RingHom.comp_apply]
        rfl
      rwa [hC] at h1
    rcases mul_eq_zero.mp hval with hr | hb
    · left
      have hrQ : awayToQ r = 0 := (algebraMap ℚ (Y1FunctionField ℚ L)).injective
        (hr.trans (map_zero _).symm)
      exact awayToRat_injective L (hrQ.trans (map_zero _).symm)
    · right
      exact Subtype.ext hb
  exact ⟨Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr
    (Submodule.isTorsionFree_iff_torsion_eq_bot.mp htf), hfp⟩

/-- `Y1FunctionField ℚ L` is a fraction ring of `Y1InfRing L h4`. -/
theorem isFractionRing_y1InfRing (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing ℚ L) :=
      isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
    let _ : Algebra (Localization.Away (L : ℤ))[X] (Y1FunctionField ℚ L) :=
      (y1InvJPolyHom L h4).toAlgebra
    IsFractionRing (Y1InfRing L h4) (Y1FunctionField ℚ L) := by
  let _ : IsDomain (Y1CoordRing ℚ L) :=
    isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
  let R := Localization.Away (L : ℤ)
  have _ : IsDomain R := isDomain_localizationAway_nat L
  let awayToQ : R →+* ℚ := IsLocalization.Away.lift (L : ℤ) (g := Int.castRingHom ℚ)
    (by simpa using (Nat.cast_ne_zero (R := ℚ).mpr (NeZero.ne L)).isUnit)
  have hinj : Function.Injective awayToQ := awayToRat_injective L
  let _ : Algebra R ℚ := awayToQ.toAlgebra
  have hfracR : IsFractionRing R ℚ := by
    refine ⟨?_, ?_, fun hxy ↦ ⟨1, by simp [hinj hxy]⟩⟩
    · rintro ⟨r, hr⟩
      have hr0 : r ≠ 0 := nonZeroDivisors.ne_zero hr
      exact (show awayToQ r ≠ 0 from fun h ↦ hr0 (hinj (h.trans (map_zero _).symm))).isUnit
    · intro q
      refine ⟨(algebraMap ℤ R q.num, ⟨algebraMap ℤ R q.den,
        mem_nonZeroDivisors_of_ne_zero (by
          intro h0
          have hq := congrArg awayToQ h0
          simp only [awayToQ, IsLocalization.Away.lift_eq, Int.coe_castRingHom, map_zero,
            Int.cast_natCast, Nat.cast_eq_zero] at hq
          exact q.den_nz hq)⟩), ?_⟩
      change q * awayToQ (algebraMap ℤ R q.den) = awayToQ (algebraMap ℤ R q.num)
      simp only [awayToQ, IsLocalization.Away.lift_eq, Int.coe_castRingHom, Int.cast_natCast]
      exact Rat.mul_den_eq_num q
  let _ : Algebra R[X] (RatFunc ℚ) :=
    ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom awayToQ)).toAlgebra
  have _ : IsFractionRing R[X] (RatFunc ℚ) := isFractionRing_polynomial_ratFunc (A := R) (K := ℚ)
  let fInv : RatFunc ℚ →+* Y1FunctionField ℚ L :=
    y1InvJRatFuncRingHom (algebraMap ℚ ℂ) L h4
  let _ : Algebra (RatFunc ℚ) (Y1FunctionField ℚ L) := fInv.toAlgebra
  let _ : Algebra R[X] (Y1FunctionField ℚ L) := (y1InvJPolyHom L h4).toAlgebra
  have _ : IsScalarTower R[X] (RatFunc ℚ) (Y1FunctionField ℚ L) := by
    refine IsScalarTower.of_algebraMap_eq fun p ↦ ?_
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      change y1InvJPolyHom L h4 (p₁ + p₂) =
        fInv (algebraMap ℚ[X] (RatFunc ℚ) ((p₁ + p₂).map awayToQ))
      rw [Polynomial.map_add, (y1InvJPolyHom L h4).map_add,
        (algebraMap ℚ[X] (RatFunc ℚ)).map_add, fInv.map_add]
      exact congrArg₂ (· + ·) h₁ h₂
    | monomial n r =>
      change y1InvJPolyHom L h4 (Polynomial.monomial n r) =
        fInv (algebraMap ℚ[X] (RatFunc ℚ) ((Polynomial.monomial n r).map awayToQ))
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, (y1InvJPolyHom L h4).map_mul,
        (y1InvJPolyHom L h4).map_pow, (algebraMap ℚ[X] (RatFunc ℚ)).map_mul,
        (algebraMap ℚ[X] (RatFunc ℚ)).map_pow, fInv.map_mul, fInv.map_pow, RatFunc.algebraMap_X]
      have hC : y1InvJPolyHom L h4 (Polynomial.C r) =
          algebraMap ℚ (Y1FunctionField ℚ L) (awayToQ r) := by
        simp only [y1InvJPolyHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
          RingHom.comp_apply]
        rfl
      have hX : y1InvJPolyHom L h4 Polynomial.X = fInv RatFunc.X := by
        simp only [y1InvJPolyHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        rfl
      have hC2 : fInv (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C (awayToQ r))) =
          algebraMap ℚ (Y1FunctionField ℚ L) (awayToQ r) :=
        y1InvJRatFuncRingHom_commutes (algebraMap ℚ ℂ) L h4 (awayToQ r)
      rw [hC, hX, hC2]
  have _ : FiniteDimensional (RatFunc ℚ) (Y1FunctionField ℚ L) :=
    finiteDimensional_y1FunctionField_invRatFunc (algebraMap ℚ ℂ) L h4
  have _ : Algebra.IsIntegral (RatFunc ℚ) (Y1FunctionField ℚ L) := Algebra.IsIntegral.of_finite _ _
  change IsFractionRing (integralClosure R[X] (Y1FunctionField ℚ L)) (Y1FunctionField ℚ L)
  exact IsIntegralClosure.isFractionRing_of_finite_extension R[X] (RatFunc ℚ) (Y1FunctionField ℚ L)
    (integralClosure R[X] (Y1FunctionField ℚ L))

end RingAtInfinity

end PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

end
