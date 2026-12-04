/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Order.QuadraticModule.RealRadical
public import PaperLib.Geometry.RealAlgebraic.AlgebraicSet
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Basic

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import PaperLib.Geometry.RealAlgebraic.Dimension
import PaperLib.Geometry.RealAlgebraic.LebesgueZero
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Projection

/-!
# Zariski Closure Dimension, Minimal Real Primes, and Empty-Interior Criteria

This module establishes the Bochnak–Coste–Roy Section 2.8 equality between the semialgebraic
dimension of a real semialgebraic set and that of its real Zariski closure
$\dim(\overline{E}^{\mathrm{Zar}}) = \dim(E)$, together with the empty-interior polynomial
annihilation criterion, realness of minimal primes over real ideals, and the Zariski-closed
properness criterion for semialgebraic subsets with dense complement. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `Ideal.isReal_of_mem_minimalPrimes`: every minimal prime over a real ideal in a commutative ring
  is itself a real ideal.
- `MvPolynomial.exists_eval_ne_zero_of_isSemialgebraic_interior_eq_empty`: every semialgebraic
  subset of `σ → ℝ` with empty Euclidean interior is annihilated by a nonzero polynomial.
- `MvPolynomial.semialgebraicDim_zariskiClosure`: for every semialgebraic set `E : Set (Fin n → ℝ)`,
  `TauCeti.semialgebraicDim (zariskiClosure ℝ E) = TauCeti.semialgebraicDim E`.
- `MvPolynomial.exists_proper_isAlgebraicSet_of_semialgebraicDim_lt`: any semialgebraic set in
  `Fin n → ℝ` of dimension `< n` is contained in a proper real algebraic set.
- `MvPolynomial.exists_proper_isAlgebraicSet_subset_of_closure_sdiff`: if `X, E : Set (Fin n → ℝ)`
  are semialgebraic with `X.Nonempty`, `E ⊆ X`, and `E ⊆ closure (X \ E)`, then `E` lies in a
  real algebraic set not containing `X`.
- `MvPolynomial.exists_proper_isAlgebraicSet_subset_of_forall_nhds`: open-neighborhood formulation
  of the wiggle criterion.
- `MvPolynomial.semialgebraicDim_zariskiClosure_circle_fin_two`: non-vacuity and non-tautology
  witness on the upper unit semicircle in `Fin 2 → ℝ`.

## References

- J. Bochnak, M. Coste, and M.-F. Roy, *Real Algebraic Geometry*, Ergebnisse der Mathematik und
  ihrer Grenzgebiete (3) **36**, Springer, Berlin, 1998, doi:10.1007/978-3-662-03718-8.
- R. Benedetti and J.-J. Risler, *Real Algebraic and Semi-Algebraic Sets*, Actualités
  Mathématiques, Hermann, Paris, 1990.
- I. R. Shafarevich, *Basic Algebraic Geometry 1*, 2nd edition, Springer, Berlin, 1994,
  doi:10.1007/978-3-642-57908-0.

## Tags

real algebraic geometry, Zariski closure, semialgebraic dimension, real ideal, minimal prime
-/

public section

open Filter Set TauCeti

namespace Ideal

/-- Every minimal prime ideal over a real ideal in a commutative ring is a real ideal. -/
theorem isReal_of_mem_minimalPrimes {R : Type*} [CommRing R] {I p : Ideal R}
    (hI : I.IsReal) (hp : p ∈ I.minimalPrimes) : p.IsReal :=
  ((isReal_iff_isRadical_and_isConvexWith_sumSq.mp hI).2).isReal_of_mem_minimalPrimes
    (AddSubmonoid.isQuadraticModule_sumSq (R := R)) hp

end Ideal

namespace MvPolynomial

section EmptyInterior

/-- If a semialgebraic set `E ⊆ σ → ℝ` has empty Euclidean interior, then there exists a nonzero
polynomial in `MvPolynomial σ ℝ` vanishing everywhere on `E`. -/
theorem exists_eval_ne_zero_of_isSemialgebraic_interior_eq_empty {σ : Type*}
    {E : Set (σ → ℝ)} (hE : IsSemialgebraic E) (hint : _root_.interior E = ∅) :
    ∃ p : MvPolynomial σ ℝ, p ≠ 0 ∧ ∀ x ∈ E, eval x p = 0 := by
  classical
  obtain ⟨m, p, Φ, rfl⟩ := hE.exists_eq_setOf_sign_eval
  let q : MvPolynomial σ ℝ := ∏ i : Fin m, if p i = 0 then (1 : MvPolynomial σ ℝ) else p i
  have hq_ne : q ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    split_ifs
    · exact one_ne_zero
    · assumption
  refine ⟨q, hq_ne, fun x hx ↦ ?_⟩
  by_contra hqx
  have hpi_ne : ∀ i : Fin m, p i ≠ 0 → eval x (p i) ≠ 0 := fun i hpi hzero ↦
    hqx (by rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hpi, hzero]))
  have hopen_i : ∀ i : Fin m, ∃ U : Set (σ → ℝ), IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, SignType.sign (eval y (p i)) = SignType.sign (eval x (p i)) := by
    intro i
    by_cases hpi : p i = 0
    · exact ⟨Set.univ, isOpen_univ, mem_univ x, fun _ _ ↦ by simp [hpi]⟩
    · have hcont : Continuous fun y : σ → ℝ ↦ eval y (p i) := continuous_eval (p i)
      rcases lt_or_gt_of_ne (hpi_ne i hpi) with hneg | hpos
      · refine ⟨{y | eval y (p i) < 0}, isOpen_lt hcont continuous_const, hneg, fun y hy ↦ ?_⟩
        rw [sign_neg hneg, sign_neg hy]
      · refine ⟨{y | 0 < eval y (p i)}, isOpen_lt continuous_const hcont, hpos, fun y hy ↦ ?_⟩
        rw [sign_pos hpos, sign_pos hy]
  choose U hUo hxU hUsign using hopen_i
  have hU_sub : (⋂ i : Fin m, U i) ⊆ {y : σ → ℝ | Φ fun i ↦ SignType.sign (eval y (p i))} := by
    intro y hy
    have hfun : (fun i ↦ SignType.sign (eval y (p i))) =
        fun i ↦ SignType.sign (eval x (p i)) :=
      _root_.funext fun i ↦ hUsign i y (mem_iInter.mp hy i)
    simpa [hfun] using hx
  have hx_int : x ∈ _root_.interior {y : σ → ℝ | Φ fun i ↦ SignType.sign (eval y (p i))} :=
    (isOpen_iInter_of_finite hUo).subset_interior_iff.mpr hU_sub (mem_iInter.mpr hxU)
  rw [hint] at hx_int
  exact hx_int

end EmptyInterior

section ZariskiDimension

/-- **Bochnak–Coste–Roy Proposition 2.8.2**: for every semialgebraic subset `E ⊆ Fin n → ℝ`,
the real Zariski closure of `E` has the same semialgebraic dimension as `E`. -/
theorem semialgebraicDim_zariskiClosure {n : ℕ} {E : Set (Fin n → ℝ)}
    (hE : IsSemialgebraic E) :
    semialgebraicDim (zariskiClosure ℝ E) = semialgebraicDim E := by
  refine le_antisymm ?_ (semialgebraicDim_mono (subset_zariskiClosure E))
  rcases E.eq_empty_or_nonempty with rfl | hEne
  · simp [zariskiClosure_empty]
  obtain ⟨k, _, hk⟩ := exists_natCast_eq_semialgebraicDim hEne
  have hZne : (zariskiClosure ℝ E).Nonempty := hEne.mono (subset_zariskiClosure E)
  obtain ⟨d, _, hd⟩ := exists_natCast_eq_semialgebraicDim hZne
  rw [hk, hd]
  by_contra hlt
  have hkd : k < d := by
    exact_mod_cast (lt_of_not_ge hlt : (k : WithBot ℕ∞) < d)
  have hZ_sa : IsSemialgebraic (zariskiClosure ℝ E) :=
    (isAlgebraicSet_zariskiClosure E).isSemialgebraic
  obtain ⟨ι, _, hintZ⟩ := hZ_sa.natCast_le_semialgebraicDim_iff.mp hd.ge
  let π : (Fin n → ℝ) → (Fin d → ℝ) := fun x ↦ x ∘ ι
  let S : Set (Fin d → ℝ) := π '' E
  have hS_sa : IsSemialgebraic S := hE.image_comp ι
  have hS_dim_lt : semialgebraicDim S < (d : WithBot ℕ∞) := by
    calc semialgebraicDim S ≤ semialgebraicDim E := hE.semialgebraicDim_image_comp_le ι
      _ = k := hk
      _ < d := by exact_mod_cast hkd
  have hintS : _root_.interior S = ∅ := by
    by_contra hne
    have hdim_eq := hS_sa.semialgebraicDim_eq_natCast_iff_interior_nonempty.mpr
      (nonempty_iff_ne_empty.mpr hne)
    exact hS_dim_lt.ne hdim_eq
  obtain ⟨q, hq_ne, hq_van⟩ :=
    exists_eval_ne_zero_of_isSemialgebraic_interior_eq_empty hS_sa hintS
  let P : MvPolynomial (Fin n) ℝ := rename ι q
  have hP_mem : P ∈ vanishingIdeal ℝ E := fun x hx ↦ by
    simpa [aeval_def, P, eval_rename] using hq_van (π x) ⟨x, hx, rfl⟩
  have hZ_sub : π '' zariskiClosure ℝ E ⊆ {y : Fin d → ℝ | eval y q = 0} := by
    rintro _ ⟨x, hx, rfl⟩
    have hx0 : x ∈ zeroLocus ℝ (vanishingIdeal ℝ E) := by
      simpa [zariskiClosure_apply] using hx
    simpa [P, eval_rename, aeval_def] using hx0 P hP_mem
  have hq_nz : ∃ y : Fin d → ℝ, eval y q ≠ 0 := by
    by_contra h
    push Not at h
    exact hq_ne (MvPolynomial.funext fun y ↦ by simpa using h y)
  obtain ⟨y, hy⟩ := nonempty_sdiff_setOf_eval_eq_zero isOpen_interior hintZ hq_nz
  exact hy.2 (hZ_sub (interior_subset hy.1))

/-- Any semialgebraic subset of `Fin n → ℝ` of semialgebraic dimension strictly less than `n` is
contained in a proper real algebraic set. -/
theorem exists_proper_isAlgebraicSet_of_semialgebraicDim_lt {n : ℕ} {E : Set (Fin n → ℝ)}
    (hE : IsSemialgebraic E) (hdim : semialgebraicDim E < (n : WithBot ℕ∞)) :
    ∃ Z : Set (Fin n → ℝ), IsAlgebraicSet ℝ Z ∧ E ⊆ Z ∧ Z ≠ Set.univ := by
  refine ⟨zariskiClosure ℝ E, isAlgebraicSet_zariskiClosure E, subset_zariskiClosure E, ?_⟩
  intro huniv
  have h1 : semialgebraicDim (zariskiClosure ℝ E) = n := huniv ▸ semialgebraicDim_univ
  rw [semialgebraicDim_zariskiClosure hE] at h1
  exact hdim.ne h1

private theorem real_minimal_prime_disjoint_open_locus {n : ℕ}
    {I P : Ideal (MvPolynomial (Fin n) ℝ)} (hP : P ∈ I.minimalPrimes) :
    ∃ q : MvPolynomial (Fin n) ℝ, q ∉ P ∧
      ∀ Q ∈ I.minimalPrimes, Q ≠ P → q ∈ Q := by
  classical
  have hfin : I.minimalPrimes.Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial (Fin n) ℝ) I
  let S : Finset (Ideal (MvPolynomial (Fin n) ℝ)) := hfin.toFinset.erase P
  have hnot : ∀ Q ∈ S, ¬ (Q ≤ P) := fun Q hQ hle ↦ by
    have hQ' : Q ≠ P ∧ Q ∈ I.minimalPrimes := by simpa [S] using hQ
    exact hQ'.1 (le_antisymm hle (hP.2 hQ'.2.1 hle))
  choose a haQ haP using fun Q : S ↦ IsConcreteLE.not_le_iff_exists.mp (hnot Q.1 Q.2)
  refine ⟨∏ Q : S, a Q, ?_, fun Q hQ hQP ↦ ?_⟩
  · have hP_prime : P.IsPrime := hP.isPrime
    intro hmem
    obtain ⟨Q, _, hQa⟩ := Ideal.IsPrime.prod_mem_iff.mp hmem
    exact haP Q hQa
  · have hQS : Q ∈ S := by simpa [S] using ⟨hQP, hQ⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun R : S ↦ a R) (Finset.mem_univ ⟨Q, hQS⟩)]
    exact Q.mul_mem_right _ (haQ ⟨Q, hQS⟩)

private theorem vanishingIdeal_inter_open_eq_minimalPrime {n : ℕ}
    {S : Set (Fin n → ℝ)} {I P : Ideal (MvPolynomial (Fin n) ℝ)}
    (hvan : vanishingIdeal ℝ S = I) (hI_real : I.IsReal) (hP : P ∈ I.minimalPrimes)
    {q : MvPolynomial (Fin n) ℝ} (hqP : q ∉ P)
    (hqother : ∀ Q ∈ I.minimalPrimes, Q ≠ P → q ∈ Q) :
    vanishingIdeal ℝ (S ∩ {x : Fin n → ℝ | eval x q ≠ 0}) = P := by
  let Ω : Set (Fin n → ℝ) := {x : Fin n → ℝ | eval x q ≠ 0}
  refine le_antisymm ?_ ?_
  · intro f hf
    have hqf : q * f ∈ I := by
      rw [← hvan]
      intro x hx
      by_cases hxΩ : x ∈ Ω
      · have hf0 : eval x f = 0 := by simpa [aeval_def] using hf x ⟨hx, hxΩ⟩
        simp [aeval_def, hf0]
      · have hqx : eval x q = 0 := by simpa [Ω] using hxΩ
        simp [aeval_def, hqx]
    exact (hP.isPrime.mem_or_mem (hP.le hqf)).resolve_left hqP
  · intro f hf x ⟨hxS, hxΩ⟩
    have hfq_sInf : f * q ∈ sInf I.minimalPrimes := by
      rw [Ideal.mem_sInf]
      intro Q hQ
      by_cases hQP : Q = P
      · subst hQP
        exact Q.mul_mem_right q hf
      · exact Q.mul_mem_left f (hqother Q hQ hQP)
    rw [Ideal.sInf_minimalPrimes, hI_real.isRadical.radical] at hfq_sInf
    have hvan0 : eval x (f * q) = 0 := by
      have hfI : f * q ∈ vanishingIdeal ℝ S := hvan ▸ hfq_sInf
      simpa [aeval_def] using hfI x hxS
    rw [eval_mul, mul_eq_zero] at hvan0
    simpa [aeval_def] using hvan0.resolve_right hxΩ

/-- **Semialgebraic wiggle criterion**: if `X, E : Set (Fin n → ℝ)` are semialgebraic sets with
`X.Nonempty`, `E ⊆ X`, and `E ⊆ _root_.closure (X \ E)`, then `E` is contained in a real
algebraic set `Z` that does not contain `X` (so `Z ∩ X` is a Zariski-closed proper subset of
`X` containing `E`). -/
theorem exists_proper_isAlgebraicSet_subset_of_closure_sdiff {n : ℕ} {X E : Set (Fin n → ℝ)}
    (hX : IsSemialgebraic X) (hXne : X.Nonempty) (hE : IsSemialgebraic E) (hEX : E ⊆ X)
    (hwiggle : E ⊆ _root_.closure (X \ E)) :
    ∃ Z : Set (Fin n → ℝ), IsAlgebraicSet ℝ Z ∧ E ⊆ Z ∧ ¬ (X ⊆ Z) := by
  rcases E.eq_empty_or_nonempty with rfl | hEne
  · exact ⟨∅, isAlgebraicSet_empty, Subset.refl _, fun hsub ↦ hsub hXne.some_mem⟩
  by_contra hnone
  push Not at hnone
  have hXsubZ : X ⊆ zariskiClosure ℝ E :=
    hnone (zariskiClosure ℝ E) (isAlgebraicSet_zariskiClosure E) (subset_zariskiClosure E)
  have hvan_eq : vanishingIdeal ℝ X = vanishingIdeal ℝ E := by
    refine le_antisymm (vanishingIdeal_anti_mono hEX) ?_
    have h1 := vanishingIdeal_anti_mono (k := ℝ) hXsubZ
    rwa [vanishingIdeal_zariskiClosure] at h1
  let I : Ideal (MvPolynomial (Fin n) ℝ) := vanishingIdeal ℝ E
  have hI_real : I.IsReal := vanishingIdeal_isReal E
  have hI_ne_top : I ≠ ⊤ := by
    intro htop
    obtain ⟨x, hx⟩ := hEne
    have h1 : (1 : MvPolynomial (Fin n) ℝ) ∈ I := htop ▸ Submodule.mem_top
    have h0 : eval x (1 : MvPolynomial (Fin n) ℝ) = 0 := by simpa [aeval_def] using h1 x hx
    simp at h0
  obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes hI_ne_top
  obtain ⟨q, hqP, hqother⟩ := real_minimal_prime_disjoint_open_locus hP
  let V₁ : Set (Fin n → ℝ) := zeroLocus ℝ P
  let Ω : Set (Fin n → ℝ) := {x : Fin n → ℝ | eval x q ≠ 0}
  have hΩ_open : IsOpen Ω := isClosed_singleton.isOpen_compl.preimage (continuous_eval q)
  have hΩ_sa : IsSemialgebraic Ω := isSemialgebraic_eval_ne_zero q
  have hvan_EΩ : vanishingIdeal ℝ (E ∩ Ω) = P :=
    vanishingIdeal_inter_open_eq_minimalPrime rfl hI_real hP hqP hqother
  have hvan_XΩ : vanishingIdeal ℝ (X ∩ Ω) = P :=
    vanishingIdeal_inter_open_eq_minimalPrime hvan_eq hI_real hP hqP hqother
  have hEΩ_ne : (E ∩ Ω).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hemp
    have hPtop : P = ⊤ := by rw [← hvan_EΩ, hemp, vanishingIdeal_empty]
    exact hP.isPrime.ne_top hPtop
  let S₁ : Set (Fin n → ℝ) := (X ∩ Ω) \ (E ∩ Ω)
  have hEΩ_sub : E ∩ Ω ⊆ _root_.closure S₁ \ S₁ := by
    intro x ⟨hxE, hxΩ⟩
    refine ⟨?_, fun hxS₁ ↦ hxS₁.2 ⟨hxE, hxΩ⟩⟩
    rw [mem_closure_iff]
    intro U hUo hxU
    obtain ⟨y, ⟨hyU, hyΩ⟩, hyXE, hynE⟩ :=
      mem_closure_iff.mp (hwiggle hxE) (U ∩ Ω) (hUo.inter hΩ_open) ⟨hxU, hxΩ⟩
    exact ⟨y, hyU, ⟨hyXE, hyΩ⟩, fun h ↦ hynE h.1⟩
  have hS₁_ne : S₁.Nonempty := by
    obtain ⟨x, hx⟩ := hEΩ_ne
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hx' := hEΩ_sub hx
    rw [hemp, closure_empty] at hx'
    exact hx'.1
  have hS₁_sa : IsSemialgebraic S₁ := (hX.inter hΩ_sa).sdiff (hE.inter hΩ_sa)
  have hV₁_eq : zariskiClosure ℝ (E ∩ Ω) = V₁ := by rw [zariskiClosure_apply, hvan_EΩ]
  have hXΩ_sub_V₁ : X ∩ Ω ⊆ V₁ :=
    calc X ∩ Ω ⊆ zariskiClosure ℝ (X ∩ Ω) := subset_zariskiClosure _
      _ = V₁ := by rw [zariskiClosure_apply, hvan_XΩ]
  have hlt : semialgebraicDim V₁ < semialgebraicDim V₁ :=
    calc semialgebraicDim V₁ = semialgebraicDim (zariskiClosure ℝ (E ∩ Ω)) := by rw [hV₁_eq]
      _ = semialgebraicDim (E ∩ Ω) := semialgebraicDim_zariskiClosure (hE.inter hΩ_sa)
      _ ≤ semialgebraicDim (_root_.closure S₁ \ S₁) := semialgebraicDim_mono hEΩ_sub
      _ < semialgebraicDim S₁ := hS₁_sa.semialgebraicDim_closure_sdiff_lt hS₁_ne
      _ ≤ semialgebraicDim (X ∩ Ω) := semialgebraicDim_mono sdiff_subset
      _ ≤ semialgebraicDim V₁ := semialgebraicDim_mono hXΩ_sub_V₁
  exact lt_irrefl _ hlt

/-- Neighborhood formulation of the semialgebraic wiggle criterion: if for every `y ∈ E` and
every open neighborhood `U` of `y`, `(U ∩ X) \ E` is nonempty, then `E` lies in a real algebraic
set not containing `X`. -/
theorem exists_proper_isAlgebraicSet_subset_of_forall_nhds {n : ℕ} {X E : Set (Fin n → ℝ)}
    (hX : IsSemialgebraic X) (hXne : X.Nonempty) (hE : IsSemialgebraic E) (hEX : E ⊆ X)
    (hwiggle : ∀ y ∈ E, ∀ U : Set (Fin n → ℝ), IsOpen U → y ∈ U →
      ((U ∩ X) \ E).Nonempty) :
    ∃ Z : Set (Fin n → ℝ), IsAlgebraicSet ℝ Z ∧ E ⊆ Z ∧ ¬ (X ⊆ Z) := by
  refine exists_proper_isAlgebraicSet_subset_of_closure_sdiff hX hXne hE hEX fun y hy ↦ ?_
  rw [mem_closure_iff]
  intro U hUo hyU
  obtain ⟨x, hx⟩ := hwiggle y hy U hUo hyU
  exact ⟨x, hx.1.1, hx.1.2, hx.2⟩

end ZariskiDimension

section Witnesses

/-- Non-vacuity and non-tautology witness: the upper unit semicircle in `Fin 2 → ℝ` is a
semialgebraic set of dimension `1` whose Zariski closure is strictly larger (the whole unit circle)
yet also has semialgebraic dimension `1 < 2`. -/
theorem semialgebraicDim_zariskiClosure_circle_fin_two :
    let E : Set (Fin 2 → ℝ) := {x | x 0 ^ 2 + x 1 ^ 2 - 1 = 0 ∧ 0 ≤ x 1}
    IsSemialgebraic E ∧
      semialgebraicDim (zariskiClosure ℝ E) = semialgebraicDim E ∧
      semialgebraicDim E < (2 : WithBot ℕ∞) ∧
      ∃ Z : Set (Fin 2 → ℝ), IsAlgebraicSet ℝ Z ∧ E ⊆ Z ∧ Z ≠ Set.univ := by
  intro E
  have hE_sa : IsSemialgebraic E := by
    convert (isSemialgebraic_eval_eq (X 0 ^ 2 + X 1 ^ 2 - 1) (0 : MvPolynomial (Fin 2) ℝ)).inter
      (isSemialgebraic_eval_nonneg (X 1 : MvPolynomial (Fin 2) ℝ)) using 1
    ext x
    simp [E]
  have hint : _root_.interior E = ∅ := by
    ext x
    simp only [mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hxE : x ∈ E := interior_subset hx
    let y : Fin 2 → ℝ := ![x 0, x 1 + r / 2]
    have hdist : dist y x < r := by
      rw [dist_pi_lt_iff hr]
      intro i
      fin_cases i
      · simp [y, hr]
      · simp [y, abs_of_pos hr]
        linarith
    have hyE : y ∈ E := interior_subset (hball hdist)
    have hsq : x 0 ^ 2 + x 1 ^ 2 = 1 := sub_eq_zero.mp hxE.1
    have hsq' : x 0 ^ 2 + (x 1 + r / 2) ^ 2 = 1 := by simpa [y] using sub_eq_zero.mp hyE.1
    have hnonneg : 0 ≤ x 1 := hxE.2
    nlinarith
  have hdim_lt : semialgebraicDim E < (2 : WithBot ℕ∞) := by
    refine lt_of_le_of_ne (semialgebraicDim_le E) fun h2 ↦ ?_
    have hne := hE_sa.semialgebraicDim_eq_natCast_iff_interior_nonempty.mp h2
    rw [hint] at hne
    exact hne.ne_empty rfl
  exact ⟨hE_sa, semialgebraicDim_zariskiClosure hE_sa, hdim_lt,
    exists_proper_isAlgebraicSet_of_semialgebraicDim_lt hE_sa hdim_lt⟩

end Witnesses

end MvPolynomial
