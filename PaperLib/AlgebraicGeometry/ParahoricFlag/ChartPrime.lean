module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.CompleteIntersection
public import PaperLib.AlgebraicGeometry.ParahoricFlag.JacobianSmooth

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Jacobson.Polynomial
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Presentation

/-!
# Affine Chart Primes, Dehomogenization, and Presentation Dimension

This module provides affine-chart prime and Krull-dimension lemmas for homogeneous ideals in
`k[X₀, …, X_M]` over a field `k`:

1. Finite products of homogeneous ideals (`finset_prod_homogeneousIdeal`) and Jacobson avoidance
   (`exists_maximal_not_le_of_not_le`).
2. Surjectivity of `TauCeti.dehomogenize`, primality of nonempty standard affine charts of
   homogeneous prime ideals (`isPrime_chart_of_isDomain`), and recovery of homogeneous membership
   and inclusion from a nonempty affine chart (`mem_of_dehomogenize_mem_of_isPrime`,
   `le_of_chart_le_of_isPrime`).
3. Canonical finite presentations of affine chart quotients (`chartPresentation`), equality of
   nested primes of matching Krull dimension (`eq_of_isPrime_le_of_ringKrullDim_le`), and exact
   chart Krull dimension for complete intersections (`ringKrullDim_chart_eq_of_isDomain`).
-/

public section

namespace AlgebraicGeometry.Parahoric

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

section ChartPrimeLemmas

variable {k : Type u} [Field k]

/-- A finite product of homogeneous ideals in `k[X₀, …, X_M]` is homogeneous, lies inside each
factor, and avoids any prime ideal avoiding every factor. -/
theorem finset_prod_homogeneousIdeal {M : ℕ} {ι : Type*} (s : Finset ι)
    (P : ι → Ideal (MvPolynomial (Fin (M + 1)) k))
    (hP : ∀ i ∈ s, (P i).IsHomogeneous (homogeneousSubmodule (Fin (M + 1)) k)) :
    (∏ i ∈ s, P i).IsHomogeneous (homogeneousSubmodule (Fin (M + 1)) k) ∧
      (∀ i ∈ s, ∏ j ∈ s, P j ≤ P i) ∧
      (∀ Q : Ideal (MvPolynomial (Fin (M + 1)) k), Q.IsPrime →
        (∀ i ∈ s, ¬ P i ≤ Q) → ¬ ∏ i ∈ s, P i ≤ Q) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, fun _ h => absurd h (Finset.notMem_empty _), fun Q hQ _ hle => ?_⟩
    · simp only [Finset.prod_empty, Ideal.one_eq_top]
      exact (⊤ : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k)).isHomogeneous
    · simp only [Finset.prod_empty, Ideal.one_eq_top, top_le_iff] at hle
      exact hQ.ne_top hle
  | insert a s ha ih =>
    have hPs : ∀ i ∈ s, (P i).IsHomogeneous (homogeneousSubmodule (Fin (M + 1)) k) :=
      fun i hi => hP i (Finset.mem_insert_of_mem hi)
    obtain ⟨h_hom, h_le, h_avoid⟩ := ih hPs
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.prod_insert ha]
      exact (hP a (Finset.mem_insert_self a s)).mul h_hom
    · intro i hi
      rw [Finset.prod_insert ha]
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact Ideal.mul_le_left
      · exact Ideal.mul_le_right.trans (h_le i his)
    · intro Q hQ hnot hle
      rw [Finset.prod_insert ha] at hle
      rcases hQ.mul_le.mp hle with haQ | hsQ
      · exact hnot a (Finset.mem_insert_self a s) haQ
      · exact h_avoid Q hQ (fun i hi => hnot i (Finset.mem_insert_of_mem hi)) hsQ

/-- Over a field, every prime ideal `P` of `k[Y₀, …, Y_{M-1}]` not containing `J` is contained in
a maximal ideal still not containing `J`. -/
theorem exists_maximal_not_le_of_not_le {M : ℕ}
    {P J : Ideal (MvPolynomial (Fin M) k)} [hP : P.IsPrime] (hnot : ¬ J ≤ P) :
    ∃ m : Ideal (MvPolynomial (Fin M) k), m.IsMaximal ∧ P ≤ m ∧ ¬ J ≤ m := by
  rw [IsConcreteLE.not_le_iff_exists] at hnot
  obtain ⟨x, hxJ, hxP⟩ := hnot
  have hjac : P.jacobson = P :=
    (isJacobsonRing_iff_prime_eq.mp inferInstance) P hP
  have hxnot : x ∉ P.jacobson := by rwa [hjac]
  rw [Ideal.jacobson, Ideal.mem_sInf] at hxnot
  push Not at hxnot
  obtain ⟨m, ⟨hPm, hm_max⟩, hxm⟩ := hxnot
  exact ⟨m, hm_max, hPm, fun hJm => hxm (hJm hxJ)⟩

/-- Dehomogenization at any coordinate `r : Fin (M + 1)` is surjective. -/
theorem dehomogenize_surjective {M : ℕ} (r : Fin (M + 1)) :
    Function.Surjective (TauCeti.dehomogenize (R := k) r) := by
  intro q
  refine ⟨MvPolynomial.rename r.succAbove q, ?_⟩
  induction q using MvPolynomial.induction_on with
  | C a =>
    change TauCeti.dehomogenize r (MvPolynomial.rename r.succAbove (algebraMap k _ a)) =
      algebraMap k _ a
    rw [AlgHom.commutes, AlgHom.commutes]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, hp, rename_X]
    simp

/-- If `I` is a homogeneous prime ideal not containing `X r`, then its dehomogenization on chart
`r` is a prime ideal of `k[Y₀, …, Y_{M-1}]`. -/
theorem isPrime_chart_of_isDomain {M : ℕ}
    (I : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k))
    (hdom : IsDomain (MvPolynomial (Fin (M + 1)) k ⧸ I.toIdeal))
    (r : Fin (M + 1)) (hX : X r ∉ I.toIdeal) :
    (I.toIdeal.map (TauCeti.dehomogenize r)).IsPrime := by
  let S := MvPolynomial (Fin (M + 1)) k ⧸ I.toIdeal
  let A := MvPolynomial (Fin M) k ⧸ I.toIdeal.map (TauCeti.dehomogenize r)
  let x : S := Ideal.Quotient.mk I.toIdeal (X r)
  have hx_ne : x ≠ 0 := fun h => hX (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hpow_le : Submonoid.powers x ≤ nonZeroDivisors S :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hx_ne)
  have _ : IsDomain (Localization.Away x) :=
    IsLocalization.isDomain_localization (M := Submonoid.powers x) hpow_le
  have _ : IsDomain (Localization.Away (Polynomial.X : Polynomial A)) :=
    (coneAwayEquivLaurent I r).symm.injective.isDomain _
  have hX_nzd : (Polynomial.X : Polynomial A) ∈ nonZeroDivisors (Polynomial A) := by
    rw [mem_nonZeroDivisors_iff]
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · ext n
      have h := congrArg (fun q : Polynomial A => q.coeff (n + 1)) hp
      simpa using h
    · ext n
      have h := congrArg (fun q : Polynomial A => q.coeff (n + 1)) hp
      simpa using h
  have hloc_inj : Function.Injective
      (algebraMap (Polynomial A) (Localization.Away (Polynomial.X : Polynomial A))) :=
    IsLocalization.injective _ (Submonoid.powers_le.mpr hX_nzd)
  let f : A →+* Localization.Away (Polynomial.X : Polynomial A) :=
    (algebraMap (Polynomial A) _).comp Polynomial.C
  have hf_inj : Function.Injective f := hloc_inj.comp Polynomial.C_injective
  have _ : IsDomain A := hf_inj.isDomain f
  exact (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance

/-- If `I` is a homogeneous prime ideal not containing `X r`, a homogeneous polynomial `f` whose
dehomogenization on chart `r` lies in `I_r` already lies in `I`. -/
theorem mem_of_dehomogenize_mem_of_isPrime {M e : ℕ}
    (I : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k))
    [hI : I.toIdeal.IsPrime] (r : Fin (M + 1)) (hX : X r ∉ I.toIdeal)
    {f : MvPolynomial (Fin (M + 1)) k} (hf : f.IsHomogeneous e)
    (hmem : TauCeti.dehomogenize r f ∈ I.toIdeal.map (TauCeti.dehomogenize r)) :
    f ∈ I.toIdeal := by
  obtain ⟨g, hgI, hgf⟩ := (Ideal.mem_map_iff_of_surjective _ (dehomogenize_surjective r)).mp hmem
  let D := max e g.totalDegree
  let S := Finset.range (D + 1)
  have hg_sum : ∑ d ∈ S, homogeneousComponent d g = g := by
    conv_rhs => rw [← sum_homogeneousComponent g]
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right e g.totalDegree)))
      fun d _ hd_not => ?_
    simp only [Finset.mem_range, not_lt] at hd_not
    exact homogeneousComponent_eq_zero d g (Nat.lt_of_succ_le hd_not)
  let h : MvPolynomial (Fin (M + 1)) k :=
    X r ^ (D - e) * f - ∑ d ∈ S, X r ^ (D - d) * homogeneousComponent d g
  have hh_hom : h.IsHomogeneous D := by
    have h1 : (X r ^ (D - e) * f).IsHomogeneous D := by
      have := ((isHomogeneous_X k r).pow (D - e)).mul hf
      rwa [one_mul, show D - e + e = D by omega] at this
    have h2 : (∑ d ∈ S, X r ^ (D - d) * homogeneousComponent d g).IsHomogeneous D := by
      refine IsHomogeneous.sum S _ D fun d hd => ?_
      have hd_le : d ≤ D := by
        simp only [S, Finset.mem_range] at hd
        omega
      have := ((isHomogeneous_X k r).pow (D - d)).mul (homogeneousComponent_isHomogeneous d g)
      rwa [one_mul, show D - d + d = D by omega] at this
    exact h1.sub h2
  have hh_dehom : TauCeti.dehomogenize r h = 0 := by
    simp only [h, map_sub, map_mul, map_pow, TauCeti.dehomogenize_X, Fin.insertNth_apply_same,
      one_pow, one_mul, map_sum]
    rw [← map_sum, hg_sum, hgf, sub_self]
  have hh_zero : h = 0 := by
    have h0 : dehomogenizeEquivDegreeLE M r D ⟨h, hh_hom⟩ = 0 := by
      apply Subtype.ext
      rw [dehomogenizeEquivDegreeLE_apply]
      exact hh_dehom
    have hsub : (⟨h, hh_hom⟩ : homogeneousSubmodule (Fin (M + 1)) k D) = 0 :=
      (dehomogenizeEquivDegreeLE M r D).injective (by rwa [map_zero])
    exact congrArg Subtype.val hsub
  have heq : X r ^ (D - e) * f = ∑ d ∈ S, X r ^ (D - d) * homogeneousComponent d g :=
    sub_eq_zero.mp hh_zero
  have hmul_mem : X r ^ (D - e) * f ∈ I.toIdeal := by
    rw [heq]
    refine I.toIdeal.sum_mem fun d _ => I.toIdeal.mul_mem_left _ ?_
    exact homogeneousComponent_mem_of_mem I.isHomogeneous hgI d
  exact (hI.mem_or_mem hmul_mem).resolve_left (fun hpow => hX (hI.mem_of_pow_mem _ hpow))

/-- Inclusion of homogeneous ideals follows from inclusion on a nonempty affine chart `X r ∉ I₂`
when `I₂` is prime. -/
theorem le_of_chart_le_of_isPrime {M : ℕ}
    (I₁ I₂ : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k))
    [I₂.toIdeal.IsPrime] (r : Fin (M + 1)) (hX : X r ∉ I₂.toIdeal)
    (hle : I₁.toIdeal.map (TauCeti.dehomogenize r) ≤ I₂.toIdeal.map (TauCeti.dehomogenize r)) :
    I₁.toIdeal ≤ I₂.toIdeal := by
  intro f hf
  rw [← sum_homogeneousComponent f]
  refine I₂.toIdeal.sum_mem fun e _ => ?_
  have hfe : homogeneousComponent e f ∈ I₁.toIdeal :=
    homogeneousComponent_mem_of_mem I₁.isHomogeneous hf e
  exact mem_of_dehomogenize_mem_of_isPrime I₂ r hX (homogeneousComponent_isHomogeneous e f)
    (hle (Ideal.mem_map_of_mem _ hfe))

/-- Standard finite presentation of the affine chart quotient `k[Y₀, …, Y_{M-1}] ⧸ (dehom r ∘ fs)`
by `M` generators and `c` relations. -/
noncomputable def chartPresentation {M c : ℕ}
    (fs : Fin c → MvPolynomial (Fin (M + 1)) k) (r : Fin (M + 1)) :
    Algebra.Presentation k
      (MvPolynomial (Fin M) k ⧸
        Ideal.span (Set.range fun i : Fin c => TauCeti.dehomogenize r (fs i)))
      (Fin M) (Fin c) :=
  let J := Ideal.span (Set.range fun i : Fin c => TauCeti.dehomogenize r (fs i))
  { __ := Algebra.Generators.ofSurjective
      (fun j : Fin M => Ideal.Quotient.mk J (X j))
      (by
        have heq : (aeval (fun j : Fin M => Ideal.Quotient.mk J (X j))) =
            Ideal.Quotient.mkₐ k J := by
          ext j; simp
        rw [heq]
        exact Ideal.Quotient.mk_surjective)
    relation := fun i => TauCeti.dehomogenize r (fs i)
    span_range_relation_eq_ker := by
      have heq : (aeval (fun j : Fin M => Ideal.Quotient.mk J (X j))) =
          Ideal.Quotient.mkₐ k J := by
        ext j; simp
      rw [Algebra.Generators.ker_eq_ker_aeval_val]
      change J = RingHom.ker (aeval (fun j : Fin M => Ideal.Quotient.mk J (X j))).toRingHom
      rw [heq]
      change J = RingHom.ker (Ideal.Quotient.mk J)
      rw [Ideal.mk_ker] }

@[simp]
theorem chartPresentation_dimension {M c : ℕ}
    (fs : Fin c → MvPolynomial (Fin (M + 1)) k) (r : Fin (M + 1)) :
    (chartPresentation fs r).dimension = M - c := by
  simp [Algebra.Presentation.dimension]

/-- Nested prime ideals `P ≤ Q` of `k[Y₀, …, Y_{M-1}]` with `dim (R ⧸ P) ≤ d ≤ dim (R ⧸ Q)` for a
natural number `d` are equal. -/
theorem eq_of_isPrime_le_of_ringKrullDim_le {M d : ℕ}
    {P Q : Ideal (MvPolynomial (Fin M) k)} [P.IsPrime] [Q.IsPrime]
    (hPQ : P ≤ Q)
    (hdimP : ringKrullDim (MvPolynomial (Fin M) k ⧸ P) ≤ (d : WithBot ℕ∞))
    (hdimQ : (d : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin M) k ⧸ Q)) :
    P = Q := by
  let A := MvPolynomial (Fin M) k ⧸ P
  have _ : IsDomain A := Ideal.Quotient.isDomain P
  let Q' : Ideal A := Q.map (Ideal.Quotient.mk P)
  have _ : Q'.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hPQ
  have hsum := Ideal.height_add_ringKrullDim_quotient_of_finiteType k Q'
  rw [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hPQ)] at hsum
  have hQ'_ht : Q'.height = 0 := by
    by_contra hne
    have h1 : (1 : ℕ∞) ≤ Q'.height := Order.one_le_iff_ne_zero.mpr hne
    have hle : ((1 : ℕ∞) : WithBot ℕ∞) + (d : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := by
      calc ((1 : ℕ∞) : WithBot ℕ∞) + (d : WithBot ℕ∞)
          ≤ (Q'.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial (Fin M) k ⧸ Q) :=
            add_le_add (WithBot.coe_le_coe.mpr h1) hdimQ
        _ = ringKrullDim A := hsum
        _ ≤ (d : WithBot ℕ∞) := hdimP
    have hle' : ((1 + d : ℕ) : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := by
      simpa [Nat.cast_add] using hle
    have hnat : 1 + d ≤ d := by exact_mod_cast hle'
    omega
  have hQ'_bot : Q' = ⊥ := Ideal.height_eq_zero_iff_eq_bot.mp hQ'_ht
  refine le_antisymm hPQ fun x hx => ?_
  have hmem : Ideal.Quotient.mk P x ∈ Q' := Ideal.mem_map_of_mem _ hx
  rw [hQ'_bot, Ideal.mem_bot] at hmem
  exact Ideal.Quotient.eq_zero_iff_mem.mp hmem

/-- A nonempty affine chart of a homogeneous prime complete intersection of `M - d` equations with
Krull dimension `≤ d` has Krull dimension equal to `d`. -/
theorem ringKrullDim_chart_eq_of_isDomain {M d : ℕ} (hdM : d ≤ M)
    (fs : Fin (M - d) → MvPolynomial (Fin (M + 1)) k)
    (I : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k))
    (hI : I.toIdeal = Ideal.span (Set.range fs))
    (hdom : IsDomain (MvPolynomial (Fin (M + 1)) k ⧸ I.toIdeal))
    (r : Fin (M + 1)) (hX : X r ∉ I.toIdeal)
    (hdim : ringKrullDim (MvPolynomial (Fin M) k ⧸ I.toIdeal.map (TauCeti.dehomogenize r)) ≤
      (d : WithBot ℕ∞)) :
    ringKrullDim (MvPolynomial (Fin M) k ⧸ I.toIdeal.map (TauCeti.dehomogenize r)) =
      (d : WithBot ℕ∞) := by
  have hspan : I.toIdeal.map (TauCeti.dehomogenize r) =
      Ideal.span (Set.range fun i => TauCeti.dehomogenize r (fs i)) := by
    rw [hI, Ideal.map_span, ← Set.range_comp]
    rfl
  have hprime : (I.toIdeal.map (TauCeti.dehomogenize r)).IsPrime :=
    isPrime_chart_of_isDomain I hdom r hX
  rw [hspan] at hprime hdim ⊢
  let A := MvPolynomial (Fin M) k ⧸
    Ideal.span (Set.range fun i => TauCeti.dehomogenize r (fs i))
  have _ : IsDomain A := (Ideal.Quotient.isDomain_iff_prime _).mpr hprime
  have hPdim : (chartPresentation fs r).dimension = d := by
    rw [chartPresentation_dimension]
    omega
  have hbot : (⊥ : Ideal A) ∈ minimalPrimes A := by
    rw [IsDomain.minimalPrimes_eq_singleton_bot]
    exact Set.mem_singleton _
  have hq := (chartPresentation fs r).ringKrullDim_quotient_of_mem_minimalPrimes
    (by rw [hPdim]; exact hdim) hbot
  rw [hPdim, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot A)] at hq
  exact hq

end ChartPrimeLemmas

end AlgebraicGeometry.Parahoric
