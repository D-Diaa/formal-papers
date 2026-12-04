module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.GrothendieckLefschetz.EulerChar
public import PaperLib.AlgebraicGeometry.PerverseSheaves.WeilConjectures

import PaperLib.AlgebraicGeometry.PerverseSheaves.DworkRationalityProof
import PaperLib.AlgebraicGeometry.PerverseSheaves.GrothendieckLefschetz.PoincareDualityPillar
import PaperLib.Meta.Megatheorem
import PaperLib.RingTheory.Smooth.RelativeDimension
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Dwork–Grothendieck Zeta Rationality and the Grothendieck–Lefschetz Trace Formula

This module exports the unconditional proof (under standard Lean axioms) of Dwork–Grothendieck
rationality of `Scheme.Hom.hasseWeilZeta` (`dwork_hasseWeilZeta_rational` and its
unit-denominator consequence `dwork_hasseWeilZeta_mul_denom_isUnit`, via
`DworkRationalityProof.lean`), deduces the Grothendieck–Lefschetz trace formula with Poincaré Betti
duality on `Scheme.EllAdicCohomologyAlgClosed` (`grothendieck_lefschetz_trace_formula`) as a
`@[megatheorem_corollary]` from the Frobenius-equivariant Poincaré duality pillar
`PaperLib.AlgebraicGeometry.PerverseSheaves.grothendieck_lefschetz_poincare_duality`, derives its
`@[megatheorem_corollary]` consequences bridging `WeilConjectures` and `WeilPurity`, and
establishes unconditional base-case witnesses under standard Lean axioms (complementing the
Euler-characteristic helpers in `GrothendieckLefschetz.EulerChar` and hypothesis-sharpness
counterexamples in `GrothendieckLefschetz.Counterexamples`).

## Main results

* `AlgebraicGeometry.dwork_hasseWeilZeta_rational`,
  `AlgebraicGeometry.dwork_hasseWeilZeta_mul_denom_isUnit`: Dwork–Grothendieck rationality of the
  Hasse–Weil zeta function for separated morphisms of finite type over a finite field.
* `AlgebraicGeometry.grothendieck_lefschetz_trace_formula`: `@[megatheorem_corollary]` deducing
  finiteness, cohomological dimension vanishing above `2 * d`, Poincaré Betti symmetry, and the
  Grothendieck–Lefschetz trace formula on $\ell$-adic cohomology of smooth proper schemes over
  finite fields (SGA 5, Exposés III & XII; SGA $4\frac{1}{2}$, Rapport) from
  `grothendieck_lefschetz_poincare_duality`.
* `AlgebraicGeometry.ellAdicCohomology_subsingleton_of_gt_two_mul_dim`,
  `AlgebraicGeometry.ellAdicCohomology_finrank_eq_zero_of_gt_two_mul_dim`,
  `AlgebraicGeometry.finrank_ellAdicCohomology_poincare_symmetry`,
  `AlgebraicGeometry.deligne_weil_point_count_bound_ellAdic`,
  `AlgebraicGeometry.hasse_weil_curve_trace_bound_ellAdic`,
  `AlgebraicGeometry.hasse_weil_curve_bound_ellAdic_of_connected`,
  `AlgebraicGeometry.ellAdic_zeta_factorization_of_trace_formula`,
  `AlgebraicGeometry.ellAdicEulerChar_odd_dim_parity`: `@[megatheorem_corollary]` consequences
  combining the trace formula with Deligne purity.
* `AlgebraicGeometry.dwork_rational_base_case_spec_field`,
  `AlgebraicGeometry.dwork_rational_base_case_affineLine`,
  `AlgebraicGeometry.dwork_rational_base_case_puncturedAffineLine`,
  `AlgebraicGeometry.dwork_rational_base_case_nodalCubic`,
  `AlgebraicGeometry.dwork_rational_base_case_projectiveSpace`,
  `AlgebraicGeometry.grothendieck_lefschetz_base_case_empty`,
  `AlgebraicGeometry.grothendieck_lefschetz_base_case_spec_field_zero`: unconditional base-case
  verifications under standard Lean axioms.

## References

* Bernard Dwork, *On the rationality of the zeta function of an algebraic variety*,
  Amer. J. Math. 82 (1960), no. 3, 631–648, DOI `10.2307/2372974`.
* Alexander Grothendieck, *Cohomologie $\ell$-adique et fonctions $L$* (SGA 5),
  Lecture Notes in Mathematics 589, Springer-Verlag, Berlin, 1977, Exposés III & XII.
* Pierre Deligne, *Cohomologie étale* (SGA $4\frac{1}{2}$),
  Lecture Notes in Mathematics 569, Springer-Verlag, Berlin, 1977, Rapport, Théorème 3.2.
* Pierre Deligne, *La conjecture de Weil : I*, Publ. Math. IHÉS 43 (1974), 273–307,
  DOI `10.1007/bf02684373`.
* Pierre Deligne, *La conjecture de Weil : II*, Publ. Math. IHÉS 52 (1980), 137–252,
  DOI `10.1007/bf02684780`.
* Reinhardt Kiehl and Rainer Weissauer, *Weil Conjectures, Perverse Sheaves and $\ell$-adic
  Fourier Transform*, Ergebnisse der Mathematik und ihrer Grenzgebiete 42, Springer-Verlag,
  Berlin, 2001, DOI `10.1007/978-3-662-04576-3`.
* Robin Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer-Verlag,
  New York, 1977, DOI `10.1007/978-1-4757-3849-0`.

## Tags

Grothendieck-Lefschetz trace formula, Dwork rationality, Hasse-Weil zeta function,
ell-adic cohomology, Poincare duality, Weil conjectures
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open scoped Polynomial PowerSeries

universe u

namespace AlgebraicGeometry

/-! ### 1. Dwork Rationality and the Grothendieck–Lefschetz Trace Formula -/

/-- **Dwork–Grothendieck Zeta Rationality** (Dwork 1960, *On the rationality of the zeta function
of an algebraic variety*, Amer. J. Math. 82, 631–648; Grothendieck 1977, SGA 5): for any finite
field `k` and any separated scheme of finite type `a : X ⟶ Spec (.of k)`, `a.hasseWeilZeta` is a
rational function with integral numerator and denominator of constant term `1`. -/
theorem dwork_hasseWeilZeta_rational
    {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} (a : X ⟶ Spec (.of k))
    [IsSeparated a] [QuasiCompact a] [LocallyOfFiniteType a] :
    ∃ P Q : Polynomial ℤ,
      P.coeff 0 = 1 ∧
      Q.coeff 0 = 1 ∧
      (Q.map (Int.castRingHom ℚ)).toPowerSeries * a.hasseWeilZeta =
        (P.map (Int.castRingHom ℚ)).toPowerSeries :=
  Dwork.dwork_hasseWeilZeta_rational_proof a

/-- **Grothendieck–Lefschetz Trace Formula and Poincaré Betti Duality on $\ell$-adic Cohomology**
(Alexander Grothendieck, *Cohomologie $\ell$-adique et fonctions $L$* (SGA 5), Lecture Notes in
Mathematics 589, Springer-Verlag, Berlin, 1977, Exposés III & XII; Pierre Deligne, *Cohomologie
étale* (SGA $4\frac{1}{2}$), Lecture Notes in Mathematics 569, Springer-Verlag, Berlin, 1977,
Rapport, Théorème 3.2): for any finite field `k`, smooth proper morphism `a : X ⟶ Spec (.of k)`
of pure relative dimension `d`, and prime `ℓ` invertible in `k`:
1. $H^n(X_{\bar{k}}, \overline{\mathbb{Q}}_\ell)$ is finite-dimensional for all $n \in \mathbb{N}$;
2. $H^n(X_{\bar{k}}, \overline{\mathbb{Q}}_\ell) = 0$ for all $n > 2 d$;
3. Poincaré Betti symmetry $b_{2d - i}(X, \ell) = b_i(X, \ell)$ for all $0 \le i \le 2 d$;
4. For every $m \ge 1$,
   $N_m(X / k) = \sum_{i = 0}^{2 d} (-1)^i \mathrm{Tr}((\mathrm{Frob}_{X/k}^*)^m \mid
   H^i(X_{\bar{k}}, \overline{\mathbb{Q}}_\ell))$. -/
@[megatheorem_corollary]
theorem grothendieck_lefschetz_trace_formula
    {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} {d : ℕ}
    (a : X ⟶ Spec (.of k)) [IsProper a] [SmoothOfRelativeDimension d a]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) :
    (∀ n : ℕ, FiniteDimensional (AlgebraicClosure ℚ_[ℓ])
      ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ n)) ∧
    (∀ n : ℕ, 2 * d < n →
      Subsingleton ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ n)) ∧
    (∀ i : Fin (2 * d + 1),
      Module.finrank (AlgebraicClosure ℚ_[ℓ])
        ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ (2 * d - i.1)) =
      Module.finrank (AlgebraicClosure ℚ_[ℓ])
        ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ i.1)) ∧
    (∀ m : ℕ, 1 ≤ m →
      (a.extensionPointCount m : AlgebraicClosure ℚ_[ℓ]) =
        ∑ i : Fin (2 * d + 1),
          (-1 : AlgebraicClosure ℚ_[ℓ]) ^ i.1 *
            LinearMap.trace (AlgebraicClosure ℚ_[ℓ]) _ ((geometricFrobeniusEnd a ℓ i.1) ^ m)) := by
  obtain ⟨hfin, hvan, hpd, htr⟩ :=
    PaperLib.AlgebraicGeometry.PerverseSheaves.grothendieck_lefschetz_poincare_duality
      (d := d) a ℓ hℓ
  refine ⟨hfin, hvan, fun i ↦ ?_, htr⟩
  obtain ⟨B, hB, _⟩ := hpd i
  have : FiniteDimensional (AlgebraicClosure ℚ_[ℓ])
      ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ (2 * d - i.1)) := hfin (2 * d - i.1)
  rw [← Subspace.dual_finrank_eq (K := AlgebraicClosure ℚ_[ℓ]),
    ← (LinearEquiv.ofBijective B hB).finrank_eq]

/-! ### 2. Dwork denominator consequence and `@[megatheorem_corollary]` consequences -/

/-- Nonzero rational presentation with unit power-series denominator from Dwork rationality. -/
theorem dwork_hasseWeilZeta_mul_denom_isUnit
    {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} (a : X ⟶ Spec (.of k))
    [IsSeparated a] [QuasiCompact a] [LocallyOfFiniteType a] :
    ∃ P Q : Polynomial ℤ,
      P ≠ 0 ∧ Q ≠ 0 ∧ P.coeff 0 = 1 ∧ Q.coeff 0 = 1 ∧
      IsUnit (Q.map (Int.castRingHom ℚ)).toPowerSeries ∧
      (Q.map (Int.castRingHom ℚ)).toPowerSeries * a.hasseWeilZeta =
        (P.map (Int.castRingHom ℚ)).toPowerSeries := by
  obtain ⟨P, Q, hP0, hQ0, hrat⟩ := dwork_hasseWeilZeta_rational a
  have hQunit : IsUnit (Q.map (Int.castRingHom ℚ)).toPowerSeries := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.coeff_coe, Polynomial.coeff_map, hQ0, map_one]
    exact isUnit_one
  exact ⟨P, Q, fun h ↦ by simp [h] at hP0, fun h ↦ by simp [h] at hQ0, hP0, hQ0, hQunit, hrat⟩

/-- Cohomological dimension vanishing above `2 * d` for smooth proper schemes. -/
@[megatheorem_corollary]
theorem ellAdicCohomology_subsingleton_of_gt_two_mul_dim
    {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} {d : ℕ}
    (a : X ⟶ Spec (.of k)) [IsProper a] [SmoothOfRelativeDimension d a]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) {n : ℕ} (hn : 2 * d < n) :
    Subsingleton ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ n) :=
  (grothendieck_lefschetz_trace_formula (d := d) a ℓ hℓ).2.1 n hn

/-- Vanishing of $\ell$-adic Betti numbers above `2 * d` for smooth proper schemes. -/
@[megatheorem_corollary]
theorem ellAdicCohomology_finrank_eq_zero_of_gt_two_mul_dim
    {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} {d : ℕ}
    (a : X ⟶ Spec (.of k)) [IsProper a] [SmoothOfRelativeDimension d a]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) {n : ℕ} (hn : 2 * d < n) :
    Module.finrank (AlgebraicClosure ℚ_[ℓ])
      ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ n) = 0 := by
  have := ellAdicCohomology_subsingleton_of_gt_two_mul_dim (d := d) a ℓ hℓ hn
  exact Module.finrank_zero_of_subsingleton

/-- Poincaré Betti-number symmetry $b_{2 d - i}(X, \ell) = b_i(X, \ell)$ on $\ell$-adic
cohomology. -/
@[megatheorem_corollary]
theorem finrank_ellAdicCohomology_poincare_symmetry
    {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} {d : ℕ}
    (a : X ⟶ Spec (.of k)) [IsProper a] [SmoothOfRelativeDimension d a]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) (i : Fin (2 * d + 1)) :
    Module.finrank (AlgebraicClosure ℚ_[ℓ])
      ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ (2 * d - i.1)) =
    Module.finrank (AlgebraicClosure ℚ_[ℓ])
      ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ i.1) :=
  (grothendieck_lefschetz_trace_formula (d := d) a ℓ hℓ).2.2.1 i

/-- **Deligne–Weil $\ell$-adic Betti point-count bound**: combines
`grothendieck_lefschetz_trace_formula` with `deligne_weil_purity_smooth_proper`. -/
@[megatheorem_corollary]
theorem deligne_weil_point_count_bound_ellAdic
    {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} {d : ℕ}
    (a : X ⟶ Spec (.of k)) [IsProper a] [SmoothOfRelativeDimension d a]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    (a.extensionPointCount m : ℝ) ≤
      ∑ i : Fin (2 * d + 1),
        (Module.finrank (AlgebraicClosure ℚ_[ℓ])
          ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ i.1) : ℝ) *
        (Nat.card k : ℝ) ^ (((m : ℝ) * (i.1 : ℝ)) / 2) := by
  have : Smooth a := SmoothOfRelativeDimension.smooth (n := d) (f := a)
  obtain ⟨ι⟩ := nonempty_ringHom_algebraicClosure_padic_complex ℓ
  obtain ⟨hfin, _, _, htrace⟩ := grothendieck_lefschetz_trace_formula (d := d) a ℓ hℓ
  let tr : Fin (2 * d + 1) → ℂ := fun i ↦
    ι (LinearMap.trace (AlgebraicClosure ℚ_[ℓ]) _ ((geometricFrobeniusEnd a ℓ i.1) ^ m))
  have htrC : (a.extensionPointCount m : ℂ) = ∑ i : Fin (2 * d + 1), (-1 : ℂ) ^ i.1 * tr i := by
    simpa [tr, map_natCast, map_sum, map_mul, map_pow, map_neg, map_one] using
      congrArg ι (htrace m hm)
  rw [show (a.extensionPointCount m : ℝ) = ‖(a.extensionPointCount m : ℂ)‖ from
    (Complex.norm_natCast _).symm, htrC]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have : FiniteDimensional (AlgebraicClosure ℚ_[ℓ])
      ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ i.1) := hfin i.1
  simpa [tr, Int.cast_natCast] using
    norm_map_trace_pow_le_of_isIotaPunctuallyPure ι
      (deligne_weil_purity_smooth_proper a ℓ hℓ ι i.1).2 hm

/-- **Hasse–Weil $\ell$-adic trace bound for smooth proper curves (`d = 1`)**. -/
@[megatheorem_corollary]
theorem hasse_weil_curve_trace_bound_ellAdic
    {k : Type u} [Field k] [Finite k] {X : Scheme.{u}}
    (a : X ⟶ Spec (.of k)) [IsProper a] [SmoothOfRelativeDimension 1 a]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
    (ι : AlgebraicClosure ℚ_[ℓ] →+* ℂ) {m : ℕ} (hm : 1 ≤ m) :
    ‖(a.extensionPointCount m : ℂ) -
        (ι (LinearMap.trace (AlgebraicClosure ℚ_[ℓ]) _ ((geometricFrobeniusEnd a ℓ 0) ^ m)) +
         ι (LinearMap.trace (AlgebraicClosure ℚ_[ℓ]) _ ((geometricFrobeniusEnd a ℓ 2) ^ m)))‖ ≤
      (Module.finrank (AlgebraicClosure ℚ_[ℓ])
        ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ 1) : ℝ) *
      (Nat.card k : ℝ) ^ ((m : ℝ) / 2) := by
  have : Smooth a := SmoothOfRelativeDimension.smooth (n := 1) (f := a)
  obtain ⟨hfin, _, _, htrace⟩ := grothendieck_lefschetz_trace_formula (d := 1) a ℓ hℓ
  have h := congrArg ι (htrace m hm); rw [map_natCast] at h
  change (a.extensionPointCount m : ℂ) = ι (∑ i : Fin 3, (-1 : AlgebraicClosure ℚ_[ℓ]) ^ i.1 *
    LinearMap.trace (AlgebraicClosure ℚ_[ℓ]) _ ((geometricFrobeniusEnd a ℓ i.1) ^ m)) at h
  rw [Fin.sum_univ_three] at h
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, even_two, Even.neg_one_pow,
    one_mul, neg_one_mul, map_add, map_neg] at h
  rw [show (a.extensionPointCount m : ℂ) -
      (ι (LinearMap.trace (AlgebraicClosure ℚ_[ℓ]) _ ((geometricFrobeniusEnd a ℓ 0) ^ m)) +
       ι (LinearMap.trace (AlgebraicClosure ℚ_[ℓ]) _ ((geometricFrobeniusEnd a ℓ 2) ^ m))) =
      -ι (LinearMap.trace (AlgebraicClosure ℚ_[ℓ]) _ ((geometricFrobeniusEnd a ℓ 1) ^ m)) by
      rw [h]; ring, norm_neg]
  have : FiniteDimensional (AlgebraicClosure ℚ_[ℓ])
      ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ 1) := hfin 1
  simpa using norm_map_trace_pow_le_of_isIotaPunctuallyPure ι
    (deligne_weil_purity_smooth_proper a ℓ hℓ ι 1).2 hm

/-- **Hasse–Weil bound for geometrically connected smooth proper curves**: when
`Tr(F^m | H^0) = 1` and `Tr(F^m | H^2) = |k| ^ m`,
`|N_m(X / k) - (|k| ^ m + 1)| ≤ b_1(X, ℓ) * |k| ^ (m / 2)`. -/
@[megatheorem_corollary]
theorem hasse_weil_curve_bound_ellAdic_of_connected
    {k : Type u} [Field k] [Finite k] {X : Scheme.{u}}
    (a : X ⟶ Spec (.of k)) [IsProper a] [SmoothOfRelativeDimension 1 a]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    (h0 : LinearMap.trace (AlgebraicClosure ℚ_[ℓ]) _ ((geometricFrobeniusEnd a ℓ 0) ^ m) = 1)
    (h2 : LinearMap.trace (AlgebraicClosure ℚ_[ℓ]) _ ((geometricFrobeniusEnd a ℓ 2) ^ m) =
      (Nat.card k : AlgebraicClosure ℚ_[ℓ]) ^ m) :
    |(a.extensionPointCount m : ℝ) - ((Nat.card k : ℝ) ^ m + 1)| ≤
      (Module.finrank (AlgebraicClosure ℚ_[ℓ])
        ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ 1) : ℝ) *
      (Nat.card k : ℝ) ^ ((m : ℝ) / 2) := by
  obtain ⟨ι⟩ := nonempty_ringHom_algebraicClosure_padic_complex ℓ
  have h := hasse_weil_curve_trace_bound_ellAdic a ℓ hℓ ι hm
  rwa [h0, h2, map_one, map_pow, map_natCast,
    show (a.extensionPointCount m : ℂ) - (1 + (Nat.card k : ℂ) ^ m) =
      (((a.extensionPointCount m : ℝ) - ((Nat.card k : ℝ) ^ m + 1) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs] at h

private lemma hasseWeilZeta_map_ratCastHom {k : Type u} [Field k] [Finite k] {X : Scheme.{u}}
    (a : X ⟶ Spec (.of k)) (K : Type*) [Field K] [CharZero K] :
    a.hasseWeilZeta.map (Rat.castHom K) =
      PowerSeries.seqZeta (fun m ↦ (a.extensionPointCount m : K)) := by
  have hconst : PowerSeries.constantCoeff (a.hasseWeilZeta.map (Rat.castHom K)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, a.constantCoeff_hasseWeilZeta, map_one]
  refine (PowerSeries.logOf_inj hconst (PowerSeries.constantCoeff_seqZeta _)).mp ?_
  rw [PowerSeries.logOf_seqZeta, PowerSeries.logOf_eq_mk_iff hconst]
  have hmap := congrArg (PowerSeries.map (Rat.castHom K))
    ((PowerSeries.logOf_eq_mk_iff a.constantCoeff_hasseWeilZeta
      (fun m ↦ (a.extensionPointCount m : ℚ))).mp
      (by rw [a.hasseWeilZeta_def, PowerSeries.logOf_seqZeta]))
  rwa [map_mul, show (PowerSeries.mk fun n ↦
        (a.extensionPointCount (n + 1) : ℚ)).map (Rat.castHom K) =
      PowerSeries.mk fun n ↦ (a.extensionPointCount (n + 1) : K) by ext n; simp,
    show (PowerSeries.derivative a.hasseWeilZeta).map (Rat.castHom K) =
      PowerSeries.derivative (a.hasseWeilZeta.map (Rat.castHom K)) by
      ext n; simp [PowerSeries.coeff_derivative]] at hmap

/-- **Alternating $\ell$-adic characteristic-polynomial factorization of `a.hasseWeilZeta`**:
deduced from `grothendieck_lefschetz_trace_formula` and `seqZeta_trace_pow_mul_charpoly_reverse`. -/
@[megatheorem_corollary]
theorem ellAdic_zeta_factorization_of_trace_formula
    {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} {d : ℕ}
    (a : X ⟶ Spec (.of k)) [IsProper a] [SmoothOfRelativeDimension d a]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) :
    ∃ P : Fin (2 * d + 1) → Polynomial (AlgebraicClosure ℚ_[ℓ]),
      (∀ i, (P i).coeff 0 = 1) ∧
      (∀ i, (P i).natDegree ≤ Module.finrank (AlgebraicClosure ℚ_[ℓ])
        ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ i.1)) ∧
      (∀ i, PowerSeries.seqZeta
        (fun m ↦ LinearMap.trace (AlgebraicClosure ℚ_[ℓ]) _
          ((geometricFrobeniusEnd a ℓ i.1) ^ m)) * (P i).toPowerSeries = 1) ∧
      (∀ (i : Fin (2 * d + 1)) [FiniteDimensional (AlgebraicClosure ℚ_[ℓ])
        ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ i.1)],
        P i = (geometricFrobeniusEnd a ℓ i.1).charpoly.reverse) ∧
      (∏ i ∈ Finset.univ.filter (fun i : Fin (2 * d + 1) ↦ Even i.1), (P i).toPowerSeries) *
        a.hasseWeilZeta.map (Rat.castHom (AlgebraicClosure ℚ_[ℓ])) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * d + 1) ↦ Odd i.1), (P i).toPowerSeries := by
  let K := AlgebraicClosure ℚ_[ℓ]
  obtain ⟨hfin, _, _, htrace⟩ := grothendieck_lefschetz_trace_formula (d := d) a ℓ hℓ
  let P : Fin (2 * d + 1) → Polynomial K := fun i ↦
    let : FiniteDimensional K ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ i.1) :=
      hfin i.1
    (geometricFrobeniusEnd a ℓ i.1).charpoly.reverse
  let evens := Finset.univ.filter (fun i : Fin (2 * d + 1) ↦ Even i.1)
  let odds := Finset.univ.filter (fun i : Fin (2 * d + 1) ↦ Odd i.1)
  let c : Fin (2 * d + 1) → ℕ → K := fun i m ↦
    LinearMap.trace K _ ((geometricFrobeniusEnd a ℓ i.1) ^ m)
  have hinv (i : Fin (2 * d + 1)) : PowerSeries.seqZeta (c i) * (P i).toPowerSeries = 1 := by
    let : FiniteDimensional K ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ i.1) :=
      hfin i.1
    exact seqZeta_trace_pow_mul_charpoly_reverse (geometricFrobeniusEnd a ℓ i.1)
  refine ⟨P, fun i ↦ by have := hfin i.1; exact charpoly_reverse_coeff_zero _,
    fun i ↦ by have := hfin i.1; exact charpoly_reverse_natDegree_le _, hinv,
    fun i _ ↦ Polynomial.coe_injective (R := K) <|
      (PowerSeries.isUnit_seqZeta (c i)).mul_left_cancel
        ((hinv i).trans (seqZeta_trace_pow_mul_charpoly_reverse _).symm), ?_⟩
  have hsum (m : ℕ) (hm : 1 ≤ m) :
      (a.extensionPointCount m : K) + ∑ i ∈ odds, c i m = ∑ i ∈ evens, c i m := by
    have h := htrace m hm
    change (a.extensionPointCount m : K) = ∑ i : Fin (2 * d + 1), (-1 : K) ^ i.1 * c i m at h
    have hev : ∑ i ∈ evens, (-1 : K) ^ i.1 * c i m = ∑ i ∈ evens, c i m :=
      Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2.neg_one_pow, one_mul]
    have hodd : ∑ i ∈ odds, (-1 : K) ^ i.1 * c i m = -∑ i ∈ odds, c i m := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [(Finset.mem_filter.mp hi).2.neg_one_pow, neg_one_mul]
    rw [show (Finset.univ : Finset (Fin (2 * d + 1))) = evens ∪ odds by
        ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff,
          evens, odds]; exact Nat.even_or_odd i.1,
      Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦
        (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp h2).2) (Finset.mem_filter.mp h1).2),
      hev, hodd] at h
    linear_combination h
  have hzeta_eq : a.hasseWeilZeta.map (Rat.castHom K) * ∏ i ∈ odds, PowerSeries.seqZeta (c i) =
      ∏ i ∈ evens, PowerSeries.seqZeta (c i) := by
    rw [hasseWeilZeta_map_ratCastHom, ← PowerSeries.seqZeta_sum, ← PowerSeries.seqZeta_sum,
      ← PowerSeries.seqZeta_add_apply]
    exact PowerSeries.seqZeta_congr fun m hm ↦ hsum m (Nat.one_le_iff_ne_zero.mpr hm)
  have hprod (s : Finset (Fin (2 * d + 1))) :
      (∏ i ∈ s, PowerSeries.seqZeta (c i)) * (∏ i ∈ s, (P i).toPowerSeries) = 1 := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun i _ ↦ hinv i
  calc
    (∏ i ∈ evens, (P i).toPowerSeries) * a.hasseWeilZeta.map (Rat.castHom K)
        = ((∏ i ∈ evens, (P i).toPowerSeries) * a.hasseWeilZeta.map (Rat.castHom K)) *
            ((∏ i ∈ odds, PowerSeries.seqZeta (c i)) * (∏ i ∈ odds, (P i).toPowerSeries)) := by
          rw [hprod odds, mul_one]
    _ = ((a.hasseWeilZeta.map (Rat.castHom K) * ∏ i ∈ odds, PowerSeries.seqZeta (c i)) *
          (∏ i ∈ evens, (P i).toPowerSeries)) * (∏ i ∈ odds, (P i).toPowerSeries) := by ring
    _ = ∏ i ∈ odds, (P i).toPowerSeries := by rw [hzeta_eq, hprod evens, one_mul]

/-- **Odd-dimensional Euler characteristic parity**: when `Odd d`,
`ellAdicEulerChar a ℓ d + b_d(X, ℓ)` is even by Poincaré Betti symmetry. -/
@[megatheorem_corollary]
theorem ellAdicEulerChar_odd_dim_parity
    {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} {d : ℕ}
    (a : X ⟶ Spec (.of k)) [IsProper a] [SmoothOfRelativeDimension d a]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) (hd : Odd d) :
    Even (Scheme.ellAdicEulerChar a ℓ d +
      (Module.finrank (AlgebraicClosure ℚ_[ℓ])
        ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ d) : ℤ)) := by
  let b : ℕ → ℤ := fun n ↦
    (Module.finrank (AlgebraicClosure ℚ_[ℓ])
      ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ n) : ℤ)
  have hsym (i : Fin (2 * d + 1)) : b (2 * d - i.1) = b i.1 := by
    dsimp only [b]; exact_mod_cast finrank_ellAdicCohomology_poincare_symmetry (d := d) a ℓ hℓ i
  let low := Finset.univ.filter (fun i : Fin (2 * d + 1) ↦ i.1 < d)
  let high := Finset.univ.filter (fun i : Fin (2 * d + 1) ↦ d < i.1)
  let mid : Fin (2 * d + 1) := ⟨d, by omega⟩
  have hhigh_eq : ∑ i ∈ high, (-1 : ℤ) ^ i.1 * b i.1 = ∑ i ∈ low, (-1 : ℤ) ^ i.1 * b i.1 := by
    refine Finset.sum_bij (fun (i : Fin (2 * d + 1)) _ ↦ (⟨2 * d - i.1, by omega⟩ : Fin _))
      (fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, low, high] at hi ⊢; omega)
      (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
      (fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, low] at hj
        exact ⟨⟨2 * d - j.1, by omega⟩, by simp [high]; omega, Fin.ext (by dsimp only; omega)⟩)
      fun i _ ↦ ?_
    have hev : Even (2 * d - i.1) ↔ Even i.1 := by
      rw [Nat.even_sub (by omega : i.1 ≤ 2 * d)]; simp [even_two]
    rw [hsym i, show (-1 : ℤ) ^ (2 * d - i.1) = (-1 : ℤ) ^ i.1 from by
      rcases Nat.even_or_odd i.1 with h | h
      · rw [h.neg_one_pow, (hev.mpr h).neg_one_pow]
      · rw [h.neg_one_pow, (Nat.not_even_iff_odd.mp fun he ↦
          (Nat.not_even_iff_odd.mpr h) (hev.mp he)).neg_one_pow]]
  refine ⟨∑ i ∈ low, (-1 : ℤ) ^ i.1 * b i.1, ?_⟩
  rw [Scheme.ellAdicEulerChar_def]
  change (∑ i : Fin (2 * d + 1), (-1 : ℤ) ^ i.1 * b i.1) + b d = _
  rw [show (Finset.univ : Finset (Fin (2 * d + 1))) = insert mid (low ∪ high) by
      ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff, low, high, mid, Fin.ext_iff]; omega,
    Finset.sum_insert (by simp [low, high, mid]),
    Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, low, high] at h1 h2; omega),
    hhigh_eq, show (-1 : ℤ) ^ mid.1 * b mid.1 = -b d from by rw [hd.neg_one_pow, neg_one_mul]]
  ring

/-! ### 3. Unconditional base-case verifications and non-degenerate joint-hypothesis witness -/

private lemma map_one_sub_C_natCast_mul_X (c : ℕ) :
    ((1 - Polynomial.C (c : ℤ) * Polynomial.X).map (Int.castRingHom ℚ)).toPowerSeries =
      1 - PowerSeries.C (c : ℚ) * PowerSeries.X := by
  rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, map_natCast, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_X]

/-- Unconditional Dwork base case 1 (`Spec k`, under standard Lean axioms):
`P = 1`, `Q = 1 - X`. -/
theorem dwork_rational_base_case_spec_field (k : Type u) [Field k] [Finite k] :
    ∃ P Q : Polynomial ℤ, P.coeff 0 = 1 ∧ Q.coeff 0 = 1 ∧
      (Q.map (Int.castRingHom ℚ)).toPowerSeries *
          (𝟙 (Spec (.of k)) : Spec (.of k) ⟶ Spec (.of k)).hasseWeilZeta =
        (P.map (Int.castRingHom ℚ)).toPowerSeries :=
  ⟨1, 1 - Polynomial.X, by simp, by simp, by
    simpa [mul_comm] using Scheme.Hom.hasseWeilZeta_id_mul_one_sub_X (F := k)⟩

/-- Unconditional Dwork base case 2 (`𝔸¹_k`, under standard Lean axioms):
`P = 1`, `Q = 1 - |k| X`. -/
theorem dwork_rational_base_case_affineLine (k : Type u) [Field k] [Finite k] :
    ∃ P Q : Polynomial ℤ, P.coeff 0 = 1 ∧ Q.coeff 0 = 1 ∧
      (Q.map (Int.castRingHom ℚ)).toPowerSeries *
          (𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k)).hasseWeilZeta =
        (P.map (Int.castRingHom ℚ)).toPowerSeries :=
  ⟨1, 1 - Polynomial.C (Nat.card k : ℤ) * Polynomial.X, by simp, by simp, by
    rw [map_one_sub_C_natCast_mul_X, Polynomial.map_one, Polynomial.coe_one, mul_comm]
    simpa [pow_one] using Scheme.Hom.hasseWeilZeta_affineSpace_mul_one_sub (F := k) 1⟩

/-- Unconditional Dwork base case 3 (`𝔾_{m, k}`, under standard Lean axioms):
`P = 1 - X`, `Q = 1 - |k| X`. -/
theorem dwork_rational_base_case_puncturedAffineLine (k : Type u) [Field k] [Finite k] :
    ∃ P Q : Polynomial ℤ, P.coeff 0 = 1 ∧ Q.coeff 0 = 1 ∧
      (Q.map (Int.castRingHom ℚ)).toPowerSeries * (puncturedAffineLineHom k).hasseWeilZeta =
        (P.map (Int.castRingHom ℚ)).toPowerSeries :=
  ⟨1 - Polynomial.X, 1 - Polynomial.C (Nat.card k : ℤ) * Polynomial.X, by simp, by simp, by
    rw [map_one_sub_C_natCast_mul_X]; simpa using hasseWeilZeta_puncturedAffineLine k⟩

/-- Unconditional Dwork base case 4 (split nodal plane cubic, under standard Lean axioms):
`P = 1`, `Q = 1 - |k| X`. -/
theorem dwork_rational_base_case_nodalCubic (k : Type u) [Field k] [Finite k] :
    ∃ P Q : Polynomial ℤ, P.coeff 0 = 1 ∧ Q.coeff 0 = 1 ∧
      (Q.map (Int.castRingHom ℚ)).toPowerSeries * (nodalCubicToSpec k).hasseWeilZeta =
        (P.map (Int.castRingHom ℚ)).toPowerSeries :=
  ⟨1, 1 - Polynomial.C (Nat.card k : ℤ) * Polynomial.X, by simp, by simp, by
    rw [map_one_sub_C_natCast_mul_X, Polynomial.map_one, Polynomial.coe_one]
    exact hasseWeilZeta_nodalCubic k⟩

/-- Unconditional Dwork base case 5 (`ℙ^n_k` for all `n`, under standard Lean axioms):
`P = 1`, `Q = ∏_{i=0}^n (1 - |k|^i X)`. -/
theorem dwork_rational_base_case_projectiveSpace (k : Type u) [Field k] [Finite k] (n : ℕ) :
    ∃ P Q : Polynomial ℤ, P.coeff 0 = 1 ∧ Q.coeff 0 = 1 ∧
      (Q.map (Int.castRingHom ℚ)).toPowerSeries *
          (projectiveSpace k n ↘ Spec (.of k)).hasseWeilZeta =
        (P.map (Int.castRingHom ℚ)).toPowerSeries := by
  let Q : Polynomial ℤ :=
    ∏ i ∈ Finset.range (n + 1), (1 - Polynomial.C ((Nat.card k ^ i : ℕ) : ℤ) * Polynomial.X)
  refine ⟨1, Q, by simp, by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
      exact Finset.prod_eq_one fun i _ ↦ by simp, ?_⟩
  have hQmap : (Q.map (Int.castRingHom ℚ)).toPowerSeries =
      ∏ i ∈ Finset.range (n + 1), (1 - PowerSeries.C ((Nat.card k : ℚ) ^ i) * PowerSeries.X) := by
    change Polynomial.coeToPowerSeries.ringHom (Q.map (Int.castRingHom ℚ)) = _
    simp only [Q, Polynomial.map_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change ((1 - Polynomial.C ((Nat.card k ^ i : ℕ) : ℤ) * Polynomial.X).map
      (Int.castRingHom ℚ)).toPowerSeries = _
    rw [map_one_sub_C_natCast_mul_X, Nat.cast_pow]
  rw [hQmap, Polynomial.map_one, Polynomial.coe_one]
  exact hasseWeilZeta_projectiveSpace k n

/-- Unconditional Grothendieck–Lefschetz base case 1 (`emptyToSpec k`, all `d`, under standard
Lean axioms): satisfies all four clauses of `grothendieck_lefschetz_trace_formula`. -/
theorem grothendieck_lefschetz_base_case_empty
    (k : Type u) [Field k] [Finite k] (d ℓ : ℕ) [Fact ℓ.Prime] :
    (∀ n : ℕ, FiniteDimensional (AlgebraicClosure ℚ_[ℓ])
      ((geometricBaseChange (emptyToSpec k)).EllAdicCohomologyAlgClosed ℓ n)) ∧
    (∀ n : ℕ, 2 * d < n →
      Subsingleton ((geometricBaseChange (emptyToSpec k)).EllAdicCohomologyAlgClosed ℓ n)) ∧
    (∀ i : Fin (2 * d + 1),
      Module.finrank (AlgebraicClosure ℚ_[ℓ])
        ((geometricBaseChange (emptyToSpec k)).EllAdicCohomologyAlgClosed ℓ (2 * d - i.1)) =
      Module.finrank (AlgebraicClosure ℚ_[ℓ])
        ((geometricBaseChange (emptyToSpec k)).EllAdicCohomologyAlgClosed ℓ i.1)) ∧
    (∀ m : ℕ, 1 ≤ m →
      ((emptyToSpec k).extensionPointCount m : AlgebraicClosure ℚ_[ℓ]) =
        ∑ i : Fin (2 * d + 1),
          (-1 : AlgebraicClosure ℚ_[ℓ]) ^ i.1 *
            LinearMap.trace (AlgebraicClosure ℚ_[ℓ]) _
              ((geometricFrobeniusEnd (emptyToSpec k) ℓ i.1) ^ m)) := by
  have hempty_punit : IsEmpty (Spec (.of PUnit.{u + 1})) :=
    ⟨fun x ↦ x.asIdeal.ne_top_iff_one.mp x.isPrime.ne_top
      (Subsingleton.elim (1 : PUnit.{u + 1}) 0 ▸ x.asIdeal.zero_mem)⟩
  have : IsEmpty (geometricBaseChange (emptyToSpec k)) :=
    ⟨fun x ↦ hempty_punit.false ((pullback.fst (emptyToSpec k) _) x)⟩
  have hsub (n : ℕ) :
      Subsingleton ((geometricBaseChange (emptyToSpec k)).EllAdicCohomologyAlgClosed ℓ n) :=
    Scheme.instSubsingletonEllAdicCohomologyAlgClosedOfIsEmpty _ _ _
  refine ⟨fun n ↦ by have := hsub n; exact ⟨⟨∅, by ext v; simp [Subsingleton.elim v 0]⟩⟩,
    fun n _ ↦ hsub n, fun i ↦ by
      have := hsub (2 * d - i.1); have := hsub i.1
      rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton],
    fun m hm ↦ ?_⟩
  rw [show (emptyToSpec k).extensionPointCount m = 0 from by
      let : CharP k (ringChar k) := ringChar.charP k; let : NeZero m := ⟨by omega⟩
      rw [(emptyToSpec k).extensionPointCount_of_neZero m, ← Scheme.Hom.natCard_rationalPoint]
      have : IsEmpty ((emptyToSpec k).RationalPoint
          (ULift.{u} (FiniteField.Extension k (ringChar k) m))) :=
        ⟨fun p ↦ hempty_punit.false (p.1 (IsLocalRing.closedPoint _))⟩
      exact Nat.card_of_isEmpty, Nat.cast_zero]
  exact (Finset.sum_eq_zero fun i _ ↦ by
    have := hsub i.1
    rw [show (geometricFrobeniusEnd (emptyToSpec k) ℓ i.1) ^ m = 0 from
      LinearMap.ext fun _ ↦ Subsingleton.elim _ _, map_zero, mul_zero]).symm

/-- Unconditional Grothendieck–Lefschetz base case 2 (`Spec k`, `d = 0`, under standard Lean
axioms): finite-dimensionality in degree `0`, Poincaré symmetry `b_0 = b_0`, and the `d = 0` trace
formula `1 = Tr(F^m | H^0)`. -/
theorem grothendieck_lefschetz_base_case_spec_field_zero
    (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime] :
    FiniteDimensional (AlgebraicClosure ℚ_[ℓ])
      ((geometricBaseChange (𝟙 (Spec (.of k)))).EllAdicCohomologyAlgClosed ℓ 0) ∧
    (∀ i : Fin (2 * 0 + 1),
      Module.finrank (AlgebraicClosure ℚ_[ℓ])
        ((geometricBaseChange (𝟙 (Spec (.of k)))).EllAdicCohomologyAlgClosed ℓ (2 * 0 - i.1)) =
      Module.finrank (AlgebraicClosure ℚ_[ℓ])
        ((geometricBaseChange (𝟙 (Spec (.of k)))).EllAdicCohomologyAlgClosed ℓ i.1)) ∧
    (∀ m : ℕ, 1 ≤ m →
      ((𝟙 (Spec (.of k)) : Spec (.of k) ⟶ Spec (.of k)).extensionPointCount m :
          AlgebraicClosure ℚ_[ℓ]) =
        ∑ i : Fin (2 * 0 + 1),
          (-1 : AlgebraicClosure ℚ_[ℓ]) ^ i.1 *
            LinearMap.trace (AlgebraicClosure ℚ_[ℓ]) _
              ((geometricFrobeniusEnd (𝟙 (Spec (.of k))) ℓ i.1) ^ m)) := by
  have hfin : FiniteDimensional (AlgebraicClosure ℚ_[ℓ])
      ((geometricBaseChange (𝟙 (Spec (.of k)))).EllAdicCohomologyAlgClosed ℓ 0) :=
    ((Scheme.ellAdicCohomologyAlgClosedIsoOfIso (geometricBaseChangeSpecFieldIso k) ℓ 0).symm.trans
      (Scheme.ellAdicCohomologyAlgClosedZeroSpecFieldLinearEquiv
        (AlgebraicClosure k) ℓ)).symm.finiteDimensional
  refine ⟨hfin, fun i ↦ by fin_cases i; rfl, fun m hm ↦ ?_⟩
  rw [Scheme.Hom.extensionPointCount_id (by omega), Nat.cast_one, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_mul]
  rw [geometricFrobeniusEnd_def, geometricFrobenius_spec_field,
    Scheme.Hom.ellAdicCohomologyAlgClosedPullback_id, Module.End.one_eq_id.symm, one_pow,
    Module.End.one_eq_id, LinearMap.trace_id, finrank_ellAdicCohomologyAlgClosed_zero_spec_field,
    Nat.cast_one]

-- Non-degenerate universe-polymorphic joint-hypothesis witness for
-- `grothendieck_lefschetz_trace_formula` (under standard Lean axioms): the étale double cover
-- `Spec (k × k) ⟶ Spec k` over `k = ULift.{u} (ZMod 2)` at `d = 0`, `ℓ = 3`.
private example :
    ∃ (k : Type u) (_ : Field k) (_ : Finite k) (X : Scheme.{u}) (d : ℕ)
      (a : X ⟶ Spec (.of k)) (_ : IsProper a) (_ : SmoothOfRelativeDimension d a)
      (ℓ : ℕ) (_ : Fact ℓ.Prime),
      Nonempty X ∧ Nontrivial X ∧ (ℓ : k) ≠ 0 := by
  let k := ULift.{u} (ZMod 2)
  let a : Spec (.of (k × k)) ⟶ Spec (.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k (k × k)))
  have hfin : IsFinite a :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have hprop : IsProper a := inferInstance
  have hsm0 : Algebra.SmoothOfRelativeDimension 0 k (k × k) :=
    (Algebra.smoothOfRelativeDimension_prod_iff).mpr ⟨inferInstance, inferInstance⟩
  have hsm : SmoothOfRelativeDimension 0 a :=
    HasRingHomProperty.Spec_iff.mpr
      (RingHom.smoothOfRelativeDimension_iff_locally.mp
        (RingHom.smoothOfRelativeDimension_algebraMap.mpr hsm0))
  have hprime : Fact (3 : ℕ).Prime := ⟨by decide⟩
  have h3ne : ((3 : ℕ) : k) ≠ 0 := by
    intro h
    have h' : ((3 : ℕ) : ZMod 2) = 0 := congrArg ULift.down h
    exact absurd h' (by decide)
  have hp1 : (RingHom.ker (RingHom.fst k k)).IsPrime :=
    RingHom.ker_isPrime (RingHom.fst k k)
  have hp2 : (RingHom.ker (RingHom.snd k k)).IsPrime :=
    RingHom.ker_isPrime (RingHom.snd k k)
  have hne : (⟨RingHom.ker (RingHom.fst k k), hp1⟩ : PrimeSpectrum (k × k)) ≠
      ⟨RingHom.ker (RingHom.snd k k), hp2⟩ := by
    intro h
    have hmem : ((0 : k), (1 : k)) ∈ RingHom.ker (RingHom.snd k k) := by
      have : RingHom.ker (RingHom.fst k k) = RingHom.ker (RingHom.snd k k) :=
        congrArg PrimeSpectrum.asIdeal h
      rw [← this]
      simp [RingHom.mem_ker]
    simp [RingHom.mem_ker] at hmem
  exact ⟨k, inferInstance, inferInstance, Spec (.of (k × k)), 0, a, hprop, hsm, 3, hprime,
    ⟨⟨RingHom.ker (RingHom.fst k k), hp1⟩⟩, ⟨_, _, hne⟩, h3ne⟩

end AlgebraicGeometry
