/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Convex.Sequence.Envelope
public import Mathlib.FieldTheory.Separable

import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Finset.Max
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import TauCeti.Analysis.Convex.Sequence.Face

/-!
# `Φ`-Adic Expansions, `Φ`-Newton Polygons, Residual Polynomials, and Ore Regularity

This module develops the combinatorial and valuation-theoretic framework of Ore's `Φ`-Newton
polygon method for polynomials `f ∈ ℤ[X]` at a rational prime `p`, proved entirely under
standard Lean axioms.

## Main definitions

* `PaperLib.NumberTheory.RamanujanOreDumas.phiAdicCoeff`: canonical `Φ`-adic expansion
  coefficients `a_j` in `f = ∑_j a_j Φ^j` with `deg(a_j) < deg(Φ)`.
* `PaperLib.NumberTheory.RamanujanOreDumas.gaussPadicValNat`,
  `PaperLib.NumberTheory.RamanujanOreDumas.gaussPadicVal`,
  `PaperLib.NumberTheory.RamanujanOreDumas.divPowPrime`: Gauss `p`-adic valuation and
  coefficientwise division by `p^m` on `ℤ[X]`.
* `PaperLib.NumberTheory.RamanujanOreDumas.phiNewtonPolygon`,
  `PaperLib.NumberTheory.RamanujanOreDumas.PhiNewtonSide`,
  `PaperLib.NumberTheory.RamanujanOreDumas.phiResidualPoly`: the `Φ`-Newton polygon as a lower
  convex envelope, its negative-slope sides, and their residual polynomials.
* `PaperLib.NumberTheory.RamanujanOreDumas.IsPhiRegular`,
  `PaperLib.NumberTheory.RamanujanOreDumas.IsPRegular`,
  `PaperLib.NumberTheory.RamanujanOreDumas.OreFactorTriple`: `Φ`-regularity, `p`-regularity, and
  Ore factorization triples.

## Main results

* `PaperLib.NumberTheory.RamanujanOreDumas.sum_phiAdicCoeff_mul_pow`: canonical `Φ`-adic
  expansion identity.
* `PaperLib.NumberTheory.RamanujanOreDumas.phiResidualPoly_natDegree` and
  `PaperLib.NumberTheory.RamanujanOreDumas.phiNewtonSide_supporting_line`: degree, endpoint
  integrality, and supporting-line characterization of negative-slope sides.
* `PaperLib.NumberTheory.RamanujanOreDumas.sum_phiNewtonSide_length_eq_multiplicity`: exact
  multiplicity sum `∑_S S.deg * S.e = v_φ(f mod p)`.

## References

* Ø. Ore, *Newtonsche Polygone in der Theorie der algebraischen Körper*, Math. Ann. 99 (1928),
  84--117.
* J. Montes, E. Nart, *On a theorem of Ore*, J. Algebra 146 (1992), 318--334,
  doi:10.1016/0021-8693(92)90071-s.
* J. Guàrdia, J. Montes, E. Nart, *Newton polygons of higher order in algebraic number theory*,
  Trans. Amer. Math. Soc. 364 (2012), 361--416, doi:10.1090/s0002-9947-2011-05442-5.
* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992] (1999), Springer,
  doi:10.1007/978-3-662-03983-0.
* [H. Cohen, *A Course in Computational Algebraic Number Theory*][cohen1993] (1993), Springer,
  doi:10.1007/978-3-662-02945-9.
-/

open scoped Polynomial
open Polynomial (X C)

namespace PaperLib.NumberTheory.RamanujanOreDumas

public section

private noncomputable abbrev modP (p : ℕ) : ℤ[X] →+* (ZMod p)[X] :=
  Polynomial.mapRingHom (Int.castRingHom (ZMod p))

private noncomputable def phiAdicStep (Φ : ℤ[X]) : ℕ → ℤ[X] → ℤ[X]
  | 0, f => f %ₘ Φ
  | j + 1, f => phiAdicStep Φ j (f /ₘ Φ)

/-- The `j`-th coefficient polynomial `a_j` in the canonical `Φ`-adic expansion
`f = ∑_j a_j * Φ ^ j` with `deg(a_j) < deg(Φ)` for a monic polynomial `Φ ∈ ℤ[X]`. -/
noncomputable def phiAdicCoeff (Φ f : ℤ[X]) (j : ℕ) : ℤ[X] := phiAdicStep Φ j f

/-- Base step of the canonical `Φ`-adic expansion: `phiAdicCoeff Φ f 0 = f %ₘ Φ`. -/
@[simp] theorem phiAdicCoeff_zero (Φ f : ℤ[X]) : phiAdicCoeff Φ f 0 = f %ₘ Φ := by rfl

/-- Recursive step of the canonical `Φ`-adic expansion:
`phiAdicCoeff Φ f (j + 1) = phiAdicCoeff Φ (f /ₘ Φ) j`. -/
@[simp] theorem phiAdicCoeff_succ (Φ f : ℤ[X]) (j : ℕ) :
    phiAdicCoeff Φ f (j + 1) = phiAdicCoeff Φ (f /ₘ Φ) j := by rfl

/-- Every `Φ`-adic coefficient has degree strictly less than `Φ.natDegree` when `Φ` is monic of
positive degree. -/
theorem phiAdicCoeff_natDegree_lt {Φ : ℤ[X]} (hΦ : Φ.Monic) (hdeg : 0 < Φ.natDegree)
    (f : ℤ[X]) (j : ℕ) : (phiAdicCoeff Φ f j).natDegree < Φ.natDegree := by
  induction j generalizing f with
  | zero =>
    by_cases h0 : f %ₘ Φ = 0
    · simpa [h0] using hdeg
    · exact Polynomial.natDegree_modByMonic_lt f hΦ fun h1 ↦ by
        rw [h1, Polynomial.natDegree_one] at hdeg; omega
  | succ _ ih => exact ih (f /ₘ Φ)

/-- Vanishing of high-index `Φ`-adic coefficients whenever `f.natDegree < j * Φ.natDegree`. -/
theorem phiAdicCoeff_eq_zero_of_lt {Φ : ℤ[X]} (hΦ : Φ.Monic) (hdeg : 0 < Φ.natDegree)
    {f : ℤ[X]} {j : ℕ} (hj : f.natDegree < j * Φ.natDegree) : phiAdicCoeff Φ f j = 0 := by
  induction j generalizing f with
  | zero => simp at hj
  | succ j ih =>
    rw [phiAdicCoeff_succ]
    by_cases hq : f /ₘ Φ = 0
    · rw [hq]; clear ih hj; induction j with
      | zero => simp [Polynomial.zero_modByMonic]
      | succ _ ihk => simpa [Polynomial.zero_divByMonic] using ihk
    · refine ih ?_; rw [Polynomial.natDegree_divByMonic f hΦ]; rw [Nat.add_mul, one_mul] at hj
      rcases eq_or_ne j 0 with rfl | hj0
      · exfalso; apply hq; rw [Polynomial.divByMonic_eq_zero_iff hΦ]
        rcases eq_or_ne f 0 with rfl | hf0
        · rw [Polynomial.degree_zero, Polynomial.degree_eq_natDegree hΦ.ne_zero]
          exact WithBot.bot_lt_coe _
        · rw [Polynomial.degree_eq_natDegree hf0, Polynomial.degree_eq_natDegree hΦ.ne_zero]
          exact WithBot.coe_lt_coe.mpr (by simpa using hj)
      · have := Nat.mul_pos (Nat.pos_of_ne_zero hj0) hdeg; omega

/-- Reconstruction identity for the canonical `Φ`-adic expansion:
`∑_{j = 0}^{deg f} phiAdicCoeff Φ f j * Φ ^ j = f`. -/
theorem sum_phiAdicCoeff_mul_pow {Φ : ℤ[X]} (hΦ : Φ.Monic) (hdeg : 0 < Φ.natDegree) (f : ℤ[X]) :
    ∑ j ∈ Finset.range (f.natDegree + 1), phiAdicCoeff Φ f j * Φ ^ j = f := by
  suffices h : ∀ n (g : ℤ[X]), g.natDegree ≤ n →
      ∑ j ∈ Finset.range (n + 1), phiAdicCoeff Φ g j * Φ ^ j = g from h f.natDegree f le_rfl
  intro n; induction n with
  | zero =>
    intro g hg
    have hmod : g %ₘ Φ = g := (Polynomial.modByMonic_eq_self_iff hΦ).mpr <| by
      rcases eq_or_ne g 0 with rfl | hg0
      · rw [Polynomial.degree_zero, Polynomial.degree_eq_natDegree hΦ.ne_zero]
        exact WithBot.bot_lt_coe _
      · rw [Polynomial.degree_eq_natDegree hg0, Polynomial.degree_eq_natDegree hΦ.ne_zero]
        exact WithBot.coe_lt_coe.mpr (Nat.lt_of_le_of_lt hg hdeg)
    simp [hmod]
  | succ n ih =>
    intro g hg; rw [Finset.sum_range_succ', phiAdicCoeff_zero, pow_zero, mul_one]
    have hsum : ∑ k ∈ Finset.range (n + 1), phiAdicCoeff Φ g (k + 1) * Φ ^ (k + 1) =
        Φ * ∑ k ∈ Finset.range (n + 1), phiAdicCoeff Φ (g /ₘ Φ) k * Φ ^ k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [phiAdicCoeff_succ]; ring
    rw [hsum, ih (g /ₘ Φ) (by rw [Polynomial.natDegree_divByMonic g hΦ]; omega),
      add_comm, Polynomial.modByMonic_add_div g Φ]

/-- Natural-valued Gauss `p`-adic valuation of an integer polynomial `g ∈ ℤ[X]`, equal to `0` at
`0` and `min_{k ∈ g.support} v_p(g.coeff k)` otherwise. -/
noncomputable def gaussPadicValNat (p : ℕ) (g : ℤ[X]) : ℕ :=
  if h : g = 0 then 0 else (g.support.image fun k ↦ padicValInt p (g.coeff k)).min'
    (by simpa [Polynomial.support_nonempty] using h)

/-- The Gauss `p`-adic valuation of an integer polynomial `g ∈ ℤ[X]`, taking the value `⊤` at `0`
and `min_{k : coeff k g ≠ 0} v_p(coeff k g)` otherwise. -/
noncomputable def gaussPadicVal (p : ℕ) (g : ℤ[X]) : WithTop ℝ :=
  if g = 0 then ⊤ else ((gaussPadicValNat p g : ℕ) : WithTop ℝ)

/-- The Gauss `p`-adic valuation of the zero polynomial is `⊤`. -/
@[simp] theorem gaussPadicVal_zero (p : ℕ) : gaussPadicVal p 0 = ⊤ := by simp [gaussPadicVal]

/-- For a nonzero polynomial `g ∈ ℤ[X]`, `gaussPadicVal p g` equals `gaussPadicValNat p g`. -/
theorem gaussPadicVal_of_ne_zero (p : ℕ) {g : ℤ[X]} (hg : g ≠ 0) :
    gaussPadicVal p g = ((gaussPadicValNat p g : ℕ) : WithTop ℝ) := by simp [gaussPadicVal, hg]

/-- The natural-valued Gauss `p`-adic valuation of the constant polynomial `C (p : ℤ)` is `1`
for any prime `p`. -/
theorem gaussPadicValNat_C_prime (p : ℕ) [Fact p.Prime] :
    gaussPadicValNat p (C (p : ℤ)) = 1 := by
  have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hne : (C (p : ℤ) : ℤ[X]) ≠ 0 := Polynomial.C_ne_zero.mpr hp0
  simp only [gaussPadicValNat, hne, ↓reduceDIte, Polynomial.support_C hp0,
    Finset.image_singleton, Finset.min'_singleton, Polynomial.coeff_C_zero]
  exact padicValInt.self (Fact.out : p.Prime).one_lt

/-- Exact quotient of an integer polynomial `g ∈ ℤ[X]` by `p ^ m` taken coefficientwise. -/
noncomputable def divPowPrime (p m : ℕ) (g : ℤ[X]) : ℤ[X] :=
  ∑ k ∈ g.support, C (g.coeff k / (p : ℤ) ^ m) * X ^ k

private lemma gaussPadicValNat_le_padicValInt {p : ℕ} {g : ℤ[X]} (hg : g ≠ 0) {k : ℕ}
    (hk : g.coeff k ≠ 0) : gaussPadicValNat p g ≤ padicValInt p (g.coeff k) := by
  simp only [gaussPadicValNat, hg, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨k, Polynomial.mem_support_iff.mpr hk, rfl⟩)

/-- Scaling `divPowPrime p m g` by `C (p ^ m)` recovers `g` whenever `m ≤ gaussPadicValNat p g`. -/
theorem C_pow_mul_divPowPrime {p : ℕ} [Fact p.Prime] {g : ℤ[X]} {m : ℕ}
    (hm : g ≠ 0 → m ≤ gaussPadicValNat p g) : C ((p : ℤ) ^ m) * divPowPrime p m g = g := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp [divPowPrime]
  · unfold divPowPrime; rw [Finset.mul_sum, Finset.sum_congr rfl fun k hk ↦ by
      have hdvd : (p : ℤ) ^ m ∣ g.coeff k := (padicValInt_dvd_iff m (g.coeff k)).mpr
        (Or.inr ((hm hg).trans (gaussPadicValNat_le_padicValInt hg
          (Polynomial.mem_support_iff.mp hk))))
      rw [← mul_assoc, ← map_mul, Int.mul_ediv_cancel' hdvd],
      ← Polynomial.as_sum_support_C_mul_X_pow g]

/-- Coefficient formula for `divPowPrime p m g`. -/
theorem divPowPrime_coeff {p m : ℕ} (g : ℤ[X]) (k : ℕ) :
    (divPowPrime p m g).coeff k = g.coeff k / (p : ℤ) ^ m := by
  unfold divPowPrime; change (Polynomial.lcoeff ℤ k) _ = _; rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
    Polynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · simp [not_not.mp h]

/-- Dividing by a power of `p` does not increase the degree of an integer polynomial. -/
theorem divPowPrime_natDegree_le (p m : ℕ) (g : ℤ[X]) :
    (divPowPrime p m g).natDegree ≤ g.natDegree :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [divPowPrime_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hk, Int.zero_ediv]

/-- If `m < gaussPadicValNat p g` for a nonzero `g ∈ ℤ[X]`, then `divPowPrime p m g mod p = 0`. -/
theorem divPowPrime_map_eq_zero_of_lt {p m : ℕ} [Fact p.Prime] {g : ℤ[X]} (hg : g ≠ 0)
    (hm : m < gaussPadicValNat p g) :
    (divPowPrime p m g).map (Int.castRingHom (ZMod p)) = 0 := by
  ext k; rw [Polynomial.coeff_map, Polynomial.coeff_zero, divPowPrime_coeff, eq_intCast,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  by_cases hk : g.coeff k = 0
  · simp [hk]
  · have := gaussPadicValNat_le_padicValInt (p := p) hg hk
    rcases (padicValInt_dvd_iff (m + 1) (g.coeff k)).mpr
      (Or.inr (show m + 1 ≤ padicValInt p (g.coeff k) by omega)) with ⟨t, ht⟩
    exact ⟨t, by rw [ht, pow_succ, mul_assoc, Int.mul_ediv_cancel_left _
      (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))]⟩

/-- Dividing a nonzero polynomial `g ∈ ℤ[X]` by its full Gauss content `p ^ gaussPadicValNat p g`
yields a polynomial whose reduction modulo `p` is nonzero. -/
theorem divPowPrime_map_ne_zero {p : ℕ} [Fact p.Prime] {g : ℤ[X]} (hg : g ≠ 0) :
    (divPowPrime p (gaussPadicValNat p g) g).map (Int.castRingHom (ZMod p)) ≠ 0 := by
  rcases Finset.mem_image.mp (Finset.min'_mem (g.support.image fun k ↦ padicValInt p (g.coeff k))
    (by simpa [Polynomial.support_nonempty] using hg)) with ⟨k, hk, hkeq⟩
  have hk0 : g.coeff k ≠ 0 := Polynomial.mem_support_iff.mp hk
  have hkeq' : padicValInt p (g.coeff k) = gaussPadicValNat p g := by
    simpa [gaussPadicValNat, hg] using hkeq
  intro h0; have hc := congrArg (fun q : (ZMod p)[X] ↦ q.coeff k) h0
  rw [Polynomial.coeff_map, Polynomial.coeff_zero, divPowPrime_coeff,
    eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hc
  rcases hc with ⟨t, ht⟩
  have hdvd1 : (p : ℤ) ^ (gaussPadicValNat p g + 1) ∣ g.coeff k := ⟨t, by
    rw [← Int.mul_ediv_cancel' ((padicValInt_dvd_iff _ _).mpr (Or.inr hkeq'.ge)), ht]; ring⟩
  have := ((padicValInt_dvd_iff _ _).mp hdvd1).resolve_left hk0; omega

/-- The Gauss `p`-adic valuation of `g ∈ ℤ[X]` vanishes if and only if `g mod p ≠ 0`. -/
theorem gaussPadicVal_eq_zero_iff (p : ℕ) [Fact p.Prime] (g : ℤ[X]) :
    gaussPadicVal p g = 0 ↔ g.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp [gaussPadicVal]
  · rw [gaussPadicVal_of_ne_zero p hg,
      show (((gaussPadicValNat p g : ℕ) : WithTop ℝ) = 0 ↔ gaussPadicValNat p g = 0) from
        ⟨fun h ↦ by exact_mod_cast WithTop.coe_eq_coe.mp h, fun h ↦ by simp [h]⟩]
    refine ⟨fun h0 ↦ ?_, fun hmap ↦ ?_⟩
    · have hdiv0 : divPowPrime p 0 g = g := by
        simpa using C_pow_mul_divPowPrime (p := p) (g := g) (m := 0) (fun _ ↦ Nat.zero_le _)
      simpa [h0, hdiv0] using divPowPrime_map_ne_zero (p := p) hg
    · by_contra hpos; apply hmap; ext k
      rw [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast,
        ZMod.intCast_zmod_eq_zero_iff_dvd]
      rcases eq_or_ne (g.coeff k) 0 with hk | hk
      · simp [hk]
      · simpa using (padicValInt_dvd_iff 1 (g.coeff k)).mpr
          (Or.inr ((Nat.pos_of_ne_zero hpos).trans_le (gaussPadicValNat_le_padicValInt hg hk)))

/-- The `Φ`-Newton polygon of `f ∈ ℤ[X]` at `p`, defined as the lower convex envelope of the
sequence `j ↦ gaussPadicVal p (phiAdicCoeff Φ f j)`. -/
noncomputable def phiNewtonPolygon (p : ℕ) (Φ f : ℤ[X]) : ℕ → WithTop ℝ :=
  TauCeti.lowerConvexEnvelope fun j ↦ gaussPadicVal p (phiAdicCoeff Φ f j)

/-- Unfolding identity for `phiNewtonPolygon`. -/
theorem phiNewtonPolygon_def (p : ℕ) (Φ f : ℤ[X]) :
    phiNewtonPolygon p Φ f =
      TauCeti.lowerConvexEnvelope fun j ↦ gaussPadicVal p (phiAdicCoeff Φ f j) := by rfl

/-- Admissibility of the `Φ`-adic Gauss valuation sequence for the lower convex envelope. -/
theorem isAdmissible_phiAdicVal {p : ℕ} {Φ : ℤ[X]} (hΦ : Φ.Monic) (hdeg : 0 < Φ.natDegree)
    (f : ℤ[X]) : TauCeti.IsAdmissible (fun j ↦ gaussPadicVal p (phiAdicCoeff Φ f j)) :=
  TauCeti.isAdmissible_of_forall_gt (p := f.natDegree) fun _ hn ↦ by
    rw [phiAdicCoeff_eq_zero_of_lt hΦ hdeg (by nlinarith), gaussPadicVal_zero]

/-- A negative-slope side of the `Φ`-Newton polygon of `f` at the prime `p`, identified by its
reduced negative slope `-h / e` (`h > 0`, `e > 0`, `gcd(h, e) = 1`) occurring on at least one
finite unit edge of `phiNewtonPolygon p Φ f`. -/
@[ext]
structure PhiNewtonSide (p : ℕ) (Φ f : ℤ[X]) where
  /-- Numerator of the negative slope `-h / e`. -/
  h : ℕ
  /-- Ramification denominator of the negative slope `-h / e`. -/
  e : ℕ
  /-- Positivity of `h`. -/
  h_pos : 0 < h
  /-- Positivity of `e`. -/
  e_pos : 0 < e
  /-- Coprimality of `h` and `e`. -/
  coprime_he : Nat.Coprime h e
  /-- Existence of a finite unit edge of `phiNewtonPolygon p Φ f` with slope `-h / e`. -/
  exists_edge : ∃ n ∈ TauCeti.finiteEdges (phiNewtonPolygon p Φ f),
    TauCeti.unitSlope (phiNewtonPolygon p Φ f) n = -(h : ℝ) / e

/-- Left abscissa of a negative-slope side `S`. -/
noncomputable def PhiNewtonSide.x₀ {p : ℕ} {Φ f : ℤ[X]} (S : PhiNewtonSide p Φ f) : ℕ :=
  sInf {k : ℕ | k ∈ TauCeti.finiteEdges (phiNewtonPolygon p Φ f) ∧
    TauCeti.unitSlope (phiNewtonPolygon p Φ f) k = -(S.h : ℝ) / S.e}

/-- Right abscissa of a negative-slope side `S`. -/
noncomputable def PhiNewtonSide.x₁ {p : ℕ} {Φ f : ℤ[X]} (S : PhiNewtonSide p Φ f) : ℕ :=
  sSup {k : ℕ | k ∈ TauCeti.finiteEdges (phiNewtonPolygon p Φ f) ∧
    TauCeti.unitSlope (phiNewtonPolygon p Φ f) k = -(S.h : ℝ) / S.e} + 1

/-- Left ordinate `v_p(a_{x₀})` of a negative-slope side `S`. -/
noncomputable def PhiNewtonSide.y₀ {p : ℕ} {Φ f : ℤ[X]} (S : PhiNewtonSide p Φ f) : ℕ :=
  gaussPadicValNat p (phiAdicCoeff Φ f S.x₀)

/-- Degree `(x₁ - x₀) / e` of the residual polynomial attached to `S`. -/
noncomputable def PhiNewtonSide.deg {p : ℕ} {Φ f : ℤ[X]} (S : PhiNewtonSide p Φ f) : ℕ :=
  (S.x₁ - S.x₀) / S.e

/-- Unfolding identity for `PhiNewtonSide.y₀`. -/
theorem PhiNewtonSide.y₀_def {p : ℕ} {Φ f : ℤ[X]} (S : PhiNewtonSide p Φ f) :
    S.y₀ = gaussPadicValNat p (phiAdicCoeff Φ f S.x₀) := by rfl

/-- Unfolding identity for `PhiNewtonSide.deg`. -/
theorem PhiNewtonSide.deg_def {p : ℕ} {Φ f : ℤ[X]} (S : PhiNewtonSide p Φ f) :
    S.deg = (S.x₁ - S.x₀) / S.e := by rfl

/-- The residual polynomial `R_S(f)` over `(ZMod p)[X] ⧸ ⟨Φ mod p⟩` attached to a negative-slope
side `S` of the `Φ`-Newton polygon of `f`. -/
noncomputable def phiResidualPoly (p : ℕ) (Φ f : ℤ[X]) (S : PhiNewtonSide p Φ f) :
    ((ZMod p)[X] ⧸ Ideal.span {Φ.map (Int.castRingHom (ZMod p))})[X] :=
  ∑ r ∈ Finset.range (S.deg + 1),
    C (Ideal.Quotient.mk (Ideal.span {Φ.map (Int.castRingHom (ZMod p))})
      ((divPowPrime p (S.y₀ - r * S.h)
        (phiAdicCoeff Φ f (S.x₀ + r * S.e))).map (Int.castRingHom (ZMod p)))) * X ^ r

/-- Unfolding identity for `phiResidualPoly`. -/
theorem phiResidualPoly_def (p : ℕ) (Φ f : ℤ[X]) (S : PhiNewtonSide p Φ f) :
    phiResidualPoly p Φ f S = ∑ r ∈ Finset.range (S.deg + 1),
      C (Ideal.Quotient.mk (Ideal.span {Φ.map (Int.castRingHom (ZMod p))})
        ((divPowPrime p (S.y₀ - r * S.h)
          (phiAdicCoeff Φ f (S.x₀ + r * S.e))).map (Int.castRingHom (ZMod p)))) * X ^ r := by rfl

/-- A polynomial `f ∈ ℤ[X]` is `Φ`-regular at `p` if every negative-slope side of its `Φ`-Newton
polygon has a separable residual polynomial over `(ZMod p)[X] ⧸ ⟨Φ mod p⟩`. -/
def IsPhiRegular (p : ℕ) (Φ f : ℤ[X]) : Prop :=
  ∀ S : PhiNewtonSide p Φ f, (phiResidualPoly p Φ f S).Separable

/-- Characterization of `IsPhiRegular`. -/
theorem isPhiRegular_iff (p : ℕ) (Φ f : ℤ[X]) :
    IsPhiRegular p Φ f ↔ ∀ S : PhiNewtonSide p Φ f, (phiResidualPoly p Φ f S).Separable := by
  rfl

/-- A polynomial `f ∈ ℤ[X]` is `p`-regular with respect to a family `Φ` of monic lifts of the
monic irreducible factors of `f mod p` if each lift `Φ φ` satisfies `f %ₘ Φ φ ≠ 0` and `f` is
`(Φ φ)`-regular at `p`. -/
def IsPRegular (p : ℕ) (f : ℤ[X]) (Φ : (ZMod p)[X] → ℤ[X]) : Prop :=
  ∀ φ : (ZMod p)[X], φ.Monic → Irreducible φ → φ ∣ f.map (Int.castRingHom (ZMod p)) →
    (Φ φ).Monic ∧ (Φ φ).map (Int.castRingHom (ZMod p)) = φ ∧
      phiAdicCoeff (Φ φ) f 0 ≠ 0 ∧ IsPhiRegular p (Φ φ) f

/-- Characterization of `IsPRegular`. -/
theorem isPRegular_iff (p : ℕ) (f : ℤ[X]) (Φ : (ZMod p)[X] → ℤ[X]) :
    IsPRegular p f Φ ↔
      ∀ φ : (ZMod p)[X], φ.Monic → Irreducible φ → φ ∣ f.map (Int.castRingHom (ZMod p)) →
        (Φ φ).Monic ∧ (Φ φ).map (Int.castRingHom (ZMod p)) = φ ∧
          phiAdicCoeff (Φ φ) f 0 ≠ 0 ∧ IsPhiRegular p (Φ φ) f := by
  rfl

/-- Ore prime-factorization triples `(φ, S, ψ)` attached to `f ∈ ℤ[X]` at `p` with lift family
`Φ`: `φ` is a monic irreducible factor of `f mod p`, `S` is a negative-slope side of
`N_{Φ φ}(f)`, and `ψ` is a monic irreducible factor of the residual polynomial `R_S(f)`. -/
structure OreFactorTriple (p : ℕ) (f : ℤ[X]) (Φ : (ZMod p)[X] → ℤ[X]) where
  /-- Monic irreducible factor of `f mod p`. -/
  φ : (ZMod p)[X]
  /-- `φ` is monic. -/
  φ_monic : φ.Monic
  /-- `φ` is irreducible over `ZMod p`. -/
  φ_irred : Irreducible φ
  /-- `φ` divides `f mod p`. -/
  φ_dvd : φ ∣ f.map (Int.castRingHom (ZMod p))
  /-- Negative-slope side of the `(Φ φ)`-Newton polygon of `f`. -/
  side : PhiNewtonSide p (Φ φ) f
  /-- Monic irreducible factor of the residual polynomial `R_S(f)`. -/
  ψ : ((ZMod p)[X] ⧸ Ideal.span {(Φ φ).map (Int.castRingHom (ZMod p))})[X]
  /-- `ψ` is monic. -/
  ψ_monic : ψ.Monic
  /-- `ψ` is irreducible. -/
  ψ_irred : Irreducible ψ
  /-- `ψ` divides `R_S(f)`. -/
  ψ_dvd : ψ ∣ phiResidualPoly p (Φ φ) f side

/-- Extensionality for `OreFactorTriple`: two triples with equal `φ`, `side`, and `ψ` coincide. -/
theorem oreFactorTriple_ext {p : ℕ} {f : ℤ[X]} {Φ : (ZMod p)[X] → ℤ[X]}
    {ω₁ ω₂ : OreFactorTriple p f Φ}
    (hφ : ω₁.φ = ω₂.φ) (hS : hφ ▸ ω₁.side = ω₂.side) (hψ : HEq ω₁.ψ ω₂.ψ) : ω₁ = ω₂ := by
  cases ω₁; cases ω₂; dsimp at hφ hS hψ; subst hφ; subst hS; cases hψ; rfl

/-- Two negative-slope sides of the same `Φ`-Newton polygon with equal real slopes are equal. -/
theorem phiNewtonSide_eq_of_slope {p : ℕ} {Φ f : ℤ[X]} {S₁ S₂ : PhiNewtonSide p Φ f}
    (hs : (-(S₁.h : ℝ)) / S₁.e = (-(S₂.h : ℝ)) / S₂.e) : S₁ = S₂ := by
  have h1 := congrArg (fun r : ℝ ↦ -r * (S₁.e * S₂.e)) hs
  have : (S₁.e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr S₁.e_pos.ne'
  have : (S₂.e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr S₂.e_pos.ne'
  field_simp at h1
  have hmul : S₁.h * S₂.e = S₂.h * S₁.e := by
    exact_mod_cast (show (S₁.h : ℝ) * S₂.e = S₂.h * S₁.e by linarith)
  have heq : S₁.e = S₂.e := Nat.dvd_antisymm
    (S₁.coprime_he.symm.dvd_of_dvd_mul_left ⟨S₂.h, by linarith⟩)
    (S₂.coprime_he.symm.dvd_of_dvd_mul_left ⟨S₁.h, by linarith⟩)
  exact PhiNewtonSide.ext (Nat.eq_of_mul_eq_mul_right S₂.e_pos (heq ▸ hmul)) heq

private lemma slopeInterval_face {p : ℕ} {Φ : ℤ[X]} (hΦ : Φ.Monic) (hdeg : 0 < Φ.natDegree)
    {f : ℤ[X]} {s : ℝ} (hEne : {k | k ∈ TauCeti.finiteEdges (phiNewtonPolygon p Φ f) ∧
      TauCeti.unitSlope (phiNewtonPolygon p Φ f) k = s}.Nonempty) :
    let E := {k | k ∈ TauCeti.finiteEdges (phiNewtonPolygon p Φ f) ∧
      TauCeti.unitSlope (phiNewtonPolygon p Φ f) k = s}
    let x₀ := sInf E; let x₁ := sSup E + 1
    TauCeti.IsFiniteFace (phiNewtonPolygon p Φ f) s x₀ x₁ ∧ x₀ < x₁ ∧
    phiAdicCoeff Φ f x₀ ≠ 0 ∧ phiAdicCoeff Φ f x₁ ≠ 0 ∧
    phiNewtonPolygon p Φ f x₀ = (gaussPadicValNat p (phiAdicCoeff Φ f x₀) : WithTop ℝ) ∧
    (gaussPadicValNat p (phiAdicCoeff Φ f x₁) : ℝ) =
      (gaussPadicValNat p (phiAdicCoeff Φ f x₀) : ℝ) + ((x₁ - x₀ : ℕ) : ℝ) * s ∧
    (∀ k, k ∈ E ↔ x₀ ≤ k ∧ k < x₁) := by
  set a := fun j ↦ gaussPadicVal p (phiAdicCoeff Φ f j); set N := phiNewtonPolygon p Φ f
  set D := f.natDegree
  have ha := isAdmissible_phiAdicVal (p := p) hΦ hdeg f
  have hconv : TauCeti.IsConvexSeq N := TauCeti.isConvexSeq_lowerConvexEnvelope a
  have henv : TauCeti.IsLowerConvexEnvelope a N :=
    TauCeti.isLowerConvexEnvelope_lowerConvexEnvelope ha
  have ha_gt : ∀ n, D < n → a n = ⊤ := fun n hn ↦ by
    change gaussPadicVal p (phiAdicCoeff Φ f n) = ⊤
    rw [phiAdicCoeff_eq_zero_of_lt hΦ hdeg (by nlinarith), gaussPadicVal_zero]
  have hdom_fin : {n | N n ≠ ⊤}.Finite := (Set.finite_Iic D).subset fun n hn ↦ by
    by_contra hgt; exact hn (TauCeti.lowerConvexEnvelope_eq_top_of_forall_ge fun j hj ↦
      ha_gt j (by rw [Set.mem_Iic] at hgt; omega))
  rcases hconv.exists_isFiniteFace_of_finiteDomain hdom_fin
    (let ⟨n, hn, _⟩ := hEne; ⟨n, (TauCeti.mem_finiteEdges.mp hn).1⟩) s with ⟨l, u, hface⟩
  have hE_eq : {k | k ∈ TauCeti.finiteEdges N ∧ TauCeti.unitSlope N k = s} = Set.Ico l u :=
    hface.setOf_unitSlope_eq hconv
  have hlu : l < u := by
    rcases hEne with ⟨n, hn⟩; rw [hE_eq] at hn; exact lt_of_le_of_lt hn.1 hn.2
  have hx0_eq : sInf {k | k ∈ TauCeti.finiteEdges N ∧ TauCeti.unitSlope N k = s} = l := by
    rw [hE_eq]; exact IsLeast.csInf_eq ⟨⟨le_rfl, hlu⟩, fun _ hk ↦ hk.1⟩
  have hx1_eq : sSup {k | k ∈ TauCeti.finiteEdges N ∧ TauCeti.unitSlope N k = s} + 1 = u := by
    rw [hE_eq]; have : sSup (Set.Ico l u) = u - 1 :=
      IsGreatest.csSup_eq ⟨⟨by omega, by omega⟩, fun _ hk ↦ Nat.le_sub_one_of_lt hk.2⟩
    omega
  dsimp only; rw [hx0_eq, hx1_eq]
  rcases hface.exists_intercept with ⟨c, hcsup, hcf⟩
  have hca := henv.isSupportingLine_iff.mp hcsup
  have hl_in : l ∈ TauCeti.supportingFace N s c := hcf ▸ ⟨le_rfl, hlu.le⟩
  have hu_in : u ∈ TauCeti.supportingFace N s c := hcf ▸ ⟨hlu.le, le_rfl⟩
  have hl_a : N l = a l := by
    have hl : IsLeast (TauCeti.supportingFace a s c) l :=
      (henv.isLeast_supportingFace_iff hca).mp (by rw [hcf]; exact ⟨⟨le_rfl, hlu.le⟩,
        fun _ h ↦ h.1⟩)
    rw [TauCeti.mem_supportingFace.mp hl.1, TauCeti.mem_supportingFace.mp hl_in]
  have hu_a : N u = a u := by
    have hu_le : u ≤ D := by
      by_contra hgt; exact hface.right_ne_top
        (TauCeti.lowerConvexEnvelope_eq_top_of_forall_ge fun j hj ↦ ha_gt j (by omega))
    let cR : ℝ := c + s * D
    have haff : ∀ n ≤ D, ((cR + -s * (n : ℝ) : ℝ) : WithTop ℝ) =
        ((c + s * ((D - n : ℕ) : ℝ) : ℝ) : WithTop ℝ) := fun n hn ↦ by
      congr 1; dsimp [cR]; rw [Nat.cast_sub hn]; ring
    have hsupR : TauCeti.IsSupportingLine (fun n ↦ if n ≤ D then a (D - n) else ⊤) (-s) cR :=
      TauCeti.isSupportingLine_iff_forall.mpr fun n ↦ by
        split_ifs with hn
        · exact (haff n hn).trans_le (TauCeti.isSupportingLine_iff_forall.mp hca _)
        · exact le_top
    have hleastR : IsLeast (TauCeti.supportingFace
        (fun n ↦ if n ≤ D then N (D - n) else ⊤) (-s) cR) (D - u) := by
      refine ⟨TauCeti.mem_supportingFace.mpr ?_, fun n hn ↦ ?_⟩
      · simp only [Nat.sub_le, ↓reduceIte, Nat.sub_sub_self hu_le,
          TauCeti.mem_supportingFace.mp hu_in]
        simpa [Nat.sub_sub_self hu_le] using (haff (D - u) (Nat.sub_le _ _)).symm
      · have hn_mem := TauCeti.mem_supportingFace.mp hn
        have hn_le : n ≤ D := by
          by_contra hgt; simp only [hgt, ↓reduceIte] at hn_mem; exact WithTop.top_ne_coe hn_mem
        simp only [hn_le, ↓reduceIte] at hn_mem
        have hm : D - n ∈ Set.Icc l u :=
          hcf ▸ TauCeti.mem_supportingFace.mpr (hn_mem.trans (haff n hn_le))
        have := hm.2; omega
    have hu_mem := TauCeti.mem_supportingFace.mp
      (((henv.reflect ha_gt).isLeast_supportingFace_iff hsupR).mp hleastR).1
    simp only [Nat.sub_le, ↓reduceIte, Nat.sub_sub_self hu_le] at hu_mem
    rw [hu_mem, TauCeti.mem_supportingFace.mp hu_in]
    simpa [Nat.sub_sub_self hu_le] using (haff (D - u) (Nat.sub_le _ _)).symm
  have ha0 : phiAdicCoeff Φ f l ≠ 0 := fun h0 ↦ hface.left_ne_top (by rw [hl_a]; simp [a, h0])
  have ha1 : phiAdicCoeff Φ f u ≠ 0 := fun h0 ↦ hface.right_ne_top (by rw [hu_a]; simp [a, h0])
  have hhy0 : N l = (gaussPadicValNat p (phiAdicCoeff Φ f l) : WithTop ℝ) :=
    hl_a.trans (gaussPadicVal_of_ne_zero p ha0)
  have hhy1 : N u = (gaussPadicValNat p (phiAdicCoeff Φ f u) : WithTop ℝ) :=
    hu_a.trans (gaussPadicVal_of_ne_zero p ha1)
  have hteleR : (gaussPadicValNat p (phiAdicCoeff Φ f u) : ℝ) =
      (gaussPadicValNat p (phiAdicCoeff Φ f l) : ℝ) + ((u - l : ℕ) : ℝ) * s := by
    have hw := hface.mul_width_eq_sub
    have h0 : (N l).untop₀ = gaussPadicValNat p (phiAdicCoeff Φ f l) := by rw [hhy0]; rfl
    have h1 : (N u).untop₀ = gaussPadicValNat p (phiAdicCoeff Φ f u) := by rw [hhy1]; rfl
    rw [h0, h1] at hw; linarith
  exact ⟨hface, hlu, ha0, ha1, hhy0, hteleR, fun k ↦ by
    change k ∈ {k | k ∈ TauCeti.finiteEdges N ∧ TauCeti.unitSlope N k = s} ↔ k ∈ Set.Ico l u
    rw [hE_eq]⟩

private lemma phiNewtonSide_face_props {p : ℕ} {Φ : ℤ[X]} (hΦ : Φ.Monic) (hdeg : 0 < Φ.natDegree)
    {f : ℤ[X]} (S : PhiNewtonSide p Φ f) :
    TauCeti.IsFiniteFace (phiNewtonPolygon p Φ f) (-(S.h : ℝ) / S.e) S.x₀ S.x₁ ∧
    S.x₀ < S.x₁ ∧ 0 < S.deg ∧ S.x₁ = S.x₀ + S.deg * S.e ∧
    S.y₀ = gaussPadicValNat p (phiAdicCoeff Φ f S.x₁) + S.deg * S.h ∧
    phiAdicCoeff Φ f S.x₀ ≠ 0 ∧ phiAdicCoeff Φ f S.x₁ ≠ 0 ∧
    phiNewtonPolygon p Φ f S.x₀ = (S.y₀ : WithTop ℝ) ∧
    (∀ k, k ∈ TauCeti.finiteEdges (phiNewtonPolygon p Φ f) ∧
        TauCeti.unitSlope (phiNewtonPolygon p Φ f) k = -(S.h : ℝ) / S.e ↔
      S.x₀ ≤ k ∧ k < S.x₁) := by
  have ⟨hface, hx0_lt, ha0, ha1, hhy0, hteleR, hiff⟩ := slopeInterval_face hΦ hdeg S.exists_edge
  change S.x₀ < S.x₁ at hx0_lt
  change (gaussPadicValNat p (phiAdicCoeff Φ f S.x₁) : ℝ) =
    (S.y₀ : ℝ) + ((S.x₁ - S.x₀ : ℕ) : ℝ) * (-(S.h : ℝ) / S.e) at hteleR
  have hlt_y : gaussPadicValNat p (phiAdicCoeff Φ f S.x₁) < S.y₀ := by
    have : 0 < S.x₁ - S.x₀ := Nat.sub_pos_of_lt hx0_lt
    have : (0 : ℝ) < ((S.x₁ - S.x₀ : ℕ) : ℝ) * S.h / S.e := by
      have := S.h_pos; have := S.e_pos; positivity
    exact_mod_cast (show (gaussPadicValNat p (phiAdicCoeff Φ f S.x₁) : ℝ) < S.y₀ by
      have : ((S.x₁ - S.x₀ : ℕ) : ℝ) * (-(S.h : ℝ) / S.e) =
          -(((S.x₁ - S.x₀ : ℕ) : ℝ) * S.h / S.e) := by ring
      linarith)
  have hmul : S.e * (S.y₀ - gaussPadicValNat p (phiAdicCoeff Φ f S.x₁)) = S.h * (S.x₁ - S.x₀) := by
    have : (S.e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr S.e_pos.ne'
    have h2 := congrArg (fun r : ℝ ↦ (S.e : ℝ) * r) hteleR; field_simp at h2
    have h1 : (S.e : ℝ) * ((S.y₀ : ℝ) - gaussPadicValNat p (phiAdicCoeff Φ f S.x₁)) =
        S.h * ((S.x₁ - S.x₀ : ℕ) : ℝ) := by linarith
    rw [← Nat.cast_sub hlt_y.le] at h1; exact_mod_cast h1
  have hde : S.deg * S.e = S.x₁ - S.x₀ :=
    Nat.div_mul_cancel (S.coprime_he.symm.dvd_of_dvd_mul_left ⟨_, hmul.symm⟩)
  have hdh : S.y₀ - gaussPadicValNat p (phiAdicCoeff Φ f S.x₁) = S.deg * S.h :=
    Nat.eq_of_mul_eq_mul_left S.e_pos (by rw [hmul, ← hde]; ring)
  exact ⟨hface, hx0_lt, Nat.pos_of_mul_pos_right (hde ▸ Nat.sub_pos_of_lt hx0_lt), by omega,
    by omega, ha0, ha1, hhy0, hiff⟩

/-- Structural endpoint, integrality, and edge-interval properties of a negative-slope side `S`
of `phiNewtonPolygon p Φ f`. -/
theorem phiNewtonSide_props {p : ℕ} {Φ : ℤ[X]} (hΦ : Φ.Monic) (hdeg : 0 < Φ.natDegree)
    {f : ℤ[X]} (S : PhiNewtonSide p Φ f) :
    S.x₀ < S.x₁ ∧ 0 < S.deg ∧ S.x₁ = S.x₀ + S.deg * S.e ∧
    S.y₀ = gaussPadicValNat p (phiAdicCoeff Φ f S.x₁) + S.deg * S.h ∧
    phiAdicCoeff Φ f S.x₀ ≠ 0 ∧ phiAdicCoeff Φ f S.x₁ ≠ 0 ∧
    phiNewtonPolygon p Φ f S.x₀ = (S.y₀ : WithTop ℝ) ∧
    (∀ k, k ∈ TauCeti.finiteEdges (phiNewtonPolygon p Φ f) ∧
        TauCeti.unitSlope (phiNewtonPolygon p Φ f) k = -(S.h : ℝ) / S.e ↔
      S.x₀ ≤ k ∧ k < S.x₁) :=
  (phiNewtonSide_face_props hΦ hdeg S).2

/-- Every finite unit edge of `phiNewtonPolygon p Φ f` with negative slope belongs to a
negative-slope side `S : PhiNewtonSide p Φ f`. -/
theorem exists_phiNewtonSide_of_neg_slope {p : ℕ} {Φ : ℤ[X]} (hΦ : Φ.Monic)
    (hdeg : 0 < Φ.natDegree) {f : ℤ[X]} {n : ℕ}
    (hn : n ∈ TauCeti.finiteEdges (phiNewtonPolygon p Φ f))
    (hneg : TauCeti.unitSlope (phiNewtonPolygon p Φ f) n < 0) :
    ∃ S : PhiNewtonSide p Φ f, S.x₀ ≤ n ∧ n < S.x₁ := by
  set s := TauCeti.unitSlope (phiNewtonPolygon p Φ f) n
  have ⟨_, hx0_lt, _, _, _, hteleR, _⟩ := slopeInterval_face hΦ hdeg (s := s) ⟨n, hn, rfl⟩
  set E := {k | k ∈ TauCeti.finiteEdges (phiNewtonPolygon p Φ f) ∧
    TauCeti.unitSlope (phiNewtonPolygon p Φ f) k = s}
  set x₀ := sInf E; set x₁ := sSup E + 1
  set y₀ := gaussPadicValNat p (phiAdicCoeff Φ f x₀)
  set y₁ := gaussPadicValNat p (phiAdicCoeff Φ f x₁)
  have hdy_pos : 0 < y₀ - y₁ := by
    have : (0 : ℝ) < ((x₁ - x₀ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have : y₁ < y₀ := by exact_mod_cast (show (y₁ : ℝ) < y₀ by nlinarith)
    omega
  let d := Nat.gcd (y₀ - y₁) (x₁ - x₀); let h := (y₀ - y₁) / d; let e := (x₁ - x₀) / d
  have hdh : d * h = y₀ - y₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hde : d * e = x₁ - x₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hsl_eq : s = -(h : ℝ) / e := by
    have hdxne : ((x₁ - x₀ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.gcd_pos_of_pos_left _ hdy_pos).ne'
    have hene : (e : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_of_mul_pos_left (hde ▸ Nat.sub_pos_of_lt hx0_lt)).ne'
    have hdhR : (d : ℝ) * h = ((y₀ - y₁ : ℕ) : ℝ) := by exact_mod_cast hdh
    have hdeR : (d : ℝ) * e = ((x₁ - x₀ : ℕ) : ℝ) := by exact_mod_cast hde
    have : (y₁ : ℝ) - y₀ = -((y₀ - y₁ : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; ring
    rw [show s = -((y₀ - y₁ : ℕ) : ℝ) / ((x₁ - x₀ : ℕ) : ℝ) by rw [eq_div_iff hdxne]; linarith,
      ← hdhR, ← hdeR]; field_simp
  let S : PhiNewtonSide p Φ f := ⟨h, e, Nat.pos_of_mul_pos_left (hdh ▸ hdy_pos),
    Nat.pos_of_mul_pos_left (hde ▸ Nat.sub_pos_of_lt hx0_lt),
    Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hdy_pos), ⟨n, hn, hsl_eq⟩⟩
  exact ⟨S, ((phiNewtonSide_props hΦ hdeg S).2.2.2.2.2.2.2 n).mp ⟨hn, hsl_eq⟩⟩

/-- Coefficient formula for the residual polynomial `phiResidualPoly p Φ f S`. -/
theorem phiResidualPoly_coeff (p : ℕ) (Φ f : ℤ[X]) (S : PhiNewtonSide p Φ f) (r : ℕ) :
    (phiResidualPoly p Φ f S).coeff r =
      if r ≤ S.deg then Ideal.Quotient.mk (Ideal.span {Φ.map (Int.castRingHom (ZMod p))})
        ((divPowPrime p (S.y₀ - r * S.h)
          (phiAdicCoeff Φ f (S.x₀ + r * S.e))).map (Int.castRingHom (ZMod p))) else 0 := by
  unfold phiResidualPoly; change (Polynomial.lcoeff _ r) _ = _; rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
    Finset.mem_range, Nat.lt_succ_iff]

/-- Both the constant term and the degree-`S.deg` coefficient of `phiResidualPoly p Φ f S` are
nonzero. -/
theorem phiResidualPoly_endpoint_coeffs {p : ℕ} [Fact p.Prime] {Φ : ℤ[X]} (hΦ : Φ.Monic)
    (hdeg : 0 < Φ.natDegree) {f : ℤ[X]} (S : PhiNewtonSide p Φ f) :
    (phiResidualPoly p Φ f S).coeff 0 ≠ 0 ∧ (phiResidualPoly p Φ f S).coeff S.deg ≠ 0 := by
  have ⟨_, _, hx1, hy0, h0_ne, h1_ne, _, _⟩ := phiNewtonSide_props hΦ hdeg S
  have hnot : ∀ g : ℤ[X], g ≠ 0 → g.natDegree < Φ.natDegree →
      Ideal.Quotient.mk (Ideal.span {Φ.map (Int.castRingHom (ZMod p))})
        ((divPowPrime p (gaussPadicValNat p g) g).map (Int.castRingHom (ZMod p))) ≠ 0 :=
    fun g hg hlt h0 ↦ by
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
      exact not_le_of_gt
        ((Polynomial.natDegree_map_le.trans (divPowPrime_natDegree_le _ _ _)).trans_lt
          (hlt.trans_eq (hΦ.natDegree_map _).symm))
        (Polynomial.natDegree_le_of_dvd h0 (divPowPrime_map_ne_zero hg))
  refine ⟨?_, ?_⟩
  · rw [phiResidualPoly_coeff, ite_eq_left_iff.mpr fun h ↦ absurd (Nat.zero_le _) h]
    simpa [PhiNewtonSide.y₀] using hnot _ h0_ne (phiAdicCoeff_natDegree_lt hΦ hdeg f S.x₀)
  · rw [phiResidualPoly_coeff, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, hx1.symm,
      show S.y₀ - S.deg * S.h = gaussPadicValNat p (phiAdicCoeff Φ f S.x₁) by omega]
    exact hnot _ h1_ne (phiAdicCoeff_natDegree_lt hΦ hdeg f S.x₁)

/-- The residual polynomial `phiResidualPoly p Φ f S` has degree exactly `S.deg`. -/
theorem phiResidualPoly_natDegree {p : ℕ} [Fact p.Prime] {Φ : ℤ[X]} (hΦ : Φ.Monic)
    (hdeg : 0 < Φ.natDegree) {f : ℤ[X]} (S : PhiNewtonSide p Φ f) :
    (phiResidualPoly p Φ f S).natDegree = S.deg :=
  le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun r hr ↦ by
      rw [phiResidualPoly_coeff, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hr)])
    (Polynomial.le_natDegree_of_ne_zero (phiResidualPoly_endpoint_coeffs hΦ hdeg S).2)

/-- Supporting-line inequality and equality characterization for points `(j, v_p(a_j))` relative
to a negative-slope side `S` of `phiNewtonPolygon p Φ f`. -/
theorem phiNewtonSide_supporting_line {p : ℕ} {Φ : ℤ[X]} (hΦ : Φ.Monic) (hdeg : 0 < Φ.natDegree)
    {f : ℤ[X]} (S : PhiNewtonSide p Φ f) (j : ℕ) (hj : phiAdicCoeff Φ f j ≠ 0) :
    S.e * S.y₀ + S.h * S.x₀ ≤ S.e * gaussPadicValNat p (phiAdicCoeff Φ f j) + S.h * j ∧
    (S.e * gaussPadicValNat p (phiAdicCoeff Φ f j) + S.h * j = S.e * S.y₀ + S.h * S.x₀ ↔
      ∃ r ≤ S.deg, j = S.x₀ + r * S.e ∧
        gaussPadicValNat p (phiAdicCoeff Φ f j) = S.y₀ - r * S.h) := by
  have ⟨hface, hx0_lt, _, hx1, hy0, _, _, hNx0, _⟩ := phiNewtonSide_face_props hΦ hdeg S
  have ha := isAdmissible_phiAdicVal (p := p) hΦ hdeg f
  have hene : (S.e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr S.e_pos.ne'
  rcases hface.exists_intercept with ⟨c, hcsup, hcf⟩
  have hcx0 : c = (S.y₀ : ℝ) - (-(S.h : ℝ) / S.e) * S.x₀ := by
    have h0 := TauCeti.mem_supportingFace.mp (hcf ▸ ⟨le_rfl, hx0_lt.le⟩ :
      S.x₀ ∈ TauCeti.supportingFace (phiNewtonPolygon p Φ f) (-(S.h : ℝ) / S.e) c)
    rw [hNx0, ← WithTop.coe_natCast, WithTop.coe_eq_coe] at h0; linarith
  have hleN := TauCeti.isSupportingLine_iff_forall.mp hcsup j
  have hlea := hleN.trans (TauCeti.lowerConvexEnvelope_le ha j)
  rw [gaussPadicVal_of_ne_zero p hj, ← WithTop.coe_natCast, WithTop.coe_le_coe] at hlea
  have hle : S.e * S.y₀ + S.h * S.x₀ ≤ S.e * gaussPadicValNat p (phiAdicCoeff Φ f j) + S.h * j := by
    have h1 := mul_le_mul_of_nonneg_left hlea (Nat.cast_nonneg S.e)
    have : (S.e : ℝ) * (c + -(S.h : ℝ) / S.e * j) = S.e * S.y₀ + S.h * S.x₀ - S.h * j := by
      rw [hcx0]; field_simp; ring
    exact_mod_cast (show (S.e : ℝ) * S.y₀ + S.h * S.x₀ ≤
      S.e * gaussPadicValNat p (phiAdicCoeff Φ f j) + S.h * j by linarith)
  refine ⟨hle, fun heq ↦ ?_, fun ⟨r, hr, hjeq, hvj⟩ ↦ by
    have : r * S.h ≤ S.y₀ := by nlinarith
    rw [hvj, hjeq]; zify [this]; ring⟩
  have hj_eqR : c + -(S.h : ℝ) / S.e * j = gaussPadicValNat p (phiAdicCoeff Φ f j) := by
    have h1 : (S.e : ℝ) * gaussPadicValNat p (phiAdicCoeff Φ f j) + S.h * j =
        S.e * S.y₀ + S.h * S.x₀ := by exact_mod_cast heq
    rw [hcx0]; field_simp; linarith
  have hj_face : j ∈ Set.Icc S.x₀ S.x₁ := by
    rw [← hcf, TauCeti.mem_supportingFace]
    exact le_antisymm ((TauCeti.lowerConvexEnvelope_le ha j).trans_eq
      (by rw [gaussPadicVal_of_ne_zero p hj, ← WithTop.coe_natCast, hj_eqR])) hleN
  have hvle : gaussPadicValNat p (phiAdicCoeff Φ f j) ≤ S.y₀ := by
    have := Nat.mul_le_mul_left S.h hj_face.1; have := S.e_pos; nlinarith
  have h1 : S.h * (j - S.x₀) = S.e * (S.y₀ - gaussPadicValNat p (phiAdicCoeff Φ f j)) := by
    zify [hj_face.1, hvle] at heq ⊢; linarith
  rcases S.coprime_he.symm.dvd_of_dvd_mul_left ⟨_, h1⟩ with ⟨r, hr_eq⟩; rw [mul_comm] at hr_eq
  refine ⟨r, Nat.le_of_mul_le_mul_right (by have := hj_face.2; omega : r * S.e ≤ S.deg * S.e)
    S.e_pos, by have := hj_face.1; omega, ?_⟩
  have := Nat.eq_of_mul_eq_mul_left S.e_pos (by rw [← h1, hr_eq]; ring :
    S.e * (S.y₀ - gaussPadicValNat p (phiAdicCoeff Φ f j)) = S.e * (r * S.h))
  omega

/-- Every lattice abscissa `S.x₀ + r * S.e` (`0 ≤ r ≤ S.deg`) on a negative-slope side lies in
`Finset.range (f.natDegree + 1)`. -/
theorem side_idx_subset {p : ℕ} {Φ : ℤ[X]} (hΦ : Φ.Monic) (hdeg : 0 < Φ.natDegree)
    {f : ℤ[X]} (S : PhiNewtonSide p Φ f) :
    ((Finset.range (S.deg + 1)).image fun r ↦ S.x₀ + r * S.e) ⊆ Finset.range (f.natDegree + 1) := by
  intro j hj; rcases Finset.mem_image.mp hj with ⟨r, hr, rfl⟩
  have ⟨_, _, hx1, _, _, ha1, _, _⟩ := phiNewtonSide_props hΦ hdeg S
  have : S.x₁ ≤ f.natDegree := by
    by_contra hgt; exact ha1 (phiAdicCoeff_eq_zero_of_lt hΦ hdeg (by nlinarith))
  rw [Finset.mem_range]; have := Finset.mem_range.mp hr; nlinarith

/-- Total horizontal length of the negative-slope sides of `phiNewtonPolygon p Φ f`: there are
finitely many negative-slope sides and `∑ S, S.deg * S.e` equals the multiplicity `m` of
`φ = Φ mod p` in `f mod p`. -/
theorem sum_phiNewtonSide_length_eq_multiplicity {p : ℕ} [Fact p.Prime]
    {Φ f : ℤ[X]} {φ : (ZMod p)[X]} (hΦ : Φ.Monic) (hΦ_map : Φ.map (Int.castRingHom (ZMod p)) = φ)
    (hφ_mon : φ.Monic) (hφ_irr : Irreducible φ) (ha0 : phiAdicCoeff Φ f 0 ≠ 0)
    {m : ℕ} (hm : ∀ k : ℕ, φ ^ k ∣ f.map (Int.castRingHom (ZMod p)) ↔ k ≤ m) :
    (∀ [Fintype (PhiNewtonSide p Φ f)], ∑ S : PhiNewtonSide p Φ f, S.deg * S.e = m) ∧
    Finite (PhiNewtonSide p Φ f) := by
  classical
  have hdeg : 0 < Φ.natDegree := by
    rw [← hΦ.natDegree_map (Int.castRingHom (ZMod p)), hΦ_map]; exact hφ_irr.natDegree_pos
  have hpow_dvd : ∀ k (g : ℤ[X]), φ ^ k ∣ modP p g ↔ ∀ j < k, modP p (phiAdicCoeff Φ g j) = 0 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      intro g
      have hdec : modP p g = modP p (g %ₘ Φ) + φ * modP p (g /ₘ Φ) := by
        simpa only [map_add, map_mul, Polynomial.coe_mapRingHom, hΦ_map] using
          congrArg (modP p) (Polynomial.modByMonic_add_div g Φ).symm
      refine ⟨fun hdvd j hj ↦ ?_, fun hall ↦ ?_⟩
      · have hφr : φ ∣ modP p (g %ₘ Φ) := by
          have := dvd_sub ((dvd_pow_self φ (Nat.succ_ne_zero k)).trans hdvd)
            (dvd_mul_right φ (modP p (g /ₘ Φ)))
          rwa [hdec, add_sub_cancel_right] at this
        have hr0 : modP p (g %ₘ Φ) = 0 := by
          by_contra hne
          exact not_le_of_gt ((Polynomial.natDegree_map_le.trans_lt
            (by simpa using phiAdicCoeff_natDegree_lt hΦ hdeg g 0)).trans_eq
              (by rw [← hΦ.natDegree_map (Int.castRingHom (ZMod p)), hΦ_map]))
            (Polynomial.natDegree_le_of_dvd hφr hne)
        rcases j with _ | j'
        · exact hr0
        · rw [phiAdicCoeff_succ]; refine (ih (g /ₘ Φ)).mp ?_ j' (by omega)
          rw [hdec, hr0, zero_add, pow_succ'] at hdvd
          exact (mul_dvd_mul_iff_left hφ_mon.ne_zero).mp hdvd
      · rw [hdec, show modP p (g %ₘ Φ) = 0 from hall 0 (Nat.succ_pos k), zero_add, pow_succ']
        exact mul_dvd_mul_left φ ((ih (g /ₘ Φ)).mpr fun j hj ↦ hall (j + 1) (by omega))
  have hlt_zero := (hpow_dvd m f).mp ((hm m).mpr le_rfl)
  have hm_ne : modP p (phiAdicCoeff Φ f m) ≠ 0 := fun h0 ↦ by
    have := (hm (m + 1)).mp ((hpow_dvd (m + 1) f).mpr fun j hj ↦
      if hjm : j < m then hlt_zero j hjm else by rwa [show j = m by omega])
    omega
  set a := fun j ↦ gaussPadicVal p (phiAdicCoeff Φ f j); set N := phiNewtonPolygon p Φ f
  have ha := isAdmissible_phiAdicVal (p := p) hΦ hdeg f
  have hconv : TauCeti.IsConvexSeq N := TauCeti.isConvexSeq_lowerConvexEnvelope a
  have hnonneg : ∀ j, (0 : WithTop ℝ) ≤ a j := fun j ↦ by
    by_cases h0 : phiAdicCoeff Φ f j = 0
    · simp [a, h0]
    · rw [show a j = _ from gaussPadicVal_of_ne_zero p h0, ← WithTop.coe_natCast]
      exact WithTop.coe_le_coe.mpr (Nat.cast_nonneg _)
  have hN_nn : ∀ j, (0 : WithTop ℝ) ≤ N j := fun j ↦ by
    have h := TauCeti.le_lowerConvexEnvelope (TauCeti.isConvexSeq_affine 0 0)
      (fun k ↦ by simpa using hnonneg k) j
    change (((0 + 0 * (j : ℝ) : ℝ) : WithTop ℝ)) ≤ N j at h; simpa using h
  have hNm : N m = 0 := le_antisymm
    ((TauCeti.lowerConvexEnvelope_le ha m).trans_eq ((gaussPadicVal_eq_zero_iff p _).mpr hm_ne))
    (hN_nn m)
  have hNm_ne : N m ≠ ⊤ := by rw [hNm]; exact WithTop.coe_ne_top
  have hN0_ne : N 0 ≠ ⊤ := ne_top_of_le_ne_top
    (by rw [gaussPadicVal_of_ne_zero p ha0]; exact WithTop.coe_ne_top)
    (TauCeti.lowerConvexEnvelope_le ha 0)
  have hneg_iff : ∀ k, (k ∈ TauCeti.finiteEdges N ∧ TauCeti.unitSlope N k < 0) ↔ k < m := fun k ↦ by
    refine ⟨fun ⟨hk_ed, hk_neg⟩ ↦ ?_, fun hkm ↦ ?_⟩
    · by_contra hge; push Not at hge
      have hsub := hconv.sub_le_mul_slope (i := m) (j := k + 1) (m := k) hNm_ne
        (TauCeti.mem_finiteEdges.mp hk_ed).2 (by omega) le_rfl
      have hNm_u : (N m).untop₀ = 0 := by rw [hNm]; rfl
      have hNk1_nn : (0 : ℝ) ≤ (N (k + 1)).untop₀ := WithTop.coe_le_coe.mp (by
        rw [WithTop.coe_untop₀_of_ne_top (TauCeti.mem_finiteEdges.mp hk_ed).2]; exact hN_nn _)
      have : (0 : ℝ) < ((k + 1 - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      nlinarith [hk_neg]
    · have hk_ed : k ∈ TauCeti.finiteEdges N := TauCeti.mem_finiteEdges.mpr
        ⟨hconv.ne_top_of_le_of_le hN0_ne hNm_ne (Nat.zero_le _) hkm.le,
         hconv.ne_top_of_le_of_le hN0_ne hNm_ne (Nat.zero_le _) hkm⟩
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hL_le : (fun j : ℕ ↦ ((1 + (-(1 / (m : ℝ))) * (j : ℝ) : ℝ) : WithTop ℝ)) ≤ a :=
        fun j ↦ by
        by_cases hj : j < m
        · by_cases h0 : phiAdicCoeff Φ f j = 0
          · simp [a, h0]
          · have h1 : 1 ≤ gaussPadicValNat p (phiAdicCoeff Φ f j) := by
              by_contra hlt; push Not at hlt
              have hzero : gaussPadicValNat p (phiAdicCoeff Φ f j) = 0 := by omega
              exact (gaussPadicVal_eq_zero_iff p _).mp
                (by rw [gaussPadicVal_of_ne_zero p h0]; simp [hzero]) (hlt_zero j hj)
            change (((1 + (-(1 / (m : ℝ))) * (j : ℝ) : ℝ) : WithTop ℝ)) ≤ a j
            rw [show a j = _ from gaussPadicVal_of_ne_zero p h0, ← WithTop.coe_natCast,
              WithTop.coe_le_coe]
            have : (0 : ℝ) ≤ (1 / (m : ℝ)) * j := by positivity
            have : (1 : ℝ) ≤ gaussPadicValNat p (phiAdicCoeff Φ f j) := by exact_mod_cast h1
            linarith
        · refine le_trans (WithTop.coe_le_coe.mpr ?_) (hnonneg j)
          have : (m : ℝ) ≤ j := by exact_mod_cast (show m ≤ j by omega)
          have : 1 ≤ (1 / (m : ℝ)) * j := by rw [one_div_mul_eq_div, le_div_iff₀ hm_pos]; linarith
          linarith
      have hm1_ed : m - 1 ∈ TauCeti.finiteEdges N := TauCeti.mem_finiteEdges.mpr
        ⟨hconv.ne_top_of_le_of_le hN0_ne hNm_ne (Nat.zero_le _) (by omega),
         by rw [Nat.sub_add_cancel (by omega)]; exact hNm_ne⟩
      have hNm1_pos : (0 : ℝ) < (N (m - 1)).untop₀ := by
        have h1 : (((1 + (-(1 / (m : ℝ))) * ((m - 1 : ℕ) : ℝ) : ℝ) : WithTop ℝ)) ≤ N (m - 1) :=
          TauCeti.le_lowerConvexEnvelope
            (TauCeti.isConvexSeq_affine 1 (-(1 / (m : ℝ)))) hL_le (m - 1)
        rw [← WithTop.coe_untop₀_of_ne_top (TauCeti.mem_finiteEdges.mp hm1_ed).1,
          WithTop.coe_le_coe, Nat.cast_sub (by omega), Nat.cast_one] at h1
        have : 1 + (-(1 / (m : ℝ))) * ((m : ℝ) - 1) = 1 / (m : ℝ) := by field_simp; ring
        have : (0 : ℝ) < 1 / (m : ℝ) := by positivity
        linarith
      exact ⟨hk_ed, (hconv.monotoneOn hk_ed hm1_ed (by omega)).trans_lt (by
        rw [TauCeti.unitSlope_def, Nat.sub_add_cancel (by omega), hNm]
        change (0 : ℝ) - (N (m - 1)).untop₀ < 0; linarith)⟩
  have hS_lt : ∀ S : PhiNewtonSide p Φ f, ∀ k, S.x₀ ≤ k → k < S.x₁ → k < m := fun S k h1 h2 ↦ by
    have hk := ((phiNewtonSide_props hΦ hdeg S).2.2.2.2.2.2.2 k).mpr ⟨h1, h2⟩
    exact (hneg_iff k).mp ⟨hk.1, hk.2 ▸ div_neg_of_neg_of_pos
      (neg_lt_zero.mpr (Nat.cast_pos.mpr S.h_pos)) (Nat.cast_pos.mpr S.e_pos)⟩
  have hfin_S : Finite (PhiNewtonSide p Φ f) := Finite.of_injective
    (f := fun S : PhiNewtonSide p Φ f ↦
      (⟨S.x₀, hS_lt S S.x₀ le_rfl (phiNewtonSide_props hΦ hdeg S).1⟩ : Fin m))
    fun S₁ S₂ heq ↦ by
      have hx0 : S₁.x₀ = S₂.x₀ := congrArg Fin.val heq
      have h1 := ((phiNewtonSide_props hΦ hdeg S₁).2.2.2.2.2.2.2 S₁.x₀).mpr
        ⟨le_rfl, (phiNewtonSide_props hΦ hdeg S₁).1⟩
      have h2 := ((phiNewtonSide_props hΦ hdeg S₂).2.2.2.2.2.2.2 S₂.x₀).mpr
        ⟨le_rfl, (phiNewtonSide_props hΦ hdeg S₂).1⟩
      exact phiNewtonSide_eq_of_slope (h1.2.symm.trans (hx0 ▸ h2.2))
  refine ⟨?_, hfin_S⟩; intro _
  have hpart : (Finset.range m).card =
      ∑ S : PhiNewtonSide p Φ f, ((Finset.range m).filter fun k ↦ S.x₀ ≤ k ∧ k < S.x₁).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext k; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun hk ↦ let ⟨h1, h2⟩ := (hneg_iff k).mpr (Finset.mem_range.mp hk)
        let ⟨S, hS⟩ := exists_phiNewtonSide_of_neg_slope hΦ hdeg h1 h2; ⟨S, hk, hS⟩,
        fun ⟨_, hk, _⟩ ↦ hk⟩
    · intro S₁ _ S₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro k hk1 hk2
      exact hne (phiNewtonSide_eq_of_slope
        ((((phiNewtonSide_props hΦ hdeg S₁).2.2.2.2.2.2.2 k).mpr
            (Finset.mem_filter.mp hk1).2).2.symm.trans
         (((phiNewtonSide_props hΦ hdeg S₂).2.2.2.2.2.2.2 k).mpr
            (Finset.mem_filter.mp hk2).2).2))
  rw [Finset.card_range] at hpart; rw [hpart]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have ⟨_, _, hx1, _, _, _, _, _⟩ := phiNewtonSide_props hΦ hdeg S
  have hfilt : (Finset.range m).filter (fun k ↦ S.x₀ ≤ k ∧ k < S.x₁) = Finset.Ico S.x₀ S.x₁ := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hS_lt S k h.1 h.2, h⟩⟩
  rw [hfilt, Nat.card_Ico]; omega

end

end PaperLib.NumberTheory.RamanujanOreDumas
