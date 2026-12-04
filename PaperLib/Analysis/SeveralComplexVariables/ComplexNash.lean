/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.Connected.Basic

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Topology.Connected.LocallyConnected
import TauCeti.Analysis.Analytic.Polynomial
import TauCeti.Order.Filter.Germ.MvPolynomial
import TauCeti.Topology.Algebra.MvPolynomial.Nonvanishing

/-!
# Complex Nash Germs and Functions

Develops complex Nash germs (`Complex.IsNashAt`) and complex Nash functions on open sets
(`Complex.IsNashOn`) in several complex variables over `σ → ℂ`:

* **Germs and algebra closure**: `Complex.IsNashAt` matches analytic germs algebraic over the
  coordinate polynomial ring `MvPolynomial σ ℂ`, yielding closure under sums, products, powers,
  inverses of nonvanishing germs, and the subalgebra `Complex.nashSubalgebra D`.
* **Connected-domain characterization and uniqueness**: on connected open domains `D`, a
  holomorphic function is Nash everywhere on `D` iff it is a Nash germ at one point of `D` iff
  it satisfies a single irreducible polynomial relation `P(z, f(z)) = 0` on `D`
  (`Complex.isNashAt_connected_tfae`), unique up to nonzero scalar multiple
  (`Complex.associated_of_irreducible_eval_eq_zero`). On open sets with finitely many connected
  components, a global nonzero polynomial relation exists
  (`Complex.exists_ne_zero_polynomial_of_finite_components`).
* **Real-coefficient polynomial relations**: via coefficient-wise complex conjugation
  `Complex.conjMvPoly` and `Complex.conjPoly`, `P * conjPoly P` has real multivariate polynomial
  coefficients (`Complex.mul_conjPoly_eq_map_real`), so any complex Nash function on a connected
  open set satisfies a nonzero real-coefficient relation
  (`Complex.exists_realCoeff_polynomial_relation_of_isNashAt`).
* **Examples**: the principal branch `z ↦ z^(1/2)` is Nash on `{z | 0 < z.re}`
  (`Complex.isNashAt_cpow_half`), while `z ↦ exp z` is not Nash at `0`
  (`Complex.not_isNashAt_exp`).

All results hold under standard Lean axioms.

## References
* P. Tworzewski, *Intersections of analytic sets with linear subspaces*, Ann. Scuola Norm. Sup.
  Pisa Cl. Sci. (4) **17** (1990), no. 2, 227–271, Corollary 1.11.
* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) **36**, Springer, 1998, Section 8.1.
-/

public section

open Filter Polynomial Set Topology

namespace Complex

/-! ### Complex Nash Germs and Functions -/

section Predicates

variable {σ : Type*} [Fintype σ] {f g : (σ → ℂ) → ℂ} {z : σ → ℂ} {D : Set (σ → ℂ)}

/-- A complex-valued function `f : (σ → ℂ) → ℂ` is a *complex Nash germ* at `z` if it is
complex-analytic at `z` and satisfies a nonzero polynomial relation `P(w, f w) = 0` near `z`,
where `P : (MvPolynomial σ ℂ)[X]`. -/
def IsNashAt (f : (σ → ℂ) → ℂ) (z : σ → ℂ) : Prop :=
  AnalyticAt ℂ f z ∧ ∃ P : (MvPolynomial σ ℂ)[X], P ≠ 0 ∧
    ∀ᶠ w in 𝓝 z, (P.map (MvPolynomial.eval w)).eval (f w) = 0

/-- Definitional unfolding of `Complex.IsNashAt`. -/
theorem isNashAt_def (f : (σ → ℂ) → ℂ) (z : σ → ℂ) :
    IsNashAt f z ↔ AnalyticAt ℂ f z ∧ ∃ P : (MvPolynomial σ ℂ)[X], P ≠ 0 ∧
      ∀ᶠ w in 𝓝 z, (P.map (MvPolynomial.eval w)).eval (f w) = 0 :=
  Iff.rfl

/-- Characterization of `Complex.IsNashAt`. -/
theorem isNashAt_iff :
    IsNashAt f z ↔ AnalyticAt ℂ f z ∧ ∃ P : (MvPolynomial σ ℂ)[X], P ≠ 0 ∧
      ∀ᶠ w in 𝓝 z, (P.map (MvPolynomial.eval w)).eval (f w) = 0 :=
  Iff.rfl

/-- A complex Nash germ at `z` is analytic at `z`. -/
theorem IsNashAt.analyticAt (hf : IsNashAt f z) : AnalyticAt ℂ f z :=
  hf.1

/-- A complex Nash germ at `z` is a function analytic on a neighborhood `U` of `z` satisfying a
single nonzero polynomial relation on `U`. -/
theorem isNashAt_iff_exists_mem_nhds :
    IsNashAt f z ↔ ∃ U ∈ 𝓝 z, AnalyticOnNhd ℂ f U ∧ ∃ P : (MvPolynomial σ ℂ)[X], P ≠ 0 ∧
      ∀ w ∈ U, (P.map (MvPolynomial.eval w)).eval (f w) = 0 := by
  constructor
  · rintro ⟨hf, P, hP, hrel⟩
    exact ⟨_, hf.eventually_analyticAt.and hrel, fun _ hw ↦ hw.1, P, hP, fun _ hw ↦ hw.2⟩
  · rintro ⟨U, hU, hf, P, hP, hrel⟩
    exact ⟨hf z (mem_of_mem_nhds hU), P, hP, eventually_of_mem hU hrel⟩

/-- Being a complex Nash germ depends only on the germ of `f` at `z`. -/
theorem IsNashAt.congr (hf : IsNashAt f z) (hg : f =ᶠ[𝓝 z] g) : IsNashAt g z := by
  obtain ⟨hfa, P, hP, hrel⟩ := hf
  exact ⟨hfa.congr hg, P, hP, (hrel.and hg).mono fun _ hw ↦ hw.2 ▸ hw.1⟩

/-- Functions with the same germ at `z` are complex Nash germs at `z` together. -/
theorem isNashAt_congr (hg : f =ᶠ[𝓝 z] g) : IsNashAt f z ↔ IsNashAt g z :=
  ⟨fun hf ↦ hf.congr hg, fun hg' ↦ hg'.congr hg.symm⟩

/-- A complex Nash germ at `z` is a complex Nash germ at every point near `z`. -/
theorem IsNashAt.eventually_isNashAt (hf : IsNashAt f z) : ∀ᶠ w in 𝓝 z, IsNashAt f w := by
  obtain ⟨hfa, P, hP, hrel⟩ := hf
  filter_upwards [hfa.eventually_analyticAt, hrel.eventually_nhds] with w hw hw'
  exact ⟨hw, P, hP, hw'⟩

/-- A function `f : (σ → ℂ) → ℂ` is *complex Nash on `D`* if it is a complex Nash germ at every
point of `D`. -/
def IsNashOn (f : (σ → ℂ) → ℂ) (D : Set (σ → ℂ)) : Prop :=
  ∀ z ∈ D, IsNashAt f z

/-- Definitional unfolding of `Complex.IsNashOn`. -/
theorem isNashOn_def (f : (σ → ℂ) → ℂ) (D : Set (σ → ℂ)) :
    IsNashOn f D ↔ ∀ z ∈ D, IsNashAt f z :=
  Iff.rfl

/-- Characterization of `Complex.IsNashOn`. -/
theorem isNashOn_iff : IsNashOn f D ↔ ∀ z ∈ D, IsNashAt f z :=
  Iff.rfl

/-- A complex Nash function on `D` is analytic on `D`. -/
theorem IsNashOn.analyticOnNhd (hf : IsNashOn f D) : AnalyticOnNhd ℂ f D :=
  fun z hz ↦ (hf z hz).analyticAt

/-- Restriction of a complex Nash function to a subset remains complex Nash. -/
theorem IsNashOn.mono {E : Set (σ → ℂ)} (hf : IsNashOn f D) (hED : E ⊆ D) : IsNashOn f E :=
  fun z hz ↦ hf z (hED hz)

end Predicates

/-! ### Polynomials and Algebraic Closure -/

section AlgebraicClosure

variable {σ : Type*} [Fintype σ] {f g : (σ → ℂ) → ℂ} {z : σ → ℂ}

attribute [local instance] Germ.mvPolynomialAlgebra

private theorem IsNashAt.isAlgebraic (hf : IsNashAt f z) :
    IsAlgebraic (MvPolynomial σ ℂ) (f : Germ (𝓝 z) ℂ) :=
  Germ.isAlgebraic_coe_iff.2 hf.2

private theorem IsNashAt.of_isAlgebraic (hfa : AnalyticAt ℂ f z)
    (hf : IsAlgebraic (MvPolynomial σ ℂ) (f : Germ (𝓝 z) ℂ)) : IsNashAt f z :=
  ⟨hfa, Germ.isAlgebraic_coe_iff.1 hf⟩

/-- Every multivariate polynomial function is a complex Nash germ at every point. -/
theorem isNashAt_mvPolynomial_eval (p : MvPolynomial σ ℂ) (z : σ → ℂ) :
    IsNashAt (fun w ↦ MvPolynomial.eval w p) z := by
  refine .of_isAlgebraic (AnalyticOnNhd.eval_mvPolynomial p z (Set.mem_univ z)) ?_
  rw [← Germ.mvPolynomialAlgebra_algebraMap_apply]
  exact isAlgebraic_algebraMap p

/-- Every constant function is a complex Nash germ at every point. -/
theorem isNashAt_const (c : ℂ) (z : σ → ℂ) : IsNashAt (fun _ : σ → ℂ ↦ c) z := by
  simpa using isNashAt_mvPolynomial_eval (MvPolynomial.C c) z

/-- Every coordinate projection is a complex Nash germ at every point. -/
theorem isNashAt_apply (i : σ) (z : σ → ℂ) : IsNashAt (fun w : σ → ℂ ↦ w i) z := by
  simpa using isNashAt_mvPolynomial_eval (MvPolynomial.X i) z

/-- The sum of two complex Nash germs at `z` is a complex Nash germ at `z`. -/
theorem IsNashAt.add (hf : IsNashAt f z) (hg : IsNashAt g z) : IsNashAt (f + g) z :=
  .of_isAlgebraic (hf.analyticAt.add hg.analyticAt) <| by
    rw [Germ.coe_add]
    exact hf.isAlgebraic.add hg.isAlgebraic

/-- The negation of a complex Nash germ at `z` is a complex Nash germ at `z`. -/
theorem IsNashAt.neg (hf : IsNashAt f z) : IsNashAt (-f) z :=
  .of_isAlgebraic hf.analyticAt.neg <| by
    rw [Germ.coe_neg]
    exact hf.isAlgebraic.neg

/-- The difference of two complex Nash germs at `z` is a complex Nash germ at `z`. -/
theorem IsNashAt.sub (hf : IsNashAt f z) (hg : IsNashAt g z) : IsNashAt (f - g) z := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- The product of two complex Nash germs at `z` is a complex Nash germ at `z`. -/
theorem IsNashAt.mul (hf : IsNashAt f z) (hg : IsNashAt g z) : IsNashAt (f * g) z :=
  .of_isAlgebraic (hf.analyticAt.mul hg.analyticAt) <| by
    rw [Germ.coe_mul]
    exact hf.isAlgebraic.mul hg.isAlgebraic

/-- Natural-number powers of a complex Nash germ at `z` are complex Nash germs at `z`. -/
theorem IsNashAt.pow (hf : IsNashAt f z) (n : ℕ) : IsNashAt (f ^ n) z :=
  .of_isAlgebraic (hf.analyticAt.pow n) <| by
    rw [Germ.coe_pow]
    exact hf.isAlgebraic.pow n

/-- The reciprocal of a complex Nash germ nonvanishing at `z` is a complex Nash germ at `z`. -/
theorem IsNashAt.inv (hf : IsNashAt f z) (h0 : f z ≠ 0) : IsNashAt f⁻¹ z := by
  have hmul : (f : Germ (𝓝 z) ℂ) * ↑f⁻¹ = 1 := by
    rw [← Germ.coe_mul, ← Germ.coe_one, Germ.coe_eq]
    filter_upwards [hf.analyticAt.continuousAt.eventually_ne h0] with w hw
    simp [hw]
  let : Invertible (f : Germ (𝓝 z) ℂ) := invertibleOfRightInverse _ _ hmul
  refine .of_isAlgebraic (hf.analyticAt.inv h0) ?_
  rw [← invOf_eq_right_inv hmul]
  exact hf.isAlgebraic.invOf

/-- The quotient of complex Nash germs at `z` is a complex Nash germ when the denominator does not
vanish at `z`. -/
theorem IsNashAt.div (hf : IsNashAt f z) (hg : IsNashAt g z) (h0 : g z ≠ 0) :
    IsNashAt (f / g) z := by
  simpa [div_eq_mul_inv] using hf.mul (hg.inv h0)

/-- The `ℂ`-subalgebra of functions `(σ → ℂ) → ℂ` that are complex Nash on `D`. -/
def nashSubalgebra (D : Set (σ → ℂ)) : Subalgebra ℂ ((σ → ℂ) → ℂ) where
  carrier := {f : (σ → ℂ) → ℂ | IsNashOn f D}
  mul_mem' hf hg z hz := (hf z hz).mul (hg z hz)
  one_mem' z _ := isNashAt_const 1 z
  add_mem' hf hg z hz := (hf z hz).add (hg z hz)
  zero_mem' z _ := isNashAt_const 0 z
  algebraMap_mem' c z _ := isNashAt_const c z

/-- Definitional characterization of `Complex.nashSubalgebra`. -/
theorem nashSubalgebra_def (D : Set (σ → ℂ)) :
    (nashSubalgebra D : Set ((σ → ℂ) → ℂ)) = {f : (σ → ℂ) → ℂ | IsNashOn f D} := by
  rfl

/-- Membership in `Complex.nashSubalgebra D` is equivalent to `Complex.IsNashOn f D`. -/
@[simp, grind =]
theorem mem_nashSubalgebra_iff {D : Set (σ → ℂ)} {f : (σ → ℂ) → ℂ} :
    f ∈ nashSubalgebra D ↔ IsNashOn f D := by
  rfl

end AlgebraicClosure

/-! ### Connected-Domain Characterization, Uniqueness, and Finite Components -/

section ConnectedAndFiniteComponents

variable {σ : Type*} [Fintype σ]

private theorem eval_mul_eq_zero_of_isPreconnected {D : Set (σ → ℂ)} (hDo : IsOpen D)
    (hDp : IsPreconnected D) {g₁ g₂ : (σ → ℂ) → ℂ}
    (hg₁ : AnalyticOnNhd ℂ g₁ D) (hg₂ : AnalyticOnNhd ℂ g₂ D)
    (hmul : ∀ z ∈ D, g₁ z * g₂ z = 0) :
    (∀ z ∈ D, g₁ z = 0) ∨ (∀ z ∈ D, g₂ z = 0) := by
  classical
  by_cases h1 : ∀ z ∈ D, g₁ z = 0
  · exact Or.inl h1
  · right
    push Not at h1
    obtain ⟨z₁, hz₁, hne⟩ := h1
    have hnhds : ∀ᶠ w in 𝓝 z₁, g₁ w ≠ 0 :=
      (hg₁ z₁ hz₁).continuousAt.eventually_ne hne
    have hzero : g₂ =ᶠ[𝓝 z₁] 0 := by
      filter_upwards [hDo.mem_nhds hz₁, hnhds] with w hwD hw1
      exact (mul_eq_zero.mp (hmul w hwD)).resolve_left hw1
    exact fun z hz ↦ hg₂.eqOn_zero_of_preconnected_of_eventuallyEq_zero hDp hz₁ hzero hz

private theorem exists_mem_of_multiset_prod_eval_eq_zero {D : Set (σ → ℂ)} (hDo : IsOpen D)
    (hDc : IsConnected D) {f : (σ → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f D)
    (F : Multiset (MvPolynomial σ ℂ)[X])
    (hF : ∀ z ∈ D, (F.prod.map (MvPolynomial.eval z)).eval (f z) = 0) :
    ∃ Q ∈ F, ∀ z ∈ D, (Q.map (MvPolynomial.eval z)).eval (f z) = 0 := by
  induction F using Multiset.induction_on with
  | empty =>
    obtain ⟨z₀, hz₀⟩ := hDc.nonempty
    have h1 := hF z₀ hz₀
    simp at h1
  | cons Q F ih =>
    simp only [Multiset.prod_cons, Polynomial.map_mul, Polynomial.eval_mul] at hF
    rcases eval_mul_eq_zero_of_isPreconnected hDo hDc.isPreconnected
        (hf.eval_map_eval Q) (hf.eval_map_eval F.prod) hF with hQ | hprod
    · exact ⟨Q, Multiset.mem_cons_self Q F, hQ⟩
    · obtain ⟨Q', hQ'mem, hQ'⟩ := ih hprod
      exact ⟨Q', Multiset.mem_cons_of_mem hQ'mem, hQ'⟩

/-- On an open connected domain `D`, a holomorphic function is complex Nash on `D` iff it is a
complex Nash germ at some point of `D`, iff it satisfies a single irreducible polynomial relation
`P(z, f z) = 0` everywhere on `D`. -/
theorem isNashAt_connected_tfae {D : Set (σ → ℂ)} (hDo : IsOpen D) (hDc : IsConnected D)
    {f : (σ → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f D) :
    List.TFAE
      [IsNashOn f D,
       ∃ z₀ ∈ D, IsNashAt f z₀,
       ∃ P : (MvPolynomial σ ℂ)[X], Irreducible P ∧
         ∀ z ∈ D, (P.map (MvPolynomial.eval z)).eval (f z) = 0] := by
  tfae_have 1 → 2 := fun h1 ↦
    let ⟨z₀, hz₀⟩ := hDc.nonempty
    ⟨z₀, hz₀, h1 z₀ hz₀⟩
  tfae_have 3 → 1 := by
    rintro ⟨P, hPirr, hP⟩ z hz
    refine ⟨hf z hz, P, hPirr.ne_zero, ?_⟩
    exact eventually_of_mem (hDo.mem_nhds hz) hP
  tfae_have 2 → 3 := by
    rintro ⟨z₀, hz₀, -, P, hP0, hPnhds⟩
    have hPD : ∀ z ∈ D, (P.map (MvPolynomial.eval z)).eval (f z) = 0 :=
      hf.eval_map_eval_eq_zero_of_isPreconnected hDc.isPreconnected hz₀ hPnhds
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hP0
    have hFprod : ∀ z ∈ D,
        ((UniqueFactorizationMonoid.factors P).prod.map (MvPolynomial.eval z)).eval (f z) =
          0 := by
      intro z hz
      have hPz := hPD z hz
      rw [← hu] at hPz
      have hPz' : ((UniqueFactorizationMonoid.factors P).prod.map (MvPolynomial.eval z)).eval
          (f z) * (((u : (MvPolynomial σ ℂ)[X]).map (MvPolynomial.eval z)).eval (f z)) = 0 := by
        simpa [Polynomial.map_mul, Polynomial.eval_mul] using hPz
      have hu_unit : IsUnit
          (((u : (MvPolynomial σ ℂ)[X]).map (MvPolynomial.eval z)).eval (f z)) := by
        exact (u.isUnit.map (Polynomial.mapRingHom (MvPolynomial.eval z))).map
          (Polynomial.evalRingHom (f z))
      exact (mul_eq_zero.mp hPz').resolve_right hu_unit.ne_zero
    obtain ⟨Q, hQmem, hQD⟩ :=
      exists_mem_of_multiset_prod_eval_eq_zero hDo hDc hf
        (UniqueFactorizationMonoid.factors P) hFprod
    exact ⟨Q, UniqueFactorizationMonoid.irreducible_of_factor Q hQmem, hQD⟩
  tfae_finish

/-- A complex Nash function on an open set `D` with finitely many connected components satisfies a
single global nonzero polynomial relation `P(z, f z) = 0` on `D`. -/
theorem exists_ne_zero_polynomial_of_finite_components {D : Set (σ → ℂ)} (hDo : IsOpen D)
    {f : (σ → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f D) (hfn : IsNashOn f D)
    (hfin : (connectedComponentIn D '' D).Finite) :
    ∃ P : (MvPolynomial σ ℂ)[X], P ≠ 0 ∧
      ∀ z ∈ D, (P.map (MvPolynomial.eval z)).eval (f z) = 0 := by
  classical
  have hcomp : ∀ C ∈ connectedComponentIn D '' D, ∃ Q : (MvPolynomial σ ℂ)[X],
      Q ≠ 0 ∧ ∀ z ∈ C, (Q.map (MvPolynomial.eval z)).eval (f z) = 0 := by
    rintro C ⟨z₀, hz₀, rfl⟩
    have hCo : IsOpen (connectedComponentIn D z₀) := hDo.connectedComponentIn
    have hCc : IsConnected (connectedComponentIn D z₀) :=
      isConnected_connectedComponentIn_iff.mpr hz₀
    have hfC : AnalyticOnNhd ℂ f (connectedComponentIn D z₀) :=
      hf.mono (connectedComponentIn_subset D z₀)
    have htfae := isNashAt_connected_tfae hCo hCc hfC
    have h2 : ∃ w ∈ connectedComponentIn D z₀, IsNashAt f w :=
      ⟨z₀, mem_connectedComponentIn hz₀, hfn z₀ hz₀⟩
    obtain ⟨Q, hQirr, hQ⟩ := (htfae.out 2 3).mp h2
    exact ⟨Q, hQirr.ne_zero, hQ⟩
  choose! Q hQ0 hQD using hcomp
  refine ⟨∏ C ∈ hfin.toFinset, Q C, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun C hC ↦ hQ0 C (hfin.mem_toFinset.mp hC)
  · intro z hzD
    rw [Polynomial.map_prod, Polynomial.eval_prod]
    have hmem : connectedComponentIn D z ∈ hfin.toFinset :=
      hfin.mem_toFinset.mpr ⟨z, hzD, rfl⟩
    exact Finset.prod_eq_zero hmem (hQD _ ⟨z, hzD, rfl⟩ z (mem_connectedComponentIn hzD))

end ConnectedAndFiniteComponents

section Uniqueness

variable {σ : Type*}

private theorem natDegree_ne_zero_of_eval_eq_zero_on_open {D : Set (σ → ℂ)} (hDo : IsOpen D)
    (hDne : D.Nonempty) {f : (σ → ℂ) → ℂ} {P : (MvPolynomial σ ℂ)[X]} (hP0 : P ≠ 0)
    (hP : ∀ z ∈ D, (P.map (MvPolynomial.eval z)).eval (f z) = 0) : P.natDegree ≠ 0 := by
  intro hdeg
  obtain ⟨p, rfl⟩ := Polynomial.natDegree_eq_zero.mp hdeg
  have hp0 : p ≠ 0 := fun hp ↦ hP0 (by simp [hp])
  obtain ⟨z, hzD, hzp⟩ := (MvPolynomial.dense_setOf_eval_ne_zero p hp0).inter_open_nonempty
    D hDo hDne
  have hz0 := hP z hzD
  simp only [Polynomial.map_C, Polynomial.eval_C] at hz0
  exact hzp hz0

/-- If `P, Q : (MvPolynomial σ ℂ)[X]` are irreducible polynomials both vanishing identically on
`{(z, f z) | z ∈ D}` for a nonempty open set `D`, then `P` and `Q` are associated (differ by a
nonzero complex scalar multiple). -/
theorem associated_of_irreducible_eval_eq_zero {D : Set (σ → ℂ)} (hDo : IsOpen D)
    (hDne : D.Nonempty) {f : (σ → ℂ) → ℂ} {P Q : (MvPolynomial σ ℂ)[X]}
    (hP : Irreducible P) (hQ : Irreducible Q)
    (hPD : ∀ z ∈ D, (P.map (MvPolynomial.eval z)).eval (f z) = 0)
    (hQD : ∀ z ∈ D, (Q.map (MvPolynomial.eval z)).eval (f z) = 0) : Associated P Q := by
  let R := MvPolynomial σ ℂ
  let ι : R →+* FractionRing R := algebraMap R (FractionRing R)
  have hPdeg : P.natDegree ≠ 0 :=
    natDegree_ne_zero_of_eval_eq_zero_on_open hDo hDne hP.ne_zero hPD
  have hQdeg : Q.natDegree ≠ 0 :=
    natDegree_ne_zero_of_eval_eq_zero_on_open hDo hDne hQ.ne_zero hQD
  have hPprim : P.IsPrimitive := hP.isPrimitive hPdeg
  have hQprim : Q.IsPrimitive := hQ.isPrimitive hQdeg
  have hPKirr : Irreducible (P.map ι) :=
    (hPprim.irreducible_iff_irreducible_map_fraction_map (K := FractionRing R)).mp hP
  have hQKirr : Irreducible (Q.map ι) :=
    (hQprim.irreducible_iff_irreducible_map_fraction_map (K := FractionRing R)).mp hQ
  by_contra hnot
  have hnot_dvd : ¬ P.map ι ∣ Q.map ι := by
    intro hdvd
    have hPQ : P ∣ Q :=
      (hPprim.dvd_iff_fraction_map_dvd_fraction_map (K := FractionRing R)).mpr hdvd
    exact hnot (hP.associated_of_dvd hQ hPQ)
  have hcop : IsCoprime (P.map ι) (Q.map ι) := by
    refine isCoprime_of_irreducible_dvd (fun h ↦ hPKirr.ne_zero h.1) ?_
    intro Z hZirr hZP hZQ
    have hZass : Associated Z (P.map ι) := hZirr.associated_of_dvd hPKirr hZP
    exact hnot_dvd (hZass.symm.dvd.trans hZQ)
  obtain ⟨A₀, B₀, hAB₀⟩ := hcop
  classical
  let coeffs : Finset (FractionRing R) :=
    A₀.support.image A₀.coeff ∪ B₀.support.image B₀.coeff
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R) coeffs
  have hd_ne : (d : R) ≠ 0 := nonZeroDivisors.ne_zero d.2
  have hA_int : ∀ n, IsLocalization.IsInteger R ((d : R) • A₀.coeff n) := by
    intro n
    by_cases hn : n ∈ A₀.support
    · exact hd (A₀.coeff n) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hn))
    · have h0 : A₀.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
      rw [h0, smul_zero]
      exact ⟨0, map_zero _⟩
  have hB_int : ∀ n, IsLocalization.IsInteger R ((d : R) • B₀.coeff n) := by
    intro n
    by_cases hn : n ∈ B₀.support
    · exact hd (B₀.coeff n) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn))
    · have h0 : B₀.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
      rw [h0, smul_zero]
      exact ⟨0, map_zero _⟩
  choose a ha using hA_int
  choose b hb using hB_int
  let A : R[X] := ∑ n ∈ A₀.support, Polynomial.monomial n (a n)
  let B : R[X] := ∑ n ∈ B₀.support, Polynomial.monomial n (b n)
  have hAmap : A.map ι = Polynomial.C (ι (d : R)) * A₀ := by
    ext n
    rw [Polynomial.coeff_C_mul]
    simp only [A, Polynomial.map_sum, Polynomial.map_monomial]
    rw [← Polynomial.lcoeff_apply (R := FractionRing R) n, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases hn : n ∈ A₀.support
    · rw [Finset.sum_eq_single n]
      · simpa [ι, Algebra.smul_def] using ha n
      · intro m _ hm
        simp [hm]
      · intro hn'
        exact absurd hn hn'
    · have h0 : A₀.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
      rw [h0, mul_zero, Finset.sum_eq_zero]
      intro m hm
      have hmn : m ≠ n := fun h ↦ hn (h ▸ hm)
      simp [hmn]
  have hBmap : B.map ι = Polynomial.C (ι (d : R)) * B₀ := by
    ext n
    rw [Polynomial.coeff_C_mul]
    simp only [B, Polynomial.map_sum, Polynomial.map_monomial]
    rw [← Polynomial.lcoeff_apply (R := FractionRing R) n, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases hn : n ∈ B₀.support
    · rw [Finset.sum_eq_single n]
      · simpa [ι, Algebra.smul_def] using hb n
      · intro m _ hm
        simp [hm]
      · intro hn'
        exact absurd hn hn'
    · have h0 : B₀.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
      rw [h0, mul_zero, Finset.sum_eq_zero]
      intro m hm
      have hmn : m ≠ n := fun h ↦ hn (h ▸ hm)
      simp [hmn]
  have hmap_eq : (A * P + B * Q).map ι = (Polynomial.C (d : R)).map ι := by
    calc (A * P + B * Q).map ι
      _ = A.map ι * P.map ι + B.map ι * Q.map ι := by
          simp only [Polynomial.map_add, Polynomial.map_mul]
      _ = Polynomial.C (ι (d : R)) * (A₀ * P.map ι + B₀ * Q.map ι) := by
          rw [hAmap, hBmap]
          ring
      _ = Polynomial.C (ι (d : R)) := by rw [hAB₀, mul_one]
      _ = (Polynomial.C (d : R)).map ι := by simp
  have hrel : A * P + B * Q = Polynomial.C (d : R) :=
    Polynomial.map_injective ι (IsFractionRing.injective R (FractionRing R)) hmap_eq
  obtain ⟨z, hzD, hzd⟩ :=
    (MvPolynomial.dense_setOf_eval_ne_zero (d : R) hd_ne).inter_open_nonempty D hDo hDne
  have hzero : MvPolynomial.eval z (d : R) = 0 := by
    have h1 := congr_arg (fun T : R[X] ↦ (T.map (MvPolynomial.eval z)).eval (f z)) hrel
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, hPD z hzD, hQD z hzD, mul_zero, add_zero] at h1
    exact h1.symm
  exact hzd hzero

end Uniqueness

/-! ### Conjugated Polynomials and Real-Coefficient Relations -/

section Conjugation

variable {σ : Type*}

/-- Coefficient-wise complex conjugation of a multivariate polynomial in `MvPolynomial σ ℂ`. -/
noncomputable def conjMvPoly (p : MvPolynomial σ ℂ) : MvPolynomial σ ℂ :=
  MvPolynomial.map (starRingEnd ℂ) p

/-- Definitional formula for `Complex.conjMvPoly`. -/
theorem conjMvPoly_def :
    (conjMvPoly : MvPolynomial σ ℂ → MvPolynomial σ ℂ) =
      fun p ↦ MvPolynomial.map (starRingEnd ℂ) p := by
  rfl

/-- `Complex.conjMvPoly` is an involution. -/
@[simp]
theorem conjMvPoly_conjMvPoly (p : MvPolynomial σ ℂ) : conjMvPoly (conjMvPoly p) = p := by
  simp only [conjMvPoly, MvPolynomial.map_map]
  have hid : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := by
    ext z; simp
  rw [hid, MvPolynomial.map_id]

/-- `Complex.conjMvPoly` fixes `0`. -/
@[simp]
theorem conjMvPoly_zero : conjMvPoly (0 : MvPolynomial σ ℂ) = 0 :=
  map_zero _

/-- `Complex.conjMvPoly` fixes `1`. -/
@[simp]
theorem conjMvPoly_one : conjMvPoly (1 : MvPolynomial σ ℂ) = 1 :=
  map_one _

/-- `Complex.conjMvPoly` preserves addition. -/
@[simp]
theorem conjMvPoly_add (p q : MvPolynomial σ ℂ) :
    conjMvPoly (p + q) = conjMvPoly p + conjMvPoly q :=
  map_add _ p q

/-- `Complex.conjMvPoly` preserves multiplication. -/
@[simp]
theorem conjMvPoly_mul (p q : MvPolynomial σ ℂ) :
    conjMvPoly (p * q) = conjMvPoly p * conjMvPoly q :=
  map_mul _ p q

/-- `Complex.conjMvPoly` conjugates constant multivariate polynomials. -/
@[simp]
theorem conjMvPoly_C (c : ℂ) :
    conjMvPoly (MvPolynomial.C c : MvPolynomial σ ℂ) = MvPolynomial.C (starRingEnd ℂ c) :=
  MvPolynomial.map_C _ c

/-- `Complex.conjMvPoly` fixes coordinate monomials `MvPolynomial.X i`. -/
@[simp]
theorem conjMvPoly_X (i : σ) :
    conjMvPoly (MvPolynomial.X i : MvPolynomial σ ℂ) = MvPolynomial.X i :=
  MvPolynomial.map_X _ i

/-- `conjMvPoly p = 0` iff `p = 0`. -/
@[simp]
theorem conjMvPoly_eq_zero_iff (p : MvPolynomial σ ℂ) : conjMvPoly p = 0 ↔ p = 0 :=
  map_eq_zero_iff _ (MvPolynomial.map_injective _ (starRingEnd ℂ).injective)

/-- `conjMvPoly p` is nonzero iff `p` is nonzero. -/
theorem conjMvPoly_ne_zero_iff (p : MvPolynomial σ ℂ) : conjMvPoly p ≠ 0 ↔ p ≠ 0 :=
  (conjMvPoly_eq_zero_iff p).not

/-- Evaluating `conjMvPoly p` at `z` conjugates the evaluation of `p` at the conjugate point. -/
@[simp]
theorem eval_conjMvPoly (z : σ → ℂ) (p : MvPolynomial σ ℂ) :
    MvPolynomial.eval z (conjMvPoly p) =
      starRingEnd ℂ (MvPolynomial.eval (fun i ↦ starRingEnd ℂ (z i)) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Coefficient-wise complex conjugation of a polynomial `P : (MvPolynomial σ ℂ)[X]`. -/
noncomputable def conjPoly (P : (MvPolynomial σ ℂ)[X]) : (MvPolynomial σ ℂ)[X] :=
  P.map (MvPolynomial.map (starRingEnd ℂ))

/-- Definitional formula for `Complex.conjPoly`. -/
theorem conjPoly_def :
    (conjPoly : (MvPolynomial σ ℂ)[X] → (MvPolynomial σ ℂ)[X]) =
      fun P ↦ P.map (MvPolynomial.map (starRingEnd ℂ)) := by
  rfl

/-- `Complex.conjPoly` is an involution. -/
@[simp]
theorem conjPoly_conjPoly (P : (MvPolynomial σ ℂ)[X]) : conjPoly (conjPoly P) = P := by
  simp only [conjPoly, Polynomial.map_map]
  have hid : (MvPolynomial.map (starRingEnd ℂ)).comp (MvPolynomial.map (starRingEnd ℂ)) =
      RingHom.id (MvPolynomial σ ℂ) := by
    ext p <;> simp [← conjMvPoly_def]
  rw [hid, Polynomial.map_id]

/-- `Complex.conjPoly` fixes `0`. -/
@[simp]
theorem conjPoly_zero : conjPoly (0 : (MvPolynomial σ ℂ)[X]) = 0 :=
  Polynomial.map_zero _

/-- `Complex.conjPoly` fixes `1`. -/
@[simp]
theorem conjPoly_one : conjPoly (1 : (MvPolynomial σ ℂ)[X]) = 1 :=
  Polynomial.map_one _

/-- `Complex.conjPoly` preserves addition. -/
@[simp]
theorem conjPoly_add (P Q : (MvPolynomial σ ℂ)[X]) :
    conjPoly (P + Q) = conjPoly P + conjPoly Q :=
  Polynomial.map_add _

/-- `Complex.conjPoly` preserves multiplication. -/
@[simp]
theorem conjPoly_mul (P Q : (MvPolynomial σ ℂ)[X]) :
    conjPoly (P * Q) = conjPoly P * conjPoly Q :=
  Polynomial.map_mul _

/-- `Complex.conjPoly` conjugates constant univariate polynomials. -/
@[simp]
theorem conjPoly_C (p : MvPolynomial σ ℂ) :
    conjPoly (Polynomial.C p) = Polynomial.C (conjMvPoly p) :=
  Polynomial.map_C _

/-- `Complex.conjPoly` fixes `Polynomial.X`. -/
@[simp]
theorem conjPoly_X : conjPoly (Polynomial.X : (MvPolynomial σ ℂ)[X]) = Polynomial.X :=
  Polynomial.map_X _

/-- `conjPoly P = 0` iff `P = 0`. -/
@[simp]
theorem conjPoly_eq_zero_iff (P : (MvPolynomial σ ℂ)[X]) : conjPoly P = 0 ↔ P = 0 :=
  Polynomial.map_eq_zero_iff (MvPolynomial.map_injective _ (starRingEnd ℂ).injective)

/-- `conjPoly P` is nonzero iff `P` is nonzero. -/
theorem conjPoly_ne_zero_iff (P : (MvPolynomial σ ℂ)[X]) : conjPoly P ≠ 0 ↔ P ≠ 0 :=
  (conjPoly_eq_zero_iff P).not

/-- Evaluating `(conjPoly P)(z, w)` conjugates the evaluation of `P` at the conjugate inputs. -/
@[simp]
theorem eval_map_conjPoly (z : σ → ℂ) (w : ℂ) (P : (MvPolynomial σ ℂ)[X]) :
    ((conjPoly P).map (MvPolynomial.eval z)).eval w =
      starRingEnd ℂ ((P.map (MvPolynomial.eval (fun i ↦ starRingEnd ℂ (z i)))).eval
        (starRingEnd ℂ w)) := by
  let lhs : (MvPolynomial σ ℂ)[X] →+* ℂ :=
    (Polynomial.evalRingHom w).comp
      ((Polynomial.mapRingHom (MvPolynomial.eval z)).comp
        (Polynomial.mapRingHom (MvPolynomial.map (starRingEnd ℂ))))
  let rhs : (MvPolynomial σ ℂ)[X] →+* ℂ :=
    (starRingEnd ℂ).comp
      ((Polynomial.evalRingHom (starRingEnd ℂ w)).comp
        (Polynomial.mapRingHom (MvPolynomial.eval (fun i ↦ starRingEnd ℂ (z i)))))
  have hhom : lhs = rhs := by
    apply Polynomial.ringHom_ext'
    · ext p <;> simp [lhs, rhs, ← conjMvPoly_def]
    · simp [lhs, rhs]
  exact DFunLike.congr_fun hhom P

private theorem exists_eq_map_real_mvPoly {q : MvPolynomial σ ℂ} (hq : conjMvPoly q = q) :
    ∃ r : MvPolynomial σ ℝ, q = MvPolynomial.map (algebraMap ℝ ℂ) r := by
  classical
  refine ⟨∑ m ∈ q.support, MvPolynomial.monomial m (q.coeff m).re, ?_⟩
  ext m
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_sum, map_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ q.support
  · rw [Finset.sum_eq_single m]
    · simp only [↓reduceIte]
      have hconj := congr_arg (fun p : MvPolynomial σ ℂ ↦ p.coeff m) hq
      rw [conjMvPoly, MvPolynomial.coeff_map] at hconj
      exact (Complex.conj_eq_iff_re.mp hconj).symm
    · intro n _ hnm
      simp [hnm]
    · intro hm'
      exact absurd hm hm'
  · have hq0 : q.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
    rw [hq0, Finset.sum_eq_zero]
    intro n hn
    have hnm : n ≠ m := fun h ↦ hm (h ▸ hn)
    simp [hnm]

private theorem exists_eq_map_real_poly {Q : (MvPolynomial σ ℂ)[X]} (hQ : conjPoly Q = Q) :
    ∃ R : (MvPolynomial σ ℝ)[X], Q = R.map (MvPolynomial.map (algebraMap ℝ ℂ)) := by
  classical
  have hcoeff : ∀ n, conjMvPoly (Q.coeff n) = Q.coeff n := by
    intro n
    have h := congr_arg (fun T : (MvPolynomial σ ℂ)[X] ↦ T.coeff n) hQ
    simpa [conjPoly, conjMvPoly] using h
  choose r hr using fun n ↦ exists_eq_map_real_mvPoly (hcoeff n)
  refine ⟨∑ n ∈ Q.support, Polynomial.monomial n (r n), ?_⟩
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro n
  rw [Polynomial.map_sum]
  have hsum_coeff :
      (∑ x ∈ Q.support, (Polynomial.monomial x (r x)).map
          (MvPolynomial.map (algebraMap ℝ ℂ))).coeff n =
        ∑ x ∈ Q.support, ((Polynomial.monomial x (r x)).map
          (MvPolynomial.map (algebraMap ℝ ℂ))).coeff n :=
    map_sum (Polynomial.lcoeff (MvPolynomial σ ℂ) n) _ _
  rw [hsum_coeff]
  simp only [Polynomial.map_monomial, Polynomial.coeff_monomial, Finsupp.single_apply]
  by_cases hn : n ∈ Q.support
  · rw [Finset.sum_eq_single n]
    · simp only [↓reduceIte]
      exact hr n
    · intro m _ hmn
      simp [hmn]
    · intro hn'
      exact absurd hn hn'
  · have hQ0 : Q.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
    rw [hQ0, Finset.sum_eq_zero]
    intro m hm
    have hmn : m ≠ n := fun h ↦ hn (h ▸ hm)
    simp [hmn]

/-- Multiplying `P` by its conjugate `conjPoly P` produces a polynomial with real multivariate
polynomial coefficients; moreover, the resulting real polynomial is nonzero whenever `P ≠ 0`. -/
theorem mul_conjPoly_eq_map_real (P : (MvPolynomial σ ℂ)[X]) :
    ∃ R : (MvPolynomial σ ℝ)[X],
      P * conjPoly P = R.map (MvPolynomial.map (algebraMap ℝ ℂ)) ∧ (P ≠ 0 → R ≠ 0) := by
  have hfix : conjPoly (P * conjPoly P) = P * conjPoly P := by
    simp [mul_comm]
  obtain ⟨R, hR⟩ := exists_eq_map_real_poly hfix
  refine ⟨R, hR, fun hP0 hR0 ↦ ?_⟩
  have hmul0 : P * conjPoly P = 0 := by rw [hR, hR0, Polynomial.map_zero]
  rcases mul_eq_zero.mp hmul0 with h1 | h2
  · exact hP0 h1
  · exact (conjPoly_ne_zero_iff P).mpr hP0 h2

/-- On an open connected domain `D`, a holomorphic function `f` is complex Nash on `D` iff it
satisfies a single nonzero polynomial relation with real multivariate polynomial coefficients on
`D`. -/
theorem exists_realCoeff_polynomial_relation_of_isNashAt [Fintype σ] {D : Set (σ → ℂ)}
    (hDo : IsOpen D) (hDc : IsConnected D) {f : (σ → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f D) :
    IsNashOn f D ↔ ∃ R : (MvPolynomial σ ℝ)[X], R ≠ 0 ∧
      ∀ z ∈ D, ((R.map (MvPolynomial.map (algebraMap ℝ ℂ))).map (MvPolynomial.eval z)).eval
        (f z) = 0 := by
  constructor
  · intro hfn
    obtain ⟨P, hPirr, hPD⟩ := ((isNashAt_connected_tfae hDo hDc hf).out 1 3).mp hfn
    obtain ⟨R, hR, hR0⟩ := mul_conjPoly_eq_map_real P
    refine ⟨R, hR0 hPirr.ne_zero, fun z hz ↦ ?_⟩
    rw [← hR, Polynomial.map_mul, Polynomial.eval_mul, hPD z hz, zero_mul]
  · rintro ⟨R, hR0, hRD⟩ z hz
    have hinj : Function.Injective (MvPolynomial.map (algebraMap ℝ ℂ) :
        MvPolynomial σ ℝ →+* MvPolynomial σ ℂ) :=
      MvPolynomial.map_injective _ Complex.ofReal_injective
    have hP0 : R.map (MvPolynomial.map (algebraMap ℝ ℂ)) ≠ 0 :=
      (Polynomial.map_ne_zero_iff hinj).mpr hR0
    exact ⟨hf z hz, _, hP0, eventually_of_mem (hDo.mem_nhds hz) hRD⟩

end Conjugation

/-! ### Examples -/

section Examples

/-- The principal square-root branch `z ↦ z () ^ (1 / 2)` is a complex Nash germ at every point
`z₀ : Unit → ℂ` with `0 < (z₀ ()).re`. -/
theorem isNashAt_cpow_half {z₀ : Unit → ℂ} (hz₀ : 0 < (z₀ ()).re) :
    IsNashAt (fun z : Unit → ℂ ↦ (z ()) ^ ((1 / 2 : ℂ))) z₀ := by
  have hproj : AnalyticAt ℂ (fun z : Unit → ℂ ↦ z ()) z₀ :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Unit ↦ ℂ) ()).analyticAt z₀
  have hana : AnalyticAt ℂ (fun z : Unit → ℂ ↦ (z ()) ^ ((1 / 2 : ℂ))) z₀ :=
    hproj.cpow analyticAt_const (Complex.slitPlane_eq_union ▸ Or.inl hz₀)
  refine ⟨hana, Polynomial.X ^ 2 - Polynomial.C (MvPolynomial.X ()), ?_, ?_⟩
  · intro h0
    have hdeg := congr_arg Polynomial.natDegree h0
    have h1 :
        (Polynomial.X ^ 2 - Polynomial.C (MvPolynomial.X () : MvPolynomial Unit ℂ)).natDegree =
          2 := by
      compute_degree!
    rw [h1, Polynomial.natDegree_zero] at hdeg
    norm_num at hdeg
  · have hopen : IsOpen {w : Unit → ℂ | 0 < (w ()).re} :=
      isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply ()))
    filter_upwards [hopen.mem_nhds hz₀] with w _
    have hsq : ((w ()) ^ ((1 / 2 : ℂ))) ^ (2 : ℕ) = w () := by
      rw [← Complex.cpow_nat_mul]
      norm_num
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      MvPolynomial.eval_X, hsq, sub_self]

private theorem not_isNashAt_exp_aux :
    ∀ P : (MvPolynomial Unit ℂ)[X], P ≠ 0 →
      ¬ ∀ z : Unit → ℂ, (P.map (MvPolynomial.eval z)).eval (Complex.exp (z ())) = 0 := by
  intro P hP0 hrel
  let φ : MvPolynomial Unit ℂ →+* ℂ[X] :=
    MvPolynomial.eval₂Hom Polynomial.C (fun _ ↦ Polynomial.X)
  let ψ : ℂ[X] →+* MvPolynomial Unit ℂ :=
    Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X ())
  have hψφ : ψ.comp φ = RingHom.id _ := by
    ext x
    · simp [φ, ψ]
    · simp [φ, ψ]
  have hφinj : Function.Injective φ := by
    intro a b hab
    have h1 := congr_arg ψ hab
    have h2 : ψ (φ a) = a := DFunLike.congr_fun hψφ a
    have h3 : ψ (φ b) = b := DFunLike.congr_fun hψφ b
    rw [← h2, ← h3]
    exact h1
  let P₁ : (ℂ[X])[X] := P.map φ
  have hP₁0 : P₁ ≠ 0 := (Polynomial.map_ne_zero_iff hφinj).mpr hP0
  have heval_eq (w c : ℂ) :
      (P.map (MvPolynomial.eval (fun _ ↦ w))).eval c = (P₁.eval (Polynomial.C c)).eval w := by
    have hcomp : (Polynomial.evalRingHom w).comp φ = MvPolynomial.eval (fun _ : Unit ↦ w) := by
      ext x
      · simp [φ]
      · simp [φ]
    calc (P.map (MvPolynomial.eval (fun _ ↦ w))).eval c
      _ = (P₁.map (Polynomial.evalRingHom w)).eval c := by
          simp only [P₁, Polynomial.map_map, hcomp]
      _ = (Polynomial.evalRingHom w) (P₁.eval (Polynomial.C c)) := by
          rw [Polynomial.eval_map]
          have hhom := (Polynomial.hom_eval₂ P₁ (RingHom.id ℂ[X])
            (Polynomial.evalRingHom w) (Polynomial.C c)).symm
          have hev :
              P₁.eval (Polynomial.C c) = P₁.eval₂ (RingHom.id ℂ[X]) (Polynomial.C c) := rfl
          rw [hev]
          simpa only [RingHom.comp_id, Polynomial.coe_evalRingHom, Polynomial.eval_C] using hhom
      _ = (P₁.eval (Polynomial.C c)).eval w := rfl
  have hvanish_poly (w₀ : ℂ) : P₁.eval (Polynomial.C (Complex.exp w₀)) = 0 := by
    by_contra hne
    have hroots_fin : Set.Finite {w : ℂ | (P₁.eval (Polynomial.C (Complex.exp w₀))).IsRoot w} :=
      (Polynomial.roots (P₁.eval (Polynomial.C (Complex.exp w₀)))).finite_toSet.subset
        fun w hw ↦ (Polynomial.mem_roots hne).mpr hw
    let fseq : ℕ → ℂ := fun k ↦ w₀ + 2 * (Real.pi : ℂ) * Complex.I * k
    have hinj : Function.Injective fseq := by
      intro k₁ k₂ hk
      have hc : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hk' : 2 * (Real.pi : ℂ) * Complex.I * (k₁ : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * (k₂ : ℂ) := add_left_cancel hk
      exact Nat.cast_injective (mul_left_cancel₀ hc hk')
    have hmem :
        ∀ k : ℕ, fseq k ∈ {w : ℂ | (P₁.eval (Polynomial.C (Complex.exp w₀))).IsRoot w} := by
      intro k
      have hexp : Complex.exp (fseq k) = Complex.exp w₀ := by
        simp only [fseq, Complex.exp_add]
        have hk : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) =
            (k : ℕ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
        rw [hk, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
      have h0 := hrel (fun _ ↦ fseq k)
      rw [hexp, heval_eq] at h0
      exact h0
    exact (Set.infinite_of_injective_forall_mem hinj hmem) hroots_fin
  have hP₁coeff_zero : ∀ i ∈ P₁.support, P₁.coeff i = 0 := by
    intro i hi
    ext m
    let Rm : ℂ[X] := ∑ j ∈ P₁.support, Polynomial.C ((P₁.coeff j).coeff m) * Polynomial.X ^ j
    have hRm_eval (c : ℂ) : Rm.eval c = (P₁.eval (Polynomial.C c)).coeff m := by
      have hl : Rm.eval c = ∑ j ∈ P₁.support, (P₁.coeff j).coeff m * c ^ j := by
        rw [← Polynomial.coe_evalRingHom c, map_sum]
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
      have hr : (P₁.eval (Polynomial.C c)).coeff m =
          ∑ j ∈ P₁.support, (P₁.coeff j).coeff m * c ^ j := by
        have hsum : P₁ = ∑ j ∈ P₁.support, Polynomial.C (P₁.coeff j) * Polynomial.X ^ j :=
          Polynomial.as_sum_support_C_mul_X_pow P₁
        nth_rw 1 [hsum]
        rw [← Polynomial.coe_evalRingHom (Polynomial.C c), map_sum,
          ← Polynomial.lcoeff_apply (R := ℂ) m, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.lcoeff_apply, ← Polynomial.C_pow]
        rw [mul_comm, Polynomial.coeff_C_mul, mul_comm]
      rw [hl, hr]
    have hRm0 : Rm = 0 := by
      by_contra hne
      have hroots_fin : Set.Finite {c : ℂ | Rm.IsRoot c} :=
        Rm.roots.finite_toSet.subset fun c hc ↦ (Polynomial.mem_roots hne).mpr hc
      have hinj : Function.Injective (fun k : ℕ ↦ Complex.exp (k : ℕ)) := by
        intro k₁ k₂ hk
        have hre : (Real.exp k₁ : ℂ) = (Real.exp k₂ : ℂ) := by
          simpa [Complex.ofReal_exp] using hk
        exact Nat.cast_injective (Real.exp_injective (Complex.ofReal_injective hre))
      have hmem : ∀ k : ℕ, Complex.exp (k : ℕ) ∈ {c : ℂ | Rm.IsRoot c} := by
        intro k
        change Rm.eval (Complex.exp (k : ℕ)) = 0
        rw [hRm_eval, hvanish_poly (k : ℕ), Polynomial.coeff_zero]
      exact (Set.infinite_of_injective_forall_mem hinj hmem) hroots_fin
    have hcoeff_m : Rm.coeff i = (P₁.coeff i).coeff m := by
      rw [← Polynomial.lcoeff_apply (R := ℂ) i, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji.symm]
      · intro hi'
        exact absurd hi hi'
    rw [← hcoeff_m, hRm0, Polynomial.coeff_zero, Polynomial.coeff_zero]
  obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr hP₁0
  exact (Polynomial.mem_support_iff.mp hi) (hP₁coeff_zero i hi)

/-- The exponential function `z ↦ exp (z ())` is not a complex Nash germ at `0`. -/
theorem not_isNashAt_exp : ¬ IsNashAt (fun z : Unit → ℂ ↦ Complex.exp (z ())) 0 := by
  intro h
  have hana : AnalyticOnNhd ℂ (fun z : Unit → ℂ ↦ Complex.exp (z ())) Set.univ := by
    intro z _
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Unit ↦ ℂ) ()).analyticAt z).cexp
  obtain ⟨-, P, hP0, hP⟩ := h
  have hrel : ∀ z : Unit → ℂ, (P.map (MvPolynomial.eval z)).eval (Complex.exp (z ())) = 0 :=
    fun z ↦ hana.eval_map_eval_eq_zero_of_isPreconnected isPreconnected_univ (Set.mem_univ 0) hP
      z (Set.mem_univ z)
  exact not_isNashAt_exp_aux P hP0 hrel

end Examples

end Complex
