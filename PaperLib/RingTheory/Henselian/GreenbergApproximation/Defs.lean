/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Order.Filter.Defs
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.Topology.Algebra.Valued.WithVal
public import TauCeti.Order.Filter.Germ

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Topology.Algebra.UniformRing

/-!
# The Greenberg Approximation Property and Finitely Presented Algebra Lifting

This module defines the Greenberg approximation property
`PaperLib.ValuationRing.HasGreenbergApproximation` for commutative rings, equips `WithVal v` with
uniform-continuous scalar multiplication so that `Valuation.Completion` carries a canonical
base-field algebra structure, and establishes monotonicity in the modulus, ring-equivalence
invariance, the valuation-inequality reformulation on valuation domains, equivalence with morphism
lifting for finitely presented algebras, and coordinatewise lifting along filter germs modulo the
separation ideal.

## Main declarations

* `PaperLib.WithVal.instUniformContinuousConstSMul`: canonical
  `UniformContinuousConstSMul S (WithVal v)` instance for any valuation `v : Valuation R Γ₀` on an
  `S`-algebra `R`, enabling `UniformSpace.Completion.algebra` to synthesize
  `Algebra S v.Completion`.
* `PaperLib.MvPolynomial.dvd_aeval_sub_aeval`: Lipschitz divisibility congruence
  `(∀ i, d ∣ x i - y i) → d ∣ aeval x P - aeval y P` for multivariate polynomials.
* `PaperLib.Filter.Germ.mvPolynomial_aeval_coe`,
  `PaperLib.Filter.Germ.mvPolynomial_aeval_self_coe`: evaluation of multivariate polynomials at
  filter germs.
* `PaperLib.ValuationRing.HasGreenbergApproximation`,
  `PaperLib.ValuationRing.hasGreenbergApproximation_def`,
  `PaperLib.ValuationRing.hasGreenbergApproximation_iff`: the Greenberg approximation property on a
  commutative ring `V`.
* `PaperLib.ValuationRing.HasGreenbergApproximation.of_ringEquiv`,
  `PaperLib.ValuationRing.exists_eval_eq_zero_of_le_of_dvd`,
  `PaperLib.RingEquiv.hasGreenbergApproximation_iff`: monotonicity in the Greenberg modulus `(N, b)`
  and invariance of `HasGreenbergApproximation` across ring equivalences.
* `PaperLib.ValuationRing.HasGreenbergApproximation.exists_algHom_of_finitePresentation`,
  `PaperLib.ValuationRing.hasGreenbergApproximation_iff_forall_finitePresentation`:
  equivalence between `HasGreenbergApproximation V` and uniform lifting of `V`-algebra
  homomorphisms `B →ₐ[V] V ⧸ (a^N * b)` modulo `(a)` to `B →ₐ[V] V` for every finitely presented
  `V`-algebra `B`.
* `PaperLib.ValuationRing.hasGreenbergApproximation_iff_valuation`: equivalence between
  `HasGreenbergApproximation V` and the canonical valuation inequality formulation on a valuation
  domain `V`.
* `PaperLib.ValuationRing.HasGreenbergApproximation.exists_algHom_germ_of_iInf_span`:
  coordinatewise lifting of finitely presented `V`-algebra homomorphisms from the separated
  filter-germ quotient to `Filter.Germ l V`.
-/

public section

universe u w

namespace PaperLib

/-- Scalar multiplication by any commutative base semiring `S` on `WithVal v` is uniformly
continuous for the valuation uniformity, providing `Algebra S v.Completion` via
`UniformSpace.Completion.algebra`. -/
theorem WithVal.instUniformContinuousConstSMul {S R Γ₀ : Type*} [CommSemiring S]
    [Ring R] [Algebra S R] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation R Γ₀) :
    UniformContinuousConstSMul S (WithVal v) := ⟨fun s ↦ by
  simp_rw [WithVal.smul_right_def, Algebra.smul_def]
  exact (Ring.uniformContinuousConstSMul (WithVal v)).uniformContinuous_const_smul _⟩

scoped[PaperLib] attribute [instance] WithVal.instUniformContinuousConstSMul

namespace MvPolynomial

/-- Multivariate polynomial Lipschitz divisibility congruence: if `d ∣ x i - y i` in a commutative
`V`-algebra `R` for every variable `i`, then `d ∣ aeval x P - aeval y P` for every
`P : MvPolynomial σ V`. -/
theorem dvd_aeval_sub_aeval {V R σ : Type*} [CommSemiring V] [CommRing R] [Algebra V R] {d : R}
    {x y : σ → R} (h : ∀ i : σ, d ∣ x i - y i) (P : MvPolynomial σ V) :
    d ∣ MvPolynomial.aeval x P - MvPolynomial.aeval y P := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  have hxy : (fun i ↦ Ideal.Quotient.mkₐ V (Ideal.span {d}) (x i)) =
      fun i ↦ Ideal.Quotient.mkₐ V (Ideal.span {d}) (y i) :=
    funext fun i ↦ Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (h i))
  change (Ideal.Quotient.mkₐ V (Ideal.span {d})).comp (MvPolynomial.aeval x) P =
    (Ideal.Quotient.mkₐ V (Ideal.span {d})).comp (MvPolynomial.aeval y) P
  rw [MvPolynomial.comp_aeval, MvPolynomial.comp_aeval, hxy]

end MvPolynomial

namespace Filter.Germ

/-- Evaluating `f : MvPolynomial σ R` in `Filter.Germ l A` at germs `↑(y i)` yields the germ of the
pointwise evaluations `u ↦ MvPolynomial.aeval (fun i ↦ y i u) f`. -/
theorem mvPolynomial_aeval_coe {U σ R A : Type*} {l : Filter U} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (y : σ → U → A) (f : MvPolynomial σ R) :
    MvPolynomial.aeval (fun i ↦ (y i : Filter.Germ l A)) f =
      (↑(fun u ↦ MvPolynomial.aeval (fun i ↦ y i u) f) : Filter.Germ l A) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp only [MvPolynomial.aeval_C]; rfl
  | add p q hp hq => simp only [map_add, hp, hq]; rfl
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, hp]; rfl

/-- Evaluating `f : MvPolynomial σ R` in `Filter.Germ l R` at germs `↑(y i)` yields the germ of
`u ↦ MvPolynomial.eval (fun i ↦ y i u) f`. -/
theorem mvPolynomial_aeval_self_coe {U σ R : Type*} {l : Filter U} [CommSemiring R]
    (y : σ → U → R) (f : MvPolynomial σ R) :
    MvPolynomial.aeval (fun i ↦ (y i : Filter.Germ l R)) f =
      (↑(fun u ↦ MvPolynomial.eval (fun i ↦ y i u) f) : Filter.Germ l R) :=
  mvPolynomial_aeval_coe y f

end Filter.Germ

namespace ValuationRing

/-- A commutative ring `V` satisfies the Greenberg approximation property if for every finite
system of polynomials `f₁, …, fₘ ∈ V[Y₁, …, Yₙ]`, there exist `N > 0` and `b ≠ 0` in `V`
uniformly in `a` such that for every nonzero non-unit `a ∈ V`, one has `a ^ N * b ≠ 0` and
every `z : Fin n → V` satisfying `a ^ N * b ∣ fⱼ(z)` for all `j` admits an exact solution
`z' : Fin n → V` with `fⱼ(z') = 0` for all `j` and `a ∣ zᵢ - z'ᵢ` for all `i`. -/
@[expose]
def HasGreenbergApproximation (V : Type*) [CommRing V] : Prop :=
  ∀ (n m : ℕ) (f : Fin m → MvPolynomial (Fin n) V),
    ∃ (N : ℕ) (b : V), 0 < N ∧ b ≠ 0 ∧
      ∀ (a : V), a ≠ 0 → ¬ IsUnit a →
        a ^ N * b ≠ 0 ∧
        ∀ z : Fin n → V, (∀ j : Fin m, a ^ N * b ∣ MvPolynomial.eval z (f j)) →
          ∃ z' : Fin n → V, (∀ j : Fin m, MvPolynomial.eval z' (f j) = 0) ∧
            ∀ i : Fin n, a ∣ z i - z' i

/-- Definitional unfolding of `PaperLib.ValuationRing.HasGreenbergApproximation`. -/
theorem hasGreenbergApproximation_def (V : Type*) [CommRing V] :
    HasGreenbergApproximation V =
      ∀ (n m : ℕ) (f : Fin m → MvPolynomial (Fin n) V),
        ∃ (N : ℕ) (b : V), 0 < N ∧ b ≠ 0 ∧
          ∀ (a : V), a ≠ 0 → ¬ IsUnit a →
            a ^ N * b ≠ 0 ∧
            ∀ z : Fin n → V, (∀ j : Fin m, a ^ N * b ∣ MvPolynomial.eval z (f j)) →
              ∃ z' : Fin n → V, (∀ j : Fin m, MvPolynomial.eval z' (f j) = 0) ∧
                ∀ i : Fin n, a ∣ z i - z' i :=
  rfl

/-- Logical characterization of `PaperLib.ValuationRing.HasGreenbergApproximation`. -/
@[grind =]
theorem hasGreenbergApproximation_iff (V : Type*) [CommRing V] :
    HasGreenbergApproximation V ↔
      ∀ (n m : ℕ) (f : Fin m → MvPolynomial (Fin n) V),
        ∃ (N : ℕ) (b : V), 0 < N ∧ b ≠ 0 ∧
          ∀ (a : V), a ≠ 0 → ¬ IsUnit a →
            a ^ N * b ≠ 0 ∧
            ∀ z : Fin n → V, (∀ j : Fin m, a ^ N * b ∣ MvPolynomial.eval z (f j)) →
              ∃ z' : Fin n → V, (∀ j : Fin m, MvPolynomial.eval z' (f j) = 0) ∧
                ∀ i : Fin n, a ∣ z i - z' i :=
  Iff.rfl

/-- `PaperLib.ValuationRing.HasGreenbergApproximation` transfers across a ring isomorphism
`e : V ≃+* V'`. -/
theorem HasGreenbergApproximation.of_ringEquiv {V V' : Type*} [CommRing V] [CommRing V']
    (hV : HasGreenbergApproximation V) (e : V ≃+* V') :
    HasGreenbergApproximation V' := by
  intro n m f
  obtain ⟨N, b, hN, hb₀, h_approx⟩ :=
    hV n m (fun j ↦ MvPolynomial.map e.symm.toRingHom (f j))
  refine ⟨N, e b, hN, (map_ne_zero_iff e e.injective).mpr hb₀, fun a' ha'₀ ha'_unit ↦ ?_⟩
  have ha₀ : e.symm a' ≠ 0 := (map_ne_zero_iff e.symm e.symm.injective).mpr ha'₀
  have ha_unit : ¬ IsUnit (e.symm a') := fun hu ↦ ha'_unit (by simpa using hu.map e.toRingHom)
  obtain ⟨hc₀, h_approx_a⟩ := h_approx (e.symm a') ha₀ ha_unit
  refine ⟨fun h0 ↦ hc₀ (by simpa [map_mul, map_pow] using congrArg e.symm h0), fun z' hz' ↦ ?_⟩
  have hz : ∀ j : Fin m,
      e.symm a' ^ N * b ∣ MvPolynomial.eval (e.symm.toRingHom ∘ z')
        (MvPolynomial.map e.symm.toRingHom (f j)) := fun j ↦ by
    rw [MvPolynomial.eval_map, ← MvPolynomial.eval₂_comp]
    simpa [map_mul, map_pow] using _root_.map_dvd e.symm.toRingHom (hz' j)
  obtain ⟨w, hw_zero, hw_dvd⟩ := h_approx_a (e.symm.toRingHom ∘ z') hz
  refine ⟨e.toRingHom ∘ w, fun j ↦ ?_,
    fun i ↦ by simpa [map_sub] using _root_.map_dvd e.toRingHom (hw_dvd i)⟩
  have h_comp : e.symm.toRingHom ∘ (e.toRingHom ∘ w) = w := funext fun i ↦ e.symm_apply_apply (w i)
  have h_eval := hw_zero j
  rw [MvPolynomial.eval_map, ← h_comp, ← MvPolynomial.eval₂_comp] at h_eval
  exact (map_eq_zero_iff e.symm.toRingHom e.symm.injective).mp h_eval

/-- If `V` satisfies `HasGreenbergApproximation`, then for every finitely presented commutative
`V`-algebra `B` (in any universe `w`), there exist `N > 0` and `b ≠ 0` in `V` uniformly in `a`
such that for every nonzero non-unit `a ∈ V`, one has `a ^ N * b ≠ 0` and every
`w₀ : B →ₐ[V] V ⧸ Ideal.span {a ^ N * b}` lifts modulo `(a)` to an exact `V`-algebra
homomorphism `w : B →ₐ[V] V`. -/
theorem HasGreenbergApproximation.exists_algHom_of_finitePresentation {V : Type u} [CommRing V]
    (hV : HasGreenbergApproximation V) (B : Type w) [CommRing B] [Algebra V B]
    [Algebra.FinitePresentation V B] :
    ∃ (N : ℕ) (hN : 0 < N) (b : V), b ≠ 0 ∧
      ∀ (a : V), a ≠ 0 → ¬ IsUnit a →
        a ^ N * b ≠ 0 ∧
        ∀ w₀ : B →ₐ[V] V ⧸ Ideal.span {a ^ N * b},
          ∃ w : B →ₐ[V] V, ∀ x : B,
            Ideal.Quotient.mk (Ideal.span {a}) (w x) =
              Ideal.Quotient.factor
                (Ideal.span_singleton_le_span_singleton.mpr ((dvd_pow_self a hN.ne').mul_right b))
                (w₀ x) := by
  classical
  obtain ⟨n, π, hπ_surj, s, hs⟩ := Algebra.FinitePresentation.out (R := V) (A := B)
  let e : Fin s.card ≃ s := s.equivFin.symm
  let f : Fin s.card → MvPolynomial (Fin n) V := fun j ↦ (e j).1
  obtain ⟨N, b, hN, hb₀, h_approx⟩ := hV n s.card f
  refine ⟨N, hN, b, hb₀, fun a ha₀ ha_unit ↦ ?_⟩
  obtain ⟨hc₀, h_approx_a⟩ := h_approx a ha₀ ha_unit
  refine ⟨hc₀, fun w₀ ↦ ?_⟩
  choose z hz using fun i : Fin n ↦ Ideal.Quotient.mk_surjective (w₀ (π (MvPolynomial.X i)))
  have hw₀_aeval : (w₀.comp π) =
      (Ideal.Quotient.mkₐ V (Ideal.span {a ^ N * b})).comp (MvPolynomial.aeval z) := by
    ext i
    simpa [AlgHom.comp_apply] using (hz i).symm
  have hz_dvd : ∀ j : Fin s.card, a ^ N * b ∣ MvPolynomial.eval z (f j) := fun j ↦ by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    have hπ0 : π (f j) = 0 := RingHom.mem_ker.mp (hs ▸ Ideal.subset_span (e j).2)
    have hmk := AlgHom.congr_fun hw₀_aeval (f j)
    simpa [AlgHom.comp_apply, hπ0] using hmk.symm
  obtain ⟨z', hz'_zero, hz'_dvd⟩ := h_approx_a z hz_dvd
  have hker : RingHom.ker π.toRingHom ≤ RingHom.ker (MvPolynomial.aeval z').toRingHom := by
    rw [← hs, Ideal.span_le]
    intro g hg
    rw [SetLike.mem_coe, RingHom.mem_ker]
    have hg_eq : g = f (e.symm ⟨g, hg⟩) := congrArg Subtype.val (e.apply_symm_apply ⟨g, hg⟩).symm
    change MvPolynomial.eval z' g = 0
    rw [hg_eq]
    exact hz'_zero (e.symm ⟨g, hg⟩)
  let hle : Ideal.span {a ^ N * b} ≤ Ideal.span {a} :=
    Ideal.span_singleton_le_span_singleton.mpr ((dvd_pow_self a hN.ne').mul_right b)
  refine ⟨AlgHom.liftOfSurjective π hπ_surj (MvPolynomial.aeval z') hker, fun x ↦ ?_⟩
  obtain ⟨P, rfl⟩ := hπ_surj x
  rw [AlgHom.liftOfSurjective_apply]
  have hfac : Ideal.Quotient.factor hle (w₀ (π P)) =
      Ideal.Quotient.mk (Ideal.span {a}) (MvPolynomial.eval z P) := by
    have hmk := AlgHom.congr_fun hw₀_aeval P
    change Ideal.Quotient.factor hle (w₀ (π P)) = _
    rw [show w₀ (π P) = Ideal.Quotient.mk (Ideal.span {a ^ N * b}) (MvPolynomial.eval z P) from hmk]
    rfl
  rw [hfac]
  exact Ideal.Quotient.eq.mpr <| Ideal.mem_span_singleton.mpr <| by
    simpa [MvPolynomial.aeval_eq_eval] using
      (MvPolynomial.dvd_aeval_sub_aeval hz'_dvd P).neg_right |> fun hd ↦ by
        simpa [neg_sub] using hd

/-- Characterization of `HasGreenbergApproximation V` in terms of uniform lifting of `V`-algebra
homomorphisms from finitely presented `V`-algebras in the same universe `u`. -/
theorem hasGreenbergApproximation_iff_forall_finitePresentation (V : Type u) [CommRing V] :
    HasGreenbergApproximation V ↔
      ∀ (B : Type u) [CommRing B] [Algebra V B] [Algebra.FinitePresentation V B],
        ∃ (N : ℕ) (hN : 0 < N) (b : V), b ≠ 0 ∧
          ∀ (a : V), a ≠ 0 → ¬ IsUnit a →
            a ^ N * b ≠ 0 ∧
            ∀ w₀ : B →ₐ[V] V ⧸ Ideal.span {a ^ N * b},
              ∃ w : B →ₐ[V] V, ∀ x : B,
                Ideal.Quotient.mk (Ideal.span {a}) (w x) =
                  Ideal.Quotient.factor
                    (Ideal.span_singleton_le_span_singleton.mpr
                      ((dvd_pow_self a hN.ne').mul_right b))
                    (w₀ x) := by
  refine ⟨fun hV B _ _ _ ↦
    hV.exists_algHom_of_finitePresentation B, fun hfp n m f ↦ ?_⟩
  let I : Ideal (MvPolynomial (Fin n) V) := Ideal.span (Set.range f)
  let B := MvPolynomial (Fin n) V ⧸ I
  have : Algebra.FinitePresentation V B :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span (Set.finite_range f))
  obtain ⟨N, hN, b, hb₀, hlift⟩ := hfp B
  refine ⟨N, b, hN, hb₀, fun a ha₀ ha_unit ↦ ?_⟩
  obtain ⟨hc₀, hlift_a⟩ := hlift a ha₀ ha_unit
  refine ⟨hc₀, fun z hz ↦ ?_⟩
  let φ₀ : MvPolynomial (Fin n) V →ₐ[V] V ⧸ Ideal.span {a ^ N * b} :=
    (Ideal.Quotient.mkₐ V (Ideal.span {a ^ N * b})).comp (MvPolynomial.aeval z)
  have hI_le : I ≤ RingHom.ker φ₀.toRingHom := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    change Ideal.Quotient.mk (Ideal.span {a ^ N * b}) (MvPolynomial.eval z (f j)) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hz j))
  let w₀ : B →ₐ[V] V ⧸ Ideal.span {a ^ N * b} := Ideal.Quotient.liftₐ I φ₀ (fun _ hx ↦ hI_le hx)
  obtain ⟨w, hw⟩ := hlift_a w₀
  let z' : Fin n → V := fun i ↦ w (Ideal.Quotient.mkₐ V I (MvPolynomial.X i))
  have hw_comp : w.comp (Ideal.Quotient.mkₐ V I) = MvPolynomial.aeval z' := by
    ext i
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, z']
  refine ⟨z', fun j ↦ ?_, fun i ↦ ?_⟩
  · have hzero : Ideal.Quotient.mkₐ V I (f j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
    have hval : w (Ideal.Quotient.mkₐ V I (f j)) = MvPolynomial.eval z' (f j) := by
      simpa only [AlgHom.comp_apply, MvPolynomial.aeval_eq_eval] using
        AlgHom.congr_fun hw_comp (f j)
    rw [← hval, hzero, map_zero]
  · have hwi := hw (Ideal.Quotient.mkₐ V I (MvPolynomial.X i))
    have hw₀i : Ideal.Quotient.factor
        (Ideal.span_singleton_le_span_singleton.mpr ((dvd_pow_self a hN.ne').mul_right b))
        (w₀ (Ideal.Quotient.mkₐ V I (MvPolynomial.X i))) =
        Ideal.Quotient.mk (Ideal.span {a}) (z i) := by
      change Ideal.Quotient.factor _
        (Ideal.Quotient.lift I φ₀.toRingHom _ (Ideal.Quotient.mk I (MvPolynomial.X i))) = _
      simp [φ₀, Ideal.Quotient.mkₐ_eq_mk]
    rw [hw₀i] at hwi
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hwi.symm)

/-- On any valuation domain `V`, `HasGreenbergApproximation V` is equivalent to the multiplicative
valuation-inequality formulation in terms of `ValuationRing.valuation V (FractionRing V)`. -/
theorem hasGreenbergApproximation_iff_valuation (V : Type*) [CommRing V] [IsDomain V]
    [ValuationRing V] :
    HasGreenbergApproximation V ↔
      let v := ValuationRing.valuation V (FractionRing V)
      ∀ (n m : ℕ) (f : Fin m → MvPolynomial (Fin n) V),
        ∃ (N : ℕ) (b : V), 0 < N ∧ 0 < v (algebraMap V (FractionRing V) b) ∧
          ∀ (a : V),
            0 < v (algebraMap V (FractionRing V) a) →
            v (algebraMap V (FractionRing V) a) < 1 →
            ∀ z : Fin n → V,
              (∀ j : Fin m,
                v (algebraMap V (FractionRing V) (MvPolynomial.eval z (f j))) ≤
                  v (algebraMap V (FractionRing V) a) ^ N * v (algebraMap V (FractionRing V) b)) →
              ∃ z' : Fin n → V, (∀ j : Fin m, MvPolynomial.eval z' (f j) = 0) ∧
                ∀ i : Fin n,
                  v (algebraMap V (FractionRing V) (z i - z' i)) ≤
                    v (algebraMap V (FractionRing V) a) := by
  let v := ValuationRing.valuation V (FractionRing V)
  have hint := ValuationRing.integers V (FractionRing V)
  have hinj : Function.Injective (algebraMap V (FractionRing V)) :=
    IsFractionRing.injective V (FractionRing V)
  have hpos_iff : ∀ x : V, 0 < v (algebraMap V (FractionRing V) x) ↔ x ≠ 0 := fun x ↦ by
    rw [Valuation.pos_iff v, map_ne_zero_iff _ hinj]
  have hlt_one_iff : ∀ x : V,
      v (algebraMap V (FractionRing V) x) < 1 ↔ ¬ IsUnit x := fun x ↦ by
    change (ValuationRing.valuation V (FractionRing V)) _ < 1 ↔ _
    rw [lt_iff_le_and_ne, ne_eq, ← hint.isUnit_iff_valuation_eq_one]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hint.map_le_one x, h⟩⟩
  refine ⟨fun hV n m f ↦ ?_, fun hval n m f ↦ ?_⟩
  · obtain ⟨N, b, hN, hb₀, h_approx⟩ := hV n m f
    refine ⟨N, b, hN, (hpos_iff b).mpr hb₀, fun a ha_pos ha_lt z hz ↦ ?_⟩
    obtain ⟨_, h_approx_a⟩ := h_approx a ((hpos_iff a).mp ha_pos) ((hlt_one_iff a).mp ha_lt)
    obtain ⟨z', hz'0, hz'dvd⟩ :=
      h_approx_a z fun j ↦ hint.dvd_of_le (by simpa [map_mul, map_pow] using hz j)
    exact ⟨z', hz'0, fun i ↦ hint.le_of_dvd (hz'dvd i)⟩
  · obtain ⟨N, b, hN, hb_pos, h_approx⟩ := hval n m f
    have hb₀ : b ≠ 0 := (hpos_iff b).mp hb_pos
    refine ⟨N, b, hN, hb₀, fun a ha₀ ha_unit ↦ ⟨mul_ne_zero (pow_ne_zero N ha₀) hb₀, fun z hz ↦ ?_⟩⟩
    obtain ⟨z', hz'0, hz'le⟩ :=
      h_approx a ((hpos_iff a).mpr ha₀) ((hlt_one_iff a).mpr ha_unit) z fun j ↦ by
        simpa [map_mul, map_pow] using hint.le_of_dvd (hz j)
    exact ⟨z', hz'0, fun i ↦ hint.dvd_of_le (hz'le i)⟩

/-- Monotonicity of Greenberg constants in the exponent and cofactor: if `(N, b)` witnesses
Greenberg approximation for `(f, a)`, then so does any larger exponent `M ≥ N` and multiple `b'`
with `b ∣ b'`. -/
theorem exists_eval_eq_zero_of_le_of_dvd {V : Type*} [CommRing V] {n m N M : ℕ}
    {f : Fin m → MvPolynomial (Fin n) V} {a b b' : V}
    (h_approx : ∀ z : Fin n → V, (∀ j : Fin m, a ^ N * b ∣ MvPolynomial.eval z (f j)) →
      ∃ z' : Fin n → V, (∀ j : Fin m, MvPolynomial.eval z' (f j) = 0) ∧
        ∀ i : Fin n, a ∣ z i - z' i)
    (hNM : N ≤ M) (hbb' : b ∣ b') (z : Fin n → V)
    (hz : ∀ j : Fin m, a ^ M * b' ∣ MvPolynomial.eval z (f j)) :
    ∃ z' : Fin n → V, (∀ j : Fin m, MvPolynomial.eval z' (f j) = 0) ∧
      ∀ i : Fin n, a ∣ z i - z' i :=
  h_approx z fun j ↦ (mul_dvd_mul (pow_dvd_pow a hNM) hbb').trans (hz j)

/-- Coordinatewise lifting along filter germs modulo the separation ideal: if a commutative ring
`V` satisfies `HasGreenbergApproximation`, then for every filter `l` on `U`, every finitely
presented `V`-algebra `B`, and every nonzero non-unit `a ∈ V`, any `V`-algebra homomorphism from
`B` into `Filter.Germ l V ⧸ (⨅ c ≠ 0, (c))` lifts modulo `a` to `Filter.Germ l V`. -/
theorem HasGreenbergApproximation.exists_algHom_germ_of_iInf_span {V : Type*} [CommRing V]
    (hV : HasGreenbergApproximation V) {U : Type*} (l : Filter U)
    {B : Type*} [CommRing B] [Algebra V B] [Algebra.FinitePresentation V B]
    {a : V} (ha₀ : a ≠ 0) (ha_unit : ¬ IsUnit a)
    (w_bar : B →ₐ[V]
      Filter.Germ l V ⧸
        (⨅ c : {c : V // c ≠ 0},
          Ideal.span {algebraMap V (Filter.Germ l V) c.1})) :
    let q : Ideal (Filter.Germ l V) :=
      ⨅ c : {c : V // c ≠ 0}, Ideal.span {algebraMap V (Filter.Germ l V) c.1}
    ∃ w_tilde : B →ₐ[V] Filter.Germ l V,
      ∀ x : B,
        algebraMap V (Filter.Germ l V ⧸ q) a ∣
          w_bar x - Ideal.Quotient.mk q (w_tilde x) := by
  classical
  intro q
  obtain ⟨n, π, hπ_surj, s, hs⟩ := Algebra.FinitePresentation.out (R := V) (A := B)
  let e : Fin s.card ≃ s := s.equivFin.symm
  let f : Fin s.card → MvPolynomial (Fin n) V := fun j ↦ (e j).1
  obtain ⟨N, b, _, _, h_approx⟩ := hV n s.card f
  obtain ⟨hc₀, h_approx_a⟩ := h_approx a ha₀ ha_unit
  choose y hy using fun i : Fin n ↦ Ideal.Quotient.mk_surjective (w_bar (π (MvPolynomial.X i)))
  let y_u : Fin n → U → V := fun i ↦ Quotient.out (y i)
  have hy_u : ∀ i, (y_u i : Filter.Germ l V) = y i := fun i ↦ Quotient.out_eq (y i)
  have haeval_germ : ∀ P : MvPolynomial (Fin n) V,
      MvPolynomial.aeval y P =
        (fun u ↦ MvPolynomial.eval (fun i ↦ y_u i u) P : Filter.Germ l V) := fun P ↦ by
    rw [show y = fun i ↦ (y_u i : Filter.Germ l V) from funext fun i ↦ (hy_u i).symm,
      Filter.Germ.mvPolynomial_aeval_self_coe]
  have hy_mk : (Ideal.Quotient.mkₐ V q).comp (MvPolynomial.aeval y) = w_bar.comp π := by
    ext i
    simpa [AlgHom.comp_apply] using hy i
  have hδ : ∀ᶠ u in l,
      ∀ j : Fin s.card, a ^ N * b ∣ MvPolynomial.eval (fun i ↦ y_u i u) (f j) := by
    rw [Filter.eventually_all]
    intro j
    have hmem_q : MvPolynomial.aeval y (f j) ∈ q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have hπ0 : π (f j) = 0 := RingHom.mem_ker.mp (hs ▸ Ideal.subset_span (e j).2)
      have hmk := AlgHom.congr_fun hy_mk (f j)
      simpa [AlgHom.comp_apply, hπ0] using hmk
    have hmem_c : MvPolynomial.aeval y (f j) ∈
        Ideal.span {algebraMap V (Filter.Germ l V) (a ^ N * b)} :=
      (Ideal.mem_iInf.mp hmem_q) ⟨a ^ N * b, hc₀⟩
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hmem_c
    rw [haeval_germ (f j), Filter.Germ.algebraMap_eq, ← Quotient.out_eq g] at hg
    have hev : ∀ᶠ u in l,
        MvPolynomial.eval (fun i ↦ y_u i u) (f j) = (a ^ N * b) * Quotient.out g u :=
      Filter.Germ.coe_eq.mp hg
    exact hev.mono fun u hu ↦ ⟨Quotient.out g u, hu⟩
  let y'_u : U → Fin n → V := fun u ↦
    if hu : ∀ j : Fin s.card, a ^ N * b ∣ MvPolynomial.eval (fun i ↦ y_u i u) (f j) then
      (h_approx_a (fun i ↦ y_u i u) hu).choose
    else 0
  have hy'_eq : ∀ u
      (hu : ∀ j : Fin s.card, a ^ N * b ∣ MvPolynomial.eval (fun i ↦ y_u i u) (f j)),
      y'_u u = (h_approx_a (fun i ↦ y_u i u) hu).choose :=
    fun u hu ↦ dite_eq_left_of_eq_true (eq_true hu)
  let y' : Fin n → Filter.Germ l V :=
    fun i ↦ (fun u ↦ y'_u u i : Filter.Germ l V)
  have haeval_y' : ∀ P : MvPolynomial (Fin n) V,
      MvPolynomial.aeval y' P =
        (fun u ↦ MvPolynomial.eval (y'_u u) P : Filter.Germ l V) :=
    fun P ↦ Filter.Germ.mvPolynomial_aeval_self_coe (fun i u ↦ y'_u u i) P
  have hy'_zero : ∀ j : Fin s.card, MvPolynomial.aeval y' (f j) = 0 := fun j ↦ by
    rw [haeval_y' (f j)]
    exact Filter.Germ.coe_eq.mpr (hδ.mono fun u hu ↦ by
      simpa only [hy'_eq u hu] using (h_approx_a (fun i ↦ y_u i u) hu).choose_spec.1 j)
  have hy'_dvd : ∀ i : Fin n,
      algebraMap V (Filter.Germ l V) a ∣ y i - y' i := fun i ↦ by
    let q_u : U → V := fun u ↦
      if hu : ∀ j : Fin s.card, a ^ N * b ∣ MvPolynomial.eval (fun i ↦ y_u i u) (f j) then
        ((h_approx_a (fun i ↦ y_u i u) hu).choose_spec.2 i).choose
      else 0
    refine ⟨(q_u : Filter.Germ l V), ?_⟩
    rw [← hy_u i, Filter.Germ.algebraMap_eq]
    exact Filter.Germ.coe_eq.mpr (hδ.mono fun u hu ↦ by
      have hspec := ((h_approx_a (fun i ↦ y_u i u) hu).choose_spec.2 i).choose_spec
      have hq : q_u u = ((h_approx_a (fun i ↦ y_u i u) hu).choose_spec.2 i).choose :=
        dite_eq_left_of_eq_true (eq_true hu)
      change y_u i u - y'_u u i = a * q_u u
      rw [hy'_eq u hu, hq]
      exact hspec)
  have hker : RingHom.ker π.toRingHom ≤ RingHom.ker (MvPolynomial.aeval y').toRingHom := by
    rw [← hs, Ideal.span_le]
    intro g hg
    rw [SetLike.mem_coe, RingHom.mem_ker]
    have hg_eq : g = f (e.symm ⟨g, hg⟩) := congrArg Subtype.val (e.apply_symm_apply ⟨g, hg⟩).symm
    change MvPolynomial.aeval y' g = 0
    rw [hg_eq]
    exact hy'_zero (e.symm ⟨g, hg⟩)
  refine ⟨AlgHom.liftOfSurjective π hπ_surj (MvPolynomial.aeval y') hker, fun x ↦ ?_⟩
  obtain ⟨P, rfl⟩ := hπ_surj x
  rw [AlgHom.liftOfSurjective_apply]
  have hw_bar_eq : w_bar (π P) = Ideal.Quotient.mk q (MvPolynomial.aeval y P) := by
    have hmk := AlgHom.congr_fun hy_mk P
    simpa [AlgHom.comp_apply] using hmk.symm
  rw [hw_bar_eq, ← map_sub]
  change (Ideal.Quotient.mkₐ V q) (algebraMap V (Filter.Germ l V) a) ∣
    (Ideal.Quotient.mkₐ V q) (MvPolynomial.aeval y P - MvPolynomial.aeval y' P)
  exact _root_.map_dvd (Ideal.Quotient.mkₐ V q) (MvPolynomial.dvd_aeval_sub_aeval hy'_dvd P)

end ValuationRing

/-- Ring-isomorphic commutative rings simultaneously satisfy or fail
`PaperLib.ValuationRing.HasGreenbergApproximation`. -/
theorem RingEquiv.hasGreenbergApproximation_iff {V V' : Type*} [CommRing V] [CommRing V']
    (e : V ≃+* V') :
    ValuationRing.HasGreenbergApproximation V ↔ ValuationRing.HasGreenbergApproximation V' :=
  ⟨fun h ↦ h.of_ringEquiv e, fun h ↦ h.of_ringEquiv e.symm⟩

end PaperLib
